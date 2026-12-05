module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghyun Lee, Sanghwa Kim, Yassir Jedra,
   Alexandre Proutière, Se-Young Yun, "Instance-Optimal Estimation with Multiple LLM Judges on a
   Budget", arXiv:2605.23362 (v1), https://arxiv.org/abs/2605.23362v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23362.TwoPhase

import PaperLib.Statistics.Sufficiency.CochranSampleMean
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Gaussian Sample-Variance Concentration

Phase-I Gaussian sample-variance concentration (`906Gaussian.tex`, Lemma F.3) reusing Cochran's
chi-squared law (`CochranSampleMean`), direct gamma-law Chernoff tail bounds (`TauCeti`), and the
two-phase disintegration from `TwoPhase.lean`, together with the `N₀ = 2` counterexample showing
necessity of `4 * ε₀ < N₀ - 1`.

## Source correspondence

- `906Gaussian.tex`: `gaussian_sample_variance_concentration`,
  `estIvweGaussian_phaseOne_variance_concentration`.

## Formalization notes

- Lemma F.3 omits `4 * ε₀ < N₀ - 1` (needed so the denominator
  `1 - 2 * √(ε₀ / (N₀ - 1))` is positive); counterexample at `N₀ = 2` in
  `gaussian_variance_counterexample_small_N0`.
-/

public section

namespace Papers.arxiv_2605_23362

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

private lemma neg_log_one_add_add_le_sq_div_two {w : ℝ} (hw : 0 ≤ w) :
    -Real.log (1 + w) + w ≤ w ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2 / 2 + Real.log (1 + x) - x
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (x ^ 2 / (1 + x)) x := fun x hx ↦ by
    have hx1 : (0 : ℝ) < 1 + x := by linarith [show 0 ≤ x from hx]
    exact ((((hasDerivAt_id' x).pow 2).div_const 2).add
      (((hasDerivAt_id' x).const_add 1).log hx1.ne') |>.sub (hasDerivAt_id' x)).congr_deriv
      (by field_simp; ring)
  have hle : g 0 ≤ g w := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ by have hx' : 0 ≤ x := interior_subset hx; positivity)
    (le_rfl : (0 : ℝ) ∈ Ici 0) hw hw
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    Real.log_one, sub_zero] at hle
  linarith

private lemma gamma_right_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {d ε₀ : ℝ} (hd : 0 < d) (hε₀ : 0 ≤ ε₀)
    (hZ : HasLaw Z (gammaMeasure (d / 2) (1 / 2)) P) :
    P.real {ω | √(4 * d * ε₀) + 2 * ε₀ < Z ω - d} ≤ Real.exp (-ε₀) := by
  rcases hε₀.eq_or_lt with rfl | hε_pos
  · exact (measureReal_mono (subset_univ _)).trans_eq (by simp)
  let u : ℝ := √(ε₀ / d)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hε_pos hd)
  have hu_sq : u ^ 2 = ε₀ / d := Real.sq_sqrt (div_pos hε_pos hd).le
  let t : ℝ := u / (1 + 2 * u)
  have ht0 : 0 ≤ t := div_nonneg hu_pos.le (by positivity)
  have ht_half : t < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
  have h1_sub : 0 < 1 - 2 * t := by linarith
  have hint_gamma : Integrable (fun x : ℝ ↦ Real.exp (t * (x - d)))
      (gammaMeasure (d / 2) (1 / 2)) := by
    rw [show (fun x : ℝ ↦ Real.exp (t * (x - d))) =
        fun x : ℝ ↦ Real.exp (-(t * d)) * Real.exp (t * x) by
      funext x; rw [← Real.exp_add]; congr 1; ring]
    exact (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure
      (div_pos hd two_pos) (by norm_num) ht_half).const_mul _
  have hm_exp : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (t * (x - d))) (P.map Z) := by
    have : Measurable fun x : ℝ ↦ Real.exp (t * (x - d)) := by fun_prop
    exact this.aestronglyMeasurable
  have hint : Integrable (fun ω ↦ Real.exp (t * (Z ω - d))) P :=
    (integrable_map_measure hm_exp hZ.aemeasurable).mp (hZ.map_eq ▸ hint_gamma)
  have hmgf_eq : mgf (fun ω ↦ Z ω - d) P t =
      Real.exp (-((d / 2) * Real.log (1 - 2 * t) + (d / 2) * (2 * t))) := by
    rw [mgf]
    change ∫ ω, (fun x : ℝ ↦ Real.exp (t * (x - d))) (Z ω) ∂P = _
    rw [← integral_map hZ.aemeasurable hm_exp, hZ.map_eq]
    have hexp_eq : ∫ x : ℝ, Real.exp (t * (x - d)) ∂gammaMeasure (d / 2) (1 / 2) =
        Real.exp (-(t * d)) * mgf id (gammaMeasure (d / 2) (1 / 2)) t := by
      rw [mgf, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; dsimp only [id_eq]; ring
    rw [hexp_eq, TauCeti.Probability.mgf_id_gammaMeasure (div_pos hd two_pos) (by norm_num) ht_half,
      show 1 - t / (1 / 2 : ℝ) = 1 - 2 * t by ring, Real.rpow_def_of_pos h1_sub, ← Real.exp_add]
    congr 1; ring
  have hmgf_le : mgf (fun ω ↦ Z ω - d) P t ≤ Real.exp (d * t ^ 2 / (1 - 2 * t)) := by
    rw [hmgf_eq]; refine Real.exp_le_exp.mpr ?_
    have hlog := Real.neg_log_one_sub_sub_le (x := 2 * t) (by positivity) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hlog (div_pos hd two_pos).le
    refine (le_trans (by linarith) hmul).trans_eq ?_
    field_simp [h1_sub.ne']
  let q : ℝ := √(4 * d * ε₀) + 2 * ε₀
  have hsqrt_q : √(4 * d * ε₀) = 2 * d * u := by
    dsimp [u]
    rw [show 4 * d * ε₀ = (2 * d) ^ 2 * (ε₀ / d) by field_simp [hd.ne']; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hexp_q : -(t * q) + d * t ^ 2 / (1 - 2 * t) = -ε₀ := by
    have h12t : 1 - 2 * t = 1 / (1 + 2 * u) := by dsimp [t]; field_simp; ring
    have hε_eq : ε₀ = d * u ^ 2 := by rw [hu_sq]; field_simp [hd.ne']
    dsimp [q]; rw [hsqrt_q, h12t]; dsimp [t]; rw [hε_eq]
    field_simp; ring
  have hsub : {ω | q < Z ω - d} ⊆ {ω | q ≤ Z ω - d} := fun _ (hω : q < _) ↦ hω.le
  refine (measureReal_mono hsub).trans ?_
  calc P.real {ω | q ≤ Z ω - d}
      ≤ Real.exp (-(t * q)) * mgf (fun ω ↦ Z ω - d) P t := by
        simpa [neg_mul] using measure_ge_le_exp_mul_mgf (X := fun ω ↦ Z ω - d) q ht0 hint
    _ ≤ Real.exp (-(t * q)) * Real.exp (d * t ^ 2 / (1 - 2 * t)) :=
        mul_le_mul_of_nonneg_left hmgf_le (Real.exp_nonneg _)
    _ = Real.exp (-ε₀) := by rw [← Real.exp_add, hexp_q]

private lemma gamma_left_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {d ε₀ : ℝ} (hd : 0 < d) (hε₀ : 0 ≤ ε₀)
    (hZ : HasLaw Z (gammaMeasure (d / 2) (1 / 2)) P) :
    P.real {ω | √(4 * d * ε₀) < d - Z ω} ≤ Real.exp (-ε₀) := by
  let t : ℝ := √(ε₀ / d)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = ε₀ / d := Real.sq_sqrt (div_nonneg hε₀ hd.le)
  have hneg_lt : -t < 1 / 2 := by linarith
  have hint_gamma : Integrable (fun x : ℝ ↦ Real.exp (t * (d - x)))
      (gammaMeasure (d / 2) (1 / 2)) := by
    rw [show (fun x : ℝ ↦ Real.exp (t * (d - x))) =
        fun x : ℝ ↦ Real.exp (t * d) * Real.exp ((-t) * x) by
      funext x; rw [← Real.exp_add]; congr 1; ring]
    exact (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure
      (div_pos hd two_pos) (by norm_num) hneg_lt).const_mul _
  have hm_exp : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (t * (d - x))) (P.map Z) := by
    have : Measurable fun x : ℝ ↦ Real.exp (t * (d - x)) := by fun_prop
    exact this.aestronglyMeasurable
  have hint : Integrable (fun ω ↦ Real.exp (t * (d - Z ω))) P :=
    (integrable_map_measure hm_exp hZ.aemeasurable).mp (hZ.map_eq ▸ hint_gamma)
  have hmgf_eq : mgf (fun ω ↦ d - Z ω) P t =
      Real.exp ((d / 2) * (-Real.log (1 + 2 * t) + 2 * t)) := by
    rw [mgf]
    change ∫ ω, (fun x : ℝ ↦ Real.exp (t * (d - x))) (Z ω) ∂P = _
    rw [← integral_map hZ.aemeasurable hm_exp, hZ.map_eq]
    have hexp_eq : ∫ x : ℝ, Real.exp (t * (d - x)) ∂gammaMeasure (d / 2) (1 / 2) =
        Real.exp (t * d) * mgf id (gammaMeasure (d / 2) (1 / 2)) (-t) := by
      rw [mgf, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; dsimp only [id_eq]; ring
    rw [hexp_eq, TauCeti.Probability.mgf_id_gammaMeasure (div_pos hd two_pos) (by norm_num) hneg_lt,
      show 1 - (-t) / (1 / 2 : ℝ) = 1 + 2 * t by ring,
      Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
    congr 1; ring
  have hmgf_le : mgf (fun ω ↦ d - Z ω) P t ≤ Real.exp ε₀ := by
    rw [hmgf_eq]; refine Real.exp_le_exp.mpr ?_
    have hlog := neg_log_one_add_add_le_sq_div_two (w := 2 * t) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hlog (div_pos hd two_pos).le
    refine hmul.trans_eq ?_
    rw [show d / 2 * ((2 * t) ^ 2 / 2) = d * t ^ 2 by ring, ht_sq]
    exact mul_div_cancel₀ ε₀ hd.ne'
  let q : ℝ := √(4 * d * ε₀)
  have hsqrt_q : q = 2 * d * t := by
    dsimp [q, t]
    rw [show 4 * d * ε₀ = (2 * d) ^ 2 * (ε₀ / d) by field_simp [hd.ne']; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hexp_q : -(t * q) + ε₀ = -ε₀ := by
    rw [hsqrt_q, show -(t * (2 * d * t)) = -(2 * (d * t ^ 2)) by ring, ht_sq,
      mul_div_cancel₀ ε₀ hd.ne']; ring
  have hsub : {ω | q < d - Z ω} ⊆ {ω | q ≤ d - Z ω} := fun _ (hω : q < _) ↦ hω.le
  refine (measureReal_mono hsub).trans ?_
  calc P.real {ω | q ≤ d - Z ω}
      ≤ Real.exp (-(t * q)) * mgf (fun ω ↦ d - Z ω) P t := by
        simpa [neg_mul] using measure_ge_le_exp_mul_mgf (X := fun ω ↦ d - Z ω) q ht0 hint
    _ ≤ Real.exp (-(t * q)) * Real.exp ε₀ :=
        mul_le_mul_of_nonneg_left hmgf_le (Real.exp_nonneg _)
    _ = Real.exp (-ε₀) := by rw [← Real.exp_add, hexp_q]

private lemma single_sample_variance_concentration {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N₀ : ℕ} {X : Fin N₀ → Ω → ℝ}
    {μ₀ σ₀ ε₀ : ℝ} (hσ₀ : 0 < σ₀) (hε₀ : 0 ≤ ε₀) (hN₀ : 4 * ε₀ < (N₀ : ℝ) - 1)
    (hind : iIndepFun X P)
    (hlaw : ∀ n : Fin N₀, HasLaw (X n) (gaussianReal μ₀ ⟨σ₀ ^ 2, sq_nonneg σ₀⟩) P) :
    P.real {ω |
      ¬ ((sampleSumSqDev (fun n ↦ X n ω) / ((N₀ : ℝ) - 1)) /
            (1 + 2 * √(ε₀ / ((N₀ : ℝ) - 1)) + 2 * ε₀ / ((N₀ : ℝ) - 1)) ≤ σ₀ ^ 2 ∧
          σ₀ ^ 2 ≤ (sampleSumSqDev (fun n ↦ X n ω) / ((N₀ : ℝ) - 1)) /
            (1 - 2 * √(ε₀ / ((N₀ : ℝ) - 1))))} ≤ 2 * Real.exp (-ε₀) := by
  have hd_pos : 0 < (N₀ : ℝ) - 1 := by linarith
  have _ : Nonempty (Fin N₀) :=
    ⟨⟨0, by exact_mod_cast (zero_lt_one.trans (by linarith : (1 : ℝ) < N₀))⟩⟩
  let d : ℝ := (N₀ : ℝ) - 1
  have hQ_law : HasLaw (fun ω ↦ sampleSumSqDev (fun n ↦ X n ω) / σ₀ ^ 2)
      (gammaMeasure (d / 2) (1 / 2)) P := by
    have hchi := ProbabilityTheory.hasLaw_sampleSumSqDev_div_sq_of_iIndepFun hσ₀ hind hlaw
    simpa [Fintype.card_fin, d, TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hd_pos]
      using hchi
  let u : ℝ := √(ε₀ / d)
  have h1_sub_pos : 0 < 1 - 2 * u := by
    have hlt : ε₀ / d < (1 / 2 : ℝ) ^ 2 := by rw [div_lt_iff₀ hd_pos]; linarith [hN₀]
    have hsq := Real.sqrt_lt_sqrt (by positivity) hlt
    rw [Real.sqrt_sq (by norm_num)] at hsq; dsimp [u]; linarith
  have h1_add_pos : 0 < 1 + 2 * u + 2 * ε₀ / d := by dsimp [u]; positivity
  have hsqrt_eq : √(4 * d * ε₀) = d * (2 * u) := by
    dsimp [u]
    have hmul : 4 * d * ε₀ = (d * 2) ^ 2 * (ε₀ / d) := by field_simp [hd_pos.ne']; ring
    rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  have hsub : {ω | ¬ ((sampleSumSqDev (fun n ↦ X n ω) / d) /
          (1 + 2 * u + 2 * ε₀ / d) ≤ σ₀ ^ 2 ∧
        σ₀ ^ 2 ≤ (sampleSumSqDev (fun n ↦ X n ω) / d) / (1 - 2 * u))} ⊆
      {ω | √(4 * d * ε₀) + 2 * ε₀ < sampleSumSqDev (fun n ↦ X n ω) / σ₀ ^ 2 - d} ∪
        {ω | √(4 * d * ε₀) < d - sampleSumSqDev (fun n ↦ X n ω) / σ₀ ^ 2} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_contra hboth; push Not at hboth; rcases hboth with ⟨hR, hL⟩
    rw [hsqrt_eq] at hR hL
    have hσ2_pos : 0 < σ₀ ^ 2 := sq_pos_of_pos hσ₀
    refine hω ⟨?_, ?_⟩
    · rw [div_le_iff₀ h1_add_pos, div_le_iff₀ hd_pos]
      have h1 : sampleSumSqDev (fun n ↦ X n ω) / σ₀ ^ 2 ≤ d * (1 + 2 * u + 2 * ε₀ / d) := by
        have hcan : d * (2 * ε₀ / d) = 2 * ε₀ := mul_div_cancel₀ _ hd_pos.ne'
        linarith
      rw [div_le_iff₀ hσ2_pos] at h1; linarith
    · rw [le_div_iff₀ h1_sub_pos, le_div_iff₀ hd_pos]
      have hL1 : d * (1 - 2 * u) ≤ sampleSumSqDev (fun n ↦ X n ω) / σ₀ ^ 2 := by linarith
      rw [le_div_iff₀ hσ2_pos] at hL1; linarith
  calc P.real {ω | ¬ ((sampleSumSqDev (fun n ↦ X n ω) / ((N₀ : ℝ) - 1)) /
          (1 + 2 * u + 2 * ε₀ / d) ≤ σ₀ ^ 2 ∧
        σ₀ ^ 2 ≤ (sampleSumSqDev (fun n ↦ X n ω) / ((N₀ : ℝ) - 1)) / (1 - 2 * u))}
      ≤ P.real ({ω | √(4 * d * ε₀) + 2 * ε₀ <
            sampleSumSqDev (fun n ↦ X n ω) / σ₀ ^ 2 - d} ∪
          {ω | √(4 * d * ε₀) < d - sampleSumSqDev (fun n ↦ X n ω) / σ₀ ^ 2}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | √(4 * d * ε₀) + 2 * ε₀ < sampleSumSqDev (fun n ↦ X n ω) / σ₀ ^ 2 - d} +
        P.real {ω | √(4 * d * ε₀) < d - sampleSumSqDev (fun n ↦ X n ω) / σ₀ ^ 2} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-ε₀) + Real.exp (-ε₀) :=
        add_le_add (gamma_right_tail_le hd_pos hε₀ hQ_law)
          (gamma_left_tail_le hd_pos hε₀ hQ_law)
    _ = 2 * Real.exp (-ε₀) := by ring

/-- **Lemma F.3 (`\label{lem:gaussian-variance}`, general Gaussian sample array)**: for `K × J`
families of `N₀` mutually independent `𝒩(s_k, σ_{k,j}^2)` observations (`0 < σ_{k,j}`) with
`ε₀ = log(2 K J / δ)` satisfying `4 * ε₀ < N₀ - 1`, the simultaneous multiplicative sandwich bound
on `sampleSumSqDev (fun n ↦ X k j n ω) / (N₀ - 1)` holds with probability at least `1 - δ`. -/
theorem gaussian_sample_variance_concentration {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K J N₀ : ℕ} [NeZero K] [NeZero J]
    {X : Fin K → Fin J → Fin N₀ → Ω → ℝ} (s : Fin K → ℝ) {σ : Fin K → Fin J → ℝ}
    {δ : ℝ} (hδ : δ ∈ Ioo 0 1) (hσ : ∀ k j, 0 < σ k j)
    (hind : ∀ k j, iIndepFun (X k j) P)
    (hlaw : ∀ k j n, HasLaw (X k j n) (gaussianScoreEnv s σ k j) P)
    (hN₀ : 4 * Real.log (2 * (K : ℝ) * (J : ℝ) / δ) < (N₀ : ℝ) - 1) :
    let ε₀ : ℝ := Real.log (2 * (K : ℝ) * (J : ℝ) / δ)
    1 - δ ≤ P.real {ω | ∀ (k : Fin K) (j : Fin J),
      (sampleSumSqDev (fun n ↦ X k j n ω) / ((N₀ : ℝ) - 1)) /
          (1 + 2 * √(ε₀ / ((N₀ : ℝ) - 1)) + 2 * ε₀ / ((N₀ : ℝ) - 1)) ≤ (σ k j) ^ 2 ∧
        (σ k j) ^ 2 ≤
          (sampleSumSqDev (fun n ↦ X k j n ω) / ((N₀ : ℝ) - 1)) /
            (1 - 2 * √(ε₀ / ((N₀ : ℝ) - 1)))} := by
  intro ε₀
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr (NeZero.pos J)
  have hε₀_pos : 0 < ε₀ := log_div_pos_of_Ioo (by norm_num) hδ
  let A : ℝ := 1 + 2 * √(ε₀ / ((N₀ : ℝ) - 1)) + 2 * ε₀ / ((N₀ : ℝ) - 1)
  let B₀ : ℝ := 1 - 2 * √(ε₀ / ((N₀ : ℝ) - 1))
  let G : Fin K × Fin J → Set Ω := fun p ↦
    {ω | (sampleSumSqDev (fun n ↦ X p.1 p.2 n ω) / ((N₀ : ℝ) - 1)) / A ≤ (σ p.1 p.2) ^ 2 ∧
      (σ p.1 p.2) ^ 2 ≤ (sampleSumSqDev (fun n ↦ X p.1 p.2 n ω) / ((N₀ : ℝ) - 1)) / B₀}
  let E : Set Ω := ⋂ p : Fin K × Fin J, G p
  have hE_eq : E = {ω | ∀ (k : Fin K) (j : Fin J),
      (sampleSumSqDev (fun n ↦ X k j n ω) / ((N₀ : ℝ) - 1)) / A ≤ (σ k j) ^ 2 ∧
        (σ k j) ^ 2 ≤ (sampleSumSqDev (fun n ↦ X k j n ω) / ((N₀ : ℝ) - 1)) / B₀} := by
    ext ω; simp [E, G]
  have hG_nm : ∀ p : Fin K × Fin J, NullMeasurableSet (G p) P := fun p ↦ by
    have hm : AEMeasurable
        (fun ω ↦ sampleSumSqDev (fun n ↦ X p.1 p.2 n ω) / ((N₀ : ℝ) - 1)) P :=
      (measurable_sampleSumSqDev.div_const ((N₀ : ℝ) - 1)).comp_aemeasurable
        (AEMeasurable.of_eval fun n ↦ (hlaw p.1 p.2 n).aemeasurable)
    exact hm.nullMeasurable ((measurableSet_le (measurable_id.div_const A) measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.div_const B₀)))
  have hpair_le : ∀ p : Fin K × Fin J, P.real (G p)ᶜ ≤ δ / ((K : ℝ) * (J : ℝ)) := fun p ↦ by
    have h1 := single_sample_variance_concentration (hσ p.1 p.2) hε₀_pos.le hN₀
      (hind p.1 p.2) (fun n ↦ by simpa [gaussianScoreEnv_apply] using hlaw p.1 p.2 n)
    refine h1.trans_eq ?_
    rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ.1)]
    field_simp [hK_pos.ne', hJ_pos.ne', hδ.1.ne']
  have hcompl_le : P.real Eᶜ ≤ δ := by
    rw [show Eᶜ = ⋃ p : Fin K × Fin J, (G p)ᶜ by simp [E]]
    refine (measureReal_iUnion_fintype_le _).trans <|
      (Finset.sum_le_sum fun p _ ↦ hpair_le p).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    exact mul_div_cancel₀ _ (by positivity)
  have hsum := measureReal_add_measureReal_compl₀ (NullMeasurableSet.iInter hG_nm)
  rw [probReal_univ] at hsum; rw [← hE_eq]; linarith

/-- **Lemma F.3 specialized to Phase I of Algorithm 2
(`estIvweGaussianAlgorithm`)**: when `4 * log(2KJ / δ) < N₀ - 1`, the Phase-I sample variance
estimates `(phaseOneStdDev h k j)^2` satisfy the simultaneous multiplicative sandwich bound with
probability at least `1 - δ` under `trajMeasure (estIvweGaussianAlgorithm p c B N₀)`. -/
theorem estIvweGaussian_phaseOne_variance_concentration {K J N₀ : ℕ} [NeZero K] [NeZero J]
    (p : ℝ≥0∞) (s : Fin K → ℝ) {σ : Fin K → Fin J → ℝ} (c : Fin J → ℝ) {B δ : ℝ}
    (hδ : δ ∈ Ioo 0 1) (hσ : ∀ k j, 0 < σ k j)
    (hN₀ : 4 * Real.log (2 * (K : ℝ) * (J : ℝ) / δ) < (N₀ : ℝ) - 1) :
    let ε₀ : ℝ := Real.log (2 * (K : ℝ) * (J : ℝ) / δ)
    1 - δ ≤ (trajMeasure (estIvweGaussianAlgorithm p c B N₀) (gaussianScoreEnv s σ)).real
      {h | ∀ (k : Fin K) (j : Fin J),
        (phaseOneStdDev h k j) ^ 2 /
            (1 + 2 * √(ε₀ / ((N₀ : ℝ) - 1)) + 2 * ε₀ / ((N₀ : ℝ) - 1)) ≤ (σ k j) ^ 2 ∧
          (σ k j) ^ 2 ≤
            (phaseOneStdDev h k j) ^ 2 / (1 - 2 * √(ε₀ / ((N₀ : ℝ) - 1)))} := by
  intro ε₀
  let P₁ : Measure (Fin (K * J * N₀) → ℝ) :=
    Measure.pi fun i : Fin (K * J * N₀) ↦
      obsKernel (gaussianScoreEnv s σ) (scheduledAction (K := K) (J := J) (fun _ _ ↦ N₀) i.1)
  let X : Fin K → Fin J → Fin N₀ → (Fin (K * J * N₀) → ℝ) → ℝ :=
    fun k j n x ↦ x (phaseOneIdx k j n)
  have hind : ∀ k j, iIndepFun (X k j) P₁ := fun k j ↦
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).precomp fun n₁ n₂ hn ↦
      congrArg Prod.snd (@phaseOne_idx_inj K J N₀ ((k, j), n₁) ((k, j), n₂) hn)
  have hlaw : ∀ k j n, HasLaw (X k j n) (gaussianScoreEnv s σ k j) P₁ := fun k j n ↦ by
    simpa [X, phaseOneIdx_val, scheduledAction_const_block] using
      (MeasureTheory.measurePreserving_eval (fun i : Fin (K * J * N₀) ↦
        obsKernel (gaussianScoreEnv s σ)
          (scheduledAction (K := K) (J := J) (fun _ _ ↦ N₀) i.1))
        (phaseOneIdx k j n)).hasLaw
  have hconc := gaussian_sample_variance_concentration s hδ hσ hind hlaw hN₀
  let A : ℝ := 1 + 2 * √(ε₀ / ((N₀ : ℝ) - 1)) + 2 * ε₀ / ((N₀ : ℝ) - 1)
  let B₀ : ℝ := 1 - 2 * √(ε₀ / ((N₀ : ℝ) - 1))
  let S : Set (Hist K J (K * J * N₀ + phaseTwoHorizon K c B N₀)) :=
    {h | ∀ (k : Fin K) (j : Fin J),
      (phaseOneStdDev h k j) ^ 2 / A ≤ (σ k j) ^ 2 ∧
        (σ k j) ^ 2 ≤ (phaseOneStdDev h k j) ^ 2 / B₀}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋂ k : Fin K, ⋂ j : Fin J,
      ({h | (phaseOneStdDev h k j) ^ 2 / A ≤ (σ k j) ^ 2} ∩
        {h | (σ k j) ^ 2 ≤ (phaseOneStdDev h k j) ^ 2 / B₀}) by
      ext h; simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq, S]]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun j ↦
      (measurableSet_le (((measurable_phaseOneStdDev k j).pow_const 2).div_const A)
        measurable_const).inter
      (measurableSet_le measurable_const
        (((measurable_phaseOneStdDev k j).pow_const 2).div_const B₀))
  let S₁ : Set (Hist K J (K * J * N₀)) :=
    {h₁ | ∀ (k : Fin K) (j : Fin J),
      (prefixPhaseOneStdDev le_rfl h₁ k j) ^ 2 / A ≤ (σ k j) ^ 2 ∧
        (σ k j) ^ 2 ≤ (prefixPhaseOneStdDev le_rfl h₁ k j) ^ 2 / B₀}
  have hS₁_meas : MeasurableSet S₁ := by
    rw [show S₁ = ⋂ k : Fin K, ⋂ j : Fin J,
      ({h₁ | (prefixPhaseOneStdDev le_rfl h₁ k j) ^ 2 / A ≤ (σ k j) ^ 2} ∩
        {h₁ | (σ k j) ^ 2 ≤ (prefixPhaseOneStdDev le_rfl h₁ k j) ^ 2 / B₀}) by
      ext h₁; simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq, S₁]]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun j ↦ ?_
    have hm : Measurable fun h₁ : Hist K J (K * J * N₀) ↦ prefixPhaseOneStdDev le_rfl h₁ k j :=
      (measurable_pi_apply j).comp ((measurable_pi_apply k).comp
        (measurable_prefixPhaseOneStdDev le_rfl))
    exact (measurableSet_le ((hm.pow_const 2).div_const A) measurable_const).inter
      (measurableSet_le measurable_const ((hm.pow_const 2).div_const B₀))
  have hpre : Function.uncurry (@joinHist K J (K * J * N₀) (phaseTwoHorizon K c B N₀)) ⁻¹' S =
      S₁ ×ˢ Set.univ := by
    ext ⟨h₁, h₂⟩
    simp only [mem_preimage, Function.uncurry, mem_prod, mem_univ, and_true, S, S₁, mem_ofPred_eq,
      phaseOneStdDev_joinHist]
  change 1 - δ ≤ (trajMeasure (estIvweGaussianAlgorithm p c B N₀) (gaussianScoreEnv s σ)).real S
  rw [trajMeasure_estIvweGaussianAlgorithm, map_measureReal_apply measurable_joinHist hS_meas, hpre,
    measureReal_def, Measure.compProd_apply_prod hS₁_meas MeasurableSet.univ]
  simp only [measure_univ, setLIntegral_one]
  rw [trajPrefixMeasure_ivweAlgorithm]
  have hemb₁ : Measurable fun (x : Fin (K * J * N₀) → ℝ) (i : Fin (K * J * N₀)) ↦
      (scheduledAction (K := K) (J := J) (fun _ _ ↦ N₀) i.1, x i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.prodMk (measurable_pi_apply i)
  rw [← measureReal_def, map_measureReal_apply hemb₁ hS₁_meas]
  have hset_eq : (fun (x : Fin (K * J * N₀) → ℝ) (i : Fin (K * J * N₀)) ↦
          (scheduledAction (K := K) (J := J) (fun _ _ ↦ N₀) i.1, x i)) ⁻¹' S₁ =
      {ω | ∀ (k : Fin K) (j : Fin J),
        (sampleSumSqDev (fun n ↦ X k j n ω) / ((N₀ : ℝ) - 1)) / A ≤ (σ k j) ^ 2 ∧
          (σ k j) ^ 2 ≤ (sampleSumSqDev (fun n ↦ X k j n ω) / ((N₀ : ℝ) - 1)) / B₀} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, S₁, prefixPhaseOneStdDev_apply]
    exact forall₂_congr fun k j ↦ by
      have hfn : (fun n : Fin N₀ ↦ x ⟨(k.1 * J + j.1) * N₀ + n.1, by
          have := (phaseOneIdx k j n).2; rw [phaseOneIdx_val] at this; exact this⟩) =
          fun n ↦ x (phaseOneIdx k j n) :=
        funext fun n ↦ congrArg x (Fin.ext (phaseOneIdx_val k j n).symm)
      have hd_nn : (0 : ℝ) ≤ (N₀ : ℝ) - 1 := by
        have : 0 < ε₀ := log_div_pos_of_Ioo (by norm_num) hδ
        linarith
      rw [hfn, Real.sq_sqrt (div_nonneg (sampleSumSqDev_nonneg _) hd_nn)]
  rw [hset_eq]; exact hconc

/-- **Counterexample for Lemma F.3**: at `K = 1, J = 1`,
`N₀ = 2`, `δ = 1/2`, `σ = 1`, `ε₀ = log 4 > 1`, the denominator `1 - 2 * √(ε₀ / (N₀ - 1))` is
strictly negative, so the right inequality `σ^2 ≤ σ̂^2 / (1 - 2 * √(ε₀ / (N₀ - 1)))` fails
everywhere and the event in Lemma F.3 has probability `0 < 1 - δ = 1/2`. -/
theorem gaussian_variance_counterexample_small_N0 :
    let K : ℕ := 1
    let J : ℕ := 1
    let N₀ : ℕ := 2
    let δ : ℝ := 1 / 2
    let ε₀ : ℝ := Real.log (2 * (K : ℝ) * (J : ℝ) / δ)
    let s : Fin K → ℝ := fun _ ↦ 0
    let σ : Fin K → Fin J → ℝ := fun _ _ ↦ 1
    let P : Measure (Fin N₀ → ℝ) := Measure.pi fun _ : Fin N₀ ↦ gaussianScoreEnv s σ 0 0
    let X : Fin K → Fin J → Fin N₀ → (Fin N₀ → ℝ) → ℝ := fun _ _ n ω ↦ ω n
    δ ∈ Ioo 0 1 ∧ (∀ k j, 0 < σ k j) ∧ (∀ k j, iIndepFun (X k j) P) ∧
      (∀ k j n, HasLaw (X k j n) (gaussianScoreEnv s σ k j) P) ∧
      P.real {ω | ∀ (k : Fin K) (j : Fin J),
        (sampleSumSqDev (fun n ↦ X k j n ω) / ((N₀ : ℝ) - 1)) /
            (1 + 2 * √(ε₀ / ((N₀ : ℝ) - 1)) + 2 * ε₀ / ((N₀ : ℝ) - 1)) ≤ (σ k j) ^ 2 ∧
          (σ k j) ^ 2 ≤
            (sampleSumSqDev (fun n ↦ X k j n ω) / ((N₀ : ℝ) - 1)) /
              (1 - 2 * √(ε₀ / ((N₀ : ℝ) - 1)))} < 1 - δ := by
  intro K J N₀ δ ε₀ s σ P X
  have hlog4 : 1 < ε₀ := by
    rw [show ε₀ = Real.log 4 by norm_num [ε₀, K, J, δ], Real.lt_log_iff_exp_lt (by norm_num)]
    exact lt_trans Real.exp_one_lt_three (by norm_num)
  have hden_neg : 1 - 2 * √(ε₀ / ((N₀ : ℝ) - 1)) < 0 := by
    rw [show ε₀ / ((N₀ : ℝ) - 1) = ε₀ by norm_num [N₀]]
    have hsq : 1 < √ε₀ := by rw [Real.lt_sqrt zero_le_one]; linarith
    linarith
  have hemp : {ω : Fin N₀ → ℝ | ∀ (k : Fin K) (j : Fin J),
      (sampleSumSqDev (fun n ↦ X k j n ω) / ((N₀ : ℝ) - 1)) /
          (1 + 2 * √(ε₀ / ((N₀ : ℝ) - 1)) + 2 * ε₀ / ((N₀ : ℝ) - 1)) ≤ (σ k j) ^ 2 ∧
        (σ k j) ^ 2 ≤
          (sampleSumSqDev (fun n ↦ X k j n ω) / ((N₀ : ℝ) - 1)) /
            (1 - 2 * √(ε₀ / ((N₀ : ℝ) - 1)))} = ∅ := by
    refine eq_empty_of_forall_notMem fun ω hω ↦ ?_
    have h2 := (hω 0 0).2
    have hnonpos := div_nonpos_of_nonneg_of_nonpos
      (div_nonneg (sampleSumSqDev_nonneg (fun n ↦ X 0 0 n ω))
        (by norm_num [N₀] : (0 : ℝ) ≤ (N₀ : ℝ) - 1)) hden_neg.le
    have h1 : (σ 0 0) ^ 2 = 1 := by simp [σ]
    linarith
  refine ⟨by norm_num [δ], fun _ _ ↦ by norm_num [σ], fun _ _ ↦ ?_, fun k j n ↦ ?_, ?_⟩
  · exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  · fin_cases k; fin_cases j
    exact (MeasureTheory.measurePreserving_eval
      (fun _ : Fin N₀ ↦ gaussianScoreEnv s σ 0 0) n).hasLaw
  · rw [hemp]; norm_num [δ]

end Papers.arxiv_2605_23362
