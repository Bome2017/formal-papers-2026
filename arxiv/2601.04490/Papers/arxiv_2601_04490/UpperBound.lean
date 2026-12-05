module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen Petrosyan, "A Weighted Kolmogorov
   Metric under Sub-Cubic Moments: Admissible Parameters and an Obstruction", arXiv:2601.04490
   (v2), https://arxiv.org/abs/2601.04490. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04490.Defs
public import Papers.arxiv_2601_04490.MetricAndWeights
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance

import Papers.arxiv_2601_04490.TruncationAndMoments
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.KatzPetrov
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Bikelis
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Classical Upper Bounds, Tail-Region Constant Decay, and Finite-Sample Perturbation

This module formalizes the classical upper-bound results, tail-region constant suppression, and
finite-sample single-observation perturbation inequality of `esson_born.tex`
(`arXiv:2601.04490v2`) inside `namespace Papers.arxiv_2601_04490`, strictly under
standard Lean axioms:
* The non-uniform Bikelis `(2 + δ)`-moment Berry–Esseen bound (`thm_upper_nonuniform`), the
  uniform Katz–Petrov weighted Kolmogorov bound (`thm_upper_uniform_katzPetrov`,
  `thm_upper_uniform`), and the combined upper bound (`thm_upper`).
* The tail-region weighted discrepancy decay `O(n ^ (-δ / 2) * T ^ (-(2 + δ + q)))` on
  `{|t| > T}` (`rem_constants_tail_pointwise`, `rem_constants_tail_sSup`).
* The finite-sample single-observation perturbation bound `O(w_q(x₀) / n)` for empirical
  cumulative distribution functions under the absolute-value exhaustion
  (`single_observation_perturbation_weighted_dist`, `single_observation_perturbation_weighted`).
* An active heavy-tailed Pareto `(1, 5 / 2)` witness at `δ = 1 / 4`, `h = abs`, `q = 6 / 5`
  exhibiting finite `(9 / 4)`-th moment, infinite third moment, and both bounds of `thm_upper`
  (`exists_thm_upper_pareto_witness`).

## Main declarations

* `Papers.arxiv_2601_04490.thm_upper_nonuniform`,
  `Papers.arxiv_2601_04490.thm_upper_uniform_katzPetrov`,
  `Papers.arxiv_2601_04490.thm_upper_uniform`,
  `Papers.arxiv_2601_04490.thm_upper`.
* `Papers.arxiv_2601_04490.rem_constants_tail_pointwise`,
  `Papers.arxiv_2601_04490.rem_constants_tail_sSup`.
* `Papers.arxiv_2601_04490.single_observation_perturbation_weighted_dist`,
  `Papers.arxiv_2601_04490.single_observation_perturbation_weighted`.
* `Papers.arxiv_2601_04490.exists_thm_upper_pareto_witness`.

## Source correspondence

Staged source: `esson_born.tex` (`arXiv:2601.04490v2`).
* Theorem 3.1 (`\label{thm:upper}`, `esson_born.tex:229-245`): `thm_upper_nonuniform`,
  `thm_upper_uniform_katzPetrov`, `thm_upper_uniform`, `thm_upper`, and
  `exists_thm_upper_pareto_witness`.
* Remark 3.8 (`\label{rem:constants}`, `esson_born.tex:405-414`): `rem_constants_tail_pointwise`,
  `rem_constants_tail_sSup`.
* Section 6 (`\label{sec:practice}`, `esson_born.tex:550-553`):
  `single_observation_perturbation_weighted_dist`, `single_observation_perturbation_weighted`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2601_04490

/-! ### 1. Moment Shift and Distribution-Function Bridge Helpers -/

private lemma rpow_add_le_two_rpow_mul_add {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hm_nn : 0 ≤ max a b := le_max_of_le_left ha
  have hpow : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha p]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb p]
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) hmax hp
    _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two hm_nn
    _ ≤ 2 ^ p * (a ^ p + b ^ p) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg zero_le_two p)

private lemma integrable_abs_add_const_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} {p : ℝ} (hp : 0 ≤ p) (hf : AEMeasurable f P)
    (hint : Integrable (fun ω ↦ |f ω| ^ p) P) (c : ℝ) :
    Integrable (fun ω ↦ |f ω + c| ^ p) P := by
  have haesm : AEStronglyMeasurable (fun ω ↦ |f ω + c| ^ p) P :=
    (((continuous_abs.comp (continuous_id.add continuous_const)).rpow_const
      (fun _ ↦ Or.inr hp)).measurable.comp_aemeasurable hf).aestronglyMeasurable
  refine ((hint.add (integrable_const (|c| ^ p))).const_mul (2 ^ p)).mono' haesm
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  calc |f ω + c| ^ p ≤ (|f ω| + |c|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (f ω) c) hp
    _ ≤ 2 ^ p * (|f ω| ^ p + |c| ^ p) :=
        rpow_add_le_two_rpow_mul_add (abs_nonneg _) (abs_nonneg _) hp

private lemma integrable_abs_rpow_of_subCubic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {δ : ℝ} (hsub : HasSubCubicMoment X P δ) :
    Integrable (fun ω ↦ |X ω| ^ (2 + δ)) P := by
  obtain ⟨hδ0, _, hX, hint, _⟩ := hasSubCubicMoment_iff.mp hsub
  have h := integrable_abs_add_const_rpow (by linarith : (0 : ℝ) ≤ 2 + δ) (hX.sub_const P[X]) hint
    P[X]
  exact h.congr (ae_of_all _ fun ω ↦ by simp only [sub_add_cancel])

private lemma aemeasurable_stdPartialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P) (n : ℕ) :
    AEMeasurable (stdPartialSum X P n) P := by
  rw [stdPartialSum_def]
  exact (Finset.aemeasurable_fun_sum (Finset.range n) fun j _ ↦
    (hident j).aemeasurable_fst.sub_const P[X 0]).const_mul _

private lemma cdf_map_stdPartialSum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P) (n : ℕ) (t : ℝ) :
    cdf (P.map (stdPartialSum X P n)) t =
      P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ t} := by
  have hae : AEMeasurable (stdPartialSum X P n) P := aemeasurable_stdPartialSum hident n
  have : IsProbabilityMeasure (P.map (stdPartialSum X P n)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  rw [cdf_eq_real, Measure.real_def, Measure.map_apply_of_aemeasurable hae measurableSet_Iic,
    ← Measure.real_def]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, stdPartialSum_apply]

/-! ### 2. Classical Uniform and Non-Uniform Berry–Esseen Upper Bounds -/

/-- Non-uniform Berry–Esseen upper bound for standardized partial sums of i.i.d. random variables
under a finite `(2 + δ)`-th central moment (`0 < δ ≤ 1`), derived from Bikelis's inequality. -/
theorem thm_upper_nonuniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {δ : ℝ} {n : ℕ}
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hsub : HasSubCubicMoment (X 0) P δ) (hn : 1 ≤ n) (t : ℝ) :
    |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t| ≤
      1000000 * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) /
        (√Var[X 0; P] ^ (2 + δ) * (n : ℝ) ^ (δ / 2) * (1 + |t|) ^ (2 + δ)) := by
  obtain ⟨hδ0, hδ1, _, _, hvar⟩ := hasSubCubicMoment_iff.mp hsub
  have hint : Integrable (fun ω ↦ |X 0 ω| ^ (2 + δ)) P := integrable_abs_rpow_of_subCubic hsub
  rw [cdf_map_stdPartialSum_eq hident n t]
  exact ProbabilityTheory.abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_nonuniform
    hδ0 hδ1 hind hident hint hvar hn t

/-- Uniform weighted Kolmogorov upper bound for standardized partial sums of i.i.d. random
variables under a finite `(2 + δ)`-th central moment and a regular exhaustion, with the explicit
Katz–Petrov constant `96`. -/
theorem thm_upper_uniform_katzPetrov
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {h : ℝ → ℝ} {c₁ c₂ t₀ δ q : ℝ} {n : ℕ}
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hsub : HasSubCubicMoment (X 0) P δ) (hh : IsRegularExhaustion h c₁ c₂ t₀)
    (hq : 0 ≤ q) (hn : 1 ≤ n) :
    weightedKolmogorovMeasureDist h q (P.map (stdPartialSum X P n)) (gaussianReal 0 1) ≤
        sSup (Set.range fun t : ℝ ↦
          |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t|) ∧
      sSup (Set.range fun t : ℝ ↦
        |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t|) ≤
        96 * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) /
          (√Var[X 0; P] ^ (2 + δ) * (n : ℝ) ^ (δ / 2)) := by
  obtain ⟨hδ0, hδ1, _, _, hvar⟩ := hasSubCubicMoment_iff.mp hsub
  obtain ⟨_, hh_nn, _, _, _, _, _⟩ := isRegularExhaustion_iff.mp hh
  have hint : Integrable (fun ω ↦ |X 0 ω| ^ (2 + δ)) P := integrable_abs_rpow_of_subCubic hsub
  refine ⟨weightedKolmogorovMeasureDist_le_sSup_abs_cdf_sub hh_nn hq _ _, ?_⟩
  have hfun : (fun t : ℝ ↦ |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t|) =
      fun t : ℝ ↦ |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ t} - cdf (gaussianReal 0 1) t| :=
    funext fun t ↦ by rw [cdf_map_stdPartialSum_eq hident n t]
  rw [hfun]
  exact ProbabilityTheory.sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_rpow
    hδ0 hδ1 hind hident hint hvar hn

/-- Uniform weighted Kolmogorov upper bound for standardized partial sums of i.i.d. random
variables under a finite `(2 + δ)`-th central moment and a regular exhaustion, using the common
absolute constant `1000000`. -/
theorem thm_upper_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {h : ℝ → ℝ} {c₁ c₂ t₀ δ q : ℝ} {n : ℕ}
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hsub : HasSubCubicMoment (X 0) P δ) (hh : IsRegularExhaustion h c₁ c₂ t₀)
    (hq : 0 ≤ q) (hn : 1 ≤ n) :
    weightedKolmogorovMeasureDist h q (P.map (stdPartialSum X P n)) (gaussianReal 0 1) ≤
        sSup (Set.range fun t : ℝ ↦
          |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t|) ∧
      sSup (Set.range fun t : ℝ ↦
        |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t|) ≤
        1000000 * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) /
          (√Var[X 0; P] ^ (2 + δ) * (n : ℝ) ^ (δ / 2)) := by
  obtain ⟨h1, h2⟩ := thm_upper_uniform_katzPetrov hind hident hsub hh hq hn
  obtain ⟨hδ0, _, _, _, hvar⟩ := hasSubCubicMoment_iff.mp hsub
  have hM_nn : 0 ≤ ∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hden_pos : 0 < √Var[X 0; P] ^ (2 + δ) * (n : ℝ) ^ (δ / 2) :=
    mul_pos (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hvar) _)
      (Real.rpow_pos_of_pos (by exact_mod_cast (Nat.succ_le_iff.mp hn)) _)
  refine ⟨h1, h2.trans ?_⟩
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) hM_nn) hden_pos.le

/-- Combined uniform Katz–Petrov and non-uniform Bikelis upper bound for standardized i.i.d.
partial sums under a finite `(2 + δ)`-th central moment and a regular exhaustion. -/
theorem thm_upper
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {h : ℝ → ℝ} {c₁ c₂ t₀ δ q : ℝ} {n : ℕ}
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hsub : HasSubCubicMoment (X 0) P δ) (hh : IsRegularExhaustion h c₁ c₂ t₀)
    (hq : 0 ≤ q) (hn : 1 ≤ n) :
    (weightedKolmogorovMeasureDist h q (P.map (stdPartialSum X P n)) (gaussianReal 0 1) ≤
        sSup (Set.range fun t : ℝ ↦
          |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t|) ∧
      sSup (Set.range fun t : ℝ ↦
        |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t|) ≤
        1000000 * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) /
          (√Var[X 0; P] ^ (2 + δ) * (n : ℝ) ^ (δ / 2))) ∧
      ∀ t : ℝ,
        |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t| ≤
          1000000 * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) /
            (√Var[X 0; P] ^ (2 + δ) * (n : ℝ) ^ (δ / 2) * (1 + |t|) ^ (2 + δ)) :=
  ⟨thm_upper_uniform hind hident hsub hh hq hn,
    fun t ↦ thm_upper_nonuniform hind hident hsub hn t⟩

/-! ### 3. Tail-Region Suppression by the Exhaustion Weight -/

/-- Pointwise tail-region decay: on `{t | T < |t|}` with `0 < T` and `t₀ ≤ T`, the weighted
discrepancy `w_q(t) * |F_n(t) - Φ(t)|` decays at rate `n ^ (-δ / 2) * T ^ (-(2 + δ + q))`. -/
theorem rem_constants_tail_pointwise
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {h : ℝ → ℝ} {c₁ c₂ t₀ δ q T t : ℝ} {n : ℕ}
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hsub : HasSubCubicMoment (X 0) P δ) (hh : IsRegularExhaustion h c₁ c₂ t₀)
    (hq : 0 ≤ q) (hn : 1 ≤ n) (hT0 : 0 < T) (ht₀T : t₀ ≤ T) (htT : T < |t|) :
    exhaustionWeight h q t *
        |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t| ≤
      (1000000 * (min 1 c₁) ^ (-q) * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) /
        √Var[X 0; P] ^ (2 + δ)) * (n : ℝ) ^ (-(δ / 2)) * T ^ (-(2 + δ + q)) := by
  obtain ⟨hδ0, _, _, _, hvar⟩ := hasSubCubicMoment_iff.mp hsub
  obtain ⟨_, _, _, hc₁, _, _, hh_bd⟩ := isRegularExhaustion_iff.mp hh
  have hm_pos : 0 < min 1 c₁ := lt_min one_pos hc₁
  have h1t_pos : 0 < 1 + |t| := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have hbase_le : min 1 c₁ * (1 + |t|) ≤ 1 + h t := by
    have hht : c₁ * |t| ≤ h t := (hh_bd t (ht₀T.trans htT.le)).1
    have h1 : min 1 c₁ ≤ 1 := min_le_left 1 c₁
    have h2 : min 1 c₁ * |t| ≤ c₁ * |t| :=
      mul_le_mul_of_nonneg_right (min_le_right 1 c₁) (abs_nonneg t)
    linarith
  have hw_le : exhaustionWeight h q t ≤ (min 1 c₁) ^ (-q) * (1 + |t|) ^ (-q) := by
    rw [exhaustionWeight_apply, ← Real.mul_rpow hm_pos.le h1t_pos.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hm_pos h1t_pos) hbase_le (neg_nonpos.mpr hq)
  have hnonu := thm_upper_nonuniform hind hident hsub hn t
  have hM_nn : 0 ≤ ∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hσ_pos : 0 < √Var[X 0; P] ^ (2 + δ) := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hvar) _
  have hcoeff_nn : 0 ≤ (1000000 * (min 1 c₁) ^ (-q) * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) /
      √Var[X 0; P] ^ (2 + δ)) * (n : ℝ) ^ (-(δ / 2)) := by
    refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Real.rpow_nonneg hm_pos.le _)) hM_nn) hσ_pos.le) (Real.rpow_nonneg hn_pos.le _)
  have htail_rpow : (1 + |t|) ^ (-(2 + δ + q)) ≤ T ^ (-(2 + δ + q)) :=
    Real.rpow_le_rpow_of_nonpos hT0 (by linarith) (by linarith)
  have hstep1 : exhaustionWeight h q t *
        |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t| ≤
      ((min 1 c₁) ^ (-q) * (1 + |t|) ^ (-q)) *
        (1000000 * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) /
          (√Var[X 0; P] ^ (2 + δ) * (n : ℝ) ^ (δ / 2) * (1 + |t|) ^ (2 + δ))) :=
    mul_le_mul hw_le hnonu (abs_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg h1t_pos.le _))
  have halg : ((min 1 c₁) ^ (-q) * (1 + |t|) ^ (-q)) *
        (1000000 * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) /
          (√Var[X 0; P] ^ (2 + δ) * (n : ℝ) ^ (δ / 2) * (1 + |t|) ^ (2 + δ))) =
      (1000000 * (min 1 c₁) ^ (-q) * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) /
        √Var[X 0; P] ^ (2 + δ)) * (n : ℝ) ^ (-(δ / 2)) * (1 + |t|) ^ (-(2 + δ + q)) := by
    have h1 : (1 + |t|) ^ (-q) * ((1 + |t|) ^ (2 + δ))⁻¹ = (1 + |t|) ^ (-(2 + δ + q)) := by
      rw [← Real.rpow_neg h1t_pos.le, ← Real.rpow_add h1t_pos]
      congr 1; ring
    rw [Real.rpow_neg hn_pos.le, ← h1]
    ring
  calc exhaustionWeight h q t *
          |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t|
      ≤ (1000000 * (min 1 c₁) ^ (-q) * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) /
          √Var[X 0; P] ^ (2 + δ)) * (n : ℝ) ^ (-(δ / 2)) * (1 + |t|) ^ (-(2 + δ + q)) :=
        hstep1.trans_eq halg
    _ ≤ (1000000 * (min 1 c₁) ^ (-q) * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) /
          √Var[X 0; P] ^ (2 + δ)) * (n : ℝ) ^ (-(δ / 2)) * T ^ (-(2 + δ + q)) :=
        mul_le_mul_of_nonneg_left htail_rpow hcoeff_nn

/-- Supremum tail-region decay: the supremum of `w_q(t) * |F_n(t) - Φ(t)|` over `{t | T < |t|}`
is bounded by `C * n ^ (-δ / 2) * T ^ (-(2 + δ + q))` for all `T ≥ max(t₀, 0)` with `0 < T`. -/
theorem rem_constants_tail_sSup
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {h : ℝ → ℝ} {c₁ c₂ t₀ δ q T : ℝ} {n : ℕ}
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hsub : HasSubCubicMoment (X 0) P δ) (hh : IsRegularExhaustion h c₁ c₂ t₀)
    (hq : 0 ≤ q) (hn : 1 ≤ n) (hT0 : 0 < T) (ht₀T : t₀ ≤ T) :
    sSup (Set.range fun t : {t : ℝ // T < |t|} ↦
        exhaustionWeight h q t.1 *
          |cdf (P.map (stdPartialSum X P n)) t.1 - cdf (gaussianReal 0 1) t.1|) ≤
      (1000000 * (min 1 c₁) ^ (-q) * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) /
        √Var[X 0; P] ^ (2 + δ)) * (n : ℝ) ^ (-(δ / 2)) * T ^ (-(2 + δ + q)) := by
  have hne : (Set.range fun t : {t : ℝ // T < |t|} ↦
      exhaustionWeight h q t.1 *
        |cdf (P.map (stdPartialSum X P n)) t.1 - cdf (gaussianReal 0 1) t.1|).Nonempty := by
    have hT1 : T < |T + 1| := by rw [abs_of_pos (by linarith)]; linarith
    exact ⟨_, ⟨⟨T + 1, hT1⟩, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  exact rem_constants_tail_pointwise hind hident hsub hh hq hn hT0 ht₀T ht

/-! ### 4. Finite-Sample Single-Observation Perturbation Bound -/

private lemma empCdf_nonneg {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0 := by
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs <;> norm_num

private lemma empCdf_le_one {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (t : ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (if x i ≤ t then (1 : ℝ) else 0) ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have hsum : ∑ i : Fin n, (if x i ≤ t then (1 : ℝ) else 0) ≤ (n : ℝ) := by
    calc ∑ i : Fin n, (if x i ≤ t then (1 : ℝ) else 0)
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
      _ = (n : ℝ) := by simp
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, (if x i ≤ t then (1 : ℝ) else 0)
      ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    _ = 1 := inv_mul_cancel₀ hn_pos.ne'

/-- Perturbing a single observation `i₀` in an `n`-point sample while keeping both values at least
`x₀ ≥ 0` changes the empirical CDF by at most `w_q(x₀) / n` in the weighted Kolmogorov metric
with exhaustion `abs`. -/
theorem single_observation_perturbation_weighted_dist
    {n : ℕ} (hn : 1 ≤ n) {x y : Fin n → ℝ} {i₀ : Fin n}
    (hdiff : ∀ i : Fin n, i ≠ i₀ → x i = y i)
    {x₀ q : ℝ} (hx₀ : 0 ≤ x₀) (hmin : x₀ ≤ min (x i₀) (y i₀)) (hq : 0 ≤ q) :
    weightedKolmogorovDist abs q
      (fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0)
      (fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, if y i ≤ t then (1 : ℝ) else 0) ≤
      exhaustionWeight abs q x₀ / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  rw [weightedKolmogorovDist_le_iff abs_nonneg hq (empCdf_nonneg x) (empCdf_le_one hn x)
    (empCdf_nonneg y) (empCdf_le_one hn y)]
  intro t
  have hsub_eq :
      ((n : ℝ)⁻¹ * ∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0) -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, if y i ≤ t then (1 : ℝ) else 0) =
      (n : ℝ)⁻¹ * ((if x i₀ ≤ t then (1 : ℝ) else 0) - (if y i₀ ≤ t then (1 : ℝ) else 0)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_eq_single i₀
      (fun i _ hi ↦ by rw [hdiff i hi, sub_self])
      (fun hnot ↦ absurd (Finset.mem_univ i₀) hnot)
  rw [hsub_eq]
  rcases lt_or_ge t x₀ with hlt | hge
  · have hx_not : ¬ x i₀ ≤ t := by linarith [hmin.trans (min_le_left _ _)]
    have hy_not : ¬ y i₀ ≤ t := by linarith [hmin.trans (min_le_right _ _)]
    simp only [hx_not, hy_not, ↓reduceIte, sub_self, mul_zero, abs_zero]
    exact div_nonneg (exhaustionWeight_pos (abs_nonneg x₀) q).le hn_pos.le
  · have hw_le : exhaustionWeight abs q t ≤ exhaustionWeight abs q x₀ := by
      rw [exhaustionWeight_apply, exhaustionWeight_apply]
      have habs : |x₀| ≤ |t| := by rw [abs_of_nonneg hx₀, abs_of_nonneg (hx₀.trans hge)]; exact hge
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hq)
    have h1_le : |(if x i₀ ≤ t then (1 : ℝ) else 0) - (if y i₀ ≤ t then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    have hdiff_le : |(n : ℝ)⁻¹ *
        ((if x i₀ ≤ t then (1 : ℝ) else 0) - (if y i₀ ≤ t then (1 : ℝ) else 0))| ≤ (n : ℝ)⁻¹ := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      exact (mul_le_mul_of_nonneg_left h1_le (inv_nonneg.mpr hn_pos.le)).trans_eq (mul_one _)
    calc exhaustionWeight abs q t * |(n : ℝ)⁻¹ *
            ((if x i₀ ≤ t then (1 : ℝ) else 0) - (if y i₀ ≤ t then (1 : ℝ) else 0))|
        ≤ exhaustionWeight abs q x₀ * (n : ℝ)⁻¹ :=
          mul_le_mul hw_le hdiff_le (abs_nonneg _) (exhaustionWeight_pos (abs_nonneg x₀) q).le
      _ = exhaustionWeight abs q x₀ / (n : ℝ) := (div_eq_mul_inv _ _).symm

/-- Finite-sample sensitivity of the weighted Kolmogorov diagnostic against any `[0, 1]`-valued
reference distribution function `G`: moving a single observation `i₀` within `[x₀, ∞)` (`x₀ ≥ 0`)
perturbs `d_{K,|·|,q}(F_n, G)` by at most `w_q(x₀) / n`. -/
theorem single_observation_perturbation_weighted
    {n : ℕ} (hn : 1 ≤ n) {x y : Fin n → ℝ} {i₀ : Fin n}
    (hdiff : ∀ i : Fin n, i ≠ i₀ → x i = y i)
    {x₀ q : ℝ} (hx₀ : 0 ≤ x₀) (hmin : x₀ ≤ min (x i₀) (y i₀)) (hq : 0 ≤ q)
    {G : ℝ → ℝ} (hG0 : ∀ t : ℝ, 0 ≤ G t) (hG1 : ∀ t : ℝ, G t ≤ 1) :
    |weightedKolmogorovDist abs q
        (fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0) G -
      weightedKolmogorovDist abs q
        (fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, if y i ≤ t then (1 : ℝ) else 0) G| ≤
      exhaustionWeight abs q x₀ / (n : ℝ) := by
  let Fx : ℝ → ℝ := fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0
  let Fy : ℝ → ℝ := fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, if y i ≤ t then (1 : ℝ) else 0
  have hxy : weightedKolmogorovDist abs q Fx Fy ≤ exhaustionWeight abs q x₀ / (n : ℝ) :=
    single_observation_perturbation_weighted_dist hn hdiff hx₀ hmin hq
  have htri1 : weightedKolmogorovDist abs q Fx G ≤
      weightedKolmogorovDist abs q Fx Fy + weightedKolmogorovDist abs q Fy G :=
    weightedKolmogorovDist_triangle abs_nonneg hq
      (empCdf_nonneg x) (empCdf_le_one hn x) (empCdf_nonneg y) (empCdf_le_one hn y) hG0 hG1
  have htri2 : weightedKolmogorovDist abs q Fy G ≤
      weightedKolmogorovDist abs q Fy Fx + weightedKolmogorovDist abs q Fx G :=
    weightedKolmogorovDist_triangle abs_nonneg hq
      (empCdf_nonneg y) (empCdf_le_one hn y) (empCdf_nonneg x) (empCdf_le_one hn x) hG0 hG1
  rw [weightedKolmogorovDist_comm abs q Fy Fx] at htri2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-! ### 5. Active Heavy-Tailed Pareto Non-Vacuity Witness -/

/-- Active non-vacuity witness on the i.i.d. Pareto `(1, 5 / 2)` product space at `δ = 1 / 4`,
`h = abs`, and `q = 6 / 5`: the coordinate projections satisfy `HasSubCubicMoment` while failing
third-moment integrability (`¬ Integrable (fun ω ↦ |X 0 ω| ^ 3) P`), and satisfy both the uniform
and non-uniform conclusions of `thm_upper` for every `n ≥ 1`. -/
theorem exists_thm_upper_pareto_witness :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ paretoMeasure 1 (5 / 2)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
    IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
      HasSubCubicMoment (X 0) P (1 / 4) ∧
      ¬ Integrable (fun ω ↦ |X 0 ω| ^ 3) P ∧
      IsRegularExhaustion abs 1 1 0 ∧
      ∀ n : ℕ, 1 ≤ n →
        (weightedKolmogorovMeasureDist abs (6 / 5)
            (P.map (stdPartialSum X P n)) (gaussianReal 0 1) ≤
            sSup (Set.range fun t : ℝ ↦
              |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t|) ∧
          sSup (Set.range fun t : ℝ ↦
            |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t|) ≤
            1000000 * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + (1 / 4 : ℝ)) ∂P) /
              (√Var[X 0; P] ^ (2 + (1 / 4 : ℝ)) * (n : ℝ) ^ ((1 / 4 : ℝ) / 2))) ∧
        ∀ t : ℝ,
          |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t| ≤
            1000000 * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + (1 / 4 : ℝ)) ∂P) /
              (√Var[X 0; P] ^ (2 + (1 / 4 : ℝ)) * (n : ℝ) ^ ((1 / 4 : ℝ) / 2) *
                (1 + |t|) ^ (2 + (1 / 4 : ℝ))) := by
  dsimp only
  let ρ : Measure ℝ := paretoMeasure 1 (5 / 2)
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hmp (j : ℕ) : MeasurePreserving (X j) P ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hident (j : ℕ) : IdentDistrib (X j) (X 0) P P :=
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmp j).map_eq.trans (hmp 0).map_eq.symm⟩
  have hae_pos : ∀ᵐ u : ℝ ∂ρ, 0 ≤ u :=
    (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 (5 / 2)).mono fun _ hu ↦ zero_le_one.trans hu
  have hint_ρ : Integrable (fun u : ℝ ↦ |u| ^ (2 + (1 / 4 : ℝ))) ρ :=
    ((TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one (by norm_num)
      (2 + (1 / 4 : ℝ))).mpr (by norm_num)).congr
      (hae_pos.mono fun u hu ↦ by dsimp only; rw [abs_of_nonneg hu])
  have hint_raw : Integrable (fun ω ↦ |X 0 ω| ^ (2 + (1 / 4 : ℝ))) P :=
    (integrable_map_measure
      ((continuous_abs.rpow_const (fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 2 + 1 / 4))).measurable
        ).aestronglyMeasurable (measurable_pi_apply 0).aemeasurable).mp
      ((hmp 0).map_eq ▸ hint_ρ)
  have hint_cent : Integrable (fun ω ↦ |X 0 ω - P[X 0]| ^ (2 + (1 / 4 : ℝ))) P := by
    have h := integrable_abs_add_const_rpow (by norm_num : (0 : ℝ) ≤ 2 + 1 / 4)
      (measurable_pi_apply 0).aemeasurable hint_raw (-P[X 0])
    exact h.congr (ae_of_all _ fun ω ↦ by simp only [sub_eq_add_neg])
  have hvar_pos : 0 < Var[X 0; P] := by
    have hvar_eq : Var[X 0; P] = 20 / 9 := by
      rw [IdentDistrib.variance_eq ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id,
        (hmp 0).map_eq.trans Measure.map_id.symm⟩,
        TauCeti.Probability.variance_id_paretoMeasure zero_lt_one (by norm_num)]
      norm_num
    linarith
  have hsub : HasSubCubicMoment (X 0) P (1 / 4) :=
    hasSubCubicMoment_iff.mpr
      ⟨by norm_num, by norm_num, (measurable_pi_apply 0).aemeasurable, hint_cent, hvar_pos⟩
  have hnot_int3 : ¬ Integrable (fun ω ↦ |X 0 ω| ^ 3) P := fun h3 ↦ by
    have h3_ρ : Integrable (fun u : ℝ ↦ |u| ^ 3) ρ :=
      (hmp 0).map_eq ▸ (integrable_map_measure
        (continuous_abs.pow 3).measurable.aestronglyMeasurable
        (measurable_pi_apply 0).aemeasurable).mpr h3
    have hlt := (TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one (by norm_num)
      3).mp (h3_ρ.congr (hae_pos.mono fun u hu ↦ by
        dsimp only; rw [abs_of_nonneg hu, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]))
    norm_num at hlt
  exact ⟨inferInstance, hind, hident, hsub, hnot_int3, isRegularExhaustion_abs_zero,
    fun n hn ↦ thm_upper hind hident hsub isRegularExhaustion_abs_zero (by norm_num) hn⟩

end Papers.arxiv_2601_04490
