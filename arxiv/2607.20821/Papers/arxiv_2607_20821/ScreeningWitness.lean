module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Rezapour, Vahed Maroufy,
   "Ball-Codifference Screening for Heavy-Tailed Predictors", arXiv:2607.20821 (v1),
   https://arxiv.org/abs/2607.20821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20821.SureScreening

import TauCeti.Probability.Moments.Pi

/-!
# Non-Vacuous Two-Predictor Witness for `BCodifCor-SIS` Sure Screening

Constructs an explicit two-predictor joint law `screeningWitnessLaw` on `(Fin 2 → ℝ) × ℝ` with
active predictor `0` (`X₀ = Y ~ ½ δ_{π/2} + ½ δ_{-π/2}`, `ballCodiffSq = 1 / 32`) and inactive
predictor `1` (`X₁ ⊥ Y`, `ballCodiffSq = 0`), and proves that i.i.d. sampling of size
`m n = (n + 1) ^ 4` under `arXiv:2607.20821v1` satisfies all hypotheses of
`Papers.arxiv_2607_20821.tendsto_measureReal_topSelectedSet_sure_screening` jointly.

## Main declarations

* `Papers.arxiv_2607_20821.halfPiTwoMeasure`, `Papers.arxiv_2607_20821.screeningWitnessLaw`:
  symmetric two-point marginal law and two-predictor witness distribution.
* `Papers.arxiv_2607_20821.ballCodiffSq_screeningWitnessLaw_zero`,
  `Papers.arxiv_2607_20821.ballCodiffSq_screeningWitnessLaw_one`,
  `Papers.arxiv_2607_20821.activePredictors_screeningWitnessLaw`: exact population scores and
  active set `{0}`.
* `Papers.arxiv_2607_20821.exists_ballCodiffSq_sureScreening_witness`: joint non-vacuity witness
  for `tendsto_measureReal_topSelectedSet_sure_screening`.

## Source correspondence

* `ball_codifference.tex`: Subsection `\label{sec:sis}` and Theorem
  `\label{thm:sure_screening}` (non-vacuity verification).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2607_20821

section Witness

/-- Marginal symmetric two-point probability measure `½ δ_{π/2} + ½ δ_{-π/2}` on `ℝ`. -/
def halfPiTwoMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (Real.pi / 2) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (-(Real.pi / 2))

lemma halfPiTwoMeasure_def :
    halfPiTwoMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (Real.pi / 2) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (-(Real.pi / 2)) := rfl

instance isProbabilityMeasure_halfPiTwoMeasure : IsProbabilityMeasure halfPiTwoMeasure := by
  refine ⟨?_⟩
  simp only [halfPiTwoMeasure_def, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

/-- Two-predictor joint law on `(Fin 2 → ℝ) × ℝ` where `X₀ = Y ~ halfPiTwoMeasure` (`0 ∈ A`)
and `X₁ ~ halfPiTwoMeasure` is independent of `Y` (`1 ∉ A`). -/
def screeningWitnessLaw : Measure ((Fin 2 → ℝ) × ℝ) :=
  (halfPiTwoMeasure.prod halfPiTwoMeasure).map fun p : ℝ × ℝ ↦ (![p.1, p.2], p.1)

lemma screeningWitnessLaw_def :
    screeningWitnessLaw =
      (halfPiTwoMeasure.prod halfPiTwoMeasure).map fun p : ℝ × ℝ ↦ (![p.1, p.2], p.1) := rfl

private lemma measurable_witnessPairMap : Measurable fun p : ℝ × ℝ ↦ (![p.1, p.2], p.1) := by
  refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk measurable_fst
  fin_cases i
  · exact measurable_fst
  · exact measurable_snd

instance isProbabilityMeasure_screeningWitnessLaw : IsProbabilityMeasure screeningWitnessLaw := by
  rw [screeningWitnessLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_witnessPairMap.aemeasurable).2
    inferInstance

private lemma screeningWitnessLaw_map_pair_zero :
    screeningWitnessLaw.map (fun w : (Fin 2 → ℝ) × ℝ ↦ (w.1 0, w.2)) =
      twoPointBallMeasure (Real.pi / 2, Real.pi / 2) (-(Real.pi / 2), -(Real.pi / 2)) := by
  have hm1 : Measurable fun w : (Fin 2 → ℝ) × ℝ ↦ (w.1 0, w.2) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
  rw [screeningWitnessLaw_def, Measure.map_map hm1 measurable_witnessPairMap]
  have hcomp : (fun w : (Fin 2 → ℝ) × ℝ ↦ (w.1 0, w.2)) ∘
      (fun p : ℝ × ℝ ↦ (![p.1, p.2], p.1)) = (fun t : ℝ ↦ (t, t)) ∘ Prod.fst := by
    ext p <;> simp
  have hdiag : Measurable fun t : ℝ ↦ (t, t) := measurable_id.prodMk measurable_id
  rw [hcomp, ← Measure.map_map hdiag measurable_fst, ← Measure.fst, Measure.fst_prod,
    halfPiTwoMeasure_def, Measure.map_add _ _ hdiag, Measure.map_smul _ hdiag.aemeasurable,
    Measure.map_smul _ hdiag.aemeasurable, Measure.map_dirac' hdiag, Measure.map_dirac' hdiag,
    twoPointBallMeasure_def]

private lemma screeningWitnessLaw_map_pair_one :
    screeningWitnessLaw.map (fun w : (Fin 2 → ℝ) × ℝ ↦ (w.1 1, w.2)) =
      halfPiTwoMeasure.prod halfPiTwoMeasure := by
  have hm1 : Measurable fun w : (Fin 2 → ℝ) × ℝ ↦ (w.1 1, w.2) :=
    ((measurable_pi_apply 1).comp measurable_fst).prodMk measurable_snd
  rw [screeningWitnessLaw_def, Measure.map_map hm1 measurable_witnessPairMap]
  have hcomp : (fun w : (Fin 2 → ℝ) × ℝ ↦ (w.1 1, w.2)) ∘
      (fun p : ℝ × ℝ ↦ (![p.1, p.2], p.1)) = Prod.swap := by
    ext p <;> simp
  rw [hcomp, Measure.prod_swap]

/-- Exact population score for predictor `0` under `screeningWitnessLaw`: `1 / 32`. -/
theorem ballCodiffSq_screeningWitnessLaw_zero :
    ballCodiffSq (screeningWitnessLaw.map fun w : (Fin 2 → ℝ) × ℝ ↦ (w.1 0, w.2)) = 1 / 32 := by
  rw [screeningWitnessLaw_map_pair_zero]
  have hne : Real.pi / 2 ≠ -(Real.pi / 2) := by linarith [Real.pi_pos]
  rw [ballCodiffSq_twoPointBallMeasure hne hne]
  norm_num

/-- Exact population score for predictor `1` under `screeningWitnessLaw`: `0`. -/
theorem ballCodiffSq_screeningWitnessLaw_one :
    ballCodiffSq (screeningWitnessLaw.map fun w : (Fin 2 → ℝ) × ℝ ↦ (w.1 1, w.2)) = 0 := by
  rw [screeningWitnessLaw_map_pair_one, ballCodiffSq_prod_eq_zero]

/-- In `screeningWitnessLaw`, predictor `0` is active (`0 ∈ activePredictors`) and predictor `1`
is inactive (`1 ∉ activePredictors`). -/
theorem activePredictors_screeningWitnessLaw :
    activePredictors screeningWitnessLaw Prod.fst Prod.snd = {0} := by
  have hmX (r : Fin 2) : Measurable fun w : (Fin 2 → ℝ) × ℝ ↦ w.1 r :=
    (measurable_pi_apply r).comp measurable_fst
  have hmY : Measurable (Prod.snd : (Fin 2 → ℝ) × ℝ → ℝ) := measurable_snd
  have h1 : (1 : Fin 2) ∉ activePredictors screeningWitnessLaw Prod.fst Prod.snd := by
    rw [not_mem_activePredictors_iff_indepFun screeningWitnessLaw (hmX 1) hmY,
      indepFun_iff_map_prod_eq_prod_map_map (hmX 1).aemeasurable hmY.aemeasurable,
      screeningWitnessLaw_map_pair_one]
    have hfst : screeningWitnessLaw.map (fun w ↦ w.1 1) = halfPiTwoMeasure := by
      rw [screeningWitnessLaw_def, Measure.map_map (hmX 1) measurable_witnessPairMap]
      change (halfPiTwoMeasure.prod halfPiTwoMeasure).map Prod.snd = _
      exact Measure.snd_prod
    have hsnd : screeningWitnessLaw.map Prod.snd = halfPiTwoMeasure := by
      rw [screeningWitnessLaw_def, Measure.map_map hmY measurable_witnessPairMap]
      change (halfPiTwoMeasure.prod halfPiTwoMeasure).map Prod.fst = _
      exact Measure.fst_prod
    rw [hfst, hsnd]
  have h0 : (0 : Fin 2) ∈ activePredictors screeningWitnessLaw Prod.fst Prod.snd := by
    rw [mem_activePredictors_iff]
    let B : Set ℝ := {Real.pi / 2}
    refine ⟨B, measurableSet_singleton _, fun hce ↦ ?_⟩
    have hm_sub : MeasurableSpace.comap (fun w : (Fin 2 → ℝ) × ℝ ↦ w.1 0) inferInstance ≤
        (inferInstance : MeasurableSpace ((Fin 2 → ℝ) × ℝ)) := (hmX 0).comap_le
    have hAm : MeasurableSet[MeasurableSpace.comap (fun w : (Fin 2 → ℝ) × ℝ ↦ w.1 0) inferInstance]
        ((fun w : (Fin 2 → ℝ) × ℝ ↦ w.1 0) ⁻¹' B) := ⟨B, measurableSet_singleton _, rfl⟩
    have hfint : Integrable ((Prod.snd ⁻¹' B).indicator fun _ ↦ (1 : ℝ)) screeningWitnessLaw :=
      (integrable_const (1 : ℝ)).indicator (hmY (measurableSet_singleton _))
    have hset1 :
        ∫ w in (fun w : (Fin 2 → ℝ) × ℝ ↦ w.1 0) ⁻¹' B,
          (screeningWitnessLaw[(Prod.snd ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
            MeasurableSpace.comap (fun w : (Fin 2 → ℝ) × ℝ ↦ w.1 0) inferInstance]) w
            ∂screeningWitnessLaw =
          screeningWitnessLaw.real
            ((fun w : (Fin 2 → ℝ) × ℝ ↦ w.1 0) ⁻¹' B ∩ Prod.snd ⁻¹' B) := by
      rw [setIntegral_condExp hm_sub hfint hAm,
        setIntegral_indicator (hmY (measurableSet_singleton _)),
        setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
    have hset2 :
        ∫ w in (fun w : (Fin 2 → ℝ) × ℝ ↦ w.1 0) ⁻¹' B,
          (screeningWitnessLaw[(Prod.snd ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
            MeasurableSpace.comap (fun w : (Fin 2 → ℝ) × ℝ ↦ w.1 0) inferInstance]) w
            ∂screeningWitnessLaw =
          screeningWitnessLaw.real ((fun w : (Fin 2 → ℝ) × ℝ ↦ w.1 0) ⁻¹' B) *
            screeningWitnessLaw.real (Prod.snd ⁻¹' B) := by
      rw [setIntegral_congr_ae (hm_sub _ hAm) (hce.mono fun w hw _ ↦ hw), setIntegral_const,
        smul_eq_mul]
    have hpair_apply {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
        screeningWitnessLaw.real ((fun w : (Fin 2 → ℝ) × ℝ ↦ (w.1 0, w.2)) ⁻¹' S) =
          (twoPointBallMeasure (Real.pi / 2, Real.pi / 2)
            (-(Real.pi / 2), -(Real.pi / 2))).real S := by
      rw [← screeningWitnessLaw_map_pair_zero, map_measureReal_apply (by fun_prop) hS]
    have hne : Real.pi / 2 ≠ -(Real.pi / 2) := by linarith [Real.pi_pos]
    have h_twoPoint {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
        (h1_mem : (Real.pi / 2, Real.pi / 2) ∈ S)
        (h2_nmem : (-(Real.pi / 2), -(Real.pi / 2)) ∉ S) :
        (twoPointBallMeasure (Real.pi / 2, Real.pi / 2)
          (-(Real.pi / 2), -(Real.pi / 2))).real S = 1 / 2 := by
      rw [twoPointBallMeasure_def, measureReal_def, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS]
      simp [h1_mem, h2_nmem, ENNReal.toReal_inv]
    have h_inter :
        screeningWitnessLaw.real ((fun w : (Fin 2 → ℝ) × ℝ ↦ w.1 0) ⁻¹' B ∩ Prod.snd ⁻¹' B) =
          1 / 2 := by
      have hpre : (fun w : (Fin 2 → ℝ) × ℝ ↦ w.1 0) ⁻¹' B ∩ Prod.snd ⁻¹' B =
          (fun w : (Fin 2 → ℝ) × ℝ ↦ (w.1 0, w.2)) ⁻¹' (B ×ˢ B) := by
        ext w; simp [Set.mem_prod]
      rw [hpre, hpair_apply ((measurableSet_singleton _).prod (measurableSet_singleton _))]
      exact h_twoPoint ((measurableSet_singleton _).prod (measurableSet_singleton _))
        (by simp) (by simp [hne.symm])
    have h_fst : screeningWitnessLaw.real ((fun w : (Fin 2 → ℝ) × ℝ ↦ w.1 0) ⁻¹' B) = 1 / 2 := by
      have hpre : (fun w : (Fin 2 → ℝ) × ℝ ↦ w.1 0) ⁻¹' B =
          (fun w : (Fin 2 → ℝ) × ℝ ↦ (w.1 0, w.2)) ⁻¹' (B ×ˢ Set.univ) := by
        ext w; simp
      rw [hpre, hpair_apply ((measurableSet_singleton _).prod MeasurableSet.univ)]
      exact h_twoPoint ((measurableSet_singleton _).prod MeasurableSet.univ)
        (by simp) (by simp [hne.symm])
    have h_snd : screeningWitnessLaw.real (Prod.snd ⁻¹' B) = 1 / 2 := by
      have hpre : Prod.snd ⁻¹' B =
          (fun w : (Fin 2 → ℝ) × ℝ ↦ (w.1 0, w.2)) ⁻¹' (Set.univ ×ˢ B) := by
        ext w; simp
      rw [hpre, hpair_apply (MeasurableSet.univ.prod (measurableSet_singleton _))]
      exact h_twoPoint (MeasurableSet.univ.prod (measurableSet_singleton _))
        (by simp) (by simp [hne.symm])
    have h_eq12 :
        screeningWitnessLaw.real ((fun w : (Fin 2 → ℝ) × ℝ ↦ w.1 0) ⁻¹' B ∩ Prod.snd ⁻¹' B) =
          screeningWitnessLaw.real ((fun w : (Fin 2 → ℝ) × ℝ ↦ w.1 0) ⁻¹' B) *
            screeningWitnessLaw.real (Prod.snd ⁻¹' B) :=
      hset1.symm.trans hset2
    rw [h_inter, h_fst, h_snd] at h_eq12
    norm_num at h_eq12
  ext r; fin_cases r <;> simp [h0, h1]

private lemma twoPoint_deltaX_eq_one_of_ne {n : ℕ} {a : ℝ} (z : Fin n → ℝ)
    (hz : ∀ k, z k = a ∨ z k = -a) {i j : Fin n} (hij : z i ≠ z j) (k : Fin n) :
    deltaX z i j k = 1 := by
  rw [deltaX_def, closedMetricBall_def]
  refine Set.indicator_of_mem ?_ _
  rw [Metric.mem_closedBall, Real.dist_eq, Real.dist_eq]
  rcases hz i with hi | hi <;> rcases hz j with hj | hj <;> rcases hz k with hk | hk
  · exact absurd (hi.trans hj.symm) hij
  · exact absurd (hi.trans hj.symm) hij
  · simp [hi, hj, hk]
  · simp [hi, hj, hk]
  · simp [hi, hj, hk]
  · simp [hi, hj, hk]
  · exact absurd (hi.trans hj.symm) hij
  · exact absurd (hi.trans hj.symm) hij

private lemma empBallCodiffSq_twoPoint_symm_eq {n : ℕ} (hn : 0 < n) {a : ℝ} (ha_ne : a ≠ -a)
    (ha_cos : Real.cos a = 0) (y : Fin n → ℝ) (hy : ∀ k, y k = a ∨ y k = -a) :
    let q : ℝ := (n : ℝ)⁻¹ * ∑ k : Fin n, ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (y k)
    empBallCodiffSq y y = q ^ 2 * (1 - q) ^ 2 * (q ^ 2 + (1 - q) ^ 2) := by
  intro q
  classical
  have hcos_neg : Real.cos (-a) = 0 := by rw [Real.cos_neg, ha_cos]
  have hy_cos (k : Fin n) : Real.cos (y k) = 0 := by
    rcases hy k with hk | hk <;> rw [hk] <;> [exact ha_cos; exact hcos_neg]
  have h1q : 1 - q = (n : ℝ)⁻¹ * ∑ k : Fin n, ({-a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (y k) := by
    dsimp [q]
    have hpart (k : Fin n) :
        ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (y k) +
          ({-a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (y k) = 1 := by
      rcases hy k with hk | hk
      · rw [hk, Set.indicator_of_mem (Set.mem_singleton a),
          Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using ha_ne)]; simp
      · rw [hk, Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using ha_ne.symm),
          Set.indicator_of_mem (Set.mem_singleton (-a))]; simp
    have hsum : ∑ k : Fin n, ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (y k) +
        ∑ k : Fin n, ({-a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (y k) = n := by
      rw [← Finset.sum_add_distrib]; simp_rw [hpart]; simp
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    calc 1 - (n : ℝ)⁻¹ * ∑ k : Fin n, ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (y k)
        = (n : ℝ)⁻¹ * (n : ℝ) - (n : ℝ)⁻¹ * ∑ k : Fin n, _ := by rw [inv_mul_cancel₀ hn']
      _ = (n : ℝ)⁻¹ * ((n : ℝ) - ∑ k : Fin n, _) := by ring
      _ = (n : ℝ)⁻¹ * ∑ k : Fin n, ({-a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (y k) := by
          congr 1; linarith [hsum]
  have hdelta_eq (i j : Fin n) :
      empDeltaXY y y i j = empDeltaX y i j ∧ empDeltaY y i j = empDeltaX y i j := by
    refine ⟨?_, rfl⟩
    rw [empDeltaXY_def, empDeltaX_def]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [deltaXY_def, deltaY_def, deltaX_def]
    by_cases h : y k ∈ closedMetricBall (y i) (y j) <;> simp [h]
  have hκ_eq (i j : Fin n) : empLocalCodiff y y i j = 1 := by
    have hN : empCountXY y y i j ≠ 0 := (zero_lt_one.trans_le (one_le_empCountXY y y i j)).ne'
    rw [empLocalCodiff_def, ite_eq_right hN]
    have h1 :
        (empCountXY y y i j)⁻¹ * ∑ k : Fin n, deltaXY y y i j k * Real.cos (y k - y k) = 1 := by
      simp_rw [sub_self, Real.cos_zero, mul_one, ← empCountXY_def]
      exact inv_mul_cancel₀ hN
    have h2 : ∑ k : Fin n, deltaXY y y i j k * Real.cos (y k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hy_cos k, mul_zero]
    rw [h1, h2, mul_zero, mul_zero, sub_zero]
  have hΔ_case (i j : Fin n) :
      empDeltaX y i j = if y i = y j then (if y i = a then q else 1 - q) else 1 := by
    rw [empDeltaX_def]
    by_cases hij : y i = y j
    · rw [ite_eq_left hij]
      have hball (k : Fin n) : deltaX y i j k = if y k = y i then 1 else 0 := by
        rw [deltaX_def, closedMetricBall_def]
        by_cases hk : y k = y i
        · have hk' : y k ∈ Metric.closedBall (y i) (dist (y j) (y i)) := by
            simp [Metric.mem_closedBall, hk]
          rw [Set.indicator_of_mem hk', ite_eq_left hk]
        · have hk' : y k ∉ Metric.closedBall (y i) (dist (y j) (y i)) := by
            simpa [Metric.mem_closedBall, hij, dist_self] using hk
          rw [Set.indicator_of_notMem hk', ite_eq_right hk]
      simp_rw [hball]
      rcases hy i with hi | hi
      · rw [ite_eq_left hi, hi]
        dsimp only [q]
        congr 1
      · rw [ite_eq_right (by rw [hi]; exact ha_ne.symm), hi, h1q]
        congr 1
    · rw [ite_eq_right hij]
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp_rw [twoPoint_deltaX_eq_one_of_ne y hy hij, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hn'
  let Ia (k : Fin n) : ℝ := ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (y k)
  let Ib (k : Fin n) : ℝ := ({-a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (y k)
  have hterm (i j : Fin n) :
      (empDeltaXY y y i j - empDeltaX y i j * empDeltaY y i j) ^ 2 * empLocalCodiff y y i j =
        (Ia i * Ia j + Ib i * Ib j) * (q ^ 2 * (1 - q) ^ 2) := by
    rw [(hdelta_eq i j).1, (hdelta_eq i j).2, hκ_eq i j, mul_one, hΔ_case i j]
    rcases hy i with hi | hi <;> rcases hy j with hj | hj
    · have hIa_i : Ia i = 1 := by simp [Ia, hi]
      have hIa_j : Ia j = 1 := by simp [Ia, hj]
      have hIb_i : Ib i = 0 := by simp [Ib, hi, ha_ne]
      have hIb_j : Ib j = 0 := by simp [Ib, hj, ha_ne]
      simp only [hi, hj, ↓reduceIte, hIa_i, hIa_j, hIb_i, hIb_j]; ring
    · have hneq : y i ≠ y j := by rw [hi, hj]; exact ha_ne
      have hIa_i : Ia i = 1 := by simp [Ia, hi]
      have hIa_j : Ia j = 0 := by simp [Ia, hj, ha_ne.symm]
      have hIb_i : Ib i = 0 := by simp [Ib, hi, ha_ne]
      have hIb_j : Ib j = 1 := by simp [Ib, hj]
      simp only [ite_eq_right hneq, hIa_i, hIa_j, hIb_i, hIb_j]; ring
    · have hneq : y i ≠ y j := by rw [hi, hj]; exact ha_ne.symm
      have hIa_i : Ia i = 0 := by simp [Ia, hi, ha_ne.symm]
      have hIa_j : Ia j = 1 := by simp [Ia, hj]
      have hIb_i : Ib i = 1 := by simp [Ib, hi]
      have hIb_j : Ib j = 0 := by simp [Ib, hj, ha_ne]
      simp only [ite_eq_right hneq, hIa_i, hIa_j, hIb_i, hIb_j]; ring
    · have hneq_ij : y i = y j := hi.trans hj.symm
      have hIa_i : Ia i = 0 := by simp [Ia, hi, ha_ne.symm]
      have hIa_j : Ia j = 0 := by simp [Ia, hj, ha_ne.symm]
      have hIb_i : Ib i = 1 := by simp [Ib, hi]
      have hIb_j : Ib j = 1 := by simp [Ib, hj]
      rw [ite_eq_left hneq_ij, ite_eq_right (by rw [hi]; exact ha_ne.symm)]
      rw [hIa_i, hIa_j, hIb_i, hIb_j]; ring
  have hsum_a : ∑ k : Fin n, Ia k = (n : ℝ) * q := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only [Ia, q]; rw [mul_inv_cancel_left₀ hn']
  have hsum_b : ∑ k : Fin n, Ib k = (n : ℝ) * (1 - q) := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only [Ib]; rw [h1q, mul_inv_cancel_left₀ hn']
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [empBallCodiffSq_def]
  simp_rw [hterm]
  have hSa : ∑ i : Fin n, ∑ j : Fin n, Ia i * Ia j = (n : ℝ) ^ 2 * q ^ 2 := by
    rw [← Finset.sum_mul_sum, hsum_a]; ring
  have hSb : ∑ i : Fin n, ∑ j : Fin n, Ib i * Ib j = (n : ℝ) ^ 2 * (1 - q) ^ 2 := by
    rw [← Finset.sum_mul_sum, hsum_b]; ring
  have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, (Ia i * Ia j + Ib i * Ib j) * (q ^ 2 * (1 - q) ^ 2) =
      ((n : ℝ) ^ 2 * (q ^ 2 + (1 - q) ^ 2)) * (q ^ 2 * (1 - q) ^ 2) := by
    simp_rw [← Finset.sum_mul, Finset.sum_add_distrib, hSa, hSb]; ring
  rw [hsum_eq]
  field_simp [hn']

private lemma abs_twoPointPoly_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    |q ^ 2 * (1 - q) ^ 2 * (q ^ 2 + (1 - q) ^ 2) - 1 / 32| ≤ (q - 1 / 2) ^ 2 := by
  let u : ℝ := q - 1 / 2
  have hu_le : -1 / 2 ≤ u ∧ u ≤ 1 / 2 := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hu_sq : u ^ 2 ≤ 1 / 4 := by nlinarith [hu_le.1, hu_le.2]
  have hid : q ^ 2 * (1 - q) ^ 2 * (q ^ 2 + (1 - q) ^ 2) - 1 / 32 =
      -u ^ 2 * (1 / 8 + u ^ 2 / 2 - 2 * u ^ 4) := by
    dsimp [u]; ring
  have hfac_nn : 0 ≤ 1 / 8 + u ^ 2 / 2 - 2 * u ^ 4 := by
    have h4 : u ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg u]
    nlinarith [sq_nonneg u]
  have hfac_le : 1 / 8 + u ^ 2 / 2 - 2 * u ^ 4 ≤ 1 := by
    nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
  rw [hid, neg_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_nonneg hfac_nn]
  exact mul_le_of_le_one_right (sq_nonneg u) hfac_le

private lemma abs_empBallCodiffSq_twoPoint_indep_le {n : ℕ} (hn : 0 < n) {a : ℝ} (ha_ne : a ≠ -a)
    (x y : Fin n → ℝ) (hx : ∀ k, x k = a ∨ x k = -a) (hy : ∀ k, y k = a ∨ y k = -a) {δ : ℝ}
    (hcell : ∀ u ∈ ({a, -a} : Finset ℝ), ∀ v ∈ ({a, -a} : Finset ℝ),
      |(n : ℝ)⁻¹ * ∑ k : Fin n, ({(u, v)} : Set (ℝ × ℝ)).indicator (fun _ ↦ (1 : ℝ)) (x k, y k) -
        1 / 4| ≤ δ) :
    |empBallCodiffSq x y| ≤ 32 * δ ^ 2 := by
  classical
  have h0δ : 0 ≤ δ := (abs_nonneg _).trans (hcell a (by simp) a (by simp))
  have hdiscrep_le (i j : Fin n) :
      |empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j| ≤ 4 * δ := by
    by_cases hxi : x i = x j
    · by_cases hyi : y i = y j
      · have hx_mem : x i ∈ ({a, -a} : Finset ℝ) := by
          rcases hx i with h | h <;> simp [h]
        have hy_mem : y i ∈ ({a, -a} : Finset ℝ) := by
          rcases hy i with h | h <;> simp [h]
        have hDxy : empDeltaXY x y i j =
            (n : ℝ)⁻¹ * ∑ k : Fin n,
              ({(x i, y i)} : Set (ℝ × ℝ)).indicator (fun _ ↦ (1 : ℝ)) (x k, y k) := by
          rw [empDeltaXY_def]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [deltaXY_eq_indicator, prodMetricBall_def, closedMetricBall_def,
            closedMetricBall_def, hxi, hyi, dist_self]
          by_cases hkx : x k = x j <;> by_cases hky : y k = y j <;> simp [hkx, hky]
        have hDx : empDeltaX x i j =
            (n : ℝ)⁻¹ * ∑ k : Fin n,
              ({(x i, a)} : Set (ℝ × ℝ)).indicator (fun _ ↦ (1 : ℝ)) (x k, y k) +
            (n : ℝ)⁻¹ * ∑ k : Fin n,
              ({(x i, -a)} : Set (ℝ × ℝ)).indicator (fun _ ↦ (1 : ℝ)) (x k, y k) := by
          rw [← mul_add, ← Finset.sum_add_distrib, empDeltaX_def]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [deltaX_def, closedMetricBall_def, hxi, dist_self]
          rcases hy k with hky | hky
          · by_cases hkx : x k = x j <;> simp [hkx, hky, ha_ne]
          · by_cases hkx : x k = x j <;> simp [hkx, hky, ha_ne.symm]
        have hDy : empDeltaY y i j =
            (n : ℝ)⁻¹ * ∑ k : Fin n,
              ({(a, y i)} : Set (ℝ × ℝ)).indicator (fun _ ↦ (1 : ℝ)) (x k, y k) +
            (n : ℝ)⁻¹ * ∑ k : Fin n,
              ({(-a, y i)} : Set (ℝ × ℝ)).indicator (fun _ ↦ (1 : ℝ)) (x k, y k) := by
          rw [← mul_add, ← Finset.sum_add_distrib, empDeltaY_def]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [deltaY_def, closedMetricBall_def, hyi, dist_self]
          rcases hx k with hkx | hkx
          · by_cases hky : y k = y j <;> simp [hkx, hky, ha_ne]
          · by_cases hky : y k = y j <;> simp [hkx, hky, ha_ne.symm]
        have he1 : |empDeltaXY x y i j - 1 / 4| ≤ δ := by
          rw [hDxy]; exact hcell (x i) hx_mem (y i) hy_mem
        have he2 : |empDeltaX x i j - 1 / 2| ≤ 2 * δ := by
          rw [hDx]
          have h1 := hcell (x i) hx_mem a (by simp)
          have h2 := hcell (x i) hx_mem (-a) (by simp)
          calc |(n : ℝ)⁻¹ * ∑ k, _ + (n : ℝ)⁻¹ * ∑ k, _ - 1 / 2|
              = |((n : ℝ)⁻¹ * ∑ k, _ - 1 / 4) + ((n : ℝ)⁻¹ * ∑ k, _ - 1 / 4)| := by ring_nf
            _ ≤ |(n : ℝ)⁻¹ * ∑ k, _ - 1 / 4| + |(n : ℝ)⁻¹ * ∑ k, _ - 1 / 4| := abs_add_le _ _
            _ ≤ δ + δ := add_le_add h1 h2
            _ = 2 * δ := by ring
        have he3 : |empDeltaY y i j - 1 / 2| ≤ 2 * δ := by
          rw [hDy]
          have h1 := hcell a (by simp) (y i) hy_mem
          have h2 := hcell (-a) (by simp) (y i) hy_mem
          calc |(n : ℝ)⁻¹ * ∑ k, _ + (n : ℝ)⁻¹ * ∑ k, _ - 1 / 2|
              = |((n : ℝ)⁻¹ * ∑ k, _ - 1 / 4) + ((n : ℝ)⁻¹ * ∑ k, _ - 1 / 4)| := by ring_nf
            _ ≤ |(n : ℝ)⁻¹ * ∑ k, _ - 1 / 4| + |(n : ℝ)⁻¹ * ∑ k, _ - 1 / 4| := abs_add_le _ _
            _ ≤ δ + δ := add_le_add h1 h2
            _ = 2 * δ := by ring
        have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hy_nn : 0 ≤ empDeltaY y i j := by
          rw [empDeltaY_def]
          refine mul_nonneg (inv_nonneg.mpr hn'.le) (Finset.sum_nonneg fun k _ ↦ ?_)
          rw [deltaY_def]
          by_cases h : y k ∈ closedMetricBall (y i) (y j) <;> simp [h]
        have hy_le1 : empDeltaY y i j ≤ 1 := by
          rw [empDeltaY_def]
          have hsum : ∑ k : Fin n, deltaY y i j k ≤ n := by
            refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
              (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one])
            rw [deltaY_def]
            by_cases h : y k ∈ closedMetricBall (y i) (y j)
            · simp [h]
            · simp [h]
          exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn'.le)).trans_eq
            (inv_mul_cancel₀ hn'.ne')
        have hid : empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j =
            (empDeltaXY x y i j - 1 / 4) - (empDeltaX x i j - 1 / 2) * empDeltaY y i j -
              1 / 2 * (empDeltaY y i j - 1 / 2) := by ring
        rw [hid]
        calc |(empDeltaXY x y i j - 1 / 4) - (empDeltaX x i j - 1 / 2) * empDeltaY y i j -
              1 / 2 * (empDeltaY y i j - 1 / 2)|
            ≤ |(empDeltaXY x y i j - 1 / 4) - (empDeltaX x i j - 1 / 2) * empDeltaY y i j| +
              |1 / 2 * (empDeltaY y i j - 1 / 2)| := abs_sub _ _
          _ ≤ (|empDeltaXY x y i j - 1 / 4| + |(empDeltaX x i j - 1 / 2) * empDeltaY y i j|) +
              |1 / 2 * (empDeltaY y i j - 1 / 2)| := add_le_add (abs_sub _ _) le_rfl
          _ = |empDeltaXY x y i j - 1 / 4| + |empDeltaX x i j - 1 / 2| * |empDeltaY y i j| +
              (1 / 2) * |empDeltaY y i j - 1 / 2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          _ ≤ δ + (2 * δ) * 1 + (1 / 2) * (2 * δ) := by
              refine add_le_add (add_le_add he1 ?_) ?_
              · exact mul_le_mul he2 (by rw [abs_of_nonneg hy_nn]; exact hy_le1)
                  (abs_nonneg _) (by linarith)
              · exact mul_le_mul_of_nonneg_left he3 (by norm_num)
          _ = 4 * δ := by ring
      · have hδy_all (k : Fin n) : deltaY y i j k = 1 := by
          simpa [deltaY_def, deltaX_def] using twoPoint_deltaX_eq_one_of_ne y hy hyi k
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        have hDy1 : empDeltaY y i j = 1 := by
          rw [empDeltaY_def]
          simp_rw [hδy_all, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one]
          exact inv_mul_cancel₀ hn'
        have hDxy_eq : empDeltaXY x y i j = empDeltaX x i j := by
          rw [empDeltaXY_def, empDeltaX_def]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [deltaXY_def, hδy_all k, mul_one]
        rw [hDxy_eq, hDy1, mul_one, sub_self, abs_zero]; linarith
    · have hδx_all (k : Fin n) : deltaX x i j k = 1 := twoPoint_deltaX_eq_one_of_ne x hx hxi k
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hDx1 : empDeltaX x i j = 1 := by
        rw [empDeltaX_def]
        simp_rw [hδx_all, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
        exact inv_mul_cancel₀ hn'
      have hDxy_eq : empDeltaXY x y i j = empDeltaY y i j := by
        rw [empDeltaXY_def, empDeltaY_def]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [deltaXY_def, hδx_all k, one_mul]
      rw [hDxy_eq, hDx1, one_mul, sub_self, abs_zero]; linarith
  have hterm (i j : Fin n) :
      |(empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j) ^ 2 * empLocalCodiff x y i j| ≤
        32 * δ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hd := hdiscrep_le i j
    have hd_sq : (empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j) ^ 2 ≤ 16 * δ ^ 2 := by
      have : |empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j| ^ 2 ≤ (4 * δ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hd 2
      simpa [sq_abs, mul_pow] using this.trans_eq (by ring)
    have hk := abs_empLocalCodiff_le_two x y i j
    nlinarith [sq_nonneg (empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j)]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [empBallCodiffSq_def, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hsum :
      |∑ i : Fin n, ∑ j : Fin n,
          (empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j) ^ 2 * empLocalCodiff x y i j| ≤
        (n : ℝ) ^ 2 * (32 * δ ^ 2) := by
    have hrow (i : Fin n) :
        |∑ j : Fin n, (empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j) ^ 2 *
            empLocalCodiff x y i j| ≤ (n : ℝ) * (32 * δ ^ 2) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm i j).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
  exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_eq (by field_simp [hn'])

/-- **Non-vacuous active witness for `tendsto_measureReal_topSelectedSet_sure_screening`**:
under i.i.d. sampling from `screeningWitnessLaw` (`activePredictors = {0}`,
`ballCodiffSq(X₀, Y) = 1/32`, `ballCodiffSq(X₁, Y) = 0`), all hypotheses of
`tendsto_measureReal_topSelectedSet_sure_screening` hold jointly with `d _ = 1`, `c _ = 1/64`, and
`ε n = 32 / (n + 1)^2` under sample size `m n = (n + 1)^4`. -/
theorem exists_ballCodiffSq_sureScreening_witness :
    ∃ (m : ℕ → ℕ) (c ε : ℕ → ℝ) (d : ℕ → ℕ),
      (∀ n, 0 < c n) ∧
      Tendsto (fun n ↦ ε n / c n) atTop (𝓝 0) ∧
      (∀ n, ∀ r ∈ activePredictors screeningWitnessLaw Prod.fst Prod.snd,
        ∀ s ∉ activePredictors screeningWitnessLaw Prod.fst Prod.snd,
          ballCodiffSq (screeningWitnessLaw.map fun w ↦ (w.1 s, w.2)) + 2 * c n ≤
            ballCodiffSq (screeningWitnessLaw.map fun w ↦ (w.1 r, w.2))) ∧
      (∀ᶠ n in atTop,
        (activePredictors screeningWitnessLaw Prod.fst Prod.snd).ncard ≤ d n) ∧
      Tendsto (fun n ↦ (Measure.pi fun _ : Fin (m n) ↦ screeningWitnessLaw).real
        {ω₀ | ∀ r : Fin 2,
          |empBallCodiffSq (fun k ↦ (ω₀ k).1 r) (fun k ↦ (ω₀ k).2) -
            ballCodiffSq (screeningWitnessLaw.map fun w ↦ (w.1 r, w.2))| ≤ ε n})
        atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (Measure.pi fun _ : Fin (m n) ↦ screeningWitnessLaw).real
        {ω₀ | activePredictors screeningWitnessLaw Prod.fst Prod.snd ⊆
          (topSelectedSet
            (fun r ↦ empBallCodiffSq (fun k ↦ (ω₀ k).1 r) (fun k ↦ (ω₀ k).2))
            (d n) : Set (Fin 2))})
        atTop (𝓝 1) := by
  classical
  let a : ℝ := Real.pi / 2
  have ha_ne : a ≠ -a := by dsimp [a]; linarith [Real.pi_pos]
  have ha_cos : Real.cos a = 0 := by dsimp [a]; exact Real.cos_pi_div_two
  let m : ℕ → ℕ := fun n ↦ (n + 1) ^ 4
  let X_samp : ∀ n, Fin (m n) → (Fin (m n) → (Fin 2 → ℝ) × ℝ) → Fin 2 → ℝ :=
    fun _ k ω₀ ↦ (ω₀ k).1
  let Y_samp : ∀ n, Fin (m n) → (Fin (m n) → (Fin 2 → ℝ) × ℝ) → ℝ :=
    fun _ k ω₀ ↦ (ω₀ k).2
  let c : ℕ → ℝ := fun _ ↦ 1 / 64
  let δ : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ))⁻¹
  let ε : ℕ → ℝ := fun n ↦ 32 * δ n ^ 2
  let d : ℕ → ℕ := fun _ ↦ 1
  have hc_pos : ∀ n, 0 < c n := fun _ ↦ by norm_num
  have hδ_pos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hoc : Tendsto (fun n ↦ ε n / c n) atTop (𝓝 0) := by
    have hconst : Tendsto (fun n ↦ 32 * δ n ^ 2 / (1 / 64 : ℝ)) atTop
        (𝓝 (32 * 0 ^ 2 / (1 / 64 : ℝ))) :=
      (tendsto_const_nhds.mul (hδ_lim.pow 2)).div_const (1 / 64 : ℝ)
    simpa [ε, c] using hconst
  let A : Finset (Fin 2) := {0}
  have hA_coe : (A : Set (Fin 2)) = activePredictors screeningWitnessLaw Prod.fst Prod.snd := by
    rw [activePredictors_screeningWitnessLaw]; simp [A]
  have hsep_fin : ∀ n, ∀ r ∈ A, ∀ s ∉ A,
      ballCodiffSq (screeningWitnessLaw.map fun w ↦ (w.1 s, w.2)) + 2 * c n ≤
        ballCodiffSq (screeningWitnessLaw.map fun w ↦ (w.1 r, w.2)) := by
    intro n r hr s hs
    simp only [A, Finset.mem_singleton] at hr hs
    subst hr
    have hs1 : s = 1 := by fin_cases s <;> [exact absurd rfl hs; rfl]
    subst hs1
    rw [ballCodiffSq_screeningWitnessLaw_zero, ballCodiffSq_screeningWitnessLaw_one]
    dsimp [c]; norm_num
  have hsep : ∀ n, ∀ r ∈ activePredictors screeningWitnessLaw Prod.fst Prod.snd,
      ∀ s ∉ activePredictors screeningWitnessLaw Prod.fst Prod.snd,
        ballCodiffSq (screeningWitnessLaw.map fun w ↦ (w.1 s, w.2)) + 2 * c n ≤
          ballCodiffSq (screeningWitnessLaw.map fun w ↦ (w.1 r, w.2)) := by
    simpa only [← hA_coe, Finset.mem_coe] using hsep_fin
  have hAd_fin : ∀ᶠ n in atTop, A.card ≤ d n :=
    Eventually.of_forall fun _ ↦ by simp [A, d]
  have hAd : ∀ᶠ n in atTop,
      (activePredictors screeningWitnessLaw Prod.fst Prod.snd).ncard ≤ d n := by
    simpa only [← hA_coe, Set.ncard_coe_finset] using hAd_fin
  have h_ae_half : ∀ᵐ t : ℝ ∂halfPiTwoMeasure, t = a ∨ t = -a := by
    rw [ae_iff]
    have hsub : {t : ℝ | ¬ (t = a ∨ t = -a)} ⊆ ({a, -a} : Set ℝ)ᶜ := fun t ht ↦ by
      simpa [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] using ht
    refine measure_mono_null hsub ?_
    simp only [halfPiTwoMeasure_def, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (MeasurableSet.compl (by simp : MeasurableSet ({a, -a} : Set ℝ)))]
    simp [a]
  have h_ae_sw : ∀ᵐ w : (Fin 2 → ℝ) × ℝ ∂screeningWitnessLaw,
      w.1 0 = w.2 ∧ (w.2 = a ∨ w.2 = -a) ∧ (w.1 1 = a ∨ w.1 1 = -a) := by
    have hfst : ∀ᵐ p : ℝ × ℝ ∂(halfPiTwoMeasure.prod halfPiTwoMeasure), p.1 = a ∨ p.1 = -a :=
      ae_of_ae_map measurable_fst.aemeasurable (by
        change ∀ᵐ t : ℝ ∂((halfPiTwoMeasure.prod halfPiTwoMeasure).fst), t = a ∨ t = -a
        rw [Measure.fst_prod]; exact h_ae_half)
    have hsnd : ∀ᵐ p : ℝ × ℝ ∂(halfPiTwoMeasure.prod halfPiTwoMeasure), p.2 = a ∨ p.2 = -a :=
      ae_of_ae_map measurable_snd.aemeasurable (by
        change ∀ᵐ t : ℝ ∂((halfPiTwoMeasure.prod halfPiTwoMeasure).snd), t = a ∨ t = -a
        rw [Measure.snd_prod]; exact h_ae_half)
    rw [screeningWitnessLaw_def, ae_map_iff measurable_witnessPairMap.aemeasurable]
    · filter_upwards [hfst, hsnd] with p hp1 hp2
      exact ⟨rfl, hp1, hp2⟩
    · have hs_eq : {w : (Fin 2 → ℝ) × ℝ |
          w.1 0 = w.2 ∧ (w.2 = a ∨ w.2 = -a) ∧ (w.1 1 = a ∨ w.1 1 = -a)} =
        {w : (Fin 2 → ℝ) × ℝ | w.1 0 = w.2} ∩
          (({w : (Fin 2 → ℝ) × ℝ | w.2 = a} ∪ {w : (Fin 2 → ℝ) × ℝ | w.2 = -a}) ∩
            ({w : (Fin 2 → ℝ) × ℝ | w.1 1 = a} ∪ {w : (Fin 2 → ℝ) × ℝ | w.1 1 = -a})) := by
        ext w; rfl
      rw [hs_eq]
      exact (measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_fst)
          measurable_snd).inter
        (((measurableSet_eq_fun measurable_snd (measurable_const (a := a))).union
            (measurableSet_eq_fun measurable_snd (measurable_const (a := -a)))).inter
          ((measurableSet_eq_fun ((measurable_pi_apply 1).comp measurable_fst)
              (measurable_const (a := a))).union
            (measurableSet_eq_fun ((measurable_pi_apply 1).comp measurable_fst)
              (measurable_const (a := -a)))))
  let f0 : (Fin 2 → ℝ) × ℝ → ℝ := fun w ↦ ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) w.2
  let fCell (u v : ℝ) : (Fin 2 → ℝ) × ℝ → ℝ :=
    fun w ↦ ({(u, v)} : Set (ℝ × ℝ)).indicator (fun _ ↦ (1 : ℝ)) (w.1 1, w.2)
  have hf0_meas : Measurable f0 :=
    (measurable_const.indicator (measurableSet_singleton a)).comp measurable_snd
  have hf0_bd (w : (Fin 2 → ℝ) × ℝ) : f0 w ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [f0]; by_cases h : w.2 ∈ ({a} : Set ℝ) <;> simp [h]
  have hf0_int : ∫ w, f0 w ∂screeningWitnessLaw = 1 / 2 := by
    have hm_pair : Measurable fun w : (Fin 2 → ℝ) × ℝ ↦ (w.1 0, w.2) :=
      ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
    have hf0_eq : f0 = (fun q : ℝ × ℝ ↦ ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) q.2) ∘
        fun w : (Fin 2 → ℝ) × ℝ ↦ (w.1 0, w.2) := rfl
    have hmap_int : ∫ w, f0 w ∂screeningWitnessLaw =
        ∫ q : ℝ × ℝ, ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) q.2
          ∂(screeningWitnessLaw.map fun w : (Fin 2 → ℝ) × ℝ ↦ (w.1 0, w.2)) := by
      rw [hf0_eq]
      exact (integral_map hm_pair.aemeasurable
        ((measurable_const.indicator (measurableSet_singleton a)).comp measurable_snd
          |>.aestronglyMeasurable)).symm
    rw [hmap_int, screeningWitnessLaw_map_pair_zero, twoPointBallMeasure_def]
    have hi1 : Integrable (fun q : ℝ × ℝ ↦ ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) q.2)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (a, a)) := by
      rw [integrable_smul_measure (by norm_num) (by norm_num)]
      exact integrable_dirac (by simp)
    have hi2 : Integrable (fun q : ℝ × ℝ ↦ ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) q.2)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (-a, -a)) := by
      rw [integrable_smul_measure (by norm_num) (by norm_num)]
      exact integrable_dirac (by simp)
    have h_add := integral_add_measure
      (μ := (1 / 2 : ℝ≥0∞) • Measure.dirac (a, a))
      (ν := (1 / 2 : ℝ≥0∞) • Measure.dirac (-a, -a))
      (f := fun q : ℝ × ℝ ↦ ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) q.2)
    rw [show a = Real.pi / 2 from rfl] at *
    rw [h_add hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv, ha_ne.symm]
  have hfCell_meas (u v : ℝ) : Measurable (fCell u v) :=
    (measurable_const.indicator (measurableSet_singleton (u, v))).comp
      (((measurable_pi_apply 1).comp measurable_fst).prodMk measurable_snd)
  have hfCell_bd (u v : ℝ) (w : (Fin 2 → ℝ) × ℝ) : fCell u v w ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [fCell]; by_cases h : (w.1 1, w.2) ∈ ({(u, v)} : Set (ℝ × ℝ)) <;> simp [h]
  have hfCell_int {u v : ℝ} (hu : u = a ∨ u = -a) (hv : v = a ∨ v = -a) :
      ∫ w, fCell u v w ∂screeningWitnessLaw = 1 / 4 := by
    have hm_pair : Measurable fun w : (Fin 2 → ℝ) × ℝ ↦ (w.1 1, w.2) :=
      ((measurable_pi_apply 1).comp measurable_fst).prodMk measurable_snd
    have hcomp : fCell u v = (({(u, v)} : Set (ℝ × ℝ)).indicator (fun _ ↦ (1 : ℝ))) ∘
        fun w : (Fin 2 → ℝ) × ℝ ↦ (w.1 1, w.2) := rfl
    have hmap_int : ∫ w, fCell u v w ∂screeningWitnessLaw =
        ∫ q : ℝ × ℝ, ({(u, v)} : Set (ℝ × ℝ)).indicator (fun _ ↦ (1 : ℝ)) q
          ∂(screeningWitnessLaw.map fun w : (Fin 2 → ℝ) × ℝ ↦ (w.1 1, w.2)) := by
      rw [hcomp]
      exact (integral_map hm_pair.aemeasurable
        ((measurable_const.indicator
          (measurableSet_singleton (u, v))).aestronglyMeasurable)).symm
    have hind_one : ∫ q : ℝ × ℝ, ({(u, v)} : Set (ℝ × ℝ)).indicator (fun _ ↦ (1 : ℝ)) q
        ∂(halfPiTwoMeasure.prod halfPiTwoMeasure) =
        (halfPiTwoMeasure.prod halfPiTwoMeasure).real {(u, v)} := by
      rw [integral_indicator (measurableSet_singleton _), setIntegral_const, smul_eq_mul, mul_one]
    rw [hmap_int, screeningWitnessLaw_map_pair_one, hind_one, measureReal_def]
    have hpt (t : ℝ) (ht : t = a ∨ t = -a) : halfPiTwoMeasure {t} = 1 / 2 := by
      simp only [halfPiTwoMeasure_def, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton t)]
      rcases ht with rfl | rfl
      · have hne1 : Real.pi / 2 ∉ ({-(Real.pi / 2)} : Set ℝ) := by
          rw [Set.mem_singleton_iff]; exact ha_ne
        have hne2 : -(Real.pi / 2) ∉ ({Real.pi / 2} : Set ℝ) := by
          rw [Set.mem_singleton_iff]; exact ha_ne.symm
        simp [a, hne2, one_div]
      · have hne1 : Real.pi / 2 ∉ ({-(Real.pi / 2)} : Set ℝ) := by
          rw [Set.mem_singleton_iff]; exact ha_ne
        simp [a, hne1, one_div]
    have hs_eq : ({(u, v)} : Set (ℝ × ℝ)) = ({u} : Set ℝ) ×ˢ ({v} : Set ℝ) := by
      ext q; simp [Prod.ext_iff]
    rw [hs_eq, Measure.prod_prod, hpt u hu, hpt v hv, ENNReal.toReal_mul]
    norm_num
  have herr : Tendsto (fun n ↦ (Measure.pi fun _ : Fin (m n) ↦ screeningWitnessLaw).real
      {ω₀ | ∀ r : Fin 2,
        |empBallCodiffSq (fun k ↦ X_samp n k ω₀ r) (fun k ↦ Y_samp n k ω₀) -
          ballCodiffSq (screeningWitnessLaw.map fun w ↦ (w.1 r, w.2))| ≤ ε n})
      atTop (𝓝 1) := by
    let Pn := fun n ↦ Measure.pi fun _ : Fin (m n) ↦ screeningWitnessLaw
    have hbad_bound (n : ℕ) :
        (Pn n).real {ω₀ | ¬ ∀ r : Fin 2,
          |empBallCodiffSq (fun k ↦ X_samp n k ω₀ r) (fun k ↦ Y_samp n k ω₀) -
            ballCodiffSq (screeningWitnessLaw.map fun w ↦ (w.1 r, w.2))| ≤ ε n} ≤
          5 / (4 * (n + 1 : ℝ) ^ 2) := by
      let S_ae (n : ℕ) : Set (Fin (m n) → (Fin 2 → ℝ) × ℝ) :=
        {ω₀ | ∀ k : Fin (m n), (ω₀ k).1 0 = (ω₀ k).2 ∧
          ((ω₀ k).2 = a ∨ (ω₀ k).2 = -a) ∧ ((ω₀ k).1 1 = a ∨ (ω₀ k).1 1 = -a)}
      have hS_ae_null : (Pn n) (S_ae n)ᶜ = 0 := by
        have h_ae : ∀ᵐ ω₀ ∂(Pn n), ∀ k : Fin (m n),
            (ω₀ k).1 0 = (ω₀ k).2 ∧ ((ω₀ k).2 = a ∨ (ω₀ k).2 = -a) ∧
              ((ω₀ k).1 1 = a ∨ (ω₀ k).1 1 = -a) := by
          rw [ae_all_iff]
          intro k
          have hmp := measurePreserving_eval (fun _ : Fin (m n) ↦ screeningWitnessLaw) k
          exact ae_of_ae_map (measurable_pi_apply k).aemeasurable (hmp.map_eq.symm ▸ h_ae_sw)
        exact ae_iff.mp h_ae
      let B0 : Set (Fin (m n) → (Fin 2 → ℝ) × ℝ) :=
        {ω₀ | δ n ≤ |(∑ k : Fin (m n), f0 (ω₀ k)) / (m n : ℝ) - ∫ w, f0 w ∂screeningWitnessLaw|}
      let Bcell (u v : ℝ) : Set (Fin (m n) → (Fin 2 → ℝ) × ℝ) :=
        {ω₀ | δ n ≤ |(∑ k : Fin (m n), fCell u v (ω₀ k)) / (m n : ℝ) -
          ∫ w, fCell u v w ∂screeningWitnessLaw|}
      have hsub : {ω₀ | ¬ ∀ r : Fin 2,
          |empBallCodiffSq (fun k ↦ X_samp n k ω₀ r) (fun k ↦ Y_samp n k ω₀) -
            ballCodiffSq (screeningWitnessLaw.map fun w ↦ (w.1 r, w.2))| ≤ ε n} ⊆
          (S_ae n)ᶜ ∪ (B0 ∪ Bcell a a ∪ Bcell a (-a) ∪ Bcell (-a) a ∪ Bcell (-a) (-a)) := by
        intro ω₀ hω₀
        by_contra hnot
        simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
        rcases hnot with ⟨hS, ⟨⟨⟨⟨hB0, hBaa⟩, hBab⟩, hBba⟩, hBbb⟩⟩
        apply hω₀
        intro r
        fin_cases r
        · have hx0 : (fun k ↦ X_samp n k ω₀ (0 : Fin 2)) = fun k ↦ Y_samp n k ω₀ :=
            funext fun k ↦ (hS k).1
          change |empBallCodiffSq (fun k ↦ X_samp n k ω₀ 0) (fun k ↦ Y_samp n k ω₀) -
              ballCodiffSq (screeningWitnessLaw.map fun w ↦ (w.1 0, w.2))| ≤ ε n
          rw [hx0, ballCodiffSq_screeningWitnessLaw_zero]
          have hm_pos : 0 < m n := pow_pos (Nat.succ_pos n) 4
          rw [empBallCodiffSq_twoPoint_symm_eq hm_pos ha_ne ha_cos
            (fun k ↦ Y_samp n k ω₀) (fun k ↦ (hS k).2.1)]
          set q := (m n : ℝ)⁻¹ * ∑ k : Fin (m n),
            ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y_samp n k ω₀)
          have hq0 : 0 ≤ q := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun k _ ↦ by by_cases h : Y_samp n k ω₀ ∈ ({a} : Set ℝ) <;> simp [h])
          have hq1 : q ≤ 1 := by
            have hn' : (m n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
            have hsum : ∑ k : Fin (m n),
                ({a} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Y_samp n k ω₀) ≤ m n := by
              refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
                (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  mul_one])
              by_cases h : Y_samp n k ω₀ ∈ ({a} : Set ℝ) <;> simp [h]
            exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
              (inv_mul_cancel₀ hn')
          have hq_dev : |q - 1 / 2| < δ n := by
            have hB0_not : ¬ (δ n ≤ |(∑ k : Fin (m n), f0 (ω₀ k)) / (m n : ℝ) -
                ∫ w, f0 w ∂screeningWitnessLaw|) := hB0
            have hq_eq : (∑ k : Fin (m n), f0 (ω₀ k)) / (m n : ℝ) = q := by
              rw [div_eq_mul_inv, mul_comm]
            rw [hq_eq, hf0_int] at hB0_not
            exact lt_of_not_ge hB0_not
          calc |q ^ 2 * (1 - q) ^ 2 * (q ^ 2 + (1 - q) ^ 2) - 1 / 32|
              ≤ (q - 1 / 2) ^ 2 := abs_twoPointPoly_sub_le hq0 hq1
            _ = |q - 1 / 2| ^ 2 := (sq_abs _).symm
            _ ≤ δ n ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hq_dev.le 2
            _ ≤ ε n := by dsimp [ε]; nlinarith [sq_nonneg (δ n)]
        · change |empBallCodiffSq (fun k ↦ X_samp n k ω₀ 1) (fun k ↦ Y_samp n k ω₀) -
              ballCodiffSq (screeningWitnessLaw.map fun w ↦ (w.1 1, w.2))| ≤ ε n
          rw [ballCodiffSq_screeningWitnessLaw_one, sub_zero]
          have hm_pos : 0 < m n := pow_pos (Nat.succ_pos n) 4
          have hcell : ∀ u ∈ ({a, -a} : Finset ℝ), ∀ v ∈ ({a, -a} : Finset ℝ),
              |(m n : ℝ)⁻¹ * ∑ k : Fin (m n),
                  ({(u, v)} : Set (ℝ × ℝ)).indicator (fun _ ↦ (1 : ℝ))
                    (X_samp n k ω₀ 1, Y_samp n k ω₀) - 1 / 4| ≤ δ n := by
            intro u hu v hv
            have huv (u₀ v₀ : ℝ) (hu₀ : u₀ = a ∨ u₀ = -a) (hv₀ : v₀ = a ∨ v₀ = -a)
                (hb : ¬ ω₀ ∈ Bcell u₀ v₀) :
                |(m n : ℝ)⁻¹ * ∑ k : Fin (m n),
                    ({(u₀, v₀)} : Set (ℝ × ℝ)).indicator (fun _ ↦ (1 : ℝ))
                      (X_samp n k ω₀ 1, Y_samp n k ω₀) - 1 / 4| ≤ δ n := by
              have hint := hfCell_int hu₀ hv₀
              have hlt : |(∑ k : Fin (m n), fCell u₀ v₀ (ω₀ k)) / (m n : ℝ) -
                  ∫ w, fCell u₀ v₀ w ∂screeningWitnessLaw| < δ n := lt_of_not_ge fun hle ↦ hb hle
              rw [hint] at hlt
              simpa [fCell, X_samp, Y_samp, div_eq_inv_mul, mul_comm] using hlt.le
            rcases Finset.mem_insert.mp hu with rfl | hu1 <;>
              rcases Finset.mem_insert.mp hv with rfl | hv1
            · exact huv a a (Or.inl rfl) (Or.inl rfl) hBaa
            · rw [Finset.mem_singleton.mp hv1]
              exact huv a (-a) (Or.inl rfl) (Or.inr rfl) hBab
            · rw [Finset.mem_singleton.mp hu1]
              exact huv (-a) a (Or.inr rfl) (Or.inl rfl) hBba
            · rw [Finset.mem_singleton.mp hu1, Finset.mem_singleton.mp hv1]
              exact huv (-a) (-a) (Or.inr rfl) (Or.inr rfl) hBbb
          exact abs_empBallCodiffSq_twoPoint_indep_le hm_pos ha_ne
            (fun k ↦ X_samp n k ω₀ 1) (fun k ↦ Y_samp n k ω₀)
            (fun k ↦ (hS k).2.2) (fun k ↦ (hS k).2.1) hcell
      have : Nonempty (Fin (m n)) := ⟨⟨0, pow_pos (Nat.succ_pos n) 4⟩⟩
      have hcard_eq : ((Fintype.card (Fin (m n)) : ℝ) * δ n ^ 2) = (n + 1 : ℝ) ^ 2 := by
        simp only [Fintype.card_fin, m, δ, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
        have hpos : (0 : ℝ) < n + 1 := by positivity
        field_simp [hpos.ne']
      have hm0 : (Pn n).real B0 ≤ 1 / 4 / (n + 1 : ℝ) ^ 2 := by
        have hpi := TauCeti.measureReal_pi_deviation_le (ι := Fin (m n)) (ν := screeningWitnessLaw)
          hf0_meas.aemeasurable (ae_of_all _ hf0_bd) (hδ_pos n)
        rw [hcard_eq] at hpi
        simpa [Pn, B0, Fintype.card_fin] using hpi
      have hmCell {u v : ℝ} : (Pn n).real (Bcell u v) ≤ 1 / 4 / (n + 1 : ℝ) ^ 2 := by
        have hpi := TauCeti.measureReal_pi_deviation_le (ι := Fin (m n)) (ν := screeningWitnessLaw)
          (hfCell_meas u v).aemeasurable (ae_of_all _ (hfCell_bd u v)) (hδ_pos n)
        rw [hcard_eq] at hpi
        simpa [Pn, Bcell, Fintype.card_fin] using hpi
      have hS_real : (Pn n).real (S_ae n)ᶜ = 0 := by simp [measureReal_def, hS_ae_null]
      have hmono := measureReal_mono (μ := Pn n) hsub
      have hunion := measureReal_union_le (μ := Pn n) (S_ae n)ᶜ
        (B0 ∪ Bcell a a ∪ Bcell a (-a) ∪ Bcell (-a) a ∪ Bcell (-a) (-a))
      have hu1 := measureReal_union_le (μ := Pn n)
        (B0 ∪ Bcell a a ∪ Bcell a (-a) ∪ Bcell (-a) a) (Bcell (-a) (-a))
      have hu2 := measureReal_union_le (μ := Pn n)
        (B0 ∪ Bcell a a ∪ Bcell a (-a)) (Bcell (-a) a)
      have hu3 := measureReal_union_le (μ := Pn n) (B0 ∪ Bcell a a) (Bcell a (-a))
      have hu4 := measureReal_union_le (μ := Pn n) B0 (Bcell a a)
      have hsum5 : (Pn n).real B0 + (Pn n).real (Bcell a a) + (Pn n).real (Bcell a (-a)) +
          (Pn n).real (Bcell (-a) a) + (Pn n).real (Bcell (-a) (-a)) ≤
          5 / (4 * (n + 1 : ℝ) ^ 2) := by
        have h5 : 5 * (1 / 4 / (n + 1 : ℝ) ^ 2) = 5 / (4 * (n + 1 : ℝ) ^ 2) := by
          field_simp
        linarith [hm0, hmCell (u := a) (v := a), hmCell (u := a) (v := -a),
          hmCell (u := -a) (v := a), hmCell (u := -a) (v := -a)]
      linarith [hmono, hunion, hu1, hu2, hu3, hu4, hS_real, hsum5]
    have hgood_ge (n : ℕ) :
        1 - 5 / (4 * (n + 1 : ℝ) ^ 2) ≤
          (Pn n).real {ω₀ | ∀ r : Fin 2,
            |empBallCodiffSq (fun k ↦ X_samp n k ω₀ r) (fun k ↦ Y_samp n k ω₀) -
              ballCodiffSq (screeningWitnessLaw.map fun w ↦ (w.1 r, w.2))| ≤ ε n} := by
      let E : Set (Fin (m n) → (Fin 2 → ℝ) × ℝ) := {ω₀ | ∀ r : Fin 2,
        |empBallCodiffSq (fun k ↦ X_samp n k ω₀ r) (fun k ↦ Y_samp n k ω₀) -
          ballCodiffSq (screeningWitnessLaw.map fun w ↦ (w.1 r, w.2))| ≤ ε n}
      have hE_compl : Eᶜ = {ω₀ | ¬ ∀ r : Fin 2,
        |empBallCodiffSq (fun k ↦ X_samp n k ω₀ r) (fun k ↦ Y_samp n k ω₀) -
          ballCodiffSq (screeningWitnessLaw.map fun w ↦ (w.1 r, w.2))| ≤ ε n} := rfl
      have hX_meas (r : Fin 2) (k : Fin (m n)) :
          Measurable fun ω₀ : Fin (m n) → (Fin 2 → ℝ) × ℝ ↦ X_samp n k ω₀ r :=
        (measurable_pi_apply r).comp (measurable_fst.comp (measurable_pi_apply k))
      have hY_meas (k : Fin (m n)) :
          Measurable fun ω₀ : Fin (m n) → (Fin 2 → ℝ) × ℝ ↦ Y_samp n k ω₀ :=
        measurable_snd.comp (measurable_pi_apply k)
      have hΔX_meas (r : Fin 2) (i j : Fin (m n)) :
          Measurable fun ω₀ : Fin (m n) → (Fin 2 → ℝ) × ℝ ↦
            empDeltaX (fun k ↦ X_samp n k ω₀ r) i j := by
        simp_rw [empDeltaX_def, deltaX_def, closedMetricBall_def]
        refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
        have hS : MeasurableSet {ω₀ : Fin (m n) → (Fin 2 → ℝ) × ℝ |
            dist (X_samp n k ω₀ r) (X_samp n i ω₀ r) ≤
              dist (X_samp n j ω₀ r) (X_samp n i ω₀ r)} :=
          measurableSet_le ((hX_meas r k).dist (hX_meas r i)) ((hX_meas r j).dist (hX_meas r i))
        have hind_eq : (fun ω₀ ↦ (Metric.closedBall (X_samp n i ω₀ r)
            (dist (X_samp n j ω₀ r) (X_samp n i ω₀ r))).indicator (fun _ ↦ (1 : ℝ))
              (X_samp n k ω₀ r)) =
            {ω₀ | dist (X_samp n k ω₀ r) (X_samp n i ω₀ r) ≤
              dist (X_samp n j ω₀ r) (X_samp n i ω₀ r)}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω₀; by_cases h : X_samp n k ω₀ r ∈ Metric.closedBall (X_samp n i ω₀ r)
              (dist (X_samp n j ω₀ r) (X_samp n i ω₀ r)) <;>
            simp [Metric.mem_closedBall] at h ⊢ <;> simp [h]
        rw [hind_eq]
        exact measurable_const.indicator hS
      have hΔY_meas (i j : Fin (m n)) :
          Measurable fun ω₀ : Fin (m n) → (Fin 2 → ℝ) × ℝ ↦
            empDeltaY (fun k ↦ Y_samp n k ω₀) i j := by
        simp_rw [empDeltaY_def, deltaY_def, closedMetricBall_def]
        refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
        have hS : MeasurableSet {ω₀ : Fin (m n) → (Fin 2 → ℝ) × ℝ |
            dist (Y_samp n k ω₀) (Y_samp n i ω₀) ≤
              dist (Y_samp n j ω₀) (Y_samp n i ω₀)} :=
          measurableSet_le ((hY_meas k).dist (hY_meas i)) ((hY_meas j).dist (hY_meas i))
        have hind_eq : (fun ω₀ ↦ (Metric.closedBall (Y_samp n i ω₀)
            (dist (Y_samp n j ω₀) (Y_samp n i ω₀))).indicator (fun _ ↦ (1 : ℝ))
              (Y_samp n k ω₀)) =
            {ω₀ | dist (Y_samp n k ω₀) (Y_samp n i ω₀) ≤
              dist (Y_samp n j ω₀) (Y_samp n i ω₀)}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω₀; by_cases h : Y_samp n k ω₀ ∈ Metric.closedBall (Y_samp n i ω₀)
              (dist (Y_samp n j ω₀) (Y_samp n i ω₀)) <;>
            simp [Metric.mem_closedBall] at h ⊢ <;> simp [h]
        rw [hind_eq]
        exact measurable_const.indicator hS
      have hδXY_meas (r : Fin 2) (i j k : Fin (m n)) :
          Measurable fun ω₀ : Fin (m n) → (Fin 2 → ℝ) × ℝ ↦
            deltaXY (fun k' ↦ X_samp n k' ω₀ r) (fun k' ↦ Y_samp n k' ω₀) i j k := by
        simp_rw [deltaXY_def, deltaX_def, deltaY_def, closedMetricBall_def]
        have hSx : MeasurableSet {ω₀ : Fin (m n) → (Fin 2 → ℝ) × ℝ |
            dist (X_samp n k ω₀ r) (X_samp n i ω₀ r) ≤
              dist (X_samp n j ω₀ r) (X_samp n i ω₀ r)} :=
          measurableSet_le ((hX_meas r k).dist (hX_meas r i)) ((hX_meas r j).dist (hX_meas r i))
        have hSy : MeasurableSet {ω₀ : Fin (m n) → (Fin 2 → ℝ) × ℝ |
            dist (Y_samp n k ω₀) (Y_samp n i ω₀) ≤
              dist (Y_samp n j ω₀) (Y_samp n i ω₀)} :=
          measurableSet_le ((hY_meas k).dist (hY_meas i)) ((hY_meas j).dist (hY_meas i))
        have hx_m : Measurable fun ω₀ ↦ (Metric.closedBall (X_samp n i ω₀ r)
            (dist (X_samp n j ω₀ r) (X_samp n i ω₀ r))).indicator (fun _ ↦ (1 : ℝ))
              (X_samp n k ω₀ r) := by
          have hx_eq : (fun ω₀ ↦ (Metric.closedBall (X_samp n i ω₀ r)
              (dist (X_samp n j ω₀ r) (X_samp n i ω₀ r))).indicator (fun _ ↦ (1 : ℝ))
                (X_samp n k ω₀ r)) =
              {ω₀ | dist (X_samp n k ω₀ r) (X_samp n i ω₀ r) ≤
                dist (X_samp n j ω₀ r) (X_samp n i ω₀ r)}.indicator (fun _ ↦ (1 : ℝ)) := by
            ext ω₀; by_cases h : X_samp n k ω₀ r ∈ Metric.closedBall (X_samp n i ω₀ r)
                (dist (X_samp n j ω₀ r) (X_samp n i ω₀ r)) <;>
              simp [Metric.mem_closedBall] at h ⊢ <;> simp [h]
          rw [hx_eq]; exact measurable_const.indicator hSx
        have hy_m : Measurable fun ω₀ ↦ (Metric.closedBall (Y_samp n i ω₀)
            (dist (Y_samp n j ω₀) (Y_samp n i ω₀))).indicator (fun _ ↦ (1 : ℝ))
              (Y_samp n k ω₀) := by
          have hy_eq : (fun ω₀ ↦ (Metric.closedBall (Y_samp n i ω₀)
              (dist (Y_samp n j ω₀) (Y_samp n i ω₀))).indicator (fun _ ↦ (1 : ℝ))
                (Y_samp n k ω₀)) =
              {ω₀ | dist (Y_samp n k ω₀) (Y_samp n i ω₀) ≤
                dist (Y_samp n j ω₀) (Y_samp n i ω₀)}.indicator (fun _ ↦ (1 : ℝ)) := by
            ext ω₀; by_cases h : Y_samp n k ω₀ ∈ Metric.closedBall (Y_samp n i ω₀)
                (dist (Y_samp n j ω₀) (Y_samp n i ω₀)) <;>
              simp [Metric.mem_closedBall] at h ⊢ <;> simp [h]
          rw [hy_eq]; exact measurable_const.indicator hSy
        exact hx_m.mul hy_m
      have hemp_meas (r : Fin 2) :
          Measurable fun ω₀ : Fin (m n) → (Fin 2 → ℝ) × ℝ ↦
            empBallCodiffSq (fun k ↦ X_samp n k ω₀ r) (fun k ↦ Y_samp n k ω₀) := by
        simp_rw [empBallCodiffSq_def]
        refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
          Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
        have hDxy : Measurable fun ω₀ ↦
            empDeltaXY (fun k ↦ X_samp n k ω₀ r) (fun k ↦ Y_samp n k ω₀) i j := by
          simp_rw [empDeltaXY_def]
          exact measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ hδXY_meas r i j k)
        have hN : Measurable fun ω₀ ↦
            empCountXY (fun k ↦ X_samp n k ω₀ r) (fun k ↦ Y_samp n k ω₀) i j := by
          simp_rw [empCountXY_def]
          exact Finset.measurable_sum Finset.univ fun k _ ↦ hδXY_meas r i j k
        have hκ : Measurable fun ω₀ ↦
            empLocalCodiff (fun k ↦ X_samp n k ω₀ r) (fun k ↦ Y_samp n k ω₀) i j := by
          simp_rw [empLocalCodiff_def]
          refine Measurable.ite (measurableSet_eq_fun hN measurable_const) measurable_const ?_
          have h1 := hN.inv.mul (Finset.measurable_sum Finset.univ fun k _ ↦
            (hδXY_meas r i j k).mul
              (Real.continuous_cos.measurable.comp ((hX_meas r k).sub (hY_meas k))))
          have h2 := hN.inv.mul (Finset.measurable_sum Finset.univ fun k _ ↦
            (hδXY_meas r i j k).mul (Real.continuous_cos.measurable.comp (hX_meas r k)))
          have h3 := hN.inv.mul (Finset.measurable_sum Finset.univ fun k _ ↦
            (hδXY_meas r i j k).mul (Real.continuous_cos.measurable.comp (hY_meas k)))
          exact h1.sub (h2.mul h3)
        exact ((hDxy.sub ((hΔX_meas r i j).mul (hΔY_meas i j))).pow_const 2).mul hκ
      have hE_eq : E = ⋂ r : Fin 2, {ω₀ |
          |empBallCodiffSq (fun k ↦ X_samp n k ω₀ r) (fun k ↦ Y_samp n k ω₀) -
            ballCodiffSq (screeningWitnessLaw.map fun w ↦ (w.1 r, w.2))| ≤ ε n} := by
        ext ω₀; simp [E]
      have hE_meas : MeasurableSet E := by
        rw [hE_eq]
        exact MeasurableSet.iInter fun r ↦
          measurableSet_le (continuous_abs.measurable.comp ((hemp_meas r).sub measurable_const))
            measurable_const
      have hcompl := probReal_compl_eq_one_sub (μ := Pn n) hE_meas
      rw [hE_compl] at hcompl
      linarith [hbad_bound n]
    have hlim_lo : Tendsto (fun n : ℕ ↦ 1 - 5 / (4 * (n + 1 : ℝ) ^ 2)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num) |>.comp h1
      have hdenom : Tendsto (fun n : ℕ ↦ 4 * ((n : ℝ) + 1) ^ 2) atTop atTop :=
        h2.const_mul_atTop (by norm_num)
      have h0 : Tendsto (fun n : ℕ ↦ 5 / (4 * (n + 1 : ℝ) ^ 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hdenom
      simpa using tendsto_const_nhds.sub h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds
      (Eventually.of_forall hgood_ge) (Eventually.of_forall fun n ↦ measureReal_le_one)
  refine ⟨m, c, ε, d, hc_pos, hoc, hsep, hAd, herr, ?_⟩
  have hmain := (tendsto_measureReal_topSelectedSet_sure_screening hc_pos hoc hsep_fin hAd_fin
    herr).1
  simpa only [← hA_coe, Finset.coe_subset] using hmain

end Witness

end Papers.arxiv_2607_20821
