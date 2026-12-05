module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pokou Nagacy, Berenger Akon Kpata, Nouffou
   Diarra, "Boundedness of the Hardy-Littlewood maximal operator on generalized fofana spaces",
   arXiv:2605.21670, https://arxiv.org/abs/2605.21670v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.MeasureTheory.Integral.MaximalFunction
public import Papers.arxiv_2605_21670.FofanaSpace

import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Boundedness of the Hardy–Littlewood Maximal Operator on Generalized Fofana Spaces

This module formalizes Section 3 of Nagacy, Kpata, and Diarra (`arXiv:2605.21670v1`): the
boundedness of the centered Hardy–Littlewood maximal operator `TauCeti.maximalFunction volume` on
generalized Fofana spaces `(L^q, L^p)^φ(ℝ^d)` for `1 < q ≤ p ≤ ∞` under the tail integral
condition (3.1), together with its specializations to classical Fofana spaces (`φ(r) = r ^ (-d/α)`),
Nakai's generalized Morrey spaces (`p = ∞`), and non-power-law logarithmic weights.

## Main declarations

* `maximalFunction_indicator_ball_le_one`, `maximalFunction_indicator_ball_le_dyadic`:
  pointwise global and dyadic annular decay estimates for `M(χ_{B(y, r)})`.
* `lintegral_univ_eq_ball_add_tsum_annulus`, `eLpNorm_maximalFunction_restrict_ball_rpow_le`,
  `eContAmalgamNorm_rpow_maximalFunction_le_dyadic`:
  Fefferman–Stein weighted maximal inequality on balls (Eq. (3.2)) and the Chiarenza–Frasca
  dyadic amalgam estimate for `_r‖Mf‖_{q,p}^q`.
* `eContFofanaNorm_maximalFunction_le`, `genFofanaSpace_maximalFunction_mem_and_le`:
  main boundedness theorem (Theorem 3.1) `‖Mf‖_{(L^q, L^p)^φ} ≤ C * ‖f‖_{(L^q, L^p)^φ}`.
* `eContFofanaNorm_maximalFunction_powerFofanaWeight_le`,
  `eContFofanaNorm_maximalFunction_exponent_top_le`,
  `eContFofanaNorm_maximalFunction_logFofanaWeight_le`,
  `maximalFunction_bounded_nonvacuous_on_ball`:
  specializations to classical Fofana spaces (Feuto 2014) and generalized Morrey spaces
  (Nakai 1994) in Remark 3.2, logarithmic benchmark boundedness, and joint intended-domain
  non-vacuity on ball indicators.

## Source correspondence

Read against `arXiv:2605.21670`
(`Nagacy-Kpata-Diarra_manuscript-generalized-Fofana-spaces.tex`, `arXiv:2605.21670v1`):

* Fefferman–Stein ball estimate (3.2) (`\label{rel 8}`, lines 377–380) and dyadic amalgam bound
  (line 382): `maximalFunction_indicator_ball_le_one`,
  `maximalFunction_indicator_ball_le_dyadic`, `eLpNorm_maximalFunction_restrict_ball_rpow_le`,
  `eContAmalgamNorm_rpow_maximalFunction_le_dyadic`.
* Theorem 3.1 (`\label{theo 1}`, lines 348–354, 374–422): `eContFofanaNorm_maximalFunction_le`,
  `genFofanaSpace_maximalFunction_mem_and_le`.
* Remark 3.2 (`\label{R10}`, lines 355–357): `eContFofanaNorm_maximalFunction_powerFofanaWeight_le`,
  `eContFofanaNorm_maximalFunction_exponent_top_le`.

## Formalization Notes
None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_21670

/-! ### 1. Pointwise Decay of the Maximal Function of a Ball Indicator -/

section BallIndicatorMaximal

private lemma volume_ball_zero_euclidean (d : ℕ) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * ENNReal.ofReal (r ^ d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have huniv : ∀ s : ℝ, 0 < s → Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) s = Set.univ :=
      fun s hs ↦ Set.eq_univ_of_forall fun x ↦ by
        rw [Subsingleton.elim x 0, Metric.mem_ball, dist_self]; exact hs
    simp [huniv r hr, huniv 1 one_pos]
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [(volume : Measure (EuclideanSpace ℝ (Fin d))).addHaar_ball
      (0 : EuclideanSpace ℝ (Fin d)) hr.le, finrank_euclideanSpace_fin, mul_comm]

/-- Global `L^∞` bound `M(χ_{B(y, r)})(x) ≤ 1` for the centered Hardy–Littlewood maximal function
of a ball indicator. -/
theorem maximalFunction_indicator_ball_le_one {d : ℕ} (y x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    TauCeti.maximalFunction volume ((Metric.ball y r).indicator (fun _ ↦ (1 : ℝ))) x ≤ 1 := by
  refine TauCeti.maximalFunction_le fun ρ _ ↦ ?_
  calc ⨍⁻ z in Metric.ball x ρ,
          ‖(Metric.ball y r).indicator (fun _ ↦ (1 : ℝ)) z‖ₑ ∂volume
      ≤ ⨍⁻ _ in Metric.ball x ρ, (1 : ℝ≥0∞) ∂volume := by
        refine setLAverage_mono_ae _ (ae_of_all _ fun z ↦ ?_)
        by_cases hz : z ∈ Metric.ball y r <;> simp [hz]
    _ ≤ essSup (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ≥0∞)) volume :=
        setLAverage_le_essSup _ _
    _ ≤ 1 := essSup_le_of_ae_le _ (.of_forall fun _ ↦ le_rfl)

/-- Annular decay bound for the maximal function of a ball indicator: for `r > 0`, `k : ℕ`, and
`x ∉ B(y, 2 ^ (k + 1) * r)`, `M(χ_{B(y, r)})(x) ≤ (2 ^ (k * d))⁻¹`. -/
theorem maximalFunction_indicator_ball_le_dyadic {d : ℕ} {y x : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) {k : ℕ} (hx : x ∉ Metric.ball y ((2 : ℝ) ^ (k + 1) * r)) :
    TauCeti.maximalFunction volume ((Metric.ball y r).indicator (fun _ ↦ (1 : ℝ))) x ≤
      ((2 : ℝ≥0∞) ^ (k * d))⁻¹ := by
  refine TauCeti.maximalFunction_le fun ρ _ ↦ ?_
  rcases le_or_gt ρ ((2 : ℝ) ^ k * r) with hρ_le | hρ_gt
  · have hdisj : Disjoint (Metric.ball x ρ) (Metric.ball y r) := by
      rw [Set.disjoint_left]
      intro z hzx hzy
      apply hx
      rw [Metric.mem_ball] at hzx hzy ⊢
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hr_le : r ≤ (2 : ℝ) ^ k * r := by nlinarith
      calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
        _ < ρ + r :=
            add_lt_add (by simpa [dist_comm] using hzx) (by simpa [dist_comm] using hzy)
        _ ≤ (2 : ℝ) ^ k * r + (2 : ℝ) ^ k * r := add_le_add hρ_le hr_le
        _ = (2 : ℝ) ^ (k + 1) * r := by ring
    have hzero : ∫⁻ z in Metric.ball x ρ,
        ‖(Metric.ball y r).indicator (fun _ ↦ (1 : ℝ)) z‖ₑ ∂volume = 0 := by
      rw [lintegral_eq_zero_iff (measurable_const.indicator measurableSet_ball).eNorm]
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      simp [Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hz)]
    simp [setLAverage_eq, hzero]
  · have hnum : ∫⁻ z in Metric.ball x ρ,
        ‖(Metric.ball y r).indicator (fun _ ↦ (1 : ℝ)) z‖ₑ ∂volume ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
      calc ∫⁻ z in Metric.ball x ρ,
              ‖(Metric.ball y r).indicator (fun _ ↦ (1 : ℝ)) z‖ₑ ∂volume
          ≤ ∫⁻ _ in Metric.ball y r, (1 : ℝ≥0∞) ∂volume := by
            rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
            refine lintegral_mono fun z ↦ ?_
            by_cases hzx : z ∈ Metric.ball x ρ <;> by_cases hzy : z ∈ Metric.ball y r <;>
              simp [hzx, hzy]
        _ = volume (Metric.ball y r) := setLIntegral_one _
        _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) :=
            (volume : Measure (EuclideanSpace ℝ (Fin d))).addHaar_ball_center y r
    have hden : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((2 : ℝ) ^ k * r)) ≤
        volume (Metric.ball x ρ) := by
      calc volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((2 : ℝ) ^ k * r))
          = volume (Metric.ball x ((2 : ℝ) ^ k * r)) :=
              ((volume : Measure (EuclideanSpace ℝ (Fin d))).addHaar_ball_center x
                ((2 : ℝ) ^ k * r)).symm
        _ ≤ volume (Metric.ball x ρ) := measure_mono (Metric.ball_subset_ball hρ_gt.le)
    let V : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * ENNReal.ofReal (r ^ d)
    have hV0 : V ≠ 0 := mul_ne_zero
      (Metric.measure_ball_pos volume 0 one_pos).ne'
      (ENNReal.ofReal_pos.mpr (pow_pos hr d)).ne'
    have hVtop : V ≠ ∞ := ENNReal.mul_ne_top measure_ball_lt_top.ne ENNReal.ofReal_ne_top
    have hden_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((2 : ℝ) ^ k * r)) =
        V * (2 : ℝ≥0∞) ^ (k * d) := by
      have hk_pos : 0 < (2 : ℝ) ^ k * r := by positivity
      rw [volume_ball_zero_euclidean d hk_pos, mul_pow,
        ENNReal.ofReal_mul (pow_nonneg (by positivity) d),
        ← pow_mul, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
      dsimp [V]
      ring
    rw [setLAverage_eq]
    calc (∫⁻ z in Metric.ball x ρ,
              ‖(Metric.ball y r).indicator (fun _ ↦ (1 : ℝ)) z‖ₑ ∂volume) /
            volume (Metric.ball x ρ)
        ≤ V / (V * (2 : ℝ≥0∞) ^ (k * d)) := by
          have hnum' : ∫⁻ z in Metric.ball x ρ,
              ‖(Metric.ball y r).indicator (fun _ ↦ (1 : ℝ)) z‖ₑ ∂volume ≤ V := by
            dsimp [V]
            rwa [← volume_ball_zero_euclidean d hr]
          have hden' : V * (2 : ℝ≥0∞) ^ (k * d) ≤ volume (Metric.ball x ρ) := hden_eq ▸ hden
          exact ENNReal.div_le_div hnum' hden'
      _ ≤ ((2 : ℝ≥0∞) ^ (k * d))⁻¹ := by
          rw [ENNReal.div_le_iff_le_mul
            (.inl (mul_ne_zero hV0 (pow_ne_zero _ (by norm_num))))
            (.inl (ENNReal.mul_ne_top hVtop (ENNReal.pow_ne_top (by norm_num)))),
            mul_left_comm, ENNReal.inv_mul_cancel (pow_ne_zero _ (by norm_num))
              (ENNReal.pow_ne_top (by norm_num)), mul_one]

end BallIndicatorMaximal

/-! ### 2. Dyadic Annular Decomposition and Continuous Amalgam Estimate -/

section DyadicAmalgamEstimate

/-- Decomposition of an integral over `ℝ^d` into `B(y, 2r)` and the dyadic annuli
`B(y, 2 ^ (k + 2) * r) \ B(y, 2 ^ (k + 1) * r)` (`k : ℕ`). -/
theorem lintegral_univ_eq_ball_add_tsum_annulus {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ x, g x ∂volume =
      (∫⁻ x in Metric.ball y (2 * r), g x ∂volume) +
        ∑' k : ℕ,
          ∫⁻ x in Metric.ball y ((2 : ℝ) ^ (k + 2) * r) \
            Metric.ball y ((2 : ℝ) ^ (k + 1) * r), g x ∂volume := by
  let B0 : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y (2 * r)
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
    Metric.ball y ((2 : ℝ) ^ (k + 2) * r) \ Metric.ball y ((2 : ℝ) ^ (k + 1) * r)
  have hA_meas : ∀ k, MeasurableSet (A k) := fun _ ↦
    measurableSet_ball.diff measurableSet_ball
  have hA_disj : Pairwise fun j k ↦ Disjoint (A j) (A k) := by
    have hlt : ∀ {j k : ℕ}, j < k → Disjoint (A j) (A k) := by
      intro j k hjk
      rw [Set.disjoint_left]
      intro x hxj hxk
      have hpow : (2 : ℝ) ^ (j + 2) * r ≤ (2 : ℝ) ^ (k + 1) * r := by
        have hle : j + 2 ≤ k + 1 := by omega
        gcongr
        norm_num
      exact hxk.2 (Metric.ball_subset_ball hpow hxj.1)
    intro j k hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt h
    · exact (hlt h).symm
  have hB0_disj : Disjoint B0 (⋃ k : ℕ, A k) := by
    rw [Set.disjoint_iUnion_right]
    intro k
    rw [Set.disjoint_left]
    intro x hx0 hxk
    have hpow : 2 * r ≤ (2 : ℝ) ^ (k + 1) * r := by
      have h1 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (k + 1) := by
        gcongr
        · norm_num
        · omega
      simpa using mul_le_mul_of_nonneg_right h1 hr.le
    exact hxk.2 (Metric.ball_subset_ball hpow hx0)
  have huniv : B0 ∪ ⋃ k : ℕ, A k = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hx0 : x ∈ B0
    · exact Or.inl hx0
    · refine Or.inr (Set.mem_iUnion.mpr ?_)
      have hex : ∃ n : ℕ, x ∈ Metric.ball y ((2 : ℝ) ^ (n + 2) * r) := by
        obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)) (dist x y / r + 1)).exists
        refine ⟨N, ?_⟩
        rw [Metric.mem_ball]
        have hlt : dist x y / r < (2 : ℝ) ^ (N + 2) := by
          have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 2) := by
            gcongr
            · norm_num
            · omega
          linarith
        exact (div_lt_iff₀ hr).mp hlt
      classical
      let k := Nat.find hex
      have hk1 : x ∈ Metric.ball y ((2 : ℝ) ^ (k + 2) * r) := Nat.find_spec hex
      have hk2 : x ∉ Metric.ball y ((2 : ℝ) ^ (k + 1) * r) := by
        cases h : k with
        | zero => simpa [B0] using hx0
        | succ m =>
          have hmin := Nat.find_min hex (m := m) (by omega)
          simpa using hmin
      exact ⟨k, hk1, hk2⟩
  calc ∫⁻ x, g x ∂volume
      = ∫⁻ x in (B0 ∪ ⋃ k : ℕ, A k), g x ∂volume := by rw [huniv, Measure.restrict_univ]
    _ = (∫⁻ x in B0, g x ∂volume) + ∫⁻ x in ⋃ k : ℕ, A k, g x ∂volume :=
        lintegral_union (MeasurableSet.iUnion hA_meas) hB0_disj
    _ = (∫⁻ x in B0, g x ∂volume) + ∑' k : ℕ, ∫⁻ x in A k, g x ∂volume := by
        rw [lintegral_iUnion hA_meas hA_disj]

/-- Ball-wise `L^q` estimate for the maximal function via the Fefferman–Stein weighted maximal
inequality (Eq. (3.2) `\label{rel 8}`) and annular decomposition: for `1 < q < ∞`, `r > 0`, and
`y ∈ ℝ^d`,
`‖Mf‖_{L^q(B(y, r))}^q ≤
  C_{FS}(d, q) * (‖f‖_{L^q(B(y, 2r))}^q + ∑' k, (2^(k*d))⁻¹ ‖f‖_{L^q(B(y, 2^(k+2)r))}^q)`. -/
theorem eLpNorm_maximalFunction_restrict_ball_rpow_le {d : ℕ} {q : ℝ≥0∞}
    (hq1 : 1 < q) (hq_top : q ≠ ∞) {r : ℝ} (hr : 0 < r) (y : EuclideanSpace ℝ (Fin d))
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {f : EuclideanSpace ℝ (Fin d) → ε} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (TauCeti.maximalFunction volume f) q (volume.restrict (Metric.ball y r)) ^ q.toReal ≤
      (ENNReal.ofReal (2 * q.toReal * (2 : ℝ) ^ (q.toReal - 1) / (q.toReal - 1)) *
          (5 : ℝ≥0∞) ^ d) *
        (eLpNorm f q (volume.restrict (Metric.ball y (2 * r))) ^ q.toReal +
          ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (k * d))⁻¹ *
            eLpNorm f q (volume.restrict (Metric.ball y ((2 : ℝ) ^ (k + 2) * r))) ^ q.toReal) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hq_gt1 : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq1
  let χ : EuclideanSpace ℝ (Fin d) → ℝ := (Metric.ball y r).indicator (fun _ ↦ (1 : ℝ))
  have hχ_meas : Measurable χ := measurable_const.indicator measurableSet_ball
  have hM_meas : Measurable (TauCeti.maximalFunction volume f) :=
    TauCeti.measurable_maximalFunction volume f
  have hMχ_meas : Measurable (TauCeti.maximalFunction volume χ) :=
    TauCeti.measurable_maximalFunction volume χ
  have h_lhs : eLpNorm (TauCeti.maximalFunction volume f) q
      (volume.restrict (Metric.ball y r)) ^ q.toReal =
      ∫⁻ x, TauCeti.maximalFunction volume f x ^ q.toReal * ‖χ x‖ₑ ∂volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hM_meas.aestronglyMeasurable.restrict,
      ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq_pos.ne', ENNReal.rpow_one,
      ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Metric.ball y r <;> simp [χ, hx]
  have hFS := TauCeti.lintegral_rpow_maximalFunction_mul_le volume hf.eNorm
    hχ_meas.eNorm.aemeasurable hq_gt1
  simp only [finrank_euclideanSpace_fin, TauCeti.maximalFunction_enorm] at hFS
  have h_rhs_decomp : ∫⁻ x, ‖f x‖ₑ ^ q.toReal * TauCeti.maximalFunction volume χ x ∂volume ≤
      eLpNorm f q (volume.restrict (Metric.ball y (2 * r))) ^ q.toReal +
        ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (k * d))⁻¹ *
          eLpNorm f q (volume.restrict (Metric.ball y ((2 : ℝ) ^ (k + 2) * r))) ^ q.toReal := by
    rcases hf.eNorm with ⟨f₀, hf₀_meas, hf₀_ae⟩
    have hcongr1 : ∫⁻ x, ‖f x‖ₑ ^ q.toReal * TauCeti.maximalFunction volume χ x ∂volume =
        ∫⁻ x, f₀ x ^ q.toReal * TauCeti.maximalFunction volume χ x ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [hf₀_ae] with x hx
      rw [hx]
    have hpow_ball : ∀ s : ℝ,
        ∫⁻ x in Metric.ball y s, f₀ x ^ q.toReal ∂volume =
          eLpNorm f q (volume.restrict (Metric.ball y s)) ^ q.toReal := fun s ↦ by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf.restrict,
        ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq_pos.ne', ENNReal.rpow_one]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hf₀_ae] with x hx
      rw [hx]
    rw [hcongr1, lintegral_univ_eq_ball_add_tsum_annulus y hr _]
    refine add_le_add ?_ (tsum_le_tsum fun k ↦ ?_)
    · rw [← hpow_ball (2 * r)]
      refine setLIntegral_mono' measurableSet_ball fun x _ ↦ ?_
      exact mul_le_of_le_one_right bot_le (maximalFunction_indicator_ball_le_one y x r)
    · rw [← hpow_ball ((2 : ℝ) ^ (k + 2) * r),
        ← lintegral_const_mul _ (hf₀_meas.pow_const q.toReal)]
      calc ∫⁻ x in Metric.ball y ((2 : ℝ) ^ (k + 2) * r) \
                Metric.ball y ((2 : ℝ) ^ (k + 1) * r),
              f₀ x ^ q.toReal * TauCeti.maximalFunction volume χ x ∂volume
          ≤ ∫⁻ x in Metric.ball y ((2 : ℝ) ^ (k + 2) * r) \
                Metric.ball y ((2 : ℝ) ^ (k + 1) * r),
              ((2 : ℝ≥0∞) ^ (k * d))⁻¹ * f₀ x ^ q.toReal ∂volume := by
            refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball)
              fun x hx ↦ ?_
            rw [mul_comm]
            exact mul_le_mul_left (maximalFunction_indicator_ball_le_dyadic hr hx.2)
              (f₀ x ^ q.toReal)
        _ ≤ ∫⁻ x in Metric.ball y ((2 : ℝ) ^ (k + 2) * r),
              ((2 : ℝ≥0∞) ^ (k * d))⁻¹ * f₀ x ^ q.toReal ∂volume :=
            lintegral_mono_set Set.sdiff_subset
  rw [h_lhs]
  exact hFS.trans (mul_le_mul_right h_rhs_decomp _)

/-- Constant left-multiplication homogeneity of `eLpNorm` for `ℝ≥0∞`-valued measurable
functions. -/
private lemma eLpNorm_const_mul_ennreal {d : ℕ} (c : ℝ≥0∞) {s : ℝ≥0∞}
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    eLpNorm (fun y ↦ c * g y) s volume = c * eLpNorm g s volume := by
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [eLpNorm_exponent_zero, eLpNorm_exponent_zero, mul_zero]
    · exact hg.aestronglyMeasurable
    · exact (hg.const_mul c).aestronglyMeasurable
  rcases eq_or_ne s ∞ with rfl | hs_top
  · rw [eLpNorm_exponent_top (hg.const_mul c).aestronglyMeasurable,
      eLpNorm_exponent_top hg.aestronglyMeasurable,
      eLpNormEssSup_eq_essSup_eNorm, eLpNormEssSup_eq_essSup_eNorm]
    simp only [eNorm_eq_self]
    exact ENNReal.essSup_const_mul
  · have hs_pos : 0 < s.toReal := ENNReal.toReal_pos hs0 hs_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 hs_top (hg.const_mul c).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 hs_top hg.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    have h_int : ∫⁻ y, (c * g y) ^ s.toReal ∂volume =
        c ^ s.toReal * ∫⁻ y, g y ^ s.toReal ∂volume := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le]
      exact lintegral_const_mul _ (hg.pow_const s.toReal)
    rw [h_int, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hs_pos.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hs_pos.ne', ENNReal.rpow_one]

/-- Countable Minkowski inequality on `ℝ≥0∞`-valued measurable functions for all `1 ≤ s ≤ ∞`. -/
private lemma eLpNorm_tsum_le_nat {d : ℕ} {s : ℝ≥0∞} (hs1 : 1 ≤ s)
    {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hu : ∀ k, Measurable (u k)) :
    eLpNorm (fun y ↦ ∑' k : ℕ, u k y) s volume ≤ ∑' k : ℕ, eLpNorm (u k) s volume := by
  rcases eq_or_ne s ∞ with rfl | hs_top
  · rw [eLpNorm_exponent_top (Measurable.tsum hu).aestronglyMeasurable,
      eLpNormEssSup_eq_essSup_eNorm]
    simp only [eNorm_eq_self]
    refine essSup_le_of_ae_le _ ?_
    have hae : ∀ᵐ y ∂volume, ∀ k : ℕ, u k y ≤ eLpNorm (u k) ∞ volume := by
      rw [ae_all_iff]
      intro k
      have hk := ae_le_eLpNormEssSup (f := u k) (μ := volume)
      rw [← eLpNorm_exponent_top (hu k).aestronglyMeasurable] at hk
      filter_upwards [hk] with y hy
      simpa only [eNorm_eq_self] using hy
    filter_upwards [hae] with y hy
    exact tsum_le_tsum hy
  · have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs1).ne'
    have hs_pos : 0 < s.toReal := ENNReal.toReal_pos hs0 hs_top
    let S : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun N y ↦ ∑ k ∈ Finset.range N, u k y
    have hS_meas : ∀ N, Measurable (S N) := fun N ↦
      Finset.measurable_sum (Finset.range N) fun k _ ↦ hu k
    have hS_mono : Monotone fun N ↦ fun y ↦ S N y ^ s.toReal := fun M N hMN y ↦
      ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hMN)) hs_pos.le
    have hS_sup : ∀ y, (∑' k : ℕ, u k y) ^ s.toReal = ⨆ N : ℕ, S N y ^ s.toReal := fun y ↦ by
      rw [ENNReal.tsum_eq_iSup_nat]
      exact OrderIso.map_iSup (ENNReal.orderIsoRpow s.toReal hs_pos) (fun N ↦ S N y)
    have h_int : ∫⁻ y, (∑' k : ℕ, u k y) ^ s.toReal ∂volume ≤
        (∑' k : ℕ, eLpNorm (u k) s volume) ^ s.toReal := by
      simp_rw [hS_sup]
      rw [lintegral_iSup (fun N ↦ (hS_meas N).pow_const s.toReal) hS_mono]
      refine iSup_le fun N ↦ ?_
      have hN_eq : ∫⁻ y, S N y ^ s.toReal ∂volume = eLpNorm (S N) s volume ^ s.toReal := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 hs_top (hS_meas N).aestronglyMeasurable,
          ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hs_pos.ne', ENNReal.rpow_one]
        simp only [eNorm_eq_self]
      rw [hN_eq]
      refine ENNReal.rpow_le_rpow ?_ hs_pos.le
      calc eLpNorm (S N) s volume
          ≤ ∑ k ∈ Finset.range N, eLpNorm (u k) s volume := by
            dsimp [S]
            have hsum_fn : (fun y ↦ ∑ k ∈ Finset.range N, u k y) = ∑ k ∈ Finset.range N, u k := by
              ext y; simp
            rw [hsum_fn]
            exact eLpNorm_sum_le (f := u) (s := Finset.range N) (p := s) (μ := volume) hs1
        _ ≤ ∑' k : ℕ, eLpNorm (u k) s volume := sum_le_tsum (Finset.range N)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 hs_top
      (Measurable.tsum hu).aestronglyMeasurable]
    simp only [eNorm_eq_self]
    calc (∫⁻ y, (∑' k : ℕ, u k y) ^ s.toReal ∂volume) ^ (1 / s.toReal)
        ≤ ((∑' k : ℕ, eLpNorm (u k) s volume) ^ s.toReal) ^ (1 / s.toReal) :=
          ENNReal.rpow_le_rpow h_int (one_div_nonneg.mpr hs_pos.le)
      _ = ∑' k : ℕ, eLpNorm (u k) s volume := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hs_pos.ne', ENNReal.rpow_one]

/-- Power-rescaling identity `‖h‖_p ^ q = ‖h ^ q‖_{p / q}` for `1 < q ≤ p ≤ ∞`, `q ≠ ∞`, and
measurable `h : ℝ^d → ℝ≥0∞`. -/
private lemma eLpNorm_rpow_eq_eLpNorm_div {d : ℕ} {q p : ℝ≥0∞}
    (hq1 : 1 < q) (hq_top : q ≠ ∞) (hqp : q ≤ p)
    {h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hh : Measurable h) :
    eLpNorm h p volume ^ q.toReal = eLpNorm (fun y ↦ h y ^ q.toReal) (p / q) volume := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans (hq1.trans_le hqp)).ne'
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [ENNReal.top_div_of_ne_top hq_top,
      eLpNorm_exponent_top hh.aestronglyMeasurable,
      eLpNorm_exponent_top (hh.pow_const q.toReal).aestronglyMeasurable,
      eLpNormEssSup_eq_essSup_eNorm, eLpNormEssSup_eq_essSup_eNorm]
    simp only [eNorm_eq_self]
    refine le_antisymm ?_ ?_
    · refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
      have hae : ∀ᵐ y ∂volume, h y ≤ t ^ q.toReal⁻¹ := by
        filter_upwards [ae_le_essSup (f := fun y ↦ h y ^ q.toReal) (μ := volume)] with y hy
        have hy' : h y ^ q.toReal ≤ t := hy.trans ht.le
        calc h y = (h y ^ q.toReal) ^ q.toReal⁻¹ := by
              rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq_pos.ne', ENNReal.rpow_one]
          _ ≤ t ^ q.toReal⁻¹ := ENNReal.rpow_le_rpow hy' (inv_nonneg.mpr hq_pos.le)
      calc essSup h volume ^ q.toReal
          ≤ (t ^ q.toReal⁻¹) ^ q.toReal :=
            ENNReal.rpow_le_rpow (essSup_le_of_ae_le _ hae) hq_pos.le
        _ = t := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hq_pos.ne', ENNReal.rpow_one]
    · refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_le_essSup (f := h) (μ := volume)] with y hy
      exact ENNReal.rpow_le_rpow hy hq_pos.le
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hs0 : p / q ≠ 0 := ENNReal.div_ne_zero.2 ⟨hp0, hq_top⟩
    have hs_top : p / q ≠ ∞ := ENNReal.div_ne_top hp_top hq0
    have hs_toReal : (p / q).toReal = p.toReal / q.toReal := ENNReal.toReal_div p q
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hh.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 hs_top
        (hh.pow_const q.toReal).aestronglyMeasurable]
    simp only [eNorm_eq_self, hs_toReal, ← ENNReal.rpow_mul]
    congr 1
    · refine lintegral_congr fun y ↦ ?_
      rw [mul_div_cancel₀ _ hq_pos.ne']
    · field_simp [hp_pos.ne', hq_pos.ne']

/-- Chiarenza–Frasca dyadic amalgam inequality for the maximal operator (paper line 382): for
`1 < q ≤ p ≤ ∞`, `q ≠ ∞`, `r > 0`, and `AEStronglyMeasurable` `f`,
`(_r‖Mf‖_{q, p})^q ≤
  C_{FS}(d, q) * ((_{2r}‖f‖_{q, p})^q + ∑' k, (2^(k*d))⁻¹ (_{2^(k+2)r}‖f‖_{q, p})^q)`. -/
theorem eContAmalgamNorm_rpow_maximalFunction_le_dyadic {d : ℕ} {q p : ℝ≥0∞}
    (hq1 : 1 < q) (hq_top : q ≠ ∞) (hqp : q ≤ p) {r : ℝ} (hr : 0 < r)
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {f : EuclideanSpace ℝ (Fin d) → ε} (hf : AEStronglyMeasurable f volume) :
    eContAmalgamNorm q p r (TauCeti.maximalFunction volume f) ^ q.toReal ≤
      (ENNReal.ofReal (2 * q.toReal * (2 : ℝ) ^ (q.toReal - 1) / (q.toReal - 1)) *
          (5 : ℝ≥0∞) ^ d) *
        (eContAmalgamNorm q p (2 * r) f ^ q.toReal +
          ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (k * d))⁻¹ *
            eContAmalgamNorm q p ((2 : ℝ) ^ (k + 2) * r) f ^ q.toReal) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hs1 : 1 ≤ p / q := by
    rw [ENNReal.le_div_iff_mul_le (.inl hq0) (.inl hq_top), one_mul]
    exact hqp
  let C_FS : ℝ≥0∞ :=
    ENNReal.ofReal (2 * q.toReal * (2 : ℝ) ^ (q.toReal - 1) / (q.toReal - 1)) * (5 : ℝ≥0∞) ^ d
  let hM : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦
    eLpNorm (TauCeti.maximalFunction volume f) q (volume.restrict (Metric.ball y r))
  let h0 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦
    eLpNorm f q (volume.restrict (Metric.ball y (2 * r))) ^ q.toReal
  let u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun k y ↦
    ((2 : ℝ≥0∞) ^ (k * d))⁻¹ *
      eLpNorm f q (volume.restrict (Metric.ball y ((2 : ℝ) ^ (k + 2) * r))) ^ q.toReal
  have hhM_meas : Measurable hM :=
    measurable_eLpNorm_restrict_ball
      (TauCeti.measurable_maximalFunction volume f).aestronglyMeasurable
  have hh0_meas : Measurable h0 :=
    (measurable_eLpNorm_restrict_ball hf).pow_const q.toReal
  have hu_meas : ∀ k, Measurable (u k) := fun k ↦
    ((measurable_eLpNorm_restrict_ball hf).pow_const q.toReal).const_mul _
  have hu_norm : ∀ k, eLpNorm (u k) (p / q) volume =
      ((2 : ℝ≥0∞) ^ (k * d))⁻¹ *
        eContAmalgamNorm q p ((2 : ℝ) ^ (k + 2) * r) f ^ q.toReal := fun k ↦ by
    rw [eLpNorm_const_mul_ennreal (((2 : ℝ≥0∞) ^ (k * d))⁻¹)
        ((measurable_eLpNorm_restrict_ball hf).pow_const q.toReal),
      ← eLpNorm_rpow_eq_eLpNorm_div hq1 hq_top hqp (measurable_eLpNorm_restrict_ball hf),
      eContAmalgamNorm_def]
  calc eContAmalgamNorm q p r (TauCeti.maximalFunction volume f) ^ q.toReal
      = eLpNorm (fun y ↦ hM y ^ q.toReal) (p / q) volume := by
        rw [eContAmalgamNorm_def, eLpNorm_rpow_eq_eLpNorm_div hq1 hq_top hqp hhM_meas]
    _ ≤ eLpNorm (fun y ↦ C_FS * (h0 y + ∑' k : ℕ, u k y)) (p / q) volume := by
        refine eLpNorm_mono_eNorm (hhM_meas.pow_const q.toReal).aestronglyMeasurable fun y ↦ ?_
        simp only [eNorm_eq_self]
        exact eLpNorm_maximalFunction_restrict_ball_rpow_le hq1 hq_top hr y hf
    _ = C_FS * eLpNorm (fun y ↦ h0 y + ∑' k : ℕ, u k y) (p / q) volume :=
        eLpNorm_const_mul_ennreal C_FS (hh0_meas.add (Measurable.tsum hu_meas))
    _ ≤ C_FS * (eLpNorm h0 (p / q) volume +
          eLpNorm (fun y ↦ ∑' k : ℕ, u k y) (p / q) volume) := by
        gcongr
        exact eLpNorm_add_le hs1
    _ ≤ C_FS * (eContAmalgamNorm q p (2 * r) f ^ q.toReal +
          ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (k * d))⁻¹ *
            eContAmalgamNorm q p ((2 : ℝ) ^ (k + 2) * r) f ^ q.toReal) := by
        gcongr
        · rw [← eLpNorm_rpow_eq_eLpNorm_div hq1 hq_top hqp
            (measurable_eLpNorm_restrict_ball hf), eContAmalgamNorm_def]
        · exact (eLpNorm_tsum_le_nat hs1 hu_meas).trans_eq (tsum_congr hu_norm)

end DyadicAmalgamEstimate

/-! ### 3. Boundedness of the Hardy–Littlewood Maximal Operator (Theorem 3.1) -/

section MainTheorem

/-- At `q = p = ∞`, `‖Mf‖_{(L^∞, L^∞)^φ} ≤ ‖f‖_{(L^∞, L^∞)^φ}` unconditionally via the `L^∞`
endpoint `TauCeti.maximalFunction_le_eLpNormEssSup`. -/
private lemma eContFofanaNorm_infty_infty_maximalFunction_le {d : ℕ} (φ : ℝ → ℝ)
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {f : EuclideanSpace ℝ (Fin d) → ε} (hf : AEStronglyMeasurable f volume) :
    eContFofanaNorm d ∞ ∞ φ (TauCeti.maximalFunction volume f) ≤
      eContFofanaNorm d ∞ ∞ φ f := by
  refine eContFofanaNorm_le_iff.mpr fun r hr ↦ ?_
  have h_ess : eLpNormEssSup f volume ≤ eContAmalgamNorm ∞ ∞ r f := by
    refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
    let S : Set (EuclideanSpace ℝ (Fin d)) :=
      {y | eLpNorm f ∞ (volume.restrict (Metric.ball y r)) ≤ t}
    have hS_null : volume Sᶜ = 0 := by
      have h_eq : Sᶜ = {y | t < ‖eLpNorm f ∞ (volume.restrict (Metric.ball y r))‖ₑ} := by
        ext y; simp [S]
      rw [h_eq]
      have htop : eLpNorm (fun y ↦ eLpNorm f ∞ (volume.restrict (Metric.ball y r))) ∞ volume < t :=
        by simpa only [eContAmalgamNorm_def] using ht
      rw [eLpNorm_exponent_top (measurable_eLpNorm_restrict_ball hf).aestronglyMeasurable] at htop
      exact measure_eq_zero_iff_ae_notMem.mpr
        ((ae_le_eLpNormEssSup).mono fun y hy ↦ not_lt.mpr (hy.trans htop.le))
    have hcover : Set.univ ⊆ ⋃ y ∈ S, Metric.ball y r := by
      intro x _
      have hpos : 0 < volume (Metric.ball x r) := Metric.measure_ball_pos volume x hr
      have hnot_sub : ¬ Metric.ball x r ⊆ Sᶜ := fun hsub ↦
        hpos.ne' (measure_mono_null hsub hS_null)
      obtain ⟨y, hyx, hyS⟩ := Set.not_subset.mp hnot_sub
      rw [Set.notMem_compl_iff] at hyS
      rw [Metric.mem_ball, dist_comm, ← Metric.mem_ball] at hyx
      exact Set.mem_biUnion hyS hyx
    obtain ⟨U, hU_count, hU_cov⟩ :=
      TopologicalSpace.isOpen_iUnion_countable (fun y : S ↦ Metric.ball y.1 r)
        (fun _ ↦ Metric.isOpen_ball)
    have huniv_cov : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ⊆ ⋃ y ∈ U, Metric.ball y.1 r := by
      intro x hx
      obtain ⟨y, hyS, hxy⟩ := Set.mem_iUnion₂.mp (hcover hx)
      exact hU_cov ▸ Set.mem_iUnion.mpr ⟨⟨y, hyS⟩, hxy⟩
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have hae_U : ∀ᵐ x ∂volume, ∀ y ∈ U, x ∈ Metric.ball y.1 r → ‖f x‖ₑ ≤ t := by
      rw [ae_ball_iff hU_count]
      intro y _
      have hy_bd : eLpNormEssSup f (volume.restrict (Metric.ball y.1 r)) ≤ t := by
        have hy2 : eLpNorm f ∞ (volume.restrict (Metric.ball y.1 r)) ≤ t := y.2
        rwa [eLpNorm_exponent_top hf.restrict] at hy2
      have hy_ae : ∀ᵐ x ∂volume.restrict (Metric.ball y.1 r), ‖f x‖ₑ ≤ t :=
        (ae_le_eLpNormEssSup).mono fun x hx ↦ hx.trans hy_bd
      rwa [ae_restrict_iff' measurableSet_ball] at hy_ae
    filter_upwards [hae_U] with x hx
    obtain ⟨y, hyU, hxy⟩ := Set.mem_iUnion₂.mp (huniv_cov (Set.mem_univ x))
    exact hx y hyU hxy
  have h_amalg : eContAmalgamNorm ∞ ∞ r (TauCeti.maximalFunction volume f) ≤
      eContAmalgamNorm ∞ ∞ r f := by
    rw [eContAmalgamNorm_def,
      eLpNorm_exponent_top
        (measurable_eLpNorm_restrict_ball
          (TauCeti.measurable_maximalFunction volume f).aestronglyMeasurable).aestronglyMeasurable,
      eLpNormEssSup_eq_essSup_eNorm]
    simp only [eNorm_eq_self]
    refine essSup_le_of_ae_le _ (.of_forall fun y ↦ ?_)
    dsimp only
    rw [eLpNorm_exponent_top
      (TauCeti.measurable_maximalFunction volume f).aestronglyMeasurable.restrict]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)
    simp only [eNorm_eq_self]
    exact (TauCeti.maximalFunction_le_eLpNormEssSup volume f x).trans h_ess
  exact (mul_le_mul_right h_amalg _).trans (le_eContFofanaNorm hr f)

/-- **Boundedness of the Hardy–Littlewood maximal operator on generalized Fofana spaces
(Theorem 3.1 `\label{theo 1}`)**: for `1 < q ≤ p ≤ ∞` and `φ ∈ 𝒢_{q,p}` satisfying the tail
integral condition (3.1), there exists a constant `C > 0` independent of `f`
such that `‖Mf‖_{(L^q, L^p)^φ(ℝ^d)} ≤ C * ‖f‖_{(L^q, L^p)^φ(ℝ^d)}` for every
`AEStronglyMeasurable` function `f`. -/
theorem eContFofanaNorm_maximalFunction_le {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hq1 : 1 < q) (hqp : q ≤ p) (hφ : IsFofanaWeight d q p φ)
    (htail : ∃ C : ℝ, 0 < C ∧ ∀ ⦃r : ℝ⦄, 0 < r →
      IntegrableOn (fofanaTailIntegrand d q p φ) (Set.Ioi r) volume ∧
        ∫ t in Set.Ioi r, fofanaTailIntegrand d q p φ t ≤
          C * φ r ^ q.toReal * r ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
      {f : EuclideanSpace ℝ (Fin d) → ε}, AEStronglyMeasurable f volume →
        eContFofanaNorm d q p φ (TauCeti.maximalFunction volume f) ≤
          ENNReal.ofReal C * eContFofanaNorm d q p φ f := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · have hp_eq : p = ∞ := top_unique hqp
    subst hp_eq
    exact ⟨1, one_pos, fun hf ↦ by
      simpa using eContFofanaNorm_infty_infty_maximalFunction_le φ hf⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hq_gt1 : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq1
  have hqq'_mul : q.toReal * (q⁻¹).toReal = 1 := by
    rw [ENNReal.toReal_inv, mul_inv_cancel₀ hq_pos.ne']
  obtain ⟨C_tail, hC_tail_pos, htail_bd⟩ := htail
  obtain ⟨C_dbl, hC_dbl_pos, hdbl⟩ := hφ.exists_doubling
  obtain ⟨C_lem, hC_lem_pos, hlem⟩ := hφ.exists_dyadic_rpow_mul_le_setLIntegral hq1 hq_top
  let q0 : ℝ := q.toReal
  let qp_exp : ℝ := (q⁻¹).toReal + (p⁻¹).toReal
  let C_FS_real : ℝ := 2 * q0 * (2 : ℝ) ^ (q0 - 1) / (q0 - 1) * (5 : ℝ) ^ d
  have hC_FS_pos : 0 < C_FS_real := by
    have : 0 < q0 - 1 := sub_pos.mpr hq_gt1
    positivity
  let K1 : ℝ := (C_dbl * (2 : ℝ) ^ ((d : ℝ) * qp_exp)) ^ q0
  let K2 : ℝ := (4 : ℝ) ^ d * (2 : ℝ) ^ ((d : ℝ) * q0 * (p⁻¹).toReal) * C_lem * C_tail
  let K0 : ℝ := C_FS_real * (K1 + K2)
  have hK0_pos : 0 < K0 := by positivity
  refine ⟨K0 ^ q0⁻¹, Real.rpow_pos_of_pos hK0_pos _, fun {ε} _ _ {f} hf ↦ ?_⟩
  have hCFS_eq :
      ENNReal.ofReal (2 * q.toReal * (2 : ℝ) ^ (q.toReal - 1) / (q.toReal - 1)) *
        (5 : ℝ≥0∞) ^ d = ENNReal.ofReal C_FS_real := by
    dsimp [C_FS_real, q0]
    rw [ENNReal.ofReal_mul (by
          have : 0 < q.toReal - 1 := sub_pos.mpr hq_gt1
          positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  -- Bound the `q0`-th power at every scale `r > 0`.
  have h_scale_rpow : ∀ {r : ℝ}, 0 < r →
      (fofanaScaleWeight d q p φ r *
        eContAmalgamNorm q p r (TauCeti.maximalFunction volume f)) ^ q0 ≤
      ENNReal.ofReal K0 * eContFofanaNorm d q p φ f ^ q0 := by
    intro r hr
    have h2r : 0 < 2 * r := by linarith
    -- Step A: `_{2r}‖f‖_{q,p}^q` term (Eq. (3.5) `\label{rel 1}`).
    have h_term1 :
        fofanaScaleWeight d q p φ r ^ q0 * eContAmalgamNorm q p (2 * r) f ^ q0 ≤
          ENNReal.ofReal K1 * eContFofanaNorm d q p φ f ^ q0 := by
      have hsc2_0 : fofanaScaleWeight d q p φ (2 * r) ≠ 0 :=
        fofanaScaleWeight_ne_zero h2r (hφ.pos h2r)
      have hsc2_top : fofanaScaleWeight d q p φ (2 * r) ≠ ∞ :=
        fofanaScaleWeight_ne_top d q p φ (2 * r)
      have h_amalg2 : eContAmalgamNorm q p (2 * r) f ≤
          (fofanaScaleWeight d q p φ (2 * r))⁻¹ * eContFofanaNorm d q p φ f := by
        rw [← ENNReal.mul_le_mul_iff_left hsc2_0 hsc2_top, mul_right_comm,
          ENNReal.inv_mul_cancel hsc2_0 hsc2_top, one_mul]
        have hstep := le_eContFofanaNorm (d := d) (q := q) (p := p) (φ := φ) h2r f
        rwa [mul_comm]
      have hratio : fofanaScaleWeight d q p φ r * (fofanaScaleWeight d q p φ (2 * r))⁻¹ ≤
          ENNReal.ofReal (C_dbl * (2 : ℝ) ^ ((d : ℝ) * qp_exp)) := by
        have hφr : 0 < φ r := hφ.pos hr
        have hφ2r : 0 < φ (2 * r) := hφ.pos h2r
        have hφ_le : φ (2 * r) ≤ C_dbl * φ r :=
          (div_le_iff₀ hφr).mp (hdbl h2r hr
            (by rw [mul_div_cancel_right₀ _ hr.ne']; norm_num)
            (by rw [mul_div_cancel_right₀ _ hr.ne'])).2
        rw [fofanaScaleWeight_def, fofanaScaleWeight_def,
          ← ENNReal.ofReal_inv_of_pos (mul_pos (inv_pos.mpr hφ2r) (Real.rpow_pos_of_pos h2r _)),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2r_pow : ((2 * r) ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)))⁻¹ =
            (2 : ℝ) ^ ((d : ℝ) * qp_exp) * r ^ ((d : ℝ) * qp_exp) := by
          rw [Real.mul_rpow (by norm_num) hr.le, mul_inv,
            ← Real.rpow_neg (by norm_num), ← Real.rpow_neg hr.le]
          dsimp [qp_exp]
          ring_nf
        have hr_cancel : r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) *
            r ^ ((d : ℝ) * qp_exp) = 1 := by
          rw [← Real.rpow_add hr]
          have hexp : (d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal) + (d : ℝ) * qp_exp = 0 := by
            dsimp [qp_exp]; ring
          rw [hexp, Real.rpow_zero]
        calc (φ r)⁻¹ * r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) *
              ((φ (2 * r))⁻¹ * (2 * r) ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)))⁻¹
            = ((φ r)⁻¹ * φ (2 * r)) * (2 : ℝ) ^ ((d : ℝ) * qp_exp) *
                (r ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) * r ^ ((d : ℝ) * qp_exp)) := by
              rw [mul_inv, inv_inv, h2r_pow]; ring
          _ = (φ r)⁻¹ * φ (2 * r) * (2 : ℝ) ^ ((d : ℝ) * qp_exp) := by rw [hr_cancel, mul_one]
          _ ≤ (φ r)⁻¹ * (C_dbl * φ r) * (2 : ℝ) ^ ((d : ℝ) * qp_exp) := by gcongr
          _ = C_dbl * (2 : ℝ) ^ ((d : ℝ) * qp_exp) := by field_simp [hφr.ne']
      calc fofanaScaleWeight d q p φ r ^ q0 * eContAmalgamNorm q p (2 * r) f ^ q0
          = (fofanaScaleWeight d q p φ r * eContAmalgamNorm q p (2 * r) f) ^ q0 :=
            (ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le).symm
        _ ≤ ((fofanaScaleWeight d q p φ r * (fofanaScaleWeight d q p φ (2 * r))⁻¹) *
              eContFofanaNorm d q p φ f) ^ q0 := by
            rw [mul_assoc]; gcongr
        _ ≤ (ENNReal.ofReal (C_dbl * (2 : ℝ) ^ ((d : ℝ) * qp_exp)) *
              eContFofanaNorm d q p φ f) ^ q0 := by gcongr
        _ = ENNReal.ofReal K1 * eContFofanaNorm d q p φ f ^ q0 := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le]
    -- Step B: dyadic series `∑' k, (2^(k*d))⁻¹ _{2^(k+2)r}‖f‖_{q,p}^q` (Eq. (3.6) `\label{rel 2}`).
    have h_k_bd : ∀ k : ℕ,
        ((2 : ℝ≥0∞) ^ (k * d))⁻¹ *
          eContAmalgamNorm q p ((2 : ℝ) ^ (k + 2) * r) f ^ q0 ≤
        ENNReal.ofReal ((4 : ℝ) ^ d * (2 : ℝ) ^ ((d : ℝ) * q0 * (p⁻¹).toReal) *
            r ^ d * C_lem) *
          (∫⁻ t in Set.Ioc ((2 : ℝ) ^ (k + 1) * r) ((2 : ℝ) ^ (k + 2) * r),
            ENNReal.ofReal (fofanaTailIntegrand d q p φ t) ∂volume) *
          eContFofanaNorm d q p φ f ^ q0 := by
      intro k
      let rk : ℝ := (2 : ℝ) ^ (k + 2) * r
      have hrk : 0 < rk := by positivity
      have hsck_0 : fofanaScaleWeight d q p φ rk ≠ 0 :=
        fofanaScaleWeight_ne_zero hrk (hφ.pos hrk)
      have hsck_top : fofanaScaleWeight d q p φ rk ≠ ∞ :=
        fofanaScaleWeight_ne_top d q p φ rk
      have h_amalg_k : eContAmalgamNorm q p rk f ≤
          (fofanaScaleWeight d q p φ rk)⁻¹ * eContFofanaNorm d q p φ f := by
        rw [← ENNReal.mul_le_mul_iff_left hsck_0 hsck_top, mul_right_comm,
          ENNReal.inv_mul_cancel hsck_0 hsck_top, one_mul]
        have hstep := le_eContFofanaNorm (d := d) (q := q) (p := p) (φ := φ) hrk f
        rwa [mul_comm]
      have h_coeff_k :
          ((2 : ℝ≥0∞) ^ (k * d))⁻¹ * ((fofanaScaleWeight d q p φ rk)⁻¹) ^ q0 =
            ENNReal.ofReal ((4 : ℝ) ^ d * (2 : ℝ) ^ ((d : ℝ) * q0 * (p⁻¹).toReal) *
              r ^ d) *
              ENNReal.ofReal (((2 : ℝ) ^ (k + 1) * r) ^ ((d : ℝ) * q0 * (p⁻¹).toReal) *
                φ ((2 : ℝ) ^ (k + 2) * r) ^ q0) := by
        have hφrk : 0 < φ rk := hφ.pos hrk
        rw [fofanaScaleWeight_def,
          ← ENNReal.ofReal_inv_of_pos (mul_pos (inv_pos.mpr hφrk) (Real.rpow_pos_of_pos hrk _)),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le,
          show ((2 : ℝ≥0∞) ^ (k * d))⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ (k * d))⁻¹) by
            rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
              ENNReal.ofReal_ofNat],
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpow_rk : ((rk ^ ((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)))⁻¹) ^ q0 =
            ((2 : ℝ) ^ k) ^ d * (4 : ℝ) ^ d * (2 : ℝ) ^ ((d : ℝ) * q0 * (p⁻¹).toReal) *
              r ^ d *
              ((2 : ℝ) ^ (k + 1) * r) ^ ((d : ℝ) * q0 * (p⁻¹).toReal) := by
          rw [← Real.rpow_neg hrk.le, ← Real.rpow_mul hrk.le]
          have h_base : rk = (2 : ℝ) ^ k * (4 : ℝ) * r := by
            dsimp [rk]; rw [pow_add]; norm_num
          have h_base2 : (2 : ℝ) ^ (k + 1) * r = (2 : ℝ) ^ k * 2 * r := by
            rw [pow_succ]
          have hexp_split : -((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) * q0 =
              (d : ℝ) + (d : ℝ) * q0 * (p⁻¹).toReal := by
            calc -((d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal)) * q0
                = (d : ℝ) * (q0 * (q⁻¹).toReal) + (d : ℝ) * q0 * (p⁻¹).toReal := by ring
              _ = (d : ℝ) + (d : ℝ) * q0 * (p⁻¹).toReal := by rw [hqq'_mul, mul_one]
          have h4_split : (4 : ℝ) ^ ((d : ℝ) * q0 * (p⁻¹).toReal) =
              (2 : ℝ) ^ ((d : ℝ) * q0 * (p⁻¹).toReal) *
                (2 : ℝ) ^ ((d : ℝ) * q0 * (p⁻¹).toReal) := by
            rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
          rw [h_base, h_base2,
            Real.mul_rpow (by positivity) hr.le,
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) hr.le,
            Real.mul_rpow (by positivity) (by positivity),
            hexp_split,
            Real.rpow_add (by positivity), Real.rpow_natCast ((2 : ℝ) ^ k) d,
            Real.rpow_add (by norm_num), Real.rpow_natCast (4 : ℝ) d,
            Real.rpow_add hr, Real.rpow_natCast r d,
            h4_split]
          ring
        have h2kd_cancel : ((2 : ℝ) ^ (k * d))⁻¹ * ((2 : ℝ) ^ k) ^ d = 1 := by
          rw [← pow_mul, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
        rw [mul_inv, inv_inv, Real.mul_rpow hφrk.le
          (inv_nonneg.mpr (Real.rpow_nonneg hrk.le _)), hpow_rk]
        dsimp [rk]
        calc ((2 : ℝ) ^ (k * d))⁻¹ *
              (φ ((2 : ℝ) ^ (k + 2) * r) ^ q0 *
                (((2 : ℝ) ^ k) ^ d * (4 : ℝ) ^ d *
                  (2 : ℝ) ^ ((d : ℝ) * q0 * (p⁻¹).toReal) * r ^ d *
                  ((2 : ℝ) ^ (k + 1) * r) ^ ((d : ℝ) * q0 * (p⁻¹).toReal)))
            = (((2 : ℝ) ^ (k * d))⁻¹ * ((2 : ℝ) ^ k) ^ d) *
                ((4 : ℝ) ^ d * (2 : ℝ) ^ ((d : ℝ) * q0 * (p⁻¹).toReal) * r ^ d *
                  (((2 : ℝ) ^ (k + 1) * r) ^ ((d : ℝ) * q0 * (p⁻¹).toReal) *
                    φ ((2 : ℝ) ^ (k + 2) * r) ^ q0)) := by ring
          _ = (4 : ℝ) ^ d * (2 : ℝ) ^ ((d : ℝ) * q0 * (p⁻¹).toReal) * r ^ d *
                (((2 : ℝ) ^ (k + 1) * r) ^ ((d : ℝ) * q0 * (p⁻¹).toReal) *
                  φ ((2 : ℝ) ^ (k + 2) * r) ^ q0) := by rw [h2kd_cancel, one_mul]
      have h_lem_k := hlem hr (k + 1)
      have h_pow_idx : (k + 1 + 1) = k + 2 := by omega
      rw [h_pow_idx] at h_lem_k
      let P_k : ℝ := (4 : ℝ) ^ d * (2 : ℝ) ^ ((d : ℝ) * q0 * (p⁻¹).toReal) * r ^ d
      calc ((2 : ℝ≥0∞) ^ (k * d))⁻¹ * eContAmalgamNorm q p rk f ^ q0
          ≤ ((2 : ℝ≥0∞) ^ (k * d))⁻¹ *
              ((fofanaScaleWeight d q p φ rk)⁻¹ * eContFofanaNorm d q p φ f) ^ q0 := by gcongr
        _ = (((2 : ℝ≥0∞) ^ (k * d))⁻¹ * ((fofanaScaleWeight d q p φ rk)⁻¹) ^ q0) *
              eContFofanaNorm d q p φ f ^ q0 := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, mul_assoc]
        _ ≤ (ENNReal.ofReal P_k *
              (ENNReal.ofReal C_lem *
                ∫⁻ t in Set.Ioc ((2 : ℝ) ^ (k + 1) * r) ((2 : ℝ) ^ (k + 2) * r),
                  ENNReal.ofReal (fofanaTailIntegrand d q p φ t) ∂volume)) *
              eContFofanaNorm d q p φ f ^ q0 := by
            rw [h_coeff_k]
            gcongr
        _ = ENNReal.ofReal (P_k * C_lem) *
            (∫⁻ t in Set.Ioc ((2 : ℝ) ^ (k + 1) * r) ((2 : ℝ) ^ (k + 2) * r),
              ENNReal.ofReal (fofanaTailIntegrand d q p φ t) ∂volume) *
            eContFofanaNorm d q p φ f ^ q0 := by
            rw [← mul_assoc (ENNReal.ofReal P_k), ← ENNReal.ofReal_mul (by positivity)]
    have h_tail_lintegral :
        ∫⁻ t in Set.Ioi r, ENNReal.ofReal (fofanaTailIntegrand d q p φ t) ∂volume ≤
          ENNReal.ofReal (C_tail * φ r ^ q0 * r ^ ((d : ℝ) * q0 * (p⁻¹).toReal)) := by
      obtain ⟨hint_tail, hbd_tail⟩ := htail_bd hr
      have hnn_tail : 0 ≤ᵐ[volume.restrict (Set.Ioi r)] fofanaTailIntegrand d q p φ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := hr.trans ht
        exact mul_nonneg (Real.rpow_nonneg (hφ.pos ht0).le _) (Real.rpow_nonneg ht0.le _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_tail hnn_tail]
      exact ENNReal.ofReal_le_ofReal hbd_tail
    have h_term2 :
        fofanaScaleWeight d q p φ r ^ q0 *
          (∑' k : ℕ, ((2 : ℝ≥0∞) ^ (k * d))⁻¹ *
            eContAmalgamNorm q p ((2 : ℝ) ^ (k + 2) * r) f ^ q0) ≤
          ENNReal.ofReal K2 * eContFofanaNorm d q p φ f ^ q0 := by
      let A_pref : ℝ := (4 : ℝ) ^ d * (2 : ℝ) ^ ((d : ℝ) * q0 * (p⁻¹).toReal) * r ^ d * C_lem
      have hA_pos : 0 < A_pref := by positivity
      have h_sum_le :
          ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (k * d))⁻¹ *
            eContAmalgamNorm q p ((2 : ℝ) ^ (k + 2) * r) f ^ q0 ≤
          ENNReal.ofReal A_pref *
            ENNReal.ofReal (C_tail * φ r ^ q0 * r ^ ((d : ℝ) * q0 * (p⁻¹).toReal)) *
            eContFofanaNorm d q p φ f ^ q0 := by
        calc ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (k * d))⁻¹ *
                eContAmalgamNorm q p ((2 : ℝ) ^ (k + 2) * r) f ^ q0
            ≤ ∑' k : ℕ, (ENNReal.ofReal A_pref *
                (∫⁻ t in Set.Ioc ((2 : ℝ) ^ (k + 1) * r) ((2 : ℝ) ^ (k + 2) * r),
                  ENNReal.ofReal (fofanaTailIntegrand d q p φ t) ∂volume)) *
                eContFofanaNorm d q p φ f ^ q0 := tsum_le_tsum h_k_bd
          _ = ENNReal.ofReal A_pref *
                (∑' k : ℕ, ∫⁻ t in Set.Ioc ((2 : ℝ) ^ (k + 1) * r) ((2 : ℝ) ^ (k + 2) * r),
                  ENNReal.ofReal (fofanaTailIntegrand d q p φ t) ∂volume) *
                eContFofanaNorm d q p φ f ^ q0 := by
              rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
          _ ≤ ENNReal.ofReal A_pref *
                ENNReal.ofReal (C_tail * φ r ^ q0 * r ^ ((d : ℝ) * q0 * (p⁻¹).toReal)) *
                eContFofanaNorm d q p φ f ^ q0 := by
              gcongr
              exact (tsum_setLIntegral_dyadic_le_Ioi d q p φ hr).trans h_tail_lintegral
      have h_cancel_r :
          fofanaScaleWeight d q p φ r ^ q0 *
            (ENNReal.ofReal A_pref *
              ENNReal.ofReal (C_tail * φ r ^ q0 * r ^ ((d : ℝ) * q0 * (p⁻¹).toReal))) =
            ENNReal.ofReal K2 := by
        have hφr : 0 < φ r := hφ.pos hr
        rw [fofanaScaleWeight_def,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [A_pref, K2, q0]
        rw [Real.mul_rpow (inv_nonneg.mpr hφr.le) (Real.rpow_nonneg hr.le _),
          ← Real.rpow_mul hr.le]
        have hexp_r : (d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal) * q.toReal =
            -((d : ℝ) + (d : ℝ) * q.toReal * (p⁻¹).toReal) := by
          calc (d : ℝ) * (-(q⁻¹).toReal - (p⁻¹).toReal) * q.toReal
              = -((d : ℝ) * (q.toReal * (q⁻¹).toReal) + (d : ℝ) * q.toReal * (p⁻¹).toReal) := by
                ring
            _ = -((d : ℝ) + (d : ℝ) * q.toReal * (p⁻¹).toReal) := by rw [hqq'_mul, mul_one]
        rw [hexp_r, Real.rpow_neg hr.le, Real.inv_rpow hφr.le,
          Real.rpow_add hr, Real.rpow_natCast]
        have hr_pow_ne : r ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal) ≠ 0 :=
          (Real.rpow_pos_of_pos hr _).ne'
        have hφ_pow_ne : φ r ^ q.toReal ≠ 0 := (Real.rpow_pos_of_pos hφr _).ne'
        field_simp [hr.ne', hr_pow_ne, hφ_pow_ne]
      calc fofanaScaleWeight d q p φ r ^ q0 *
            (∑' k : ℕ, ((2 : ℝ≥0∞) ^ (k * d))⁻¹ *
              eContAmalgamNorm q p ((2 : ℝ) ^ (k + 2) * r) f ^ q0)
          ≤ fofanaScaleWeight d q p φ r ^ q0 *
              (ENNReal.ofReal A_pref *
                ENNReal.ofReal (C_tail * φ r ^ q0 * r ^ ((d : ℝ) * q0 * (p⁻¹).toReal)) *
                eContFofanaNorm d q p φ f ^ q0) := mul_le_mul_right h_sum_le _
        _ = (fofanaScaleWeight d q p φ r ^ q0 *
              (ENNReal.ofReal A_pref *
                ENNReal.ofReal (C_tail * φ r ^ q0 * r ^ ((d : ℝ) * q0 * (p⁻¹).toReal)))) *
              eContFofanaNorm d q p φ f ^ q0 := by ring
        _ = ENNReal.ofReal K2 * eContFofanaNorm d q p φ f ^ q0 := by rw [h_cancel_r]
    calc (fofanaScaleWeight d q p φ r *
            eContAmalgamNorm q p r (TauCeti.maximalFunction volume f)) ^ q0
        = fofanaScaleWeight d q p φ r ^ q0 *
            eContAmalgamNorm q p r (TauCeti.maximalFunction volume f) ^ q0 :=
          ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le
      _ ≤ fofanaScaleWeight d q p φ r ^ q0 *
            (ENNReal.ofReal C_FS_real *
              (eContAmalgamNorm q p (2 * r) f ^ q0 +
                ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (k * d))⁻¹ *
                  eContAmalgamNorm q p ((2 : ℝ) ^ (k + 2) * r) f ^ q0)) := by
          rw [← hCFS_eq]
          exact mul_le_mul_right
            (eContAmalgamNorm_rpow_maximalFunction_le_dyadic hq1 hq_top hqp hr hf) _
      _ = ENNReal.ofReal C_FS_real *
            (fofanaScaleWeight d q p φ r ^ q0 * eContAmalgamNorm q p (2 * r) f ^ q0 +
              fofanaScaleWeight d q p φ r ^ q0 *
                ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (k * d))⁻¹ *
                  eContAmalgamNorm q p ((2 : ℝ) ^ (k + 2) * r) f ^ q0) := by ring
      _ ≤ ENNReal.ofReal C_FS_real *
            (ENNReal.ofReal K1 * eContFofanaNorm d q p φ f ^ q0 +
              ENNReal.ofReal K2 * eContFofanaNorm d q p φ f ^ q0) := by gcongr
      _ = ENNReal.ofReal K0 * eContFofanaNorm d q p φ f ^ q0 := by
          dsimp [K0]
          rw [ENNReal.ofReal_mul hC_FS_pos.le, ENNReal.ofReal_add (by positivity) (by positivity)]
          ring
  -- Take `q0`-th root and supremum over `r > 0` (Eq. (3.7) `\label{eqq 3}`).
  refine eContFofanaNorm_le_iff.mpr fun r hr ↦ ?_
  calc fofanaScaleWeight d q p φ r *
          eContAmalgamNorm q p r (TauCeti.maximalFunction volume f)
      = ((fofanaScaleWeight d q p φ r *
            eContAmalgamNorm q p r (TauCeti.maximalFunction volume f)) ^ q0) ^ q0⁻¹ := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq_pos.ne', ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal K0 * eContFofanaNorm d q p φ f ^ q0) ^ q0⁻¹ :=
        ENNReal.rpow_le_rpow (h_scale_rpow hr) (inv_nonneg.mpr hq_pos.le)
    _ = ENNReal.ofReal (K0 ^ q0⁻¹) * eContFofanaNorm d q p φ f := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq_pos.le),
          ENNReal.ofReal_rpow_of_nonneg hK0_pos.le (inv_nonneg.mpr hq_pos.le),
          ← ENNReal.rpow_mul, mul_inv_cancel₀ hq_pos.ne', ENNReal.rpow_one]

/-- Banach-space version of Theorem 3.1: under the hypotheses of
`eContFofanaNorm_maximalFunction_le`, the complex-embedded maximal function
`x ↦ ((TauCeti.maximalFunction volume (⇑f) x).toReal : ℂ)` lies in `GenFofanaSpace d q p φ`
whenever `f ∈ GenFofanaSpace d q p φ`, with uniform operator norm bound. -/
theorem genFofanaSpace_maximalFunction_mem_and_le {d : ℕ} {q p : ℝ≥0∞} {φ : ℝ → ℝ}
    (hq1 : 1 < q) (hqp : q ≤ p) (hφ : IsFofanaWeight d q p φ)
    (htail : ∃ C : ℝ, 0 < C ∧ ∀ ⦃r : ℝ⦄, 0 < r →
      IntegrableOn (fofanaTailIntegrand d q p φ) (Set.Ioi r) volume ∧
        ∫ t in Set.Ioi r, fofanaTailIntegrand d q p φ t ≤
          C * φ r ^ q.toReal * r ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : GenFofanaSpace d q p φ,
      let Mf_c : EuclideanSpace ℝ (Fin d) → ℂ :=
        fun x ↦ ((TauCeti.maximalFunction volume (⇑f) x).toReal : ℂ)
      have hMf_meas : AEStronglyMeasurable Mf_c volume :=
        (Complex.measurable_ofReal.comp
          (ENNReal.measurable_toReal.comp
            (TauCeti.measurable_maximalFunction volume (⇑f)))).aestronglyMeasurable
      AEEqFun.mk Mf_c hMf_meas ∈ GenFofanaSpace d q p φ ∧
      eContFofanaNorm d q p φ (TauCeti.maximalFunction volume (⇑f)) ≤
        ENNReal.ofReal C * eContFofanaNorm d q p φ (⇑f) := by
  obtain ⟨C, hC, hbd⟩ := eContFofanaNorm_maximalFunction_le hq1 hqp hφ htail
  refine ⟨C, hC, fun f ↦ ?_⟩
  dsimp only
  have hle := hbd f.val.aestronglyMeasurable
  refine ⟨?_, hle⟩
  rw [mem_genFofanaSpace_iff, eContFofanaNorm_aeeqFun]
  have hmono : eContFofanaNorm d q p φ
      (fun x ↦ ((TauCeti.maximalFunction volume (⇑f) x).toReal : ℂ)) ≤
      eContFofanaNorm d q p φ (TauCeti.maximalFunction volume (⇑f)) := by
    refine eContFofanaNorm_mono_enorm
      (Complex.measurable_ofReal.comp
        (ENNReal.measurable_toReal.comp
          (TauCeti.measurable_maximalFunction volume (⇑f)))).aestronglyMeasurable fun x ↦ ?_
    have h1 : ‖((TauCeti.maximalFunction volume (⇑f) x).toReal : ℂ)‖ₑ =
        ENNReal.ofReal (TauCeti.maximalFunction volume (⇑f) x).toReal := by
      rw [eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_eq_coe_nnreal]
    exact h1.trans_le ENNReal.ofReal_toReal_le
  exact (hmono.trans hle).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.prop)

end MainTheorem

/-! ### 4. Specializations and Joint Intended-Domain Non-Vacuity (Remark 3.2) -/

section SpecializationsAndNonVacuity

/-- Specialization of Theorem 3.1 to classical Fofana spaces `(L^q, L^p)^α(ℝ^d)` for
`1 ≤ d` and `1 < q ≤ α < p ≤ ∞` (Feuto 2014, Proposition 4.2(1); Remark 3.2 `\label{R10}`). -/
theorem eContFofanaNorm_maximalFunction_powerFofanaWeight_le {d : ℕ} {q α p : ℝ≥0∞}
    (hd : 1 ≤ d) (hq1 : 1 < q) (hqα : q ≤ α) (hαp : α < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
      {f : EuclideanSpace ℝ (Fin d) → ε}, AEStronglyMeasurable f volume →
        eContFofanaNorm d q p (powerFofanaWeight d α) (TauCeti.maximalFunction volume f) ≤
          ENNReal.ofReal C * eContFofanaNorm d q p (powerFofanaWeight d α) f := by
  have hq_top : q ≠ ⊤ := ((hqα.trans_lt hαp).trans_le le_top).ne
  have hφ : IsFofanaWeight d q p (powerFofanaWeight d α) :=
    (mem_fofanaWeightSet_iff d q p _).1
      (powerFofanaWeight_mem_fofanaWeightSet hq1.le hqα hαp.le)
  exact eContFofanaNorm_maximalFunction_le hq1 (hqα.trans hαp.le) hφ
    (exists_tailIntegral_powerFofanaWeight hd hq1 hq_top hqα hαp)

/-- Specialization of Theorem 3.1 to Nakai's generalized Morrey spaces `(L^q, L^∞)^φ(ℝ^d)`
(Nakai 1994, Theorem 1; Remark 3.2 `\label{R10}`). -/
theorem eContFofanaNorm_maximalFunction_exponent_top_le {d : ℕ} {q : ℝ≥0∞} {φ : ℝ → ℝ}
    (hq1 : 1 < q) (hφ : IsFofanaWeight d q ∞ φ)
    (htail : ∃ C : ℝ, 0 < C ∧ ∀ ⦃r : ℝ⦄, 0 < r →
      IntegrableOn (fofanaTailIntegrand d q ∞ φ) (Set.Ioi r) volume ∧
        ∫ t in Set.Ioi r, fofanaTailIntegrand d q ∞ φ t ≤ C * φ r ^ q.toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
      {f : EuclideanSpace ℝ (Fin d) → ε}, AEStronglyMeasurable f volume →
        eContFofanaNorm d q ∞ φ (TauCeti.maximalFunction volume f) ≤
          ENNReal.ofReal C * eContFofanaNorm d q ∞ φ f := by
  refine eContFofanaNorm_maximalFunction_le hq1 le_top hφ ?_
  obtain ⟨C, hC, hbd⟩ := htail
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  obtain ⟨hint, hle⟩ := hbd hr
  refine ⟨hint, ?_⟩
  simpa using hle

/-- Boundedness of the Hardy–Littlewood maximal operator on generalized Fofana spaces with
non-power-law logarithmic weights `φ(r) = r ^ (-d/α) * (2 + |log r|)⁻¹` for `1 ≤ d` and
`1 < q < α < p ≤ ∞`. -/
theorem eContFofanaNorm_maximalFunction_logFofanaWeight_le {d : ℕ} {q α p : ℝ≥0∞}
    (hd : 1 ≤ d) (hq1 : 1 < q) (hqα : q < α) (hαp : α < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
      {f : EuclideanSpace ℝ (Fin d) → ε}, AEStronglyMeasurable f volume →
        eContFofanaNorm d q p (logFofanaWeight d α) (TauCeti.maximalFunction volume f) ≤
          ENNReal.ofReal C * eContFofanaNorm d q p (logFofanaWeight d α) f := by
  have hφ : IsFofanaWeight d q p (logFofanaWeight d α) :=
    (mem_fofanaWeightSet_iff d q p _).1
      (logFofanaWeight_mem_fofanaWeightSet hd hq1.le hqα hαp)
  exact eContFofanaNorm_maximalFunction_le hq1 (hqα.le.trans hαp.le) hφ
    (exists_tailIntegral_logFofanaWeight hd hq1 hqα hαp)

/-- Joint intended-domain non-vacuity witness for Theorem 3.1: for every `1 ≤ d` and
`1 < q < α < p ≤ ∞`, the non-power-law logarithmic weight `φ = logFofanaWeight d α` satisfies all
hypotheses of Theorem 3.1, the unit ball indicator `χ_{B(0, 1)}` is a nonzero element of
`GenFofanaSpace d q p φ` with strictly positive finite norm, and `M(χ_{B(0, 1)})` lies in
`GenFofanaSpace d q p φ` with bounded norm. -/
theorem maximalFunction_bounded_nonvacuous_on_ball {d : ℕ} {q α p : ℝ≥0∞}
    (hd : 1 ≤ d) (hq1 : 1 < q) (hqα : q < α) (hαp : α < p) :
    let φ := logFofanaWeight d α
    let χ : EuclideanSpace ℝ (Fin d) → ℂ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℂ))
    IsFofanaWeight d q p φ ∧
      (∃ C_tail : ℝ, 0 < C_tail ∧ ∀ ⦃r : ℝ⦄, 0 < r →
        IntegrableOn (fofanaTailIntegrand d q p φ) (Set.Ioi r) volume ∧
          ∫ t in Set.Ioi r, fofanaTailIntegrand d q p φ t ≤
            C_tail * φ r ^ q.toReal * r ^ ((d : ℝ) * q.toReal * (p⁻¹).toReal)) ∧
      0 < eContFofanaNorm d q p φ χ ∧
      eContFofanaNorm d q p φ χ < ∞ ∧
      eContFofanaNorm d q p φ (TauCeti.maximalFunction volume χ) < ∞ := by
  intro φ χ
  have hqp : q ≤ p := hqα.le.trans hαp.le
  have hφ : IsFofanaWeight d q p φ :=
    (mem_fofanaWeightSet_iff d q p _).1
      (logFofanaWeight_mem_fofanaWeightSet hd hq1.le hqα hαp)
  have htail := exists_tailIntegral_logFofanaWeight hd hq1 hqα hαp
  have hpos := eContFofanaNorm_indicator_ball_pos hq1.le hqp hφ one_pos
  have hmem := indicator_ball_mem_genFofanaSpace hq1.le hqp hφ one_pos
  rw [mem_genFofanaSpace_iff, eContFofanaNorm_aeeqFun] at hmem
  obtain ⟨C, _, hbd⟩ := eContFofanaNorm_maximalFunction_le hq1 hqp hφ htail
  have hχ_meas : AEStronglyMeasurable χ volume :=
    aestronglyMeasurable_const.indicator measurableSet_ball
  exact ⟨hφ, htail, hpos, hmem,
    (hbd hχ_meas).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmem)⟩

end SpecializationsAndNonVacuity

end Papers.arxiv_2605_21670
