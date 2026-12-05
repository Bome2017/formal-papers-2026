module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Modeling
   Epidemic Spread with Strategic Vaccination and Socialization: a Mean Field Game Analysis",
   arXiv:2604.22946, https://arxiv.org/abs/2604.22946. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22946.SubFBODEWellPosedness
public import Papers.arxiv_2604_22946.HittingTime
public import Papers.arxiv_2604_22946.Characterization

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Sub-FBODE One-Crossing Property and Full-FBODE Existence via Brouwer's Fixed-Point Theorem

Proves strict positivity of the mean-field aggregate and strict value-function dominance
`u_t^{t₁, k}(S) < u_t^{t₁, k}(I)` along arbitrary sub-FBODE solutions under the short-time
logarithmic horizon bound, establishes strictly negative within-interval derivatives at every
threshold crossing `u_τ^{t₁, k}(S) = c_ν^k / κ^k` and the resulting at-most-one-crossing property
(Lemma 2.8), applies Brouwer's fixed-point theorem
(`TauCeti.brouwerFixedPoint_compactConvex_continuousOn`)
to the continuous jump-time update map on `[0, G.horizon]^K` to prove existence of Carathéodory
solutions to both the clamped and unclamped full-FBODE systems and associated mean-field Nash
equilibria (Theorem 2.10), and verifies joint satisfiability on the paper's Table 1 and Table 2–3
benchmark configurations.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2604_22946`:

- **Sub-FBODE positivity and one-crossing (Lemma 2.8)**: `pos_Z_of_isSubFBODESolution`,
  `uS_lt_uI_of_isSubFBODESolution`, `hasDerivWithinAt_uS_at_crossing_of_isSubFBODESolution`,
  `subFBODE_one_jump`, `subFBODESolUSPath_mem_thresholdCrossingSet`.
- **Jump-time update map and Brouwer existence (Theorem 2.10)**: `jumpTimeUpdateMap`,
  `jumpTimeUpdateMap_def`, `jumpTimeUpdateMap_mapsTo`, `continuousOn_jumpTimeUpdateMap`,
  `exists_fixedPt_jumpTimeUpdateMap`, `exists_clampedFBODESolution`, `exists_fbodeSolution`,
  `exists_fbodeSolution_of_shortHorizon`, `exists_mfne_of_shortHorizon`.
- **Intended-domain non-vacuity benchmarks**: `exists_fbodeSolution_tableOne_shortHorizon`,
  `exists_fbodeSolution_tableTwo_shortHorizon`.

## Source correspondence

Anchored to `main_bb_arxiv.tex` (`arXiv:2604.22946`):
- Lemma 2.8 (`\label{lemma:sub_one_jump}`, lines 441–444 & 1041–1081):
  `uS_lt_uI_of_isSubFBODESolution`, `hasDerivWithinAt_uS_at_crossing_of_isSubFBODESolution`,
  `subFBODE_one_jump`, `subFBODESolUSPath_mem_thresholdCrossingSet`.
- Theorem 2.10 (`\label{thm:fbode_wellposedness}`, lines 477–511):
  `exists_fixedPt_jumpTimeUpdateMap`, `exists_clampedFBODESolution`, `exists_fbodeSolution`,
  `exists_fbodeSolution_of_shortHorizon`, `exists_mfne_of_shortHorizon`.
- Tables 1–3: `exists_fbodeSolution_tableOne_shortHorizon`,
  `exists_fbodeSolution_tableTwo_shortHorizon`.

## Formalization Notes

None (the short-time interior-socialization condition `IsShortTimePosAlpha` ensures exact
agreement between the clamped and unclamped FBODE solutions in `exists_fbodeSolution` and
`exists_fbodeSolution_of_shortHorizon`).
-/

open Filter MeasureTheory Set
open scoped BigOperators Topology

public section

namespace Papers.arxiv_2604_22946

/-! ### Sub-FBODE Aggregate Positivity and At-Most-One-Crossing Property (Lemma 2.8) -/

section SubFBODEOneJump

/-- Under `ModelRegularity G`, along any solution `(u, p)` of `IsSubFBODESolution G t₁`, the
mean-field aggregate `Z_t^k` is strictly positive for all `k : Fin K` and `t ∈ [0, G.horizon]`. -/
theorem pos_Z_of_isSubFBODESolution {K : ℕ} (G : MultiPopSIR K) (hreg : ModelRegularity G)
    {t₁ : Fin K → ℝ} {u : Fin K → EpidemicState → ℝ → ℝ}
    {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsSubFBODESolution G t₁ u p) :
    ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      0 < meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k := by
  have hp_simp := simplex_of_isSubFBODESolution hsol
  obtain ⟨-, hp_ac, -, hp_0, hdp, -⟩ := hsol
  let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
  have hZ_nn : ∀ l, ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z l s := fun l s hs ↦
    meanFieldAggregate_nonneg G (fun j ↦ (G.guideline_mem_Ioc j .I s hs).1.le)
      (fun j ↦ (hp_simp j s hs).1 .I) l
  intro k t ht
  obtain ⟨l, hlI, hwl⟩ := (modelRegularity_iff G).mp hreg k
  have hpI_pos : 0 < p l t .I := by
    let q : ℝ → ℝ := fun s ↦ Real.exp (G.recoveryRate l * s) * p l s .I
    have hq_ac : AbsolutelyContinuousOnInterval q 0 t := by
      have hcd : ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (G.recoveryRate l * s)) :=
        ContDiff.exp (ContDiff.mul contDiff_const contDiff_id)
      have hpI_ac := (EuclideanSpace.proj (𝕜 := ℝ) (ι := EpidemicState)
        .I).lipschitzWith.comp_absolutelyContinuousOnInterval (hp_ac l)
      exact ((hcd.contDiffOn.absolutelyContinuousOnInterval).mul hpI_ac).mono
        (by rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le G.horizon_pos.le]
            exact Set.Icc_subset_Icc_right ht.2)
    have hq_deriv_nn : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), 0 ≤ deriv q s := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2) (hdp l),
        ae_restrict_mem measurableSet_Icc] with s hds hs
      have hs_T : s ∈ Set.Icc (0 : ℝ) G.horizon := ⟨hs.1, hs.2.trans ht.2⟩
      have hexp : HasDerivAt (fun r ↦ Real.exp (G.recoveryRate l * r))
          (G.recoveryRate l * Real.exp (G.recoveryRate l * s)) s :=
        (((hasDerivAt_id' s).const_mul (G.recoveryRate l)).exp).congr_deriv (by simp; ring)
      have hdq : HasDerivAt q (Real.exp (G.recoveryRate l * s) *
          (G.transmissionRate l * clampedOptAlpha G l Z u s * Z l s * p l s .S)) s :=
        (hexp.mul hds.2.1).congr_deriv (by ring)
      rw [hdq.deriv]
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg (mul_nonneg (G.transmissionRate_pos l).le
          (clampedOptAlpha_mem_Icc G l Z u s).1) (hZ_nn l s hs_T)) ((hp_simp l s hs_T).1 .S))
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, deriv q s := by
      rw [intervalIntegral.integral_of_le ht.1]
      exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self
        hq_deriv_nn)
    have hftc := hq_ac.integral_deriv_eq_sub
    have hq0 : 0 < q 0 := by
      simpa only [q, mul_zero, Real.exp_zero, one_mul, hp_0 l] using hlI
    exact pos_of_mul_pos_right (by linarith : 0 < q t) (Real.exp_pos _).le
  have hterm_pos : 0 < G.connectivity k l * G.guideline l .I t * p l t .I * G.groupMass l :=
    mul_pos (mul_pos (mul_pos hwl (G.guideline_mem_Ioc l .I t ht).1) hpI_pos) (G.groupMass_pos l)
  have hterm_le : G.connectivity k l * G.guideline l .I t * p l t .I * G.groupMass l ≤ Z k t :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
      (G.connectivity_mem_Icc k j).1 (G.guideline_mem_Ioc j .I t ht).1.le)
      ((hp_simp j t ht).1 .I)) (G.groupMass_pos j).le) (Finset.mem_univ l)
  exact hterm_pos.trans_le hterm_le

private lemma exp_neg_mul_lt_of_lt_log_div {γ T cν cI : ℝ} (hγ : 0 < γ) (hcν : 0 < cν)
    (hcI : 0 < cI) (hT : T < (1 / γ) * Real.log (cI / cν)) :
    cν < cI * Real.exp (-γ * T) := by
  have h1 : γ * T < Real.log (cI / cν) := by
    have hmul := mul_lt_mul_of_pos_left hT hγ
    rwa [← mul_assoc, mul_one_div_cancel hγ.ne', one_mul] at hmul
  have h2 : Real.exp (γ * T) < cI / cν := by
    simpa only [Real.exp_log (div_pos hcI hcν)] using Real.exp_lt_exp.mpr h1
  have h3 : Real.exp (γ * T) * cν < cI := (lt_div_iff₀ hcν).mp h2
  have h4 := mul_lt_mul_of_pos_right h3 (Real.exp_pos (-γ * T))
  have hexp : Real.exp (γ * T) * Real.exp (-γ * T) = 1 := by
    rw [← Real.exp_add, show γ * T + -γ * T = 0 by ring, Real.exp_zero]
  have h5 : Real.exp (γ * T) * cν * Real.exp (-γ * T) = cν := by
    calc Real.exp (γ * T) * cν * Real.exp (-γ * T)
      _ = cν * (Real.exp (γ * T) * Real.exp (-γ * T)) := by ring
      _ = cν := by rw [hexp, mul_one]
  linarith

/-- Under the short-time horizon bound `T < (1 / γ^k) log(c_I^k / c_ν^k)` (which in particular
implies `c_ν^k < c_I^k`), along any solution `(u, p)` of `IsSubFBODESolution G t₁`, the
susceptible value function is strictly dominated by the infected value function:
`u k .S t < u k .I t` on `[0, G.horizon)`. -/
theorem uS_lt_uI_of_isSubFBODESolution {K : ℕ} (G : MultiPopSIR K)
    (hTlog : ∀ k, G.horizon < (1 / G.recoveryRate k) *
      Real.log (G.infectionCost k / G.vaccineCost k))
    {t₁ : Fin K → ℝ} {u : Fin K → EpidemicState → ℝ → ℝ}
    {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsSubFBODESolution G t₁ u p) :
    ∀ k, ∀ t ∈ Set.Ico (0 : ℝ) G.horizon, u k .S t < u k .I t := by
  have hp_simp := simplex_of_isSubFBODESolution hsol
  have hu_IR := uIR_eq_of_isSubFBODESolution hsol
  have huS_mem := uS_mem_Icc_of_isSubFBODESolution hsol
  obtain ⟨hu_ac, hp_ac, hu_T, -, -, hdu⟩ := hsol
  let Z : Fin K → ℝ → ℝ := fun l s ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p s l
  have hp_cont (l : Fin K) : ContinuousOn (p l) (Set.Icc 0 G.horizon) := by
    simpa only [Set.uIcc_of_le G.horizon_pos.le] using (hp_ac l).continuousOn
  have hZ_cont (k : Fin K) : ContinuousOn (Z k) (Set.Icc 0 G.horizon) := by
    change ContinuousOn (fun s ↦ ∑ l : Fin K, G.connectivity k l * G.guideline l .I s *
        p l s .I * G.groupMass l) (Set.Icc 0 G.horizon)
    refine continuousOn_finsetSum _ fun l _ ↦ ?_
    have hpI := (EuclideanSpace.proj (𝕜 := ℝ) (ι := EpidemicState)
      .I).continuous.comp_continuousOn (hp_cont l)
    exact ((continuousOn_const.mul (G.guideline_continuousOn l .I)).mul hpI).mul continuousOn_const
  intro k t ht
  have hδ_pos : 0 < G.infectionCost k * Real.exp (-G.recoveryRate k * G.horizon) -
      G.vaccineCost k :=
    sub_pos.mpr (exp_neg_mul_lt_of_lt_log_div (G.recoveryRate_pos k) (G.vaccineCost_pos k)
      (G.infectionCost_pos k) (hTlog k))
  set δ : ℝ := G.infectionCost k * Real.exp (-G.recoveryRate k * G.horizon) - G.vaccineCost k
  let a : ℝ → ℝ := fun s ↦ G.transmissionRate k * G.guideline k .S s * Z k s
  have ha_cont : ContinuousOn a (Set.Icc 0 G.horizon) :=
    (continuousOn_const.mul (G.guideline_continuousOn k .S)).mul (hZ_cont k)
  have ha_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ a s := fun s hs ↦
    mul_nonneg (mul_nonneg (G.transmissionRate_pos k).le (G.guideline_mem_Ioc k .S s hs).1.le)
      (meanFieldAggregate_nonneg G (fun l ↦ (G.guideline_mem_Ioc l .I s hs).1.le)
        (fun l ↦ (hp_simp l s hs).1 .I) k)
  have ha_ii : IntervalIntegrable a volume 0 G.horizon :=
    ha_cont.intervalIntegrable_of_Icc G.horizon_pos.le
  let E : ℝ → ℝ := fun s ↦ Real.exp (-∫ τ in (0 : ℝ)..s, a τ)
  let w : ℝ → ℝ := fun s ↦ u k .I s - u k .S s
  let ψ : ℝ → ℝ := fun s ↦ E s * w s
  have hE_ac : AbsolutelyContinuousOnInterval E 0 G.horizon :=
    (ha_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).neg.comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hψ_ac : AbsolutelyContinuousOnInterval ψ t G.horizon :=
    (hE_ac.mul ((hu_ac k .I).sub (hu_ac k .S))).mono (by
      rw [Set.uIcc_of_le ht.2.le, Set.uIcc_of_le G.horizon_pos.le]
      exact Set.Icc_subset_Icc_left ht.1)
  have hψ_deriv_le : ∀ᵐ s ∂volume.restrict (Set.Icc t G.horizon),
      deriv ψ s ≤ -δ * E s := by
    have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
    have hneT : ∀ᵐ s : ℝ, s ≠ G.horizon := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_left ht.1) (hdu k),
      ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne0, ae_restrict_of_ae hneT]
      with s hds hs hs0 hsT
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) G.horizon := ⟨ht.1.trans hs.1, hs.2⟩
    have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) G.horizon :=
      ⟨hs_Icc.1.lt_of_ne' hs0, hs_Icc.2.lt_of_ne hsT⟩
    have hE_d : HasDerivAt E (-a s * E s) s := by
      have ha_int_s : IntervalIntegrable a volume 0 s :=
        (ha_cont.mono (Set.Icc_subset_Icc_right hs_Icc.2)).intervalIntegrable_of_Icc hs_Icc.1
      have h_int_d : HasDerivAt (fun r ↦ ∫ τ in (0 : ℝ)..r, a τ) (a s) s :=
        intervalIntegral.integral_hasDerivAt_right ha_int_s
          ⟨Set.Icc 0 G.horizon, Icc_mem_nhds hs_Ioo.1 hs_Ioo.2,
            ha_cont.aestronglyMeasurable measurableSet_Icc⟩
          (ha_cont.continuousAt (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2))
      exact (h_int_d.neg.exp).congr_deriv (by dsimp only [E, Pi.neg_apply]; ring)
    have hw_d : HasDerivAt w
        ((G.recoveryRate k * (u k .I s - u k .R s) - G.infectionCost k) -
          (G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s * (u k .S s - u k .I s) +
            G.vaccineEfficacy k * nuSub t₁ k s * (u k .S s - u k .R s) -
            G.socialCost k * (G.guideline k .S s - clampedOptAlpha G k Z u s) ^ 2 -
            G.vaccineCost k * nuSub t₁ k s)) s :=
      hds.2.1.sub hds.1
    have hψ_d : HasDerivAt ψ (E s *
        (((G.recoveryRate k * (u k .I s - u k .R s) - G.infectionCost k) -
          (G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s * (u k .S s - u k .I s) +
            G.vaccineEfficacy k * nuSub t₁ k s * (u k .S s - u k .R s) -
            G.socialCost k * (G.guideline k .S s - clampedOptAlpha G k Z u s) ^ 2 -
            G.vaccineCost k * nuSub t₁ k s)) - a s * w s)) s :=
      (hE_d.mul hw_d).congr_deriv (by ring)
    rw [hψ_d.deriv]
    have huI_deriv_le : G.recoveryRate k * (u k .I s - u k .R s) - G.infectionCost k ≤
        -(G.infectionCost k * Real.exp (-G.recoveryRate k * G.horizon)) := by
      rw [(hu_IR k).1 s hs_Icc, (hu_IR k).2 s hs_Icc, sub_zero, subFBODEValI_apply]
      have hmul : G.recoveryRate k * (G.infectionCost k / G.recoveryRate k *
          (1 - Real.exp (-G.recoveryRate k * (G.horizon - s)))) - G.infectionCost k =
          -(G.infectionCost k * Real.exp (-G.recoveryRate k * (G.horizon - s))) := by
        field_simp [(G.recoveryRate_pos k).ne']; ring
      rw [hmul]
      have hexp_ge : Real.exp (-G.recoveryRate k * G.horizon) ≤
          Real.exp (-G.recoveryRate k * (G.horizon - s)) :=
        Real.exp_le_exp.mpr (by nlinarith [G.recoveryRate_pos k, hs_Icc.1])
      linarith [mul_le_mul_of_nonneg_left hexp_ge (G.infectionCost_pos k).le]
    have hlam := G.guideline_mem_Ioc k .S s hs_Icc
    set b := G.transmissionRate k * Z k s * (u k .I s - u k .S s)
    have hquad := quad_clamp_le_guideline (a := G.socialCost k) (b := b)
      (lam := G.guideline k .S s) (G.socialCost_pos k) ⟨hlam.1.le, hlam.2⟩
    rw [show clampUnit (G.guideline k .S s - b / (2 * G.socialCost k)) =
        clampedOptAlpha G k Z u s by
      rw [clampUnit_apply]
      refine congrArg Subtype.val (congrArg (Set.projIcc (0 : ℝ) 1 zero_le_one) ?_)
      change _ = G.guideline k .S s +
        G.transmissionRate k * Z k s * (u k .S s - u k .I s) / (2 * G.socialCost k)
      dsimp only [b]; ring] at hquad
    have hκν_nn : 0 ≤ G.vaccineEfficacy k * nuSub t₁ k s * (u k .S s - u k .R s) := by
      rw [(hu_IR k).1 s hs_Icc, sub_zero]
      exact mul_nonneg (mul_nonneg (G.vaccineEfficacy_pos k).le (nuSub_mem_Icc t₁ k s).1)
        (huS_mem k s hs_Icc).1
    have hcν_le : G.vaccineCost k * nuSub t₁ k s ≤ G.vaccineCost k :=
      mul_le_of_le_one_right (G.vaccineCost_pos k).le (nuSub_mem_Icc t₁ k s).2
    have hbracket :
        ((G.recoveryRate k * (u k .I s - u k .R s) - G.infectionCost k) -
          (G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s * (u k .S s - u k .I s) +
            G.vaccineEfficacy k * nuSub t₁ k s * (u k .S s - u k .R s) -
            G.socialCost k * (G.guideline k .S s - clampedOptAlpha G k Z u s) ^ 2 -
            G.vaccineCost k * nuSub t₁ k s)) - a s * w s ≤ -δ := by
      have hba : b * G.guideline k .S s = a s * w s := by dsimp only [b, a, w]; ring
      have hneg_S : -(G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s *
            (u k .S s - u k .I s) -
            G.socialCost k * (G.guideline k .S s - clampedOptAlpha G k Z u s) ^ 2) =
          G.socialCost k * (G.guideline k .S s - clampedOptAlpha G k Z u s) ^ 2 +
            b * clampedOptAlpha G k Z u s := by
        dsimp only [b]; ring
      dsimp only [δ]; linarith
    have hmul_E := mul_le_mul_of_nonneg_left hbracket (show 0 ≤ E s from (Real.exp_pos _).le)
    exact hmul_E.trans_eq (by ring)
  have hE_cont : ContinuousOn E (Set.Icc t G.horizon) :=
    (hE_ac.continuousOn.mono (by
      rw [Set.uIcc_of_le G.horizon_pos.le]; exact Set.Icc_subset_Icc_left ht.1))
  have hint_le : ∫ s in t..G.horizon, deriv ψ s ≤ ∫ s in t..G.horizon, (-δ * E s) :=
    intervalIntegral.integral_mono_ae_restrict ht.2.le hψ_ac.intervalIntegrable_deriv
      ((continuousOn_const.mul hE_cont).intervalIntegrable_of_Icc ht.2.le) hψ_deriv_le
  have hE_min : ∀ s ∈ Set.Icc t G.horizon, Real.exp (-∫ τ in (0 : ℝ)..G.horizon, a τ) ≤ E s := by
    intro s hs
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact intervalIntegral.integral_mono_interval le_rfl (ht.1.trans hs.1) hs.2
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact ha_nn r (Set.Ioc_subset_Icc_self hr)) ha_ii
  have hint_neg : ∫ s in t..G.horizon, (-δ * E s) ≤
      (G.horizon - t) * (-δ * Real.exp (-∫ τ in (0 : ℝ)..G.horizon, a τ)) := by
    calc ∫ s in t..G.horizon, (-δ * E s)
      _ ≤ ∫ _ in t..G.horizon, (-δ * Real.exp (-∫ τ in (0 : ℝ)..G.horizon, a τ)) :=
          intervalIntegral.integral_mono_on ht.2.le
            ((continuousOn_const.mul hE_cont).intervalIntegrable_of_Icc ht.2.le)
            intervalIntegrable_const fun s hs ↦
              mul_le_mul_of_nonpos_left (hE_min s hs) (neg_nonpos.mpr hδ_pos.le)
      _ = (G.horizon - t) * (-δ * Real.exp (-∫ τ in (0 : ℝ)..G.horizon, a τ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
  have hstrict_neg : (G.horizon - t) * (-δ * Real.exp (-∫ τ in (0 : ℝ)..G.horizon, a τ)) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr ht.2) (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hδ_pos)
      (Real.exp_pos _))
  have hftc := hψ_ac.integral_deriv_eq_sub
  have hψT : ψ G.horizon = 0 := by dsimp only [ψ, w]; rw [hu_T k .I, hu_T k .S, sub_self, mul_zero]
  have hψt_pos : 0 < ψ t := by linarith
  have hw_pos : 0 < w t := pos_of_mul_pos_right hψt_pos (Real.exp_pos _).le
  exact sub_pos.mp hw_pos

/-- At every crossing point `t ∈ [0, G.horizon]` where `u k .S t = c_ν^k / κ^k` along a sub-FBODE
solution, the susceptible value function admits a strictly negative derivative within
`[0, G.horizon]` (even when `t = t₁ k`, because `(κ^k u_t^k(S) - c_ν^k) ν̃_t^k` vanishes
continuously at the crossing). -/
theorem hasDerivWithinAt_uS_at_crossing_of_isSubFBODESolution {K : ℕ} (G : MultiPopSIR K)
    (hreg : ModelRegularity G)
    (hTlog : ∀ k, G.horizon < (1 / G.recoveryRate k) *
      Real.log (G.infectionCost k / G.vaccineCost k))
    {t₁ : Fin K → ℝ} {u : Fin K → EpidemicState → ℝ → ℝ}
    {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsSubFBODESolution G t₁ u p) (k : Fin K) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) G.horizon)
    (hcross : u k .S t = G.vaccineCost k / G.vaccineEfficacy k) :
    ∃ d < 0, HasDerivWithinAt (u k .S) d (Set.Icc (0 : ℝ) G.horizon) t := by
  have hposZ := pos_Z_of_isSubFBODESolution G hreg hsol
  have huSI := uS_lt_uI_of_isSubFBODESolution G hTlog hsol
  have hu_IR := uIR_eq_of_isSubFBODESolution hsol
  obtain ⟨hu_ac, hp_ac, hu_T, -, -, hdu⟩ := hsol
  let Z : Fin K → ℝ → ℝ := fun l s ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p s l
  have hp_cont (l : Fin K) : ContinuousOn (p l) (Set.Icc 0 G.horizon) := by
    simpa only [Set.uIcc_of_le G.horizon_pos.le] using (hp_ac l).continuousOn
  have hZ_cont : ContinuousOn (Z k) (Set.Icc 0 G.horizon) := by
    change ContinuousOn (fun s ↦ ∑ l : Fin K, G.connectivity k l * G.guideline l .I s *
        p l s .I * G.groupMass l) (Set.Icc 0 G.horizon)
    refine continuousOn_finsetSum _ fun l _ ↦ ?_
    have hpI := (EuclideanSpace.proj (𝕜 := ℝ) (ι := EpidemicState)
      .I).continuous.comp_continuousOn (hp_cont l)
    exact ((continuousOn_const.mul (G.guideline_continuousOn l .I)).mul hpI).mul continuousOn_const
  have huS_cont : ContinuousOn (u k .S) (Set.Icc 0 G.horizon) := by
    simpa only [Set.uIcc_of_le G.horizon_pos.le] using (hu_ac k .S).continuousOn
  have huI_cont : ContinuousOn (u k .I) (Set.Icc 0 G.horizon) := by
    simpa only [Set.uIcc_of_le G.horizon_pos.le] using (hu_ac k .I).continuousOn
  have hα_cont : ContinuousOn (fun s ↦ clampedOptAlpha G k Z u s) (Set.Icc 0 G.horizon) :=
    lipschitzWith_one_clampUnit.continuous.comp_continuousOn <|
      (G.guideline_continuousOn k .S).add <|
        ((continuousOn_const.mul hZ_cont).mul (huS_cont.sub huI_cont)).div_const _
  let F_cont : ℝ → ℝ := fun s ↦
    G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s * (u k .S s - u k .I s) -
      G.socialCost k * (G.guideline k .S s - clampedOptAlpha G k Z u s) ^ 2
  have hF_cont : ContinuousOn F_cont (Set.Icc 0 G.horizon) :=
    (((continuousOn_const.mul hα_cont).mul hZ_cont).mul (huS_cont.sub huI_cont)).sub
      (continuousOn_const.mul (((G.guideline_continuousOn k .S).sub hα_cont).pow 2))
  let F_ext : ℝ → ℝ := Set.IccExtend G.horizon_pos.le
    (Set.domRestrict (Set.Icc 0 G.horizon) F_cont)
  let uS_ext : ℝ → ℝ := Set.IccExtend G.horizon_pos.le
    (Set.domRestrict (Set.Icc 0 G.horizon) (u k .S))
  have hF_ext_cont : Continuous F_ext :=
    (continuousOn_iff_continuous_domRestrict.mp hF_cont).Icc_extend'
  have huS_ext_cont : Continuous uS_ext :=
    (continuousOn_iff_continuous_domRestrict.mp huS_cont).Icc_extend'
  let rhs : ℝ → ℝ := fun s ↦ F_ext s + (G.vaccineEfficacy k * uS_ext s - G.vaccineCost k) *
    nuSub t₁ k s
  have hrhs_meas : Measurable rhs :=
    hF_ext_cont.measurable.add
      (((measurable_const.mul huS_ext_cont.measurable).sub measurable_const).mul
        (measurable_nuSub t₁ k))
  have hrhs_int : IntegrableOn rhs (Set.Icc 0 G.horizon) volume := by
    have h1 : IntegrableOn F_ext (Set.Icc 0 G.horizon) volume :=
      hF_ext_cont.continuousOn.integrableOn_Icc
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := G.horizon)).exists_bound_of_continuousOn
      (f := fun s ↦ G.vaccineEfficacy k * uS_ext s - G.vaccineCost k)
      ((continuous_const.mul huS_ext_cont).sub continuous_const).continuousOn
    have h2 : IntegrableOn (fun s ↦ (G.vaccineEfficacy k * uS_ext s - G.vaccineCost k) *
        nuSub t₁ k s) (Set.Icc 0 G.horizon) volume := by
      refine (integrableOn_const (C := max M 0) (hs := measure_Icc_lt_top.ne)).mono'
        ((((measurable_const.mul huS_ext_cont.measurable).sub measurable_const).mul
          (measurable_nuSub t₁ k)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (nuSub_mem_Icc t₁ k s).1]
      have hMs : |G.vaccineEfficacy k * uS_ext s - G.vaccineCost k| ≤ M := by
        have h1 := hM s hs; rw [Real.norm_eq_abs] at h1; exact h1
      exact (mul_le_of_le_one_right (abs_nonneg _) (nuSub_mem_Icc t₁ k s).2).trans
        (hMs.trans (le_max_left M 0))
    exact h1.add h2
  have hduS_ae : ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
      HasDerivAt (u k .S) (rhs s) s := by
    filter_upwards [(hdu k).mono fun _ h ↦ h.1, ae_restrict_mem measurableSet_Icc] with s hds hs
    refine hds.congr_deriv ?_
    have hFe : F_ext s = F_cont s := Set.IccExtend_of_mem G.horizon_pos.le _ hs
    have hue : uS_ext s = u k .S s := Set.IccExtend_of_mem G.horizon_pos.le _ hs
    dsimp only [rhs]; rw [hFe, hue, (hu_IR k).1 s hs, sub_zero, nuSub_apply]
    dsimp only [F_cont]; ring
  have huS_int : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, u k .S s = u k .S 0 + ∫ r in (0 : ℝ)..s, rhs r :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      G.horizon_pos.le hrhs_int).mp ⟨hu_ac k .S, hduS_ae⟩
  have hvanish_t : G.vaccineEfficacy k * uS_ext t - G.vaccineCost k = 0 := by
    dsimp only [uS_ext]
    rw [Set.IccExtend_of_mem G.horizon_pos.le _ ht]
    change G.vaccineEfficacy k * u k .S t - G.vaccineCost k = 0
    rw [hcross, mul_div_cancel₀ _ (G.vaccineEfficacy_pos k).ne', sub_self]
  have hterm2_cont : ContinuousWithinAt
      (fun s ↦ (G.vaccineEfficacy k * uS_ext s - G.vaccineCost k) * nuSub t₁ k s)
      (Set.Icc (0 : ℝ) G.horizon) t := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hc0 : ContinuousAt (fun s ↦ G.vaccineEfficacy k * uS_ext s - G.vaccineCost k) t :=
      ((continuous_const.mul huS_ext_cont).sub continuous_const).continuousAt
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc0 ε hε
    refine ⟨δ, hδ, fun s _ hsδ ↦ ?_⟩
    rw [hvanish_t, zero_mul, Real.dist_eq, sub_zero, abs_mul,
      abs_of_nonneg (nuSub_mem_Icc t₁ k s).1]
    have h1 := hclose hsδ
    rw [hvanish_t, Real.dist_eq, sub_zero] at h1
    exact (mul_le_of_le_one_right (abs_nonneg _) (nuSub_mem_Icc t₁ k s).2).trans_lt h1
  have hrhs_cont_t : ContinuousWithinAt rhs (Set.Icc (0 : ℝ) G.horizon) t :=
    hF_ext_cont.continuousAt.continuousWithinAt.add hterm2_cont
  have : Fact (t ∈ Set.Icc (0 : ℝ) G.horizon) := ⟨ht⟩
  have hd_u : HasDerivWithinAt (u k .S) (rhs t) (Set.Icc (0 : ℝ) G.horizon) t :=
    ((intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Icc (0 : ℝ) G.horizon)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hrhs_int.mono_set (Set.Icc_subset_Icc_right ht.2)))
      hrhs_meas.stronglyMeasurable.stronglyMeasurableAtFilter
      hrhs_cont_t).const_add (u k .S 0)).congr huS_int (huS_int t ht)
  have ht_lt : t < G.horizon := lt_of_le_of_ne ht.2 fun h ↦ by
    rw [h, hu_T k .S] at hcross
    linarith [div_pos (G.vaccineCost_pos k) (G.vaccineEfficacy_pos k)]
  have hrhs_t_eq : rhs t = F_cont t := by
    dsimp only [rhs]
    rw [hvanish_t, zero_mul, add_zero]
    dsimp only [F_ext]
    rw [Set.IccExtend_of_mem G.horizon_pos.le _ ht]
    rfl
  have hrhs_neg : rhs t < 0 := by
    rw [hrhs_t_eq]; dsimp only [F_cont]
    rcases eq_or_lt_of_le (clampedOptAlpha_mem_Icc G k Z u t).1 with hα0 | hα_pos
    · rw [← hα0, mul_zero, zero_mul, zero_mul, zero_sub, sub_zero]
      exact neg_lt_zero.mpr (mul_pos (G.socialCost_pos k)
        (sq_pos_of_pos (G.guideline_mem_Ioc k .S t ht).1))
    · linarith [mul_neg_of_pos_of_neg (mul_pos (mul_pos (G.transmissionRate_pos k) hα_pos)
          (hposZ k t ht)) (sub_neg.mpr (huSI k t ⟨ht.1, ht_lt⟩)),
        mul_nonneg (G.socialCost_pos k).le
          (sq_nonneg (G.guideline k .S t - clampedOptAlpha G k Z u t))]
  exact ⟨rhs t, hrhs_neg, hd_u⟩

private lemma encard_level_le_one_of_neg_deriv {f : ℝ → ℝ} {T θ : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) T))
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, f t = θ → ∃ d < 0, HasDerivWithinAt f d (Set.Icc 0 T) t) :
    ({t : Set.Icc (0 : ℝ) T | f t.1 = θ}).encard ≤ 1 := by
  have hord : ∀ a b : Set.Icc (0 : ℝ) T, f a.1 = θ → f b.1 = θ → a.1 < b.1 → False := by
    intro a b ha hb hab
    obtain ⟨da, hda, hfa⟩ := hderiv a.1 a.2 ha
    have hev_a := hfa.limsup_slope_le hda
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_a
    obtain ⟨ηa, hηa, hslope_a⟩ := hev_a
    set c : ℝ := min ((a.1 + b.1) / 2) (a.1 + ηa / 2)
    have ha_lt_c : a.1 < c := lt_min (by linarith) (by linarith)
    have hc_lt_b : c < b.1 := (min_le_left _ _).trans_lt (by linarith)
    have hc_mem : c ∈ Set.Icc (0 : ℝ) T := ⟨a.2.1.trans ha_lt_c.le, hc_lt_b.le.trans b.2.2⟩
    have hsl_a := hslope_a (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ha_lt_c)]
      linarith [min_le_right ((a.1 + b.1) / 2) (a.1 + ηa / 2)]) ⟨hc_mem, ne_of_gt ha_lt_c⟩
    rw [slope_def_field] at hsl_a
    have hfc_lt : f c < θ := by
      have hnum : f c - f a.1 < 0 := by
        by_contra hge; push Not at hge
        linarith [div_nonneg hge (sub_pos.mpr ha_lt_c).le]
      linarith
    let S' : Set ℝ := Set.Icc c b.1 ∩ f ⁻¹' {θ}
    have hS'_closed : IsClosed S' :=
      (hf_cont.mono (Set.Icc_subset_Icc hc_mem.1 b.2.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    have hS'_bdd : BddBelow S' := ⟨c, fun _ hs ↦ hs.1.1⟩
    set τ : ℝ := sInf S'
    have hτ_mem : τ ∈ S' := hS'_closed.csInf_mem ⟨b.1, ⟨hc_lt_b.le, le_rfl⟩, hb⟩ hS'_bdd
    have hc_lt_τ : c < τ := lt_of_le_of_ne hτ_mem.1.1 fun h ↦ by
      have : f c = θ := h ▸ hτ_mem.2; linarith
    have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) T := ⟨hc_mem.1.trans hτ_mem.1.1, hτ_mem.1.2.trans b.2.2⟩
    have hlt_on : ∀ s ∈ Set.Ico c τ, f s < θ := fun s hs ↦ by_contra fun hge ↦ by
      obtain ⟨r, hr_mem, hrθ⟩ := intermediate_value_Icc hs.1
        (hf_cont.mono (Set.Icc_subset_Icc hc_mem.1 (hs.2.le.trans (hτ_mem.1.2.trans b.2.2))))
        ⟨hfc_lt.le, not_lt.mp hge⟩
      have := csInf_le hS'_bdd ⟨⟨hr_mem.1, hr_mem.2.trans (hs.2.le.trans hτ_mem.1.2)⟩, hrθ⟩
      linarith [hr_mem.2, hs.2]
    obtain ⟨dτ, hdτ, hfτ⟩ := hderiv τ hτ_Icc hτ_mem.2
    have hev_τ := hfτ.limsup_slope_le hdτ
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_τ
    obtain ⟨ητ, hητ, hslope_τ⟩ := hev_τ
    set s : ℝ := max ((c + τ) / 2) (τ - ητ / 2)
    have hc_le_s : c ≤ s := le_trans (by linarith) (le_max_left _ _)
    have hs_lt_τ : s < τ := max_lt (by linarith) (by linarith)
    have hs_mem : s ∈ Set.Icc (0 : ℝ) T := ⟨hc_mem.1.trans hc_le_s, hs_lt_τ.le.trans hτ_Icc.2⟩
    have hsl_τ := hslope_τ (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt_τ)]
      linarith [le_max_right ((c + τ) / 2) (τ - ητ / 2)]) ⟨hs_mem, ne_of_lt hs_lt_τ⟩
    rw [slope_def_field] at hsl_τ
    have hfs_gt : θ < f s := by
      by_contra hle; push Not at hle
      have hnum : f s - f τ ≤ 0 := by linarith [show f τ = θ from hτ_mem.2]
      linarith [div_nonneg_of_nonpos hnum (sub_neg.mpr hs_lt_τ).le]
    linarith [hlt_on s ⟨hc_le_s, hs_lt_τ⟩]
  refine Set.encard_le_one_iff.mpr fun a b ha hb ↦ ?_
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · exact False.elim (hord a b ha hb hlt)
  · exact Subtype.ext heq
  · exact False.elim (hord b a hb ha hgt)

/-- Under `ModelRegularity G` and the short-time logarithmic horizon bound
`T < (1 / γ^k) log(c_I^k / c_ν^k)` (which implies `c_ν^k < c_I^k`) for all `k : Fin K`, each
susceptible value function `t ↦ u_t^{t₁, k}(S)` along any sub-FBODE solution meets the vaccination
threshold `c_ν^k / κ^k` at most once on `[0, G.horizon]`. -/
theorem subFBODE_one_jump {K : ℕ} (G : MultiPopSIR K) (hreg : ModelRegularity G)
    (hTlog : ∀ k, G.horizon < (1 / G.recoveryRate k) *
      Real.log (G.infectionCost k / G.vaccineCost k))
    {t₁ : Fin K → ℝ} {u : Fin K → EpidemicState → ℝ → ℝ}
    {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsSubFBODESolution G t₁ u p) (k : Fin K) :
    ({t : Set.Icc (0 : ℝ) G.horizon |
      u k .S t.1 = G.vaccineCost k / G.vaccineEfficacy k}).encard ≤ 1 :=
  encard_level_le_one_of_neg_deriv
    (by simpa only [Set.uIcc_of_le G.horizon_pos.le] using (hsol.1 k .S).continuousOn)
    fun _ ht hcross ↦ hasDerivWithinAt_uS_at_crossing_of_isSubFBODESolution G hreg hTlog hsol k
      ht hcross

/-- Under `ModelRegularity G`, `IsShortTimeContraction G`, and the short-time logarithmic horizon
bound, the continuous susceptible value path `subFBODESolUSPath G hG t₁` belongs to the
threshold-crossing space `thresholdCrossingSet` for every `t₁`. -/
theorem subFBODESolUSPath_mem_thresholdCrossingSet {K : ℕ} (G : MultiPopSIR K)
    (hreg : ModelRegularity G) (hG : IsShortTimeContraction G)
    (hTlog : ∀ k, G.horizon < (1 / G.recoveryRate k) *
      Real.log (G.infectionCost k / G.vaccineCost k))
    (t₁ : Fin K → ℝ) :
    subFBODESolUSPath G hG t₁ ∈
      thresholdCrossingSet G.horizon (fun k ↦ G.vaccineCost k / G.vaccineEfficacy k) := by
  have hsol := isSubFBODESolution_subFBODESol G hG t₁
  rw [mem_thresholdCrossingSet_iff]
  refine ⟨G.horizon_pos.le, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k t hcross ↦ ?_⟩
  · refine (subFBODESolU_S_ac G hG t₁ k).congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le G.horizon_pos.le] at hs
    rw [coordExtend_of_mem G.horizon_pos.le _ k hs, subFBODESolUSPath_apply]
  · rw [subFBODESolUSPath_apply]; exact subFBODESolU_S_terminal G hG t₁ k
  · simpa only [subFBODESolUSPath_apply] using subFBODE_one_jump G hreg hTlog hsol k
  · rw [subFBODESolUSPath_apply] at hcross
    obtain ⟨d, hd, hdu⟩ :=
      hasDerivWithinAt_uS_at_crossing_of_isSubFBODESolution G hreg hTlog hsol k t.2 hcross
    refine ⟨d, hd, hdu.congr (fun s hs ↦ ?_) ?_⟩
    · rw [coordExtend_of_mem G.horizon_pos.le _ k hs, subFBODESolUSPath_apply]
    · rw [coordExtend_of_mem G.horizon_pos.le _ k t.2, subFBODESolUSPath_apply]

end SubFBODEOneJump

/-! ### Full-FBODE Existence via Brouwer's Fixed-Point Theorem (Theorem 2.10) -/

section FullFBODEExistence

/-- The jump-time update map `f : [0, G.horizon]^K → [0, G.horizon]^K` mapping a prescribed
vaccination jump-time vector `t₁` to the threshold-crossing times of the induced sub-FBODE
susceptible value function `u^{t₁}(S)`. -/
noncomputable def jumpTimeUpdateMap {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) : Fin K → ℝ :=
  hittingTimeMap G.horizon (fun k ↦ G.vaccineCost k / G.vaccineEfficacy k)
    (subFBODESolUSPath G hG t₁)

/-- Unfolding lemma for `jumpTimeUpdateMap`. -/
theorem jumpTimeUpdateMap_def {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) :
    jumpTimeUpdateMap G hG t₁ =
      hittingTimeMap G.horizon (fun k ↦ G.vaccineCost k / G.vaccineEfficacy k)
        (subFBODESolUSPath G hG t₁) := by
  dsimp only [jumpTimeUpdateMap]

/-- `jumpTimeUpdateMap G hG` maps the compact box `[0, G.horizon]^K` into itself. -/
theorem jumpTimeUpdateMap_mapsTo {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G) :
    Set.MapsTo (jumpTimeUpdateMap G hG)
      (Set.pi Set.univ fun _ : Fin K ↦ Set.Icc (0 : ℝ) G.horizon)
      (Set.pi Set.univ fun _ : Fin K ↦ Set.Icc (0 : ℝ) G.horizon) := fun t₁ _ k _ ↦ by
  rw [jumpTimeUpdateMap_def]
  exact hittingTimeMap_mem_box G.horizon_pos.le _ (subFBODESolUSPath G hG t₁) k

/-- Continuity of `jumpTimeUpdateMap G hG` on `[0, G.horizon]^K`, obtained by composing
`continuousOn_subFBODESolUSPath`, `subFBODESolUSPath_mem_thresholdCrossingSet`, and
`continuousOn_hittingTimeMap`. -/
theorem continuousOn_jumpTimeUpdateMap {K : ℕ} (G : MultiPopSIR K) (hreg : ModelRegularity G)
    (hG : IsShortTimeContraction G)
    (hTlog : ∀ k, G.horizon < (1 / G.recoveryRate k) *
      Real.log (G.infectionCost k / G.vaccineCost k)) :
    ContinuousOn (jumpTimeUpdateMap G hG)
      (Set.pi Set.univ fun _ : Fin K ↦ Set.Icc (0 : ℝ) G.horizon) := by
  have hcomp : ContinuousOn
      (hittingTimeMap G.horizon (fun k ↦ G.vaccineCost k / G.vaccineEfficacy k) ∘
        subFBODESolUSPath G hG)
      (Set.pi Set.univ fun _ : Fin K ↦ Set.Icc (0 : ℝ) G.horizon) :=
    (continuousOn_hittingTimeMap G.horizon_pos (fun k ↦
      (div_pos (G.vaccineCost_pos k) (G.vaccineEfficacy_pos k)).le)).comp
      (continuousOn_subFBODESolUSPath G hG)
      fun t₁ _ ↦ subFBODESolUSPath_mem_thresholdCrossingSet G hreg hG hTlog t₁
  exact hcomp.congr fun t₁ _ ↦ jumpTimeUpdateMap_def G hG t₁

/-- Existence of a fixed point `τStar ∈ [0, G.horizon]^K` of `jumpTimeUpdateMap G hG` by Brouwer's
fixed-point theorem on the compact convex cube `[0, G.horizon]^K`. -/
theorem exists_fixedPt_jumpTimeUpdateMap {K : ℕ} (G : MultiPopSIR K) (hreg : ModelRegularity G)
    (hG : IsShortTimeContraction G)
    (hTlog : ∀ k, G.horizon < (1 / G.recoveryRate k) *
      Real.log (G.infectionCost k / G.vaccineCost k)) :
    ∃ τStar ∈ Set.pi Set.univ (fun _ : Fin K ↦ Set.Icc (0 : ℝ) G.horizon),
      Function.IsFixedPt (jumpTimeUpdateMap G hG) τStar := by
  let C : Set (Fin K → ℝ) := Set.pi Set.univ fun _ : Fin K ↦ Set.Icc (0 : ℝ) G.horizon
  have hC_compact : IsCompact C := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hC_convex : Convex ℝ C := convex_pi fun _ _ ↦ convex_Icc 0 G.horizon
  have hC_nonempty : C.Nonempty := ⟨fun _ ↦ 0, fun _ _ ↦ Set.left_mem_Icc.mpr G.horizon_pos.le⟩
  exact TauCeti.brouwerFixedPoint_compactConvex_continuousOn hC_compact hC_convex hC_nonempty
    (continuousOn_jumpTimeUpdateMap G hreg hG hTlog) (jumpTimeUpdateMap_mapsTo G hG)

private lemma optVac_eq_nuSub_of_fixedPt {K : ℕ} (G : MultiPopSIR K) (hreg : ModelRegularity G)
    (hG : IsShortTimeContraction G)
    (hTlog : ∀ k, G.horizon < (1 / G.recoveryRate k) *
      Real.log (G.infectionCost k / G.vaccineCost k))
    {τStar : Fin K → ℝ} (hfix : Function.IsFixedPt (jumpTimeUpdateMap G hG) τStar) :
    ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) G.horizon,
      optVac G k (subFBODESolU G hG τStar) s = if s < τStar k then 1 else 0 := by
  let c : Fin K → ℝ := fun k ↦ G.vaccineCost k / G.vaccineEfficacy k
  have hc_nn : ∀ k, 0 ≤ c k := fun k ↦ (div_pos (G.vaccineCost_pos k) (G.vaccineEfficacy_pos k)).le
  have hA_rel : subFBODESolUSPath G hG τStar ∈ relaxedThresholdCrossingSet G.horizon c :=
    thresholdCrossingSet_subset_relaxed G.horizon c
      (subFBODESolUSPath_mem_thresholdCrossingSet G hreg hG hTlog τStar)
  intro k s hs
  have hτk : hittingTimeCoord G.horizon c (subFBODESolUSPath G hG τStar) k = τStar k := by
    have h1 := congrFun hfix.eq k
    rwa [jumpTimeUpdateMap_def, hittingTimeMap_apply] at h1
  change (if G.vaccineCost k < G.vaccineEfficacy k * subFBODESolU G hG τStar k .S s then 1 else 0) =
    if s < τStar k then 1 else 0
  rcases lt_trichotomy s (τStar k) with hlt | heq | hgt
  · have hgt_c : c k < subFBODESolU G hG τStar k .S s := by
      have := coord_gt_of_lt_hittingTimeCoord G.horizon_pos hA_rel (hc_nn k) (s := ⟨s, hs⟩)
        (hτk.symm ▸ hlt)
      rwa [subFBODESolUSPath_apply] at this
    rw [ite_eq_left hlt, ite_eq_left ((div_lt_iff₀' (G.vaccineEfficacy_pos k)).mp hgt_c)]
  · rw [heq, ite_eq_right (lt_irrefl _)]
    have hle_c : subFBODESolU G hG τStar k .S (τStar k) ≤ c k := by
      rcases lt_trichotomy ((subFBODESolUSPath G hG τStar ⟨0,
          Set.left_mem_Icc.mpr G.horizon_pos.le⟩).ofLp k) (c k) with h0lt | h0eq | h0gt
      · have hτ0 : τStar k = 0 := hτk.symm.trans
          (hittingTimeCoord_eq_zero_of_mem_relaxed_of_init_lt G.horizon_pos hA_rel h0lt)
        rw [hτ0]
        rw [subFBODESolUSPath_apply] at h0lt; exact h0lt.le
      · have hτ0 : τStar k = 0 := hτk.symm.trans
          (hittingTimeCoord_eq_zero_of_mem_relaxed_of_init_eq G.horizon_pos hA_rel h0eq)
        rw [hτ0]
        rw [subFBODESolUSPath_apply] at h0eq; exact h0eq.le
      · have hτ_eq := coord_hittingTimeCoord_of_mem_relaxed_of_init_gt G.horizon_pos hA_rel
          (div_pos (G.vaccineCost_pos k) (G.vaccineEfficacy_pos k)) h0gt
        have hτ_mem : τStar k ∈ Set.Icc (0 : ℝ) G.horizon := heq ▸ hs
        have hsub : (⟨hittingTimeCoord G.horizon c (subFBODESolUSPath G hG τStar) k,
            hittingTimeCoord_mem_Icc G.horizon_pos.le c (subFBODESolUSPath G hG τStar) k⟩ :
            Set.Icc (0 : ℝ) G.horizon) = ⟨τStar k, hτ_mem⟩ := Subtype.ext hτk
        rw [hsub, subFBODESolUSPath_apply] at hτ_eq
        exact hτ_eq.le
    refine ite_eq_right (not_lt.mpr ?_)
    exact (le_div_iff₀' (G.vaccineEfficacy_pos k)).mp hle_c
  · have hlt_c : subFBODESolU G hG τStar k .S s < c k := by
      have := coord_lt_of_hittingTimeCoord_lt G.horizon_pos hA_rel (hc_nn k) (s := ⟨s, hs⟩)
        (hτk.symm ▸ hgt)
      rwa [subFBODESolUSPath_apply] at this
    rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_right (not_lt.mpr
      ((le_div_iff₀' (G.vaccineEfficacy_pos k)).mp hlt_c.le))]

/-- Under `ModelRegularity G`, `IsShortTimeContraction G`, and `T < (1 / γ^k) log(c_I^k / c_ν^k)`
(which implies `c_ν^k < c_I^k`) for all `k : Fin K`, the clamped full-FBODE system admits at least
one Carathéodory solution `(u, p)` on `[0, G.horizon]`. -/
theorem exists_clampedFBODESolution {K : ℕ} (G : MultiPopSIR K) (hreg : ModelRegularity G)
    (hG : IsShortTimeContraction G)
    (hTlog : ∀ k, G.horizon < (1 / G.recoveryRate k) *
      Real.log (G.infectionCost k / G.vaccineCost k)) :
    ∃ u : Fin K → EpidemicState → ℝ → ℝ,
      ∃ p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState,
        IsClampedFBODESolution G u p := by
  obtain ⟨τStar, -, hfix⟩ := exists_fixedPt_jumpTimeUpdateMap G hreg hG hTlog
  have hsub := isSubFBODESolution_subFBODESol G hG τStar
  have hν_eq := optVac_eq_nuSub_of_fixedPt G hreg hG hTlog hfix
  obtain ⟨hu_ac, hp_ac, hu_T, hp_0, hdp, hdu⟩ := hsub
  refine ⟨subFBODESolU G hG τStar, subFBODESolP G hG τStar, hu_ac, hp_ac, hu_T, hp_0, ?_, ?_⟩
  · intro k
    filter_upwards [hdp k, ae_restrict_mem measurableSet_Icc] with s hds hs
    refine ⟨hds.1.congr_deriv ?_, hds.2.1, hds.2.2.congr_deriv ?_⟩ <;> rw [hν_eq k s hs]
  · intro k
    filter_upwards [hdu k, ae_restrict_mem measurableSet_Icc] with s hds hs
    exact ⟨hds.1.congr_deriv (by rw [hν_eq k s hs]), hds.2.1, hds.2.2⟩

/-- Under `ModelRegularity G`, `IsShortTimeContraction G`, `IsShortTimePosAlpha G`, and
`T < (1 / γ^k) log(c_I^k / c_ν^k)` (which implies `c_ν^k < c_I^k`) for all `k : Fin K`, the
unclamped full-FBODE system `IsFBODESolution G u p` admits at least one Carathéodory solution
`(u, p)` on `[0, G.horizon]` that simultaneously solves `IsClampedFBODESolution G u p`. -/
theorem exists_fbodeSolution {K : ℕ} (G : MultiPopSIR K) (hreg : ModelRegularity G)
    (hG : IsShortTimeContraction G) (hα : IsShortTimePosAlpha G)
    (hTlog : ∀ k, G.horizon < (1 / G.recoveryRate k) *
      Real.log (G.infectionCost k / G.vaccineCost k)) :
    ∃ u : Fin K → EpidemicState → ℝ → ℝ,
      ∃ p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState,
        IsFBODESolution G u p ∧ IsClampedFBODESolution G u p := by
  obtain ⟨u, p, hclamped⟩ := exists_clampedFBODESolution G hreg hG hTlog
  have hsimp := simplex_of_isClampedFBODESolution G hclamped
  have huI := uI_eq_explicit_of_isClampedFBODESolution G hclamped
  have huSI := uS_lt_uI_of_isClampedFBODESolution G hclamped
  let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
  have hα_eq : ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) G.horizon,
      clampedOptAlpha G k Z u s = unclampedOptAlpha G k Z u s := by
    intro k s hs
    refine clampedOptAlpha_eq_unclamped G k ⟨?_, ?_⟩
    · have hZ_le : Z k s ≤ G.maxAggregateBound :=
        meanFieldAggregate_le_maxAggregateBound G
          (fun l ↦ ⟨(G.guideline_mem_Ioc l .I s hs).1.le, (G.guideline_mem_Ioc l .I s hs).2⟩)
          (fun l ↦ ⟨(hsimp.1 l s hs).1 .I, ODE.coord_le_of_mem_massSimplex (hsimp.1 l s hs) .I⟩) k
      have huS_nn : 0 ≤ u k .S s := by
        have hmf := mfne_of_isClampedFBODESolution G hclamped
        obtain ⟨-, -, -, hval⟩ := hmf
        have hZ_cont : ContinuousOn (Z k) (Set.Icc (0 : ℝ) G.horizon) := by
          change ContinuousOn (fun r ↦ ∑ l : Fin K, G.connectivity k l * G.guideline l .I r *
              p l r .I * G.groupMass l) (Set.Icc (0 : ℝ) G.horizon)
          refine continuousOn_finsetSum _ fun l _ ↦ ?_
          have hpI := (EuclideanSpace.proj (𝕜 := ℝ) (ι := EpidemicState)
            .I).continuous.comp_continuousOn
              (by simpa only [Set.uIcc_of_le G.horizon_pos.le] using (hclamped.2.1 l).continuousOn)
          exact ((continuousOn_const.mul (G.guideline_continuousOn l .I)).mul hpI).mul
            continuousOn_const
        rw [hval k s hs .S]
        exact valueFunction_nonneg G k hZ_cont.integrableOn_Icc hs .S
      have hdiff_le : u k .I s - u k .S s ≤ G.infectionCost k * G.horizon := by
        have huI_eq : u k .I s = subFBODEValI G k s := by
          rw [huI k s hs, subFBODEValI_apply]
        linarith [subFBODEValI_le G k hs, huI_eq]
      have hZ_nn : 0 ≤ Z k s := (hsimp.2 k s hs).1
      have hdiff_nn : 0 ≤ u k .I s - u k .S s := by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · rw [hclamped.2.2.1 k .I, hclamped.2.2.1 k .S, sub_self]
        · exact (sub_pos.mpr (huSI k s ⟨hs.1, hlt⟩)).le
      have hnum_le : G.transmissionRate k * Z k s * (u k .I s - u k .S s) ≤
          G.transmissionRate k * G.maxAggregateBound * (G.infectionCost k * G.horizon) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hZ_le (G.transmissionRate_pos k).le) hdiff_le
          hdiff_nn (mul_nonneg (G.transmissionRate_pos k).le G.maxAggregateBound_nonneg)
      have hdiv_le : G.transmissionRate k * Z k s * (u k .I s - u k .S s) / (2 * G.socialCost k) ≤
          G.transmissionRate k * G.maxAggregateBound * (G.infectionCost k * G.horizon) /
            (2 * G.socialCost k) :=
        div_le_div_of_nonneg_right hnum_le (by linarith [G.socialCost_pos k])
      have hpos := (isShortTimePosAlpha_iff.mp hα) k s hs
      change 0 ≤ G.guideline k .S s +
        G.transmissionRate k * Z k s * (u k .S s - u k .I s) / (2 * G.socialCost k)
      have hneg : G.transmissionRate k * Z k s * (u k .S s - u k .I s) / (2 * G.socialCost k) =
          -(G.transmissionRate k * Z k s * (u k .I s - u k .S s) / (2 * G.socialCost k)) := by ring
      linarith
    · have hZ_nn : 0 ≤ Z k s := (hsimp.2 k s hs).1
      have hdiff_le0 : u k .S s - u k .I s ≤ 0 := by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · rw [hclamped.2.2.1 k .S, hclamped.2.2.1 k .I, sub_self]
        · exact (sub_neg.mpr (huSI k s ⟨hs.1, hlt⟩)).le
      have hterm :
          G.transmissionRate k * Z k s * (u k .S s - u k .I s) / (2 * G.socialCost k) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (G.transmissionRate_pos k).le hZ_nn) hdiff_le0)
          (by linarith [G.socialCost_pos k])
      change G.guideline k .S s +
        G.transmissionRate k * Z k s * (u k .S s - u k .I s) / (2 * G.socialCost k) ≤ 1
      linarith [(G.guideline_mem_Ioc k .S s hs).2]
  obtain ⟨hu_ac, hp_ac, hu_T, hp_0, hdp, hdu⟩ := hclamped
  refine ⟨u, p, ⟨hu_ac, hp_ac, hu_T, hp_0, ?_, ?_⟩, ⟨hu_ac, hp_ac, hu_T, hp_0, hdp, hdu⟩⟩
  · intro k
    filter_upwards [hdp k, ae_restrict_mem measurableSet_Icc] with s hds hs
    refine ⟨hds.1.congr_deriv ?_, hds.2.1.congr_deriv ?_, hds.2.2⟩ <;> rw [hα_eq k s hs]
  · intro k
    filter_upwards [hdu k, ae_restrict_mem measurableSet_Icc] with s hds hs
    exact ⟨hds.1.congr_deriv (by rw [hα_eq k s hs]), hds.2.1, hds.2.2⟩

/-- Existential short-time FBODE existence: for any multi-population SIR game `G` satisfying
`ModelRegularity G` and `c_ν^k < c_I^k` for all `k : Fin K`, there exists a positive horizon
threshold `T₀ ∈ (0, G.horizon]` such that for every `T ∈ (0, T₀]`, the truncated-horizon game
`G.withHorizon hT _` admits a Carathéodory solution `(u, p)` of both the unclamped FBODE
`IsFBODESolution` and the clamped FBODE `IsClampedFBODESolution`. -/
theorem exists_fbodeSolution_of_shortHorizon {K : ℕ} (G : MultiPopSIR K)
    (hreg : ModelRegularity G) (hc : ∀ k, G.vaccineCost k < G.infectionCost k) :
    ∃ T₀ : ℝ, ∃ hT₀ : T₀ ∈ Set.Ioc (0 : ℝ) G.horizon,
      ∀ {T : ℝ} (hT : 0 < T) (hTT₀ : T ≤ T₀),
        let G' := G.withHorizon hT (hTT₀.trans hT₀.2)
        ∃ u : Fin K → EpidemicState → ℝ → ℝ,
          ∃ p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState,
            IsFBODESolution G' u p ∧ IsClampedFBODESolution G' u p := by
  obtain ⟨T₀, hT₀, hbounds⟩ := exists_shortTime_bounds G
  refine ⟨T₀, hT₀, fun {T} hT hTT₀ ↦ ?_⟩
  obtain ⟨hcontr, hposα, hlog⟩ := hbounds hT hTT₀
  exact exists_fbodeSolution (G.withHorizon hT (hTT₀.trans hT₀.2))
    ((modelRegularity_withHorizon_iff G hT (hTT₀.trans hT₀.2)).mpr hreg)
    hcontr hposα (fun k ↦ hlog k (hc k))

/-- Existence of a multi-population Mean Field Nash Equilibrium with at-most-one-jump bang-bang
vaccination strategy on any sufficiently short time horizon whenever `ModelRegularity G` and
`c_ν^k < c_I^k` hold. -/
theorem exists_mfne_of_shortHorizon {K : ℕ} (G : MultiPopSIR K)
    (hreg : ModelRegularity G) (hc : ∀ k, G.vaccineCost k < G.infectionCost k) :
    ∃ T₀ : ℝ, ∃ hT₀ : T₀ ∈ Set.Ioc (0 : ℝ) G.horizon,
      ∀ {T : ℝ} (hT : 0 < T) (hTT₀ : T ≤ T₀),
        let G' := G.withHorizon hT (hTT₀.trans hT₀.2)
        ∃ (uHat : Fin K → EpidemicControl G'.horizon)
          (p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState)
          (t₁ : Fin K → ℝ),
          IsMFNE G' uHat (fun k t ↦ meanFieldAggregate G' (fun l ↦ G'.guideline l .I) p t k) p ∧
          (∀ k, t₁ k ∈ Set.Ico (0 : ℝ) G'.horizon) ∧
          (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G'.horizon,
            (uHat k).vaccine t = if t < t₁ k then 1 else 0) := by
  obtain ⟨T₀, hT₀, hex⟩ := exists_fbodeSolution_of_shortHorizon G hreg hc
  refine ⟨T₀, hT₀, fun {T} hT hTT₀ ↦ ?_⟩
  let G' := G.withHorizon hT (hTT₀.trans hT₀.2)
  obtain ⟨u, p, -, hclamped⟩ := hex hT hTT₀
  obtain ⟨uHat, huHat_eq, hmfne, -⟩ := mfne_of_isClampedFBODESolution G' hclamped
  obtain ⟨-, -, t₁, ht₁_mem, ht₁_vac, -, -⟩ :=
    charac_bang_bang G' ((modelRegularity_withHorizon_iff G hT (hTT₀.trans hT₀.2)).mpr hreg)
      hclamped
  exact ⟨uHat, p, t₁, hmfne, ht₁_mem, fun k t ht ↦ by rw [(huHat_eq k).2.2.2]; exact ht₁_vac k t ht⟩

end FullFBODEExistence

/-! ### Intended-Domain Non-Vacuity on Paper Benchmarks (Tables 1–3) -/

section BenchmarkExistence

/-- Joint satisfiability on the single-population SIR benchmark `tableOneSinglePopSIR` (`K = 1`):
for all sufficiently short horizons `T > 0`, `tableOneSinglePopSIR.withHorizon` admits a
Carathéodory solution to both the unclamped and clamped FBODE systems. -/
theorem exists_fbodeSolution_tableOne_shortHorizon :
    ∃ T₀ : ℝ, ∃ hT₀ : T₀ ∈ Set.Ioc (0 : ℝ) tableOneSinglePopSIR.horizon,
      ∀ {T : ℝ} (hT : 0 < T) (hTT₀ : T ≤ T₀),
        let G' := tableOneSinglePopSIR.withHorizon hT (hTT₀.trans hT₀.2)
        ∃ u : Fin 1 → EpidemicState → ℝ → ℝ,
          ∃ p : Fin 1 → ℝ → EuclideanSpace ℝ EpidemicState,
            IsFBODESolution G' u p ∧ IsClampedFBODESolution G' u p :=
  exists_fbodeSolution_of_shortHorizon tableOneSinglePopSIR modelRegularity_tableOneSinglePopSIR
    fun _ ↦ by
      change (1 / 1000 : ℝ) < 1
      norm_num

/-- Joint satisfiability on the heterogeneous 3-group socioeconomic SIR benchmark
`tableTwoMultiPopSIR` (`K = 3`, low/middle/high income with asymmetric transmission and costs and
nontrivial contact matrix): for all sufficiently short horizons `T > 0`,
`tableTwoMultiPopSIR.withHorizon` admits a Carathéodory solution to both the unclamped and clamped
FBODE systems. -/
theorem exists_fbodeSolution_tableTwo_shortHorizon :
    ∃ T₀ : ℝ, ∃ hT₀ : T₀ ∈ Set.Ioc (0 : ℝ) tableTwoMultiPopSIR.horizon,
      ∀ {T : ℝ} (hT : 0 < T) (hTT₀ : T ≤ T₀),
        let G' := tableTwoMultiPopSIR.withHorizon hT (hTT₀.trans hT₀.2)
        ∃ u : Fin 3 → EpidemicState → ℝ → ℝ,
          ∃ p : Fin 3 → ℝ → EuclideanSpace ℝ EpidemicState,
            IsFBODESolution G' u p ∧ IsClampedFBODESolution G' u p :=
  exists_fbodeSolution_of_shortHorizon tableTwoMultiPopSIR modelRegularity_tableTwoMultiPopSIR
    fun k ↦ by
      fin_cases k <;>
        [change (15 / 1000 : ℝ) < 105 / 100;
         change (13 / 1000 : ℝ) < 1;
         change (9 / 1000 : ℝ) < 80 / 100] <;> norm_num

end BenchmarkExistence

end Papers.arxiv_2604_22946
