module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens, Bart P. G. van Parys,
   Bert Zwart, "Large and Moderate Deviations for Conservative Tail-Index Estimation",
   arXiv:2609.31127v1, https://arxiv.org/abs/2609.31127v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2609_31127.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Independence.InfinitePi

/-!
# Tail-Quantile Coupling, Fréchet MDA, Rényi Spacings, and Uniform Conservativeness

Foundational couplings and limit laws from Sections 1–2 of Martijn Gösgens, Bart P. G. van Parys,
and Bert Zwart, *Large and Moderate Deviations for Conservative Tail-Index Estimation*
(`arXiv:2609.31127`), under standard Lean axioms.

## Main declarations

* `map_neg_exp_expMeasure`, `rvLaw_tailQuantile_eq`, `frechet_mda_of_isTailQuantileClass`:
  inverse transform coupling for `tailQuantile` and Fréchet MDA for `U ∈ RV'_{1/α}`.
* `renyiOrderDec`, `renyiIncLin`, `renyiIncInv`, `renyiIncEquiv`, `det_renyiIncLin`,
  `map_renyiOrderDec_expMeasure_eq_map_decOrderStat`: Rényi representation via Jacobian `1 / n!`.
* `map_decOrderStat_rvLaw_eq_map_renyiOrderDec`, `map_topOrderStats_rvLaw_eq_map_renyiOrderDec`,
  `map_hillStatFin_rvLaw_eq_map_renyi`, `indepFun_finset_pi_expMeasure`,
  `indepFun_renyiPrefix_renyiOrderDec`, `hasLaw_renyiDiff_sub_orderStats`,
  `indepFun_renyiDiff_renyiOrderDec`, `hasLaw_sum_renyiPrefix_gammaMeasure`,
  `indepFun_sum_renyiPrefix_renyiOrderDec`: exponential-spacing coupling and independence laws.
* `truncQuantile`, `isTailQuantileClass_truncQuantile`, `tendsto_measure_truncQuantile_eq`,
  `tendsto_prob_zero_of_isUniformlyConservativeAtRate`: uniform conservativeness obstruction.

## Source correspondence

Corresponds to `body.tex`: L25–36 (`rvLaw_tailQuantile_eq`,
`frechet_mda_of_isTailQuantileClass`), L84–96 (`\label{eq:conservative-uniform}`), and L212–220
(`\label{eq:exp-spacing-coupling}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2609_31127

/-! ### 1. Tail Quantile Coupling and Fréchet Maximum Domain of Attraction -/

/-- Pushing `expMeasure 1` forward by `e ↦ 1 - exp (-e)` yields `volume.restrict (Ioo 0 1)`. -/
theorem map_neg_exp_expMeasure :
    (expMeasure 1).map (fun e ↦ 1 - Real.exp (-e)) = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmeas : Measurable (fun e : ℝ ↦ 1 - Real.exp (-e)) :=
    measurable_const.sub (Real.measurable_exp.comp measurable_neg)
  let _ : IsProbabilityMeasure ((expMeasure 1).map (fun e ↦ 1 - Real.exp (-e))) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply hmeas measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases le_or_gt x 0 with hx0 | hx0
  · have hemp : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hy ↦ not_lt_of_ge (hy.1.trans hx0) hy.2.1
    have hnull : (expMeasure 1) ((fun e : ℝ ↦ 1 - Real.exp (-e)) ⁻¹' Set.Iic x) = 0 := by
      refine measure_mono_null (fun e he ↦ ?_) (ae_iff.mp (ae_pos_expMeasure 1))
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, not_lt] at he ⊢
      by_contra! hepos; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hepos)]
    rw [hemp, measure_empty, hnull]
  · rcases lt_or_ge x 1 with hx1 | hx1
    · have hinter : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) x := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun ⟨hyx, hy0, _⟩ ↦ ⟨hy0, hyx⟩, fun ⟨hy0, hyx⟩ ↦ ⟨hyx, hy0, hyx.trans_lt hx1⟩⟩
      have h1mx : 0 < 1 - x := sub_pos.mpr hx1
      have hlog : 0 ≤ -Real.log (1 - x) := neg_nonneg.mpr (Real.log_nonpos h1mx.le (by linarith))
      have hpre : (fun e : ℝ ↦ 1 - Real.exp (-e)) ⁻¹' Set.Iic x =
          Set.Iic (-Real.log (1 - x)) := by
        ext e; simp only [Set.mem_preimage, Set.mem_Iic]
        have hle : 1 - x ≤ Real.exp (-e) ↔ Real.log (1 - x) ≤ -e :=
          ⟨fun h ↦ by simpa [Real.log_exp] using Real.log_le_log h1mx h,
           fun h ↦ (Real.exp_log h1mx).symm.trans_le (Real.exp_le_exp.mpr h)⟩
        exact ⟨fun h ↦ by linarith [hle.mp (by linarith)],
          fun h ↦ by linarith [hle.mpr (by linarith)]⟩
      rw [hinter, Real.volume_Ioc, sub_zero, hpre, ← ProbabilityTheory.ofReal_cdf (expMeasure 1),
        cdf_expMeasure_eq one_pos, ite_eq_left_iff.mpr (fun h ↦ (h hlog).elim), one_mul, neg_neg,
        Real.exp_log h1mx, sub_sub_cancel]
    · have hinter : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 :=
        Set.inter_eq_right.mpr fun _ hy ↦ hy.2.le.trans hx1
      have hpre : (fun e : ℝ ↦ 1 - Real.exp (-e)) ⁻¹' Set.Iic x = Set.univ :=
        Set.eq_univ_of_forall fun e ↦ by
          simp only [Set.mem_preimage, Set.mem_Iic]; linarith [Real.exp_pos (-e)]
      rw [hinter, hpre, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, measure_univ]

/-- Inverse transform sampling for the tail quantile function: `rvLaw (tailQuantile μ) = μ`. -/
theorem rvLaw_tailQuantile_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    rvLaw (tailQuantile μ) = μ := by
  have hfn : (fun e : ℝ ↦ tailQuantile μ (Real.exp e)) =
      μ.quantile ∘ (fun e : ℝ ↦ 1 - Real.exp (-e)) := by
    funext e; simp only [Function.comp_apply, tailQuantile_def, Real.exp_neg]
  have h1 : Measurable (fun e : ℝ ↦ 1 - Real.exp (-e)) :=
    measurable_const.sub (Real.measurable_exp.comp measurable_neg)
  rw [rvLaw_def, hfn, ← Measure.map_map (Measure.measurable_quantile μ) h1,
    map_neg_exp_expMeasure, Measure.map_quantile_volume_Ioo]

private lemma measureReal_Ioi_log_expMeasure {t : ℝ} (ht : 1 < t) :
    (expMeasure 1).real (Set.Ioi (Real.log t)) = t⁻¹ := by
  rw [measureReal_Ioi_expMeasure one_pos,
    ite_eq_left_iff.mpr (fun h ↦ (h (Real.log_pos ht).le).elim), one_mul,
    Real.exp_neg, Real.exp_log (zero_lt_one.trans ht)]

private lemma decOrderStatFin_one_le_iff {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℝ) (y : ℝ) :
    decOrderStatFin v 1 ≤ y ↔ ∀ i : Fin n, v i ≤ y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [decOrderStatFin_of_mem v le_rfl hn,
    show (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m from rfl,
    TauCeti.orderStatistic_last, Finset.sup'_le_iff]; simp

private lemma tendsto_mul_tail_rvLaw_of_isTailQuantileClass {U : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hU : IsTailQuantileClass U (1 / α)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (rvLaw U).real (Set.Ioi (U n * x))) atTop
      (𝓝 (x ^ (-α))) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmono := hU.monotoneOn
  have hmeas_tr : Measurable (fun e : ℝ ↦ tailRestrict U (Real.exp e)) :=
    (measurable_tailRestrict hmono).comp Real.measurable_exp
  rw [Metric.tendsto_atTop]; intro ε hε
  have hlim_sub : Tendsto (fun δ : ℝ ↦ x ^ (-α) / (1 - δ)) (𝓝[>] (0 : ℝ)) (𝓝 (x ^ (-α))) := by
    have hc : ContinuousAt (fun δ : ℝ ↦ x ^ (-α) / (1 - δ)) 0 :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    simpa only [sub_zero, div_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_add : Tendsto (fun δ : ℝ ↦ x ^ (-α) / (1 + δ)) (𝓝[>] (0 : ℝ)) (𝓝 (x ^ (-α))) := by
    have hc : ContinuousAt (fun δ : ℝ ↦ x ^ (-α) / (1 + δ)) 0 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
    simpa only [add_zero, div_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hIoo : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨δ, ⟨⟨hδ0, hδ1⟩, hδ_up⟩, hδ_lo⟩ :=
    ((hIoo.and (hlim_sub.eventually (Iio_mem_nhds (by linarith : x ^ (-α) < x ^ (-α) + ε)))).and
      (hlim_add.eventually (Ioi_mem_nhds (by linarith : x ^ (-α) - ε < x ^ (-α))))).exists
  let t₁ : ℝ := (1 - δ) * x ^ α; let t₂ : ℝ := (1 + δ) * x ^ α
  have ht₁_pos : 0 < t₁ := mul_pos (sub_pos.mpr hδ1) (Real.rpow_pos_of_pos hx α)
  have ht₂_pos : 0 < t₂ := mul_pos (by linarith) (Real.rpow_pos_of_pos hx α)
  have hrx : (x ^ α) ^ (1 / α) = x := by
    rw [← Real.rpow_mul hx.le, mul_one_div_cancel hα.ne', Real.rpow_one]
  have hpow₁ : t₁ ^ (1 / α) < x := hrx ▸ Real.rpow_lt_rpow ht₁_pos.le
    (by nlinarith [Real.rpow_pos_of_pos hx α]) (one_div_pos.mpr hα)
  have hpow₂ : x < t₂ ^ (1 / α) := hrx ▸ Real.rpow_lt_rpow (Real.rpow_nonneg hx.le α)
    (by nlinarith [Real.rpow_pos_of_pos hx α]) (one_div_pos.mpr hα)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and
    (((tendsto_natCast_atTop_atTop.atTop_mul_const ht₁_pos).eventually (eventually_gt_atTop 1)).and
    (((tendsto_natCast_atTop_atTop.atTop_mul_const ht₂_pos).eventually (eventually_gt_atTop 1)).and
    ((((hU.isRegularlyVarying.tendsto_div ht₁_pos).comp tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds hpow₁)).and
    (((hU.isRegularlyVarying.tendsto_div ht₂_pos).comp tendsto_natCast_atTop_atTop).eventually
      (Ioi_mem_nhds hpow₂))))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn2, hnt₁', hnt₂', hru, hrl⟩ := hN n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hUn : 0 < U n := hU.pos (by exact_mod_cast (by omega : 1 < n))
  have hU₁ : U (t₁ * n) < U n * x := by linarith [(div_lt_iff₀ hUn).mp hru]
  have hU₂ : U n * x < U (t₂ * n) := by linarith [(lt_div_iff₀ hUn).mp hrl]
  have ht₁n1 : 1 < t₁ * n := by rwa [mul_comm]
  have ht₂n1 : 1 < t₂ * n := by rwa [mul_comm]
  have hp_eq : (rvLaw U).real (Set.Ioi (U n * x)) =
      (expMeasure 1).real {e : ℝ | U n * x < tailRestrict U (Real.exp e)} := by
    rw [rvLaw_congr_tailRestrict, map_measureReal_apply hmeas_tr measurableSet_Ioi]; rfl
  have hsub_up :
      {e : ℝ | U n * x < tailRestrict U (Real.exp e)} ⊆ Set.Ioi (Real.log (t₁ * n)) := by
    intro e he; simp only [Set.mem_ofPred_eq, tailRestrict_def] at he; split_ifs at he with hexp1
    · exact (Real.log_lt_iff_lt_exp (mul_pos ht₁_pos hn0)).mpr
        (by by_contra! hle; linarith [hmono hexp1 ht₁n1 hle])
    · exact absurd he (not_lt_of_ge (mul_pos hUn hx).le)
  have hsub_lo :
      Set.Ioi (Real.log (t₂ * n)) ⊆ {e : ℝ | U n * x < tailRestrict U (Real.exp e)} := by
    intro e he
    have hexp_gt : t₂ * n < Real.exp e := (Real.log_lt_iff_lt_exp (mul_pos ht₂_pos hn0)).mp he
    have hexp1 : 1 < Real.exp e := ht₂n1.trans hexp_gt
    simp only [Set.mem_ofPred_eq, tailRestrict_def, ite_eq_left_iff.mpr (fun h ↦ (h hexp1).elim)]
    exact lt_of_lt_of_le hU₂ (hmono ht₂n1 hexp1 hexp_gt.le)
  have hup_prob : (rvLaw U).real (Set.Ioi (U n * x)) ≤ (t₁ * n)⁻¹ := by
    rw [hp_eq, ← measureReal_Ioi_log_expMeasure ht₁n1]
    exact measureReal_mono hsub_up (measure_ne_top _ _)
  have hlo_prob : (t₂ * n)⁻¹ ≤ (rvLaw U).real (Set.Ioi (U n * x)) := by
    rw [hp_eq, ← measureReal_Ioi_log_expMeasure ht₂n1]
    exact measureReal_mono hsub_lo (measure_ne_top _ _)
  have ht₁_inv : (n : ℝ) * (t₁ * n)⁻¹ = x ^ (-α) / (1 - δ) := by
    rw [Real.rpow_neg hx.le]; dsimp only [t₁]
    field_simp [hn0.ne', (sub_pos.mpr hδ1).ne', (Real.rpow_pos_of_pos hx α).ne']
  have ht₂_inv : (n : ℝ) * (t₂ * n)⁻¹ = x ^ (-α) / (1 + δ) := by
    rw [Real.rpow_neg hx.le]; dsimp only [t₂]
    field_simp [hn0.ne', (by linarith : (0 : ℝ) < 1 + δ).ne', (Real.rpow_pos_of_pos hx α).ne']
  have hmul_up := (mul_le_mul_of_nonneg_left hup_prob hn0.le).trans_eq ht₁_inv
  have hmul_lo := ht₂_inv.symm.trans_le (mul_le_mul_of_nonneg_left hlo_prob hn0.le)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Fréchet Maximum Domain of Attraction**: if `α > 0` and `U ∈ RV'_{1/α}`, then
`P(X_{1,n} / U(n) ≤ x) → exp(-x^{-α})` for every `x > 0`. -/
theorem frechet_mda_of_isTailQuantileClass {U : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hU : IsTailQuantileClass U (1 / α)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦
        (Measure.pi fun _ : Fin n ↦ rvLaw U).real {v | decOrderStatFin v 1 / U n ≤ x})
      atTop (𝓝 (Real.exp (-(x ^ (-α))))) := by
  let _ : IsProbabilityMeasure (rvLaw U) := isProbabilityMeasure_rvLaw_of_monotoneOn hU.monotoneOn
  let p : ℕ → ℝ := fun n ↦ (rvLaw U).real (Set.Ioi (U n * x))
  have hpi_eq : ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin n ↦ rvLaw U).real {v | decOrderStatFin v 1 / U n ≤ x} =
        (1 - p n) ^ n := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hUn : 0 < U n := hU.pos (by exact_mod_cast (by omega : 1 < n))
    have hset : {v : Fin n → ℝ | decOrderStatFin v 1 / U n ≤ x} =
        Set.univ.pi fun _ : Fin n ↦ Set.Iic (U n * x) := by
      ext v; simp only [Set.mem_ofPred_eq, div_le_iff₀ hUn, mul_comm x (U n),
        Set.mem_univ_pi, Set.mem_Iic]
      exact decOrderStatFin_one_le_iff (by omega) v (U n * x)
    rw [hset, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ← measureReal_def, ← compl_Ioi, measureReal_compl measurableSet_Ioi,
      probReal_univ]
  refine Tendsto.congr' (EventuallyEq.symm hpi_eq) ?_
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_exp⟩ := Metric.continuousAt_iff.mp
    ((Real.continuous_exp.comp continuous_neg).continuousAt (x := x ^ (-α))) ε hε
  have hexp_d (s : ℝ) (hs : |s - x ^ (-α)| < δ) :
      |Real.exp (-s) - Real.exp (-(x ^ (-α)))| < ε := by
    simpa only [Function.comp_apply, Real.dist_eq] using
      hδ_exp (by simpa only [Real.dist_eq] using hs)
  have hp_bd : ∀ᶠ n : ℕ in atTop,
      x ^ (-α) - δ / 2 ≤ (n : ℝ) * p n ∧ (n : ℝ) * p n ≤ x ^ (-α) + δ / 2 :=
    ((tendsto_mul_tail_rvLaw_of_isTailQuantileClass hα hU hx).eventually
      (Metric.ball_mem_nhds _ (half_pos hδ))).mono fun n hn ↦ by
        rw [Real.dist_eq, abs_sub_lt_iff] at hn; exact ⟨by linarith, by linarith⟩
  have h_up := (Real.tendsto_one_add_div_pow_exp (-(x ^ (-α) - δ / 2))).eventually (Iio_mem_nhds
    (show Real.exp (-(x ^ (-α) - δ / 2)) < Real.exp (-(x ^ (-α))) + ε by
      have hd := hexp_d (x ^ (-α) - δ / 2) (by
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]; linarith)
      linarith [(abs_lt.mp hd).2]))
  have h_lo := (Real.tendsto_one_add_div_pow_exp (-(x ^ (-α) + δ / 2))).eventually (Ioi_mem_nhds
    (show Real.exp (-(x ^ (-α))) - ε < Real.exp (-(x ^ (-α) + δ / 2)) by
      have hd := hexp_d (x ^ (-α) + δ / 2) (by
        rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)
      linarith [(abs_lt.mp hd).1]))
  have hnn : ∀ᶠ n : ℕ in atTop, 0 ≤ 1 + (-(x ^ (-α) + δ / 2)) / (n : ℝ) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 + (-(x ^ (-α) + δ / 2)) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0; exact (h0.eventually (Ioi_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and (hp_bd.and (h_up.and (h_lo.and hnn))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, ⟨hbd1, hbd2⟩, hup, hlo, hnn'⟩ := hN n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpn : 1 - p n = 1 + (-(n : ℝ) * p n) / (n : ℝ) := by field_simp [hn0.ne']; ring
  have h1 : 1 + (-(x ^ (-α) + δ / 2)) / (n : ℝ) ≤ 1 - p n := by rw [hpn]; gcongr; linarith
  have h2 : 1 - p n ≤ 1 + (-(x ^ (-α) - δ / 2)) / (n : ℝ) := by rw [hpn]; gcongr; linarith
  have hp_lo := pow_le_pow_left₀ hnn' h1 n
  have hp_up := pow_le_pow_left₀ (hnn'.trans h1) h2 n
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-! ### 2. Joint Rényi Exponential Spacings -/

/-- Rényi representation of the `i`-th largest (`1 ≤ i ≤ n`) exponential order statistic:
`E_{i,n} = ∑ j = i..n, Δ_j / j`. -/
def renyiOrderDec (n : ℕ) (δ : Fin n → ℝ) (i : ℕ) : ℝ :=
  ∑ j : Fin n, if i ≤ j.1 + 1 then δ j / ((j.1 : ℝ) + 1) else 0

lemma renyiOrderDec_def (n : ℕ) (δ : Fin n → ℝ) (i : ℕ) : renyiOrderDec n δ i =
    ∑ j : Fin n, if i ≤ j.1 + 1 then δ j / ((j.1 : ℝ) + 1) else 0 := (rfl)

lemma measurable_renyiOrderDec (n i : ℕ) :
    Measurable (fun δ : Fin n → ℝ ↦ renyiOrderDec n δ i) := by
  simp_rw [renyiOrderDec_def]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  by_cases h : i ≤ j.1 + 1
  · simp only [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    exact (measurable_pi_apply j).div_const _
  · simp only [ite_eq_right_iff.mpr (fun hy ↦ (h hy).elim)]; exact measurable_const

lemma measurable_renyiOrderDec_tuple (n : ℕ) :
    Measurable (fun δ : Fin n → ℝ ↦ fun i : Fin n ↦ renyiOrderDec n δ (i.1 + 1)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_renyiOrderDec n (i.1 + 1)

lemma renyiOrderDec_antitone {n i k : ℕ} {δ : Fin n → ℝ} (hδ : ∀ j, 0 ≤ δ j) (hik : i ≤ k) :
    renyiOrderDec n δ k ≤ renyiOrderDec n δ i := by
  rw [renyiOrderDec_def, renyiOrderDec_def]
  exact Finset.sum_le_sum fun j _ ↦ by
    split_ifs with hk hi hi <;> first
      | exact le_rfl | exact absurd (hik.trans hk) hi | exact div_nonneg (hδ j) (by positivity)

lemma renyiOrderDec_sub_eq {n i k : ℕ} (δ : Fin n → ℝ) (hik : i ≤ k) :
    renyiOrderDec n δ i - renyiOrderDec n δ k =
      ∑ j : Fin n, if i ≤ j.1 + 1 ∧ j.1 + 1 < k then δ j / ((j.1 : ℝ) + 1) else 0 := by
  rw [renyiOrderDec_def, renyiOrderDec_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp_all <;> omega

lemma sum_renyiOrderDec_sub_eq (n k : ℕ) (δ : Fin n → ℝ) :
    ∑ i ∈ Finset.Icc 1 (k - 1), (renyiOrderDec n δ i - renyiOrderDec n δ k) =
      ∑ j ∈ Finset.filter (fun j : Fin n ↦ j.1 < k - 1) Finset.univ, δ j := by
  rw [Finset.sum_congr rfl
      (fun i hi ↦ renyiOrderDec_sub_eq δ ((Finset.mem_Icc.mp hi).2.trans (Nat.sub_le k 1))),
    Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.1 < k - 1
  · have hjk : j.1 + 1 < k := by omega
    have heq : ∀ i ∈ Finset.Icc 1 (k - 1),
        (if i ≤ j.1 + 1 ∧ j.1 + 1 < k then δ j / ((j.1 : ℝ) + 1) else 0) =
          if i ∈ Finset.Icc 1 (j.1 + 1) then δ j / ((j.1 : ℝ) + 1) else 0 := fun i hi ↦ by
      simp only [Finset.mem_Icc] at hi; by_cases h : i ≤ j.1 + 1 <;> simp [h, hjk, hi.1]
    rw [Finset.sum_congr rfl heq, Finset.sum_ite_mem,
      show Finset.Icc 1 (k - 1) ∩ Finset.Icc 1 (j.1 + 1) = Finset.Icc 1 (j.1 + 1) from by
        ext i; simp only [Finset.mem_inter, Finset.mem_Icc]; omega,
      Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show j.1 + 1 + 1 - 1 = j.1 + 1 by omega,
      Nat.cast_add, Nat.cast_one, ite_eq_left_iff.mpr (fun h ↦ (h hj).elim)]
    have hne : (j.1 : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr (fun h ↦ (hj (by omega)).elim)

/-- Linear Rényi transform sending `u : Fin n → ℝ` to `r ↦ ∑ j ≤ r, u j / (n - j)`. -/
def renyiIncLin (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun u r := ∑ j : Fin n, if j ≤ r then u j / ((n : ℝ) - (j.1 : ℝ)) else 0
  map_add' u v := by
    ext r; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> [ring; simp]
  map_smul' c u := by
    ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> [ring; simp]

lemma renyiIncLin_def (n : ℕ) : (renyiIncLin n : (Fin n → ℝ) → (Fin n → ℝ)) =
    fun u r ↦ ∑ j : Fin n, if j ≤ r then u j / ((n : ℝ) - (j.1 : ℝ)) else 0 := (rfl)

@[simp] lemma renyiIncLin_apply (n : ℕ) (u : Fin n → ℝ) (r : Fin n) :
    renyiIncLin n u r = ∑ j : Fin n, if j ≤ r then u j / ((n : ℝ) - (j.1 : ℝ)) else 0 := (rfl)

/-- Inverse linear Rényi transform sending `y` to `j ↦ (n - j) * (y j - y_{j-1})`. -/
def renyiIncInv (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun y j :=
    ((n : ℝ) - (j.1 : ℝ)) * (y j - if h : j.1 = 0 then 0 else y ⟨j.1 - 1, by omega⟩)
  map_add' x y := by ext j; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c y := by
    ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

lemma renyiIncInv_def (n : ℕ) : (renyiIncInv n : (Fin n → ℝ) → (Fin n → ℝ)) = fun y j ↦
    ((n : ℝ) - (j.1 : ℝ)) * (y j - if h : j.1 = 0 then 0 else y ⟨j.1 - 1, by omega⟩) := (rfl)

@[simp] lemma renyiIncInv_apply (n : ℕ) (y : Fin n → ℝ) (j : Fin n) : renyiIncInv n y j =
    ((n : ℝ) - (j.1 : ℝ)) * (y j - if h : j.1 = 0 then 0 else y ⟨j.1 - 1, by omega⟩) := (rfl)

private lemma renyiIncInv_comp_lin (n : ℕ) (u : Fin n → ℝ) :
    renyiIncInv n (renyiIncLin n u) = u := by
  ext j; simp only [renyiIncInv_apply, renyiIncLin_apply]
  have hnj : (n : ℝ) - (j.1 : ℝ) ≠ 0 := by have : (j.1 : ℝ) < n := Nat.cast_lt.mpr j.2; linarith
  by_cases hj0 : j.1 = 0
  · rw [dite_eq_left_iff.mpr (fun h ↦ (h hj0).elim), sub_zero,
      Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ hkj ↦
        ite_eq_right_iff.mpr fun hle ↦ (hkj (Fin.ext (by have : k.1 ≤ j.1 := hle; omega))).elim,
      ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim), mul_div_cancel₀ _ hnj]
  · rw [dite_eq_right_iff.mpr (fun h ↦ (hj0 h).elim), ← Finset.sum_sub_distrib]
    let j' : Fin n := ⟨j.1 - 1, by omega⟩
    have hsum := Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
      (f := fun k : Fin n ↦ (if k ≤ j then u k / ((n : ℝ) - (k.1 : ℝ)) else 0) -
        if k ≤ j' then u k / ((n : ℝ) - (k.1 : ℝ)) else 0)
      fun k _ hkj ↦ by
        have hkj' : k.1 ≠ j.1 := fun heq ↦ hkj (Fin.ext heq)
        have hiff : k ≤ j ↔ k ≤ j' := by change k.1 ≤ j.1 ↔ k.1 ≤ j.1 - 1; omega
        by_cases h1 : k ≤ j
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h (hiff.mp h1)).elim), sub_self]
        · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (h1 (hiff.mpr h)).elim), sub_self]
    have hjj' : ¬ j ≤ j' := by change ¬ j.1 ≤ j.1 - 1; omega
    rw [hsum, ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hjj' h).elim), sub_zero, mul_div_cancel₀ _ hnj]

private lemma renyiIncLin_comp_inv (n : ℕ) (y : Fin n → ℝ) :
    renyiIncLin n (renyiIncInv n y) = y := by
  ext r; simp only [renyiIncLin_apply, renyiIncInv_apply]
  let d : Fin n → ℝ := fun j ↦ y j - if h : j.1 = 0 then 0 else y ⟨j.1 - 1, by omega⟩
  have hcancel : ∀ j : Fin n,
      (if j ≤ r then ((n : ℝ) - (j.1 : ℝ)) * d j / ((n : ℝ) - (j.1 : ℝ)) else 0) =
        if j.1 ≤ r.1 then d j else 0 := fun j ↦ by
    have hnj : (n : ℝ) - (j.1 : ℝ) ≠ 0 := by have : (j.1 : ℝ) < n := Nat.cast_lt.mpr j.2; linarith
    by_cases hjr : j ≤ r
    · have hjr' : j.1 ≤ r.1 := hjr
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hjr).elim), ite_eq_left_iff.mpr (fun h ↦ (h hjr').elim),
        mul_div_cancel_left₀ _ hnj]
    · have hjr' : ¬ j.1 ≤ r.1 := hjr
      rw [ite_eq_right_iff.mpr (fun h ↦ (hjr h).elim), ite_eq_right_iff.mpr (fun h ↦ (hjr' h).elim)]
  rw [Finset.sum_congr rfl fun j _ ↦ hcancel j]
  have hind : ∀ m : ℕ, ∀ hm : m < n, (∑ j : Fin n, if j.1 ≤ m then d j else 0) = y ⟨m, hm⟩ := by
    intro m; induction m with
    | zero =>
      intro hm
      refine (Finset.sum_eq_single_of_mem ⟨0, hm⟩ (Finset.mem_univ _) fun j _ hj ↦
        ite_eq_right_iff.mpr fun hle ↦ (hj (Fin.ext (Nat.le_zero.mp hle))).elim).trans ?_
      simp [d]
    | succ m ih =>
      intro hm
      have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ m + 1) =
          insert ⟨m + 1, hm⟩ (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ m) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [← Finset.sum_filter, hfilt, Finset.sum_insert (by simp), Finset.sum_filter, ih (by omega)]
      have hne0 : (⟨m + 1, hm⟩ : Fin n).1 ≠ 0 := by simp
      dsimp only [d]; rw [dite_eq_right_iff.mpr (fun h ↦ (hne0 h).elim)]
      have heq : (⟨(⟨m + 1, hm⟩ : Fin n).1 - 1, by omega⟩ : Fin n) = ⟨m, by omega⟩ := by ext; simp
      rw [heq]; ring
  exact hind r.1 r.2

/-- The Rényi linear equivalence on `Fin n → ℝ`. -/
def renyiIncEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toLinearMap := renyiIncLin n
  invFun := renyiIncInv n
  left_inv := renyiIncInv_comp_lin n
  right_inv := renyiIncLin_comp_inv n

lemma det_renyiIncLin (n : ℕ) : LinearMap.det (renyiIncLin n) = (n.factorial : ℝ)⁻¹ := by
  rw [← LinearMap.det_toMatrix']
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' (renyiIncLin n)
  have hM : ∀ r j : Fin n, M r j = if j ≤ r then ((n : ℝ) - (j.1 : ℝ))⁻¹ else 0 := fun r j ↦ by
    dsimp only [M]; rw [LinearMap.toMatrix'_apply, renyiIncLin_apply]
    refine (Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ hkj ↦ ?_).trans
      (by simp [Pi.single_eq_same])
    rw [Pi.single_eq_of_ne hkj, zero_div]; split_ifs <;> rfl
  have htri : M.IsLowerTriangular := fun r j hrj ↦ by
    have hrj' : r < j := hrj; rw [hM r j, ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hrj' h).elim)]
  rw [Matrix.det_of_isLowerTriangular M htri,
    show (∏ i : Fin n, M i i) = (∏ i : Fin n, ((n : ℝ) - (i.1 : ℝ)))⁻¹ from by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [hM i i, ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim)]]
  congr 1
  have hrev : (∏ i : Fin n, ((n : ℝ) - (i.1 : ℝ))) = ∏ i : Fin n, ((i.1 : ℝ) + 1) := by
    have h1 : ∀ i : Fin n, (n : ℝ) - (i.1 : ℝ) = ((i.rev.1 : ℝ) + 1) := fun i ↦ by
      rw [Fin.val_rev, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
    simp_rw [h1]; exact Equiv.prod_comp Fin.revPerm (fun i : Fin n ↦ (i.1 : ℝ) + 1)
  rw [hrev]; clear hM htri hrev M
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]; congr 1; simp [Nat.cast_add, Nat.cast_one]

private lemma sum_renyiIncLin (n : ℕ) (u : Fin n → ℝ) :
    ∑ r : Fin n, renyiIncLin n u r = ∑ j : Fin n, u j := by
  simp_rw [renyiIncLin_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcard : (Finset.univ.filter fun r : Fin n ↦ j ≤ r).card = n - j.1 :=
    (Finset.card_bij (fun r _ ↦ (⟨r.1 - j.1, by omega⟩ : Fin (n - j.1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hr₁ hr₂
        exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      (fun m _ ↦ ⟨⟨j.1 + m.1, by omega⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega,
        by ext; dsimp only; omega⟩)).trans (by simp)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_sub j.2.le]
  have hnj : (n : ℝ) - (j.1 : ℝ) ≠ 0 := by have : (j.1 : ℝ) < n := Nat.cast_lt.mpr j.2; linarith
  field_simp [hnj]

private lemma pi_expMeasure_eq_withDensity (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun u ↦ ∏ j : Fin n, exponentialPDF 1 (u j)) := by
  have hf : Measurable (exponentialPDF 1) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)
  have _ : ∀ _ : Fin n, IsProbabilityMeasure (volume.withDensity (exponentialPDF 1)) := fun _ ↦ by
    rw [← expMeasure_eq_withDensity 1]; exact isProbabilityMeasure_expMeasure one_pos
  simp_rw [expMeasure_eq_withDensity 1]
  rw [TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ)) (fun _ ↦ hf), volume_pi]

private lemma prod_exponentialPDF_eq_indicator {n : ℕ} (u : Fin n → ℝ) :
    (∏ j : Fin n, exponentialPDF 1 (u j)) =
      {x : Fin n → ℝ | ∀ j, 0 ≤ x j}.indicator
        (fun x ↦ ENNReal.ofReal (Real.exp (-∑ j, x j))) u := by
  by_cases hu : ∀ j : Fin n, 0 ≤ u j
  · rw [Set.indicator_of_mem hu]
    have hfac : ∀ j : Fin n, exponentialPDF 1 (u j) = ENNReal.ofReal (Real.exp (-u j)) := fun j ↦ by
      rw [exponentialPDF_of_nonneg (hu j), one_mul, one_mul]
    simp_rw [hfac, ← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ Real.exp_nonneg _),
      ← Real.exp_sum, Finset.sum_neg_distrib]
  · rw [Set.indicator_of_notMem hu]; push Not at hu; obtain ⟨j₀, hj₀⟩ := hu
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (exponentialPDF_of_neg hj₀)

private lemma prod_exponentialPDF_renyiIncInv {n : ℕ} (y : Fin n → ℝ) :
    (∏ j : Fin n, exponentialPDF 1 (renyiIncInv n y j)) =
      if Monotone y then ∏ r : Fin n, exponentialPDF 1 (y r) else 0 := by
  have hinv_iff : (∀ j : Fin n, 0 ≤ renyiIncInv n y j) ↔ Monotone y ∧ ∀ r : Fin n, 0 ≤ y r := by
    refine ⟨fun h ↦ ?_, fun ⟨hm, h0⟩ j ↦ ?_⟩
    · have hy : y = renyiIncLin n (renyiIncInv n y) := (renyiIncLin_comp_inv n y).symm
      have hterm : ∀ j : Fin n, 0 ≤ renyiIncInv n y j / ((n : ℝ) - (j.1 : ℝ)) := fun j ↦
        div_nonneg (h j) (by have : (j.1 : ℝ) < n := Nat.cast_lt.mpr j.2; linarith)
      refine ⟨fun a b hab ↦ ?_, fun r ↦ ?_⟩
      · rw [hy]; simp only [renyiIncLin_apply]
        exact Finset.sum_le_sum fun j _ ↦ by
          split_ifs with h1 h2 h2 <;> [exact le_rfl; exact absurd (h1.trans hab) h2; exact hterm j;
            exact le_rfl]
      · rw [hy]; simp only [renyiIncLin_apply]
        exact Finset.sum_nonneg fun j _ ↦ by split_ifs; exacts [hterm j, le_rfl]
    · rw [renyiIncInv_apply]
      have hnj : 0 < (n : ℝ) - (j.1 : ℝ) := by have : (j.1 : ℝ) < n := Nat.cast_lt.mpr j.2; linarith
      refine mul_nonneg hnj.le ?_; split_ifs with hj0
      · rw [sub_zero]; exact h0 j
      · exact sub_nonneg.mpr (hm (by simp only [Fin.le_def]; omega))
  rw [prod_exponentialPDF_eq_indicator, prod_exponentialPDF_eq_indicator]
  by_cases hm : Monotone y
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hm).elim)]
    by_cases h0 : ∀ r : Fin n, 0 ≤ y r
    · have hsum : ∑ j : Fin n, renyiIncInv n y j = ∑ r : Fin n, y r := by
        have h := (sum_renyiIncLin n (renyiIncInv n y)).symm; rwa [renyiIncLin_comp_inv] at h
      rw [Set.indicator_of_mem (hinv_iff.mpr ⟨hm, h0⟩), Set.indicator_of_mem h0, hsum]
    · rw [Set.indicator_of_notMem (fun h ↦ h0 (hinv_iff.mp h).2), Set.indicator_of_notMem h0]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hm h).elim),
      Set.indicator_of_notMem (fun h ↦ hm (hinv_iff.mp h).1)]

/-- **Joint Rényi theorem**: under i.i.d. standard exponential draws, the Rényi sums
`i ↦ ∑_{j=i+1}^n Δ_j / j` have the exact joint law of the decreasing order statistics
`i ↦ E_{i+1, n}`. -/
theorem map_renyiOrderDec_expMeasure_eq_map_decOrderStat (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).map
        (fun δ (i : Fin n) ↦ renyiOrderDec n δ (i.1 + 1)) =
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).map
        (fun e (i : Fin n) ↦ decOrderStatFin e (i.1 + 1)) := by
  classical
  let μE : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : NullSingletonClass (expMeasure 1) := TauCeti.Probability.nullSingletonClass_expMeasure 1
  let eInc : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    { toEquiv := (renyiIncEquiv n).toEquiv
      measurable_toFun := (renyiIncLin n).continuous_of_finiteDimensional.measurable
      measurable_invFun := (renyiIncInv n).continuous_of_finiteDimensional.measurable }
  have hdet_ne : LinearMap.det (renyiIncLin n) ≠ 0 := by
    rw [det_renyiIncLin]; exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hvol_map : (volume : Measure (Fin n → ℝ)).map eInc = (n.factorial : ℝ≥0∞) • volume := by
    change (volume : Measure (Fin n → ℝ)).map (renyiIncLin n) = _
    rw [Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdet_ne, det_renyiIncLin, inv_inv,
      abs_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hmono_meas : MeasurableSet {y : Fin n → ℝ | Monotone y} := by
    rw [show {y : Fin n → ℝ | Monotone y} =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {y | y i ≤ y j} from by ext y; simp [Monotone]]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  have hmap_inc : (Measure.pi fun _ : Fin n ↦ expMeasure 1).map (renyiIncLin n) =
      n.factorial • (Measure.pi fun _ : Fin n ↦ expMeasure 1).restrict {y | StrictMono y} := by
    change (Measure.pi fun _ : Fin n ↦ expMeasure 1).map eInc = _
    rw [pi_expMeasure_eq_withDensity, MeasurableEquiv.map_withDensity, hvol_map,
      withDensity_smul_measure]
    have heq_fn : (fun y : Fin n → ℝ ↦ ∏ j : Fin n, exponentialPDF 1 (eInc.symm y j)) =
        {y : Fin n → ℝ | Monotone y}.indicator (fun y ↦ ∏ r : Fin n, exponentialPDF 1 (y r)) := by
      ext y; change (∏ j : Fin n, exponentialPDF 1 (renyiIncInv n y j)) = _
      rw [prod_exponentialPDF_renyiIncInv]
      by_cases hy : Monotone y
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hy).elim), Set.indicator_of_mem hy]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hy h).elim), Set.indicator_of_notMem hy]
    rw [heq_fn, withDensity_indicator hmono_meas, ← restrict_withDensity hmono_meas,
      ← pi_expMeasure_eq_withDensity, Nat.cast_smul_eq_nsmul]
    have hae_tie : ∀ᵐ y ∂μE, ∀ i j : Fin n, i ≠ j → y i ≠ y j := by
      refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
      · simpa only [μE, Measure.infinitePi_eq_pi] using
          (TauCeti.Probability.ae_eval_ne_eval_infinitePi (fun _ : Fin n ↦ expMeasure 1) hij).mono
            fun _ hy _ ↦ hy
    have hae_set : ({y : Fin n → ℝ | Monotone y} : Set (Fin n → ℝ)) =ᵐ[μE]
        {y : Fin n → ℝ | StrictMono y} := by
      filter_upwards [hae_tie] with y hy
      exact ⟨fun hm _ _ hab ↦ lt_of_le_of_ne (hm hab.le) (hy _ _ hab.ne),
        fun hs ↦ hs.monotone⟩
    exact congrArg (n.factorial • ·) (Measure.restrict_congr_set hae_set)
  let revMap : (Fin n → ℝ) → (Fin n → ℝ) := fun y i ↦ y i.rev
  have hrev_meas : Measurable revMap := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.rev
  have hrev_map : μE.map revMap = μE := by
    simpa only [μE, Measure.infinitePi_eq_pi] using
      Measure.map_infinitePi_infinitePi_of_inj
        (P := fun _ : Fin n ↦ expMeasure 1) Fin.rev_injective
  have hlhs : (fun δ (i : Fin n) ↦ renyiOrderDec n δ (i.1 + 1)) =
      revMap ∘ (renyiIncLin n) ∘ revMap := by
    funext δ i; simp only [Function.comp_apply, revMap, renyiIncLin_apply, renyiOrderDec_def]
    refine Eq.trans ?_ (Equiv.sum_comp Fin.revPerm
      (fun j : Fin n ↦ if j ≤ i.rev then δ j.rev / ((n : ℝ) - (j.1 : ℝ)) else 0))
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    have h1 : i.1 + 1 ≤ j.1 + 1 ↔ j.rev ≤ i.rev := by
      rw [Fin.rev_le_rev]; exact Nat.add_le_add_iff_right
    have h2 : (n : ℝ) - (j.rev.1 : ℝ) = (j.1 : ℝ) + 1 := by
      rw [Fin.val_rev, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
    simp only [h1, h2]
  have hrhs : (fun e (i : Fin n) ↦ decOrderStatFin e (i.1 + 1)) =
      revMap ∘ (fun e (r : Fin n) ↦ TauCeti.orderStatistic r e) := by
    funext e i; simp only [Function.comp_apply, revMap]
    rw [decOrderStatFin_of_mem e (by omega) i.2]; rfl
  rw [hlhs, hrhs, ← Measure.map_map hrev_meas
      ((renyiIncLin n).continuous_of_finiteDimensional.measurable.comp hrev_meas),
    ← Measure.map_map (renyiIncLin n).continuous_of_finiteDimensional.measurable hrev_meas,
    hrev_map, hmap_inc, ← TauCeti.Probability.map_orderStatistics_pi,
    Measure.map_map hrev_meas (Measurable.of_eval fun r ↦ TauCeti.measurable_orderStatistic r)]

private lemma ae_pos_renyiOrderDec (n : ℕ) : ∀ᵐ δ ∂(Measure.pi fun _ : Fin n ↦ expMeasure 1),
    ∀ i : Fin n, 0 < renyiOrderDec n δ (i.1 + 1) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hae_pos : ∀ᵐ δ ∂(Measure.pi fun _ : Fin n ↦ expMeasure 1), ∀ j : Fin n, 0 < δ j :=
    ae_all_iff.mpr fun j ↦ (Measure.tendsto_eval_ae_ae (i := j)).eventually (ae_pos_expMeasure 1)
  filter_upwards [hae_pos] with δ hδ i; rw [renyiOrderDec_def]
  have hsingle := Finset.single_le_sum
    (f := fun j : Fin n ↦ if i.1 + 1 ≤ j.1 + 1 then δ j / ((j.1 : ℝ) + 1) else 0)
    (fun j _ ↦ by split_ifs <;> [exact div_nonneg (hδ j).le (by positivity); exact le_rfl])
    (Finset.mem_univ i)
  rw [ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim)] at hsingle
  exact (div_pos (hδ i) (by positivity)).trans_le hsingle

private lemma measurable_tailRestrict_renyiOrderDec {U : ℝ → ℝ}
    (hmono : MonotoneOn U (Set.Ioi 1)) (n : ℕ) :
    Measurable (fun (δ : Fin n → ℝ) (i : Fin n) ↦
      tailRestrict U (Real.exp (renyiOrderDec n δ (i.1 + 1)))) :=
  measurable_pi_iff.mpr fun _ ↦
    ((measurable_tailRestrict hmono).comp Real.measurable_exp).comp (measurable_renyiOrderDec n _)

private lemma map_tailRestrict_renyiOrderDec_eq {U : ℝ → ℝ}
    (hmono : MonotoneOn U (Set.Ioi 1)) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ rvLaw U).map (fun x (i : Fin n) ↦ decOrderStatFin x (i.1 + 1)) =
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).map
        (fun δ (i : Fin n) ↦ tailRestrict U (Real.exp (renyiOrderDec n δ (i.1 + 1)))) := by
  let μE : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have htr_meas : Measurable (fun e : ℝ ↦ tailRestrict U (Real.exp e)) :=
    (measurable_tailRestrict hmono).comp Real.measurable_exp
  have hpi_rv : (Measure.pi fun _ : Fin n ↦ rvLaw U) =
      μE.map (fun e (j : Fin n) ↦ tailRestrict U (Real.exp (e j))) := by
    rw [show (fun _ : Fin n ↦ rvLaw U) =
        fun _ : Fin n ↦ (expMeasure 1).map (fun e ↦ tailRestrict U (Real.exp e))
      from funext fun _ ↦ rvLaw_congr_tailRestrict U,
      ← Measure.pi_map_pi fun _ ↦ htr_meas.aemeasurable]
  have hdec_meas : Measurable (fun x : Fin n → ℝ ↦ fun i : Fin n ↦ decOrderStatFin x (i.1 + 1)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_decOrderStatFin n (i.1 + 1)
  have hpi_tr_meas :
      Measurable (fun e : Fin n → ℝ ↦ fun j : Fin n ↦ tailRestrict U (Real.exp (e j))) :=
    measurable_pi_iff.mpr fun j ↦ htr_meas.comp (measurable_pi_apply j)
  have hae_pos : ∀ᵐ e ∂μE, ∀ j : Fin n, 0 < e j :=
    ae_all_iff.mpr fun j ↦ (Measure.tendsto_eval_ae_ae (i := j)).eventually (ae_pos_expMeasure 1)
  have hae_comm : ((fun x (i : Fin n) ↦ decOrderStatFin x (i.1 + 1)) ∘
        fun e (j : Fin n) ↦ tailRestrict U (Real.exp (e j))) =ᵐ[μE]
      (fun e : Fin n → ℝ ↦ fun i : Fin n ↦ tailRestrict U (Real.exp (e i))) ∘
        fun e (i : Fin n) ↦ decOrderStatFin e (i.1 + 1) := by
    filter_upwards [hae_pos] with e he; funext i; simp only [Function.comp_apply]
    have htr_eq : (fun j : Fin n ↦ tailRestrict U (Real.exp (e j))) =
        fun j : Fin n ↦ U (Real.exp (e j)) := funext fun j ↦ by
      rw [tailRestrict_def, ite_eq_left_iff.mpr (fun h ↦ (h (Real.one_lt_exp_iff.mpr (he j))).elim)]
    have hdec_pos : 0 < decOrderStatFin e (i.1 + 1) := by
      rw [decOrderStatFin_of_mem e (by omega) i.2, TauCeti.orderStatistic_def]; exact he _
    rw [htr_eq, tailRestrict_def,
      ite_eq_left_iff.mpr (fun h ↦ (h (Real.one_lt_exp_iff.mpr hdec_pos)).elim),
      decOrderStatFin_comp_of_monotoneOn U hmono (fun j ↦ Real.one_lt_exp_iff.mpr (he j))
        (by omega) i.2,
      decOrderStatFin_comp_of_monotoneOn Real.exp (Real.exp_monotone.monotoneOn _)
        (fun _ ↦ Set.mem_univ _) (by omega) i.2]
  rw [hpi_rv, Measure.map_map hdec_meas hpi_tr_meas, Measure.map_congr hae_comm,
    ← Measure.map_map hpi_tr_meas hdec_meas, ← map_renyiOrderDec_expMeasure_eq_map_decOrderStat,
    Measure.map_map hpi_tr_meas (measurable_renyiOrderDec_tuple n)]; rfl

/-- **Exponential-spacing coupling (`eq:exp-spacing-coupling`)**: for monotone `U` on `(1, ∞)`,
the decreasing order statistics of an i.i.d. `rvLaw U` sample have the same joint law as
`i ↦ U (exp (E_{i+1, n}))` under i.i.d. standard exponential spacings. -/
theorem map_decOrderStat_rvLaw_eq_map_renyiOrderDec {U : ℝ → ℝ}
    (hmono : MonotoneOn U (Set.Ioi 1)) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ rvLaw U).map (fun x (i : Fin n) ↦ decOrderStatFin x (i.1 + 1)) =
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).map
        (fun δ (i : Fin n) ↦ U (Real.exp (renyiOrderDec n δ (i.1 + 1)))) := by
  rw [map_tailRestrict_renyiOrderDec_eq hmono n]; refine Measure.map_congr ?_
  filter_upwards [ae_pos_renyiOrderDec n] with δ hδ; funext i
  rw [tailRestrict_def, ite_eq_left_iff.mpr (fun h ↦ (h (Real.one_lt_exp_iff.mpr (hδ i))).elim)]

/-- Top-`k` (`k ≤ n`) order-statistic specialization of the Rényi coupling. -/
theorem map_topOrderStats_rvLaw_eq_map_renyiOrderDec {U : ℝ → ℝ}
    (hmono : MonotoneOn U (Set.Ioi 1)) {n k : ℕ} (hkn : k ≤ n) :
    (Measure.pi fun _ : Fin n ↦ rvLaw U).map (topOrderStats k) =
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).map
        (fun δ (i : Fin k) ↦ U (Real.exp (renyiOrderDec n δ (i.1 + 1)))) := by
  let proj : (Fin n → ℝ) → (Fin k → ℝ) := fun y i ↦ y ⟨i.1, lt_of_lt_of_le i.2 hkn⟩
  have hproj_meas : Measurable proj :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1, lt_of_lt_of_le i.2 hkn⟩ : Fin n)
  have hdec_meas : Measurable (fun x : Fin n → ℝ ↦ fun i : Fin n ↦ decOrderStatFin x (i.1 + 1)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_decOrderStatFin n (i.1 + 1)
  have hlhs : topOrderStats (n := n) k = proj ∘ (fun x (i : Fin n) ↦ decOrderStatFin x (i.1 + 1)) :=
    funext fun x ↦ by simp only [Function.comp_apply, topOrderStats_def, proj]
  rw [hlhs, ← Measure.map_map hproj_meas hdec_meas, map_tailRestrict_renyiOrderDec_eq hmono n,
    Measure.map_map hproj_meas (measurable_tailRestrict_renyiOrderDec hmono n)]
  refine Measure.map_congr ?_
  filter_upwards [ae_pos_renyiOrderDec n] with δ hδ; funext i
  simp only [Function.comp_apply, proj, tailRestrict_def]
  exact ite_eq_left_iff.mpr
    (fun h ↦ (h (Real.one_lt_exp_iff.mpr (hδ ⟨i.1, lt_of_lt_of_le i.2 hkn⟩))).elim)

/-- Exact Rényi representation of the Hill statistic `hillStatFin k` under i.i.d. `rvLaw U`
draws (`1 ≤ k ≤ n`). -/
theorem map_hillStatFin_rvLaw_eq_map_renyi {U : ℝ → ℝ}
    (hmono : MonotoneOn U (Set.Ioi 1)) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Measure.pi fun _ : Fin n ↦ rvLaw U).map (hillStatFin k) =
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).map
        (fun δ ↦ (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k,
          Real.log (U (Real.exp (renyiOrderDec n δ i)) / U (Real.exp (renyiOrderDec n δ k)))) := by
  let hillOfDec : (Fin n → ℝ) → ℝ := fun y ↦ (k : ℝ)⁻¹ * ∑ i : Finset.Icc 1 k,
    Real.log (y ⟨i.1 - 1, by have := Finset.mem_Icc.mp i.2; omega⟩ / y ⟨k - 1, by omega⟩)
  have hhill_meas : Measurable hillOfDec := measurable_const.mul
    (Finset.measurable_sum Finset.univ fun i _ ↦
      Real.measurable_log.comp ((measurable_pi_apply _).div (measurable_pi_apply _)))
  have hdec_meas : Measurable (fun x : Fin n → ℝ ↦ fun i : Fin n ↦ decOrderStatFin x (i.1 + 1)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_decOrderStatFin n (i.1 + 1)
  have hlhs : hillStatFin (n := n) k =
      hillOfDec ∘ (fun x (i : Fin n) ↦ decOrderStatFin x (i.1 + 1)) := by
    funext x; simp only [Function.comp_apply, hillStatFin_def, hillOfDec]; congr 1
    refine Finset.sum_bij (fun i hi ↦ (⟨i, hi⟩ : Finset.Icc 1 k)) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun j _ ↦ ⟨j.1, j.2, rfl⟩) fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi; rw [Nat.sub_add_cancel hi'.1, Nat.sub_add_cancel hk]
  rw [hlhs, ← Measure.map_map hhill_meas hdec_meas, map_tailRestrict_renyiOrderDec_eq hmono n,
    Measure.map_map hhill_meas (measurable_tailRestrict_renyiOrderDec hmono n)]
  refine Measure.map_congr ?_
  filter_upwards [ae_pos_renyiOrderDec n] with δ hδ
  simp only [Function.comp_apply, hillOfDec]; congr 1
  refine Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ i.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩) fun i _ ↦ ?_
  have hi' := Finset.mem_Icc.mp i.2
  have htr : ∀ {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n),
      tailRestrict U (Real.exp (renyiOrderDec n δ ((⟨m - 1, by omega⟩ : Fin n).1 + 1))) =
        U (Real.exp (renyiOrderDec n δ m)) := fun {m} hm1 hmn ↦ by
    have hp : 0 < renyiOrderDec n δ ((⟨m - 1, by omega⟩ : Fin n).1 + 1) := hδ ⟨m - 1, by omega⟩
    rw [tailRestrict_def, ite_eq_left_iff.mpr (fun h ↦ (h (Real.one_lt_exp_iff.mpr hp)).elim),
      Nat.sub_add_cancel hm1]
  rw [htr hi'.1 (hi'.2.trans hkn), htr hk hkn]

/-- Disjoint coordinate blocks of i.i.d. standard exponentials are independent. -/
theorem indepFun_finset_pi_expMeasure (n : ℕ) {S T : Finset (Fin n)} (hST : Disjoint S T) :
    IndepFun (fun δ : Fin n → ℝ ↦ fun j : S ↦ δ j.1)
      (fun δ : Fin n → ℝ ↦ fun j : T ↦ δ j.1) (Measure.pi fun _ : Fin n ↦ expMeasure 1) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact (iIndepFun_pi (X := fun _ : Fin n ↦ (id : ℝ → ℝ)) fun _ ↦
    aemeasurable_id).indepFun_finset S T hST fun j ↦ measurable_pi_apply j

/-- The prefix `(Δ₁, …, Δ_{k-1})` is independent of `E_{k,n} = ∑_{j=k}^n Δ_j / j`. -/
theorem indepFun_renyiPrefix_renyiOrderDec (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    IndepFun (fun δ : Fin n → ℝ ↦ fun j : Fin (k - 1) ↦ δ ⟨j.1, by omega⟩)
      (fun δ : Fin n → ℝ ↦ renyiOrderDec n δ k)
      (Measure.pi fun _ : Fin n ↦ expMeasure 1) := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < k - 1
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ k - 1 ≤ j.1
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun j hjS hjT ↦ by
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hjS hjT; omega
  let φ : (S → ℝ) → (Fin (k - 1) → ℝ) := fun f j ↦
    f ⟨⟨j.1, by omega⟩, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
  let ψ : (T → ℝ) → ℝ := fun g ↦ ∑ j : T, g j / ((j.1.1 : ℝ) + 1)
  have hφ : Measurable φ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
  have hψ : Measurable ψ :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).div_const _
  have hcomp2 : (fun δ : Fin n → ℝ ↦ renyiOrderDec n δ k) = ψ ∘ fun δ (j : T) ↦ δ j.1 := by
    funext δ; simp only [Function.comp_apply, ψ, renyiOrderDec_def]
    rw [Finset.sum_coe_sort T (fun j : Fin n ↦ δ j / ((j.1 : ℝ) + 1)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : k ≤ j.1 + 1
    · have h1 : k - 1 ≤ j.1 := by omega
      simp [h, h1]
    · have h1 : ¬ k - 1 ≤ j.1 := by omega
      simp [h, h1]
  rw [show (fun δ : Fin n → ℝ ↦ fun j : Fin (k - 1) ↦ δ ⟨j.1, by omega⟩) =
      φ ∘ fun δ (j : S) ↦ δ j.1 from rfl, hcomp2]
  exact (indepFun_finset_pi_expMeasure n hST).comp hφ hψ

private lemma measurable_prefix (n m : ℕ) (hmn : m ≤ n) :
    Measurable (fun δ : Fin n → ℝ ↦ fun j : Fin m ↦ δ ⟨j.1, by omega⟩) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (⟨j.1, by omega⟩ : Fin n)

private lemma map_prefix_pi_expMeasure (n m : ℕ) (hmn : m ≤ n) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).map
        (fun δ : Fin n → ℝ ↦ fun j : Fin m ↦ δ ⟨j.1, by omega⟩) =
      Measure.pi fun _ : Fin m ↦ expMeasure 1 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hf : Function.Injective (fun j : Fin m ↦ (⟨j.1, by omega⟩ : Fin n)) := fun _ _ h ↦
    Fin.ext (congrArg (Fin.val (n := n)) h)
  simpa only [Measure.infinitePi_eq_pi] using
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Fin n ↦ expMeasure 1) hf

private lemma sum_filter_lt_eq_sum_prefix {n m : ℕ} (hmn : m ≤ n) (f : Fin n → ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), f j) =
      ∑ j : Fin m, f ⟨j.1, by omega⟩ :=
  Finset.sum_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ ↦ ⟨⟨j.1, by omega⟩, by simp, rfl⟩) (fun _ _ ↦ rfl)

private lemma renyiDiff_eq_comp_prefix (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (fun δ : Fin n → ℝ ↦ fun i : Fin (k - 1) ↦
        renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k) =
      (fun u (i : Fin (k - 1)) ↦ renyiOrderDec (k - 1) u (i.1 + 1)) ∘
        (fun δ : Fin n → ℝ ↦ fun j : Fin (k - 1) ↦ δ ⟨j.1, by omega⟩) := by
  funext δ i; simp only [Function.comp_apply]
  rw [renyiOrderDec_sub_eq δ (by omega), renyiOrderDec_def]
  rw [show (∑ j : Fin n, if i.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 < k then δ j / ((j.1 : ℝ) + 1) else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k - 1),
        if i.1 + 1 ≤ j.1 + 1 then δ j / ((j.1 : ℝ) + 1) else 0 from by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j.1 < k - 1
    · have hj1k : j.1 + 1 < k := by omega
      by_cases hij : i.1 + 1 ≤ j.1 + 1 <;> simp [hjk, hj1k, hij]
    · have hnot : ¬ (i.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 < k) := fun h ↦ hjk (by omega)
      rw [ite_eq_right_iff.mpr (fun h ↦ (hjk h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]]
  exact sum_filter_lt_eq_sum_prefix (by omega : k - 1 ≤ n) _

/-- Exact sub-sample Rényi law: `(E_{1,n} - E_{k,n}, …, E_{k-1,n} - E_{k,n})` has the law of
the decreasing order statistics of `k - 1` i.i.d. standard exponential random variables. -/
theorem hasLaw_renyiDiff_sub_orderStats (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    HasLaw
      (fun δ : Fin n → ℝ ↦ fun i : Fin (k - 1) ↦ renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k)
      ((Measure.pi fun _ : Fin (k - 1) ↦ expMeasure 1).map
        (fun y (i : Fin (k - 1)) ↦ decOrderStatFin y (i.1 + 1)))
      (Measure.pi fun _ : Fin n ↦ expMeasure 1) := by
  refine ⟨?_, ?_⟩
  · rw [renyiDiff_eq_comp_prefix n k hk hkn]
    exact ((measurable_renyiOrderDec_tuple (k - 1)).comp
      (measurable_prefix n (k - 1) (by omega))).aemeasurable
  · rw [renyiDiff_eq_comp_prefix n k hk hkn,
      ← Measure.map_map (measurable_renyiOrderDec_tuple (k - 1))
        (measurable_prefix n (k - 1) (by omega)),
      map_prefix_pi_expMeasure n (k - 1) (by omega),
      map_renyiOrderDec_expMeasure_eq_map_decOrderStat]

/-- The upper spacing tuple `(E_{1,n} - E_{k,n}, …, E_{k-1,n} - E_{k,n})` is independent of
the threshold order statistic `E_{k,n}`. -/
theorem indepFun_renyiDiff_renyiOrderDec (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    IndepFun
      (fun δ : Fin n → ℝ ↦ fun i : Fin (k - 1) ↦ renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k)
      (fun δ : Fin n → ℝ ↦ renyiOrderDec n δ k)
      (Measure.pi fun _ : Fin n ↦ expMeasure 1) := by
  rw [renyiDiff_eq_comp_prefix n k hk hkn]
  exact (indepFun_renyiPrefix_renyiOrderDec n k hk hkn).comp
    (measurable_renyiOrderDec_tuple (k - 1)) measurable_id

/-- Exact Gamma law for the prefix sum `∑_{j < k - 1} Δ_j` (`1 < k ≤ n`). -/
theorem hasLaw_sum_renyiPrefix_gammaMeasure (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) :
    HasLaw
      (fun δ : Fin n → ℝ ↦ ∑ j ∈ Finset.filter (fun j : Fin n ↦ j.1 < k - 1) Finset.univ, δ j)
      (gammaMeasure ((k - 1 : ℕ) : ℝ) 1)
      (Measure.pi fun _ : Fin n ↦ expMeasure 1) := by
  have hcomp :
      (fun δ : Fin n → ℝ ↦ ∑ j ∈ Finset.filter (fun j : Fin n ↦ j.1 < k - 1) Finset.univ, δ j) =
        (fun u : Fin (k - 1) → ℝ ↦ ∑ j : Fin (k - 1), u j) ∘
          (fun δ : Fin n → ℝ ↦ fun j : Fin (k - 1) ↦ δ ⟨j.1, by omega⟩) :=
    funext fun δ ↦ sum_filter_lt_eq_sum_prefix (by omega : k - 1 ≤ n) δ
  have hsum_meas : Measurable (fun u : Fin (k - 1) → ℝ ↦ ∑ j : Fin (k - 1), u j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
  refine ⟨?_, ?_⟩
  · rw [hcomp]; exact (hsum_meas.comp (measurable_prefix n (k - 1) (by omega))).aemeasurable
  · rw [hcomp, ← Measure.map_map hsum_meas (measurable_prefix n (k - 1) (by omega)),
      map_prefix_pi_expMeasure n (k - 1) (by omega),
      map_sum_pi_expMeasure_eq_gammaMeasure (by omega : 0 < k - 1) one_pos]

/-- The prefix sum `∑_{j < k - 1} Δ_j` is independent of `E_{k,n}`. -/
theorem indepFun_sum_renyiPrefix_renyiOrderDec (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    IndepFun
      (fun δ : Fin n → ℝ ↦ ∑ j ∈ Finset.filter (fun j : Fin n ↦ j.1 < k - 1) Finset.univ, δ j)
      (fun δ : Fin n → ℝ ↦ renyiOrderDec n δ k)
      (Measure.pi fun _ : Fin n ↦ expMeasure 1) := by
  have hcomp :
      (fun δ : Fin n → ℝ ↦ ∑ j ∈ Finset.filter (fun j : Fin n ↦ j.1 < k - 1) Finset.univ, δ j) =
        (fun u : Fin (k - 1) → ℝ ↦ ∑ j : Fin (k - 1), u j) ∘
          (fun δ : Fin n → ℝ ↦ fun j : Fin (k - 1) ↦ δ ⟨j.1, by omega⟩) :=
    funext fun δ ↦ sum_filter_lt_eq_sum_prefix (by omega : k - 1 ≤ n) δ
  have hsum_meas : Measurable (fun u : Fin (k - 1) → ℝ ↦ ∑ j : Fin (k - 1), u j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
  rw [hcomp]; exact (indepFun_renyiPrefix_renyiOrderDec n k hk hkn).comp hsum_meas measurable_id

/-! ### 3. Pointwise vs. Uniform Conservativeness -/

/-- Pareto-tail truncation `U_{t₀}` of a quantile function `U'` at threshold `t₀`
(`body.tex` L86–89). -/
def truncQuantile (U' : ℝ → ℝ) (α t₀ t : ℝ) : ℝ :=
  if t < t₀ then U' t else U' t₀ * (t / t₀) ^ (1 / α)

lemma truncQuantile_def (U' : ℝ → ℝ) (α t₀ t : ℝ) :
    truncQuantile U' α t₀ t = if t < t₀ then U' t else U' t₀ * (t / t₀) ^ (1 / α) := (rfl)

/-- Every Pareto-tail truncation `truncQuantile U' α t₀` (`t₀ > 1`) of a positive, nondecreasing,
left-continuous function `U'` belongs to `RV'_{1/α}`. -/
theorem isTailQuantileClass_truncQuantile {U' : ℝ → ℝ} {α t₀ : ℝ} (hα : 0 < α) (ht₀ : 1 < t₀)
    (hpos : ∀ t > (1 : ℝ), 0 < U' t) (hmono : MonotoneOn U' (Set.Ioi 1))
    (hcont : ∀ t > (1 : ℝ), ContinuousWithinAt U' (Set.Iio t) t) :
    IsTailQuantileClass (truncQuantile U' α t₀) (1 / α) := by
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans ht₀
  have hUt₀_pos : 0 < U' t₀ := hpos t₀ ht₀
  have h1_pos : ∀ t > (1 : ℝ), 0 < truncQuantile U' α t₀ t := fun t ht ↦ by
    rw [truncQuantile_def]; split_ifs
    · exact hpos t ht
    · exact mul_pos hUt₀_pos (Real.rpow_pos_of_pos (div_pos (zero_lt_one.trans ht) ht₀_pos) _)
  have h2_mono : MonotoneOn (truncQuantile U' α t₀) (Set.Ioi 1) := fun s hs t ht hst ↦ by
    rw [truncQuantile_def, truncQuantile_def]; split_ifs with hs0 ht0 ht0
    · exact hmono hs ht hst
    · have hrpow : 1 ≤ (t / t₀) ^ (1 / α) :=
        Real.one_le_rpow ((one_le_div ht₀_pos).mpr (not_lt.mp ht0)) (one_div_nonneg.mpr hα.le)
      calc U' s ≤ U' t₀ := hmono hs ht₀ hs0.le
        _ = U' t₀ * 1 := (mul_one _).symm
        _ ≤ U' t₀ * (t / t₀) ^ (1 / α) := mul_le_mul_of_nonneg_left hrpow hUt₀_pos.le
    · exact absurd (hst.trans_lt ht0) hs0
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_pos (zero_lt_one.trans hs)
        ht₀_pos).le (div_le_div_of_nonneg_right hst ht₀_pos.le) (one_div_nonneg.mpr hα.le))
        hUt₀_pos.le
  have h3_cont : ∀ t > (1 : ℝ), ContinuousWithinAt (truncQuantile U' α t₀) (Set.Iio t) t := by
    intro t ht; rcases le_or_gt t t₀ with htt₀ | htt₀
    · refine (hcont t ht).congr (fun s hs ↦ ?_) ?_
      · rw [truncQuantile_def, ite_eq_left_iff.mpr (fun h ↦ (h (lt_of_lt_of_le hs htt₀)).elim)]
      · rw [truncQuantile_def]; rcases lt_or_eq_of_le htt₀ with hlt | rfl
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl _ h).elim),
            div_self ht₀_pos.ne', Real.one_rpow, mul_one]
    · have hcont_rpow : ContinuousWithinAt
          (fun s : ℝ ↦ U' t₀ * (s / t₀) ^ (1 / α)) (Set.Iio t) t :=
        (continuousAt_const.mul (ContinuousAt.rpow_const (continuousAt_id.div_const t₀)
          (Or.inl (div_pos (zero_lt_one.trans ht) ht₀_pos).ne'))).continuousWithinAt
      have hnhds : ∀ᶠ s in 𝓝[Set.Iio t] t,
          truncQuantile U' α t₀ s = U' t₀ * (s / t₀) ^ (1 / α) := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds htt₀)] with s hs
        rw [truncQuantile_def, ite_eq_right_iff.mpr (fun h ↦ (not_lt_of_gt hs h).elim)]
      exact hcont_rpow.congr_of_eventuallyEq hnhds
        (by rw [truncQuantile_def, ite_eq_right_iff.mpr (fun h ↦ (not_lt_of_gt htt₀ h).elim)])
  have h4_rv : Asymptotics.IsRegularlyVarying (truncQuantile U' α t₀) (1 / α) := by
    refine ⟨(eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ h1_pos t ht, fun c hc ↦ ?_⟩
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (max t₀ (t₀ / c))).mono fun t ht ↦ ?_)
    have ht_ge : t₀ ≤ t := (le_max_left _ _).trans ht
    have hct_ge : t₀ ≤ c * t := by
      have h1 : t₀ / c ≤ t := (le_max_right _ _).trans ht; rwa [div_le_iff₀ hc, mul_comm] at h1
    dsimp only
    rw [truncQuantile_def, ite_eq_right_iff.mpr (fun h ↦ (not_lt_of_ge hct_ge h).elim),
      truncQuantile_def, ite_eq_right_iff.mpr (fun h ↦ (not_lt_of_ge ht_ge h).elim)]
    have ht_div_pos : 0 < t / t₀ := div_pos (ht₀_pos.trans_le ht_ge) ht₀_pos
    rw [show c * t / t₀ = c * (t / t₀) by ring, Real.mul_rpow hc.le ht_div_pos.le]
    have hr_ne : (t / t₀) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos ht_div_pos _).ne'
    field_simp [hUt₀_pos.ne', hr_ne]
  exact isTailQuantileClass_iff.mpr ⟨h1_pos, h2_mono, h3_cont, h4_rv⟩

private lemma measurable_tailRestrict_truncQuantile {U' : ℝ → ℝ}
    (hmono : MonotoneOn U' (Set.Ioi 1)) (α t₀ : ℝ) :
    Measurable (tailRestrict (truncQuantile U' α t₀)) := by
  have heq : tailRestrict (truncQuantile U' α t₀) = fun t : ℝ ↦ if 1 < t then
      (if t < t₀ then tailRestrict U' t else U' t₀ * (t / t₀) ^ (1 / α)) else 0 := by
    funext t; rw [tailRestrict_def, truncQuantile_def]
    split_ifs with h1t htt₀ <;> simp [tailRestrict_def, h1t]
  rw [heq]
  exact Measurable.ite measurableSet_Ioi (Measurable.ite measurableSet_Iio
    (measurable_tailRestrict hmono)
    (measurable_const.mul ((measurable_id.div_const t₀).pow_const _))) measurable_const

/-- Finite-sample convergence of exceedance probabilities under tail truncation
(`eq:conservative-uniform`). -/
theorem tendsto_measure_truncQuantile_eq {U' : ℝ → ℝ} {α : ℝ}
    (hmono : MonotoneOn U' (Set.Ioi 1)) {n : ℕ} {αhat : (Fin n → ℝ) → ℝ≥0∞}
    (hαhat : Measurable αhat) :
    Tendsto
      (fun t₀ : ℝ ↦ (Measure.pi fun _ : Fin n ↦ rvLaw (truncQuantile U' α t₀))
        {x : Fin n → ℝ | ENNReal.ofReal α < αhat x})
      atTop
      (𝓝 ((Measure.pi fun _ : Fin n ↦ rvLaw U')
        {x : Fin n → ℝ | ENNReal.ofReal α < αhat x})) := by
  let μE : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let S : Set (Fin n → ℝ) := {x : Fin n → ℝ | ENNReal.ofReal α < αhat x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hαhat
  let F' : (Fin n → ℝ) → (Fin n → ℝ) := fun e i ↦ tailRestrict U' (Real.exp (e i))
  have hm_rv : ∀ U : ℝ → ℝ, Measurable (tailRestrict U) →
      (Measure.pi fun _ : Fin n ↦ rvLaw U) S =
        μE ((fun (e : Fin n → ℝ) (i : Fin n) ↦ tailRestrict U (Real.exp (e i))) ⁻¹' S) :=
    fun U hU ↦ by
      have hm1 : Measurable (fun e : ℝ ↦ tailRestrict U (Real.exp e)) := hU.comp Real.measurable_exp
      have hmF : Measurable (fun (e : Fin n → ℝ) (i : Fin n) ↦ tailRestrict U (Real.exp (e i))) :=
        measurable_pi_iff.mpr fun i ↦ hm1.comp (measurable_pi_apply i)
      rw [show (fun _ : Fin n ↦ rvLaw U) = fun _ : Fin n ↦ (expMeasure 1).map
          (fun e ↦ tailRestrict U (Real.exp e)) from funext fun _ ↦ rvLaw_congr_tailRestrict U,
        ← Measure.pi_map_pi fun _ ↦ hm1.aemeasurable, Measure.map_apply hmF hS]
  have hp'_eq : (Measure.pi fun _ : Fin n ↦ rvLaw U') S = μE (F' ⁻¹' S) :=
    hm_rv U' (measurable_tailRestrict hmono)
  have hp_eq : ∀ t₀ : ℝ, (Measure.pi fun _ : Fin n ↦ rvLaw (truncQuantile U' α t₀)) S =
      μE ((fun e (i : Fin n) ↦ tailRestrict (truncQuantile U' α t₀) (Real.exp (e i))) ⁻¹' S) :=
    fun t₀ ↦ hm_rv _ (measurable_tailRestrict_truncQuantile hmono α t₀)
  rw [← ENNReal.tendsto_toReal_iff (fun t₀ ↦ by rw [hp_eq t₀]; exact measure_ne_top _ _)
    (by rw [hp'_eq]; exact measure_ne_top _ _), Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t₀_min, ht₀_min⟩ : ∃ T : ℝ, 1 < T ∧ (n : ℝ) / T < ε := by
    refine ⟨max 2 ((n : ℝ) / ε + 1), by linarith [le_max_left (2 : ℝ) ((n : ℝ) / ε + 1)], ?_⟩
    have hT : 0 < max 2 ((n : ℝ) / ε + 1) := lt_of_lt_of_le two_pos (le_max_left _ _)
    have h2 : (n : ℝ) < max 2 ((n : ℝ) / ε + 1) * ε :=
      (div_lt_iff₀ hε).mp (lt_of_lt_of_le (lt_add_one ((n : ℝ) / ε)) (le_max_right _ _))
    exact (div_lt_iff₀ hT).mpr (by linarith)
  refine ⟨t₀_min, fun t₀ ht₀ ↦ ?_⟩
  have ht₀_gt1 : 1 < t₀ := lt_of_lt_of_le ht₀_min.1 ht₀
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans ht₀_gt1
  let A : Set (Fin n → ℝ) := {e : Fin n → ℝ | ∀ i : Fin n, Real.exp (e i) < t₀}
  let B₁ : Set (Fin n → ℝ) :=
    (fun e (i : Fin n) ↦ tailRestrict (truncQuantile U' α t₀) (Real.exp (e i))) ⁻¹' S
  let B₂ : Set (Fin n → ℝ) := F' ⁻¹' S
  have hagree : B₁ ∩ A = B₂ ∩ A := by
    ext e; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, B₁, B₂, A, F']
    have heq : (∀ i : Fin n, Real.exp (e i) < t₀) →
        (fun i ↦ tailRestrict (truncQuantile U' α t₀) (Real.exp (e i))) =
          fun i ↦ tailRestrict U' (Real.exp (e i)) := fun hA ↦ funext fun i ↦ by
      rw [tailRestrict_def, tailRestrict_def]; split_ifs
      · rw [truncQuantile_def, ite_eq_left_iff.mpr (fun h ↦ (h (hA i)).elim)]
      · rfl
    exact ⟨fun ⟨he, hA⟩ ↦ ⟨(heq hA) ▸ he, hA⟩, fun ⟨he, hA⟩ ↦ ⟨(heq hA).symm ▸ he, hA⟩⟩
  have hAc_bound : μE.real Aᶜ ≤ (n : ℝ) / t₀ := by
    have hcoord : ∀ i : Fin n, μE.real {e : Fin n → ℝ | t₀ ≤ Real.exp (e i)} = t₀⁻¹ := fun i ↦ by
      let _ : NullSingletonClass (expMeasure 1) :=
        TauCeti.Probability.nullSingletonClass_expMeasure 1
      have hpre : {e : Fin n → ℝ | t₀ ≤ Real.exp (e i)} =
          (fun e : Fin n → ℝ ↦ e i) ⁻¹' Set.Ici (Real.log t₀) := by
        ext e; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici,
          Real.log_le_iff_le_exp ht₀_pos]
      rw [hpre, ← map_measureReal_apply (measurable_pi_apply i) measurableSet_Ici,
        (measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) i).map_eq,
        measureReal_congr (Ioi_ae_eq_Ici.symm : Set.Ici (Real.log t₀) =ᵐ[expMeasure 1] Set.Ioi _),
        measureReal_Ioi_log_expMeasure ht₀_gt1]
    rw [show Aᶜ = ⋃ i : Fin n, {e : Fin n → ℝ | t₀ ≤ Real.exp (e i)} from by ext e; simp [A]]
    calc μE.real (⋃ i : Fin n, {e : Fin n → ℝ | t₀ ≤ Real.exp (e i)})
        ≤ ∑ i : Fin n, μE.real {e : Fin n → ℝ | t₀ ≤ Real.exp (e i)} :=
          measureReal_iUnion_fintype_le _
      _ = (n : ℝ) / t₀ := by simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, div_eq_mul_inv]
  have hsymm : ∀ X Y : Set (Fin n → ℝ), X ∩ A = Y ∩ A → μE.real X ≤ μE.real Y + μE.real Aᶜ :=
    fun X Y hXY ↦
      calc μE.real X ≤ μE.real ((X ∩ A) ∪ Aᶜ) := measureReal_mono (fun e he ↦
              (em (e ∈ A)).elim (fun hA ↦ Or.inl ⟨he, hA⟩) Or.inr) (measure_ne_top _ _)
        _ ≤ μE.real (X ∩ A) + μE.real Aᶜ := measureReal_union_le _ _
        _ = μE.real (Y ∩ A) + μE.real Aᶜ := by rw [hXY]
        _ ≤ μE.real Y + μE.real Aᶜ :=
            add_le_add_left (measureReal_mono Set.inter_subset_left (measure_ne_top _ _)) _
  have hB₁_le := hsymm B₁ B₂ hagree; have hB₂_le := hsymm B₂ B₁ hagree.symm
  have hdiv_lt : (n : ℝ) / t₀ < ε := (div_le_div_of_nonneg_left (Nat.cast_nonneg n)
    (zero_lt_one.trans ht₀_min.1) ht₀).trans_lt ht₀_min.2
  rw [hp_eq t₀, hp'_eq, Real.dist_eq, abs_lt]
  change -ε < μE.real B₁ - μE.real B₂ ∧ μE.real B₁ - μE.real B₂ < ε
  exact ⟨by linarith, by linarith⟩

/-- Uniform conservativeness forces exceedance probabilities to vanish for every positive,
nondecreasing, left-continuous quantile function `U'` (`body.tex` L94–96). -/
theorem tendsto_prob_zero_of_isUniformlyConservativeAtRate
    {αhat : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞} {lam : ℕ → ℝ}
    (hcons : IsUniformlyConservativeAtRate αhat lam) {α : ℝ} (hα : 0 < α)
    {U' : ℝ → ℝ} (hpos : ∀ t > (1 : ℝ), 0 < U' t) (hmono : MonotoneOn U' (Set.Ioi 1))
    (hcont : ∀ t > (1 : ℝ), ContinuousWithinAt U' (Set.Iio t) t) :
    Tendsto
      (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ rvLaw U')
        {x : Fin n → ℝ | ENNReal.ofReal α < αhat n x})
      atTop (𝓝 0) := by
  rw [isUniformlyConservativeAtRate_def] at hcons
  rcases hcons with ⟨hmeas, hlam, hunif⟩
  obtain ⟨N, hN⟩ := hunif α hα (1 / 2) ⟨by norm_num, by norm_num⟩
  have hbound : ∀ n ≥ N,
      (Measure.pi fun _ : Fin n ↦ rvLaw U') {x : Fin n → ℝ | ENNReal.ofReal α < αhat n x} ≤
        ENNReal.ofReal (Real.exp (-(1 - (1 / 2 : ℝ)) * lam n)) := fun n hn ↦
    le_of_tendsto (tendsto_measure_truncQuantile_eq (U' := U') (α := α) hmono (hmeas n))
      ((eventually_gt_atTop (1 : ℝ)).mono fun t₀ ht₀ ↦ hN n hn (truncQuantile U' α t₀)
        (isTailQuantileClass_truncQuantile hα ht₀ hpos hmono hcont))
  have h_exp_zero :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-(1 - (1 / 2 : ℝ)) * lam n)))
        atTop (𝓝 0) := by
    have h_neg : Tendsto (fun n : ℕ ↦ -(1 - (1 / 2 : ℝ)) * lam n) atTop atBot := by
      rw [show -(1 - (1 / 2 : ℝ)) = -(1 / 2 : ℝ) by norm_num]
      exact Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0) hlam
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_exp_atBot.comp h_neg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_exp_zero
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop N] with n hn; exact hbound n hn

end Papers.arxiv_2609_31127
