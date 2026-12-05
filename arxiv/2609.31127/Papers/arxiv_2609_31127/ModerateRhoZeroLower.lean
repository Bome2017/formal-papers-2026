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

public import Papers.arxiv_2609_31127.ModerateRhoZeroAux

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Lower-Tail Moderate Deviations for the Hill Estimator when `ρ = 0`

Formalizes the lower-tail moderate-deviation theorem (`\label{thm:hill-rho0}`, lower tail) for the
Hill estimator under the second-order condition with $\rho = 0$ from Martijn Gösgens,
Bart P. G. van Parys, and Bert Zwart, *Large and Moderate Deviations for Conservative Tail-Index
Estimation* (`arXiv:2609.31127`), under standard Lean axioms.

## Main declarations

* `thm_hill_rho0_lowerTail`: lower-tail moderate-deviation asymptotics
  $-\log \mathbb{P}(\alpha H_{k,n} < 1 - \theta_n) \sim \frac{1}{2} k \theta_n^2$ when $\rho = 0$
  (`\label{thm:hill-rho0}`).

## Source correspondence

Corresponds to `body.tex`: L932–1085 (`\label{thm:hill-rho0}`,
lower tail).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators Asymptotics

namespace Papers.arxiv_2609_31127

/-! ### 1. Lower-Tail Upper Bound Helpers (`eq:chernoff-soc`) -/

private lemma lowerTail_mgf_bound {U A₀ : ℝ → ℝ} {α κ θ s u y₀ : ℝ}
    (hα : 0 < α) (hκ0 : 0 < κ) (hθ : 0 < θ) (hθ_half : θ < 1 / 2)
    (hs_pos : 0 < s) (hs_eq : s = θ / (1 - θ))
    (hy₀_pos : 0 < y₀) (hU_pos : ∀ t > (1 : ℝ), 0 < U t) (hU_mono : MonotoneOn U (Set.Ioi 1))
    (hu_gt1 : 1 < Real.exp u) (hA₀_ne : A₀ (Real.exp u) ≠ 0)
    (hA₀_le : |A₀ (Real.exp u)| ≤ θ ^ (1 + κ))
    (hy_b : κ * Real.exp (κ * y₀ / 5) + y₀ ≤ θ ^ (-(κ / 2)))
    (hθ1κ_le : θ ^ (1 + κ / 2) ≤ 1 / 2)
    (hhaan_u : ∀ y ≥ (0 : ℝ),
      |((U (Real.exp u * Real.exp y) / U (Real.exp u) - (Real.exp y) ^ (1 / α)) /
          A₀ (Real.exp u)) - (Real.exp y) ^ (1 / α) * secondOrderKernel 0 (Real.exp y)| ≤
        κ * (Real.exp y) ^ (1 / α + 0) * max ((Real.exp y) ^ (κ / 5)) ((Real.exp y) ^ (-(κ / 5)))) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-s * α *
      Real.log (tailRestrict U (Real.exp (u + y)) / tailRestrict U (Real.exp u))))
        ∂(expMeasure 1) ≤
      ENNReal.ofReal ((1 - θ) * (Real.exp (4 * α * θ ^ (2 + κ / 2)) + 2 * Real.exp (-y₀))) := by
  have h1mθ_pos : 0 < 1 - θ := by linarith
  have hs_le : s ≤ 2 * θ := by rw [hs_eq, div_le_iff₀ h1mθ_pos]; nlinarith
  let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (-s * α *
    Real.log (tailRestrict U (Real.exp (u + y)) / tailRestrict U (Real.exp u))))
  have hsplit : ∫⁻ y, g y ∂(expMeasure 1) =
      (∫⁻ y in Set.Iic y₀, g y ∂(expMeasure 1)) + ∫⁻ y in Set.Ioi y₀, g y ∂(expMeasure 1) := by
    rw [← lintegral_add_compl _ measurableSet_Iic, Set.compl_Iic]
  have hpart2 : ∫⁻ y in Set.Ioi y₀, g y ∂(expMeasure 1) ≤ ENNReal.ofReal (Real.exp (-y₀)) := by
    calc ∫⁻ y in Set.Ioi y₀, g y ∂(expMeasure 1)
        ≤ ∫⁻ _ in Set.Ioi y₀, (1 : ℝ≥0∞) ∂(expMeasure 1) := by
          refine setLIntegral_mono_ae' measurableSet_Ioi ?_
          filter_upwards [ae_pos_expMeasure 1] with y hy0 _
          have heuy1 : 1 < Real.exp (u + y) := hu_gt1.trans (Real.exp_lt_exp.mpr (by linarith))
          have hrat1 : 1 ≤ tailRestrict U (Real.exp (u + y)) / tailRestrict U (Real.exp u) := by
            rw [tailRestrict_def, ite_eq_left_iff.mpr fun h ↦ (h heuy1).elim,
              tailRestrict_def, ite_eq_left_iff.mpr fun h ↦ (h hu_gt1).elim]
            exact (one_le_div (hU_pos _ hu_gt1)).mpr
              (hU_mono hu_gt1 heuy1 (Real.exp_le_exp.mpr (by linarith)))
          dsimp only [g]; rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.log_nonneg hrat1)))
      _ = (expMeasure 1) (Set.Ioi y₀) := by rw [setLIntegral_const, one_mul]
      _ = ENNReal.ofReal (Real.exp (-y₀)) := by
          rw [measure_Ioi_expMeasure one_pos, ite_eq_left_iff.mpr fun h ↦ (h hy₀_pos.le).elim,
            one_mul]
  have hpart1 : ∫⁻ y in Set.Iic y₀, g y ∂(expMeasure 1) ≤
      ENNReal.ofReal ((1 - θ) * Real.exp (4 * α * θ ^ (2 + κ / 2))) := by
    have hpt : ∀ᵐ y ∂(expMeasure 1), y ∈ Set.Iic y₀ →
        g y ≤ ENNReal.ofReal (Real.exp (4 * α * θ ^ (2 + κ / 2))) *
          ENNReal.ofReal (Real.exp (-s * y)) := by
      filter_upwards [ae_pos_expMeasure 1] with y hy0 hy_le
      have heuy1 : 1 < Real.exp (u + y) := hu_gt1.trans (Real.exp_lt_exp.mpr (by linarith))
      have hterm_le : (κ * Real.exp (κ / 5 * y) + y) * |A₀ (Real.exp u)| ≤ θ ^ (1 + κ / 2) := by
        have hmono1 : κ * Real.exp (κ / 5 * y) + y ≤ κ * Real.exp (κ * y₀ / 5) + y₀ := by
          have hex : Real.exp (κ / 5 * y) ≤ Real.exp (κ * y₀ / 5) :=
            Real.exp_le_exp.mpr (by nlinarith [show y ≤ y₀ from hy_le])
          nlinarith [show y ≤ y₀ from hy_le]
        calc (κ * Real.exp (κ / 5 * y) + y) * |A₀ (Real.exp u)|
            ≤ (κ * Real.exp (κ * y₀ / 5) + y₀) * θ ^ (1 + κ) :=
              mul_le_mul hmono1 hA₀_le (abs_nonneg _) (by positivity)
          _ ≤ θ ^ (-(κ / 2)) * θ ^ (1 + κ) :=
              mul_le_mul_of_nonneg_right hy_b (Real.rpow_nonneg hθ.le _)
          _ = θ ^ (1 + κ / 2) := by rw [← Real.rpow_add hθ]; congr 1; ring
      have hlt1 : (κ * Real.exp (κ / 5 * y) + y) * |A₀ (Real.exp u)| < 1 :=
        hterm_le.trans_lt (hθ1κ_le.trans_lt (by norm_num))
      have hlow := lem_haan_soc_rewritten_lower hα hA₀_ne hy0.le (by positivity) (hhaan_u y hy0.le)
        hlt1
      have hlog_ge : -2 * θ ^ (1 + κ / 2) ≤
          Real.log (1 - (κ * Real.exp (κ / 5 * y) + y) * |A₀ (Real.exp u)|) :=
        (by linarith : -2 * θ ^ (1 + κ / 2) ≤
          -2 * ((κ * Real.exp (κ / 5 * y) + y) * |A₀ (Real.exp u)|)).trans
          (log_one_sub_ge_neg_two_mul (by positivity) (hterm_le.trans hθ1κ_le))
      have hαlog_ge : y - 2 * α * θ ^ (1 + κ / 2) ≤
          α * Real.log (U (Real.exp (u + y)) / U (Real.exp u)) := by
        rw [Real.exp_add]; nlinarith
      have htr_eq : tailRestrict U (Real.exp (u + y)) / tailRestrict U (Real.exp u) =
          U (Real.exp (u + y)) / U (Real.exp u) := by
        rw [tailRestrict_def, ite_eq_left_iff.mpr fun h ↦ (h heuy1).elim,
          tailRestrict_def, ite_eq_left_iff.mpr fun h ↦ (h hu_gt1).elim]
      dsimp only [g]; rw [htr_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hsθ : 2 * s * α * θ ^ (1 + κ / 2) ≤ 4 * α * θ ^ (2 + κ / 2) := by
        have h1 : 2 * s * α * θ ^ (1 + κ / 2) ≤ 2 * (2 * θ) * α * θ ^ (1 + κ / 2) := by gcongr
        have hpow : θ ^ (2 + κ / 2) = θ * θ ^ (1 + κ / 2) := by
          rw [show (2 + κ / 2 : ℝ) = 1 + (1 + κ / 2) by ring, Real.rpow_add hθ, Real.rpow_one]
        rw [hpow]; linarith
      nlinarith
    have hmgf : ∫⁻ y, ENNReal.ofReal (Real.exp (-s * y)) ∂(expMeasure 1) =
        ENNReal.ofReal (1 - θ) := by
      have hint : Integrable (fun y : ℝ ↦ Real.exp (-s * y)) (expMeasure 1) :=
        (integrable_exp_mul_expMeasure_iff one_pos).mpr (by linarith)
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      have hm := mgf_id_expMeasure one_pos (t := -s) (by linarith)
      rw [mgf] at hm; simp only [id_eq] at hm
      rw [hm]; congr 1; rw [hs_eq]; field_simp [h1mθ_pos.ne']; ring
    calc ∫⁻ y in Set.Iic y₀, g y ∂(expMeasure 1)
        ≤ ∫⁻ y in Set.Iic y₀, ENNReal.ofReal (Real.exp (4 * α * θ ^ (2 + κ / 2))) *
            ENNReal.ofReal (Real.exp (-s * y)) ∂(expMeasure 1) :=
          setLIntegral_mono_ae' measurableSet_Iic hpt
      _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (4 * α * θ ^ (2 + κ / 2))) *
            ENNReal.ofReal (Real.exp (-s * y)) ∂(expMeasure 1) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (Real.exp (4 * α * θ ^ (2 + κ / 2))) *
            ∫⁻ y, ENNReal.ofReal (Real.exp (-s * y)) ∂(expMeasure 1) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
      _ = ENNReal.ofReal ((1 - θ) * Real.exp (4 * α * θ ^ (2 + κ / 2))) := by
          rw [hmgf, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  rw [hsplit]
  refine (add_le_add hpart1 hpart2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [Real.exp_pos (-y₀)]

private lemma lowerTail_upper_bound {U A : ℝ → ℝ} {α κ : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ}
    (hsoc : SatisfiesSecondOrderCond U α A 0) (hk : IsIntermediateSeq k)
    (hκ0 : 0 < κ)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hθ_A : Tendsto
      (fun n : ℕ ↦ (sSup ((fun t' ↦ |A t'|) '' Set.Ici ((n : ℝ) / (k n : ℝ)))) ^ ((1 + κ)⁻¹) /
        θ n)
      atTop (𝓝 0)) :
    Filter.limsup (fun n : ℕ ↦
      ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | α * hillStatFin (k n) x < 1 - θ n}) /
      ((((k n : ℝ) * (θ n) ^ 2 / 2 : ℝ) : EReal))) atTop ≤ -1 := by
  obtain ⟨hα, _, hU_pos, hU_mono, _, hA_zero, _⟩ := satisfiesSecondOrderCond_def U α A 0 ▸ hsoc
  obtain ⟨A₀, hA₀_meas, hA₀_eq, hA₀_srv, hA₀_zero, _, hA₀_rv, h_haan⟩ :=
    exists_secondOrderAux_haan hsoc
  obtain ⟨t₀, _, hbound⟩ := h_haan κ hκ0 (κ / 5) (by positivity)
  obtain ⟨T_nz, hT_nz⟩ := eventually_atTop.mp hA₀_srv.eventually_ne_zero
  obtain ⟨T_le, hT_le⟩ := eventually_atTop.mp (abs_le_astar_eventually hA₀_zero)
  obtain ⟨T_ant, hT_ant⟩ := astar_antitone_eventually hA₀_zero
  let T₀ : ℝ := max (max t₀ T_nz) (max (max T_le T_ant) 2)
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le two_pos ((le_max_right _ _).trans (le_max_right _ _))
  have hT₀_gt1 : 1 < T₀ := lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans (le_max_right _ _))
  let lam : ℕ → ℝ := fun n ↦ (k n : ℝ) * (θ n) ^ 2 / 2
  have hlam : Tendsto lam atTop atTop := hθ_sqrt.atTop_div_const two_pos
  let e : ℕ → ℝ := fun n ↦ max (Real.log T₀) (Real.log ((n : ℝ) / (k n : ℝ)) - κ)
  let G : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦ {δ | e n ≤ renyiOrderDec n δ (k n)}
  let Aset : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦
    {δ | α * renyiHillStat (tailRestrict U) n (k n) δ < 1 - θ n}
  have hA_meas : ∀ n, MeasurableSet (Aset n) := fun n ↦
    measurableSet_lt (measurable_const.mul
      (measurable_renyiHillStat (measurable_tailRestrict hU_mono) n (k n))) measurable_const
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hGc := liminf_renyiOrderDec_lt_gt_one (T₀ := T₀) hk hκ0 hθ_zero hθ_sqrt
  have hG_one := (tendsto_measure_one_of_compl_ld
    (P := fun n ↦ Measure.pi fun _ : Fin n ↦ expMeasure 1)
    (G := G) (fun n ↦ measurableSet_le measurable_const (measurable_renyiOrderDec n (k n)))
    hlam hGc).1
  have hast_o := astar_comp_div_rpow_tendsto_zero hk hκ0 (Real.exp_pos (-κ))
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ0)) hA₀_meas hA₀_eq hA₀_rv hA₀_zero hA_zero
    hθ_pos hθ_A
  obtain ⟨hy_top, hy_exp, hy_bound⟩ := rho0Cutoff_props hκ0 hθ_pos hθ_zero
  let Cκ : ℝ := (2 * κ) ^ (5 / κ)
  have h_pow_κ : Tendsto (fun n ↦ (θ n) ^ (κ / 2)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℝ ↦ z ^ (κ / 2)) 0 :=
      continuousAt_id.rpow_const (Or.inr (half_pos hκ0).le)
    simpa [Real.zero_rpow (half_pos hκ0).ne', Function.comp_def] using hc.tendsto.comp hθ_zero
  have h_pow_half : Tendsto (fun n ↦ (θ n) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℝ ↦ z ^ (1 / 2 : ℝ)) 0 :=
      continuousAt_id.rpow_const (Or.inr (by norm_num))
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), Function.comp_def] using
      hc.tendsto.comp hθ_zero
  have h_err_lim : Tendsto (fun n ↦
      ((Real.exp (4 * α * (θ n) ^ (2 + κ / 2)) - 1) + 2 * Cκ * (θ n) ^ (5 / 2 : ℝ)) /
        (θ n) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (Real.exp (4 * α * (θ n) ^ (2 + κ / 2)) - 1) / (θ n) ^ 2)
        atTop (𝓝 0) := by
      have hexp_small : Tendsto (fun n ↦ 4 * α * (θ n) ^ (2 + κ / 2)) atTop (𝓝 0) := by
        have hc : ContinuousAt (fun z : ℝ ↦ z ^ (2 + κ / 2)) 0 :=
          continuousAt_id.rpow_const (Or.inr (by linarith))
        simpa [Real.zero_rpow (by linarith : (2 + κ / 2 : ℝ) ≠ 0), Function.comp_def] using
          (hc.tendsto.comp hθ_zero).const_mul (4 * α)
      refine squeeze_zero' ?_ ?_ (by simpa using h_pow_κ.const_mul (8 * α))
      · filter_upwards [hθ_pos] with n hθn
        exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (sq_nonneg _)
      · filter_upwards [hθ_pos, hexp_small.eventually (Iio_mem_nhds one_pos)] with n hθn hsm
        have hle : Real.exp (4 * α * (θ n) ^ (2 + κ / 2)) - 1 ≤
            2 * (4 * α * (θ n) ^ (2 + κ / 2)) := by
          have hsub := Real.exp_bound' (by positivity : 0 ≤ 4 * α * (θ n) ^ (2 + κ / 2))
            hsm.le (n := 1) (by norm_num)
          simp at hsub; linarith
        calc (Real.exp (4 * α * (θ n) ^ (2 + κ / 2)) - 1) / (θ n) ^ 2
            ≤ (2 * (4 * α * (θ n) ^ (2 + κ / 2))) / (θ n) ^ 2 :=
              div_le_div_of_nonneg_right hle (sq_nonneg _)
          _ = 8 * α * (θ n) ^ (κ / 2) := by
              rw [Real.rpow_add hθn, Real.rpow_two]; field_simp [hθn.ne']; ring
    have h2 : Tendsto (fun n ↦ (2 * Cκ * (θ n) ^ (5 / 2 : ℝ)) / (θ n) ^ 2) atTop (𝓝 0) := by
      refine (by simpa using h_pow_half.const_mul (2 * Cκ) :
          Tendsto (fun n ↦ 2 * Cκ * (θ n) ^ (1 / 2 : ℝ)) atTop (𝓝 0)).congr' ?_
      filter_upwards [hθ_pos] with n hθn
      rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hθn, Real.rpow_two]
      field_simp [hθn.ne']
    simpa [add_div] using h1.add h2
  have h_rf_ratio : Tendsto (fun n ↦ rateFun (θ n) / ((θ n) ^ 2 / 2)) atTop (𝓝 1) :=
    tendsto_rateFun_div_sq.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_zero
      (hθ_pos.mono fun _ h ↦ Set.mem_compl_singleton_iff.mpr h.ne'))
  have h_inv_kθ : Tendsto (fun n ↦ θ n / ((k n : ℝ) * (θ n) ^ 2)) atTop (𝓝 0) :=
    squeeze_zero' (by filter_upwards [hk.eventually_le 1, hθ_pos] with n _ hθn; positivity)
      (by filter_upwards [hk.eventually_le 1, hθ_pos, hθ_zero.eventually (Iio_mem_nhds one_pos)]
            with n _ hθn h1
          exact div_le_div_of_nonneg_right h1.le (by positivity))
      (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hθ_sqrt)
  have h_log_ratio : Tendsto (fun n ↦
      (((k n : ℝ) - 1) * (-rateFun (θ n) +
        ((Real.exp (4 * α * (θ n) ^ (2 + κ / 2)) - 1) + 2 * Cκ * (θ n) ^ (5 / 2 : ℝ))) +
        θ n) / lam n) atTop (𝓝 (-1)) := by
    have hk_ratio : Tendsto (fun n ↦ ((k n : ℝ) - 1) / (k n : ℝ)) atTop (𝓝 1) := by
      have hkR : Tendsto (fun n ↦ (k n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (isIntermediateSeq_iff.mp hk).1
      have h1 : Tendsto (fun n ↦ 1 - (k n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hkR)
      rw [sub_zero] at h1
      refine h1.congr' ((hk.eventually_le 1).mono fun n hk1 ↦ ?_)
      have hk0 : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk0]
    have hcomb : Tendsto (fun n ↦
        (((k n : ℝ) - 1) / (k n : ℝ)) *
          (-(rateFun (θ n) / ((θ n) ^ 2 / 2)) +
            2 * (((Real.exp (4 * α * (θ n) ^ (2 + κ / 2)) - 1) +
              2 * Cκ * (θ n) ^ (5 / 2 : ℝ)) / (θ n) ^ 2)) +
          2 * (θ n / ((k n : ℝ) * (θ n) ^ 2))) atTop (𝓝 (-1)) := by
      simpa using (hk_ratio.mul (h_rf_ratio.neg.add (h_err_lim.const_mul 2))).add
        (h_inv_kθ.const_mul 2)
    refine hcomb.congr' ?_
    filter_upwards [hk.eventually_le 1, hθ_pos] with n hk1 hθn
    have hk0 : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [lam]; field_simp [hk0, hθn.ne']
  have hcond_le : Filter.limsup (fun n ↦
      ENNReal.log (cond (Measure.pi fun _ : Fin n ↦ expMeasure 1) (G n) (Aset n)) /
        ((lam n : ℝ) : EReal)) atTop ≤ -1 := by
    rw [Filter.limsup_le_iff]; intro b hb
    cases b with
    | bot => exact absurd hb (by simp)
    | top =>
      filter_upwards [hlam.eventually_gt_atTop 0] with n hpos
      have hlog : ENNReal.log (cond (Measure.pi fun _ : Fin n ↦ expMeasure 1) (G n) (Aset n)) ≤
          0 := by simpa using ENNReal.log_monotone (prob_le_one (s := Aset n))
      exact (ereal_div_coe_le_coe' hpos hlog).trans_lt (EReal.coe_lt_top _)
    | coe x =>
      have hx : -1 < x := EReal.coe_lt_coe_iff.mp hb
      filter_upwards [hk.eventually_le 2, hk.eventually_lt, hθ_pos,
        hθ_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        h_pow_κ.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        hast_o.eventually (Iio_mem_nhds one_pos),
        hy_top.eventually (eventually_gt_atTop 0), hy_exp, hy_bound,
        hG_one.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1)),
        (hk.tendsto_div_atTop.const_mul_atTop (Real.exp_pos (-κ))).eventually
          (eventually_ge_atTop T₀),
        h_log_ratio.eventually (Iio_mem_nhds hx)] with
        n hk2 hkn hθn hθ_half hθκ_half hast_lt hy_pos hy_e hy_b hGn_pos hnk_T₀ hratio_lt
      have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
      have hlam_pos : 0 < lam n := by dsimp only [lam]; positivity
      have h1mθ_pos : 0 < 1 - θ n := by linarith
      let s : ℝ := θ n / (1 - θ n)
      have hθ1κ_le : (θ n) ^ (1 + κ / 2) ≤ 1 / 2 := by
        calc (θ n) ^ (1 + κ / 2) = θ n * (θ n) ^ (κ / 2) := by
              rw [Real.rpow_add hθn, Real.rpow_one]
          _ ≤ (1 / 2) * (1 / 2) :=
              mul_le_mul hθ_half.le hθκ_half.le (Real.rpow_nonneg hθn.le _) (by norm_num)
          _ ≤ 1 / 2 := by norm_num
      let Hval : ℝ := (1 - θ n) * (Real.exp (4 * α * (θ n) ^ (2 + κ / 2)) +
        2 * Cκ * (θ n) ^ (5 / 2 : ℝ))
      have hHval_pos : 0 < Hval := by dsimp only [Hval]; positivity
      have hH_unif : ∀ u ≥ e n,
          ∫⁻ y, ENNReal.ofReal (Real.exp (-s * α *
            Real.log (tailRestrict U (Real.exp (u + y)) / tailRestrict U (Real.exp u))))
              ∂(expMeasure 1) ≤ ENNReal.ofReal Hval := fun u hu ↦ by
        have hu_T₀ : T₀ ≤ Real.exp u :=
          (Real.log_le_iff_le_exp hT₀_pos).mp ((le_max_left _ _).trans hu)
        have hu_nk : Real.exp (-κ) * ((n : ℝ) / (k n : ℝ)) ≤ Real.exp u := by
          have h1 : Real.log ((n : ℝ) / (k n : ℝ)) - κ ≤ u := (le_max_right _ _).trans hu
          have h2 : Real.exp (-κ + Real.log ((n : ℝ) / (k n : ℝ))) ≤ Real.exp u :=
            Real.exp_le_exp.mpr (by linarith)
          rwa [Real.exp_add, Real.exp_log (div_pos (Nat.cast_pos.mpr (by omega)) hk_pos)] at h2
        have hA₀_u_le : |A₀ (Real.exp u)| ≤ (θ n) ^ (1 + κ) :=
          ((hT_le _ (((le_max_left _ _).trans ((le_max_left _ _).trans
            (le_max_right _ _))).trans hu_T₀)).trans
            (hT_ant _ (((le_max_right _ _).trans ((le_max_left _ _).trans
              (le_max_right _ _))).trans hnk_T₀) _ hu_nk)).trans
            (((div_lt_one (Real.rpow_pos_of_pos hθn (1 + κ))).mp hast_lt).le)
        have hmb := lowerTail_mgf_bound hα hκ0 hθn hθ_half (div_pos hθn h1mθ_pos) rfl hy_pos
          hU_pos hU_mono (hT₀_gt1.trans_le hu_T₀)
          (hT_nz _ (((le_max_right _ _).trans (le_max_left _ _)).trans hu_T₀))
          hA₀_u_le hy_b hθ1κ_le (fun y hy0 ↦ hbound (Real.exp u)
            (((le_max_left _ _).trans (le_max_left _ _)).trans hu_T₀) (Real.exp y) (Real.exp_pos y)
            ((((le_max_left _ _).trans (le_max_left _ _)).trans hu_T₀).trans
              (le_mul_of_one_le_right (Real.exp_pos u).le (Real.one_le_exp hy0))))
        rw [hy_e] at hmb
        simpa only [s, Hval, Cκ, mul_assoc] using hmb
      have hch := cond_hill_chernoff_le hU_pos hU_mono hk2 hkn.le (ENNReal.ofReal Hval)
        (hA_meas n) (ne_of_gt hGn_pos) (c := -s) (thresh := -s * (k n : ℝ) * (1 - θ n))
        (fun δ _ _ hδA ↦ by
          change α * renyiHillStat (tailRestrict U) n (k n) δ < 1 - θ n at hδA
          have hsk : 0 < s * (k n : ℝ) := mul_pos (div_pos hθn h1mθ_pos) hk_pos
          nlinarith [hδA, hsk])
        hH_unif
      rw [show -(-s * (k n : ℝ) * (1 - θ n)) = s * (k n : ℝ) * (1 - θ n) by ring,
        ← ENNReal.ofReal_pow hHval_pos.le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hch
      have hlog_ch : ENNReal.log (cond (Measure.pi fun _ : Fin n ↦ expMeasure 1) (G n) (Aset n)) ≤
          ((s * (k n : ℝ) * (1 - θ n) + ((k n - 1 : ℕ) : ℝ) * Real.log Hval : ℝ) : EReal) := by
        calc ENNReal.log (cond (Measure.pi fun _ : Fin n ↦ expMeasure 1) (G n) (Aset n))
            ≤ ENNReal.log (ENNReal.ofReal (Real.exp (s * (k n : ℝ) * (1 - θ n)) *
                Hval ^ (k n - 1))) := ENNReal.log_monotone hch
          _ = ((Real.log (Real.exp (s * (k n : ℝ) * (1 - θ n)) * Hval ^ (k n - 1)) : ℝ) : EReal) :=
              ENNReal.log_ofReal_of_pos (mul_pos (Real.exp_pos _) (pow_pos hHval_pos _))
          _ = ((s * (k n : ℝ) * (1 - θ n) + ((k n - 1 : ℕ) : ℝ) * Real.log Hval : ℝ) : EReal) := by
              rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hHval_pos _).ne',
                Real.log_exp, Real.log_pow]
      have hlog_Hval : Real.log Hval ≤
          Real.log (1 - θ n) +
            ((Real.exp (4 * α * (θ n) ^ (2 + κ / 2)) - 1) + 2 * Cκ * (θ n) ^ (5 / 2 : ℝ)) := by
        have hfac_pos : 0 < Real.exp (4 * α * (θ n) ^ (2 + κ / 2)) +
            2 * Cκ * (θ n) ^ (5 / 2 : ℝ) := by positivity
        dsimp only [Hval]
        rw [Real.log_mul h1mθ_pos.ne' hfac_pos.ne']
        linarith [Real.log_le_sub_one_of_pos hfac_pos]
      have hks : s * (k n : ℝ) * (1 - θ n) = (k n : ℝ) * θ n := by
        dsimp only [s]; field_simp [h1mθ_pos.ne']
      have hkm1_eq : ((k n - 1 : ℕ) : ℝ) = (k n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k n), Nat.cast_one]
      have hnum_le : s * (k n : ℝ) * (1 - θ n) + ((k n - 1 : ℕ) : ℝ) * Real.log Hval ≤
          ((k n : ℝ) - 1) * (-rateFun (θ n) +
            ((Real.exp (4 * α * (θ n) ^ (2 + κ / 2)) - 1) + 2 * Cκ * (θ n) ^ (5 / 2 : ℝ))) +
            θ n := by
        rw [hks, hkm1_eq, rateFun_def]
        have hkm1_nn : 0 ≤ (k n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ k n := by exact_mod_cast hk2
          linarith
        nlinarith [mul_le_mul_of_nonneg_left hlog_Hval hkm1_nn]
      exact (ereal_div_coe_le_coe' hlam_pos
        (hlog_ch.trans (EReal.coe_le_coe_iff.mpr hnum_le))).trans_lt
        (EReal.coe_lt_coe_iff.mpr hratio_lt)
  have hrenyi := limsup_log_div_le_neg_one_of_cond
    (P := fun n ↦ Measure.pi fun _ : Fin n ↦ expMeasure 1)
    (G := G) (A := Aset)
    (fun n ↦ measurableSet_le measurable_const (measurable_renyiOrderDec n (k n)))
    hlam hGc hcond_le
  refine (Filter.limsup_congr ?_).trans_le hrenyi
  filter_upwards [hk.eventually_le 1, hk.eventually_lt] with n hk1 hkn
  have hS_eq : {x : Fin n → ℝ | α * hillStatFin (k n) x < 1 - θ n} =
      {x : Fin n → ℝ | hillStatFin (k n) x ∈ Set.Iio ((1 - θ n) / α)} := by
    ext x; simp [lt_div_iff₀' hα]
  have hA_eq : Aset n =
      {δ : Fin n → ℝ | renyiHillStat (tailRestrict U) n (k n) δ ∈ Set.Iio ((1 - θ n) / α)} := by
    ext δ; simp [Aset, lt_div_iff₀' hα]
  rw [hS_eq, prob_rvLaw_hillStatFin_eq_renyi hU_mono hk1 hkn.le measurableSet_Iio, ← hA_eq]

/-! ### 2. Lower-Tail Lower Bound Helpers (Tilted Concentration) -/

private lemma lowerTail_tilted_pointwise {U A₀ : ℝ → ℝ} {α κ θ ε : ℝ} {n k : ℕ}
    {δ : Fin n → ℝ} (hα : 0 < α) (hκ0 : 0 < κ) (hε0 : 0 < ε) (hε1 : ε < 1) (hθ : 0 < θ)
    (hθ_quarter : θ < 1 / 4) (hθκ_sm : θ ^ (κ / 2) < ε / (4 * (α + α * κ + 1)))
    (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hU_pos : ∀ t > (1 : ℝ), 0 < U t)
    (hδ_pos : ∀ j : Fin n, 0 < δ j)
    (hEk_gt1 : 1 < Real.exp (renyiOrderDec n δ k))
    (hA₀_ne : A₀ (Real.exp (renyiOrderDec n δ k)) ≠ 0)
    (hA₀_le : |A₀ (Real.exp (renyiOrderDec n δ k))| ≤ astar A₀ (Real.exp (renyiOrderDec n δ k)))
    (hast_le : astar A₀ (Real.exp (renyiOrderDec n δ k)) ≤ θ ^ (1 + κ))
    (hhaan_u : ∀ y ≥ (0 : ℝ),
      |((U (Real.exp (renyiOrderDec n δ k) * Real.exp y) /
          U (Real.exp (renyiOrderDec n δ k)) - (Real.exp y) ^ (1 / α)) /
          A₀ (Real.exp (renyiOrderDec n δ k))) -
        (Real.exp y) ^ (1 / α) * secondOrderKernel 0 (Real.exp y)| ≤
        κ * (Real.exp y) ^ (1 / α + 0) * max ((Real.exp y) ^ (κ / 5)) ((Real.exp y) ^ (-(κ / 5))))
    (hS_lt : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k - 1), δ j) <
      ((k - 1 : ℕ) : ℝ) * (1 + (ε / 4) * θ))
    (hE_lt : (k : ℝ)⁻¹ * (∑ i : Fin (k - 1),
      Real.exp ((κ / 5) * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k))) <
      θ ^ (-(κ / 2))) :
    α * renyiHillStat (tailRestrict U) n k (scalePrefix n k (1 + -1 * (1 + ε) * θ) δ) <
      1 - θ := by
  let m : ℝ := 1 + -1 * (1 + ε) * θ
  have hm_pos : 0 < m := by
    have hε1_lt : (1 + ε) * θ < 1 / 2 := by nlinarith
    dsimp only [m]; linarith
  have hm_le1 : m ≤ 1 := by dsimp only [m]; nlinarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hδ'_pos : ∀ j : Fin n, 0 < scalePrefix n k m δ j := fun j ↦ by
    rw [scalePrefix_def]; split_ifs; exacts [mul_pos hm_pos (hδ_pos j), hδ_pos j]
  let S : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k - 1), δ j
  let Esum : ℝ := ∑ i : Fin (k - 1),
    Real.exp ((κ / 5) * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k))
  have hast_nn : 0 ≤ astar A₀ (Real.exp (renyiOrderDec n δ k)) := (abs_nonneg _).trans hA₀_le
  have hsum_bd : (k : ℝ) * (α * renyiHillStat (tailRestrict U) n k (scalePrefix n k m δ)) ≤
      (1 + α * θ ^ (1 + κ)) * (m * S) + α * κ * θ ^ (1 + κ) * Esum := by
    rw [mul_left_comm, renyiHillStat_eq_sum_diff hU_pos hk2 hkn hδ'_pos, Finset.mul_sum]
    have hterm_le : ∀ i : Fin (k - 1),
        α * Real.log (tailRestrict U (Real.exp (renyiOrderDec n (scalePrefix n k m δ) k +
            (renyiOrderDec n (scalePrefix n k m δ) (i.1 + 1) -
              renyiOrderDec n (scalePrefix n k m δ) k))) /
          tailRestrict U (Real.exp (renyiOrderDec n (scalePrefix n k m δ) k))) ≤
        (1 + α * θ ^ (1 + κ)) * (m * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k)) +
          α * κ * θ ^ (1 + κ) *
            Real.exp ((κ / 5) * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k)) := by
      intro i
      rw [renyiOrderDec_sub_scalePrefix (by omega) m δ, renyiOrderDec_scalePrefix_eq (by omega) m δ]
      set y : ℝ := renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k
      have hy_nn : 0 ≤ y :=
        sub_nonneg.mpr (renyiOrderDec_antitone (fun j ↦ (hδ_pos j).le) (by omega))
      have hmy_nn : 0 ≤ m * y := mul_nonneg hm_pos.le hy_nn
      have hEuy_gt1 : 1 < Real.exp (renyiOrderDec n δ k + m * y) :=
        hEk_gt1.trans_le (Real.exp_le_exp.mpr (by linarith))
      rw [tailRestrict_def, ite_eq_left_iff.mpr fun h ↦ (h hEuy_gt1).elim,
        tailRestrict_def, ite_eq_left_iff.mpr fun h ↦ (h hEk_gt1).elim, Real.exp_add]
      have hUrat_pos : 0 < U (Real.exp (renyiOrderDec n δ k) * Real.exp (m * y)) /
          U (Real.exp (renyiOrderDec n δ k)) :=
        div_pos (hU_pos _ (Real.exp_add _ _ ▸ hEuy_gt1)) (hU_pos _ hEk_gt1)
      have hup := lem_haan_soc_rewritten_upper hα hA₀_ne hκ0.le hmy_nn (by positivity)
        hUrat_pos hA₀_le (hhaan_u (m * y) hmy_nn)
      have hexp_le : Real.exp (κ / 5 * (m * y)) ≤ Real.exp ((κ / 5) * y) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hy_nn hm_le1)
          (by positivity))
      have h1 : α * Real.log (U (Real.exp (renyiOrderDec n δ k) * Real.exp (m * y)) /
            U (Real.exp (renyiOrderDec n δ k))) ≤
          m * y + α * (m * y) * astar A₀ (Real.exp (renyiOrderDec n δ k)) +
            α * κ * astar A₀ (Real.exp (renyiOrderDec n δ k)) * Real.exp (κ / 5 * (m * y)) := by
        linarith [hup.1, hup.2]
      have h2 : α * (m * y) * astar A₀ (Real.exp (renyiOrderDec n δ k)) ≤
          α * (m * y) * θ ^ (1 + κ) := by gcongr
      have h3 : α * κ * astar A₀ (Real.exp (renyiOrderDec n δ k)) * Real.exp (κ / 5 * (m * y)) ≤
          α * κ * θ ^ (1 + κ) * Real.exp ((κ / 5) * y) := by gcongr
      linarith
    have hsum_y : (∑ i : Fin (k - 1), (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k)) = S := by
      dsimp only [S]; rw [← sum_renyiOrderDec_sub_eq n k δ]
      refine Finset.sum_bij (fun i _ ↦ i.1 + 1) (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩, Finset.mem_univ _, by
          dsimp only; have := Finset.mem_Icc.mp hj; omega⟩)
        (fun _ _ ↦ rfl)
    calc ∑ i : Fin (k - 1), α * Real.log _
        ≤ ∑ i : Fin (k - 1), ((1 + α * θ ^ (1 + κ)) *
              (m * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k)) +
            α * κ * θ ^ (1 + κ) *
              Real.exp ((κ / 5) * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k))) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (1 + α * θ ^ (1 + κ)) * (m * S) + α * κ * θ ^ (1 + κ) * Esum := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
            hsum_y]
  have hS_div : S / (k : ℝ) ≤ 1 + (ε / 4) * θ := by
    have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    rw [div_le_iff₀ hk_pos]
    exact hS_lt.le.trans ((mul_le_mul_of_nonneg_right hkm1_le
      (by positivity : 0 ≤ 1 + (ε / 4) * θ)).trans_eq (mul_comm _ _))
  have hdiv : α * renyiHillStat (tailRestrict U) n k (scalePrefix n k m δ) ≤
      ((1 + α * θ ^ (1 + κ)) * (m * S) + α * κ * θ ^ (1 + κ) * Esum) / (k : ℝ) :=
    (le_div_iff₀ hk_pos).mpr (by rw [mul_comm]; exact hsum_bd)
  have hH_le : α * renyiHillStat (tailRestrict U) n k (scalePrefix n k m δ) ≤
      (1 + α * θ ^ (1 + κ)) * (m * (1 + (ε / 4) * θ)) + α * κ * θ ^ (1 + κ / 2) := by
    have h1 : ((1 + α * θ ^ (1 + κ)) * (m * S) + α * κ * θ ^ (1 + κ) * Esum) / (k : ℝ) =
        (1 + α * θ ^ (1 + κ)) * (m * (S / (k : ℝ))) + α * κ * θ ^ (1 + κ) * ((k : ℝ)⁻¹ * Esum) := by
      field_simp [hk_pos.ne']
    rw [h1] at hdiv
    refine hdiv.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS_div hm_pos.le) (by positivity)
    · calc α * κ * θ ^ (1 + κ) * ((k : ℝ)⁻¹ * Esum)
          ≤ α * κ * θ ^ (1 + κ) * θ ^ (-(κ / 2)) := by gcongr
        _ = α * κ * θ ^ (1 + κ / 2) := by rw [mul_assoc, ← Real.rpow_add hθ]; congr 2; ring
  have hθ1κ_eq : θ ^ (1 + κ / 2) = θ * θ ^ (κ / 2) := by rw [Real.rpow_add hθ, Real.rpow_one]
  have hθ1κ_le' : θ ^ (1 + κ) ≤ θ ^ (1 + κ / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hθ (hθ_quarter.le.trans (by norm_num)) (by linarith)
  have hsmall1 : (α + α * κ) * θ ^ (κ / 2) < ε / 4 := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (α + α * κ + 1))).mp hθκ_sm
    have h2 : (α + α * κ) * θ ^ (κ / 2) < (α + α * κ + 1) * θ ^ (κ / 2) := by
      have hp : 0 < θ ^ (κ / 2) := Real.rpow_pos_of_pos hθ (κ / 2); linarith
    linarith
  have hfac : m * (1 + (ε / 4) * θ) ≤ 1 := by
    have h1 : 0 ≤ (1 + ε) * (ε / 4) * θ ^ 2 := by positivity
    have h2 : 0 ≤ (1 + 3 * ε / 4) * θ := by positivity
    have heq : m * (1 + (ε / 4) * θ) =
        1 - (1 + 3 * ε / 4) * θ - (1 + ε) * (ε / 4) * θ ^ 2 := by
      dsimp only [m]; ring
    linarith
  have hstep : (1 + α * θ ^ (1 + κ)) * (m * (1 + (ε / 4) * θ)) + α * κ * θ ^ (1 + κ / 2) ≤
      m * (1 + (ε / 4) * θ) + (α + α * κ) * θ ^ (1 + κ / 2) := by
    have h1 : α * θ ^ (1 + κ) * (m * (1 + (ε / 4) * θ)) ≤ α * θ ^ (1 + κ / 2) :=
      (mul_le_of_le_one_right (by positivity) hfac).trans (by gcongr)
    linarith
  have hlt2 : (α + α * κ) * θ ^ (1 + κ / 2) < (ε / 4) * θ := by
    rw [hθ1κ_eq,
      show (α + α * κ) * (θ * θ ^ (κ / 2)) = ((α + α * κ) * θ ^ (κ / 2)) * θ by ring]
    exact mul_lt_mul_of_pos_right hsmall1 hθ
  have hlt3 : m * (1 + (ε / 4) * θ) < 1 - (1 + ε / 2) * θ := by
    have h1 : 0 < (1 + ε) * (ε / 4) * θ ^ 2 := by positivity
    have h2 : 0 < (ε / 4) * θ := by positivity
    have heq : m * (1 + (ε / 4) * θ) =
        1 - (1 + 3 * ε / 4) * θ - (1 + ε) * (ε / 4) * θ ^ 2 := by
      dsimp only [m]; ring
    linarith
  have hε4θ : 0 < (ε / 4) * θ := by positivity
  linarith

private lemma exp_diff_sum_markov_tendsto_zero {k : ℕ → ℕ} {θ : ℕ → ℝ} {κ : ℝ}
    (hk : IsIntermediateSeq k) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_zero : Tendsto θ atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ expMeasure 1)
        {δ : Fin n → ℝ | (θ n) ^ (-(κ / 2)) ≤
          (k n : ℝ)⁻¹ * ∑ i : Fin (k n - 1),
            Real.exp ((κ / 5) * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ (k n)))})
      atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hκ5 : κ / 5 < 1 := by linarith
  have h_pow_κ : Tendsto (fun n ↦ (θ n) ^ (κ / 2)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℝ ↦ z ^ (κ / 2)) 0 :=
      continuousAt_id.rpow_const (Or.inr (half_pos hκ0).le)
    simpa [Real.zero_rpow (half_pos hκ0).ne', Function.comp_def] using hc.tendsto.comp hθ_zero
  have hbd_lim : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((1 - κ / 5)⁻¹ * (θ n) ^ (κ / 2))) atTop (𝓝 0) := by
    simpa [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h_pow_κ.const_mul (1 - κ / 5)⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd_lim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hk.eventually_le 2, hk.eventually_lt, hθ_pos] with n hk2 hkn hθn
  let μE : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
  let Esum : (Fin n → ℝ) → ℝ := fun δ ↦
    ∑ i : Fin (k n - 1),
      Real.exp ((κ / 5) * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ (k n)))
  have hEsum_meas : Measurable (fun δ : Fin n → ℝ ↦ ENNReal.ofReal ((k n : ℝ)⁻¹ * Esum δ)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      Real.measurable_exp.comp (measurable_const.mul
        ((measurable_renyiOrderDec n (i.1 + 1)).sub (measurable_renyiOrderDec n (k n))))))
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μE) hEsum_meas.aemeasurable
    (ENNReal.ofReal ((θ n) ^ (-(κ / 2))))
  have hset_eq : {δ : Fin n → ℝ | ENNReal.ofReal ((θ n) ^ (-(κ / 2))) ≤
      ENNReal.ofReal ((k n : ℝ)⁻¹ * Esum δ)} =
      {δ : Fin n → ℝ | (θ n) ^ (-(κ / 2)) ≤ (k n : ℝ)⁻¹ * Esum δ} := by
    ext δ; simp only [Set.mem_ofPred_eq]
    have hnn : 0 ≤ (k n : ℝ)⁻¹ * Esum δ :=
      mul_nonneg (inv_nonneg.mpr hk_pos.le) (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    exact ENNReal.ofReal_le_ofReal_iff hnn
  rw [hset_eq] at hmarkov
  have hlint : ∫⁻ δ, ENNReal.ofReal ((k n : ℝ)⁻¹ * Esum δ) ∂μE ≤
      ENNReal.ofReal ((1 - κ / 5)⁻¹) := by
    let Y : (Fin n → ℝ) → (Fin (k n - 1) → ℝ) := fun δ i ↦
      renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ (k n)
    have hY_meas : Measurable Y := measurable_pi_iff.mpr fun i ↦
      (measurable_renyiOrderDec n (i.1 + 1)).sub (measurable_renyiOrderDec n (k n))
    let F : (Fin (k n - 1) → ℝ) → ℝ≥0∞ := fun y ↦
      ENNReal.ofReal ((k n : ℝ)⁻¹ * ∑ i : Fin (k n - 1), Real.exp ((κ / 5) * y i))
    have hF_meas : Measurable F := ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦
        Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply i))))
    have hdec_meas : Measurable fun z : Fin (k n - 1) → ℝ ↦ fun i : Fin (k n - 1) ↦
        decOrderStatFin z (i.1 + 1) :=
      measurable_pi_iff.mpr fun i ↦ measurable_decOrderStatFin (k n - 1) (i.1 + 1)
    have hlaw := (hasLaw_renyiDiff_sub_orderStats n (k n) (by omega) hkn.le).map_eq
    have heq_map : ∫⁻ δ, ENNReal.ofReal ((k n : ℝ)⁻¹ * Esum δ) ∂μE =
        ∫⁻ z, F z ∂(Measure.pi fun _ : Fin (k n - 1) ↦ expMeasure 1) := by
      rw [show (fun δ ↦ ENNReal.ofReal ((k n : ℝ)⁻¹ * Esum δ)) = fun δ ↦ F (Y δ) from rfl,
        ← lintegral_map hF_meas hY_meas, hlaw, lintegral_map hF_meas hdec_meas]
      congr 1; funext z; dsimp only [F]
      rw [sum_comp_decOrderStatFin_eq_sum z (fun t ↦ Real.exp ((κ / 5) * t))]
    rw [heq_map]
    have hF_eq : ∀ z : Fin (k n - 1) → ℝ,
        F z = ENNReal.ofReal (k n : ℝ)⁻¹ *
          ∑ i : Fin (k n - 1), ENNReal.ofReal (Real.exp ((κ / 5) * z i)) := fun z ↦ by
      dsimp only [F]
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hk_pos.le),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
    simp_rw [hF_eq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ fun i _ ↦ (by fun_prop :
        Measurable fun z : Fin (k n - 1) → ℝ ↦ ENNReal.ofReal (Real.exp ((κ / 5) * z i)))]
    have hterm : ∀ i : Fin (k n - 1),
        ∫⁻ z, ENNReal.ofReal (Real.exp ((κ / 5) * z i))
          ∂(Measure.pi fun _ : Fin (k n - 1) ↦ expMeasure 1) =
        ENNReal.ofReal ((1 - κ / 5)⁻¹) := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin (k n - 1) ↦ expMeasure 1) i
      change ∫⁻ a, ENNReal.ofReal (Real.exp ((κ / 5) * Function.eval i a))
          ∂(Measure.pi fun _ : Fin (k n - 1) ↦ expMeasure 1) = _
      rw [hmp.lintegral_comp (by fun_prop :
        Measurable fun y : ℝ ↦ ENNReal.ofReal (Real.exp ((κ / 5) * y)))]
      have hint : Integrable (fun y : ℝ ↦ Real.exp ((κ / 5) * y)) (expMeasure 1) :=
        (integrable_exp_mul_expMeasure_iff one_pos).mpr hκ5
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      have hm := mgf_id_expMeasure one_pos hκ5
      rw [mgf] at hm; simp only [id_eq, one_div] at hm; rw [hm]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hk_pos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hkm1_le : ((k n - 1 : ℕ) : ℝ) ≤ k n := by exact_mod_cast Nat.sub_le (k n) 1
    have hrat : (k n : ℝ)⁻¹ * ((k n - 1 : ℕ) : ℝ) ≤ 1 := by
      rw [← div_eq_inv_mul]; exact (div_le_one hk_pos).mpr hkm1_le
    calc (k n : ℝ)⁻¹ * (((k n - 1 : ℕ) : ℝ) * (1 - κ / 5)⁻¹)
        = ((k n : ℝ)⁻¹ * ((k n - 1 : ℕ) : ℝ)) * (1 - κ / 5)⁻¹ := by ring
      _ ≤ 1 * (1 - κ / 5)⁻¹ := mul_le_mul_of_nonneg_right hrat (by positivity)
      _ = (1 - κ / 5)⁻¹ := one_mul _
  have hmul := mul_le_mul_right (hmarkov.trans hlint) (ENNReal.ofReal ((θ n) ^ (κ / 2)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hθn.le _),
    ← Real.rpow_add hθn, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hθn.le _), mul_comm] at hmul
  exact hmul

private lemma lowerTail_lower_bound {U A : ℝ → ℝ} {α κ : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ}
    (hsoc : SatisfiesSecondOrderCond U α A 0) (hk : IsIntermediateSeq k)
    (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hθ_A : Tendsto
      (fun n : ℕ ↦ (sSup ((fun t' ↦ |A t'|) '' Set.Ici ((n : ℝ) / (k n : ℝ)))) ^ ((1 + κ)⁻¹) /
        θ n)
      atTop (𝓝 0)) :
    (-1 : EReal) ≤ Filter.liminf (fun n : ℕ ↦
      ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | α * hillStatFin (k n) x < 1 - θ n}) /
      ((((k n : ℝ) * (θ n) ^ 2 / 2 : ℝ) : EReal))) atTop := by
  obtain ⟨hα, _, hU_pos, hU_mono, _, hA_zero, _⟩ := satisfiesSecondOrderCond_def U α A 0 ▸ hsoc
  obtain ⟨A₀, hA₀_meas, hA₀_eq, hA₀_srv, hA₀_zero, _, hA₀_rv, h_haan⟩ :=
    exists_secondOrderAux_haan hsoc
  obtain ⟨t₀, _, hbound⟩ := h_haan κ hκ0 (κ / 5) (by positivity)
  obtain ⟨T_nz, hT_nz⟩ := eventually_atTop.mp hA₀_srv.eventually_ne_zero
  obtain ⟨T_le, hT_le⟩ := eventually_atTop.mp (abs_le_astar_eventually hA₀_zero)
  obtain ⟨T_ant, hT_ant⟩ := astar_antitone_eventually hA₀_zero
  let T₀ : ℝ := max (max t₀ T_nz) (max (max T_le T_ant) 2)
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le two_pos ((le_max_right _ _).trans (le_max_right _ _))
  have hT₀_gt1 : 1 < T₀ := lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans (le_max_right _ _))
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let lam : ℕ → ℝ := fun n ↦ (k n : ℝ) * (θ n) ^ 2 / 2
  have hlam : Tendsto lam atTop atTop := hθ_sqrt.atTop_div_const two_pos
  let e₁ : ℕ → ℝ := fun n ↦ max (Real.log T₀) (Real.log ((n : ℝ) / (k n : ℝ)) - 1)
  let G₁ : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦ {δ | e₁ n ≤ renyiOrderDec n δ (k n)}
  have hG₁_meas : ∀ n, MeasurableSet (G₁ n) := fun n ↦
    measurableSet_le measurable_const (measurable_renyiOrderDec n (k n))
  have hG₁_compl : Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ expMeasure 1) (G₁ n)ᶜ) atTop (𝓝 0) :=
    tendsto_prob_compl_zero_of_one hG₁_meas
      (tendsto_measure_one_of_compl_ld (P := fun n ↦ Measure.pi fun _ : Fin n ↦ expMeasure 1)
        hG₁_meas hlam (liminf_renyiOrderDec_lt_gt_one (T₀ := T₀) hk one_pos hθ_zero hθ_sqrt)).1
  have hast_o := astar_comp_div_rpow_tendsto_zero hk hκ0 (Real.exp_pos (-1))
    (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))
    hA₀_meas hA₀_eq hA₀_rv hA₀_zero hA_zero hθ_pos hθ_A
  let Aset : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦
    {δ | α * renyiHillStat (tailRestrict U) n (k n) δ < 1 - θ n}
  have hA_meas : ∀ n, MeasurableSet (Aset n) := fun n ↦
    measurableSet_lt (measurable_const.mul
      (measurable_renyiHillStat (measurable_tailRestrict hU_mono) n (k n))) measurable_const
  have h_pow_κ : Tendsto (fun n ↦ (θ n) ^ (κ / 2)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℝ ↦ z ^ (κ / 2)) 0 :=
      continuousAt_id.rpow_const (Or.inr (half_pos hκ0).le)
    simpa [Real.zero_rpow (half_pos hκ0).ne', Function.comp_def] using hc.tendsto.comp hθ_zero
  have hrenyi : (-1 : EReal) ≤ Filter.liminf (fun n : ℕ ↦
      ENNReal.log ((Measure.pi fun _ : Fin n ↦ expMeasure 1) (Aset n)) /
        ((lam n : ℝ) : EReal)) atTop := by
    refine liminf_log_div_ge_neg_one_of_tilting (Or.inr rfl) hk hθ_pos hθ_zero hθ_sqrt hA_meas ?_
    intro ε ⟨hε0, hε1⟩
    let B₁ : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦
      {δ | ((k n - 1 : ℕ) : ℝ) * ((ε / 4) * θ n) ≤
        |(∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k n - 1), δ j) -
          ((k n - 1 : ℕ) : ℝ)|}
    let B₂ : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦
      {δ | (θ n) ^ (-(κ / 2)) ≤ (k n : ℝ)⁻¹ * ∑ i : Fin (k n - 1),
        Real.exp ((κ / 5) * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ (k n)))}
    have hsum_zero : Tendsto (fun n : ℕ ↦
        (Measure.pi fun _ : Fin n ↦ expMeasure 1) (G₁ n)ᶜ +
          (Measure.pi fun _ : Fin n ↦ expMeasure 1) (B₁ n) +
          (Measure.pi fun _ : Fin n ↦ expMeasure 1) (B₂ n)) atTop (𝓝 0) := by
      simpa using (hG₁_compl.add
        (chebyshev_prefix_sum_tendsto_zero hk (by positivity) hθ_pos hθ_sqrt)).add
        (exp_diff_sum_markov_tendsto_zero hk hκ0 hκ1 hθ_pos hθ_zero)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hk.eventually_le 2, hk.eventually_lt, hθ_pos,
      hθ_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      h_pow_κ.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / (4 * (α + α * κ + 1)))),
      hast_o.eventually (Iio_mem_nhds one_pos),
      (hk.tendsto_div_atTop.const_mul_atTop (Real.exp_pos (-1))).eventually
        (eventually_ge_atTop T₀)] with
      n hk2 hkn hθn hθ_sm hθκ_sm hast_lt hnk_T₀
    let μE : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
    let m : ℝ := 1 + -1 * (1 + ε) * θ n
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
    have hsub : (scalePrefix n (k n) m ⁻¹' Aset n)ᶜ ⊆
        {δ : Fin n → ℝ | ¬ ∀ j : Fin n, 0 < δ j} ∪ (G₁ n)ᶜ ∪ B₁ n ∪ B₂ n := by
      intro δ hδ
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_ofPred_eq] at hnot
      rcases hnot with ⟨⟨⟨hδ_pos, hδG₁⟩, hδB₁⟩, hδB₂⟩
      have hu_T₀ : T₀ ≤ Real.exp (renyiOrderDec n δ (k n)) :=
        (Real.log_le_iff_le_exp hT₀_pos).mp ((le_max_left _ _).trans hδG₁)
      have hu_nk : Real.exp (-1) * ((n : ℝ) / (k n : ℝ)) ≤ Real.exp (renyiOrderDec n δ (k n)) := by
        have h1 : Real.log ((n : ℝ) / (k n : ℝ)) - 1 ≤ renyiOrderDec n δ (k n) :=
          (le_max_right _ _).trans hδG₁
        have h2 : Real.exp (-1 + Real.log ((n : ℝ) / (k n : ℝ))) ≤
            Real.exp (renyiOrderDec n δ (k n)) := Real.exp_le_exp.mpr (by linarith)
        rwa [Real.exp_add, Real.exp_log (div_pos (Nat.cast_pos.mpr (by omega)) hk_pos)] at h2
      have hS_lt : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k n - 1), δ j) <
          ((k n - 1 : ℕ) : ℝ) * (1 + (ε / 4) * θ n) := by
        have h1 : |(∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k n - 1), δ j) -
            ((k n - 1 : ℕ) : ℝ)| < ((k n - 1 : ℕ) : ℝ) * ((ε / 4) * θ n) := lt_of_not_ge hδB₁
        linarith [(abs_lt.mp h1).2]
      exact hδ (lowerTail_tilted_pointwise hα hκ0 hε0 hε1 hθn hθ_sm hθκ_sm
        hk2 hkn.le hU_pos hδ_pos (hT₀_gt1.trans_le hu_T₀)
        (hT_nz _ (((le_max_right _ _).trans (le_max_left _ _)).trans hu_T₀))
        (hT_le _ (((le_max_left _ _).trans ((le_max_left _ _).trans
          (le_max_right _ _))).trans hu_T₀))
        ((hT_ant _ (((le_max_right _ _).trans ((le_max_left _ _).trans
          (le_max_right _ _))).trans hnk_T₀) _ hu_nk).trans
          (((div_lt_one (Real.rpow_pos_of_pos hθn (1 + κ))).mp hast_lt).le))
        (fun y hy0 ↦ hbound (Real.exp (renyiOrderDec n δ (k n)))
          (((le_max_left _ _).trans (le_max_left _ _)).trans hu_T₀) (Real.exp y) (Real.exp_pos y)
          ((((le_max_left _ _).trans (le_max_left _ _)).trans hu_T₀).trans
            (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp hy0))))
        hS_lt (lt_of_not_ge hδB₂))
    have hnull : μE {δ : Fin n → ℝ | ¬ ∀ j : Fin n, 0 < δ j} = 0 :=
      ae_iff.mp (ae_pos_pi_expMeasure_rho0 n)
    calc μE (scalePrefix n (k n) m ⁻¹' Aset n)ᶜ
        ≤ μE ({δ : Fin n → ℝ | ¬ ∀ j : Fin n, 0 < δ j} ∪ (G₁ n)ᶜ ∪ B₁ n ∪ B₂ n) :=
          measure_mono hsub
      _ ≤ μE {δ : Fin n → ℝ | ¬ ∀ j : Fin n, 0 < δ j} + μE (G₁ n)ᶜ + μE (B₁ n) + μE (B₂ n) := by
          calc _ ≤ μE ({δ : Fin n → ℝ | ¬ ∀ j : Fin n, 0 < δ j} ∪ (G₁ n)ᶜ ∪ B₁ n) + μE (B₂ n) :=
                measure_union_le _ _
            _ ≤ (μE ({δ : Fin n → ℝ | ¬ ∀ j : Fin n, 0 < δ j} ∪ (G₁ n)ᶜ) + μE (B₁ n)) +
                  μE (B₂ n) := add_le_add_left (measure_union_le _ _) _
            _ ≤ _ := add_le_add_left (add_le_add_left (measure_union_le _ _) _) _
      _ = μE (G₁ n)ᶜ + μE (B₁ n) + μE (B₂ n) := by rw [hnull, zero_add]
  refine hrenyi.trans_eq (Filter.liminf_congr ?_)
  filter_upwards [hk.eventually_le 1, hk.eventually_lt] with n hk1 hkn
  have hS_eq : {x : Fin n → ℝ | α * hillStatFin (k n) x < 1 - θ n} =
      {x : Fin n → ℝ | hillStatFin (k n) x ∈ Set.Iio ((1 - θ n) / α)} := by
    ext x; simp [lt_div_iff₀' hα]
  have hA_eq : Aset n =
      {δ : Fin n → ℝ | renyiHillStat (tailRestrict U) n (k n) δ ∈ Set.Iio ((1 - θ n) / α)} := by
    ext δ; simp [Aset, lt_div_iff₀' hα]
  rw [hS_eq, prob_rvLaw_hillStatFin_eq_renyi hU_mono hk1 hkn.le measurableSet_Iio, ← hA_eq]

/-! ### 3. Main Lower-Tail Theorem (`thm:hill-rho0`) -/

/-- Lower-tail moderate deviations for the Hill estimator under the second-order condition with
$\rho = 0$ (`\label{thm:hill-rho0}`). -/
theorem thm_hill_rho0_lowerTail {U A : ℝ → ℝ} {α κ : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ}
    (hsoc : SatisfiesSecondOrderCond U α A 0) (hk : IsIntermediateSeq k)
    (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hθ_A : Tendsto
      (fun n : ℕ ↦ (sSup ((fun t' ↦ |A t'|) '' Set.Ici ((n : ℝ) / (k n : ℝ)))) ^ ((1 + κ)⁻¹) /
        θ n)
      atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
          {x : Fin n → ℝ | α * hillStatFin (k n) x < 1 - θ n})) /
        ((((k n : ℝ) * (θ n) ^ 2 / 2 : ℝ) : EReal)))
      atTop (𝓝 (1 : EReal)) :=
  tendsto_neg_log_div_of_bounds (hθ_sqrt.atTop_div_const two_pos)
    (lowerTail_upper_bound hsoc hk hκ0 hθ_pos hθ_zero hθ_sqrt hθ_A)
    (lowerTail_lower_bound hsoc hk hκ0 hκ1 hθ_pos hθ_zero hθ_sqrt hθ_A)

end Papers.arxiv_2609_31127
