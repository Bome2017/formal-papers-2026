module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Peter Quawas, Miroslav Krstic,
   Yuanyuan Shi, "Sampling-Horizon Neural Operator Predictors for Nonlinear Control under
   Delayed Inputs", arXiv:2603.29119 (v1), https://arxiv.org/abs/2603.29119. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29119.Basic

import PaperLib.Analysis.ODE.BihariOsgood
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# ISS-Lyapunov Implication, GAS Specialization, and Two-Half-Interval Comparison

Input-to-state stability (ISS) Lyapunov sufficiency, unperturbed global asymptotic stability
specialization, and the two-half-interval ISS comparison estimate for exponentially decaying
actuator/prediction disturbances in `arXiv:2603.29119v1` (*"Sampling-Horizon Neural Operator
Predictors for Nonlinear Control under Delayed Inputs"*, Luke Bhan, Peter Quawas, Miroslav
Krstic, Yuanyuan Shi, 2026).

## Main declarations

- `Papers.arxiv_2603_29119.isISSClosedLoop_of_isISSLyapunov`: Sontag-type integral comparison
  construction proving that a `C^1` ISS-Lyapunov function (`IsISSLyapunov`) implies closed-loop
  ISS (`IsISSClosedLoop`).
- `Papers.arxiv_2603_29119.isGASFeedback_of_isISSClosedLoop`: specialization of
  `IsISSClosedLoop` to zero disturbance (`IsGASFeedback`) when `κ 0 = 0`.
- `Papers.arxiv_2603_29119.exists_iss_exp_decay_bound`: two-half-interval ISS comparison lemma
  splitting `[0, t]` into `[0, t / 2]` and `[t / 2, t]` to convert a disturbance bound
  `‖ω s‖ ≤ d₀ * exp (c * (D - s)) + E` into `β_X (‖X 0‖ + d₀) t + α_X E`.

## Source correspondence

- `main.tex`, Section 2 (Assumptions 3–4) and Appendix B
  (`\label{appendix:main-result-proof}`, Part (b), Eqs. (24)–(28)).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2603_29119

local notation "State" n:max => EuclideanSpace ℝ (Fin n)
local notation "Input" m:max => EuclideanSpace ℝ (Fin m)

section ISSComparison

variable {n m : ℕ}

/-- An ISS-Lyapunov function implies closed-loop input-to-state stability (`IsISSClosedLoop`)
under the system's local Lipschitz and feedback regularity assumptions. -/
theorem isISSClosedLoop_of_isISSLyapunov
    {f : State n → Input m → State n} {κ : State n → Input m}
    (hf : LocallyLipschitzProd f) (hκ : ContDiff ℝ 1 κ)
    (hlyap : IsISSLyapunov f κ) : IsISSClosedLoop f κ := by
  classical
  obtain ⟨V, α₁, α₂, α₃, α₄, hV, hα₁, hα₂, hα₃, hα₄, hV_bnd, hV_dot⟩ := hlyap
  let α₁_inv := classKInfInv α₁ hα₁
  let α₂_inv := classKInfInv α₂ hα₂
  have hα₁_inv : ODE.IsClassKInf α₁_inv := isClassKInf_classKInfInv hα₁
  have hα₂_inv : ODE.IsClassKInf α₂_inv := isClassKInf_classKInfInv hα₂
  let c₀ : ℝ := min 1 ((1 / 2) * α₃ (α₂_inv 1))
  have hc₀_pos : 0 < c₀ :=
    lt_min zero_lt_one (mul_pos (by norm_num) (hα₃.isClassK.pos (classKInfInv_pos hα₂ zero_lt_one)))
  let ρ : ℝ → ℝ := fun v ↦ min ((1 / 2) * α₃ (α₂_inv v)) (c₀ * v)
  have hρ_cont : ContinuousOn ρ (Set.Ici 0) :=
    ContinuousOn.inf
      ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Set.Ici 0)).mul
        (hα₃.isClassK.continuousOn.comp hα₂_inv.isClassK.continuousOn
          fun v _ ↦ classKInfInv_nonneg hα₂ v))
      ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ c₀) (Set.Ici 0)).mul continuousOn_id)
  have hρ_zero : ρ 0 = 0 := by simp [ρ, α₂_inv, hα₃.isClassK.map_zero]
  have hρ_strict : StrictMonoOn ρ (Set.Ici 0) := by
    intro v₁ hv₁ v₂ hv₂ hlt
    exact min_lt_min
      (mul_lt_mul_of_pos_left (hα₃.isClassK.strictMonoOn (classKInfInv_nonneg hα₂ v₁)
        (classKInfInv_nonneg hα₂ v₂) (hα₂_inv.isClassK.strictMonoOn hv₁ hv₂ hlt)) (by norm_num))
      (mul_lt_mul_of_pos_left hlt hc₀_pos)
  have hρ_tendsto : Tendsto ρ atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨B₁, hB₁⟩ := Filter.tendsto_atTop_atTop.mp ((hα₃.comp hα₂_inv).tendsto_atTop) (2 * b)
    obtain ⟨B₂, hB₂⟩ := Filter.tendsto_atTop_atTop.mp
      (Filter.Tendsto.const_mul_atTop hc₀_pos tendsto_id) b
    refine ⟨max B₁ B₂, fun v hv ↦ le_min ?_ (hB₂ v ((le_max_right B₁ B₂).trans hv))⟩
    have h1 := hB₁ v ((le_max_left B₁ B₂).trans hv)
    dsimp only [Function.comp_apply] at h1; linarith
  have hρ_kinf : ODE.IsClassKInf ρ := ⟨⟨hρ_cont, hρ_zero, hρ_strict⟩, hρ_tendsto⟩
  have hρ_pos : ∀ v > 0, 0 < ρ v := fun v hv ↦ hρ_kinf.isClassK.pos hv
  have hρ_Ioi : ContinuousOn ρ (Set.Ioi 0) := hρ_cont.mono Set.Ioi_subset_Ici_self
  let F : ℝ → ℝ := ODE.bihariPrimitive ρ 1
  have hF_deriv : ∀ v > 0, HasDerivAt F (ρ v)⁻¹ v :=
    fun v hv ↦ ODE.hasDerivAt_bihariPrimitive zero_lt_one hv hρ_Ioi hρ_pos
  have hF_strict : StrictMonoOn F (Set.Ioi 0) :=
    ODE.strictMonoOn_bihariPrimitive zero_lt_one hρ_Ioi hρ_pos
  have hF_contDiff : ContDiffOn ℝ 1 F (Set.Ioi 0) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
    exact ⟨fun v hv ↦ (hF_deriv v hv).differentiableAt.differentiableWithinAt,
      (hρ_Ioi.inv₀ fun v hv ↦ (hρ_pos v hv).ne').congr fun v hv ↦
        (hF_deriv v hv).hasDerivWithinAt.derivWithin (isOpen_Ioi.uniqueDiffOn v hv)⟩
  have hF_log_cmp : ∀ {a b : ℝ}, 0 < a → a ≤ b → c₀⁻¹ * (Real.log b - Real.log a) ≤ F b - F a := by
    intro a b ha hab
    have hint1 : IntervalIntegrable (fun σ ↦ c₀⁻¹ * σ⁻¹) volume a b :=
      (continuousOn_const.mul (continuousOn_inv₀.mono fun σ hσ ↦
        (ha.trans_le (Set.mem_Icc.mp hσ).1).ne')).intervalIntegrable_of_Icc hab
    have hint2 : IntervalIntegrable (fun σ ↦ (ρ σ)⁻¹) volume a b :=
      ((hρ_Ioi.mono fun σ hσ ↦ ha.trans_le (Set.mem_Icc.mp hσ).1).inv₀ fun σ hσ ↦
        (hρ_pos σ (ha.trans_le (Set.mem_Icc.mp hσ).1)).ne').intervalIntegrable_of_Icc hab
    have hmono := intervalIntegral.integral_mono_on hab hint1 hint2 fun σ hσ ↦ by
      have hσ_pos : 0 < σ := ha.trans_le hσ.1
      rw [← mul_inv]
      exact (inv_le_inv₀ (mul_pos hc₀_pos hσ_pos) (hρ_pos σ hσ_pos)).mpr (min_le_right _ _)
    have hlog : (∫ σ in a..b, c₀⁻¹ * σ⁻¹) = c₀⁻¹ * (Real.log b - Real.log a) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans_le hab),
        Real.log_div (ha.trans_le hab).ne' ha.ne']
    have hadj : F b - F a = ∫ σ in a..b, (ρ σ)⁻¹ := by
      linarith [ODE.bihariPrimitive_add_adjacent hρ_Ioi hρ_pos zero_lt_one ha (ha.trans_le hab),
        ODE.bihariPrimitive_def ρ a b]
    linarith
  have hF1 : F 1 = 0 := ODE.bihariPrimitive_self ρ 1
  have hF_atTop : Tendsto F atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun v ↦ c₀⁻¹ * Real.log v) ?_
      (Filter.Tendsto.const_mul_atTop (inv_pos.mpr hc₀_pos) Real.tendsto_log_atTop)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
    have h := hF_log_cmp zero_lt_one hv
    rwa [Real.log_one, sub_zero, hF1, sub_zero] at h
  have hF_atBot : Tendsto F (𝓝[>] 0) atBot := by
    refine tendsto_atBot_mono' (𝓝[>] 0) ?_
      (Filter.Tendsto.const_mul_atBot (inv_pos.mpr hc₀_pos) Real.tendsto_log_nhdsGT_zero)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
    have h := hF_log_cmp hv.1 hv.2.le
    rw [Real.log_one, zero_sub, hF1, zero_sub] at h; linarith
  have hF_surj : ∀ y : ℝ, ∃ v > 0, F v = y := by
    intro y
    obtain ⟨a, ha_pos, ha_le⟩ : ∃ a > 0, F a ≤ y := by
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.mem_nhdsWithin_iff.mp (hF_atBot (Iio_mem_atBot y))
      let a : ℝ := min (δ / 2) (1 / 2)
      have ha_pos : 0 < a := lt_min (by positivity) (by norm_num)
      refine ⟨a, ha_pos, (hδ_lt ⟨?_, ha_pos⟩).le⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha_pos]
      exact (min_le_left _ _).trans_lt (by linarith)
    obtain ⟨B, hB⟩ := Filter.tendsto_atTop_atTop.mp hF_atTop y
    obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc
      ((by linarith : a ≤ a + 1).trans (le_max_right B (a + 1)))
      (hF_contDiff.continuousOn.mono fun v hv ↦ ha_pos.trans_le hv.1)
      ⟨ha_le, hB (max B (a + 1)) (le_max_left B (a + 1))⟩
    exact ⟨v, ha_pos.trans_le hv_mem.1, hv_eq⟩
  let F_inv : ℝ → ℝ := fun y ↦ Classical.choose (hF_surj y)
  have hFinv_pos : ∀ y, 0 < F_inv y := fun y ↦ (Classical.choose_spec (hF_surj y)).1
  have hF_Finv : ∀ y, F (F_inv y) = y := fun y ↦ (Classical.choose_spec (hF_surj y)).2
  have hFinv_F : ∀ {v : ℝ}, 0 < v → F_inv (F v) = v := fun {v} hv ↦
    hF_strict.injOn (hFinv_pos (F v)) hv (hF_Finv (F v))
  have hFinv_strict : StrictMono F_inv := fun y₁ y₂ hlt ↦
    (hF_strict.lt_iff_lt (hFinv_pos y₁) (hFinv_pos y₂)).mp (by rwa [hF_Finv, hF_Finv])
  have hFinv_cont : Continuous F_inv := by
    rw [continuous_iff_continuousAt]; intro y
    refine StrictMonoOn.continuousAt_of_image_mem_nhds
      (hFinv_strict.strictMonoOn (s := Set.univ)) Filter.univ_mem ?_
    have himg : F_inv '' Set.univ = Set.Ioi 0 := by
      ext v; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
      exact ⟨fun ⟨y', hy'⟩ ↦ hy' ▸ hFinv_pos y', fun hv ↦ ⟨F v, hFinv_F hv⟩⟩
    rw [himg]; exact Ioi_mem_nhds (hFinv_pos y)
  have hFinv_atBot : Tendsto F_inv atBot (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun y ↦ ha.trans (hFinv_pos y), ?_⟩
    intro b hb
    let v₀ : ℝ := min (b / 2) 1
    have hv₀_pos : 0 < v₀ := lt_min (by positivity) zero_lt_one
    filter_upwards [eventually_lt_atBot (F v₀)] with y hy
    have hle : F_inv y ≤ v₀ := by rw [← hFinv_F hv₀_pos]; exact hFinv_strict.monotone hy.le
    exact hle.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  let μ : ℝ → ℝ → ℝ := fun v t ↦ if v ≤ 0 then 0 else F_inv (F v - t)
  have hμ0 : ∀ t, μ 0 t = 0 := fun t ↦ ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
  have hμ_pos : ∀ {v t : ℝ}, 0 < v → μ v t = F_inv (F v - t) :=
    fun {v _} hv ↦ ite_eq_right_iff.mpr fun h ↦ absurd hv (not_lt.mpr h)
  have hμ_kl : ODE.IsClassKL μ := by
    refine ⟨fun t _ ↦ ⟨?_, hμ0 t, ?_⟩, fun v hv ↦ ⟨?_, ?_⟩⟩
    · intro v hv
      rcases hv.eq_or_lt with rfl | hv_pos
      · rw [ContinuousWithinAt, hμ0 t]
        have hgt : Tendsto (fun w ↦ μ w t) (𝓝[>] 0) (𝓝 0) := by
          refine (hFinv_atBot.comp
            (tendsto_atBot_add_const_right (𝓝[>] (0 : ℝ)) (-t) hF_atBot)).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
          dsimp only [Function.comp_apply]; rw [hμ_pos hw, sub_eq_add_neg]
        have hunion : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by
          ext x; simp [le_iff_eq_or_lt, eq_comm]
        rw [hunion, nhdsWithin_union, nhdsWithin_singleton, tendsto_sup]
        exact ⟨tendsto_pure_left.mpr fun s hs ↦ by simpa only [hμ0 t] using mem_of_mem_nhds hs,
          hgt⟩
      · have hcont_at : ContinuousAt (fun w ↦ F_inv (F w - t)) v :=
          hFinv_cont.continuousAt.comp
            ((hF_contDiff.continuousOn.continuousAt (Ioi_mem_nhds hv_pos)).sub continuousAt_const)
        refine hcont_at.continuousWithinAt.congr_of_eventuallyEq ?_ (hμ_pos hv_pos)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hv_pos)] with w (hw : 0 < w)
        exact hμ_pos hw
    · intro v₁ hv₁ v₂ _ hlt
      dsimp only
      rcases hv₁.eq_or_lt with rfl | hv₁_pos
      · rw [hμ0 t, hμ_pos hlt]; exact hFinv_pos _
      · rw [hμ_pos hv₁_pos, hμ_pos (hv₁_pos.trans hlt)]
        exact hFinv_strict (sub_lt_sub_right (hF_strict hv₁_pos (hv₁_pos.trans hlt) hlt) t)
    · intro t₁ _ t₂ _ hle
      rcases hv.eq_or_lt with rfl | hv_pos
      · simp [hμ0]
      · dsimp only; rw [hμ_pos hv_pos, hμ_pos hv_pos]; exact hFinv_strict.monotone (by linarith)
    · rcases hv.eq_or_lt with rfl | hv_pos
      · simp [hμ0]
      · have hsub : Tendsto (fun t ↦ F v - t) atTop atBot := by
          simpa only [sub_eq_add_neg] using
            tendsto_atBot_add_const_left atTop (F v) tendsto_neg_atTop_atBot
        exact (hFinv_atBot.comp hsub).congr fun t ↦ (hμ_pos hv_pos).symm
  let ρ_inv := classKInfInv ρ hρ_kinf
  have hρ_inv : ODE.IsClassKInf ρ_inv := isClassKInf_classKInfInv hρ_kinf
  let χ : ℝ → ℝ := fun r ↦ ρ_inv (α₄ r)
  have hχ : ODE.IsClassKInf χ := hρ_inv.comp hα₄
  refine ⟨fun r t ↦ α₁_inv (2 * μ (α₂ r) t), fun r ↦ α₁_inv (2 * χ r),
    ODE.IsClassKL.comp_outer hα₁_inv.isClassK ((hμ_kl.const_mul two_pos).comp_left hα₂.isClassK),
    hα₁_inv.comp ((ODE.isClassKInf_mul_left two_pos).comp hχ),
    fun X ω T M hT hM hX hω_meas hω_bnd hsol t ht ↦ ?_⟩
  have hg_int := integrableOn_closedLoop_of_locallyLipschitzProd hf hκ hM hX hω_meas hω_bnd
  have hX_ac := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hg_int).mpr hsol).1
  have hX_deriv :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT hg_int).mpr hsol).2
  have hu_ac : AbsolutelyContinuousOnInterval (fun s ↦ V (X s)) 0 T :=
    hX_ac.comp_of_contDiffAt fun _ _ ↦ hV.contDiffAt
  have hu_cont : ContinuousOn (fun s ↦ V (X s)) (Set.Icc 0 T) :=
    hV.continuous.comp_continuousOn hX
  let r : ℝ := supNormOn ω 0 t
  have hr0 : 0 ≤ r := supNormOn_nonneg ω 0 t
  have hω_le_r : ∀ s ∈ Set.Icc 0 t, ‖ω s‖ ≤ r := fun s hs ↦
    norm_le_supNormOn (bddAbove_norm_image_Icc_of_le fun q hq ↦
      hω_bnd q ⟨hq.1, hq.2.trans ht.2⟩) hs
  let thr : ℝ := χ r
  have hthr0 : 0 ≤ thr := hχ.isClassK.nonneg hr0
  have hV_nonneg : ∀ s, 0 ≤ V (X s) := fun s ↦ (hα₁.isClassK.nonneg (norm_nonneg _)).trans
    (hV_bnd (X s)).1
  have hFu_diff_le : ∀ {a' : ℝ} (_ : 0 ≤ a') (ha't : a' ≤ t),
      (∀ s ∈ Set.Icc a' t, thr < V (X s)) → F (V (X t)) - F (V (X a')) ≤ -(t - a') := by
    intro a' ha'0 ha't hgt
    have hu_ac_sub : AbsolutelyContinuousOnInterval (fun s ↦ V (X s)) a' t :=
      hu_ac.mono (by rw [uIcc_of_le ha't, uIcc_of_le hT]; exact Icc_subset_Icc ha'0 ht.2)
    have hFu_ac : AbsolutelyContinuousOnInterval (fun s ↦ F (V (X s))) a' t := by
      refine AbsolutelyContinuousOnInterval.comp_of_contDiffAt (φ := F) hu_ac_sub ?_
      rintro _ ⟨s, hs, hse⟩
      rw [uIcc_of_le ha't] at hs
      exact hF_contDiff.contDiffAt (Ioi_mem_nhds (hse ▸ hthr0.trans_lt (hgt s hs)))
    have hderiv_ae : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc a' t),
        deriv (fun q ↦ F (V (X q))) s ≤ -1 := by
      have hX_sub := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha'0 ht.2) hX_deriv
      filter_upwards [ae_restrict_mem measurableSet_Icc, hX_sub] with s hs hXs
      have hVs : HasDerivAt (fun q ↦ V (X q))
          (fderiv ℝ V (X s) (f (X s) (κ (X s) + ω s))) s :=
        (hV.differentiable one_ne_zero (X s)).hasFDerivAt.comp_hasDerivAt s hXs
      have hV_pos : 0 < V (X s) := hthr0.trans_lt (hgt s hs)
      have hFs : HasDerivAt (fun q ↦ F (V (X q)))
          ((ρ (V (X s)))⁻¹ * fderiv ℝ V (X s) (f (X s) (κ (X s) + ω s))) s :=
        HasDerivAt.comp (h₂ := F) (h := fun q ↦ V (X q)) s (hF_deriv (V (X s)) hV_pos) hVs
      rw [hFs.deriv]
      have hα₂_le : α₂_inv (V (X s)) ≤ ‖X s‖ := by
        have h1 : α₂_inv (V (X s)) ≤ α₂_inv (α₂ ‖X s‖) :=
          hα₂_inv.isClassK.monotoneOn (hV_nonneg s)
            (hα₂.isClassK.nonneg (norm_nonneg _)) (hV_bnd (X s)).2
        simpa only [α₂_inv, classKInfInv_apply hα₂ (norm_nonneg (X s))] using h1
      have hρ_le_α₃ : ρ (V (X s)) ≤ (1 / 2) * α₃ ‖X s‖ :=
        (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
          (hα₃.isClassK.monotoneOn (classKInfInv_nonneg hα₂ (V (X s)))
            (norm_nonneg _) hα₂_le) (by norm_num))
      have hα₄_le_ρ : α₄ ‖ω s‖ ≤ ρ (V (X s)) := by
        have h1 : α₄ ‖ω s‖ ≤ α₄ r :=
          hα₄.isClassK.monotoneOn (norm_nonneg _) hr0 (hω_le_r s ⟨ha'0.trans hs.1, hs.2⟩)
        have h2 : α₄ r = ρ thr := (apply_classKInfInv hρ_kinf (hα₄.isClassK.nonneg hr0)).symm
        exact h1.trans (h2 ▸ hρ_kinf.isClassK.monotoneOn hthr0 (hV_nonneg s) (hgt s hs).le)
      have hdot_le : fderiv ℝ V (X s) (f (X s) (κ (X s) + ω s)) ≤ -ρ (V (X s)) := by
        linarith [hV_dot (X s) (ω s)]
      calc (ρ (V (X s)))⁻¹ * fderiv ℝ V (X s) (f (X s) (κ (X s) + ω s))
        _ ≤ (ρ (V (X s)))⁻¹ * (-ρ (V (X s))) :=
            mul_le_mul_of_nonneg_left hdot_le (inv_pos.mpr (hρ_pos (V (X s)) hV_pos)).le
        _ = -1 := by field_simp [(hρ_pos (V (X s)) hV_pos).ne']
    have hint_le := intervalIntegral.integral_mono_ae_restrict ha't hFu_ac.intervalIntegrable_deriv
      intervalIntegrable_const hderiv_ae
    rw [hFu_ac.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul] at hint_le
    linarith
  have hV_bound : V (X t) ≤ μ (V (X 0)) t + thr := by
    by_cases hle_thr : V (X t) ≤ thr
    · exact hle_thr.trans (le_add_of_nonneg_left (hμ_kl.nonneg (hV_nonneg 0) ht.1))
    · push Not at hle_thr
      by_cases hall : ∀ s ∈ Set.Icc 0 t, thr < V (X s)
      · have h0_pos : 0 < V (X 0) := hthr0.trans_lt (hall 0 (left_mem_Icc.mpr ht.1))
        have hdiff := hFu_diff_le le_rfl ht.1 hall
        have hFinv_le : V (X t) ≤ F_inv (F (V (X 0)) - t) := by
          rw [← hFinv_F (hthr0.trans_lt hle_thr)]; exact hFinv_strict.monotone (by linarith)
        rw [hμ_pos h0_pos]; exact hFinv_le.trans (le_add_of_nonneg_right hthr0)
      · push Not at hall
        obtain ⟨s₀, hs₀_mem, hs₀_le⟩ := hall
        let m : ℝ := (thr + V (X t)) / 2
        have hthr_m : thr < m := by dsimp only [m]; linarith
        have hm_t : m < V (X t) := by dsimp only [m]; linarith
        have hm_pos : 0 < m := hthr0.trans_lt hthr_m
        let Sm : Set ℝ := {s ∈ Set.Icc 0 t | V (X s) ≤ m}
        have hSm_bdd : BddAbove Sm := ⟨t, fun s hs ↦ hs.1.2⟩
        have hSm_closed : IsClosed Sm :=
          (hu_cont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
            isClosed_Icc isClosed_Iic
        let tm : ℝ := sSup Sm
        have htm_mem : tm ∈ Sm :=
          hSm_closed.csSup_mem ⟨s₀, hs₀_mem, hs₀_le.trans hthr_m.le⟩ hSm_bdd
        have htm_lt : tm < t := lt_of_le_of_ne htm_mem.1.2 fun h ↦ by
          have := htm_mem.2; rw [h] at this; linarith
        have hgt_ioc : ∀ s ∈ Set.Ioc tm t, m < V (X s) := by
          intro s hs; by_contra hle_m
          exact not_lt_of_ge (le_csSup hSm_bdd ⟨⟨htm_mem.1.1.trans hs.1.le, hs.2⟩,
            not_lt.mp hle_m⟩) hs.1
        have hm_le_tm : m ≤ V (X tm) := by
          have hnhds_le : 𝓝[>] tm ≤ 𝓝[Set.Icc 0 T] tm :=
            nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT htm_lt)
              fun s hs ↦ ⟨htm_mem.1.1.trans hs.1.le, hs.2.trans ht.2⟩)
          exact ge_of_tendsto
            ((hu_cont tm ⟨htm_mem.1.1, htm_mem.1.2.trans ht.2⟩).tendsto.mono_left hnhds_le)
            (Filter.eventually_of_mem (Ioc_mem_nhdsGT htm_lt) fun s hs ↦ (hgt_ioc s hs).le)
        have htm_eq : V (X tm) = m := le_antisymm htm_mem.2 hm_le_tm
        have hall_tm : ∀ s ∈ Set.Icc tm t, thr < V (X s) := by
          intro s hs; rcases hs.1.eq_or_lt with heq | hlt
          · rw [← heq, htm_eq]; exact hthr_m
          · exact hthr_m.trans (hgt_ioc s ⟨hlt, hs.2⟩)
        have hdiff := hFu_diff_le htm_mem.1.1 htm_mem.1.2 hall_tm
        have hF_lt : F (V (X tm)) < F (V (X t)) :=
          hF_strict (htm_eq ▸ hm_pos) (hthr0.trans_lt hle_thr) (htm_eq ▸ hm_t)
        linarith
  have hμ_le : μ (V (X 0)) t ≤ μ (α₂ ‖X 0‖) t :=
    (hμ_kl.isClassK_left ht.1).monotoneOn (hV_nonneg 0)
      (hα₂.isClassK.nonneg (norm_nonneg _)) (hV_bnd (X 0)).2
  have hα₁_le : α₁ ‖X t‖ ≤ μ (α₂ ‖X 0‖) t + χ r :=
    (hV_bnd (X t)).1.trans (hV_bound.trans (by linarith))
  have hnorm_le : ‖X t‖ ≤ α₁_inv (μ (α₂ ‖X 0‖) t + χ r) := by
    calc ‖X t‖ = α₁_inv (α₁ ‖X t‖) := (classKInfInv_apply hα₁ (norm_nonneg (X t))).symm
      _ ≤ α₁_inv (μ (α₂ ‖X 0‖) t + χ r) :=
          hα₁_inv.isClassK.monotoneOn (hα₁.isClassK.nonneg (norm_nonneg _))
            (add_nonneg (hμ_kl.nonneg (hα₂.isClassK.nonneg (norm_nonneg _)) ht.1) hthr0) hα₁_le
  exact hnorm_le.trans
    (isClassKInf_le_add_two_mul hα₁_inv (hμ_kl.nonneg (hα₂.isClassK.nonneg (norm_nonneg _)) ht.1)
      hthr0)

/-- Global asymptotic stability of the unperturbed closed loop follows from `IsISSClosedLoop`
when `κ` is `C^1` and vanishes at the origin. -/
theorem isGASFeedback_of_isISSClosedLoop
    {f : State n → Input m → State n} {κ : State n → Input m}
    (hκ : ContDiff ℝ 1 κ) (hκ0 : κ 0 = 0)
    (hiss : IsISSClosedLoop f κ) : IsGASFeedback f κ := by
  obtain ⟨β, γ, hβ, hγ, hbound⟩ := hiss
  refine ⟨hκ, hκ0, β, hβ, fun X T hT hX hsol t ht ↦ ?_⟩
  have hsup0 : supNormOn (fun _ : ℝ ↦ (0 : Input m)) 0 t = 0 :=
    le_antisymm (supNormOn_le ht.1 fun _ _ ↦ by simp) (supNormOn_nonneg _ 0 t)
  have hres := hbound X (fun _ ↦ 0) T 0 hT le_rfl hX aestronglyMeasurable_const
    (by simp) (fun s hs ↦ by simpa only [add_zero] using hsol s hs) t ht
  rwa [hsup0, hγ.isClassK.map_zero, add_zero] at hres

/-- **Two-half-interval ISS comparison lemma**: under `IsISSClosedLoop f κ` (and standing
regularity `LocallyLipschitzProd f`, `ContDiff ℝ 1 κ`), an exponentially decaying disturbance
bound `‖ω s‖ ≤ d₀ * exp (c * (D - s)) + E` yields a class-$\mathcal{KL}$ transient bound in
`‖X 0‖ + d₀` plus a class-$\mathcal{K}_\infty$ residual gain in `E`. -/
theorem exists_iss_exp_decay_bound
    {f : State n → Input m → State n} {κ : State n → Input m}
    (hf : LocallyLipschitzProd f) (hκ : ContDiff ℝ 1 κ)
    (hiss : IsISSClosedLoop f κ) {c D : ℝ} (hc : 0 < c) :
    ∃ (β_X : ℝ → ℝ → ℝ) (α_X : ℝ → ℝ),
      ODE.IsClassKL β_X ∧ ODE.IsClassKInf α_X ∧
      ∀ (X : ℝ → State n) (ω : ℝ → Input m) (T d₀ E M : ℝ),
        0 ≤ T → 0 ≤ d₀ → 0 ≤ E → 0 ≤ M →
        ContinuousOn X (Set.Icc 0 T) →
        MeasureTheory.AEStronglyMeasurable ω (MeasureTheory.volume.restrict (Set.Icc 0 T)) →
        (∀ s ∈ Set.Icc 0 T, ‖ω s‖ ≤ M) →
        (∀ t ∈ Set.Icc 0 T, X t = X 0 + ∫ s in (0 : ℝ)..t, f (X s) (κ (X s) + ω s)) →
        (∀ s ∈ Set.Icc 0 T, ‖ω s‖ ≤ d₀ * Real.exp (c * (D - s)) + E) →
        ∀ t ∈ Set.Icc 0 T, ‖X t‖ ≤ β_X (‖X 0‖ + d₀) t + α_X E := by
  obtain ⟨β, γ, hβ, hγ, hbound⟩ := hiss
  let K : ℝ := 2 * Real.exp (c * D)
  have hK : 0 < K := by positivity
  let σ₁ : ℝ → ℝ := fun r ↦ 4 * γ (K * r)
  have hσ₁ : ODE.IsClassK σ₁ :=
    (hγ.isClassK.comp (ODE.isClassK_mul_left hK)).const_mul (by norm_num)
  let β₁ : ℝ → ℝ → ℝ := fun r t ↦ β (2 * β r (t / 2)) (t / 2)
  let β₂ : ℝ → ℝ → ℝ := fun r t ↦ β (σ₁ r) ((1 / 2) * t)
  let β₃ : ℝ → ℝ → ℝ := fun r t ↦ γ (K * r * Real.exp (-(c / 2) * t))
  let β_X : ℝ → ℝ → ℝ := fun r t ↦ (β₁ r t + β₂ r t) + β₃ r t
  have hβ_X : ODE.IsClassKL β_X := isClassKL_add
    (isClassKL_add (isClassKL_iter_half hβ)
      ((isClassKL_comp_right_linear hβ (by norm_num)).comp_left hσ₁))
    (isClassKL_comp_exp_decay hγ.isClassK hK (half_pos hc))
  let α₁_E : ℝ → ℝ := fun E ↦ β (4 * γ (2 * E)) 0
  let α₂_E : ℝ → ℝ := fun E ↦ γ (2 * E)
  let α_X : ℝ → ℝ := fun E ↦ α₁_E E + α₂_E E
  have hα_X : ODE.IsClassKInf α_X := isClassKInf_of_isClassK_add_isClassKInf
    ((hβ.isClassK_left le_rfl).comp
      ((hγ.isClassK.comp (ODE.isClassK_mul_left two_pos)).const_mul (by norm_num)))
    (hγ.comp (ODE.isClassKInf_mul_left two_pos))
  refine ⟨β_X, α_X, hβ_X, hα_X, ?_⟩
  intro X ω T d₀ E M hT hd₀ hE hM hX hω_meas hω_bnd hsol hω_exp t ht
  let s₀ : ℝ := t / 2
  have hs₀ : 0 ≤ s₀ := div_nonneg ht.1 two_pos.le
  have hs₀_le_t : s₀ ≤ t := by dsimp only [s₀]; linarith [ht.1]
  have hs₀_le_T : s₀ ≤ T := hs₀_le_t.trans ht.2
  have hg_int := integrableOn_closedLoop_of_locallyLipschitzProd hf hκ hM hX hω_meas hω_bnd
  let r : ℝ := ‖X 0‖ + d₀
  have hr0 : 0 ≤ r := add_nonneg (norm_nonneg _) hd₀
  have hsup1 : supNormOn ω 0 s₀ ≤ d₀ * Real.exp (c * D) + E := by
    refine supNormOn_le hs₀ fun s hs ↦ (hω_exp s ⟨hs.1, hs.2.trans hs₀_le_T⟩).trans ?_
    have hexp_le : Real.exp (c * (D - s)) ≤ Real.exp (c * D) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hc.le)
    linarith [mul_le_mul_of_nonneg_left hexp_le hd₀]
  have hXs₀_raw := hbound X ω T M hT hM hX hω_meas hω_bnd hsol s₀ ⟨hs₀, hs₀_le_T⟩
  have hXs₀_le : ‖X s₀‖ ≤ β r s₀ + (γ (K * r) + γ (2 * E)) := by
    have hβ_mono : β ‖X 0‖ s₀ ≤ β r s₀ :=
      (hβ.isClassK_left hs₀).monotoneOn (norm_nonneg _) hr0 (le_add_of_nonneg_right hd₀)
    have hγ_sup : γ (supNormOn ω 0 s₀) ≤ γ (d₀ * Real.exp (c * D) + E) :=
      hγ.isClassK.monotoneOn (supNormOn_nonneg ω 0 s₀)
        (add_nonneg (mul_nonneg hd₀ (Real.exp_pos _).le) hE) hsup1
    have hγ_split := isClassKInf_le_add_two_mul hγ (mul_nonneg hd₀ (Real.exp_pos (c * D)).le) hE
    have hγ_r : γ (2 * (d₀ * Real.exp (c * D))) ≤ γ (K * r) := by
      refine hγ.isClassK.monotoneOn (mul_nonneg two_pos.le (mul_nonneg hd₀ (Real.exp_pos _).le))
        (mul_nonneg hK.le hr0) ?_
      have : 2 * (d₀ * Real.exp (c * D)) = K * d₀ := by dsimp only [K]; ring
      rw [this]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hK.le
    linarith
  let X₂ : ℝ → State n := fun τ ↦ X (s₀ + τ)
  let ω₂ : ℝ → Input m := fun τ ↦ ω (s₀ + τ)
  have hX₂_cont : ContinuousOn X₂ (Set.Icc 0 s₀) :=
    hX.comp (continuous_const.add continuous_id).continuousOn
      fun τ hτ ↦ ⟨by linarith [hτ.1], by dsimp only [s₀] at hτ ⊢; linarith [hτ.2, ht.2]⟩
  have hω₂_meas : MeasureTheory.AEStronglyMeasurable ω₂
      (MeasureTheory.volume.restrict (Set.Icc 0 s₀)) := by
    have hpre : (fun τ : ℝ ↦ s₀ + τ) ⁻¹' Set.Icc s₀ t = Set.Icc 0 s₀ := by
      ext τ; simp only [Set.mem_preimage, Set.mem_Icc]; dsimp only [s₀]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hmp := (MeasureTheory.measurePreserving_add_left MeasureTheory.volume s₀).restrict_preimage
      (s := Set.Icc s₀ t) measurableSet_Icc
    rw [hpre] at hmp
    exact (hω_meas.mono_measure (MeasureTheory.Measure.restrict_mono
      (Icc_subset_Icc hs₀ ht.2) le_rfl)).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  have hω₂_bnd : ∀ τ ∈ Set.Icc 0 s₀, ‖ω₂ τ‖ ≤ M := fun τ hτ ↦
    hω_bnd (s₀ + τ) ⟨by linarith [hτ.1], by dsimp only [s₀] at hτ ⊢; linarith [hτ.2, ht.2]⟩
  have hX₂_sol : ∀ τ ∈ Set.Icc 0 s₀,
      X₂ τ = X₂ 0 + ∫ q in (0 : ℝ)..τ, f (X₂ q) (κ (X₂ q) + ω₂ q) := by
    intro τ hτ
    have hτ_le_T : s₀ + τ ≤ T := by dsimp only [s₀] at hτ ⊢; linarith [hτ.2, ht.2]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (uIcc_of_le hs₀ ▸ hg_int.mono_set (Icc_subset_Icc_right hs₀_le_T)).intervalIntegrable
      (uIcc_of_le (le_add_of_nonneg_right hτ.1) ▸
        hg_int.mono_set (Icc_subset_Icc hs₀ hτ_le_T)).intervalIntegrable
    have hshift : (∫ q in (0 : ℝ)..τ, f (X₂ q) (κ (X₂ q) + ω₂ q)) =
        ∫ q in s₀..(s₀ + τ), f (X q) (κ (X q) + ω q) := by
      simpa only [X₂, ω₂, zero_add, add_comm] using
        intervalIntegral.integral_comp_add_right
          (fun q ↦ f (X q) (κ (X q) + ω q)) s₀ (a := 0) (b := τ)
    dsimp only [X₂]
    rw [add_zero, hsol (s₀ + τ) ⟨by linarith [hτ.1], hτ_le_T⟩, hsol s₀ ⟨hs₀, hs₀_le_T⟩,
      ← hadj, hshift]
    abel
  have hXt_raw : ‖X t‖ ≤ β ‖X s₀‖ s₀ + γ (supNormOn ω₂ 0 s₀) := by
    have h := hbound X₂ ω₂ s₀ M hs₀ hM hX₂_cont hω₂_meas hω₂_bnd hX₂_sol s₀ (right_mem_Icc.mpr hs₀)
    have h1 : X₂ s₀ = X t := by dsimp only [X₂, s₀]; ring_nf
    have h2 : X₂ 0 = X s₀ := by simp [X₂]
    rwa [h1, h2] at h
  have hhalf_nn : 0 ≤ K * r * Real.exp (-(c / 2) * t) / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hK.le hr0) (Real.exp_pos _).le) two_pos.le
  have hsup2 : supNormOn ω₂ 0 s₀ ≤ K * r * Real.exp (-(c / 2) * t) / 2 + E := by
    refine supNormOn_le hs₀ fun τ hτ ↦ ?_
    refine (hω_exp (s₀ + τ) ⟨by linarith [hτ.1],
      by dsimp only [s₀] at hτ ⊢; linarith [hτ.2, ht.2]⟩).trans ?_
    have hexp_le : Real.exp (c * (D - (s₀ + τ))) ≤
        Real.exp (c * D) * Real.exp (-(c / 2) * t) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; dsimp only [s₀]; nlinarith [hτ.1, hc]
    have hmul : d₀ * Real.exp (c * (D - (s₀ + τ))) ≤ K * r * Real.exp (-(c / 2) * t) / 2 := by
      calc d₀ * Real.exp (c * (D - (s₀ + τ)))
        _ ≤ d₀ * (Real.exp (c * D) * Real.exp (-(c / 2) * t)) :=
            mul_le_mul_of_nonneg_left hexp_le hd₀
        _ ≤ r * (Real.exp (c * D) * Real.exp (-(c / 2) * t)) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)
        _ = K * r * Real.exp (-(c / 2) * t) / 2 := by dsimp only [K]; ring
    linarith
  have hγ2_le : γ (supNormOn ω₂ 0 s₀) ≤ β₃ r t + α₂_E E := by
    have h1 := hγ.isClassK.monotoneOn (supNormOn_nonneg ω₂ 0 s₀) (add_nonneg hhalf_nn hE) hsup2
    have h2 := isClassKInf_le_add_two_mul hγ hhalf_nn hE
    have hsimp : 2 * (K * r * Real.exp (-(c / 2) * t) / 2) =
        K * r * Real.exp (-(c / 2) * t) := by ring
    rw [hsimp] at h2; exact h1.trans h2
  have hβ_half : ODE.IsClassK (fun u ↦ β u s₀) := hβ.isClassK_left hs₀
  let A : ℝ := β r s₀
  let B_term : ℝ := γ (K * r)
  let C_term : ℝ := γ (2 * E)
  have hA0 : 0 ≤ A := hβ.nonneg hr0 hs₀
  have hB0 : 0 ≤ B_term := hγ.isClassK.nonneg (mul_nonneg hK.le hr0)
  have hC0 : 0 ≤ C_term := hγ.isClassK.nonneg (by positivity)
  have hβ_step1 : β ‖X s₀‖ s₀ ≤ β (A + (B_term + C_term)) s₀ :=
    hβ_half.monotoneOn (norm_nonneg _) (add_nonneg hA0 (add_nonneg hB0 hC0))
      (by linarith [hXs₀_le])
  have hβ_step2 := isClassK_le_add_two_mul hβ_half hA0 (add_nonneg hB0 hC0)
  have hβ_step3 : β (2 * (B_term + C_term)) s₀ ≤ β (4 * B_term) s₀ + β (4 * C_term) s₀ := by
    have heq : 2 * (B_term + C_term) = 2 * B_term + 2 * C_term := by ring
    rw [heq]
    have h3 := isClassK_le_add_two_mul hβ_half
      (mul_nonneg two_pos.le hB0) (mul_nonneg two_pos.le hC0)
    have h4B : 2 * (2 * B_term) = 4 * B_term := by ring
    have h4C : 2 * (2 * C_term) = 4 * C_term := by ring
    rwa [h4B, h4C] at h3
  have hβ_C0 : β (4 * C_term) s₀ ≤ α₁_E E :=
    hβ.antitoneOn_right (mul_nonneg (by norm_num) hC0) le_rfl hs₀ hs₀
  calc ‖X t‖ ≤ β ‖X s₀‖ s₀ + γ (supNormOn ω₂ 0 s₀) := hXt_raw
    _ ≤ (β (2 * A) s₀ + (β (4 * B_term) s₀ + β (4 * C_term) s₀)) + (β₃ r t + α₂_E E) := by
        linarith [hβ_step1, hβ_step2, hβ_step3, hγ2_le]
    _ ≤ (β₁ r t + β₂ r t) + β₃ r t + (α₁_E E + α₂_E E) := by
        have h1 : β (2 * A) s₀ = β₁ r t := rfl
        have h2 : β (4 * B_term) s₀ = β₂ r t := by
          dsimp only [β₂, B_term, σ₁, s₀]; rw [one_div, inv_mul_eq_div]
        linarith [h1, h2, hβ_C0]
    _ = β_X r t + α_X E := rfl

end ISSComparison

end Papers.arxiv_2603_29119
