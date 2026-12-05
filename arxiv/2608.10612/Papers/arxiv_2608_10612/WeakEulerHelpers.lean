module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.SmearedConvergence
public import Papers.arxiv_2608_10612.LocalEquilibriumEuler

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weak Compressible Euler Convergence Helpers

Auxiliary integrability, dominated-convergence, and smooth-observable support lemmas used in
`WeakEulerBalance.lean` to derive the weak compressible Euler equations from
`IsLocalEquilibrium` (`arXiv:2608.10612v1`, Section 1.2, lines 280–378) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.10612».weak_euler_of_ftc_dct`:
  Time-FTC and dominated convergence reduction from `ε > 0` microscopic balance to weak Euler.
* `Papers.«arxiv-2608.10612».integrable_nuEq_lim_oneBody`,
  `Papers.«arxiv-2608.10612».integrable_nuEq_lim_twoBody`:
  Spatial integrability of limiting `ν_eq` expectations via Fatou/DCT from `L²` cell bounds.
* `Papers.«arxiv-2608.10612».smeared_twoBody_energy_bound_and_tendsto`:
  Uniform bound and `ε → 0⁺` convergence for the symmetric potential-energy density observable.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

lemma abs_coord3_ecw (v : Space3) (α : Fin 3) : |v α| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v α

lemma fin2_cases_ecw (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

lemma norm_le_one_add_cube_ecw (v : Space3) : ‖v‖ ≤ 1 + ‖v‖ ^ 3 := by
  rcases le_total ‖v‖ 1 with hv | hv
  · linarith [pow_nonneg (norm_nonneg v) 3]
  · nlinarith [pow_nonneg (norm_nonneg v) 2]

lemma norm_sq_le_one_add_cube_ecw (v : Space3) : ‖v‖ ^ 2 ≤ 1 + ‖v‖ ^ 3 := by
  rcases le_total ‖v‖ 1 with hv | hv
  · linarith [pow_le_one₀ (norm_nonneg v) hv (n := 2), pow_nonneg (norm_nonneg v) 3]
  · nlinarith [pow_nonneg (norm_nonneg v) 2]

lemma contDiff_coord3_ecw (α : Fin 3) : ContDiff ℝ 1 (fun v : Space3 ↦ v α) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) α).contDiff

lemma contDiff_pair_q_ecw (i : Fin 2) :
    ContDiff ℝ 1 (fun u : Fin 2 → Space3 × Space3 ↦ (u i).1) :=
  (ContinuousLinearMap.fst ℝ Space3 Space3).contDiff.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3 × Space3) i).contDiff

lemma contDiff_pair_v_ecw (i : Fin 2) :
    ContDiff ℝ 1 (fun u : Fin 2 → Space3 × Space3 ↦ (u i).2) :=
  (ContinuousLinearMap.snd ℝ Space3 Space3).contDiff.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3 × Space3) i).contDiff

lemma contDiff_fderiv_single {φ : Space3 → ℝ} (hφ : ContDiff ℝ 1 φ) (α : Fin 3) :
    Continuous fun y : Space3 ↦ fderiv ℝ φ y (EuclideanSpace.single α (1 : ℝ)) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single α (1 : ℝ))).continuous.comp
    (hφ.continuous_fderiv (by norm_num))

lemma fderiv_single_zero_outside {φ : Space3 → ℝ} {R_φ : ℝ}
    (hφ_supp : ∀ y : Space3, R_φ ≤ ‖y‖ → φ y = 0) (α : Fin 3) {y : Space3}
    (hy : R_φ + 1 ≤ ‖y‖) : fderiv ℝ φ y (EuclideanSpace.single α (1 : ℝ)) = 0 := by
  have hev : φ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show R_φ < ‖y‖ by linarith)] with z hz using hφ_supp z hz.le
  rw [hev.fderiv_eq, fderiv_const_apply, zero_apply]

private lemma intervalIntegrable_of_bounded_hasDerivAt {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hderiv : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s) (hbd : ∀ s ∈ Icc a b, |f' s| ≤ M) :
    IntervalIntegrable f' volume a b := by
  rcases eq_or_lt_of_le hab with rfl | _
  · exact IntervalIntegrable.refl
  · have hcont : ContinuousOn f (Icc a b) :=
      fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
    let fext : ℝ → ℝ := fun s ↦ f (Set.projIcc a b hab s : ℝ)
    have hfext_cont : Continuous fext :=
      hcont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun s ↦ (Set.projIcc a b hab s).2
    let q (n : ℕ) (s : ℝ) : ℝ := (fext (s + 1 / ((n : ℝ) + 1)) - fext s) * ((n : ℝ) + 1)
    have hq_meas : ∀ n : ℕ, AEStronglyMeasurable (q n) (volume.restrict (uIoc a b)) := fun n ↦
      ((hfext_cont.comp (continuous_id.add continuous_const)).sub hfext_cont).mul
        continuous_const |>.aestronglyMeasurable
    have hq_tend : ∀ᵐ s ∂(volume.restrict (uIoc a b)),
        Tendsto (fun n ↦ q n s) atTop (𝓝 (f' s)) := by
      rw [uIoc_of_le hab, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with s hsb hs_oc
      have hs_oo : s ∈ Ioo a b := ⟨hs_oc.1, lt_of_le_of_ne hs_oc.2 hsb⟩
      have hev : fext =ᶠ[𝓝 s] f := by
        filter_upwards [Ioo_mem_nhds hs_oo.1 hs_oo.2] with y hy
        exact congrArg (fun z : Icc a b ↦ f (z : ℝ))
          (Set.projIcc_of_mem hab ⟨hy.1.le, hy.2.le⟩)
      have hderiv_ext : HasDerivAt fext (f' s) s :=
        (hderiv s ⟨hs_oo.1.le, hs_oo.2.le⟩).congr_of_eventuallyEq hev
      have h_inv_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Eventually.of_forall fun n : ℕ ↦ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv_ext).comp
        (h_inv_tend.mono_right (nhdsWithin_mono _ fun _ hz ↦ ne_of_gt hz))
      refine hslope.congr' (Eventually.of_forall fun n ↦ ?_)
      dsimp only [Function.comp_apply, slope, q, vsub_eq_sub, smul_eq_mul]
      rw [one_div, inv_inv]; ring
    have haesm : AEStronglyMeasurable f' (volume.restrict (uIoc a b)) :=
      aestronglyMeasurable_of_tendsto_ae atTop hq_meas hq_tend
    refine (intervalIntegrable_const (c := M)).mono_fun haesm ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ ?_
    rw [uIoc_of_le hab] at hs
    simpa only [Real.norm_eq_abs] using (hbd s ⟨hs.1.le, hs.2⟩).trans (le_abs_self M)

lemma weak_euler_of_ftc_dct {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    {lhs rhs : ℝ → ℝ → ℝ} {lhs_lim rhs_lim : ℝ → ℝ} {M : ℝ}
    (hderiv : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc t₁ t₂, HasDerivAt (lhs ε) (rhs ε s) s)
    (hbd : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc t₁ t₂, |rhs ε s| ≤ M)
    (hlhs₁ : Tendsto (fun ε ↦ lhs ε t₁) (𝓝[>] 0) (𝓝 (lhs_lim t₁)))
    (hlhs₂ : Tendsto (fun ε ↦ lhs ε t₂) (𝓝[>] 0) (𝓝 (lhs_lim t₂)))
    (hrhs : ∀ s ∈ Icc t₁ t₂, Tendsto (fun ε ↦ rhs ε s) (𝓝[>] 0) (𝓝 (rhs_lim s))) :
    lhs_lim t₂ - lhs_lim t₁ = ∫ s in t₁..t₂, rhs_lim s := by
  have hint_ε : ∀ ε ∈ Ioc (0 : ℝ) 1, IntervalIntegrable (rhs ε) volume t₁ t₂ :=
    fun ε hε ↦ intervalIntegrable_of_bounded_hasDerivAt ht₁₂ (hderiv ε hε) (hbd ε hε)
  have hftc : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ s in t₁..t₂, rhs ε s = lhs ε t₂ - lhs ε t₁ :=
    fun ε hε ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
      rw [uIcc_of_le ht₁₂] at hs; exact hderiv ε hε s hs) (hint_ε ε hε)
  have hdct : Tendsto (fun ε ↦ ∫ s in t₁..t₂, rhs ε s) (𝓝[>] 0) (𝓝 (∫ s in t₁..t₂, rhs_lim s)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      (by filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
          rw [uIoc_of_le ht₁₂]; exact (hint_ε ε hε).1.aestronglyMeasurable)
      (by filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
          refine Eventually.of_forall fun s hs ↦ ?_
          have hs' : s ∈ Ioc t₁ t₂ := by rwa [uIoc_of_le ht₁₂] at hs
          simpa [Real.norm_eq_abs] using hbd ε hε s ⟨hs'.1.le, hs'.2⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun s hs ↦ by
        have hs' : s ∈ Ioc t₁ t₂ := by rwa [uIoc_of_le ht₁₂] at hs
        exact hrhs s ⟨hs'.1.le, hs'.2⟩)
  exact tendsto_nhds_unique (hlhs₂.sub hlhs₁) (hdct.congr' (by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    exact hftc ε hε))

lemma integrable_nuEq_lim_oneBody {μ : ℝ → Measure PhaseConfig}
    {T : ℝ → ℝ → PhaseConfig → PhaseConfig}
    {L : ℝ → (PhaseConfig → ℝ) → (PhaseConfig → ℝ)}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig}
    {ρ : ℝ → Space3 → ℝ} {u : ℝ → Space3 → Space3} {e : ℝ → Space3 → ℝ}
    (hLE : IsLocalEquilibrium μ T L (fun _ ↦ phaseConfigShift) ν_eq IsSmoothLocalObservable
      ballParticleCount ballKineticEnergy ρ u e)
    (hT_meas : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ≥ 0, AEMeasurable (T ε τ) (μ ε))
    {s : ℝ} (hs : 0 ≤ s) {a : Space3 → ℝ} (ha : Continuous a) {R_a : ℝ} (_hRa : 0 < R_a)
    (ha_supp : ∀ y : Space3, R_a ≤ ‖y‖ → a y = 0)
    {ψ : Space3 → ℝ} (hψ : ContDiff ℝ 1 ψ) {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hψ_bd : ∀ v : Space3, |ψ v| ≤ Cψ * (1 + ‖v‖ ^ 3))
    (hdψ_bd : ∀ v : Space3, ‖fderiv ℝ ψ v‖ ≤ Cψ * (1 + ‖v‖ ^ 2)) :
    Integrable (fun x : Space3 ↦ a x * ∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) * ψ p'.2) ω
      ∂(ν_eq (ρ s x) (u s x) (e s x))) volume := by
  obtain ⟨hT_locFin, hL2_int, hC_T_fam⟩ := isLocalEquilibrium_L2_locFin hLE hT_meas
  obtain ⟨C_T, hC_T⟩ := hC_T_fam (s + 1) (by linarith)
  obtain ⟨C_a, _, ha_bd⟩ := exists_sup_bound_cpt ha ha_supp
  obtain ⟨C_χ, _, hχ_bd⟩ := exists_sup_bound_cpt chi3_contDiff.continuous
    (fun q hq ↦ chi3_zero_outside hq)
  obtain ⟨C_dχ, _, hdχ_bd⟩ := exists_sup_bound_cpt (chi3_contDiff.continuous_fderiv
    (by norm_num)) (fun y (hy : (3 : ℝ) ≤ ‖y‖) ↦ by
      rw [(show chi3 =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) from by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show (2 : ℝ) < ‖y‖ by linarith)] with z hz using chi3_zero_outside hz.le).fderiv_eq,
        fderiv_const_apply])
  let C₁ : ℝ := max (max C_χ C_dχ) 1
  have hC₁ : 0 ≤ C₁ := by positivity
  have hχ_obs : IsSmoothLocalObservable (oneBodyObs (fun p' ↦ chi3 (-p'.1) * ψ p'.2)) := by
    refine isSmoothLocalObservable_oneBody (isSmoothOneBodyKernel_iff (R := 2)
      (C := C₁ * Cψ).mpr ⟨by norm_num, mul_nonneg hC₁ hCψ,
        (chi3_contDiff.comp contDiff_fst.neg).mul (hψ.comp contDiff_snd),
        fun q _ hq ↦ by rw [chi3_zero_outside (by simpa [norm_neg] using hq), zero_mul],
        fun q v ↦ by
          have hχq : |chi3 (-q)| ≤ C_χ := (Real.norm_eq_abs _).symm.trans_le (hχ_bd (-q))
          rw [abs_mul, mul_assoc]
          exact mul_le_mul (hχq.trans ((le_max_left _ _).trans (le_max_left _ _)))
            (hψ_bd v) (abs_nonneg _) hC₁,
        fun q v ↦ ?_, fun q v ↦ ?_⟩)
    · have hfd : HasFDerivAt (fun q' : Space3 ↦ chi3 (-q') * ψ v)
          (-(ψ v • fderiv ℝ chi3 (-q))) q := by
        have h1 := ((chi3_contDiff.differentiable (by norm_num)).differentiableAt (x := -q)
          ).hasFDerivAt.comp q (hasFDerivAt_id q).neg
        refine (h1.mul_const (ψ v)).congr_fderiv ?_; ext w; simp [smul_eq_mul]
      rw [hfd.fderiv, norm_neg, norm_smul, Real.norm_eq_abs]
      calc |ψ v| * ‖fderiv ℝ chi3 (-q)‖
          ≤ (Cψ * (1 + ‖v‖ ^ 3)) * C₁ := mul_le_mul (hψ_bd v)
            ((hdχ_bd (-q)).trans ((le_max_right _ _).trans (le_max_left _ _))) (norm_nonneg _)
            (by positivity)
        _ = C₁ * Cψ * (1 + ‖v‖ ^ 3) := by ring
    · have hfd : HasFDerivAt (fun v' : Space3 ↦ chi3 (-q) * ψ v')
          (chi3 (-q) • fderiv ℝ ψ v) v :=
        ((hψ.differentiable (by norm_num)).differentiableAt.hasFDerivAt).const_mul _
      have hχq : |chi3 (-q)| ≤ C_χ := (Real.norm_eq_abs _).symm.trans_le (hχ_bd (-q))
      rw [hfd.fderiv, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hχq.trans ((le_max_left _ _).trans (le_max_left _ _)))
        (hdψ_bd v) (norm_nonneg _) hC₁).trans_eq (by ring)
  let K_dom : ℝ := 8 * ((2 * ⌈(2 : ℝ) + 2⌉₊ + 1 : ℝ) ^ 3) * (1 + 729 ^ 2 * max C_T 0)
  let M : ℝ := C_a * (C₁ * Cψ * K_dom)
  let boundFn : Space3 → ℝ := (Metric.ball (0 : Space3) R_a).indicator (fun _ ↦ M)
  have hbound_int : Integrable boundFn volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne) |>.integrable_indicator measurableSet_ball
  let seq (n : ℕ) (x : Space3) : ℝ :=
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    a x * ∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) * ψ p'.2)
      (phaseConfigShift (ε⁻¹ • x) (T ε (ε⁻¹ * s) ω)) ∂(μ ε)
  have hseq_meas : ∀ n : ℕ, AEStronglyMeasurable (seq n) volume := fun n ↦ by
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, by
      dsimp only [ε]; rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith)⟩
    have : IsProbabilityMeasure (μ ε) := hLE.1 ε hε
    let τ := ε⁻¹ * s
    have hτ : τ ≥ 0 := mul_nonneg (inv_nonneg.mpr hε.1.le) hs
    have haesm := aesm_oneBody_shifted_param (hT_meas ε hε τ hτ) (hT_locFin ε hε τ hτ) ε
      (f := fun r : Space3 × (Space3 × Space3) ↦ chi3 (-r.2.1) * ψ r.2.2)
      ((chi3_contDiff.continuous.comp (continuous_fst.comp continuous_snd).neg).mul
        (hψ.continuous.comp (continuous_snd.comp continuous_snd))).measurable
      (fun x ω hω ↦ by
        have hfin : {p : ω.pts | p.1.1 ∈ Metric.ball (0 : Space3) 2}.Finite :=
          Set.Finite.of_finite_image (f := Subtype.val)
            ((isSpatiallyLocallyFinite_iff.mp hω Metric.isBounded_ball).subset
              (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p.2, hp, trivial⟩)) Subtype.val_injective.injOn
        refine summable_of_ne_finset_zero (s := hfin.toFinset) fun p hp ↦ ?_
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right, not_lt]
          at hp
        rw [chi3_zero_outside (by simpa [norm_neg] using hp), zero_mul])
    exact ha.aestronglyMeasurable.mul haesm.integral_prod_right'
  have hseq_tend : ∀ x : Space3, Tendsto (fun n ↦ seq n x) atTop
      (𝓝 (a x * ∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) * ψ p'.2) ω
        ∂(ν_eq (ρ s x) (u s x) (e s x)))) := fun x ↦ by
    have hε_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n : ℕ ↦ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact tendsto_const_nhds.mul ((hLE.2.2.2.1 s hs x _ hχ_obs).2.2.comp hε_tend)
  have haesm_lim :=
    aestronglyMeasurable_of_tendsto_ae atTop hseq_meas (Eventually.of_forall hseq_tend)
  refine hbound_int.mono' haesm_lim (Eventually.of_forall fun x ↦ ?_)
  have hbd_n : ∀ n : ℕ, ‖seq n x‖ ≤ boundFn x := fun n ↦ by
    by_cases hx : x ∈ Metric.ball (0 : Space3) R_a
    · let ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, by
        dsimp only [ε]; rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith)⟩
      have : IsProbabilityMeasure (μ ε) := hLE.1 ε hε
      let τ := ε⁻¹ * s
      have hτ : τ ∈ Icc (0 : ℝ) (ε⁻¹ * (s + 1)) :=
        ⟨mul_nonneg (inv_nonneg.mpr hε.1.le) hs,
         mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hε.1.le)⟩
      have hL2_bd : ∀ z : Fin 3 → ℤ, ∫ ω,
          ((ballParticleCount (latticePt3 z) (T ε τ ω)).toReal ^ 2 +
            (ballKineticEnergy (latticePt3 z) (T ε τ ω)).toReal ^ 2) ∂(μ ε) ≤ C_T :=
        fun z ↦ hC_T ε hε z τ hτ
      have hm : Measurable fun p' : Space3 × Space3 ↦ chi3 (-p'.1) * ψ p'.2 :=
        ((chi3_contDiff.continuous.comp continuous_fst.neg).mul
          (hψ.continuous.comp continuous_snd)).measurable
      have hbd := (unif_shifted_oneBody_integrable_and_bound (hT_meas ε hε τ hτ.1)
        (hT_locFin ε hε τ hτ.1) (hL2_int ε hε τ hτ.1) hL2_bd (R := 2) (C := C₁ * Cψ)
        (by norm_num) (by positivity) hm
        (fun q _ hq ↦ by rw [chi3_zero_outside (by simpa [norm_neg] using hq), zero_mul])
        (fun q v ↦ by
          have hχq : |chi3 (-q)| ≤ C_χ := (Real.norm_eq_abs _).symm.trans_le (hχ_bd (-q))
          rw [abs_mul, mul_assoc]
          exact mul_le_mul (hχq.trans ((le_max_left _ _).trans (le_max_left _ _)))
            (hψ_bd v) (abs_nonneg _) hC₁) (ε⁻¹ • x)).2
      have hnorm_le := (norm_integral_le_integral_norm _).trans hbd
      rw [Real.norm_eq_abs] at hnorm_le ⊢
      rw [abs_mul, show boundFn x = M by dsimp only [boundFn]; rw [indicator_of_mem hx]]
      have hax : |a x| ≤ C_a := (Real.norm_eq_abs _).symm.trans_le (ha_bd x)
      exact (mul_le_mul hax hnorm_le (abs_nonneg _) (by positivity)).trans_eq (by dsimp [M, K_dom])
    · have hax0 : a x = 0 :=
        ha_supp x (by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx)
      dsimp only [seq, boundFn]; rw [hax0, zero_mul, norm_zero, indicator_of_notMem hx]
  exact le_of_tendsto (hseq_tend x).norm (Eventually.of_forall hbd_n)

lemma integrable_nuEq_lim_twoBody {μ : ℝ → Measure PhaseConfig}
    {T : ℝ → ℝ → PhaseConfig → PhaseConfig}
    {L : ℝ → (PhaseConfig → ℝ) → (PhaseConfig → ℝ)}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig}
    {ρ : ℝ → Space3 → ℝ} {u : ℝ → Space3 → Space3} {e : ℝ → Space3 → ℝ}
    (hLE : IsLocalEquilibrium μ T L (fun _ ↦ phaseConfigShift) ν_eq IsSmoothLocalObservable
      ballParticleCount ballKineticEnergy ρ u e)
    (hT_meas : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ≥ 0, AEMeasurable (T ε τ) (μ ε))
    {s : ℝ} (hs : 0 ≤ s) {a : Space3 → ℝ} (ha : Continuous a) {R_a : ℝ} (_hRa : 0 < R_a)
    (ha_supp : ∀ y : Space3, R_a ≤ ‖y‖ → a y = 0)
    {R₀ : ℝ} (hR₀ : 0 < R₀) {W : (Fin 2 → Space3 × Space3) → ℝ} (hW_meas : Measurable W)
    {CW : ℝ} (hCW : 0 ≤ CW)
    (hW_supp : ∀ u : Fin 2 → Space3 × Space3, R₀ ≤ ‖(u 0).1 - (u 1).1‖ → W u = 0)
    (hW_bd : ∀ u : Fin 2 → Space3 × Space3, |W u| ≤ CW * (1 + ‖(u 0).2‖ + ‖(u 1).2‖))
    (hχW_obs : IsSmoothLocalObservable (twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W u'))) :
    Integrable (fun x : Space3 ↦ a x * ∫ ω, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W u') ω
      ∂(ν_eq (ρ s x) (u s x) (e s x))) volume := by
  obtain ⟨hT_locFin, hL2_int, hC_T_fam⟩ := isLocalEquilibrium_L2_locFin hLE hT_meas
  obtain ⟨C_T, hC_T⟩ := hC_T_fam (s + 1) (by linarith)
  obtain ⟨C_a, _, ha_bd⟩ := exists_sup_bound_cpt ha ha_supp
  obtain ⟨C_χ, hCχ, hχ_bd⟩ := exists_sup_bound_cpt chi3_contDiff.continuous
    (fun q hq ↦ chi3_zero_outside hq)
  let K_dom : ℝ := (1 / 2 : ℝ) * (6 * ((2 * ⌈R₀ + 3⌉₊ + 1 : ℝ) ^ 3) ^ 2 *
    ((2 * ⌈(2 : ℝ) + 2⌉₊ + 1 : ℝ) ^ 3) * (1 + 729 ^ 2 * max C_T 0))
  let M : ℝ := C_a * (C_χ * CW * K_dom)
  let boundFn : Space3 → ℝ := (Metric.ball (0 : Space3) R_a).indicator (fun _ ↦ M)
  have hbound_int : Integrable boundFn volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne) |>.integrable_indicator measurableSet_ball
  let seq (n : ℕ) (x : Space3) : ℝ :=
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    a x * ∫ ω, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W u')
      (phaseConfigShift (ε⁻¹ • x) (T ε (ε⁻¹ * s) ω)) ∂(μ ε)
  have hseq_meas : ∀ n : ℕ, AEStronglyMeasurable (seq n) volume := fun n ↦ by
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, by
      dsimp only [ε]; rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith)⟩
    have : IsProbabilityMeasure (μ ε) := hLE.1 ε hε
    let τ := ε⁻¹ * s
    have hτ : τ ≥ 0 := mul_nonneg (inv_nonneg.mpr hε.1.le) hs
    have hm : Measurable fun r : Space3 × (Fin 2 → Space3 × Space3) ↦
        chi3 (-(r.2 0).1) * W r.2 :=
      (chi3_contDiff.continuous.measurable.comp
        ((measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd)).neg)).mul
        (hW_meas.comp measurable_snd)
    have haesm := aesm_twoBody_shifted_param (hT_meas ε hε τ hτ) (hT_locFin ε hε τ hτ) ε hm
      (fun _ ω hω ↦ by
        have hfin := finite_distinctTuples 2 (isSpatiallyLocallyFinite_iff.mp hω
          (Metric.isBounded_ball (x := (0 : Space3)) (r := 2 + R₀ + 1)))
        have hsupp : {u : distinctTuples 2 ω.pts | chi3 (-(u.1 0).1) * W u.1 ≠ 0}.Finite :=
          Set.Finite.of_finite_image (f := Subtype.val) (hfin.subset (by
            rintro _ ⟨u, hu, rfl⟩
            have h0 : ‖(u.1 0).1‖ < 2 := by
              by_contra h; apply hu
              rw [chi3_zero_outside (by simpa [norm_neg] using not_lt.mp h), zero_mul]
            have hd : ‖(u.1 0).1 - (u.1 1).1‖ < R₀ := by
              by_contra h; apply hu; rw [hW_supp u.1 (not_lt.mp h), mul_zero]
            have h1 : ‖(u.1 1).1‖ < 2 + R₀ + 1 := by
              have ht := norm_add_le ((u.1 1).1 - (u.1 0).1) (u.1 0).1
              rw [sub_add_cancel, norm_sub_rev] at ht; linarith
            refine mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp u.2).1, ?_⟩
            rintro _ ⟨i, rfl⟩; rcases fin2_cases_ecw i with rfl | rfl
            · exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨0, rfl⟩,
                Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith), trivial⟩
            · exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨1, rfl⟩,
                Metric.mem_ball.mpr (by rw [dist_zero_right]; exact h1), trivial⟩))
            Subtype.val_injective.injOn
        exact summable_of_ne_finset_zero (s := hsupp.toFinset) fun u hu ↦ by
          by_contra hne; exact hu (hsupp.mem_toFinset.mpr hne))
    exact ha.aestronglyMeasurable.mul haesm.integral_prod_right'
  have hseq_tend : ∀ x : Space3, Tendsto (fun n ↦ seq n x) atTop
      (𝓝 (a x * ∫ ω, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W u') ω
        ∂(ν_eq (ρ s x) (u s x) (e s x)))) := fun x ↦ by
    have hε_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n : ℕ ↦ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact tendsto_const_nhds.mul ((hLE.2.2.2.1 s hs x _ hχW_obs).2.2.comp hε_tend)
  have haesm_lim :=
    aestronglyMeasurable_of_tendsto_ae atTop hseq_meas (Eventually.of_forall hseq_tend)
  refine hbound_int.mono' haesm_lim (Eventually.of_forall fun x ↦ ?_)
  have hbd_n : ∀ n : ℕ, ‖seq n x‖ ≤ boundFn x := fun n ↦ by
    by_cases hx : x ∈ Metric.ball (0 : Space3) R_a
    · let ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, by
        dsimp only [ε]; rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith)⟩
      have : IsProbabilityMeasure (μ ε) := hLE.1 ε hε
      let τ := ε⁻¹ * s
      have hτ : τ ∈ Icc (0 : ℝ) (ε⁻¹ * (s + 1)) :=
        ⟨mul_nonneg (inv_nonneg.mpr hε.1.le) hs,
         mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hε.1.le)⟩
      have hL2_bd : ∀ z : Fin 3 → ℤ, ∫ ω,
          ((ballParticleCount (latticePt3 z) (T ε τ ω)).toReal ^ 2 +
            (ballKineticEnergy (latticePt3 z) (T ε τ ω)).toReal ^ 2) ∂(μ ε) ≤ C_T :=
        fun z ↦ hC_T ε hε z τ hτ
      have hm : Measurable fun u' : Fin 2 → Space3 × Space3 ↦ chi3 (-(u' 0).1) * W u' :=
        (chi3_contDiff.continuous.measurable.comp
          ((measurable_fst.comp (measurable_pi_apply 0)).neg)).mul hW_meas
      have hbd := (unif_shifted_twoBody_integrable_and_bound (hT_meas ε hε τ hτ.1)
        (hT_locFin ε hε τ hτ.1) (hL2_int ε hε τ hτ.1) hL2_bd (R := 2) (R₀ := R₀)
        (C := C_χ * CW) (by norm_num) hR₀ (by positivity) hm
        (fun u' hu' ↦ by
          rcases hu' with h0 | hd
          · rw [chi3_zero_outside (by simpa [norm_neg] using h0), zero_mul]
          · rw [hW_supp u' hd, mul_zero])
        (fun u' ↦ by
          have hχ1 : |chi3 (-(u' 0).1)| ≤ C_χ :=
            (Real.norm_eq_abs _).symm.trans_le (hχ_bd (-(u' 0).1))
          rw [abs_mul, mul_assoc]
          exact mul_le_mul hχ1 (hW_bd u') (abs_nonneg _) hCχ) (ε⁻¹ • x)).2
      have hnorm_le := (norm_integral_le_integral_norm _).trans hbd
      rw [Real.norm_eq_abs] at hnorm_le ⊢
      rw [abs_mul, show boundFn x = M by dsimp only [boundFn]; rw [indicator_of_mem hx]]
      have hax : |a x| ≤ C_a := (Real.norm_eq_abs _).symm.trans_le (ha_bd x)
      exact (mul_le_mul hax hnorm_le (abs_nonneg _) (by positivity)).trans_eq
        (by dsimp [M, K_dom]; ring)
    · have hax0 : a x = 0 :=
        ha_supp x (by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx)
      dsimp only [seq, boundFn]; rw [hax0, zero_mul, norm_zero, indicator_of_notMem hx]
  exact le_of_tendsto (hseq_tend x).norm (Eventually.of_forall hbd_n)

lemma chi3_velAff_isSmoothLocalObservable {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) {K₀ : Space3 × Space3 → ℝ}
    {L₀ L₁ : Space3 × Space3 → Space3} (hK₀_c : ContDiff ℝ 1 K₀)
    (hL₀_c : ContDiff ℝ 1 L₀) (hL₁_c : ContDiff ℝ 1 L₁)
    (hK₀_s : ∀ q₀ q₁ : Space3, R₀ ≤ ‖q₀ - q₁‖ ∨ 2 ≤ ‖q₀‖ → K₀ (q₀, q₁) = 0)
    (hL₀_s : ∀ q₀ q₁ : Space3, R₀ ≤ ‖q₀ - q₁‖ ∨ 2 ≤ ‖q₀‖ → L₀ (q₀, q₁) = 0)
    (hL₁_s : ∀ q₀ q₁ : Space3, R₀ ≤ ‖q₀ - q₁‖ ∨ 2 ≤ ‖q₀‖ → L₁ (q₀, q₁) = 0) :
    IsSmoothLocalObservable (twoBodyObs fun u : Fin 2 → Space3 × Space3 ↦
      K₀ ((u 0).1, (u 1).1) + ⟪(u 0).2, L₀ ((u 0).1, (u 1).1)⟫_ℝ +
        ⟪(u 1).2, L₁ ((u 0).1, (u 1).1)⟫_ℝ) := by
  have hR₀ := (isFiniteRangeSmoothPotential_iff.mp hΦ).1
  have hsupp : ∀ {F : Type} [Zero F] (f : Space3 × Space3 → F),
      (∀ q₀ q₁, R₀ ≤ ‖q₀ - q₁‖ ∨ 2 ≤ ‖q₀‖ → f (q₀, q₁) = 0) →
      ∀ q₀ q₁ : Space3, 2 + R₀ ≤ ‖q₀‖ ∨ 2 + R₀ ≤ ‖q₁‖ → f (q₀, q₁) = 0 := by
    intro _ _ f hf q₀ q₁ hq; refine hf q₀ q₁ ?_
    by_cases hd : R₀ ≤ ‖q₀ - q₁‖
    · exact Or.inl hd
    · push Not at hd; refine Or.inr ?_
      rcases hq with h0 | h1
      · linarith
      · have ht := norm_add_le q₀ (q₁ - q₀); rw [add_sub_cancel, norm_sub_rev] at ht; linarith
  obtain ⟨C, h2⟩ := isSmoothTwoBodyKernel_velAff (R := 2 + R₀) (by positivity) hK₀_c hL₀_c hL₁_c
    (hsupp K₀ hK₀_s) (hsupp L₀ hL₀_s) (hsupp L₁ hL₁_s)
  exact isSmoothLocalObservable_twoBody h2

lemma integral_chi3_pairForce_obs {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) (α β : Fin 3) :
    IsSmoothLocalObservable (twoBodyObs (fun u' : Fin 2 → Space3 × Space3 ↦
      chi3 (-(u' 0).1) * (((u' 0).1 α - (u' 1).1 α) *
        pairForceKernel Φ' ((u' 0).1 - (u' 1).1) β))) := by
  have hK₀_c : ContDiff ℝ 1 (fun q : Space3 × Space3 ↦ chi3 (-q.1) *
      ((q.1 α - q.2 α) * pairForceKernel Φ' (q.1 - q.2) β)) :=
    (chi3_contDiff.comp contDiff_fst.neg).mul
      ((((contDiff_coord3_ecw α).comp contDiff_fst).sub
        ((contDiff_coord3_ecw α).comp contDiff_snd)).mul
        ((contDiff_coord3_ecw β).comp ((contDiff_pairForceKernel_ecw hΦ).comp
          (contDiff_fst.sub contDiff_snd))))
  have h := chi3_velAff_isSmoothLocalObservable hΦ hK₀_c contDiff_const contDiff_const
    (fun q₀ q₁ hq ↦ by
      rcases hq with hd | h0
      · rw [pairForceKernel_def, ((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hd).2,
          zero_div, zero_smul, PiLp.zero_apply, mul_zero, mul_zero]
      · rw [chi3_zero_outside (by simpa [norm_neg] using h0), zero_mul])
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  refine Eq.mp (congrArg IsSmoothLocalObservable ?_) h
  ext ω; simp only [twoBodyObs_def, inner_zero_right, add_zero]

lemma integral_chi3_advPotential_obs {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) (α : Fin 3) :
    IsSmoothLocalObservable (twoBodyObs (fun u' : Fin 2 → Space3 × Space3 ↦
      chi3 (-(u' 0).1) * ((u' 0).2 α * Φ ‖(u' 0).1 - (u' 1).1‖))) := by
  have hL₀_c : ContDiff ℝ 1 (fun q : Space3 × Space3 ↦
      (chi3 (-q.1) * Φ ‖q.1 - q.2‖) • EuclideanSpace.single α (1 : ℝ)) :=
    ((chi3_contDiff.comp contDiff_fst.neg).mul
      (((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.2.of_le (by norm_num)).comp
        (contDiff_fst.sub contDiff_snd))).smul contDiff_const
  have h := chi3_velAff_isSmoothLocalObservable hΦ contDiff_const hL₀_c contDiff_const
    (fun _ _ _ ↦ rfl)
    (fun q₀ q₁ hq ↦ by
      rcases hq with hd | h0
      · rw [((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hd).1, mul_zero, zero_smul]
      · rw [chi3_zero_outside (by simpa [norm_neg] using h0), zero_mul, zero_smul])
    (fun _ _ _ ↦ rfl)
  refine Eq.mp (congrArg IsSmoothLocalObservable ?_) h
  ext ω; simp only [twoBodyObs_def, zero_add, inner_zero_right, add_zero]; congr 1
  refine tsum_congr fun u ↦ ?_
  rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp; ring

lemma integral_chi3_virialWork_obs {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) (α : Fin 3) :
    IsSmoothLocalObservable (twoBodyObs (fun u' : Fin 2 → Space3 × Space3 ↦
      chi3 (-(u' 0).1) * (((u' 0).1 α - (u' 1).1 α) *
        ⟪(u' 0).2 + (u' 1).2, pairForceKernel Φ' ((u' 0).1 - (u' 1).1)⟫_ℝ))) := by
  let L : Space3 × Space3 → Space3 := fun q ↦
    (chi3 (-q.1) * (q.1 α - q.2 α)) • pairForceKernel Φ' (q.1 - q.2)
  have hL_c : ContDiff ℝ 1 L :=
    ((chi3_contDiff.comp contDiff_fst.neg).mul
      (((contDiff_coord3_ecw α).comp contDiff_fst).sub
        ((contDiff_coord3_ecw α).comp contDiff_snd))).smul
      ((contDiff_pairForceKernel_ecw hΦ).comp (contDiff_fst.sub contDiff_snd))
  have hL_s : ∀ q₀ q₁ : Space3, R₀ ≤ ‖q₀ - q₁‖ ∨ 2 ≤ ‖q₀‖ → L (q₀, q₁) = 0 := fun q₀ q₁ hq ↦ by
    dsimp only [L]
    rcases hq with hd | h0
    · rw [pairForceKernel_def, ((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hd).2,
        zero_div, zero_smul, smul_zero]
    · rw [chi3_zero_outside (by simpa [norm_neg] using h0), zero_mul, zero_smul]
  have h := chi3_velAff_isSmoothLocalObservable hΦ contDiff_const hL_c hL_c
    (fun _ _ _ ↦ rfl) hL_s hL_s
  refine Eq.mp (congrArg IsSmoothLocalObservable ?_) h
  ext ω; simp only [twoBodyObs_def, zero_add]; congr 1
  refine tsum_congr fun u ↦ ?_
  dsimp only [L]
  rw [inner_add_left, real_inner_smul_right, real_inner_smul_right]; ring

private def swapDistinctPair (ω : PhaseConfig) :
    distinctTuples 2 ω.pts ≃ distinctTuples 2 ω.pts where
  toFun u := ⟨pairTuple (u.1 1) (u.1 0), mem_distinctTuples_iff.mpr ⟨fun i j hij ↦ by
      have hne : u.1 0 ≠ u.1 1 := fun h ↦ absurd ((mem_distinctTuples_iff.mp u.2).1 h) (by decide)
      fin_cases i <;> fin_cases j <;> simp_all [pairTuple_zero, pairTuple_one, hne.symm],
    by rintro _ ⟨i, rfl⟩
       match i with
       | 0 => rw [pairTuple_zero]; exact (mem_distinctTuples_iff.mp u.2).2 ⟨1, rfl⟩
       | 1 => rw [pairTuple_one]; exact (mem_distinctTuples_iff.mp u.2).2 ⟨0, rfl⟩⟩⟩
  invFun u := ⟨pairTuple (u.1 1) (u.1 0), mem_distinctTuples_iff.mpr ⟨fun i j hij ↦ by
      have hne : u.1 0 ≠ u.1 1 := fun h ↦ absurd ((mem_distinctTuples_iff.mp u.2).1 h) (by decide)
      fin_cases i <;> fin_cases j <;> simp_all [pairTuple_zero, pairTuple_one, hne.symm],
    by rintro _ ⟨i, rfl⟩
       match i with
       | 0 => rw [pairTuple_zero]; exact (mem_distinctTuples_iff.mp u.2).2 ⟨1, rfl⟩
       | 1 => rw [pairTuple_one]; exact (mem_distinctTuples_iff.mp u.2).2 ⟨0, rfl⟩⟩⟩
  left_inv u := Subtype.ext (funext fun i ↦ by fin_cases i <;> simp [pairTuple_zero, pairTuple_one])
  right_inv u :=
    Subtype.ext (funext fun i ↦ by fin_cases i <;> simp [pairTuple_zero, pairTuple_one])

private lemma twoBody_energy_symm_of_locFin {Φ : ℝ → ℝ} {R₀ ε : ℝ} (hε : 0 < ε)
    (hΦ_supp : ∀ r ≥ R₀, Φ r = 0) {φ : Space3 → ℝ} {R_φ : ℝ}
    (hφ_supp : ∀ y : Space3, R_φ ≤ ‖y‖ → φ y = 0) {ω : PhaseConfig}
    (hω : IsSpatiallyLocallyFinite ω) :
    twoBodyObs (fun u : Fin 2 → Space3 × Space3 ↦
      ε ^ 3 * ((φ (ε • (u 0).1) + φ (ε • (u 1).1)) / 2) * Φ ‖(u 0).1 - (u 1).1‖) ω =
      twoBodyObs (fun u ↦ ε ^ 3 * φ (ε • (u 0).1) * Φ ‖(u 0).1 - (u 1).1‖) ω := by
  let f₂ : (Fin 2 → Space3 × Space3) → ℝ :=
    fun u ↦ ε ^ 3 * φ (ε • (u 0).1) * Φ ‖(u 0).1 - (u 1).1‖
  let sw := swapDistinctPair ω
  have hfin := finite_distinctTuples 2 (isSpatiallyLocallyFinite_iff.mp hω
    (Metric.isBounded_ball (x := (0 : Space3)) (r := R_φ / ε + R₀ + 1)))
  have hf_supp : {u : distinctTuples 2 ω.pts | f₂ u.1 ≠ 0}.Finite :=
    Set.Finite.of_finite_image (f := Subtype.val) (hfin.subset (by
      rintro _ ⟨u, hu, rfl⟩
      have hd : ‖(u.1 0).1 - (u.1 1).1‖ < R₀ := by
        by_contra h; apply hu; dsimp only [f₂]; rw [hΦ_supp _ (not_lt.mp h), mul_zero]
      have h0 : ‖(u.1 0).1‖ < R_φ / ε := by
        by_contra h; apply hu; dsimp only [f₂]
        rw [hφ_supp _ (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
          exact (div_le_iff₀' hε).mp (not_lt.mp h)), mul_zero, zero_mul]
      have h1 : ‖(u.1 1).1‖ < R_φ / ε + R₀ + 1 := by
        have ht := norm_add_le ((u.1 1).1 - (u.1 0).1) (u.1 0).1
        rw [sub_add_cancel, norm_sub_rev] at ht; linarith
      refine mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp u.2).1, ?_⟩
      rintro _ ⟨i, rfl⟩; rcases fin2_cases_ecw i with rfl | rfl
      · exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨0, rfl⟩,
          Metric.mem_ball.mpr (by
            rw [dist_zero_right]; linarith [norm_nonneg ((u.1 0).1 - (u.1 1).1)]), trivial⟩
      · exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨1, rfl⟩,
          Metric.mem_ball.mpr (by rw [dist_zero_right]; exact h1), trivial⟩))
      Subtype.val_injective.injOn
  have hs : Summable fun u : distinctTuples 2 ω.pts ↦ f₂ u.1 :=
    summable_of_ne_finset_zero (s := hf_supp.toFinset) fun u hu ↦ by
      by_contra hne; exact hu (hf_supp.mem_toFinset.mpr hne)
  have hs_sw : Summable fun u : distinctTuples 2 ω.pts ↦ f₂ (pairTuple (u.1 1) (u.1 0)) :=
    sw.summable_iff.mpr hs
  have hsw : (∑' u : distinctTuples 2 ω.pts, f₂ (pairTuple (u.1 1) (u.1 0))) =
      ∑' u : distinctTuples 2 ω.pts, f₂ u.1 := sw.tsum_eq fun u ↦ f₂ u.1
  rw [twoBodyObs_def, twoBodyObs_def]
  have hsplit : (∑' u : distinctTuples 2 ω.pts,
      ε ^ 3 * ((φ (ε • (u.1 0).1) + φ (ε • (u.1 1).1)) / 2) * Φ ‖(u.1 0).1 - (u.1 1).1‖) =
      (1 / 2 : ℝ) * ((∑' u : distinctTuples 2 ω.pts, f₂ u.1) +
        ∑' u : distinctTuples 2 ω.pts, f₂ (pairTuple (u.1 1) (u.1 0))) := by
    rw [← hs.tsum_add hs_sw, ← tsum_mul_left]
    refine tsum_congr fun u ↦ ?_
    dsimp only [f₂]; simp only [pairTuple_zero, pairTuple_one, norm_sub_rev]; ring
  rw [hsplit, hsw]; ring

lemma smeared_twoBody_energy_bound_and_tendsto {μ : ℝ → Measure PhaseConfig}
    {T : ℝ → ℝ → PhaseConfig → PhaseConfig}
    {L : ℝ → (PhaseConfig → ℝ) → (PhaseConfig → ℝ)}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig}
    {ρ : ℝ → Space3 → ℝ} {u : ℝ → Space3 → Space3} {e : ℝ → Space3 → ℝ}
    (hLE : IsLocalEquilibrium μ T L (fun _ ↦ phaseConfigShift) ν_eq IsSmoothLocalObservable
      ballParticleCount ballKineticEnergy ρ u e)
    (hT_meas : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ≥ 0, AEMeasurable (T ε τ) (μ ε))
    {T_max : ℝ} (hTmax : 0 < T_max)
    {Φ Φ' : ℝ → ℝ} {R₀ : ℝ} (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀)
    {φ : Space3 → ℝ} (hφ : ContDiff ℝ 1 φ) {R_φ : ℝ} (hRφ : 0 < R_φ)
    (hφ_supp : ∀ y : Space3, R_φ ≤ ‖y‖ → φ y = 0) :
    (∃ M ≥ 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T_max,
      |∫ ω, twoBodyObs (fun u ↦ ε ^ 3 * ((φ (ε • (u 0).1) + φ (ε • (u 1).1)) / 2) *
          Φ ‖(u 0).1 - (u 1).1‖) (T ε (ε⁻¹ * s) ω) ∂(μ ε)| ≤ M) ∧
      ∀ s ∈ Icc (0 : ℝ) T_max,
        Tendsto (fun ε ↦ ∫ ω, twoBodyObs (fun u ↦ ε ^ 3 *
            ((φ (ε • (u 0).1) + φ (ε • (u 1).1)) / 2) * Φ ‖(u 0).1 - (u 1).1‖)
            (T ε (ε⁻¹ * s) ω) ∂(μ ε)) (𝓝[>] 0)
          (𝓝 (∫ x : Space3, φ x * ∫ ω, twoBodyObs (fun u' ↦
            chi3 (-(u' 0).1) * Φ ‖(u' 0).1 - (u' 1).1‖) ω ∂(ν_eq (ρ s x) (u s x) (e s x)))) := by
  have hR₀ := (isFiniteRangeSmoothPotential_iff.mp hΦ).1
  have hΦ_c := (isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.2
  obtain ⟨CΦ, hCΦ, hΦ_bd⟩ := exists_sup_bound_cpt hΦ_c.continuous
    fun ξ hξ ↦ ((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hξ).1
  have hχW_obs : IsSmoothLocalObservable
      (twoBodyObs (fun u' : Fin 2 → Space3 × Space3 ↦
        chi3 (-(u' 0).1) * Φ ‖(u' 0).1 - (u' 1).1‖)) := by
    have hK₀_c : ContDiff ℝ 1 (fun q : Space3 × Space3 ↦ chi3 (-q.1) * Φ ‖q.1 - q.2‖) :=
      (chi3_contDiff.comp contDiff_fst.neg).mul
        ((hΦ_c.of_le (by norm_num)).comp (contDiff_fst.sub contDiff_snd))
    have h := chi3_velAff_isSmoothLocalObservable hΦ hK₀_c contDiff_const contDiff_const
      (fun q₀ q₁ hq ↦ by
        rcases hq with hd | h0
        · rw [((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hd).1, mul_zero]
        · rw [chi3_zero_outside (by simpa [norm_neg] using h0), zero_mul])
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    refine Eq.mp (congrArg IsSmoothLocalObservable ?_) h
    ext ω; simp only [twoBodyObs_def, inner_zero_right, add_zero]
  have hT_locFin := (isLocalEquilibrium_L2_locFin hLE hT_meas).1
  have hpt := smeared_twoBody_pt_bound_and_tendsto hLE hT_meas hTmax
    hφ.continuous hRφ hφ_supp hR₀
    ((hΦ_c.continuous.comp ((continuous_fst.comp (continuous_apply 0)).sub
      (continuous_fst.comp (continuous_apply 1)))).measurable)
    hCΦ (fun _ _ _ _ _ ↦ by simp [pairTuple_zero, pairTuple_one])
    (fun u hd ↦ ((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hd).1)
    (fun u ↦ (show |Φ ‖(u 0).1 - (u 1).1‖| ≤ CΦ by
      simpa [Real.norm_eq_abs] using hΦ_bd ((u 0).1 - (u 1).1)).trans
      (le_mul_of_one_le_right hCΦ (by linarith [norm_nonneg (u 0).2, norm_nonneg (u 1).2])))
    hχW_obs
  have heq : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T_max,
      ∫ ω, twoBodyObs (fun u ↦ ε ^ 3 * ((φ (ε • (u 0).1) + φ (ε • (u 1).1)) / 2) *
        Φ ‖(u 0).1 - (u 1).1‖) (T ε (ε⁻¹ * s) ω) ∂(μ ε) =
      ∫ ω, twoBodyObs (fun u ↦ ε ^ 3 * φ (ε • (u 0).1) * Φ ‖(u 0).1 - (u 1).1‖)
        (T ε (ε⁻¹ * s) ω) ∂(μ ε) := fun ε hε s hs ↦
    integral_congr_ae ((hT_locFin ε hε (ε⁻¹ * s)
      (mul_nonneg (inv_nonneg.mpr hε.1.le) hs.1)).mono fun ω hω ↦
        twoBody_energy_symm_of_locFin hε.1
          (fun _ hd ↦ ((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hd).1) hφ_supp hω)
  refine ⟨?_, fun s hs ↦ (hpt.2 s hs).congr' ?_⟩
  · obtain ⟨M, hM, hMb⟩ := hpt.1
    exact ⟨M, hM, fun ε hε s hs ↦ by rw [heq ε hε s hs]; exact hMb ε hε s hs⟩
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    exact (heq ε hε s hs).symm

lemma chi3_1b_int {Φ Φ' : ℝ → ℝ} {P_eq : ℝ → Space3 → ℝ → ℝ}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig} {Ω_dom : ℝ × Space3 × ℝ → Prop}
    (hGibbs : IsGibbsPhaseMeasure Φ Φ' P_eq ν_eq Ω_dom) {ρ₀ : ℝ} {u₀ : Space3} {e₀ : ℝ}
    (hΩ : Ω_dom (ρ₀, u₀, e₀)) {ψ : Space3 → ℝ} (hψ : ContDiff ℝ 1 ψ) {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hψ_bd : ∀ v : Space3, |ψ v| ≤ Cv * (1 + ‖v‖ ^ 3)) :
    Integrable (oneBodyObs (fun p ↦ chi3 (-p.1) * ψ p.2)) (ν_eq ρ₀ u₀ e₀) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _⟩ :=
    (isGibbsPhaseMeasure_iff Φ Φ' P_eq ν_eq Ω_dom).mp hGibbs ρ₀ u₀ e₀ hΩ
  obtain ⟨Cχ, hCχ, hχ_bd⟩ := exists_sup_bound_cpt chi3_contDiff.continuous
    (fun q hq ↦ chi3_zero_outside hq)
  exact (h1 (fun p ↦ chi3 (-p.1) * ψ p.2) 2 (Cχ * Cv) (by norm_num) (mul_nonneg hCχ hCv)
    ((chi3_contDiff.comp contDiff_fst.neg).mul (hψ.comp contDiff_snd))
    (fun q _ hq ↦ by rw [chi3_zero_outside (by simpa [norm_neg] using hq), zero_mul])
    fun q v ↦ by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hχ_bd (-q)) (hψ_bd v)
        (abs_nonneg _) hCχ).1

lemma chi3_2b_int {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) {P_eq : ℝ → Space3 → ℝ → ℝ}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig} {Ω_dom : ℝ × Space3 × ℝ → Prop}
    (hGibbs : IsGibbsPhaseMeasure Φ Φ' P_eq ν_eq Ω_dom) {ρ₀ : ℝ} {u₀ : Space3} {e₀ : ℝ}
    (hΩ : Ω_dom (ρ₀, u₀, e₀)) {W : (Fin 2 → Space3 × Space3) → ℝ} (hW_c : ContDiff ℝ 1 W)
    {CW : ℝ} (hCW : 0 ≤ CW) (hW_supp : ∀ u, R₀ ≤ ‖(u 0).1 - (u 1).1‖ → W u = 0)
    (hW_bd : ∀ u, |W u| ≤ CW * (1 + ‖(u 0).2‖ + ‖(u 1).2‖)) :
    Integrable (twoBodyObs (fun u ↦ chi3 (-(u 0).1) * W u)) (ν_eq ρ₀ u₀ e₀) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h2, _, _⟩ :=
    (isGibbsPhaseMeasure_iff Φ Φ' P_eq ν_eq Ω_dom).mp hGibbs ρ₀ u₀ e₀ hΩ
  obtain ⟨Cχ, hCχ, hχ_bd⟩ := exists_sup_bound_cpt chi3_contDiff.continuous
    (fun q hq ↦ chi3_zero_outside hq)
  have hR₀ := (isFiniteRangeSmoothPotential_iff.mp hΦ).1
  exact (h2 (fun u ↦ chi3 (-(u 0).1) * W u) (2 + R₀) (Cχ * CW) (by positivity)
    (mul_nonneg hCχ hCW)
    ((chi3_contDiff.comp ((ContinuousLinearMap.fst ℝ Space3 Space3).contDiff.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3 × Space3) 0).contDiff)
      ).neg).mul hW_c)
    (fun u hu ↦ by
      by_cases hd : R₀ ≤ ‖(u 0).1 - (u 1).1‖
      · rw [hW_supp u hd, mul_zero]
      · push Not at hd
        have h0 : 2 ≤ ‖(u 0).1‖ := by
          rcases hu with h0 | h1
          · linarith
          · have ht := norm_add_le (u 0).1 ((u 1).1 - (u 0).1)
            rw [add_sub_cancel, norm_sub_rev] at ht; linarith
        rw [chi3_zero_outside (by simpa [norm_neg] using h0), zero_mul])
    fun u ↦ by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hχ_bd (-(u 0).1)) (hW_bd u)
        (abs_nonneg _) hCχ).1

lemma oneBody_unif_y0_int {μ : Measure PhaseConfig} [IsProbabilityMeasure μ]
    {T : PhaseConfig → PhaseConfig} (hT_meas : AEMeasurable T μ)
    (hT_locFin : ∀ᵐ ω ∂μ, IsSpatiallyLocallyFinite (T ω)) {C_bd : ℝ}
    (hL2_int : ∀ z : Fin 3 → ℤ, Integrable (fun ω ↦
      (ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) μ)
    (hL2_bd : ∀ z : Fin 3 → ℤ, ∫ ω, ((ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
      (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) ∂μ ≤ C_bd)
    {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) {f₁ : Space3 × Space3 → ℝ} (hf₁ : Measurable f₁)
    (hf₁_supp : ∀ q v, R ≤ ‖q‖ → f₁ (q, v) = 0)
    (hf₁_bd : ∀ q v, |f₁ (q, v)| ≤ C * (1 + ‖v‖ ^ 3)) :
    Integrable (fun ω ↦ oneBodyObs f₁ (T ω)) μ := by
  simpa only [phaseConfigShift_zero] using
    (unif_shifted_oneBody_integrable_and_bound hT_meas hT_locFin hL2_int hL2_bd
      hR hC hf₁ hf₁_supp hf₁_bd 0).1

lemma twoBody_unif_y0_int {μ : Measure PhaseConfig} [IsProbabilityMeasure μ]
    {T : PhaseConfig → PhaseConfig} (hT_meas : AEMeasurable T μ)
    (hT_locFin : ∀ᵐ ω ∂μ, IsSpatiallyLocallyFinite (T ω)) {C_bd : ℝ}
    (hL2_int : ∀ z : Fin 3 → ℤ, Integrable (fun ω ↦
      (ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) μ)
    (hL2_bd : ∀ z : Fin 3 → ℤ, ∫ ω, ((ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
      (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) ∂μ ≤ C_bd)
    {R R₀ C : ℝ} (hR : 0 < R) (hR₀ : 0 < R₀) (hC : 0 ≤ C)
    {f₂ : (Fin 2 → Space3 × Space3) → ℝ} (hf₂ : Measurable f₂)
    (hf₂_supp : ∀ u : Fin 2 → Space3 × Space3,
      R ≤ ‖(u 0).1‖ ∨ R₀ ≤ ‖(u 0).1 - (u 1).1‖ → f₂ u = 0)
    (hf₂_bd : ∀ u : Fin 2 → Space3 × Space3, |f₂ u| ≤ C * (1 + ‖(u 0).2‖ + ‖(u 1).2‖)) :
    Integrable (fun ω ↦ twoBodyObs f₂ (T ω)) μ := by
  simpa only [phaseConfigShift_zero] using
    (unif_shifted_twoBody_integrable_and_bound hT_meas hT_locFin hL2_int hL2_bd
      hR hR₀ hC hf₂ hf₂_supp hf₂_bd 0).1

end Papers.arxiv_2608_10612
