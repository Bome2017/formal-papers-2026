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

public import Papers.arxiv_2608_10612.IdealGasMeasure

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Ideal-Gas (`Φ = 0`) Liouville Stationarity and `L²` Moment Integrability

Establishes Liouville stationarity (`idealGas_phaseConfigLiouville_integral_eq_zero`) and
uniform `L²` moment integrability (`idealGas_L2_integrable`) for the free ideal gas (`Φ = 0`,
Poisson–Maxwellian Gibbs measure `idealGasGibbsMeasure` and free-streaming dynamics
`idealGasFreeFlow`), supporting `IdealGasWitness`.

## Main declarations

* `Papers.«arxiv-2608.10612».idealGas_phaseConfigLiouville_integral_eq_zero`:
  stationarity `∫ ω, phaseConfigLiouville (fun _ ↦ 0) g ω ∂idealGasGibbsMeasure ρ₀ u₀ e₀ = 0` for
  every smooth local observable `g`.
* `Papers.«arxiv-2608.10612».idealGas_L2_integrable`:
  `L²` integrability and stationarity of local ball particle count and kinetic energy.

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 1.2, lines 237–378).
-/

public section

noncomputable section

open Bornology CompressibleEuler Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

/-! ### 1. Integration by Parts on `Space3` and Liouville Stationarity -/

private lemma integral_fderiv_compact_eq_zero {F : Space3 → ℝ} {R : ℝ} (hF : ContDiff ℝ 1 F)
    (hsupp : ∀ q : Space3, R ≤ ‖q‖ → F q = 0) (v : Space3) :
    ∫ q : Space3, fderiv ℝ F q v = 0 := by
  let S : ℝ := max R 1 + ‖v‖
  let f' : ℝ → Space3 → ℝ := fun t q ↦ fderiv ℝ F (q + t • v) v
  obtain ⟨M_F, hM_F⟩ := (isCompact_closedBall (0 : Space3) (S + ‖v‖)).bddAbove_image
    hF.continuous.norm.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space3) (S + ‖v‖)).bddAbove_image
    (hF.continuous_fderiv one_ne_zero).norm.continuousOn
  let M₀ : ℝ := max M 0
  let bound : Space3 → ℝ := (Metric.closedBall (0 : Space3) S).indicator (fun _ ↦ M₀ * ‖v‖)
  have hbound_int : Integrable bound :=
    IntegrableOn.integrable_indicator
      (integrableOn_const (C := M₀ * ‖v‖) measure_closedBall_lt_top.ne)
      measurableSet_closedBall
  have hball_mem : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
  have h_vanish : ∀ (t : ℝ) (q : Space3), t ∈ Metric.ball (0 : ℝ) 1 →
      q ∉ Metric.closedBall (0 : Space3) S →
      F (q + t • v) = 0 ∧ fderiv ℝ F (q + t • v) = 0 := fun t q ht hq ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hq
    have htri : ‖q‖ ≤ ‖q + t • v‖ + ‖t • v‖ := by
      simpa using norm_add_le (q + t • v) (-(t • v))
    have htv : ‖t • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg v) ht.le
    have hRlt : R < ‖q + t • v‖ := by linarith [le_max_left R 1]
    have hloc : (fun y : Space3 ↦ F y) =ᶠ[𝓝 (q + t • v)] fun _ ↦ 0 := by
      filter_upwards
        [((Metric.isClosed_closedBall (x := (0 : Space3)) (ε := R)).isOpen_compl).mem_nhds
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hRlt)] with y hy
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
      exact hsupp y hy.le
    exact ⟨hsupp _ hRlt.le, by rw [hloc.fderiv_eq]; simp⟩
  have hF_dom : Integrable (fun q : Space3 ↦
      (Metric.closedBall (0 : Space3) S).indicator (fun _ ↦ max M_F 0) q) :=
    IntegrableOn.integrable_indicator
      (integrableOn_const (C := max M_F 0) measure_closedBall_lt_top.ne)
      measurableSet_closedBall
  have hf'_meas : AEStronglyMeasurable (f' 0) volume := by
    have hc : Continuous fun q : Space3 ↦ fderiv ℝ F (q + (0 : ℝ) • v) v :=
      ((hF.continuous_fderiv one_ne_zero).comp (continuous_id.add continuous_const)).clm_apply
        continuous_const
    exact hc.aestronglyMeasurable
  have h_hasDeriv : HasDerivAt (fun t : ℝ ↦ ∫ q : Space3, F (q + t • v))
      (∫ q : Space3, f' 0 q) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t q ↦ F (q + t • v))
      (F' := f') hball_mem ?_ ?_ hf'_meas ?_ hbound_int ?_).2
    · filter_upwards [hball_mem] with t _
      exact (hF.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    · refine hF_dom.mono
        (hF.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun q ↦ ?_)
      rw [zero_smul, add_zero]
      by_cases hq : q ∈ Metric.closedBall (0 : Space3) S
      · rw [Set.indicator_of_mem hq, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (le_max_right M_F 0)]
        have hq' : q ∈ Metric.closedBall (0 : Space3) (S + ‖v‖) :=
          Metric.closedBall_subset_closedBall (le_add_of_nonneg_right (norm_nonneg v)) hq
        exact (hM_F ⟨q, hq', rfl⟩).trans (le_max_left _ _)
      · have h0 := (h_vanish 0 q (Metric.mem_ball_self zero_lt_one) hq).1
        rw [zero_smul, add_zero] at h0
        simp [h0, hq]
    · refine ae_of_all _ fun q t ht ↦ ?_
      by_cases hq : q ∈ Metric.closedBall (0 : Space3) S
      · dsimp [bound]; rw [Set.indicator_of_mem hq]
        have htv : ‖t • v‖ ≤ ‖v‖ := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg v) ht.le
        have hqtv : q + t • v ∈ Metric.closedBall (0 : Space3) (S + ‖v‖) := by
          rw [Metric.mem_closedBall, dist_zero_right] at hq ⊢
          exact (norm_add_le q (t • v)).trans (add_le_add hq htv)
        have hbd : ‖fderiv ℝ F (q + t • v)‖ ≤ M₀ :=
          (hM ⟨q + t • v, hqtv, rfl⟩).trans (le_max_left _ _)
        dsimp [f']
        calc ‖fderiv ℝ F (q + t • v) v‖ ≤ ‖fderiv ℝ F (q + t • v)‖ * ‖v‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ M₀ * ‖v‖ := mul_le_mul_of_nonneg_right hbd (norm_nonneg v)
      · have h0 := (h_vanish t q ht hq).2
        dsimp [f', bound]; rw [h0, Set.indicator_of_notMem hq]; simp
    · refine ae_of_all _ fun q t _ ↦ ?_
      have hd1 : HasFDerivAt F (fderiv ℝ F (q + t • v)) (q + t • v) :=
        ((hF.differentiable one_ne_zero).differentiableAt).hasFDerivAt
      have hd2 : HasDerivAt (fun s : ℝ ↦ q + s • v) v t := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add q
      exact hd1.comp_hasDerivAt t hd2
  have h_const : HasDerivAt (fun t : ℝ ↦ ∫ q : Space3, F (q + t • v)) 0 0 := by
    have heq : (fun t : ℝ ↦ ∫ q : Space3, F (q + t • v)) = fun _ ↦ ∫ q : Space3, F q :=
      funext fun t ↦ integral_add_right_eq_self F (t • v)
    rw [heq]; exact hasDerivAt_const 0 _
  simpa [f'] using h_hasDeriv.unique h_const

private lemma eventually_notMem_phasePts {η : PhaseConfig} {p₀ : Space3 × Space3}
    (hp₀ : p₀ ∉ η.pts) : ∀ᶠ p' in 𝓝 p₀, p' ∉ η.pts := by
  have hcl := (η.finite_inter
    (Metric.isBounded_closedBall : IsBounded (Metric.closedBall p₀ 1))).isClosed
  filter_upwards [(Metric.isOpen_ball.sdiff hcl).mem_nhds
    ⟨Metric.mem_ball_self zero_lt_one, fun h ↦ hp₀ h.1⟩] with p' hp' hp'_in
  exact hp'.2 ⟨hp'_in, Metric.ball_subset_closedBall hp'.1⟩

private lemma continuous_pair_eval {H : Space3 → Space3 → Space3 → Space3 → ℝ}
    (hH : Continuous fun u : Fin 2 → Space3 × Space3 ↦ H (u 0).1 (u 1).1 (u 0).2 (u 1).2) :
    Continuous fun p : (Space3 × Space3) × (Space3 × Space3) ↦
      H p.1.1 p.2.1 p.1.2 p.2.2 := by
  have heq : (fun p : (Space3 × Space3) × (Space3 × Space3) ↦ H p.1.1 p.2.1 p.1.2 p.2.2) =
      (fun u : Fin 2 → Space3 × Space3 ↦ H (u 0).1 (u 1).1 (u 0).2 (u 1).2) ∘
        fun p : (Space3 × Space3) × (Space3 × Space3) ↦ pairTuple p.1 p.2 :=
    funext fun p ↦ by simp [pairTuple_zero, pairTuple_one]
  rw [heq]
  refine hH.comp (continuous_pi fun i ↦ ?_)
  by_cases hi : i = 0
  · subst hi; simp only [pairTuple_zero]
    exact (continuous_fst : Continuous fun p : (Space3 × Space3) × (Space3 × Space3) ↦ p.1)
  · have hi1 : i = 1 := by omega
    subst hi1; simp only [pairTuple_one]
    exact (continuous_snd : Continuous fun p : (Space3 × Space3) × (Space3 × Space3) ↦ p.2)

private lemma sum_distinctTuples_eq_sigma {ω : PhaseConfig} {R : ℝ}
    {S_ω : Finset ω.pts} (hSω : ∀ p : ω.pts, p ∈ S_ω ↔ p.1.1 ∈ Metric.ball (0 : Space3) R)
    {S2 : Finset (distinctTuples 2 ω.pts)}
    (hS2 : ∀ t : distinctTuples 2 ω.pts, t ∈ S2 ↔
      (t.1 0).1 ∈ Metric.ball (0 : Space3) R ∧ (t.1 1).1 ∈ Metric.ball (0 : Space3) R)
    (G : Space3 × Space3 → Space3 × Space3 → ℝ) :
    ∑ t ∈ S2, G (t.1 0) (t.1 1) = ∑ p ∈ S_ω, ∑ y ∈ S_ω with y ≠ p, G p.1 y.1 := by
  symm; rw [Finset.sum_sigma']; symm
  refine Finset.sum_bij (s := S2) (t := S_ω.sigma fun p ↦ S_ω.filter (· ≠ p))
    (fun t _ ↦ ⟨⟨t.1 0, (mem_distinctTuples_iff.mp t.2).2 ⟨0, rfl⟩⟩,
      ⟨t.1 1, (mem_distinctTuples_iff.mp t.2).2 ⟨1, rfl⟩⟩⟩)
    (fun t ht ↦ by
      have ht' := (hS2 t).mp ht
      refine Finset.mem_sigma.mpr ⟨(hSω _).mpr ht'.1,
        Finset.mem_filter.mpr ⟨(hSω _).mpr ht'.2, fun heq ↦ ?_⟩⟩
      have h01 : t.1 0 = t.1 1 := congrArg Subtype.val heq.symm
      have : (0 : Fin 2) = 1 := (mem_distinctTuples_iff.mp t.2).1 h01
      omega)
    (fun a _ b _ h ↦ Subtype.ext (funext fun i ↦ by
      fin_cases i
      · exact congrArg (fun z ↦ z.1.1) h
      · exact congrArg (fun z ↦ z.2.1) h))
    (fun z hz ↦ by
      simp only [Finset.mem_sigma, Finset.mem_filter] at hz
      rcases z with ⟨z₁, z₂⟩
      have hne : z₁.1 ≠ z₂.1 := fun h ↦ hz.2.2 (Subtype.ext h).symm
      have ht_mem : pairTuple z₁.1 z₂.1 ∈ distinctTuples 2 ω.pts :=
        mem_distinctTuples_iff.mpr ⟨Fin.forall_fin_two.mpr
          ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ rfl, fun hij ↦ by
            rw [pairTuple_zero, pairTuple_one] at hij; exact absurd hij hne⟩,
           Fin.forall_fin_two.mpr ⟨fun hij ↦ by
            rw [pairTuple_one, pairTuple_zero] at hij; exact absurd hij hne.symm, fun _ ↦ rfl⟩⟩,
          fun x hx ↦ by
            rcases hx with ⟨i, rfl⟩
            revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
            · rw [pairTuple_zero]; exact z₁.2
            · rw [pairTuple_one]; exact z₂.2⟩
      refine ⟨⟨pairTuple z₁.1 z₂.1, ht_mem⟩, ?_, ?_⟩
      · exact (hS2 _).mpr ⟨by dsimp only; rw [pairTuple_zero]; exact (hSω _).mp hz.1,
          by dsimp only; rw [pairTuple_one]; exact (hSω _).mp hz.2.1⟩
      · exact Sigma.ext (Subtype.ext (pairTuple_zero _ _))
          (heq_of_eq (Subtype.ext (pairTuple_one _ _))))
    (fun _ _ ↦ rfl)

private lemma idealGas_pairKernel_integrability {A : ℝ} (hA : 0 < A) (u₀ : Space3) {R C : ℝ}
    (hC : 0 ≤ C) {H : Space3 → Space3 → Space3 → Space3 → ℝ}
    (hHc : Continuous fun u : Fin 2 → Space3 × Space3 ↦ H (u 0).1 (u 1).1 (u 0).2 (u 1).2)
    (hHsupp : ∀ q₀ q₁ v₀ v₁, R + 1 ≤ ‖q₀‖ ∨ R + 1 ≤ ‖q₁‖ → H q₀ q₁ v₀ v₁ = 0)
    (hHbd : ∀ q₀ q₁ v₀ v₁, |H q₀ q₁ v₀ v₁| ≤ (4 * C) * (1 + ‖v₀‖ ^ 2) * (1 + ‖v₁‖ ^ 2)) :
    (∀ q₀ q₁ v₀, Integrable fun v₁ ↦ H q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ *
      maxwellianVelDensity A u₀ v₁) ∧
    (∀ q₀ q₁, Integrable fun v₀ ↦ ∫ v₁, H q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ *
      maxwellianVelDensity A u₀ v₁) ∧
    (∀ q₀, Integrable fun q₁ ↦ ∫ v₀, ∫ v₁, H q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ *
      maxwellianVelDensity A u₀ v₁) ∧
    Integrable (fun q₀ ↦ ∫ q₁, ∫ v₀, ∫ v₁, H q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ *
      maxwellianVelDensity A u₀ v₁) ∧
    (∀ q₀ q₁, Integrable fun v : Space3 × Space3 ↦ H q₀ q₁ v.1 v.2 *
      maxwellianVelDensity A u₀ v.1 * maxwellianVelDensity A u₀ v.2) ∧
    (∀ q₀, Integrable fun x : Space3 × (Space3 × Space3) ↦ H q₀ x.1 x.2.1 x.2.2 *
      maxwellianVelDensity A u₀ x.2.1 * maxwellianVelDensity A u₀ x.2.2) ∧
    Integrable fun x : Space3 × (Space3 × (Space3 × Space3)) ↦
      H x.1 x.2.1 x.2.2.1 x.2.2.2 * maxwellianVelDensity A u₀ x.2.2.1 *
        maxwellianVelDensity A u₀ x.2.2.2 := by
  have hvel2 : Integrable fun v : Space3 ↦ (1 + ‖v‖ ^ 2) * maxwellianVelDensity A u₀ v := by
    have h0 := integrable_maxwellianVelDensity hA u₀
    have h2 := integrable_norm_pow_mul_maxwellianVelDensity hA u₀ 2
    exact (h0.add h2).congr (ae_of_all _ fun v ↦ by simp only [Pi.add_apply]; ring)
  have hq1_int : Integrable fun q : Space3 ↦
      (Metric.ball (0 : Space3) (R + 1)).indicator (fun _ ↦ (1 : ℝ)) q :=
    IntegrableOn.integrable_indicator
      (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) measurableSet_ball
  have hC4 : 0 ≤ 4 * C := mul_nonneg (by norm_num) hC
  let Ivel2 : ℝ := ∫ v : Space3, (1 + ‖v‖ ^ 2) * maxwellianVelDensity A u₀ v
  have hI_nn : 0 ≤ Ivel2 := integral_nonneg fun v ↦
    mul_nonneg (by positivity) (maxwellianVelDensity_nonneg hA.le u₀ v)
  have hH_pair := continuous_pair_eval hHc
  have h_pt_bd : ∀ q₀ q₁ v₀ v₁,
      ‖H q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁‖ ≤
        4 * C * (1 + ‖v₀‖ ^ 2) * maxwellianVelDensity A u₀ v₀ *
          ((1 + ‖v₁‖ ^ 2) * maxwellianVelDensity A u₀ v₁) := fun q₀ q₁ v₀ v₁ ↦ by
    have hM0 := maxwellianVelDensity_nonneg hA.le u₀ v₀
    have hM1 := maxwellianVelDensity_nonneg hA.le u₀ v₁
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM0, abs_of_nonneg hM1]
    calc |H q₀ q₁ v₀ v₁| * maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁
        ≤ (4 * C) * (1 + ‖v₀‖ ^ 2) * (1 + ‖v₁‖ ^ 2) *
            maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hHbd q₀ q₁ v₀ v₁) hM0) hM1
      _ = 4 * C * (1 + ‖v₀‖ ^ 2) * maxwellianVelDensity A u₀ v₀ *
            ((1 + ‖v₁‖ ^ 2) * maxwellianVelDensity A u₀ v₁) := by ring
  have h_v1 : ∀ q₀ q₁ v₀, Integrable fun v₁ ↦ H q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ *
      maxwellianVelDensity A u₀ v₁ := fun q₀ q₁ v₀ ↦ by
    have hm1 : Continuous fun v₁ ↦ H q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ *
        maxwellianVelDensity A u₀ v₁ :=
      ((hH_pair.comp ((continuous_const.prodMk continuous_const).prodMk
        (continuous_const.prodMk continuous_id))).mul continuous_const).mul
        (continuous_maxwellianVelDensity A u₀)
    have hM0 := maxwellianVelDensity_nonneg hA.le u₀ v₀
    refine (hvel2.const_mul (4 * C * (1 + ‖v₀‖ ^ 2) * maxwellianVelDensity A u₀ v₀)).mono
      hm1.aestronglyMeasurable (ae_of_all _ fun v₁ ↦ ?_)
    have hM1 := maxwellianVelDensity_nonneg hA.le u₀ v₁
    have hrhs : 0 ≤ 4 * C * (1 + ‖v₀‖ ^ 2) * maxwellianVelDensity A u₀ v₀ *
        ((1 + ‖v₁‖ ^ 2) * maxwellianVelDensity A u₀ v₁) :=
      mul_nonneg (mul_nonneg (mul_nonneg hC4 (by positivity)) hM0) (mul_nonneg (by positivity) hM1)
    rw [Real.norm_eq_abs (4 * C * (1 + ‖v₀‖ ^ 2) * maxwellianVelDensity A u₀ v₀ * _),
      abs_of_nonneg hrhs]
    exact h_pt_bd q₀ q₁ v₀ v₁
  have h_v1_le : ∀ q₀ q₁ v₀,
      ‖∫ v₁, H q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁‖ ≤
        4 * C * Ivel2 * ((1 + ‖v₀‖ ^ 2) * maxwellianVelDensity A u₀ v₀) := fun q₀ q₁ v₀ ↦ by
    have hM0 := maxwellianVelDensity_nonneg hA.le u₀ v₀
    calc ‖∫ v₁, H q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁‖
        ≤ ∫ v₁, ‖H q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v₁, 4 * C * (1 + ‖v₀‖ ^ 2) * maxwellianVelDensity A u₀ v₀ *
            ((1 + ‖v₁‖ ^ 2) * maxwellianVelDensity A u₀ v₁) :=
          integral_mono (h_v1 q₀ q₁ v₀).norm
            (hvel2.const_mul (4 * C * (1 + ‖v₀‖ ^ 2) * maxwellianVelDensity A u₀ v₀))
            fun v₁ ↦ h_pt_bd q₀ q₁ v₀ v₁
      _ = 4 * C * Ivel2 * ((1 + ‖v₀‖ ^ 2) * maxwellianVelDensity A u₀ v₀) := by
          rw [integral_const_mul]; dsimp [Ivel2]; ring
  have h_v0 : ∀ q₀ q₁, Integrable fun v₀ ↦ ∫ v₁, H q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ *
      maxwellianVelDensity A u₀ v₁ := fun q₀ q₁ ↦ by
    have hm0 : Measurable fun v₀ ↦ ∫ v₁, H q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ *
        maxwellianVelDensity A u₀ v₁ := by
      refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right ?_)
      exact (((hH_pair.comp ((continuous_const.prodMk continuous_fst).prodMk
        (continuous_const.prodMk continuous_snd))).mul
        ((continuous_maxwellianVelDensity A u₀).comp continuous_fst)).mul
        ((continuous_maxwellianVelDensity A u₀).comp continuous_snd)).stronglyMeasurable
    refine (hvel2.const_mul (4 * C * Ivel2)).mono hm0.aestronglyMeasurable
      (ae_of_all _ fun v₀ ↦ ?_)
    have hM0 := maxwellianVelDensity_nonneg hA.le u₀ v₀
    have hrhs : 0 ≤ 4 * C * Ivel2 * ((1 + ‖v₀‖ ^ 2) * maxwellianVelDensity A u₀ v₀) :=
      mul_nonneg (mul_nonneg hC4 hI_nn) (mul_nonneg (by positivity) hM0)
    rw [Real.norm_eq_abs (4 * C * _ * _), abs_of_nonneg hrhs]
    exact h_v1_le q₀ q₁ v₀
  have h_v0_le : ∀ q₀ q₁,
      ‖∫ v₀, ∫ v₁, H q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁‖ ≤
        4 * C * Ivel2 * Ivel2 := fun q₀ q₁ ↦ by
    calc ‖∫ v₀, ∫ v₁, H q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁‖
        ≤ ∫ v₀, ‖∫ v₁, H q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ *
            maxwellianVelDensity A u₀ v₁‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v₀, 4 * C * Ivel2 * ((1 + ‖v₀‖ ^ 2) * maxwellianVelDensity A u₀ v₀) :=
          integral_mono (h_v0 q₀ q₁).norm (hvel2.const_mul (4 * C * Ivel2)) (h_v1_le q₀ q₁)
      _ = 4 * C * Ivel2 * Ivel2 := by rw [integral_const_mul]
  have h_q1 : ∀ q₀, Integrable fun q₁ ↦ ∫ v₀, ∫ v₁, H q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ *
      maxwellianVelDensity A u₀ v₁ := fun q₀ ↦ by
    have hm1 : Measurable fun q₁ ↦ ∫ v₀, ∫ v₁, H q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ *
        maxwellianVelDensity A u₀ v₁ := by
      refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right ?_)
      refine StronglyMeasurable.integral_prod_right ?_
      exact (((hH_pair.comp ((continuous_const.prodMk (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).mul
        ((continuous_maxwellianVelDensity A u₀).comp (continuous_snd.comp continuous_fst))).mul
        ((continuous_maxwellianVelDensity A u₀).comp continuous_snd)).stronglyMeasurable
    refine (hq1_int.const_mul (4 * C * Ivel2 * Ivel2)).mono hm1.aestronglyMeasurable
      (ae_of_all _ fun q₁ ↦ ?_)
    by_cases hq : q₁ ∈ Metric.ball (0 : Space3) (R + 1)
    · have hrhs : 0 ≤ 4 * C * Ivel2 * Ivel2 := mul_nonneg (mul_nonneg hC4 hI_nn) hI_nn
      rw [Set.indicator_of_mem hq, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrhs]
      exact h_v0_le q₀ q₁
    · rw [Metric.mem_ball, dist_zero_right, not_lt] at hq
      have h0 : ∀ v₀ v₁, H q₀ q₁ v₀ v₁ = 0 := fun v₀ v₁ ↦ hHsupp q₀ q₁ v₀ v₁ (Or.inr hq)
      simp [h0, by simpa [Metric.mem_ball, dist_zero_right] using hq]
  have h_q0 : Integrable fun q₀ ↦ ∫ q₁, ∫ v₀, ∫ v₁, H q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ *
      maxwellianVelDensity A u₀ v₁ := by
    have hm0 : Measurable fun q₀ ↦ ∫ q₁, ∫ v₀, ∫ v₁, H q₀ q₁ v₀ v₁ *
        maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁ := by
      refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right ?_)
      refine StronglyMeasurable.integral_prod_right ?_
      refine StronglyMeasurable.integral_prod_right ?_
      exact (((hH_pair.comp (((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd))).mul
        ((continuous_maxwellianVelDensity A u₀).comp (continuous_snd.comp continuous_fst))).mul
        ((continuous_maxwellianVelDensity A u₀).comp continuous_snd)).stronglyMeasurable
    let Iq := volume.real (Metric.ball (0 : Space3) (R + 1))
    refine (hq1_int.const_mul (4 * C * Ivel2 * Ivel2 * Iq)).mono hm0.aestronglyMeasurable
      (ae_of_all _ fun q₀ ↦ ?_)
    by_cases hq : q₀ ∈ Metric.ball (0 : Space3) (R + 1)
    · have hrhs : 0 ≤ 4 * C * Ivel2 * Ivel2 * Iq :=
        mul_nonneg (mul_nonneg (mul_nonneg hC4 hI_nn) hI_nn) ENNReal.toReal_nonneg
      rw [Set.indicator_of_mem hq, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrhs]
      calc ‖∫ q₁, ∫ v₀, ∫ v₁, H q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ *
            maxwellianVelDensity A u₀ v₁‖
          ≤ ∫ q₁, ‖∫ v₀, ∫ v₁, H q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ *
              maxwellianVelDensity A u₀ v₁‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ q₁, 4 * C * Ivel2 * Ivel2 *
              (Metric.ball (0 : Space3) (R + 1)).indicator (fun _ ↦ (1 : ℝ)) q₁ :=
            integral_mono (h_q1 q₀).norm (hq1_int.const_mul (4 * C * Ivel2 * Ivel2)) fun q₁ ↦ by
              by_cases hq₁ : q₁ ∈ Metric.ball (0 : Space3) (R + 1)
              · rw [Set.indicator_of_mem hq₁, mul_one]; exact h_v0_le q₀ q₁
              · rw [Metric.mem_ball, dist_zero_right, not_lt] at hq₁
                have h0 : ∀ v₀ v₁, H q₀ q₁ v₀ v₁ = 0 := fun v₀ v₁ ↦ hHsupp q₀ q₁ v₀ v₁ (Or.inr hq₁)
                simp [h0, by simpa [Metric.mem_ball, dist_zero_right] using hq₁]
        _ = 4 * C * Ivel2 * Ivel2 * Iq := by
            rw [integral_const_mul, integral_indicator measurableSet_ball, setIntegral_const,
              smul_eq_mul, mul_one]
    · rw [Metric.mem_ball, dist_zero_right, not_lt] at hq
      have h0 : ∀ q₁ v₀ v₁, H q₀ q₁ v₀ v₁ = 0 := fun q₁ v₀ v₁ ↦ hHsupp q₀ q₁ v₀ v₁ (Or.inl hq)
      simp [h0, by simpa [Metric.mem_ball, dist_zero_right] using hq]
  have h_int_2 : ∀ q₀ q₁, Integrable fun v : Space3 × Space3 ↦
      H q₀ q₁ v.1 v.2 * maxwellianVelDensity A u₀ v.1 * maxwellianVelDensity A u₀ v.2 :=
    fun q₀ q₁ ↦ by
      have hc : Continuous fun v : Space3 × Space3 ↦
          H q₀ q₁ v.1 v.2 * maxwellianVelDensity A u₀ v.1 * maxwellianVelDensity A u₀ v.2 :=
        ((hH_pair.comp ((continuous_const.prodMk continuous_fst).prodMk
          (continuous_const.prodMk continuous_snd))).mul
          ((continuous_maxwellianVelDensity A u₀).comp continuous_fst)).mul
          ((continuous_maxwellianVelDensity A u₀).comp continuous_snd)
      refine ((hvel2.mul_prod hvel2).const_mul (4 * C)).mono hc.aestronglyMeasurable
        (ae_of_all _ fun ⟨v₀, v₁⟩ ↦ ?_)
      have hM0 := maxwellianVelDensity_nonneg hA.le u₀ v₀
      have hM1 := maxwellianVelDensity_nonneg hA.le u₀ v₁
      have hrhs : 0 ≤ 4 * C * (((1 + ‖v₀‖ ^ 2) * maxwellianVelDensity A u₀ v₀) *
          ((1 + ‖v₁‖ ^ 2) * maxwellianVelDensity A u₀ v₁)) :=
        mul_nonneg hC4
          (mul_nonneg (mul_nonneg (by positivity) hM0) (mul_nonneg (by positivity) hM1))
      rw [Real.norm_eq_abs (4 * C * _), abs_of_nonneg hrhs]
      exact (h_pt_bd q₀ q₁ v₀ v₁).trans_eq (by ring)
  have h_int_3 : ∀ q₀, Integrable fun x : Space3 × (Space3 × Space3) ↦
      H q₀ x.1 x.2.1 x.2.2 * maxwellianVelDensity A u₀ x.2.1 *
        maxwellianVelDensity A u₀ x.2.2 :=
    fun q₀ ↦ by
      have hc : Continuous fun x : Space3 × (Space3 × Space3) ↦
          H q₀ x.1 x.2.1 x.2.2 * maxwellianVelDensity A u₀ x.2.1 *
            maxwellianVelDensity A u₀ x.2.2 :=
        ((hH_pair.comp ((continuous_const.prodMk (continuous_fst.comp continuous_snd)).prodMk
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).mul
          ((continuous_maxwellianVelDensity A u₀).comp (continuous_fst.comp continuous_snd))).mul
          ((continuous_maxwellianVelDensity A u₀).comp (continuous_snd.comp continuous_snd))
      refine ((hq1_int.mul_prod (hvel2.mul_prod hvel2)).const_mul (4 * C)).mono
        hc.aestronglyMeasurable (ae_of_all _ fun ⟨q₁, v₀, v₁⟩ ↦ ?_)
      have hM0 := maxwellianVelDensity_nonneg hA.le u₀ v₀
      have hM1 := maxwellianVelDensity_nonneg hA.le u₀ v₁
      by_cases hq : q₁ ∈ Metric.ball (0 : Space3) (R + 1)
      · have hrhs : 0 ≤ 4 * C * (1 * (((1 + ‖v₀‖ ^ 2) * maxwellianVelDensity A u₀ v₀) *
            ((1 + ‖v₁‖ ^ 2) * maxwellianVelDensity A u₀ v₁))) :=
          mul_nonneg hC4 (mul_nonneg zero_le_one (mul_nonneg (mul_nonneg (by positivity) hM0)
            (mul_nonneg (by positivity) hM1)))
        rw [Real.norm_eq_abs (4 * C * _), Set.indicator_of_mem hq, abs_of_nonneg hrhs, one_mul]
        exact (h_pt_bd q₀ q₁ v₀ v₁).trans_eq (by ring)
      · rw [Metric.mem_ball, dist_zero_right, not_lt] at hq
        simp [hHsupp q₀ q₁ v₀ v₁ (Or.inr hq),
          by simpa [Metric.mem_ball, dist_zero_right] using hq]
  have h_int_4D : Integrable fun x : Space3 × (Space3 × (Space3 × Space3)) ↦
      H x.1 x.2.1 x.2.2.1 x.2.2.2 * maxwellianVelDensity A u₀ x.2.2.1 *
        maxwellianVelDensity A u₀ x.2.2.2 := by
    have hc : Continuous fun x : Space3 × (Space3 × (Space3 × Space3)) ↦
        H x.1 x.2.1 x.2.2.1 x.2.2.2 * maxwellianVelDensity A u₀ x.2.2.1 *
          maxwellianVelDensity A u₀ x.2.2.2 :=
      ((hH_pair.comp ((continuous_fst.prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))).mul
        ((continuous_maxwellianVelDensity A u₀).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))).mul
        ((continuous_maxwellianVelDensity A u₀).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    refine ((hq1_int.mul_prod (hq1_int.mul_prod (hvel2.mul_prod hvel2))).const_mul (4 * C)).mono
      hc.aestronglyMeasurable (ae_of_all _ fun ⟨q₀, q₁, v₀, v₁⟩ ↦ ?_)
    have hM0 := maxwellianVelDensity_nonneg hA.le u₀ v₀
    have hM1 := maxwellianVelDensity_nonneg hA.le u₀ v₁
    by_cases hq : q₀ ∈ Metric.ball (0 : Space3) (R + 1) ∧ q₁ ∈ Metric.ball (0 : Space3) (R + 1)
    · have hrhs : 0 ≤ 4 * C * (1 * (1 * (((1 + ‖v₀‖ ^ 2) * maxwellianVelDensity A u₀ v₀) *
          ((1 + ‖v₁‖ ^ 2) * maxwellianVelDensity A u₀ v₁)))) :=
        mul_nonneg hC4 (mul_nonneg zero_le_one (mul_nonneg zero_le_one
          (mul_nonneg (mul_nonneg (by positivity) hM0) (mul_nonneg (by positivity) hM1))))
      rw [Real.norm_eq_abs (4 * C * _), Set.indicator_of_mem hq.1, Set.indicator_of_mem hq.2,
        abs_of_nonneg hrhs, one_mul, one_mul]
      exact (h_pt_bd q₀ q₁ v₀ v₁).trans_eq (by ring)
    · have hq' : R + 1 ≤ ‖q₀‖ ∨ R + 1 ≤ ‖q₁‖ := by
        by_contra hnot; rw [not_or, not_le, not_le] at hnot
        exact hq ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hnot.1,
          by simpa only [Metric.mem_ball, dist_zero_right] using hnot.2⟩
      rw [hHsupp q₀ q₁ v₀ v₁ hq', zero_mul, zero_mul, norm_zero]
      exact norm_nonneg _
  exact ⟨h_v1, h_v0, h_q1, h_q0, h_int_2, h_int_3, h_int_4D⟩

private lemma idealGas_phaseConfigLiouville_integrable_and_integral_eq_zero {A : ℝ} (hA : 0 < A)
    (u₀ : Space3) {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) {g : PhaseConfig → ℝ} (hg : IsSmoothLocalObservable g) :
    let P := poissonConfigMeasure ρ₀.toNNReal (idealGasRefMeasure A u₀)
    Integrable (phaseConfigLiouville (fun _ ↦ 0) g) P ∧
      ∫ ω, phaseConfigLiouville (fun _ ↦ 0) g ω ∂P = 0 := by
  intro P
  rw [isSmoothLocalObservable_iff] at hg
  rcases hg with ⟨f₁, f₂, R, C, rfl, hR, hC, hf₁, hf₂, hf₁_supp, hf₂_supp, _, hf₁_dq, _,
    _, hf₂_df⟩
  let F₁ : Space3 × Space3 → ℝ := fun p ↦ fderiv ℝ (fun q' ↦ f₁ (q', p.2)) p.1 p.2
  let DF0 : Space3 → Space3 → Space3 → Space3 → ℝ := fun q₀ q₁ v₀ v₁ ↦
    fderiv ℝ (fun q' ↦ f₂ (pairTuple (q', v₀) (q₁, v₁))) q₀ v₀
  let DF1 : Space3 → Space3 → Space3 → Space3 → ℝ := fun q₀ q₁ v₀ v₁ ↦
    fderiv ℝ (fun q' ↦ f₂ (pairTuple (q₀, v₀) (q', v₁))) q₁ v₁
  let F₂ : (Fin 2 → Space3 × Space3) → ℝ := fun u ↦
    DF0 (u 0).1 (u 1).1 (u 0).2 (u 1).2 + DF1 (u 0).1 (u 1).1 (u 0).2 (u 1).2
  have hF₁_eq : ∀ q v : Space3,
      F₁ (q, v) = (fderiv ℝ f₁ (q, v)) (v, (0 : Space3)) := fun q v ↦ by
    have hd : HasFDerivAt (fun q' : Space3 ↦ f₁ (q', v))
        ((fderiv ℝ f₁ (q, v)).comp (ContinuousLinearMap.inl ℝ Space3 Space3)) q :=
      ((hf₁.differentiable one_ne_zero).differentiableAt).hasFDerivAt.comp q
        ((hasFDerivAt_id q).prodMk (hasFDerivAt_const v q))
    simpa [F₁] using congrArg (fun L : Space3 →L[ℝ] ℝ ↦ L v) hd.fderiv
  have hF₁_cont : Continuous F₁ := by
    rw [show F₁ = fun p : Space3 × Space3 ↦ (fderiv ℝ f₁ p) (p.2, (0 : Space3)) from
      funext fun ⟨q, v⟩ ↦ hF₁_eq q v]
    exact (hf₁.continuous_fderiv one_ne_zero).clm_apply (continuous_snd.prodMk continuous_const)
  have hF₁_supp : ∀ q v, R + 1 ≤ ‖q‖ → F₁ (q, v) = 0 := fun q v hq ↦ by
    have hloc : (fun q' ↦ f₁ (q', v)) =ᶠ[𝓝 q] fun _ ↦ 0 := by
      filter_upwards
        [((Metric.isClosed_closedBall (x := (0 : Space3)) (ε := R)).isOpen_compl).mem_nhds
          (by simpa [Metric.mem_closedBall, dist_zero_right] using (by linarith : R < ‖q‖))]
        with q' hq'
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hq'
      exact hf₁_supp q' v hq'.le
    dsimp [F₁]; rw [hloc.fderiv_eq]; simp
  have hF₁_bd : ∀ q v, |F₁ (q, v)| ≤ (2 * C) * (1 + ‖v‖ ^ 4) := fun q v ↦ by
    have h1 : |F₁ (q, v)| ≤ ‖fderiv ℝ (fun q' ↦ f₁ (q', v)) q‖ * ‖v‖ := by
      simpa [F₁, Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fun q' ↦ f₁ (q', v)) q) v
    have h2 : (1 + ‖v‖ ^ 3) * ‖v‖ ≤ 2 * (1 + ‖v‖ ^ 4) := by
      have hv : 0 ≤ ‖v‖ := norm_nonneg v
      have h_lin : ‖v‖ ≤ 1 + ‖v‖ ^ 4 := by
        rcases le_total ‖v‖ 1 with hv1 | hv1
        · linarith [pow_nonneg hv 4]
        · linarith [le_self_pow₀ hv1 (by norm_num : 4 ≠ 0)]
      nlinarith
    calc |F₁ (q, v)| ≤ ‖fderiv ℝ (fun q' ↦ f₁ (q', v)) q‖ * ‖v‖ := h1
      _ ≤ (C * (1 + ‖v‖ ^ 3)) * ‖v‖ := mul_le_mul_of_nonneg_right (hf₁_dq q v) (norm_nonneg v)
      _ = C * ((1 + ‖v‖ ^ 3) * ‖v‖) := mul_assoc _ _ _
      _ ≤ C * (2 * (1 + ‖v‖ ^ 4)) := mul_le_mul_of_nonneg_left h2 hC
      _ = (2 * C) * (1 + ‖v‖ ^ 4) := by ring
  have hDF0_eq : ∀ u : Fin 2 → Space3 × Space3,
      DF0 (u 0).1 (u 1).1 (u 0).2 (u 1).2 =
        (fderiv ℝ f₂ u) (Function.update 0 0 ((u 0).2, (0 : Space3))) := fun u ↦ by
    let L0 : Space3 →L[ℝ] (Fin 2 → Space3 × Space3) :=
      ContinuousLinearMap.pi fun i ↦ if i = 0 then
        (ContinuousLinearMap.id ℝ Space3).prod (0 : Space3 →L[ℝ] Space3) else 0
    have hp0 : (fun q' : Space3 ↦ pairTuple (q', (u 0).2) ((u 1).1, (u 1).2)) =
        fun q' i ↦ if i = 0 then (q', (u 0).2) else ((u 1).1, (u 1).2) :=
      funext fun q' ↦ funext fun i ↦ by fin_cases i <;> simp [pairTuple_zero, pairTuple_one]
    have ha0 : HasFDerivAt
        (fun q' : Space3 ↦ pairTuple (q', (u 0).2) ((u 1).1, (u 1).2)) L0 (u 0).1 := by
      rw [hp0]
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · simpa [L0] using (hasFDerivAt_id (u 0).1).prodMk (hasFDerivAt_const (u 0).2 (u 0).1)
      · simpa [L0] using hasFDerivAt_const ((u 1).1, (u 1).2) (u 0).1
    have hu_eq : pairTuple ((u 0).1, (u 0).2) ((u 1).1, (u 1).2) = u :=
      funext fun i ↦ by fin_cases i <;> simp [pairTuple_zero, pairTuple_one]
    have hfd : HasFDerivAt f₂ (fderiv ℝ f₂ u)
        (pairTuple ((u 0).1, (u 0).2) ((u 1).1, (u 1).2)) := by
      rw [hu_eq]
      exact ((hf₂.differentiable one_ne_zero).differentiableAt).hasFDerivAt
    have hcomp := hfd.comp (u 0).1 ha0
    dsimp [DF0]
    rw [show (fun q' : Space3 ↦ f₂ (pairTuple (q', (u 0).2) ((u 1).1, (u 1).2))) =
        f₂ ∘ (fun q' : Space3 ↦ pairTuple (q', (u 0).2) ((u 1).1, (u 1).2)) from rfl,
      hcomp.fderiv, ContinuousLinearMap.comp_apply]
    congr 1; funext i; fin_cases i <;> dsimp only [L0] <;> simp
  have hDF1_eq : ∀ u : Fin 2 → Space3 × Space3,
      DF1 (u 0).1 (u 1).1 (u 0).2 (u 1).2 =
        (fderiv ℝ f₂ u) (Function.update 0 1 ((u 1).2, (0 : Space3))) := fun u ↦ by
    let L1 : Space3 →L[ℝ] (Fin 2 → Space3 × Space3) :=
      ContinuousLinearMap.pi fun i ↦ if i = 1 then
        (ContinuousLinearMap.id ℝ Space3).prod (0 : Space3 →L[ℝ] Space3) else 0
    have hp1 : (fun q' : Space3 ↦ pairTuple ((u 0).1, (u 0).2) (q', (u 1).2)) =
        fun q' i ↦ if i = 1 then (q', (u 1).2) else ((u 0).1, (u 0).2) :=
      funext fun q' ↦ funext fun i ↦ by fin_cases i <;> simp [pairTuple_zero, pairTuple_one]
    have ha1 : HasFDerivAt
        (fun q' : Space3 ↦ pairTuple ((u 0).1, (u 0).2) (q', (u 1).2)) L1 (u 1).1 := by
      rw [hp1]
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · simpa [L1] using hasFDerivAt_const ((u 0).1, (u 0).2) (u 1).1
      · simpa [L1] using (hasFDerivAt_id (u 1).1).prodMk (hasFDerivAt_const (u 1).2 (u 1).1)
    have hu_eq : pairTuple ((u 0).1, (u 0).2) ((u 1).1, (u 1).2) = u :=
      funext fun i ↦ by fin_cases i <;> simp [pairTuple_zero, pairTuple_one]
    have hfd : HasFDerivAt f₂ (fderiv ℝ f₂ u)
        (pairTuple ((u 0).1, (u 0).2) ((u 1).1, (u 1).2)) := by
      rw [hu_eq]
      exact ((hf₂.differentiable one_ne_zero).differentiableAt).hasFDerivAt
    have hcomp := hfd.comp (u 1).1 ha1
    dsimp [DF1]
    rw [show (fun q' : Space3 ↦ f₂ (pairTuple ((u 0).1, (u 0).2) (q', (u 1).2))) =
        f₂ ∘ (fun q' : Space3 ↦ pairTuple ((u 0).1, (u 0).2) (q', (u 1).2)) from rfl,
      hcomp.fderiv, ContinuousLinearMap.comp_apply]
    congr 1; funext i; fin_cases i <;> dsimp only [L1] <;> simp
  have hDF0_cont : Continuous fun u : Fin 2 → Space3 × Space3 ↦
      DF0 (u 0).1 (u 1).1 (u 0).2 (u 1).2 := by
    rw [show (fun u : Fin 2 → Space3 × Space3 ↦ DF0 (u 0).1 (u 1).1 (u 0).2 (u 1).2) =
        fun u ↦ (fderiv ℝ f₂ u) (Function.update 0 0 ((u 0).2, (0 : Space3))) from funext hDF0_eq]
    have hc0 : Continuous fun u : Fin 2 → Space3 × Space3 ↦
        Function.update (0 : Fin 2 → Space3 × Space3) 0 ((u 0).2, (0 : Space3)) :=
      continuous_pi fun i ↦ by
        fin_cases i <;> [exact (continuous_snd.comp (continuous_apply 0)).prodMk continuous_const;
          exact continuous_const]
    exact (hf₂.continuous_fderiv one_ne_zero).clm_apply hc0
  have hDF1_cont : Continuous fun u : Fin 2 → Space3 × Space3 ↦
      DF1 (u 0).1 (u 1).1 (u 0).2 (u 1).2 := by
    rw [show (fun u : Fin 2 → Space3 × Space3 ↦ DF1 (u 0).1 (u 1).1 (u 0).2 (u 1).2) =
        fun u ↦ (fderiv ℝ f₂ u) (Function.update 0 1 ((u 1).2, (0 : Space3))) from funext hDF1_eq]
    have hc1 : Continuous fun u : Fin 2 → Space3 × Space3 ↦
        Function.update (0 : Fin 2 → Space3 × Space3) 1 ((u 1).2, (0 : Space3)) :=
      continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_const;
          exact (continuous_snd.comp (continuous_apply 1)).prodMk continuous_const]
    exact (hf₂.continuous_fderiv one_ne_zero).clm_apply hc1
  have hDF_supp : ∀ q₀ q₁ v₀ v₁, R + 1 ≤ ‖q₀‖ ∨ R + 1 ≤ ‖q₁‖ →
      DF0 q₀ q₁ v₀ v₁ = 0 ∧ DF1 q₀ q₁ v₀ v₁ = 0 := fun q₀ q₁ v₀ v₁ hq ↦ by
    refine ⟨?_, ?_⟩
    · rcases hq with h0 | h1
      · have hloc : (fun q' ↦ f₂ (pairTuple (q', v₀) (q₁, v₁))) =ᶠ[𝓝 q₀] fun _ ↦ 0 := by
          filter_upwards
            [((Metric.isClosed_closedBall (x := (0 : Space3)) (ε := R)).isOpen_compl).mem_nhds
              (by simpa [Metric.mem_closedBall, dist_zero_right] using (by linarith : R < ‖q₀‖))]
            with q' hq'
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hq'
          exact hf₂_supp _ (Or.inl (by simpa [pairTuple_zero] using hq'.le))
        dsimp [DF0]; rw [hloc.fderiv_eq]; simp
      · have hc : (fun q' ↦ f₂ (pairTuple (q', v₀) (q₁, v₁))) = fun _ ↦ 0 :=
          funext fun q' ↦
            hf₂_supp _ (Or.inr (by simpa [pairTuple_one] using (by linarith : R ≤ ‖q₁‖)))
        dsimp [DF0]; rw [hc]; simp
    · rcases hq with h0 | h1
      · have hc : (fun q' ↦ f₂ (pairTuple (q₀, v₀) (q', v₁))) = fun _ ↦ 0 :=
          funext fun q' ↦
            hf₂_supp _ (Or.inl (by simpa [pairTuple_zero] using (by linarith : R ≤ ‖q₀‖)))
        dsimp [DF1]; rw [hc]; simp
      · have hloc : (fun q' ↦ f₂ (pairTuple (q₀, v₀) (q', v₁))) =ᶠ[𝓝 q₁] fun _ ↦ 0 := by
          filter_upwards
            [((Metric.isClosed_closedBall (x := (0 : Space3)) (ε := R)).isOpen_compl).mem_nhds
              (by simpa [Metric.mem_closedBall, dist_zero_right] using (by linarith : R < ‖q₁‖))]
            with q' hq'
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hq'
          exact hf₂_supp _ (Or.inr (by simpa [pairTuple_one] using hq'.le))
        dsimp [DF1]; rw [hloc.fderiv_eq]; simp
  have hDF_bd : ∀ q₀ q₁ v₀ v₁,
      |DF0 q₀ q₁ v₀ v₁| ≤ (4 * C) * (1 + ‖v₀‖ ^ 2) * (1 + ‖v₁‖ ^ 2) ∧
      |DF1 q₀ q₁ v₀ v₁| ≤ (4 * C) * (1 + ‖v₀‖ ^ 2) * (1 + ‖v₁‖ ^ 2) := fun q₀ q₁ v₀ v₁ ↦ by
    have hn0 : ‖Function.update (0 : Fin 2 → Space3 × Space3) 0 (v₀, (0 : Space3))‖ ≤ ‖v₀‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg v₀)).mpr fun i ↦ by fin_cases i <;> simp
    have hn1 : ‖Function.update (0 : Fin 2 → Space3 × Space3) 1 (v₁, (0 : Space3))‖ ≤ ‖v₁‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg v₁)).mpr fun i ↦ by fin_cases i <;> simp
    have hv0 := norm_nonneg v₀; have hv1 := norm_nonneg v₁
    have hpoly : (1 + ‖v₀‖ + ‖v₁‖) * (‖v₀‖ + ‖v₁‖) ≤ 4 * (1 + ‖v₀‖ ^ 2) * (1 + ‖v₁‖ ^ 2) := by
      have ha2 : (1 + ‖v₀‖) ^ 2 ≤ 2 * (1 + ‖v₀‖ ^ 2) := by nlinarith [sq_nonneg (‖v₀‖ - 1)]
      have hb2 : (1 + ‖v₁‖) ^ 2 ≤ 2 * (1 + ‖v₁‖ ^ 2) := by nlinarith [sq_nonneg (‖v₁‖ - 1)]
      have h1 : 1 + ‖v₀‖ + ‖v₁‖ ≤ (1 + ‖v₀‖) * (1 + ‖v₁‖) := by nlinarith
      have h2 : ‖v₀‖ + ‖v₁‖ ≤ (1 + ‖v₀‖) * (1 + ‖v₁‖) := by nlinarith
      calc (1 + ‖v₀‖ + ‖v₁‖) * (‖v₀‖ + ‖v₁‖)
          ≤ ((1 + ‖v₀‖) * (1 + ‖v₁‖)) * ((1 + ‖v₀‖) * (1 + ‖v₁‖)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (1 + ‖v₀‖) ^ 2 * (1 + ‖v₁‖) ^ 2 := by ring
        _ ≤ (2 * (1 + ‖v₀‖ ^ 2)) * (2 * (1 + ‖v₁‖ ^ 2)) :=
            mul_le_mul ha2 hb2 (by positivity) (by positivity)
        _ = 4 * (1 + ‖v₀‖ ^ 2) * (1 + ‖v₁‖ ^ 2) := by ring
    have hdf := hf₂_df (pairTuple (q₀, v₀) (q₁, v₁))
    simp only [pairTuple_zero, pairTuple_one] at hdf
    have h0' := hDF0_eq (pairTuple (q₀, v₀) (q₁, v₁))
    have h1' := hDF1_eq (pairTuple (q₀, v₀) (q₁, v₁))
    simp only [pairTuple_zero, pairTuple_one] at h0' h1'
    refine ⟨?_, ?_⟩
    · calc |DF0 q₀ q₁ v₀ v₁|
          ≤ ‖fderiv ℝ f₂ (pairTuple (q₀, v₀) (q₁, v₁))‖ * ‖v₀‖ := by
            rw [h0']; exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left hn0
                (norm_nonneg (fderiv ℝ f₂ (pairTuple (q₀, v₀) (q₁, v₁)))))
        _ ≤ (C * (1 + ‖v₀‖ + ‖v₁‖)) * (‖v₀‖ + ‖v₁‖) :=
            mul_le_mul hdf (le_add_of_nonneg_right hv1) hv0 (by positivity)
        _ = C * ((1 + ‖v₀‖ + ‖v₁‖) * (‖v₀‖ + ‖v₁‖)) := mul_assoc _ _ _
        _ ≤ C * (4 * (1 + ‖v₀‖ ^ 2) * (1 + ‖v₁‖ ^ 2)) := mul_le_mul_of_nonneg_left hpoly hC
        _ = (4 * C) * (1 + ‖v₀‖ ^ 2) * (1 + ‖v₁‖ ^ 2) := by ring
    · calc |DF1 q₀ q₁ v₀ v₁|
          ≤ ‖fderiv ℝ f₂ (pairTuple (q₀, v₀) (q₁, v₁))‖ * ‖v₁‖ := by
            rw [h1']; exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left hn1
                (norm_nonneg (fderiv ℝ f₂ (pairTuple (q₀, v₀) (q₁, v₁)))))
        _ ≤ (C * (1 + ‖v₀‖ + ‖v₁‖)) * (‖v₀‖ + ‖v₁‖) :=
            mul_le_mul hdf (le_add_of_nonneg_left hv0) hv1 (by positivity)
        _ = C * ((1 + ‖v₀‖ + ‖v₁‖) * (‖v₀‖ + ‖v₁‖)) := mul_assoc _ _ _
        _ ≤ C * (4 * (1 + ‖v₀‖ ^ 2) * (1 + ‖v₁‖ ^ 2)) := mul_le_mul_of_nonneg_left hpoly hC
        _ = (4 * C) * (1 + ‖v₀‖ ^ 2) * (1 + ‖v₁‖ ^ 2) := by ring
  have hae_liouv : phaseConfigLiouville (fun _ ↦ 0) (pairLocalObs f₁ f₂) =ᵐ[P]
      fun ω ↦ -(oneBodyObs F₁ ω + twoBodyObs F₂ ω) := by
    filter_upwards [ae_isSpatiallyLocallyFinite_poisson hA u₀ ρ₀.toNNReal] with ω hω
    have hB_fin : (ω.pts ∩ (Metric.ball (0 : Space3) (R + 1) ×ˢ Set.univ)).Finite :=
      isSpatiallyLocallyFinite_iff.mp hω Metric.isBounded_ball
    have hSω_fin : {p : ω.pts | p.1.1 ∈ Metric.ball (0 : Space3) (R + 1)}.Finite := by
      let Bω := ↥(ω.pts ∩ (Metric.ball (0 : Space3) (R + 1) ×ˢ Set.univ))
      have : Finite Bω := hB_fin.to_subtype
      refine Finite.of_injective (fun p ↦ (⟨p.1.1, p.1.2, p.2, trivial⟩ : Bω)) ?_
      intro a b hab
      exact Subtype.ext (Subtype.ext (congrArg (fun x : Bω ↦ x.1) hab))
    let S_ω : Finset ω.pts := hSω_fin.toFinset
    have hterm : ∀ p : ω.pts,
        fderiv ℝ (fun q' ↦ pairLocalObs f₁ f₂ ((ω.erasePt p.1).insertPt (q', p.1.2))) p.1.1 p.1.2 +
          fderiv ℝ (fun v' ↦ pairLocalObs f₁ f₂ ((ω.erasePt p.1).insertPt (p.1.1, v'))) p.1.2
            (microPairForce (fun _ ↦ 0) ω p.1) =
        F₁ p.1 + (1 / 2 : ℝ) * ∑ y ∈ S_ω with y ≠ p,
          (DF0 p.1.1 y.1.1 p.1.2 y.1.2 + DF1 y.1.1 p.1.1 y.1.2 p.1.2) := fun p ↦ by
      have hforce : microPairForce (fun _ ↦ 0) ω p.1 = 0 := by
        simp [microPairForce_def, pairForceKernel_def]
      rw [hforce, map_zero, add_zero]
      let η := ω.erasePt p.1
      have hη : IsSpatiallyLocallyFinite η := by
        rw [isSpatiallyLocallyFinite_iff]
        intro Λ hΛ
        refine (isSpatiallyLocallyFinite_iff.mp hω hΛ).subset
          (Set.inter_subset_inter_left _ ?_)
        dsimp only [η]; rw [PointConfig.pts_erasePt]; exact Set.sdiff_subset
      have hη_B_fin : (η.pts ∩ (Metric.ball (0 : Space3) (R + 1) ×ˢ Set.univ)).Finite :=
        isSpatiallyLocallyFinite_iff.mp hη Metric.isBounded_ball
      have hη_fin : {y : η.pts | y.1.1 ∈ Metric.ball (0 : Space3) (R + 1)}.Finite := by
        let Bη := ↥(η.pts ∩ (Metric.ball (0 : Space3) (R + 1) ×ˢ Set.univ))
        have : Finite Bη := hη_B_fin.to_subtype
        refine Finite.of_injective (fun y ↦ (⟨y.1.1, y.1.2, y.2, trivial⟩ : Bη)) ?_
        intro a b hab
        exact Subtype.ext (Subtype.ext (congrArg (fun x : Bη ↦ x.1) hab))
      let S_η : Finset η.pts := hη_fin.toFinset
      let S_t_fin : {t : distinctTuples 2 η.pts |
          (t.1 0).1 ∈ Metric.ball (0 : Space3) (R + 1) ∧
          (t.1 1).1 ∈ Metric.ball (0 : Space3) (R + 1)}.Finite := by
        let Bη := ↥(η.pts ∩ (Metric.ball (0 : Space3) (R + 1) ×ˢ Set.univ))
        have : Finite Bη := hη_B_fin.to_subtype
        refine Finite.of_injective (fun t ↦ (fun i : Fin 2 ↦
          (⟨t.1.1 i, (mem_distinctTuples_iff.mp t.1.2).2 ⟨i, rfl⟩,
            by fin_cases i <;> [exact t.2.1; exact t.2.2], trivial⟩ : Bη))) ?_
        intro a b hab
        exact Subtype.ext (Subtype.ext
          (funext fun i ↦ Subtype.ext_iff.mp (congrArg (fun f ↦ f i) hab)))
      let S_t : Finset (distinctTuples 2 η.pts) := S_t_fin.toFinset
      have hev_p : ∀ᶠ p' : Space3 × Space3 in 𝓝 p.1,
          pairLocalObs f₁ f₂ (η.insertPt p') =
            f₁ p' + (1 / 2 : ℝ) * ∑ y ∈ S_η, (f₂ (pairTuple p' y.1) + f₂ (pairTuple y.1 p')) +
            pairLocalObs f₁ f₂ η := by
        filter_upwards [eventually_notMem_phasePts (by simp [η] : p.1 ∉ η.pts)] with p' hp'
        have h1b : oneBodyObs f₁ (η.insertPt p') = f₁ p' + oneBodyObs f₁ η := by
          classical
          have hp'_ins : p' ∈ (η.insertPt p').pts :=
            (Set.ext_iff.mp (PointConfig.pts_insertPt p' η) p').mpr (Set.mem_insert p' η.pts)
          let f_ins : η.pts → (η.insertPt p').pts := fun y ↦
            ⟨y.1, (Set.ext_iff.mp (PointConfig.pts_insertPt p' η) y.1).mpr
              (Set.mem_insert_of_mem p' y.2)⟩
          have hf_ins_inj : Function.Injective f_ins :=
            fun a b h ↦ Subtype.ext (congrArg (fun x : (η.insertPt p').pts ↦ x.1) h)
          let emb_ins : η.pts ↪ (η.insertPt p').pts := ⟨f_ins, hf_ins_inj⟩
          let p_pt : (η.insertPt p').pts := ⟨p', hp'_ins⟩
          let S_ins : Finset (η.insertPt p').pts := insert p_pt (S_η.map emb_ins)
          have hp_notMem : p_pt ∉ S_η.map emb_ins := by
            simp only [Finset.mem_map]
            rintro ⟨y, _, hy⟩
            have hy' : y.1 = p' := congrArg (fun x : (η.insertPt p').pts ↦ x.1) hy
            exact hp' (hy' ▸ y.2)
          have h_ins_tsum : ∑' x : (η.insertPt p').pts, f₁ x.1 = ∑ x ∈ S_ins, f₁ x.1 := by
            refine tsum_eq_sum fun x hx ↦ ?_
            have hx' := (Set.ext_iff.mp (PointConfig.pts_insertPt p' η) x.1).mp x.2
            rcases hx' with hxp | hxη
            · exfalso; apply hx
              have hxp' : x = p_pt := Subtype.ext hxp
              rw [hxp']; exact Finset.mem_insert_self _ _
            · by_cases hR1 : R + 1 ≤ ‖x.1.1‖
              · exact hf₁_supp x.1.1 x.1.2 (by linarith)
              · exfalso; apply hx; refine Finset.mem_insert_of_mem ?_
                simp only [Finset.mem_map]
                refine ⟨⟨x.1, hxη⟩, hη_fin.mem_toFinset.mpr (by
                  simpa [Metric.mem_ball, dist_zero_right] using not_le.mp hR1), Subtype.ext rfl⟩
          have h_η_tsum : ∑' y : η.pts, f₁ y.1 = ∑ y ∈ S_η, f₁ y.1 :=
            tsum_eq_sum fun y hy ↦ hf₁_supp y.1.1 y.1.2 (by
              have hy' : R + 1 ≤ ‖y.1.1‖ := by
                simpa [S_η, Set.Finite.mem_toFinset, Metric.mem_ball, dist_zero_right, not_lt]
                  using hy
              linarith)
          rw [oneBodyObs_def, oneBodyObs_def, h_ins_tsum, h_η_tsum,
            Finset.sum_insert hp_notMem, Finset.sum_map]
          rfl
        have h2b : twoBodyObs f₂ (η.insertPt p') =
            (1 / 2 : ℝ) * ∑ y ∈ S_η, (f₂ (pairTuple p' y.1) + f₂ (pairTuple y.1 p')) +
            twoBodyObs f₂ η := by
          classical
          let ht_ins : distinctTuples 2 η.pts ↪ distinctTuples 2 (η.insertPt p').pts :=
            { toFun := fun t ↦ ⟨t.1, mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp t.2).1,
                fun x hx ↦ (Set.ext_iff.mp (PointConfig.pts_insertPt p' η) x).mpr
                  (Set.mem_insert_of_mem p' ((mem_distinctTuples_iff.mp t.2).2 hx))⟩⟩
              inj' := fun a b h ↦
                Subtype.ext (congrArg (fun z : distinctTuples 2 (η.insertPt p').pts ↦ z.1) h) }
          let e₁ : ↑η.pts ↪ distinctTuples 2 (η.insertPt p').pts :=
            { toFun := fun y ↦ ⟨pairTuple p' y.1, mem_distinctTuples_iff.mpr
                ⟨by
                  have hne : p' ≠ y.1 := fun h ↦ hp' (by rw [h]; exact y.2)
                  exact Fin.forall_fin_two.mpr
                    ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ rfl, fun hij ↦ by
                      rw [pairTuple_zero, pairTuple_one] at hij; exact absurd hij hne⟩,
                     Fin.forall_fin_two.mpr ⟨fun hij ↦ by
                      rw [pairTuple_one, pairTuple_zero] at hij; exact absurd hij hne.symm,
                      fun _ ↦ rfl⟩⟩,
                 fun x hx ↦ by
                   rcases hx with ⟨i, rfl⟩
                   have h_ins := Set.ext_iff.mp (PointConfig.pts_insertPt p' η)
                   revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
                   · rw [pairTuple_zero]; exact (h_ins p').mpr (Set.mem_insert p' η.pts)
                   · rw [pairTuple_one]; exact (h_ins y.1).mpr (Set.mem_insert_of_mem p' y.2)⟩⟩
              inj' := fun a b h ↦ Subtype.ext (by
                have h1 := congrArg (fun z : distinctTuples 2 (η.insertPt p').pts ↦ z.1 1) h
                dsimp only at h1
                rwa [pairTuple_one, pairTuple_one] at h1) }
          let e₂ : ↑η.pts ↪ distinctTuples 2 (η.insertPt p').pts :=
            { toFun := fun y ↦ ⟨pairTuple y.1 p', mem_distinctTuples_iff.mpr
                ⟨by
                  have hne : y.1 ≠ p' := fun h ↦ hp' (by rw [← h]; exact y.2)
                  exact Fin.forall_fin_two.mpr
                    ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ rfl, fun hij ↦ by
                      rw [pairTuple_zero, pairTuple_one] at hij; exact absurd hij hne⟩,
                     Fin.forall_fin_two.mpr ⟨fun hij ↦ by
                      rw [pairTuple_one, pairTuple_zero] at hij; exact absurd hij hne.symm,
                      fun _ ↦ rfl⟩⟩,
                 fun x hx ↦ by
                   rcases hx with ⟨i, rfl⟩
                   have h_ins := Set.ext_iff.mp (PointConfig.pts_insertPt p' η)
                   revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
                   · rw [pairTuple_zero]; exact (h_ins y.1).mpr (Set.mem_insert_of_mem p' y.2)
                   · rw [pairTuple_one]; exact (h_ins p').mpr (Set.mem_insert p' η.pts)⟩⟩
              inj' := fun a b h ↦ Subtype.ext (by
                have h0 := congrArg (fun z : distinctTuples 2 (η.insertPt p').pts ↦ z.1 0) h
                dsimp only at h0
                rwa [pairTuple_zero, pairTuple_zero] at h0) }
          let E₀ : Finset (distinctTuples 2 (η.insertPt p').pts) := S_t.map ht_ins
          let E₁ : Finset (distinctTuples 2 (η.insertPt p').pts) := S_η.map e₁
          let E₂ : Finset (distinctTuples 2 (η.insertPt p').pts) := S_η.map e₂
          have hd01 : Disjoint E₀ E₁ := Finset.disjoint_left.mpr fun t ht0 ht1 ↦ by
            simp only [E₀, E₁, Finset.mem_map] at ht0 ht1
            rcases ht0 with ⟨a, _, rfl⟩; rcases ht1 with ⟨y, _, hy⟩
            have h0 := congrArg (fun z : distinctTuples 2 (η.insertPt p').pts ↦ z.1 0) hy
            change pairTuple p' y.1 0 = a.1 0 at h0
            rw [pairTuple_zero] at h0
            exact hp' (by rw [h0]; exact (mem_distinctTuples_iff.mp a.2).2 ⟨0, rfl⟩)
          have hd02 : Disjoint E₀ E₂ := Finset.disjoint_left.mpr fun t ht0 ht2 ↦ by
            simp only [E₀, E₂, Finset.mem_map] at ht0 ht2
            rcases ht0 with ⟨a, _, rfl⟩; rcases ht2 with ⟨y, _, hy⟩
            have h1 := congrArg (fun z : distinctTuples 2 (η.insertPt p').pts ↦ z.1 1) hy
            change pairTuple y.1 p' 1 = a.1 1 at h1
            rw [pairTuple_one] at h1
            exact hp' (by rw [h1]; exact (mem_distinctTuples_iff.mp a.2).2 ⟨1, rfl⟩)
          have hd12 : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
            simp only [E₁, E₂, Finset.mem_map] at ht1 ht2
            rcases ht1 with ⟨y₁, _, rfl⟩; rcases ht2 with ⟨y₂, _, hy⟩
            have h0 := congrArg (fun z : distinctTuples 2 (η.insertPt p').pts ↦ z.1 0) hy
            change pairTuple y₂.1 p' 0 = pairTuple p' y₁.1 0 at h0
            rw [pairTuple_zero, pairTuple_zero] at h0
            exact hp' (by rw [← h0]; exact y₂.2)
          have hsum_ins : ∑' t : distinctTuples 2 (η.insertPt p').pts, f₂ t.1 =
              ∑ t ∈ E₀ ∪ E₁ ∪ E₂, f₂ t.1 := by
            refine tsum_eq_sum fun t ht ↦ ?_
            have hr0 := (Set.ext_iff.mp (PointConfig.pts_insertPt p' η) (t.1 0)).mp
              ((mem_distinctTuples_iff.mp t.2).2 ⟨0, rfl⟩)
            have hr1 := (Set.ext_iff.mp (PointConfig.pts_insertPt p' η) (t.1 1)).mp
              ((mem_distinctTuples_iff.mp t.2).2 ⟨1, rfl⟩)
            have hinj := (mem_distinctTuples_iff.mp t.2).1
            by_cases h0R : R + 1 ≤ ‖(t.1 0).1‖
            · exact hf₂_supp t.1 (Or.inl (by linarith))
            · by_cases h1R : R + 1 ≤ ‖(t.1 1).1‖
              · exact hf₂_supp t.1 (Or.inr (by linarith))
              · push Not at h0R h1R
                rcases Set.mem_insert_iff.mp hr0 with h0p | h0η <;>
                  rcases Set.mem_insert_iff.mp hr1 with h1p | h1η
                · exact False.elim (by have : (0 : Fin 2) = 1 := hinj (h0p.trans h1p.symm); omega)
                · exfalso; apply ht
                  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
                  simp only [E₁, Finset.mem_map]
                  refine ⟨⟨t.1 1, h1η⟩, hη_fin.mem_toFinset.mpr
                    (by simpa [Metric.mem_ball, dist_zero_right] using h1R), ?_⟩
                  exact Subtype.ext (funext (Fin.forall_fin_two.mpr
                    ⟨by change pairTuple p' (t.1 1) 0 = t.1 0; rw [pairTuple_zero, h0p],
                     by change pairTuple p' (t.1 1) 1 = t.1 1; rw [pairTuple_one]⟩))
                · exfalso; apply ht
                  refine Finset.mem_union_right _ ?_
                  simp only [E₂, Finset.mem_map]
                  refine ⟨⟨t.1 0, h0η⟩, hη_fin.mem_toFinset.mpr
                    (by simpa [Metric.mem_ball, dist_zero_right] using h0R), ?_⟩
                  exact Subtype.ext (funext (Fin.forall_fin_two.mpr
                    ⟨by change pairTuple (t.1 0) p' 0 = t.1 0; rw [pairTuple_zero],
                     by change pairTuple (t.1 0) p' 1 = t.1 1; rw [pairTuple_one, h1p]⟩))
                · exfalso; apply ht
                  refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
                  simp only [E₀, Finset.mem_map]
                  refine ⟨⟨t.1, mem_distinctTuples_iff.mpr ⟨hinj, fun x hx ↦ by
                    rcases hx with ⟨i, rfl⟩
                    revert i; exact Fin.forall_fin_two.mpr ⟨h0η, h1η⟩⟩⟩,
                    S_t_fin.mem_toFinset.mpr ⟨by simpa [Metric.mem_ball, dist_zero_right] using h0R,
                      by simpa [Metric.mem_ball, dist_zero_right] using h1R⟩, rfl⟩
          have hsum_t : ∑' t : distinctTuples 2 η.pts, f₂ t.1 = ∑ t ∈ S_t, f₂ t.1 := by
            refine tsum_eq_sum fun t ht ↦ ?_
            have ht' : R + 1 ≤ ‖(t.1 0).1‖ ∨ R + 1 ≤ ‖(t.1 1).1‖ := by
              by_contra hnot
              rw [not_or, not_le, not_le] at hnot
              exact ht (S_t_fin.mem_toFinset.mpr
                ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hnot.1,
                 by simpa only [Metric.mem_ball, dist_zero_right] using hnot.2⟩)
            exact hf₂_supp t.1 (ht'.imp (fun h ↦ by linarith) (fun h ↦ by linarith))
          rw [twoBodyObs_def, twoBodyObs_def, hsum_ins, hsum_t,
            Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
            Finset.sum_union hd01, Finset.sum_map, Finset.sum_map, Finset.sum_map]
          change (1 / 2 : ℝ) * (∑ t ∈ S_t, f₂ t.1 + ∑ y ∈ S_η, f₂ (pairTuple p' y.1) +
            ∑ y ∈ S_η, f₂ (pairTuple y.1 p')) = _
          rw [add_assoc, ← Finset.sum_add_distrib]; ring
        rw [pairLocalObs_def, pairLocalObs_def, h1b, h2b]; ring
      have hev_q : (fun q' ↦ pairLocalObs f₁ f₂ (η.insertPt (q', p.1.2))) =ᶠ[𝓝 p.1.1]
          fun q' ↦ f₁ (q', p.1.2) + (1 / 2 : ℝ) * ∑ y ∈ S_η,
            (f₂ (pairTuple (q', p.1.2) y.1) + f₂ (pairTuple y.1 (q', p.1.2))) +
            pairLocalObs f₁ f₂ η :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually hev_p
      have hdf₁q : HasFDerivAt (fun q' ↦ f₁ (q', p.1.2))
          (fderiv ℝ (fun q' ↦ f₁ (q', p.1.2)) p.1.1) p.1.1 :=
        ((hf₁.differentiable one_ne_zero).comp (by fun_prop)).differentiableAt.hasFDerivAt
      have hdf₂_sum : HasFDerivAt
          (fun q' ↦ ∑ y ∈ S_η, (f₂ (pairTuple (q', p.1.2) y.1) +
            f₂ (pairTuple y.1 (q', p.1.2))))
          (∑ y ∈ S_η, (fderiv ℝ (fun q' ↦ f₂ (pairTuple (q', p.1.2) y.1)) p.1.1 +
            fderiv ℝ (fun q' ↦ f₂ (pairTuple y.1 (q', p.1.2))) p.1.1)) p.1.1 := by
        simpa [Finset.sum_apply] using HasFDerivAt.fun_sum (u := S_η) fun y _ ↦ by
          have hp_a : (fun q' : Space3 ↦ pairTuple (q', p.1.2) y.1) =
              fun q' i ↦ if i = 0 then (q', p.1.2) else y.1 := funext fun q' ↦ funext fun i ↦ by
            fin_cases i <;> simp [pairTuple_zero, pairTuple_one]
          have hp_b : (fun q' : Space3 ↦ pairTuple y.1 (q', p.1.2)) =
              fun q' i ↦ if i = 0 then y.1 else (q', p.1.2) := funext fun q' ↦ funext fun i ↦ by
            fin_cases i <;> simp [pairTuple_zero, pairTuple_one]
          have ha : DifferentiableAt ℝ (fun q' ↦ f₂ (pairTuple (q', p.1.2) y.1)) p.1.1 := by
            rw [show (fun q' ↦ f₂ (pairTuple (q', p.1.2) y.1)) =
                fun q' ↦ f₂ (fun i ↦ if i = 0 then (q', p.1.2) else y.1) from
              funext fun q' ↦ congrArg f₂ (congrFun hp_a q')]
            refine ((hf₂.differentiable one_ne_zero).comp
              (differentiable_pi.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩))).differentiableAt
            · simp only [↓reduceIte]
              exact differentiable_id.prodMk (differentiable_const _)
            · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
              exact differentiable_const _
          have hb : DifferentiableAt ℝ (fun q' ↦ f₂ (pairTuple y.1 (q', p.1.2))) p.1.1 := by
            rw [show (fun q' ↦ f₂ (pairTuple y.1 (q', p.1.2))) =
                fun q' ↦ f₂ (fun i ↦ if i = 0 then y.1 else (q', p.1.2)) from
              funext fun q' ↦ congrArg f₂ (congrFun hp_b q')]
            refine ((hf₂.differentiable one_ne_zero).comp
              (differentiable_pi.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩))).differentiableAt
            · simp only [↓reduceIte]
              exact differentiable_const _
            · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
              exact differentiable_id.prodMk (differentiable_const _)
          exact ha.hasFDerivAt.add hb.hasFDerivAt
      have hhd : HasFDerivAt (fun q' ↦ f₁ (q', p.1.2) + (1 / 2 : ℝ) * ∑ y ∈ S_η,
            (f₂ (pairTuple (q', p.1.2) y.1) + f₂ (pairTuple y.1 (q', p.1.2))) +
            pairLocalObs f₁ f₂ η)
          ((fderiv ℝ (fun q' ↦ f₁ (q', p.1.2)) p.1.1 + (1 / 2 : ℝ) • ∑ y ∈ S_η,
            (fderiv ℝ (fun q' ↦ f₂ (pairTuple (q', p.1.2) y.1)) p.1.1 +
              fderiv ℝ (fun q' ↦ f₂ (pairTuple y.1 (q', p.1.2))) p.1.1)) + 0) p.1.1 := by
        simpa only [smul_eq_mul] using
          (hdf₁q.fun_add (hdf₂_sum.fun_const_smul (1 / 2 : ℝ))).fun_add
            (hasFDerivAt_const (pairLocalObs f₁ f₂ η) p.1.1)
      rw [hev_q.fderiv_eq, hhd.fderiv]
      simp only [add_zero, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
      congr 2
      refine Finset.sum_bij
        (fun y _ ↦ ⟨y.1, ((Set.ext_iff.mp (PointConfig.pts_erasePt p.1 ω) y.1).mp y.2).1⟩)
        (fun y hy ↦ by
          have hy' := (Set.ext_iff.mp (PointConfig.pts_erasePt p.1 ω) y.1).mp y.2
          rw [Finset.mem_filter]
          exact ⟨hSω_fin.mem_toFinset.mpr (hη_fin.mem_toFinset.mp hy),
            fun heq ↦ hy'.2 (congrArg Subtype.val heq)⟩)
        (fun a _ b _ h ↦ Subtype.ext (congrArg (fun x : ω.pts ↦ x.1) h))
        (fun y hy ↦ by
          have hyf := Finset.mem_filter.mp hy
          refine ⟨⟨y.1, (Set.ext_iff.mp (PointConfig.pts_erasePt p.1 ω) y.1).mpr
              ⟨y.2, fun heq ↦ hyf.2 (Subtype.ext heq)⟩⟩,
            hη_fin.mem_toFinset.mpr (hSω_fin.mem_toFinset.mp hyf.1), rfl⟩)
        (fun _ _ ↦ rfl)
    have h_tsum_p : microTransportOp (fun _ ↦ 0) (pairLocalObs f₁ f₂) ω =
        ∑ p ∈ S_ω, (F₁ p.1 + (1 / 2 : ℝ) * ∑ y ∈ S_ω with y ≠ p,
          (DF0 p.1.1 y.1.1 p.1.2 y.1.2 + DF1 y.1.1 p.1.1 y.1.2 p.1.2)) := by
      rw [microTransportOp_def, tsum_congr hterm]
      refine tsum_eq_sum fun p hp ↦ ?_
      have hp' : R + 1 ≤ ‖p.1.1‖ := by
        simpa [S_ω, hSω_fin, Set.Finite.mem_toFinset, Metric.mem_ball, dist_zero_right, not_lt]
          using hp
      rw [hF₁_supp p.1.1 p.1.2 hp', zero_add]
      have hsum0 : ∑ y ∈ S_ω with y ≠ p,
          (DF0 p.1.1 y.1.1 p.1.2 y.1.2 + DF1 y.1.1 p.1.1 y.1.2 p.1.2) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by
          rw [(hDF_supp p.1.1 y.1.1 p.1.2 y.1.2 (Or.inl hp')).1,
            (hDF_supp y.1.1 p.1.1 y.1.2 p.1.2 (Or.inr hp')).2, add_zero]
      rw [hsum0, mul_zero]
    have h1b_eq : oneBodyObs F₁ ω = ∑ p ∈ S_ω, F₁ p.1 := by
      rw [oneBodyObs_def]
      exact tsum_eq_sum fun p hp ↦ hF₁_supp p.1.1 p.1.2 (by
        simpa [S_ω, hSω_fin, Set.Finite.mem_toFinset, Metric.mem_ball, dist_zero_right, not_lt]
          using hp)
    have h2b_eq : twoBodyObs F₂ ω = (1 / 2 : ℝ) * ∑ p ∈ S_ω, ∑ y ∈ S_ω with y ≠ p,
        (DF0 p.1.1 y.1.1 p.1.2 y.1.2 + DF1 y.1.1 p.1.1 y.1.2 p.1.2) := by
      let S2_fin : {t : distinctTuples 2 ω.pts |
          (t.1 0).1 ∈ Metric.ball (0 : Space3) (R + 1) ∧
          (t.1 1).1 ∈ Metric.ball (0 : Space3) (R + 1)}.Finite := by
        let Bω := ↥(ω.pts ∩ (Metric.ball (0 : Space3) (R + 1) ×ˢ Set.univ))
        have : Finite Bω := hB_fin.to_subtype
        refine Finite.of_injective (fun t ↦ (fun i : Fin 2 ↦
          (⟨t.1.1 i, (mem_distinctTuples_iff.mp t.1.2).2 ⟨i, rfl⟩,
            by fin_cases i <;> [exact t.2.1; exact t.2.2], trivial⟩ : Bω))) ?_
        intro a b hab
        exact Subtype.ext (Subtype.ext
          (funext fun i ↦ Subtype.ext_iff.mp (congrArg (fun f ↦ f i) hab)))
      let S2 : Finset (distinctTuples 2 ω.pts) := S2_fin.toFinset
      have hts2 : twoBodyObs F₂ ω = (1 / 2 : ℝ) * ∑ t ∈ S2, F₂ t.1 := by
        rw [twoBodyObs_def]; congr 1
        refine tsum_eq_sum fun t ht ↦ ?_
        have ht' : R + 1 ≤ ‖(t.1 0).1‖ ∨ R + 1 ≤ ‖(t.1 1).1‖ := by
          by_contra hnot
          rw [not_or, not_le, not_le] at hnot
          exact ht (S2_fin.mem_toFinset.mpr
            ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hnot.1,
             by simpa only [Metric.mem_ball, dist_zero_right] using hnot.2⟩)
        dsimp [F₂]
        rw [(hDF_supp _ _ _ _ ht').1, (hDF_supp _ _ _ _ ht').2, add_zero]
      rw [hts2]; congr 1
      have hswap : ∑ p ∈ S_ω, ∑ y ∈ S_ω with y ≠ p, DF1 y.1.1 p.1.1 y.1.2 p.1.2 =
          ∑ p ∈ S_ω, ∑ y ∈ S_ω with y ≠ p, DF1 p.1.1 y.1.1 p.1.2 y.1.2 := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun z _ ↦ ⟨z.2, z.1⟩) (fun z hz ↦ by
            simp only [Finset.mem_sigma, Finset.mem_filter] at hz ⊢
            exact ⟨hz.2.1, hz.1, hz.2.2.symm⟩)
          (fun a _ b _ h ↦ Sigma.ext (congrArg Sigma.snd h) (heq_of_eq (congrArg Sigma.fst h)))
          (fun z hz ↦ by
            simp only [Finset.mem_sigma, Finset.mem_filter] at hz
            exact ⟨⟨z.2, z.1⟩, Finset.mem_sigma.mpr ⟨hz.2.1, Finset.mem_filter.mpr
              ⟨hz.1, hz.2.2.symm⟩⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [show (∑ p ∈ S_ω, ∑ y ∈ S_ω with y ≠ p,
          (DF0 p.1.1 y.1.1 p.1.2 y.1.2 + DF1 y.1.1 p.1.1 y.1.2 p.1.2)) =
          (∑ p ∈ S_ω, ∑ y ∈ S_ω with y ≠ p, DF0 p.1.1 y.1.1 p.1.2 y.1.2) +
          (∑ p ∈ S_ω, ∑ y ∈ S_ω with y ≠ p, DF1 y.1.1 p.1.1 y.1.2 p.1.2) from by
            simp_rw [Finset.sum_add_distrib], hswap, ← Finset.sum_add_distrib]
      have hcombine : ∀ p ∈ S_ω, (∑ y ∈ S_ω with y ≠ p, DF0 p.1.1 y.1.1 p.1.2 y.1.2) +
          (∑ y ∈ S_ω with y ≠ p, DF1 p.1.1 y.1.1 p.1.2 y.1.2) =
          ∑ y ∈ S_ω with y ≠ p, (DF0 p.1.1 y.1.1 p.1.2 y.1.2 + DF1 p.1.1 y.1.1 p.1.2 y.1.2) :=
        fun _ _ ↦ (Finset.sum_add_distrib).symm
      rw [Finset.sum_congr rfl hcombine]
      exact sum_distinctTuples_eq_sigma
        (fun p ↦ hSω_fin.mem_toFinset) (fun t ↦ S2_fin.mem_toFinset)
        (fun p₀ p₁ ↦ DF0 p₀.1 p₁.1 p₀.2 p₁.2 + DF1 p₀.1 p₁.1 p₀.2 p₁.2)
    rw [phaseConfigLiouville_def, h_tsum_p, Finset.sum_add_distrib, ← Finset.mul_sum, h1b_eq,
      h2b_eq]
  have hF₂_cont : Continuous F₂ := hDF0_cont.add hDF1_cont
  have hF₂_supp : ∀ u : Fin 2 → Space3 × Space3,
      R + 1 ≤ ‖(u 0).1‖ ∨ R + 1 ≤ ‖(u 1).1‖ → F₂ u = 0 := fun u hu ↦ by
    dsimp [F₂]; rw [(hDF_supp _ _ _ _ hu).1, (hDF_supp _ _ _ _ hu).2, add_zero]
  have hF₂_bd : ∀ u : Fin 2 → Space3 × Space3,
      |F₂ u| ≤ (8 * C) * (1 + ‖(u 0).2‖ ^ 2) * (1 + ‖(u 1).2‖ ^ 2) := fun u ↦ by
    have h0 := (hDF_bd (u 0).1 (u 1).1 (u 0).2 (u 1).2).1
    have h1 := (hDF_bd (u 0).1 (u 1).1 (u 0).2 (u 1).2).2
    calc |F₂ u| ≤ |DF0 (u 0).1 (u 1).1 (u 0).2 (u 1).2| +
          |DF1 (u 0).1 (u 1).1 (u 0).2 (u 1).2| := abs_add_le _ _
      _ ≤ _ := by linarith
  have h_one := idealGas_oneBody_expectation_poly hA u₀ hρ 4 (by linarith : 0 < R + 1)
    (by positivity) hF₁_cont.measurable hF₁_supp hF₁_bd
  have h_two := idealGas_twoBody_expectation_poly hA u₀ hρ 2 (by linarith : 0 < R + 1)
    (by positivity) hF₂_cont.measurable hF₂_supp hF₂_bd
  refine ⟨(h_one.1.add h_two.1).neg.congr hae_liouv.symm, ?_⟩
  rw [integral_congr_ae hae_liouv, integral_neg, integral_add h_one.1 h_two.1, h_one.2, h_two.2]
  have h1_zero : ∫ q : Space3, ∫ v : Space3, F₁ (q, v) * maxwellianVelDensity A u₀ v = 0 := by
    have hdom1 : Integrable fun p : Space3 × Space3 ↦
        (Metric.ball (0 : Space3) (R + 1)).indicator (fun _ ↦ 2 * C) p.1 *
          ((1 + ‖p.2‖ ^ 4) * maxwellianVelDensity A u₀ p.2) := by
      rw [Measure.volume_eq_prod]
      refine Integrable.mul_prod
        (f := (Metric.ball (0 : Space3) (R + 1)).indicator (fun _ ↦ (2 * C : ℝ)))
        (g := fun v : Space3 ↦ (1 + ‖v‖ ^ 4) * maxwellianVelDensity A u₀ v)
        (IntegrableOn.integrable_indicator
          (integrableOn_const (C := 2 * C) measure_ball_lt_top.ne) measurableSet_ball) ?_
      have h0 := integrable_maxwellianVelDensity hA u₀
      have h4 := integrable_norm_pow_mul_maxwellianVelDensity hA u₀ 4
      exact (h0.add h4).congr (ae_of_all _ fun v ↦ by simp only [Pi.add_apply]; ring)
    have hF₁_int : Integrable fun p : Space3 × Space3 ↦
        F₁ p * maxwellianVelDensity A u₀ p.2 := by
      refine hdom1.mono
        ((hF₁_cont.measurable.mul
          ((continuous_maxwellianVelDensity A u₀).measurable.comp
            measurable_snd)).aestronglyMeasurable)
        (ae_of_all _ fun ⟨q, v⟩ ↦ ?_)
      have hMv := maxwellianVelDensity_nonneg hA.le u₀ v
      by_cases hq : q ∈ Metric.ball (0 : Space3) (R + 1)
      · have hrhs : 0 ≤ 2 * C * ((1 + ‖v‖ ^ 4) * maxwellianVelDensity A u₀ v) :=
          mul_nonneg (mul_nonneg zero_le_two hC) (mul_nonneg (by positivity) hMv)
        rw [Set.indicator_of_mem hq, Real.norm_eq_abs, abs_mul, abs_of_nonneg hMv,
          Real.norm_eq_abs, abs_of_nonneg hrhs]
        calc |F₁ (q, v)| * maxwellianVelDensity A u₀ v
            ≤ (2 * C) * (1 + ‖v‖ ^ 4) * maxwellianVelDensity A u₀ v :=
              mul_le_mul_of_nonneg_right (hF₁_bd q v) hMv
          _ = (2 * C) * ((1 + ‖v‖ ^ 4) * maxwellianVelDensity A u₀ v) := mul_assoc _ _ _
      · rw [Metric.mem_ball, dist_zero_right, not_lt] at hq
        simp [hF₁_supp q v hq, by simpa [Metric.mem_ball, dist_zero_right] using hq]
    rw [← integral_prod _ hF₁_int, integral_prod_symm _ hF₁_int]
    refine integral_eq_zero_of_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only; rw [integral_mul_const]
    have hf1_v : ∫ q : Space3, F₁ (q, v) = 0 :=
      integral_fderiv_compact_eq_zero (R := R)
        (hf₁.comp (contDiff_id.prodMk contDiff_const)) (fun q hq ↦ hf₁_supp q v hq) v
    rw [hf1_v, zero_mul]; rfl
  obtain ⟨h0_v1, h0_v0, h0_q1, h0_q0, h0_int2, h0_int3, h0_int4D⟩ :=
    idealGas_pairKernel_integrability hA u₀ hC hDF0_cont
      (fun q₀ q₁ v₀ v₁ hq ↦ (hDF_supp q₀ q₁ v₀ v₁ hq).1)
      (fun q₀ q₁ v₀ v₁ ↦ (hDF_bd q₀ q₁ v₀ v₁).1)
  obtain ⟨h1_v1, h1_v0, h1_q1, h1_q0, h1_int2, h1_int3, _⟩ :=
    idealGas_pairKernel_integrability hA u₀ hC hDF1_cont
      (fun q₀ q₁ v₀ v₁ hq ↦ (hDF_supp q₀ q₁ v₀ v₁ hq).2)
      (fun q₀ q₁ v₀ v₁ ↦ (hDF_bd q₀ q₁ v₀ v₁).2)
  have h2_split : (∫ q₀ : Space3, ∫ q₁ : Space3, ∫ v₀ : Space3, ∫ v₁ : Space3,
        F₂ (pairTuple (q₀, v₀) (q₁, v₁)) * maxwellianVelDensity A u₀ v₀ *
          maxwellianVelDensity A u₀ v₁) =
      (∫ q₀ : Space3, ∫ q₁ : Space3, ∫ v₀ : Space3, ∫ v₁ : Space3,
        DF0 q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁) +
      (∫ q₀ : Space3, ∫ q₁ : Space3, ∫ v₀ : Space3, ∫ v₁ : Space3,
        DF1 q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁) := by
    rw [← integral_add h0_q0 h1_q0]
    refine integral_congr_ae (ae_of_all _ fun q₀ ↦ ?_)
    dsimp only; rw [← integral_add (h0_q1 q₀) (h1_q1 q₀)]
    refine integral_congr_ae (ae_of_all _ fun q₁ ↦ ?_)
    dsimp only; rw [← integral_add (h0_v0 q₀ q₁) (h1_v0 q₀ q₁)]
    refine integral_congr_ae (ae_of_all _ fun v₀ ↦ ?_)
    dsimp only; rw [← integral_add (h0_v1 q₀ q₁ v₀) (h1_v1 q₀ q₁ v₀)]
    refine integral_congr_ae (ae_of_all _ fun v₁ ↦ ?_)
    dsimp [F₂]; simp only [pairTuple_zero, pairTuple_one]; ring
  have hDF1_zero : ∫ q₀ : Space3, ∫ q₁ : Space3, ∫ v₀ : Space3, ∫ v₁ : Space3,
      DF1 q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁ = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun q₀ ↦ ?_)
    dsimp only
    have h_col : (∫ q₁ : Space3, ∫ v₀ : Space3, ∫ v₁ : Space3,
          DF1 q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁) =
        ∫ q₁ : Space3, ∫ v : Space3 × Space3,
          DF1 q₀ q₁ v.1 v.2 * maxwellianVelDensity A u₀ v.1 * maxwellianVelDensity A u₀ v.2 :=
      integral_congr_ae (ae_of_all _ fun q₁ ↦ (integral_prod (fun v : Space3 × Space3 ↦
        DF1 q₀ q₁ v.1 v.2 * maxwellianVelDensity A u₀ v.1 * maxwellianVelDensity A u₀ v.2)
        (by have := h1_int2 q₀ q₁; rwa [← Measure.volume_eq_prod])).symm)
    rw [h_col, ← integral_prod _ (h1_int3 q₀), integral_prod_symm _ (h1_int3 q₀)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun ⟨v₀, v₁⟩ ↦ ?_)
    have hmul : (∫ q₁ : Space3,
          DF1 q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁) =
        (∫ q₁ : Space3, DF1 q₀ q₁ v₀ v₁) *
          (maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁) := by
      simp_rw [mul_assoc]; exact integral_mul_const _ _
    dsimp only; rw [hmul]
    have hq1_0 : ∫ q₁ : Space3, DF1 q₀ q₁ v₀ v₁ = 0 := by
      have hp : (fun q' : Space3 ↦ pairTuple (q₀, v₀) (q', v₁)) =
          fun q' i ↦ if i = 0 then (q₀, v₀) else (q', v₁) := funext fun q' ↦ funext fun i ↦ by
        fin_cases i <;> simp [pairTuple_zero, pairTuple_one]
      have hcd : ContDiff ℝ 1 (fun q' : Space3 ↦ f₂ (pairTuple (q₀, v₀) (q', v₁))) := by
        rw [show (fun q' : Space3 ↦ f₂ (pairTuple (q₀, v₀) (q', v₁))) =
            fun q' ↦ f₂ (fun i ↦ if i = 0 then (q₀, v₀) else (q', v₁)) from
          funext fun q' ↦ congrArg f₂ (congrFun hp q')]
        refine hf₂.comp (contDiff_pi.mpr fun i ↦ ?_)
        by_cases hi : i = 0
        · subst hi; simpa using contDiff_const
        · have : i = 1 := by omega
          subst this; simpa using contDiff_id.prodMk contDiff_const
      exact integral_fderiv_compact_eq_zero (R := R) hcd
        (fun q₁ hq₁ ↦ hf₂_supp _ (Or.inr (by simpa [pairTuple_one] using hq₁))) v₁
    rw [hq1_0, zero_mul]; rfl
  have hDF0_zero : ∫ q₀ : Space3, ∫ q₁ : Space3, ∫ v₀ : Space3, ∫ v₁ : Space3,
      DF0 q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁ = 0 := by
    have h_col0 : (∫ q₀ : Space3, ∫ q₁ : Space3, ∫ v₀ : Space3, ∫ v₁ : Space3,
          DF0 q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁) =
        ∫ q₀ : Space3, ∫ x : Space3 × (Space3 × Space3),
          DF0 q₀ x.1 x.2.1 x.2.2 * maxwellianVelDensity A u₀ x.2.1 *
            maxwellianVelDensity A u₀ x.2.2 := by
      refine integral_congr_ae (ae_of_all _ fun q₀ ↦ ?_)
      dsimp only
      have h_inner_eq : (∫ q₁ : Space3, ∫ v₀ : Space3, ∫ v₁ : Space3,
            DF0 q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁) =
          ∫ q₁ : Space3, ∫ v : Space3 × Space3,
            DF0 q₀ q₁ v.1 v.2 * maxwellianVelDensity A u₀ v.1 * maxwellianVelDensity A u₀ v.2 :=
        integral_congr_ae (ae_of_all _ fun q₁ ↦ (integral_prod (fun v : Space3 × Space3 ↦
          DF0 q₀ q₁ v.1 v.2 * maxwellianVelDensity A u₀ v.1 * maxwellianVelDensity A u₀ v.2)
          (by have := h0_int2 q₀ q₁; rwa [← Measure.volume_eq_prod])).symm)
      rw [h_inner_eq]
      exact (integral_prod (fun x : Space3 × (Space3 × Space3) ↦
        DF0 q₀ x.1 x.2.1 x.2.2 * maxwellianVelDensity A u₀ x.2.1 * maxwellianVelDensity A u₀ x.2.2)
        (by have := h0_int3 q₀; rwa [← Measure.volume_eq_prod])).symm
    rw [h_col0, ← integral_prod _ h0_int4D, integral_prod_symm _ h0_int4D]
    refine integral_eq_zero_of_ae (ae_of_all _ fun ⟨q₁, v₀, v₁⟩ ↦ ?_)
    have hmul : (∫ q₀ : Space3,
          DF0 q₀ q₁ v₀ v₁ * maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁) =
        (∫ q₀ : Space3, DF0 q₀ q₁ v₀ v₁) *
          (maxwellianVelDensity A u₀ v₀ * maxwellianVelDensity A u₀ v₁) := by
      simp_rw [mul_assoc]; exact integral_mul_const _ _
    dsimp only; rw [hmul]
    have hq0_0 : ∫ q₀ : Space3, DF0 q₀ q₁ v₀ v₁ = 0 := by
      have hp : (fun q' : Space3 ↦ pairTuple (q', v₀) (q₁, v₁)) =
          fun q' i ↦ if i = 0 then (q', v₀) else (q₁, v₁) := funext fun q' ↦ funext fun i ↦ by
        fin_cases i <;> simp [pairTuple_zero, pairTuple_one]
      have hcd : ContDiff ℝ 1 (fun q' : Space3 ↦ f₂ (pairTuple (q', v₀) (q₁, v₁))) := by
        rw [show (fun q' : Space3 ↦ f₂ (pairTuple (q', v₀) (q₁, v₁))) =
            fun q' ↦ f₂ (fun i ↦ if i = 0 then (q', v₀) else (q₁, v₁)) from
          funext fun q' ↦ congrArg f₂ (congrFun hp q')]
        refine hf₂.comp (contDiff_pi.mpr fun i ↦ ?_)
        by_cases hi : i = 0
        · subst hi; simpa using contDiff_id.prodMk contDiff_const
        · have : i = 1 := by omega
          subst this; simpa using contDiff_const
      exact integral_fderiv_compact_eq_zero (R := R) hcd
        (fun q₀ hq₀ ↦ hf₂_supp _ (Or.inl (by simpa [pairTuple_zero] using hq₀))) v₀
    rw [hq0_0, zero_mul]; rfl
  rw [h1_zero, h2_split, hDF0_zero, hDF1_zero, add_zero, mul_zero, mul_zero, add_zero, neg_zero]

/-- Integrability of any smooth local observable `g` under the ideal-gas Poisson–Maxwellian Gibbs
measure `poissonConfigMeasure ρ₀.toNNReal (idealGasRefMeasure A u₀)`. -/
theorem idealGas_isSmoothLocalObservable_integrable {A : ℝ} (hA : 0 < A) (u₀ : Space3)
    {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) {g : PhaseConfig → ℝ} (hg : IsSmoothLocalObservable g) :
    Integrable g (poissonConfigMeasure ρ₀.toNNReal (idealGasRefMeasure A u₀)) := by
  rw [isSmoothLocalObservable_iff] at hg
  rcases hg with ⟨f₁, f₂, R, C, rfl, hR, hC, hf₁, hf₂, hf₁_supp, hf₂_supp, hf₁_bd, _, _,
    hf₂_bd, _⟩
  have h1 := idealGas_oneBody_expectation_poly hA u₀ hρ 3 hR hC hf₁.continuous.measurable
    hf₁_supp hf₁_bd
  have h2_bd : ∀ u : Fin 2 → Space3 × Space3,
      |f₂ u| ≤ C * (1 + ‖(u 0).2‖ ^ 1) * (1 + ‖(u 1).2‖ ^ 1) := fun u ↦ by
    refine (hf₂_bd u).trans ?_
    simp only [pow_one]
    have h0 : 0 ≤ ‖(u 0).2‖ := norm_nonneg _
    have h1' : 0 ≤ ‖(u 1).2‖ := norm_nonneg _
    have hineq : 1 + ‖(u 0).2‖ + ‖(u 1).2‖ ≤ (1 + ‖(u 0).2‖) * (1 + ‖(u 1).2‖) := by nlinarith
    calc C * (1 + ‖(u 0).2‖ + ‖(u 1).2‖)
        ≤ C * ((1 + ‖(u 0).2‖) * (1 + ‖(u 1).2‖)) := mul_le_mul_of_nonneg_left hineq hC
      _ = C * (1 + ‖(u 0).2‖) * (1 + ‖(u 1).2‖) := (mul_assoc _ _ _).symm
  have h2 := idealGas_twoBody_expectation_poly hA u₀ hρ 1 hR hC hf₂.continuous.measurable
    hf₂_supp h2_bd
  rw [show pairLocalObs f₁ f₂ = fun ω ↦ oneBodyObs f₁ ω + twoBodyObs f₂ ω from
    funext (pairLocalObs_def f₁ f₂)]
  exact h1.1.add h2.1

/-- Integrability of `phaseConfigLiouville (fun _ ↦ 0) g` under the ideal-gas Poisson–Maxwellian
Gibbs measure for every smooth local observable `g`. -/
theorem idealGas_phaseConfigLiouville_integrable {A : ℝ} (hA : 0 < A) (u₀ : Space3)
    {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) {g : PhaseConfig → ℝ} (hg : IsSmoothLocalObservable g) :
    Integrable (phaseConfigLiouville (fun _ ↦ 0) g)
      (poissonConfigMeasure ρ₀.toNNReal (idealGasRefMeasure A u₀)) :=
  (idealGas_phaseConfigLiouville_integrable_and_integral_eq_zero hA u₀ hρ hg).1

/-- Stationarity of `idealGasGibbsMeasure` under the free Liouville generator
`phaseConfigLiouville (fun _ ↦ 0)`: `∫ ω, phaseConfigLiouville 0 g ω ∂P = 0` for every smooth
local observable `g`. -/
theorem idealGas_phaseConfigLiouville_integral_eq_zero {A : ℝ} (hA : 0 < A) (u₀ : Space3)
    {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) {g : PhaseConfig → ℝ} (hg : IsSmoothLocalObservable g) :
    ∫ ω, phaseConfigLiouville (fun _ ↦ 0) g ω
      ∂poissonConfigMeasure ρ₀.toNNReal (idealGasRefMeasure A u₀) = 0 :=
  (idealGas_phaseConfigLiouville_integrable_and_integral_eq_zero hA u₀ hρ hg).2

/-! ### 2. `L²` Moment Integrability, `IsLocalEquilibrium`, and Theorem 1.1 Witness -/

private lemma measurable_ballIndicator (f : Space3 × Space3 → ℝ) (hf : Measurable f) :
    Measurable fun p : Space3 × Space3 ↦
      (Metric.ball (0 : Space3) 1).indicator (fun _ ↦ f p) p.1 := by
  have heq : (fun p : Space3 × Space3 ↦ (Metric.ball (0 : Space3) 1).indicator (fun _ ↦ f p) p.1) =
      (Metric.ball (0 : Space3) 1 ×ˢ Set.univ).indicator f := by
    ext ⟨q, v⟩
    by_cases hq : q ∈ Metric.ball (0 : Space3) 1 <;> simp [hq]
  rw [heq]
  exact hf.indicator (measurableSet_ball.prod MeasurableSet.univ)

private lemma idealGas_oneBody_sq_integrable {A : ℝ} (hA : 0 < A) (u₀ : Space3) {ρ₀ : ℝ}
    (hρ : 0 ≤ ρ₀) (k : ℕ) {h : Space3 × Space3 → ℝ} {C : ℝ} (hC : 0 ≤ C) (hh_meas : Measurable h)
    (hh_supp : ∀ q v, 1 ≤ ‖q‖ → h (q, v) = 0) (hh_bd : ∀ q v, |h (q, v)| ≤ C * (1 + ‖v‖ ^ k)) :
    let P := poissonConfigMeasure ρ₀.toNNReal (idealGasRefMeasure A u₀)
    Integrable (fun ω : PhaseConfig ↦ oneBodyObs h ω ^ 2) P := by
  intro P
  have h1 := idealGas_oneBody_expectation_poly hA u₀ hρ (2 * k) (C := 2 * C ^ 2)
    zero_lt_one (by positivity)
    (hh_meas.pow_const 2) (fun q v hq ↦ by simp [hh_supp q v hq]) (fun q v ↦ by
      have ha := hh_bd q v
      have hv : 0 ≤ ‖v‖ := norm_nonneg v
      have h_ineq : (1 + ‖v‖ ^ k) ^ 2 ≤ 2 * (1 + ‖v‖ ^ (2 * k)) := by
        rw [pow_mul']; nlinarith [sq_nonneg (1 - ‖v‖ ^ k)]
      calc |h (q, v) ^ 2| = |h (q, v)| ^ 2 := abs_pow _ 2
        _ ≤ (C * (1 + ‖v‖ ^ k)) ^ 2 := by nlinarith [abs_nonneg (h (q, v))]
        _ = C ^ 2 * (1 + ‖v‖ ^ k) ^ 2 := by ring
        _ ≤ C ^ 2 * (2 * (1 + ‖v‖ ^ (2 * k))) := mul_le_mul_of_nonneg_left h_ineq (sq_nonneg C)
        _ = (2 * C ^ 2) * (1 + ‖v‖ ^ (2 * k)) := by ring)
  have h2 := idealGas_twoBody_expectation_poly hA u₀ hρ k (C := C ^ 2) zero_lt_one (by positivity)
    (f₂ := fun u : Fin 2 → Space3 × Space3 ↦ h (u 0) * h (u 1))
    ((hh_meas.comp (continuous_apply 0).measurable).mul
      (hh_meas.comp (continuous_apply 1).measurable))
    (fun u hu ↦ by
      rcases hu with hu0 | hu1
      · simp [hh_supp _ _ hu0]
      · simp [hh_supp _ _ hu1])
    (fun u ↦ by
      rw [abs_mul]
      calc |h (u 0)| * |h (u 1)| ≤ (C * (1 + ‖(u 0).2‖ ^ k)) * (C * (1 + ‖(u 1).2‖ ^ k)) :=
            mul_le_mul (hh_bd _ _) (hh_bd _ _) (abs_nonneg _) (by positivity)
        _ = C ^ 2 * (1 + ‖(u 0).2‖ ^ k) * (1 + ‖(u 1).2‖ ^ k) := by ring)
  have hae : (fun ω : PhaseConfig ↦ oneBodyObs h ω ^ 2) =ᵐ[P]
      fun ω ↦ oneBodyObs (fun p ↦ h p ^ 2) ω +
        2 * twoBodyObs (fun u ↦ h (u 0) * h (u 1)) ω := by
    filter_upwards [ae_isSpatiallyLocallyFinite_poisson hA u₀ ρ₀.toNNReal] with ω hω
    have hB_fin : (ω.pts ∩ (Metric.ball (0 : Space3) 1 ×ˢ Set.univ)).Finite :=
      isSpatiallyLocallyFinite_iff.mp hω Metric.isBounded_ball
    have hS_fin : {p : ω.pts | p.1.1 ∈ Metric.ball (0 : Space3) 1}.Finite := by
      let Bω := ↥(ω.pts ∩ (Metric.ball (0 : Space3) 1 ×ˢ Set.univ))
      have : Finite Bω := hB_fin.to_subtype
      refine Finite.of_injective (fun p ↦ (⟨p.1.1, p.1.2, p.2, trivial⟩ : Bω)) ?_
      intro a b hab
      exact Subtype.ext (Subtype.ext (congrArg (fun x : Bω ↦ x.1) hab))
    let S : Finset ω.pts := hS_fin.toFinset
    have h1b : oneBodyObs h ω = ∑ p ∈ S, h p.1 := by
      rw [oneBodyObs_def]
      exact tsum_eq_sum fun p hp ↦ hh_supp p.1.1 p.1.2 (by
        simpa [S, hS_fin, Set.Finite.mem_toFinset, Metric.mem_ball, dist_zero_right, not_lt]
          using hp)
    have h1b_sq : oneBodyObs (fun p ↦ h p ^ 2) ω = ∑ p ∈ S, h p.1 ^ 2 := by
      rw [oneBodyObs_def]
      exact tsum_eq_sum fun p hp ↦ by
        simp [hh_supp p.1.1 p.1.2 (by
          simpa [S, hS_fin, Set.Finite.mem_toFinset, Metric.mem_ball, dist_zero_right, not_lt]
            using hp)]
    let S2_fin : {t : distinctTuples 2 ω.pts |
        (t.1 0).1 ∈ Metric.ball (0 : Space3) 1 ∧
        (t.1 1).1 ∈ Metric.ball (0 : Space3) 1}.Finite := by
      let Bω := ↥(ω.pts ∩ (Metric.ball (0 : Space3) 1 ×ˢ Set.univ))
      have : Finite Bω := hB_fin.to_subtype
      refine Finite.of_injective (fun t ↦ (fun i : Fin 2 ↦
        (⟨t.1.1 i, (mem_distinctTuples_iff.mp t.1.2).2 ⟨i, rfl⟩,
          by fin_cases i <;> [exact t.2.1; exact t.2.2], trivial⟩ : Bω))) ?_
      intro a b hab
      exact Subtype.ext (Subtype.ext
        (funext fun i ↦ Subtype.ext_iff.mp (congrArg (fun f ↦ f i) hab)))
    let S2 : Finset (distinctTuples 2 ω.pts) := S2_fin.toFinset
    have h2b : 2 * twoBodyObs (fun u ↦ h (u 0) * h (u 1)) ω =
        ∑ p ∈ S, ∑ y ∈ S with y ≠ p, h p.1 * h y.1 := by
      rw [twoBodyObs_def, ← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 from by norm_num, one_mul]
      have hts2 : (∑' t : distinctTuples 2 ω.pts, h (t.1 0) * h (t.1 1)) =
          ∑ t ∈ S2, h (t.1 0) * h (t.1 1) := by
        refine tsum_eq_sum fun t ht ↦ ?_
        have ht' : 1 ≤ ‖(t.1 0).1‖ ∨ 1 ≤ ‖(t.1 1).1‖ := by
          by_contra hnot
          rw [not_or, not_le, not_le] at hnot
          exact ht (S2_fin.mem_toFinset.mpr
            ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hnot.1,
             by simpa only [Metric.mem_ball, dist_zero_right] using hnot.2⟩)
        rcases ht' with h0 | h1'
        · simp [hh_supp _ _ h0]
        · simp [hh_supp _ _ h1']
      rw [hts2]
      exact sum_distinctTuples_eq_sigma
        (fun p ↦ hS_fin.mem_toFinset) (fun t ↦ S2_fin.mem_toFinset) (fun p₀ p₁ ↦ h p₀ * h p₁)
    rw [h1b, h1b_sq, h2b, sq, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase S (fun y ↦ h p.1 * h y.1) hp, sq]
    congr 1
    exact Finset.sum_congr (by ext y; simp [Finset.mem_erase, Finset.mem_filter, and_comm])
      fun _ _ ↦ rfl
  exact (h1.1.add (h2.1.const_mul 2)).congr hae.symm

private def idealGasFreeFlowEquiv (τ : ℝ) : PhaseConfig ≃ᵐ PhaseConfig where
  toFun := idealGasFreeFlow τ
  invFun := idealGasFreeFlow (-τ)
  left_inv ω := by rw [← idealGasFreeFlow_add, add_neg_cancel, idealGasFreeFlow_zero]
  right_inv ω := by rw [← idealGasFreeFlow_add, neg_add_cancel, idealGasFreeFlow_zero]
  measurable_toFun := measurable_idealGasFreeFlow τ
  measurable_invFun := measurable_idealGasFreeFlow (-τ)

private def phaseConfigShiftEquiv (y : Space3) : PhaseConfig ≃ᵐ PhaseConfig where
  toFun := phaseConfigShift y
  invFun := phaseConfigShift (-y)
  left_inv ω := by rw [← phaseConfigShift_add, add_neg_cancel, phaseConfigShift_zero]
  right_inv ω := by rw [← phaseConfigShift_add, neg_add_cancel, phaseConfigShift_zero]
  measurable_toFun := measurable_phaseConfigShift y
  measurable_invFun := measurable_phaseConfigShift (-y)

private lemma ballParticleCount_shift_eq (x : Space3) (ω : PhaseConfig) :
    ballParticleCount x ω = ballParticleCount 0 (phaseConfigShift x ω) := by
  let e : ω.pts ≃ (phaseConfigShift x ω).pts :=
    { toFun := fun p ↦ ⟨(p.1.1 - x, p.1.2), by
        rw [pts_phaseConfigShift]; exact ⟨p.1, p.2, rfl⟩⟩
      invFun := fun q ↦ ⟨(q.1.1 + x, q.1.2), mem_pts_phaseConfigShift.mp q.2⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext (sub_add_cancel _ _) rfl)
      right_inv := fun q ↦ Subtype.ext (Prod.ext (add_sub_cancel_right _ _) rfl) }
  rw [ballParticleCount_def, ballParticleCount_def, ← e.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hmem : p.1.1 - x ∈ Metric.ball (0 : Space3) 1 ↔ p.1.1 ∈ Metric.ball x 1 := by
    simp only [Metric.mem_ball, dist_eq_norm, sub_zero]
  by_cases hp : p.1.1 ∈ Metric.ball x 1
  · dsimp [e]; rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hmem.mpr hp)]
  · dsimp [e]; rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt hmem.mp hp)]

private lemma ballKineticEnergy_shift_eq (x : Space3) (ω : PhaseConfig) :
    ballKineticEnergy x ω = ballKineticEnergy 0 (phaseConfigShift x ω) := by
  let e : ω.pts ≃ (phaseConfigShift x ω).pts :=
    { toFun := fun p ↦ ⟨(p.1.1 - x, p.1.2), by
        rw [pts_phaseConfigShift]; exact ⟨p.1, p.2, rfl⟩⟩
      invFun := fun q ↦ ⟨(q.1.1 + x, q.1.2), mem_pts_phaseConfigShift.mp q.2⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext (sub_add_cancel _ _) rfl)
      right_inv := fun q ↦ Subtype.ext (Prod.ext (add_sub_cancel_right _ _) rfl) }
  rw [ballKineticEnergy_def, ballKineticEnergy_def]; congr 1
  rw [← e.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hmem : p.1.1 - x ∈ Metric.ball (0 : Space3) 1 ↔ p.1.1 ∈ Metric.ball x 1 := by
    simp only [Metric.mem_ball, dist_eq_norm, sub_zero]
  by_cases hp : p.1.1 ∈ Metric.ball x 1
  · dsimp [e]; rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hmem.mpr hp)]
  · dsimp [e]; rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt hmem.mp hp)]

/-- Stationarity and finiteness of `L²` unit-ball particle count and kinetic energy moments under
the free ideal-gas flow and Poisson–Maxwellian Gibbs measure. -/
theorem idealGas_L2_integrable {A : ℝ} (hA : 0 < A) (u₀ : Space3) {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀)
    (z : Fin 3 → ℤ) (τ : ℝ) :
    let P := poissonConfigMeasure ρ₀.toNNReal (idealGasRefMeasure A u₀)
    (∫⁻ ω : PhaseConfig,
      (ballParticleCount (latticePt3 z) (idealGasFreeFlow τ ω) ^ 2 +
        ballKineticEnergy (latticePt3 z) (idealGasFreeFlow τ ω) ^ 2) ∂P) =
      (∫⁻ ω : PhaseConfig, (ballParticleCount 0 ω ^ 2 + ballKineticEnergy 0 ω ^ 2) ∂P) ∧
      (∫⁻ ω : PhaseConfig, (ballParticleCount 0 ω ^ 2 + ballKineticEnergy 0 ω ^ 2) ∂P) < ⊤ := by
  intro P
  let h0 : Space3 × Space3 → ℝ := fun p ↦ (Metric.ball (0 : Space3) 1).indicator (fun _ ↦ 1) p.1
  let h2 : Space3 × Space3 → ℝ :=
    fun p ↦ (Metric.ball (0 : Space3) 1).indicator (fun _ ↦ (1 / 2 : ℝ) * ‖p.2‖ ^ 2) p.1
  have h0_int : Integrable (fun ω : PhaseConfig ↦ oneBodyObs h0 ω ^ 2) P :=
    idealGas_oneBody_sq_integrable hA u₀ hρ 0 (C := (1 : ℝ)) zero_le_one
      (measurable_ballIndicator _ measurable_const)
      (fun q v hq ↦ Set.indicator_of_notMem (by
        simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hq) _)
      (fun q v ↦ by
        dsimp [h0]; by_cases hq : q ∈ Metric.ball (0 : Space3) 1 <;>
          simp [hq, abs_of_nonneg])
  have h2_int : Integrable (fun ω : PhaseConfig ↦ oneBodyObs h2 ω ^ 2) P :=
    idealGas_oneBody_sq_integrable hA u₀ hρ 2 (C := (1 / 2 : ℝ)) (by positivity)
      (measurable_ballIndicator _ (measurable_const.mul ((continuous_norm.pow 2).measurable.comp
        measurable_snd)))
      (fun q v hq ↦ Set.indicator_of_notMem (by
        simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hq) _)
      (fun q v ↦ by
        dsimp [h2]; by_cases hq : q ∈ Metric.ball (0 : Space3) 1
        · rw [Set.indicator_of_mem hq, abs_of_nonneg (by positivity)]
          nlinarith [sq_nonneg ‖v‖]
        · rw [Set.indicator_of_notMem hq, abs_zero]; positivity)
  have h0_sum : Integrable (fun ω : PhaseConfig ↦ oneBodyObs h0 ω ^ 2 + oneBodyObs h2 ω ^ 2) P :=
    h0_int.add h2_int
  have hae : (fun ω : PhaseConfig ↦ ballParticleCount 0 ω ^ 2 + ballKineticEnergy 0 ω ^ 2) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (oneBodyObs h0 ω ^ 2 + oneBodyObs h2 ω ^ 2) := by
    filter_upwards [ae_isSpatiallyLocallyFinite_poisson hA u₀ ρ₀.toNNReal] with ω hω
    have hc_lt : ballParticleCount 0 ω < ⊤ :=
      ballParticleCount_lt_top_of_isSpatiallyLocallyFinite hω 0
    have he_lt : ballKineticEnergy 0 ω < ⊤ :=
      ballKineticEnergy_lt_top_of_isSpatiallyLocallyFinite hω 0
    have hc_eq : (ballParticleCount 0 ω).toReal = oneBodyObs h0 ω := by
      rw [ballParticleCount_toReal_eq_tsum hω 0, oneBodyObs_def]
    have he_eq : (ballKineticEnergy 0 ω).toReal = oneBodyObs h2 ω := by
      rw [ballKineticEnergy_toReal_eq_tsum hω 0, oneBodyObs_def, ← tsum_mul_left]
      refine tsum_congr fun p ↦ ?_
      dsimp [h2]; by_cases hp : p.1.1 ∈ Metric.ball (0 : Space3) 1 <;> simp [hp]
    rw [← ENNReal.ofReal_toReal hc_lt.ne, ← ENNReal.ofReal_toReal he_lt.ne, hc_eq, he_eq,
      ← ENNReal.ofReal_pow (by rw [← hc_eq]; exact ENNReal.toReal_nonneg) 2,
      ← ENNReal.ofReal_pow (by rw [← he_eq]; exact ENNReal.toReal_nonneg) 2,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  have hmp : MeasurePreserving
      ((idealGasFreeFlowEquiv τ).trans (phaseConfigShiftEquiv (latticePt3 z))) P P :=
    (measurePreserving_phaseConfigShift hA u₀ ρ₀.toNNReal (latticePt3 z)).comp
      (measurePreserving_idealGasFreeFlow hA u₀ ρ₀.toNNReal τ)
  have heq : (fun ω : PhaseConfig ↦
        ballParticleCount (latticePt3 z) (idealGasFreeFlow τ ω) ^ 2 +
          ballKineticEnergy (latticePt3 z) (idealGasFreeFlow τ ω) ^ 2) =
      fun ω : PhaseConfig ↦
        ballParticleCount 0 (((idealGasFreeFlowEquiv τ).trans
          (phaseConfigShiftEquiv (latticePt3 z))) ω) ^ 2 +
        ballKineticEnergy 0 (((idealGasFreeFlowEquiv τ).trans
          (phaseConfigShiftEquiv (latticePt3 z))) ω) ^ 2 := by
    ext ω
    rw [MeasurableEquiv.trans_apply]
    change ballParticleCount (latticePt3 z) (idealGasFreeFlow τ ω) ^ 2 +
        ballKineticEnergy (latticePt3 z) (idealGasFreeFlow τ ω) ^ 2 =
      ballParticleCount 0 (phaseConfigShift (latticePt3 z) (idealGasFreeFlow τ ω)) ^ 2 +
        ballKineticEnergy 0 (phaseConfigShift (latticePt3 z) (idealGasFreeFlow τ ω)) ^ 2
    rw [ballParticleCount_shift_eq, ballKineticEnergy_shift_eq]
  have hm0 : Measurable fun ω : PhaseConfig ↦
      ballParticleCount 0 ω ^ 2 + ballKineticEnergy 0 ω ^ 2 :=
    ((measurable_ballParticleCount 0).pow_const 2).add
      ((measurable_ballKineticEnergy 0).pow_const 2)
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact hmp.lintegral_comp' hm0.aemeasurable
  · rw [lintegral_congr_ae hae]
    have hfin := h0_sum.2
    rw [hasFiniteIntegral_iff_eNorm] at hfin
    refine hfin.trans_le' (le_of_eq (lintegral_congr fun ω ↦ ?_))
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]


end Papers.arxiv_2608_10612
