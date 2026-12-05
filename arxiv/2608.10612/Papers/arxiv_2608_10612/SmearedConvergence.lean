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

public import Papers.arxiv_2608_10612.ShiftedBounds

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Macroscopic `ε → 0⁺` Convergence of Smeared Empirical Observables

Uniform bounds and dominated-convergence `ε → 0⁺` limits under `IsLocalEquilibrium` for
spatially smeared 1-body observables, point-evaluated 2-body observables, and segment-averaged
2-body virial observables, preparing `EulerClosureWitness.lean` (`arXiv:2608.10612v1`, Section 1.2)
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.10612».smeared_oneBody_bound_and_tendsto`:
  uniform `s ∈ [0, T_max]` bound and `ε → 0⁺` limit for 1-body smeared observables.
* `Papers.«arxiv-2608.10612».smeared_twoBody_core`,
  `Papers.«arxiv-2608.10612».smeared_twoBody_pt_bound_and_tendsto`,
  `Papers.«arxiv-2608.10612».smeared_twoBody_seg_bound_and_tendsto`:
  uniform `s ∈ [0, T_max]` bounds and `ε → 0⁺` limits for short-range 2-body smeared observables
  with spatial kernel `a(ε q₀)` and segment-averaged partial `segmentAvgPartial ε φ α q₀ q₁`.

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 1.2, lines 284–378):
  macroscopic Fubini localization and local-equilibrium convergence step in Theorem 1.1.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2608_10612

private lemma summable_oneBody_bdd_sc {ω : PhaseConfig} {Λ : Set Space3} (hΛ : IsBounded Λ)
    (hω : IsSpatiallyLocallyFinite ω) {f₁ : Space3 × Space3 → ℝ}
    (hf₁ : ∀ q v, q ∉ Λ → f₁ (q, v) = 0) : Summable fun p : ω.pts ↦ f₁ p.1 := by
  have hfin : (Subtype.val ⁻¹' (ω.pts ∩ Λ ×ˢ univ) : Set ω.pts).Finite :=
    (isSpatiallyLocallyFinite_iff.mp hω hΛ).preimage Subtype.val_injective.injOn
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun p hp ↦ ?_
  rw [Set.Finite.mem_toFinset] at hp
  exact hf₁ p.1.1 p.1.2 fun hq ↦ hp ⟨p.2, hq, trivial⟩

private lemma summable_twoBody_bdd_sc {ω : PhaseConfig} {Λ : Set Space3} (hΛ : IsBounded Λ)
    (hω : IsSpatiallyLocallyFinite ω) {f₂ : (Fin 2 → Space3 × Space3) → ℝ}
    (hf₂ : ∀ u : Fin 2 → Space3 × Space3, (u 0).1 ∉ Λ ∨ (u 1).1 ∉ Λ → f₂ u = 0) :
    Summable fun u : distinctTuples 2 ω.pts ↦ f₂ u.1 := by
  have hfin := finite_distinctTuples 2 (isSpatiallyLocallyFinite_iff.mp hω hΛ)
  have hsupp_fin : {u : distinctTuples 2 ω.pts | f₂ u.1 ≠ 0}.Finite :=
    Set.Finite.of_finite_image (f := Subtype.val) (hfin.subset (by
      rintro _ ⟨u, hu, rfl⟩
      have hboth : (u.1 0).1 ∈ Λ ∧ (u.1 1).1 ∈ Λ := by
        by_contra hnot; exact hu (hf₂ u.1 (by tauto))
      refine mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp u.2).1, ?_⟩
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨0, rfl⟩, hboth.1, trivial⟩
      · exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨1, rfl⟩, hboth.2, trivial⟩))
      Subtype.val_injective.injOn
  exact summable_of_ne_finset_zero (s := hsupp_fin.toFinset) fun u hu ↦ by
    by_contra hne; exact hu (hsupp_fin.mem_toFinset.mpr hne)

/-- Uniform `s ∈ [0, T_max]` bound and `ε → 0⁺` convergence for 1-body smeared empirical
observables under `IsLocalEquilibrium`. -/
theorem smeared_oneBody_bound_and_tendsto {μ : ℝ → Measure PhaseConfig}
    {T : ℝ → ℝ → PhaseConfig → PhaseConfig}
    {L : ℝ → (PhaseConfig → ℝ) → (PhaseConfig → ℝ)}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig}
    {ρ : ℝ → Space3 → ℝ} {u : ℝ → Space3 → Space3} {e : ℝ → Space3 → ℝ}
    (hLE : IsLocalEquilibrium μ T L (fun _ ↦ phaseConfigShift) ν_eq IsSmoothLocalObservable
      ballParticleCount ballKineticEnergy ρ u e)
    (hT_meas : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ≥ 0, AEMeasurable (T ε τ) (μ ε))
    {T_max : ℝ} (hTmax : 0 < T_max)
    {a : Space3 → ℝ} (ha : Continuous a) {R_a : ℝ} (_hRa : 0 < R_a)
    (ha_supp : ∀ y : Space3, R_a ≤ ‖y‖ → a y = 0)
    {ψ : Space3 → ℝ} (hψ : ContDiff ℝ 1 ψ) {C_ψ : ℝ} (hCψ : 0 ≤ C_ψ)
    (hψ_bd : ∀ v : Space3, |ψ v| ≤ C_ψ * (1 + ‖v‖ ^ 3))
    (hdψ_bd : ∀ v : Space3, ‖fderiv ℝ ψ v‖ ≤ C_ψ * (1 + ‖v‖ ^ 2)) :
    (∃ M ≥ 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T_max,
      |∫ ω, oneBodyObs (fun p ↦ ε ^ 3 * a (ε • p.1) * ψ p.2) (T ε (ε⁻¹ * s) ω) ∂(μ ε)| ≤ M) ∧
      ∀ s ∈ Icc (0 : ℝ) T_max,
        Tendsto (fun ε ↦ ∫ ω, oneBodyObs (fun p ↦ ε ^ 3 * a (ε • p.1) * ψ p.2)
            (T ε (ε⁻¹ * s) ω) ∂(μ ε)) (𝓝[>] 0)
          (𝓝 (∫ x : Space3, a x * ∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) * ψ p'.2) ω
            ∂(ν_eq (ρ s x) (u s x) (e s x)))) := by
  obtain ⟨hT_locFin, hL2_int, hL2_bd_all⟩ := isLocalEquilibrium_L2_locFin hLE hT_meas
  obtain ⟨C_T, hC_T⟩ := hL2_bd_all T_max hTmax
  obtain ⟨C_a, hCa, ha_bd⟩ := exists_sup_bound_cpt ha ha_supp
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
  let K_dom : ℝ := 8 * ((2 * ⌈(2 : ℝ) + 2⌉₊ + 1 : ℝ) ^ 3) * (1 + 729 ^ 2 * max C_T 0)
  have hK_nn : 0 ≤ K_dom := by positivity
  have hχ_obs : IsSmoothLocalObservable (oneBodyObs (fun p' ↦ chi3 (-p'.1) * ψ p'.2)) := by
    refine isSmoothLocalObservable_oneBody (isSmoothOneBodyKernel_iff (R := 2)
      (C := C₁ * C_ψ).mpr ⟨by norm_num, mul_nonneg hC₁ hCψ,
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
          ≤ (C_ψ * (1 + ‖v‖ ^ 3)) * C₁ := mul_le_mul (hψ_bd v)
            ((hdχ_bd (-q)).trans ((le_max_right _ _).trans (le_max_left _ _))) (norm_nonneg _)
            (by positivity)
        _ = C₁ * C_ψ * (1 + ‖v‖ ^ 3) := by ring
    · have hfd : HasFDerivAt (fun v' : Space3 ↦ chi3 (-q) * ψ v')
          (chi3 (-q) • fderiv ℝ ψ v) v :=
        ((hψ.differentiable (by norm_num)).differentiableAt (x := v)).hasFDerivAt.const_mul _
      have hχq : |chi3 (-q)| ≤ C_χ := (Real.norm_eq_abs _).symm.trans_le (hχ_bd (-q))
      rw [hfd.fderiv, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hχq.trans ((le_max_left _ _).trans (le_max_left _ _)))
        (hdψ_bd v) (norm_nonneg _) hC₁).trans_eq (by ring)
  let R_loc : ℝ := R_a + 2
  let M₁ : ℝ := C₁ * C_a * C_ψ * K_dom
  have hM₁_nn : 0 ≤ M₁ := by positivity
  let boundFn : Space3 → ℝ := (Metric.ball (0 : Space3) R_loc).indicator (fun _ ↦ M₁)
  have hbound_int : Integrable boundFn volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne) |>.integrable_indicator measurableSet_ball
  have hvanish : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x : Space3, R_loc ≤ ‖x‖ → ∀ p' : Space3 × Space3,
      chi3 (-p'.1) * a (x + ε • p'.1) * ψ p'.2 = 0 := fun ε hε x hx p' ↦ by
    rcases le_or_gt 2 ‖p'.1‖ with hp | hp
    · rw [chi3_zero_outside (by simpa [norm_neg] using hp), zero_mul, zero_mul]
    · have hax : R_a ≤ ‖x + ε • p'.1‖ := by
        have ht := norm_add_le (x + ε • p'.1) (-(ε • p'.1))
        rw [add_neg_cancel_right, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε.1] at ht
        nlinarith [norm_nonneg p'.1, hε.1, hε.2]
      rw [ha_supp _ hax, mul_zero, zero_mul]
  have hfub : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T_max,
      let F := fun x ω ↦ oneBodyObs (fun p' ↦ chi3 (-p'.1) * a (x + ε • p'.1) * ψ p'.2)
        (phaseConfigShift (ε⁻¹ • x) (T ε (ε⁻¹ * s) ω))
      Integrable (Function.uncurry F) (volume.prod (μ ε)) ∧
        (∀ x, Integrable (fun ω ↦ F x ω) (μ ε) ∧ |∫ ω, F x ω ∂(μ ε)| ≤ boundFn x) ∧
        (∫ ω, oneBodyObs (fun p ↦ ε ^ 3 * a (ε • p.1) * ψ p.2) (T ε (ε⁻¹ * s) ω) ∂(μ ε)) =
          ∫ x : Space3, ∫ ω, F x ω ∂(μ ε) := fun ε hε s hs ↦ by
    have : IsProbabilityMeasure (μ ε) := hLE.1 ε hε
    let τ := ε⁻¹ * s
    have hτ : τ ∈ Icc (0 : ℝ) (ε⁻¹ * T_max) :=
      ⟨mul_nonneg (inv_nonneg.mpr hε.1.le) hs.1,
       mul_le_mul_of_nonneg_left hs.2 (inv_nonneg.mpr hε.1.le)⟩
    have hL2_bd : ∀ z : Fin 3 → ℤ, ∫ ω, ((ballParticleCount (latticePt3 z) (T ε τ ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ε τ ω)).toReal ^ 2) ∂(μ ε) ≤ C_T :=
      fun z ↦ hC_T ε hε z τ hτ
    let F : Space3 → PhaseConfig → ℝ := fun x ω ↦
      oneBodyObs (fun p' ↦ chi3 (-p'.1) * a (x + ε • p'.1) * ψ p'.2)
        (phaseConfigShift (ε⁻¹ • x) (T ε τ ω))
    have haesm : AEStronglyMeasurable (Function.uncurry F) (volume.prod (μ ε)) := by
      refine (aesm_oneBody_shifted_param (hT_meas ε hε τ hτ.1) (hT_locFin ε hε τ hτ.1) ε
        (f := fun r : Space3 × (Space3 × Space3) ↦
          chi3 (-r.2.1) * a (r.1 + ε • r.2.1) * ψ r.2.2) ?_ ?_).congr
        (Eventually.of_forall fun _ ↦ rfl)
      · have h_add : Continuous fun r : Space3 × (Space3 × Space3) ↦ r.1 + ε • r.2.1 :=
          continuous_fst.add
            ((continuous_const (y := ε)).smul (continuous_fst.comp continuous_snd))
        exact ((chi3_contDiff.continuous.comp (continuous_fst.comp continuous_snd).neg).mul
          (ha.comp h_add)).mul
          (hψ.continuous.comp (continuous_snd.comp continuous_snd)) |>.measurable
      · intro x ω hω
        exact summable_oneBody_bdd_sc (Λ := Metric.ball (0 : Space3) 2)
          Metric.isBounded_ball hω (f₁ := fun p ↦ chi3 (-p.1) * a (x + ε • p.1) * ψ p.2)
          fun q _ hq ↦ by
            rw [Metric.mem_ball, dist_zero_right, not_lt] at hq
            rw [chi3_zero_outside (by simpa [norm_neg] using hq), zero_mul, zero_mul]
    have hslice : ∀ x : Space3,
        Integrable (fun ω ↦ F x ω) (μ ε) ∧ ∫ ω, ‖F x ω‖ ∂(μ ε) ≤ boundFn x := by
      intro x
      by_cases hx : x ∈ Metric.ball (0 : Space3) R_loc
      · have hm : Measurable fun p' : Space3 × Space3 ↦
            chi3 (-p'.1) * a (x + ε • p'.1) * ψ p'.2 :=
          ((chi3_contDiff.continuous.comp continuous_fst.neg).mul
            (ha.comp (by fun_prop))).mul (hψ.continuous.comp continuous_snd) |>.measurable
        obtain ⟨hint, hbd⟩ := unif_shifted_oneBody_integrable_and_bound (hT_meas ε hε τ hτ.1)
          (hT_locFin ε hε τ hτ.1) (hL2_int ε hε τ hτ.1) hL2_bd (R := 2) (C := C₁ * C_a * C_ψ)
          (by norm_num) (by positivity) hm
          (fun q _ hq ↦ by
            rw [chi3_zero_outside (by simpa [norm_neg] using hq), zero_mul, zero_mul])
          (fun q v ↦ by
            rw [abs_mul, abs_mul, mul_assoc]
            have hχq : |chi3 (-q)| ≤ C_χ := (Real.norm_eq_abs _).symm.trans_le (hχ_bd (-q))
            have hχ1 : |chi3 (-q)| ≤ C₁ := hχq.trans ((le_max_left _ _).trans (le_max_left _ _))
            have haq : |a (x + ε • q)| ≤ C_a := (Real.norm_eq_abs _).symm.trans_le (ha_bd _)
            rw [show C₁ * C_a * C_ψ * (1 + ‖v‖ ^ 3) = C₁ * (C_a * C_ψ * (1 + ‖v‖ ^ 3)) by ring]
            refine mul_le_mul hχ1 ?_ (by positivity) hC₁
            calc |a (x + ε • q)| * |ψ v| ≤ C_a * (C_ψ * (1 + ‖v‖ ^ 3)) :=
                  mul_le_mul haq (hψ_bd v) (abs_nonneg _) hCa
              _ = C_a * C_ψ * (1 + ‖v‖ ^ 3) := by ring) (ε⁻¹ • x)
        refine ⟨hint, ?_⟩
        calc ∫ ω, ‖F x ω‖ ∂(μ ε) ≤ M₁ := hbd.trans_eq (by dsimp only [M₁, K_dom])
          _ = boundFn x := by dsimp only [boundFn]; rw [indicator_of_mem hx]
      · have hzero : F x = fun _ ↦ 0 := funext fun ω ↦ by
          dsimp only [F]; rw [oneBodyObs_def]
          rw [show (fun p' : (phaseConfigShift (ε⁻¹ • x) (T ε τ ω)).pts ↦
              chi3 (-p'.1.1) * a (x + ε • p'.1.1) * ψ p'.1.2) = fun _ ↦ 0 from funext fun p' ↦
            hvanish ε hε x (by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx) p'.1,
            tsum_zero]
        rw [hzero]; refine ⟨integrable_zero _ _ _, ?_⟩
        simp only [norm_zero, integral_zero]
        dsimp only [boundFn]; rw [indicator_of_notMem hx]
    have hprod_int : Integrable (Function.uncurry F) (volume.prod (μ ε)) := by
      refine (integrable_prod_iff haesm).mpr ⟨Eventually.of_forall fun x ↦ (hslice x).1, ?_⟩
      refine hbound_int.mono' (AEStronglyMeasurable.integral_prod_right' haesm.norm)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact (hslice x).2
    have hswap := integral_integral_swap hprod_int
    have h_ae : (fun ω ↦ oneBodyObs (fun p ↦ ε ^ 3 * a (ε • p.1) * ψ p.2) (T ε τ ω)) =ᵐ[μ ε]
        fun ω ↦ ∫ x : Space3, F x ω := by
      filter_upwards [hT_locFin ε hε τ hτ.1] with ω hω
      simpa only [mul_assoc, F] using
        oneBodyObs_mollified_fubini hω hε.1 (a := fun q ↦ a q.1 * ψ q.2) R_a
          (fun q _ hq ↦ by dsimp only; rw [ha_supp q hq, zero_mul])
    have hnorm_slice : ∀ x, |∫ ω, F x ω ∂(μ ε)| ≤ ∫ ω, ‖F x ω‖ ∂(μ ε) := fun x ↦ by
      rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    exact ⟨hprod_int, fun x ↦ ⟨(hslice x).1, (hnorm_slice x).trans (hslice x).2⟩,
      (integral_congr_ae h_ae).trans hswap.symm⟩
  refine ⟨⟨M₁ * volume.real (Metric.ball (0 : Space3) R_loc), by positivity, fun ε hε s hs ↦ ?_⟩,
    fun s hs ↦ ?_⟩
  · obtain ⟨_, hslice, heq⟩ := hfub ε hε s hs
    rw [heq]
    calc |∫ x : Space3, ∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) * a (x + ε • p'.1) * ψ p'.2)
            (phaseConfigShift (ε⁻¹ • x) (T ε (ε⁻¹ * s) ω)) ∂(μ ε)|
        ≤ ∫ x : Space3, ‖∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) * a (x + ε • p'.1) * ψ p'.2)
            (phaseConfigShift (ε⁻¹ • x) (T ε (ε⁻¹ * s) ω)) ∂(μ ε)‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ x : Space3, boundFn x :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            hbound_int (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using (hslice x).2)
      _ = M₁ * volume.real (Metric.ball (0 : Space3) R_loc) := by
          simp [boundFn, integral_indicator measurableSet_ball, mul_comm]
  · refine (tendsto_integral_filter_of_dominated_convergence
      (F := fun ε x ↦ ∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) * a (x + ε • p'.1) * ψ p'.2)
        (phaseConfigShift (ε⁻¹ • x) (T ε (ε⁻¹ * s) ω)) ∂(μ ε))
      boundFn ?_ ?_ hbound_int ?_).congr' ?_
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
      have : IsProbabilityMeasure (μ ε) := hLE.1 ε hε
      exact (hfub ε hε s hs).1.integral_prod_left.aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
      exact Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using ((hfub ε hε s hs).2.1 x).2
    · refine Eventually.of_forall fun x ↦ ?_
      have hB : Tendsto (fun ε ↦ a x * ∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) * ψ p'.2)
          (phaseConfigShift (ε⁻¹ • x) (T ε (ε⁻¹ * s) ω)) ∂(μ ε)) (𝓝[>] 0)
          (𝓝 (a x * ∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) * ψ p'.2) ω
            ∂(ν_eq (ρ s x) (u s x) (e s x)))) :=
        tendsto_const_nhds.mul (hLE.2.2.2.1 s hs.1 x _ hχ_obs).2.2
      have hA : Tendsto (fun ε ↦
          (∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) * a (x + ε • p'.1) * ψ p'.2)
            (phaseConfigShift (ε⁻¹ • x) (T ε (ε⁻¹ * s) ω)) ∂(μ ε)) -
          a x * ∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) * ψ p'.2)
            (phaseConfigShift (ε⁻¹ • x) (T ε (ε⁻¹ * s) ω)) ∂(μ ε)) (𝓝[>] 0) (𝓝 0) := by
        rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
        let δ' : ℝ := δ / (2 * (C₁ * C_ψ * K_dom + 1))
        have hδ' : 0 < δ' := div_pos hδ (by positivity)
        obtain ⟨r, hr, hr_bd⟩ := Metric.continuousAt_iff.mp ha.continuousAt δ' hδ'
        refine ⟨min 1 (r / 2), lt_min zero_lt_one (half_pos hr), fun {ε} hε_pos hε_dist ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_dist
        have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε_pos, (lt_min_iff.mp hε_dist).1.le⟩
        have hε_r : ε < r / 2 := (lt_min_iff.mp hε_dist).2
        have : IsProbabilityMeasure (μ ε) := hLE.1 ε hε
        let τ := ε⁻¹ * s
        have hτ : τ ∈ Icc (0 : ℝ) (ε⁻¹ * T_max) :=
          ⟨mul_nonneg (inv_nonneg.mpr hε.1.le) hs.1,
           mul_le_mul_of_nonneg_left hs.2 (inv_nonneg.mpr hε.1.le)⟩
        have hm2 : Measurable fun p' : Space3 × Space3 ↦ chi3 (-p'.1) * ψ p'.2 :=
          ((chi3_contDiff.continuous.comp continuous_fst.neg).mul
            (hψ.continuous.comp continuous_snd)).measurable
        have hmD : Measurable fun p' : Space3 × Space3 ↦
            chi3 (-p'.1) * (a (x + ε • p'.1) - a x) * ψ p'.2 :=
          (((chi3_contDiff.continuous.comp continuous_fst.neg).mul
            ((ha.comp (continuous_const.add
              ((continuous_const (y := ε)).smul continuous_fst))).sub continuous_const)).mul
            (hψ.continuous.comp continuous_snd)).measurable
        have h_i1 := ((hfub ε hε s hs).2.1 x).1
        have h_i2 := (unif_shifted_oneBody_integrable_and_bound (hT_meas ε hε τ hτ.1)
          (hT_locFin ε hε τ hτ.1) (hL2_int ε hε τ hτ.1) (fun z ↦ hC_T ε hε z τ hτ)
          (R := 2) (C := C₁ * C_ψ) (by norm_num) (by positivity) hm2
          (fun q _ hq ↦ by rw [chi3_zero_outside (by simpa [norm_neg] using hq), zero_mul])
          (fun q v ↦ by
            have hχq : |chi3 (-q)| ≤ C_χ := (Real.norm_eq_abs _).symm.trans_le (hχ_bd (-q))
            rw [abs_mul, mul_assoc]
            exact mul_le_mul (hχq.trans ((le_max_left _ _).trans (le_max_left _ _)))
              (hψ_bd v) (abs_nonneg _) hC₁) (ε⁻¹ • x)).1
        have h_diff := (unif_shifted_oneBody_integrable_and_bound (hT_meas ε hε τ hτ.1)
          (hT_locFin ε hε τ hτ.1) (hL2_int ε hε τ hτ.1) (fun z ↦ hC_T ε hε z τ hτ)
          (R := 2) (C := C₁ * δ' * C_ψ) (by norm_num) (by positivity) hmD
          (fun q _ hq ↦ by
            rw [chi3_zero_outside (by simpa [norm_neg] using hq), zero_mul, zero_mul])
          (fun q v ↦ by
            by_cases hq2 : 2 ≤ ‖q‖
            · rw [chi3_zero_outside (by simpa [norm_neg] using hq2), zero_mul, zero_mul, abs_zero]
              positivity
            · push Not at hq2
              have hax_le : |a (x + ε • q) - a x| ≤ δ' := by
                have hd : dist (x + ε • q) x < r := by
                  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                    abs_of_pos hε.1]
                  nlinarith [norm_nonneg q, hε.1, hε_r]
                have hlt : dist (a (x + ε • q)) (a x) < δ' := hr_bd hd
                rw [Real.dist_eq] at hlt
                exact hlt.le
              rw [abs_mul, abs_mul, mul_assoc]
              have hχq : |chi3 (-q)| ≤ C_χ := (Real.norm_eq_abs _).symm.trans_le (hχ_bd (-q))
              have hχ1 : |chi3 (-q)| ≤ C₁ :=
                hχq.trans ((le_max_left _ _).trans (le_max_left _ _))
              rw [show C₁ * δ' * C_ψ * (1 + ‖v‖ ^ 3) =
                C₁ * (δ' * C_ψ * (1 + ‖v‖ ^ 3)) by ring]
              refine mul_le_mul hχ1 ?_ (by positivity) hC₁
              calc |a (x + ε • q) - a x| * |ψ v| ≤ δ' * (C_ψ * (1 + ‖v‖ ^ 3)) :=
                    mul_le_mul hax_le (hψ_bd v) (abs_nonneg _) hδ'.le
                _ = δ' * C_ψ * (1 + ‖v‖ ^ 3) := by ring) (ε⁻¹ • x)).2
        have h_lin : ∀ᵐ ω ∂(μ ε),
            oneBodyObs (fun p' ↦ chi3 (-p'.1) * a (x + ε • p'.1) * ψ p'.2)
              (phaseConfigShift (ε⁻¹ • x) (T ε τ ω)) -
            a x * oneBodyObs (fun p' ↦ chi3 (-p'.1) * ψ p'.2)
              (phaseConfigShift (ε⁻¹ • x) (T ε τ ω)) =
            oneBodyObs (fun p' ↦ chi3 (-p'.1) * (a (x + ε • p'.1) - a x) * ψ p'.2)
              (phaseConfigShift (ε⁻¹ • x) (T ε τ ω)) := by
          filter_upwards [hT_locFin ε hε τ hτ.1] with ω hω
          have hω' := isSpatiallyLocallyFinite_phaseConfigShift hω (ε⁻¹ • x)
          have hs1 : Summable fun p' : (phaseConfigShift (ε⁻¹ • x) (T ε τ ω)).pts ↦
              chi3 (-p'.1.1) * a (x + ε • p'.1.1) * ψ p'.1.2 :=
            summable_oneBody_bdd_sc (Λ := Metric.ball (0 : Space3) 2) Metric.isBounded_ball hω'
              (f₁ := fun p ↦ chi3 (-p.1) * a (x + ε • p.1) * ψ p.2) fun q _ hq ↦ by
                rw [Metric.mem_ball, dist_zero_right, not_lt] at hq
                rw [chi3_zero_outside (by simpa [norm_neg] using hq), zero_mul, zero_mul]
          have hs2 : Summable fun p' : (phaseConfigShift (ε⁻¹ • x) (T ε τ ω)).pts ↦
              a x * (chi3 (-p'.1.1) * ψ p'.1.2) :=
            (summable_oneBody_bdd_sc (Λ := Metric.ball (0 : Space3) 2) Metric.isBounded_ball hω'
              (f₁ := fun p ↦ chi3 (-p.1) * ψ p.2) fun q _ hq ↦ by
                rw [Metric.mem_ball, dist_zero_right, not_lt] at hq
                rw [chi3_zero_outside (by simpa [norm_neg] using hq), zero_mul]).mul_left _
          simp only [oneBodyObs_def]
          rw [← tsum_mul_left, ← hs1.tsum_sub hs2]
          exact tsum_congr fun p' ↦ by ring
        rw [Real.dist_eq, sub_zero, ← integral_const_mul,
          ← integral_sub h_i1 (h_i2.const_mul (a x)), integral_congr_ae h_lin]
        have h_norm := (norm_integral_le_integral_norm _).trans h_diff
        rw [Real.norm_eq_abs] at h_norm
        calc |∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) * (a (x + ε • p'.1) - a x) * ψ p'.2)
              (phaseConfigShift (ε⁻¹ • x) (T ε τ ω)) ∂(μ ε)|
            ≤ (C₁ * δ' * C_ψ) * K_dom := h_norm
          _ = δ * ((C₁ * C_ψ * K_dom) / (2 * (C₁ * C_ψ * K_dom + 1))) := by
              dsimp only [δ']; ring
          _ < δ := mul_lt_of_lt_one_right hδ
              (div_lt_one (by positivity) |>.mpr
                (by linarith [mul_nonneg (mul_nonneg hC₁ hCψ) hK_nn]))
      simpa only [sub_add_cancel, zero_add] using hA.add hB
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
      exact ((hfub ε hε s hs).2.2).symm

/-- General `ε → 0⁺` convergence and uniform time bound for short-range 2-body smeared empirical
observables with an asymptotically localizing spatial kernel `κ ε q₀ q₁ → a x`. -/
theorem smeared_twoBody_core {μ : ℝ → Measure PhaseConfig}
    {T : ℝ → ℝ → PhaseConfig → PhaseConfig}
    {L : ℝ → (PhaseConfig → ℝ) → (PhaseConfig → ℝ)}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig}
    {ρ : ℝ → Space3 → ℝ} {u : ℝ → Space3 → Space3} {e : ℝ → Space3 → ℝ}
    (hLE : IsLocalEquilibrium μ T L (fun _ ↦ phaseConfigShift) ν_eq IsSmoothLocalObservable
      ballParticleCount ballKineticEnergy ρ u e)
    (hT_meas : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ≥ 0, AEMeasurable (T ε τ) (μ ε))
    {T_max : ℝ} (hTmax : 0 < T_max)
    {a : Space3 → ℝ} {R_a C_a : ℝ} (_hRa : 0 < R_a) (hCa : 0 ≤ C_a)
    (κ : ℝ → Space3 → Space3 → ℝ) (κ_loc : ℝ → Space3 → Space3 → Space3 → ℝ)
    (hκ_shift : ∀ ε > 0, ∀ x q₀ q₁, κ ε (q₀ + ε⁻¹ • x) (q₁ + ε⁻¹ • x) = κ_loc ε x q₀ q₁)
    (hκ_meas : ∀ ε > 0, Measurable fun q : Space3 × Space3 × Space3 ↦ κ_loc ε q.1 q.2.1 q.2.2)
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hκ_supp : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ q₀ q₁, ‖q₀ - q₁‖ < R₀ →
      R_a / ε + R₀ ≤ ‖q₀‖ ∨ R_a / ε + R₀ ≤ ‖q₁‖ → κ ε q₀ q₁ = 0)
    (hκ_loc_supp : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x q₀ q₁, ‖q₀‖ < 2 → ‖q₀ - q₁‖ < R₀ →
      R_a + 2 + R₀ ≤ ‖x‖ → κ_loc ε x q₀ q₁ = 0)
    (hκ_bd : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x q₀ q₁, |κ_loc ε x q₀ q₁| ≤ C_a)
    (hκ_tend : ∀ x : Space3, ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ q₀ q₁,
      ‖q₀‖ < 2 → ‖q₀ - q₁‖ < R₀ → |κ_loc ε x q₀ q₁ - a x| ≤ δ)
    {W : (Fin 2 → Space3 × Space3) → ℝ} (hW_meas : Measurable W) {C_W : ℝ} (hCW : 0 ≤ C_W)
    (hW_shift : ∀ y q₀ v₀ q₁ v₁,
      W (pairTuple (q₀ + y, v₀) (q₁ + y, v₁)) = W (pairTuple (q₀, v₀) (q₁, v₁)))
    (hW_supp : ∀ u : Fin 2 → Space3 × Space3, R₀ ≤ ‖(u 0).1 - (u 1).1‖ → W u = 0)
    (hW_bd : ∀ u : Fin 2 → Space3 × Space3, |W u| ≤ C_W * (1 + ‖(u 0).2‖ + ‖(u 1).2‖))
    (hχW_obs : IsSmoothLocalObservable (twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W u'))) :
    (∃ M ≥ 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T_max,
      |∫ ω, twoBodyObs (fun u ↦ ε ^ 3 * κ ε (u 0).1 (u 1).1 * W u)
        (T ε (ε⁻¹ * s) ω) ∂(μ ε)| ≤ M) ∧
      ∀ s ∈ Icc (0 : ℝ) T_max,
        Tendsto (fun ε ↦ ∫ ω, twoBodyObs (fun u ↦ ε ^ 3 * κ ε (u 0).1 (u 1).1 * W u)
            (T ε (ε⁻¹ * s) ω) ∂(μ ε)) (𝓝[>] 0)
          (𝓝 (∫ x : Space3, a x * ∫ ω, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W u') ω
            ∂(ν_eq (ρ s x) (u s x) (e s x)))) := by
  obtain ⟨hT_locFin, hL2_int, hL2_bd_all⟩ := isLocalEquilibrium_L2_locFin hLE hT_meas
  obtain ⟨C_T, hC_T⟩ := hL2_bd_all T_max hTmax
  obtain ⟨C_χ, hCχ, hχ_bd⟩ := exists_sup_bound_cpt chi3_contDiff.continuous
    (fun q hq ↦ chi3_zero_outside hq)
  let K_dom : ℝ := (1 / 2 : ℝ) * (6 * ((2 * ⌈R₀ + 3⌉₊ + 1 : ℝ) ^ 3) ^ 2 *
    ((2 * ⌈(2 : ℝ) + 2⌉₊ + 1 : ℝ) ^ 3) * (1 + 729 ^ 2 * max C_T 0))
  have hK_nn : 0 ≤ K_dom := by positivity
  let R_loc : ℝ := R_a + 2 + R₀
  let M₁ : ℝ := C_χ * C_a * C_W * K_dom
  have hM₁_nn : 0 ≤ M₁ := by positivity
  let boundFn : Space3 → ℝ := (Metric.ball (0 : Space3) R_loc).indicator (fun _ ↦ M₁)
  have hbound_int : Integrable boundFn volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne) |>.integrable_indicator measurableSet_ball
  have hvanish : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x : Space3, R_loc ≤ ‖x‖ → ∀ u' : Fin 2 → Space3 × Space3,
      chi3 (-(u' 0).1) * κ_loc ε x (u' 0).1 (u' 1).1 * W u' = 0 := fun ε hε x hx u' ↦ by
    rcases le_or_gt 2 ‖(u' 0).1‖ with hp | hp
    · rw [chi3_zero_outside (by simpa [norm_neg] using hp), zero_mul, zero_mul]
    · rcases le_or_gt R₀ ‖(u' 0).1 - (u' 1).1‖ with hd | hd
      · rw [hW_supp u' hd, mul_zero]
      · rw [hκ_loc_supp ε hε x (u' 0).1 (u' 1).1 hp hd hx, mul_zero, zero_mul]
  have hfub : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T_max,
      let F := fun x ω ↦
        twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * κ_loc ε x (u' 0).1 (u' 1).1 * W u')
          (phaseConfigShift (ε⁻¹ • x) (T ε (ε⁻¹ * s) ω))
      Integrable (Function.uncurry F) (volume.prod (μ ε)) ∧
        (∀ x, Integrable (fun ω ↦ F x ω) (μ ε) ∧ |∫ ω, F x ω ∂(μ ε)| ≤ boundFn x) ∧
        (∫ ω, twoBodyObs (fun u ↦ ε ^ 3 * κ ε (u 0).1 (u 1).1 * W u)
          (T ε (ε⁻¹ * s) ω) ∂(μ ε)) = ∫ x : Space3, ∫ ω, F x ω ∂(μ ε) := fun ε hε s hs ↦ by
    have : IsProbabilityMeasure (μ ε) := hLE.1 ε hε
    let τ := ε⁻¹ * s
    have hτ : τ ∈ Icc (0 : ℝ) (ε⁻¹ * T_max) :=
      ⟨mul_nonneg (inv_nonneg.mpr hε.1.le) hs.1,
       mul_le_mul_of_nonneg_left hs.2 (inv_nonneg.mpr hε.1.le)⟩
    have hL2_bd : ∀ z : Fin 3 → ℤ, ∫ ω, ((ballParticleCount (latticePt3 z) (T ε τ ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ε τ ω)).toReal ^ 2) ∂(μ ε) ≤ C_T :=
      fun z ↦ hC_T ε hε z τ hτ
    let F : Space3 → PhaseConfig → ℝ := fun x ω ↦
      twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * κ_loc ε x (u' 0).1 (u' 1).1 * W u')
        (phaseConfigShift (ε⁻¹ • x) (T ε τ ω))
    have haesm : AEStronglyMeasurable (Function.uncurry F) (volume.prod (μ ε)) := by
      refine (aesm_twoBody_shifted_param (hT_meas ε hε τ hτ.1) (hT_locFin ε hε τ hτ.1) ε
        (f₂ := fun r : Space3 × (Fin 2 → Space3 × Space3) ↦
          chi3 (-(r.2 0).1) * κ_loc ε r.1 (r.2 0).1 (r.2 1).1 * W r.2) ?_ ?_).congr
        (Eventually.of_forall fun _ ↦ rfl)
      · have hm1 : Measurable fun r : Space3 × (Fin 2 → Space3 × Space3) ↦
            chi3 (-(r.2 0).1) :=
          chi3_contDiff.continuous.measurable.comp
            ((measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd)).neg)
        have hm2 : Measurable fun r : Space3 × (Fin 2 → Space3 × Space3) ↦
            κ_loc ε r.1 (r.2 0).1 (r.2 1).1 :=
          (hκ_meas ε hε.1).comp (by fun_prop :
            Measurable fun r : Space3 × (Fin 2 → Space3 × Space3) ↦
              (r.1, (r.2 0).1, (r.2 1).1))
        exact (hm1.mul hm2).mul (hW_meas.comp measurable_snd)
      · intro x ω hω
        refine summable_twoBody_bdd_sc (Λ := Metric.ball (0 : Space3) (2 + R₀ + 1))
          Metric.isBounded_ball hω
          (f₂ := fun u ↦ chi3 (-(u 0).1) * κ_loc ε x (u 0).1 (u 1).1 * W u) fun u hu ↦ ?_
        rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right, not_lt, not_lt]
          at hu
        by_cases hd : R₀ ≤ ‖(u 0).1 - (u 1).1‖
        · rw [hW_supp u hd, mul_zero]
        · push Not at hd
          have h0 : 2 ≤ ‖(u 0).1‖ := by
            rcases hu with h0 | h1
            · linarith
            · have ht := norm_add_le (u 0).1 ((u 1).1 - (u 0).1)
              rw [add_sub_cancel, norm_sub_rev] at ht; linarith
          rw [chi3_zero_outside (by simpa [norm_neg] using h0), zero_mul, zero_mul]
    have hslice : ∀ x : Space3,
        Integrable (fun ω ↦ F x ω) (μ ε) ∧ ∫ ω, ‖F x ω‖ ∂(μ ε) ≤ boundFn x := by
      intro x
      by_cases hx : x ∈ Metric.ball (0 : Space3) R_loc
      · have hm_x : Measurable fun u' : Fin 2 → Space3 × Space3 ↦
            chi3 (-(u' 0).1) * κ_loc ε x (u' 0).1 (u' 1).1 * W u' :=
          ((chi3_contDiff.continuous.measurable.comp
            ((measurable_fst.comp (measurable_pi_apply 0)).neg)).mul
            ((hκ_meas ε hε.1).comp (measurable_const.prodMk
              ((measurable_fst.comp (measurable_pi_apply 0)).prodMk
                (measurable_fst.comp (measurable_pi_apply 1)))))).mul hW_meas
        obtain ⟨hint, hbd⟩ := unif_shifted_twoBody_integrable_and_bound (hT_meas ε hε τ hτ.1)
          (hT_locFin ε hε τ hτ.1) (hL2_int ε hε τ hτ.1) hL2_bd (R := 2) (R₀ := R₀)
          (C := C_χ * C_a * C_W) (by norm_num) hR₀ (by positivity) hm_x
          (fun u' hu' ↦ by
            rcases hu' with h0 | hd
            · rw [chi3_zero_outside (by simpa [norm_neg] using h0), zero_mul, zero_mul]
            · rw [hW_supp u' hd, mul_zero])
          (fun u' ↦ by
            rw [abs_mul, abs_mul, mul_assoc]
            have hχ1 : |chi3 (-(u' 0).1)| ≤ C_χ :=
              (Real.norm_eq_abs _).symm.trans_le (hχ_bd (-(u' 0).1))
            rw [show C_χ * C_a * C_W * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖) =
              C_χ * (C_a * C_W * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖)) by ring]
            refine mul_le_mul hχ1 ?_ (by positivity) hCχ
            calc |κ_loc ε x (u' 0).1 (u' 1).1| * |W u'|
                ≤ C_a * (C_W * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖)) :=
                  mul_le_mul (hκ_bd ε hε x _ _) (hW_bd u') (abs_nonneg _) hCa
              _ = C_a * C_W * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖) := by ring) (ε⁻¹ • x)
        refine ⟨hint, ?_⟩
        calc ∫ ω, ‖F x ω‖ ∂(μ ε) ≤ M₁ := hbd.trans_eq (by dsimp only [M₁, K_dom]; ring)
          _ = boundFn x := by dsimp only [boundFn]; rw [indicator_of_mem hx]
      · have hzero : F x = fun _ ↦ 0 := funext fun ω ↦ by
          dsimp only [F]; rw [twoBodyObs_def]
          rw [show (fun u' : distinctTuples 2 (phaseConfigShift (ε⁻¹ • x) (T ε τ ω)).pts ↦
              chi3 (-(u'.1 0).1) * κ_loc ε x (u'.1 0).1 (u'.1 1).1 * W u'.1) = fun _ ↦ 0 from
            funext fun u' ↦ hvanish ε hε x
              (by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx) u'.1,
            tsum_zero, mul_zero]
        rw [hzero]; refine ⟨integrable_zero _ _ _, ?_⟩
        simp only [norm_zero, integral_zero]
        dsimp only [boundFn]; rw [indicator_of_notMem hx]
    have hprod_int : Integrable (Function.uncurry F) (volume.prod (μ ε)) := by
      refine (integrable_prod_iff haesm).mpr ⟨Eventually.of_forall fun x ↦ (hslice x).1, ?_⟩
      refine hbound_int.mono' (AEStronglyMeasurable.integral_prod_right' haesm.norm)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact (hslice x).2
    have hswap := integral_integral_swap hprod_int
    have h_ae : (fun ω ↦ twoBodyObs (fun u ↦ ε ^ 3 * κ ε (u 0).1 (u 1).1 * W u) (T ε τ ω)) =ᵐ[μ ε]
        fun ω ↦ ∫ x : Space3, F x ω := by
      filter_upwards [hT_locFin ε hε τ hτ.1] with ω hω
      have hfub0 := twoBodyObs_mollified_fubini hω hε.1
        (a := fun u ↦ κ ε (u 0).1 (u 1).1 * W u) (R_a / ε + R₀) fun u hu ↦ by
          by_cases hd : R₀ ≤ ‖(u 0).1 - (u 1).1‖
          · rw [hW_supp u hd, mul_zero]
          · push Not at hd; rw [hκ_supp ε hε _ _ hd hu, zero_mul]
      rw [show twoBodyObs (fun u ↦ ε ^ 3 * κ ε (u 0).1 (u 1).1 * W u) (T ε τ ω) =
          twoBodyObs (fun u ↦ ε ^ 3 * (κ ε (u 0).1 (u 1).1 * W u)) (T ε τ ω) from by
            congr 1; ext u; ring, hfub0]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [F]; rw [twoBodyObs_def, twoBodyObs_def]; congr 1
      refine tsum_congr fun u' ↦ ?_
      simp only [pairTuple_zero, pairTuple_one]
      rw [hκ_shift ε hε.1 x _ _, hW_shift (ε⁻¹ • x) (u'.1 0).1 (u'.1 0).2 (u'.1 1).1 (u'.1 1).2]
      rw [show pairTuple ((u'.1 0).1, (u'.1 0).2) ((u'.1 1).1, (u'.1 1).2) = u'.1 from
        funext fun i ↦ by fin_cases i <;> simp]
      ring
    have hnorm_slice : ∀ x, |∫ ω, F x ω ∂(μ ε)| ≤ ∫ ω, ‖F x ω‖ ∂(μ ε) := fun x ↦ by
      rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    exact ⟨hprod_int, fun x ↦ ⟨(hslice x).1, (hnorm_slice x).trans (hslice x).2⟩,
      (integral_congr_ae h_ae).trans hswap.symm⟩
  refine ⟨⟨M₁ * volume.real (Metric.ball (0 : Space3) R_loc), by positivity, fun ε hε s hs ↦ ?_⟩,
    fun s hs ↦ ?_⟩
  · obtain ⟨_, hslice, heq⟩ := hfub ε hε s hs
    rw [heq]
    calc |∫ x : Space3, ∫ ω, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * κ_loc ε x (u' 0).1 (u' 1).1 *
            W u') (phaseConfigShift (ε⁻¹ • x) (T ε (ε⁻¹ * s) ω)) ∂(μ ε)|
        ≤ ∫ x : Space3, ‖∫ ω, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * κ_loc ε x (u' 0).1 (u' 1).1 *
            W u') (phaseConfigShift (ε⁻¹ • x) (T ε (ε⁻¹ * s) ω)) ∂(μ ε)‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ x : Space3, boundFn x :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_int
            (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using (hslice x).2)
      _ = M₁ * volume.real (Metric.ball (0 : Space3) R_loc) := by
          simp [boundFn, integral_indicator measurableSet_ball, mul_comm]
  · refine (tendsto_integral_filter_of_dominated_convergence
      (F := fun ε x ↦ ∫ ω, twoBodyObs
        (fun u' ↦ chi3 (-(u' 0).1) * κ_loc ε x (u' 0).1 (u' 1).1 * W u')
        (phaseConfigShift (ε⁻¹ • x) (T ε (ε⁻¹ * s) ω)) ∂(μ ε))
      boundFn ?_ ?_ hbound_int ?_).congr' ?_
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
      have : IsProbabilityMeasure (μ ε) := hLE.1 ε hε
      exact (hfub ε hε s hs).1.integral_prod_left.aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
      exact Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using ((hfub ε hε s hs).2.1 x).2
    · refine Eventually.of_forall fun x ↦ ?_
      have hB : Tendsto (fun ε ↦ a x * ∫ ω, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W u')
          (phaseConfigShift (ε⁻¹ • x) (T ε (ε⁻¹ * s) ω)) ∂(μ ε)) (𝓝[>] 0)
          (𝓝 (a x * ∫ ω, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W u') ω
            ∂(ν_eq (ρ s x) (u s x) (e s x)))) :=
        tendsto_const_nhds.mul (hLE.2.2.2.1 s hs.1 x _ hχW_obs).2.2
      have hA : Tendsto (fun ε ↦
          (∫ ω, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * κ_loc ε x (u' 0).1 (u' 1).1 * W u')
            (phaseConfigShift (ε⁻¹ • x) (T ε (ε⁻¹ * s) ω)) ∂(μ ε)) -
          a x * ∫ ω, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W u')
            (phaseConfigShift (ε⁻¹ • x) (T ε (ε⁻¹ * s) ω)) ∂(μ ε)) (𝓝[>] 0) (𝓝 0) := by
        rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
        let δ' : ℝ := δ / (2 * (C_χ * C_W * K_dom + 1))
        have hδ' : 0 < δ' := div_pos hδ (by positivity)
        obtain ⟨ε₀, hε₀, hε₀_bd⟩ := hκ_tend x δ' hδ'
        refine ⟨min 1 ε₀, lt_min zero_lt_one hε₀, fun {ε} hε_pos hε_dist ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_dist
        have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε_pos, (lt_min_iff.mp hε_dist).1.le⟩
        have hε_oo : ε ∈ Ioo 0 ε₀ := ⟨hε_pos, (lt_min_iff.mp hε_dist).2⟩
        have : IsProbabilityMeasure (μ ε) := hLE.1 ε hε
        let τ := ε⁻¹ * s
        have hτ : τ ∈ Icc (0 : ℝ) (ε⁻¹ * T_max) :=
          ⟨mul_nonneg (inv_nonneg.mpr hε.1.le) hs.1,
           mul_le_mul_of_nonneg_left hs.2 (inv_nonneg.mpr hε.1.le)⟩
        have hm2 : Measurable fun u' : Fin 2 → Space3 × Space3 ↦ chi3 (-(u' 0).1) * W u' :=
          (chi3_contDiff.continuous.measurable.comp
            ((measurable_fst.comp (measurable_pi_apply 0)).neg)).mul hW_meas
        have hmD : Measurable fun u' : Fin 2 → Space3 × Space3 ↦
            chi3 (-(u' 0).1) * (κ_loc ε x (u' 0).1 (u' 1).1 - a x) * W u' :=
          ((chi3_contDiff.continuous.measurable.comp
            ((measurable_fst.comp (measurable_pi_apply 0)).neg)).mul
            (((hκ_meas ε hε.1).comp (measurable_const.prodMk
              ((measurable_fst.comp (measurable_pi_apply 0)).prodMk
                (measurable_fst.comp (measurable_pi_apply 1))))).sub measurable_const)).mul hW_meas
        have h_i1 := ((hfub ε hε s hs).2.1 x).1
        have h_i2 := (unif_shifted_twoBody_integrable_and_bound (hT_meas ε hε τ hτ.1)
          (hT_locFin ε hε τ hτ.1) (hL2_int ε hε τ hτ.1) (fun z ↦ hC_T ε hε z τ hτ)
          (R := 2) (R₀ := R₀) (C := C_χ * C_W) (by norm_num) hR₀ (by positivity) hm2
          (fun u' hu' ↦ by
            rcases hu' with h0 | hd
            · rw [chi3_zero_outside (by simpa [norm_neg] using h0), zero_mul]
            · rw [hW_supp u' hd, mul_zero])
          (fun u' ↦ by
            have hχ1 : |chi3 (-(u' 0).1)| ≤ C_χ :=
              (Real.norm_eq_abs _).symm.trans_le (hχ_bd (-(u' 0).1))
            rw [abs_mul, mul_assoc]
            exact mul_le_mul hχ1 (hW_bd u') (abs_nonneg _) hCχ) (ε⁻¹ • x)).1
        have h_diff := (unif_shifted_twoBody_integrable_and_bound (hT_meas ε hε τ hτ.1)
          (hT_locFin ε hε τ hτ.1) (hL2_int ε hε τ hτ.1) (fun z ↦ hC_T ε hε z τ hτ)
          (R := 2) (R₀ := R₀) (C := C_χ * δ' * C_W) (by norm_num) hR₀ (by positivity) hmD
          (fun u' hu' ↦ by
            rcases hu' with h0 | hd
            · rw [chi3_zero_outside (by simpa [norm_neg] using h0), zero_mul, zero_mul]
            · rw [hW_supp u' hd, mul_zero])
          (fun u' ↦ by
            by_cases hc : ‖(u' 0).1‖ < 2 ∧ ‖(u' 0).1 - (u' 1).1‖ < R₀
            · rw [abs_mul, abs_mul, mul_assoc]
              have hχ1 : |chi3 (-(u' 0).1)| ≤ C_χ :=
                (Real.norm_eq_abs _).symm.trans_le (hχ_bd (-(u' 0).1))
              rw [show C_χ * δ' * C_W * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖) =
                C_χ * (δ' * C_W * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖)) by ring]
              refine mul_le_mul hχ1 ?_ (by positivity) hCχ
              calc |κ_loc ε x (u' 0).1 (u' 1).1 - a x| * |W u'|
                  ≤ δ' * (C_W * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖)) :=
                    mul_le_mul (hε₀_bd ε hε_oo _ _ hc.1 hc.2) (hW_bd u') (abs_nonneg _) hδ'.le
                _ = δ' * C_W * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖) := by ring
            · rw [not_and_or, not_lt, not_lt] at hc
              rcases hc with h0 | hd
              · rw [chi3_zero_outside (by simpa [norm_neg] using h0), zero_mul, zero_mul, abs_zero]
                positivity
              · rw [hW_supp u' hd, mul_zero, abs_zero]; positivity) (ε⁻¹ • x)).2
        have h_lin : ∀ᵐ ω ∂(μ ε),
            twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * κ_loc ε x (u' 0).1 (u' 1).1 * W u')
              (phaseConfigShift (ε⁻¹ • x) (T ε τ ω)) -
            a x * twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W u')
              (phaseConfigShift (ε⁻¹ • x) (T ε τ ω)) =
            twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * (κ_loc ε x (u' 0).1 (u' 1).1 - a x) * W u')
              (phaseConfigShift (ε⁻¹ • x) (T ε τ ω)) := by
          filter_upwards [hT_locFin ε hε τ hτ.1] with ω hω
          have hω' := isSpatiallyLocallyFinite_phaseConfigShift hω (ε⁻¹ • x)
          have h_bd : ∀ g : (Fin 2 → Space3 × Space3) → ℝ,
              (∀ u', 2 ≤ ‖(u' 0).1‖ ∨ R₀ ≤ ‖(u' 0).1 - (u' 1).1‖ → g u' = 0) →
              Summable fun u' : distinctTuples 2 (phaseConfigShift (ε⁻¹ • x) (T ε τ ω)).pts ↦
                g u'.1 := fun g hg ↦
            summable_twoBody_bdd_sc (Λ := Metric.ball (0 : Space3) (2 + R₀ + 1))
              Metric.isBounded_ball hω' fun u' hu' ↦ by
              by_cases hd : R₀ ≤ ‖(u' 0).1 - (u' 1).1‖
              · exact hg u' (Or.inr hd)
              · push Not at hd
                rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right, not_lt,
                  not_lt] at hu'
                have h0 : 2 ≤ ‖(u' 0).1‖ := by
                  rcases hu' with h0 | h1
                  · linarith
                  · have ht := norm_add_le (u' 0).1 ((u' 1).1 - (u' 0).1)
                    rw [add_sub_cancel, norm_sub_rev] at ht; linarith
                exact hg u' (Or.inl h0)
          have hs1 := h_bd (fun u' ↦ chi3 (-(u' 0).1) * κ_loc ε x (u' 0).1 (u' 1).1 * W u')
            fun u' hu' ↦ by
              rcases hu' with h0 | hd
              · rw [chi3_zero_outside (by simpa [norm_neg] using h0), zero_mul, zero_mul]
              · rw [hW_supp u' hd, mul_zero]
          have hs2 := (h_bd (fun u' ↦ chi3 (-(u' 0).1) * W u') fun u' hu' ↦ by
              rcases hu' with h0 | hd
              · rw [chi3_zero_outside (by simpa [norm_neg] using h0), zero_mul]
              · rw [hW_supp u' hd, mul_zero]).mul_left (a x)
          simp only [twoBodyObs_def]
          rw [mul_left_comm (a x) (1 / 2 : ℝ), ← mul_sub]
          congr 1
          rw [← tsum_mul_left, ← hs1.tsum_sub hs2]
          exact tsum_congr fun u' ↦ by ring
        rw [Real.dist_eq, sub_zero, ← integral_const_mul,
          ← integral_sub h_i1 (h_i2.const_mul (a x)), integral_congr_ae h_lin]
        have h_norm := (norm_integral_le_integral_norm _).trans h_diff
        rw [Real.norm_eq_abs] at h_norm
        calc |∫ ω, twoBodyObs (fun u' ↦
                chi3 (-(u' 0).1) * (κ_loc ε x (u' 0).1 (u' 1).1 - a x) * W u')
              (phaseConfigShift (ε⁻¹ • x) (T ε τ ω)) ∂(μ ε)|
            ≤ (C_χ * δ' * C_W) * K_dom := h_norm.trans_eq (by dsimp only [K_dom]; ring)
          _ = δ * ((C_χ * C_W * K_dom) / (2 * (C_χ * C_W * K_dom + 1))) := by
              dsimp only [δ']; ring
          _ < δ := mul_lt_of_lt_one_right hδ
              (div_lt_one (by positivity) |>.mpr
                (by linarith [mul_nonneg (mul_nonneg hCχ hCW) hK_nn]))
      simpa only [sub_add_cancel, zero_add] using hA.add hB
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
      exact ((hfub ε hε s hs).2.2).symm

/-- Uniform `s ∈ [0, T_max]` bound and `ε → 0⁺` convergence for 2-body smeared empirical
observables evaluated at `a (ε q₀)`. -/
theorem smeared_twoBody_pt_bound_and_tendsto {μ : ℝ → Measure PhaseConfig}
    {T : ℝ → ℝ → PhaseConfig → PhaseConfig}
    {L : ℝ → (PhaseConfig → ℝ) → (PhaseConfig → ℝ)}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig}
    {ρ : ℝ → Space3 → ℝ} {u : ℝ → Space3 → Space3} {e : ℝ → Space3 → ℝ}
    (hLE : IsLocalEquilibrium μ T L (fun _ ↦ phaseConfigShift) ν_eq IsSmoothLocalObservable
      ballParticleCount ballKineticEnergy ρ u e)
    (hT_meas : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ≥ 0, AEMeasurable (T ε τ) (μ ε))
    {T_max : ℝ} (hTmax : 0 < T_max)
    {a : Space3 → ℝ} (ha : Continuous a) {R_a : ℝ} (hRa : 0 < R_a)
    (ha_supp : ∀ y : Space3, R_a ≤ ‖y‖ → a y = 0)
    {R₀ : ℝ} (hR₀ : 0 < R₀) {W : (Fin 2 → Space3 × Space3) → ℝ} (hW_meas : Measurable W)
    {C_W : ℝ} (hCW : 0 ≤ C_W)
    (hW_shift : ∀ y q₀ v₀ q₁ v₁,
      W (pairTuple (q₀ + y, v₀) (q₁ + y, v₁)) = W (pairTuple (q₀, v₀) (q₁, v₁)))
    (hW_supp : ∀ u : Fin 2 → Space3 × Space3, R₀ ≤ ‖(u 0).1 - (u 1).1‖ → W u = 0)
    (hW_bd : ∀ u : Fin 2 → Space3 × Space3, |W u| ≤ C_W * (1 + ‖(u 0).2‖ + ‖(u 1).2‖))
    (hχW_obs : IsSmoothLocalObservable (twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W u'))) :
    (∃ M ≥ 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T_max,
      |∫ ω, twoBodyObs (fun u ↦ ε ^ 3 * a (ε • (u 0).1) * W u) (T ε (ε⁻¹ * s) ω) ∂(μ ε)| ≤ M) ∧
      ∀ s ∈ Icc (0 : ℝ) T_max,
        Tendsto (fun ε ↦ ∫ ω, twoBodyObs (fun u ↦ ε ^ 3 * a (ε • (u 0).1) * W u)
            (T ε (ε⁻¹ * s) ω) ∂(μ ε)) (𝓝[>] 0)
          (𝓝 (∫ x : Space3, a x * ∫ ω, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W u') ω
            ∂(ν_eq (ρ s x) (u s x) (e s x)))) := by
  obtain ⟨C_a, hCa, ha_bd⟩ := exists_sup_bound_cpt ha ha_supp
  refine smeared_twoBody_core hLE hT_meas hTmax hRa hCa
    (fun ε q₀ _ ↦ a (ε • q₀)) (fun ε x q₀ _ ↦ a (x + ε • q₀)) ?_ ?_ hR₀ ?_ ?_ ?_ ?_
    hW_meas hCW hW_shift hW_supp hW_bd hχW_obs
  · intro ε hε x q₀ _
    congr 1; ext α; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hε.ne']; ring
  · intro ε _; exact (ha.comp (by fun_prop)).measurable
  · intro ε hε q₀ q₁ _ hq
    refine ha_supp (ε • q₀) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
    rcases hq with h0 | h1
    · exact (div_le_iff₀' hε.1).mp (by linarith)
    · have ht := norm_add_le q₀ (q₁ - q₀); rw [add_sub_cancel, norm_sub_rev] at ht
      exact (div_le_iff₀' hε.1).mp (by linarith)
  · intro ε hε x q₀ _ hq₀ _ hx
    refine ha_supp _ ?_
    have ht := norm_add_le (x + ε • q₀) (-(ε • q₀))
    rw [add_neg_cancel_right, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε.1] at ht
    nlinarith [norm_nonneg q₀, hε.1, hε.2]
  · intro ε _ x q₀ _; simpa [Real.norm_eq_abs] using ha_bd (x + ε • q₀)
  · intro x δ hδ
    obtain ⟨r, hr, hr_bd⟩ := Metric.continuousAt_iff.mp ha.continuousAt δ hδ
    refine ⟨r / 2, half_pos hr, fun ε hε q₀ _ hq₀ _ ↦ ?_⟩
    have hd : dist (x + ε • q₀) x < r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
      nlinarith [norm_nonneg q₀, hε.1, hε.2]
    exact le_of_lt (by simpa [Real.dist_eq] using hr_bd hd)

/-- Uniform `s ∈ [0, T_max]` bound and `ε → 0⁺` convergence for 2-body smeared empirical
observables weighted by the Irving–Kirkwood segment average `segmentAvgPartial ε φ α`. -/
theorem smeared_twoBody_seg_bound_and_tendsto {μ : ℝ → Measure PhaseConfig}
    {T : ℝ → ℝ → PhaseConfig → PhaseConfig}
    {L : ℝ → (PhaseConfig → ℝ) → (PhaseConfig → ℝ)}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig}
    {ρ : ℝ → Space3 → ℝ} {u : ℝ → Space3 → Space3} {e : ℝ → Space3 → ℝ}
    (hLE : IsLocalEquilibrium μ T L (fun _ ↦ phaseConfigShift) ν_eq IsSmoothLocalObservable
      ballParticleCount ballKineticEnergy ρ u e)
    (hT_meas : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ≥ 0, AEMeasurable (T ε τ) (μ ε))
    {T_max : ℝ} (hTmax : 0 < T_max)
    {φ : Space3 → ℝ} (hφ : ContDiff ℝ 1 φ) {R_φ : ℝ} (hRφ : 0 < R_φ)
    (hφ_supp : ∀ y : Space3, R_φ ≤ ‖y‖ → φ y = 0) (α : Fin 3)
    {R₀ : ℝ} (hR₀ : 0 < R₀) {W : (Fin 2 → Space3 × Space3) → ℝ} (hW_meas : Measurable W)
    {C_W : ℝ} (hCW : 0 ≤ C_W)
    (hW_shift : ∀ y q₀ v₀ q₁ v₁,
      W (pairTuple (q₀ + y, v₀) (q₁ + y, v₁)) = W (pairTuple (q₀, v₀) (q₁, v₁)))
    (hW_supp : ∀ u : Fin 2 → Space3 × Space3, R₀ ≤ ‖(u 0).1 - (u 1).1‖ → W u = 0)
    (hW_bd : ∀ u : Fin 2 → Space3 × Space3, |W u| ≤ C_W * (1 + ‖(u 0).2‖ + ‖(u 1).2‖))
    (hχW_obs : IsSmoothLocalObservable (twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W u'))) :
    (∃ M ≥ 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T_max,
      |∫ ω, twoBodyObs (fun u ↦ ε ^ 3 * segmentAvgPartial ε φ α (u 0).1 (u 1).1 * W u)
        (T ε (ε⁻¹ * s) ω) ∂(μ ε)| ≤ M) ∧
      ∀ s ∈ Icc (0 : ℝ) T_max,
        Tendsto (fun ε ↦ ∫ ω, twoBodyObs
            (fun u ↦ ε ^ 3 * segmentAvgPartial ε φ α (u 0).1 (u 1).1 * W u)
            (T ε (ε⁻¹ * s) ω) ∂(μ ε)) (𝓝[>] 0)
          (𝓝 (∫ x : Space3, fderiv ℝ φ x (EuclideanSpace.single α (1 : ℝ)) *
            ∫ ω, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W u') ω
              ∂(ν_eq (ρ s x) (u s x) (e s x)))) := by
  let a : Space3 → ℝ := fun y ↦ fderiv ℝ φ y (EuclideanSpace.single α (1 : ℝ))
  have ha : Continuous a :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single α (1 : ℝ))).continuous.comp
      (hφ.continuous_fderiv (by norm_num))
  have ha_supp : ∀ y : Space3, R_φ + 1 ≤ ‖y‖ → a y = 0 := fun y hy ↦ by
    have hev : φ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show R_φ < ‖y‖ by linarith)] with z hz using hφ_supp z hz.le
    dsimp only [a]; rw [hev.fderiv_eq, fderiv_const_apply, zero_apply]
  obtain ⟨C_a, hCa, ha_bd⟩ := exists_sup_bound_cpt ha ha_supp
  refine smeared_twoBody_core hLE hT_meas hTmax (R_a := R_φ + 1) (by linarith)
    hCa (fun ε q₀ q₁ ↦ segmentAvgPartial ε φ α q₀ q₁)
    (fun ε x q₀ q₁ ↦ ∫ s in (0 : ℝ)..1, a (x + ε • (q₁ + s • (q₀ - q₁))))
    ?_ ?_ hR₀ ?_ ?_ ?_ ?_ hW_meas hCW hW_shift hW_supp hW_bd hχW_obs
  · intro ε hε x q₀ q₁
    simp only [segmentAvgPartial_def, a]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    congr 2; ext β; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [hε.ne']; ring
  · intro ε _
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun (q : Space3 × Space3 × Space3) (s : ℝ) ↦
        a (q.1 + ε • (q.2.2 + s • (q.2.1 - q.2.2)))) ?_ 0 1).measurable
    exact ha.comp (by fun_prop)
  · intro ε hε q₀ q₁ _ hq
    simp only [segmentAvgPartial_def]
    refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one] at hs
    have hgt : R_φ + 1 ≤ ‖ε • q₁ + (s * ε) • (q₀ - q₁)‖ := by
      rcases hq with h0 | h1
      · rw [show ε • q₁ + (s * ε) • (q₀ - q₁) = ε • (q₀ - (1 - s) • (q₀ - q₁)) by
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring,
          norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
        have ht := norm_add_le (q₀ - (1 - s) • (q₀ - q₁)) ((1 - s) • (q₀ - q₁))
        rw [sub_add_cancel] at ht
        have hsm : ‖(1 - s) • (q₀ - q₁)‖ ≤ R₀ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
          nlinarith [hs.1, norm_nonneg (q₀ - q₁)]
        exact (div_le_iff₀' hε.1).mp (by linarith)
      · rw [show ε • q₁ + (s * ε) • (q₀ - q₁) = ε • (q₁ + s • (q₀ - q₁)) by
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring,
          norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
        have ht := norm_add_le (q₁ + s • (q₀ - q₁)) (-(s • (q₀ - q₁)))
        rw [add_neg_cancel_right, norm_neg] at ht
        have hsm : ‖s • (q₀ - q₁)‖ ≤ R₀ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
          nlinarith [hs.2, norm_nonneg (q₀ - q₁)]
        exact (div_le_iff₀' hε.1).mp (by linarith)
    exact ha_supp _ hgt
  · intro ε hε x q₀ q₁ hq₀ hdist hx
    refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one] at hs
    refine ha_supp _ ?_
    have hq1 : ‖q₁‖ < 2 + R₀ := by
      have ht := norm_add_le (q₁ - q₀) q₀; rw [sub_add_cancel, norm_sub_rev] at ht; linarith
    have hpt : ‖q₁ + s • (q₀ - q₁)‖ ≤ 2 + R₀ := by
      rw [show q₁ + s • (q₀ - q₁) = (1 - s) • q₁ + s • q₀ by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring]
      have ht := norm_add_le ((1 - s) • q₁) (s • q₀)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1] at ht
      nlinarith [hs.1, hs.2, hq₀, hq1]
    have ht := norm_add_le (x + ε • (q₁ + s • (q₀ - q₁))) (-(ε • (q₁ + s • (q₀ - q₁))))
    rw [add_neg_cancel_right, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε.1] at ht
    nlinarith [norm_nonneg (q₁ + s • (q₀ - q₁)), hε.1, hε.2]
  · intro ε _ x q₀ q₁
    have hc : Continuous fun s : ℝ ↦ a (x + ε • (q₁ + s • (q₀ - q₁))) := ha.comp (by fun_prop)
    calc |∫ s in (0 : ℝ)..1, a (x + ε • (q₁ + s • (q₀ - q₁)))|
        ≤ ∫ s in (0 : ℝ)..1, ‖a (x + ε • (q₁ + s • (q₀ - q₁)))‖ := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _s in (0 : ℝ)..1, C_a := intervalIntegral.integral_mono_on zero_le_one
          (hc.norm.intervalIntegrable 0 1) intervalIntegrable_const (fun s _ ↦ ha_bd _)
      _ = C_a := by simp
  · intro x δ hδ
    obtain ⟨r, hr, hr_bd⟩ := Metric.continuousAt_iff.mp ha.continuousAt δ hδ
    refine ⟨r / (2 + R₀), div_pos hr (by linarith), fun ε hε q₀ q₁ hq₀ hdist ↦ ?_⟩
    have hq1 : ‖q₁‖ < 2 + R₀ := by
      have ht := norm_add_le (q₁ - q₀) q₀; rw [sub_add_cancel, norm_sub_rev] at ht; linarith
    have hc : Continuous fun s : ℝ ↦ a (x + ε • (q₁ + s • (q₀ - q₁))) := ha.comp (by fun_prop)
    have hpt_bd : ∀ s ∈ Icc (0 : ℝ) 1, |a (x + ε • (q₁ + s • (q₀ - q₁))) - a x| ≤ δ := by
      intro s hs
      have hpt : ‖q₁ + s • (q₀ - q₁)‖ ≤ 2 + R₀ := by
        rw [show q₁ + s • (q₀ - q₁) = (1 - s) • q₁ + s • q₀ by
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring]
        have ht := norm_add_le ((1 - s) • q₁) (s • q₀)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1] at ht
        nlinarith [hs.1, hs.2, hq₀, hq1]
      have hd : dist (x + ε • (q₁ + s • (q₀ - q₁))) x < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
        calc ε * ‖q₁ + s • (q₀ - q₁)‖
            ≤ ε * (2 + R₀) := mul_le_mul_of_nonneg_left hpt hε.1.le
          _ < (r / (2 + R₀)) * (2 + R₀) := by gcongr; exact hε.2
          _ = r := div_mul_cancel₀ r (by linarith)
      have hlt : dist (a (x + ε • (q₁ + s • (q₀ - q₁)))) (a x) < δ := hr_bd hd
      rw [Real.dist_eq] at hlt
      exact hlt.le
    calc |(∫ s in (0 : ℝ)..1, a (x + ε • (q₁ + s • (q₀ - q₁)))) - a x|
        = |∫ s in (0 : ℝ)..1, (a (x + ε • (q₁ + s • (q₀ - q₁))) - a x)| := by
          rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
            intervalIntegral.integral_const, sub_zero, one_smul]
      _ ≤ ∫ s in (0 : ℝ)..1, |a (x + ε • (q₁ + s • (q₀ - q₁))) - a x| := by
          simp_rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _s in (0 : ℝ)..1, δ := intervalIntegral.integral_mono_on zero_le_one
          ((hc.sub continuous_const).abs.intervalIntegrable _ _) intervalIntegrable_const hpt_bd
      _ = δ := by simp

end Papers.arxiv_2608_10612
