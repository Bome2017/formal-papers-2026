module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carnevale, Nicola Bastianello, Luca
   Schenato, Giuseppe Notarstefano, Ruggero Carli, "Timescale Separation Through the Lens of
   Operator Theory", arXiv:2608.02443, https://arxiv.org/abs/2608.02443. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02443.StochasticSetup

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Stochastic Timescale Separation, Time-Varying Counterparts, and Almost Sure Convergence

This module formalizes the coupled stochastic timescale separation theorems (in both the
averaged-subregular and contractive reduced-operator regimes), their deterministic time-varying
counterparts, almost sure convergence via Markov's inequality and the first Borel–Cantelli lemma,
and a non-degenerate Rademacher-driven intended-domain witness of Carnevale, Bastianello, Schenato,
Notarstefano, and Carli (`arXiv:2608.02443`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_02443.integrable_and_step_stoch_averaged`,
  `Papers.arxiv_2608_02443.stochastic_averaged_error_step_le_comparisonMatrix`,
  `Papers.arxiv_2608_02443.stochastic_averaged_timescale_separation`,
  `Papers.arxiv_2608_02443.stochastic_averaged_timescale_separation_euclidean`: trajectory
  integrability, $2 \times 2$ comparison-matrix expectation recursion, and expected linear
  convergence for $\delta \in (0, \min\{\bar{\delta}, 1\})$ in the stochastically averaged and
  metrically subregular regime.
- `Papers.arxiv_2608_02443.integrable_and_step_stoch_contractive`,
  `Papers.arxiv_2608_02443.stochastic_contractive_timescale_separation`,
  `Papers.arxiv_2608_02443.stochastic_contractive_timescale_separation_euclidean`: trajectory
  integrability and expected linear convergence toward a unique reduced equilibrium $x_\star$ in
  the stochastically contractive reduced-operator regime.
- `Papers.arxiv_2608_02443.timeVarying_timescale_separation`,
  `Papers.arxiv_2608_02443.timeVarying_contractive_timescale_separation`: pathwise linear
  convergence for deterministic time-varying slow-fast systems driven by an arbitrary prescribed
  $D$-valued sequence under uniform-in-$\xi$ averaged-subregular or contractive hypotheses.
- `Papers.arxiv_2608_02443.ae_tendsto_zero_of_geometric_integral_bound`,
  `Papers.arxiv_2608_02443.stochastic_averaged_almost_sure_convergence`,
  `Papers.arxiv_2608_02443.stochastic_contractive_almost_sure_convergence`: componentwise and
  coupled Euclidean-norm almost sure convergence via Markov's inequality and the first
  Borel–Cantelli lemma.
- `Papers.arxiv_2608_02443.exists_witness_stochastic_timescale_separation`: non-degenerate
  i.i.d. Rademacher-driven coupled $\mathbb{R}^2 \times \mathbb{R}^2$ system equipped with an
  anisotropic slow inner-product norm, proper closed unbounded invariant sets, non-singleton slow
  and fast equilibrium manifolds (refuting `StochReducedContractive`), and nontrivial random
  dependence in both subsystems, jointly satisfying all hypotheses and conclusions of the
  stochastic timescale separation framework.

## Source correspondence

In `1st_sbm_arxiv_sp_operator.tex`:
- , ,
  ,
  ,
  :
  `integrable_and_step_stoch_averaged`, `stochastic_averaged_error_step_le_comparisonMatrix`,
  `stochastic_averaged_timescale_separation`,
  `stochastic_averaged_timescale_separation_euclidean`.
- , ,
  , :
  `integrable_and_step_stoch_contractive`, `stochastic_contractive_timescale_separation`,
  `stochastic_contractive_timescale_separation_euclidean`.
- Deterministic time-varying remark in :
  `timeVarying_timescale_separation`, `timeVarying_contractive_timescale_separation`.
- :
  `ae_tendsto_zero_of_geometric_integral_bound`,
  `stochastic_averaged_almost_sure_convergence`,
  `stochastic_contractive_almost_sure_convergence`.
- Joint intended-domain satisfiability for :
  `exists_witness_stochastic_timescale_separation`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology Matrix RealInnerProductSpace

namespace Papers.arxiv_2608_02443

/-! ### Auxiliary 2-Vector Norm Estimates -/

section TwoVectorHelpers

private lemma fst_le_norm_toLp_two {u v : ℝ} (hu : 0 ≤ u) :
    u ≤ ‖WithLp.toLp 2 ![u, v]‖ := by
  simpa [Real.norm_eq_abs, abs_of_nonneg hu] using
    PiLp.norm_apply_le (WithLp.toLp 2 ![u, v]) 0

private lemma snd_le_norm_toLp_two {u v : ℝ} (hv : 0 ≤ v) :
    v ≤ ‖WithLp.toLp 2 ![u, v]‖ := by
  simpa [Real.norm_eq_abs, abs_of_nonneg hv] using
    PiLp.norm_apply_le (WithLp.toLp 2 ![u, v]) 1

private lemma norm_toLp_two_eq_sqrt (u v : ℝ) :
    ‖WithLp.toLp 2 ![u, v]‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
  have hsq : ‖WithLp.toLp 2 ![u, v]‖ ^ 2 = u ^ 2 + v ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma tendsto_norm_toLp_two_zero {u v : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun t ↦ ‖WithLp.toLp 2 ![u t, v t]‖) atTop (𝓝 0) := by
  have heq : (fun t ↦ ‖WithLp.toLp 2 ![u t, v t]‖) = fun t ↦ Real.sqrt (u t ^ 2 + v t ^ 2) := by
    ext t; exact norm_toLp_two_eq_sqrt (u t) (v t)
  rw [heq]
  have h0 : (0 : ℝ) = Real.sqrt (0 ^ 2 + 0 ^ 2) := by simp
  rw [h0]
  exact (Real.continuous_sqrt.tendsto _).comp ((hu.pow 2).add (hv.pow 2))

end TwoVectorHelpers

/-! ### Coupled Stochastic Timescale Separation (Averaged-Subregular Regime) -/

section AveragedTimescaleSeparation

private lemma integrable_and_step_stoch_of_one_step {Ω ES EF ER : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] [FiniteDimensional ℝ ES]
    [MeasurableSpace ES] [BorelSpace ES]
    [NormedAddCommGroup EF] [InnerProductSpace ℝ EF] [FiniteDimensional ℝ EF]
    [MeasurableSpace EF] [BorelSpace EF]
    [MeasurableSpace ER]
    {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER}
    {X : Set ES} {Z : Set EF} {D : Set ER} {S : ES → EF → ER → ES} {F : ES → EF → ER → EF}
    {Zeq : ES → Set EF} {Lfix cF LS LR cS δ : ℝ}
    {dSlow : ES → ℝ} (hdSlow_meas : Measurable dSlow) (hdSlow_nn : ∀ x, 0 ≤ dSlow x)
    (hr : IsIIDSample r ν P)
    (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hInv : StochForwardInvariant X Z D S F)
    (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    (hS_meas : Measurable (fun p : ES × EF × ER ↦ S p.1 p.2.1 p.2.2))
    (hF_meas : Measurable (fun p : ES × EF × ER ↦ F p.1 p.2.1 p.2.2))
    {x₀ : ES} (hx₀ : x₀ ∈ X) {z₀ : EF} (hz₀ : z₀ ∈ Z) (hδ : δ ∈ Icc (0 : ℝ) 1)
    (hslow_one : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z →
      Integrable (fun ξ ↦ dSlow (x + δ • S x z ξ)) ν ∧
        (∫ ξ, dSlow (x + δ • S x z ξ) ∂ν) ≤
          (1 - δ * cS) * dSlow x + δ * LS * Metric.infDist z (Zeq x))
    (hfast_one : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z →
      Integrable (fun ξ ↦ Metric.infDist (F x z ξ) (Zeq (x + δ • S x z ξ))) ν ∧
        (∫ ξ, Metric.infDist (F x z ξ) (Zeq (x + δ • S x z ξ)) ∂ν) ≤
          δ * Lfix * LR * dSlow x + (cF + δ * Lfix * LS) * Metric.infDist z (Zeq x))
    (t : ℕ) :
    let traj := stochInterconnectedTrajectory δ S F r x₀ z₀
    Integrable (fun ω ↦ dSlow (traj t ω).1) P ∧
      Integrable (fun ω ↦ Metric.infDist (traj t ω).2 (Zeq (traj t ω).1)) P ∧
      (∫ ω, dSlow (traj (t + 1) ω).1 ∂P) ≤
        (1 - δ * cS) * (∫ ω, dSlow (traj t ω).1 ∂P) +
          (δ * LS) * (∫ ω, Metric.infDist (traj t ω).2 (Zeq (traj t ω).1) ∂P) ∧
      (∫ ω, Metric.infDist (traj (t + 1) ω).2 (Zeq (traj (t + 1) ω).1) ∂P) ≤
        (δ * Lfix * LR) * (∫ ω, dSlow (traj t ω).1 ∂P) +
          (cF + δ * Lfix * LS) * (∫ ω, Metric.infDist (traj t ω).2 (Zeq (traj t ω).1) ∂P) := by
  have _ : IsProbabilityMeasure P := hr.isProbabilityMeasure_left
  have _ : IsProbabilityMeasure ν := hr.isProbabilityMeasure_right
  have hνD : ∀ᵐ ξ ∂ν, ξ ∈ D := ae_mem_of_isIIDSample_forall_mem hr hD_meas hrD
  have hXZ_meas : MeasurableSet (X ×ˢ Z) :=
    (hInv.isClosed_slow.prod hInv.isClosed_fast).measurableSet
  let f₀ : ES × EF → ℝ := fun p ↦ Metric.infDist p.2 (Zeq p.1)
  let dF_ind : ES × EF → ℝ := (X ×ˢ Z).indicator f₀
  have hdF_ind_meas : Measurable dF_ind := hFix.measurable_indicator_infDist_pair hXZ_meas
  have hS_comp : Measurable (fun q : (ES × EF) × ER ↦ S q.1.1 q.1.2 q.2) :=
    hS_meas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hF_comp : Measurable (fun q : (ES × EF) × ER ↦ F q.1.1 q.1.2 q.2) :=
    hF_meas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  let φS : (ES × EF) × ER → ℝ := fun q ↦ dSlow (q.1.1 + δ • S q.1.1 q.1.2 q.2)
  let φF : (ES × EF) × ER → ℝ := fun q ↦
    dF_ind (q.1.1 + δ • S q.1.1 q.1.2 q.2, F q.1.1 q.1.2 q.2)
  have hφS_meas : Measurable φS :=
    hdSlow_meas.comp (measurable_fst.fst.add (hS_comp.const_smul δ))
  have hφF_meas : Measurable φF :=
    hdF_ind_meas.comp ((measurable_fst.fst.add (hS_comp.const_smul δ)).prodMk hF_comp)
  let ψS_ext : ES × EF → ℝ := fun p ↦ (1 - δ * cS) * dSlow p.1 + (δ * LS) * dF_ind p
  let ψF_ext : ES × EF → ℝ := fun p ↦
    (δ * Lfix * LR) * dSlow p.1 + (cF + δ * Lfix * LS) * dF_ind p
  have hψS_meas : Measurable ψS_ext :=
    (measurable_const.mul (hdSlow_meas.comp measurable_fst)).add (measurable_const.mul hdF_ind_meas)
  have hψF_meas : Measurable ψF_ext :=
    (measurable_const.mul (hdSlow_meas.comp measurable_fst)).add (measurable_const.mul hdF_ind_meas)
  let traj := stochInterconnectedTrajectory δ S F r x₀ z₀
  have step_of_prev : ∀ k : ℕ,
      Integrable (fun ω ↦ dSlow (traj k ω).1) P →
      Integrable (fun ω ↦ Metric.infDist (traj k ω).2 (Zeq (traj k ω).1)) P →
      Integrable (fun ω ↦ dSlow (traj (k + 1) ω).1) P ∧
      Integrable (fun ω ↦ Metric.infDist (traj (k + 1) ω).2 (Zeq (traj (k + 1) ω).1)) P ∧
      (∫ ω, dSlow (traj (k + 1) ω).1 ∂P) ≤
        (1 - δ * cS) * (∫ ω, dSlow (traj k ω).1 ∂P) +
          (δ * LS) * (∫ ω, Metric.infDist (traj k ω).2 (Zeq (traj k ω).1) ∂P) ∧
      (∫ ω, Metric.infDist (traj (k + 1) ω).2 (Zeq (traj (k + 1) ω).1) ∂P) ≤
        (δ * Lfix * LR) * (∫ ω, dSlow (traj k ω).1 ∂P) +
          (cF + δ * Lfix * LS) * (∫ ω, Metric.infDist (traj k ω).2 (Zeq (traj k ω).1) ∂P) := by
    intro k hk1 hk2
    have hk_mem : ∀ ω, traj k ω ∈ X ×ˢ Z := fun ω ↦
      Set.mem_prod.mpr (hInv.stochInterconnectedTrajectory_mem hrD hx₀ hz₀ hδ k ω)
    obtain ⟨hstate_meas, hind⟩ :=
      stochInterconnectedTrajectory_measurable_and_indepFun hr δ hS_meas hF_meas x₀ z₀ k
    have hind_eq : ∀ ω, dF_ind (traj k ω) = Metric.infDist (traj k ω).2 (Zeq (traj k ω).1) :=
      fun ω ↦ Set.indicator_of_mem (hk_mem ω) f₀
    have hψS_eq : (fun ω ↦ ψS_ext (traj k ω)) =
        (fun ω ↦ (1 - δ * cS) * dSlow (traj k ω).1 +
          (δ * LS) * Metric.infDist (traj k ω).2 (Zeq (traj k ω).1)) := by
      ext ω; dsimp only [ψS_ext]; rw [hind_eq ω]
    have hψF_eq : (fun ω ↦ ψF_ext (traj k ω)) =
        (fun ω ↦ (δ * Lfix * LR) * dSlow (traj k ω).1 +
          (cF + δ * Lfix * LS) * Metric.infDist (traj k ω).2 (Zeq (traj k ω).1)) := by
      ext ω; dsimp only [ψF_ext]; rw [hind_eq ω]
    have hψS_int : Integrable (fun ω ↦ ψS_ext (traj k ω)) P := by
      rw [hψS_eq]; exact (hk1.const_mul _).add (hk2.const_mul _)
    have hψF_int : Integrable (fun ω ↦ ψF_ext (traj k ω)) P := by
      rw [hψF_eq]; exact (hk1.const_mul _).add (hk2.const_mul _)
    have hslow := integrable_and_step_of_indepFun_prod hstate_meas (hr.measurable k)
      (hr.map_eq k) hind hφS_meas (fun _ ↦ hdSlow_nn _) hψS_meas hψS_int hXZ_meas hk_mem
      (fun p hp ↦ by
        dsimp only [φS, ψS_ext, dF_ind]; rw [Set.indicator_of_mem hp f₀]
        exact (hslow_one hp.1 hp.2).2)
      (fun p hp ↦ (hslow_one hp.1 hp.2).1)
    have hfast := integrable_and_step_of_indepFun_prod hstate_meas (hr.measurable k)
      (hr.map_eq k) hind hφF_meas
      (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ Metric.infDist_nonneg) _)
      hψF_meas hψF_int hXZ_meas hk_mem
      (fun p hp ↦ by
        have hae : (fun ξ ↦ φF (p, ξ)) =ᵐ[ν]
            (fun ξ ↦ Metric.infDist (F p.1 p.2 ξ) (Zeq (p.1 + δ • S p.1 p.2 ξ))) :=
          hνD.mono fun ξ hξ ↦ by
            have hmem : (p.1 + δ • S p.1 p.2 ξ, F p.1 p.2 ξ) ∈ X ×ˢ Z :=
              Set.mem_prod.mpr ⟨hInv.slow_mem hp.1 hp.2 hξ hδ, hInv.fast_mem hp.1 hp.2 hξ⟩
            exact Set.indicator_of_mem hmem f₀
        rw [integral_congr_ae hae]
        dsimp only [ψF_ext, dF_ind]; rw [Set.indicator_of_mem hp f₀]
        exact (hfast_one hp.1 hp.2).2)
      (fun p hp ↦ by
        have hae : (fun ξ ↦ φF (p, ξ)) =ᵐ[ν]
            (fun ξ ↦ Metric.infDist (F p.1 p.2 ξ) (Zeq (p.1 + δ • S p.1 p.2 ξ))) :=
          hνD.mono fun ξ hξ ↦ by
            have hmem : (p.1 + δ • S p.1 p.2 ξ, F p.1 p.2 ξ) ∈ X ×ˢ Z :=
              Set.mem_prod.mpr ⟨hInv.slow_mem hp.1 hp.2 hξ hδ, hInv.fast_mem hp.1 hp.2 hξ⟩
            exact Set.indicator_of_mem hmem f₀
        exact (hfast_one hp.1 hp.2).1.congr hae.symm)
    have hsucc_fast_eq : (fun ω ↦ Metric.infDist (traj (k + 1) ω).2 (Zeq (traj (k + 1) ω).1)) =
        (fun ω ↦ φF (traj k ω, r k ω)) := by
      ext ω
      have hmem : (traj (k + 1) ω) ∈ X ×ˢ Z :=
        Set.mem_prod.mpr (hInv.stochInterconnectedTrajectory_mem hrD hx₀ hz₀ hδ (k + 1) ω)
      exact (Set.indicator_of_mem hmem f₀).symm
    rw [← hsucc_fast_eq] at hfast
    have hs1 : Integrable (fun ω ↦ (1 - δ * cS) * dSlow (traj k ω).1) P := hk1.const_mul _
    have hs2 : Integrable (fun ω ↦ (δ * LS) * Metric.infDist (traj k ω).2 (Zeq (traj k ω).1)) P :=
      hk2.const_mul _
    have hs_rhs : (∫ ω, ψS_ext (traj k ω) ∂P) =
        (1 - δ * cS) * (∫ ω, dSlow (traj k ω).1 ∂P) +
          (δ * LS) * (∫ ω, Metric.infDist (traj k ω).2 (Zeq (traj k ω).1) ∂P) := by
      rw [hψS_eq, integral_add hs1 hs2, integral_const_mul, integral_const_mul]
    have hf1 : Integrable (fun ω ↦ (δ * Lfix * LR) * dSlow (traj k ω).1) P := hk1.const_mul _
    have hf2 : Integrable
        (fun ω ↦ (cF + δ * Lfix * LS) * Metric.infDist (traj k ω).2 (Zeq (traj k ω).1)) P :=
      hk2.const_mul _
    have hf_rhs : (∫ ω, ψF_ext (traj k ω) ∂P) =
        (δ * Lfix * LR) * (∫ ω, dSlow (traj k ω).1 ∂P) +
          (cF + δ * Lfix * LS) * (∫ ω, Metric.infDist (traj k ω).2 (Zeq (traj k ω).1) ∂P) := by
      rw [hψF_eq, integral_add hf1 hf2, integral_const_mul, integral_const_mul]
    exact ⟨hslow.1, hfast.1, hslow.2.trans_eq hs_rhs, hfast.2.trans_eq hf_rhs⟩
  have hint_pair : ∀ k : ℕ,
      Integrable (fun ω ↦ dSlow (traj k ω).1) P ∧
      Integrable (fun ω ↦ Metric.infDist (traj k ω).2 (Zeq (traj k ω).1)) P := by
    intro k
    induction k with
    | zero =>
      dsimp only [traj]
      simp only [stochInterconnectedTrajectory_zero]
      exact ⟨integrable_const _, integrable_const _⟩
    | succ k ih => exact ⟨(step_of_prev k ih.1 ih.2).1, (step_of_prev k ih.1 ih.2).2.1⟩
  have hst := step_of_prev t (hint_pair t).1 (hint_pair t).2
  exact ⟨(hint_pair t).1, (hint_pair t).2, hst.2.2.1, hst.2.2.2⟩

/-- Combined integrability and one-step expected error recursion along
`stochInterconnectedTrajectory` in the stochastically averaged and metrically subregular regime:
for every $t \in \mathbb{N}$, the slow and fast point-to-set distances are `P`-integrable and
satisfy the coupled $2 \times 2$ linear expectation inequalities. -/
theorem integrable_and_step_stoch_averaged {Ω ES EF ER : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] [FiniteDimensional ℝ ES]
    [MeasurableSpace ES] [BorelSpace ES]
    [NormedAddCommGroup EF] [InnerProductSpace ℝ EF] [FiniteDimensional ℝ EF]
    [MeasurableSpace EF] [BorelSpace EF]
    [MeasurableSpace ER]
    {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER}
    {X : Set ES} {Z : Set EF} {D : Set ER} {S : ES → EF → ER → ES} {F : ES → EF → ER → EF}
    {Zeq : ES → Set EF} {R : ES → ER → ES}
    {Lfix cF LS LR α μ δ : ℝ}
    (hr : IsIIDSample r ν P)
    (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hInv : StochForwardInvariant X Z D S F)
    (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    (hPara : StochFastParacontractive X Z F Zeq ν cF)
    (hRed : IsStochReducedOperator X Z D S Zeq R)
    (hLip : StochInterconnectionLipschitz X Z D S R LS LR)
    (hSub : StochReducedAveragedSubregular X D R ν α μ)
    (hS_meas : Measurable (fun p : ES × EF × ER ↦ S p.1 p.2.1 p.2.2))
    (hF_meas : Measurable (fun p : ES × EF × ER ↦ F p.1 p.2.1 p.2.2))
    {x₀ : ES} (hx₀ : x₀ ∈ X) {z₀ : EF} (hz₀ : z₀ ∈ Z) (hδ : δ ∈ Icc (0 : ℝ) 1)
    (t : ℕ) :
    let traj := stochInterconnectedTrajectory δ S F r x₀ z₀
    let Xeq := stochReducedFixedSet X D R
    let cS := stochAveragedContractionMargin α μ
    Integrable (fun ω ↦ Metric.infDist (traj t ω).1 Xeq) P ∧
      Integrable (fun ω ↦ Metric.infDist (traj t ω).2 (Zeq (traj t ω).1)) P ∧
      (∫ ω, Metric.infDist (traj (t + 1) ω).1 Xeq ∂P) ≤
        (1 - δ * cS) * (∫ ω, Metric.infDist (traj t ω).1 Xeq ∂P) +
          (δ * LS) * (∫ ω, Metric.infDist (traj t ω).2 (Zeq (traj t ω).1) ∂P) ∧
      (∫ ω, Metric.infDist (traj (t + 1) ω).2 (Zeq (traj (t + 1) ω).1) ∂P) ≤
        (δ * Lfix * LR) * (∫ ω, Metric.infDist (traj t ω).1 Xeq ∂P) +
          (cF + δ * Lfix * LS) * (∫ ω, Metric.infDist (traj t ω).2 (Zeq (traj t ω).1) ∂P) := by
  have _ : IsProbabilityMeasure ν := hr.isProbabilityMeasure_right
  have hνD : ∀ᵐ ξ ∂ν, ξ ∈ D := ae_mem_of_isIIDSample_forall_mem hr hD_meas hrD
  have hS_cur : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z →
      @Measurable ER ES _ (borel ES) (S x z) := fun x _ z _ ↦ by
    rw [← BorelSpace.measurable_eq (α := ES)]; exact measurable_uncurry_third hS_meas x z
  have hF_cur : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z →
      @Measurable ER EF _ (borel EF) (F x z) := fun x _ z _ ↦ by
    rw [← BorelSpace.measurable_eq (α := EF)]; exact measurable_uncurry_third hF_meas x z
  let Xeq := stochReducedFixedSet X D R
  exact integrable_and_step_stoch_of_one_step (Metric.continuous_infDist_pt Xeq).measurable
    (fun _ ↦ Metric.infDist_nonneg) hr hrD hD_meas hInv hFix hS_meas hF_meas hx₀ hz₀ hδ
    (fun x hx z hz ↦ integral_infDist_slow_step_stoch_le hFix hRed hLip hSub hνD hS_cur hx hz hδ)
    (fun x hx z hz ↦ by
      obtain ⟨xBar, hxBar, hdist_x⟩ := hSub.exists_dist_eq_infDist x
      obtain ⟨hi, hle⟩ := integral_infDist_fast_step_stoch_le hInv hFix hPara hRed hLip hνD
        hS_cur hF_cur hx hz hxBar hδ
      rw [hdist_x] at hle
      exact ⟨hi, hle⟩) t

/-- Coordinatewise `comparisonMatrix` form of the one-step expected error inequality along
`stochInterconnectedTrajectory` in the stochastically averaged and metrically subregular regime. -/
theorem stochastic_averaged_error_step_le_comparisonMatrix {Ω ES EF ER : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] [FiniteDimensional ℝ ES]
    [MeasurableSpace ES] [BorelSpace ES]
    [NormedAddCommGroup EF] [InnerProductSpace ℝ EF] [FiniteDimensional ℝ EF]
    [MeasurableSpace EF] [BorelSpace EF]
    [MeasurableSpace ER]
    {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER}
    {X : Set ES} {Z : Set EF} {D : Set ER} {S : ES → EF → ER → ES} {F : ES → EF → ER → EF}
    {Zeq : ES → Set EF} {R : ES → ER → ES}
    {Lfix cF LS LR α μ δ : ℝ}
    (hr : IsIIDSample r ν P)
    (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hInv : StochForwardInvariant X Z D S F)
    (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    (hPara : StochFastParacontractive X Z F Zeq ν cF)
    (hRed : IsStochReducedOperator X Z D S Zeq R)
    (hLip : StochInterconnectionLipschitz X Z D S R LS LR)
    (hSub : StochReducedAveragedSubregular X D R ν α μ)
    (hS_meas : Measurable (fun p : ES × EF × ER ↦ S p.1 p.2.1 p.2.2))
    (hF_meas : Measurable (fun p : ES × EF × ER ↦ F p.1 p.2.1 p.2.2))
    {x₀ : ES} (hx₀ : x₀ ∈ X) {z₀ : EF} (hz₀ : z₀ ∈ Z) (hδ : δ ∈ Icc (0 : ℝ) 1)
    (t : ℕ) (i : Fin 2) :
    let traj := stochInterconnectedTrajectory δ S F r x₀ z₀
    let Xeq := stochReducedFixedSet X D R
    let cS := stochAveragedContractionMargin α μ
    ![∫ ω, Metric.infDist (traj (t + 1) ω).1 Xeq ∂P,
      ∫ ω, Metric.infDist (traj (t + 1) ω).2 (Zeq (traj (t + 1) ω).1) ∂P] i ≤
      (comparisonMatrix δ cS cF Lfix LS LR *ᵥ
        ![∫ ω, Metric.infDist (traj t ω).1 Xeq ∂P,
          ∫ ω, Metric.infDist (traj t ω).2 (Zeq (traj t ω).1) ∂P]) i := by
  obtain ⟨_, _, hs, hf⟩ :=
    integrable_and_step_stoch_averaged hr hrD hD_meas hInv hFix hPara hRed hLip hSub
      hS_meas hF_meas hx₀ hz₀ hδ t
  fin_cases i
  · simpa [comparisonMatrix_mulVec_zero] using hs
  · simpa [comparisonMatrix_mulVec_one] using hf

/-- Stochastic timescale separation in the averaged and metrically subregular regime: under
stochastic forward invariance, a Lipschitz fast fixed-point manifold, expected fast
paracontractivity, a stochastic reduced operator, uniform Lipschitz coupling, and stochastic
$\alpha$-averagedness and $\mu$-metric subregularity driven by an i.i.d. $D$-valued sequence
`IsIIDSample r ν P`, with $c_S = \mathrm{stochAveragedContractionMargin}(\alpha, \mu)$ and
$\bar{\delta} = \frac{c_S (1 - c_F)}{L_{\mathrm{FIX}} L_{\mathcal{S}} (c_S + L_{\mathcal{R}})}$,
for every $\delta \in (0, \min\{\bar{\delta}, 1\})$ there exist $C > 0$ and $\rho \in (0, 1)$
such that for all $(x_0, z_0) \in X \times Z$ and $t \in \mathbb{N}$, the slow and fast distances
along `stochInterconnectedTrajectory` are `P`-integrable and satisfy
$$\left\| \begin{bmatrix} \mathbb{E}[d_S(x_t, X_{\mathrm{fix}})] \\
  \mathbb{E}[d_F(z_t, Z_{\mathrm{FIX}}(x_t))] \end{bmatrix} \right\| \le
  C \rho^t \left\| \begin{bmatrix} d_S(x_0, X_{\mathrm{fix}}) \\
    d_F(z_0, Z_{\mathrm{FIX}}(x_0)) \end{bmatrix} \right\|.$$ -/
theorem stochastic_averaged_timescale_separation {Ω ES EF ER : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] [FiniteDimensional ℝ ES]
    [MeasurableSpace ES] [BorelSpace ES]
    [NormedAddCommGroup EF] [InnerProductSpace ℝ EF] [FiniteDimensional ℝ EF]
    [MeasurableSpace EF] [BorelSpace EF]
    [MeasurableSpace ER]
    {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER}
    {X : Set ES} {Z : Set EF} {D : Set ER} {S : ES → EF → ER → ES} {F : ES → EF → ER → EF}
    {Zeq : ES → Set EF} {R : ES → ER → ES}
    {Lfix cF LS LR α μ δ : ℝ}
    (hr : IsIIDSample r ν P)
    (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hInv : StochForwardInvariant X Z D S F)
    (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    (hPara : StochFastParacontractive X Z F Zeq ν cF)
    (hRed : IsStochReducedOperator X Z D S Zeq R)
    (hLip : StochInterconnectionLipschitz X Z D S R LS LR)
    (hSub : StochReducedAveragedSubregular X D R ν α μ)
    (hS_meas : Measurable (fun p : ES × EF × ER ↦ S p.1 p.2.1 p.2.2))
    (hF_meas : Measurable (fun p : ES × EF × ER ↦ F p.1 p.2.1 p.2.2))
    (hδ_mem :
      δ ∈ Ioo 0 (min (timescaleBound (stochAveragedContractionMargin α μ) cF Lfix LS LR) 1)) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ ⦃x₀ : ES⦄, x₀ ∈ X → ∀ ⦃z₀ : EF⦄, z₀ ∈ Z → ∀ t : ℕ,
        let traj := stochInterconnectedTrajectory δ S F r x₀ z₀
        let Xeq := stochReducedFixedSet X D R
        Integrable (fun ω ↦ Metric.infDist (traj t ω).1 Xeq) P ∧
        Integrable (fun ω ↦ Metric.infDist (traj t ω).2 (Zeq (traj t ω).1)) P ∧
        ‖WithLp.toLp 2
            ![∫ ω, Metric.infDist (traj t ω).1 Xeq ∂P,
              ∫ ω, Metric.infDist (traj t ω).2 (Zeq (traj t ω).1) ∂P]‖ ≤
          C * ρ ^ t *
            ‖WithLp.toLp 2 ![Metric.infDist x₀ Xeq, Metric.infDist z₀ (Zeq x₀)]‖ := by
  have _ : IsProbabilityMeasure P := hr.isProbabilityMeasure_left
  let cS := stochAveragedContractionMargin α μ
  have hcS_mem : cS ∈ Ioc (0 : ℝ) 1 :=
    stochAveragedContractionMargin_mem_Ioc hSub.α_mem hSub.one_le_μ
  have hδ_pos : 0 < δ := hδ_mem.1
  have hδ_lt_bd : δ < timescaleBound cS cF Lfix LS LR :=
    lt_of_lt_of_le hδ_mem.2 (min_le_left _ _)
  have hδ_lt_one : δ < 1 := lt_of_lt_of_le hδ_mem.2 (min_le_right _ _)
  have hδ_Icc : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ_pos.le, hδ_lt_one.le⟩
  obtain ⟨cS', hcS'_mem, hcS'_le, hδ_lt_cS'⟩ :=
    exists_strict_stochContractionMargin_of_lt_timescaleBound hcS_mem
      hFix.Lfix_pos hLip.LS_pos hLip.LR_pos hδ_pos hδ_lt_bd
  obtain ⟨C, hC, ρ, hρ, hrate⟩ :=
    exists_linear_rate_of_coupled_bounds hcS'_mem hPara.cF_mem hFix.Lfix_pos hLip.LS_pos
      hLip.LR_pos ⟨hδ_pos, lt_min hδ_lt_cS' hδ_lt_one⟩
  refine ⟨C, hC, ρ, hρ, fun x₀ hx₀ z₀ hz₀ t ↦ ?_⟩
  let traj := stochInterconnectedTrajectory δ S F r x₀ z₀
  let Xeq := stochReducedFixedSet X D R
  let a : ℕ → ℝ := fun k ↦ ∫ ω, Metric.infDist (traj k ω).1 Xeq ∂P
  let b : ℕ → ℝ := fun k ↦ ∫ ω, Metric.infDist (traj k ω).2 (Zeq (traj k ω).1) ∂P
  have hstep : ∀ k : ℕ,
      Integrable (fun ω ↦ Metric.infDist (traj k ω).1 Xeq) P ∧
      Integrable (fun ω ↦ Metric.infDist (traj k ω).2 (Zeq (traj k ω).1)) P ∧
      0 ≤ a k ∧ 0 ≤ b k ∧
      a (k + 1) ≤ (1 - δ * cS') * a k + δ * LS * b k ∧
      b (k + 1) ≤ δ * Lfix * LR * a k + (cF + δ * Lfix * LS) * b k := by
    intro k
    obtain ⟨hi1, hi2, hs, hf⟩ :=
      integrable_and_step_stoch_averaged hr hrD hD_meas hInv hFix hPara hRed hLip hSub
        hS_meas hF_meas hx₀ hz₀ hδ_Icc k
    have ha0 : 0 ≤ a k := integral_nonneg fun _ ↦ Metric.infDist_nonneg
    have hb0 : 0 ≤ b k := integral_nonneg fun _ ↦ Metric.infDist_nonneg
    have hs' : a (k + 1) ≤ (1 - δ * cS') * a k + δ * LS * b k := by
      have hcoef : 1 - δ * cS ≤ 1 - δ * cS' := by nlinarith [hδ_pos.le, hcS'_le]
      exact hs.trans (by nlinarith [ha0, hb0])
    exact ⟨hi1, hi2, ha0, hb0, hs', hf⟩
  have hbound := hrate a b (fun k ↦ (hstep k).2.2.1) (fun k ↦ (hstep k).2.2.2.1)
    (fun k ↦ (hstep k).2.2.2.2.1) (fun k ↦ (hstep k).2.2.2.2.2) t
  have ha0_eq : a 0 = Metric.infDist x₀ Xeq := by
    dsimp [a, traj]; simp [integral_const, probReal_univ]
  have hb0_eq : b 0 = Metric.infDist z₀ (Zeq x₀) := by
    dsimp [b, traj]; simp [integral_const, probReal_univ]
  rw [ha0_eq, hb0_eq] at hbound
  exact ⟨(hstep t).1, (hstep t).2.1, hbound⟩

/-- Euclidean specialization of `stochastic_averaged_timescale_separation` on
`EuclideanSpace ℝ (Fin n)`, `EuclideanSpace ℝ (Fin m)`, and `EuclideanSpace ℝ (Fin p)`. -/
theorem stochastic_averaged_timescale_separation_euclidean {Ω : Type*} [MeasurableSpace Ω]
    {n m p : ℕ} {P : Measure Ω}
    {r : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {ν : Measure (EuclideanSpace ℝ (Fin p))}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Z : Set (EuclideanSpace ℝ (Fin m))}
    {D : Set (EuclideanSpace ℝ (Fin p))}
    {S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)}
    {Zeq : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {Lfix cF LS LR α μ δ : ℝ}
    (hr : IsIIDSample r ν P)
    (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hInv : StochForwardInvariant X Z D S F)
    (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    (hPara : StochFastParacontractive X Z F Zeq ν cF)
    (hRed : IsStochReducedOperator X Z D S Zeq R)
    (hLip : StochInterconnectionLipschitz X Z D S R LS LR)
    (hSub : StochReducedAveragedSubregular X D R ν α μ)
    (hS_meas : Measurable (fun q :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) ↦
      S q.1 q.2.1 q.2.2))
    (hF_meas : Measurable (fun q :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) ↦
      F q.1 q.2.1 q.2.2))
    (hδ_mem :
      δ ∈ Ioo 0 (min (timescaleBound (stochAveragedContractionMargin α μ) cF Lfix LS LR) 1)) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ ⦃x₀ : EuclideanSpace ℝ (Fin n)⦄, x₀ ∈ X →
      ∀ ⦃z₀ : EuclideanSpace ℝ (Fin m)⦄, z₀ ∈ Z → ∀ t : ℕ,
        let traj := stochInterconnectedTrajectory δ S F r x₀ z₀
        let Xeq := stochReducedFixedSet X D R
        Integrable (fun ω ↦ Metric.infDist (traj t ω).1 Xeq) P ∧
        Integrable (fun ω ↦ Metric.infDist (traj t ω).2 (Zeq (traj t ω).1)) P ∧
        ‖WithLp.toLp 2
            ![∫ ω, Metric.infDist (traj t ω).1 Xeq ∂P,
              ∫ ω, Metric.infDist (traj t ω).2 (Zeq (traj t ω).1) ∂P]‖ ≤
          C * ρ ^ t *
            ‖WithLp.toLp 2 ![Metric.infDist x₀ Xeq, Metric.infDist z₀ (Zeq x₀)]‖ :=
  stochastic_averaged_timescale_separation hr hrD hD_meas hInv hFix hPara hRed hLip hSub
    hS_meas hF_meas hδ_mem

end AveragedTimescaleSeparation

/-! ### Coupled Stochastic Timescale Separation (Contractive Regime) -/

section ContractiveTimescaleSeparation

/-- Combined integrability and one-step expected error recursion along
`stochInterconnectedTrajectory` under `StochReducedContractive`. -/
theorem integrable_and_step_stoch_contractive {Ω ES EF ER : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] [FiniteDimensional ℝ ES]
    [MeasurableSpace ES] [BorelSpace ES]
    [NormedAddCommGroup EF] [InnerProductSpace ℝ EF] [FiniteDimensional ℝ EF]
    [MeasurableSpace EF] [BorelSpace EF]
    [MeasurableSpace ER]
    {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER}
    {X : Set ES} {Z : Set EF} {D : Set ER} {S : ES → EF → ER → ES} {F : ES → EF → ER → EF}
    {Zeq : ES → Set EF} {R : ES → ER → ES}
    {Lfix cF LS LR cS δ : ℝ} {xStar : ES}
    (hr : IsIIDSample r ν P)
    (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hInv : StochForwardInvariant X Z D S F)
    (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    (hPara : StochFastParacontractive X Z F Zeq ν cF)
    (hRed : IsStochReducedOperator X Z D S Zeq R)
    (hLip : StochInterconnectionLipschitz X Z D S R LS LR)
    (hContr : StochReducedContractive X D R ν xStar cS)
    (hS_meas : Measurable (fun p : ES × EF × ER ↦ S p.1 p.2.1 p.2.2))
    (hF_meas : Measurable (fun p : ES × EF × ER ↦ F p.1 p.2.1 p.2.2))
    {x₀ : ES} (hx₀ : x₀ ∈ X) {z₀ : EF} (hz₀ : z₀ ∈ Z) (hδ : δ ∈ Icc (0 : ℝ) 1)
    (t : ℕ) :
    let traj := stochInterconnectedTrajectory δ S F r x₀ z₀
    Integrable (fun ω ↦ dist (traj t ω).1 xStar) P ∧
      Integrable (fun ω ↦ Metric.infDist (traj t ω).2 (Zeq (traj t ω).1)) P ∧
      (∫ ω, dist (traj (t + 1) ω).1 xStar ∂P) ≤
        (1 - δ * cS) * (∫ ω, dist (traj t ω).1 xStar ∂P) +
          (δ * LS) * (∫ ω, Metric.infDist (traj t ω).2 (Zeq (traj t ω).1) ∂P) ∧
      (∫ ω, Metric.infDist (traj (t + 1) ω).2 (Zeq (traj (t + 1) ω).1) ∂P) ≤
        (δ * Lfix * LR) * (∫ ω, dist (traj t ω).1 xStar ∂P) +
          (cF + δ * Lfix * LS) * (∫ ω, Metric.infDist (traj t ω).2 (Zeq (traj t ω).1) ∂P) := by
  have _ : IsProbabilityMeasure ν := hr.isProbabilityMeasure_right
  have hνD : ∀ᵐ ξ ∂ν, ξ ∈ D := ae_mem_of_isIIDSample_forall_mem hr hD_meas hrD
  have hS_cur : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z →
      @Measurable ER ES _ (borel ES) (S x z) := fun x _ z _ ↦ by
    rw [← BorelSpace.measurable_eq (α := ES)]; exact measurable_uncurry_third hS_meas x z
  have hF_cur : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z →
      @Measurable ER EF _ (borel EF) (F x z) := fun x _ z _ ↦ by
    rw [← BorelSpace.measurable_eq (α := EF)]; exact measurable_uncurry_third hF_meas x z
  have hd_meas : Measurable (fun x : ES ↦ dist x xStar) := by
    have : (fun x : ES ↦ dist x xStar) = fun x ↦ ‖x - xStar‖ := by ext x; rw [dist_eq_norm]
    rw [this]; exact (measurable_id.sub measurable_const).norm
  exact integrable_and_step_stoch_of_one_step hd_meas (fun _ ↦ dist_nonneg) hr hrD hD_meas
    hInv hFix hS_meas hF_meas hx₀ hz₀ hδ
    (fun x hx z hz ↦
      integral_infDist_slow_step_contractive_le hFix hRed hLip hContr hνD hS_cur hx hz hδ)
    (fun x hx z hz ↦
      integral_infDist_fast_step_stoch_le hInv hFix hPara hRed hLip hνD hS_cur hF_cur hx hz
        hContr.mem_stochReducedFixedSet hδ) t

/-- Stochastic timescale separation in the contractive reduced-operator regime: under stochastic
forward invariance, a Lipschitz fast fixed-point manifold, expected fast paracontractivity, a
stochastic reduced operator, uniform Lipschitz coupling, and `StochReducedContractive` toward a
unique equilibrium $x_\star \in X$, for every $\delta \in (0, \min\{\bar{\delta}, 1\})$ there exist
$C > 0$ and $\rho \in (0, 1)$ such that for all $(x_0, z_0) \in X \times Z$ and $t \in \mathbb{N}$,
the slow and fast distances along `stochInterconnectedTrajectory` are `P`-integrable and satisfy
$$\left\| \begin{bmatrix} \mathbb{E}[d_S(x_t, x_\star)] \\
  \mathbb{E}[d_F(z_t, Z_{\mathrm{FIX}}(x_t))] \end{bmatrix} \right\| \le
  C \rho^t \left\| \begin{bmatrix} d_S(x_0, x_\star) \\
    d_F(z_0, Z_{\mathrm{FIX}}(x_0)) \end{bmatrix} \right\|.$$ -/
theorem stochastic_contractive_timescale_separation {Ω ES EF ER : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] [FiniteDimensional ℝ ES]
    [MeasurableSpace ES] [BorelSpace ES]
    [NormedAddCommGroup EF] [InnerProductSpace ℝ EF] [FiniteDimensional ℝ EF]
    [MeasurableSpace EF] [BorelSpace EF]
    [MeasurableSpace ER]
    {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER}
    {X : Set ES} {Z : Set EF} {D : Set ER} {S : ES → EF → ER → ES} {F : ES → EF → ER → EF}
    {Zeq : ES → Set EF} {R : ES → ER → ES}
    {Lfix cF LS LR cS δ : ℝ} {xStar : ES}
    (hr : IsIIDSample r ν P)
    (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hInv : StochForwardInvariant X Z D S F)
    (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    (hPara : StochFastParacontractive X Z F Zeq ν cF)
    (hRed : IsStochReducedOperator X Z D S Zeq R)
    (hLip : StochInterconnectionLipschitz X Z D S R LS LR)
    (hContr : StochReducedContractive X D R ν xStar cS)
    (hS_meas : Measurable (fun p : ES × EF × ER ↦ S p.1 p.2.1 p.2.2))
    (hF_meas : Measurable (fun p : ES × EF × ER ↦ F p.1 p.2.1 p.2.2))
    (hδ_mem : δ ∈ Ioo 0 (min (timescaleBound cS cF Lfix LS LR) 1)) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ ⦃x₀ : ES⦄, x₀ ∈ X → ∀ ⦃z₀ : EF⦄, z₀ ∈ Z → ∀ t : ℕ,
        let traj := stochInterconnectedTrajectory δ S F r x₀ z₀
        Integrable (fun ω ↦ dist (traj t ω).1 xStar) P ∧
        Integrable (fun ω ↦ Metric.infDist (traj t ω).2 (Zeq (traj t ω).1)) P ∧
        ‖WithLp.toLp 2
            ![∫ ω, dist (traj t ω).1 xStar ∂P,
              ∫ ω, Metric.infDist (traj t ω).2 (Zeq (traj t ω).1) ∂P]‖ ≤
          C * ρ ^ t *
            ‖WithLp.toLp 2 ![dist x₀ xStar, Metric.infDist z₀ (Zeq x₀)]‖ := by
  have _ : IsProbabilityMeasure P := hr.isProbabilityMeasure_left
  have hδ_Icc : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨hδ_mem.1.le, (lt_of_lt_of_le hδ_mem.2 (min_le_right _ _)).le⟩
  obtain ⟨C, hC, ρ, hρ, hrate⟩ :=
    exists_linear_rate_of_coupled_bounds hContr.cS_mem hPara.cF_mem hFix.Lfix_pos hLip.LS_pos
      hLip.LR_pos hδ_mem
  refine ⟨C, hC, ρ, hρ, fun x₀ hx₀ z₀ hz₀ t ↦ ?_⟩
  let traj := stochInterconnectedTrajectory δ S F r x₀ z₀
  let a : ℕ → ℝ := fun k ↦ ∫ ω, dist (traj k ω).1 xStar ∂P
  let b : ℕ → ℝ := fun k ↦ ∫ ω, Metric.infDist (traj k ω).2 (Zeq (traj k ω).1) ∂P
  have hstep : ∀ k : ℕ,
      Integrable (fun ω ↦ dist (traj k ω).1 xStar) P ∧
      Integrable (fun ω ↦ Metric.infDist (traj k ω).2 (Zeq (traj k ω).1)) P ∧
      0 ≤ a k ∧ 0 ≤ b k ∧
      a (k + 1) ≤ (1 - δ * cS) * a k + δ * LS * b k ∧
      b (k + 1) ≤ δ * Lfix * LR * a k + (cF + δ * Lfix * LS) * b k := by
    intro k
    obtain ⟨hi1, hi2, hs, hf⟩ :=
      integrable_and_step_stoch_contractive hr hrD hD_meas hInv hFix hPara hRed hLip hContr
        hS_meas hF_meas hx₀ hz₀ hδ_Icc k
    exact ⟨hi1, hi2, integral_nonneg fun _ ↦ dist_nonneg,
      integral_nonneg fun _ ↦ Metric.infDist_nonneg, hs, hf⟩
  have hbound := hrate a b (fun k ↦ (hstep k).2.2.1) (fun k ↦ (hstep k).2.2.2.1)
    (fun k ↦ (hstep k).2.2.2.2.1) (fun k ↦ (hstep k).2.2.2.2.2) t
  have ha0_eq : a 0 = dist x₀ xStar := by
    dsimp [a, traj]; simp [integral_const, probReal_univ]
  have hb0_eq : b 0 = Metric.infDist z₀ (Zeq x₀) := by
    dsimp [b, traj]; simp [integral_const, probReal_univ]
  rw [ha0_eq, hb0_eq] at hbound
  exact ⟨(hstep t).1, (hstep t).2.1, hbound⟩

/-- Euclidean specialization of `stochastic_contractive_timescale_separation` on
`EuclideanSpace ℝ (Fin n)`, `EuclideanSpace ℝ (Fin m)`, and `EuclideanSpace ℝ (Fin p)`. -/
theorem stochastic_contractive_timescale_separation_euclidean {Ω : Type*} [MeasurableSpace Ω]
    {n m p : ℕ} {P : Measure Ω}
    {r : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {ν : Measure (EuclideanSpace ℝ (Fin p))}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Z : Set (EuclideanSpace ℝ (Fin m))}
    {D : Set (EuclideanSpace ℝ (Fin p))}
    {S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)}
    {Zeq : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {Lfix cF LS LR cS δ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hr : IsIIDSample r ν P)
    (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hInv : StochForwardInvariant X Z D S F)
    (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    (hPara : StochFastParacontractive X Z F Zeq ν cF)
    (hRed : IsStochReducedOperator X Z D S Zeq R)
    (hLip : StochInterconnectionLipschitz X Z D S R LS LR)
    (hContr : StochReducedContractive X D R ν xStar cS)
    (hS_meas : Measurable (fun q :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) ↦
      S q.1 q.2.1 q.2.2))
    (hF_meas : Measurable (fun q :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) ↦
      F q.1 q.2.1 q.2.2))
    (hδ_mem : δ ∈ Ioo 0 (min (timescaleBound cS cF Lfix LS LR) 1)) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ ⦃x₀ : EuclideanSpace ℝ (Fin n)⦄, x₀ ∈ X →
      ∀ ⦃z₀ : EuclideanSpace ℝ (Fin m)⦄, z₀ ∈ Z → ∀ t : ℕ,
        let traj := stochInterconnectedTrajectory δ S F r x₀ z₀
        Integrable (fun ω ↦ dist (traj t ω).1 xStar) P ∧
        Integrable (fun ω ↦ Metric.infDist (traj t ω).2 (Zeq (traj t ω).1)) P ∧
        ‖WithLp.toLp 2
            ![∫ ω, dist (traj t ω).1 xStar ∂P,
              ∫ ω, Metric.infDist (traj t ω).2 (Zeq (traj t ω).1) ∂P]‖ ≤
          C * ρ ^ t *
            ‖WithLp.toLp 2 ![dist x₀ xStar, Metric.infDist z₀ (Zeq x₀)]‖ :=
  stochastic_contractive_timescale_separation hr hrD hD_meas hInv hFix hPara hRed hLip hContr
    hS_meas hF_meas hδ_mem

end ContractiveTimescaleSeparation

/-! ### Deterministic Time-Varying Counterparts -/

section TimeVaryingCounterparts

/-- Deterministic time-varying timescale separation in the averaged and metrically subregular
regime: when a prescribed $D$-valued sequence $r_{\mathrm{seq}} : \mathbb{N} \to E_R$ drives
`timeVaryingTrajectory δ S F rSeq x₀ z₀` and the fast paracontractivity and reduced
$\alpha$-averaged $\mu$-metric subregularity inequalities hold pointwise uniformly over $\xi \in D$,
the coupled error vector decays linearly for every $\delta \in (0, \min\{\bar{\delta}, 1\})$. -/
theorem timeVarying_timescale_separation {ES EF ER : Type*}
    [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] [FiniteDimensional ℝ ES]
    [NormedAddCommGroup EF] [InnerProductSpace ℝ EF] [FiniteDimensional ℝ EF]
    {X : Set ES} {Z : Set EF} {D : Set ER} {S : ES → EF → ER → ES} {F : ES → EF → ER → EF}
    {Zeq : ES → Set EF} {R : ES → ER → ES}
    {Lfix cF LS LR α μ δ : ℝ}
    (hInv : StochForwardInvariant X Z D S F)
    (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    (hcF : cF ∈ Ioo (0 : ℝ) 1)
    (hFast_para : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → ∀ ⦃ξ : ER⦄, ξ ∈ D →
      Metric.infDist (F x z ξ) (Zeq x) ≤ cF * Metric.infDist z (Zeq x))
    (hRed : IsStochReducedOperator X Z D S Zeq R)
    (hLip : StochInterconnectionLipschitz X Z D S R LS LR)
    (hNonempty_fix : (stochReducedFixedSet X D R).Nonempty)
    (hClosed_fix : IsClosed (stochReducedFixedSet X D R))
    (hα : α ∈ Ioo (0 : ℝ) 1) (hμ : 1 ≤ μ)
    (hAvg : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃x' : ES⦄, x' ∈ X → ∀ ⦃ξ : ER⦄, ξ ∈ D →
      dist (x + (1 / α) • R x ξ) (x' + (1 / α) • R x' ξ) ≤ ‖x - x'‖)
    (hSubreg : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃ξ : ER⦄, ξ ∈ D →
      Metric.infDist x (stochReducedFixedSet X D R) ≤ μ * ‖R x ξ‖)
    (hδ_mem :
      δ ∈ Ioo 0 (min (timescaleBound (stochAveragedContractionMargin α μ) cF Lfix LS LR) 1)) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ {rSeq : ℕ → ER}, (∀ t, rSeq t ∈ D) →
        ∀ ⦃x₀ : ES⦄, x₀ ∈ X → ∀ ⦃z₀ : EF⦄, z₀ ∈ Z → ∀ t : ℕ,
          let traj := timeVaryingTrajectory δ S F rSeq x₀ z₀
          let Xeq := stochReducedFixedSet X D R
          ‖WithLp.toLp 2
              ![Metric.infDist (traj t).1 Xeq, Metric.infDist (traj t).2 (Zeq (traj t).1)]‖ ≤
            C * ρ ^ t *
              ‖WithLp.toLp 2 ![Metric.infDist x₀ Xeq, Metric.infDist z₀ (Zeq x₀)]‖ := by
  let cS := stochAveragedContractionMargin α μ
  have hcS_mem : cS ∈ Ioc (0 : ℝ) 1 := stochAveragedContractionMargin_mem_Ioc hα hμ
  have hδ_pos : 0 < δ := hδ_mem.1
  have hδ_lt_bd : δ < timescaleBound cS cF Lfix LS LR :=
    lt_of_lt_of_le hδ_mem.2 (min_le_left _ _)
  have hδ_lt_one : δ < 1 := lt_of_lt_of_le hδ_mem.2 (min_le_right _ _)
  have hδ_Icc : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ_pos.le, hδ_lt_one.le⟩
  obtain ⟨cS', hcS'_mem, hcS'_le, hδ_lt_cS'⟩ :=
    exists_strict_stochContractionMargin_of_lt_timescaleBound hcS_mem
      hFix.Lfix_pos hLip.LS_pos hLip.LR_pos hδ_pos hδ_lt_bd
  obtain ⟨C, hC, ρ, hρ, hrate⟩ :=
    exists_linear_rate_of_coupled_bounds hcS'_mem hcF hFix.Lfix_pos hLip.LS_pos hLip.LR_pos
      ⟨hδ_pos, lt_min hδ_lt_cS' hδ_lt_one⟩
  refine ⟨C, hC, ρ, hρ, fun {rSeq} hrD x₀ hx₀ z₀ hz₀ t ↦ ?_⟩
  let _ : MeasurableSpace ER := ⊤
  have _ : MeasurableSingletonClass ER := ⟨fun _ ↦ trivial⟩
  let Xeq := stochReducedFixedSet X D R
  let traj := timeVaryingTrajectory δ S F rSeq x₀ z₀
  let a : ℕ → ℝ := fun k ↦ Metric.infDist (traj k).1 Xeq
  let b : ℕ → ℝ := fun k ↦ Metric.infDist (traj k).2 (Zeq (traj k).1)
  have hstep : ∀ k : ℕ, 0 ≤ a k ∧ 0 ≤ b k ∧
      a (k + 1) ≤ (1 - δ * cS') * a k + δ * LS * b k ∧
      b (k + 1) ≤ δ * Lfix * LR * a k + (cF + δ * Lfix * LS) * b k := by
    intro k
    let ξ := rSeq k
    have hξ : ξ ∈ D := hrD k
    have hmem := hInv.timeVaryingTrajectory_mem hrD hx₀ hz₀ hδ_Icc k
    let x := (traj k).1
    let z := (traj k).2
    have hx : x ∈ X := hmem.1
    have hz : z ∈ Z := hmem.2
    let ν : Measure ER := Measure.dirac ξ
    have _ : IsProbabilityMeasure ν := Measure.dirac.isProbabilityMeasure
    have hνD : ∀ᵐ η ∂ν, η ∈ D := by simp [ν, hξ]
    have hPara_dirac : StochFastParacontractive X Z F Zeq ν cF :=
      ⟨hcF, fun _ _ _ _ ↦ integrable_dirac (by simp), fun u hu w hw ↦ by
        rw [integral_dirac]; exact hFast_para hu hw hξ⟩
    have hSub_dirac : StochReducedAveragedSubregular X D R ν α μ :=
      ⟨hNonempty_fix, hClosed_fix, hα, hμ, fun _ _ _ _ ↦ trivial, hAvg,
        fun u hu ↦ by rw [integral_dirac]; exact hSubreg hu hξ⟩
    have hS_meas : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z →
        @Measurable ER ES ⊤ (borel ES) (S x z) := fun _ _ _ _ _ _ ↦ trivial
    have hF_meas : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z →
        @Measurable ER EF ⊤ (borel EF) (F x z) := fun _ _ _ _ _ _ ↦ trivial
    have hslow := (integral_infDist_slow_step_stoch_le hFix hRed hLip hSub_dirac hνD
      hS_meas hx hz hδ_Icc).2
    rw [integral_dirac] at hslow
    obtain ⟨xBar, hxBar, hdist_x⟩ := hSub_dirac.exists_dist_eq_infDist x
    have hfast := (integral_infDist_fast_step_stoch_le hInv hFix hPara_dirac hRed hLip hνD
      hS_meas hF_meas hx hz hxBar hδ_Icc).2
    rw [integral_dirac, hdist_x] at hfast
    have ha0 : 0 ≤ a k := Metric.infDist_nonneg
    have hb0 : 0 ≤ b k := Metric.infDist_nonneg
    have hs' : a (k + 1) ≤ (1 - δ * cS') * a k + δ * LS * b k := by
      have hcoef : 1 - δ * cS ≤ 1 - δ * cS' := by nlinarith [hδ_pos.le, hcS'_le]
      exact hslow.trans (by nlinarith [ha0, hb0])
    exact ⟨ha0, hb0, hs', hfast⟩
  have hbound := hrate a b (fun k ↦ (hstep k).1) (fun k ↦ (hstep k).2.1)
    (fun k ↦ (hstep k).2.2.1) (fun k ↦ (hstep k).2.2.2) t
  have ha0_eq : a 0 = Metric.infDist x₀ Xeq := by simp [a, traj]
  have hb0_eq : b 0 = Metric.infDist z₀ (Zeq x₀) := by simp [b, traj]
  rw [ha0_eq, hb0_eq] at hbound
  exact hbound

/-- Deterministic time-varying timescale separation in the contractive reduced-operator regime:
when a prescribed $D$-valued sequence $r_{\mathrm{seq}} : \mathbb{N} \to E_R$ drives
`timeVaryingTrajectory δ S F rSeq x₀ z₀` and both fast paracontractivity and reduced contraction
toward $x_\star \in X$ hold pointwise uniformly over $\xi \in D$, the coupled error vector decays
linearly for every $\delta \in (0, \min\{\bar{\delta}, 1\})$. -/
theorem timeVarying_contractive_timescale_separation {ES EF ER : Type*}
    [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] [FiniteDimensional ℝ ES]
    [NormedAddCommGroup EF] [InnerProductSpace ℝ EF] [FiniteDimensional ℝ EF]
    {X : Set ES} {Z : Set EF} {D : Set ER} {S : ES → EF → ER → ES} {F : ES → EF → ER → EF}
    {Zeq : ES → Set EF} {R : ES → ER → ES}
    {Lfix cF LS LR cS δ : ℝ} {xStar : ES}
    (hInv : StochForwardInvariant X Z D S F)
    (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    (hcF : cF ∈ Ioo (0 : ℝ) 1)
    (hFast_para : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → ∀ ⦃ξ : ER⦄, ξ ∈ D →
      Metric.infDist (F x z ξ) (Zeq x) ≤ cF * Metric.infDist z (Zeq x))
    (hRed : IsStochReducedOperator X Z D S Zeq R)
    (hLip : StochInterconnectionLipschitz X Z D S R LS LR)
    (hxStar : xStar ∈ X)
    (hFixed : stochReducedFixedSet X D R = {xStar})
    (hcS : cS ∈ Ioo (0 : ℝ) 1)
    (hContr_pt : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃ξ : ER⦄, ξ ∈ D →
      dist (x + R x ξ) xStar ≤ (1 - cS) * dist x xStar)
    (hδ_mem : δ ∈ Ioo 0 (min (timescaleBound cS cF Lfix LS LR) 1)) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ {rSeq : ℕ → ER}, (∀ t, rSeq t ∈ D) →
        ∀ ⦃x₀ : ES⦄, x₀ ∈ X → ∀ ⦃z₀ : EF⦄, z₀ ∈ Z → ∀ t : ℕ,
          let traj := timeVaryingTrajectory δ S F rSeq x₀ z₀
          ‖WithLp.toLp 2
              ![dist (traj t).1 xStar, Metric.infDist (traj t).2 (Zeq (traj t).1)]‖ ≤
            C * ρ ^ t *
              ‖WithLp.toLp 2 ![dist x₀ xStar, Metric.infDist z₀ (Zeq x₀)]‖ := by
  have hδ_Icc : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨hδ_mem.1.le, (lt_of_lt_of_le hδ_mem.2 (min_le_right _ _)).le⟩
  obtain ⟨C, hC, ρ, hρ, hrate⟩ :=
    exists_linear_rate_of_coupled_bounds hcS hcF hFix.Lfix_pos hLip.LS_pos hLip.LR_pos hδ_mem
  refine ⟨C, hC, ρ, hρ, fun {rSeq} hrD x₀ hx₀ z₀ hz₀ t ↦ ?_⟩
  let _ : MeasurableSpace ER := ⊤
  have _ : MeasurableSingletonClass ER := ⟨fun _ ↦ trivial⟩
  have hxStar_fix : xStar ∈ stochReducedFixedSet X D R := by
    rw [hFixed]; exact mem_singleton xStar
  let traj := timeVaryingTrajectory δ S F rSeq x₀ z₀
  let a : ℕ → ℝ := fun k ↦ dist (traj k).1 xStar
  let b : ℕ → ℝ := fun k ↦ Metric.infDist (traj k).2 (Zeq (traj k).1)
  have hstep : ∀ k : ℕ, 0 ≤ a k ∧ 0 ≤ b k ∧
      a (k + 1) ≤ (1 - δ * cS) * a k + δ * LS * b k ∧
      b (k + 1) ≤ δ * Lfix * LR * a k + (cF + δ * Lfix * LS) * b k := by
    intro k
    let ξ := rSeq k
    have hξ : ξ ∈ D := hrD k
    have hmem := hInv.timeVaryingTrajectory_mem hrD hx₀ hz₀ hδ_Icc k
    let x := (traj k).1
    let z := (traj k).2
    have hx : x ∈ X := hmem.1
    have hz : z ∈ Z := hmem.2
    let ν : Measure ER := Measure.dirac ξ
    have _ : IsProbabilityMeasure ν := Measure.dirac.isProbabilityMeasure
    have hνD : ∀ᵐ η ∂ν, η ∈ D := by simp [ν, hξ]
    have hPara_dirac : StochFastParacontractive X Z F Zeq ν cF :=
      ⟨hcF, fun _ _ _ _ ↦ integrable_dirac (by simp), fun u hu w hw ↦ by
        rw [integral_dirac]; exact hFast_para hu hw hξ⟩
    have hContr_dirac : StochReducedContractive X D R ν xStar cS :=
      ⟨hxStar, hFixed, hcS, fun _ _ ↦ integrable_dirac (by simp), fun u hu ↦ by
        rw [integral_dirac]; exact hContr_pt hu hξ⟩
    have hS_meas : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z →
        @Measurable ER ES ⊤ (borel ES) (S x z) := fun _ _ _ _ _ _ ↦ trivial
    have hF_meas : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z →
        @Measurable ER EF ⊤ (borel EF) (F x z) := fun _ _ _ _ _ _ ↦ trivial
    have hslow := (integral_infDist_slow_step_contractive_le hFix hRed hLip hContr_dirac hνD
      hS_meas hx hz hδ_Icc).2
    rw [integral_dirac] at hslow
    have hfast := (integral_infDist_fast_step_stoch_le hInv hFix hPara_dirac hRed hLip hνD
      hS_meas hF_meas hx hz hxStar_fix hδ_Icc).2
    rw [integral_dirac] at hfast
    exact ⟨dist_nonneg, Metric.infDist_nonneg, hslow, hfast⟩
  have hbound := hrate a b (fun k ↦ (hstep k).1) (fun k ↦ (hstep k).2.1)
    (fun k ↦ (hstep k).2.2.1) (fun k ↦ (hstep k).2.2.2) t
  have ha0_eq : a 0 = dist x₀ xStar := by simp [a, traj]
  have hb0_eq : b 0 = Metric.infDist z₀ (Zeq x₀) := by simp [b, traj]
  rw [ha0_eq, hb0_eq] at hbound
  exact hbound

end TimeVaryingCounterparts

/-! ### Almost Sure Convergence via Markov and Borel–Cantelli -/

section AlmostSureConvergence

/-- Markov's inequality and first Borel–Cantelli engine for geometric expectation decay: if a
sequence `Y : ℕ → Ω → ℝ` of nonnegative `P`-integrable random variables on a finite measure space
satisfies `∫ ω, Y t ω ∂P ≤ M * ρ ^ t` with `ρ ∈ (0, 1)`, then `Y t ω → 0` as `t → ∞` for
`P`-almost every `ω`. -/
theorem ae_tendsto_zero_of_geometric_integral_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : ℕ → Ω → ℝ} {M ρ : ℝ}
    (hY_nn : ∀ t ω, 0 ≤ Y t ω) (hY_int : ∀ t, Integrable (Y t) P) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hbound : ∀ t, (∫ ω, Y t ω ∂P) ≤ M * ρ ^ t) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ Y t ω) atTop (𝓝 0) := by
  have hevent : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ t in atTop, Y t ω < 1 / ((m : ℝ) + 1) := by
    intro m
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let E : ℕ → Set Ω := fun t ↦ {ω : Ω | ε ≤ Y t ω}
    have hmarkov : ∀ t : ℕ, P.real (E t) ≤ (M / ε) * ρ ^ t := fun t ↦ by
      have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hY_nn t)) (hY_int t) ε
      have hmul : ε * P.real (E t) ≤ M * ρ ^ t := hm.trans (hbound t)
      calc P.real (E t) = (ε * P.real (E t)) / ε := by field_simp
        _ ≤ (M * ρ ^ t) / ε := div_le_div_of_nonneg_right hmul hε.le
        _ = (M / ε) * ρ ^ t := by ring
    have hsum : Summable (fun t : ℕ ↦ P.real (E t)) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hmarkov
        ((summable_geometric_of_lt_one hρ.1.le hρ.2).mul_left (M / ε))
    have hbc : P (limsup E atTop) = 0 := measure_limsup_eq_zero_of_summable_measureReal hsum
    have hbc_ae : ∀ᵐ ω ∂P, ω ∉ limsup E atTop := by
      rw [ae_iff]
      have hset : {ω : Ω | ¬ ω ∉ limsup E atTop} = limsup E atTop := by ext ω; simp
      rwa [hset]
    filter_upwards [hbc_ae] with ω hω
    have hev_not : ∀ᶠ t in atTop, ω ∉ E t := by
      by_contra hnot
      rw [Filter.not_eventually] at hnot
      have hfreq : ∃ᶠ t in atTop, ω ∈ E t := hnot.mono fun _ ht ↦ not_not.mp ht
      apply hω
      rw [Filter.limsup_eq, sInf_eq_sInter, mem_sInter]
      intro s hs
      obtain ⟨t, htE, hts⟩ := (hfreq.and_eventually hs).exists
      exact hts htE
    filter_upwards [hev_not] with t ht
    exact not_le.mp ht
  filter_upwards [ae_all_iff.mpr hevent] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω m)
  refine ⟨N, fun t ht ↦ ?_⟩
  have h1 : Y t ω < 1 / ((m : ℝ) + 1) := hN t ht
  have h2 : 0 ≤ Y t ω := hY_nn t ω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]
  exact h1.trans hm

/-- Almost sure convergence in the stochastically averaged and metrically subregular regime:
under the hypotheses of `stochastic_averaged_timescale_separation`, for every initial state
$(x_0, z_0) \in X \times Z$, the slow distance $d_S(x_t, X_{\mathrm{fix}})$, the fast manifold
distance $d_F(z_t, Z_{\mathrm{FIX}}(x_t))$, and the coupled Euclidean error norm
$\|[d_S(x_t, X_{\mathrm{fix}}), d_F(z_t, Z_{\mathrm{FIX}}(x_t))]^\top\|_2$ all converge to $0$
almost surely with respect to `P`. -/
theorem stochastic_averaged_almost_sure_convergence {Ω ES EF ER : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] [FiniteDimensional ℝ ES]
    [MeasurableSpace ES] [BorelSpace ES]
    [NormedAddCommGroup EF] [InnerProductSpace ℝ EF] [FiniteDimensional ℝ EF]
    [MeasurableSpace EF] [BorelSpace EF]
    [MeasurableSpace ER]
    {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER}
    {X : Set ES} {Z : Set EF} {D : Set ER} {S : ES → EF → ER → ES} {F : ES → EF → ER → EF}
    {Zeq : ES → Set EF} {R : ES → ER → ES}
    {Lfix cF LS LR α μ δ : ℝ}
    (hr : IsIIDSample r ν P)
    (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hInv : StochForwardInvariant X Z D S F)
    (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    (hPara : StochFastParacontractive X Z F Zeq ν cF)
    (hRed : IsStochReducedOperator X Z D S Zeq R)
    (hLip : StochInterconnectionLipschitz X Z D S R LS LR)
    (hSub : StochReducedAveragedSubregular X D R ν α μ)
    (hS_meas : Measurable (fun p : ES × EF × ER ↦ S p.1 p.2.1 p.2.2))
    (hF_meas : Measurable (fun p : ES × EF × ER ↦ F p.1 p.2.1 p.2.2))
    (hδ_mem :
      δ ∈ Ioo 0 (min (timescaleBound (stochAveragedContractionMargin α μ) cF Lfix LS LR) 1))
    {x₀ : ES} (hx₀ : x₀ ∈ X) {z₀ : EF} (hz₀ : z₀ ∈ Z) :
    let traj := stochInterconnectedTrajectory δ S F r x₀ z₀
    let Xeq := stochReducedFixedSet X D R
    (∀ᵐ ω ∂P, Tendsto (fun t ↦ Metric.infDist (traj t ω).1 Xeq) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ Metric.infDist (traj t ω).2 (Zeq (traj t ω).1)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦
        ‖WithLp.toLp 2
          ![Metric.infDist (traj t ω).1 Xeq,
            Metric.infDist (traj t ω).2 (Zeq (traj t ω).1)]‖) atTop (𝓝 0)) := by
  have _ : IsProbabilityMeasure P := hr.isProbabilityMeasure_left
  obtain ⟨C, _, ρ, hρ, hrate⟩ := stochastic_averaged_timescale_separation hr hrD hD_meas hInv
    hFix hPara hRed hLip hSub hS_meas hF_meas hδ_mem
  let traj := stochInterconnectedTrajectory δ S F r x₀ z₀
  let Xeq := stochReducedFixedSet X D R
  let M : ℝ := C * ‖WithLp.toLp 2 ![Metric.infDist x₀ Xeq, Metric.infDist z₀ (Zeq x₀)]‖
  have hnorm_t : ∀ t, ‖WithLp.toLp 2
      ![∫ ω, Metric.infDist (traj t ω).1 Xeq ∂P,
        ∫ ω, Metric.infDist (traj t ω).2 (Zeq (traj t ω).1) ∂P]‖ ≤ M * ρ ^ t := fun t ↦ by
    have hb := (hrate hx₀ hz₀ t).2.2
    have heq : C * ρ ^ t * ‖WithLp.toLp 2 ![Metric.infDist x₀ Xeq, Metric.infDist z₀ (Zeq x₀)]‖ =
        M * ρ ^ t := by dsimp [M]; ring
    exact hb.trans_eq heq
  have hslow_bd : ∀ t, (∫ ω, Metric.infDist (traj t ω).1 Xeq ∂P) ≤ M * ρ ^ t := fun t ↦ by
    have hu0 : 0 ≤ ∫ ω, Metric.infDist (traj t ω).1 Xeq ∂P :=
      integral_nonneg fun _ ↦ Metric.infDist_nonneg
    exact (fst_le_norm_toLp_two hu0).trans (hnorm_t t)
  have hfast_bd :
      ∀ t, (∫ ω, Metric.infDist (traj t ω).2 (Zeq (traj t ω).1) ∂P) ≤ M * ρ ^ t := fun t ↦ by
    have hv0 : 0 ≤ ∫ ω, Metric.infDist (traj t ω).2 (Zeq (traj t ω).1) ∂P :=
      integral_nonneg fun _ ↦ Metric.infDist_nonneg
    exact (snd_le_norm_toLp_two hv0).trans (hnorm_t t)
  have hslow_ae := ae_tendsto_zero_of_geometric_integral_bound (fun _ _ ↦ Metric.infDist_nonneg)
    (fun t ↦ (hrate hx₀ hz₀ t).1) hρ hslow_bd
  have hfast_ae := ae_tendsto_zero_of_geometric_integral_bound (fun _ _ ↦ Metric.infDist_nonneg)
    (fun t ↦ (hrate hx₀ hz₀ t).2.1) hρ hfast_bd
  refine ⟨hslow_ae, hfast_ae, ?_⟩
  filter_upwards [hslow_ae, hfast_ae] with ω hs hf
  exact tendsto_norm_toLp_two_zero hs hf

/-- Almost sure convergence in the stochastically contractive reduced-operator regime: under the
hypotheses of `stochastic_contractive_timescale_separation`, for every initial state
$(x_0, z_0) \in X \times Z$, the slow distance $d_S(x_t, x_\star)$, the fast manifold distance
$d_F(z_t, Z_{\mathrm{FIX}}(x_t))$, and the coupled Euclidean error norm
$\|[d_S(x_t, x_\star), d_F(z_t, Z_{\mathrm{FIX}}(x_t))]^\top\|_2$ all converge to $0$ almost surely
with respect to `P`. -/
theorem stochastic_contractive_almost_sure_convergence {Ω ES EF ER : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] [FiniteDimensional ℝ ES]
    [MeasurableSpace ES] [BorelSpace ES]
    [NormedAddCommGroup EF] [InnerProductSpace ℝ EF] [FiniteDimensional ℝ EF]
    [MeasurableSpace EF] [BorelSpace EF]
    [MeasurableSpace ER]
    {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER}
    {X : Set ES} {Z : Set EF} {D : Set ER} {S : ES → EF → ER → ES} {F : ES → EF → ER → EF}
    {Zeq : ES → Set EF} {R : ES → ER → ES}
    {Lfix cF LS LR cS δ : ℝ} {xStar : ES}
    (hr : IsIIDSample r ν P)
    (hrD : ∀ t ω, r t ω ∈ D) (hD_meas : MeasurableSet D)
    (hInv : StochForwardInvariant X Z D S F)
    (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    (hPara : StochFastParacontractive X Z F Zeq ν cF)
    (hRed : IsStochReducedOperator X Z D S Zeq R)
    (hLip : StochInterconnectionLipschitz X Z D S R LS LR)
    (hContr : StochReducedContractive X D R ν xStar cS)
    (hS_meas : Measurable (fun p : ES × EF × ER ↦ S p.1 p.2.1 p.2.2))
    (hF_meas : Measurable (fun p : ES × EF × ER ↦ F p.1 p.2.1 p.2.2))
    (hδ_mem : δ ∈ Ioo 0 (min (timescaleBound cS cF Lfix LS LR) 1))
    {x₀ : ES} (hx₀ : x₀ ∈ X) {z₀ : EF} (hz₀ : z₀ ∈ Z) :
    let traj := stochInterconnectedTrajectory δ S F r x₀ z₀
    (∀ᵐ ω ∂P, Tendsto (fun t ↦ dist (traj t ω).1 xStar) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ Metric.infDist (traj t ω).2 (Zeq (traj t ω).1)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦
        ‖WithLp.toLp 2
          ![dist (traj t ω).1 xStar,
            Metric.infDist (traj t ω).2 (Zeq (traj t ω).1)]‖) atTop (𝓝 0)) := by
  have _ : IsProbabilityMeasure P := hr.isProbabilityMeasure_left
  obtain ⟨C, _, ρ, hρ, hrate⟩ := stochastic_contractive_timescale_separation hr hrD hD_meas
    hInv hFix hPara hRed hLip hContr hS_meas hF_meas hδ_mem
  let traj := stochInterconnectedTrajectory δ S F r x₀ z₀
  let M : ℝ := C * ‖WithLp.toLp 2 ![dist x₀ xStar, Metric.infDist z₀ (Zeq x₀)]‖
  have hnorm_t : ∀ t, ‖WithLp.toLp 2
      ![∫ ω, dist (traj t ω).1 xStar ∂P,
        ∫ ω, Metric.infDist (traj t ω).2 (Zeq (traj t ω).1) ∂P]‖ ≤ M * ρ ^ t := fun t ↦ by
    have hb := (hrate hx₀ hz₀ t).2.2
    have heq : C * ρ ^ t * ‖WithLp.toLp 2 ![dist x₀ xStar, Metric.infDist z₀ (Zeq x₀)]‖ =
        M * ρ ^ t := by dsimp [M]; ring
    exact hb.trans_eq heq
  have hslow_bd : ∀ t, (∫ ω, dist (traj t ω).1 xStar ∂P) ≤ M * ρ ^ t := fun t ↦ by
    have hu0 : 0 ≤ ∫ ω, dist (traj t ω).1 xStar ∂P := integral_nonneg fun _ ↦ dist_nonneg
    exact (fst_le_norm_toLp_two hu0).trans (hnorm_t t)
  have hfast_bd :
      ∀ t, (∫ ω, Metric.infDist (traj t ω).2 (Zeq (traj t ω).1) ∂P) ≤ M * ρ ^ t := fun t ↦ by
    have hv0 : 0 ≤ ∫ ω, Metric.infDist (traj t ω).2 (Zeq (traj t ω).1) ∂P :=
      integral_nonneg fun _ ↦ Metric.infDist_nonneg
    exact (snd_le_norm_toLp_two hv0).trans (hnorm_t t)
  have hslow_ae := ae_tendsto_zero_of_geometric_integral_bound (fun _ _ ↦ dist_nonneg)
    (fun t ↦ (hrate hx₀ hz₀ t).1) hρ hslow_bd
  have hfast_ae := ae_tendsto_zero_of_geometric_integral_bound (fun _ _ ↦ Metric.infDist_nonneg)
    (fun t ↦ (hrate hx₀ hz₀ t).2.1) hρ hfast_bd
  refine ⟨hslow_ae, hfast_ae, ?_⟩
  filter_upwards [hslow_ae, hfast_ae] with ω hs hf
  exact tendsto_norm_toLp_two_zero hs hf

end AlmostSureConvergence

/-! ### Non-Degenerate Rademacher-Driven Intended-Domain Witness -/

section Witness

private def witnessStochMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), 0], ![0, 4]]

private lemma posDef_witnessStochMatrix : witnessStochMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    fun x hx ↦ ?_
  have hsum : star x ⬝ᵥ (witnessStochMatrix *ᵥ x) = x 0 ^ 2 + 4 * x 1 ^ 2 := by
    simp [witnessStochMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [hsum]
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
    have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
    positivity
  · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
    positivity

private abbrev WitnessStochSlow : Type :=
  WithInnerForm (Fin 2 → ℝ) (posDefBilinForm witnessStochMatrix)
    (isInnerProductForm_posDefBilinForm posDef_witnessStochMatrix)

private abbrev WitnessStochFast : Type := EuclideanSpace ℝ (Fin 2)

private lemma nonneg_le_of_sq_le_sq_stoch {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra! hlt
  linarith [show b ^ 2 < a ^ 2 by nlinarith]

private noncomputable def witnessRadLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)

private lemma isProb_witnessRadLaw : IsProbabilityMeasure witnessRadLaw :=
  ⟨by simp [witnessRadLaw, ENNReal.inv_two_add_inv_two]⟩

private lemma integral_witnessRadLaw (f : ℝ → ℝ) :
    (∫ ξ, f ξ ∂witnessRadLaw) = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f (-1) := by
  have hint1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    Integrable.smul_measure (integrable_dirac (a := (1 : ℝ)) (f := f) (by simp)) (by norm_num)
  have hint2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
    Integrable.smul_measure (integrable_dirac (a := (-1 : ℝ)) (f := f) (by simp)) (by norm_num)
  rw [witnessRadLaw, integral_add_measure hint1 hint2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_div]

/-- Non-degenerate Rademacher-driven coupled $\mathbb{R}^2 \times \mathbb{R}^2$ system equipped
with an anisotropic slow inner-product norm (`diag(1, 4)`), proper closed unbounded
forward-invariant sets $X = \{x \mid x_0 \ge 0, x_1 \ge 0\}$ and $Z = \{z \mid z_0 \ge 0\}$, a
$1$-dimensional fast equilibrium line $Z_{\mathrm{FIX}}(x) = \{z \mid z_0 = x_0\}$, a continuum
slow equilibrium ray $X_{\mathrm{fix}} = \{x \mid x_0 = 0, x_1 \ge 0\}$ refuting
`StochReducedContractive` for every target point and rate, and genuine dependence on the i.i.d.
Rademacher realization $\xi \in \{1, -1\}$ in both slow and fast dynamics, jointly satisfying all
hypotheses and conclusions of `stochastic_averaged_timescale_separation` and
`stochastic_averaged_almost_sure_convergence`. -/
theorem exists_witness_stochastic_timescale_separation :
    ∃ (Ω ES EF : Type)
      (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (_ : NormedAddCommGroup ES) (_ : InnerProductSpace ℝ ES) (_ : FiniteDimensional ℝ ES)
      (_ : MeasurableSpace ES) (_ : BorelSpace ES)
      (_ : NormedAddCommGroup EF) (_ : InnerProductSpace ℝ EF) (_ : FiniteDimensional ℝ EF)
      (_ : MeasurableSpace EF) (_ : BorelSpace EF)
      (r : ℕ → Ω → ℝ) (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
      (D : Set ℝ) (X : Set ES) (Z : Set EF)
      (S : ES → EF → ℝ → ES) (F : ES → EF → ℝ → EF)
      (Zeq : ES → Set EF) (R : ES → ℝ → ES)
      (Lfix cF LS LR α μ δ : ℝ),
      X.Nonempty ∧ X ≠ univ ∧ Z.Nonempty ∧ Z ≠ univ ∧
      (∀ x ∈ X, ∃ z₁ ∈ Zeq x, ∃ z₂ ∈ Zeq x, z₁ ≠ z₂) ∧
      (∃ x₁ ∈ stochReducedFixedSet X D R, ∃ x₂ ∈ stochReducedFixedSet X D R, x₁ ≠ x₂) ∧
      (¬ ∃ (xStar : ES) (cS : ℝ), StochReducedContractive X D R ν xStar cS) ∧
      (∃ x ∈ X, ∃ z ∈ Z, S x z 1 ≠ S x z (-1)) ∧
      (∃ x ∈ X, ∃ z ∈ Z, F x z 1 ≠ F x z (-1)) ∧
      IsIIDSample r ν P ∧ (∀ t ω, r t ω ∈ D) ∧ MeasurableSet D ∧
      StochForwardInvariant X Z D S F ∧
      StochFastFixedPointManifold X Z D F Zeq Lfix ∧
      StochFastParacontractive X Z F Zeq ν cF ∧
      IsStochReducedOperator X Z D S Zeq R ∧
      StochInterconnectionLipschitz X Z D S R LS LR ∧
      StochReducedAveragedSubregular X D R ν α μ ∧
      Measurable (fun p : ES × EF × ℝ ↦ S p.1 p.2.1 p.2.2) ∧
      Measurable (fun p : ES × EF × ℝ ↦ F p.1 p.2.1 p.2.2) ∧
      δ ∈ Ioo 0 (min (timescaleBound (stochAveragedContractionMargin α μ) cF Lfix LS LR) 1) ∧
      (∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
        ∀ ⦃x₀ : ES⦄, x₀ ∈ X → ∀ ⦃z₀ : EF⦄, z₀ ∈ Z → ∀ t : ℕ,
          let traj := stochInterconnectedTrajectory δ S F r x₀ z₀
          let Xeq := stochReducedFixedSet X D R
          ‖WithLp.toLp 2
              ![∫ ω, Metric.infDist (traj t ω).1 Xeq ∂P,
                ∫ ω, Metric.infDist (traj t ω).2 (Zeq (traj t ω).1) ∂P]‖ ≤
            C * ρ ^ t *
              ‖WithLp.toLp 2 ![Metric.infDist x₀ Xeq, Metric.infDist z₀ (Zeq x₀)]‖) ∧
      (∀ ⦃x₀ : ES⦄, x₀ ∈ X → ∀ ⦃z₀ : EF⦄, z₀ ∈ Z →
        let traj := stochInterconnectedTrajectory δ S F r x₀ z₀
        let Xeq := stochReducedFixedSet X D R
        ∀ᵐ ω ∂P, Tendsto (fun t ↦
          ‖WithLp.toLp 2
            ![Metric.infDist (traj t ω).1 Xeq,
              Metric.infDist (traj t ω).2 (Zeq (traj t ω).1)]‖) atTop (𝓝 0)) := by
  let B := posDefBilinForm witnessStochMatrix
  let hB := isInnerProductForm_posDefBilinForm posDef_witnessStochMatrix
  let mSlow : MeasurableSpace WitnessStochSlow := borelWithInnerForm B hB
  have hBorelSlow : BorelSpace WitnessStochSlow := borelSpace_borelWithInnerForm B hB
  let D : Set ℝ := {1, -1}
  have hD_meas : MeasurableSet D :=
    (measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton (-1 : ℝ))
  let Dsub := ↥D
  let d1 : Dsub := ⟨1, Or.inl rfl⟩
  let dm1 : Dsub := ⟨-1, Or.inr rfl⟩
  let ν₀ : Measure Dsub := (1 / 2 : ℝ≥0∞) • Measure.dirac d1 + (1 / 2 : ℝ≥0∞) • Measure.dirac dm1
  have _ : IsProbabilityMeasure ν₀ := ⟨by simp [ν₀, ENNReal.inv_two_add_inv_two]⟩
  let ν : Measure ℝ := witnessRadLaw
  have _ : IsProbabilityMeasure ν := isProb_witnessRadLaw
  let Ω₀ := ℕ → Dsub
  let P₀ : Measure Ω₀ := Measure.infinitePi (Function.const ℕ ν₀)
  let r₀ : ℕ → Ω₀ → ℝ := fun t ω ↦ (ω t).1
  have hr₀_mem : ∀ t ω, r₀ t ω ∈ D := fun t ω ↦ (ω t).2
  have hmap_sub : Measure.map (Subtype.val : Dsub → ℝ) ν₀ = ν := by
    dsimp [ν₀, ν, witnessRadLaw]
    rw [Measure.map_add _ _ measurable_subtype_coe,
      Measure.map_smul _ measurable_subtype_coe.aemeasurable,
      Measure.map_smul _ measurable_subtype_coe.aemeasurable,
      Measure.map_dirac' measurable_subtype_coe, Measure.map_dirac' measurable_subtype_coe]
  have hr₀_iid : IsIIDSample r₀ ν P₀ := by
    have hbase : IsIIDSample (fun (t : ℕ) (ω : Ω₀) ↦ ω t) ν₀ P₀ := isIIDSample_eval_infinitePi ν₀
    simpa [hmap_sub, Function.comp_def, r₀] using hbase.comp_measurable measurable_subtype_coe
  have _ : IsProbabilityMeasure P₀ := hr₀_iid.isProbabilityMeasure_left
  let X : Set WitnessStochSlow := {x | 0 ≤ x.ofForm 0 ∧ 0 ≤ x.ofForm 1}
  let Z : Set WitnessStochFast := {z | 0 ≤ z.ofLp 0}
  let S : WitnessStochSlow → WitnessStochFast → ℝ → WitnessStochSlow := fun x z ξ ↦
    ⟨![(-(3 / 4 : ℝ) + (1 / 4 : ℝ) * ξ) * x.ofForm 0 + (1 / 4 : ℝ) * z.ofLp 0, 0]⟩
  let F : WitnessStochSlow → WitnessStochFast → ℝ → WitnessStochFast := fun x z ξ ↦
    WithLp.toLp 2 ![x.ofForm 0 + ((3 + ξ) / 8 : ℝ) * (z.ofLp 0 - x.ofForm 0), z.ofLp 1]
  let Zeq : WitnessStochSlow → Set WitnessStochFast := fun x ↦ {z | z.ofLp 0 = x.ofForm 0}
  let R : WitnessStochSlow → ℝ → WitnessStochSlow := fun x ξ ↦
    ⟨![(-(1 / 2 : ℝ) + (1 / 4 : ℝ) * ξ) * x.ofForm 0, 0]⟩
  have hofForm_cont : Continuous (fun x : WitnessStochSlow ↦ x.ofForm) :=
    (withInnerFormLinearEquiv B hB).symm.toLinearMap.continuous_of_finiteDimensional
  have htoForm_cont : Continuous (toWithInnerForm B hB) :=
    (withInnerFormLinearEquiv B hB).toLinearMap.continuous_of_finiteDimensional
  have hX_closed : IsClosed X :=
    (isClosed_Ici.preimage ((continuous_apply 0).comp hofForm_cont)).inter
      (isClosed_Ici.preimage ((continuous_apply 1).comp hofForm_cont))
  have hZ_closed : IsClosed Z :=
    isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have hInv : StochForwardInvariant X Z D S F := by
    refine ⟨hX_closed, hZ_closed, fun x hx z hz ξ hξ δ hδ ↦ ⟨?_, ?_⟩, fun x hx z hz ξ hξ ↦ ?_⟩
    · have hx0 : 0 ≤ x.ofForm 0 := hx.1
      have hz0 : 0 ≤ z.ofLp 0 := hz
      change 0 ≤ x.ofForm 0 +
        δ * ((-(3 / 4 : ℝ) + (1 / 4 : ℝ) * ξ) * x.ofForm 0 + (1 / 4 : ℝ) * z.ofLp 0)
      rcases hξ with rfl | rfl
      · have h1m : 0 ≤ 1 - (1 / 2 : ℝ) * δ := by linarith [hδ.2]
        nlinarith [hδ.1, mul_nonneg h1m hx0]
      · have h1m : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
        nlinarith [hδ.1, mul_nonneg h1m hx0]
    · have hx1 : 0 ≤ x.ofForm 1 := hx.2
      change 0 ≤ x.ofForm 1 + δ * 0
      linarith
    · have hx0 : 0 ≤ x.ofForm 0 := hx.1
      have hz0 : 0 ≤ z.ofLp 0 := hz
      change 0 ≤ x.ofForm 0 + ((3 + ξ) / 8 : ℝ) * (z.ofLp 0 - x.ofForm 0)
      rcases hξ with rfl | rfl <;> linarith
  have hnorm_slow_sq : ∀ u : WitnessStochSlow,
      ‖u‖ ^ 2 = u.ofForm 0 ^ 2 + 4 * u.ofForm 1 ^ 2 := fun u ↦ by
    rw [norm_withInnerForm, formNorm_sq hB u.ofForm]
    simp [witnessStochMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  have hnorm_fast_sq : ∀ w : WitnessStochFast,
      ‖w‖ ^ 2 = w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 := fun w ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hinfDist_Zeq : ∀ (x : WitnessStochSlow) (z : WitnessStochFast),
      Metric.infDist z (Zeq x) = |z.ofLp 0 - x.ofForm 0| := fun x z ↦ by
    let proj : WitnessStochFast := WithLp.toLp 2 ![x.ofForm 0, z.ofLp 1]
    have hproj_mem : proj ∈ Zeq x := rfl
    refine le_antisymm ?_ ?_
    · calc Metric.infDist z (Zeq x) ≤ dist z proj := Metric.infDist_le_dist_of_mem hproj_mem
        _ = |z.ofLp 0 - x.ofForm 0| := by
          rw [EuclideanSpace.dist_eq]
          simpa [proj, Fin.sum_univ_two, Real.dist_eq] using Real.sqrt_sq_eq_abs _
    · rw [Metric.le_infDist ⟨proj, hproj_mem⟩]
      intro y hy
      change y.ofLp 0 = x.ofForm 0 at hy
      rw [EuclideanSpace.dist_eq, ← hy]
      have hsq : (z.ofLp 0 - y.ofLp 0) ^ 2 ≤
          dist (z.ofLp 0) (y.ofLp 0) ^ 2 + dist (z.ofLp 1) (y.ofLp 1) ^ 2 := by
        simp only [Real.dist_eq, sq_abs]
        linarith [sq_nonneg (z.ofLp 1 - y.ofLp 1)]
      simpa [Fin.sum_univ_two, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  have hFix : StochFastFixedPointManifold X Z D F Zeq 1 := by
    refine ⟨fun x hx z hz ↦ ?_, fun x _ ↦ ⟨WithLp.toLp 2 ![x.ofForm 0, 0], rfl⟩,
      fun x _ ↦ isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0) continuous_const,
      fun x _ z hz ξ _ ↦ ?_, zero_lt_one, fun x _ x' _ z hz ↦ ?_⟩
    · have hx0 : 0 ≤ x.ofForm 0 := hx.1
      change z.ofLp 0 = x.ofForm 0 at hz
      change 0 ≤ z.ofLp 0
      linarith
    · change z.ofLp 0 = x.ofForm 0 at hz
      ext i
      fin_cases i <;> simp [F, hz]
    · change z.ofLp 0 = x.ofForm 0 at hz
      rw [hinfDist_Zeq, hz, one_mul, dist_eq_norm]
      refine nonneg_le_of_sq_le_sq_stoch (norm_nonneg _) ?_
      rw [sq_abs, hnorm_slow_sq (x - x'), ofForm_sub]
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (x.ofForm 1 - x'.ofForm 1)]
  have hPara : StochFastParacontractive X Z F Zeq ν (1 / 2) := by
    refine ⟨by constructor <;> norm_num, fun x _ z _ ↦ ?_, fun x _ z _ ↦ ?_⟩
    · exact (Integrable.smul_measure (integrable_dirac (by simp)) (by norm_num)).add_measure
        (Integrable.smul_measure (integrable_dirac (by simp)) (by norm_num))
    · rw [integral_witnessRadLaw, hinfDist_Zeq, hinfDist_Zeq, hinfDist_Zeq]
      have hf1 : (F x z 1).ofLp 0 - x.ofForm 0 = (1 / 2 : ℝ) * (z.ofLp 0 - x.ofForm 0) := by
        dsimp only [F]; simp only [Matrix.cons_val_zero]; ring
      have hf2 : (F x z (-1)).ofLp 0 - x.ofForm 0 = (1 / 4 : ℝ) * (z.ofLp 0 - x.ofForm 0) := by
        dsimp only [F]; simp only [Matrix.cons_val_zero]; ring
      rw [hf1, hf2, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      linarith [abs_nonneg (z.ofLp 0 - x.ofForm 0)]
  have hRed : IsStochReducedOperator X Z D S Zeq R := fun x _ z _ hz ξ _ ↦ by
    change z.ofLp 0 = x.ofForm 0 at hz
    ext i
    fin_cases i <;> simp [R, S, hz]
    ring
  have hLip : StochInterconnectionLipschitz X Z D S R (1 / 4) (3 / 4) := by
    refine ⟨by norm_num, by norm_num, fun x _ z _ z' _ ξ _ ↦ ?_, fun x _ x' _ ξ hξ ↦ ?_⟩
    · refine nonneg_le_of_sq_le_sq_stoch (mul_nonneg (by norm_num) (norm_nonneg _)) ?_
      have hsub0 : (S x z ξ - S x z' ξ).ofForm 0 = (1 / 4 : ℝ) * (z.ofLp 0 - z'.ofLp 0) := by
        simp [S]; ring
      have hsub1 : (S x z ξ - S x z' ξ).ofForm 1 = 0 := by simp [S]
      rw [hnorm_slow_sq, hsub0, hsub1, mul_pow, mul_pow, hnorm_fast_sq (z - z')]
      simp only [PiLp.sub_apply]
      nlinarith [sq_nonneg (z.ofLp 0 - z'.ofLp 0), sq_nonneg (z.ofLp 1 - z'.ofLp 1)]
    · refine nonneg_le_of_sq_le_sq_stoch (mul_nonneg (by norm_num) (norm_nonneg _)) ?_
      have hR0 : (R x ξ - R x' ξ).ofForm 0 =
          (-(1 / 2 : ℝ) + (1 / 4 : ℝ) * ξ) * (x.ofForm 0 - x'.ofForm 0) := by
        simp [R]; ring
      have hR1 : (R x ξ - R x' ξ).ofForm 1 = 0 := by simp [R]
      have hcoef : (-(1 / 2 : ℝ) + (1 / 4 : ℝ) * ξ) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
        rcases hξ with rfl | rfl <;> norm_num
      rw [hnorm_slow_sq, hR0, hR1, mul_pow, mul_pow, hnorm_slow_sq (x - x'), ofForm_sub]
      simp only [Pi.sub_apply]
      have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (x.ofForm 0 - x'.ofForm 0))
      nlinarith [sq_nonneg (x.ofForm 1 - x'.ofForm 1)]
  let xEq₁ : WitnessStochSlow := ⟨![0, 0]⟩
  let xEq₂ : WitnessStochSlow := ⟨![0, 1]⟩
  have hxEq₁ : xEq₁ ∈ stochReducedFixedSet X D R :=
    ⟨⟨by simp [xEq₁], by simp [xEq₁]⟩, fun ξ _ ↦
      WithInnerForm.ext (funext <| Fin.forall_fin_two.mpr ⟨by simp [xEq₁, R], by simp [xEq₁, R]⟩)⟩
  have hxEq₂ : xEq₂ ∈ stochReducedFixedSet X D R :=
    ⟨⟨by simp [xEq₂], by simp [xEq₂]⟩, fun ξ _ ↦
      WithInnerForm.ext (funext <| Fin.forall_fin_two.mpr ⟨by simp [xEq₂, R], by simp [xEq₂, R]⟩)⟩
  have hxEq_ne : xEq₁ ≠ xEq₂ := fun heq ↦ by
    have h01 : (0 : ℝ) = 1 := congr_fun (congr_arg WithInnerForm.ofForm heq) 1
    norm_num at h01
  have hNotContr : ¬ ∃ (xStar : WitnessStochSlow) (cS : ℝ),
      StochReducedContractive X D R ν xStar cS := fun ⟨xStar, cS, hContr⟩ ↦
    not_stochReducedContractive_of_nontrivial_stochReducedFixedSet ν hxEq₁ hxEq₂ hxEq_ne xStar cS
      hContr
  have hR_cont : ∀ x : WitnessStochSlow, Continuous (R x) := fun x ↦ by
    have heq : R x = fun ξ : ℝ ↦
        toWithInnerForm B hB ![( -(1 / 2 : ℝ) + (1 / 4 : ℝ) * ξ) * x.ofForm 0, 0] := rfl
    rw [heq]
    refine htoForm_cont.comp (continuous_pi <| Fin.forall_fin_two.mpr ⟨?_, continuous_const⟩)
    simp only [Matrix.cons_val_zero]
    exact (continuous_const.add (continuous_const.mul continuous_id)).mul continuous_const
  have hSub : StochReducedAveragedSubregular X D R ν (1 / 2) (13 / 5) := by
    refine ⟨⟨xEq₁, hxEq₁⟩,
      isClosed_stochReducedFixedSet_of_lipschitz hX_closed hLip.norm_reduced_sub_le,
      by constructor <;> norm_num, by norm_num,
      fun x _ ↦ (hR_cont x).measurable, fun x _ x' _ ξ hξ ↦ ?_, fun x hx ↦ ?_⟩
    · rw [dist_eq_norm]
      refine nonneg_le_of_sq_le_sq_stoch (norm_nonneg _) ?_
      have hG0 : ((x + (1 / (1 / 2 : ℝ)) • R x ξ) -
          (x' + (1 / (1 / 2 : ℝ)) • R x' ξ)).ofForm 0 =
          ((1 / 2 : ℝ) * ξ) * (x.ofForm 0 - x'.ofForm 0) := by
        simp [R]; dsimp [Matrix.vecHead]; ring
      have hG1 : ((x + (1 / (1 / 2 : ℝ)) • R x ξ) -
          (x' + (1 / (1 / 2 : ℝ)) • R x' ξ)).ofForm 1 = x.ofForm 1 - x'.ofForm 1 := by
        simp [R]; dsimp [Matrix.vecHead, Matrix.vecTail]
      have hξ_sq : ((1 / 2 : ℝ) * ξ) ^ 2 = 1 / 4 := by
        rcases hξ with rfl | rfl <;> norm_num
      rw [hnorm_slow_sq, hG0, hG1, mul_pow, hξ_sq, hnorm_slow_sq (x - x'), ofForm_sub]
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (x.ofForm 0 - x'.ofForm 0), sq_nonneg (x.ofForm 1 - x'.ofForm 1)]
    · let proj : WitnessStochSlow := ⟨![0, x.ofForm 1]⟩
      have hproj_mem : proj ∈ stochReducedFixedSet X D R :=
        ⟨⟨le_rfl, hx.2⟩, fun ξ _ ↦
          WithInnerForm.ext (funext <| Fin.forall_fin_two.mpr
            ⟨by simp [proj, R], by simp [proj, R]⟩)⟩
      have hdist_proj : dist x proj = x.ofForm 0 := by
        rw [dist_eq_norm]
        have hsq : ‖x - proj‖ ^ 2 = x.ofForm 0 ^ 2 := by
          rw [hnorm_slow_sq (x - proj), ofForm_sub]
          simp [proj]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hx.1]
      have hnorm_R1 : ‖R x 1‖ = (1 / 4 : ℝ) * x.ofForm 0 := by
        have hsq : ‖R x 1‖ ^ 2 = ((1 / 4 : ℝ) * x.ofForm 0) ^ 2 := by
          rw [hnorm_slow_sq (R x 1)]
          simp [R]; ring
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (mul_nonneg (by norm_num) hx.1)]
      have hnorm_Rm1 : ‖R x (-1)‖ = (3 / 4 : ℝ) * x.ofForm 0 := by
        have hsq : ‖R x (-1)‖ ^ 2 = ((3 / 4 : ℝ) * x.ofForm 0) ^ 2 := by
          rw [hnorm_slow_sq (R x (-1))]
          simp [R]; ring
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (mul_nonneg (by norm_num) hx.1)]
      have hint_val : (∫ ξ, ‖R x ξ‖ ∂ν) = (1 / 2 : ℝ) * x.ofForm 0 := by
        dsimp [ν]
        rw [integral_witnessRadLaw, hnorm_R1, hnorm_Rm1]
        ring
      calc Metric.infDist x (stochReducedFixedSet X D R)
          ≤ dist x proj := Metric.infDist_le_dist_of_mem hproj_mem
        _ = x.ofForm 0 := hdist_proj
        _ ≤ (13 / 5 : ℝ) * ((1 / 2 : ℝ) * x.ofForm 0) := by linarith [hx.1]
        _ = (13 / 5 : ℝ) * ∫ ξ, ‖R x ξ‖ ∂ν := by rw [hint_val]
  have hS_cont :
      Continuous (fun p : WitnessStochSlow × WitnessStochFast × ℝ ↦ S p.1 p.2.1 p.2.2) := by
    have heq : (fun p : WitnessStochSlow × WitnessStochFast × ℝ ↦ S p.1 p.2.1 p.2.2) =
        fun p ↦ toWithInnerForm B hB
          ![(-(3 / 4 : ℝ) + (1 / 4 : ℝ) * p.2.2) * p.1.ofForm 0 +
            (1 / 4 : ℝ) * p.2.1.ofLp 0, 0] :=
      rfl
    rw [heq]
    refine htoForm_cont.comp (continuous_pi <| Fin.forall_fin_two.mpr ⟨?_, continuous_const⟩)
    simp only [Matrix.cons_val_zero]
    have hx0_c : Continuous (fun p : WitnessStochSlow × WitnessStochFast × ℝ ↦ p.1.ofForm 0) :=
      (continuous_apply 0).comp (hofForm_cont.comp continuous_fst)
    have hz0_c : Continuous (fun p : WitnessStochSlow × WitnessStochFast × ℝ ↦ p.2.1.ofLp 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp (continuous_fst.comp continuous_snd)
    have hξ_c : Continuous (fun p : WitnessStochSlow × WitnessStochFast × ℝ ↦ p.2.2) :=
      continuous_snd.comp continuous_snd
    exact ((continuous_const.add (continuous_const.mul hξ_c)).mul hx0_c).add
      (continuous_const.mul hz0_c)
  have hF_cont :
      Continuous (fun p : WitnessStochSlow × WitnessStochFast × ℝ ↦ F p.1 p.2.1 p.2.2) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi <| Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [Matrix.cons_val_zero]
      have hx0_c : Continuous (fun p : WitnessStochSlow × WitnessStochFast × ℝ ↦ p.1.ofForm 0) :=
        (continuous_apply 0).comp (hofForm_cont.comp continuous_fst)
      have hz0_c : Continuous (fun p : WitnessStochSlow × WitnessStochFast × ℝ ↦ p.2.1.ofLp 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp (continuous_fst.comp continuous_snd)
      have hξ_c : Continuous (fun p : WitnessStochSlow × WitnessStochFast × ℝ ↦ p.2.2) :=
        continuous_snd.comp continuous_snd
      exact hx0_c.add (((continuous_const.add hξ_c).div_const 8).mul (hz0_c.sub hx0_c))
    · simp only [Matrix.cons_val_one]
      exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
        (continuous_fst.comp continuous_snd)
  have hS_meas : Measurable (fun p : WitnessStochSlow × WitnessStochFast × ℝ ↦ S p.1 p.2.1 p.2.2) :=
    hS_cont.measurable
  have hF_meas : Measurable (fun p : WitnessStochSlow × WitnessStochFast × ℝ ↦ F p.1 p.2.1 p.2.2) :=
    hF_cont.measurable
  have hcS_val : stochAveragedContractionMargin (1 / 2) (13 / 5) = 1 / 13 := by
    rw [stochAveragedContractionMargin_def]
    have hrad : (1 : ℝ) - (1 - 1 / 2) / ((1 / 2) * (13 / 5) ^ 2) = (12 / 13) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12 / 13)]
    norm_num
  have hδ_mem : (1 / 10 : ℝ) ∈
      Ioo 0 (min (timescaleBound (stochAveragedContractionMargin (1 / 2) (13 / 5))
        (1 / 2) 1 (1 / 4) (3 / 4)) 1) := by
    rw [hcS_val, timescaleBound_def]
    constructor <;> norm_num
  have hXne : X.Nonempty := ⟨0, le_rfl, le_rfl⟩
  have hX_ne_univ : X ≠ univ := fun huniv ↦ by
    have hneg : (0 : ℝ) ≤ -1 := ((huniv ▸ trivial : (⟨![-1, 0]⟩ : WitnessStochSlow) ∈ X)).1
    norm_num at hneg
  have hZne : Z.Nonempty := ⟨0, by simp [Z]⟩
  have hZ_ne_univ : Z ≠ univ := fun huniv ↦ by
    have hneg : (0 : ℝ) ≤ -1 :=
      (huniv ▸ trivial : (WithLp.toLp 2 ![-1, 0] : WitnessStochFast) ∈ Z)
    norm_num at hneg
  have hZeq_nonsingleton : ∀ x ∈ X, ∃ z₁ ∈ Zeq x, ∃ z₂ ∈ Zeq x, z₁ ≠ z₂ := fun x _ ↦
    ⟨WithLp.toLp 2 ![x.ofForm 0, 0], rfl, WithLp.toLp 2 ![x.ofForm 0, 1], rfl, fun heq ↦ by
      have h01 : (0 : ℝ) = 1 := congr_fun (congr_arg WithLp.ofLp heq) 1
      norm_num at h01⟩
  have hS_rand : ∃ x ∈ X, ∃ z ∈ Z, S x z 1 ≠ S x z (-1) := by
    refine ⟨⟨![1, 0]⟩, ⟨by norm_num, by norm_num⟩, WithLp.toLp 2 ![0, 0], by simp [Z], fun heq ↦ ?_⟩
    have h0 := congr_fun (congr_arg WithInnerForm.ofForm heq) 0
    simp [S] at h0
    norm_num at h0
  have hF_rand : ∃ x ∈ X, ∃ z ∈ Z, F x z 1 ≠ F x z (-1) := by
    refine ⟨0, ⟨le_rfl, le_rfl⟩, WithLp.toLp 2 ![1, 0], by simp [Z], fun heq ↦ ?_⟩
    have h0 := congr_fun (congr_arg WithLp.ofLp heq) 0
    simp [F] at h0
    norm_num at h0
  obtain ⟨C, hC, ρ, hρ, hrate⟩ :=
    stochastic_averaged_timescale_separation hr₀_iid hr₀_mem hD_meas hInv hFix hPara hRed hLip
      hSub hS_meas hF_meas hδ_mem
  have has_conv : ∀ ⦃x₀ : WitnessStochSlow⦄, x₀ ∈ X → ∀ ⦃z₀ : WitnessStochFast⦄, z₀ ∈ Z →
      let traj := stochInterconnectedTrajectory (1 / 10) S F r₀ x₀ z₀
      let Xeq := stochReducedFixedSet X D R
      ∀ᵐ ω ∂P₀, Tendsto (fun t ↦
        ‖WithLp.toLp 2
          ![Metric.infDist (traj t ω).1 Xeq,
            Metric.infDist (traj t ω).2 (Zeq (traj t ω).1)]‖) atTop (𝓝 0) :=
    fun _ hx₀ _ hz₀ ↦
      (stochastic_averaged_almost_sure_convergence hr₀_iid hr₀_mem hD_meas hInv hFix hPara hRed
        hLip hSub hS_meas hF_meas hδ_mem hx₀ hz₀).2.2
  exact ⟨Ω₀, WitnessStochSlow, WitnessStochFast, inferInstance, P₀, inferInstance,
    inferInstance, inferInstance, inferInstance, mSlow, hBorelSlow,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    r₀, ν, inferInstance, D, X, Z, S, F, Zeq, R,
    1, 1 / 2, 1 / 4, 3 / 4, 1 / 2, 13 / 5, 1 / 10,
    hXne, hX_ne_univ, hZne, hZ_ne_univ, hZeq_nonsingleton,
    ⟨xEq₁, hxEq₁, xEq₂, hxEq₂, hxEq_ne⟩, hNotContr, hS_rand, hF_rand,
    hr₀_iid, hr₀_mem, hD_meas, hInv, hFix, hPara, hRed, hLip, hSub,
    hS_meas, hF_meas, hδ_mem,
    ⟨C, hC, ρ, hρ, fun x₀ hx₀ z₀ hz₀ t ↦ (hrate hx₀ hz₀ t).2.2⟩, has_conv⟩

end Witness

end Papers.arxiv_2608_02443
