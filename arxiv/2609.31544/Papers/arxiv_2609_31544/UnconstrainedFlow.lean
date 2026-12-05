module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyuan Ye, Xue-Xin Wei, "A Flow Matching
   Framework for Neural Representational Dissimilarity", arXiv:2609.31544 (v1),
   https://arxiv.org/abs/2609.31544v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Papers.arxiv_2609_31544.Defs
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic

import PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource
import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Unconstrained Flow-Matching Optimality and Endpoint Transport

This module formalizes unconstrained flow-matching population optimality, conditional-expectation
barycentric velocity existence, continuity-equation solving, endpoint pushforward recovery
$q_c^{\mathrm{uncon}} = p_c$, and induced exact Jeffreys representational dissimilarity from
Zeyuan Ye and Xue-Xin Wei, *A Flow Matching Framework for Neural Representational Dissimilarity*
(`arXiv:2609.31544v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_31544.IsMeasurableL2Vel`: jointly measurable velocity fields whose pullback
  along `interpPath` is square-integrable over $(0, 1) \times (\rho_0 \otimes p_c)$.
- `Papers.arxiv_2609_31544.exists_barycentric_isContinuityEquation_condFmLoss`,
  `Papers.arxiv_2609_31544.isContinuityEquation_of_condFmLoss_le`: conditional-expectation
  barycentric velocity solving `TauCeti.IsContinuityEquation` for `interpLaw`, $L^2$ Pythagorean
  decomposition of `condFmLoss`, and continuity-equation property of any $L^2$ minimizer.
- `Papers.arxiv_2609_31544.interpFiniteMeasure`,
  `Papers.arxiv_2609_31544.continuous_finiteMeasure_interpLaw`: narrow continuity of the
  marginal probability path `interpLaw`.
- `Papers.arxiv_2609_31544.unconstrainedFlowMap`,
  `Papers.arxiv_2609_31544.unconstrainedEndpointLaw`,
  `Papers.arxiv_2609_31544.unconstrainedEndpointLaw_eq_of_condFmLoss_le`,
  `Papers.arxiv_2609_31544.unconstrainedEndpointLaw_eq_and_flowJeffreys`: ODE flow map,
  endpoint recovery $q_c^{\mathrm{uncon}} = p_c$, and exact Jeffreys representational distance.

## Source correspondence

- `representational_flow_matching_arxiv.tex`:
  - Appendix A: unconstrained flow-matching population
    optimality, endpoint recovery $q_c^{\mathrm{uncon}} = p_c$, and induced Jeffreys divergence
    $D_{\mathrm{uncon}}(a, b) = D_{\mathrm{J}}(p_a, p_b)$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_31544

open Filter Function InformationTheory MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Unconstrained Flow-Matching Optimality and Endpoint Transport -/

section UnconstrainedFlow

private lemma isProbabilityMeasure_restrict_Ioo_zero_one :
    IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Ioo]⟩

private lemma continuous_interpPath_slice {ι : Type*} [Finite ι] (α β : ℝ → ℝ) (t : ℝ) :
    Continuous (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ interpPath α β z.1 z.2 t) := by
  have := Fintype.ofFinite ι
  have heq : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ interpPath α β z.1 z.2 t) =
      fun z ↦ α t • z.1 + β t • z.2 := funext fun z ↦ interpPath_apply α β z.1 z.2 t
  rw [heq]
  exact ((continuous_const (y := α t)).smul continuous_fst).add
    ((continuous_const (y := β t)).smul continuous_snd)

variable {ι : Type*} [Fintype ι]

private abbrev TimePair (ι : Type*) := ℝ × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)

/-- Predicate for a jointly measurable velocity field `v` whose pullback along `interpPath` belongs
to $L^2((0, 1) \times (\rho_0 \otimes p_c))$. -/
def IsMeasurableL2Vel (ρ₀ p_c : Measure (EuclideanSpace ℝ ι)) (α β : ℝ → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : Prop :=
  Measurable (uncurry v) ∧
    MemLp (fun q : ℝ × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
      v q.1 (interpPath α β q.2.1 q.2.2 q.1)) 2
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (ρ₀.prod p_c))

lemma isMeasurableL2Vel_def (ρ₀ p_c : Measure (EuclideanSpace ℝ ι)) (α β : ℝ → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IsMeasurableL2Vel ρ₀ p_c α β v =
      (Measurable (uncurry v) ∧
        MemLp (fun q : ℝ × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
          v q.1 (interpPath α β q.2.1 q.2.2 q.1)) 2
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (ρ₀.prod p_c))) := by rfl

@[simp, grind =]
theorem isMeasurableL2Vel_iff {ρ₀ p_c : Measure (EuclideanSpace ℝ ι)} {α β : ℝ → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsMeasurableL2Vel ρ₀ p_c α β v ↔
      Measurable (uncurry v) ∧
        MemLp (fun q : ℝ × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
          v q.1 (interpPath α β q.2.1 q.2.2 q.1)) 2
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (ρ₀.prod p_c)) := by rfl

private lemma memLp_smul_time {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {f : Ω₀ → EuclideanSpace ℝ ι}
    (hf : MemLp f 2 P) {c : ℝ → ℝ} (hc : Continuous c) :
    MemLp (fun q : ℝ × Ω₀ ↦ c q.1 • f q.2) 2 ((volume.restrict (Ioo (0 : ℝ) 1)).prod P) := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isProbabilityMeasure_restrict_Ioo_zero_one
  set μt := volume.restrict (Ioo (0 : ℝ) 1)
  have hf_prod : MemLp (fun q : ℝ × Ω₀ ↦ f q.2) 2 (μt.prod P) :=
    hf.comp_measurePreserving measurePreserving_snd
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  have hae : ∀ᵐ q ∂(μt.prod P), q.1 ∈ Icc (0 : ℝ) 1 :=
    (measurePreserving_fst (μ := μt) (ν := P)).quasiMeasurePreserving.ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩)
  refine MemLp.mono' (hf_prod.norm.const_mul M)
    ((hc.measurable.comp measurable_fst).aestronglyMeasurable.smul
      hf_prod.aestronglyMeasurable) ?_
  filter_upwards [hae] with q hq
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hM q.1 hq) (norm_nonneg _)

private lemma memLp_linear_comb_prod {ρ₀ p_c : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure p_c]
    (hρ₀ : MemLp id 2 ρ₀) (hp_c : MemLp id 2 p_c)
    {c₁ c₂ : ℝ → ℝ} (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) :
    MemLp (fun q : TimePair ι ↦ c₁ q.1 • q.2.1 + c₂ q.1 • q.2.2) 2
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (ρ₀.prod p_c)) :=
  (memLp_smul_time (hρ₀.comp_measurePreserving measurePreserving_fst) hc₁).add
    (memLp_smul_time (hp_c.comp_measurePreserving measurePreserving_snd) hc₂)

/-- Every jointly continuous velocity field that is uniformly spatially Lipschitz on $[0, 1]$
satisfies `IsMeasurableL2Vel` whenever $\rho_0$ and $p_c$ are probability laws with finite second
moments. -/
theorem isMeasurableL2Vel_of_continuous_lipschitzOn
    {ρ₀ p_c : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure p_c]
    (hρ₀ : MemLp id 2 ρ₀) (hp_c : MemLp id 2 p_c) {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hv_cont : Continuous (uncurry v))
    (hv_lip : ∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith L (v t)) :
    IsMeasurableL2Vel ρ₀ p_c α β v := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isProbabilityMeasure_restrict_Ioo_zero_one
  rcases hv_lip with ⟨L, hL⟩
  refine ⟨hv_cont.measurable, ?_⟩
  set μt := volume.restrict (Ioo (0 : ℝ) 1)
  set P := ρ₀.prod p_c
  have hpath_lp : MemLp (fun q : TimePair ι ↦ interpPath α β q.2.1 q.2.2 q.1) 2 (μt.prod P) := by
    simp_rw [interpPath_apply]
    exact memLp_linear_comb_prod hρ₀ hp_c hsched.continuous_left hsched.continuous_right
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hv_cont.comp (continuous_id.prodMk
      (continuous_const (y := (0 : EuclideanSpace ℝ ι))))).continuousOn
  have hae : ∀ᵐ q ∂(μt.prod P), q.1 ∈ Icc (0 : ℝ) 1 :=
    (measurePreserving_fst (μ := μt) (ν := P)).quasiMeasurePreserving.ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩)
  have hcont_pull : Continuous (fun q : TimePair ι ↦ v q.1 (interpPath α β q.2.1 q.2.2 q.1)) := by
    have hα := hsched.continuous_left; have hβ := hsched.continuous_right
    have hp_cont : Continuous (fun q : TimePair ι ↦ interpPath α β q.2.1 q.2.2 q.1) := by
      have heq : (fun q : TimePair ι ↦ interpPath α β q.2.1 q.2.2 q.1) =
          fun q ↦ α q.1 • q.2.1 + β q.1 • q.2.2 := funext fun q ↦ interpPath_apply _ _ _ _ _
      rw [heq]; fun_prop
    exact hv_cont.comp (continuous_fst.prodMk hp_cont)
  refine MemLp.mono' ((memLp_const M₀).add (hpath_lp.norm.const_mul (L : ℝ)))
    hcont_pull.aestronglyMeasurable ?_
  filter_upwards [hae] with q hq
  have h0 : ‖v q.1 0‖ ≤ M₀ := hM₀ q.1 hq
  have hsub : ‖v q.1 (interpPath α β q.2.1 q.2.2 q.1) - v q.1 0‖ ≤
      L * ‖interpPath α β q.2.1 q.2.2 q.1‖ := by
    simpa [dist_eq_norm] using (hL q.1 hq).dist_le_mul (interpPath α β q.2.1 q.2.2 q.1) 0
  simp only [Pi.add_apply]
  linarith [norm_sub_norm_le (v q.1 (interpPath α β q.2.1 q.2.2 q.1)) (v q.1 0)]

private lemma condFmLoss_eq_integral_prod
    {ρ₀ p_c : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure p_c]
    (hρ₀ : MemLp id 2 ρ₀) (hp_c : MemLp id 2 p_c) {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hv : IsMeasurableL2Vel ρ₀ p_c α β v) :
    condFmLoss ρ₀ p_c α β v =
      ∫ q, ‖v q.1 (interpPath α β q.2.1 q.2.2 q.1) - interpVel α β q.2.1 q.2.2 q.1‖ ^ 2
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (ρ₀.prod p_c)) := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isProbabilityMeasure_restrict_Ioo_zero_one
  have hW : MemLp (fun q : TimePair ι ↦ interpVel α β q.2.1 q.2.2 q.1) 2
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (ρ₀.prod p_c)) := by
    simp_rw [interpVel_apply]
    exact memLp_linear_comb_prod hρ₀ hp_c hsched.continuous_deriv_left hsched.continuous_deriv_right
  have hint : Integrable (fun q : TimePair ι ↦
      ‖v q.1 (interpPath α β q.2.1 q.2.2 q.1) - interpVel α β q.2.1 q.2.2 q.1‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (ρ₀.prod p_c)) :=
    (hv.2.sub hW).integrable_norm_pow two_ne_zero
  rw [condFmLoss_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_prod _ hint]

private lemma integral_inner_sub_condExp_eq_zero
    {Ω₀ : Type*} {m : MeasurableSpace Ω₀} [m₀ : MeasurableSpace Ω₀] (hm : m ≤ m₀)
    {ν : Measure Ω₀} [IsFiniteMeasure ν] {Z W U : Ω₀ → EuclideanSpace ℝ ι}
    (hZ_meas : StronglyMeasurable[m] Z) (hZ_lp : MemLp Z 2 ν)
    (hW_lp : MemLp W 2 ν) (hU : U = ν[W | m]) :
    ∫ q, ⟪Z q, U q - W q⟫ ∂ν = 0 := by
  have : @IsFiniteMeasure Ω₀ m (ν.trim hm) := isFiniteMeasure_trim hm
  have hU_lp : MemLp U 2 ν := hU ▸ hW_lp.condExp one_le_two
  have hcoord : ∀ i : ι, Integrable (fun q ↦ Z q i * (U q i - W q i)) ν ∧
      ∫ q, Z q i * (U q i - W q i) ∂ν = 0 := fun i ↦ by
    let proj : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
    have hZi_lp : MemLp (fun q ↦ Z q i) 2 ν := proj.lipschitzWith.comp_memLp proj.map_zero hZ_lp
    have hWi_lp : MemLp (fun q ↦ W q i) 2 ν := proj.lipschitzWith.comp_memLp proj.map_zero hW_lp
    have hUi_lp : MemLp (fun q ↦ U q i) 2 ν := proj.lipschitzWith.comp_memLp proj.map_zero hU_lp
    have hZW_int : Integrable (fun q ↦ Z q i * W q i) ν := hZi_lp.integrable_mul hWi_lp
    have hZU_int : Integrable (fun q ↦ Z q i * U q i) ν := hZi_lp.integrable_mul hUi_lp
    refine ⟨(hZU_int.sub hZW_int).congr (.of_forall fun q ↦ by dsimp; ring), ?_⟩
    have hcomm : (fun q ↦ U q i) =ᵐ[ν] ν[fun q ↦ W q i | m] :=
      hU ▸ proj.comp_condExp_comm (hW_lp.integrable one_le_two)
    have hpull : ν[(fun q ↦ Z q i) * (fun q ↦ W q i) | m] =ᵐ[ν]
        (fun q ↦ Z q i) * ν[fun q ↦ W q i | m] :=
      condExp_mul_of_stronglyMeasurable_left
        (proj.continuous.comp_stronglyMeasurable hZ_meas) hZW_int (hWi_lp.integrable one_le_two)
    have heq_ae : (fun q ↦ Z q i * U q i) =ᵐ[ν] ν[(fun q ↦ Z q i) * (fun q ↦ W q i) | m] := by
      filter_upwards [hcomm, hpull] with q hq₁ hq₂
      change Z q i * U q i = _; rw [hq₂]; simp [hq₁]
    have hsplit : (fun q ↦ Z q i * (U q i - W q i)) =
        fun q ↦ Z q i * U q i - Z q i * W q i := funext fun _ ↦ by ring
    rw [hsplit, integral_sub hZU_int hZW_int, integral_congr_ae heq_ae, integral_condExp hm]
    exact sub_self _
  have hinner : (fun q ↦ ⟪Z q, U q - W q⟫) = fun q ↦ ∑ i : ι, Z q i * (U q i - W q i) := by
    ext q; simp [PiLp.inner_apply, mul_comm]
  rw [hinner, MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).1]
  exact Finset.sum_eq_zero fun i _ ↦ (hcoord i).2

/-- **Barycentric velocity existence and $L^2$ Pythagorean decomposition of `condFmLoss`.**
For probability measures $\rho_0$ and $p_c$ with finite second moments and an interpolation
schedule $(\alpha_t, \beta_t)$, there exists a jointly measurable $L^2$ velocity field $v^\star$
solving the continuity equation for `interpLaw ρ₀ p_c α β` on $(0, 1)$ such that for every jointly
measurable $L^2$ velocity field $v$,
$$\mathcal{L}_{\mathrm{FM}, c}(v) = \mathcal{L}_{\mathrm{FM}, c}(v^\star)
  + \int_0^1 \int \|v(t, x) - v^\star(t, x)\|^2 \, dp_{c, t}(x) \, dt.$$ -/
theorem exists_barycentric_isContinuityEquation_condFmLoss
    {ρ₀ p_c : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure p_c]
    (hρ₀ : MemLp id 2 ρ₀) (hp_c : MemLp id 2 p_c) {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β) :
    ∃ v_star : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
      IsMeasurableL2Vel ρ₀ p_c α β v_star ∧
      TauCeti.IsContinuityEquation (interpLaw ρ₀ p_c α β) v_star 0 1 ∧
      ∀ v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
        IsMeasurableL2Vel ρ₀ p_c α β v →
        condFmLoss ρ₀ p_c α β v = condFmLoss ρ₀ p_c α β v_star +
          ∫ t in (0 : ℝ)..1,
            ∫ x, ‖v t x - v_star t x‖ ^ 2 ∂(interpLaw ρ₀ p_c α β t) := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isProbabilityMeasure_restrict_Ioo_zero_one
  set P := ρ₀.prod p_c
  set μt := volume.restrict (Ioo (0 : ℝ) 1)
  set ν := μt.prod P
  let γ : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) → ℝ → EuclideanSpace ℝ ι :=
    fun z t ↦ interpPath α β z.1 z.2 t
  let V : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) → ℝ → EuclideanSpace ℝ ι :=
    fun z t ↦ interpVel α β z.1 z.2 t
  have hα_cont := hsched.continuous_left; have hβ_cont := hsched.continuous_right
  have hdα_cont := hsched.continuous_deriv_left; have hdβ_cont := hsched.continuous_deriv_right
  have hγ_meas : Measurable (uncurry γ) := by
    refine Continuous.measurable ?_
    have heq : uncurry γ = fun p ↦ α p.2 • p.1.1 + β p.2 • p.1.2 := by
      ext p i; simp [uncurry, γ, interpPath_apply]
    rw [heq]; fun_prop
  have hV_meas : Measurable (uncurry V) := by
    refine Continuous.measurable ?_
    have heq : uncurry V = fun p ↦ deriv α p.2 • p.1.1 + deriv β p.2 • p.1.2 := by
      ext p i; simp [uncurry, V, interpVel_apply]
    rw [heq]; fun_prop
  have hac : ∀ᵐ z ∂P, AbsolutelyContinuousOnInterval (γ z) 0 1 := .of_forall fun z ↦ by
    have hcd : ContDiff ℝ 1 (γ z) := by
      simp_rw [γ, interpPath_apply]
      exact (hsched.contDiff_left.smul contDiff_const).add
        (hsched.contDiff_right.smul contDiff_const)
    exact hcd.contDiffOn.absolutelyContinuousOnInterval
  have hderiv : ∀ᵐ z ∂P, ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt (γ z) (V z t) t :=
    .of_forall fun z ↦ .of_forall fun t _ ↦ by
      simp only [γ, V, interpPath_apply, interpVel_apply]
      exact (((hsched.contDiff_left.differentiable one_ne_zero t).hasDerivAt).smul_const z.1).add
        (((hsched.contDiff_right.differentiable one_ne_zero t).hasDerivAt).smul_const z.2)
  let W : ℝ × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι := fun q ↦ V q.2 q.1
  have hW_lp : MemLp W 2 ν := by
    simp_rw [W, V, interpVel_apply]; exact memLp_linear_comb_prod hρ₀ hp_c hdα_cont hdβ_cont
  have hint_len : ∫⁻ z, (∫⁻ t in Ioo (0 : ℝ) 1, ‖V z t‖ₑ) ∂P < ∞ := by
    have hfin : ∫⁻ q, ‖W q‖ₑ ∂(μt.prod P) < ∞ := (hW_lp.integrable one_le_two).2
    have hW_meas : Measurable W := hV_meas.comp measurable_swap
    rwa [lintegral_prod _ hW_meas.eNorm.aemeasurable,
      lintegral_lintegral_swap (f := fun t z ↦ ‖V z t‖ₑ) hW_meas.eNorm.aemeasurable] at hfin
  obtain ⟨v_star, hc_star, hcond, _⟩ :=
    TauCeti.exists_isContinuityEquation_map P hγ_meas hV_meas hac hderiv hint_len
  rw [show (fun t ↦ P.map (γ · t)) = interpLaw ρ₀ p_c α β from
    funext fun t ↦ (interpLaw_def ρ₀ p_c α β t).symm] at hc_star
  let G : ℝ × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) → ℝ × EuclideanSpace ℝ ι :=
    fun q ↦ (q.1, γ q.2 q.1)
  have hG_meas : Measurable G := measurable_fst.prodMk (hγ_meas.comp measurable_swap)
  have hv_star_lp : MemLp (fun q ↦ v_star q.1 (γ q.2 q.1)) 2 ν := hcond ▸ hW_lp.condExp one_le_two
  have hv_star_l2 : IsMeasurableL2Vel ρ₀ p_c α β v_star := ⟨hc_star.measurable_velocity, hv_star_lp⟩
  refine ⟨v_star, hv_star_l2, hc_star, fun v hv ↦ ?_⟩
  rw [condFmLoss_eq_integral_prod hρ₀ hp_c hsched hv,
    condFmLoss_eq_integral_prod hρ₀ hp_c hsched hv_star_l2]
  let Uv := fun q : ℝ × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦ v q.1 (γ q.2 q.1)
  let Us := fun q : ℝ × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦ v_star q.1 (γ q.2 q.1)
  have hZ_meas : StronglyMeasurable[MeasurableSpace.comap G inferInstance] (Uv - Us) :=
    ((hv.1.comp (Measurable.of_comap_le le_rfl)).sub
      (hc_star.measurable_velocity.comp (Measurable.of_comap_le le_rfl))).stronglyMeasurable
  have horth : ∫ q, ⟪Uv q - Us q, Us q - W q⟫ ∂ν = 0 :=
    integral_inner_sub_condExp_eq_zero hG_meas.comap_le hZ_meas (hv.2.sub hv_star_lp) hW_lp hcond
  have hdiff_int : Integrable (fun q ↦ ‖Uv q - Us q‖ ^ 2) ν :=
    (hv.2.sub hv_star_lp).integrable_norm_pow two_ne_zero
  have hbase_int : Integrable (fun q ↦ ‖Us q - W q‖ ^ 2) ν :=
    (hv_star_lp.sub hW_lp).integrable_norm_pow two_ne_zero
  have hcross_int : Integrable (fun q ↦ 2 * ⟪Uv q - Us q, Us q - W q⟫) ν := by
    have hcs : Integrable (fun q ↦ ‖Uv q - Us q‖ * ‖Us q - W q‖) ν :=
      (hv.2.sub hv_star_lp).norm.integrable_mul (hv_star_lp.sub hW_lp).norm
    refine (hcs.mono' ((hv.2.sub hv_star_lp).aestronglyMeasurable.inner
      (hv_star_lp.sub hW_lp).aestronglyMeasurable) (.of_forall fun q ↦ ?_)).const_mul 2
    simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm (Uv q - Us q) (Us q - W q)
  have h₁₂ : Integrable (fun q ↦ ‖Us q - W q‖ ^ 2 + 2 * ⟪Uv q - Us q, Us q - W q⟫) ν :=
    hbase_int.add hcross_int
  have hpyth : (fun q ↦ ‖Uv q - W q‖ ^ 2) =
      fun q ↦ (‖Us q - W q‖ ^ 2 + 2 * ⟪Uv q - Us q, Us q - W q⟫) + ‖Uv q - Us q‖ ^ 2 := by
    ext q; rw [show Uv q - W q = (Uv q - Us q) + (Us q - W q) by abel, norm_add_sq_real]; ring
  change ∫ q, ‖Uv q - W q‖ ^ 2 ∂ν = (∫ q, ‖Us q - W q‖ ^ 2 ∂ν) + _
  rw [hpyth, integral_add h₁₂ hdiff_int, integral_add hbase_int hcross_int, integral_const_mul,
    horth, mul_zero, add_zero, integral_prod _ hdiff_int,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine congrArg _ (integral_congr_ae (.of_forall fun t ↦ ?_))
  dsimp only; rw [interpLaw_def]
  exact (integral_map (hγ_meas.comp measurable_prodMk_right).aemeasurable
    ((((hv.1.comp measurable_prodMk_left).sub
      (hc_star.measurable_velocity.comp measurable_prodMk_left)).norm.pow_const
        2).aestronglyMeasurable)).symm

/-- Every jointly measurable $L^2$ velocity field minimizing `condFmLoss` solves the continuity
equation for `interpLaw ρ₀ p_c α β` on $(0, 1)$. -/
theorem isContinuityEquation_of_condFmLoss_le
    {ρ₀ p_c : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure p_c]
    (hρ₀ : MemLp id 2 ρ₀) (hp_c : MemLp id 2 p_c) {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hv : IsMeasurableL2Vel ρ₀ p_c α β v)
    (hmin : ∀ w, IsMeasurableL2Vel ρ₀ p_c α β w →
      condFmLoss ρ₀ p_c α β v ≤ condFmLoss ρ₀ p_c α β w) :
    TauCeti.IsContinuityEquation (interpLaw ρ₀ p_c α β) v 0 1 := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isProbabilityMeasure_restrict_Ioo_zero_one
  obtain ⟨v_star, hv_star, hc_star, hpyth⟩ :=
    exists_barycentric_isContinuityEquation_condFmLoss hρ₀ hp_c hsched
  have hle := hmin v_star hv_star
  have heq := hpyth v hv
  set μt := volume.restrict (Ioo (0 : ℝ) 1)
  have hdiff_int : Integrable (fun q : TimePair ι ↦
      ‖v q.1 (interpPath α β q.2.1 q.2.2 q.1) -
        v_star q.1 (interpPath α β q.2.1 q.2.2 q.1)‖ ^ 2) (μt.prod (ρ₀.prod p_c)) :=
    (hv.2.sub hv_star.2).integrable_norm_pow two_ne_zero
  have hγt (t : ℝ) : Measurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      interpPath α β z.1 z.2 t) :=
    (continuous_interpPath_slice α β t).measurable
  have hvt (t : ℝ) : Measurable (fun x ↦ ‖v t x - v_star t x‖ ^ 2) :=
    (((hv.1.comp measurable_prodMk_left).sub
      (hv_star.1.comp measurable_prodMk_left)).norm.pow_const 2)
  have hg_int : Integrable (fun t ↦ ∫ x, ‖v t x - v_star t x‖ ^ 2 ∂(interpLaw ρ₀ p_c α β t)) μt :=
    hdiff_int.integral_prod_left.congr (.of_forall fun t ↦ by
      dsimp only; rw [interpLaw_def]
      exact (integral_map (hγt t).aemeasurable (hvt t).aestronglyMeasurable).symm)
  have hg_nonpos : ∫ t, (∫ x, ‖v t x - v_star t x‖ ^ 2 ∂(interpLaw ρ₀ p_c α β t)) ∂μt ≤ 0 := by
    have h1 : ∫ t in (0 : ℝ)..1,
        ∫ x, ‖v t x - v_star t x‖ ^ 2 ∂(interpLaw ρ₀ p_c α β t) ≤ 0 := by linarith
    rwa [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h1
  have hg_nonneg : 0 ≤ᶠ[ae μt] fun t ↦
      ∫ x, ‖v t x - v_star t x‖ ^ 2 ∂(interpLaw ρ₀ p_c α β t) :=
    .of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hg_eq_zero := (integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mp
    (le_antisymm hg_nonpos (integral_nonneg_of_ae hg_nonneg))
  refine hc_star.congr hv.1 ?_
  rw [← ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hg_eq_zero, hdiff_int.prod_right_ae] with t ht0 ht_int
  have ht_map_int : Integrable (fun x ↦ ‖v t x - v_star t x‖ ^ 2) (interpLaw ρ₀ p_c α β t) := by
    rw [interpLaw_def]
    exact (integrable_map_measure (hvt t).aestronglyMeasurable (hγt t).aemeasurable).mpr ht_int
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) ht_map_int).mp ht0]
    with x hx
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))).symm

/-- Finite-measure wrapper for `interpLaw ρ₀ p_c α β t` when $\rho_0$ and $p_c$ are probability
measures and $(\alpha_t, \beta_t)$ is an interpolation schedule. -/
def interpFiniteMeasure (ρ₀ p_c : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure p_c] {α β : ℝ → ℝ}
    (_hsched : IsInterpSchedule α β) (t : ℝ) : FiniteMeasure (EuclideanSpace ℝ ι) :=
  ⟨interpLaw ρ₀ p_c α β t, ⟨by
    rw [interpLaw_def, Measure.map_apply
      (continuous_interpPath_slice α β t).measurable MeasurableSet.univ]
    simp⟩⟩

@[simp, grind =]
theorem coe_interpFiniteMeasure (ρ₀ p_c : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure p_c] {α β : ℝ → ℝ}
    (hsched : IsInterpSchedule α β) (t : ℝ) :
    (interpFiniteMeasure ρ₀ p_c hsched t : Measure (EuclideanSpace ℝ ι)) =
      interpLaw ρ₀ p_c α β t := by rfl

/-- Narrow continuity of the marginal probability path `interpFiniteMeasure ρ₀ p_c hsched` on
$\mathbb{R}$. -/
theorem continuous_finiteMeasure_interpLaw
    (ρ₀ p_c : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure p_c]
    {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β) :
    Continuous (interpFiniteMeasure ρ₀ p_c hsched) := by
  have hα := hsched.continuous_left; have hβ := hsched.continuous_right
  refine continuous_iff_continuousAt.2 fun t₀ ↦
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_
  simp_rw [coe_interpFiniteMeasure, interpLaw_def,
    show ∀ t : ℝ, ∫ x, f x ∂(ρ₀.prod p_c).map (fun z ↦ interpPath α β z.1 z.2 t) =
      ∫ z, f (interpPath α β z.1 z.2 t) ∂(ρ₀.prod p_c) from fun t ↦
      integral_map (continuous_interpPath_slice α β t).measurable.aemeasurable
        f.continuous.aestronglyMeasurable]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
    (.of_forall fun t ↦ (f.continuous.comp
      (continuous_interpPath_slice α β t)).aestronglyMeasurable)
    (.of_forall fun _ ↦ .of_forall fun _ ↦ f.norm_coe_le_norm _) (integrable_const _)
    (.of_forall fun z ↦ (f.continuous.comp ?_).continuousAt)
  have heq : interpPath α β z.1 z.2 = fun t ↦ α t • z.1 + β t • z.2 :=
    funext fun t ↦ interpPath_apply α β z.1 z.2 t
  rw [heq]; fun_prop

end UnconstrainedFlow

section ClampVel

private def clampVel {ι : Type*} (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  v (projIcc (0 : ℝ) 1 zero_le_one t) x

private lemma continuous_uncurry_clampVel {ι : Type*}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hv_cont : Continuous (uncurry v)) : Continuous (uncurry (clampVel v)) :=
  hv_cont.comp ((continuous_subtype_val.comp
    ((continuous_projIcc (h := zero_le_one)).comp continuous_fst)).prodMk continuous_snd)

private lemma lipschitzWith_clampVel {ι : Type*} [Fintype ι]
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {L : ℝ≥0} (hv_lip : ∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith L (v t)) (t : ℝ) :
    LipschitzWith L (clampVel v t) :=
  hv_lip (projIcc (0 : ℝ) 1 zero_le_one t) (projIcc (0 : ℝ) 1 zero_le_one t).2

private lemma exists_norm_clampVel_zero_le {ι : Type*} [Fintype ι]
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hv_cont : Continuous (uncurry v)) : ∃ M, ∀ t, ‖clampVel v t 0‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hv_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
  exact ⟨M, fun t ↦ hM (projIcc (0 : ℝ) 1 zero_le_one t) (projIcc (0 : ℝ) 1 zero_le_one t).2⟩

end ClampVel

section UnconstrainedEndpoint

variable {C ι : Type*} [Fintype ι]

/-- Global two-time ODE flow map associated to `v` clamped in time to $[0, 1]$, defined for any
jointly continuous velocity field uniformly spatially Lipschitz on $[0, 1]$. -/
def unconstrainedFlowMap (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hv_cont : Continuous (uncurry v))
    (hv_lip : ∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith L (v t))
    (s t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ODE.nonautonomousFlow (clampVel v) (continuous_uncurry_clampVel hv_cont)
    (lipschitzWith_clampVel hv_lip.choose_spec) (exists_norm_clampVel_zero_le hv_cont) s t x

@[simp, grind =]
theorem unconstrainedFlowMap_self (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hv_cont : Continuous (uncurry v))
    (hv_lip : ∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith L (v t))
    (s : ℝ) (x : EuclideanSpace ℝ ι) :
    unconstrainedFlowMap v hv_cont hv_lip s s x = x :=
  ODE.nonautonomousFlow_self _ _ _ _ s x

/-- Along $[0, 1]$, `unconstrainedFlowMap` solves the ODE $\partial_t \Phi_{s, t}(x) =
v(t, \Phi_{s, t}(x))$. -/
theorem hasDerivWithinAt_unconstrainedFlowMap (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hv_cont : Continuous (uncurry v))
    (hv_lip : ∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith L (v t))
    (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ ι) :
    HasDerivWithinAt (fun u ↦ unconstrainedFlowMap v hv_cont hv_lip s u x)
      (v t (unconstrainedFlowMap v hv_cont hv_lip s t x)) (Icc (0 : ℝ) 1) t := by
  have hd := ODE.hasDerivAt_nonautonomousFlow (clampVel v) (continuous_uncurry_clampVel hv_cont)
    (lipschitzWith_clampVel hv_lip.choose_spec) (exists_norm_clampVel_zero_le hv_cont) s t x
  have hclamp : clampVel v t (unconstrainedFlowMap v hv_cont hv_lip s t x) =
      v t (unconstrainedFlowMap v hv_cont hv_lip s t x) := by
    simp [clampVel, projIcc_of_mem zero_le_one ht]
  exact hclamp ▸ hd.hasDerivWithinAt

/-- Time-one endpoint pushforward law $q_c^{\mathrm{uncon}} = (\Phi_{0, 1}^{v_c})_\# \rho_0$
generated from source measure $\rho_0$ by `v`. -/
def unconstrainedEndpointLaw (ρ₀ : Measure (EuclideanSpace ℝ ι))
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hv_cont : Continuous (uncurry v))
    (hv_lip : ∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith L (v t)) :
    Measure (EuclideanSpace ℝ ι) :=
  ρ₀.map (unconstrainedFlowMap v hv_cont hv_lip 0 1)

lemma unconstrainedEndpointLaw_def (ρ₀ : Measure (EuclideanSpace ℝ ι))
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hv_cont : Continuous (uncurry v))
    (hv_lip : ∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith L (v t)) :
    unconstrainedEndpointLaw ρ₀ v hv_cont hv_lip =
      ρ₀.map (unconstrainedFlowMap v hv_cont hv_lip 0 1) := by rfl

/-- **Single-condition unconstrained flow-matching endpoint theorem.**
If `v` is jointly continuous, uniformly spatially Lipschitz on $[0, 1]$, and globally minimizes
`condFmLoss ρ₀ p_c α β` among jointly measurable $L^2$ velocity fields, then the time-one
pushforward law `unconstrainedEndpointLaw ρ₀ v hv_cont hv_lip` equals the target law $p_c$. -/
theorem unconstrainedEndpointLaw_eq_of_condFmLoss_le
    {ρ₀ p_c : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure p_c]
    (hρ₀ : MemLp id 2 ρ₀) (hp_c : MemLp id 2 p_c) {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hv_cont : Continuous (uncurry v))
    (hv_lip : ∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith L (v t))
    (hmin : ∀ w, IsMeasurableL2Vel ρ₀ p_c α β w →
      condFmLoss ρ₀ p_c α β v ≤ condFmLoss ρ₀ p_c α β w) :
    unconstrainedEndpointLaw ρ₀ v hv_cont hv_lip = p_c := by
  have hc_clamp : TauCeti.IsContinuityEquation (interpLaw ρ₀ p_c α β) (clampVel v) 0 1 :=
    (isContinuityEquation_of_condFmLoss_le hρ₀ hp_c hsched
      (isMeasurableL2Vel_of_continuous_lipschitzOn hρ₀ hp_c hsched hv_cont hv_lip) hmin).congr
      (continuous_uncurry_clampVel hv_cont).measurable
      (.of_forall fun t ht ↦ .of_forall fun x ↦ by
        simp [clampVel, projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩])
  have heq := MeasureTheory.eq_map_flow_of_isContinuityEquation
    (continuous_uncurry_clampVel hv_cont) (lipschitzWith_clampVel hv_lip.choose_spec)
    (Φ := unconstrainedFlowMap v hv_cont hv_lip)
    (fun s x ↦ unconstrainedFlowMap_self v hv_cont hv_lip s x)
    (fun s x τ ↦ ODE.hasDerivAt_nonautonomousFlow (clampVel v) (continuous_uncurry_clampVel hv_cont)
      (lipschitzWith_clampVel hv_lip.choose_spec) (exists_norm_clampVel_zero_le hv_cont) s τ x)
    (ν := interpFiniteMeasure ρ₀ p_c hsched) hc_clamp
    (continuous_finiteMeasure_interpLaw ρ₀ p_c hsched).continuousOn (right_mem_Icc.2 zero_le_one)
  simp only [coe_interpFiniteMeasure, interpLaw_one hsched, interpLaw_zero hsched] at heq
  exact heq.symm

/-- **Unconstrained Flow-Matching Correspondence Theorem.**
For a finite categorical condition space `C` with positive weights $\pi(\{c\}) > 0$, a shared
source probability law $\rho_0$ with finite second moment, target probability laws $(p_c)_{c \in C}$
with finite second moments, and an interpolation schedule $(\alpha_t, \beta_t)$, if a family of
continuous, spatially Lipschitz-on-$[0, 1]$ velocity fields $(v_c)_{c \in C}$ globally minimizes
the population objective `fmLoss π ρ₀ p α β` over jointly measurable $L^2$ velocity families, then
each fitted endpoint law equals $p_c$, and the induced representational dissimilarity equals the
exact Jeffreys divergence $D_{\mathrm{J}}(p_a, p_b)$ (both in `ℝ≥0∞` and in `ℝ`). -/
theorem unconstrainedEndpointLaw_eq_and_flowJeffreys
    [Finite C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {π : Measure C} [IsFiniteMeasure π] (hπ : ∀ c : C, 0 < π.real {c})
    {ρ₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ρ₀] (hρ₀ : MemLp id 2 ρ₀)
    {p : C → Measure (EuclideanSpace ℝ ι)} [∀ c, IsProbabilityMeasure (p c)]
    (hp : ∀ c, MemLp id 2 (p c)) {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    {v : C → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hv_cont : ∀ c, Continuous (uncurry (v c)))
    (hv_lip : ∀ c, ∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith L (v c t))
    (hmin : ∀ w : C → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
      (∀ c, IsMeasurableL2Vel ρ₀ (p c) α β (w c)) →
      fmLoss π ρ₀ p α β v ≤ fmLoss π ρ₀ p α β w) :
    (∀ c : C, unconstrainedEndpointLaw ρ₀ (v c) (hv_cont c) (hv_lip c) = p c) ∧
    (∀ a b : C,
      flowJeffreys (fun c ↦ unconstrainedEndpointLaw ρ₀ (v c) (hv_cont c) (hv_lip c)) a b =
        jeffreysDiv (p a) (p b)) ∧
    (∀ a b : C,
      flowJeffreysReal (fun c ↦ unconstrainedEndpointLaw ρ₀ (v c) (hv_cont c) (hv_lip c)) a b =
        (jeffreysDiv (p a) (p b)).toReal) := by
  have hv_l2 : ∀ c, IsMeasurableL2Vel ρ₀ (p c) α β (v c) := fun c ↦
    isMeasurableL2Vel_of_continuous_lipschitzOn hρ₀ (hp c) hsched (hv_cont c) (hv_lip c)
  have hcond := (fmLoss_le_iff_forall_cond hπ
    (S := fun c ↦ {w | IsMeasurableL2Vel ρ₀ (p c) α β w}) (fun _ w ↦ w) hv_l2).mp hmin
  have hq : ∀ c : C, unconstrainedEndpointLaw ρ₀ (v c) (hv_cont c) (hv_lip c) = p c := fun c ↦
    unconstrainedEndpointLaw_eq_of_condFmLoss_le hρ₀ (hp c) hsched (hv_cont c) (hv_lip c)
      (hcond c)
  exact ⟨hq, fun a b ↦ by rw [flowJeffreys_apply, hq a, hq b],
    fun a b ↦ by rw [flowJeffreysReal_apply, hq a, hq b]⟩

end UnconstrainedEndpoint

end Papers.arxiv_2609_31544
