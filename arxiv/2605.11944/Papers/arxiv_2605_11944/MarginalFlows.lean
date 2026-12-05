module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Debouchage, Xiaozhen Wang, Zhenjie
   Ren, Francois Buet-Golfouse, "Generative Transfer for Entropic Optimal Transport with Unknown
   Costs", arXiv:2605.11944, https://arxiv.org/abs/2605.11944. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.11944/README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Papers.arxiv_2605_11944.Assumptions

import PaperLib.Analysis.ODE.NagumoViability
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Marginal Flow Regularity, Liouville Pushforwards, and Forcing Estimates

This module formalizes in Lean with standard axioms the nonautonomous marginal flow maps, domain
bijections, Liouville Jacobian determinant identities, marginal density pushforwards, continuity
partial differential equations, uniform density and score bounds, spatial and temporal score
Lipschitz regularity, and forcing-term regularity for `arXiv:2605.11944`.

## Main declarations

- `Papers.«arxiv-2605.11944».flowU`, `Papers.«arxiv-2605.11944».flowV`,
  `Papers.«arxiv-2605.11944».contDiff_flowU`, `Papers.«arxiv-2605.11944».contDiff_flowV`,
  `Papers.«arxiv-2605.11944».flowU_mem`, `Papers.«arxiv-2605.11944».flowV_mem`,
  `Papers.«arxiv-2605.11944».bijOn_flowU`, `Papers.«arxiv-2605.11944».bijOn_flowV`.
- `Papers.«arxiv-2605.11944».det_fderiv_flowU_eq_exp_integral_divergence`,
  `Papers.«arxiv-2605.11944».det_fderiv_flowV_eq_exp_integral_divergence`,
  `Papers.«arxiv-2605.11944».logμDensity`, `Papers.«arxiv-2605.11944».μDensity`,
  `Papers.«arxiv-2605.11944».logνDensity`, `Papers.«arxiv-2605.11944».νDensity`,
  `Papers.«arxiv-2605.11944».μMeasure`, `Papers.«arxiv-2605.11944».νMeasure`,
  `Papers.«arxiv-2605.11944».μMeasure_eq_map_flowU`,
  `Papers.«arxiv-2605.11944».νMeasure_eq_map_flowV`,
  `Papers.«arxiv-2605.11944».μDensity_mass_one`, `Papers.«arxiv-2605.11944».νDensity_mass_one`.
- `Papers.«arxiv-2605.11944».forcingZeta`, `Papers.«arxiv-2605.11944».forcingEta`,
  `Papers.«arxiv-2605.11944».hasDerivWithinAt_logμDensity`,
  `Papers.«arxiv-2605.11944».hasDerivWithinAt_logνDensity`,
  `Papers.«arxiv-2605.11944».hasDerivWithinAt_μDensity`,
  `Papers.«arxiv-2605.11944».hasDerivWithinAt_νDensity`,
  `Papers.«arxiv-2605.11944».forcingZeta_eq_neg_divergence_div`,
  `Papers.«arxiv-2605.11944».forcingEta_eq_neg_divergence_div`.

Uniform marginal density/score bounds and temporal/spatial Lipschitz estimates built on these
identities live in `Papers.«arxiv-2605.11944».MarginalRegularity`.

## Source correspondence

- `main.tex`: Section 4.2 (`\eqref{eq:cont-eq-uv}`), Appendix C
  (`\label{app:reg_marginal_flows}`, `\eqref{eq:log_density_ode}`,
  `\eqref{eq:log_density_time_deriv}`), and Appendix D (`\eqref{eq:zeta-eta}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_11944

private abbrev stdBasisVec {d : ℕ} (i : Fin d) : Euclid d := EuclideanSpace.single i (1 : ℝ)

private lemma norm_stdBasisVec {d : ℕ} (i : Fin d) : ‖(stdBasisVec i : Euclid d)‖ = 1 := by
  simp [stdBasisVec, EuclideanSpace.single, PiLp.norm_single]

private lemma opNorm_clm_le_sum_single {d : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Euclid d →L[ℝ] E) :
    ‖L‖ ≤ ∑ i : Fin d, ‖L (stdBasisVec i)‖ := by
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  conv_lhs => rw [← b.sum_repr' v]
  rw [map_sum]; simp_rw [map_smul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [← Finset.mul_sum, mul_comm]))
  have hb_norm : |⟪b i, v⟫_ℝ| ≤ ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans_eq (by rw [b.orthonormal.1 i, one_mul])
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right hb_norm (norm_nonneg _)).trans_eq
    (by rw [EuclideanSpace.basisFun_apply])

private lemma continuous_clm_of_forall_apply {d : ℕ} {α E : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : α → Euclid d →L[ℝ] E}
    (h : ∀ i : Fin d, Continuous fun a ↦ L a (stdBasisVec i)) :
    Continuous L := by
  rw [continuous_iff_continuousAt]; intro a₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun a ↦ opNorm_clm_le_sum_single (L a - L a₀)) ?_
  have ht := tendsto_finsetSum Finset.univ fun i _ ↦
    tendsto_iff_norm_sub_tendsto_zero.mp ((h i).continuousAt (x := a₀))
  simpa only [Finset.sum_const_zero, sub_apply] using ht

/-! ### 1. Source/target symmetry swap helpers and nonautonomous flow maps -/

private lemma zero_mem_Icc01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one

private def velSymm {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) : MarginalVelocityFields Ω where
  u := vel.v; v := vel.u; C_uv := vel.C_uv; hC_uv_nonneg := vel.hC_uv_nonneg
  L_uv := vel.L_uv; hL_uv_nonneg := vel.hL_uv_nonneg; u_cont := vel.v_cont; v_cont := vel.u_cont
  u_contDiff := vel.v_contDiff; v_contDiff := vel.u_contDiff
  u_iterated_cont := vel.v_iterated_cont; v_iterated_cont := vel.u_iterated_cont
  global_spatial_bound := by
    obtain ⟨K, hK0, hb⟩ := vel.global_spatial_bound
    exact ⟨K, hK0, fun t ht ↦ ⟨fun x y ↦ ((hb t ht).1 x y).symm, fun x ↦
      let ⟨h1, h2, h3, h4⟩ := (hb t ht).2 x; ⟨h3, h4, h1, h2⟩⟩⟩
  c2_bound := fun t ht ↦ (add_comm _ _).trans_le (vel.c2_bound t ht)
  time_lip_c1 := fun t ht s hs ↦ (add_comm _ _).trans_le (vel.time_lip_c1 t ht s hs)
  u_tangent := vel.v_tangent; v_tangent := vel.u_tangent

private def refSymm {d : ℕ} {Ω : CompactStateSpace d}
    (ref : ReferenceCoupling Ω) : ReferenceCoupling Ω where
  π0Density z := ref.π0Density z.swap; μ0Density := ref.ν0Density; ν0Density := ref.μ0Density
  C_OT := ref.C_OT; hC_OT_nonneg := ref.hC_OT_nonneg; C_μν := ref.C_μν
  hC_μν_nonneg := ref.hC_μν_nonneg; π0_pos := fun x hx y hy ↦ ref.π0_pos y hy x hx
  π0_measurable := ref.π0_measurable.comp measurable_swap
  log_π0_bound_lip := by
    obtain ⟨L, hL0, hsup, hlip⟩ := ref.log_π0_bound_lip
    refine ⟨L, hL0, fun z hz ↦ hsup z.swap ⟨hz.2, hz.1⟩, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    simpa only [Prod.dist_eq, Prod.fst_swap, Prod.snd_swap, max_comm] using
      hlip z₁.swap ⟨hz₁.2, hz₁.1⟩ z₂.swap ⟨hz₂.2, hz₂.1⟩
  marginal_fst := ref.marginal_snd; marginal_snd := ref.marginal_fst
  μ0_mass_one := ref.ν0_mass_one; μ0_pos := ref.ν0_pos; ν0_pos := ref.μ0_pos
  log_μ0_contDiff := ref.log_ν0_contDiff; log_ν0_contDiff := ref.log_μ0_contDiff
  log_μ0_c2_le := ref.log_ν0_c2_le; log_ν0_c2_le := ref.log_μ0_c2_le

private def transferSymm {d : ℕ} (A : TransferAssumptions d) : TransferAssumptions d :=
  ⟨A.Ω, refSymm A.ref, velSymm A.vel⟩

private def velLipConst {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) : ℝ := Classical.choose vel.global_spatial_bound

private lemma velLipConst_spec {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) :
    0 ≤ velLipConst vel ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ x y : Euclid d,
        ‖vel.u t x - vel.u t y‖ ≤ velLipConst vel * ‖x - y‖ ∧
        ‖vel.v t x - vel.v t y‖ ≤ velLipConst vel * ‖x - y‖) ∧
      ∀ x : Euclid d,
        ‖fderiv ℝ (vel.u t) x‖ ≤ velLipConst vel ∧
        ‖iteratedFDeriv ℝ 2 (vel.u t) x‖ ≤ velLipConst vel ∧
        ‖fderiv ℝ (vel.v t) x‖ ≤ velLipConst vel ∧
        ‖iteratedFDeriv ℝ 2 (vel.v t) x‖ ≤ velLipConst vel :=
  Classical.choose_spec vel.global_spatial_bound

private lemma vel_u_lip {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω) :
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x y : Euclid d,
      ‖vel.u τ x - vel.u τ y‖ ≤ velLipConst vel * ‖x - y‖ :=
  fun τ hτ x y ↦ (((velLipConst_spec vel).2 τ hτ).1 x y).1

/-- Nonautonomous flow map `Φ_{t₀, t}^u` generated by `vel.u` on `[0, 1]`. -/
def flowU {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)
    (t₀ t : ℝ) (x : Euclid d) : Euclid d := ODE.nonautFlow vel.u 0 1 t₀ x t
/-- Unfolding identity for `flowU`. -/
theorem flowU_def {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)
    (t₀ t : ℝ) (x : Euclid d) : flowU vel t₀ t x = ODE.nonautFlow vel.u 0 1 t₀ x t := rfl
/-- Nonautonomous flow map `Φ_{t₀, t}^v` generated by `vel.v` on `[0, 1]`. -/
def flowV {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)
    (t₀ t : ℝ) (x : Euclid d) : Euclid d := ODE.nonautFlow vel.v 0 1 t₀ x t
/-- Unfolding identity for `flowV`. -/
theorem flowV_def {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)
    (t₀ t : ℝ) (x : Euclid d) : flowV vel t₀ t x = ODE.nonautFlow vel.v 0 1 t₀ x t := rfl
/-- Initial-time identity `flowU vel t t x = x` for `t ∈ [0, 1]`. -/
@[simp, grind =] theorem flowU_self {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Euclid d) :
    flowU vel t t x = x := ODE.nonautFlow_init vel.u ht x
/-- Initial-time identity `flowV vel t t x = x` for `t ∈ [0, 1]`. -/
@[simp, grind =] theorem flowV_self {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Euclid d) :
    flowV vel t t x = x := flowU_self (velSymm vel) ht x
/-- Flow cocycle law `flowU vel s t (flowU vel t₀ s x) = flowU vel t₀ t x` on `[0, 1]`. -/
theorem flowU_comp {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)
    {t₀ s t : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Euclid d) :
    flowU vel s t (flowU vel t₀ s x) = flowU vel t₀ t x :=
  ODE.nonautFlow_comp ht₀ hs ht vel.u_cont.continuousOn (vel_u_lip vel) x
/-- Flow cocycle law `flowV vel s t (flowV vel t₀ s x) = flowV vel t₀ t x` on `[0, 1]`. -/
theorem flowV_comp {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)
    {t₀ s t : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Euclid d) :
    flowV vel s t (flowV vel t₀ s x) = flowV vel t₀ t x :=
  flowU_comp (velSymm vel) ht₀ hs ht x
/-- Inverse flow identity `flowU vel s t₀ (flowU vel t₀ s x) = x` on `[0, 1]`. -/
theorem flowU_inv {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)
    {t₀ s : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : Euclid d) :
    flowU vel s t₀ (flowU vel t₀ s x) = x :=
  ODE.nonautFlow_inv ht₀ hs vel.u_cont.continuousOn (vel_u_lip vel) x
/-- Inverse flow identity `flowV vel s t₀ (flowV vel t₀ s x) = x` on `[0, 1]`. -/
theorem flowV_inv {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)
    {t₀ s : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : Euclid d) :
    flowV vel s t₀ (flowV vel t₀ s x) = x := flowU_inv (velSymm vel) ht₀ hs x
/-- Within-interval time derivative of `s ↦ flowU vel t₀ s x` on `[0, 1]`. -/
theorem hasDerivWithinAt_flowU {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Euclid d) :
    HasDerivWithinAt (fun s ↦ flowU vel t₀ s x) (vel.u t (flowU vel t₀ t x)) (Set.Icc 0 1) t :=
  ODE.hasDerivWithinAt_nonautFlow ht₀ vel.u_cont.continuousOn (vel_u_lip vel) x ht
/-- Within-interval time derivative of `s ↦ flowV vel t₀ s x` on `[0, 1]`. -/
theorem hasDerivWithinAt_flowV {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Euclid d) :
    HasDerivWithinAt (fun s ↦ flowV vel t₀ s x) (vel.v t (flowV vel t₀ t x)) (Set.Icc 0 1) t :=
  hasDerivWithinAt_flowU (velSymm vel) ht₀ ht x
/-- Spatial `C²` regularity of `flowU vel t₀ t` for `t₀, t ∈ [0, 1]`. -/
theorem contDiff_flowU {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContDiff ℝ 2 (flowU vel t₀ t) := by
  have h11 : ((1 : ℕ∞) : WithTop ℕ∞) + 1 = 2 := by norm_num
  have h := ODE.contDiff_nonautFlow (n := (1 : ℕ∞)) ht₀ ht
    (fun τ hτ ↦ by rw [h11]; exact vel.u_contDiff τ hτ)
    (fun k hk ↦ vel.u_iterated_cont k (by exact_mod_cast hk)) (vel_u_lip vel)
  rwa [h11] at h
/-- Spatial `C²` regularity of `flowV vel t₀ t` for `t₀, t ∈ [0, 1]`. -/
theorem contDiff_flowV {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContDiff ℝ 2 (flowV vel t₀ t) := contDiff_flowU (velSymm vel) ht₀ ht

private lemma viability_of_right_deriv {d : ℕ} {S : Set (Euclid d)} (hS : IsClosed S)
    {K T : ℝ} (hK : 0 ≤ K) {G : ℝ → Euclid d → Euclid d} {γ : ℝ → Euclid d}
    (hγ_cont : ContinuousOn γ (Icc 0 T)) (hγ0 : γ 0 ∈ S)
    (hγ_deriv : ∀ r ∈ Ico 0 T, HasDerivWithinAt (fun h ↦ γ (r + h)) (G r (γ r)) (Ici 0) 0)
    (hG_lip : ∀ r ∈ Ico 0 T, ∀ y z : Euclid d, ‖G r y - G r z‖ ≤ K * ‖y - z‖)
    (hG_tan : ∀ r ∈ Ico 0 T, ∀ p ∈ S, G r p ∈ tangentConeAt ℝ≥0 S p) :
    ∀ r ∈ Icc 0 T, γ r ∈ S := by
  have hSne : S.Nonempty := ⟨γ 0, hγ0⟩
  set φ : ℝ → ℝ := fun r ↦ Metric.infDist (γ r) S
  set g : ℝ → ℝ := fun r ↦ Real.exp (-K * r) * φ r
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((Metric.continuous_infDist_pt S).comp_continuousOn hγ_cont)
  have hdini : ∀ r ∈ Ico 0 T, ∀ ε > 0, ∀ δ > 0,
      ∃ h ∈ Ioo 0 δ, g (r + h) ≤ g r + ε * h := by
    intro r hr ε hε δ hδ
    obtain ⟨p, hpS, hp_dist⟩ := hS.exists_infDist_eq_dist hSne (γ r)
    obtain ⟨h, q, hh_pos, hh0, hqS, hq_lim⟩ :=
      ODE.mem_tangentConeAt_nnreal_iff_seq.mp (hG_tan r hr p hpS)
    have hγ_lim : Tendsto (fun u : ℝ ↦ u⁻¹ • (γ (r + u) - γ r)) (𝓝[>] 0) (𝓝 (G r (γ r))) := by
      have hs := hasDerivWithinAt_iff_tendsto_slope.mp (hγ_deriv r hr)
      have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext u; simp [lt_iff_le_and_ne, ne_comm]
      rw [hset] at hs
      exact hs.congr' (by filter_upwards [self_mem_nhdsWithin] with u _; simp [slope_def_module])
    have hγ_slope := hγ_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh0
      (.of_forall hh_pos))
    set err : ℕ → ℝ := fun k ↦
      ‖(h k)⁻¹ • (γ (r + h k) - γ r) - G r (γ r)‖ + ‖(h k)⁻¹ • (q k - p) - G r p‖
    have herr0 : Tendsto err atTop (𝓝 0) := by
      simpa only [add_zero, Function.comp_apply] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hγ_slope).add
          (tendsto_iff_norm_sub_tendsto_zero.mp hq_lim)
    obtain ⟨k, hhk_lt, herr_lt⟩ :=
      ((hh0.eventually (gt_mem_nhds hδ)).and (herr0.eventually (gt_mem_nhds hε))).exists
    refine ⟨h k, ⟨hh_pos k, hhk_lt⟩, ?_⟩
    have hhk_pos : 0 < h k := hh_pos k
    have hsplit : γ (r + h k) - q k = (γ r - p) + h k • (G r (γ r) - G r p) +
        h k • (((h k)⁻¹ • (γ (r + h k) - γ r) - G r (γ r)) -
          ((h k)⁻¹ • (q k - p) - G r p)) := by
      simp only [smul_sub, smul_smul, mul_inv_cancel₀ hhk_pos.ne', one_smul]; abel
    have hφ_le : φ (r + h k) ≤ (1 + K * h k) * φ r + h k * err k := by
      have h1 : φ (r + h k) ≤ ‖γ (r + h k) - q k‖ := by
        simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (hqS k)
      have htri2 : ‖h k • (((h k)⁻¹ • (γ (r + h k) - γ r) - G r (γ r)) -
          ((h k)⁻¹ • (q k - p) - G r p))‖ ≤ h k * err k := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hhk_pos]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hhk_pos.le
      have htri1 := (norm_add_le _ _).trans
        (add_le_add (norm_add_le (γ r - p) (h k • (G r (γ r) - G r p))) htri2)
      rw [← hsplit, norm_smul, Real.norm_eq_abs, abs_of_pos hhk_pos] at htri1
      have hnorm_p : ‖γ r - p‖ = φ r := by rw [← dist_eq_norm, ← hp_dist]
      have hlip : ‖G r (γ r) - G r p‖ ≤ K * φ r := by simpa only [hnorm_p] using hG_lip r hr (γ r) p
      have hmul_lip := mul_le_mul_of_nonneg_left hlip hhk_pos.le
      linarith
    have hexp_fac : Real.exp (-K * h k) * (1 + K * h k) ≤ 1 := by
      calc Real.exp (-K * h k) * (1 + K * h k)
          ≤ Real.exp (-K * h k) * Real.exp (K * h k) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (K * h k)])
              (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hterm1 : Real.exp (-K * (r + h k)) * ((1 + K * h k) * φ r) ≤ g r := by
      have hsplit_exp : Real.exp (-K * (r + h k)) =
          Real.exp (-K * r) * Real.exp (-K * h k) := by rw [← Real.exp_add]; ring_nf
      calc Real.exp (-K * (r + h k)) * ((1 + K * h k) * φ r)
          = (Real.exp (-K * h k) * (1 + K * h k)) * g r := by rw [hsplit_exp]; dsimp only [g]; ring
        _ ≤ 1 * g r := mul_le_mul_of_nonneg_right hexp_fac
            (mul_nonneg (Real.exp_pos _).le Metric.infDist_nonneg)
        _ = g r := one_mul _
    have hterm2 : Real.exp (-K * (r + h k)) * (h k * err k) ≤ ε * h k := by
      have hexp1 : Real.exp (-K * (r + h k)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hr.1, hhk_pos])
      calc Real.exp (-K * (r + h k)) * (h k * err k)
          ≤ 1 * (h k * err k) := mul_le_mul_of_nonneg_right hexp1
            (mul_nonneg hhk_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _)))
        _ ≤ h k * ε := by rw [one_mul]; exact mul_le_mul_of_nonneg_left herr_lt.le hhk_pos.le
        _ = ε * h k := mul_comm _ _
    have hmul_φ := mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos (-K * (r + h k))).le
    dsimp only [g] at hterm1 ⊢
    linarith [mul_add (Real.exp (-K * (r + h k))) ((1 + K * h k) * φ r) (h k * err k)]
  have hg0 : g 0 = 0 := by simp [g, φ, Metric.infDist_zero_of_mem hγ0]
  intro r hr
  exact (hS.mem_iff_infDist_zero hSne).mpr (le_antisymm
    (nonpos_of_mul_nonpos_right (hg0 ▸ ODE.le_of_lower_dini_nonpos hg_cont hdini r hr)
      (Real.exp_pos _)) Metric.infDist_nonneg)

/-- Forward and backward domain invariance of `flowU` on `Ω.carrier` for `t₀, t ∈ [0, 1]`. -/
theorem flowU_mem {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {x : Euclid d} (hx : x ∈ Ω.carrier) :
    flowU vel t₀ t x ∈ Ω.carrier := by
  have hcont := ODE.continuousOn_nonautFlow ht₀ vel.u_cont.continuousOn (vel_u_lip vel) x
  rcases le_or_gt t₀ t with hle | hlt
  · let γ : ℝ → Euclid d := fun r ↦ flowU vel t₀ (t₀ + r) x
    have hmem := viability_of_right_deriv Ω.isCompact.isClosed (velLipConst_spec vel).1
      (T := t - t₀) (G := fun r y ↦ vel.u (t₀ + r) y) (γ := γ)
      (hcont.comp (continuousOn_const.add continuousOn_id) fun r hr ↦
        ⟨by linarith [ht₀.1, hr.1], by linarith [ht.2, hr.2]⟩)
      (by dsimp only [γ]; rw [add_zero, flowU_self vel ht₀ x]; exact hx)
      (fun r hr ↦ by
        have hs : t₀ + r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₀.1, hr.1], by linarith [ht.2, hr.2]⟩
        have hd1 : HasDerivWithinAt (fun s ↦ flowU vel t₀ s x)
            (vel.u (t₀ + r) (flowU vel t₀ (t₀ + r) x)) (Icc 0 1) ((t₀ + r) + 0) := by
          rw [add_zero]; exact hasDerivWithinAt_flowU vel ht₀ hs x
        have hd2 : HasDerivWithinAt (fun h : ℝ ↦ (t₀ + r) + h) 1 (Icc 0 (t - t₀ - r)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add (t₀ + r)).hasDerivWithinAt
        have hcomp := hd1.scomp (0 : ℝ) hd2 fun h hh ↦
          ⟨by linarith [hs.1, hh.1], by linarith [ht.2, hh.2]⟩
        rw [one_smul] at hcomp
        exact (hcomp.congr (fun h _ ↦ by dsimp [γ]; rw [add_assoc])
          (by dsimp [γ]; rw [add_zero, add_zero])).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE (by linarith [hr.2])))
      (fun r hr ↦ vel_u_lip vel (t₀ + r) ⟨by linarith [ht₀.1, hr.1], by linarith [ht.2, hr.2]⟩)
      (fun r hr p hp ↦ (vel.u_tangent_of_mem
        ⟨by linarith [ht₀.1, hr.1], by linarith [ht.2, hr.2]⟩ hp).1)
      (t - t₀) ⟨sub_nonneg.mpr hle, le_rfl⟩
    dsimp only [γ] at hmem; rwa [add_sub_cancel] at hmem
  · let γ : ℝ → Euclid d := fun r ↦ flowU vel t₀ (t₀ - r) x
    have hmem := viability_of_right_deriv Ω.isCompact.isClosed (velLipConst_spec vel).1
      (T := t₀ - t) (G := fun r y ↦ -vel.u (t₀ - r) y) (γ := γ)
      (hcont.comp (continuousOn_const.sub continuousOn_id) fun r hr ↦
        ⟨by linarith [ht.1, hr.2], by linarith [ht₀.2, hr.1]⟩)
      (by dsimp only [γ]; rw [sub_zero, flowU_self vel ht₀ x]; exact hx)
      (fun r hr ↦ by
        have hs : t₀ - r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1, hr.2], by linarith [ht₀.2, hr.1]⟩
        have hd1 : HasDerivWithinAt (fun s ↦ flowU vel t₀ s x)
            (vel.u (t₀ - r) (flowU vel t₀ (t₀ - r) x)) (Icc 0 1) ((t₀ - r) - 0) := by
          rw [sub_zero]; exact hasDerivWithinAt_flowU vel ht₀ hs x
        have hd2 : HasDerivWithinAt (fun h : ℝ ↦ (t₀ - r) - h) (-1 : ℝ)
            (Icc 0 (t₀ - t - r)) 0 := by
          have h0 := ((hasDerivAt_const (0 : ℝ) (t₀ - r)).sub (hasDerivAt_id 0)).hasDerivWithinAt
            (s := Icc 0 (t₀ - t - r))
          rwa [zero_sub] at h0
        have hcomp := hd1.scomp (0 : ℝ) hd2 fun h hh ↦
          ⟨by linarith [ht.1, hh.2], by linarith [hs.2, hh.1]⟩
        rw [neg_one_smul] at hcomp
        exact (hcomp.congr (fun h _ ↦ by dsimp [γ]; rw [sub_sub])
          (by dsimp [γ]; rw [add_zero, sub_zero])).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE (by linarith [hr.2])))
      (fun r hr y z ↦ by
        rw [neg_sub_neg, norm_sub_rev]
        exact vel_u_lip vel (t₀ - r) ⟨by linarith [ht.1, hr.2], by linarith [ht₀.2, hr.1]⟩ y z)
      (fun r hr p hp ↦ (vel.u_tangent_of_mem
        ⟨by linarith [ht.1, hr.2], by linarith [ht₀.2, hr.1]⟩ hp).2)
      (t₀ - t) ⟨sub_nonneg.mpr hlt.le, le_rfl⟩
    dsimp only [γ] at hmem; rwa [sub_sub_cancel] at hmem

/-- Forward and backward domain invariance of `flowV` on `Ω.carrier` for `t₀, t ∈ [0, 1]`. -/
theorem flowV_mem {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {x : Euclid d} (hx : x ∈ Ω.carrier) : flowV vel t₀ t x ∈ Ω.carrier :=
  flowU_mem (velSymm vel) ht₀ ht hx
/-- `flowU vel t₀ t` restricts to a bijection of `Ω.carrier` onto itself for `t₀, t ∈ [0, 1]`. -/
theorem bijOn_flowU {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Set.BijOn (flowU vel t₀ t) Ω.carrier Ω.carrier :=
  ⟨fun _ hx ↦ flowU_mem vel ht₀ ht hx,
    fun x₁ _ x₂ _ heq ↦ by rw [← flowU_inv vel ht₀ ht x₁, ← flowU_inv vel ht₀ ht x₂, heq],
    fun y hy ↦ ⟨flowU vel t t₀ y, flowU_mem vel ht ht₀ hy, flowU_inv vel ht ht₀ y⟩⟩
/-- `flowV vel t₀ t` restricts to a bijection of `Ω.carrier` onto itself for `t₀, t ∈ [0, 1]`. -/
theorem bijOn_flowV {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Set.BijOn (flowV vel t₀ t) Ω.carrier Ω.carrier := bijOn_flowU (velSymm vel) ht₀ ht

/-! ### 2. Variational ODE and Liouville's Jacobian determinant formula -/

private def flowUPath {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (x : Euclid d) : C(Icc (0 : ℝ) 1, Euclid d) :=
  ⟨fun s : Icc (0 : ℝ) 1 ↦ flowU vel t₀ s x,
    (ODE.continuousOn_nonautFlow ht₀ vel.u_cont.continuousOn (vel_u_lip vel)
      x).comp_continuous (continuous_subtype_val (p := (· ∈ Icc (0 : ℝ) 1))) fun s ↦ s.2⟩

private lemma flowUPath_apply {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (x : Euclid d) (s : Icc (0 : ℝ) 1) :
    flowUPath vel ht₀ x s = flowU vel t₀ s x := rfl

private lemma contDiff_flowUPath {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ 2 (flowUPath vel ht₀) := by
  have h11 : ((1 : ℕ∞) : WithTop ℕ∞) + 1 = 2 := by norm_num
  have h := ODE.contDiff_nonautFlow_path (n := (1 : ℕ∞)) (a := (0 : ℝ)) (b := 1)
    ht₀ vel.u_cont.continuousOn
    (fun τ hτ ↦ by rw [h11]; exact vel.u_contDiff τ hτ)
    (fun k hk ↦ vel.u_iterated_cont k (by exact_mod_cast hk)) (vel_u_lip vel)
  rwa [h11] at h

private lemma eval_fderiv_flowUPath {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (τ : Icc (0 : ℝ) 1)
    (x v : Euclid d) :
    fderiv ℝ (flowU vel t₀ τ) x v = (fderiv ℝ (flowUPath vel ht₀) x v) τ := by
  have hcomp : flowU vel t₀ τ =
      (ContinuousMap.evalCLM (R := ℝ) τ : C(Icc (0 : ℝ) 1, Euclid d) →L[ℝ] Euclid d) ∘
        flowUPath vel ht₀ := funext fun y ↦ rfl
  have hd := ((contDiff_flowUPath vel ht₀).of_le (by norm_num)).differentiable one_ne_zero x
  rw [hcomp, ((ContinuousMap.evalCLM (R := ℝ) τ).hasFDerivAt.comp x hd.hasFDerivAt).fderiv]; rfl

private lemma continuous_fderiv_u_proj {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) :
    Continuous fun p : ℝ × Euclid d ↦
      fderiv ℝ (vel.u (projIcc (0 : ℝ) 1 zero_le_one p.1)) p.2 := by
  have h1 : ContinuousOn (fun q : ℝ × Euclid d ↦ fderiv ℝ (vel.u q.1) q.2)
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
    have hfun : (fun q : ℝ × Euclid d ↦ fderiv ℝ (vel.u q.1) q.2) =
        (continuousMultilinearCurryFin1 ℝ (Euclid d) (Euclid d)) ∘
          (fun q : ℝ × Euclid d ↦ iteratedFDeriv ℝ 1 (vel.u q.1) q.2) := by
      ext q w; simp [continuousMultilinearCurryFin1_apply]
    rw [hfun]
    exact (continuousMultilinearCurryFin1 ℝ (Euclid d) (Euclid d)).continuous.comp_continuousOn
      (vel.u_iterated_cont 1 (by decide))
  have hproj : Continuous fun p : ℝ × Euclid d ↦ ((projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ), p.2) :=
    (continuous_subtype_val.comp
      ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp continuous_fst)).prodMk
      continuous_snd
  exact h1.comp_continuous hproj fun p ↦ ⟨(projIcc (0 : ℝ) 1 zero_le_one p.1).2, mem_univ _⟩

private def flowUVarRHS {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (x v : Euclid d) (τ : ℝ) : Euclid d :=
  fderiv ℝ (vel.u (projIcc (0 : ℝ) 1 zero_le_one τ))
    (flowUPath vel ht₀ x (projIcc (0 : ℝ) 1 zero_le_one τ))
    ((fderiv ℝ (flowUPath vel ht₀) x v) (projIcc (0 : ℝ) 1 zero_le_one τ))

private lemma continuous_flowUVarRHS {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (x v : Euclid d) :
    Continuous (flowUVarRHS vel ht₀ x v) :=
  ((continuous_fderiv_u_proj vel).comp
    (continuous_id.prodMk ((flowUPath vel ht₀ x).continuous.comp
      (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))))).clm_apply
    ((fderiv ℝ (flowUPath vel ht₀) x v).continuous.comp
      (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)))

private lemma fderiv_flowU_eq_integral {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {t₀ r : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) 1) (x v : Euclid d) :
    fderiv ℝ (flowU vel t₀ r) x v = v + ∫ τ in t₀..r, flowUVarRHS vel ht₀ x v τ := by
  have hrhs_cont := continuous_flowUVarRHS vel ht₀ x v
  have hline (h : ℝ) : HasDerivAt (fun u : ℝ ↦ x + u • v) v h := by
    have h1 := ((hasDerivAt_id h).smul_const v).const_add x; rwa [one_smul] at h1
  have hlhs : HasDerivAt (fun h : ℝ ↦ flowU vel t₀ r (x + h • v))
      (fderiv ℝ (flowU vel t₀ r) x v) 0 := by
    have hd1 := (((contDiff_flowU vel ht₀ hr).of_le (by norm_num)).differentiable
      one_ne_zero x).hasFDerivAt
    have hd1' : HasFDerivAt (flowU vel t₀ r) (fderiv ℝ (flowU vel t₀ r) x) (x + (0 : ℝ) • v) := by
      rwa [zero_smul, add_zero]
    exact hd1'.comp_hasDerivAt 0 (hline 0)
  set K := velLipConst vel
  have hK0 : 0 ≤ K := (velLipConst_spec vel).1
  set B : ℝ := K * (Real.exp K * ‖v‖)
  have hpar := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (μ := volume) (a := t₀) (b := r) (s := univ) (x₀ := 0)
    (F := fun h τ ↦ vel.u τ (flowU vel t₀ τ (x + h • v)))
    (F' := fun h τ ↦ fderiv ℝ (vel.u τ) (flowU vel t₀ τ (x + h • v))
      (fderiv ℝ (flowU vel t₀ τ) (x + h • v) v))
    (bound := fun _ ↦ B) univ_mem
    (Eventually.of_forall fun h ↦ ((vel.u_cont.comp_continuousOn
      (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow ht₀ vel.u_cont.continuousOn
        (vel_u_lip vel) (x + h • v)))).mono
        (uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ hr))).aestronglyMeasurable
        measurableSet_uIoc)
    (((vel.u_cont.comp_continuousOn
      (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow ht₀ vel.u_cont.continuousOn
        (vel_u_lip vel) _))).mono (uIcc_subset_Icc ht₀ hr)).intervalIntegrable)
    ((hrhs_cont.continuousOn.aestronglyMeasurable measurableSet_uIoc).congr
      (ae_restrict_of_forall_mem measurableSet_uIoc fun τ hτ ↦ by
        have hτ' : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc ht₀ hr (uIoc_subset_uIcc hτ)
        simp only [flowUVarRHS, zero_smul, add_zero, projIcc_of_mem zero_le_one hτ',
          flowUPath_apply, ← eval_fderiv_flowUPath vel ht₀ ⟨τ, hτ'⟩]))
    (Eventually.of_forall fun τ hτ h _ ↦ by
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc ht₀ hr (uIoc_subset_uIcc hτ)
      have habs : |τ - t₀| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hτ'.1, ht₀.2], by linarith [hτ'.2, ht₀.1]⟩
      have hn2 : ‖fderiv ℝ (flowU vel t₀ τ) (x + h • v) v‖ ≤ Real.exp K * ‖v‖ :=
        ((fderiv ℝ (flowU vel t₀ τ) (x + h • v)).le_opNorm v).trans (mul_le_mul_of_nonneg_right
          ((ODE.norm_fderiv_nonautFlow_le ht₀ hτ' vel.u_cont.continuousOn
            (vel_u_lip vel) _).trans (Real.exp_le_exp.mpr
              ((mul_le_mul_of_nonneg_left habs hK0).trans_eq (mul_one K)))) (norm_nonneg v))
      exact ((fderiv ℝ (vel.u τ) (flowU vel t₀ τ (x + h • v))).le_opNorm _).trans
        (mul_le_mul (((velLipConst_spec vel).2 τ hτ').2 _).1 hn2 (norm_nonneg _) hK0))
    intervalIntegrable_const
    (Eventually.of_forall fun τ hτ h _ ↦ by
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc ht₀ hr (uIoc_subset_uIcc hτ)
      have hd_in := ((((contDiff_flowU vel ht₀ hτ').of_le (by norm_num)).differentiable
        one_ne_zero (x + h • v)).hasFDerivAt).comp_hasDerivAt h (hline h)
      exact ((((vel.u_contDiff τ hτ').of_le (by norm_num)).differentiable one_ne_zero
        (flowU vel t₀ τ (x + h • v))).hasFDerivAt).comp_hasDerivAt h hd_in)).2
  have hfg : (fun h : ℝ ↦ flowU vel t₀ r (x + h • v)) =
      fun h : ℝ ↦ (x + h • v) + ∫ τ in t₀..r, vel.u τ (flowU vel t₀ τ (x + h • v)) :=
    funext fun h ↦ ODE.nonautFlow_eq_integral ht₀ vel.u_cont.continuousOn (vel_u_lip vel)
      (x + h • v) hr
  have hrhs_der : HasDerivAt (fun h : ℝ ↦ flowU vel t₀ r (x + h • v))
      (v + ∫ τ in t₀..r, fderiv ℝ (vel.u τ) (flowU vel t₀ τ (x + (0 : ℝ) • v))
        (fderiv ℝ (flowU vel t₀ τ) (x + (0 : ℝ) • v) v)) 0 := by
    rw [hfg]; exact (hline 0).add hpar
  rw [hlhs.unique hrhs_der]
  refine congrArg (v + ·) (intervalIntegral.integral_congr fun τ hτ ↦ ?_)
  have hτ' : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc ht₀ hr hτ
  simp only [flowUVarRHS, zero_smul, add_zero, projIcc_of_mem zero_le_one hτ', flowUPath_apply,
    ← eval_fderiv_flowUPath vel ht₀ ⟨τ, hτ'⟩]

private lemma hasDerivWithinAt_fderiv_flowU {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {t₀ s : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (x v : Euclid d) :
    HasDerivWithinAt (fun r ↦ fderiv ℝ (flowU vel t₀ r) x v)
      (fderiv ℝ (vel.u s) (flowU vel t₀ s x) (fderiv ℝ (flowU vel t₀ s) x v)) (Icc 0 1) s := by
  have hprim : HasDerivAt (fun r ↦ v + ∫ τ in t₀..r, flowUVarRHS vel ht₀ x v τ)
      (fderiv ℝ (vel.u s) (flowU vel t₀ s x) (fderiv ℝ (flowU vel t₀ s) x v)) s := by
    simpa only [flowUVarRHS, projIcc_of_mem zero_le_one hs, flowUPath_apply,
      ← eval_fderiv_flowUPath vel ht₀ ⟨s, hs⟩] using
      ((continuous_flowUVarRHS vel ht₀ x v).integral_hasStrictDerivAt t₀ s).hasDerivAt.const_add v
  exact hprim.hasDerivWithinAt.congr (fun r hr ↦ fderiv_flowU_eq_integral vel ht₀ hr x v)
    (fderiv_flowU_eq_integral vel ht₀ hs x v)

private lemma norm_fderiv_flowU_sub_le_time {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {t₀ r s : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (x : Euclid d) :
    ‖fderiv ℝ (flowU vel t₀ r) x - fderiv ℝ (flowU vel t₀ s) x‖ ≤
      (velLipConst vel * Real.exp (velLipConst vel)) * |r - s| := by
  set K := velLipConst vel
  have hK0 : 0 ≤ K := (velLipConst_spec vel).1
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hK0 (Real.exp_pos K).le) (abs_nonneg _)) fun v ↦ ?_
  have hrhs_cont := continuous_flowUVarRHS vel ht₀ x v
  have hsub : fderiv ℝ (flowU vel t₀ r) x v - fderiv ℝ (flowU vel t₀ s) x v =
      ∫ τ in s..r, flowUVarRHS vel ht₀ x v τ := by
    rw [fderiv_flowU_eq_integral vel ht₀ hr x v, fderiv_flowU_eq_integral vel ht₀ hs x v,
      add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hrhs_cont.intervalIntegrable t₀ s) (hrhs_cont.intervalIntegrable s r)]
    abel
  rw [sub_apply, hsub]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * Real.exp K * ‖v‖)
    fun τ _ ↦ ?_).trans_eq (by ring)
  set τ' : Icc (0 : ℝ) 1 := projIcc (0 : ℝ) 1 zero_le_one τ
  have habs : |(τ' : ℝ) - t₀| ≤ 1 :=
    abs_le.mpr ⟨by linarith [τ'.2.1, ht₀.2], by linarith [τ'.2.2, ht₀.1]⟩
  have hfn : ‖(fderiv ℝ (flowUPath vel ht₀) x v) τ'‖ ≤ Real.exp K * ‖v‖ := by
    rw [← eval_fderiv_flowUPath vel ht₀ τ' x v]
    exact ((fderiv ℝ (flowU vel t₀ τ') x).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      ((ODE.norm_fderiv_nonautFlow_le ht₀ τ'.2 vel.u_cont.continuousOn
        (vel_u_lip vel) x).trans (Real.exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_left habs hK0).trans_eq (mul_one K)))) (norm_nonneg v))
  exact (((fderiv ℝ (vel.u τ') (flowUPath vel ht₀ x τ')).le_opNorm _).trans
    (mul_le_mul (((velLipConst_spec vel).2 τ' τ'.2).2 _).1 hfn (norm_nonneg _) hK0)).trans_eq
    (by ring)

private lemma hasDerivWithinAt_matrix_det {d : ℕ} {N : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {A : Matrix (Fin d) (Fin d) ℝ} {s : Set ℝ} {s₀ : ℝ}
    (hderiv : ∀ i j : Fin d, HasDerivWithinAt (fun r ↦ N r i j) (A i j) s s₀) :
    HasDerivWithinAt (fun r ↦ Matrix.det (N r))
      (∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) *
        ∑ j : Fin d, (∏ i ∈ Finset.univ.erase j, N s₀ (σ i) i) * A (σ j) j) s s₀ := by
  have hfun : (fun r ↦ Matrix.det (N r)) = fun r ↦
      ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, N r (σ i) i := by
    ext r; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  refine HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin d)))) fun σ _ ↦ ?_
  have hprod := HasDerivWithinAt.fun_finsetProd (u := (Finset.univ : Finset (Fin d)))
    fun i _ ↦ hderiv (σ i) i
  simp only [smul_eq_mul] at hprod
  have hmul := (hasDerivWithinAt_const s₀ s (Equiv.Perm.sign σ : ℝ)).mul hprod
  rwa [zero_mul, zero_add] at hmul

private lemma perm_eq_one_of_erase {d : ℕ} {σ : Equiv.Perm (Fin d)} (j : Fin d)
    (h : ∀ i : Fin d, i ≠ j → σ i = i) : σ = 1 := by
  refine Equiv.ext fun i ↦ ?_; simp only [Equiv.Perm.one_apply]
  by_cases hij : i = j
  · subst hij; by_contra hne; exact hne (σ.injective (h (σ i) hne))
  · exact h i hij

private lemma det_deriv_at_one_eq_trace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) *
      ∑ j : Fin d, (∏ i ∈ Finset.univ.erase j, (1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i) *
        A (σ j) j) = ∑ j : Fin d, A j j := by
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
  · have hsign : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin d)) : ℤ) : ℝ) = 1 := by simp
    rw [hsign, one_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hp : (∏ i ∈ Finset.univ.erase j,
        (1 : Matrix (Fin d) (Fin d) ℝ) ((1 : Equiv.Perm (Fin d)) i) i) = 1 :=
      Finset.prod_eq_one fun i _ ↦ Matrix.one_apply_eq i
    rw [hp, one_mul]; rfl
  · intro σ _ hσ1
    suffices hsum : (∑ j : Fin d,
        (∏ i ∈ Finset.univ.erase j, (1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i) * A (σ j) j) = 0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hex : ∃ i : Fin d, i ≠ j ∧ σ i ≠ i := by
      by_contra hall; push Not at hall; exact hσ1 (perm_eq_one_of_erase j hall)
    obtain ⟨i₀, hi₀j, hσi₀⟩ := hex
    have hp0 : (∏ i ∈ Finset.univ.erase j, (1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi₀j, Finset.mem_univ i₀⟩)
        (Matrix.one_apply_ne hσi₀)
    rw [hp0, zero_mul]
  · intro h1; exact absurd (Finset.mem_univ _) h1

/-- **Liouville's Jacobian determinant formula** for `flowU`: for `t ∈ [0, 1]` and `x : Euclid d`,
`det(D(flowU vel 0 t)(x)) = exp (∫ τ in 0..t, divergence (vel.u τ) (flowU vel 0 τ x))`. -/
theorem det_fderiv_flowU_eq_exp_integral_divergence {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Euclid d) :
    LinearMap.det (fderiv ℝ (flowU vel 0 t) x : Euclid d →ₗ[ℝ] Euclid d) =
      Real.exp (∫ τ in (0 : ℝ)..t, divergence (vel.u τ) (flowU vel 0 τ x)) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let M : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun s ↦ LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (flowU vel 0 s) x).toLinearMap
  have hM_apply (s : ℝ) (i j : Fin d) :
      M s i j = ⟪stdBasisVec i, fderiv ℝ (flowU vel 0 s) x (stdBasisVec j)⟫_ℝ := by
    simp [M, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply, b,
      EuclideanSpace.basisFun_apply]
  have hdet_eq (s : ℝ) :
      LinearMap.det (fderiv ℝ (flowU vel 0 s) x : Euclid d →ₗ[ℝ] Euclid d) = (M s).det :=
    (LinearMap.det_toMatrix b.toBasis _).symm
  have hM_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r ↦ (M r).det)
        (divergence (vel.u s) (flowU vel 0 s x) * (M s).det) (Icc 0 1) s := fun s hs ↦ by
    let Minv : Matrix (Fin d) (Fin d) ℝ :=
      LinearMap.toMatrix b.toBasis b.toBasis
        (fderiv ℝ (flowU vel s 0) (flowU vel 0 s x)).toLinearMap
    let Amat : Matrix (Fin d) (Fin d) ℝ :=
      LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (vel.u s) (flowU vel 0 s x)).toLinearMap
    have hcomp_id : (fderiv ℝ (flowU vel s 0) (flowU vel 0 s x)).comp
        (fderiv ℝ (flowU vel 0 s) x) = ContinuousLinearMap.id ℝ (Euclid d) := by
      rw [← fderiv_comp x
        (((contDiff_flowU vel hs zero_mem_Icc01).of_le (by norm_num)).differentiable one_ne_zero _)
        (((contDiff_flowU vel zero_mem_Icc01 hs).of_le (by norm_num)).differentiable one_ne_zero x)]
      have hid : (flowU vel s 0) ∘ (flowU vel 0 s) = id :=
        funext fun y ↦ flowU_inv vel zero_mem_Icc01 hs y
      rw [hid, fderiv_id]
    have hMinvM : Minv * M s = 1 := by
      dsimp only [Minv, M]
      rw [← LinearMap.toMatrix_comp,
        show (fderiv ℝ (flowU vel s 0) (flowU vel 0 s x)).toLinearMap.comp
            (fderiv ℝ (flowU vel 0 s) x).toLinearMap =
          ((fderiv ℝ (flowU vel s 0) (flowU vel 0 s x)).comp
            (fderiv ℝ (flowU vel 0 s) x)).toLinearMap from rfl, hcomp_id]
      exact LinearMap.toMatrix_id (v₁ := b.toBasis)
    have hMMinv : M s * Minv = 1 := mul_eq_one_comm.mp hMinvM
    have hdet_mul : Minv.det * (M s).det = 1 := by
      rw [← Matrix.det_mul, hMinvM, Matrix.det_one]
    let N : ℝ → Matrix (Fin d) (Fin d) ℝ := fun r ↦ M r * Minv
    have hNs : N s = 1 := hMMinv
    have hM_elem (i k : Fin d) : HasDerivWithinAt (fun r ↦ M r i k)
        ((Amat * M s) i k) (Icc 0 1) s := by
      have hd := (hasDerivWithinAt_const s (Icc 0 1) (stdBasisVec i)).inner ℝ
        (hasDerivWithinAt_fderiv_flowU vel zero_mem_Icc01 hs x (stdBasisVec k))
      rw [inner_zero_left, add_zero] at hd
      have hrhs : ⟪stdBasisVec i, fderiv ℝ (vel.u s) (flowU vel 0 s x)
          (fderiv ℝ (flowU vel 0 s) x (stdBasisVec k))⟫_ℝ = (Amat * M s) i k := by
        dsimp only [Amat, M]
        rw [← LinearMap.toMatrix_comp, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply,
          b.repr_apply_apply, LinearMap.comp_apply]
        simp [b, EuclideanSpace.basisFun_apply]
      simpa only [hM_apply, hrhs] using hd
    have hN_elem (i j : Fin d) : HasDerivWithinAt (fun r ↦ N r i j) (Amat i j) (Icc 0 1) s := by
      have hsum : (fun r ↦ N r i j) = fun r ↦ ∑ k : Fin d, M r i k * Minv k j := by
        ext r; simp [N, Matrix.mul_apply]
      rw [hsum]
      have hd := HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Fin d))) fun k _ ↦
        (hM_elem i k).mul_const (Minv k j)
      have heq : (∑ k : Fin d, (Amat * M s) i k * Minv k j) = Amat i j := by
        have h1 : ((Amat * M s) * Minv) i j = ∑ k : Fin d, (Amat * M s) i k * Minv k j :=
          Matrix.mul_apply
        rw [← h1, Matrix.mul_assoc, hMMinv, Matrix.mul_one]
      rwa [heq] at hd
    have hN_det := hasDerivWithinAt_matrix_det hN_elem
    rw [hNs, det_deriv_at_one_eq_trace] at hN_det
    have htr : (∑ j : Fin d, Amat j j) = divergence (vel.u s) (flowU vel 0 s x) := by
      rw [divergence_eq_sum_single]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp [Amat, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply, b,
          EuclideanSpace.basisFun_apply]
    rw [htr] at hN_det
    refine (hN_det.mul_const (M s).det).congr (fun r _ ↦ ?_) ?_
    · calc (M r).det = (M r).det * (Minv.det * (M s).det) := by rw [hdet_mul, mul_one]
        _ = (M r * Minv).det * (M s).det := by rw [Matrix.det_mul, mul_assoc]
    · rw [hNs, Matrix.det_one, one_mul]
  let divPath : ℝ → ℝ := fun τ ↦
    divergence (vel.u (projIcc (0 : ℝ) 1 zero_le_one τ))
      (flowUPath vel zero_mem_Icc01 x (projIcc (0 : ℝ) 1 zero_le_one τ))
  have hdiv_cont : Continuous divPath := by
    have hfun : divPath = fun τ ↦ ∑ i : Fin d, ⟪stdBasisVec i,
        fderiv ℝ (vel.u (projIcc (0 : ℝ) 1 zero_le_one τ))
          (flowUPath vel zero_mem_Icc01 x (projIcc (0 : ℝ) 1 zero_le_one τ))
          (stdBasisVec i)⟫_ℝ := by
      ext τ; exact divergence_eq_sum_single _ _
    rw [hfun]
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.inner
      (((continuous_fderiv_u_proj vel).comp
        (continuous_id.prodMk ((flowUPath vel zero_mem_Icc01 x).continuous.comp
          (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))))).clm_apply
        continuous_const)
  let q : ℝ → ℝ := fun s ↦ (M s).det * Real.exp (-(∫ τ in (0 : ℝ)..s, divPath τ))
  have hq_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt q 0 (Icc 0 1) s := fun s hs ↦ by
    have hint_d : HasDerivWithinAt (fun r ↦ -(∫ τ in (0 : ℝ)..r, divPath τ))
        (-divergence (vel.u s) (flowU vel 0 s x)) (Icc 0 1) s := by
      have hd := (hdiv_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.fun_neg.hasDerivWithinAt
        (s := Icc 0 1)
      simpa only [divPath, projIcc_of_mem zero_le_one hs, flowUPath_apply] using hd
    refine ((hM_deriv s hs).mul hint_d.exp).congr_deriv ?_
    ring
  have hq_zero : ‖q t - q 0‖ ≤ 0 * ‖t - 0‖ :=
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hq_deriv
      (fun _ _ ↦ by simp) zero_mem_Icc01 ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hq_zero
  have hM0 : M 0 = 1 := by
    dsimp only [M]
    have h0 : flowU vel 0 0 = id := funext fun y ↦ flowU_self vel zero_mem_Icc01 y
    rw [h0, fderiv_id]; exact LinearMap.toMatrix_id (v₁ := b.toBasis)
  have hq0 : q 0 = 1 := by simp [q, hM0]
  have hqt : (M t).det * Real.exp (-(∫ τ in (0 : ℝ)..t, divPath τ)) = 1 := hq_zero.trans hq0
  have hint_eq : ∫ τ in (0 : ℝ)..t, divPath τ =
      ∫ τ in (0 : ℝ)..t, divergence (vel.u τ) (flowU vel 0 τ x) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc zero_mem_Icc01 ht hτ
      simp [divPath, projIcc_of_mem zero_le_one hτ', flowUPath_apply]
  rw [hint_eq] at hqt; rw [hdet_eq t]
  calc (M t).det
    _ = ((M t).det * Real.exp (-(∫ τ in (0 : ℝ)..t, divergence (vel.u τ) (flowU vel 0 τ x)))) *
          Real.exp (∫ τ in (0 : ℝ)..t, divergence (vel.u τ) (flowU vel 0 τ x)) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = Real.exp (∫ τ in (0 : ℝ)..t, divergence (vel.u τ) (flowU vel 0 τ x)) := by
        rw [hqt, one_mul]

/-- **Liouville's Jacobian determinant formula** for `flowV`: for `t ∈ [0, 1]` and `x : Euclid d`,
`det(D(flowV vel 0 t)(x)) = exp (∫ τ in 0..t, divergence (vel.v τ) (flowV vel 0 τ x))`. -/
theorem det_fderiv_flowV_eq_exp_integral_divergence {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Euclid d) :
    LinearMap.det (fderiv ℝ (flowV vel 0 t) x : Euclid d →ₗ[ℝ] Euclid d) =
      Real.exp (∫ τ in (0 : ℝ)..t, divergence (vel.v τ) (flowV vel 0 τ x)) :=
  det_fderiv_flowU_eq_exp_integral_divergence (velSymm vel) ht x

/-! ### 3. Marginal log-densities, Liouville pushforward, and continuity PDE -/

/-- Source marginal log-density `log μ_t(y)` obtained from characteristics of `flowU`. -/
def logμDensity {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (y : Euclid d) : ℝ :=
  Real.log (A.ref.μ0Density (flowU A.vel t 0 y)) -
    ∫ τ in (0 : ℝ)..t, divergence (A.vel.u (Set.projIcc 0 1 zero_le_one τ)) (flowU A.vel t τ y)
/-- Unfolding identity for `logμDensity`. -/
theorem logμDensity_def {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (y : Euclid d) :
    logμDensity A t y = Real.log (A.ref.μ0Density (flowU A.vel t 0 y)) -
      ∫ τ in (0 : ℝ)..t,
        divergence (A.vel.u (Set.projIcc 0 1 zero_le_one τ)) (flowU A.vel t τ y) := rfl
/-- Source marginal density `μ_t(y) = exp (log μ_t(y))`. -/
def μDensity {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (y : Euclid d) : ℝ :=
  Real.exp (logμDensity A t y)
/-- Unfolding identity for `μDensity`. -/
theorem μDensity_def {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (y : Euclid d) :
    μDensity A t y = Real.exp (logμDensity A t y) := rfl
/-- Target marginal log-density `log ν_t(y)` obtained from characteristics of `flowV`. -/
def logνDensity {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (y : Euclid d) : ℝ :=
  Real.log (A.ref.ν0Density (flowV A.vel t 0 y)) -
    ∫ τ in (0 : ℝ)..t, divergence (A.vel.v (Set.projIcc 0 1 zero_le_one τ)) (flowV A.vel t τ y)
/-- Unfolding identity for `logνDensity`. -/
theorem logνDensity_def {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (y : Euclid d) :
    logνDensity A t y = Real.log (A.ref.ν0Density (flowV A.vel t 0 y)) -
      ∫ τ in (0 : ℝ)..t,
        divergence (A.vel.v (Set.projIcc 0 1 zero_le_one τ)) (flowV A.vel t τ y) := rfl
/-- Target marginal density `ν_t(y) = exp (log ν_t(y))`. -/
def νDensity {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (y : Euclid d) : ℝ :=
  Real.exp (logνDensity A t y)
/-- Unfolding identity for `νDensity`. -/
theorem νDensity_def {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (y : Euclid d) :
    νDensity A t y = Real.exp (logνDensity A t y) := rfl
/-- Source marginal measure `μ_t = μDensity A t · Ω.vol`. -/
def μMeasure {d : ℕ} (A : TransferAssumptions d) (t : ℝ) : Measure (Euclid d) :=
  A.Ω.vol.withDensity fun x ↦ ENNReal.ofReal (μDensity A t x)
/-- Unfolding identity for `μMeasure`. -/
theorem μMeasure_def {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    μMeasure A t = A.Ω.vol.withDensity fun x ↦ ENNReal.ofReal (μDensity A t x) := rfl
/-- Target marginal measure `ν_t = νDensity A t · Ω.vol`. -/
def νMeasure {d : ℕ} (A : TransferAssumptions d) (t : ℝ) : Measure (Euclid d) :=
  A.Ω.vol.withDensity fun y ↦ ENNReal.ofReal (νDensity A t y)
/-- Unfolding identity for `νMeasure`. -/
theorem νMeasure_def {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    νMeasure A t = A.Ω.vol.withDensity fun y ↦ ENNReal.ofReal (νDensity A t y) := rfl

/-- Initial log-density identity `logμDensity A 0 y = log (A.ref.μ0Density y)`. -/
@[simp, grind =] theorem logμDensity_zero {d : ℕ} (A : TransferAssumptions d) (y : Euclid d) :
    logμDensity A 0 y = Real.log (A.ref.μ0Density y) := by
  simp [logμDensity]
/-- Initial log-density identity `logνDensity A 0 y = log (A.ref.ν0Density y)`. -/
@[simp, grind =] theorem logνDensity_zero {d : ℕ} (A : TransferAssumptions d) (y : Euclid d) :
    logνDensity A 0 y = Real.log (A.ref.ν0Density y) := logμDensity_zero (transferSymm A) y
/-- Initial density identity `μDensity A 0 y = A.ref.μ0Density y` for `y ∈ A.Ω.carrier`. -/
theorem μDensity_zero {d : ℕ} (A : TransferAssumptions d) {y : Euclid d} (hy : y ∈ A.Ω.carrier) :
    μDensity A 0 y = A.ref.μ0Density y := by
  rw [μDensity, logμDensity_zero, Real.exp_log (A.ref.μ0_pos y hy)]
/-- Initial density identity `νDensity A 0 y = A.ref.ν0Density y` for `y ∈ A.Ω.carrier`. -/
theorem νDensity_zero {d : ℕ} (A : TransferAssumptions d) {y : Euclid d} (hy : y ∈ A.Ω.carrier) :
    νDensity A 0 y = A.ref.ν0Density y := μDensity_zero (transferSymm A) hy
/-- Strict positivity `0 < μDensity A t y` everywhere. -/
theorem μDensity_pos {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (y : Euclid d) :
    0 < μDensity A t y := Real.exp_pos _
/-- Strict positivity `0 < νDensity A t y` everywhere. -/
theorem νDensity_pos {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (y : Euclid d) :
    0 < νDensity A t y := Real.exp_pos _

/-- Characteristic integral formula for `logμDensity` along `flowU A.vel 0 t x`. -/
theorem logμDensity_flowU {d : ℕ} (A : TransferAssumptions d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x : Euclid d) :
    logμDensity A t (flowU A.vel 0 t x) =
      Real.log (A.ref.μ0Density x) -
        ∫ τ in (0 : ℝ)..t, divergence (A.vel.u τ) (flowU A.vel 0 τ x) := by
  rw [logμDensity, flowU_inv A.vel zero_mem_Icc01 ht x]
  refine congrArg (Real.log (A.ref.μ0Density x) - ·) (intervalIntegral.integral_congr fun τ hτ ↦ ?_)
  have hτ' : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc zero_mem_Icc01 ht hτ
  rw [projIcc_of_mem zero_le_one hτ', flowU_comp A.vel zero_mem_Icc01 ht hτ' x]

/-- Characteristic integral formula for `logνDensity` along `flowV A.vel 0 t x`. -/
theorem logνDensity_flowV {d : ℕ} (A : TransferAssumptions d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x : Euclid d) :
    logνDensity A t (flowV A.vel 0 t x) =
      Real.log (A.ref.ν0Density x) -
        ∫ τ in (0 : ℝ)..t, divergence (A.vel.v τ) (flowV A.vel 0 τ x) :=
  logμDensity_flowU (transferSymm A) ht x

private lemma fderiv_divergence_apply {d : ℕ} {u : Euclid d → Euclid d} (hu : ContDiff ℝ 2 u)
    (w v : Euclid d) :
    fderiv ℝ (divergence u) w v =
      ∑ i : Fin d, ⟪stdBasisVec i, iteratedFDeriv ℝ 2 u w ![v, stdBasisVec i]⟫_ℝ := by
  have hdu : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have htot := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d)))
    (A := fun (i : Fin d) (y : Euclid d) ↦ ⟪stdBasisVec i, fderiv ℝ u y (stdBasisVec i)⟫_ℝ)
    fun i _ ↦ (InnerProductSpace.toDual ℝ (Euclid d) (stdBasisVec i)).hasFDerivAt.comp w
      ((ContinuousLinearMap.apply ℝ (Euclid d) (stdBasisVec i)).hasFDerivAt.comp w
        (hdu w).hasFDerivAt)
  rw [funext (divergence_eq_sum_single u), htot.fderiv]
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.apply_apply]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (⟪stdBasisVec i, ·⟫_ℝ)
    (by simpa [Fin.tail] using (iteratedFDeriv_two_apply u w ![v, stdBasisVec i]).symm)

private lemma continuous_fderiv_div_u_proj {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) :
    Continuous fun p : ℝ × Euclid d ↦
      fderiv ℝ (divergence (vel.u (projIcc (0 : ℝ) 1 zero_le_one p.1))) p.2 := by
  refine continuous_clm_of_forall_apply fun j ↦ ?_
  have hfun : (fun p : ℝ × Euclid d ↦
      fderiv ℝ (divergence (vel.u (projIcc (0 : ℝ) 1 zero_le_one p.1))) p.2 (stdBasisVec j)) =
      fun p ↦ ∑ i : Fin d, ⟪stdBasisVec i,
        iteratedFDeriv ℝ 2 (vel.u (projIcc (0 : ℝ) 1 zero_le_one p.1)) p.2
          ![stdBasisVec j, stdBasisVec i]⟫_ℝ :=
    funext fun p ↦ fderiv_divergence_apply (vel.u_contDiff _ (projIcc (0 : ℝ) 1 zero_le_one p.1).2)
      p.2 (stdBasisVec j)
  rw [hfun]
  have hproj : Continuous fun p : ℝ × Euclid d ↦ ((projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ), p.2) :=
    (continuous_subtype_val.comp
      ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp continuous_fst)).prodMk
      continuous_snd
  have hit2_met := Metric.continuousOn_iff.mp (vel.u_iterated_cont 2 le_rfl)
  refine continuous_finsetSum _ fun i _ ↦ Metric.continuous_iff.mpr fun p₀ ε hε ↦ ?_
  let m : Fin 2 → Euclid d := ![stdBasisVec j, stdBasisVec i]
  have hm_prod : (∏ k : Fin 2, ‖m k‖) = 1 := by
    rw [Fin.prod_univ_two]
    simp [m]
  let fproj : ℝ × Euclid d → ℝ × Euclid d :=
    fun p ↦ ((projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ), p.2)
  have hmem : ∀ p, fproj p ∈ Icc (0 : ℝ) 1 ×ˢ univ :=
    fun p ↦ ⟨(projIcc (0 : ℝ) 1 zero_le_one p.1).2, mem_univ _⟩
  obtain ⟨δ₁, hδ₁, hclose₁⟩ := hit2_met (fproj p₀) (hmem p₀) ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuous_iff.mp hproj p₀ δ₁ hδ₁
  refine ⟨δ, hδ, fun p hp ↦ ?_⟩
  have hlt : ‖iteratedFDeriv ℝ 2 (vel.u (fproj p).1) (fproj p).2 -
      iteratedFDeriv ℝ 2 (vel.u (fproj p₀).1) (fproj p₀).2‖ < ε := by
    simpa only [dist_eq_norm] using hclose₁ (fproj p) (hmem p) (hclose p hp)
  rw [Real.dist_eq, ← inner_sub_right, ← sub_apply]
  refine ((abs_real_inner_le_norm _ _).trans ?_).trans_lt hlt
  rw [norm_stdBasisVec, one_mul]
  exact ((iteratedFDeriv ℝ 2 (vel.u (fproj p).1) (fproj p).2 -
    iteratedFDeriv ℝ 2 (vel.u (fproj p₀).1) (fproj p₀).2).le_opNorm m).trans_eq
    (by rw [hm_prod, mul_one])

private lemma continuous_div_u_proj {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) :
    Continuous fun p : ℝ × Euclid d ↦
      divergence (vel.u (projIcc (0 : ℝ) 1 zero_le_one p.1)) p.2 := by
  have hfun : (fun p : ℝ × Euclid d ↦
      divergence (vel.u (projIcc (0 : ℝ) 1 zero_le_one p.1)) p.2) =
      fun p ↦ ∑ i : Fin d, ⟪stdBasisVec i,
        fderiv ℝ (vel.u (projIcc (0 : ℝ) 1 zero_le_one p.1)) p.2 (stdBasisVec i)⟫_ℝ :=
    funext fun p ↦ divergence_eq_sum_single _ _
  rw [hfun]
  have hfd := continuous_fderiv_u_proj vel
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have hev : Continuous fun p : ℝ × Euclid d ↦
      fderiv ℝ (vel.u (projIcc (0 : ℝ) 1 zero_le_one p.1)) p.2 (stdBasisVec i) :=
    hfd.clm_apply continuous_const
  rw [continuous_iff_continuousAt]; intro p₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (tendsto_iff_norm_sub_tendsto_zero.mp (hev.continuousAt (x := p₀)))
  rw [Real.norm_eq_abs, ← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_stdBasisVec, one_mul])

private lemma continuous_flowU_pair {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    Continuous fun p : Euclid d × ℝ ↦ flowU vel t₀ (projIcc (0 : ℝ) 1 zero_le_one p.2) p.1 := by
  have hfun : (fun p : Euclid d × ℝ ↦ flowU vel t₀ (projIcc (0 : ℝ) 1 zero_le_one p.2) p.1) =
      fun p ↦ (flowUPath vel ht₀ p.1) (projIcc (0 : ℝ) 1 zero_le_one p.2) := rfl
  rw [hfun]
  exact continuous_eval.comp (((contDiff_flowUPath vel ht₀).continuous.comp continuous_fst).prodMk
    ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp continuous_snd))

private lemma continuous_fderiv_flowU_pair {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    Continuous fun p : Euclid d × ℝ ↦
      fderiv ℝ (flowU vel t₀ (projIcc (0 : ℝ) 1 zero_le_one p.2)) p.1 := by
  refine continuous_clm_of_forall_apply fun j ↦ ?_
  have hfun : (fun p : Euclid d × ℝ ↦
      fderiv ℝ (flowU vel t₀ (projIcc (0 : ℝ) 1 zero_le_one p.2)) p.1 (stdBasisVec j)) =
      fun p ↦ (fderiv ℝ (flowUPath vel ht₀) p.1 (stdBasisVec j))
        (projIcc (0 : ℝ) 1 zero_le_one p.2) :=
    funext fun p ↦ eval_fderiv_flowUPath vel ht₀ _ p.1 (stdBasisVec j)
  rw [hfun]
  have hf_cont : Continuous fun x : Euclid d ↦ fderiv ℝ (flowUPath vel ht₀) x (stdBasisVec j) :=
    (((contDiff_flowUPath vel ht₀).of_le (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const
  exact continuous_eval.comp ((hf_cont.comp continuous_fst).prodMk
    ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp continuous_snd))

private lemma continuous_intervalIntegral_param {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : Euclid d → ℝ → E} {a b : ℝ} (hG : Continuous (uncurry G)) :
    Continuous fun x ↦ ∫ τ in a..b, G x τ := by
  rw [continuous_iff_continuousAt]; intro x₀
  rw [Metric.continuousAt_iff]; intro ε hε
  set K : Set (Euclid d × ℝ) := closedBall x₀ 1 ×ˢ uIcc a b
  have hK : IsCompact K := (isCompact_closedBall x₀ 1).prod isCompact_uIcc
  set η : ℝ := ε / (|b - a| + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hG.continuousOn) η hη
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun x hx ↦ ?_⟩
  have hx1 : x ∈ closedBall x₀ 1 :=
    Metric.mem_closedBall.mpr ((lt_of_lt_of_le hx (min_le_right δ 1)).le)
  have hxδ : dist x x₀ < δ := lt_of_lt_of_le hx (min_le_left δ 1)
  have hcont (y : Euclid d) : Continuous fun τ ↦ G y τ :=
    hG.comp (continuous_const.prodMk continuous_id)
  rw [dist_eq_norm, ← intervalIntegral.integral_sub ((hcont x).intervalIntegrable a b)
    ((hcont x₀).intervalIntegrable a b)]
  have hle : ‖∫ τ in a..b, (G x τ - G x₀ τ)‖ ≤ η * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
      have hτ' : τ ∈ uIcc a b := uIoc_subset_uIcc hτ
      have hpair : dist (x, τ) (x₀, τ) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hxδ
      rw [← dist_eq_norm]
      exact (huc (x, τ) ⟨hx1, hτ'⟩ (x₀, τ) ⟨Metric.mem_closedBall_self zero_le_one, hτ'⟩ hpair).le
  refine hle.trans_lt ?_
  calc η * |b - a| < η * (|b - a| + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hη
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- Spatial Fréchet derivative formula for `logμDensity A t` along characteristics of `flowU`. -/
theorem hasFDerivAt_logμDensity {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : Euclid d) :
    HasFDerivAt (logμDensity A t)
      ((fderiv ℝ (fun x ↦ Real.log (A.ref.μ0Density x)) (flowU A.vel t 0 y)).comp
        (fderiv ℝ (flowU A.vel t 0) y) -
      ∫ τ in (0 : ℝ)..t,
        (fderiv ℝ (divergence (A.vel.u (Set.projIcc (0 : ℝ) 1 zero_le_one τ)))
          (flowU A.vel t (Set.projIcc (0 : ℝ) 1 zero_le_one τ) y)).comp
          (fderiv ℝ (flowU A.vel t (Set.projIcc (0 : ℝ) 1 zero_le_one τ)) y)) y := by
  let F : Euclid d → ℝ → ℝ := fun z τ ↦
    divergence (A.vel.u (projIcc (0 : ℝ) 1 zero_le_one τ))
      (flowU A.vel t (projIcc (0 : ℝ) 1 zero_le_one τ) z)
  have hlog_eq : logμDensity A t = fun z ↦
      Real.log (A.ref.μ0Density (flowU A.vel t 0 z)) - ∫ τ in (0 : ℝ)..t, F z τ := by
    ext z; rw [logμDensity]
    refine congrArg (Real.log (A.ref.μ0Density (flowU A.vel t 0 z)) - ·)
      (intervalIntegral.integral_congr fun τ hτ ↦ ?_)
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc zero_mem_Icc01 ht hτ
    simp only [F, projIcc_of_mem zero_le_one hτ']
  have hd1 : HasFDerivAt (fun z ↦ Real.log (A.ref.μ0Density (flowU A.vel t 0 z)))
      ((fderiv ℝ (fun x ↦ Real.log (A.ref.μ0Density x)) (flowU A.vel t 0 y)).comp
        (fderiv ℝ (flowU A.vel t 0) y)) y :=
    ((A.ref.log_μ0_contDiff.of_le (by norm_num)).differentiable one_ne_zero _).hasFDerivAt.comp y
      (((contDiff_flowU A.vel ht zero_mem_Icc01).of_le (by norm_num)).differentiable
        one_ne_zero y).hasFDerivAt
  have hF_cont : Continuous (uncurry F) :=
    (continuous_div_u_proj A.vel).comp (continuous_snd.prodMk (continuous_flowU_pair A.vel ht))
  have hF_fd (z : Euclid d) (τ : ℝ) : HasFDerivAt (fun w ↦ F w τ)
      ((fderiv ℝ (divergence (A.vel.u (projIcc (0 : ℝ) 1 zero_le_one τ)))
        (flowU A.vel t (projIcc (0 : ℝ) 1 zero_le_one τ) z)).comp
        (fderiv ℝ (flowU A.vel t (projIcc (0 : ℝ) 1 zero_le_one τ)) z)) z :=
    ((contDiff_divergence (A.vel.u_contDiff _ (projIcc (0 : ℝ) 1 zero_le_one τ).2)).differentiable
      one_ne_zero _).hasFDerivAt.comp z
      (((contDiff_flowU A.vel ht (projIcc (0 : ℝ) 1 zero_le_one τ).2).of_le
        (by norm_num)).differentiable one_ne_zero z).hasFDerivAt
  have hF_fd_cont : Continuous fun p : Euclid d × ℝ ↦ fderiv ℝ (fun w ↦ F w p.2) p.1 := by
    have hfun : (fun p : Euclid d × ℝ ↦ fderiv ℝ (fun w ↦ F w p.2) p.1) = fun p ↦
        (fderiv ℝ (divergence (A.vel.u (projIcc (0 : ℝ) 1 zero_le_one p.2)))
          (flowU A.vel t (projIcc (0 : ℝ) 1 zero_le_one p.2) p.1)).comp
          (fderiv ℝ (flowU A.vel t (projIcc (0 : ℝ) 1 zero_le_one p.2)) p.1) :=
      funext fun p ↦ (hF_fd p.1 p.2).fderiv
    rw [hfun]
    exact ((continuous_fderiv_div_u_proj A.vel).comp
      (continuous_snd.prodMk (continuous_flowU_pair A.vel ht))).clm_comp
      (continuous_fderiv_flowU_pair A.vel ht)
  have hd2 := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (u := univ) (a := 0) (b := t) (f := F) (x₀ := y) univ_mem hF_cont.continuousOn
    (fun τ _ z _ ↦ (hF_fd z τ).differentiableAt.differentiableWithinAt) hF_fd_cont.continuousOn
  have hd2_eq : ∫ τ in (0 : ℝ)..t, fderiv ℝ (fun w ↦ F w τ) y =
      ∫ τ in (0 : ℝ)..t,
        (fderiv ℝ (divergence (A.vel.u (projIcc (0 : ℝ) 1 zero_le_one τ)))
          (flowU A.vel t (projIcc (0 : ℝ) 1 zero_le_one τ) y)).comp
          (fderiv ℝ (flowU A.vel t (projIcc (0 : ℝ) 1 zero_le_one τ)) y) :=
    intervalIntegral.integral_congr fun τ _ ↦ (hF_fd y τ).fderiv
  rw [hd2_eq] at hd2
  rw [hlog_eq]; exact hd1.sub hd2

/-- Spatial Fréchet derivative formula for `logνDensity A t` along characteristics of `flowV`. -/
theorem hasFDerivAt_logνDensity {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : Euclid d) :
    HasFDerivAt (logνDensity A t)
      ((fderiv ℝ (fun x ↦ Real.log (A.ref.ν0Density x)) (flowV A.vel t 0 y)).comp
        (fderiv ℝ (flowV A.vel t 0) y) -
      ∫ τ in (0 : ℝ)..t,
        (fderiv ℝ (divergence (A.vel.v (Set.projIcc (0 : ℝ) 1 zero_le_one τ)))
          (flowV A.vel t (Set.projIcc (0 : ℝ) 1 zero_le_one τ) y)).comp
          (fderiv ℝ (flowV A.vel t (Set.projIcc (0 : ℝ) 1 zero_le_one τ)) y)) y :=
  hasFDerivAt_logμDensity (transferSymm A) ht y

/-- Spatial `C¹` regularity of `logμDensity A t` for `t ∈ [0, 1]`. -/
theorem contDiff_one_logμDensity {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContDiff ℝ 1 (logμDensity A t) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y ↦ (hasFDerivAt_logμDensity A ht y).differentiableAt, ?_⟩
  have hfun : fderiv ℝ (logμDensity A t) = fun y ↦
      (fderiv ℝ (fun x ↦ Real.log (A.ref.μ0Density x)) (flowU A.vel t 0 y)).comp
        (fderiv ℝ (flowU A.vel t 0) y) -
      ∫ τ in (0 : ℝ)..t,
        (fderiv ℝ (divergence (A.vel.u (projIcc (0 : ℝ) 1 zero_le_one τ)))
          (flowU A.vel t (projIcc (0 : ℝ) 1 zero_le_one τ) y)).comp
          (fderiv ℝ (flowU A.vel t (projIcc (0 : ℝ) 1 zero_le_one τ)) y) :=
    funext fun y ↦ (hasFDerivAt_logμDensity A ht y).fderiv
  rw [hfun]
  have h1 : Continuous fun y : Euclid d ↦
      (fderiv ℝ (fun x ↦ Real.log (A.ref.μ0Density x)) (flowU A.vel t 0 y)).comp
        (fderiv ℝ (flowU A.vel t 0) y) :=
    (((A.ref.log_μ0_contDiff.of_le (by norm_num)).continuous_fderiv one_ne_zero).comp
      (contDiff_flowU A.vel ht zero_mem_Icc01).continuous).clm_comp
      (((contDiff_flowU A.vel ht zero_mem_Icc01).of_le (by norm_num)).continuous_fderiv one_ne_zero)
  have h2 : Continuous fun y : Euclid d ↦ ∫ τ in (0 : ℝ)..t,
      (fderiv ℝ (divergence (A.vel.u (projIcc (0 : ℝ) 1 zero_le_one τ)))
        (flowU A.vel t (projIcc (0 : ℝ) 1 zero_le_one τ) y)).comp
        (fderiv ℝ (flowU A.vel t (projIcc (0 : ℝ) 1 zero_le_one τ)) y) :=
    continuous_intervalIntegral_param (((continuous_fderiv_div_u_proj A.vel).comp
      (continuous_snd.prodMk (continuous_flowU_pair A.vel ht))).clm_comp
      (continuous_fderiv_flowU_pair A.vel ht))
  exact h1.sub h2

/-- Spatial `C¹` regularity of `μDensity A t` for `t ∈ [0, 1]`. -/
theorem contDiff_one_μDensity {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContDiff ℝ 1 (μDensity A t) :=
  (Real.contDiff_exp.of_le le_top).comp (contDiff_one_logμDensity A ht)

/-- Spatial `C¹` regularity of `logνDensity A t` for `t ∈ [0, 1]`. -/
theorem contDiff_one_logνDensity {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContDiff ℝ 1 (logνDensity A t) :=
  contDiff_one_logμDensity (transferSymm A) ht

/-- Spatial `C¹` regularity of `νDensity A t` for `t ∈ [0, 1]`. -/
theorem contDiff_one_νDensity {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContDiff ℝ 1 (νDensity A t) :=
  contDiff_one_μDensity (transferSymm A) ht

/-- **Liouville pushforward identity** for `μMeasure`: for `t ∈ [0, 1]`,
`μMeasure A t = A.ref.μ0Measure.map (flowU A.vel 0 t)`. -/
theorem μMeasure_eq_map_flowU {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    μMeasure A t = A.ref.μ0Measure.map (flowU A.vel 0 t) := by
  set Φ := flowU A.vel 0 t
  have hΦ_c1 : ContDiff ℝ 1 Φ := (contDiff_flowU A.vel zero_mem_Icc01 ht).of_le (by norm_num)
  have hbij := bijOn_flowU A.vel zero_mem_Icc01 ht
  have hvol : A.Ω.vol = volume.restrict A.Ω.carrier := rfl
  have hμ0 : A.ref.μ0Measure =
      A.Ω.vol.withDensity (fun x ↦ ENNReal.ofReal (A.ref.μ0Density x)) := rfl
  refine Measure.ext fun s hs ↦ ?_
  rw [μMeasure, withDensity_apply _ hs, hvol, Measure.restrict_restrict hs,
    Measure.map_apply hΦ_c1.continuous.measurable hs, hμ0,
    withDensity_apply _ (hs.preimage hΦ_c1.continuous.measurable), hvol,
    Measure.restrict_restrict (hs.preimage hΦ_c1.continuous.measurable)]
  have himg : Φ '' (Φ ⁻¹' s ∩ A.Ω.carrier) = s ∩ A.Ω.carrier := Subset.antisymm
    (by rintro _ ⟨x, ⟨hxs, hxΩ⟩, rfl⟩; exact ⟨hxs, hbij.mapsTo hxΩ⟩)
    (fun y ⟨hys, hyΩ⟩ ↦ ⟨flowU A.vel t 0 y,
      ⟨by rw [mem_preimage]; simpa only [Φ, flowU_inv A.vel ht zero_mem_Icc01 y] using hys,
        flowU_mem A.vel ht zero_mem_Icc01 hyΩ⟩, flowU_inv A.vel ht zero_mem_Icc01 y⟩)
  rw [← himg, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    ((hs.preimage hΦ_c1.continuous.measurable).inter A.Ω.measurableSet)
    (fun x _ ↦ (hΦ_c1.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    (hbij.injOn.mono inter_subset_right)]
  refine setLIntegral_congr_fun ((hs.preimage hΦ_c1.continuous.measurable).inter A.Ω.measurableSet)
    fun x hx ↦ ?_
  have hdet := det_fderiv_flowU_eq_exp_integral_divergence A.vel ht x
  have hlog := logμDensity_flowU A ht x
  have hdet_pos : 0 < (fderiv ℝ Φ x).det := by
    change 0 < LinearMap.det (fderiv ℝ Φ x).toLinearMap
    rw [hdet]; exact Real.exp_pos _
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos hdet_pos]
  congr 1
  change LinearMap.det (fderiv ℝ Φ x).toLinearMap * Real.exp (logμDensity A t (Φ x)) = _
  rw [hdet, hlog, ← Real.exp_add, add_sub_cancel, Real.exp_log (A.ref.μ0_pos x hx.2)]

/-- **Liouville pushforward identity** for `νMeasure`: for `t ∈ [0, 1]`,
`νMeasure A t = A.ref.ν0Measure.map (flowV A.vel 0 t)`. -/
theorem νMeasure_eq_map_flowV {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    νMeasure A t = A.ref.ν0Measure.map (flowV A.vel 0 t) :=
  μMeasure_eq_map_flowU (transferSymm A) ht

/-- `μMeasure A t` is a probability measure for every `t ∈ [0, 1]`. -/
theorem isProbabilityMeasure_μMeasure {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (μMeasure A t) := by
  rw [μMeasure_eq_map_flowU A ht]; infer_instance

/-- `νMeasure A t` is a probability measure for every `t ∈ [0, 1]`. -/
theorem isProbabilityMeasure_νMeasure {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (νMeasure A t) :=
  isProbabilityMeasure_μMeasure (transferSymm A) ht

/-- Conservation of total mass `∫ x in A.Ω.carrier, μDensity A t x = 1` for `t ∈ [0, 1]`. -/
theorem μDensity_mass_one {d : ℕ} (A : TransferAssumptions d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in A.Ω.carrier, μDensity A t x = 1 := by
  have := isProbabilityMeasure_μMeasure A ht
  have hint : Integrable (μDensity A t) A.Ω.vol :=
    (contDiff_one_μDensity A ht).continuous.continuousOn.integrableOn_compact A.Ω.isCompact
  have hnn : 0 ≤ᵐ[A.Ω.vol] μDensity A t := Eventually.of_forall fun x ↦ (μDensity_pos A t x).le
  have h1 : ENNReal.ofReal (∫ x in A.Ω.carrier, μDensity A t x) = ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one, ← measure_univ (μ := μMeasure A t), μMeasure,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint hnn]; rfl
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦ (μDensity_pos A t x).le)
    zero_le_one).mp h1

/-- Conservation of total mass `∫ y in A.Ω.carrier, νDensity A t y = 1` for `t ∈ [0, 1]`. -/
theorem νDensity_mass_one {d : ℕ} (A : TransferAssumptions d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y in A.Ω.carrier, νDensity A t y = 1 :=
  μDensity_mass_one (transferSymm A) ht

/-- Source continuity-equation forcing term `ζ_t(x) = -∇ · u_t(x) - ⟨u_t(x), ∇ log μ_t(x)⟩`. -/
def forcingZeta {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (x : Euclid d) : ℝ :=
  -divergence (A.vel.u t) x - ⟪A.vel.u t x, gradient (logμDensity A t) x⟫_ℝ
/-- Unfolding identity for `forcingZeta`. -/
theorem forcingZeta_def {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (x : Euclid d) :
    forcingZeta A t x = -divergence (A.vel.u t) x - ⟪A.vel.u t x, gradient (logμDensity A t) x⟫_ℝ :=
  rfl
/-- Target continuity-equation forcing term `η_t(y) = -∇ · v_t(y) - ⟨v_t(y), ∇ log ν_t(y)⟩`. -/
def forcingEta {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (y : Euclid d) : ℝ :=
  -divergence (A.vel.v t) y - ⟪A.vel.v t y, gradient (logνDensity A t) y⟫_ℝ
/-- Unfolding identity for `forcingEta`. -/
theorem forcingEta_def {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (y : Euclid d) :
    forcingEta A t y = -divergence (A.vel.v t) y - ⟪A.vel.v t y, gradient (logνDensity A t) y⟫_ℝ :=
  rfl

/-- **Log-density continuity PDE** `∂_t log μ_t(x) = ζ_t(x)` on `[0, 1]`. -/
theorem hasDerivWithinAt_logμDensity {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Euclid d) :
    HasDerivWithinAt (fun s ↦ logμDensity A s x) (forcingZeta A t x) (Set.Icc 0 1) t := by
  let h : ℝ → ℝ → ℝ := fun s τ ↦
    divergence (A.vel.u (projIcc (0 : ℝ) 1 zero_le_one τ)) (flowU A.vel s τ x)
  have hident : ∀ s ∈ Icc (0 : ℝ) 1,
      logμDensity A s x = logμDensity A t (flowU A.vel s t x) + ∫ τ in s..t, h s τ := by
    intro s hs
    have hcont_s : Continuous fun τ : ℝ ↦
        divergence (A.vel.u (projIcc (0 : ℝ) 1 zero_le_one τ))
          (flowU A.vel s (projIcc (0 : ℝ) 1 zero_le_one τ) x) :=
      (continuous_div_u_proj A.vel).comp
        (continuous_id.prodMk ((continuous_flowU_pair A.vel hs).comp
          (continuous_const.prodMk continuous_id)))
    have hcomp_int : ∫ τ in (0 : ℝ)..t,
        divergence (A.vel.u (projIcc (0 : ℝ) 1 zero_le_one τ))
          (flowU A.vel t τ (flowU A.vel s t x)) =
        ∫ τ in (0 : ℝ)..t, h s τ :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        have hτ' : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc zero_mem_Icc01 ht hτ
        simp only [h, flowU_comp A.vel hs ht hτ' x]
    have hsplit : ∫ τ in (0 : ℝ)..t, h s τ =
        (∫ τ in (0 : ℝ)..s, h s τ) + ∫ τ in s..t, h s τ := by
      have hc1 : ∫ τ in (0 : ℝ)..s, h s τ = ∫ τ in (0 : ℝ)..s,
          divergence (A.vel.u (projIcc (0 : ℝ) 1 zero_le_one τ))
            (flowU A.vel s (projIcc (0 : ℝ) 1 zero_le_one τ) x) :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          simp only [h, projIcc_of_mem zero_le_one (uIcc_subset_Icc zero_mem_Icc01 hs hτ)]
      have hc2 : ∫ τ in s..t, h s τ = ∫ τ in s..t,
          divergence (A.vel.u (projIcc (0 : ℝ) 1 zero_le_one τ))
            (flowU A.vel s (projIcc (0 : ℝ) 1 zero_le_one τ) x) :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          simp only [h, projIcc_of_mem zero_le_one (uIcc_subset_Icc hs ht hτ)]
      have hc3 : ∫ τ in (0 : ℝ)..t, h s τ = ∫ τ in (0 : ℝ)..t,
          divergence (A.vel.u (projIcc (0 : ℝ) 1 zero_le_one τ))
            (flowU A.vel s (projIcc (0 : ℝ) 1 zero_le_one τ) x) :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          simp only [h, projIcc_of_mem zero_le_one (uIcc_subset_Icc zero_mem_Icc01 ht hτ)]
      rw [hc1, hc2, hc3]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcont_s.intervalIntegrable 0 s) (hcont_s.intervalIntegrable s t)).symm
    have hlogt : logμDensity A t (flowU A.vel s t x) =
        logμDensity A s x - ∫ τ in s..t, h s τ := by
      rw [logμDensity, flowU_comp A.vel hs ht zero_mem_Icc01 x, hcomp_int, hsplit, logμDensity]
      ring
    linarith
  have hinit : HasDerivWithinAt (fun s ↦ flowU A.vel s t x) (-A.vel.u t x) (Icc 0 1) t := by
    have hd := ODE.hasDerivWithinAt_nonautFlow_initTime ht ht A.vel.u_cont.continuousOn
      (vel_u_lip A.vel)
      (((contDiff_flowU A.vel ht ht).of_le (by norm_num)).differentiable one_ne_zero x)
    have hid : (fun y : Euclid d ↦ ODE.nonautFlow A.vel.u 0 1 t y t) = id :=
      funext fun y ↦ flowU_self A.vel ht y
    rw [hid, fderiv_id, ContinuousLinearMap.id_apply] at hd
    exact hd
  have hterm1 : HasDerivWithinAt (fun s ↦ logμDensity A t (flowU A.vel s t x))
      (-⟪A.vel.u t x, gradient (logμDensity A t) x⟫_ℝ) (Icc 0 1) t := by
    have hlog_fd : HasFDerivAt (logμDensity A t) (fderiv ℝ (logμDensity A t) x)
        (flowU A.vel t t x) := by
      rw [flowU_self A.vel ht x]
      exact ((contDiff_one_logμDensity A ht).differentiable one_ne_zero x).hasFDerivAt
    refine (HasFDerivAt.comp_hasDerivWithinAt (f := fun s ↦ flowU A.vel s t x)
      t hlog_fd hinit).congr_deriv ?_
    rw [map_neg, ← inner_gradient_left, real_inner_comm]
  have hterm2 : HasDerivWithinAt (fun s ↦ ∫ τ in s..t, h s τ)
      (-divergence (A.vel.u t) x) (Icc 0 1) t := by
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ₁, hδ₁, hdiv_close⟩ := Metric.continuousAt_iff.mp
      ((continuous_div_u_proj A.vel).continuousAt (x := (t, x))) c hc
    have hcont_s : ContinuousWithinAt (fun s ↦ flowU A.vel s t x) (Icc 0 1) t :=
      hinit.continuousWithinAt
    have hcont_τ : ContinuousWithinAt (fun τ ↦ flowU A.vel t τ x) (Icc 0 1) t :=
      ODE.continuousOn_nonautFlow ht A.vel.u_cont.continuousOn (vel_u_lip A.vel) x t ht
    set K := velLipConst A.vel
    have hK0 : 0 ≤ K := (velLipConst_spec A.vel).1
    have hη_pos : 0 < δ₁ / (2 * Real.exp K) := by positivity
    obtain ⟨δ₂, hδ₂, hs_close⟩ := Metric.continuousWithinAt_iff.mp hcont_s _ hη_pos
    obtain ⟨δ₃, hδ₃, hτ_close⟩ := Metric.continuousWithinAt_iff.mp hcont_τ (δ₁ / 2) (half_pos hδ₁)
    set δ := min δ₁ (min δ₂ δ₃)
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ)] with s hs hball
    rw [Metric.mem_ball, Real.dist_eq] at hball
    have hball1 : |s - t| < δ₁ := hball.trans_le (min_le_left _ _)
    have hball2 : |s - t| < δ₂ := hball.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hball3 : |s - t| < δ₃ := hball.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hsmul : (s - t) • (-divergence (A.vel.u t) x) = ∫ _ in s..t, divergence (A.vel.u t) x := by
      rw [intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]; ring
    have hint_s : IntervalIntegrable (h s) volume s t := by
      have hcont_s' : Continuous fun τ : ℝ ↦
          divergence (A.vel.u (projIcc (0 : ℝ) 1 zero_le_one τ))
            (flowU A.vel s (projIcc (0 : ℝ) 1 zero_le_one τ) x) :=
        (continuous_div_u_proj A.vel).comp
          (continuous_id.prodMk ((continuous_flowU_pair A.vel hs).comp
            (continuous_const.prodMk continuous_id)))
      refine (intervalIntegrable_congr (fun τ hτ ↦ ?_)).mp (hcont_s'.intervalIntegrable s t)
      simp only [h, projIcc_of_mem zero_le_one (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hτ))]
    rw [intervalIntegral.integral_same, sub_zero, hsmul,
      ← intervalIntegral.integral_sub hint_s intervalIntegrable_const]
    have hbound : ∀ τ ∈ uIoc s t, ‖h s τ - divergence (A.vel.u t) x‖ ≤ c := fun τ hτ ↦ by
      have hτIcc : τ ∈ uIcc s t := uIoc_subset_uIcc hτ
      have hτ01 : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc hs ht hτIcc
      have hτt : |τ - t| ≤ |s - t| := by
        rw [mem_uIcc] at hτIcc
        rcases hτIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact abs_le.mpr ⟨by linarith [le_abs_self (s - t), neg_le_abs (s - t)],
            by linarith [le_abs_self (s - t), neg_le_abs (s - t)]⟩
      have hdist_flow : dist (flowU A.vel s τ x) x < δ₁ := by
        calc dist (flowU A.vel s τ x) x
          _ ≤ dist (flowU A.vel s τ x) (flowU A.vel t τ x) + dist (flowU A.vel t τ x) x :=
              dist_triangle _ _ _
          _ = dist (flowU A.vel t τ (flowU A.vel s t x)) (flowU A.vel t τ x) +
                dist (flowU A.vel t τ x) (flowU A.vel t t x) := by
              rw [flowU_comp A.vel hs ht hτ01 x, flowU_self A.vel ht x]
          _ ≤ dist (flowU A.vel s t x) x * Real.exp (K * |τ - t|) +
                dist (flowU A.vel t τ x) (flowU A.vel t t x) :=
              add_le_add (ODE.dist_nonautFlow_self_le ht hτ01 A.vel.u_cont.continuousOn
                (vel_u_lip A.vel) _ _) le_rfl
          _ ≤ dist (flowU A.vel s t x) x * Real.exp K +
                dist (flowU A.vel t τ x) (flowU A.vel t t x) := by
              gcongr
              have hτt1 : |τ - t| ≤ 1 :=
                abs_le.mpr ⟨by linarith [hτ01.1, ht.2], by linarith [hτ01.2, ht.1]⟩
              exact (mul_le_mul_of_nonneg_left hτt1 hK0).trans_eq (mul_one K)
          _ < (δ₁ / (2 * Real.exp K)) * Real.exp K + δ₁ / 2 := by
              have h1 := hs_close hs (by rw [Real.dist_eq]; exact hball2)
              rw [flowU_self A.vel ht x] at h1
              have h2 := hτ_close hτ01 (by rw [Real.dist_eq]; exact hτt.trans_lt hball3)
              exact add_lt_add (mul_lt_mul_of_pos_right h1 (Real.exp_pos K)) h2
          _ = δ₁ := by field_simp [(Real.exp_pos K).ne']; ring
      have hpair : dist (τ, flowU A.vel s τ x) (t, x) < δ₁ := by
        rw [Prod.dist_eq, Real.dist_eq]
        exact max_lt (hτt.trans_lt hball1) hdist_flow
      have hcl := hdiv_close hpair
      rw [Real.dist_eq, projIcc_of_mem zero_le_one ht] at hcl
      simpa only [h, Real.norm_eq_abs] using hcl.le
    simpa only [Real.norm_eq_abs, abs_sub_comm s t] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
  exact ((hterm1.add hterm2).congr_deriv (by rw [forcingZeta]; ring)).congr hident (hident t ht)

/-- **Log-density continuity PDE** `∂_t log ν_t(y) = η_t(y)` on `[0, 1]`. -/
theorem hasDerivWithinAt_logνDensity {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : Euclid d) :
    HasDerivWithinAt (fun s ↦ logνDensity A s y) (forcingEta A t y) (Set.Icc 0 1) t :=
  hasDerivWithinAt_logμDensity (transferSymm A) ht y

/-- Continuity-equation forcing identity `ζ_t(x) = -∇ · (μ_t u_t)(x) / μ_t(x)`. -/
theorem forcingZeta_eq_neg_divergence_div {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Euclid d) :
    forcingZeta A t x = -divergence (fun z ↦ μDensity A t z • A.vel.u t z) x / μDensity A t x := by
  have hlog_d : DifferentiableAt ℝ (logμDensity A t) x :=
    (contDiff_one_logμDensity A ht).differentiable one_ne_zero x
  have hμ_d : DifferentiableAt ℝ (μDensity A t) x :=
    (contDiff_one_μDensity A ht).differentiable one_ne_zero x
  have hu_d : DifferentiableAt ℝ (A.vel.u t) x :=
    ((A.vel.u_contDiff t ht).of_le (by norm_num)).differentiable one_ne_zero x
  have hgrad_μ : gradient (μDensity A t) x = μDensity A t x • gradient (logμDensity A t) x := by
    have hf : fderiv ℝ (μDensity A t) x = μDensity A t x • fderiv ℝ (logμDensity A t) x := by
      have hfd := (Real.hasDerivAt_exp (logμDensity A t x)).comp_hasFDerivAt x hlog_d.hasFDerivAt
      exact hfd.fderiv
    rw [gradient, gradient, hf, map_smul]
  rw [divergence_smul hμ_d hu_d, hgrad_μ, inner_smul_left, real_inner_comm, forcingZeta]
  have hpos : μDensity A t x ≠ 0 := (μDensity_pos A t x).ne'
  simp only [conj_trivial]
  field_simp [hpos]; ring

/-- Continuity-equation forcing identity `η_t(y) = -∇ · (ν_t v_t)(y) / ν_t(y)`. -/
theorem forcingEta_eq_neg_divergence_div {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : Euclid d) :
    forcingEta A t y = -divergence (fun z ↦ νDensity A t z • A.vel.v t z) y / νDensity A t y :=
  forcingZeta_eq_neg_divergence_div (transferSymm A) ht y

/-- **Strong continuity PDE** `∂_t μ_t(x) = -∇ · (μ_t u_t)(x)` on `[0, 1]`. -/
theorem hasDerivWithinAt_μDensity {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Euclid d) :
    HasDerivWithinAt (fun s ↦ μDensity A s x)
      (-divergence (fun z ↦ μDensity A t z • A.vel.u t z) x) (Set.Icc 0 1) t := by
  refine ((hasDerivWithinAt_logμDensity A ht x).exp).congr_deriv ?_
  rw [← μDensity, forcingZeta_eq_neg_divergence_div A ht x,
    mul_div_cancel₀ _ (μDensity_pos A t x).ne']

/-- **Strong continuity PDE** `∂_t ν_t(y) = -∇ · (ν_t v_t)(y)` on `[0, 1]`. -/
theorem hasDerivWithinAt_νDensity {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : Euclid d) :
    HasDerivWithinAt (fun s ↦ νDensity A s y)
      (-divergence (fun z ↦ νDensity A t z • A.vel.v t z) y) (Set.Icc 0 1) t :=
  hasDerivWithinAt_μDensity (transferSymm A) ht y

end Papers.arxiv_2605_11944
