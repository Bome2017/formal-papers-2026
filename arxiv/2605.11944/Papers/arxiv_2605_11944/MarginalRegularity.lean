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

public import Papers.arxiv_2605_11944.MarginalFlows

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Marginal Density Bounds, Score Bounds, and Temporal Log-Density Regularity

This module formalizes in Lean with standard Lean axioms the uniform non-degeneracy bounds,
uniform score and forcing bounds, joint spatiotemporal continuity, and temporal log-density
Lipschitz regularity for `arXiv:2605.11944`. Spatial and temporal Lipschitz regularity of the
marginal scores and forcing terms under `HasLipschitzDivGrad` is established in
`Papers/arxiv-2605.11944/ScoreRegularity.lean`.

## Main declarations

- `Papers.«arxiv-2605.11944».cμMin`, `Papers.«arxiv-2605.11944».cμMax`,
  `Papers.«arxiv-2605.11944».cνMin`, `Papers.«arxiv-2605.11944».cνMax`,
  `Papers.«arxiv-2605.11944».abs_logμDensity_le`, `Papers.«arxiv-2605.11944».abs_logνDensity_le`,
  `Papers.«arxiv-2605.11944».density_bounds`.
- `Papers.«arxiv-2605.11944».scoreBound`,
  `Papers.«arxiv-2605.11944».norm_gradient_logDensity_le_scoreBound`,
  `Papers.«arxiv-2605.11944».exists_uniform_score_bound`,
  `Papers.«arxiv-2605.11944».abs_logμDensity_sub_le`,
  `Papers.«arxiv-2605.11944».abs_logνDensity_sub_le`.
- `Papers.«arxiv-2605.11944».forcingSupBound`, `Papers.«arxiv-2605.11944».abs_forcing_le`,
  `Papers.«arxiv-2605.11944».continuousOn_gradient_logμDensity`,
  `Papers.«arxiv-2605.11944».continuousOn_gradient_logνDensity`,
  `Papers.«arxiv-2605.11944».continuousOn_forcingZeta`,
  `Papers.«arxiv-2605.11944».continuousOn_forcingEta`,
  `Papers.«arxiv-2605.11944».logTimeLipConst`,
  `Papers.«arxiv-2605.11944».temporal_log_density_lipschitz`.

## Source correspondence

- `main.tex`: Appendix C (`\label{lem:density_bounds}`,
  `\label{lem:temporal_marginal_regularity}`).

## Formalization notes

- `main.tex`, Appendix C (`\label{lem:density_bounds}`,
  `\label{lem:score_time_lip}`) and Appendix F.2 (`\label{lem:forcing_regularity}`): spatial `C²`
  regularity of `(u_t, v_t)` yields positive density bounds, uniform score and forcing bounds,
  joint continuity, and temporal log-density Lipschitzness under `TransferAssumptions` alone,
  whereas spatial and temporal Lipschitz continuity of `∇ log μ_t`, `∇ log ν_t`, `ζ_t`, and `η_t`
  require `HasLipschitzDivGrad` (`Papers/arxiv-2605.11944/ScoreRegularity.lean`; see
  `Papers/arxiv-2605.11944/README.md`).
-/

public section

noncomputable section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_11944

/-! ### 0. Internal symmetry and flow-derivative helpers -/

private lemma zero_mem_Icc01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one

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

private lemma velLipConst_exists {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ x y : Euclid d,
        ‖vel.u t x - vel.u t y‖ ≤ K * ‖x - y‖ ∧ ‖vel.v t x - vel.v t y‖ ≤ K * ‖x - y‖) ∧
      ∀ x : Euclid d,
        ‖fderiv ℝ (vel.u t) x‖ ≤ K ∧ ‖iteratedFDeriv ℝ 2 (vel.u t) x‖ ≤ K ∧
        ‖fderiv ℝ (vel.v t) x‖ ≤ K ∧ ‖iteratedFDeriv ℝ 2 (vel.v t) x‖ ≤ K :=
  vel.global_spatial_bound

private def velLipConst {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) : ℝ := Classical.choose (velLipConst_exists vel)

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
  Classical.choose_spec (velLipConst_exists vel)

private lemma vel_u_lip {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω) :
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x y : Euclid d,
      ‖vel.u τ x - vel.u τ y‖ ≤ velLipConst vel * ‖x - y‖ :=
  fun τ hτ x y ↦ (((velLipConst_spec vel).2 τ hτ).1 x y).1

private lemma norm_gradient_eq_norm_fderiv {d : ℕ} (g : Euclid d → ℝ) (x : Euclid d) :
    ‖gradient g x‖ = ‖fderiv ℝ g x‖ := by
  have hg : gradient g x = (InnerProductSpace.toDual ℝ (Euclid d)).symm (fderiv ℝ g x) := rfl
  rw [hg, LinearIsometryEquiv.norm_map]

private lemma norm_gradient_sub_eq_norm_fderiv_sub {d : ℕ} (g : Euclid d → ℝ) (x y : Euclid d) :
    ‖gradient g x - gradient g y‖ = ‖fderiv ℝ g x - fderiv ℝ g y‖ := by
  have hg : ∀ z, gradient g z = (InnerProductSpace.toDual ℝ (Euclid d)).symm (fderiv ℝ g z) :=
    fun _ ↦ rfl
  rw [hg x, hg y, ← map_sub, LinearIsometryEquiv.norm_map]

/-- Uniform pointwise bounds for `vel.u`, `fderiv ℝ (vel.u t)`, `divergence (vel.u t)`, and
`gradient (divergence (vel.u t))` by `vel.C_uv` on `Ω.carrier`. -/
theorem u_bounds_on_carrier {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {x : Euclid d} (hx : x ∈ Ω.carrier) :
    ‖vel.u t x‖ ≤ vel.C_uv ∧ ‖fderiv ℝ (vel.u t) x‖ ≤ vel.C_uv ∧
      |divergence (vel.u t) x| ≤ vel.C_uv ∧
      ‖gradient (divergence (vel.u t)) x‖ ≤ vel.C_uv := by
  have hc2 := vel.u_contDiff t ht
  have hc1 : ContDiff ℝ 1 (vel.u t) := hc2.of_le (by norm_num)
  have hle : c1VecNormOn Ω.carrier (vel.u t) ≤ vel.C_uv :=
    (c1VecNormOn_le_c2VecNormOn Ω.carrier (vel.u t)).trans (vel.u_c2_le ht)
  exact ⟨(norm_le_c1VecNormOn Ω.isCompact hc1 hx).trans hle,
    (norm_fderiv_le_c1VecNormOn Ω.isCompact hc1 hx).trans hle,
    (abs_divergence_le_c1VecNormOn Ω.isCompact hc1 hx).trans hle,
    (norm_gradient_divergence_le_c2VecNormOn Ω.isCompact hc2 hx).trans (vel.u_c2_le ht)⟩

private lemma u_lip_on_carrier {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {x y : Euclid d} (hx : x ∈ Ω.carrier) (hy : y ∈ Ω.carrier) :
    ‖vel.u t x - vel.u t y‖ ≤ vel.C_uv * ‖x - y‖ := by
  have hd : Differentiable ℝ (vel.u t) :=
    ((vel.u_contDiff t ht).of_le (by norm_num)).differentiable one_ne_zero
  exact Ω.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hd z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ (u_bounds_on_carrier vel ht hz).2.1) hy hx

/-- Uniform spatial Lipschitz bound `exp C_uv` for `flowU vel t s` on `Ω.carrier`. -/
theorem norm_flowU_sub_le_on_carrier {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) {x y : Euclid d} (hx : x ∈ Ω.carrier) (hy : y ∈ Ω.carrier) :
    ‖flowU vel t s x - flowU vel t s y‖ ≤ Real.exp vel.C_uv * ‖x - y‖ := by
  have hsub : Icc (min t s) (max t s) ⊆ Icc (0 : ℝ) 1 := fun r hr ↦
    ⟨(le_min ht.1 hs.1).trans hr.1, hr.2.trans (max_le ht.2 hs.2)⟩
  have hf_eq (z : Euclid d) : (fun r ↦ flowU vel t r z) = ODE.nonautFlow vel.u 0 1 t z :=
    funext fun r ↦ flowU_def vel t r z
  have hcont (z : Euclid d) : ContinuousOn (fun r ↦ flowU vel t r z) (Icc (0 : ℝ) 1) := by
    rw [hf_eq z]; exact ODE.continuousOn_nonautFlow ht vel.u_cont.continuousOn (vel_u_lip vel) z
  have hder (z : Euclid d) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun τ ↦ flowU vel t τ z) (vel.u r (flowU vel t r z)) r := by
    rw [hf_eq z, flowU_def]
    exact ODE.hasDerivAt_nonautFlow ht vel.u_cont.continuousOn (vel_u_lip vel) z hr
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun r ↦ flowU vel t r x - flowU vel t r y)
    (f' := fun r ↦ vel.u r (flowU vel t r x) - vel.u r (flowU vel t r y))
    (a := min t s) (b := max t s) (t₀ := t) (δ := ‖x - y‖) (K := vel.C_uv) (ε := 0)
    ⟨min_le_left _ _, le_max_left _ _⟩ ((hcont x).sub (hcont y) |>.mono hsub)
    (fun r hr ↦ (hder x ⟨lt_of_le_of_lt (le_min ht.1 hs.1) hr.1,
      lt_of_lt_of_le hr.2 (max_le ht.2 hs.2)⟩).sub
      (hder y ⟨lt_of_le_of_lt (le_min ht.1 hs.1) hr.1,
        lt_of_lt_of_le hr.2 (max_le ht.2 hs.2)⟩))
    (by simp [flowU_self vel ht])
    (fun r hr ↦ by
      have hr' : r ∈ Icc (0 : ℝ) 1 := hsub (Ioo_subset_Icc_self hr)
      simpa only [add_zero] using
        u_lip_on_carrier vel hr' (flowU_mem vel ht hr' hx) (flowU_mem vel ht hr' hy))
    s ⟨min_le_right _ _, le_max_right _ _⟩
  have habs : |s - t| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  rw [gronwallBound_ε0, mul_comm ‖x - y‖] at hgr
  exact hgr.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left habs vel.hC_uv_nonneg).trans_eq (mul_one _))) (norm_nonneg _))

/-! ### 1. Uniform density, score, and forcing bounds, continuity, and log time-Lipschitzness -/

/-- Uniform positive lower bound `exp (-(C_μν + C_uv))` for the source marginal density `μ_t`. -/
def cμMin {d : ℕ} (A : TransferAssumptions d) : ℝ := Real.exp (-(A.ref.C_μν + A.vel.C_uv))

/-- Unfolding identity for `cμMin`. -/
theorem cμMin_def {d : ℕ} (A : TransferAssumptions d) :
    cμMin A = Real.exp (-(A.ref.C_μν + A.vel.C_uv)) := by rfl

/-- Strict positivity of `cμMin`. -/
theorem cμMin_pos {d : ℕ} (A : TransferAssumptions d) : 0 < cμMin A := Real.exp_pos _

/-- Uniform finite upper bound `exp (C_μν + C_uv)` for the source marginal density `μ_t`. -/
def cμMax {d : ℕ} (A : TransferAssumptions d) : ℝ := Real.exp (A.ref.C_μν + A.vel.C_uv)

/-- Unfolding identity for `cμMax`. -/
theorem cμMax_def {d : ℕ} (A : TransferAssumptions d) :
    cμMax A = Real.exp (A.ref.C_μν + A.vel.C_uv) := by rfl

/-- Strict positivity of `cμMax`. -/
theorem cμMax_pos {d : ℕ} (A : TransferAssumptions d) : 0 < cμMax A := Real.exp_pos _

/-- Uniform positive lower bound `exp (-(C_μν + C_uv))` for the target marginal density `ν_t`. -/
def cνMin {d : ℕ} (A : TransferAssumptions d) : ℝ := Real.exp (-(A.ref.C_μν + A.vel.C_uv))

/-- Unfolding identity for `cνMin`. -/
theorem cνMin_def {d : ℕ} (A : TransferAssumptions d) :
    cνMin A = Real.exp (-(A.ref.C_μν + A.vel.C_uv)) := by rfl

/-- Strict positivity of `cνMin`. -/
theorem cνMin_pos {d : ℕ} (A : TransferAssumptions d) : 0 < cνMin A := Real.exp_pos _

/-- Uniform finite upper bound `exp (C_μν + C_uv)` for the target marginal density `ν_t`. -/
def cνMax {d : ℕ} (A : TransferAssumptions d) : ℝ := Real.exp (A.ref.C_μν + A.vel.C_uv)

/-- Unfolding identity for `cνMax`. -/
theorem cνMax_def {d : ℕ} (A : TransferAssumptions d) :
    cνMax A = Real.exp (A.ref.C_μν + A.vel.C_uv) := by rfl

/-- Strict positivity of `cνMax`. -/
theorem cνMax_pos {d : ℕ} (A : TransferAssumptions d) : 0 < cνMax A := Real.exp_pos _

/-- Uniform `L^∞` bound `|log μ_t(y)| ≤ C_μν + C_uv` for `t ∈ [0, 1]` and `y ∈ A.Ω.carrier`. -/
theorem abs_logμDensity_le {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {y : Euclid d} (hy : y ∈ A.Ω.carrier) :
    |logμDensity A t y| ≤ A.ref.C_μν + A.vel.C_uv := by
  rw [logμDensity_def]
  have hx0 : flowU A.vel t 0 y ∈ A.Ω.carrier := flowU_mem A.vel ht zero_mem_Icc01 hy
  have h1 : |Real.log (A.ref.μ0Density (flowU A.vel t 0 y))| ≤ A.ref.C_μν :=
    (c2ScalarNormOn_bounds A.Ω.isCompact A.ref.log_μ0_contDiff hx0).1.trans A.ref.log_μ0_c2_le
  have hint : ‖∫ τ in (0 : ℝ)..t,
      divergence (A.vel.u (Set.projIcc (0 : ℝ) 1 zero_le_one τ)) (flowU A.vel t τ y)‖ ≤
      A.vel.C_uv := by
    have habs : |t - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := A.vel.C_uv)
      fun τ hτ ↦ ?_).trans ((mul_le_mul_of_nonneg_left habs A.vel.hC_uv_nonneg).trans_eq
        (mul_one _))
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc zero_mem_Icc01 ht (uIoc_subset_uIcc hτ)
    rw [projIcc_of_mem zero_le_one hτ', Real.norm_eq_abs]
    exact (u_bounds_on_carrier A.vel hτ' (flowU_mem A.vel ht hτ' hy)).2.2.1
  rw [Real.norm_eq_abs] at hint
  exact (abs_sub _ _).trans (add_le_add h1 hint)

/-- Uniform `L^∞` bound `|log ν_t(y)| ≤ C_μν + C_uv` for `t ∈ [0, 1]` and `y ∈ A.Ω.carrier`. -/
theorem abs_logνDensity_le {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {y : Euclid d} (hy : y ∈ A.Ω.carrier) :
    |logνDensity A t y| ≤ A.ref.C_μν + A.vel.C_uv :=
  abs_logμDensity_le (transferSymm A) ht hy

/-- Two-sided uniform positive density bounds `cμMin ≤ μ_t ≤ cμMax` and `cνMin ≤ ν_t ≤ cνMax`
for `t ∈ [0, 1]` and `x ∈ A.Ω.carrier`. -/
theorem density_bounds {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : Euclid d} (hx : x ∈ A.Ω.carrier) :
    cμMin A ≤ μDensity A t x ∧ μDensity A t x ≤ cμMax A ∧
      cνMin A ≤ νDensity A t x ∧ νDensity A t x ≤ cνMax A := by
  have hμ := abs_le.mp (abs_logμDensity_le A ht hx)
  have hν := abs_le.mp (abs_logνDensity_le A ht hx)
  rw [μDensity_def, νDensity_def, cμMin_def, cμMax_def, cνMin_def, cνMax_def]
  exact ⟨Real.exp_le_exp.mpr hμ.1, Real.exp_le_exp.mpr hμ.2,
    Real.exp_le_exp.mpr hν.1, Real.exp_le_exp.mpr hν.2⟩

/-- Uniform score bound constant `(C_μν + C_uv) * exp C_uv`. -/
def scoreBound {d : ℕ} (A : TransferAssumptions d) : ℝ :=
  (A.ref.C_μν + A.vel.C_uv) * Real.exp A.vel.C_uv

/-- Unfolding identity for `scoreBound`. -/
theorem scoreBound_def {d : ℕ} (A : TransferAssumptions d) :
    scoreBound A = (A.ref.C_μν + A.vel.C_uv) * Real.exp A.vel.C_uv := by rfl

/-- Nonnegativity of `scoreBound`. -/
theorem scoreBound_nonneg {d : ℕ} (A : TransferAssumptions d) : 0 ≤ scoreBound A :=
  mul_nonneg (add_nonneg A.ref.hC_μν_nonneg A.vel.hC_uv_nonneg) (Real.exp_pos _).le

/-- Uniform Jacobian operator-norm bound `‖fderiv ℝ (flowU vel t s) y‖ ≤ exp C_uv` on
`Ω.carrier`. -/
theorem norm_fderiv_flowU_le_exp {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) {y : Euclid d} (hy : y ∈ Ω.carrier) :
    ‖fderiv ℝ (flowU vel t s) y‖ ≤ Real.exp vel.C_uv := by
  have hlip : LipschitzOnWith (Real.exp vel.C_uv).toNNReal (flowU vel t s) Ω.carrier :=
    LipschitzOnWith.of_dist_le_mul fun x hx z hz ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le]
      exact norm_flowU_sub_le_on_carrier vel ht hs hx hz
  have hint : ∀ z ∈ interior Ω.carrier, ‖fderiv ℝ (flowU vel t s) z‖ ≤ Real.exp vel.C_uv :=
    fun z hz ↦ (norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hz) hlip).trans_eq
      (Real.coe_toNNReal _ (Real.exp_pos _).le)
  have hcont : Continuous fun z : Euclid d ↦ ‖fderiv ℝ (flowU vel t s) z‖ :=
    (((contDiff_flowU vel ht hs).of_le (by norm_num)).continuous_fderiv one_ne_zero).norm
  have hcl : closure (interior Ω.carrier) ⊆
      {z | ‖fderiv ℝ (flowU vel t s) z‖ ≤ Real.exp vel.C_uv} :=
    closure_minimal hint (isClosed_le hcont continuous_const)
  rw [Ω.convex.closure_interior_eq_closure_of_nonempty_interior Ω.interior_nonempty,
    Ω.isCompact.isClosed.closure_eq] at hcl
  exact hcl hy

private lemma norm_gradient_logμDensity_le_scoreBound {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {y : Euclid d} (hy : y ∈ A.Ω.carrier) :
    ‖gradient (logμDensity A t) y‖ ≤ scoreBound A := by
  rw [norm_gradient_eq_norm_fderiv, (hasFDerivAt_logμDensity A ht y).fderiv]
  have hx0 : flowU A.vel t 0 y ∈ A.Ω.carrier := flowU_mem A.vel ht zero_mem_Icc01 hy
  have hlog0 : ‖fderiv ℝ (fun x ↦ Real.log (A.ref.μ0Density x)) (flowU A.vel t 0 y)‖ ≤
      A.ref.C_μν := by
    rw [← norm_gradient_eq_norm_fderiv]
    exact (c2ScalarNormOn_bounds A.Ω.isCompact A.ref.log_μ0_contDiff hx0).2.1.trans
      A.ref.log_μ0_c2_le
  have hterm1 :
      ‖(fderiv ℝ (fun x ↦ Real.log (A.ref.μ0Density x)) (flowU A.vel t 0 y)).comp
        (fderiv ℝ (flowU A.vel t 0) y)‖ ≤ A.ref.C_μν * Real.exp A.vel.C_uv :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hlog0 (norm_fderiv_flowU_le_exp A.vel ht zero_mem_Icc01 hy)
        (norm_nonneg _) A.ref.hC_μν_nonneg)
  have hterm2 : ‖∫ τ in (0 : ℝ)..t,
      (fderiv ℝ (divergence (A.vel.u (Set.projIcc (0 : ℝ) 1 zero_le_one τ)))
        (flowU A.vel t (Set.projIcc (0 : ℝ) 1 zero_le_one τ) y)).comp
        (fderiv ℝ (flowU A.vel t (Set.projIcc (0 : ℝ) 1 zero_le_one τ)) y)‖ ≤
      A.vel.C_uv * Real.exp A.vel.C_uv := by
    have habs : |t - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := A.vel.C_uv * Real.exp A.vel.C_uv) fun τ hτ ↦ ?_).trans
      ((mul_le_mul_of_nonneg_left habs
        (mul_nonneg A.vel.hC_uv_nonneg (Real.exp_pos _).le)).trans_eq (mul_one _))
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc zero_mem_Icc01 ht (uIoc_subset_uIcc hτ)
    rw [projIcc_of_mem zero_le_one hτ']
    have hz : flowU A.vel t τ y ∈ A.Ω.carrier := flowU_mem A.vel ht hτ' hy
    have hdiv : ‖fderiv ℝ (divergence (A.vel.u τ)) (flowU A.vel t τ y)‖ ≤ A.vel.C_uv := by
      rw [← norm_gradient_eq_norm_fderiv]
      exact (u_bounds_on_carrier A.vel hτ' hz).2.2.2
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hdiv (norm_fderiv_flowU_le_exp A.vel ht hτ' hy)
        (norm_nonneg _) A.vel.hC_uv_nonneg)
  exact (norm_sub_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by rw [scoreBound]; ring))

/-- Uniform score bound `‖∇ log μ_t(y)‖ ≤ scoreBound A` and `‖∇ log ν_t(y)‖ ≤ scoreBound A`
for `t ∈ [0, 1]` and `y ∈ A.Ω.carrier`. -/
theorem norm_gradient_logDensity_le_scoreBound {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {y : Euclid d} (hy : y ∈ A.Ω.carrier) :
    ‖gradient (logμDensity A t) y‖ ≤ scoreBound A ∧
      ‖gradient (logνDensity A t) y‖ ≤ scoreBound A :=
  ⟨norm_gradient_logμDensity_le_scoreBound A ht hy,
    norm_gradient_logμDensity_le_scoreBound (transferSymm A) ht hy⟩

/-- Existence of a uniform score bound `C_score ≥ 0` on `[0, 1] × A.Ω.carrier`. -/
theorem exists_uniform_score_bound {d : ℕ} (A : TransferAssumptions d) :
    ∃ C_score : ℝ, 0 ≤ C_score ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ A.Ω.carrier,
      ‖gradient (logμDensity A t) y‖ ≤ C_score ∧ ‖gradient (logνDensity A t) y‖ ≤ C_score :=
  ⟨scoreBound A, scoreBound_nonneg A, fun _ ht _ hy ↦
    norm_gradient_logDensity_le_scoreBound A ht hy⟩

/-- Uniform spatial Lipschitz bound for `logμDensity A t` on `A.Ω.carrier`. -/
theorem abs_logμDensity_sub_le {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x y : Euclid d}
    (hx : x ∈ A.Ω.carrier) (hy : y ∈ A.Ω.carrier) :
    |logμDensity A t x - logμDensity A t y| ≤ scoreBound A * ‖x - y‖ := by
  have hd : Differentiable ℝ (logμDensity A t) :=
    (contDiff_one_logμDensity A ht).differentiable one_ne_zero
  simpa only [Real.norm_eq_abs] using
    A.Ω.convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hd z)
      (fun z hz ↦ by
        rw [← norm_gradient_eq_norm_fderiv]
        exact norm_gradient_logμDensity_le_scoreBound A ht hz) hy hx

/-- Uniform spatial Lipschitz bound for `logνDensity A t` on `A.Ω.carrier`. -/
theorem abs_logνDensity_sub_le {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x y : Euclid d}
    (hx : x ∈ A.Ω.carrier) (hy : y ∈ A.Ω.carrier) :
    |logνDensity A t x - logνDensity A t y| ≤ scoreBound A * ‖x - y‖ :=
  abs_logμDensity_sub_le (transferSymm A) ht hx hy

/-! ### 2. Uniform forcing bounds, temporal log-density Lipschitzness, and joint continuity -/

/-- Uniform supremum bound constant `C_uv * (1 + scoreBound A)` for forcing terms `ζ_t, η_t`. -/
def forcingSupBound {d : ℕ} (A : TransferAssumptions d) : ℝ :=
  A.vel.C_uv * (1 + scoreBound A)

/-- Unfolding identity for `forcingSupBound`. -/
theorem forcingSupBound_def {d : ℕ} (A : TransferAssumptions d) :
    forcingSupBound A = A.vel.C_uv * (1 + scoreBound A) := by rfl

/-- Nonnegativity of `forcingSupBound`. -/
theorem forcingSupBound_nonneg {d : ℕ} (A : TransferAssumptions d) : 0 ≤ forcingSupBound A :=
  mul_nonneg A.vel.hC_uv_nonneg (by linarith [scoreBound_nonneg A])

private lemma abs_forcingZeta_le {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : Euclid d} (hx : x ∈ A.Ω.carrier) :
    |forcingZeta A t x| ≤ forcingSupBound A := by
  rw [forcingZeta_def]
  have hub := u_bounds_on_carrier A.vel ht hx
  have hsc := norm_gradient_logμDensity_le_scoreBound A ht hx
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  calc |divergence (A.vel.u t) x| + |⟪A.vel.u t x, gradient (logμDensity A t) x⟫_ℝ|
    _ ≤ A.vel.C_uv + ‖A.vel.u t x‖ * ‖gradient (logμDensity A t) x‖ :=
        add_le_add hub.2.2.1 (abs_real_inner_le_norm _ _)
    _ ≤ A.vel.C_uv + A.vel.C_uv * scoreBound A :=
        add_le_add le_rfl (mul_le_mul hub.1 hsc (norm_nonneg _) A.vel.hC_uv_nonneg)
    _ = forcingSupBound A := by rw [forcingSupBound]; ring

/-- Uniform `L^∞` bounds `|ζ_t(x)| ≤ forcingSupBound A` and `|η_t(x)| ≤ forcingSupBound A`
for `t ∈ [0, 1]` and `x ∈ A.Ω.carrier`. -/
theorem abs_forcing_le {d : ℕ} (A : TransferAssumptions d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : Euclid d} (hx : x ∈ A.Ω.carrier) :
    |forcingZeta A t x| ≤ forcingSupBound A ∧ |forcingEta A t x| ≤ forcingSupBound A :=
  ⟨abs_forcingZeta_le A ht hx, abs_forcingZeta_le (transferSymm A) ht hx⟩

/-- Uniform temporal Lipschitz constant `2 * forcingSupBound A` for the sum of log-density
supremum differences. -/
def logTimeLipConst {d : ℕ} (A : TransferAssumptions d) : ℝ :=
  2 * forcingSupBound A

/-- Unfolding identity for `logTimeLipConst`. -/
theorem logTimeLipConst_def {d : ℕ} (A : TransferAssumptions d) :
    logTimeLipConst A = 2 * forcingSupBound A := by rfl

/-- Nonnegativity of `logTimeLipConst`. -/
theorem logTimeLipConst_nonneg {d : ℕ} (A : TransferAssumptions d) : 0 ≤ logTimeLipConst A :=
  mul_nonneg zero_le_two (forcingSupBound_nonneg A)

private lemma norm_image_sub_le_of_norm_hasDerivWithin_le_Icc {f f' : ℝ → ℝ} {C : ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc 0 1) s)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, |f' s| ≤ C) {r t : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |f r - f t| ≤ C * |r - t| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun s hs ↦ (hf s hs).hasFDerivWithinAt)
      (fun s hs ↦ (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun u ↦ by
        simp [mul_comm]).trans (hC s hs)) ht hr

/-- Uniform temporal Lipschitz regularity of the marginal log-densities `log μ_t` and `log ν_t`
on `A.Ω.carrier` for `r, t ∈ [0, 1]`. -/
theorem temporal_log_density_lipschitz {d : ℕ} (A : TransferAssumptions d)
    {r t : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    supNormOn A.Ω.carrier (fun x ↦ logμDensity A r x - logμDensity A t x) +
      supNormOn A.Ω.carrier (fun y ↦ logνDensity A r y - logνDensity A t y) ≤
    logTimeLipConst A * |r - t| := by
  have hbound : 0 ≤ forcingSupBound A * |r - t| :=
    mul_nonneg (forcingSupBound_nonneg A) (abs_nonneg _)
  have hμ : supNormOn A.Ω.carrier (fun x ↦ logμDensity A r x - logμDensity A t x) ≤
      forcingSupBound A * |r - t| :=
    supNormOn_le_of_forall_le hbound fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact norm_image_sub_le_of_norm_hasDerivWithin_le_Icc
        (fun s hs ↦ hasDerivWithinAt_logμDensity A hs x)
        (fun s hs ↦ (abs_forcing_le A hs hx).1) hr ht
  have hν : supNormOn A.Ω.carrier (fun y ↦ logνDensity A r y - logνDensity A t y) ≤
      forcingSupBound A * |r - t| :=
    supNormOn_le_of_forall_le hbound fun y hy ↦ by
      rw [Real.norm_eq_abs]
      exact norm_image_sub_le_of_norm_hasDerivWithin_le_Icc
        (fun s hs ↦ hasDerivWithinAt_logνDensity A hs y)
        (fun s hs ↦ (abs_forcing_le A hs hy).2) hr ht
  exact (add_le_add hμ hν).trans_eq (by rw [logTimeLipConst]; ring)

private lemma norm_fderiv_flowU_le_exp_global {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (y : Euclid d) :
    ‖fderiv ℝ (flowU vel t s) y‖ ≤ Real.exp (velLipConst vel) := by
  have habs : |s - t| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  exact (ODE.norm_fderiv_nonautFlow_le ht hs vel.u_cont.continuousOn (vel_u_lip vel) y).trans
    (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_left habs (velLipConst_spec vel).1).trans_eq (mul_one _)))

private lemma exists_flowU_zero_iterated2_bound {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : Euclid d,
      ‖iteratedFDeriv ℝ 2 (flowU vel 0 s) z‖ ≤ C := by
  set K := velLipConst vel
  have hK0 : 0 ≤ K := (velLipConst_spec vel).1
  obtain ⟨C₀, hC₀, hbd⟩ := ODE.norm_iteratedFDeriv_nonautFlow_le (a := (0 : ℝ)) (b := 1)
    hK0 hK0 zero_mem_Icc01 (k := 2) (by decide) vel.u_contDiff
    (fun j hj ↦ vel.u_iterated_cont j (by exact_mod_cast hj))
    (fun τ hτ y ↦ (((velLipConst_spec vel).2 τ hτ).2 y).1)
    (fun j hj1 hj2 τ hτ y ↦ by
      have hj_cases : j = 1 ∨ j = 2 := by omega
      rcases hj_cases with rfl | rfl
      · rw [norm_iteratedFDeriv_one]; exact (((velLipConst_spec vel).2 τ hτ).2 y).1
      · exact (((velLipConst_spec vel).2 τ hτ).2 y).2.1)
  refine ⟨C₀ * Real.exp (4 * K), mul_nonneg hC₀ (Real.exp_pos _).le, fun s hs z ↦ ?_⟩
  have habs : |s - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hs.1]; exact hs.2
  refine (hbd s hs z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀)
  norm_num
  calc 4 * K * |s| ≤ 4 * K * 1 :=
        mul_le_mul_of_nonneg_left (by simpa only [sub_zero] using habs) (by positivity)
    _ = 4 * K := mul_one _

private lemma norm_clm_comp_sub_comp_le {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (A₁ A₂ : F →L[ℝ] G) (B₁ B₂ : E →L[ℝ] F) :
    ‖A₁.comp B₁ - A₂.comp B₂‖ ≤ ‖A₁ - A₂‖ * ‖B₁‖ + ‖A₂‖ * ‖B₁ - B₂‖ := by
  have h : A₁.comp B₁ - A₂.comp B₂ = (A₁ - A₂).comp B₁ + A₂.comp (B₁ - B₂) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_; simp
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
    (ContinuousLinearMap.opNorm_comp_le _ _))

/-- Uniform spatial Lipschitz bound for the flow Jacobian `fderiv ℝ (flowU vel t s)` on
`Euclid d`. -/
theorem exists_fderiv_flowU_space_lip {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x y : Euclid d,
      ‖fderiv ℝ (flowU vel t s) x - fderiv ℝ (flowU vel t s) y‖ ≤ L * ‖x - y‖ := by
  set K := velLipConst vel
  have hK0 : 0 ≤ K := (velLipConst_spec vel).1
  obtain ⟨C, hC0, hC⟩ := exists_flowU_zero_iterated2_bound vel
  have h0_lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x y : Euclid d,
      ‖fderiv ℝ (flowU vel 0 s) x - fderiv ℝ (flowU vel 0 s) y‖ ≤ C * ‖x - y‖ :=
    fun s hs x y ↦ by
      have hd : Differentiable ℝ (fderiv ℝ (flowU vel 0 s)) :=
        ((contDiff_flowU vel zero_mem_Icc01 hs).fderiv_right (m := 1) (by norm_num)).differentiable
          one_ne_zero
      refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hd z)
        (fun z _ ↦ ?_) (mem_univ y) (mem_univ x)
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact hC s hs z
  have hflow_lip : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ x y : Euclid d,
      ‖flowU vel a b x - flowU vel a b y‖ ≤ Real.exp K * ‖x - y‖ :=
    fun a ha b hb x y ↦ by
      have habs : |b - a| ≤ 1 := abs_le.mpr ⟨by linarith [hb.1, ha.2], by linarith [hb.2, ha.1]⟩
      rw [flowU_def, flowU_def, ← dist_eq_norm, mul_comm]
      exact (ODE.dist_nonautFlow_self_le ha hb vel.u_cont.continuousOn (vel_u_lip vel) x y).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_left habs hK0).trans_eq (mul_one K))) dist_nonneg)
  have hinv_lip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : Euclid d,
      ‖fderiv ℝ (flowU vel t 0) x - fderiv ℝ (flowU vel t 0) y‖ ≤
        (C * Real.exp (3 * K)) * ‖x - y‖ := fun t ht x y ↦ by
    set M₁ := fderiv ℝ (flowU vel t 0) x
    set M₂ := fderiv ℝ (flowU vel t 0) y
    set L₁ := fderiv ℝ (flowU vel 0 t) (flowU vel t 0 x)
    set L₂ := fderiv ℝ (flowU vel 0 t) (flowU vel t 0 y)
    have hd_t0 : Differentiable ℝ (flowU vel t 0) :=
      ((contDiff_flowU vel ht zero_mem_Icc01).of_le (by norm_num)).differentiable one_ne_zero
    have hd_0t : Differentiable ℝ (flowU vel 0 t) :=
      ((contDiff_flowU vel zero_mem_Icc01 ht).of_le (by norm_num)).differentiable one_ne_zero
    have hM₁L₁ : M₁.comp L₁ = ContinuousLinearMap.id ℝ (Euclid d) := by
      have hid : (flowU vel t 0) ∘ (flowU vel 0 t) = id :=
        funext fun z ↦ flowU_inv vel zero_mem_Icc01 ht z
      have hfd := fderiv_comp (flowU vel t 0 x) (hd_t0 _) (hd_0t _)
      rw [hid, fderiv_id, flowU_inv vel ht zero_mem_Icc01 x] at hfd
      exact hfd.symm
    have hL₂M₂ : L₂.comp M₂ = ContinuousLinearMap.id ℝ (Euclid d) := by
      have hid : (flowU vel 0 t) ∘ (flowU vel t 0) = id :=
        funext fun z ↦ flowU_inv vel ht zero_mem_Icc01 z
      have hfd := fderiv_comp y (hd_0t _) (hd_t0 y)
      rw [hid, fderiv_id] at hfd
      exact hfd.symm
    have hdiff : M₁ - M₂ = M₁.comp ((L₂ - L₁).comp M₂) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have h1 : M₁ (L₁ (M₂ v)) = M₂ v := DFunLike.congr_fun hM₁L₁ (M₂ v)
      have h2 : L₂ (M₂ v) = v := DFunLike.congr_fun hL₂M₂ v
      calc (M₁ - M₂) v = M₁ v - M₂ v := rfl
        _ = M₁ (L₂ (M₂ v)) - M₁ (L₁ (M₂ v)) := by rw [h2, h1]
        _ = M₁ ((L₂ - L₁) (M₂ v)) := by rw [← map_sub]; rfl
    have hL_diff : ‖L₂ - L₁‖ ≤ C * (Real.exp K * ‖x - y‖) := by
      refine (h0_lip t ht _ _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
      rw [norm_sub_rev]
      exact hflow_lip t ht 0 zero_mem_Icc01 x y
    rw [hdiff]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul (norm_fderiv_flowU_le_exp_global vel ht zero_mem_Icc01 x)
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hL_diff (norm_fderiv_flowU_le_exp_global vel ht zero_mem_Icc01 y)
          (norm_nonneg _) (by positivity))) (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    have hexp : Real.exp K * (Real.exp K * Real.exp K) = Real.exp (3 * K) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc Real.exp K * (C * (Real.exp K * ‖x - y‖) * Real.exp K)
      _ = C * (Real.exp K * (Real.exp K * Real.exp K)) * ‖x - y‖ := by ring
      _ = C * Real.exp (3 * K) * ‖x - y‖ := by rw [hexp]
  refine ⟨C * Real.exp (2 * K) + Real.exp K * (C * Real.exp (3 * K)), by positivity,
    fun t ht s hs x y ↦ ?_⟩
  have hcomp_eq : flowU vel t s = (flowU vel 0 s) ∘ (flowU vel t 0) :=
    funext fun z ↦ (flowU_comp vel ht zero_mem_Icc01 hs z).symm
  have hd_t0 : Differentiable ℝ (flowU vel t 0) :=
    ((contDiff_flowU vel ht zero_mem_Icc01).of_le (by norm_num)).differentiable one_ne_zero
  have hd_0s : Differentiable ℝ (flowU vel 0 s) :=
    ((contDiff_flowU vel zero_mem_Icc01 hs).of_le (by norm_num)).differentiable one_ne_zero
  rw [hcomp_eq, fderiv_comp x (hd_0s _) (hd_t0 x), fderiv_comp y (hd_0s _) (hd_t0 y)]
  refine (norm_clm_comp_sub_comp_le _ _ _ _).trans ?_
  have h1 : ‖fderiv ℝ (flowU vel 0 s) (flowU vel t 0 x) -
      fderiv ℝ (flowU vel 0 s) (flowU vel t 0 y)‖ ≤ C * (Real.exp K * ‖x - y‖) :=
    (h0_lip s hs _ _).trans (mul_le_mul_of_nonneg_left (hflow_lip t ht 0 zero_mem_Icc01 x y) hC0)
  have hexp2 : Real.exp K * Real.exp K = Real.exp (2 * K) := by rw [← Real.exp_add]; ring_nf
  calc _ ≤ (C * (Real.exp K * ‖x - y‖)) * Real.exp K +
        Real.exp K * (C * Real.exp (3 * K) * ‖x - y‖) :=
      add_le_add (mul_le_mul h1 (norm_fderiv_flowU_le_exp_global vel ht zero_mem_Icc01 x)
        (norm_nonneg _) (by positivity))
        (mul_le_mul (norm_fderiv_flowU_le_exp_global vel zero_mem_Icc01 hs _) (hinv_lip t ht x y)
          (norm_nonneg _) (Real.exp_pos _).le)
    _ = C * (Real.exp K * Real.exp K) * ‖x - y‖ +
          Real.exp K * (C * Real.exp (3 * K)) * ‖x - y‖ := by ring
    _ = (C * Real.exp (2 * K) + Real.exp K * (C * Real.exp (3 * K))) * ‖x - y‖ := by
      rw [hexp2]; ring

private lemma norm_fderiv_flowU_sub_id_le {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (x : Euclid d) :
    ‖fderiv ℝ (flowU vel r t) x - ContinuousLinearMap.id ℝ (Euclid d)‖ ≤
      (velLipConst vel * Real.exp (velLipConst vel)) * |r - t| := by
  set K := velLipConst vel
  have hK0 : 0 ≤ K := (velLipConst_spec vel).1
  set g : Euclid d → Euclid d := fun y ↦ flowU vel r t y - y
  have hcont_int (y : Euclid d) : ContinuousOn (fun s ↦ vel.u s (flowU vel r s y)) (Icc 0 1) :=
    vel.u_cont.continuousOn.comp
      (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow hr vel.u_cont.continuousOn
        (vel_u_lip vel) y)) fun _ _ ↦ mem_univ _
  have hlip : LipschitzWith ((K * Real.exp K) * |r - t|).toNNReal g := by
    refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
    rw [dist_eq_norm, dist_eq_norm,
      Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hK0 (Real.exp_pos _).le) (abs_nonneg _))]
    have hy : flowU vel r t y = y + ∫ s in r..t, vel.u s (flowU vel r s y) :=
      ODE.nonautFlow_eq_integral hr vel.u_cont.continuousOn (vel_u_lip vel) y ht
    have hz : flowU vel r t z = z + ∫ s in r..t, vel.u s (flowU vel r s z) :=
      ODE.nonautFlow_eq_integral hr vel.u_cont.continuousOn (vel_u_lip vel) z ht
    have hdiff : g y - g z =
        ∫ s in r..t, (vel.u s (flowU vel r s y) - vel.u s (flowU vel r s z)) := by
      simp only [g]; rw [hy, hz]
      have hsub : (y + ∫ s in r..t, vel.u s (flowU vel r s y)) - y -
          ((z + ∫ s in r..t, vel.u s (flowU vel r s z)) - z) =
          (∫ s in r..t, vel.u s (flowU vel r s y)) - ∫ s in r..t, vel.u s (flowU vel r s z) := by
        abel
      rw [hsub, ← intervalIntegral.integral_sub
        ((hcont_int y).mono (uIcc_subset_Icc hr ht)).intervalIntegrable
        ((hcont_int z).mono (uIcc_subset_Icc hr ht)).intervalIntegrable]
    rw [hdiff, abs_sub_comm r t]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * Real.exp K * ‖y - z‖)
      fun s hs ↦ ?_).trans_eq (by ring)
    have hs' : s ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc hr ht (uIoc_subset_uIcc hs)
    have habs : |s - r| ≤ 1 := abs_le.mpr ⟨by linarith [hs'.1, hr.2], by linarith [hs'.2, hr.1]⟩
    have hfl : ‖flowU vel r s y - flowU vel r s z‖ ≤ ‖y - z‖ * Real.exp K := by
      rw [flowU_def, flowU_def, ← dist_eq_norm]
      exact (ODE.dist_nonautFlow_self_le hr hs' vel.u_cont.continuousOn (vel_u_lip vel) y z).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_left habs hK0).trans_eq (mul_one K))) dist_nonneg)
    exact (vel_u_lip vel s hs' _ _).trans
      ((mul_le_mul_of_nonneg_left hfl hK0).trans_eq (by ring))
  have hd : DifferentiableAt ℝ (flowU vel r t) x :=
    ((contDiff_flowU vel hr ht).of_le (by norm_num)).differentiable one_ne_zero x
  have hfd_g : fderiv ℝ g x = fderiv ℝ (flowU vel r t) x - ContinuousLinearMap.id ℝ (Euclid d) := by
    have h := fderiv_sub hd differentiableAt_id
    rwa [fderiv_id] at h
  rw [← hfd_g]
  exact ((norm_fderiv_le_of_lipschitz ℝ hlip).trans_eq
    (Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hK0 (Real.exp_pos _).le) (abs_nonneg _)))).trans_eq
    (by ring)

/-- Uniform temporal Lipschitz bound for `flowU vel · τ x` on `Ω.carrier`. -/
theorem norm_flowU_sub_time_on_carrier {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {r t τ : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) {x : Euclid d} (hx : x ∈ Ω.carrier) :
    ‖flowU vel r τ x - flowU vel t τ x‖ ≤ (vel.C_uv * Real.exp vel.C_uv) * |r - t| := by
  have hstep : ‖flowU vel r t x - x‖ ≤ vel.C_uv * |r - t| := by
    have heq : flowU vel r t x = x + ∫ s in r..t, vel.u s (flowU vel r s x) :=
      ODE.nonautFlow_eq_integral hr vel.u_cont.continuousOn (vel_u_lip vel) x ht
    rw [heq, add_sub_cancel_left, abs_sub_comm r t]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs' : s ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc hr ht (uIoc_subset_uIcc hs)
    exact (u_bounds_on_carrier vel hs' (flowU_mem vel hr hs' hx)).1
  rw [← flowU_comp vel hr ht hτ x]
  exact (norm_flowU_sub_le_on_carrier vel ht hτ (flowU_mem vel hr ht hx) hx).trans
    ((mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le).trans_eq (by ring))

/-- Uniform temporal Lipschitz bound for the flow Jacobian `fderiv ℝ (flowU vel · τ) x` on
`Ω.carrier`. -/
theorem exists_fderiv_flowU_time_lip {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Ω.carrier, ‖fderiv ℝ (flowU vel r τ) x - fderiv ℝ (flowU vel t τ) x‖ ≤ L * |r - t| := by
  obtain ⟨L_sp, hL_sp0, hsp⟩ := exists_fderiv_flowU_space_lip vel
  set K := velLipConst vel
  have hK0 : 0 ≤ K := (velLipConst_spec vel).1
  have hC0 : 0 ≤ vel.C_uv := vel.hC_uv_nonneg
  refine ⟨L_sp * vel.C_uv * Real.exp vel.C_uv + Real.exp vel.C_uv * (K * Real.exp K),
    by positivity, fun r hr t ht τ hτ x hx ↦ ?_⟩
  have hcomp_eq : flowU vel r τ = (flowU vel t τ) ∘ (flowU vel r t) :=
    funext fun z ↦ (flowU_comp vel hr ht hτ z).symm
  have hd_rt : DifferentiableAt ℝ (flowU vel r t) x :=
    ((contDiff_flowU vel hr ht).of_le (by norm_num)).differentiable one_ne_zero x
  have hd_tτ : DifferentiableAt ℝ (flowU vel t τ) (flowU vel r t x) :=
    ((contDiff_flowU vel ht hτ).of_le (by norm_num)).differentiable one_ne_zero _
  rw [hcomp_eq, fderiv_comp x hd_tτ hd_rt]
  have hid : fderiv ℝ (flowU vel t τ) x =
      (fderiv ℝ (flowU vel t τ) x).comp (ContinuousLinearMap.id ℝ (Euclid d)) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_; simp
  rw [hid]
  refine (norm_clm_comp_sub_comp_le _ _ _ _).trans ?_
  have hstep : ‖flowU vel r t x - x‖ ≤ vel.C_uv * |r - t| := by
    have heq : flowU vel r t x = x + ∫ s in r..t, vel.u s (flowU vel r s x) :=
      ODE.nonautFlow_eq_integral hr vel.u_cont.continuousOn (vel_u_lip vel) x ht
    rw [heq, add_sub_cancel_left, abs_sub_comm r t]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs' : s ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc hr ht (uIoc_subset_uIcc hs)
    exact (u_bounds_on_carrier vel hs' (flowU_mem vel hr hs' hx)).1
  have h1 : ‖fderiv ℝ (flowU vel t τ) (flowU vel r t x) - fderiv ℝ (flowU vel t τ) x‖ ≤
      L_sp * (vel.C_uv * |r - t|) :=
    (hsp t ht τ hτ _ x).trans (mul_le_mul_of_nonneg_left hstep hL_sp0)
  calc _ ≤ (L_sp * (vel.C_uv * |r - t|)) * Real.exp vel.C_uv +
        Real.exp vel.C_uv * ((K * Real.exp K) * |r - t|) :=
      add_le_add
        (mul_le_mul h1 (norm_fderiv_flowU_le_exp vel hr ht hx) (norm_nonneg _)
          (mul_nonneg hL_sp0 (mul_nonneg hC0 (abs_nonneg _))))
        (mul_le_mul (norm_fderiv_flowU_le_exp vel ht hτ hx)
          (norm_fderiv_flowU_sub_id_le vel hr ht x) (norm_nonneg _) (Real.exp_pos _).le)
    _ = (L_sp * vel.C_uv * Real.exp vel.C_uv + Real.exp vel.C_uv * (K * Real.exp K)) * |r - t| := by
      ring

private lemma continuousOn_of_triple_lip {d : ℕ} {α : Type*} [NormedAddCommGroup α]
    {S : Set (ℝ × ℝ × Euclid d)} {f : ℝ × ℝ × Euclid d → α} (C₁ C₂ C₃ : ℝ)
    (h1 : ∀ t₁ t₂ τ y, (t₁, τ, y) ∈ S → (t₂, τ, y) ∈ S →
      ‖f (t₁, τ, y) - f (t₂, τ, y)‖ ≤ C₁ * |t₁ - t₂|)
    (h2 : ∀ t τ₁ τ₂ y, (t, τ₁, y) ∈ S → (t, τ₂, y) ∈ S →
      ‖f (t, τ₁, y) - f (t, τ₂, y)‖ ≤ C₂ * |τ₁ - τ₂|)
    (h3 : ∀ t τ y₁ y₂, (t, τ, y₁) ∈ S → (t, τ, y₂) ∈ S →
      ‖f (t, τ, y₁) - f (t, τ, y₂)‖ ≤ C₃ * ‖y₁ - y₂‖)
    (hS : ∀ p ∈ S, ∀ q ∈ S, (q.1, p.2.1, p.2.2) ∈ S ∧ (q.1, q.2.1, p.2.2) ∈ S) :
    ContinuousOn f S := by
  set M := max C₁ 0 + max C₂ 0 + max C₃ 0
  have hM : 0 ≤ M := by positivity
  refine (LipschitzOnWith.of_dist_le_mul (K := M.toNNReal) fun p hp q hq ↦ ?_).continuousOn
  rw [dist_eq_norm, Real.coe_toNNReal _ hM]
  obtain ⟨hmid1, hmid2⟩ := hS p hp q hq
  have hd1 : |p.1 - q.1| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have hd2 : |p.2.1 - q.2.1| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hd3 : ‖p.2.2 - q.2.2‖ ≤ dist p q := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
  have htri : ‖f p - f q‖ ≤ ‖f (p.1, p.2.1, p.2.2) - f (q.1, p.2.1, p.2.2)‖ +
      ‖f (q.1, p.2.1, p.2.2) - f (q.1, q.2.1, p.2.2)‖ +
      ‖f (q.1, q.2.1, p.2.2) - f (q.1, q.2.1, q.2.2)‖ := by
    have h12 := norm_add_le (f (p.1, p.2.1, p.2.2) - f (q.1, p.2.1, p.2.2))
      (f (q.1, p.2.1, p.2.2) - f (q.1, q.2.1, p.2.2))
    have h123 := norm_add_le
      ((f (p.1, p.2.1, p.2.2) - f (q.1, p.2.1, p.2.2)) +
        (f (q.1, p.2.1, p.2.2) - f (q.1, q.2.1, p.2.2)))
      (f (q.1, q.2.1, p.2.2) - f (q.1, q.2.1, q.2.2))
    have heq : f p - f q = (f (p.1, p.2.1, p.2.2) - f (q.1, p.2.1, p.2.2)) +
        (f (q.1, p.2.1, p.2.2) - f (q.1, q.2.1, p.2.2)) +
        (f (q.1, q.2.1, p.2.2) - f (q.1, q.2.1, q.2.2)) := by abel
    rw [heq]; linarith
  refine htri.trans ?_
  calc _ ≤ C₁ * |p.1 - q.1| + C₂ * |p.2.1 - q.2.1| + C₃ * ‖p.2.2 - q.2.2‖ :=
        add_le_add (add_le_add (h1 _ _ _ _ hp hmid1) (h2 _ _ _ _ hmid1 hmid2))
          (h3 _ _ _ _ hmid2 hq)
    _ ≤ max C₁ 0 * dist p q + max C₂ 0 * dist p q + max C₃ 0 * dist p q :=
        add_le_add (add_le_add
          (mul_le_mul (le_max_left _ _) hd1 (abs_nonneg _) (le_max_right _ _))
          (mul_le_mul (le_max_left _ _) hd2 (abs_nonneg _) (le_max_right _ _)))
          (mul_le_mul (le_max_left _ _) hd3 (norm_nonneg _) (le_max_right _ _))
    _ = M * dist p q := by simp only [M]; ring

/-- Joint continuity of `(t, τ, y) ↦ flowU vel t τ y` on `[0, 1] × [0, 1] × Ω.carrier`. -/
theorem continuousOn_flowU_triple {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) :
    ContinuousOn (fun q : ℝ × ℝ × Euclid d ↦ flowU vel q.1 q.2.1 q.2.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Ω.carrier) := by
  refine continuousOn_of_triple_lip (vel.C_uv * Real.exp vel.C_uv) vel.C_uv (Real.exp vel.C_uv)
    (fun t₁ t₂ τ y h1 h2 ↦ norm_flowU_sub_time_on_carrier vel h1.1 h2.1 h1.2.1 h1.2.2)
    (fun t τ₁ τ₂ y h1 h2 ↦ ?_)
    (fun t τ y₁ y₂ h1 h2 ↦ norm_flowU_sub_le_on_carrier vel h1.1 h1.2.1 h1.2.2 h2.2.2)
    (fun p hp q hq ↦ ⟨⟨hq.1, hp.2.1, hp.2.2⟩, ⟨hq.1, hq.2.1, hp.2.2⟩⟩)
  have heq : flowU vel t τ₁ y = flowU vel t τ₂ y + ∫ s in τ₂..τ₁, vel.u s (flowU vel t s y) := by
    have hcomp1 : flowU vel t τ₁ y = flowU vel τ₂ τ₁ (flowU vel t τ₂ y) :=
      (flowU_comp vel h1.1 h2.2.1 h1.2.1 y).symm
    have hode := ODE.nonautFlow_eq_integral h2.2.1 vel.u_cont.continuousOn (vel_u_lip vel)
      (flowU vel t τ₂ y) h1.2.1
    change flowU vel τ₂ τ₁ (flowU vel t τ₂ y) =
      flowU vel t τ₂ y + ∫ s in τ₂..τ₁, vel.u s (flowU vel τ₂ s (flowU vel t τ₂ y)) at hode
    rw [hcomp1, hode]
    refine congrArg (flowU vel t τ₂ y + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
    rw [flowU_comp vel h1.1 h2.2.1 (uIcc_subset_Icc h2.2.1 h1.2.1 hs) y]
  rw [heq, add_sub_cancel_left]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
  have hs' : s ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc h2.2.1 h1.2.1 (uIoc_subset_uIcc hs)
  exact (u_bounds_on_carrier vel hs' (flowU_mem vel h1.1 hs' h1.2.2)).1

/-- Joint continuity of `(t, τ, y) ↦ fderiv ℝ (flowU vel t τ) y` on `[0, 1] × [0, 1] × Ω.carrier`.
-/
theorem continuousOn_fderiv_flowU_triple {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) :
    ContinuousOn (fun q : ℝ × ℝ × Euclid d ↦ fderiv ℝ (flowU vel q.1 q.2.1) q.2.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Ω.carrier) := by
  obtain ⟨L_sp, _, hsp⟩ := exists_fderiv_flowU_space_lip vel
  obtain ⟨L_tm, _, htm⟩ := exists_fderiv_flowU_time_lip vel
  set K := velLipConst vel
  refine continuousOn_of_triple_lip L_tm (K * Real.exp K * Real.exp vel.C_uv) L_sp
    (fun t₁ t₂ τ y h1 h2 ↦ htm t₁ h1.1 t₂ h2.1 τ h1.2.1 y h1.2.2)
    (fun t τ₁ τ₂ y h1 h2 ↦ ?_)
    (fun t τ y₁ y₂ h1 h2 ↦ hsp t h1.1 τ h1.2.1 y₁ y₂)
    (fun p hp q hq ↦ ⟨⟨hq.1, hp.2.1, hp.2.2⟩, ⟨hq.1, hq.2.1, hp.2.2⟩⟩)
  have hcomp_eq : flowU vel t τ₁ = (flowU vel τ₂ τ₁) ∘ (flowU vel t τ₂) :=
    funext fun z ↦ (flowU_comp vel h1.1 h2.2.1 h1.2.1 z).symm
  have hd1 : DifferentiableAt ℝ (flowU vel t τ₂) y :=
    ((contDiff_flowU vel h1.1 h2.2.1).of_le (by norm_num)).differentiable one_ne_zero y
  have hd2 : DifferentiableAt ℝ (flowU vel τ₂ τ₁) (flowU vel t τ₂ y) :=
    ((contDiff_flowU vel h2.2.1 h1.2.1).of_le (by norm_num)).differentiable one_ne_zero _
  rw [hcomp_eq, fderiv_comp y hd2 hd1]
  have hsub : (fderiv ℝ (flowU vel τ₂ τ₁) (flowU vel t τ₂ y)).comp (fderiv ℝ (flowU vel t τ₂) y) -
      fderiv ℝ (flowU vel t τ₂) y =
      (fderiv ℝ (flowU vel τ₂ τ₁) (flowU vel t τ₂ y) -
        ContinuousLinearMap.id ℝ (Euclid d)) ∘SL fderiv ℝ (flowU vel t τ₂) y := by
    refine ContinuousLinearMap.ext fun v ↦ ?_; simp
  rw [hsub]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc _ ≤ ((K * Real.exp K) * |τ₂ - τ₁|) * Real.exp vel.C_uv :=
        mul_le_mul (norm_fderiv_flowU_sub_id_le vel h2.2.1 h1.2.1 _)
          (norm_fderiv_flowU_le_exp vel h1.1 h2.2.1 h1.2.2) (norm_nonneg _)
          (mul_nonneg (mul_nonneg (velLipConst_spec vel).1 (Real.exp_pos _).le) (abs_nonneg _))
    _ = (K * Real.exp K * Real.exp vel.C_uv) * |τ₁ - τ₂| := by rw [abs_sub_comm]; ring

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

/-- Joint continuity of `(t, y) ↦ fderiv ℝ (divergence (vel.u (projIcc 0 1 · t))) y` on
`ℝ × Euclid d`. -/
theorem continuous_fderiv_div_u_proj {d : ℕ} {Ω : CompactStateSpace d}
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
  let fproj : ℝ × Euclid d → ℝ × Euclid d :=
    fun p ↦ ((projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ), p.2)
  have hproj : Continuous fproj :=
    (continuous_subtype_val.comp
      ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp continuous_fst)).prodMk
      continuous_snd
  have hit2_met := Metric.continuousOn_iff.mp (vel.u_iterated_cont 2 le_rfl)
  refine continuous_finsetSum _ fun i _ ↦ Metric.continuous_iff.mpr fun p₀ ε hε ↦ ?_
  let m : Fin 2 → Euclid d := ![stdBasisVec j, stdBasisVec i]
  have hm_prod : (∏ k : Fin 2, ‖m k‖) = 1 := by
    rw [Fin.prod_univ_two]; simp [m]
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

private lemma continuousOn_intervalIntegral_varUpper {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : CompactStateSpace d} {G : (ℝ × Euclid d) → ℝ → E} {M : ℝ}
    (hM0 : 0 ≤ M)
    (hG_cont : ContinuousOn (uncurry G) ((Icc (0 : ℝ) 1 ×ˢ Ω.carrier) ×ˢ Icc (0 : ℝ) 1))
    (hG_bound : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Ω.carrier, ∀ τ ∈ Icc (0 : ℝ) 1, ‖G p τ‖ ≤ M) :
    ContinuousOn (fun p : ℝ × Euclid d ↦ ∫ τ in (0 : ℝ)..p.1, G p τ)
      (Icc (0 : ℝ) 1 ×ˢ Ω.carrier) := by
  set S : Set (ℝ × Euclid d) := Icc (0 : ℝ) 1 ×ˢ Ω.carrier
  have hS : IsCompact S := isCompact_Icc.prod Ω.isCompact
  rw [Metric.continuousOn_iff]; intro p₀ hp₀ ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((hS.prod isCompact_Icc).uniformContinuousOn_of_continuous hG_cont) (ε / 2) (half_pos hε)
  refine ⟨min δ ((ε / 2) / (M + 1)), lt_min hδ (by positivity), fun p hp hdist ↦ ?_⟩
  have hdist_δ : dist p p₀ < δ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist_M : dist p p₀ < (ε / 2) / (M + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
  have hcont_slice (q : ℝ × Euclid d) (hq : q ∈ S) : ContinuousOn (G q) (Icc (0 : ℝ) 1) :=
    hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨hq, hτ⟩
  have hint_p_0_p₀ : IntervalIntegrable (G p) volume 0 p₀.1 :=
    ((hcont_slice p hp).mono (uIcc_subset_Icc zero_mem_Icc01 hp₀.1)).intervalIntegrable
  have hint_p_p₀_p : IntervalIntegrable (G p) volume p₀.1 p.1 :=
    ((hcont_slice p hp).mono (uIcc_subset_Icc hp₀.1 hp.1)).intervalIntegrable
  have hint_p₀_0_p₀ : IntervalIntegrable (G p₀) volume 0 p₀.1 :=
    ((hcont_slice p₀ hp₀).mono (uIcc_subset_Icc zero_mem_Icc01 hp₀.1)).intervalIntegrable
  have hsplit : (∫ τ in (0 : ℝ)..p.1, G p τ) - ∫ τ in (0 : ℝ)..p₀.1, G p₀ τ =
      (∫ τ in p₀.1..p.1, G p τ) + ∫ τ in (0 : ℝ)..p₀.1, (G p τ - G p₀ τ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_p_0_p₀ hint_p_p₀_p,
      intervalIntegral.integral_sub hint_p_0_p₀ hint_p₀_0_p₀]
    abel
  rw [dist_eq_norm, hsplit]
  have h1 : ‖∫ τ in p₀.1..p.1, G p τ‖ ≤ M * |p.1 - p₀.1| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦
      hG_bound p hp τ (uIcc_subset_Icc hp₀.1 hp.1 (uIoc_subset_uIcc hτ))
  have ht_dist : |p.1 - p₀.1| ≤ dist p p₀ := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have h1_lt : ‖∫ τ in p₀.1..p.1, G p τ‖ < ε / 2 := by
    refine (h1.trans (mul_le_mul_of_nonneg_left ht_dist hM0)).trans_lt ?_
    calc M * dist p p₀ ≤ (M + 1) * dist p p₀ :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (M + 1) * ((ε / 2) / (M + 1)) := mul_lt_mul_of_pos_left hdist_M (by positivity)
      _ = ε / 2 := mul_div_cancel₀ _ (by positivity)
  have h2 : ‖∫ τ in (0 : ℝ)..p₀.1, (G p τ - G p₀ τ)‖ ≤ (ε / 2) * |p₀.1 - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc zero_mem_Icc01 hp₀.1 (uIoc_subset_uIcc hτ)
      have hpair : dist (p, τ) (p₀, τ) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist_δ
      rw [← dist_eq_norm]
      exact (huc (p, τ) ⟨hp, hτ'⟩ (p₀, τ) ⟨hp₀, hτ'⟩ hpair).le
  have hp₀_abs : |p₀.1 - 0| ≤ 1 := by
    rw [sub_zero, abs_of_nonneg hp₀.1.1]; exact hp₀.1.2
  have h2_le : ‖∫ τ in (0 : ℝ)..p₀.1, (G p τ - G p₀ τ)‖ ≤ ε / 2 :=
    h2.trans ((mul_le_mul_of_nonneg_left hp₀_abs (half_pos hε).le).trans_eq (mul_one _))
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le h1_lt h2_le |>.trans_eq (add_halves ε))

private def gradLogμTerm1 {d : ℕ} (A : TransferAssumptions d) (p : ℝ × Euclid d) :
    Euclid d →L[ℝ] ℝ :=
  (fderiv ℝ (fun x ↦ Real.log (A.ref.μ0Density x)) (flowU A.vel p.1 0 p.2)).comp
    (fderiv ℝ (flowU A.vel p.1 0) p.2)

private def gradLogμTerm2Integrand {d : ℕ} (A : TransferAssumptions d) (p : ℝ × Euclid d)
    (τ : ℝ) : Euclid d →L[ℝ] ℝ :=
  (fderiv ℝ (divergence (A.vel.u (Set.projIcc (0 : ℝ) 1 zero_le_one τ)))
    (flowU A.vel p.1 (Set.projIcc (0 : ℝ) 1 zero_le_one τ) p.2)).comp
    (fderiv ℝ (flowU A.vel p.1 (Set.projIcc (0 : ℝ) 1 zero_le_one τ)) p.2)

private lemma fderiv_logμDensity_eq_gradLogμTerms {d : ℕ} (A : TransferAssumptions d)
    {p : ℝ × Euclid d} (hp : p.1 ∈ Icc (0 : ℝ) 1) :
    fderiv ℝ (logμDensity A p.1) p.2 =
      gradLogμTerm1 A p - ∫ τ in (0 : ℝ)..p.1, gradLogμTerm2Integrand A p τ :=
  (hasFDerivAt_logμDensity A hp p.2).fderiv

private lemma continuousOn_comp_fn {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {s : Set α} {t : Set β} {g : β → γ} {f : α → β}
    (hg : ContinuousOn g t) (hf : ContinuousOn f s) (hst : MapsTo f s t) :
    ContinuousOn (fun x ↦ g (f x)) s :=
  hg.comp hf hst

private lemma continuousOn_gradLogμTerm1_left {d : ℕ} (A : TransferAssumptions d) :
    ContinuousOn (fun p : ℝ × Euclid d ↦
        fderiv ℝ (fun x ↦ Real.log (A.ref.μ0Density x)) (flowU A.vel p.1 0 p.2))
      (Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier) := by
  let S : Set (ℝ × Euclid d) := Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier
  have h0_map : ContinuousOn (fun p : ℝ × Euclid d ↦ (p.1, (0 : ℝ), p.2)) S :=
    continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd)
  have h0_mapsTo : MapsTo (fun p : ℝ × Euclid d ↦ (p.1, (0 : ℝ), p.2)) S
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier) :=
    fun p hp ↦ ⟨hp.1, zero_mem_Icc01, hp.2⟩
  have hfl : ContinuousOn (fun p : ℝ × Euclid d ↦ flowU A.vel p.1 0 p.2) S :=
    continuousOn_comp_fn (continuousOn_flowU_triple A.vel) h0_map h0_mapsTo
  have hlog_fd : Continuous fun x : Euclid d ↦ fderiv ℝ (fun z ↦ Real.log (A.ref.μ0Density z)) x :=
    (A.ref.log_μ0_contDiff.of_le (by norm_num)).continuous_fderiv one_ne_zero
  exact hlog_fd.comp_continuousOn hfl

private lemma continuousOn_gradLogμTerm1_right {d : ℕ} (A : TransferAssumptions d) :
    ContinuousOn (fun p : ℝ × Euclid d ↦ fderiv ℝ (flowU A.vel p.1 0) p.2)
      (Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier) := by
  let S : Set (ℝ × Euclid d) := Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier
  have h0_map : ContinuousOn (fun p : ℝ × Euclid d ↦ (p.1, (0 : ℝ), p.2)) S :=
    continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd)
  have h0_mapsTo : MapsTo (fun p : ℝ × Euclid d ↦ (p.1, (0 : ℝ), p.2)) S
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier) :=
    fun p hp ↦ ⟨hp.1, zero_mem_Icc01, hp.2⟩
  refine ((continuousOn_fderiv_flowU_triple A.vel).comp h0_map h0_mapsTo).congr fun p _ ↦ ?_
  dsimp only [Function.comp_apply]

private lemma continuousOn_gradLogμTerm1 {d : ℕ} (A : TransferAssumptions d) :
    ContinuousOn (gradLogμTerm1 A) (Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier) :=
  (continuousOn_gradLogμTerm1_left A).clm_comp (continuousOn_gradLogμTerm1_right A)

private lemma continuousOn_gradLogμTerm2Integrand_left {d : ℕ} (A : TransferAssumptions d) :
    ContinuousOn (fun r : (ℝ × Euclid d) × ℝ ↦
        fderiv ℝ (divergence (A.vel.u (Set.projIcc (0 : ℝ) 1 zero_le_one r.2)))
          (flowU A.vel r.1.1 (Set.projIcc (0 : ℝ) 1 zero_le_one r.2) r.1.2))
      ((Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier) ×ˢ Icc (0 : ℝ) 1) := by
  let S : Set (ℝ × Euclid d) := Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier
  have hq_cont : Continuous (fun r : (ℝ × Euclid d) × ℝ ↦
      (r.1.1, (Set.projIcc (0 : ℝ) 1 zero_le_one r.2 : ℝ), r.1.2)) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp
        ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
          continuous_snd)).prodMk (continuous_snd.comp continuous_fst))
  have hq_mapsTo : MapsTo (fun r : (ℝ × Euclid d) × ℝ ↦
      (r.1.1, (Set.projIcc (0 : ℝ) 1 zero_le_one r.2 : ℝ), r.1.2)) (S ×ˢ Icc (0 : ℝ) 1)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier) :=
    fun r hr ↦ ⟨hr.1.1, (Set.projIcc (0 : ℝ) 1 zero_le_one r.2).2, hr.1.2⟩
  have hfl_r : ContinuousOn (fun r : (ℝ × Euclid d) × ℝ ↦
      flowU A.vel r.1.1 (Set.projIcc (0 : ℝ) 1 zero_le_one r.2) r.1.2) (S ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_comp_fn (continuousOn_flowU_triple A.vel) hq_cont.continuousOn hq_mapsTo
  exact (continuous_fderiv_div_u_proj A.vel).comp_continuousOn (continuousOn_snd.prodMk hfl_r)

private lemma continuousOn_gradLogμTerm2Integrand_right {d : ℕ} (A : TransferAssumptions d) :
    ContinuousOn (fun r : (ℝ × Euclid d) × ℝ ↦
        fderiv ℝ (flowU A.vel r.1.1 (Set.projIcc (0 : ℝ) 1 zero_le_one r.2)) r.1.2)
      ((Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier) ×ˢ Icc (0 : ℝ) 1) := by
  let S : Set (ℝ × Euclid d) := Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier
  have hq_cont : Continuous (fun r : (ℝ × Euclid d) × ℝ ↦
      (r.1.1, (Set.projIcc (0 : ℝ) 1 zero_le_one r.2 : ℝ), r.1.2)) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp
        ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
          continuous_snd)).prodMk (continuous_snd.comp continuous_fst))
  have hq_mapsTo : MapsTo (fun r : (ℝ × Euclid d) × ℝ ↦
      (r.1.1, (Set.projIcc (0 : ℝ) 1 zero_le_one r.2 : ℝ), r.1.2)) (S ×ˢ Icc (0 : ℝ) 1)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier) :=
    fun r hr ↦ ⟨hr.1.1, (Set.projIcc (0 : ℝ) 1 zero_le_one r.2).2, hr.1.2⟩
  refine ((continuousOn_fderiv_flowU_triple A.vel).comp hq_cont.continuousOn hq_mapsTo).congr
    fun r _ ↦ ?_
  dsimp only [Function.comp_apply]

private lemma continuousOn_gradLogμTerm2Integrand {d : ℕ} (A : TransferAssumptions d) :
    ContinuousOn (uncurry (gradLogμTerm2Integrand A))
      ((Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier) ×ˢ Icc (0 : ℝ) 1) :=
  (continuousOn_gradLogμTerm2Integrand_left A).clm_comp
    (continuousOn_gradLogμTerm2Integrand_right A)

/-- Joint spatiotemporal continuity of the source score `(t, y) ↦ ∇ log μ_t(y)` on
`[0, 1] × A.Ω.carrier`. -/
theorem continuousOn_gradient_logμDensity {d : ℕ} (A : TransferAssumptions d) :
    ContinuousOn (fun p : ℝ × Euclid d ↦ gradient (logμDensity A p.1) p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier) := by
  let S : Set (ℝ × Euclid d) := Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier
  have hterm1 : ContinuousOn (gradLogμTerm1 A) S := continuousOn_gradLogμTerm1 A
  have hG_bound : ∀ p ∈ S, ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖gradLogμTerm2Integrand A p τ‖ ≤ A.vel.C_uv * Real.exp A.vel.C_uv := by
    intro p hp τ hτ
    dsimp only [gradLogμTerm2Integrand]
    rw [projIcc_of_mem zero_le_one hτ]
    have hz : flowU A.vel p.1 τ p.2 ∈ A.Ω.carrier := flowU_mem A.vel hp.1 hτ hp.2
    have hdiv : ‖fderiv ℝ (divergence (A.vel.u τ)) (flowU A.vel p.1 τ p.2)‖ ≤ A.vel.C_uv := by
      rw [← norm_gradient_eq_norm_fderiv]
      exact (u_bounds_on_carrier A.vel hτ hz).2.2.2
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hdiv (norm_fderiv_flowU_le_exp A.vel hp.1 hτ hp.2)
        (norm_nonneg _) A.vel.hC_uv_nonneg)
  have hterm2 := continuousOn_intervalIntegral_varUpper
    (mul_nonneg A.vel.hC_uv_nonneg (Real.exp_pos _).le)
    (continuousOn_gradLogμTerm2Integrand A) hG_bound
  have hfd_cont : ContinuousOn (fun p : ℝ × Euclid d ↦ fderiv ℝ (logμDensity A p.1) p.2) S :=
    (hterm1.sub hterm2).congr fun p hp ↦ fderiv_logμDensity_eq_gradLogμTerms A hp.1
  exact (InnerProductSpace.toDual ℝ (Euclid d)).symm.continuous.comp_continuousOn hfd_cont

/-- Joint spatiotemporal continuity of the target score `(t, y) ↦ ∇ log ν_t(y)` on
`[0, 1] × A.Ω.carrier`. -/
theorem continuousOn_gradient_logνDensity {d : ℕ} (A : TransferAssumptions d) :
    ContinuousOn (fun p : ℝ × Euclid d ↦ gradient (logνDensity A p.1) p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier) :=
  continuousOn_gradient_logμDensity (transferSymm A)

/-- Joint spatiotemporal continuity of the source forcing term `(t, x) ↦ ζ_t(x)` on
`[0, 1] × A.Ω.carrier`. -/
theorem continuousOn_forcingZeta {d : ℕ} (A : TransferAssumptions d) :
    ContinuousOn (fun p : ℝ × Euclid d ↦ forcingZeta A p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier) := by
  let S : Set (ℝ × Euclid d) := Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier
  have hfd_u : ContinuousOn (fun p : ℝ × Euclid d ↦ fderiv ℝ (A.vel.u p.1) p.2) S := by
    have hfun : (fun p : ℝ × Euclid d ↦ fderiv ℝ (A.vel.u p.1) p.2) =
        (continuousMultilinearCurryFin1 ℝ (Euclid d) (Euclid d)) ∘
          (fun p : ℝ × Euclid d ↦ iteratedFDeriv ℝ 1 (A.vel.u p.1) p.2) := by
      ext p w; simp [continuousMultilinearCurryFin1_apply]
    rw [hfun]
    exact (continuousMultilinearCurryFin1 ℝ (Euclid d) (Euclid d)).continuous.comp_continuousOn
      ((A.vel.u_iterated_cont 1 (by decide)).mono (prod_mono_right (subset_univ _)))
  have hdiv : ContinuousOn (fun p : ℝ × Euclid d ↦ divergence (A.vel.u p.1) p.2) S := by
    have hfun : (fun p : ℝ × Euclid d ↦ divergence (A.vel.u p.1) p.2) =
        fun p ↦ ∑ i : Fin d, ⟪stdBasisVec i, fderiv ℝ (A.vel.u p.1) p.2 (stdBasisVec i)⟫_ℝ :=
      funext fun p ↦ divergence_eq_sum_single (A.vel.u p.1) p.2
    rw [hfun]
    exact continuousOn_finsetSum _ fun i _ ↦
      continuousOn_const.inner (hfd_u.clm_apply continuousOn_const)
  have hu : ContinuousOn (fun p : ℝ × Euclid d ↦ A.vel.u p.1 p.2) S :=
    A.vel.u_cont.continuousOn
  have hfun : (fun p : ℝ × Euclid d ↦ forcingZeta A p.1 p.2) =
      fun p ↦ -divergence (A.vel.u p.1) p.2 -
        ⟪A.vel.u p.1 p.2, gradient (logμDensity A p.1) p.2⟫_ℝ :=
    funext fun p ↦ forcingZeta_def A p.1 p.2
  rw [hfun]
  exact hdiv.neg.sub (hu.inner (continuousOn_gradient_logμDensity A))

/-- Joint spatiotemporal continuity of the target forcing term `(t, y) ↦ η_t(y)` on
`[0, 1] × A.Ω.carrier`. -/
theorem continuousOn_forcingEta {d : ℕ} (A : TransferAssumptions d) :
    ContinuousOn (fun p : ℝ × Euclid d ↦ forcingEta A p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier) :=
  continuousOn_forcingZeta (transferSymm A)

end Papers.arxiv_2605_11944
