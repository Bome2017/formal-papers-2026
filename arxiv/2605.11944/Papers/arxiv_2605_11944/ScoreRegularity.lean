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

public import Papers.arxiv_2605_11944.MarginalRegularity

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Spatial and Temporal Score and Forcing Lipschitz Regularity under `HasLipschitzDivGrad`

This module formalizes in Lean with standard Lean axioms the sharp regularity hypothesis
`HasLipschitzDivGrad` (uniform spatial Lipschitzness of `∇(∇ · u_t)` and `∇(∇ · v_t)` on
`Ω.carrier`, automatically satisfied when `u_t, v_t` are uniformly `C³` and verified on
`unitBallVelocityFields d hd`), together with the spatial and `L^∞` temporal Lipschitz bounds for
the marginal scores `∇ log μ_t, ∇ log ν_t` and continuity-equation forcing terms `ζ_t, η_t` of
`arXiv:2605.11944`.

## Main declarations

- `Papers.«arxiv-2605.11944».HasLipschitzDivGrad`,
  `Papers.«arxiv-2605.11944».HasLipschitzDivGrad_def`,
  `Papers.«arxiv-2605.11944».hasLipschitzDivGrad_of_contDiff_three`,
  `Papers.«arxiv-2605.11944».unitBallVelocityFields_hasLipschitzDivGrad`.
- `Papers.«arxiv-2605.11944».score_spatial_lipschitz`,
  `Papers.«arxiv-2605.11944».score_time_lipschitz`,
  `Papers.«arxiv-2605.11944».forcing_spatial_lipschitz`,
  `Papers.«arxiv-2605.11944».forcing_regularity`.

## Source correspondence

- `main.tex`: Appendix C (`\label{lem:density_bounds}`,
  `\label{lem:score_time_lip}`) and Appendix F.2 (`\label{lem:forcing_regularity}`).

## Formalization notes

- `main.tex`, Appendix C (`\label{lem:density_bounds}`,
  `\label{lem:score_time_lip}`) and Appendix F.2 (`\label{lem:forcing_regularity}`): spatial and
  temporal Lipschitzness of `∇ log μ_t`, `∇ log ν_t`, `ζ_t`, and `η_t` require
  `HasLipschitzDivGrad` beyond `C²` spatial regularity of `(u_t, v_t)` (see
  `Papers/arxiv-2605.11944/README.md` and `Papers/arxiv-2605.11944/Counterexamples.lean`).
-/

public section
noncomputable section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_11944

private lemma zero_mem_Icc01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one

private abbrev stdBasisVec {d : ℕ} (i : Fin d) : Euclid d := EuclideanSpace.single i (1 : ℝ)

private lemma norm_stdBasisVec {d : ℕ} (i : Fin d) : ‖(stdBasisVec i : Euclid d)‖ = 1 := by
  simp [stdBasisVec, EuclideanSpace.single, PiLp.norm_single]

private lemma norm_gradient_eq_norm_fderiv {d : ℕ} (g : Euclid d → ℝ) (x : Euclid d) :
    ‖gradient g x‖ = ‖fderiv ℝ g x‖ := by
  have hg : gradient g x = (InnerProductSpace.toDual ℝ (Euclid d)).symm (fderiv ℝ g x) := rfl
  rw [hg, LinearIsometryEquiv.norm_map]

private lemma norm_gradient_sub_eq_norm_fderiv_sub {d : ℕ} (g : Euclid d → ℝ) (x y : Euclid d) :
    ‖gradient g x - gradient g y‖ = ‖fderiv ℝ g x - fderiv ℝ g y‖ := by
  have hg : ∀ z, gradient g z = (InnerProductSpace.toDual ℝ (Euclid d)).symm (fderiv ℝ g z) :=
    fun _ ↦ rfl
  rw [hg x, hg y, ← map_sub, LinearIsometryEquiv.norm_map]

private lemma norm_gradient_sub_gradient_eq {d : ℕ} (g₁ g₂ : Euclid d → ℝ) (y : Euclid d) :
    ‖gradient g₁ y - gradient g₂ y‖ = ‖fderiv ℝ g₁ y - fderiv ℝ g₂ y‖ := by
  have hg : ∀ g z, gradient g z = (InnerProductSpace.toDual ℝ (Euclid d)).symm (fderiv ℝ g z) :=
    fun _ _ ↦ rfl
  rw [hg g₁ y, hg g₂ y, ← map_sub, LinearIsometryEquiv.norm_map]

private lemma norm_clm_comp_sub_comp_le {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (A₁ A₂ : F →L[ℝ] G) (B₁ B₂ : E →L[ℝ] F) :
    ‖A₁.comp B₁ - A₂.comp B₂‖ ≤ ‖A₁ - A₂‖ * ‖B₁‖ + ‖A₂‖ * ‖B₁ - B₂‖ := by
  have h : A₁.comp B₁ - A₂.comp B₂ = (A₁ - A₂).comp B₁ + A₂.comp (B₁ - B₂) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_; simp
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
    (ContinuousLinearMap.opNorm_comp_le _ _))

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

/-! ### 1. `HasLipschitzDivGrad` hypothesis and `C³` / `unitBallVelocityFields` verification -/

/-- Uniform spatial Lipschitz continuity of `∇(∇ · u_t)` and `∇(∇ · v_t)` on `Ω.carrier` across
`t ∈ [0, 1]`. This sharp hypothesis bridges the `C²` regularity gap in `arXiv:2605.11944`
(`lem:density_bounds`, `lem:score_time_lip`, `lem:forcing_regularity`). -/
def HasLipschitzDivGrad {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Ω.carrier, ∀ y ∈ Ω.carrier,
    ‖gradient (divergence (vel.u t)) x - gradient (divergence (vel.u t)) y‖ ≤ L * ‖x - y‖ ∧
    ‖gradient (divergence (vel.v t)) x - gradient (divergence (vel.v t)) y‖ ≤ L * ‖x - y‖

/-- Unfolding identity for `HasLipschitzDivGrad`. -/
theorem HasLipschitzDivGrad_def {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) :
    HasLipschitzDivGrad vel ↔
      ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Ω.carrier, ∀ y ∈ Ω.carrier,
        ‖gradient (divergence (vel.u t)) x - gradient (divergence (vel.u t)) y‖ ≤ L * ‖x - y‖ ∧
        ‖gradient (divergence (vel.v t)) x - gradient (divergence (vel.v t)) y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

private lemma hasLipschitzDivGrad_symm {d : ℕ} {Ω : CompactStateSpace d}
    {vel : MarginalVelocityFields Ω} (h : HasLipschitzDivGrad vel) :
    HasLipschitzDivGrad (velSymm vel) := by
  obtain ⟨L, hL0, hL⟩ := h
  exact ⟨L, hL0, fun t ht x hx y hy ↦ (hL t ht x hx y hy).symm⟩

private lemma norm_fderiv_divergence_sub_le_of_contDiff_three {d : ℕ} {Ω : CompactStateSpace d}
    {w : Euclid d → Euclid d} (hw : ContDiff ℝ 3 w) {M : ℝ} (_hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Ω.carrier, ‖iteratedFDeriv ℝ 3 w x‖ ≤ M)
    {x y : Euclid d} (hx : x ∈ Ω.carrier) (hy : y ∈ Ω.carrier) :
    ‖fderiv ℝ (divergence w) x - fderiv ℝ (divergence w) y‖ ≤ (d : ℝ) * M * ‖x - y‖ := by
  have hfd_c2 : ContDiff ℝ 2 (fderiv ℝ w) := hw.fderiv_right (m := 2) (by norm_num)
  have hfd_diff : Differentiable ℝ (fderiv ℝ w) :=
    (hfd_c2.of_le (by norm_num)).differentiable one_ne_zero
  have hfd2_diff : Differentiable ℝ (fderiv ℝ (fderiv ℝ w)) :=
    (hfd_c2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hfd_lip : ‖fderiv ℝ (fderiv ℝ w) x - fderiv ℝ (fderiv ℝ w) y‖ ≤ M * ‖x - y‖ := by
    refine Ω.convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hfd2_diff z)
      (fun z hz ↦ ?_) hy hx
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact hM z hz
  let L_i : Fin d → (Euclid d →L[ℝ] Euclid d) →L[ℝ] ℝ := fun i ↦
    (InnerProductSpace.toDual ℝ (Euclid d) (stdBasisVec i)).comp
      (ContinuousLinearMap.apply ℝ (Euclid d) (stdBasisVec i))
  have hLi_norm (i : Fin d) : ‖L_i i‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
    dsimp only [L_i, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      ContinuousLinearMap.apply_apply]
    rw [Real.norm_eq_abs, one_mul]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)).trans_eq
        (by rw [norm_stdBasisVec, one_mul, mul_one]))
  have hdiv_fd (z : Euclid d) : fderiv ℝ (divergence w) z =
      ∑ i : Fin d, (L_i i).comp (fderiv ℝ (fderiv ℝ w) z) := by
    have hdiv_eq : divergence w = fun z ↦ ∑ i : Fin d, L_i i (fderiv ℝ w z) := by
      ext z; rw [divergence_eq_sum_single]; rfl
    have htot := HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun i z ↦ L_i i (fderiv ℝ w z))
      fun i _ ↦ (L_i i).hasFDerivAt.comp z (hfd_diff z).hasFDerivAt
    rw [hdiv_eq, htot.fderiv]
  rw [hdiv_fd x, hdiv_fd y, ← Finset.sum_sub_distrib]
  have hterm (i : Fin d) :
      ‖(L_i i).comp (fderiv ℝ (fderiv ℝ w) x) - (L_i i).comp (fderiv ℝ (fderiv ℝ w) y)‖ ≤
        M * ‖x - y‖ := by
    have hsub : (L_i i).comp (fderiv ℝ (fderiv ℝ w) x) - (L_i i).comp (fderiv ℝ (fderiv ℝ w) y) =
        (L_i i).comp (fderiv ℝ (fderiv ℝ w) x - fderiv ℝ (fderiv ℝ w) y) := by
      ext v; simp
    rw [hsub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hLi_norm i) hfd_lip (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ M * ‖x - y‖)
    fun i _ ↦ hterm i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Uniform `C³` spatial regularity of `(u_t, v_t)` with bounded third derivatives on `Ω.carrier`
implies `HasLipschitzDivGrad`. -/
theorem hasLipschitzDivGrad_of_contDiff_three {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω)
    (hu3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 3 (vel.u t))
    (hv3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 3 (vel.v t))
    (hbd3 : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Ω.carrier,
      ‖iteratedFDeriv ℝ 3 (vel.u t) x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 3 (vel.v t) x‖ ≤ M) :
    HasLipschitzDivGrad vel := by
  obtain ⟨M, hM0, hM⟩ := hbd3
  refine ⟨(d : ℝ) * M, by positivity, fun t ht x hx y hy ↦ ⟨?_, ?_⟩⟩
  · rw [norm_gradient_sub_eq_norm_fderiv_sub]
    exact norm_fderiv_divergence_sub_le_of_contDiff_three (hu3 t ht) hM0
      (fun z hz ↦ (hM t ht z hz).1) hx hy
  · rw [norm_gradient_sub_eq_norm_fderiv_sub]
    exact norm_fderiv_divergence_sub_le_of_contDiff_three (hv3 t ht) hM0
      (fun z hz ↦ (hM t ht z hz).2) hx hy

/-- The non-degenerate witness `unitBallVelocityFields d hd` satisfies `HasLipschitzDivGrad`. -/
theorem unitBallVelocityFields_hasLipschitzDivGrad {d : ℕ} (hd : 0 < d) :
    HasLipschitzDivGrad (unitBallVelocityFields d hd) := by
  have hw3 : ContDiff ℝ 3 (unitBallSpatialField d hd) :=
    ((unitBallBump d).contDiff (n := 3)).smul contDiff_const
  obtain ⟨C, hC⟩ := (closedUnitBall d).isCompact.exists_bound_of_continuousOn
    (hw3.continuous_iteratedFDeriv le_rfl).continuousOn
  refine hasLipschitzDivGrad_of_contDiff_three (unitBallVelocityFields d hd)
    (fun t _ ↦ hw3.const_smul (Real.sin t)) (fun t _ ↦ hw3.const_smul (Real.cos t))
    ⟨max C 0, le_max_right C 0, fun t _ x hx ↦ ?_⟩
  have hsmul (c : ℝ) (hc : |c| ≤ 1) :
      ‖iteratedFDeriv ℝ 3 (fun y ↦ c • unitBallSpatialField d hd y) x‖ ≤ max C 0 := by
    rw [iteratedFDeriv_const_smul_apply' (hw3.contDiffAt.of_le le_rfl), norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hc ((hC x hx).trans (le_max_left C 0)) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  exact ⟨hsmul (Real.sin t) (Real.abs_sin_le_one t), hsmul (Real.cos t) (Real.abs_cos_le_one t)⟩

/-! ### 2. Spatial and temporal Lipschitz regularity of marginal scores and forcing terms -/

private lemma intervalIntegrable_fderiv_div_flowU {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : Euclid d}
    (hz : z ∈ Ω.carrier) (a b : ℝ) :
    IntervalIntegrable (fun τ ↦
      (fderiv ℝ (divergence (vel.u (projIcc (0 : ℝ) 1 zero_le_one τ)))
        (flowU vel t (projIcc (0 : ℝ) 1 zero_le_one τ) z)).comp
        (fderiv ℝ (flowU vel t (projIcc (0 : ℝ) 1 zero_le_one τ)) z)) volume a b := by
  refine Continuous.intervalIntegrable ?_ a b
  let q : ℝ → ℝ × ℝ × Euclid d :=
    fun τ ↦ (t, (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ), z)
  have hq_cont : Continuous q :=
    continuous_const.prodMk ((continuous_subtype_val.comp
      (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))).prodMk continuous_const)
  have hq_mem : ∀ τ, q τ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Ω.carrier :=
    fun τ ↦ ⟨ht, (projIcc (0 : ℝ) 1 zero_le_one τ).2, hz⟩
  have hfl : Continuous fun τ ↦ flowU vel t (projIcc (0 : ℝ) 1 zero_le_one τ) z :=
    (continuousOn_flowU_triple vel).comp_continuous hq_cont hq_mem
  have hfd : Continuous fun τ ↦ fderiv ℝ (flowU vel t (projIcc (0 : ℝ) 1 zero_le_one τ)) z :=
    (continuousOn_fderiv_flowU_triple vel).comp_continuous hq_cont hq_mem
  have hdiv : Continuous fun τ ↦
      fderiv ℝ (divergence (vel.u (projIcc (0 : ℝ) 1 zero_le_one τ)))
        (flowU vel t (projIcc (0 : ℝ) 1 zero_le_one τ) z) :=
    (continuous_fderiv_div_u_proj vel).comp (continuous_id.prodMk hfl)
  exact hdiv.clm_comp hfd

private lemma logμ0_fderiv_sub_le {d : ℕ} (A : TransferAssumptions d) {x y : Euclid d}
    (hx : x ∈ A.Ω.carrier) (hy : y ∈ A.Ω.carrier) :
    ‖fderiv ℝ (fun z ↦ Real.log (A.ref.μ0Density z)) x -
        fderiv ℝ (fun z ↦ Real.log (A.ref.μ0Density z)) y‖ ≤ A.ref.C_μν * ‖x - y‖ := by
  set g₀ : Euclid d → ℝ := fun z ↦ Real.log (A.ref.μ0Density z)
  rw [← norm_gradient_sub_eq_norm_fderiv_sub]
  have hgrad_c1 : ContDiff ℝ 1 (gradient g₀) :=
    (InnerProductSpace.toDual ℝ (Euclid d)).symm.contDiff.comp
      (A.ref.log_μ0_contDiff.fderiv_right (m := 1) (by norm_num))
  exact A.Ω.convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hgrad_c1.differentiable one_ne_zero z)
    (fun z hz ↦ (c2ScalarNormOn_bounds A.Ω.isCompact A.ref.log_μ0_contDiff hz).2.2.trans
      A.ref.log_μ0_c2_le) hy hx

private lemma logμ0_fderiv_le {d : ℕ} (A : TransferAssumptions d) {x : Euclid d}
    (hx : x ∈ A.Ω.carrier) :
    ‖fderiv ℝ (fun z ↦ Real.log (A.ref.μ0Density z)) x‖ ≤ A.ref.C_μν := by
  rw [← norm_gradient_eq_norm_fderiv]
  exact (c2ScalarNormOn_bounds A.Ω.isCompact A.ref.log_μ0_contDiff hx).2.1.trans
    A.ref.log_μ0_c2_le

private lemma score_μ_spatial_lipschitz_const {d : ℕ} (A : TransferAssumptions d)
    {L_div : ℝ} (hL_div0 : 0 ≤ L_div)
    (hL_div : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ A.Ω.carrier, ∀ y ∈ A.Ω.carrier,
      ‖gradient (divergence (A.vel.u t)) x - gradient (divergence (A.vel.u t)) y‖ ≤
        L_div * ‖x - y‖) :
    let L_sp := Classical.choose (exists_fderiv_flowU_space_lip A.vel)
    let C := (A.ref.C_μν * Real.exp (2 * A.vel.C_uv) + A.ref.C_μν * L_sp) +
      (L_div * Real.exp (2 * A.vel.C_uv) + A.vel.C_uv * L_sp)
    0 ≤ C ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ A.Ω.carrier, ∀ y ∈ A.Ω.carrier,
      ‖gradient (logμDensity A t) x - gradient (logμDensity A t) y‖ ≤ C * ‖x - y‖ := by
  intro L_sp C
  have hL_sp := Classical.choose_spec (exists_fderiv_flowU_space_lip A.vel)
  have hC0 : 0 ≤ C := by
    have := A.ref.hC_μν_nonneg; have := A.vel.hC_uv_nonneg; have := hL_sp.1; positivity
  refine ⟨hC0, fun t ht x hx y hy ↦ ?_⟩
  rw [norm_gradient_sub_eq_norm_fderiv_sub,
    (hasFDerivAt_logμDensity A ht x).fderiv, (hasFDerivAt_logμDensity A ht y).fderiv]
  set g₀ : Euclid d → ℝ := fun z ↦ Real.log (A.ref.μ0Density z)
  have hx0 : flowU A.vel t 0 x ∈ A.Ω.carrier := flowU_mem A.vel ht zero_mem_Icc01 hx
  have hy0 : flowU A.vel t 0 y ∈ A.Ω.carrier := flowU_mem A.vel ht zero_mem_Icc01 hy
  have hg₀_lip : ‖fderiv ℝ g₀ (flowU A.vel t 0 x) - fderiv ℝ g₀ (flowU A.vel t 0 y)‖ ≤
      A.ref.C_μν * (Real.exp A.vel.C_uv * ‖x - y‖) :=
    (logμ0_fderiv_sub_le A hx0 hy0).trans (mul_le_mul_of_nonneg_left
      (norm_flowU_sub_le_on_carrier A.vel ht zero_mem_Icc01 hx hy) A.ref.hC_μν_nonneg)
  have hexp2 : Real.exp A.vel.C_uv * Real.exp A.vel.C_uv = Real.exp (2 * A.vel.C_uv) := by
    rw [← Real.exp_add]; ring_nf
  have hterm1 : ‖(fderiv ℝ g₀ (flowU A.vel t 0 x)).comp (fderiv ℝ (flowU A.vel t 0) x) -
      (fderiv ℝ g₀ (flowU A.vel t 0 y)).comp (fderiv ℝ (flowU A.vel t 0) y)‖ ≤
      (A.ref.C_μν * Real.exp (2 * A.vel.C_uv) + A.ref.C_μν * L_sp) * ‖x - y‖ := by
    refine (norm_clm_comp_sub_comp_le _ _ _ _).trans ?_
    calc _ ≤ (A.ref.C_μν * (Real.exp A.vel.C_uv * ‖x - y‖)) * Real.exp A.vel.C_uv +
          A.ref.C_μν * (L_sp * ‖x - y‖) := by
          exact add_le_add
            (mul_le_mul hg₀_lip (norm_fderiv_flowU_le_exp A.vel ht zero_mem_Icc01 hx)
              (norm_nonneg _)
              (by have := A.ref.hC_μν_nonneg; have := A.vel.hC_uv_nonneg; positivity))
            (mul_le_mul (logμ0_fderiv_le A hy0) (hL_sp.2 t ht 0 zero_mem_Icc01 x y)
              (norm_nonneg _) A.ref.hC_μν_nonneg)
      _ = (A.ref.C_μν * (Real.exp A.vel.C_uv * Real.exp A.vel.C_uv) + A.ref.C_μν * L_sp) *
            ‖x - y‖ := by ring
      _ = _ := by rw [hexp2]
  let G : Euclid d → ℝ → (Euclid d →L[ℝ] ℝ) := fun z τ ↦
    (fderiv ℝ (divergence (A.vel.u (projIcc (0 : ℝ) 1 zero_le_one τ)))
      (flowU A.vel t (projIcc (0 : ℝ) 1 zero_le_one τ) z)).comp
      (fderiv ℝ (flowU A.vel t (projIcc (0 : ℝ) 1 zero_le_one τ)) z)
  have hG_int (z : Euclid d) (hz : z ∈ A.Ω.carrier) : IntervalIntegrable (G z) volume 0 t :=
    intervalIntegrable_fderiv_div_flowU A.vel ht hz 0 t
  have hterm2 : ‖(∫ τ in (0 : ℝ)..t, G x τ) - ∫ τ in (0 : ℝ)..t, G y τ‖ ≤
      (L_div * Real.exp (2 * A.vel.C_uv) + A.vel.C_uv * L_sp) * ‖x - y‖ := by
    rw [← intervalIntegral.integral_sub (hG_int x hx) (hG_int y hy)]
    have habs : |t - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (L_div * Real.exp (2 * A.vel.C_uv) + A.vel.C_uv * L_sp) * ‖x - y‖)
      fun τ hτ ↦ ?_).trans ((mul_le_mul_of_nonneg_left habs (by
        have := A.vel.hC_uv_nonneg; have := hL_sp.1; positivity)).trans_eq (mul_one _))
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc zero_mem_Icc01 ht (uIoc_subset_uIcc hτ)
    dsimp only [G]; rw [projIcc_of_mem zero_le_one hτ']
    have hxτ : flowU A.vel t τ x ∈ A.Ω.carrier := flowU_mem A.vel ht hτ' hx
    have hyτ : flowU A.vel t τ y ∈ A.Ω.carrier := flowU_mem A.vel ht hτ' hy
    have hdiv_lip : ‖fderiv ℝ (divergence (A.vel.u τ)) (flowU A.vel t τ x) -
        fderiv ℝ (divergence (A.vel.u τ)) (flowU A.vel t τ y)‖ ≤
        L_div * (Real.exp A.vel.C_uv * ‖x - y‖) := by
      rw [← norm_gradient_sub_eq_norm_fderiv_sub]
      exact (hL_div τ hτ' _ hxτ _ hyτ).trans (mul_le_mul_of_nonneg_left
        (norm_flowU_sub_le_on_carrier A.vel ht hτ' hx hy) hL_div0)
    have hdiv_bd : ‖fderiv ℝ (divergence (A.vel.u τ)) (flowU A.vel t τ y)‖ ≤ A.vel.C_uv := by
      rw [← norm_gradient_eq_norm_fderiv]; exact (u_bounds_on_carrier A.vel hτ' hyτ).2.2.2
    refine (norm_clm_comp_sub_comp_le _ _ _ _).trans ?_
    calc _ ≤ (L_div * (Real.exp A.vel.C_uv * ‖x - y‖)) * Real.exp A.vel.C_uv +
          A.vel.C_uv * (L_sp * ‖x - y‖) := by
          exact add_le_add
            (mul_le_mul hdiv_lip (norm_fderiv_flowU_le_exp A.vel ht hτ' hx)
              (norm_nonneg _) (by positivity))
            (mul_le_mul hdiv_bd (hL_sp.2 t ht τ hτ' x y) (norm_nonneg _) A.vel.hC_uv_nonneg)
      _ = (L_div * (Real.exp A.vel.C_uv * Real.exp A.vel.C_uv) + A.vel.C_uv * L_sp) *
            ‖x - y‖ := by ring
      _ = _ := by rw [hexp2]
  have hsplit_norm : ∀ A₁ A₂ B₁ B₂ : Euclid d →L[ℝ] ℝ,
      ‖(A₁ - B₁) - (A₂ - B₂)‖ ≤ ‖A₁ - A₂‖ + ‖B₁ - B₂‖ := fun A₁ A₂ B₁ B₂ ↦ by
    rw [show (A₁ - B₁) - (A₂ - B₂) = (A₁ - A₂) - (B₁ - B₂) by abel]
    exact norm_sub_le _ _
  refine (hsplit_norm _ _ _ _).trans ?_
  dsimp only [G] at hterm2
  calc _ ≤ (A.ref.C_μν * Real.exp (2 * A.vel.C_uv) + A.ref.C_μν * L_sp) * ‖x - y‖ +
        (L_div * Real.exp (2 * A.vel.C_uv) + A.vel.C_uv * L_sp) * ‖x - y‖ :=
      add_le_add hterm1 hterm2
    _ = C * ‖x - y‖ := by dsimp only [C]; ring

/-- Uniform spatial Lipschitz regularity of marginal scores `∇ log μ_t` and `∇ log ν_t` on
`A.Ω.carrier` for `t ∈ [0, 1]` under `HasLipschitzDivGrad`. -/
theorem score_spatial_lipschitz {d : ℕ} (A : TransferAssumptions d)
    (hdiv : HasLipschitzDivGrad A.vel) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ A.Ω.carrier, ∀ y ∈ A.Ω.carrier,
      ‖gradient (logμDensity A t) x - gradient (logμDensity A t) y‖ ≤ L * ‖x - y‖ ∧
      ‖gradient (logνDensity A t) x - gradient (logνDensity A t) y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L_div, hL_div0, hL_div⟩ := hdiv
  have hμ := score_μ_spatial_lipschitz_const A hL_div0
    fun t ht x hx y hy ↦ (hL_div t ht x hx y hy).1
  have hν := score_μ_spatial_lipschitz_const (transferSymm A) hL_div0
    fun t ht x hx y hy ↦ (hL_div t ht x hx y hy).2
  set L1 := Classical.choose (exists_fderiv_flowU_space_lip A.vel)
  let C1 := (A.ref.C_μν * Real.exp (2 * A.vel.C_uv) + A.ref.C_μν * L1) +
    (L_div * Real.exp (2 * A.vel.C_uv) + A.vel.C_uv * L1)
  set L2 := Classical.choose (exists_fderiv_flowU_space_lip (transferSymm A).vel)
  let C2 := (A.ref.C_μν * Real.exp (2 * A.vel.C_uv) + A.ref.C_μν * L2) +
    (L_div * Real.exp (2 * A.vel.C_uv) + A.vel.C_uv * L2)
  refine ⟨max C1 C2, le_max_of_le_left hμ.1, fun t ht x hx y hy ↦ ⟨?_, ?_⟩⟩
  · exact (hμ.2 t ht x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left C1 C2) (norm_nonneg _))
  · exact (hν.2 t ht x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right C1 C2) (norm_nonneg _))

private lemma score_μ_time_lipschitz_const {d : ℕ} (A : TransferAssumptions d)
    {L_div : ℝ} (hL_div0 : 0 ≤ L_div)
    (hL_div : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ A.Ω.carrier, ∀ y ∈ A.Ω.carrier,
      ‖gradient (divergence (A.vel.u t)) x - gradient (divergence (A.vel.u t)) y‖ ≤
        L_div * ‖x - y‖) :
    let L_tm := Classical.choose (exists_fderiv_flowU_time_lip A.vel)
    let C := (A.ref.C_μν * (A.vel.C_uv * Real.exp (2 * A.vel.C_uv)) + A.ref.C_μν * L_tm) +
      (L_div * (A.vel.C_uv * Real.exp (2 * A.vel.C_uv)) + A.vel.C_uv * L_tm) +
      A.vel.C_uv * Real.exp A.vel.C_uv
    0 ≤ C ∧ ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ A.Ω.carrier,
      ‖gradient (logμDensity A r) y - gradient (logμDensity A t) y‖ ≤ C * |r - t| := by
  intro L_tm C
  have hL_tm := Classical.choose_spec (exists_fderiv_flowU_time_lip A.vel)
  have hC0 : 0 ≤ C := by
    have := A.ref.hC_μν_nonneg; have := A.vel.hC_uv_nonneg; have := hL_tm.1; positivity
  refine ⟨hC0, fun r hr t ht y hy ↦ ?_⟩
  rw [norm_gradient_sub_gradient_eq,
    (hasFDerivAt_logμDensity A hr y).fderiv, (hasFDerivAt_logμDensity A ht y).fderiv]
  set g₀ : Euclid d → ℝ := fun z ↦ Real.log (A.ref.μ0Density z)
  have hr0 : flowU A.vel r 0 y ∈ A.Ω.carrier := flowU_mem A.vel hr zero_mem_Icc01 hy
  have ht0 : flowU A.vel t 0 y ∈ A.Ω.carrier := flowU_mem A.vel ht zero_mem_Icc01 hy
  have hexp2 : Real.exp A.vel.C_uv * Real.exp A.vel.C_uv = Real.exp (2 * A.vel.C_uv) := by
    rw [← Real.exp_add]; ring_nf
  have hg₀_lip : ‖fderiv ℝ g₀ (flowU A.vel r 0 y) - fderiv ℝ g₀ (flowU A.vel t 0 y)‖ ≤
      A.ref.C_μν * ((A.vel.C_uv * Real.exp A.vel.C_uv) * |r - t|) :=
    (logμ0_fderiv_sub_le A hr0 ht0).trans (mul_le_mul_of_nonneg_left
      (norm_flowU_sub_time_on_carrier A.vel hr ht zero_mem_Icc01 hy) A.ref.hC_μν_nonneg)
  have hterm1 : ‖(fderiv ℝ g₀ (flowU A.vel r 0 y)).comp (fderiv ℝ (flowU A.vel r 0) y) -
      (fderiv ℝ g₀ (flowU A.vel t 0 y)).comp (fderiv ℝ (flowU A.vel t 0) y)‖ ≤
      (A.ref.C_μν * (A.vel.C_uv * Real.exp (2 * A.vel.C_uv)) + A.ref.C_μν * L_tm) * |r - t| := by
    refine (norm_clm_comp_sub_comp_le _ _ _ _).trans ?_
    calc _ ≤ (A.ref.C_μν * ((A.vel.C_uv * Real.exp A.vel.C_uv) * |r - t|)) * Real.exp A.vel.C_uv +
          A.ref.C_μν * (L_tm * |r - t|) := by
          exact add_le_add
            (mul_le_mul hg₀_lip (norm_fderiv_flowU_le_exp A.vel hr zero_mem_Icc01 hy)
              (norm_nonneg _)
              (by have := A.ref.hC_μν_nonneg; have := A.vel.hC_uv_nonneg; positivity))
            (mul_le_mul (logμ0_fderiv_le A ht0) (hL_tm.2 r hr t ht 0 zero_mem_Icc01 y hy)
              (norm_nonneg _) A.ref.hC_μν_nonneg)
      _ = (A.ref.C_μν * (A.vel.C_uv * (Real.exp A.vel.C_uv * Real.exp A.vel.C_uv)) +
            A.ref.C_μν * L_tm) * |r - t| := by ring
      _ = _ := by rw [hexp2]
  let G : ℝ → ℝ → (Euclid d →L[ℝ] ℝ) := fun s τ ↦
    (fderiv ℝ (divergence (A.vel.u (projIcc (0 : ℝ) 1 zero_le_one τ)))
      (flowU A.vel s (projIcc (0 : ℝ) 1 zero_le_one τ) y)).comp
      (fderiv ℝ (flowU A.vel s (projIcc (0 : ℝ) 1 zero_le_one τ)) y)
  have hGr0t : IntervalIntegrable (G r) volume 0 t :=
    intervalIntegrable_fderiv_div_flowU A.vel hr hy 0 t
  have hGrtr : IntervalIntegrable (G r) volume t r :=
    intervalIntegrable_fderiv_div_flowU A.vel hr hy t r
  have hGt0t : IntervalIntegrable (G t) volume 0 t :=
    intervalIntegrable_fderiv_div_flowU A.vel ht hy 0 t
  have hsplit_int : (∫ τ in (0 : ℝ)..r, G r τ) - (∫ τ in (0 : ℝ)..t, G t τ) =
      (∫ τ in (0 : ℝ)..t, (G r τ - G t τ)) + ∫ τ in t..r, G r τ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hGr0t hGrtr, add_sub_right_comm,
      ← intervalIntegral.integral_sub hGr0t hGt0t]
  have htail : ‖∫ τ in t..r, G r τ‖ ≤ (A.vel.C_uv * Real.exp A.vel.C_uv) * |r - t| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc ht hr (uIoc_subset_uIcc hτ)
    dsimp only [G]; rw [projIcc_of_mem zero_le_one hτ']
    have hyτ : flowU A.vel r τ y ∈ A.Ω.carrier := flowU_mem A.vel hr hτ' hy
    have hdiv : ‖fderiv ℝ (divergence (A.vel.u τ)) (flowU A.vel r τ y)‖ ≤ A.vel.C_uv := by
      rw [← norm_gradient_eq_norm_fderiv]; exact (u_bounds_on_carrier A.vel hτ' hyτ).2.2.2
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hdiv (norm_fderiv_flowU_le_exp A.vel hr hτ' hy)
        (norm_nonneg _) A.vel.hC_uv_nonneg)
  have hmain : ‖∫ τ in (0 : ℝ)..t, (G r τ - G t τ)‖ ≤
      (L_div * (A.vel.C_uv * Real.exp (2 * A.vel.C_uv)) + A.vel.C_uv * L_tm) * |r - t| := by
    have habs : |t - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (L_div * (A.vel.C_uv * Real.exp (2 * A.vel.C_uv)) + A.vel.C_uv * L_tm) * |r - t|)
      fun τ hτ ↦ ?_).trans ((mul_le_mul_of_nonneg_left habs (by
        have := A.vel.hC_uv_nonneg; have := hL_tm.1; positivity)).trans_eq (mul_one _))
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc zero_mem_Icc01 ht (uIoc_subset_uIcc hτ)
    dsimp only [G]; rw [projIcc_of_mem zero_le_one hτ']
    have hrτ : flowU A.vel r τ y ∈ A.Ω.carrier := flowU_mem A.vel hr hτ' hy
    have htτ : flowU A.vel t τ y ∈ A.Ω.carrier := flowU_mem A.vel ht hτ' hy
    have hdiv_lip : ‖fderiv ℝ (divergence (A.vel.u τ)) (flowU A.vel r τ y) -
        fderiv ℝ (divergence (A.vel.u τ)) (flowU A.vel t τ y)‖ ≤
        L_div * ((A.vel.C_uv * Real.exp A.vel.C_uv) * |r - t|) := by
      rw [← norm_gradient_sub_eq_norm_fderiv_sub]
      exact (hL_div τ hτ' _ hrτ _ htτ).trans (mul_le_mul_of_nonneg_left
        (norm_flowU_sub_time_on_carrier A.vel hr ht hτ' hy) hL_div0)
    have hdiv_bd : ‖fderiv ℝ (divergence (A.vel.u τ)) (flowU A.vel t τ y)‖ ≤ A.vel.C_uv := by
      rw [← norm_gradient_eq_norm_fderiv]; exact (u_bounds_on_carrier A.vel hτ' htτ).2.2.2
    refine (norm_clm_comp_sub_comp_le _ _ _ _).trans ?_
    calc _ ≤ (L_div * ((A.vel.C_uv * Real.exp A.vel.C_uv) * |r - t|)) * Real.exp A.vel.C_uv +
          A.vel.C_uv * (L_tm * |r - t|) := by
          exact add_le_add
            (mul_le_mul hdiv_lip (norm_fderiv_flowU_le_exp A.vel hr hτ' hy)
              (norm_nonneg _) (by have := A.vel.hC_uv_nonneg; positivity))
            (mul_le_mul hdiv_bd (hL_tm.2 r hr t ht τ hτ' y hy) (norm_nonneg _) A.vel.hC_uv_nonneg)
      _ = (L_div * (A.vel.C_uv * (Real.exp A.vel.C_uv * Real.exp A.vel.C_uv)) +
            A.vel.C_uv * L_tm) * |r - t| := by ring
      _ = _ := by rw [hexp2]
  have hterm2 : ‖(∫ τ in (0 : ℝ)..r, G r τ) - (∫ τ in (0 : ℝ)..t, G t τ)‖ ≤
      ((L_div * (A.vel.C_uv * Real.exp (2 * A.vel.C_uv)) + A.vel.C_uv * L_tm) +
        A.vel.C_uv * Real.exp A.vel.C_uv) * |r - t| := by
    rw [hsplit_int]
    exact (norm_add_le _ _).trans ((add_le_add hmain htail).trans_eq (by ring))
  dsimp only [G] at hterm2
  have hsplit_norm : ∀ A₁ A₂ B₁ B₂ : Euclid d →L[ℝ] ℝ,
      ‖(A₁ - B₁) - (A₂ - B₂)‖ ≤ ‖A₁ - A₂‖ + ‖B₁ - B₂‖ := fun A₁ A₂ B₁ B₂ ↦ by
    rw [show (A₁ - B₁) - (A₂ - B₂) = (A₁ - A₂) - (B₁ - B₂) by abel]
    exact norm_sub_le _ _
  exact (hsplit_norm _ _ _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by dsimp only [C]; ring))

/-- **Temporal `L^∞` Lipschitz regularity of the marginal scores** (`lem:score_time_lip`): under
`TransferAssumptions` and `HasLipschitzDivGrad A.vel`, there exists `L_score ≥ 0` such that
`supNormOn A.Ω.carrier (∇ log μ_r - ∇ log μ_t) +`
`supNormOn A.Ω.carrier (∇ log ν_r - ∇ log ν_t) ≤ L_score |r - t|`. -/
theorem score_time_lipschitz {d : ℕ} (A : TransferAssumptions d)
    (hdiv : HasLipschitzDivGrad A.vel) :
    ∃ L_score : ℝ, 0 ≤ L_score ∧ ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      supNormOn A.Ω.carrier
          (fun x ↦ gradient (logμDensity A r) x - gradient (logμDensity A t) x) +
        supNormOn A.Ω.carrier
          (fun y ↦ gradient (logνDensity A r) y - gradient (logνDensity A t) y) ≤
        L_score * |r - t| := by
  obtain ⟨L_div, hL_div0, hL_div⟩ := hdiv
  have hμ := score_μ_time_lipschitz_const A hL_div0 fun t ht x hx y hy ↦ (hL_div t ht x hx y hy).1
  have hν := score_μ_time_lipschitz_const (transferSymm A) hL_div0
    fun t ht x hx y hy ↦ (hL_div t ht x hx y hy).2
  set Cμ := Classical.choose (exists_fderiv_flowU_time_lip A.vel)
  let C1 := (A.ref.C_μν * (A.vel.C_uv * Real.exp (2 * A.vel.C_uv)) + A.ref.C_μν * Cμ) +
    (L_div * (A.vel.C_uv * Real.exp (2 * A.vel.C_uv)) + A.vel.C_uv * Cμ) +
    A.vel.C_uv * Real.exp A.vel.C_uv
  set Cν := Classical.choose (exists_fderiv_flowU_time_lip (transferSymm A).vel)
  let C2 := (A.ref.C_μν * (A.vel.C_uv * Real.exp (2 * A.vel.C_uv)) + A.ref.C_μν * Cν) +
    (L_div * (A.vel.C_uv * Real.exp (2 * A.vel.C_uv)) + A.vel.C_uv * Cν) +
    A.vel.C_uv * Real.exp A.vel.C_uv
  refine ⟨C1 + C2, add_nonneg hμ.1 hν.1, fun r hr t ht ↦ ?_⟩
  have hb1 : supNormOn A.Ω.carrier
      (fun x ↦ gradient (logμDensity A r) x - gradient (logμDensity A t) x) ≤ C1 * |r - t| :=
    supNormOn_le_of_forall_le (mul_nonneg hμ.1 (abs_nonneg _)) fun x hx ↦ hμ.2 r hr t ht x hx
  have hb2 : supNormOn A.Ω.carrier
      (fun y ↦ gradient (logνDensity A r) y - gradient (logνDensity A t) y) ≤ C2 * |r - t| :=
    supNormOn_le_of_forall_le (mul_nonneg hν.1 (abs_nonneg _)) fun y hy ↦ hν.2 r hr t ht y hy
  exact (add_le_add hb1 hb2).trans_eq (by ring)

private lemma divergence_sub {d : ℕ} {u₁ u₂ : Euclid d → Euclid d} {x : Euclid d}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x) :
    divergence (fun z ↦ u₁ z - u₂ z) x = divergence u₁ x - divergence u₂ x := by
  have hfd : fderiv ℝ (fun z ↦ u₁ z - u₂ z) x = fderiv ℝ u₁ x - fderiv ℝ u₂ x :=
    (hu₁.hasFDerivAt.sub hu₂.hasFDerivAt).fderiv
  rw [divergence_def, divergence_def, divergence_def, hfd]
  exact map_sub (LinearMap.trace ℝ (Euclid d)) (fderiv ℝ u₁ x).toLinearMap
    (fderiv ℝ u₂ x).toLinearMap

private lemma divergence_u_sub_le {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x y : Euclid d}
    (hx : x ∈ Ω.carrier) (hy : y ∈ Ω.carrier) :
    |divergence (vel.u t) x - divergence (vel.u t) y| ≤ vel.C_uv * ‖x - y‖ := by
  have hdiff : Differentiable ℝ (divergence (vel.u t)) :=
    (contDiff_divergence (vel.u_contDiff t ht)).differentiable one_ne_zero
  simpa only [Real.norm_eq_abs] using Ω.convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdiff z) (fun z hz ↦ by
      rw [← norm_gradient_eq_norm_fderiv]; exact (u_bounds_on_carrier vel ht hz).2.2.2) hy hx

private lemma u_sub_le_on_carrier {d : ℕ} {Ω : CompactStateSpace d}
    (vel : MarginalVelocityFields Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x y : Euclid d}
    (hx : x ∈ Ω.carrier) (hy : y ∈ Ω.carrier) :
    ‖vel.u t x - vel.u t y‖ ≤ vel.C_uv * ‖x - y‖ := by
  have hdiff : Differentiable ℝ (vel.u t) :=
    ((vel.u_contDiff t ht).of_le (by norm_num)).differentiable one_ne_zero
  exact Ω.convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
    (fun z hz ↦ (u_bounds_on_carrier vel ht hz).2.1) hy hx

/-- Uniform spatial Lipschitz regularity of the continuity-equation forcing terms `ζ_t` and `η_t`
on `A.Ω.carrier` for `t ∈ [0, 1]` under `HasLipschitzDivGrad`. -/
theorem forcing_spatial_lipschitz {d : ℕ} (A : TransferAssumptions d)
    (hdiv : HasLipschitzDivGrad A.vel) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ A.Ω.carrier, ∀ y ∈ A.Ω.carrier,
      |forcingZeta A t x - forcingZeta A t y| ≤ L * ‖x - y‖ ∧
      |forcingEta A t x - forcingEta A t y| ≤ L * ‖x - y‖ := by
  obtain ⟨L_sc, hL_sc0, hsc⟩ := score_spatial_lipschitz A hdiv
  let L := A.vel.C_uv + A.vel.C_uv * scoreBound A + A.vel.C_uv * L_sc
  have hL0 : 0 ≤ L := by
    have := A.vel.hC_uv_nonneg; have := scoreBound_nonneg A; positivity
  refine ⟨L, hL0, fun t ht x hx y hy ↦ ⟨?_, ?_⟩⟩
  · rw [forcingZeta_def, forcingZeta_def]
    have hsplit : (-divergence (A.vel.u t) x - ⟪A.vel.u t x, gradient (logμDensity A t) x⟫_ℝ) -
        (-divergence (A.vel.u t) y - ⟪A.vel.u t y, gradient (logμDensity A t) y⟫_ℝ) =
        -(divergence (A.vel.u t) x - divergence (A.vel.u t) y) -
          (⟪A.vel.u t x - A.vel.u t y, gradient (logμDensity A t) x⟫_ℝ +
            ⟪A.vel.u t y, gradient (logμDensity A t) x - gradient (logμDensity A t) y⟫_ℝ) := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [hsplit]
    have h1 := divergence_u_sub_le A.vel ht hx hy
    have h2 : |⟪A.vel.u t x - A.vel.u t y, gradient (logμDensity A t) x⟫_ℝ| ≤
        (A.vel.C_uv * scoreBound A) * ‖x - y‖ :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul (u_sub_le_on_carrier A.vel ht hx hy)
        (norm_gradient_logDensity_le_scoreBound A ht hx).1 (norm_nonneg _)
        (mul_nonneg A.vel.hC_uv_nonneg (norm_nonneg _))).trans_eq (by ring))
    have h3 : |⟪A.vel.u t y, gradient (logμDensity A t) x - gradient (logμDensity A t) y⟫_ℝ| ≤
        (A.vel.C_uv * L_sc) * ‖x - y‖ :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul (u_bounds_on_carrier A.vel ht hy).1
        (hsc t ht x hx y hy).1 (norm_nonneg _) A.vel.hC_uv_nonneg).trans_eq (by ring))
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    calc _ ≤ |divergence (A.vel.u t) x - divergence (A.vel.u t) y| +
          (|⟪A.vel.u t x - A.vel.u t y, gradient (logμDensity A t) x⟫_ℝ| +
            |⟪A.vel.u t y, gradient (logμDensity A t) x - gradient (logμDensity A t) y⟫_ℝ|) :=
        add_le_add le_rfl (abs_add_le _ _)
      _ ≤ A.vel.C_uv * ‖x - y‖ + ((A.vel.C_uv * scoreBound A) * ‖x - y‖ +
            (A.vel.C_uv * L_sc) * ‖x - y‖) := add_le_add h1 (add_le_add h2 h3)
      _ = L * ‖x - y‖ := by dsimp only [L]; ring
  · rw [forcingEta_def, forcingEta_def]
    change |-divergence ((transferSymm A).vel.u t) x -
          ⟪(transferSymm A).vel.u t x, gradient (logμDensity (transferSymm A) t) x⟫_ℝ -
        (-divergence ((transferSymm A).vel.u t) y -
          ⟪(transferSymm A).vel.u t y, gradient (logμDensity (transferSymm A) t) y⟫_ℝ)| ≤ _
    have hsplit : (-divergence ((transferSymm A).vel.u t) x -
          ⟪(transferSymm A).vel.u t x, gradient (logμDensity (transferSymm A) t) x⟫_ℝ) -
        (-divergence ((transferSymm A).vel.u t) y -
          ⟪(transferSymm A).vel.u t y, gradient (logμDensity (transferSymm A) t) y⟫_ℝ) =
        -(divergence ((transferSymm A).vel.u t) x - divergence ((transferSymm A).vel.u t) y) -
          (⟪(transferSymm A).vel.u t x - (transferSymm A).vel.u t y,
              gradient (logμDensity (transferSymm A) t) x⟫_ℝ +
            ⟪(transferSymm A).vel.u t y,
              gradient (logμDensity (transferSymm A) t) x -
                gradient (logμDensity (transferSymm A) t) y⟫_ℝ) := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [hsplit]
    have hCuv : (transferSymm A).vel.C_uv = A.vel.C_uv := rfl
    have h1 := divergence_u_sub_le (transferSymm A).vel ht hx hy
    rw [hCuv] at h1
    have h2 : |⟪(transferSymm A).vel.u t x - (transferSymm A).vel.u t y,
        gradient (logμDensity (transferSymm A) t) x⟫_ℝ| ≤
        (A.vel.C_uv * scoreBound A) * ‖x - y‖ :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul
        (u_sub_le_on_carrier (transferSymm A).vel ht hx hy)
        (norm_gradient_logDensity_le_scoreBound A ht hx).2 (norm_nonneg _)
        (mul_nonneg A.vel.hC_uv_nonneg (norm_nonneg _))).trans_eq (by rw [hCuv]; ring))
    have h3 : |⟪(transferSymm A).vel.u t y,
        gradient (logμDensity (transferSymm A) t) x -
          gradient (logμDensity (transferSymm A) t) y⟫_ℝ| ≤
        (A.vel.C_uv * L_sc) * ‖x - y‖ :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul
        (u_bounds_on_carrier (transferSymm A).vel ht hy).1
        (hsc t ht x hx y hy).2 (norm_nonneg _) A.vel.hC_uv_nonneg).trans_eq (by rw [hCuv]; ring))
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    calc _ ≤ |divergence ((transferSymm A).vel.u t) x - divergence ((transferSymm A).vel.u t) y| +
          (|⟪(transferSymm A).vel.u t x - (transferSymm A).vel.u t y,
              gradient (logμDensity (transferSymm A) t) x⟫_ℝ| +
            |⟪(transferSymm A).vel.u t y,
              gradient (logμDensity (transferSymm A) t) x -
                gradient (logμDensity (transferSymm A) t) y⟫_ℝ|) :=
        add_le_add le_rfl (abs_add_le _ _)
      _ ≤ A.vel.C_uv * ‖x - y‖ + ((A.vel.C_uv * scoreBound A) * ‖x - y‖ +
            (A.vel.C_uv * L_sc) * ‖x - y‖) := add_le_add h1 (add_le_add h2 h3)
      _ = L * ‖x - y‖ := by dsimp only [L]; ring

private lemma u_time_diff_bounds {d : ℕ} {Ω : CompactStateSpace d} (vel : MarginalVelocityFields Ω)
    {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) {x : Euclid d}
    (hx : x ∈ Ω.carrier) :
    ‖vel.u r x - vel.u t x‖ ≤ vel.L_uv * |r - t| ∧
      |divergence (vel.u r) x - divergence (vel.u t) x| ≤ vel.L_uv * |r - t| := by
  let w : Euclid d → Euclid d := fun z ↦ vel.u r z - vel.u t z
  have hur : ContDiff ℝ 1 (vel.u r) := (vel.u_contDiff r hr).of_le (by norm_num)
  have hut : ContDiff ℝ 1 (vel.u t) := (vel.u_contDiff t ht).of_le (by norm_num)
  have hw : ContDiff ℝ 1 w := hur.sub hut
  have hc1 : c1VecNormOn Ω.carrier w ≤ vel.L_uv * |r - t| :=
    (le_add_of_nonneg_right (c1VecNormOn_nonneg Ω.carrier _)).trans (vel.time_lip_c1 r hr t ht)
  refine ⟨(norm_le_c1VecNormOn Ω.isCompact hw hx).trans hc1, ?_⟩
  rw [← divergence_sub (hur.differentiable one_ne_zero x) (hut.differentiable one_ne_zero x)]
  exact (abs_divergence_le_c1VecNormOn Ω.isCompact hw hx).trans hc1

/-- **Spatiotemporal regularity of the forcing terms** (`lem:forcing_regularity`): under
`TransferAssumptions` and `HasLipschitzDivGrad A.vel`, `(ζ_t, η_t)` are uniformly bounded in
`L^∞(Ω) + Lip_Ω` and `L^∞`-Lipschitz in time. -/
theorem forcing_regularity {d : ℕ} (A : TransferAssumptions d)
    (hdiv : HasLipschitzDivGrad A.vel) :
    ∃ C_force L_force : ℝ, 0 ≤ C_force ∧ 0 ≤ L_force ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        supNormOn A.Ω.carrier (forcingZeta A t) +
          supNormOn A.Ω.carrier (forcingEta A t) +
          lipConstOn A.Ω.carrier (forcingZeta A t) +
          lipConstOn A.Ω.carrier (forcingEta A t) ≤ C_force) ∧
      ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        supNormOn A.Ω.carrier (fun x ↦ forcingZeta A r x - forcingZeta A t x) +
          supNormOn A.Ω.carrier (fun y ↦ forcingEta A r y - forcingEta A t y) ≤
            L_force * |r - t| := by
  obtain ⟨L_sp, hL_sp0, hsp⟩ := forcing_spatial_lipschitz A hdiv
  obtain ⟨L_sc, hL_sc0, hsc⟩ := score_time_lipschitz A hdiv
  let C_force := 2 * forcingSupBound A + 2 * L_sp
  let L_force := 2 * A.vel.L_uv * (1 + scoreBound A) + A.vel.C_uv * L_sc
  have hC0 : 0 ≤ C_force := by have := forcingSupBound_nonneg A; positivity
  have hL0 : 0 ≤ L_force := by
    have := A.vel.hL_uv_nonneg; have := A.vel.hC_uv_nonneg; have := scoreBound_nonneg A; positivity
  refine ⟨C_force, L_force, hC0, hL0, fun t ht ↦ ?_, fun r hr t ht ↦ ?_⟩
  · have hsup1 : supNormOn A.Ω.carrier (forcingZeta A t) ≤ forcingSupBound A :=
      supNormOn_le_of_forall_le (forcingSupBound_nonneg A) fun x hx ↦ (abs_forcing_le A ht hx).1
    have hsup2 : supNormOn A.Ω.carrier (forcingEta A t) ≤ forcingSupBound A :=
      supNormOn_le_of_forall_le (forcingSupBound_nonneg A) fun y hy ↦ (abs_forcing_le A ht hy).2
    have hlip1 : lipConstOn A.Ω.carrier (forcingZeta A t) ≤ L_sp :=
      (bddAbove_and_lipConstOn_le hL_sp0 fun x hx y hy ↦ by
        simpa only [dist_eq_norm, Real.norm_eq_abs] using (hsp t ht x hx y hy).1).2
    have hlip2 : lipConstOn A.Ω.carrier (forcingEta A t) ≤ L_sp :=
      (bddAbove_and_lipConstOn_le hL_sp0 fun x hx y hy ↦ by
        simpa only [dist_eq_norm, Real.norm_eq_abs] using (hsp t ht x hx y hy).2).2
    dsimp only [C_force]; linarith
  · have hsc_r := (hsc r hr t ht)
    have hsc1 : supNormOn A.Ω.carrier
        (fun x ↦ gradient (logμDensity A r) x - gradient (logμDensity A t) x) ≤ L_sc * |r - t| :=
      le_trans (le_add_of_nonneg_right (supNormOn_nonneg _ _)) hsc_r
    have hsc2 : supNormOn A.Ω.carrier
        (fun y ↦ gradient (logνDensity A r) y - gradient (logνDensity A t) y) ≤ L_sc * |r - t| :=
      le_trans (le_add_of_nonneg_left (supNormOn_nonneg _ _)) hsc_r
    have hcont_gμ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        Continuous (gradient (logμDensity A s)) :=
      (InnerProductSpace.toDual ℝ (Euclid d)).symm.continuous.comp
        ((contDiff_one_logμDensity A hs).continuous_fderiv one_ne_zero)
    have hcont_gν (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        Continuous (gradient (logνDensity A s)) :=
      (InnerProductSpace.toDual ℝ (Euclid d)).symm.continuous.comp
        ((contDiff_one_logνDensity A hs).continuous_fderiv one_ne_zero)
    have hζ : supNormOn A.Ω.carrier (fun x ↦ forcingZeta A r x - forcingZeta A t x) ≤
        (A.vel.L_uv * (1 + scoreBound A)) * |r - t| + A.vel.C_uv *
          supNormOn A.Ω.carrier
            (fun x ↦ gradient (logμDensity A r) x - gradient (logμDensity A t) x) := by
      refine supNormOn_le_of_forall_le (by
        have := A.vel.hL_uv_nonneg; have := scoreBound_nonneg A; have := A.vel.hC_uv_nonneg
        have := supNormOn_nonneg A.Ω.carrier
          (fun x ↦ gradient (logμDensity A r) x - gradient (logμDensity A t) x); positivity)
        fun x hx ↦ ?_
      rw [Real.norm_eq_abs, forcingZeta_def, forcingZeta_def]
      have hsplit : (-divergence (A.vel.u r) x - ⟪A.vel.u r x, gradient (logμDensity A r) x⟫_ℝ) -
          (-divergence (A.vel.u t) x - ⟪A.vel.u t x, gradient (logμDensity A t) x⟫_ℝ) =
          -(divergence (A.vel.u r) x - divergence (A.vel.u t) x) -
            (⟪A.vel.u r x - A.vel.u t x, gradient (logμDensity A r) x⟫_ℝ +
              ⟪A.vel.u t x, gradient (logμDensity A r) x - gradient (logμDensity A t) x⟫_ℝ) := by
        rw [inner_sub_left, inner_sub_right]; ring
      rw [hsplit]
      have hu_diff := u_time_diff_bounds A.vel hr ht hx
      have h2 : |⟪A.vel.u r x - A.vel.u t x, gradient (logμDensity A r) x⟫_ℝ| ≤
          (A.vel.L_uv * scoreBound A) * |r - t| :=
        (abs_real_inner_le_norm _ _).trans ((mul_le_mul hu_diff.1
          (norm_gradient_logDensity_le_scoreBound A hr hx).1 (norm_nonneg _)
          (mul_nonneg A.vel.hL_uv_nonneg (abs_nonneg _))).trans_eq (by ring))
      have h3 : |⟪A.vel.u t x, gradient (logμDensity A r) x - gradient (logμDensity A t) x⟫_ℝ| ≤
          A.vel.C_uv * supNormOn A.Ω.carrier
            (fun z ↦ gradient (logμDensity A r) z - gradient (logμDensity A t) z) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (u_bounds_on_carrier A.vel ht hx).1
          (norm_le_supNormOn_of_continuousOn A.Ω.isCompact
            ((hcont_gμ r hr).sub (hcont_gμ t ht)).continuousOn hx)
          (norm_nonneg _) A.vel.hC_uv_nonneg)
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      calc _ ≤ |divergence (A.vel.u r) x - divergence (A.vel.u t) x| +
            (|⟪A.vel.u r x - A.vel.u t x, gradient (logμDensity A r) x⟫_ℝ| +
              |⟪A.vel.u t x, gradient (logμDensity A r) x - gradient (logμDensity A t) x⟫_ℝ|) :=
          add_le_add le_rfl (abs_add_le _ _)
        _ ≤ A.vel.L_uv * |r - t| + ((A.vel.L_uv * scoreBound A) * |r - t| +
              A.vel.C_uv * supNormOn A.Ω.carrier
                (fun z ↦ gradient (logμDensity A r) z - gradient (logμDensity A t) z)) :=
            add_le_add hu_diff.2 (add_le_add h2 h3)
        _ = _ := by ring
    have hη : supNormOn A.Ω.carrier (fun y ↦ forcingEta A r y - forcingEta A t y) ≤
        (A.vel.L_uv * (1 + scoreBound A)) * |r - t| + A.vel.C_uv *
          supNormOn A.Ω.carrier
            (fun y ↦ gradient (logνDensity A r) y - gradient (logνDensity A t) y) := by
      refine supNormOn_le_of_forall_le (by
        have := A.vel.hL_uv_nonneg; have := scoreBound_nonneg A; have := A.vel.hC_uv_nonneg
        have := supNormOn_nonneg A.Ω.carrier
          (fun y ↦ gradient (logνDensity A r) y - gradient (logνDensity A t) y); positivity)
        fun y hy ↦ ?_
      rw [Real.norm_eq_abs, forcingEta_def, forcingEta_def]
      have hsplit : (-divergence (A.vel.v r) y - ⟪A.vel.v r y, gradient (logνDensity A r) y⟫_ℝ) -
          (-divergence (A.vel.v t) y - ⟪A.vel.v t y, gradient (logνDensity A t) y⟫_ℝ) =
          -(divergence (A.vel.v r) y - divergence (A.vel.v t) y) -
            (⟪A.vel.v r y - A.vel.v t y, gradient (logνDensity A r) y⟫_ℝ +
              ⟪A.vel.v t y, gradient (logνDensity A r) y - gradient (logνDensity A t) y⟫_ℝ) := by
        rw [inner_sub_left, inner_sub_right]; ring
      rw [hsplit]
      have hv_diff := u_time_diff_bounds (transferSymm A).vel hr ht hy
      change ‖A.vel.v r y - A.vel.v t y‖ ≤ A.vel.L_uv * |r - t| ∧
        |divergence (A.vel.v r) y - divergence (A.vel.v t) y| ≤ A.vel.L_uv * |r - t| at hv_diff
      have h2 : |⟪A.vel.v r y - A.vel.v t y, gradient (logνDensity A r) y⟫_ℝ| ≤
          (A.vel.L_uv * scoreBound A) * |r - t| :=
        (abs_real_inner_le_norm _ _).trans ((mul_le_mul hv_diff.1
          (norm_gradient_logDensity_le_scoreBound A hr hy).2 (norm_nonneg _)
          (mul_nonneg A.vel.hL_uv_nonneg (abs_nonneg _))).trans_eq (by ring))
      have h3 : |⟪A.vel.v t y, gradient (logνDensity A r) y - gradient (logνDensity A t) y⟫_ℝ| ≤
          A.vel.C_uv * supNormOn A.Ω.carrier
            (fun z ↦ gradient (logνDensity A r) z - gradient (logνDensity A t) z) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul
          (u_bounds_on_carrier (transferSymm A).vel ht hy).1
          (norm_le_supNormOn_of_continuousOn A.Ω.isCompact
            ((hcont_gν r hr).sub (hcont_gν t ht)).continuousOn hy)
          (norm_nonneg _) A.vel.hC_uv_nonneg)
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      calc _ ≤ |divergence (A.vel.v r) y - divergence (A.vel.v t) y| +
            (|⟪A.vel.v r y - A.vel.v t y, gradient (logνDensity A r) y⟫_ℝ| +
              |⟪A.vel.v t y, gradient (logνDensity A r) y - gradient (logνDensity A t) y⟫_ℝ|) :=
          add_le_add le_rfl (abs_add_le _ _)
        _ ≤ A.vel.L_uv * |r - t| + ((A.vel.L_uv * scoreBound A) * |r - t| +
              A.vel.C_uv * supNormOn A.Ω.carrier
                (fun z ↦ gradient (logνDensity A r) z - gradient (logνDensity A t) z)) :=
            add_le_add hv_diff.2 (add_le_add h2 h3)
        _ = _ := by ring
    calc _ ≤ 2 * (A.vel.L_uv * (1 + scoreBound A)) * |r - t| +
          A.vel.C_uv * (supNormOn A.Ω.carrier
            (fun x ↦ gradient (logμDensity A r) x - gradient (logμDensity A t) x) +
            supNormOn A.Ω.carrier
              (fun y ↦ gradient (logνDensity A r) y - gradient (logνDensity A t) y)) := by
          linarith
      _ ≤ 2 * (A.vel.L_uv * (1 + scoreBound A)) * |r - t| + A.vel.C_uv * (L_sc * |r - t|) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hsc_r A.vel.hC_uv_nonneg)
      _ = L_force * |r - t| := by dsimp only [L_force]; ring

end Papers.arxiv_2605_11944
