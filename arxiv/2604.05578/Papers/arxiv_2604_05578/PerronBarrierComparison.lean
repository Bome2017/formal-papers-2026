/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Ariela Briani, Hitoshi
   Ishii, "Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary
   conditions", arXiv:2604.05578v1, https://arxiv.org/abs/2604.05578v1, DOI:
   https://doi.org/10.3934/dcds.2026137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Semicontinuity.Envelope
public import Papers.arxiv_2604_05578.DomainAndProblem

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Barrier Comparison Principle and Perron Subsolution Supremum (`Proposition main.prop`, Part 1)

Formalizes the barrier comparison principle, inward oblique-ray lemmas, and Perron subsolution
supremum stability for `(D_ε)` on `K = closure (thinDomain Ω gMinus gPlus ε)` from Section 5 of
`arXiv:2604.05578`.

## Main declarations

* `Papers.«arxiv-2604.05578».uscEnvelope_le_of_strictSupersolution`,
  `Papers.«arxiv-2604.05578».le_lscEnvelope_of_strictSubsolution`: comparison of viscosity sub-
  and supersolutions against `C^2` strict barriers.
* `Papers.«arxiv-2604.05578».perronSet`, `Papers.«arxiv-2604.05578».perronSet_def`,
  `Papers.«arxiv-2604.05578».mem_perronSet_iff`,
  `Papers.«arxiv-2604.05578».isThinViscositySubsolution_of_strictSubsolution`,
  `Papers.«arxiv-2604.05578».uscEnvelope_sSup_perronSet_mem`: Perron family and upper envelope
  stability of viscosity subsolutions.

## Source correspondence

Corresponds to `Ver20bliqueDirchletJanuary2026DCDS.tex`,
Section 5 (`\label{main.prop}`, `\eqref{m.8}`–`\eqref{m.10}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Section 1: Calculus and Quartic Penalty Helpers -/

section CalculusHelpers

theorem gradient_add_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (c : ℝ) (z : E) :
    ∇ (fun w ↦ f w + c) z = ∇ f z := by
  have hfn : (fun w ↦ f w + c) = (fun w ↦ f w + (fun _ : E ↦ c) w) := rfl
  simp only [gradient, fderiv_add_const]

theorem hessianOperator_add_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (c : ℝ) (z : E) :
    TauCeti.hessianOperator (fun w ↦ f w + c) z = TauCeti.hessianOperator f z := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    show ∇ (fun w ↦ f w + c) = ∇ f from funext (gradient_add_const f c)]

theorem continuousAt_hessianOperator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {z : E} (hf : ContDiffAt ℝ 2 f z) :
    ContinuousAt (TauCeti.hessianOperator f) z := by
  rw [show TauCeti.hessianOperator f = fderiv ℝ (∇ f) from
    funext fun w ↦ (TauCeti.fderiv_gradient f w).symm]
  exact ((hf.gradient_right (m := 1) (by norm_num)).fderiv_right
    (m := 0) (by norm_num)).continuousAt

theorem hessianOperator_add_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {z : E} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    TauCeti.hessianOperator (fun w ↦ f w + g w) z =
      TauCeti.hessianOperator f z + TauCeti.hessianOperator g z := by
  have hev : ∇ (fun w ↦ f w + g w) =ᶠ[𝓝 z] ∇ f + ∇ g := by
    filter_upwards [(hf.eventually (by simp)).and (hg.eventually (by simp))] with w ⟨hwf, hwg⟩
    exact TauCeti.gradient_add (hwf.differentiableAt (by norm_num))
      (hwg.differentiableAt (by norm_num))
  have hdf : HasFDerivAt (∇ f) (TauCeti.hessianOperator f z) z := by
    rw [← TauCeti.fderiv_gradient]
    exact ((hf.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hdg : HasFDerivAt (∇ g) (TauCeti.hessianOperator g z) z := by
    rw [← TauCeti.fderiv_gradient]
    exact ((hg.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [← TauCeti.fderiv_gradient, hev.fderiv_eq, (hdf.add hdg).fderiv]

theorem hessianOperator_sub_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {z : E} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    TauCeti.hessianOperator (fun w ↦ f w - g w) z =
      TauCeti.hessianOperator f z - TauCeti.hessianOperator g z := by
  have hev : ∇ (fun w ↦ f w - g w) =ᶠ[𝓝 z] ∇ f - ∇ g := by
    filter_upwards [(hf.eventually (by simp)).and (hg.eventually (by simp))] with w ⟨hwf, hwg⟩
    exact TauCeti.gradient_sub (hwf.differentiableAt (by norm_num))
      (hwg.differentiableAt (by norm_num))
  have hdf : HasFDerivAt (∇ f) (TauCeti.hessianOperator f z) z := by
    rw [← TauCeti.fderiv_gradient]
    exact ((hf.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hdg : HasFDerivAt (∇ g) (TauCeti.hessianOperator g z) z := by
    rw [← TauCeti.fderiv_gradient]
    exact ((hg.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [← TauCeti.fderiv_gradient, hev.fderiv_eq, (hdf.sub hdg).fderiv]

private theorem quarticNorm_eq_inner_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z₀ z : E) : ‖z - z₀‖ ^ 4 = (⟪z - z₀, z - z₀⟫_ℝ) ^ 2 := by
  rw [real_inner_self_eq_norm_sq]; ring

theorem contDiff_quarticNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z₀ : E) : ContDiff ℝ ⊤ (fun z : E ↦ ‖z - z₀‖ ^ 4) := by
  have hsub : ContDiff ℝ ⊤ (fun z : E ↦ z - z₀) := contDiff_id.sub contDiff_const
  simpa [quarticNorm_eq_inner_sq z₀] using (hsub.inner ℝ hsub).pow 2

theorem contDiffAt_two_quarticNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z₀ z : E) : ContDiffAt ℝ 2 (fun w : E ↦ ‖w - z₀‖ ^ 4) z :=
  ((contDiff_quarticNorm z₀).contDiffAt (n := ⊤)).of_le le_top

theorem gradient_quarticNorm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (z₀ z : E) :
    ∇ (fun w : E ↦ ‖w - z₀‖ ^ 4) z = (4 * ⟪z - z₀, z - z₀⟫_ℝ) • (z - z₀) := by
  have hsub : HasFDerivAt (fun w : E ↦ w - z₀) (ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).sub_const z₀
  have hinn : HasFDerivAt (fun w : E ↦ ⟪w - z₀, w - z₀⟫_ℝ) ((2 : ℝ) • innerSL ℝ (z - z₀)) z := by
    refine (hsub.inner ℝ hsub).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
      fderivInnerCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply]
    rw [real_inner_comm v (z - z₀)]; ring
  have hpow : HasFDerivAt (fun w : E ↦ (⟪w - z₀, w - z₀⟫_ℝ) ^ 2)
      (InnerProductSpace.toDual ℝ E ((4 * ⟪z - z₀, z - z₀⟫_ℝ) • (z - z₀))) z := by
    refine (hinn.pow 2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [Nat.add_one_sub_one, pow_one, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    rw [real_inner_comm v (z - z₀)]; ring
  rw [show (fun w : E ↦ ‖w - z₀‖ ^ 4) = fun w : E ↦ (⟪w - z₀, w - z₀⟫_ℝ) ^ 2 from
    funext (quarticNorm_eq_inner_sq z₀)]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hpow).gradient

private theorem gradient_quarticNorm_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (z₀ : E) : ∇ (fun w : E ↦ ‖w - z₀‖ ^ 4) z₀ = 0 := by
  simp [gradient_quarticNorm_eq]

theorem hessianOperator_quarticNorm_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (z₀ : E) :
    TauCeti.hessianOperator (fun w : E ↦ ‖w - z₀‖ ^ 4) z₀ = 0 := by
  rw [← TauCeti.fderiv_gradient,
    show ∇ (fun w : E ↦ ‖w - z₀‖ ^ 4) = fun z ↦ (4 * ⟪z - z₀, z - z₀⟫_ℝ) • (z - z₀) from
      funext (gradient_quarticNorm_eq z₀)]
  refine HasFDerivAt.fderiv (hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_)
  rw [Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (Metric.ball_mem_nhds (0 : E) (show 0 < Real.sqrt (c / 4) by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with h hh
  have hh_lt : ‖h‖ < Real.sqrt (c / 4) := by
    simpa [Metric.mem_ball, dist_zero_right] using hball hh
  have hh_sq : ‖h‖ ^ 2 ≤ c / 4 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg h) hh_lt.le 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  simp only [add_sub_cancel_left, sub_self, inner_zero_left, mul_zero, zero_smul, sub_zero,
    zero_apply, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg ‖h‖)]
  calc 4 * ‖h‖ ^ 2 * ‖h‖ ≤ 4 * (c / 4) * ‖h‖ := by gcongr
    _ = c * ‖h‖ := by ring

theorem exists_strictMono_subseq_of_frequently {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  choose f hf_ge hfP using Filter.frequently_atTop.mp h
  let φ : ℕ → ℕ := Nat.rec (f 0) fun _ prev ↦ f (prev + 1)
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (hf_ge (φ k + 1)), fun k ↦ ?_⟩
  cases k with
  | zero => exact hfP 0
  | succ k => exact hfP (φ k + 1)

theorem exists_ball_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {z₀ : E} (hf : ContDiffAt ℝ 2 f z₀) :
    ∃ r > 0, ContDiffOn ℝ 2 f (ball z₀ r) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (by simp))
  exact ⟨r, hr, fun z hz ↦ (hball hz).contDiffWithinAt⟩

end CalculusHelpers

/-! ### Section 2: Thin-Domain Geometry and Inward Oblique Rays -/

section ObliqueRays

private lemma exists_fderiv_bound_on_compact {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (hK : IsCompact K) {g : E → F}
    (hg : IsContDiffOnClosure 1 g K) :
    ∃ (U : Set E) (L : ℝ), IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ 1 g U ∧ 1 ≤ L ∧
      ∀ x ∈ K, ‖fderiv ℝ g x‖ ≤ L := by
  obtain ⟨U, hU, hKU, hcd⟩ := isContDiffOnClosure_iff.mp hg
  have hcont : ContinuousOn (fderiv ℝ g) K := fun x hx ↦
    ((hcd.contDiffAt (hU.mem_nhds (hKU hx))).fderiv_right
      (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨U, max M 1, hU, hKU, hcd, le_max_right M 1, fun x hx ↦ (hM x hx).trans (le_max_left M 1)⟩

theorem exists_small_eps_params {N : ℕ} {Ω : Set (SpatialVec N)}
    {gMinus gPlus : SpatialVec N → ℝ} {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {β₀ : SpatialVec N → ℝ} {kPlus kMinus : SpatialVec N → SpatialVec N}
    {lPlus lMinus : SpatialVec N → ℝ} (hbdd : Bornology.IsBounded Ω)
    (hbdy : IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus)
    (hheight : IsHeightRegularity Ω gMinus gPlus) {r ε₁ : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hε₁ : ε₁ ∈ Ioo (0 : ℝ) 1) :
    ∃ (ε₂ L_g M_γ : ℝ) (UgM UgP : Set (SpatialVec N)),
      ε₂ ∈ Ioo (0 : ℝ) ε₁ ∧ 1 ≤ L_g ∧ 1 ≤ M_γ ∧
      IsOpen UgM ∧ closure Ω ⊆ UgM ∧ ContDiffOn ℝ 1 gMinus UgM ∧
      IsOpen UgP ∧ closure Ω ⊆ UgP ∧ ContDiffOn ℝ 1 gPlus UgP ∧
      (∀ x ∈ closure Ω, ‖fderiv ℝ gMinus x‖ ≤ L_g ∧ ‖fderiv ℝ gPlus x‖ ≤ L_g) ∧
      (∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1),
        ‖(γPlus z).fst‖ ≤ M_γ ∧ ‖(γMinus z).fst‖ ≤ M_γ) ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₂,
        closure (thinDomain Ω gMinus gPlus ε) ⊆ thinProd (closure Ω) (Icc (-r) r) ∧
        ε * L_g * M_γ < 1) := by
  have hKc : IsCompact (closure Ω) := hbdd.isCompact_closure
  obtain ⟨hgM_cd, hgP_cd, hlt⟩ := isHeightRegularity_iff.mp hheight
  obtain ⟨UgM, LM, hUgM, hsubM, hcdM, hLM1, hbM⟩ := exists_fderiv_bound_on_compact hKc hgM_cd
  obtain ⟨UgP, LP, hUgP, hsubP, hcdP, hLP1, hbP⟩ := exists_fderiv_bound_on_compact hKc hgP_cd
  let L_g : ℝ := max LM LP
  have hLg1 : 1 ≤ L_g := le_trans hLM1 (le_max_left LM LP)
  obtain ⟨Mg1, hMg1⟩ := hKc.exists_bound_of_continuousOn hgM_cd.continuousOn
  obtain ⟨Mg2, hMg2⟩ := hKc.exists_bound_of_continuousOn hgP_cd.continuousOn
  let M_g : ℝ := max (max Mg1 Mg2) 1
  have hMg_pos : 0 < M_g := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKprod : IsCompact (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) :=
    isCompact_thinProd hKc isCompact_Icc
  have hγP_cont := (isBoundaryRegularity_iff.mp hbdy).2.1
  have hγM_cont := (isBoundaryRegularity_iff.mp hbdy).2.2.1
  obtain ⟨MγP, hMγP⟩ := hKprod.exists_bound_of_continuousOn
    ((WithLp.fstL 2 ℝ (SpatialVec N) ℝ).continuous.comp_continuousOn hγP_cont)
  obtain ⟨MγM, hMγM⟩ := hKprod.exists_bound_of_continuousOn
    ((WithLp.fstL 2 ℝ (SpatialVec N) ℝ).continuous.comp_continuousOn hγM_cont)
  let M_γ : ℝ := max (max MγP MγM) 1
  have hMγ1 : 1 ≤ M_γ := le_max_right _ _
  have hr_pos : 0 < r := hr.1
  have hLg_pos : 0 < L_g := lt_of_lt_of_le zero_lt_one hLg1
  have hMγ_pos : 0 < M_γ := lt_of_lt_of_le zero_lt_one hMγ1
  let ε₂ : ℝ := min (ε₁ / 2) (min (r / M_g) (1 / (2 * L_g * M_γ)))
  have hε₂_pos : 0 < ε₂ := lt_min (half_pos hε₁.1) (lt_min (by positivity) (by positivity))
  have hε₂_lt : ε₂ < ε₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₁.1)
  refine ⟨ε₂, L_g, M_γ, UgM, UgP, ⟨hε₂_pos, hε₂_lt⟩, hLg1, hMγ1, hUgM, hsubM, hcdM, hUgP, hsubP,
    hcdP, fun x hx ↦ ⟨(hbM x hx).trans (le_max_left _ _), (hbP x hx).trans (le_max_right _ _)⟩,
    fun z hz ↦ ⟨(hMγP z hz).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hMγM z hz).trans ((le_max_right _ _).trans (le_max_left _ _))⟩, fun ε ⟨hε0, hε2⟩ ↦ ?_⟩
  have hε_le_rMg : ε ≤ r / M_g := hε2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_le_lip : ε ≤ 1 / (2 * L_g * M_γ) :=
    hε2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨?_, ?_⟩
  · rw [closure_thinDomain_eq hgM_cd.continuousOn hgP_cd.continuousOn hlt hε0]
    rintro z ⟨hxcl, hlow, hhigh⟩
    have hm1 : |gMinus z.fst| ≤ M_g :=
      (Real.norm_eq_abs _ ▸ hMg1 z.fst hxcl).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hm2 : |gPlus z.fst| ≤ M_g :=
      (Real.norm_eq_abs _ ▸ hMg2 z.fst hxcl).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hεMg : ε * M_g ≤ r := (le_div_iff₀ hMg_pos).mp hε_le_rMg
    have h1 : -r ≤ ε * gMinus z.fst := neg_le_of_abs_le
      (by rw [abs_mul, abs_of_pos hε0]; exact (mul_le_mul_of_nonneg_left hm1 hε0.le).trans hεMg)
    have h2 : ε * gPlus z.fst ≤ r := (le_abs_self _).trans
      (by rw [abs_mul, abs_of_pos hε0]; exact (mul_le_mul_of_nonneg_left hm2 hε0.le).trans hεMg)
    exact mem_thinProd_iff.mpr ⟨hxcl, h1.trans hlow, hhigh.trans h2⟩
  · have hpos : 0 < L_g * M_γ := by positivity
    calc ε * L_g * M_γ = ε * (L_g * M_γ) := by ring
      _ ≤ (1 / (2 * L_g * M_γ)) * (L_g * M_γ) := mul_le_mul_of_nonneg_right hε_le_lip hpos.le
      _ = 1 / 2 := by field_simp [hpos.ne']
      _ < 1 := by norm_num

private lemma mem_interior_of_topBoundary_diff_lateral {N : ℕ} {Ω : Set (SpatialVec N)}
    (hΩ : IsOpen Ω) {gMinus gPlus : SpatialVec N → ℝ}
    (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x) {ε : ℝ} (hε : 0 < ε) {z : ThinVec N}
    (hz : z ∈ topBoundary Ω gPlus ε \ lateralBoundary Ω gMinus gPlus ε) : z.fst ∈ Ω := by
  obtain ⟨hxcl, hy⟩ := mem_topBoundary_iff.mp hz.1
  by_contra hxΩ; apply hz.2; rw [mem_lateralBoundary_iff, hΩ.frontier_eq]
  exact ⟨⟨hxcl, hxΩ⟩, by rw [hy]; exact mul_le_mul_of_nonneg_left (hlt z.fst hxcl).le hε.le, hy.le⟩

private lemma mem_interior_of_bottomBoundary_diff_lateral {N : ℕ} {Ω : Set (SpatialVec N)}
    (hΩ : IsOpen Ω) {gMinus gPlus : SpatialVec N → ℝ}
    (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x) {ε : ℝ} (hε : 0 < ε) {z : ThinVec N}
    (hz : z ∈ bottomBoundary Ω gMinus ε \ lateralBoundary Ω gMinus gPlus ε) : z.fst ∈ Ω := by
  obtain ⟨hxcl, hy⟩ := mem_bottomBoundary_iff.mp hz.1
  by_contra hxΩ; apply hz.2; rw [mem_lateralBoundary_iff, hΩ.frontier_eq]
  exact ⟨⟨hxcl, hxΩ⟩, hy.ge, by rw [hy]; exact mul_le_mul_of_nonneg_left (hlt z.fst hxcl).le hε.le⟩

theorem eventually_sub_smul_gammaPlus_mem_thinDomain {N : ℕ} {Ω : Set (SpatialVec N)}
    (hΩ : IsOpen Ω) {gMinus gPlus : SpatialVec N → ℝ} (hgM : ContinuousOn gMinus (closure Ω))
    {UgP : Set (SpatialVec N)} (hUgP : IsOpen UgP) (hsubP : closure Ω ⊆ UgP)
    (hcdP : ContDiffOn ℝ 1 gPlus UgP) (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x)
    {γPlus : ThinVec N → ThinVec N} {ε L_g M_γ : ℝ} (hε : 0 < ε) (hLg : 0 ≤ L_g) (hMγ : 0 ≤ M_γ)
    (hprod : ε * L_g * M_γ < 1) (hfP : ∀ x ∈ closure Ω, ‖fderiv ℝ gPlus x‖ ≤ L_g)
    {z : ThinVec N} (hz : z ∈ topBoundary Ω gPlus ε \ lateralBoundary Ω gMinus gPlus ε)
    (hγP_snd : (γPlus z).snd = 1) (hγP_fst : ‖(γPlus z).fst‖ ≤ M_γ) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), z - t • γPlus z ∈ thinDomain Ω gMinus gPlus ε := by
  obtain ⟨hxcl, hy⟩ := mem_topBoundary_iff.mp hz.1
  have hxΩ : z.fst ∈ Ω := mem_interior_of_topBoundary_diff_lateral hΩ hlt hε hz
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hΩ z.fst hxΩ
  let t₁ : ℝ := ρ / (M_γ + 1)
  have ht₁ : 0 < t₁ := div_pos hρ_pos (by positivity)
  have hcM : ContinuousAt gMinus z.fst :=
    (hgM z.fst hxcl).continuousAt (Filter.mem_of_superset (hΩ.mem_nhds hxΩ) subset_closure)
  have hev_low : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ε * gMinus (z - t • γPlus z).fst < (z - t • γPlus z).snd := by
    have hf1 : Continuous (fun t : ℝ ↦ (z - t • γPlus z).snd) :=
      (WithLp.sndL 2 ℝ (SpatialVec N) ℝ).continuous.comp
        (continuous_const.sub (continuous_id.smul continuous_const))
    have hf2_base : Continuous (fun t : ℝ ↦ (z - t • γPlus z).fst) :=
      (WithLp.fstL 2 ℝ (SpatialVec N) ℝ).continuous.comp
        (continuous_const.sub (continuous_id.smul continuous_const))
    have hf2 : ContinuousAt (fun t : ℝ ↦ gMinus (z - t • γPlus z).fst) 0 :=
      ContinuousAt.comp (f := fun t : ℝ ↦ (z - t • γPlus z).fst) (g := gMinus)
        (by simpa using hcM) hf2_base.continuousAt
    have hcont : ContinuousAt
        (fun t : ℝ ↦ (z - t • γPlus z).snd - ε * gMinus (z - t • γPlus z).fst) 0 :=
      hf1.continuousAt.sub (continuousAt_const.mul hf2)
    have h0 : 0 < (z - (0 : ℝ) • γPlus z).snd - ε * gMinus (z - (0 : ℝ) • γPlus z).fst := by
      simpa [hy] using sub_pos.mpr (mul_lt_mul_of_pos_left (hlt z.fst hxcl) hε)
    exact ((hcont.eventually (Ioi_mem_nhds h0)).filter_mono nhdsWithin_le_nhds).mono
      fun _ ht ↦ sub_pos.mp ht
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht₁), hev_low] with
    t ht_pos ht_lt ht_low
  rw [mem_Ioi] at ht_pos
  have hdiff_x : ‖(z - t • γPlus z).fst - z.fst‖ ≤ t * M_γ := by
    have hid : (z - t • γPlus z).fst - z.fst = -(t • (γPlus z).fst) := by
      change (z.fst - t • (γPlus z).fst) - z.fst = -(t • (γPlus z).fst)
      abel
    rw [hid, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact mul_le_mul_of_nonneg_left hγP_fst ht_pos.le
  have hx_t : (z - t • γPlus z).fst ∈ ball z.fst ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖(z - t • γPlus z).fst - z.fst‖ ≤ t * M_γ := hdiff_x
      _ < t₁ * (M_γ + 1) := by
        have hlt1 : t * M_γ ≤ t * (M_γ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
        have hlt2 : t * (M_γ + 1) < t₁ * (M_γ + 1) := mul_lt_mul_of_pos_right ht_lt (by positivity)
        exact hlt1.trans_lt hlt2
      _ = ρ := div_mul_cancel₀ ρ (by positivity)
  have hlip : |gPlus (z - t • γPlus z).fst - gPlus z.fst| ≤ t * L_g * M_γ := by
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦
        (hcdP.contDiffAt (hUgP.mem_nhds (hsubP (subset_closure (hball hx))))).differentiableAt
          one_ne_zero)
      (fun x hx ↦ hfP x (subset_closure (hball hx)))
      (convex_ball z.fst ρ) (Metric.mem_ball_self hρ_pos) hx_t
    rw [Real.norm_eq_abs] at hmvt
    calc |gPlus (z - t • γPlus z).fst - gPlus z.fst|
        ≤ L_g * ‖(z - t • γPlus z).fst - z.fst‖ := hmvt
      _ ≤ L_g * (t * M_γ) := mul_le_mul_of_nonneg_left hdiff_x hLg
      _ = t * L_g * M_γ := by ring
  have hsnd_eq : (z - t • γPlus z).snd = ε * gPlus z.fst - t := by simp [hy, hγP_snd]
  have hhigh : (z - t • γPlus z).snd < ε * gPlus (z - t • γPlus z).fst := by
    have hg_low : gPlus z.fst - t * L_g * M_γ ≤ gPlus (z - t • γPlus z).fst := by
      linarith [(abs_le.mp hlip).1]
    have hmul := mul_le_mul_of_nonneg_left hg_low hε.le
    have hstrict : t * (ε * L_g * M_γ) < t * 1 := mul_lt_mul_of_pos_left hprod ht_pos
    linarith
  exact mem_thinDomain_iff.mpr ⟨hball hx_t, ht_low, hhigh⟩

theorem eventually_sub_smul_gammaMinus_mem_thinDomain {N : ℕ} {Ω : Set (SpatialVec N)}
    (hΩ : IsOpen Ω) {gMinus gPlus : SpatialVec N → ℝ} (hgP : ContinuousOn gPlus (closure Ω))
    {UgM : Set (SpatialVec N)} (hUgM : IsOpen UgM) (hsubM : closure Ω ⊆ UgM)
    (hcdM : ContDiffOn ℝ 1 gMinus UgM) (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x)
    {γMinus : ThinVec N → ThinVec N} {ε L_g M_γ : ℝ} (hε : 0 < ε) (hLg : 0 ≤ L_g) (hMγ : 0 ≤ M_γ)
    (hprod : ε * L_g * M_γ < 1) (hfM : ∀ x ∈ closure Ω, ‖fderiv ℝ gMinus x‖ ≤ L_g)
    {z : ThinVec N} (hz : z ∈ bottomBoundary Ω gMinus ε \ lateralBoundary Ω gMinus gPlus ε)
    (hγM_snd : (γMinus z).snd = -1) (hγM_fst : ‖(γMinus z).fst‖ ≤ M_γ) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), z - t • γMinus z ∈ thinDomain Ω gMinus gPlus ε := by
  obtain ⟨hxcl, hy⟩ := mem_bottomBoundary_iff.mp hz.1
  have hxΩ : z.fst ∈ Ω := mem_interior_of_bottomBoundary_diff_lateral hΩ hlt hε hz
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hΩ z.fst hxΩ
  let t₁ : ℝ := ρ / (M_γ + 1)
  have ht₁ : 0 < t₁ := div_pos hρ_pos (by positivity)
  have hcP : ContinuousAt gPlus z.fst :=
    (hgP z.fst hxcl).continuousAt (Filter.mem_of_superset (hΩ.mem_nhds hxΩ) subset_closure)
  have hev_high : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (z - t • γMinus z).snd < ε * gPlus (z - t • γMinus z).fst := by
    have hf1_base : Continuous (fun t : ℝ ↦ (z - t • γMinus z).fst) :=
      (WithLp.fstL 2 ℝ (SpatialVec N) ℝ).continuous.comp
        (continuous_const.sub (continuous_id.smul continuous_const))
    have hf1 : ContinuousAt (fun t : ℝ ↦ gPlus (z - t • γMinus z).fst) 0 :=
      ContinuousAt.comp (f := fun t : ℝ ↦ (z - t • γMinus z).fst) (g := gPlus)
        (by simpa using hcP) hf1_base.continuousAt
    have hf2 : Continuous (fun t : ℝ ↦ (z - t • γMinus z).snd) :=
      (WithLp.sndL 2 ℝ (SpatialVec N) ℝ).continuous.comp
        (continuous_const.sub (continuous_id.smul continuous_const))
    have hcont : ContinuousAt
        (fun t : ℝ ↦ ε * gPlus (z - t • γMinus z).fst - (z - t • γMinus z).snd) 0 :=
      (continuousAt_const.mul hf1).sub hf2.continuousAt
    have h0 : 0 < ε * gPlus (z - (0 : ℝ) • γMinus z).fst - (z - (0 : ℝ) • γMinus z).snd := by
      simpa [hy] using sub_pos.mpr (mul_lt_mul_of_pos_left (hlt z.fst hxcl) hε)
    exact ((hcont.eventually (Ioi_mem_nhds h0)).filter_mono nhdsWithin_le_nhds).mono
      fun _ ht ↦ sub_pos.mp ht
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht₁), hev_high] with
    t ht_pos ht_lt ht_high
  rw [mem_Ioi] at ht_pos
  have hdiff_x : ‖(z - t • γMinus z).fst - z.fst‖ ≤ t * M_γ := by
    have hid : (z - t • γMinus z).fst - z.fst = -(t • (γMinus z).fst) := by
      change (z.fst - t • (γMinus z).fst) - z.fst = -(t • (γMinus z).fst)
      abel
    rw [hid, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact mul_le_mul_of_nonneg_left hγM_fst ht_pos.le
  have hx_t : (z - t • γMinus z).fst ∈ ball z.fst ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖(z - t • γMinus z).fst - z.fst‖ ≤ t * M_γ := hdiff_x
      _ < t₁ * (M_γ + 1) := by
        have hlt1 : t * M_γ ≤ t * (M_γ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
        have hlt2 : t * (M_γ + 1) < t₁ * (M_γ + 1) := mul_lt_mul_of_pos_right ht_lt (by positivity)
        exact hlt1.trans_lt hlt2
      _ = ρ := div_mul_cancel₀ ρ (by positivity)
  have hlip : |gMinus (z - t • γMinus z).fst - gMinus z.fst| ≤ t * L_g * M_γ := by
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦
        (hcdM.contDiffAt (hUgM.mem_nhds (hsubM (subset_closure (hball hx))))).differentiableAt
          one_ne_zero)
      (fun x hx ↦ hfM x (subset_closure (hball hx)))
      (convex_ball z.fst ρ) (Metric.mem_ball_self hρ_pos) hx_t
    rw [Real.norm_eq_abs] at hmvt
    calc |gMinus (z - t • γMinus z).fst - gMinus z.fst|
        ≤ L_g * ‖(z - t • γMinus z).fst - z.fst‖ := hmvt
      _ ≤ L_g * (t * M_γ) := mul_le_mul_of_nonneg_left hdiff_x hLg
      _ = t * L_g * M_γ := by ring
  have hsnd_eq : (z - t • γMinus z).snd = ε * gMinus z.fst + t := by
    change z.snd - t * (γMinus z).snd = ε * gMinus z.fst + t
    rw [hy, hγM_snd]; ring
  have hlow : ε * gMinus (z - t • γMinus z).fst < (z - t • γMinus z).snd := by
    have hg_high : gMinus (z - t • γMinus z).fst ≤ gMinus z.fst + t * L_g * M_γ := by
      linarith [(abs_le.mp hlip).2]
    have hmul := mul_le_mul_of_nonneg_left hg_high hε.le
    have hstrict : t * (ε * L_g * M_γ) < t * 1 := mul_lt_mul_of_pos_left hprod ht_pos
    linarith
  exact mem_thinDomain_iff.mpr ⟨hball hx_t, hlow, ht_high⟩

theorem inner_ray_gradient_le_of_le_along_ray {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f ψ : E → ℝ} {z γ : E}
    (hf : DifferentiableAt ℝ f z) (hψ : DifferentiableAt ℝ ψ z) (heq : f z = ψ z)
    (hle : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), f (z - t • γ) ≤ ψ (z - t • γ)) :
    ⟪γ, ∇ ψ z⟫_ℝ ≤ ⟪γ, ∇ f z⟫_ℝ := by
  have hline : HasDerivAt (fun t : ℝ ↦ z - t • γ) (-γ) 0 := by
    simpa [sub_eq_add_neg, smul_neg] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (-γ)).const_add z |>.congr_deriv (one_smul ℝ (-γ))
  have hf0 : HasFDerivAt f (InnerProductSpace.toDual ℝ E (∇ f z)) (z - (0 : ℝ) • γ) := by
    simpa using hf.hasGradientAt.hasFDerivAt
  have hψ0 : HasFDerivAt ψ (InnerProductSpace.toDual ℝ E (∇ ψ z)) (z - (0 : ℝ) • γ) := by
    simpa using hψ.hasGradientAt.hasFDerivAt
  have hdf : HasDerivAt (fun t : ℝ ↦ f (z - t • γ)) (-⟪γ, ∇ f z⟫_ℝ) 0 :=
    (hf0.comp_hasDerivAt 0 hline).congr_deriv (by simp)
  have hdψ : HasDerivAt (fun t : ℝ ↦ ψ (z - t • γ)) (-⟪γ, ∇ ψ z⟫_ℝ) 0 :=
    (hψ0.comp_hasDerivAt 0 hline).congr_deriv (by simp)
  have hdiff_d : HasDerivAt (fun t : ℝ ↦ ψ (z - t • γ) - f (z - t • γ))
      (-⟪γ, ∇ ψ z⟫_ℝ - -⟪γ, ∇ f z⟫_ℝ) 0 := hdψ.sub hdf
  have hslope_nn : ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ c⁻¹ • ((ψ (z - (0 + c) • γ) - f (z - (0 + c) • γ)) -
        (ψ (z - (0 : ℝ) • γ) - f (z - (0 : ℝ) • γ))) := by
    filter_upwards [hle, self_mem_nhdsWithin] with c hc hc_pos
    rw [mem_Ioi] at hc_pos
    simp only [zero_add, zero_smul, sub_zero, heq, sub_self, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hc_pos.le) (sub_nonneg.mpr hc)
  have hlim := ge_of_tendsto hdiff_d.tendsto_slope_zero_right hslope_nn
  linarith

end ObliqueRays

/-! ### Section 3: Barrier Comparison Principle (Part 1 of Proposition `main.prop`) -/

section BarrierComparison

/-- Barrier upper bound: every bounded viscosity subsolution `v` of `(D_ε)` satisfies
`uscEnvelope K v ≤ ψBar` on `K = closure (thinDomain Ω gMinus gPlus ε)` for any `C^2` strict
supersolution `ψBar`. -/
theorem uscEnvelope_le_of_strictSupersolution {N k : ℕ} {L M : Type*} [Nonempty L] [Nonempty M]
    {Ω : Set (SpatialVec N)} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {gMinus gPlus : SpatialVec N → ℝ} (hgM : ContinuousOn gMinus (closure Ω))
    (hgP : ContinuousOn gPlus (closure Ω)) (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x)
    {ε : ℝ} (hε : 0 < ε)
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    (hnonneg : IsCoeffNonneg Ω c)
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ}
    (hK_sub : closure (thinDomain Ω gMinus gPlus ε) ⊆ thinProd (closure Ω) (Icc (-1 : ℝ) 1))
    {ψBar : ThinVec N → ℝ}
    (hψBar_cd : IsContDiffOnClosure 2 ψBar (closure (thinDomain Ω gMinus gPlus ε)))
    (hψBar_top : ∀ z ∈ topBoundary Ω gPlus ε, 0 < ⟪γPlus z, ∇ ψBar z⟫_ℝ - βPlus z)
    (hψBar_bot : ∀ z ∈ bottomBoundary Ω gMinus ε, 0 < ⟪γMinus z, ∇ ψBar z⟫_ℝ - βMinus z)
    (hψBar_pde : ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε),
      0 < bellmanIsaacsOp σ b c f z (ψBar z) (∇ ψBar z) (TauCeti.hessianOperator ψBar z))
    (hψBar_lat : ∀ z ∈ lateralBoundary Ω gMinus gPlus ε, β z < ψBar z)
    {v : ThinVec N → ℝ}
    (hv : IsThinViscositySubsolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus v) :
    ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε),
      uscEnvelope (closure (thinDomain Ω gMinus gPlus ε)) v z ≤ ψBar z := by
  let K := closure (thinDomain Ω gMinus gPlus ε)
  let vStar := uscEnvelope K v
  by_contra! hcontra; obtain ⟨z₁, hz₁, hz₁_lt⟩ := hcontra
  have hK_comp : IsCompact K := isCompact_closure_thinDomain hbdd hgM hgP hlt hε
  obtain ⟨hbv_below, hbv_above, _⟩ := isThinViscositySubsolution_iff.mp hv
  have hdiff_usc : UpperSemicontinuousOn (fun z ↦ vStar z - ψBar z) K := by
    simpa [sub_eq_add_neg] using
      (upperSemicontinuousOn_uscEnvelope
        (isLocallyBoundedOn_of_bddBelow_of_bddAbove hbv_below hbv_above)).add
        hψBar_cd.continuousOn.neg.upperSemicontinuousOn
  obtain ⟨z₀, hz₀, hz₀_max⟩ := hdiff_usc.exists_isMaxOn ⟨z₁, hz₁⟩ hK_comp
  let m : ℝ := vStar z₀ - ψBar z₀
  have hm_pos : 0 < m := (sub_pos.mpr hz₁_lt).trans_le (hz₀_max hz₁)
  let φ : ThinVec N → ℝ := fun z ↦ ψBar z + m
  obtain ⟨Uψ, hUψ, hKUψ, hcdψ⟩ := isContDiffOnClosure_iff.mp hψBar_cd
  have hφ_cd : ContDiffAt ℝ 2 φ z₀ :=
    (hcdψ.contDiffAt (hUψ.mem_nhds (hKUψ hz₀))).add contDiffAt_const
  have htouch : TauCeti.PDE.TouchesFromAboveOn K vStar φ z₀ := by
    rw [TauCeti.PDE.touchesFromAboveOn_iff, eventually_nhdsWithin_iff]
    refine ⟨hz₀, by dsimp [φ, m]; ring, .of_forall fun z hz ↦ ?_⟩
    have hmax : vStar z - ψBar z ≤ vStar z₀ - ψBar z₀ := hz₀_max hz
    dsimp [φ, m]; linarith
  have hgrad_φ : ∇ φ z₀ = ∇ ψBar z₀ := gradient_add_const ψBar m z₀
  have hhess_φ : TauCeti.hessianOperator φ z₀ = TauCeti.hessianOperator ψBar z₀ :=
    hessianOperator_add_const ψBar m z₀
  have hpde_pos :
      0 < bellmanIsaacsOp σ b c f z₀ (vStar z₀) (∇ φ z₀) (TauCeti.hessianOperator φ z₀) := by
    rw [hgrad_φ, hhess_φ]
    exact (hψBar_pde z₀ hz₀).trans_le (bellmanIsaacsOp_mono_r
      ((isBellmanIsaacsRegular_iff.mp hreg).2.2.2.1 z₀ (hK_sub hz₀))
      (isCoeffNonneg_iff.mp hnonneg z₀ (hK_sub hz₀))
      (show ψBar z₀ ≤ vStar z₀ by dsimp [m] at hm_pos; linarith)
      (∇ ψBar z₀) (TauCeti.hessianOperator ψBar z₀))
  obtain ⟨_, _, hInt, hTop, hBot, hLat, hCT, hCB⟩ :=
    (isThinViscositySubsolution_iff_strata hΩ hgM hgP hlt hε).mp hv
  by_cases hz_in : z₀ ∈ thinDomain Ω gMinus gPlus ε
  · exact hpde_pos.not_ge (hInt z₀ hz_in φ hφ_cd htouch)
  · have hz_fr : z₀ ∈ frontier (thinDomain Ω gMinus gPlus ε) := by
      rw [frontier, (isOpen_thinDomain hΩ hgM hgP).interior_eq]; exact ⟨hz₀, hz_in⟩
    rw [frontier_thinDomain_eq hΩ hgM hgP hlt hε] at hz_fr
    by_cases hzL : z₀ ∈ lateralBoundary Ω gMinus gPlus ε
    · have hlat_gt : 0 < vStar z₀ - β z₀ := by
        have := hψBar_lat z₀ hzL; dsimp [m] at hm_pos; linarith
      by_cases hzT : z₀ ∈ topBoundary Ω gPlus ε
      · have htop_gt : 0 < ⟪γPlus z₀, ∇ φ z₀⟫_ℝ - βPlus z₀ := by
          rw [hgrad_φ]; exact hψBar_top z₀ hzT
        rcases min_le_iff.mp (hCT z₀ ⟨hzT, hzL⟩ φ hφ_cd htouch) with h1 | h2
        · exact hpde_pos.not_ge h1
        · rcases min_le_iff.mp h2 with h2a | h2b
          · exact htop_gt.not_ge h2a
          · exact hlat_gt.not_ge h2b
      · by_cases hzB : z₀ ∈ bottomBoundary Ω gMinus ε
        · have hbot_gt : 0 < ⟪γMinus z₀, ∇ φ z₀⟫_ℝ - βMinus z₀ := by
            rw [hgrad_φ]; exact hψBar_bot z₀ hzB
          rcases min_le_iff.mp (hCB z₀ ⟨hzB, hzL⟩ φ hφ_cd htouch) with h1 | h2
          · exact hpde_pos.not_ge h1
          · rcases min_le_iff.mp h2 with h2a | h2b
            · exact hbot_gt.not_ge h2a
            · exact hlat_gt.not_ge h2b
        · rcases min_le_iff.mp (hLat z₀ ⟨hzL, fun h ↦ h.elim hzT hzB⟩ φ hφ_cd htouch) with h1 | h2
          · exact hpde_pos.not_ge h1
          · exact hlat_gt.not_ge h2
    · rcases hz_fr with (hzT | hzB) | hzL'
      · have htop_gt : 0 < ⟪γPlus z₀, ∇ φ z₀⟫_ℝ - βPlus z₀ := by
          rw [hgrad_φ]; exact hψBar_top z₀ hzT
        rcases min_le_iff.mp (hTop z₀ ⟨hzT, hzL⟩ φ hφ_cd htouch) with h1 | h2
        · exact hpde_pos.not_ge h1
        · exact htop_gt.not_ge h2
      · have hbot_gt : 0 < ⟪γMinus z₀, ∇ φ z₀⟫_ℝ - βMinus z₀ := by
          rw [hgrad_φ]; exact hψBar_bot z₀ hzB
        rcases min_le_iff.mp (hBot z₀ ⟨hzB, hzL⟩ φ hφ_cd htouch) with h1 | h2
        · exact hpde_pos.not_ge h1
        · exact hbot_gt.not_ge h2
      · exact hzL hzL'

/-- Barrier lower bound: every bounded viscosity supersolution `w` of `(D_ε)` satisfies
`ψSub ≤ lscEnvelope K w` on `K = closure (thinDomain Ω gMinus gPlus ε)` for any `C^2` strict
subsolution `ψSub`. -/
theorem le_lscEnvelope_of_strictSubsolution {N k : ℕ} {L M : Type*} [Nonempty L] [Nonempty M]
    {Ω : Set (SpatialVec N)} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {gMinus gPlus : SpatialVec N → ℝ} (hgM : ContinuousOn gMinus (closure Ω))
    (hgP : ContinuousOn gPlus (closure Ω)) (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x)
    {ε : ℝ} (hε : 0 < ε)
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    (hnonneg : IsCoeffNonneg Ω c)
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ}
    (hK_sub : closure (thinDomain Ω gMinus gPlus ε) ⊆ thinProd (closure Ω) (Icc (-1 : ℝ) 1))
    {ψSub : ThinVec N → ℝ}
    (hψSub_cd : IsContDiffOnClosure 2 ψSub (closure (thinDomain Ω gMinus gPlus ε)))
    (hψSub_top : ∀ z ∈ topBoundary Ω gPlus ε, ⟪γPlus z, ∇ ψSub z⟫_ℝ - βPlus z < 0)
    (hψSub_bot : ∀ z ∈ bottomBoundary Ω gMinus ε, ⟪γMinus z, ∇ ψSub z⟫_ℝ - βMinus z < 0)
    (hψSub_pde : ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε),
      bellmanIsaacsOp σ b c f z (ψSub z) (∇ ψSub z) (TauCeti.hessianOperator ψSub z) < 0)
    (hψSub_lat : ∀ z ∈ lateralBoundary Ω gMinus gPlus ε, ψSub z < β z)
    {w : ThinVec N → ℝ}
    (hw : IsThinViscositySupersolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus w) :
    ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε),
      ψSub z ≤ lscEnvelope (closure (thinDomain Ω gMinus gPlus ε)) w z := by
  let K := closure (thinDomain Ω gMinus gPlus ε)
  let wSub := lscEnvelope K w
  by_contra! hcontra; obtain ⟨z₁, hz₁, hz₁_lt⟩ := hcontra
  have hK_comp : IsCompact K := isCompact_closure_thinDomain hbdd hgM hgP hlt hε
  obtain ⟨hbw_below, hbw_above, _⟩ := isThinViscositySupersolution_iff.mp hw
  have hdiff_lsc : LowerSemicontinuousOn (fun z ↦ wSub z - ψSub z) K := by
    rw [← upperSemicontinuousOn_neg_iff]
    have heq : -(fun z ↦ wSub z - ψSub z) = fun z ↦ (-wSub) z + ψSub z := by
      ext z; simp [sub_eq_add_neg]; ring
    rw [heq]
    exact (upperSemicontinuousOn_neg_iff.mpr (lowerSemicontinuousOn_lscEnvelope
      (isLocallyBoundedOn_of_bddBelow_of_bddAbove hbw_below hbw_above))).add
      hψSub_cd.continuousOn.upperSemicontinuousOn
  obtain ⟨z₀, hz₀, hz₀_min⟩ := hdiff_lsc.exists_isMinOn ⟨z₁, hz₁⟩ hK_comp
  let m : ℝ := ψSub z₀ - wSub z₀
  have hm_pos : 0 < m := by
    have h1 : wSub z₁ - ψSub z₁ < 0 := sub_neg.mpr hz₁_lt
    have h2 : wSub z₀ - ψSub z₀ ≤ wSub z₁ - ψSub z₁ := hz₀_min hz₁
    dsimp [m]; linarith
  let φ : ThinVec N → ℝ := fun z ↦ ψSub z + (-m)
  obtain ⟨Uψ, hUψ, hKUψ, hcdψ⟩ := isContDiffOnClosure_iff.mp hψSub_cd
  have hφ_cd : ContDiffAt ℝ 2 φ z₀ :=
    (hcdψ.contDiffAt (hUψ.mem_nhds (hKUψ hz₀))).add contDiffAt_const
  have htouch : TauCeti.PDE.TouchesFromBelowOn K wSub φ z₀ := by
    rw [TauCeti.PDE.touchesFromBelowOn_iff, eventually_nhdsWithin_iff]
    refine ⟨hz₀, by dsimp [φ, m]; ring, .of_forall fun z hz ↦ ?_⟩
    have hmin : wSub z₀ - ψSub z₀ ≤ wSub z - ψSub z := hz₀_min hz
    dsimp [φ, m]; linarith
  have hgrad_φ : ∇ φ z₀ = ∇ ψSub z₀ := gradient_add_const ψSub (-m) z₀
  have hhess_φ : TauCeti.hessianOperator φ z₀ = TauCeti.hessianOperator ψSub z₀ :=
    hessianOperator_add_const ψSub (-m) z₀
  have hpde_neg :
      bellmanIsaacsOp σ b c f z₀ (wSub z₀) (∇ φ z₀) (TauCeti.hessianOperator φ z₀) < 0 := by
    rw [hgrad_φ, hhess_φ]
    exact (bellmanIsaacsOp_mono_r ((isBellmanIsaacsRegular_iff.mp hreg).2.2.2.1 z₀ (hK_sub hz₀))
      (isCoeffNonneg_iff.mp hnonneg z₀ (hK_sub hz₀))
      (show wSub z₀ ≤ ψSub z₀ by dsimp [m] at hm_pos; linarith)
      (∇ ψSub z₀) (TauCeti.hessianOperator ψSub z₀)).trans_lt (hψSub_pde z₀ hz₀)
  obtain ⟨_, _, hInt, hTop, hBot, hLat, hCT, hCB⟩ :=
    (isThinViscositySupersolution_iff_strata hΩ hgM hgP hlt hε).mp hw
  by_cases hz_in : z₀ ∈ thinDomain Ω gMinus gPlus ε
  · exact hpde_neg.not_ge (hInt z₀ hz_in φ hφ_cd htouch)
  · have hz_fr : z₀ ∈ frontier (thinDomain Ω gMinus gPlus ε) := by
      rw [frontier, (isOpen_thinDomain hΩ hgM hgP).interior_eq]; exact ⟨hz₀, hz_in⟩
    rw [frontier_thinDomain_eq hΩ hgM hgP hlt hε] at hz_fr
    by_cases hzL : z₀ ∈ lateralBoundary Ω gMinus gPlus ε
    · have hlat_lt : wSub z₀ - β z₀ < 0 := by
        have := hψSub_lat z₀ hzL; dsimp [m] at hm_pos; linarith
      by_cases hzT : z₀ ∈ topBoundary Ω gPlus ε
      · have htop_lt : ⟪γPlus z₀, ∇ φ z₀⟫_ℝ - βPlus z₀ < 0 := by
          rw [hgrad_φ]; exact hψSub_top z₀ hzT
        rcases le_max_iff.mp (hCT z₀ ⟨hzT, hzL⟩ φ hφ_cd htouch) with h1 | h2
        · exact hpde_neg.not_ge h1
        · rcases le_max_iff.mp h2 with h2a | h2b
          · exact htop_lt.not_ge h2a
          · exact hlat_lt.not_ge h2b
      · by_cases hzB : z₀ ∈ bottomBoundary Ω gMinus ε
        · have hbot_lt : ⟪γMinus z₀, ∇ φ z₀⟫_ℝ - βMinus z₀ < 0 := by
            rw [hgrad_φ]; exact hψSub_bot z₀ hzB
          rcases le_max_iff.mp (hCB z₀ ⟨hzB, hzL⟩ φ hφ_cd htouch) with h1 | h2
          · exact hpde_neg.not_ge h1
          · rcases le_max_iff.mp h2 with h2a | h2b
            · exact hbot_lt.not_ge h2a
            · exact hlat_lt.not_ge h2b
        · rcases le_max_iff.mp (hLat z₀ ⟨hzL, fun h ↦ h.elim hzT hzB⟩ φ hφ_cd htouch) with h1 | h2
          · exact hpde_neg.not_ge h1
          · exact hlat_lt.not_ge h2
    · rcases hz_fr with (hzT | hzB) | hzL'
      · have htop_lt : ⟪γPlus z₀, ∇ φ z₀⟫_ℝ - βPlus z₀ < 0 := by
          rw [hgrad_φ]; exact hψSub_top z₀ hzT
        rcases le_max_iff.mp (hTop z₀ ⟨hzT, hzL⟩ φ hφ_cd htouch) with h1 | h2
        · exact hpde_neg.not_ge h1
        · exact htop_lt.not_ge h2
      · have hbot_lt : ⟪γMinus z₀, ∇ φ z₀⟫_ℝ - βMinus z₀ < 0 := by
          rw [hgrad_φ]; exact hψSub_bot z₀ hzB
        rcases le_max_iff.mp (hBot z₀ ⟨hzB, hzL⟩ φ hφ_cd htouch) with h1 | h2
        · exact hpde_neg.not_ge h1
        · exact hbot_lt.not_ge h2
      · exact hzL hzL'

end BarrierComparison

/-! ### Section 4: Perron Family and Subsolution Envelope Stability -/

section PerronSubsolution

/-- The Perron family of bounded viscosity subsolutions sandwiched between `ψSub` and `ψBar` on
`closure (thinDomain Ω gMinus gPlus ε)`. -/
def perronSet {N k : ℕ} {L M : Type*}
    (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ) (ε : ℝ)
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (β : ThinVec N → ℝ) (γPlus γMinus : ThinVec N → ThinVec N)
    (βPlus βMinus : ThinVec N → ℝ) (ψSub ψBar : ThinVec N → ℝ) : Set (ThinVec N → ℝ) :=
  {v : ThinVec N → ℝ |
    (∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), ψSub z ≤ v z ∧ v z ≤ ψBar z) ∧
    IsThinViscositySubsolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus v}

/-- Unfolding equality for `perronSet`. -/
theorem perronSet_def {N k : ℕ} {L M : Type*}
    (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ) (ε : ℝ)
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (β : ThinVec N → ℝ) (γPlus γMinus : ThinVec N → ThinVec N)
    (βPlus βMinus : ThinVec N → ℝ) (ψSub ψBar : ThinVec N → ℝ) :
    perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar =
      {v : ThinVec N → ℝ |
        (∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), ψSub z ≤ v z ∧ v z ≤ ψBar z) ∧
        IsThinViscositySubsolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus v} := by
  rw [perronSet]

@[simp, grind =]
theorem mem_perronSet_iff {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ} {ε : ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {ψSub ψBar v : ThinVec N → ℝ} :
    v ∈ perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar ↔
      (∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), ψSub z ≤ v z ∧ v z ≤ ψBar z) ∧
      IsThinViscositySubsolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus v := by
  rw [perronSet_def]; rfl

theorem isThinViscositySubsolution_of_strictSubsolution {N k : ℕ} {L M : Type*}
    [Nonempty L] [Nonempty M] {Ω : Set (SpatialVec N)}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {gMinus gPlus : SpatialVec N → ℝ}
    (hgM : ContinuousOn gMinus (closure Ω)) (hgP : ContinuousOn gPlus (closure Ω))
    (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x) {UgM UgP : Set (SpatialVec N)}
    (hUgM : IsOpen UgM) (hsubM : closure Ω ⊆ UgM) (hcdM : ContDiffOn ℝ 1 gMinus UgM)
    (hUgP : IsOpen UgP) (hsubP : closure Ω ⊆ UgP) (hcdP : ContDiffOn ℝ 1 gPlus UgP)
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {ε L_g M_γ : ℝ}
    (hε : 0 < ε) (hLg : 0 ≤ L_g) (hMγ : 0 ≤ M_γ) (hprod : ε * L_g * M_γ < 1)
    (hfM : ∀ x ∈ closure Ω, ‖fderiv ℝ gMinus x‖ ≤ L_g)
    (hfP : ∀ x ∈ closure Ω, ‖fderiv ℝ gPlus x‖ ≤ L_g)
    (hK_sub : closure (thinDomain Ω gMinus gPlus ε) ⊆ thinProd (closure Ω) (Icc (-1 : ℝ) 1))
    (hγ_snd : ∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1),
      (γPlus z).snd = 1 ∧ (γMinus z).snd = -1)
    (hγ_fst : ∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1),
      ‖(γPlus z).fst‖ ≤ M_γ ∧ ‖(γMinus z).fst‖ ≤ M_γ)
    {ψSub : ThinVec N → ℝ}
    (hψSub_cd : IsContDiffOnClosure 2 ψSub (closure (thinDomain Ω gMinus gPlus ε)))
    (hψSub_top : ∀ z ∈ topBoundary Ω gPlus ε, ⟪γPlus z, ∇ ψSub z⟫_ℝ - βPlus z < 0)
    (hψSub_bot : ∀ z ∈ bottomBoundary Ω gMinus ε, ⟪γMinus z, ∇ ψSub z⟫_ℝ - βMinus z < 0)
    (hψSub_pde : ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε),
      bellmanIsaacsOp σ b c f z (ψSub z) (∇ ψSub z) (TauCeti.hessianOperator ψSub z) < 0)
    (hψSub_lat : ∀ z ∈ lateralBoundary Ω gMinus gPlus ε, ψSub z < β z) :
    IsThinViscositySubsolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub := by
  let K := closure (thinDomain Ω gMinus gPlus ε)
  have hK_comp : IsCompact K := isCompact_closure_thinDomain hbdd hgM hgP hlt hε
  have hbel : BddBelow (ψSub '' K) := hK_comp.bddBelow_image hψSub_cd.continuousOn
  have habv : BddAbove (ψSub '' K) := hK_comp.bddAbove_image hψSub_cd.continuousOn
  have heq_env : EqOn (uscEnvelope K ψSub) ψSub K :=
    uscEnvelope_eqOn_of_continuousOn hbel habv hψSub_cd.continuousOn
  obtain ⟨Uψ, hUψ, hKUψ, hcdψ⟩ := isContDiffOnClosure_iff.mp hψSub_cd
  rw [isThinViscositySubsolution_iff]
  refine ⟨hbel, habv, fun z₀ hz₀ φ hφ htouch ↦ ?_⟩
  rw [TauCeti.PDE.touchesFromAboveOn_iff] at htouch
  have hz₀_eq : ψSub z₀ = φ z₀ := by rw [← heq_env hz₀, htouch.2.1]
  have hle_K : ∀ᶠ y in 𝓝[K] z₀, ψSub y ≤ φ y := by
    rw [eventually_nhdsWithin_iff] at htouch ⊢
    exact htouch.2.2.mono fun y hy hyK ↦ by rw [← heq_env hyK]; exact hy hyK
  have hψ_cd_at : ContDiffAt ℝ 2 ψSub z₀ := hcdψ.contDiffAt (hUψ.mem_nhds (hKUψ hz₀))
  by_cases hzL : z₀ ∈ lateralBoundary Ω gMinus gPlus ε
  · exact Or.inr (Or.inr (Or.inr
      ⟨hzL, sub_nonpos.mpr (by rw [heq_env hz₀]; exact (hψSub_lat z₀ hzL).le)⟩))
  · by_cases hz_in : z₀ ∈ thinDomain Ω gMinus gPlus ε
    · left
      have hopen_thin : IsOpen (thinDomain Ω gMinus gPlus ε) := isOpen_thinDomain hΩ hgM hgP
      have htouch_thin :
          TauCeti.PDE.TouchesFromAboveOn (thinDomain Ω gMinus gPlus ε) ψSub φ z₀ := by
        refine TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hz_in, hz₀_eq, ?_⟩
        rw [nhdsWithin_eq_nhds.mpr (hopen_thin.mem_nhds hz_in)]
        have hnhds_K : 𝓝[K] z₀ = 𝓝 z₀ :=
          nhdsWithin_eq_nhds.mpr (Filter.mem_of_superset (hopen_thin.mem_nhds hz_in) subset_closure)
        rwa [hnhds_K] at hle_K
      obtain ⟨hgrad_eq, hhess_le⟩ :=
        TauCeti.PDE.eq_gradient_and_le_hessianOperator_of_mem_upperSemijet hopen_thin hψ_cd_at
          (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hφ htouch_thin)
      rw [heq_env hz₀, hgrad_eq]
      exact (bellmanIsaacsOp_antitone_op
        ((isBellmanIsaacsRegular_iff.mp hreg).2.2.2.1 z₀ (hK_sub hz₀))
        (ψSub z₀) (∇ ψSub z₀) hhess_le).trans (hψSub_pde z₀ hz₀).le
    · have hz_fr : z₀ ∈ frontier (thinDomain Ω gMinus gPlus ε) := by
        rw [frontier, (isOpen_thinDomain hΩ hgM hgP).interior_eq]; exact ⟨hz₀, hz_in⟩
      rw [frontier_thinDomain_eq hΩ hgM hgP hlt hε] at hz_fr
      rcases hz_fr with (hzT | hzB) | hzL'
      · right; left; refine ⟨hzT, ?_⟩
        have hray := eventually_sub_smul_gammaPlus_mem_thinDomain hΩ hgM hUgP hsubP hcdP hlt
          hε hLg hMγ hprod hfP ⟨hzT, hzL⟩ (hγ_snd z₀ (hK_sub hz₀)).1 (hγ_fst z₀ (hK_sub hz₀)).1
        have hline_tend : Tendsto (fun t : ℝ ↦ z₀ - t • γPlus z₀) (𝓝[>] (0 : ℝ)) (𝓝 z₀) := by
          have hcont : Continuous (fun t : ℝ ↦ z₀ - t • γPlus z₀) :=
            continuous_const.sub (continuous_id.smul continuous_const)
          have htend : Tendsto (fun t : ℝ ↦ z₀ - t • γPlus z₀) (𝓝[>] (0 : ℝ))
              (𝓝 (z₀ - (0 : ℝ) • γPlus z₀)) :=
            (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          simpa only [zero_smul, sub_zero] using htend
        have hle_ray : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
            ψSub (z₀ - t • γPlus z₀) ≤ φ (z₀ - t • γPlus z₀) := by
          rw [eventually_nhdsWithin_iff] at hle_K
          filter_upwards [hline_tend.eventually hle_K, hray] with t ht ht_thin
          exact ht (subset_closure ht_thin)
        have hgrad_le := inner_ray_gradient_le_of_le_along_ray
          (hψ_cd_at.differentiableAt (by norm_num))
          (hφ.differentiableAt (by norm_num)) hz₀_eq hle_ray
        linarith [hψSub_top z₀ hzT]
      · right; right; left; refine ⟨hzB, ?_⟩
        have hray := eventually_sub_smul_gammaMinus_mem_thinDomain hΩ hgP hUgM hsubM hcdM hlt
          hε hLg hMγ hprod hfM ⟨hzB, hzL⟩ (hγ_snd z₀ (hK_sub hz₀)).2 (hγ_fst z₀ (hK_sub hz₀)).2
        have hline_tend : Tendsto (fun t : ℝ ↦ z₀ - t • γMinus z₀) (𝓝[>] (0 : ℝ)) (𝓝 z₀) := by
          have hcont : Continuous (fun t : ℝ ↦ z₀ - t • γMinus z₀) :=
            continuous_const.sub (continuous_id.smul continuous_const)
          have htend : Tendsto (fun t : ℝ ↦ z₀ - t • γMinus z₀) (𝓝[>] (0 : ℝ))
              (𝓝 (z₀ - (0 : ℝ) • γMinus z₀)) :=
            (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          simpa only [zero_smul, sub_zero] using htend
        have hle_ray : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
            ψSub (z₀ - t • γMinus z₀) ≤ φ (z₀ - t • γMinus z₀) := by
          rw [eventually_nhdsWithin_iff] at hle_K
          filter_upwards [hline_tend.eventually hle_K, hray] with t ht ht_thin
          exact ht (subset_closure ht_thin)
        have hgrad_le := inner_ray_gradient_le_of_le_along_ray
          (hψ_cd_at.differentiableAt (by norm_num))
          (hφ.differentiableAt (by norm_num)) hz₀_eq hle_ray
        linarith [hψSub_bot z₀ hzB]
      · exact (hzL hzL').elim

section PrivatePerronSubHelpers

variable {N k : ℕ} {L M : Type*}
  {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ} {ε : ℝ}
  {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
  {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
  {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
  {βPlus βMinus : ThinVec N → ℝ} {ψSub ψBar : ThinVec N → ℝ}

private lemma exists_perron_seq_approx
    (hψSub_mem : ψSub ∈ perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar)
    (habv : BddAbove ((fun z ↦ sSup ((fun v ↦ v z) ''
      perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar)) ''
      closure (thinDomain Ω gMinus gPlus ε)))
    {z₀ : ThinVec N} (hz₀ : z₀ ∈ closure (thinDomain Ω gMinus gPlus ε)) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    let K := closure (thinDomain Ω gMinus gPlus ε)
    let u : ThinVec N → ℝ := fun z ↦
      sSup ((fun v ↦ v z) ''
        perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar)
    ∃ (ySeq : ℕ → ThinVec N) (vSeq : ℕ → ThinVec N → ℝ),
      (∀ n : ℕ, ySeq n ∈ K ∧ ySeq n ∈ ball z₀ (min (r₀ / 2) ((n + 1 : ℝ)⁻¹)) ∧
        vSeq n ∈ perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar ∧
        uscEnvelope K u z₀ - (n + 1 : ℝ)⁻¹ < vSeq n (ySeq n)) := by
  intro K u
  let S := perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar
  have hex : ∀ n : ℕ, ∃ y v, y ∈ K ∧ y ∈ ball z₀ (min (r₀ / 2) ((n + 1 : ℝ)⁻¹)) ∧
      v ∈ S ∧ uscEnvelope K u z₀ - (n + 1 : ℝ)⁻¹ < v y := fun n ↦ by
    let δ : ℝ := min (r₀ / 2) ((n + 1 : ℝ)⁻¹)
    have hδ : 0 < δ := lt_min (half_pos hr₀) (by positivity)
    let η : ℝ := ((n + 1 : ℝ)⁻¹) / 2
    have hη : 0 < η := by positivity
    have hle_sup : uscEnvelope K u z₀ ≤ sSup (u '' (ball z₀ δ ∩ K)) :=
      uscEnvelope_le_sSup hz₀ ⟨Metric.isOpen_ball, Metric.mem_ball_self hδ,
        habv.mono (image_mono inter_subset_right)⟩
    have hlt_sup : uscEnvelope K u z₀ - η < sSup (u '' (ball z₀ δ ∩ K)) := by linarith
    have hne_ball : (u '' (ball z₀ δ ∩ K)).Nonempty :=
      ⟨u z₀, z₀, ⟨Metric.mem_ball_self hδ, hz₀⟩, rfl⟩
    obtain ⟨_, ⟨y, ⟨hy_ball, hyK⟩, rfl⟩, hlt_y⟩ := exists_lt_of_lt_csSup hne_ball hlt_sup
    have hne_S : ((fun v ↦ v y) '' S).Nonempty := ⟨ψSub y, ψSub, hψSub_mem, rfl⟩
    obtain ⟨_, ⟨v, hvS, rfl⟩, hlt_v⟩ :=
      exists_lt_of_lt_csSup hne_S (show u y - η < sSup ((fun v ↦ v y) '' S) by
        change u y - η < u y; linarith)
    exact ⟨y, v, hyK, hy_ball, hvS, by dsimp [η] at hlt_y hlt_v; linarith⟩
  choose ySeq vSeq hyK hy_ball hvS hlt using hex
  exact ⟨ySeq, vSeq, fun n ↦ ⟨hyK n, hy_ball n, hvS n, hlt n⟩⟩

private lemma exists_perturbation_max_seq
    (hψSub_mem : ψSub ∈ perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar)
    (hK_comp : IsCompact (closure (thinDomain Ω gMinus gPlus ε)))
    (hbel : BddBelow ((fun z ↦ sSup ((fun v ↦ v z) ''
      perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar)) ''
      closure (thinDomain Ω gMinus gPlus ε)))
    (habv : BddAbove ((fun z ↦ sSup ((fun v ↦ v z) ''
      perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar)) ''
      closure (thinDomain Ω gMinus gPlus ε)))
    (huStar_usc : UpperSemicontinuousOn (uscEnvelope (closure (thinDomain Ω gMinus gPlus ε))
      (fun z ↦ sSup ((fun v ↦ v z) ''
        perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar)))
      (closure (thinDomain Ω gMinus gPlus ε)))
    {z₀ : ThinVec N} (hz₀ : z₀ ∈ closure (thinDomain Ω gMinus gPlus ε)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {φTilde : ThinVec N → ℝ} (hφ_cont : ContinuousOn φTilde (closedBall z₀ r₀))
    (hφ_eq : φTilde z₀ = uscEnvelope (closure (thinDomain Ω gMinus gPlus ε))
      (fun z ↦ sSup ((fun v ↦ v z) ''
        perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar)) z₀)
    (hφ_strict : ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε) ∩ closedBall z₀ r₀, z ≠ z₀ →
      uscEnvelope (closure (thinDomain Ω gMinus gPlus ε))
        (fun w ↦ sSup ((fun v ↦ v w) ''
          perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar)) z < φTilde z) :
    let K := closure (thinDomain Ω gMinus gPlus ε)
    let u : ThinVec N → ℝ := fun z ↦
      sSup ((fun v ↦ v z) ''
        perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar)
    ∃ (vSeq : ℕ → ThinVec N → ℝ) (zSeq : ℕ → ThinVec N),
      (∀ n : ℕ, vSeq n ∈ perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar) ∧
      (∀ n : ℕ, zSeq n ∈ K ∩ closedBall z₀ r₀) ∧
      (∀ n : ℕ, IsMaxOn (fun z ↦ uscEnvelope K (vSeq n) z - φTilde z)
        (K ∩ closedBall z₀ r₀) (zSeq n)) ∧
      Tendsto zSeq atTop (𝓝 z₀) ∧
      Tendsto (fun n : ℕ ↦ uscEnvelope K (vSeq n) (zSeq n)) atTop (𝓝 (uscEnvelope K u z₀)) := by
  intro K u
  let uStar := uscEnvelope K u
  let Kloc := K ∩ closedBall z₀ r₀
  have hKloc_comp : IsCompact Kloc := hK_comp.inter (isCompact_closedBall z₀ r₀)
  have hKloc_ne : Kloc.Nonempty := ⟨z₀, hz₀, Metric.mem_closedBall_self hr₀.le⟩
  obtain ⟨ySeq, vSeq, happrox⟩ := exists_perron_seq_approx hψSub_mem habv hz₀ hr₀
  have hy_mem : ∀ n : ℕ, ySeq n ∈ Kloc := fun n ↦
    ⟨(happrox n).1, Metric.ball_subset_closedBall
      (Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hr₀.le)) (happrox n).2.1)⟩
  have hy_tendsto : Tendsto ySeq atTop (𝓝 z₀) := by
    rw [Metric.tendsto_nhds]; intro ρ hρ
    obtain ⟨N, hN⟩ := exists_nat_gt ρ⁻¹
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hd : dist (ySeq n) z₀ < (n + 1 : ℝ)⁻¹ :=
      (Metric.mem_ball.mp (happrox n).2.1).trans_le (min_le_right _ _)
    have hinv_gt : ρ⁻¹ < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hinv : ((n : ℝ) + 1)⁻¹ < ρ := inv_lt_of_inv_lt₀ hρ hinv_gt
    exact hd.trans hinv
  have hv_le_u : ∀ n : ℕ, ∀ z ∈ K, vSeq n z ≤ u z := fun n z hz ↦
    le_csSup ⟨ψBar z, by rintro _ ⟨v, hv, rfl⟩; exact ((mem_perronSet_iff.mp hv).1 z hz).2⟩
      ⟨vSeq n, (happrox n).2.2.1, rfl⟩
  have hv_loc : ∀ n : ℕ, IsLocallyBoundedOn (vSeq n) K := fun n ↦ by
    obtain ⟨hb1, hb2, _⟩ :=
      isThinViscositySubsolution_iff.mp (mem_perronSet_iff.mp (happrox n).2.2.1).2
    exact isLocallyBoundedOn_of_bddBelow_of_bddAbove hb1 hb2
  have hvStar_le_uStar : ∀ n : ℕ, ∀ z ∈ K, uscEnvelope K (vSeq n) z ≤ uStar z := fun n z hz ↦
    uscEnvelope_mono (hv_loc n)
      (isLocallyBoundedOn_of_bddBelow_of_bddAbove hbel habv) (hv_le_u n) hz
  have hmax_ex : ∀ n : ℕ, ∃ z ∈ Kloc,
      IsMaxOn (fun w ↦ uscEnvelope K (vSeq n) w - φTilde w) Kloc z := fun n ↦ by
    have husc : UpperSemicontinuousOn (fun w ↦ uscEnvelope K (vSeq n) w - φTilde w) Kloc := by
      simpa [sub_eq_add_neg] using
        ((upperSemicontinuousOn_uscEnvelope (hv_loc n)).mono inter_subset_left).add
          (hφ_cont.mono inter_subset_right).neg.upperSemicontinuousOn
    exact husc.exists_isMaxOn hKloc_ne hKloc_comp
  choose zSeq hzSeq_mem hzSeq_max using hmax_ex
  have hlow_seq : ∀ n : ℕ,
      uStar z₀ - (n + 1 : ℝ)⁻¹ - φTilde (ySeq n) ≤
        uscEnvelope K (vSeq n) (zSeq n) - φTilde (zSeq n) := fun n ↦ by
    have h1 := le_uscEnvelope (hv_loc n) (happrox n).1
    have h2 := hzSeq_max n (hy_mem n)
    have h3 := (happrox n).2.2.2
    dsimp [IsMaxOn, IsMaxFilter] at h2; linarith
  have hlow_tendsto :
      Tendsto (fun n : ℕ ↦ uStar z₀ - (n + 1 : ℝ)⁻¹ - φTilde (ySeq n)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hφy : Tendsto (fun n : ℕ ↦ φTilde (ySeq n)) atTop (𝓝 (φTilde z₀)) :=
      (hφ_cont z₀ (Metric.mem_closedBall_self hr₀.le)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_tendsto
          (.of_forall fun n ↦ (hy_mem n).2))
    have hlim : Tendsto (fun n : ℕ ↦ uStar z₀ - ((n : ℝ) + 1)⁻¹ - φTilde (ySeq n))
        atTop (𝓝 (uStar z₀ - 0 - φTilde z₀)) :=
      ((tendsto_const_nhds (x := uStar z₀)).sub hinv).sub hφy
    have heq0 : uStar z₀ - 0 - φTilde z₀ = 0 := by rw [hφ_eq]; ring
    rwa [heq0] at hlim
  have hz_tendsto : Tendsto zSeq atTop (𝓝 z₀) := by
    rw [Metric.tendsto_nhds]; intro ρ hρ
    let A : Set (ThinVec N) := Kloc \ ball z₀ ρ
    by_cases hA : A.Nonempty
    · have hA_usc : UpperSemicontinuousOn (fun w ↦ uStar w - φTilde w) A := by
        have h1 : UpperSemicontinuousOn (fun w ↦ uStar w - φTilde w) Kloc := by
          simpa [sub_eq_add_neg] using
            (huStar_usc.mono inter_subset_left).add
              (hφ_cont.mono inter_subset_right).neg.upperSemicontinuousOn
        exact h1.mono Set.sdiff_subset
      obtain ⟨w₁, hw₁A, hw₁_max⟩ := hA_usc.exists_isMaxOn hA (hKloc_comp.diff Metric.isOpen_ball)
      have hm_pos : 0 < φTilde w₁ - uStar w₁ :=
        sub_pos.mpr (hφ_strict w₁ hw₁A.1 fun h ↦ hw₁A.2 (h ▸ Metric.mem_ball_self hρ))
      filter_upwards [hlow_tendsto.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hm_pos))] with n hn
      by_contra hnot
      have h1 : uscEnvelope K (vSeq n) (zSeq n) - φTilde (zSeq n) ≤ uStar w₁ - φTilde w₁ :=
        (sub_le_sub_right (hvStar_le_uStar n (zSeq n) (hzSeq_mem n).1) _).trans
          (hw₁_max ⟨hzSeq_mem n, hnot⟩)
      have h2 := hlow_seq n; linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hA
      exact .of_forall fun n ↦ by_contra fun hnot ↦ by
        have : zSeq n ∈ A := ⟨hzSeq_mem n, hnot⟩; rwa [hA] at this
  have hval_tendsto :
      Tendsto (fun n : ℕ ↦ uscEnvelope K (vSeq n) (zSeq n)) atTop (𝓝 (uStar z₀)) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hφz : Tendsto (fun n : ℕ ↦ φTilde (zSeq n)) atTop (𝓝 (φTilde z₀)) :=
        (hφ_cont z₀ (Metric.mem_closedBall_self hr₀.le)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_tendsto
            (.of_forall fun n ↦ (hzSeq_mem n).2))
      have hsum : Tendsto (fun n : ℕ ↦
          (uStar z₀ - (n + 1 : ℝ)⁻¹ - φTilde (ySeq n)) + φTilde (zSeq n)) atTop (𝓝 (uStar z₀)) := by
        simpa [hφ_eq] using hlow_tendsto.add hφz
      filter_upwards [hsum.eventually (Ioi_mem_nhds ha)] with n hn
      have h1 := hlow_seq n; linarith
    · have hev_u : ∀ᶠ z in 𝓝[K] z₀, uStar z < b := huStar_usc z₀ hz₀ b hb
      rw [eventually_nhdsWithin_iff] at hev_u
      filter_upwards [hz_tendsto.eventually hev_u] with n hn
      exact (hvStar_le_uStar n (zSeq n) (hzSeq_mem n).1).trans_lt (hn (hzSeq_mem n).1)
  exact ⟨vSeq, zSeq, fun n ↦ (happrox n).2.2.1, hzSeq_mem, hzSeq_max, hz_tendsto, hval_tendsto⟩

end PrivatePerronSubHelpers

theorem uscEnvelope_sSup_perronSet_mem {N k : ℕ} {L M : Type*} [Nonempty L] [Nonempty M]
    {Ω : Set (SpatialVec N)} (hbdd : Bornology.IsBounded Ω)
    {gMinus gPlus : SpatialVec N → ℝ}
    (hgM : ContinuousOn gMinus (closure Ω)) (hgP : ContinuousOn gPlus (closure Ω))
    (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x)
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hK_sub : closure (thinDomain Ω gMinus gPlus ε) ⊆ thinProd (closure Ω) (Icc (-1 : ℝ) 1))
    (hγP_cont : ContinuousOn γPlus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)))
    (hγM_cont : ContinuousOn γMinus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)))
    (hβP_cont : ContinuousOn βPlus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)))
    (hβM_cont : ContinuousOn βMinus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)))
    (hβ_cont : ContinuousOn β (thinProd (closure Ω) (Icc (-1 : ℝ) 1)))
    {ψSub ψBar : ThinVec N → ℝ}
    (hψSub_cd : IsContDiffOnClosure 2 ψSub (closure (thinDomain Ω gMinus gPlus ε)))
    (hψBar_cd : IsContDiffOnClosure 2 ψBar (closure (thinDomain Ω gMinus gPlus ε)))
    (hψSub_mem : ψSub ∈ perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar) :
    let K := closure (thinDomain Ω gMinus gPlus ε)
    let u : ThinVec N → ℝ :=
      fun z ↦ sSup ((fun v ↦ v z) ''
        perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar)
    uscEnvelope K u ∈ perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar ∧
      EqOn (uscEnvelope K u) u K := by
  intro K u
  let S := perronSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ψSub ψBar
  have hK_comp : IsCompact K := isCompact_closure_thinDomain hbdd hgM hgP hlt hε
  have hu_sand : ∀ z ∈ K, ψSub z ≤ u z ∧ u z ≤ ψBar z := fun z hz ↦ ⟨
    le_csSup ⟨ψBar z, by rintro _ ⟨v, hv, rfl⟩; exact ((mem_perronSet_iff.mp hv).1 z hz).2⟩
      ⟨ψSub, hψSub_mem, rfl⟩,
    csSup_le ⟨ψSub z, ψSub, hψSub_mem, rfl⟩ fun _ ⟨v, hv, hvr⟩ ↦
      hvr ▸ ((mem_perronSet_iff.mp hv).1 z hz).2⟩
  have hψSub_bel : BddBelow (ψSub '' K) := hK_comp.bddBelow_image hψSub_cd.continuousOn
  have hψSub_abv : BddAbove (ψSub '' K) := hK_comp.bddAbove_image hψSub_cd.continuousOn
  have hψBar_bel : BddBelow (ψBar '' K) := hK_comp.bddBelow_image hψBar_cd.continuousOn
  have hψBar_abv : BddAbove (ψBar '' K) := hK_comp.bddAbove_image hψBar_cd.continuousOn
  have hpsb := hψSub_bel
  have hpba := hψBar_abv
  obtain ⟨mSub, hmSub⟩ := hψSub_bel
  obtain ⟨MBar, hMBar⟩ := hψBar_abv
  have hu_bel : BddBelow (u '' K) := ⟨mSub, by
    rintro _ ⟨z, hz, rfl⟩; exact (hmSub ⟨z, hz, rfl⟩).trans (hu_sand z hz).1⟩
  have hu_abv : BddAbove (u '' K) := ⟨MBar, by
    rintro _ ⟨z, hz, rfl⟩; exact (hu_sand z hz).2.trans (hMBar ⟨z, hz, rfl⟩)⟩
  have hu_loc : IsLocallyBoundedOn u K := isLocallyBoundedOn_of_bddBelow_of_bddAbove hu_bel hu_abv
  let uStar := uscEnvelope K u
  have huStar_sand : ∀ z ∈ K, ψSub z ≤ uStar z ∧ uStar z ≤ ψBar z := fun z hz ↦ by
    have h1 := uscEnvelope_mono
      (isLocallyBoundedOn_of_bddBelow_of_bddAbove hpsb hψSub_abv) hu_loc
      (fun y hy ↦ (hu_sand y hy).1) hz
    have h2 := uscEnvelope_mono hu_loc
      (isLocallyBoundedOn_of_bddBelow_of_bddAbove hψBar_bel hpba)
      (fun y hy ↦ (hu_sand y hy).2) hz
    rw [uscEnvelope_eqOn_of_continuousOn hpsb hψSub_abv hψSub_cd.continuousOn hz] at h1
    rw [uscEnvelope_eqOn_of_continuousOn hψBar_bel hpba hψBar_cd.continuousOn hz] at h2
    exact ⟨h1, h2⟩
  have huStar_bel : BddBelow (uStar '' K) := ⟨mSub, by
    rintro _ ⟨z, hz, rfl⟩; exact (hmSub ⟨z, hz, rfl⟩).trans (huStar_sand z hz).1⟩
  have huStar_abv : BddAbove (uStar '' K) := ⟨MBar, by
    rintro _ ⟨z, hz, rfl⟩; exact (huStar_sand z hz).2.trans (hMBar ⟨z, hz, rfl⟩)⟩
  have huStar_usc : UpperSemicontinuousOn uStar K := upperSemicontinuousOn_uscEnvelope hu_loc
  have huStar_idem : EqOn (uscEnvelope K uStar) uStar K :=
    uscEnvelope_eqOn_of_upperSemicontinuousOn huStar_bel huStar_abv huStar_usc
  have huStar_subsol :
      IsThinViscositySubsolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus uStar := by
    rw [isThinViscositySubsolution_iff]
    refine ⟨huStar_bel, huStar_abv, fun z₀ hz₀ φ hφ htouch ↦ ?_⟩
    rw [TauCeti.PDE.touchesFromAboveOn_iff] at htouch
    have hz₀_eq : uStar z₀ = φ z₀ := by rw [← huStar_idem hz₀, htouch.2.1]
    have hle_ev : ∀ᶠ z in 𝓝[K] z₀, uStar z ≤ φ z := by
      rw [eventually_nhdsWithin_iff] at htouch ⊢
      exact htouch.2.2.mono fun z hz hzK ↦ by rw [← huStar_idem hzK]; exact hz hzK
    obtain ⟨rU, hrU_pos, hcdφ⟩ := exists_ball_contDiffOn hφ
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.eventually_nhds_iff.mp
      ((eventually_nhdsWithin_iff.mp hle_ev).and (Metric.ball_mem_nhds z₀ hrU_pos))
    let r₀ : ℝ := r₁ / 2
    have hr₀_pos : 0 < r₀ := half_pos hr₁_pos
    have hr₀_lt : r₀ < r₁ := half_lt_self hr₁_pos
    have hball_Uφ : closedBall z₀ r₀ ⊆ ball z₀ rU := fun z hz ↦
      (hr₁_sub (lt_of_le_of_lt hz hr₀_lt)).2
    have hball_le : ∀ z ∈ K ∩ closedBall z₀ r₀, uStar z ≤ φ z := fun z hz ↦
      (hr₁_sub (lt_of_le_of_lt hz.2 hr₀_lt)).1 hz.1
    let φTilde : ThinVec N → ℝ := fun z ↦ φ z + ‖z - z₀‖ ^ 4
    have hφT_cd_on : ContDiffOn ℝ 2 φTilde (ball z₀ rU) :=
      hcdφ.add ((contDiff_quarticNorm z₀).contDiffOn.of_le le_top)
    have hφT_cont : ContinuousOn φTilde (closedBall z₀ r₀) :=
      hφT_cd_on.continuousOn.mono hball_Uφ
    have hφT_eq : φTilde z₀ = uStar z₀ := by simp [φTilde, hz₀_eq]
    have hφT_strict : ∀ z ∈ K ∩ closedBall z₀ r₀, z ≠ z₀ → uStar z < φTilde z :=
      fun z hz hne ↦ by
        have hpos : 0 < ‖z - z₀‖ ^ 4 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 4
        have h1 := hball_le z hz; dsimp [φTilde]; linarith
    obtain ⟨vSeq, zSeq, hvSeq_mem, hzSeq_mem, hzSeq_max, hz_lim, hv_lim⟩ :=
      exists_perturbation_max_seq hψSub_mem hK_comp hu_bel hu_abv huStar_usc hz₀ hr₀_pos
        hφT_cont hφT_eq hφT_strict
    have hφT_cd0 : ContDiffAt ℝ 2 φTilde z₀ :=
      hφT_cd_on.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrU_pos))
    have hgrad_T0 : ∇ φTilde z₀ = ∇ φ z₀ := by
      have h1 := TauCeti.gradient_add (hφ.differentiableAt (by norm_num))
        ((contDiffAt_two_quarticNorm z₀ z₀).differentiableAt (by norm_num))
      change ∇ (φ + fun z ↦ ‖z - z₀‖ ^ 4) z₀ = ∇ φ z₀ + ∇ (fun z ↦ ‖z - z₀‖ ^ 4) z₀ at h1
      change ∇ (φ + fun z ↦ ‖z - z₀‖ ^ 4) z₀ = ∇ φ z₀
      rw [h1, gradient_quarticNorm_self, add_zero]
    have hhess_T0 : TauCeti.hessianOperator φTilde z₀ = TauCeti.hessianOperator φ z₀ := by
      have h1 := hessianOperator_add_at hφ (contDiffAt_two_quarticNorm z₀ z₀)
      simpa [φTilde, hessianOperator_quarticNorm_self] using h1
    have hgrad_lim : Tendsto (fun n : ℕ ↦ ∇ φTilde (zSeq n)) atTop (𝓝 (∇ φ z₀)) :=
      hgrad_T0 ▸ ((hφT_cd0.gradient_right (m := 1) (by norm_num)).continuousAt.tendsto.comp hz_lim)
    have hhess_lim : Tendsto (fun n : ℕ ↦ TauCeti.hessianOperator φTilde (zSeq n)) atTop
        (𝓝 (TauCeti.hessianOperator φ z₀)) :=
      hhess_T0 ▸ ((continuousAt_hessianOperator hφT_cd0).tendsto.comp hz_lim)
    have hev_cond : ∀ᶠ n : ℕ in atTop,
        bellmanIsaacsOp σ b c f (zSeq n) (uscEnvelope K (vSeq n) (zSeq n))
          (∇ φTilde (zSeq n)) (TauCeti.hessianOperator φTilde (zSeq n)) ≤ 0 ∨
        (zSeq n ∈ topBoundary Ω gPlus ε ∧
          ⟪γPlus (zSeq n), ∇ φTilde (zSeq n)⟫_ℝ - βPlus (zSeq n) ≤ 0) ∨
        (zSeq n ∈ bottomBoundary Ω gMinus ε ∧
          ⟪γMinus (zSeq n), ∇ φTilde (zSeq n)⟫_ℝ - βMinus (zSeq n) ≤ 0) ∨
        (zSeq n ∈ lateralBoundary Ω gMinus gPlus ε ∧
          uscEnvelope K (vSeq n) (zSeq n) - β (zSeq n) ≤ 0) := by
      filter_upwards [hz_lim.eventually (Metric.ball_mem_nhds z₀ hr₀_pos)] with n hn_ball
      have hzn_Uφ : zSeq n ∈ ball z₀ rU := hball_Uφ (Metric.ball_subset_closedBall hn_ball)
      let φn : ThinVec N → ℝ :=
        fun z ↦ φTilde z + (uscEnvelope K (vSeq n) (zSeq n) - φTilde (zSeq n))
      have hφn_cd : ContDiffAt ℝ 2 φn (zSeq n) :=
        (hφT_cd_on.contDiffAt (Metric.isOpen_ball.mem_nhds hzn_Uφ)).add contDiffAt_const
      have htouch_n : TauCeti.PDE.TouchesFromAboveOn K (uscEnvelope K (vSeq n)) φn (zSeq n) := by
        refine TauCeti.PDE.touchesFromAboveOn_iff.mpr
          ⟨(hzSeq_mem n).1, by dsimp [φn]; ring, ?_⟩
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Metric.isOpen_ball.mem_nhds hn_ball] with y hy_ball hyK
        have hm := hzSeq_max n ⟨hyK, Metric.ball_subset_closedBall hy_ball⟩
        dsimp [IsMaxOn, IsMaxFilter] at hm; dsimp [φn]; linarith
      obtain ⟨_, _, hsub_n⟩ :=
        isThinViscositySubsolution_iff.mp (mem_perronSet_iff.mp (hvSeq_mem n)).2
      have hres := hsub_n (zSeq n) (hzSeq_mem n).1 φn hφn_cd htouch_n
      rwa [gradient_add_const, hessianOperator_add_const] at hres
    rw [huStar_idem hz₀]
    rcases Filter.frequently_or_distrib.mp hev_cond.frequently with hC1 | hRest
    · obtain ⟨sub, hsub_mono, hC1_sub⟩ := exists_strictMono_subseq_of_frequently hC1
      left
      let Pprod := thinProd (closure Ω) (Icc (-1 : ℝ) 1)
      have hq_lim : Tendsto
          (fun k : ℕ ↦ (zSeq (sub k), uscEnvelope K (vSeq (sub k)) (zSeq (sub k)),
            ∇ φTilde (zSeq (sub k)), TauCeti.hessianOperator φTilde (zSeq (sub k))))
          atTop (𝓝 (z₀, uStar z₀, ∇ φ z₀, TauCeti.hessianOperator φ z₀)) :=
        (hz_lim.comp hsub_mono.tendsto_atTop).prodMk_nhds
          ((hv_lim.comp hsub_mono.tendsto_atTop).prodMk_nhds
            ((hgrad_lim.comp hsub_mono.tendsto_atTop).prodMk_nhds
              (hhess_lim.comp hsub_mono.tendsto_atTop)))
      have hcont_op : ContinuousWithinAt
          (fun q : ThinVec N × ℝ × ThinVec N × (ThinVec N →L[ℝ] ThinVec N) ↦
            bellmanIsaacsOp σ b c f q.1 q.2.1 q.2.2.1 q.2.2.2)
          (Pprod ×ˢ univ) (z₀, uStar z₀, ∇ φ z₀, TauCeti.hessianOperator φ z₀) :=
        continuousOn_bellmanIsaacsOp hreg _ ⟨hK_sub hz₀, mem_univ _⟩
      exact le_of_tendsto (hcont_op.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
          (.of_forall fun k ↦ ⟨hK_sub (hzSeq_mem (sub k)).1, mem_univ _⟩)))
        (.of_forall hC1_sub)
    · rcases Filter.frequently_or_distrib.mp hRest with hC2 | hRest2
      · obtain ⟨sub, hsub_mono, hC2_sub⟩ := exists_strictMono_subseq_of_frequently hC2
        right; left
        have hz_sub := hz_lim.comp hsub_mono.tendsto_atTop
        refine ⟨(isClosed_topBoundary hgP).isSeqClosed (fun k ↦ (hC2_sub k).1) hz_sub, ?_⟩
        have hγ_lim : Tendsto (fun k : ℕ ↦ γPlus (zSeq (sub k))) atTop (𝓝 (γPlus z₀)) :=
          (hγP_cont z₀ (hK_sub hz₀)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_sub
              (.of_forall fun k ↦ hK_sub (hzSeq_mem (sub k)).1))
        have hβ_lim : Tendsto (fun k : ℕ ↦ βPlus (zSeq (sub k))) atTop (𝓝 (βPlus z₀)) :=
          (hβP_cont z₀ (hK_sub hz₀)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_sub
              (.of_forall fun k ↦ hK_sub (hzSeq_mem (sub k)).1))
        exact le_of_tendsto
          ((hγ_lim.inner (hgrad_lim.comp hsub_mono.tendsto_atTop)).sub hβ_lim)
          (.of_forall fun k ↦ (hC2_sub k).2)
      · rcases Filter.frequently_or_distrib.mp hRest2 with hC3 | hC4
        · obtain ⟨sub, hsub_mono, hC3_sub⟩ := exists_strictMono_subseq_of_frequently hC3
          right; right; left
          have hz_sub := hz_lim.comp hsub_mono.tendsto_atTop
          refine ⟨(isClosed_bottomBoundary hgM).isSeqClosed (fun k ↦ (hC3_sub k).1) hz_sub, ?_⟩
          have hγ_lim : Tendsto (fun k : ℕ ↦ γMinus (zSeq (sub k))) atTop (𝓝 (γMinus z₀)) :=
            (hγM_cont z₀ (hK_sub hz₀)).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_sub
                (.of_forall fun k ↦ hK_sub (hzSeq_mem (sub k)).1))
          have hβ_lim : Tendsto (fun k : ℕ ↦ βMinus (zSeq (sub k))) atTop (𝓝 (βMinus z₀)) :=
            (hβM_cont z₀ (hK_sub hz₀)).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_sub
                (.of_forall fun k ↦ hK_sub (hzSeq_mem (sub k)).1))
          exact le_of_tendsto
            ((hγ_lim.inner (hgrad_lim.comp hsub_mono.tendsto_atTop)).sub hβ_lim)
            (.of_forall fun k ↦ (hC3_sub k).2)
        · obtain ⟨sub, hsub_mono, hC4_sub⟩ := exists_strictMono_subseq_of_frequently hC4
          right; right; right
          have hz_sub := hz_lim.comp hsub_mono.tendsto_atTop
          refine ⟨(isClosed_lateralBoundary hgM hgP).isSeqClosed (fun k ↦ (hC4_sub k).1) hz_sub, ?_⟩
          have hβ_lim : Tendsto (fun k : ℕ ↦ β (zSeq (sub k))) atTop (𝓝 (β z₀)) :=
            (hβ_cont z₀ (hK_sub hz₀)).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_sub
                (.of_forall fun k ↦ hK_sub (hzSeq_mem (sub k)).1))
          exact le_of_tendsto ((hv_lim.comp hsub_mono.tendsto_atTop).sub hβ_lim)
            (.of_forall fun k ↦ (hC4_sub k).2)
  have huStar_mem : uStar ∈ S := mem_perronSet_iff.mpr ⟨huStar_sand, huStar_subsol⟩
  refine ⟨huStar_mem, fun z hz ↦ le_antisymm ?_ (le_uscEnvelope hu_loc hz)⟩
  exact le_csSup ⟨ψBar z, by rintro _ ⟨v, hv, rfl⟩; exact ((mem_perronSet_iff.mp hv).1 z hz).2⟩
    ⟨uStar, huStar_mem, rfl⟩

end PerronSubsolution

end Papers.arxiv_2604_05578
