module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Kunisch, Donato Vásquez-Varas,
   "Structure Preserving Approximation of Semiconcave Functions", arXiv:2602.07770 (v2),
   https://arxiv.org/abs/2602.07770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07770.Defs
public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.Analysis.BoundedVariation.TotalVariation

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2602_07770.GradientConvergence
import Papers.arxiv_2602_07770.SemiconcaveRep
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# `BV` Norm Estimate for Gradients of Semiconcave Functions (`Lemma 4.1`)

Formalization of Lemma 4.1 (`lemma:BVnormSC`, `(4.7)`) of *Structure Preserving Approximation of
Semiconcave Functions* (`arXiv:2602.07770v2`) in Lean with standard Lean axioms:
`lipschitzOnWith_eLpNorm_top_gradient`, `exists_extension_isSemiConcaveOn_univ`,
`memBV_grad_and_bound_of_isSemiConcaveOn`, `memBV_grad_and_bound_of_isSemiConcaveUnitOn`, and
`memBV_grad_and_bound_shift_of_isSemiConcaveOn`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_07770

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal
  RealInnerProductSpace

private abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Sharp `L^∞` gradient Lipschitz bound on convex domains -/

private lemma ae_norm_gradient_le_eLpNorm_top {d : ℕ} {L : ℝ≥0} {Ω : Set (Eu d)} {v : Eu d → ℝ}
    (hΩ : IsPaperDomain Ω) (hv : LipschitzOnWith L v (closure Ω)) :
    ∀ᵐ u ∂volume, u ∈ Ω → ‖∇ v u‖ ≤ (eLpNorm (∇ v) ⊤ (volume.restrict Ω)).toReal := by
  have hlt :=
    (memLp_gradient_of_lipschitzOnWith (p := ⊤) hΩ (hv.mono subset_closure)).eLpNorm_lt_top.ne
  have hae := ae_le_eLpNormEssSup (f := ∇ v) (μ := volume.restrict Ω)
  rw [← eLpNorm_exponent_top (TauCeti.measurable_gradient v).aestronglyMeasurable] at hae
  rw [← ae_restrict_iff' hΩ.isOpen.measurableSet]; filter_upwards [hae] with u hu
  simpa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hlt hu

private lemma integrableOn_of_lipschitzOnWith {d : ℕ} {L : ℝ≥0} {Ω : Set (Eu d)} {v : Eu d → ℝ}
    (hΩ : IsPaperDomain Ω) (hv : LipschitzOnWith L v (closure Ω)) : IntegrableOn v Ω volume :=
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  (memLp_of_lipschitzOnWith (p := 1) hΩ (hv.mono subset_closure)).integrable le_rfl

private lemma integrableOn_grad_coord {d : ℕ} {L : ℝ≥0} {Ω : Set (Eu d)} {v : Eu d → ℝ}
    (hΩ : IsPaperDomain Ω) (hv : LipschitzOnWith L v Ω) (j : Fin d) :
    IntegrableOn (fun x ↦ (∇ v x).ofLp j) Ω volume :=
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  have hg := (memLp_gradient_of_lipschitzOnWith (p := 1) hΩ hv).integrable le_rfl
  (by simpa only [innerSL_apply_apply, EuclideanSpace.inner_single_left, conj_trivial,
    one_mul] using (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).integrable_comp hg :
    Integrable _ (volume.restrict Ω))

private lemma integrable_bump_mul_sub {d : ℕ} (ρ : ContDiffBump (0 : Eu d)) {f : Eu d → ℝ}
    (hf : Continuous f) (x : Eu d) : Integrable (fun t ↦ ρ.normed volume t * f (x - t)) volume :=
  (ρ.continuous_normed.mul (hf.comp (continuous_const.sub
    continuous_id))).integrable_of_hasCompactSupport ρ.hasCompactSupport_normed.mul_right

private lemma abs_integral_bump_mul_le {d : ℕ} (ρ : ContDiffBump (0 : Eu d)) {g : Eu d → ℝ}
    {M : ℝ} (hle : ∀ t ∈ closedBall (0 : Eu d) ρ.rOut, |g t| ≤ M) :
    |∫ t, ρ.normed volume t * g t| ≤ M := by
  refine (abs_integral_le_integral_abs).trans <| (integral_mono_of_nonneg (Eventually.of_forall
    fun _ ↦ abs_nonneg _) (ρ.integrable_normed.mul_const M) (Eventually.of_forall fun t ↦
      ?_)).trans_eq (by rw [integral_mul_const, ρ.integral_normed, one_mul])
  dsimp only; rw [abs_mul, abs_of_nonneg (ρ.nonneg_normed t)]
  by_cases ht : t ∈ closedBall (0 : Eu d) ρ.rOut
  · exact mul_le_mul_of_nonneg_left (hle t ht) (ρ.nonneg_normed t)
  · have h0 : ρ.normed volume t = 0 := image_eq_zero_of_notMem_tsupport
      (by rwa [ρ.tsupport_normed_eq]); simp [h0]

private lemma tsupport_bump_sub_subset {d : ℕ} (ρ : ContDiffBump (0 : Eu d)) (z : Eu d) :
    tsupport (fun u ↦ ρ.normed volume (z - u)) ⊆ closedBall z ρ.rOut := by
  refine closure_minimal (fun u hu ↦ ?_) isClosed_closedBall; by_contra hnot
  exact hu (image_eq_zero_of_notMem_tsupport <| by
    rw [ρ.tsupport_normed_eq]; simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hnot)

private lemma lsmul_convolution_sub_const {d : ℕ} (ρ : ContDiffBump (0 : Eu d)) {u : Eu d → ℝ}
    {x : Eu d} (hu : Integrable (fun t ↦ ρ.normed volume t * u (x - t)) volume) (c : ℝ) :
    (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - c =
      ∫ t, ρ.normed volume t * (u (x - t) - c) := by
  rw [convolution_def]; simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  conv_lhs => rw [show c = ∫ t, ρ.normed volume t * c by
    rw [integral_mul_const, ρ.integral_normed, one_mul]]
  rw [← integral_sub hu (ρ.integrable_normed.mul_const c)]; simp_rw [← mul_sub]

private lemma tendsto_mollify_indicator_at_mem {d : ℕ} {L : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    {Ω : Set (Eu d)} {v : Eu d → ℝ} (hΩ : IsPaperDomain Ω)
    (hv : LipschitzOnWith L v (closure Ω)) {x : Eu d} (hx : x ∈ Ω) :
    Tendsto (fun k : ℕ ↦ (((ContDiffBump.shrinking (c := (0 : Eu d)) hδ k).normed volume) ⋆[
      ContinuousLinearMap.lsmul ℝ ℝ, volume] Ω.indicator v) x) atTop (𝓝 (v x)) := by
  let ρ : ℕ → ContDiffBump (0 : Eu d) := ContDiffBump.shrinking hδ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ.isOpen x hx
  have hr_lim : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) := ContDiffBump.tendsto_rOut_shrinking hδ
  have hbound_lim : Tendsto (fun k ↦ (L : ℝ) * (ρ k).rOut) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul hr_lim
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_lim)
  filter_upwards [hr_lim.eventually (Iio_mem_nhds hr)] with k hk
  have hconv_int : Integrable (fun t ↦ (ρ k).normed volume t * Ω.indicator v (x - t)) volume := by
    simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using (((ρ k).hasCompactSupport_normed
      |>.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) (ρ k).continuous_normed
      ((integrableOn_of_lipschitzOnWith hΩ hv).integrable_indicator
        hΩ.isOpen.measurableSet).locallyIntegrable) x).integrable
  rw [Real.norm_eq_abs, lsmul_convolution_sub_const (ρ k) hconv_int (v x)]
  refine abs_integral_bump_mul_le (ρ k) fun t ht ↦ ?_
  have ht_le := mem_closedBall_zero_iff.1 ht
  have hmem_Ω : x - t ∈ Ω := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact ht_le.trans_lt hk
  have hdist := hv.dist_le_mul (x - t) (subset_closure hmem_Ω) x (subset_closure hx)
  rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg] at hdist
  rw [Set.indicator_of_mem hmem_Ω]; exact hdist.trans (mul_le_mul_of_nonneg_left ht_le L.2)

private lemma norm_fderiv_mollify_indicator_le {d : ℕ} {L : ℝ≥0} {Ω : Set (Eu d)} {v : Eu d → ℝ}
    (hΩ : IsPaperDomain Ω) (hv : LipschitzOnWith L v (closure Ω)) (ρ : ContDiffBump (0 : Eu d))
    {z : Eu d} (hz : closedBall z ρ.rOut ⊆ Ω) :
    ‖fderiv ℝ ((ρ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        Ω.indicator v) z‖ ≤ (eLpNorm (∇ v) ⊤ (volume.restrict Ω)).toReal := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun w ↦ ?_
  let ψ : Eu d → ℝ := fun u ↦ ρ.normed volume (z - u)
  have hψ_cd : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) ψ :=
    (ρ.contDiff_normed (n := (⊤ : ℕ∞))).comp (contDiff_const.sub contDiff_id)
  have hψ_Ω : tsupport ψ ⊆ Ω := (tsupport_bump_sub_subset ρ z).trans hz
  have hψ_cpt : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall z ρ.rOut) ((subset_tsupport ψ).trans (tsupport_bump_sub_subset ρ z))
  have hv_loc : LocallyIntegrable (Ω.indicator v) volume := ((integrableOn_of_lipschitzOnWith hΩ
    hv).integrable_indicator hΩ.isOpen.measurableSet).locallyIntegrable
  have hφ_cd : ContDiff ℝ 1 (ρ.normed volume) := ρ.contDiff_normed
  have hint_w : IntegrableOn (fun u ↦ ⟪∇ v u, w⟫_ℝ) Ω volume := ((innerSL ℝ (E := Eu d)).flip
    w).integrable_comp ((memLp_gradient_of_lipschitzOnWith (p := 1) hΩ
      (hv.mono subset_closure)).integrable le_rfl)
  have h_fd : fderiv ℝ ((ρ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      Ω.indicator v) z w = ∫ u, ψ u * ⟪∇ v u, w⟫_ℝ := by
    have h1 : fderiv ℝ ((ρ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        Ω.indicator v) z w = ∫ u, (-lineDeriv ℝ ψ u w) * Ω.indicator v u := by
      rw [← convolution_flip, ρ.hasCompactSupport_normed.fderiv_convolution_right_apply
        ((ContinuousLinearMap.lsmul ℝ ℝ).flip) hv_loc hφ_cd z w, convolution_def]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      have hsub_fd : HasFDerivAt (fun y : Eu d ↦ z - y) (-ContinuousLinearMap.id ℝ (Eu d)) u :=
        ((hasFDerivAt_const z u).sub (hasFDerivAt_id u)).congr_fderiv (by simp)
      have hψ_fd := (hφ_cd.differentiable one_ne_zero (z - u)).hasFDerivAt.comp u hsub_fd
      have hpt : -lineDeriv ℝ ψ u w = fderiv ℝ (ρ.normed volume) (z - u) w := by
        rw [show ψ = ρ.normed volume ∘ (fun y ↦ z - y) from rfl,
          hψ_fd.differentiableAt.lineDeriv_eq_fderiv, hψ_fd.fderiv]; simp
      dsimp only; rw [hpt, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
        smul_eq_mul]
    have hint_w' : IntegrableOn (fun u ↦ (innerSL ℝ (∇ v u)) w) Ω volume := hint_w
    have hcompl_v : ∀ u, (-lineDeriv ℝ ψ u w) * Ω.indicator v u = -(lineDeriv ℝ ψ u w • v u) := by
      intro u; by_cases hu : u ∈ Ω; · simp [hu]
      · simp [hu, (hψ_cd.differentiable (by simp) u).lineDeriv_eq_fderiv,
          (notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hu (hψ_Ω hm)).fderiv_eq]
    have hraw := (TauCeti.hasWeakLineDerivOn_iff (integrableOn_of_lipschitzOnWith hΩ
      hv).locallyIntegrableOn hint_w'.locallyIntegrableOn).1 ((hasWeakFDerivOn_of_lipschitzOnWith
        hΩ.isOpen (hv.mono subset_closure)).hasWeakLineDerivOn w) ψ hψ_cd hψ_cpt hψ_Ω
    rw [h1, show ∫ u, (-lineDeriv ℝ ψ u w) * Ω.indicator v u = -∫ u, lineDeriv ℝ ψ u w • v u from
      by simp_rw [hcompl_v]; exact integral_neg _, hraw, neg_neg]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by simp [innerSL_apply_apply])
  rw [Real.norm_eq_abs, h_fd]
  have h1_ψ : ∫ u, ψ u = 1 := (integral_sub_left_eq_self _ volume z).trans ρ.integral_normed
  have hint_prod : Integrable (fun u ↦ ψ u * ⟪∇ v u, w⟫_ℝ) volume := by
    have hint_prod_Ω : IntegrableOn (fun u ↦ ψ u * ⟪∇ v u, w⟫_ℝ) Ω volume := hint_w.bdd_mul
      hψ_cd.continuous.aestronglyMeasurable (Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (ρ.nonneg_normed _)]
        exact ρ.normed_le_div_measure_closedBall_rIn (μ := volume) _)
    refine (hint_prod_Ω.integrable_indicator hΩ.isOpen.measurableSet).congr
      (Eventually.of_forall fun u ↦ ?_); by_cases hu : u ∈ Ω; · simp [hu]
    · simp [hu, image_eq_zero_of_notMem_tsupport fun hm ↦ hu (hψ_Ω hm)]
  refine (abs_integral_le_integral_abs).trans <| (integral_mono_ae hint_prod.abs
    ((ρ.integrable_normed.comp_sub_left z).mul_const _) ?_).trans_eq
    (by rw [integral_mul_const, h1_ψ, one_mul])
  filter_upwards [ae_norm_gradient_le_eLpNorm_top hΩ hv] with u hu
  rw [abs_mul, abs_of_nonneg (ρ.nonneg_normed _)]; by_cases huΩ : u ∈ Ω
  · exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hu huΩ) (norm_nonneg w))) (ρ.nonneg_normed _)
  · simp [ψ, image_eq_zero_of_notMem_tsupport fun hm ↦ huΩ (hψ_Ω hm)]

/-- Sharp Lipschitz bound on `closure Ω` with constant `‖∇ v‖_{L^∞(Ω)}`. -/
theorem lipschitzOnWith_eLpNorm_top_gradient {d : ℕ} {L : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsPaperDomain Ω) (hv : LipschitzOnWith L v (closure Ω)) :
    LipschitzOnWith (eLpNorm (∇ v) ⊤ (volume.restrict Ω)).toReal.toNNReal v (closure Ω) := by
  refine LipschitzOnWith.closure hv.continuousOn (LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_)
  let M_inf := (eLpNorm (∇ v) ⊤ (volume.restrict Ω)).toReal
  rw [Real.coe_toNNReal M_inf ENNReal.toReal_nonneg]
  obtain ⟨δ, hδ, hthick⟩ := (TauCeti.isCompact_segment ℝ x y).exists_thickening_subset_open
    hΩ.isOpen (hΩ.convex.segment_subset hx hy)
  let ρ : ℕ → ContDiffBump (0 : Eu d) := ContDiffBump.shrinking (half_pos hδ)
  let vk := fun k ↦ (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ω.indicator v
  have hv_loc : LocallyIntegrable (Ω.indicator v) volume := ((integrableOn_of_lipschitzOnWith hΩ
    hv).integrable_indicator hΩ.isOpen.measurableSet).locallyIntegrable
  have hvk_diff : ∀ k, ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ (vk k) z := fun k z _ ↦
    ((ρ k).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ k).contDiff_normed hv_loc).differentiable one_ne_zero z
  have hvk_fd : ∀ k, ∀ z ∈ segment ℝ x y, ‖fderiv ℝ (vk k) z‖ ≤ M_inf := fun k z hz ↦
    norm_fderiv_mollify_indicator_le hΩ hv (ρ k) fun u hu ↦ hthick <|
      Metric.ball_subset_thickening hz δ ((Metric.mem_closedBall.1 hu).trans_lt (by
        rw [ContDiffBump.rOut_shrinking]
        exact (div_le_self (half_pos hδ).le (by linarith)).trans_lt (half_lt_self hδ)))
  refine le_of_tendsto ((tendsto_mollify_indicator_at_mem (half_pos hδ) hΩ hv hx).dist
    (tendsto_mollify_indicator_at_mem (half_pos hδ) hΩ hv hy)) (Eventually.of_forall fun k ↦ ?_)
  rw [dist_comm, dist_comm x y, Real.dist_eq, dist_eq_norm]
  exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (hvk_diff k) (hvk_fd k)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

/-! ### Global `C`-semiconcave extension on `ℝ^d` -/

/-- Global `C`-semiconcave extension `v̂` from `closure Ω` to `ℝ^d` with local slope bounds. -/
theorem exists_extension_isSemiConcaveOn_univ {d : ℕ} {L : ℝ≥0} {C R : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsPaperDomain Ω) (hC : 0 ≤ C) (hv_lip : LipschitzOnWith L v (closure Ω))
    (hv_sc : TauCeti.IsSemiConcaveOn C Ω v) (hR : 0 < R) (hΩR : closure Ω ⊆ ball 0 R) :
    ∃ vhat : EuclideanSpace ℝ (Fin d) → ℝ,
      EqOn vhat v (closure Ω) ∧ TauCeti.IsSemiConcaveOn C Set.univ vhat ∧
      (∀ r > 0, LipschitzOnWith
        ((eLpNorm (∇ v) ⊤ (volume.restrict Ω)).toReal + C * (r + R)).toNNReal vhat (ball 0 r)) ∧
      ∀ x ∈ closedBall 0 (2 * R), |vhat x| ≤ (⨆ z : ↥(closure Ω), |v z.1|) +
        ((eLpNorm (∇ v) ⊤ (volume.restrict Ω)).toReal + C * (3 * R)) * (3 * R) := by
  let M_inf := (eLpNorm (∇ v) ⊤ (volume.restrict Ω)).toReal
  have hM_nn : 0 ≤ M_inf := ENNReal.toReal_nonneg
  have hv_sharp := lipschitzOnWith_eLpNorm_top_gradient hΩ hv_lip
  choose p hp_norm hp_le using fun y : ↥(closure Ω) ↦
    exists_paraboloid_bound_closure_of_isSemiConcaveOn hΩ.isOpen hv_sharp.continuousOn
      (hv_sharp.mono subset_closure) hv_sc y.1 y.2
  have hp_le_real : ∀ y : ↥(closure Ω), ‖p y‖ ≤ M_inf :=
    fun y ↦ (hp_norm y).trans_eq (Real.coe_toNNReal _ hM_nn)
  let φ : ↥(closure Ω) → Eu d → ℝ := fun y x ↦ v y.1 + ⟪p y, x - y.1⟫_ℝ + (C / 2) * ‖x - y.1‖ ^ 2
  let vhat : Eu d → ℝ := fun x ↦ ⨅ y : ↥(closure Ω), φ y x
  have : Nonempty ↥(closure Ω) := hΩ.closure_nonempty.to_subtype
  let M_v := ⨆ z : ↥(closure Ω), |v z.1|
  have hMv_bdd : BddAbove (Set.range fun z : ↥(closure Ω) ↦ |v z.1|) := by
    obtain ⟨B, hB⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hv_lip.continuousOn
    exact ⟨B, by rintro _ ⟨z, rfl⟩; simpa [Real.norm_eq_abs] using hB z.1 z.2⟩
  have hMv_le : ∀ z : ↥(closure Ω), |v z.1| ≤ M_v := fun z ↦ le_ciSup hMv_bdd z
  have hbdd_below : ∀ x : Eu d, BddBelow (Set.range fun y : ↥(closure Ω) ↦ φ y x) := fun x ↦ by
    refine ⟨-(M_v + M_inf * (‖x‖ + R)), ?_⟩; rintro _ ⟨y, rfl⟩
    have habs : |⟪p y, x - y.1⟫_ℝ| ≤ M_inf * (‖x‖ + R) := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hp_le_real y) ((norm_sub_le x y.1).trans (add_le_add_right
        (mem_ball_zero_iff.1 (hΩR y.2)).le _)) (norm_nonneg _) hM_nn)
    dsimp only [φ]; linarith [(abs_le.1 (hMv_le y)).1, (abs_le.1 habs).1,
      show 0 ≤ (C / 2) * ‖x - y.1‖ ^ 2 by positivity]
  have heq : EqOn vhat v (closure Ω) := fun x hx ↦ le_antisymm
    ((ciInf_le (hbdd_below x) ⟨x, hx⟩).trans_eq (by simp [φ])) (le_ciInf fun y ↦ hp_le y x hx)
  have hsc : TauCeti.IsSemiConcaveOn C Set.univ vhat := by
    rw [TauCeti.isSemiConcaveOn_iff_convexOn isOpen_univ convex_univ]
    have hbdd_sup : ∀ x ∈ (Set.univ : Set (Eu d)),
        BddAbove (Set.range fun y : ↥(closure Ω) ↦ (C / 2) * ‖x‖ ^ 2 - φ y x) := fun x _ ↦
      let ⟨m, hm⟩ := hbdd_below x
      ⟨(C / 2) * ‖x‖ ^ 2 - m, by rintro _ ⟨y, rfl⟩; linarith [hm ⟨y, rfl⟩]⟩
    have hsup_eq : (fun x ↦ (C / 2) * ‖x‖ ^ 2 - vhat x) =
        fun x ↦ ⨆ y : ↥(closure Ω), ((C / 2) * ‖x‖ ^ 2 - φ y x) := by
      ext x; refine le_antisymm ?_ (ciSup_le fun y ↦ sub_le_sub_left (ciInf_le (hbdd_below x) y) _)
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add']; exact le_ciInf fun y ↦ by
        rw [sub_le_iff_le_add', ← sub_le_iff_le_add]; exact le_ciSup (hbdd_sup x (mem_univ x)) y
    rw [hsup_eq]; refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ciSup_le fun y ↦ ?_⟩
    have hcomb : (a • x₁ + b • x₂) - y.1 = a • (x₁ - y.1) + b • (x₂ - y.1) := by
      calc (a • x₁ + b • x₂) - y.1 = (a • x₁ + b • x₂) - (a + b) • y.1 := by rw [hab, one_smul]
        _ = a • (x₁ - y.1) + b • (x₂ - y.1) := by module
    have haff : (C / 2) * ‖a • x₁ + b • x₂‖ ^ 2 - φ y (a • x₁ + b • x₂) =
        a * ((C / 2) * ‖x₁‖ ^ 2 - φ y x₁) + b * ((C / 2) * ‖x₂‖ ^ 2 - φ y x₂) := by
      have heq_f : ∀ x : Eu d, (C / 2) * ‖x‖ ^ 2 - φ y x = ((C / 2) * ‖y.1‖ ^ 2 - v y.1) +
          ⟪C • y.1 - p y, x - y.1⟫_ℝ := fun x ↦ by dsimp only [φ]; rw [norm_sub_sq_real x y.1,
        inner_sub_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_comm x y.1]; ring
      rw [heq_f, heq_f, heq_f, hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have h1 := congrArg (· * ((C / 2) * ‖y.1‖ ^ 2 - v y.1)) hab; rw [one_mul] at h1; linarith
    rw [haff]; simp only [smul_eq_mul]; gcongr <;> exact le_ciSup (hbdd_sup _ (mem_univ _)) y
  have hlip_cb : ∀ r ≥ 0,
      LipschitzOnWith (M_inf + C * (r + R)).toNNReal vhat (closedBall 0 r) := fun r hr ↦ by
    have hL_nn : 0 ≤ M_inf + C * (r + R) := by positivity
    have hdir : ∀ a ∈ closedBall (0 : Eu d) r, ∀ b ∈ closedBall (0 : Eu d) r,
        vhat a - vhat b ≤ (M_inf + C * (r + R)) * dist a b := fun a ha b hb ↦
      sub_le_comm.2 <| le_ciInf fun y ↦ by
        have h1 : ⟪p y, a - y.1⟫_ℝ - ⟪p y, b - y.1⟫_ℝ ≤ M_inf * dist a b := by
          rw [← inner_sub_right, sub_sub_sub_cancel_right]
          exact (le_abs_self _).trans <| (abs_real_inner_le_norm _ _).trans <|
            (mul_le_mul_of_nonneg_right (hp_le_real y) (norm_nonneg _)).trans_eq
              (by rw [dist_eq_norm])
        have hns : |‖a - y.1‖ - ‖b - y.1‖| ≤ dist a b := by
          simpa [sub_sub_sub_cancel_right, dist_eq_norm] using
            abs_norm_sub_norm_le (a - y.1) (b - y.1)
        have hna : ‖a - y.1‖ + ‖b - y.1‖ ≤ 2 * (r + R) := by
          linarith [norm_sub_le a y.1, norm_sub_le b y.1, mem_closedBall_zero_iff.1 ha,
            mem_closedBall_zero_iff.1 hb, mem_ball_zero_iff.1 (hΩR y.2)]
        have hprod : (C / 2) * (‖a - y.1‖ ^ 2 - ‖b - y.1‖ ^ 2) ≤ C * (r + R) * dist a b := by
          rw [sq_sub_sq, mul_comm (‖a - y.1‖ + _), show C * (r + R) * dist a b = (C / 2) *
            (dist a b * (2 * (r + R))) by ring]
          exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (le_abs_self _)
            (by positivity)).trans (mul_le_mul hns hna (by positivity) dist_nonneg)) (by positivity)
        have h_ci : vhat a ≤ φ y a := ciInf_le (hbdd_below a) y
        dsimp only [φ] at h_ci ⊢; linarith
    refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
    rw [Real.coe_toNNReal _ hL_nn, Real.dist_eq, abs_le]
    exact ⟨by have := hdir x₂ hx₂ x₁ hx₁; rw [dist_comm] at this; linarith, hdir x₁ hx₁ x₂ hx₂⟩
  refine ⟨vhat, heq, hsc, fun r hr ↦ (hlip_cb r hr.le).mono Metric.ball_subset_closedBall,
    fun x hx ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := hΩ.closure_nonempty
  have hlip2R := (hlip_cb (2 * R) (by positivity)).dist_le_mul x hx y₀
    (Metric.ball_subset_closedBall (ball_subset_ball (by linarith) (hΩR hy₀)))
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm,
    show 2 * R + R = 3 * R by ring] at hlip2R
  have hsub_le : |vhat x - vhat y₀| ≤ (M_inf + C * (3 * R)) * (3 * R) := hlip2R.trans <|
    mul_le_mul_of_nonneg_left ((norm_sub_le x y₀).trans (by
      linarith [mem_closedBall_zero_iff.1 hx, mem_ball_zero_iff.1 (hΩR hy₀)])) (by positivity)
  have habs := abs_add_le (vhat x - vhat y₀) (vhat y₀); simp only [sub_add_cancel] at habs
  linarith [show |vhat y₀| ≤ M_v from heq hy₀ ▸ hMv_le ⟨y₀, hy₀⟩]

/-! ### Lemma 4.1 (`lemma:BVnormSC`): `BV` gradient regularity and norm bound -/

private lemma mollify_isSemiConcaveOn_univ {d : ℕ} {C : ℝ} (ρ : ContDiffBump (0 : Eu d))
    {u : Eu d → ℝ} (hu_cont : Continuous u) (hu_sc : TauCeti.IsSemiConcaveOn C Set.univ u) :
    TauCeti.IsSemiConcaveOn C Set.univ
      ((ρ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) := by
  rw [TauCeti.isSemiConcaveOn_iff_convexOn isOpen_univ convex_univ]
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  let φ := ρ.normed volume
  have hid : ∀ y : Eu d, Integrable (fun t ↦ φ t * ((C / 2) * ‖y‖ ^ 2 - u (y - t))) volume :=
    fun y ↦ ((ρ.integrable_normed.mul_const _).sub
      (integrable_bump_mul_sub ρ hu_cont y)).congr
      (Eventually.of_forall fun _ ↦ (mul_sub _ _ _).symm)
  have heq : ∀ y : Eu d, (C / 2) * ‖y‖ ^ 2 - (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) y =
      ∫ t, φ t * ((C / 2) * ‖y‖ ^ 2 - u (y - t)) := fun y ↦ by
    rw [convolution_def]; simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_sub]
    rw [integral_sub (ρ.integrable_normed.mul_const _) (integrable_bump_mul_sub ρ hu_cont y),
      integral_mul_const, ρ.integral_normed, one_mul]
  rw [heq, heq, heq, ← integral_const_mul a, ← integral_const_mul b,
    ← integral_add ((hid x₁).const_mul a) ((hid x₂).const_mul b)]
  refine integral_mono (hid _) (((hid x₁).const_mul a).add ((hid x₂).const_mul b)) fun t ↦ ?_
  have hg := (hu_sc.convexOn_half_mul_norm_sq_sub convex_univ).2
    (mem_univ (x₁ - t)) (mem_univ (x₂ - t)) ha hb hab
  have hcomb : (a • x₁ + b • x₂) - t = a • (x₁ - t) + b • (x₂ - t) := by
    calc (a • x₁ + b • x₂) - t = (a • x₁ + b • x₂) - (a + b) • t := by rw [hab, one_smul]
      _ = a • (x₁ - t) + b • (x₂ - t) := by module
  simp only [smul_eq_mul] at hg; rw [← hcomb] at hg
  have hq : (C / 2) * ‖a • x₁ + b • x₂‖ ^ 2 - a * ((C / 2) * ‖x₁‖ ^ 2) -
      b * ((C / 2) * ‖x₂‖ ^ 2) = (C / 2) * ‖a • x₁ + b • x₂ - t‖ ^ 2 -
      a * ((C / 2) * ‖x₁ - t‖ ^ 2) - b * ((C / 2) * ‖x₂ - t‖ ^ 2) := by
    rw [norm_sub_sq_real (a • x₁ + b • x₂) t, norm_sub_sq_real x₁ t, norm_sub_sq_real x₂ t,
      inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linear_combination ((C / 2) * ‖t‖ ^ 2) * hab
  dsimp only; linarith [mul_le_mul_of_nonneg_left (show (C / 2) * ‖a • x₁ + b • x₂‖ ^ 2 -
    u (a • x₁ + b • x₂ - t) ≤ a * ((C / 2) * ‖x₁‖ ^ 2 - u (x₁ - t)) +
    b * ((C / 2) * ‖x₂‖ ^ 2 - u (x₂ - t)) by linarith) (ρ.nonneg_normed (μ := volume) t)]

private lemma fderiv_two_le_of_contDiff_isSemiConcaveOn {d : ℕ} {C : ℝ} {u : Eu d → ℝ}
    (hu_cd : ContDiff ℝ 2 u) (hu_sc : TauCeti.IsSemiConcaveOn C Set.univ u) (x p : Eu d) :
    fderiv ℝ (fderiv ℝ u) x p p ≤ C * ‖p‖ ^ 2 := by
  let h : ℝ → ℝ := fun t ↦ (C / 2) * ‖x + t • p‖ ^ 2 - u (x + t • p)
  have hu_conv := hu_sc.convexOn_half_mul_norm_sq_sub convex_univ
  have hh_conv : ConvexOn ℝ Set.univ h := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    have hcomb : x + (a * t₁ + b * t₂) • p = a • (x + t₁ • p) + b • (x + t₂ • p) := by
      calc x + (a * t₁ + b * t₂) • p = (a + b) • x + (a * t₁ + b * t₂) • p := by rw [hab, one_smul]
        _ = a • (x + t₁ • p) + b • (x + t₂ • p) := by module
    simp only [smul_eq_mul]; dsimp only [h]; rw [hcomb]
    simpa only [smul_eq_mul] using hu_conv.2 (mem_univ _) (mem_univ _) ha hb hab
  have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • p) p t :=
    fun t ↦ by simpa using ((hasDerivAt_id t).smul_const p).const_add x
  have hd1 : ∀ t : ℝ, HasDerivAt h (C * (⟪x, p⟫_ℝ + t * ‖p‖ ^ 2) -
      fderiv ℝ u (x + t • p) p) t := fun t ↦ by
    have hq : HasDerivAt (fun s : ℝ ↦ (C / 2) * ‖x + s • p‖ ^ 2)
        (C * (⟪x, p⟫_ℝ + t * ‖p‖ ^ 2)) t := (((hlin t).norm_sq).const_mul (C / 2)).congr_deriv
      (by rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring)
    exact hq.sub (((hu_cd.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t (hlin t))
  have hmono : Monotone (deriv h) := fun a b hab ↦
    (hh_conv.monotoneOn_deriv fun t _ ↦ (hd1 t).differentiableAt) (mem_univ a) (mem_univ b) hab
  have hd2 : HasDerivAt (deriv h) (C * ‖p‖ ^ 2 - fderiv ℝ (fderiv ℝ u) x p p) 0 := by
    rw [show deriv h = fun t : ℝ ↦ C * (⟪x, p⟫_ℝ + t * ‖p‖ ^ 2) - fderiv ℝ u (x + t • p) p from
      funext fun t ↦ (hd1 t).deriv]
    have hq2 : HasDerivAt (fun t : ℝ ↦ C * (⟪x, p⟫_ℝ + t * ‖p‖ ^ 2)) (C * ‖p‖ ^ 2) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (‖p‖ ^ 2)).const_add ⟪x, p⟫_ℝ).const_mul C
        |>.congr_deriv (by ring)
    have hlin0 : HasDerivAt (fun t : ℝ ↦ x + t • p) p 0 := hlin 0
    have heval0 : HasFDerivAt (⇑((ContinuousLinearMap.apply ℝ ℝ) p) ∘ fderiv ℝ u)
        ((ContinuousLinearMap.apply ℝ ℝ) p ∘SL fderiv ℝ (fderiv ℝ u) x) (x + (0 : ℝ) • p) := by
      simpa only [zero_smul, add_zero] using (ContinuousLinearMap.apply ℝ ℝ p).hasFDerivAt.comp x
        ((hu_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
    have hu2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (x + t • p) p)
        (fderiv ℝ (fderiv ℝ u) x p p) 0 := by
      simpa [Function.comp_def] using heval0.comp_hasDerivAt 0 hlin0
    exact hq2.sub hu2
  have hnn : 0 ≤ deriv (deriv h) 0 := hmono.deriv_nonneg; rw [hd2.deriv] at hnn; linarith

private lemma integral_fderiv_two_mul_cutoff_eq {d : ℕ} {u : Eu d → ℝ} (hu_cd : ContDiff ℝ 2 u)
    (κ : ContDiffBump (0 : Eu d)) (p : Eu d) :
    ∫ x, fderiv ℝ (fderiv ℝ u) x p p * κ x =
      ∫ x, u x * fderiv ℝ (fderiv ℝ (κ : Eu d → ℝ)) x p p := by
  have hκ_cd : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (κ : Eu d → ℝ) := κ.contDiff
  let κ₁ : Eu d → ℝ := fun x ↦ lineDeriv ℝ (κ : Eu d → ℝ) x p
  have hκ₁_eq : κ₁ = fun x ↦ fderiv ℝ (κ : Eu d → ℝ) x p :=
    funext fun x ↦ (hκ_cd.differentiable (by simp) x).lineDeriv_eq_fderiv
  have hκ₁_cd : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) κ₁ := hκ₁_eq ▸
    (hκ_cd.fderiv_right (m := ((⊤ : ℕ∞) : ℕ∞ω)) (by simp)).clm_apply contDiff_const
  have hκ₁_cpt : HasCompactSupport κ₁ := hκ₁_eq ▸ κ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) p
  have hu_loc : LocallyIntegrableOn u Set.univ volume :=
    (hu_cd.continuous.locallyIntegrable (μ := volume)).locallyIntegrableOn _
  have hdu_loc : LocallyIntegrableOn (fun x ↦ fderiv ℝ u x p) Set.univ volume :=
    (((hu_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const).locallyIntegrable
      (μ := volume)).locallyIntegrableOn _
  have hd2u_loc : LocallyIntegrableOn (fun x ↦ fderiv ℝ (fderiv ℝ u) x p p) Set.univ volume :=
    ((((hu_cd.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).clm_apply continuous_const).locallyIntegrable.locallyIntegrableOn _
  have hw1 : TauCeti.HasWeakLineDerivOn volume (⊤ : TopologicalSpace.Opens (Eu d))
      u (fun x ↦ fderiv ℝ u x p) p := TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hu_loc hdu_loc
    fun x _ ↦ (hu_cd.differentiable (by norm_num) x).hasFDerivAt.hasLineDerivAt p
  have hw2 : TauCeti.HasWeakLineDerivOn volume (⊤ : TopologicalSpace.Opens (Eu d))
      (fun x ↦ fderiv ℝ u x p) (fun x ↦ fderiv ℝ (fderiv ℝ u) x p p) p :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hdu_loc hd2u_loc fun x _ ↦
      (((ContinuousLinearMap.apply ℝ ℝ p).hasFDerivAt.comp x ((hu_cd.fderiv_right (m := 1)
        (by norm_num)).differentiable one_ne_zero x).hasFDerivAt).hasLineDerivAt p).congr_deriv rfl
  have hibp1 := (TauCeti.hasWeakLineDerivOn_iff hdu_loc hd2u_loc).1 hw2
    κ hκ_cd κ.hasCompactSupport (subset_univ _)
  have hibp2 := (TauCeti.hasWeakLineDerivOn_iff hu_loc hdu_loc).1 hw1
    κ₁ hκ₁_cd hκ₁_cpt (subset_univ _)
  have h1 : ∫ x, fderiv ℝ (fderiv ℝ u) x p p * κ x = ∫ x, (κ : Eu d → ℝ) x •
      fderiv ℝ (fderiv ℝ u) x p p := integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [smul_eq_mul, mul_comm])
  have h3 : ∫ x, lineDeriv ℝ κ₁ x p • u x = ∫ x, u x *
      fderiv ℝ (fderiv ℝ (κ : Eu d → ℝ)) x p p := integral_congr_ae (Eventually.of_forall fun x ↦ by
    have hfd := (ContinuousLinearMap.apply ℝ ℝ p).hasFDerivAt.comp x
      ((hκ_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
    have hdiff_κ₁ : DifferentiableAt ℝ κ₁ x := by rw [hκ₁_eq]; exact hfd.differentiableAt
    have hfd' : fderiv ℝ κ₁ x = (ContinuousLinearMap.apply ℝ ℝ p).comp
        (fderiv ℝ (fderiv ℝ (κ : Eu d → ℝ)) x) := by rw [hκ₁_eq]; exact hfd.fderiv
    dsimp only; rw [hdiff_κ₁.lineDeriv_eq_fderiv, hfd', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul, mul_comm])
  have h2 : ∫ x, lineDeriv ℝ (κ : Eu d → ℝ) x p • fderiv ℝ u x p =
      ∫ x, κ₁ x • fderiv ℝ u x p := rfl
  linarith [hibp1, hibp2, h1, h2, h3]

private lemma fderiv_two_bump_eq_zero_of_notMem {d : ℕ} {R : ℝ}
    (κ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (hκ_out : κ.rOut = 2 * R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ closedBall 0 (2 * R)) :
    fderiv ℝ (fderiv ℝ (κ : EuclideanSpace ℝ (Fin d) → ℝ)) x = 0 := by
  have hloc2 : fderiv ℝ (κ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport (κ : EuclideanSpace ℝ (Fin d) → ℝ)).isOpen_compl.mem_nhds
      fun hm ↦ hx (by rwa [κ.tsupport_eq, hκ_out] at hm)] with y hy
    exact (notMem_tsupport_iff_eventuallyEq.1 hy).fderiv_eq.trans (fderiv_const_apply 0)
  exact hloc2.fderiv_eq.trans (fderiv_const_apply 0)

private lemma continuous_fderiv_two_bump {d : ℕ}
    (κ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    Continuous (fderiv ℝ (fderiv ℝ (κ : EuclideanSpace ℝ (Fin d) → ℝ))) :=
  ((κ.contDiff : ContDiff ℝ 2 _).fderiv_right (m := 1)
    (by norm_num)).continuous_fderiv one_ne_zero

private lemma integrable_norm_fderiv_two_bump {d : ℕ} {R : ℝ}
    (κ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (hκ_out : κ.rOut = 2 * R) :
    Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ (κ : EuclideanSpace ℝ (Fin d) → ℝ)) x‖) volume :=
  (continuous_fderiv_two_bump κ).norm.integrable_of_hasCompactSupport <|
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R)) fun x hx ↦ by
      by_contra hnot; exact hx (by simp [fderiv_two_bump_eq_zero_of_notMem κ hκ_out hnot])

private lemma neg_integral_mul_fderiv_two_bump_le {d : ℕ} {R M_u : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (κ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (hκ_out : κ.rOut = 2 * R) (hM_nn : 0 ≤ M_u)
    (hMu : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R), |u x| ≤ M_u)
    (p : EuclideanSpace ℝ (Fin d)) :
    -∫ x, u x * fderiv ℝ (fderiv ℝ (κ : EuclideanSpace ℝ (Fin d) → ℝ)) x p p ≤
      ‖p‖ ^ 2 * ((∫ x, ‖fderiv ℝ (fderiv ℝ (κ : EuclideanSpace ℝ (Fin d) → ℝ)) x‖) * M_u) := by
  refine ((neg_le_abs _).trans (abs_integral_le_integral_abs (f := fun x ↦ u x *
    fderiv ℝ (fderiv ℝ (κ : EuclideanSpace ℝ (Fin d) → ℝ)) x p p))).trans <|
    (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      ((integrable_norm_fderiv_two_bump κ hκ_out).const_mul (‖p‖ ^ 2 * M_u))
      (Eventually.of_forall fun x ↦ ?_)).trans_eq (by rw [integral_const_mul]; ring)
  dsimp only; by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R)
  · let A := fderiv ℝ (fderiv ℝ (κ : EuclideanSpace ℝ (Fin d) → ℝ)) x
    have hnorm_d2 : |A p p| ≤ ‖A‖ * ‖p‖ ^ 2 := by
      rw [← Real.norm_eq_abs]; exact ((A p).le_opNorm p).trans
        ((mul_le_mul_of_nonneg_right (A.le_opNorm p) (norm_nonneg p)).trans_eq (by ring))
    rw [abs_mul]; exact (mul_le_mul (hMu x hx) hnorm_d2 (abs_nonneg _) hM_nn).trans_eq (by ring)
  · simp [fderiv_two_bump_eq_zero_of_notMem κ hκ_out hx]

private lemma setIntegral_abs_fderiv_two_le_of_cutoff {d : ℕ} {C R M_u : ℝ} {Ω : Set (Eu d)}
    {u : Eu d → ℝ} (hΩ : IsPaperDomain Ω) (hC : 0 ≤ C) (hΩR : closure Ω ⊆ ball 0 R)
    (κ : ContDiffBump (0 : Eu d)) (hκ_in : κ.rIn = R) (hκ_out : κ.rOut = 2 * R)
    (hu_cd : ContDiff ℝ 2 u) (hu_sc : TauCeti.IsSemiConcaveOn C Set.univ u) (hM_nn : 0 ≤ M_u)
    (hMu : ∀ x ∈ closedBall 0 (2 * R), |u x| ≤ M_u) (p : Eu d) :
    ∫ x in Ω, |fderiv ℝ (fderiv ℝ u) x p p| ≤
      ‖p‖ ^ 2 * ((2 * (volume Ω).toReal + ∫ x, (κ : Eu d → ℝ) x) * C +
        (∫ x, ‖fderiv ℝ (fderiv ℝ (κ : Eu d → ℝ)) x‖) * M_u) := by
  have hκ_cd : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (κ : Eu d → ℝ) := κ.contDiff
  have hd2_cont : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ u) x p p) := (((hu_cd.fderiv_right
    (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply
    continuous_const
  have hd2_le : ∀ x : Eu d, fderiv ℝ (fderiv ℝ u) x p p ≤ C * ‖p‖ ^ 2 :=
    fun x ↦ fderiv_two_le_of_contDiff_isSemiConcaveOn hu_cd hu_sc x p
  have hCp_nn : 0 ≤ C * ‖p‖ ^ 2 := mul_nonneg hC (sq_nonneg _)
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  have hint_const : IntegrableOn (fun _ : Eu d ↦ C * ‖p‖ ^ 2) Ω volume :=
    integrableOn_const (hs := hΩ.measure_lt_top.ne)
  have hint_pos_Ω : IntegrableOn (fun x ↦ C * ‖p‖ ^ 2 - fderiv ℝ (fderiv ℝ u) x p p) Ω :=
    ((continuous_const.sub hd2_cont).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  have hint_rhs : IntegrableOn (fun x ↦ C * ‖p‖ ^ 2 +
      (C * ‖p‖ ^ 2 - fderiv ℝ (fderiv ℝ u) x p p)) Ω volume := hint_const.add hint_pos_Ω
  have hsplit_Ω : ∫ x in Ω, |fderiv ℝ (fderiv ℝ u) x p p| ≤ C * ‖p‖ ^ 2 * (volume Ω).toReal +
      ∫ x in Ω, (C * ‖p‖ ^ 2 - fderiv ℝ (fderiv ℝ u) x p p) := by
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hint_rhs
      (Eventually.of_forall fun x ↦ by
        have := hd2_le x; exact abs_le.2 ⟨by linarith, by linarith⟩)).trans_eq ?_
    rw [integral_add hint_const hint_pos_Ω, setIntegral_const, smul_eq_mul, Measure.real]; ring
  have hΩ_le_E : ∫ x in Ω, (C * ‖p‖ ^ 2 - fderiv ℝ (fderiv ℝ u) x p p) ≤
      ∫ x, (C * ‖p‖ ^ 2 - fderiv ℝ (fderiv ℝ u) x p p) * κ x := by
    have heq_Ω : ∫ x in Ω, (C * ‖p‖ ^ 2 - fderiv ℝ (fderiv ℝ u) x p p) =
        ∫ x in Ω, (C * ‖p‖ ^ 2 - fderiv ℝ (fderiv ℝ u) x p p) * κ x :=
      setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
        rw [κ.one_of_mem_closedBall (hκ_in ▸ Metric.ball_subset_closedBall (hΩR (subset_closure
          hx))), mul_one]
    rw [heq_Ω]; exact setIntegral_le_integral (((continuous_const.sub hd2_cont).mul
      hκ_cd.continuous).integrable_of_hasCompactSupport κ.hasCompactSupport.mul_left)
      (Eventually.of_forall fun x ↦ mul_nonneg (sub_nonneg.2 (hd2_le x)) κ.nonneg)
  have hint_κ : Integrable (κ : Eu d → ℝ) volume :=
    hκ_cd.continuous.integrable_of_hasCompactSupport κ.hasCompactSupport
  have hint_d2u_κ : Integrable (fun x ↦ fderiv ℝ (fderiv ℝ u) x p p * κ x) volume :=
    (hd2_cont.mul hκ_cd.continuous).integrable_of_hasCompactSupport κ.hasCompactSupport.mul_left
  have hE_split : ∫ x, (C * ‖p‖ ^ 2 - fderiv ℝ (fderiv ℝ u) x p p) * κ x =
      C * ‖p‖ ^ 2 * (∫ x, (κ : Eu d → ℝ) x) -
        ∫ x, u x * fderiv ℝ (fderiv ℝ (κ : Eu d → ℝ)) x p p := by
    have hsub : (fun x ↦ (C * ‖p‖ ^ 2 - fderiv ℝ (fderiv ℝ u) x p p) * κ x) =
        fun x ↦ C * ‖p‖ ^ 2 * κ x - fderiv ℝ (fderiv ℝ u) x p p * κ x := by ext x; ring
    rw [hsub, integral_sub (hint_κ.const_mul _) hint_d2u_κ, integral_const_mul,
      integral_fderiv_two_mul_cutoff_eq hu_cd κ p]
  have hbd_tail := neg_integral_mul_fderiv_two_bump_le κ hκ_out hM_nn hMu p
  have hvol_nn : 0 ≤ C * ‖p‖ ^ 2 * (volume Ω).toReal := mul_nonneg hCp_nn ENNReal.toReal_nonneg
  exact (by linarith [hsplit_Ω, hΩ_le_E, hE_split, hbd_tail] :
    ∫ x in Ω, |fderiv ℝ (fderiv ℝ u) x p p| ≤ 2 * (C * ‖p‖ ^ 2 * (volume Ω).toReal) +
      (C * ‖p‖ ^ 2 * (∫ x, (κ : Eu d → ℝ) x) + ‖p‖ ^ 2 * ((∫ x, ‖fderiv ℝ (fderiv ℝ (κ : Eu d →
        ℝ)) x‖) * M_u))).trans_eq (by ring)

private lemma totalVariationOn_grad_coord_le_of_contDiff {d : ℕ} {B : ℝ} {Ω : Set (Eu d)}
    {u : Eu d → ℝ} (hΩ : IsPaperDomain Ω) (hu_cd : ContDiff ℝ 2 u) (hB : 0 ≤ B)
    (hhess : ∀ p : Eu d, ∫ x in Ω, |fderiv ℝ (fderiv ℝ u) x p p| ≤ ‖p‖ ^ 2 * B) (j : Fin d) :
    TauCeti.totalVariationOn volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (∇ u x).ofLp j) ≤
      ENNReal.ofReal (3 * (d : ℝ) * B) := by
  let e : Fin d → Eu d := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let g : Eu d → ℝ := fun x ↦ (∇ u x).ofLp j
  have hg_eq : g = fun x ↦ fderiv ℝ u x (e j) := funext fun x ↦ by
    dsimp only [g, e]; rw [(hu_cd.differentiable (by norm_num) x).hasGradientAt.hasFDerivAt.fderiv,
      InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right, conj_trivial,
      one_mul]
  have hg_cd : ContDiff ℝ 1 g := hg_eq ▸ (hu_cd.fderiv_right (m := 1)
    (by norm_num)).clm_apply contDiff_const
  have htv_eq : TauCeti.totalVariationOn volume ⟨Ω, hΩ.isOpen⟩ g =
      ∫⁻ x in Ω, ‖fderiv ℝ g x‖ₑ ∂volume :=
    hg_cd.locallyLipschitz.locallyLipschitzOn.totalVariationOn_eq_setLIntegral_enorm_fderiv
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  have hint_abs : ∀ p q : Eu d, IntegrableOn (fun x ↦ |fderiv ℝ (fderiv ℝ u) x p q|) Ω :=
    fun p q ↦ (((((hu_cd.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
      one_ne_zero).clm_apply continuous_const).clm_apply continuous_const).abs.continuousOn
      |>.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hint_fderiv_g : IntegrableOn (fun x ↦ ‖fderiv ℝ g x‖) Ω := ((hg_cd.continuous_fderiv
    one_ne_zero).norm.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set
    subset_closure
  have hsymm : ∀ x w₁ w₂ : Eu d, fderiv ℝ (fderiv ℝ u) x w₁ w₂ = fderiv ℝ (fderiv ℝ u) x w₂ w₁ :=
    fun x w₁ w₂ ↦ ((hu_cd.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num)).eq w₁ w₂
  have hfd_g : ∀ x w : Eu d,
      fderiv ℝ g x w = ∑ i : Fin d, w.ofLp i * fderiv ℝ (fderiv ℝ u) x (e j) (e i) := fun x w ↦ by
    have hev := (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x
      ((hu_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
    have hfd : fderiv ℝ g x w = fderiv ℝ (fderiv ℝ u) x w (e j) := by
      rw [hg_eq, show (fun y ↦ fderiv ℝ u y (e j)) = ContinuousLinearMap.apply ℝ ℝ (e j) ∘
        fderiv ℝ u from rfl, hev.fderiv]; rfl
    have hw_rep : w = ∑ i : Fin d, w.ofLp i • e i := by
      simpa only [e, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
        conj_trivial, one_mul] using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' w).symm
    rw [hfd, hsymm x w (e j)]; conv_lhs => rw [hw_rep]
    simp only [map_sum, map_smul, smul_eq_mul]
  let P : Fin d → Eu d → ℝ := fun i x ↦ (1 / 2 : ℝ) * (|fderiv ℝ (fderiv ℝ u) x (e i + e j)
    (e i + e j)| + |fderiv ℝ (fderiv ℝ u) x (e i) (e i)| + |fderiv ℝ (fderiv ℝ u) x (e j) (e j)|)
  have hpt_norm : ∀ x : Eu d, ‖fderiv ℝ g x‖ ≤ ∑ i : Fin d, P i x := fun x ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ by
      dsimp only [P]; positivity) fun w ↦ ?_
    rw [Real.norm_eq_abs, hfd_g x w]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hw_le : |w.ofLp i| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
    have hpol : fderiv ℝ (fderiv ℝ u) x (e j) (e i) = (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ u) x
        (e i + e j) (e i + e j) - fderiv ℝ (fderiv ℝ u) x (e i) (e i) -
        fderiv ℝ (fderiv ℝ u) x (e j) (e j)) := by
      simp only [map_add, add_apply, hsymm x (e i) (e j)]; ring
    have hpol_abs : |fderiv ℝ (fderiv ℝ u) x (e j) (e i)| ≤ P i x := by
      dsimp only [P]; rw [hpol, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl))
        (by norm_num)
    rw [abs_mul, mul_comm _ ‖w‖]; exact mul_le_mul hw_le hpol_abs (abs_nonneg _) (norm_nonneg w)
  have hint_le : ∫ x in Ω, ‖fderiv ℝ g x‖ ≤ 3 * (d : ℝ) * B := by
    have hterm_int : ∀ i : Fin d, IntegrableOn (P i) Ω :=
      fun i ↦ (((hint_abs _ _).add (hint_abs _ _)).add (hint_abs _ _)).const_mul _
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i)
      (Eventually.of_forall hpt_norm)).trans ?_
    rw [integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
    refine (Finset.sum_le_sum (g := fun _ ↦ 3 * B) fun i _ ↦ ?_).trans_eq
      (by simp [Finset.sum_const]; ring)
    have h12 : IntegrableOn (fun x ↦ |fderiv ℝ (fderiv ℝ u) x (e i + e j) (e i + e j)| +
        |fderiv ℝ (fderiv ℝ u) x (e i) (e i)|) Ω := (hint_abs _ _).add (hint_abs _ _)
    dsimp only [P]; rw [integral_const_mul, integral_add h12 (hint_abs _ _),
      integral_add (hint_abs _ _) (hint_abs _ _)]
    have he_norm : ∀ k : Fin d, ‖e k‖ = 1 := fun k ↦
      (PiLp.norm_single (p := 2) (fun _ : Fin d ↦ ℝ) k (1 : ℝ)).trans norm_one
    have hnorm2 : ‖e i + e j‖ ≤ 2 :=
      (norm_add_le _ _).trans (by rw [he_norm, he_norm]; norm_num)
    have h1 : ∫ x in Ω, |fderiv ℝ (fderiv ℝ u) x (e i + e j) (e i + e j)| ≤ 4 * B :=
      (hhess (e i + e j)).trans (mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (norm_nonneg _) hnorm2 2).trans_eq (by norm_num)) hB)
    linarith [show ∫ x in Ω, |fderiv ℝ (fderiv ℝ u) x (e i) (e i)| ≤ B from by
      simpa [he_norm] using hhess (e i), show ∫ x in Ω, |fderiv ℝ (fderiv ℝ u) x (e j) (e j)| ≤ B
        from by simpa [he_norm] using hhess (e j)]
  rw [htv_eq, show ∫⁻ x in Ω, ‖fderiv ℝ g x‖ₑ ∂volume = ENNReal.ofReal (∫ x in Ω, ‖fderiv ℝ g x‖)
    from ((ofReal_integral_eq_lintegral_ofReal hint_fderiv_g (Eventually.of_forall fun _ ↦
      norm_nonneg _)).trans (setLIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦
        ofReal_norm (fderiv ℝ g x))).symm]
  exact ENNReal.ofReal_le_ofReal hint_le

private lemma totalVariationOn_limit_le {d : ℕ} {C : ℝ} {L' : ℝ≥0} {Ω : Set (Eu d)}
    {vk : ℕ → Eu d → ℝ} {v : Eu d → ℝ} (hΩ : IsPaperDomain Ω) (hv_lip : LipschitzOnWith L' v Ω)
    (hv_sc : TauCeti.IsSemiConcaveOn C Ω v) (hvk_sc : ∀ k, TauCeti.IsSemiConcaveOn C Ω (vk k))
    (hvk_lip : ∀ k, LipschitzOnWith L' (vk k) Ω) (hunif : TendstoUniformlyOn vk v atTop Ω)
    {C_bd : ℝ} (hC_bd : 0 ≤ C_bd) (j : Fin d)
    (hvk_tv : ∀ k, TauCeti.totalVariationOn volume ⟨Ω, hΩ.isOpen⟩
      (fun x ↦ (∇ (vk k) x).ofLp j) ≤ ENNReal.ofReal C_bd) :
    TauCeti.totalVariationOn volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (∇ v x).ofLp j) ≤
      ENNReal.ofReal C_bd := by
  rw [TauCeti.totalVariationOn_le_iff]; intro φ _
  let ψ : Eu d → ℝ := (TestFunction.divergenceCLM φ : Eu d → ℝ)
  have hψ_cd : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) ψ := (TestFunction.divergenceCLM φ).contDiff
  have hψ_Ω : tsupport ψ ⊆ Ω := (TestFunction.divergenceCLM φ).tsupport_subset
  obtain ⟨Bψ, hBψ⟩ := (TestFunction.divergenceCLM φ).hasCompactSupport.exists_bound_of_continuous
    hψ_cd.continuous
  let Mψ := max Bψ 0; have hMψ : 0 ≤ Mψ := le_max_right _ _
  have hψ_bd : ∀ x, |ψ x| ≤ Mψ := fun x ↦ (Real.norm_eq_abs (ψ x) ▸ hBψ x).trans (le_max_left _ _)
  have h_err_lim : Tendsto (fun k ↦ Mψ * (eLpNorm (fun x ↦ ∇ (vk k) x - ∇ v x) 1
      (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.toReal_zero, mul_zero] using tendsto_const_nhds.mul
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_eLpNorm_gradient_of_tendstoUniformlyOn_isSemiConcaveOn hΩ le_rfl
          ENNReal.one_ne_top hv_sc hvk_sc hvk_lip hunif))
  have h_int_lim : Tendsto (fun k ↦ ∫ x, ψ x * (∇ (vk k) x).ofLp j) atTop
      (𝓝 (∫ x, ψ x * (∇ v x).ofLp j)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      h_err_lim)
    have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
    have heq_supp : ∀ g : Eu d → ℝ, ∫ x, ψ x * g x = ∫ x in Ω, ψ x * g x := fun g ↦
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp
        [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψ_Ω hm)]).symm
    have hi_coord : ∀ {u : Eu d → ℝ}, LipschitzOnWith L' u Ω → IntegrableOn (fun x ↦ ψ x *
        (∇ u x).ofLp j) Ω := fun {u} hu ↦ (integrableOn_grad_coord hΩ hu j).bdd_mul
      hψ_cd.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ Real.norm_eq_abs (ψ x) ▸ hψ_bd x)
    have hdiff_i : Integrable (fun x ↦ ∇ (vk k) x - ∇ v x) (volume.restrict Ω) :=
      ((memLp_gradient_of_lipschitzOnWith (p := 1) hΩ (hvk_lip k)).sub
        (memLp_gradient_of_lipschitzOnWith (p := 1) hΩ hv_lip)).integrable le_rfl
    have hdiff_int : IntegrableOn (fun x ↦ ‖∇ (vk k) x - ∇ v x‖) Ω := hdiff_i.norm
    have hsub_eq : (∫ x, ψ x * (∇ (vk k) x).ofLp j) - ∫ x, ψ x * (∇ v x).ofLp j =
        ∫ x in Ω, ψ x * ((∇ (vk k) x).ofLp j - (∇ v x).ofLp j) := by
      rw [heq_supp, heq_supp, ← integral_sub (hi_coord (hvk_lip k)) (hi_coord hv_lip)]
      exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ (mul_sub _ _ _).symm
    have h_l1 : ∫ x in Ω, ‖∇ (vk k) x - ∇ v x‖ = (eLpNorm (fun x ↦ ∇ (vk k) x - ∇ v x) 1
        (volume.restrict Ω)).toReal := by
      have hm : AEStronglyMeasurable (fun x ↦ ∇ (vk k) x - ∇ v x) (volume.restrict Ω) :=
        ((TauCeti.measurable_gradient (vk k)).sub
          (TauCeti.measurable_gradient v)).aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_eNorm hm, ← ofReal_integral_norm_eq_lintegral_eNorm hdiff_i,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    rw [Real.norm_eq_abs, hsub_eq, ← h_l1, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans <| integral_mono_of_nonneg (Eventually.of_forall
      fun _ ↦ abs_nonneg _) (hdiff_int.const_mul Mψ) (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [abs_mul]
    have hc_le : |(∇ (vk k) x).ofLp j - (∇ v x).ofLp j| ≤ ‖∇ (vk k) x - ∇ v x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (∇ (vk k) x - ∇ v x) j
    exact mul_le_mul (hψ_bd x) hc_le (abs_nonneg _) hMψ
  refine ENNReal.ofReal_le_ofReal (le_of_tendsto h_int_lim (Eventually.of_forall fun k ↦ ?_))
  have htv := (TauCeti.totalVariationOn_le_iff.1 (hvk_tv k)) φ ‹_›
  exact (le_total 0 _).elim (fun _ ↦ (ENNReal.ofReal_le_ofReal_iff hC_bd).1 htv)
    (fun h ↦ h.trans hC_bd)

/-- Lemma 4.1 (`lemma:BVnormSC`, `(4.7)`): for an admissible domain `Ω`, `∇ v ∈ BV(Ω)^d` with
`∑ j, (‖(∇ v)_j‖_{L^1} + |D (∇ v)_j|(Ω)) ≤ K * (‖∇ v‖_{L^∞(Ω)} + C + ‖v‖_{C(closure Ω)})`. -/
theorem memBV_grad_and_bound_of_isSemiConcaveOn {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) :
    ∃ K > 0, ∀ {L : ℝ≥0} {C : ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ},
      0 ≤ C → LipschitzOnWith L v (closure Ω) → TauCeti.IsSemiConcaveOn C Ω v →
      (∀ j : Fin d, TauCeti.MemBV volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (∇ v x).ofLp j)) ∧
      (∑ j : Fin d, ((∫ x in Ω, |(∇ v x).ofLp j|) +
        (TauCeti.totalVariationOn volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (∇ v x).ofLp j)).toReal)) ≤
        K * ((eLpNorm (∇ v) ⊤ (volume.restrict Ω)).toReal + C + ⨆ x : ↥(closure Ω), |v x.1|) := by
  by_cases hd : d = 0
  · subst hd; refine ⟨1, one_pos, fun {L} {C} {v} hC _ _ ↦ ⟨fun j ↦ Fin.elim0 j, ?_⟩⟩
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, one_mul] using
      add_nonneg (add_nonneg ENNReal.toReal_nonneg hC) (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
  obtain ⟨R₀, hR₀⟩ := hΩ.isCompact_closure.isBounded.subset_closedBall (0 : Eu d)
  let R : ℝ := max R₀ 0 + 1; have hR : 0 < R := by positivity
  have hΩR : closure Ω ⊆ ball (0 : Eu d) R := fun x hx ↦ mem_ball_zero_iff.2
    (by linarith [mem_closedBall_zero_iff.1 (hR₀ hx), le_max_left R₀ 0])
  let κ : ContDiffBump (0 : Eu d) := ⟨R, 2 * R, hR, by linarith⟩
  let Iκ : ℝ := ∫ x, (κ : Eu d → ℝ) x; let Cκ : ℝ := ∫ x, ‖fderiv ℝ (fderiv ℝ (κ : Eu d → ℝ)) x‖
  have hIκ_nn : 0 ≤ Iκ := integral_nonneg fun x ↦ by rw [Pi.zero_apply]; exact κ.nonneg
  have hCκ_nn : 0 ≤ Cκ := integral_nonneg fun x ↦ by rw [Pi.zero_apply]; exact norm_nonneg _
  let K_tv_C := 3 * (d : ℝ) * (2 * (volume Ω).toReal + Iκ + 36 * R ^ 2 * Cκ)
  let K_tv_M := 3 * (d : ℝ) * (6 * R * Cκ); let K_tv_v := 3 * (d : ℝ) * Cκ
  let K_tv := max K_tv_C (max K_tv_M K_tv_v)
  have hK_tv_nn : 0 ≤ K_tv := le_max_of_le_right (le_max_of_le_right (by positivity))
  let K : ℝ := 1 + (d : ℝ) * (volume Ω).toReal + (d : ℝ) * K_tv
  refine ⟨K, by positivity, fun {L} {C} {v} hC hv_lip hv_sc ↦ ?_⟩
  let M_inf := (eLpNorm (∇ v) ⊤ (volume.restrict Ω)).toReal; let M_v := ⨆ x : ↥(closure Ω), |v x.1|
  have hM_nn : 0 ≤ M_inf := ENNReal.toReal_nonneg
  have hMv_nn : 0 ≤ M_v := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  obtain ⟨vhat, hvhat_eq, hvhat_sc, hvhat_lip, hvhat_bd⟩ := exists_extension_isSemiConcaveOn_univ
    hΩ hC hv_lip hv_sc (by positivity : 0 < 2 * R) (hΩR.trans (ball_subset_ball (by linarith)))
  have hvhat_cont : Continuous vhat := continuous_iff_continuousAt.2 fun x ↦
    ((hvhat_lip (‖x‖ + 1) (by positivity)).continuousOn.continuousWithinAt (mem_ball_zero_iff.2
      (by linarith))).continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith)))
  let δm : ℝ := min 1 R; have hδm : 0 < δm := lt_min zero_lt_one hR
  let ρ : ℕ → ContDiffBump (0 : Eu d) := ContDiffBump.shrinking hδm
  let vk : ℕ → Eu d → ℝ := fun k ↦ (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] vhat
  have hrOut_le_R : ∀ k, (ρ k).rOut ≤ R := fun k ↦ (ContDiffBump.rOut_shrinking hδm k).le.trans
    ((div_le_self hδm.le (by linarith)).trans (min_le_right 1 R))
  have hvk_cd : ∀ k, ContDiff ℝ 2 (vk k) := fun k ↦ (ρ k).hasCompactSupport_normed
    |>.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((ρ k).contDiff_normed (n := (2 : ℕ∞))) hvhat_cont.locallyIntegrable
  have hvk_sc : ∀ k, TauCeti.IsSemiConcaveOn C Set.univ (vk k) :=
    fun k ↦ mollify_isSemiConcaveOn_univ (ρ k) hvhat_cont hvhat_sc
  let L_cb : ℝ := M_inf + C * (4 * R); have hL_cb_nn : 0 ≤ L_cb := by positivity
  have hvhat_lip2R : ∀ x ∈ ball (0 : Eu d) (2 * R), ∀ y ∈ ball (0 : Eu d) (2 * R),
      |vhat x - vhat y| ≤ L_cb * ‖x - y‖ := fun x hx y hy ↦ by
    have hdl := (hvhat_lip (2 * R) (by positivity)).dist_le_mul x hx y hy
    rwa [show (eLpNorm (∇ v) ⊤ (volume.restrict Ω)).toReal + C * (2 * R + 2 * R) = L_cb by
      dsimp only [L_cb, M_inf]; ring, Real.coe_toNNReal _ hL_cb_nn, Real.dist_eq,
      dist_eq_norm] at hdl
  have hball2R : ∀ k, ∀ z ∈ Ω, ∀ t ∈ closedBall (0 : Eu d) (ρ k).rOut, z - t ∈ ball 0 (2 * R) :=
    fun k z hz t ht ↦ mem_ball_zero_iff.2 ((norm_sub_le z t).trans_lt (by
      have := (mem_closedBall_zero_iff.1 ht).trans (hrOut_le_R k)
      linarith [mem_ball_zero_iff.1 (hΩR (subset_closure hz))]))
  have hvk_lip_Ω : ∀ k, LipschitzOnWith L_cb.toNNReal (vk k) Ω := fun k ↦
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      dsimp only [vk]; rw [Real.coe_toNNReal _ hL_cb_nn, Real.dist_eq, convolution_def,
        convolution_def]; simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_sub (integrable_bump_mul_sub (ρ k) hvhat_cont x)
        (integrable_bump_mul_sub (ρ k) hvhat_cont y)]; simp_rw [← mul_sub]
      refine abs_integral_bump_mul_le (ρ k) fun t ht ↦ ?_
      have hdl := hvhat_lip2R (x - t) (hball2R k x hx t ht) (y - t) (hball2R k y hy t ht)
      rwa [show (x - t) - (y - t) = x - y by abel, ← dist_eq_norm] at hdl
  have hunif : TendstoUniformlyOn vk v atTop Ω := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [(ContDiffBump.tendsto_rOut_shrinking hδm).eventually
      (Iio_mem_nhds (show 0 < ε / (L_cb + 1) by positivity))] with k hk x hx
    dsimp only [vk]; rw [dist_comm, Real.dist_eq, ← hvhat_eq (subset_closure hx),
      lsmul_convolution_sub_const (ρ k) (integrable_bump_mul_sub (ρ k) hvhat_cont x) (vhat x)]
    calc |∫ t, (ρ k).normed volume t * (vhat (x - t) - vhat x)| ≤ L_cb * (ρ k).rOut := by
          refine abs_integral_bump_mul_le (ρ k) fun t ht ↦ ?_
          have hdl := hvhat_lip2R (x - t) (hball2R k x hx t ht) x
            (ball_subset_ball (by linarith) (hΩR (subset_closure hx)))
          rw [sub_sub_cancel_left, norm_neg] at hdl
          exact hdl.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 ht) hL_cb_nn)
      _ < (L_cb + 1) * (ε / (L_cb + 1)) :=
        (mul_le_mul_of_nonneg_right (by linarith) (ρ k).rOut_pos.le).trans_lt
          (mul_lt_mul_of_pos_left hk (by positivity))
      _ = ε := mul_div_cancel₀ _ (by positivity)
  let M_u : ℝ := M_v + 6 * R * M_inf + 36 * R ^ 2 * C; have hMu_nn : 0 ≤ M_u := by positivity
  have hvk_bd : ∀ k, ∀ x ∈ closedBall (0 : Eu d) (2 * R), |vk k x| ≤ M_u := fun k x hx ↦ by
    dsimp only [vk]; rw [convolution_def]; simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine abs_integral_bump_mul_le (ρ k) fun t ht ↦ ?_
    have htR := (mem_closedBall_zero_iff.1 ht).trans (hrOut_le_R k)
    exact (hvhat_bd (x - t) (mem_closedBall_zero_iff.2 ((norm_sub_le x t).trans
      (by linarith [mem_closedBall_zero_iff.1 hx])))).trans_eq (by
      dsimp only [M_u, M_v, M_inf]; ring)
  let B : ℝ := (2 * (volume Ω).toReal + Iκ) * C + Cκ * M_u
  have hB_nn : 0 ≤ B := add_nonneg (mul_nonneg (by positivity) hC) (mul_nonneg hCκ_nn hMu_nn)
  have hB_le : 3 * (d : ℝ) * B ≤ K_tv * (M_inf + C + M_v) := by
    rw [show 3 * (d : ℝ) * B = K_tv_C * C + K_tv_M * M_inf + K_tv_v * M_v by
      simp only [B, M_u, K_tv_C, K_tv_M, K_tv_v]; ring]
    nlinarith [le_max_left K_tv_C (max K_tv_M K_tv_v), (le_max_left K_tv_M K_tv_v).trans
      (le_max_right K_tv_C _), (le_max_right K_tv_M K_tv_v).trans (le_max_right K_tv_C _)]
  have hC_bd_nn : 0 ≤ K_tv * (M_inf + C + M_v) := mul_nonneg hK_tv_nn (by positivity)
  have htv_v : ∀ j : Fin d, TauCeti.totalVariationOn volume ⟨Ω, hΩ.isOpen⟩
      (fun x ↦ (∇ v x).ofLp j) ≤ ENNReal.ofReal (K_tv * (M_inf + C + M_v)) := fun j ↦
    totalVariationOn_limit_le hΩ ((hv_lip.mono subset_closure).weaken (le_max_left L L_cb.toNNReal))
      hv_sc (fun k ↦ (hvk_sc k).subset (subset_univ _))
      (fun k ↦ (hvk_lip_Ω k).weaken (le_max_right L L_cb.toNNReal)) hunif hC_bd_nn j fun k ↦
      (totalVariationOn_grad_coord_le_of_contDiff hΩ (hvk_cd k) hB_nn (fun p ↦
        setIntegral_abs_fderiv_two_le_of_cutoff hΩ hC hΩR κ rfl rfl (hvk_cd k) (hvk_sc k) hMu_nn
          (hvk_bd k) p) j).trans (ENNReal.ofReal_le_ofReal hB_le)
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  have hint_coord : ∀ j : Fin d, IntegrableOn (fun x ↦ (∇ v x).ofLp j) Ω volume :=
    fun j ↦ integrableOn_grad_coord hΩ (hv_lip.mono subset_closure) j
  refine ⟨fun j ↦ (TauCeti.memBV_iff).2 ⟨hint_coord j, (htv_v j).trans_lt ENNReal.ofReal_lt_top⟩,
    ?_⟩
  have hl1_coord : ∀ j : Fin d, ∫ x in Ω, |(∇ v x).ofLp j| ≤ (volume Ω).toReal * M_inf := fun j ↦ by
    have hconst_int : IntegrableOn (fun _ : Eu d ↦ M_inf) Ω volume :=
      integrableOn_const (hs := hΩ.measure_lt_top.ne)
    refine (integral_mono_ae (hint_coord j).abs hconst_int ?_).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, Measure.real])
    filter_upwards [ae_restrict_iff' hΩ.isOpen.measurableSet |>.2
      (ae_norm_gradient_le_eLpNorm_top hΩ hv_lip)] with x hx
    exact (Real.norm_eq_abs ((∇ v x).ofLp j) ▸ PiLp.norm_apply_le (∇ v x) j).trans hx
  calc ∑ j : Fin d, ((∫ x in Ω, |(∇ v x).ofLp j|) +
          (TauCeti.totalVariationOn volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (∇ v x).ofLp j)).toReal)
      ≤ ∑ _j : Fin d, ((volume Ω).toReal * M_inf + K_tv * (M_inf + C + M_v)) := Finset.sum_le_sum
        fun j _ ↦ add_le_add (hl1_coord j) (ENNReal.toReal_le_of_le_ofReal hC_bd_nn (htv_v j))
    _ = (d : ℝ) * ((volume Ω).toReal * M_inf + K_tv * (M_inf + C + M_v)) := by
        simp [Finset.sum_const]; ring
    _ ≤ K * (M_inf + C + M_v) := by
        simp only [K]; linarith [mul_le_mul_of_nonneg_left (show M_inf ≤ M_inf + C + M_v by
          linarith) (show 0 ≤ (d : ℝ) * (volume Ω).toReal by positivity),
          show 0 ≤ M_inf + C + M_v by positivity]

/-! ### Unit-quadratic and shift-invariant corollaries -/

/-- Unit-quadratic (`IsSemiConcaveUnitOn`) variant of `memBV_grad_and_bound_of_isSemiConcaveOn`. -/
theorem memBV_grad_and_bound_of_isSemiConcaveUnitOn {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) :
    ∃ K > 0, ∀ {L : ℝ≥0} {C : ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ},
      0 ≤ C → LipschitzOnWith L v (closure Ω) → IsSemiConcaveUnitOn C Ω v →
      (∀ j : Fin d, TauCeti.MemBV volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (∇ v x).ofLp j)) ∧
      (∑ j : Fin d, ((∫ x in Ω, |(∇ v x).ofLp j|) +
        (TauCeti.totalVariationOn volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (∇ v x).ofLp j)).toReal)) ≤
        K * ((eLpNorm (∇ v) ⊤ (volume.restrict Ω)).toReal + C + ⨆ x : ↥(closure Ω), |v x.1|) := by
  obtain ⟨K₁, hK₁, hbound⟩ := memBV_grad_and_bound_of_isSemiConcaveOn hΩ
  refine ⟨2 * K₁, by positivity, fun {L} {C} {v} hC hv_lip hv_unit ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := hbound (by positivity : 0 ≤ 2 * C) hv_lip
    ((isSemiConcaveUnitOn_iff_isSemiConcaveOn hΩ.isOpen hΩ.convex).1 hv_unit)
  have h1 : (eLpNorm (∇ v) ⊤ (volume.restrict Ω)).toReal + 2 * C + ⨆ x : ↥(closure Ω), |v x.1| ≤
      2 * ((eLpNorm (∇ v) ⊤ (volume.restrict Ω)).toReal + C + ⨆ x : ↥(closure Ω), |v x.1|) := by
    linarith [ENNReal.toReal_nonneg (a := eLpNorm (∇ v) ⊤ (volume.restrict Ω)),
      Real.iSup_nonneg fun x : ↥(closure Ω) ↦ abs_nonneg (v x.1)]
  exact ⟨hmem, hle.trans ((mul_le_mul_of_nonneg_left h1 hK₁.le).trans_eq (by ring))⟩

/-- Shift-invariant Lemma 4.1 eliminating `‖v‖_{C(closure Ω)}` via centering at `x₀ ∈ Ω`. -/
theorem memBV_grad_and_bound_shift_of_isSemiConcaveOn {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) :
    ∃ K > 0, ∀ {L : ℝ≥0} {C : ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ},
      0 ≤ C → LipschitzOnWith L v (closure Ω) → TauCeti.IsSemiConcaveOn C Ω v →
      (∀ j : Fin d, TauCeti.MemBV volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (∇ v x).ofLp j)) ∧
      (∑ j : Fin d, ((∫ x in Ω, |(∇ v x).ofLp j|) +
        (TauCeti.totalVariationOn volume ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (∇ v x).ofLp j)).toReal)) ≤
        K * ((eLpNorm (∇ v) ⊤ (volume.restrict Ω)).toReal + C) := by
  obtain ⟨K₁, hK₁, hbound⟩ := memBV_grad_and_bound_of_isSemiConcaveOn hΩ
  let x₀ := hΩ.nonempty.some
  obtain ⟨R, hR⟩ := hΩ.isCompact_closure.isBounded.subset_closedBall x₀
  let D : ℝ := max R 0; have hD : 0 ≤ D := le_max_right _ _
  refine ⟨K₁ * (1 + D), by positivity, fun {L} {C} {v} hC hv_lip hv_sc ↦ ?_⟩
  let w : Eu d → ℝ := fun x ↦ v x - v x₀
  have hgrad_w : ∇ w = ∇ v := funext fun x ↦ ext_inner_right ℝ fun y ↦ by
    rw [inner_gradient_left, inner_gradient_left, fderiv_sub_const]
  have hw_sc : TauCeti.IsSemiConcaveOn C Ω w := by
    simpa only [w, sub_eq_add_neg, add_comm (-v x₀)] using hv_sc.const_add (-v x₀)
  obtain ⟨hmem_w, hle_w⟩ := hbound hC (LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    simpa [w, Real.dist_eq] using hv_lip.dist_le_mul x hx y hy) hw_sc
  let M_inf := (eLpNorm (∇ v) ⊤ (volume.restrict Ω)).toReal
  have hsup_w : ⨆ x : ↥(closure Ω), |w x.1| ≤ M_inf * D := by
    have : Nonempty ↥(closure Ω) := hΩ.closure_nonempty.to_subtype; refine ciSup_le fun x ↦ ?_
    have hd := (lipschitzOnWith_eLpNorm_top_gradient hΩ hv_lip).dist_le_mul x.1 x.2 x₀
      (subset_closure hΩ.nonempty.some_mem)
    rw [Real.coe_toNNReal M_inf ENNReal.toReal_nonneg, Real.dist_eq] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left ((Metric.mem_closedBall.1 (hR x.2)).trans
      (le_max_left R 0)) ENNReal.toReal_nonneg)
  have hle_v : ∑ j : Fin d, ((∫ x in Ω, |(∇ v x).ofLp j|) + (TauCeti.totalVariationOn volume
      ⟨Ω, hΩ.isOpen⟩ (fun x ↦ (∇ v x).ofLp j)).toReal) ≤
      K₁ * (M_inf + C + ⨆ x : ↥(closure Ω), |w x.1|) := by
    dsimp only [M_inf]; simpa [hgrad_w] using hle_w
  have h1 : K₁ * (M_inf + C + ⨆ x : ↥(closure Ω), |w x.1|) ≤ K₁ * (M_inf + C + M_inf * D) :=
    mul_le_mul_of_nonneg_left (by linarith [hsup_w]) hK₁.le
  exact ⟨fun j ↦ by simpa [hgrad_w] using hmem_w j,
    hle_v.trans (h1.trans (by nlinarith [hK₁.le, mul_nonneg hC hD]))⟩

end Papers.arxiv_2602_07770
