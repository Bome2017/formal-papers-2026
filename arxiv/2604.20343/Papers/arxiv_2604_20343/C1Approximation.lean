module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Luo, "New inequalities for eigenvalues
   of the Dirichlet Laplacian on the hyperbolic space", arXiv:2604.20343,
   https://arxiv.org/abs/2604.20343. Original paper copyright (c) 2026 Yong Luo, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.DirichletBuckling
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# $C^1_c(\Omega)$ Approximation and Canonical Embedding into `SobolevH10`

Establishes support vanishing outside `Ω` for functions in `TauCeti.Manifold.SobolevH10 I Ω`,
together with smooth compactly supported $H^1_0(\Omega)$ approximation and canonical embedding
`ofC1Compact` of compactly supported $C^1$ functions in `Ω`.

## Main declarations

* `toLp_ae_eq_zero_of_notMem`: every element of `SobolevH10 I Ω` vanishes almost everywhere
  outside `Ω`.
* `exists_smoothCompactSupport_approx_c1`: $H^1_0(\Omega)$ approximation of any $C^1_c(\Omega)$
  function by `SmoothCompactSupport I Ω`.
* `ofC1Compact`, `toLp_ofC1Compact_ae_eq`, `dirichletForm_ofC1Compact_self`,
  `dirichletForm_ofC1Compact_ofC1Compact`, `dirichletForm_ofC1Compact_smoothCompact`: canonical
  inclusion of $C^1_c(\Omega)$ into `SobolevH10 I Ω` with exact value and Dirichlet pairings.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace Papers.arxiv_2604_20343

/-! ### Section 1: Support Vanishing and $C^1_c(\Omega)$ Approximation in `SobolevH10` -/

section C1Approximation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- For every `w : SobolevH10 I Ω`, `toLp w` vanishes almost everywhere outside `Ω`. -/
theorem toLp_ae_eq_zero_of_notMem [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Ω : Opens M} (w : SobolevH10 I Ω) :
    ∀ᵐ x ∂riemannianVolume I M, x ∉ (Ω : Set M) → SobolevH10.toLp w x = 0 := by
  let R : SobolevH10 I Ω →L[ℝ]
      Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)ᶜ) :=
    (LpToLpRestrictCLM M ℝ ℝ (riemannianVolume I M) 2 (Ω : Set M)ᶜ).comp SobolevH10.toLp
  have hR_zero : R w = 0 := by
    induction w using SobolevH10.induction_on with
    | hp => exact isClosed_eq R.continuous continuous_const
    | h u =>
      apply Lp.ext
      have hsub := LpToLpRestrictCLM_coeFn ℝ (Ω : Set M)ᶜ (SobolevH10.toLp
        (SobolevH10.ofSmoothCompact u))
      have hae : SobolevH10.toLp (SobolevH10.ofSmoothCompact u) =ᵐ[(riemannianVolume I M).restrict
          (Ω : Set M)ᶜ] (u : M → ℝ) :=
        ae_restrict_of_ae (SobolevH10.toLp_ofSmoothCompact_ae_eq u)
      have h0 : ((u : M → ℝ)) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)ᶜ] (0 : M → ℝ) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.isClosed_compl.measurableSet]
        exact Eventually.of_forall fun x hx ↦ u.eq_zero_of_notMem hx
      exact (hsub.trans (hae.trans h0)).trans (Lp.coeFn_zero _ _ _).symm
  have hae := LpToLpRestrictCLM_coeFn ℝ (Ω : Set M)ᶜ (SobolevH10.toLp w)
  have hz : (R w : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)ᶜ] (0 : M → ℝ) := by
    rw [hR_zero]; exact Lp.coeFn_zero _ _ _
  have hcomb : ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M)ᶜ, SobolevH10.toLp w x = 0 := by
    filter_upwards [hae, hz] with x h1 h2; exact h1.symm.trans h2
  exact (ae_restrict_iff' Ω.isOpen.isClosed_compl.measurableSet).mp hcomb

private lemma hasCompactSupport_norm_sq_mgradient [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {f : M → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x ↦ ‖mgradient I f x‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq] using hf.inner_mgradient (I := I) (mgradient I f)

private lemma hasCompactSupport_norm_mgradient [T2Space M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {f : M → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x ↦ ‖mgradient I f x‖) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact fun _ hx ↦ by
    by_contra hnot
    exact hx (by simp [mgradient_eq_zero_of_notMem_tsupport I hnot])

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma approx_c1_chart_piece {Ω : Opens M} {p : M} {W : Set M} (hW : IsOpen W)
    (hW_sub : W ⊆ (extChartAt I p).source ∩ (Ω : Set M))
    (hW_grad : ∀ y ∈ W, ∀ f : M → ℝ,
      DifferentiableAt ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y) →
      ‖mgradient I f y‖ ≤ 2 *
        ‖(fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p y) ∘L
          (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p :
          TangentSpace I p →L[ℝ] ℝ)‖)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h) (hh_supp : HasCompactSupport h)
    (hh_sub : tsupport h ⊆ W) :
    ∃ w : ℕ → SmoothCompactSupport I Ω,
      Tendsto (fun n ↦ ∫ x, (w n x - h x) ^ 2 ∂riemannianVolume I M) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ x, ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2 ∂riemannianVolume I M)
        atTop (𝓝 0) := by
  classical
  let e := extChartAt I p
  let φ : E → ℝ := fun y ↦ if y ∈ e.target then h (e.symm y) else 0
  have hts_sub_e : tsupport h ⊆ e.source := hh_sub.trans fun x hx ↦ (hW_sub hx).1
  have hK_comp : IsCompact (e '' tsupport h) :=
    hh_supp.isCompact.image_of_continuousOn ((continuousOn_extChartAt p).mono hts_sub_e)
  let V : Set E := e.target ∩ (e.symm ⁻¹' W)
  have hV_open : IsOpen V :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hW
  have hK_sub_V : e '' tsupport h ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨e.map_source (hts_sub_e hx), by
      simpa only [mem_preimage, e.left_inv (hts_sub_e hx)] using hh_sub hx⟩
  have hφ_tsupp : tsupport φ ⊆ e '' tsupport h := by
    refine closure_minimal (fun y hy ↦ ?_) hK_comp.isClosed
    by_contra hnot
    refine hy ?_
    by_cases hyt : y ∈ e.target
    · have hnotin : e.symm y ∉ tsupport h := fun hs ↦ hnot ⟨e.symm y, hs, e.right_inv hyt⟩
      simp [φ, hyt, image_eq_zero_of_notMem_tsupport hnotin]
    · simp [φ, hyt]
  have hφ_supp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact hK_comp (subset_closure.trans hφ_tsupp)
  have hφ_cd : ContDiff ℝ (1 : ℕ∞) φ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyt : y ∈ e.target
    · have hon : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ((1 : ℕ∞) : ℕ∞ω) (h ∘ e.symm) e.target :=
        (hh.of_le le_rfl).comp_contMDiffOn
          ((contMDiffOn_extChartAt_symm (n := ∞) p).of_le (by simp))
      have hcd_on : ContDiffOn ℝ (1 : ℕ∞) (h ∘ e.symm) e.target :=
        contMDiffOn_iff_contDiffOn.mp hon
      have hev : φ =ᶠ[𝓝 y] h ∘ e.symm :=
        Filter.eventually_of_mem ((isOpen_extChartAt_target p).mem_nhds hyt) fun z hz ↦ by
          simp [φ, show z ∈ e.target from hz]
      exact (hcd_on.contDiffAt ((isOpen_extChartAt_target p).mem_nhds hyt)).congr_of_eventuallyEq
        hev
    · have hynot : y ∉ tsupport φ := fun hy ↦ hyt (hK_sub_V (hφ_tsupp hy)).1
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hynot)
  obtain ⟨ψ, L, hL_comp, hL_sub, hψ_spec, hlim⟩ :=
    hφ_cd.exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv hφ_supp hV_open
      (hφ_tsupp.trans hK_sub_V)
  have hL_sub_t : L ⊆ e.target := hL_sub.trans Set.inter_subset_left
  let K' : Set M := e.symm '' L
  have hK'_comp : IsCompact K' :=
    hL_comp.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hL_sub_t)
  have hK'_sub_W : K' ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hL_sub hy).2
  let wf : ℕ → M → ℝ := fun n x ↦ if x ∈ e.source then ψ n (e x) else 0
  have hw_tsupp : ∀ n, tsupport (wf n) ⊆ K' := fun n ↦ by
    refine closure_minimal (fun x hx ↦ ?_) hK'_comp.isClosed
    by_contra hnot
    refine hx ?_
    by_cases hxs : x ∈ e.source
    · have hy : e x ∉ L := fun hL ↦ hnot ⟨e x, hL, e.left_inv hxs⟩
      simp [wf, hxs, image_eq_zero_of_notMem_tsupport fun h ↦ hy ((hψ_spec n).2 h)]
    · simp [wf, hxs]
  have hw_supp : ∀ n, HasCompactSupport (wf n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact hK'_comp (subset_closure.trans (hw_tsupp n))
  have hw_cd : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (wf n) := fun n x ↦ by
    by_cases hxs : x ∈ e.source
    · have hev : wf n =ᶠ[𝓝 x] (ψ n) ∘ e :=
        Filter.eventually_of_mem ((isOpen_extChartAt_source p).mem_nhds hxs) fun z hz ↦ by
          simp [wf, show z ∈ e.source from hz]
      have hcd_e : ContMDiffAt I 𝓘(ℝ, E) ∞ e x :=
        (contMDiffOn_extChartAt (x := p)).contMDiffAt
          (by rw [← extChartAt_source I p]; exact (isOpen_extChartAt_source p).mem_nhds hxs)
      exact (((hψ_spec n).1.contMDiff.of_le (by simp)).contMDiffAt.comp x
        hcd_e).congr_of_eventuallyEq hev
    · have hxnot : x ∉ tsupport (wf n) :=
        fun hx ↦ hxs (hW_sub (hK'_sub_W (hw_tsupp n hx))).1
      exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hxnot)
  let w : ℕ → SmoothCompactSupport I Ω := fun n ↦
    SmoothCompactSupport.mk ⟨wf n, hw_cd n⟩ (hw_supp n)
      ((hw_tsupp n).trans (hK'_sub_W.trans fun _ hx ↦ (hW_sub hx).2))
  have hw_coe : ∀ n, ((w n : SmoothCompactSupport I Ω) : M → ℝ) = wf n := fun n ↦
    SmoothCompactSupport.coe_mk _ _ _
  let Cset : Set M := K' ∪ tsupport h
  have hC_comp : IsCompact Cset := hK'_comp.union hh_supp.isCompact
  have hC_sub_W : Cset ⊆ W := Set.union_subset hK'_sub_W hh_sub
  have hC_meas : MeasurableSet Cset := hC_comp.isClosed.measurableSet
  have hvol_lt : riemannianVolume I M Cset < ⊤ := hC_comp.measure_lt_top
  let C_op : ℝ :=
    2 * ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p‖
  have hC_op_nonneg : 0 ≤ C_op := by positivity
  have hbound_diff : ∀ n (x : M), x ∉ Cset →
      w n x - h x = 0 ∧ mgradient I (fun y ↦ w n y - h y) x = 0 := fun n x hx ↦ by
    have hx1 : x ∉ tsupport (w n : M → ℝ) := fun hm ↦ by
      rw [hw_coe n] at hm; exact hx (Or.inl (hw_tsupp n hm))
    have hx2 : x ∉ tsupport h := fun hm ↦ hx (Or.inr hm)
    have h1 : (w n : M → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx1
    have h2 : h =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx2
    have hsub : (fun y ↦ w n y - h y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [h1, h2] with y hy1 hy2; simp [hy1, hy2]
    refine ⟨sub_eq_zero.mpr (by rw [h1.eq_of_nhds, h2.eq_of_nhds]), ?_⟩
    rw [mgradient_eq_zero_iff]
    exact hsub.mvfderiv_eq.trans mvfderiv_zero
  have hbound_val : ∀ n (x : M), x ∈ Cset → w n x - h x = ψ n (e x) - φ (e x) := fun n x hx ↦ by
    have hxs : x ∈ e.source := (hW_sub (hC_sub_W hx)).1
    have hyt : e x ∈ e.target := e.map_source hxs
    rw [show w n x = wf n x from congrFun (hw_coe n) x]
    simp [wf, φ, hxs, hyt, e.left_inv hxs]
  have hbound_grad : ∀ n (x : M), x ∈ Cset →
      ‖mgradient I (fun y ↦ w n y - h y) x‖ ≤
        C_op * ‖iteratedFDeriv ℝ 1 (ψ n) (e x) - iteratedFDeriv ℝ 1 φ (e x)‖ := fun n x hx ↦ by
    have hxW : x ∈ W := hC_sub_W hx
    have hxs : x ∈ e.source := (hW_sub hxW).1
    have hyt : e x ∈ e.target := e.map_source hxs
    have hev : (fun y ↦ w n y - h y) ∘ e.symm =ᶠ[𝓝 (e x)] fun z ↦ ψ n z - φ z := by
      filter_upwards [(isOpen_extChartAt_target p).mem_nhds hyt] with z hz
      have hzs : e.symm z ∈ e.source := e.map_target hz
      simp only [Function.comp_apply, show w n (e.symm z) = wf n (e.symm z) from
        congrFun (hw_coe n) (e.symm z)]
      simp [wf, φ, hzs, show z ∈ e.target from hz, e.right_inv hz]
    have hdiff_sub : DifferentiableAt ℝ (fun z ↦ ψ n z - φ z) (e x) :=
      ((hψ_spec n).1.contDiffAt.differentiableAt (by simp)).sub
        (hφ_cd.contDiffAt.differentiableAt (by simp))
    have hdiff : DifferentiableAt ℝ ((fun y ↦ w n y - h y) ∘ e.symm) (e x) :=
      hdiff_sub.congr_of_eventuallyEq hev
    have h1 := hW_grad x hxW (fun y ↦ w n y - h y) hdiff
    have h2 : ‖(fderiv ℝ ((fun y ↦ w n y - h y) ∘ e.symm) (e x) ∘L
          (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p :
          TangentSpace I p →L[ℝ] ℝ)‖ ≤
        ‖fderiv ℝ ((fun y ↦ w n y - h y) ∘ e.symm) (e x)‖ *
          ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have h3 : fderiv ℝ ((fun y ↦ w n y - h y) ∘ e.symm) (e x) =
        fderiv ℝ (fun z ↦ ψ n z - φ z) (e x) := hev.fderiv_eq
    have h4 : ‖fderiv ℝ (fun z ↦ ψ n z - φ z) (e x)‖ =
        ‖iteratedFDeriv ℝ 1 (ψ n) (e x) - iteratedFDeriv ℝ 1 φ (e x)‖ := by
      change ‖fderiv ℝ (ψ n - φ) (e x)‖ = _
      rw [← norm_iteratedFDeriv_one,
        iteratedFDeriv_sub_apply
          ((hψ_spec n).1.of_le (by simp : ((1 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt
          (hφ_cd.of_le (by simp : ((1 : ℕ) : ℕ∞ω) ≤ (1 : ℕ∞))).contDiffAt]
    calc ‖mgradient I (fun y ↦ w n y - h y) x‖
        ≤ 2 * (‖fderiv ℝ ((fun y ↦ w n y - h y) ∘ e.symm) (e x)‖ *
            ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
      _ = C_op * ‖iteratedFDeriv ℝ 1 (ψ n) (e x) - iteratedFDeriv ℝ 1 φ (e x)‖ := by
          rw [h3, h4]; dsimp only [C_op]; ring
  refine ⟨w, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let V0 : ℝ := (riemannianVolume I M Cset).toReal + 1
    have hV0_pos : 0 < V0 := by positivity
    let δ : ℝ := Real.sqrt (ε / V0)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hε hV0_pos)
    obtain ⟨N, hN⟩ :=
      (Metric.tendstoUniformly_iff.mp (hlim 0 (by simp)) δ hδ_pos).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hcont : Continuous (fun x ↦ (w n x - h x) ^ 2) :=
      ((w n).continuous.sub hh.continuous).pow 2
    have hsupp : HasCompactSupport (fun x ↦ (w n x - h x) ^ 2) :=
      HasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2)
        ((w n).hasCompactSupport.sub hh_supp) (zero_pow two_ne_zero)
    have hint1 : Integrable (fun x ↦ (w n x - h x) ^ 2) (riemannianVolume I M) :=
      hcont.integrable_of_hasCompactSupport hsupp
    have hint2 : Integrable (Cset.indicator fun _ ↦ δ ^ 2) (riemannianVolume I M) :=
      (integrableOn_const hvol_lt.ne).integrable_indicator hC_meas
    have hle_pt : ∀ x, (w n x - h x) ^ 2 ≤ Cset.indicator (fun _ ↦ δ ^ 2) x := fun x ↦ by
      by_cases hx : x ∈ Cset
      · rw [indicator_of_mem hx, hbound_val n x hx]
        have hlt : ‖iteratedFDeriv ℝ 0 (ψ n - φ) (e x)‖ < δ := by
          rw [iteratedFDeriv_sub_apply
            ((hψ_spec n).1.of_le (by simp : ((0 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt
            (hφ_cd.of_le (by simp : ((0 : ℕ) : ℕ∞ω) ≤ (1 : ℕ∞))).contDiffAt]
          simpa only [dist_eq_norm, norm_sub_rev] using hN n hn (e x)
        rw [norm_iteratedFDeriv_zero] at hlt
        change ‖ψ n (e x) - φ (e x)‖ < δ at hlt
        rw [Real.norm_eq_abs] at hlt
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
      · rw [indicator_of_notMem hx, (hbound_diff n x hx).1, zero_pow two_ne_zero]
    have hint_le := integral_mono hint1 hint2 hle_pt
    rw [integral_indicator hC_meas, setIntegral_const, smul_eq_mul, Measure.real] at hint_le
    calc ∫ x, (w n x - h x) ^ 2 ∂riemannianVolume I M
        ≤ (riemannianVolume I M Cset).toReal * δ ^ 2 := hint_le
      _ = (riemannianVolume I M Cset).toReal * (ε / V0) := by
          rw [Real.sq_sqrt (div_pos hε hV0_pos).le]
      _ < V0 * (ε / V0) := by
          gcongr; linarith
      _ = ε := mul_div_cancel₀ ε hV0_pos.ne'
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let V0 : ℝ := (C_op + 1) ^ 2 * ((riemannianVolume I M Cset).toReal + 1)
    have hV0_pos : 0 < V0 := by positivity
    let δ : ℝ := Real.sqrt (ε / V0)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hε hV0_pos)
    obtain ⟨N, hN⟩ :=
      (Metric.tendstoUniformly_iff.mp (hlim 1 (by simp)) δ hδ_pos).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hsub_c1 : ContMDiff I 𝓘(ℝ) 1 (fun y ↦ w n y - h y) :=
      ((w n).contMDiff.of_le (by simp)).sub hh
    have hcont : Continuous (fun x ↦ ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2) :=
      continuous_norm_sq_mgradient hsub_c1
    have hsupp : HasCompactSupport (fun x ↦ ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2) := by
      refine HasCompactSupport.of_support_subset_isCompact hC_comp fun x hx ↦ ?_
      by_contra hxC
      exact hx (by simp [(hbound_diff n x hxC).2])
    have hint1 : Integrable (fun x ↦ ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2)
        (riemannianVolume I M) := hcont.integrable_of_hasCompactSupport hsupp
    have hint2 : Integrable (Cset.indicator fun _ ↦ (C_op * δ) ^ 2) (riemannianVolume I M) :=
      (integrableOn_const hvol_lt.ne).integrable_indicator hC_meas
    have hle_pt : ∀ x, ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2 ≤
        Cset.indicator (fun _ ↦ (C_op * δ) ^ 2) x := fun x ↦ by
      by_cases hx : x ∈ Cset
      · rw [indicator_of_mem hx]
        have hlt : ‖iteratedFDeriv ℝ 1 (ψ n) (e x) - iteratedFDeriv ℝ 1 φ (e x)‖ < δ := by
          simpa only [dist_eq_norm, norm_sub_rev] using hN n hn (e x)
        have hle := (hbound_grad n x hx).trans (mul_le_mul_of_nonneg_left hlt.le hC_op_nonneg)
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      · rw [indicator_of_notMem hx, (hbound_diff n x hx).2, norm_zero, zero_pow two_ne_zero]
    have hint_le := integral_mono hint1 hint2 hle_pt
    rw [integral_indicator hC_meas, setIntegral_const, smul_eq_mul, Measure.real] at hint_le
    have hmul_le : (riemannianVolume I M Cset).toReal * (C_op * δ) ^ 2 ≤
        (riemannianVolume I M Cset).toReal * ((C_op + 1) ^ 2 * (ε / V0)) := by
      rw [mul_pow, Real.sq_sqrt (div_pos hε hV0_pos).le]
      gcongr
      linarith
    have hpos_r : 0 < (C_op + 1) ^ 2 * (ε / V0) := by positivity
    calc ∫ x, ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2 ∂riemannianVolume I M
        ≤ (riemannianVolume I M Cset).toReal * (C_op * δ) ^ 2 := hint_le
      _ ≤ (riemannianVolume I M Cset).toReal * ((C_op + 1) ^ 2 * (ε / V0)) := hmul_le
      _ < ((riemannianVolume I M Cset).toReal + 1) * ((C_op + 1) ^ 2 * (ε / V0)) :=
          mul_lt_mul_of_pos_right (lt_add_one _) hpos_r
      _ = V0 * (ε / V0) := by dsimp only [V0]; ring
      _ = ε := mul_div_cancel₀ ε hV0_pos.ne'

/-- Smooth compactly supported $H^1_0(\Omega)$ approximation of any compactly supported $C^1$
function `h` with `tsupport h ⊆ Ω`. -/
theorem exists_smoothCompactSupport_approx_c1 {Ω : Opens M} {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ) 1 h) (hh_supp : HasCompactSupport h)
    (hh_sub : tsupport h ⊆ (Ω : Set M)) :
    ∃ w : ℕ → SmoothCompactSupport I Ω,
      Tendsto (fun n ↦ ∫ x, (w n x - h x) ^ 2 ∂riemannianVolume I M) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ x, ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2 ∂riemannianVolume I M)
        atTop (𝓝 0) := by
  classical
  have hnb : ∀ p : (tsupport h : Set M), ∃ W : Set M, IsOpen W ∧ (p : M) ∈ W ∧
      W ⊆ (extChartAt I (p : M)).source ∩ (Ω : Set M) ∧
      ∀ y ∈ W, ∀ f : M → ℝ,
        DifferentiableAt ℝ (f ∘ (extChartAt I (p : M)).symm) (extChartAt I (p : M) y) →
        ‖mgradient I f y‖ ≤ 2 *
          ‖(fderiv ℝ (f ∘ (extChartAt I (p : M)).symm) (extChartAt I (p : M) y) ∘L
            (trivializationAt E (TangentSpace I) (p : M)).continuousLinearMapAt ℝ (p : M) :
            TangentSpace I (p : M) →L[ℝ] ℝ)‖ := fun p ↦ by
    have hev :=
      eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm (I := I) (p : M)
        (r := 2) one_lt_two
    have hnhds : {y : M | ∀ f : M → ℝ,
        DifferentiableAt ℝ (f ∘ (extChartAt I (p : M)).symm) (extChartAt I (p : M) y) →
        ‖mgradient I f y‖ ≤ 2 *
          ‖(fderiv ℝ (f ∘ (extChartAt I (p : M)).symm) (extChartAt I (p : M) y) ∘L
            (trivializationAt E (TangentSpace I) (p : M)).continuousLinearMapAt ℝ (p : M) :
            TangentSpace I (p : M) →L[ℝ] ℝ)‖} ∈ 𝓝 (p : M) := hev
    have hmem : {y : M | ∀ f : M → ℝ,
        DifferentiableAt ℝ (f ∘ (extChartAt I (p : M)).symm) (extChartAt I (p : M) y) →
        ‖mgradient I f y‖ ≤ 2 *
          ‖(fderiv ℝ (f ∘ (extChartAt I (p : M)).symm) (extChartAt I (p : M) y) ∘L
            (trivializationAt E (TangentSpace I) (p : M)).continuousLinearMapAt ℝ (p : M) :
            TangentSpace I (p : M) →L[ℝ] ℝ)‖} ∩
        ((extChartAt I (p : M)).source ∩ (Ω : Set M)) ∈ 𝓝 (p : M) :=
      Filter.inter_mem hnhds (Filter.inter_mem
        ((isOpen_extChartAt_source (p : M)).mem_nhds (mem_extChartAt_source (p : M)))
        (Ω.isOpen.mem_nhds (hh_sub p.2)))
    obtain ⟨W, hW_sub, hW_open, hpW⟩ := mem_nhds_iff.mp hmem
    exact ⟨W, hW_open, hpW, hW_sub.trans Set.inter_subset_right,
      fun y hy ↦ (hW_sub hy).1⟩
  choose U hU_open hpU hU_sub hU_grad using hnb
  have hcov : tsupport h ⊆ ⋃ p : (tsupport h : Set M), U p := fun x hx ↦
    mem_iUnion_of_mem ⟨x, hx⟩ (hpU ⟨x, hx⟩)
  obtain ⟨ρ, hρ⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate I (isClosed_tsupport h) U hU_open hcov
  have hfin := ρ.toPartitionOfUnity.locallyFinite_tsupport.finite_nonempty_inter_compact hh_supp
  set s : Finset (tsupport h : Set M) := hfin.toFinset
  have hpiece : ∀ p : (tsupport h : Set M), ∃ wp : ℕ → SmoothCompactSupport I Ω,
      Tendsto (fun n ↦ ∫ x, (wp n x - ρ p x * h x) ^ 2 ∂riemannianVolume I M) atTop (𝓝 0) ∧
      Tendsto (fun n ↦
          ∫ x, ‖mgradient I (fun y ↦ wp n y - ρ p y * h y) x‖ ^ 2 ∂riemannianVolume I M)
        atTop (𝓝 0) := fun p ↦ by
    have hcd_p : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ ρ p x * h x) :=
      ((ρ p).contMDiff.of_le (by simp)).mul hh
    have hsupp_p : HasCompactSupport (fun x ↦ ρ p x * h x) :=
      hh_supp.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right
    have hsub_p : tsupport (fun x ↦ ρ p x * h x) ⊆ U p :=
      tsupport_mul_subset_left.trans (hρ p)
    exact approx_c1_chart_piece (hU_open p) (hU_sub p) (hU_grad p) hcd_p hsupp_p hsub_p
  choose wp hwp_L2 hwp_H1 using hpiece
  let w : ℕ → SmoothCompactSupport I Ω := fun n ↦ ∑ p ∈ s, wp p n
  have hsum_h : ∀ x : M, ∑ p ∈ s, ρ p x * h x = h x := fun x ↦ by
    by_cases hx : x ∈ tsupport h
    · have hs_sub : ρ.finsupport x ⊆ s := fun p hp ↦ by
        rw [SmoothPartitionOfUnity.mem_finsupport, Function.mem_support] at hp
        exact hfin.mem_toFinset.mpr ⟨x, subset_tsupport (ρ p) hp, hx⟩
      rw [← Finset.sum_mul, ρ.sum_finsupport' x hx hs_sub, one_mul]
    · have hx0 : h x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hx0]
  have hdiff_eq : ∀ n (x : M), w n x - h x = ∑ p ∈ s, (wp p n x - ρ p x * h x) := fun n x ↦ by
    change (∑ p ∈ s, wp p n : SmoothCompactSupport I Ω) x - h x = _
    have hcoe : ((∑ p ∈ s, wp p n : SmoothCompactSupport I Ω) : M → ℝ) x =
        ∑ p ∈ s, wp p n x := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, SmoothCompactSupport.coe_add, Pi.add_apply, ih,
          Finset.sum_insert ha]
    rw [hcoe, Finset.sum_sub_distrib, hsum_h x]
  refine ⟨w, ?_, ?_⟩
  · have h_tend : Tendsto (fun n ↦ (s.card : ℝ) *
        ∑ p ∈ s, ∫ x, (wp p n x - ρ p x * h x) ^ 2 ∂riemannianVolume I M) atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum s fun p _ ↦ hwp_L2 p).const_mul (s.card : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_tend
      (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    have hint_p : ∀ p ∈ s, Integrable (fun x ↦ (wp p n x - ρ p x * h x) ^ 2)
        (riemannianVolume I M) := fun p _ ↦ by
      have hc : Continuous (fun x ↦ (wp p n x - ρ p x * h x) ^ 2) :=
        ((wp p n).continuous.sub ((ρ p).contMDiff.continuous.mul hh.continuous)).pow 2
      have hsp : HasCompactSupport (fun x ↦ (wp p n x - ρ p x * h x) ^ 2) :=
        HasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2)
          ((wp p n).hasCompactSupport.sub
            (hh_supp.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right))
          (zero_pow two_ne_zero)
      exact hc.integrable_of_hasCompactSupport hsp
    have hint_w : Integrable (fun x ↦ (w n x - h x) ^ 2) (riemannianVolume I M) :=
      (((w n).continuous.sub hh.continuous).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2)
          ((w n).hasCompactSupport.sub hh_supp) (zero_pow two_ne_zero))
    have hint_sum : Integrable (fun x ↦ (s.card : ℝ) * ∑ p ∈ s, (wp p n x - ρ p x * h x) ^ 2)
        (riemannianVolume I M) :=
      (integrable_finsetSum s hint_p).const_mul _
    calc ∫ x, (w n x - h x) ^ 2 ∂riemannianVolume I M
        ≤ ∫ x, (s.card : ℝ) * ∑ p ∈ s, (wp p n x - ρ p x * h x) ^ 2 ∂riemannianVolume I M := by
          refine integral_mono hint_w hint_sum fun x ↦ ?_
          rw [hdiff_eq n x]
          exact sq_sum_le_card_mul_sum_sq
      _ = (s.card : ℝ) * ∑ p ∈ s, ∫ x, (wp p n x - ρ p x * h x) ^ 2 ∂riemannianVolume I M := by
          rw [integral_const_mul, integral_finsetSum s hint_p]
  · have h_tend : Tendsto (fun n ↦ (s.card : ℝ) *
        ∑ p ∈ s, ∫ x, ‖mgradient I (fun y ↦ wp p n y - ρ p y * h y) x‖ ^ 2
          ∂riemannianVolume I M) atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum s fun p _ ↦ hwp_H1 p).const_mul (s.card : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_tend
      (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    have hint_p : ∀ p ∈ s, Integrable (fun x ↦
        ‖mgradient I (fun y ↦ wp p n y - ρ p y * h y) x‖ ^ 2) (riemannianVolume I M) := fun p _ ↦ by
      have hc1 : ContMDiff I 𝓘(ℝ) 1 (fun y ↦ wp p n y - ρ p y * h y) :=
        ((wp p n).contMDiff.of_le (by simp)).sub (((ρ p).contMDiff.of_le (by simp)).mul hh)
      exact (continuous_norm_sq_mgradient hc1).integrable_of_hasCompactSupport
        (hasCompactSupport_norm_sq_mgradient (I := I) ((wp p n).hasCompactSupport.sub
          (hh_supp.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right)))
    have hint_w : Integrable (fun x ↦ ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2)
        (riemannianVolume I M) := by
      have hc1 : ContMDiff I 𝓘(ℝ) 1 (fun y ↦ w n y - h y) :=
        ((w n).contMDiff.of_le (by simp)).sub hh
      exact (continuous_norm_sq_mgradient hc1).integrable_of_hasCompactSupport
        (hasCompactSupport_norm_sq_mgradient (I := I) ((w n).hasCompactSupport.sub hh_supp))
    have hint_sum : Integrable (fun x ↦ (s.card : ℝ) *
        ∑ p ∈ s, ‖mgradient I (fun y ↦ wp p n y - ρ p y * h y) x‖ ^ 2) (riemannianVolume I M) :=
      (integrable_finsetSum s hint_p).const_mul _
    have hgrad_sum : ∀ x, mgradient I (fun y ↦ w n y - h y) x =
        ∑ p ∈ s, mgradient I (fun y ↦ wp p n y - ρ p y * h y) x := fun x ↦ by
      let f : ↥(tsupport h) → M → ℝ := fun p y ↦ wp p n y - ρ p y * h y
      have hfun : (fun y ↦ w n y - h y) = ∑ p ∈ s, f p := by
        ext y; simp [f, hdiff_eq n y]
      have hmd : ∀ p, MDifferentiable I 𝓘(ℝ) (f p) := fun p ↦
        (((wp p n).contMDiff.of_le (by simp)).sub
          (((ρ p).contMDiff.of_le (by simp)).mul hh)).mdifferentiable one_ne_zero
      have hsum_gen : ∀ t : Finset ↥(tsupport h),
          mgradient I (∑ p ∈ t, f p) x = ∑ p ∈ t, mgradient I (f p) x := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, mgradient_add (hmd a)
            (fun y ↦ MDifferentiableAt.sum fun p _ ↦ hmd p y), Pi.add_apply, ih]
      exact hfun ▸ hsum_gen s
    calc ∫ x, ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2 ∂riemannianVolume I M
        ≤ ∫ x, (s.card : ℝ) *
            ∑ p ∈ s, ‖mgradient I (fun y ↦ wp p n y - ρ p y * h y) x‖ ^ 2
              ∂riemannianVolume I M := by
          refine integral_mono hint_w hint_sum fun x ↦ ?_
          rw [hgrad_sum x]
          calc ‖∑ p ∈ s, mgradient I (fun y ↦ wp p n y - ρ p y * h y) x‖ ^ 2
              ≤ (∑ p ∈ s, ‖mgradient I (fun y ↦ wp p n y - ρ p y * h y) x‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
            _ ≤ (s.card : ℝ) *
                ∑ p ∈ s, ‖mgradient I (fun y ↦ wp p n y - ρ p y * h y) x‖ ^ 2 :=
                sq_sum_le_card_mul_sum_sq
      _ = (s.card : ℝ) *
            ∑ p ∈ s, ∫ x, ‖mgradient I (fun y ↦ wp p n y - ρ p y * h y) x‖ ^ 2
              ∂riemannianVolume I M := by
          rw [integral_const_mul, integral_finsetSum s hint_p]

private lemma exists_sobolevH10_of_c1Compact {Ω : Opens M} {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ) 1 h) (hh_supp : HasCompactSupport h)
    (hh_sub : tsupport h ⊆ (Ω : Set M)) :
    ∃ v : SobolevH10 I Ω,
      SobolevH10.toLp v =ᵐ[riemannianVolume I M] h ∧
      SobolevH10.dirichletForm v v = ∫ x, ‖mgradient I h x‖ ^ 2 ∂riemannianVolume I M := by
  obtain ⟨w, hw_L2, hw_H1⟩ := exists_smoothCompactSupport_approx_c1 hh hh_supp hh_sub
  have hcauchy : CauchySeq (fun n ↦ SobolevH10.ofSmoothCompact (w n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N1, hN1⟩ :=
      Metric.tendsto_atTop.mp hw_L2 (ε ^ 2 / 8) (by positivity)
    obtain ⟨N2, hN2⟩ :=
      Metric.tendsto_atTop.mp hw_H1 (ε ^ 2 / 8) (by positivity)
    refine ⟨max N1 N2, fun m hm n hn ↦ ?_⟩
    have hm1 := hN1 m (le_trans (le_max_left N1 N2) hm)
    have hn1 := hN1 n (le_trans (le_max_left N1 N2) hn)
    have hm2 := hN2 m (le_trans (le_max_right N1 N2) hm)
    have hn2 := hN2 n (le_trans (le_max_right N1 N2) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      at hm1 hn1 hm2 hn2
    rw [dist_eq_norm, ← map_sub, ← sq_lt_sq₀ (norm_nonneg _) hε.le,
      SobolevH10.norm_ofSmoothCompact_sq, massBilinForm_apply, dirichletBilinForm_apply]
    have hint_diff : ∀ k : ℕ, Integrable (fun x ↦ (w k x - h x) ^ 2) (riemannianVolume I M) :=
      fun k ↦ ((w k).continuous.sub hh.continuous).pow 2 |>.integrable_of_hasCompactSupport
        (HasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2)
          ((w k).hasCompactSupport.sub hh_supp) (zero_pow two_ne_zero))
    have hint_gdiff : ∀ k : ℕ, Integrable (fun x ↦ ‖mgradient I (fun y ↦ w k y - h y) x‖ ^ 2)
        (riemannianVolume I M) := fun k ↦ by
      have hc1 : ContMDiff I 𝓘(ℝ) 1 (fun y ↦ w k y - h y) :=
        ((w k).contMDiff.of_le (by simp)).sub hh
      exact (continuous_norm_sq_mgradient hc1).integrable_of_hasCompactSupport
        (hasCompactSupport_norm_sq_mgradient (I := I) ((w k).hasCompactSupport.sub hh_supp))
    have hmass_le : ∫ x, (w m - w n) x * (w m - w n) x ∂riemannianVolume I M ≤
        2 * ∫ x, (w m x - h x) ^ 2 ∂riemannianVolume I M +
          2 * ∫ x, (w n x - h x) ^ 2 ∂riemannianVolume I M := by
      have hint_lhs : Integrable (fun x ↦ (w m - w n) x * (w m - w n) x) (riemannianVolume I M) :=
        ((w m - w n).continuous.mul (w m - w n).continuous).integrable_of_hasCompactSupport
          (w m - w n).hasCompactSupport.mul_right
      have hint_rhs := ((hint_diff m).const_mul 2).add ((hint_diff n).const_mul 2)
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hint_diff m).const_mul 2)
        ((hint_diff n).const_mul 2)]
      refine integral_mono hint_lhs hint_rhs fun x ↦ ?_
      change (w m x - w n x) * (w m x - w n x) ≤ 2 * (w m x - h x) ^ 2 + 2 * (w n x - h x) ^ 2
      have hsq : 0 ≤ ((w m x - h x) + (w n x - h x)) ^ 2 := sq_nonneg _
      nlinarith
    have hdir_le : ∫ x, ⟪mgradient I ((w m - w n : SmoothCompactSupport I Ω) : M → ℝ) x,
          mgradient I ((w m - w n : SmoothCompactSupport I Ω) : M → ℝ) x⟫_ℝ ∂riemannianVolume I M ≤
        2 * ∫ x, ‖mgradient I (fun y ↦ w m y - h y) x‖ ^ 2 ∂riemannianVolume I M +
          2 * ∫ x, ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2 ∂riemannianVolume I M := by
      have hint_lhs : Integrable (fun x ↦
          ⟪mgradient I ((w m - w n : SmoothCompactSupport I Ω) : M → ℝ) x,
            mgradient I ((w m - w n : SmoothCompactSupport I Ω) : M → ℝ) x⟫_ℝ)
          (riemannianVolume I M) := by
        simpa only [real_inner_self_eq_norm_sq] using
          (continuous_norm_sq_mgradient ((w m - w n).contMDiff.of_le (by simp))
            ).integrable_of_hasCompactSupport
              (hasCompactSupport_norm_sq_mgradient (I := I) (w m - w n).hasCompactSupport)
      have hint_rhs := ((hint_gdiff m).const_mul 2).add ((hint_gdiff n).const_mul 2)
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hint_gdiff m).const_mul 2)
        ((hint_gdiff n).const_mul 2)]
      refine integral_mono hint_lhs hint_rhs fun x ↦ ?_
      rw [real_inner_self_eq_norm_sq]
      have hsub_grad : mgradient I ((w m - w n : SmoothCompactSupport I Ω) : M → ℝ) x =
          mgradient I (fun y ↦ w m y - h y) x - mgradient I (fun y ↦ w n y - h y) x := by
        have hm_md : MDifferentiable I 𝓘(ℝ) (fun y ↦ w m y - h y) :=
          (((w m).contMDiff.of_le (by simp)).sub hh).mdifferentiable one_ne_zero
        have hn_md : MDifferentiable I 𝓘(ℝ) (fun y ↦ w n y - h y) :=
          (((w n).contMDiff.of_le (by simp)).sub hh).mdifferentiable one_ne_zero
        have hfun : ((w m - w n : SmoothCompactSupport I Ω) : M → ℝ) =
            (fun y ↦ w m y - h y) + -(fun y ↦ w n y - h y) := by
          ext y; simp [SmoothCompactSupport.coe_sub]
        rw [hfun, mgradient_add hm_md hn_md.neg]
        simp [Pi.add_apply, mgradient_neg, sub_eq_add_neg]
      rw [hsub_grad, norm_sub_sq_real]
      nlinarith [sq_nonneg ‖mgradient I (fun y ↦ w m y - h y) x +
          mgradient I (fun y ↦ w n y - h y) x‖,
        norm_add_sq_real (mgradient I (fun y ↦ w m y - h y) x)
          (mgradient I (fun y ↦ w n y - h y) x)]
    linarith
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨v, ?_, ?_⟩
  · have h_mem : MemLp h 2 (riemannianVolume I M) :=
      hh.continuous.memLp_of_hasCompactSupport hh_supp
    have ht1 : Tendsto (fun n ↦ SobolevH10.toLp (SobolevH10.ofSmoothCompact (w n))) atTop
        (𝓝 (SobolevH10.toLp v)) := (SobolevH10.toLp.continuous.tendsto v).comp hv
    have ht2 : Tendsto (fun n ↦ SobolevH10.toLp (SobolevH10.ofSmoothCompact (w n))) atTop
        (𝓝 (h_mem.toLp h)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw_L2 (ε ^ 2) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hlt := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hlt
      have hint_eq : ‖SobolevH10.toLp (SobolevH10.ofSmoothCompact (w n)) - h_mem.toLp h‖ ^ 2 =
          ∫ x, (w n x - h x) ^ 2 ∂riemannianVolume I M := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (SobolevH10.toLp (SobolevH10.ofSmoothCompact (w n)))
          (h_mem.toLp h), SobolevH10.toLp_ofSmoothCompact_ae_eq (w n), h_mem.coeFn_toLp]
          with x hsub hw hh'
        rw [hsub, Pi.sub_apply, hw, hh', RCLike.inner_apply, conj_trivial, sq]
      rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, hint_eq]
      exact hlt
    rw [tendsto_nhds_unique ht1 ht2]
    exact h_mem.coeFn_toLp
  · have ht1 : Tendsto (fun n ↦ SobolevH10.dirichletForm (SobolevH10.ofSmoothCompact (w n))
        (SobolevH10.ofSmoothCompact (w n))) atTop (𝓝 (SobolevH10.dirichletForm v v)) := by
      have hcont : Continuous (fun z : SobolevH10 I Ω ↦ SobolevH10.dirichletForm z z) := by
        fun_prop
      exact (hcont.tendsto v).comp hv
    have hg_supp : HasCompactSupport (fun x ↦ ‖mgradient I h x‖) :=
      hasCompactSupport_norm_mgradient (I := I) hh_supp
    have hg_mem : MemLp (fun x ↦ ‖mgradient I h x‖) 2 (riemannianVolume I M) :=
      (continuous_norm_mgradient hh).memLp_of_hasCompactSupport hg_supp
    have ht2 : Tendsto (fun n ↦ SobolevH10.dirichletForm (SobolevH10.ofSmoothCompact (w n))
        (SobolevH10.ofSmoothCompact (w n))) atTop
        (𝓝 (∫ x, ‖mgradient I h x‖ ^ 2 ∂riemannianVolume I M)) := by
      simp_rw [SobolevH10.dirichletForm_ofSmoothCompact, dirichletBilinForm_apply,
        real_inner_self_eq_norm_sq]
      let B : ℝ := ∫ x, ‖mgradient I h x‖ ^ 2 ∂riemannianVolume I M
      have h_bound : ∀ n, |∫ x, ‖mgradient I ((w n : SmoothCompactSupport I Ω) : M → ℝ) x‖ ^ 2
            ∂riemannianVolume I M - B| ≤
          ∫ x, ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2 ∂riemannianVolume I M +
            2 * Real.sqrt ((∫ x, ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2
              ∂riemannianVolume I M) * B) := fun n ↦ by
        have hc_diff : ContMDiff I 𝓘(ℝ) 1 (fun y ↦ w n y - h y) :=
          ((w n).contMDiff.of_le (by simp)).sub hh
        have hdg_supp : HasCompactSupport (fun x ↦ ‖mgradient I (fun y ↦ w n y - h y) x‖) :=
          hasCompactSupport_norm_mgradient (I := I) ((w n).hasCompactSupport.sub hh_supp)
        have hdg_mem : MemLp (fun x ↦ ‖mgradient I (fun y ↦ w n y - h y) x‖) 2
            (riemannianVolume I M) :=
          (continuous_norm_mgradient hc_diff).memLp_of_hasCompactSupport hdg_supp
        have hw_int : Integrable (fun x ↦ ‖mgradient I (w n : M → ℝ) x‖ ^ 2)
            (riemannianVolume I M) :=
          (continuous_norm_sq_mgradient ((w n).contMDiff.of_le (by simp))
            ).integrable_of_hasCompactSupport
              (hasCompactSupport_norm_sq_mgradient (I := I) (w n).hasCompactSupport)
        have hh_int : Integrable (fun x ↦ ‖mgradient I h x‖ ^ 2) (riemannianVolume I M) :=
          (continuous_norm_sq_mgradient hh).integrable_of_hasCompactSupport
            (hasCompactSupport_norm_sq_mgradient (I := I) hh_supp)
        have hdg_sq_int : Integrable (fun x ↦ ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2)
            (riemannianVolume I M) :=
          (continuous_norm_sq_mgradient hc_diff).integrable_of_hasCompactSupport
            (hasCompactSupport_norm_sq_mgradient (I := I) ((w n).hasCompactSupport.sub hh_supp))
        have hprod_int : Integrable (fun x ↦
            ‖mgradient I (fun y ↦ w n y - h y) x‖ * ‖mgradient I h x‖)
            (riemannianVolume I M) := by
          simpa only [RCLike.inner_apply, conj_trivial, mul_comm (‖mgradient I h _‖)] using
            hdg_mem.integrable_inner (𝕜 := ℝ) hg_mem
        have hcs : ∫ x, ‖mgradient I (fun y ↦ w n y - h y) x‖ * ‖mgradient I h x‖
              ∂riemannianVolume I M ≤
            Real.sqrt ((∫ x, ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2 ∂riemannianVolume I M) *
              B) := by
          have hsq := integral_sq_le_of_memLp hdg_mem hg_mem
          simp only [← sq] at hsq
          exact Real.le_sqrt_of_sq_le hsq
        rw [← integral_sub hw_int hh_int]
        refine abs_integral_le_integral_abs.trans ?_
        have hpt : ∀ x, |‖mgradient I (w n : M → ℝ) x‖ ^ 2 - ‖mgradient I h x‖ ^ 2| ≤
            ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2 +
              2 * (‖mgradient I (fun y ↦ w n y - h y) x‖ * ‖mgradient I h x‖) := fun x ↦ by
          have hgw : mgradient I (w n : M → ℝ) x =
              mgradient I (fun y ↦ w n y - h y) x + mgradient I h x := by
            have hd1 : MDifferentiable I 𝓘(ℝ) (fun y ↦ w n y - h y) :=
              hc_diff.mdifferentiable one_ne_zero
            have hd2 : MDifferentiable I 𝓘(ℝ) h := hh.mdifferentiable one_ne_zero
            have hfun : (w n : M → ℝ) = (fun y ↦ w n y - h y) + h := by
              ext y; simp only [Pi.add_apply, sub_add_cancel]
            conv_lhs => rw [hfun, mgradient_add hd1 hd2, Pi.add_apply]
          rw [hgw, norm_add_sq_real, add_sub_cancel_right]
          have habs : |‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2 +
                2 * ⟪mgradient I (fun y ↦ w n y - h y) x, mgradient I h x⟫_ℝ| ≤
              ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2 +
                2 * |⟪mgradient I (fun y ↦ w n y - h y) x, mgradient I h x⟫_ℝ| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos two_pos]
          refine habs.trans ?_
          gcongr
          exact abs_real_inner_le_norm _ _
        have hint_lhs : Integrable (fun x ↦
            |‖mgradient I (w n : M → ℝ) x‖ ^ 2 - ‖mgradient I h x‖ ^ 2|) (riemannianVolume I M) :=
          (hw_int.sub hh_int).abs
        have hint_rhs : Integrable (fun x ↦ ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2 +
            2 * (‖mgradient I (fun y ↦ w n y - h y) x‖ * ‖mgradient I h x‖))
            (riemannianVolume I M) := hdg_sq_int.add (hprod_int.const_mul 2)
        have hmono := integral_mono hint_lhs hint_rhs hpt
        rw [integral_add hdg_sq_int (hprod_int.const_mul 2), integral_const_mul] at hmono
        linarith
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hrhs : Tendsto (fun n ↦
          ∫ x, ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2 ∂riemannianVolume I M +
            2 * Real.sqrt ((∫ x, ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2
              ∂riemannianVolume I M) * B)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n ↦ Real.sqrt ((∫ x, ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2
              ∂riemannianVolume I M) * B)) atTop (𝓝 (Real.sqrt (0 * B))) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp (hw_H1.mul_const B)
        simpa using hw_H1.add (h0.const_mul 2)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hrhs ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hlt := hN n hn
      have hnonneg : 0 ≤ ∫ x, ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2 ∂riemannianVolume I M +
          2 * Real.sqrt ((∫ x, ‖mgradient I (fun y ↦ w n y - h y) x‖ ^ 2
            ∂riemannianVolume I M) * B) := by positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hlt
      exact (h_bound n).trans_lt hlt
    exact tendsto_nhds_unique ht1 ht2

/-- Canonical embedding of a compactly supported $C^1$ function in `Ω` into `SobolevH10 I Ω`. -/
def ofC1Compact {Ω : Opens M} {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hh_supp : HasCompactSupport h) (hh_sub : tsupport h ⊆ (Ω : Set M)) : SobolevH10 I Ω :=
  (exists_sobolevH10_of_c1Compact hh hh_supp hh_sub).choose

/-- `toLp (ofC1Compact h)` agrees almost everywhere with `h`. -/
theorem toLp_ofC1Compact_ae_eq {Ω : Opens M} {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hh_supp : HasCompactSupport h) (hh_sub : tsupport h ⊆ (Ω : Set M)) :
    SobolevH10.toLp (ofC1Compact hh hh_supp hh_sub) =ᵐ[riemannianVolume I M] h :=
  (exists_sobolevH10_of_c1Compact hh hh_supp hh_sub).choose_spec.1

/-- The Dirichlet form of `ofC1Compact h` with itself is `∫ ‖∇h‖² dV`. -/
theorem dirichletForm_ofC1Compact_self {Ω : Opens M} {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hh_supp : HasCompactSupport h) (hh_sub : tsupport h ⊆ (Ω : Set M)) :
    SobolevH10.dirichletForm (ofC1Compact hh hh_supp hh_sub) (ofC1Compact hh hh_supp hh_sub) =
      ∫ x, ‖mgradient I h x‖ ^ 2 ∂riemannianVolume I M :=
  (exists_sobolevH10_of_c1Compact hh hh_supp hh_sub).choose_spec.2

section InjectivityOps

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- `ofC1Compact` depends only on the underlying function `h`. -/
theorem ofC1Compact_eq_of_eq {Ω : Opens M} {h₁ h₂ : M → ℝ} (heq : h₁ = h₂)
    (hh₁ : ContMDiff I 𝓘(ℝ) 1 h₁) (hs₁ : HasCompactSupport h₁) (hsub₁ : tsupport h₁ ⊆ (Ω : Set M))
    (hh₂ : ContMDiff I 𝓘(ℝ) 1 h₂) (hs₂ : HasCompactSupport h₂) (hsub₂ : tsupport h₂ ⊆ (Ω : Set M)) :
    ofC1Compact hh₁ hs₁ hsub₁ = ofC1Compact hh₂ hs₂ hsub₂ := by
  apply SobolevH10.toLp_injective
  apply Lp.ext
  exact (toLp_ofC1Compact_ae_eq hh₁ hs₁ hsub₁).trans
    (heq ▸ (toLp_ofC1Compact_ae_eq hh₂ hs₂ hsub₂).symm)

/-- On smooth compactly supported functions, `ofC1Compact` agrees with
`SobolevH10.ofSmoothCompact`. -/
theorem ofC1Compact_ofSmoothCompact {Ω : Opens M} (u : SmoothCompactSupport I Ω) :
    ofC1Compact (u.contMDiff.of_le (by simp)) u.hasCompactSupport u.tsupport_subset =
      SobolevH10.ofSmoothCompact u := by
  apply SobolevH10.toLp_injective
  apply Lp.ext
  exact (toLp_ofC1Compact_ae_eq _ _ _).trans (SobolevH10.toLp_ofSmoothCompact_ae_eq u).symm

/-- `ofC1Compact` preserves addition. -/
theorem ofC1Compact_add {Ω : Opens M} {h₁ h₂ : M → ℝ}
    (hh₁ : ContMDiff I 𝓘(ℝ) 1 h₁) (hs₁ : HasCompactSupport h₁) (hsub₁ : tsupport h₁ ⊆ (Ω : Set M))
    (hh₂ : ContMDiff I 𝓘(ℝ) 1 h₂) (hs₂ : HasCompactSupport h₂)
    (hsub₂ : tsupport h₂ ⊆ (Ω : Set M)) :
    ofC1Compact (hh₁.add hh₂) (hs₁.add hs₂)
        ((tsupport_add h₁ h₂).trans (union_subset hsub₁ hsub₂)) =
      ofC1Compact hh₁ hs₁ hsub₁ + ofC1Compact hh₂ hs₂ hsub₂ := by
  apply SobolevH10.toLp_injective
  apply Lp.ext
  rw [map_add]
  filter_upwards [toLp_ofC1Compact_ae_eq (hh₁.add hh₂) (hs₁.add hs₂)
      ((tsupport_add h₁ h₂).trans (union_subset hsub₁ hsub₂)),
    Lp.coeFn_add (SobolevH10.toLp (ofC1Compact hh₁ hs₁ hsub₁))
      (SobolevH10.toLp (ofC1Compact hh₂ hs₂ hsub₂)),
    toLp_ofC1Compact_ae_eq hh₁ hs₁ hsub₁, toLp_ofC1Compact_ae_eq hh₂ hs₂ hsub₂] with x h1 h2 h3 h4
  simp only [Pi.add_apply] at h1 h2 ⊢
  rw [h1, h2, h3, h4]

/-- `ofC1Compact` preserves subtraction. -/
theorem ofC1Compact_sub {Ω : Opens M} {h₁ h₂ : M → ℝ}
    (hh₁ : ContMDiff I 𝓘(ℝ) 1 h₁) (hs₁ : HasCompactSupport h₁) (hsub₁ : tsupport h₁ ⊆ (Ω : Set M))
    (hh₂ : ContMDiff I 𝓘(ℝ) 1 h₂) (hs₂ : HasCompactSupport h₂)
    (hsub₂ : tsupport h₂ ⊆ (Ω : Set M)) :
    ofC1Compact (hh₁.sub hh₂) (hs₁.sub hs₂)
        ((tsupport_sub h₁ h₂).trans (union_subset hsub₁ hsub₂)) =
      ofC1Compact hh₁ hs₁ hsub₁ - ofC1Compact hh₂ hs₂ hsub₂ := by
  apply SobolevH10.toLp_injective
  apply Lp.ext
  rw [map_sub]
  filter_upwards [toLp_ofC1Compact_ae_eq (hh₁.sub hh₂) (hs₁.sub hs₂)
      ((tsupport_sub h₁ h₂).trans (union_subset hsub₁ hsub₂)),
    Lp.coeFn_sub (SobolevH10.toLp (ofC1Compact hh₁ hs₁ hsub₁))
      (SobolevH10.toLp (ofC1Compact hh₂ hs₂ hsub₂)),
    toLp_ofC1Compact_ae_eq hh₁ hs₁ hsub₁, toLp_ofC1Compact_ae_eq hh₂ hs₂ hsub₂] with x h1 h2 h3 h4
  simp only [Pi.sub_apply] at h1 h2 ⊢
  rw [h1, h2, h3, h4]

/-- `ofC1Compact` preserves scalar multiplication. -/
theorem ofC1Compact_smul {Ω : Opens M} (c : ℝ) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ) 1 h) (hs : HasCompactSupport h) (hsub : tsupport h ⊆ (Ω : Set M)) :
    ofC1Compact ((contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := c)).smul hh) hs.smul_left
      ((tsupport_smul_subset_right (fun _ : M ↦ c) h).trans hsub) =
      c • ofC1Compact hh hs hsub := by
  apply SobolevH10.toLp_injective
  apply Lp.ext
  rw [map_smul]
  filter_upwards [toLp_ofC1Compact_ae_eq
      ((contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := c)).smul hh) hs.smul_left
      ((tsupport_smul_subset_right (fun _ : M ↦ c) h).trans hsub),
    Lp.coeFn_smul c (SobolevH10.toLp (ofC1Compact hh hs hsub)),
    toLp_ofC1Compact_ae_eq hh hs hsub] with x h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply] at h1 h2 ⊢
  rw [h1, h2, h3]

/-- The Dirichlet bilinear form of two $C^1_c(\Omega)$ functions is `∫ ⟪∇h₁, ∇h₂⟫ dV`. -/
theorem dirichletForm_ofC1Compact_ofC1Compact {Ω : Opens M} {h₁ h₂ : M → ℝ}
    (hh₁ : ContMDiff I 𝓘(ℝ) 1 h₁) (hs₁ : HasCompactSupport h₁) (hsub₁ : tsupport h₁ ⊆ (Ω : Set M))
    (hh₂ : ContMDiff I 𝓘(ℝ) 1 h₂) (hs₂ : HasCompactSupport h₂)
    (hsub₂ : tsupport h₂ ⊆ (Ω : Set M)) :
    SobolevH10.dirichletForm (ofC1Compact hh₁ hs₁ hsub₁) (ofC1Compact hh₂ hs₂ hsub₂) =
      ∫ x, ⟪mgradient I h₁ x, mgradient I h₂ x⟫_ℝ ∂riemannianVolume I M := by
  let v₁ := ofC1Compact hh₁ hs₁ hsub₁
  let v₂ := ofC1Compact hh₂ hs₂ hsub₂
  have hpol : 4 * SobolevH10.dirichletForm v₁ v₂ =
      SobolevH10.dirichletForm (v₁ + v₂) (v₁ + v₂) -
        SobolevH10.dirichletForm (v₁ - v₂) (v₁ - v₂) := by
    simp only [SobolevH10.dirichletForm_apply, map_add, map_sub,
      FunLike.coe_add, FunLike.coe_sub, Pi.add_apply, Pi.sub_apply, real_inner_comm]
    ring
  have hv_add : v₁ + v₂ = ofC1Compact (hh₁.add hh₂) (hs₁.add hs₂)
      ((tsupport_add h₁ h₂).trans (union_subset hsub₁ hsub₂)) :=
    (ofC1Compact_add hh₁ hs₁ hsub₁ hh₂ hs₂ hsub₂).symm
  have hv_sub : v₁ - v₂ = ofC1Compact (hh₁.sub hh₂) (hs₁.sub hs₂)
      ((tsupport_sub h₁ h₂).trans (union_subset hsub₁ hsub₂)) :=
    (ofC1Compact_sub hh₁ hs₁ hsub₁ hh₂ hs₂ hsub₂).symm
  rw [hv_add, hv_sub, dirichletForm_ofC1Compact_self, dirichletForm_ofC1Compact_self] at hpol
  have hint_p : Integrable (fun x ↦ ‖mgradient I (h₁ + h₂) x‖ ^ 2) (riemannianVolume I M) :=
    (continuous_norm_sq_mgradient (hh₁.add hh₂)).integrable_of_hasCompactSupport
      (hasCompactSupport_norm_sq_mgradient (I := I) (hs₁.add hs₂))
  have hint_m : Integrable (fun x ↦ ‖mgradient I (h₁ - h₂) x‖ ^ 2) (riemannianVolume I M) :=
    (continuous_norm_sq_mgradient (hh₁.sub hh₂)).integrable_of_hasCompactSupport
      (hasCompactSupport_norm_sq_mgradient (I := I) (hs₁.sub hs₂))
  change _ = ∫ x, ‖mgradient I (h₁ + h₂) x‖ ^ 2 ∂riemannianVolume I M -
      ∫ x, ‖mgradient I (h₁ - h₂) x‖ ^ 2 ∂riemannianVolume I M at hpol
  rw [← integral_sub hint_p hint_m] at hpol
  have hpt : ∀ x, ‖mgradient I (h₁ + h₂) x‖ ^ 2 - ‖mgradient I (h₁ - h₂) x‖ ^ 2 =
      4 * ⟪mgradient I h₁ x, mgradient I h₂ x⟫_ℝ := fun x ↦ by
    have hd1 : MDifferentiable I 𝓘(ℝ) h₁ := hh₁.mdifferentiable one_ne_zero
    have hd2 : MDifferentiable I 𝓘(ℝ) h₂ := hh₂.mdifferentiable one_ne_zero
    have hsub_eq : h₁ - h₂ = h₁ + -h₂ := rfl
    rw [mgradient_add hd1 hd2, hsub_eq, mgradient_add hd1 hd2.neg]
    simp only [Pi.add_apply, mgradient_neg, norm_add_sq_real, inner_neg_right, norm_neg]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul] at hpol
  linarith

/-- The Dirichlet bilinear form of `ofC1Compact h` against `ofSmoothCompact u` is
`∫ ⟪∇h, ∇u⟫ dV`. -/
theorem dirichletForm_ofC1Compact_smoothCompact {Ω : Opens M} {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ) 1 h) (hs : HasCompactSupport h) (hsub : tsupport h ⊆ (Ω : Set M))
    (u : SmoothCompactSupport I Ω) :
    SobolevH10.dirichletForm (ofC1Compact hh hs hsub) (SobolevH10.ofSmoothCompact u) =
      ∫ x, ⟪mgradient I h x, mgradient I (u : M → ℝ) x⟫_ℝ ∂riemannianVolume I M := by
  rw [← ofC1Compact_ofSmoothCompact u]
  exact dirichletForm_ofC1Compact_ofC1Compact hh hs hsub (u.contMDiff.of_le (by simp))
    u.hasCompactSupport u.tsupport_subset

end InjectivityOps

end C1Approximation

end Papers.arxiv_2604_20343

end
