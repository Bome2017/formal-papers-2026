module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqian Li, Enrique Zuazua, "Hamiltonian
   Interface Dynamics for Reduced-Order Optimization of Incompressible Mixing",
   arXiv:2605.04688, https://arxiv.org/abs/2605.04688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04688.FlowSetup

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# $C^2$-Boundary Flow Invariance of the Carathéodory Hamiltonian Flow

Proof of boundary tangency and forward/backward flow invariance of $\overline{\Omega}$ under the
Carathéodory Hamiltonian flow $\Phi_\psi$ on a bounded $C^2$ planar domain $\Omega$, bijectivity of
$\Phi_\psi(t; \cdot) : \overline{\Omega} \to \overline{\Omega}$, and cutoff-independent
uniqueness on $\overline{\Omega}$.

## Main declarations

* `Papers.arxiv_2605_04688.inner_streamVelocity_gradient_defining_eq_zero`,
  `Papers.arxiv_2605_04688.inner_streamVelocity_streamFun_gradient_defining_eq_zero`,
  `Papers.arxiv_2605_04688.exists_defining_inner_streamVelocity_eq_zero`: boundary tangency
  $\mathbf{v} \cdot \mathbf{n}_\Omega = 0$ on $\partial\Omega$ (`eq:incomp_bc`).
* `Papers.arxiv_2605_04688.hamiltonianFlow_mem_closure`,
  `Papers.arxiv_2605_04688.hamiltonianFlowInv_mem_closure`,
  `Papers.arxiv_2605_04688.hamiltonianFlow_bijOn_closure`: forward and backward flow invariance
  and bijectivity on $\overline{\Omega}$ (Theorem `prop:H3`(i), Step 2).
* `Papers.arxiv_2605_04688.hamiltonianFlow_eq_add_intervalIntegral`,
  `Papers.arxiv_2605_04688.ae_hasDerivAt_hamiltonianFlow`,
  `Papers.arxiv_2605_04688.hamiltonianFlow_unique`: cutoff-independent Carathéodory integral
  and differential equations on $\overline{\Omega}$.

## Source correspondence

* `arXiv:2605.04688`, `main.tex`:
  - Section 2: `inner_streamVelocity_gradient_defining_eq_zero`,
    `inner_streamVelocity_streamFun_gradient_defining_eq_zero`,
    `exists_defining_inner_streamVelocity_eq_zero`.
  - Section 3.1 (Theorem `\label{prop:H3}`(i), Step 2): `hamiltonianFlow_mem_closure`,
    `hamiltonianFlow_bijOn_closure`, `hamiltonianFlow_unique`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_04688

/-! ### Elementary 1D mean-value helpers -/

section MVTHelpers

private lemma mul_sub_le_of_le_hasDerivAt {f f' : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hm : ∀ x ∈ Ioo a b, m ≤ f' x) :
    m * (b - a) ≤ f b - f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hderiv
    have hge : m ≤ (f b - f a) / (b - a) := hslope ▸ hm c hc
    have hpos : 0 < b - a := sub_pos.mpr hlt
    exact (le_div_iff₀ hpos).mp hge

private lemma gradient_ne_zero_of_fderiv_ne_zero
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hfd : fderiv ℝ φ y ≠ 0) : gradient φ y ≠ 0 := by
  intro hgrad
  apply hfd
  have hsymm :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm (fderiv ℝ φ y) = 0 := hgrad
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.map_eq_zero_iff.mp hsymm

end MVTHelpers

/-! ### $C^2$-boundary tangency and flow invariance of $\overline{\Omega}$ -/

section BoundaryInvariance

/-- Near a regular boundary defining function $\varphi$, membership in $\overline{\Omega}$ is
characterized by $\varphi \le 0$. -/
private lemma mem_closure_iff_nonpos_of_defining {Ω V : Set (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hV_open : IsOpen V) (hφ : ContDiff ℝ 2 φ)
    (hdef : V ∩ Ω = V ∩ {x | φ x < 0})
    {y : EuclideanSpace ℝ (Fin 2)} (hyV : y ∈ V) (hgrad : gradient φ y ≠ 0) :
    y ∈ closure Ω ↔ φ y ≤ 0 := by
  constructor
  · intro hy_cl
    by_contra hpos
    push Not at hpos
    have hopen : IsOpen (V ∩ {x | 0 < φ x}) :=
      hV_open.inter (isOpen_lt continuous_const hφ.continuous)
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.mp hy_cl _ hopen ⟨hyV, hpos⟩
    have hzlt : φ z < 0 := ((Set.ext_iff.mp hdef z).mp ⟨hz1.1, hz2⟩).2
    have hzgt : 0 < φ z := hz1.2
    linarith
  · intro hle
    rcases hle.lt_or_eq with hlt | heq
    · exact subset_closure ((Set.ext_iff.mp hdef y).mpr ⟨hyV, hlt⟩).2
    · let d : EuclideanSpace ℝ (Fin 2) := gradient φ y
      have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad)
      have hderiv : HasDerivAt (fun t : ℝ ↦ φ (y - t • d)) (-(‖d‖ ^ 2)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ y - t • d) (-d) 0 := by
          simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_sub y
        have hφy : HasFDerivAt φ
            (InnerProductSpace.toDual ℝ _ (gradient φ y)) (y - (0 : ℝ) • d) := by
          simpa using (hφ.differentiable (by norm_num) y).hasGradientAt.hasFDerivAt
        have h2 := hφy.comp_hasDerivAt 0 h1
        refine h2.congr_deriv ?_
        change ⟪gradient φ y, -d⟫_ℝ = -(‖d‖ ^ 2)
        rw [inner_neg_right, real_inner_self_eq_norm_sq]
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hslope :
          Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (y - t • d) - φ y)) (𝓝[>] 0) (𝓝 (-(‖d‖ ^ 2))) := by
        simpa [smul_eq_mul] using hderiv.tendsto_slope_zero_right
      have hev_neg : ∀ᶠ t : ℝ in 𝓝[>] 0, φ (y - t • d) < 0 := by
        filter_upwards [hslope.eventually (gt_mem_nhds (neg_lt_zero.mpr hd_pos)),
          self_mem_nhdsWithin] with t ht ht_pos
        rw [heq, sub_zero] at ht
        have ht' : 0 < t := ht_pos
        nlinarith [inv_pos.mpr ht']
      have hcont_line : ContinuousAt (fun t : ℝ ↦ y - t • d) 0 :=
        continuousAt_const.sub (continuousAt_id.smul continuousAt_const)
      have hev_V : ∀ᶠ t : ℝ in 𝓝[>] 0, y - t • d ∈ V :=
        (tendsto_nhdsWithin_of_tendsto_nhds hcont_line.tendsto).eventually
          (by simpa using hV_open.mem_nhds hyV)
      have hev_ball : ∀ᶠ t : ℝ in 𝓝[>] 0, dist y (y - t • d) < ε := by
        have hmem : Metric.ball y ε ∈ 𝓝 (y - (0 : ℝ) • d) := by
          simpa using Metric.ball_mem_nhds y hε
        filter_upwards [(tendsto_nhdsWithin_of_tendsto_nhds hcont_line.tendsto).eventually hmem]
          with t ht
        rw [dist_comm]; exact Metric.mem_ball.mp ht
      obtain ⟨t, ht_neg, ht_V, ht_ball⟩ := (hev_neg.and (hev_V.and hev_ball)).exists
      exact ⟨y - t • d, ((Set.ext_iff.mp hdef _).mpr ⟨ht_V, ht_neg⟩).2, ht_ball⟩

/-- Near a regular boundary defining function $\varphi$ of an open domain $\Omega$, membership in
$\partial\Omega$ is characterized by $\varphi = 0$. -/
private lemma mem_frontier_iff_zero_of_defining {Ω V : Set (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ_open : IsOpen Ω) (hV_open : IsOpen V) (hφ : ContDiff ℝ 2 φ)
    (hdef : V ∩ Ω = V ∩ {x | φ x < 0})
    {y : EuclideanSpace ℝ (Fin 2)} (hyV : y ∈ V) (hgrad : gradient φ y ≠ 0) :
    y ∈ frontier Ω ↔ φ y = 0 := by
  rw [frontier, hΩ_open.interior_eq, Set.mem_sdiff,
    mem_closure_iff_nonpos_of_defining hV_open hφ hdef hyV hgrad]
  have hyΩ : y ∈ Ω ↔ φ y < 0 :=
    ⟨fun h ↦ ((Set.ext_iff.mp hdef y).mp ⟨hyV, h⟩).2,
     fun h ↦ ((Set.ext_iff.mp hdef y).mpr ⟨hyV, h⟩).2⟩
  rw [hyΩ]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.mp h2), fun h ↦ ⟨h.le, not_lt.mpr h.ge⟩⟩

/-- Tangency of each basis velocity field to the $C^2$ boundary (`eq:incomp_bc`):
$\langle J\nabla h_k(y), \nabla \varphi(y) \rangle = 0$ at every boundary point $y \in V \cap
\partial\Omega$ with $\nabla \varphi(y) \ne 0$.
Proved via the autonomous boundary Hamiltonian flow $\dot c = J\nabla\varphi(c)$. -/
theorem inner_streamVelocity_gradient_defining_eq_zero
    {Ω W V : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (hV_open : IsOpen V) (hφ : ContDiff ℝ 2 φ) (hdef : V ∩ Ω = V ∩ {x | φ x < 0})
    (k : Fin N) {y : EuclideanSpace ℝ (Fin 2)}
    (hyV : y ∈ V) (hyF : y ∈ frontier Ω) (hgrad : gradient φ y ≠ 0) :
    ⟪streamVelocity (h k) y, gradient φ y⟫_ℝ = 0 := by
  have hb' := isStreamBasis_def Ω W h ▸ hb
  let V₁ : Set (EuclideanSpace ℝ (Fin 2)) := V ∩ {x | gradient φ x ≠ 0} ∩ W
  have hgrad_cont : Continuous (gradient φ) :=
    ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.continuous).comp
      (hφ.continuous_fderiv (by norm_num))
  have hV₁_open : IsOpen V₁ :=
    (hV_open.inter (isOpen_ne_fun hgrad_cont continuous_const)).inter hb'.1
  have hyV₁ : y ∈ V₁ := ⟨⟨hyV, hgrad⟩, hb'.2.1 hyF.1⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV₁_open.mem_nhds hyV₁)
  let b : ContDiffBump y := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  let φExt : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ b x * φ x
  have hφExt_smooth : ContDiff ℝ 2 φExt := b.contDiff.mul hφ
  have hφExt_supp : HasCompactSupport φExt := b.hasCompactSupport.mul_right
  obtain ⟨M, L, _, hL_nn, _, hL_le⟩ :=
    exists_lipschitz_streamVelocity_of_contDiff_compact hφExt_smooth hφExt_supp
  have hcar : ODE.IsCaratheodoryLipschitzOn (fun _ x ↦ streamVelocity φExt x) 0 1 (fun _ ↦ L) :=
    ⟨zero_le_one, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hL_nn, fun _ ↦ aestronglyMeasurable_const,
      integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ x z ↦ hL_le x z⟩
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := hcar.forwardSol y
  have hc_cont : ContinuousOn c (Icc 0 1) := hcar.continuousOn_forwardSol y
  have hc0 : c 0 = y := hcar.forwardSol_initial y
  have hnhds_ball : Metric.ball y (r / 2) ∈ 𝓝 (c 0) := by
    rw [hc0]; exact Metric.ball_mem_nhds y (half_pos hr_pos)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hc_cont 0 (left_mem_Icc.mpr zero_le_one)).eventually hnhds_ball)
  let δ₁ := min (δ / 2) 1
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ_pos) zero_lt_one
  have hc_in : ∀ t ∈ Icc 0 δ₁, c t ∈ Metric.ball y (r / 2) := fun t ht ↦ by
    have ht1 : t ∈ Icc 0 1 := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    have htd : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    exact hδ_sub ⟨htd, ht1⟩
  have hφExt_eq : ∀ z ∈ Metric.ball y (r / 2), streamVelocity φExt z = streamVelocity φ z := by
    intro z hz
    have hev : φExt =ᶠ[𝓝 z] φ := by
      filter_upwards [b.eventuallyEq_one_of_mem_ball hz] with w hw
      simp [φExt, hw]
    simp only [streamVelocity_def, gradient, hev.fderiv_eq]
  have hv_cont : Continuous (streamVelocity φExt) := by
    have hfun : streamVelocity φExt = fun x ↦ symplecticJ (gradient φExt x) :=
      funext fun x ↦ streamVelocity_def φExt x
    rw [hfun]
    exact symplecticJ.continuous.comp
      (((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.continuous).comp
        (hφExt_smooth.continuous_fderiv (by norm_num)))
  have hcomp_cont_all : ContinuousOn (fun τ ↦ streamVelocity φExt (c τ)) (Icc 0 1) :=
    hv_cont.comp_continuousOn hc_cont
  have h_int_all : ∀ s ∈ Icc 0 1, c s = y + ∫ τ in (0 : ℝ)..s, streamVelocity φExt (c τ) :=
    hcar.forwardSol_eq_add_intervalIntegral y
  have hc_deriv_Ioo : ∀ t ∈ Ioo 0 δ₁, HasDerivAt c (streamVelocity φ (c t)) t := by
    intro t ht
    have ht1 : t ∈ Ioo 0 1 := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
    have hnhds : Icc 0 1 ∈ 𝓝 t := Icc_mem_nhds ht1.1 ht1.2
    have hftc : HasDerivAt (fun s ↦ y + ∫ τ in (0 : ℝ)..s, streamVelocity φExt (c τ))
        (streamVelocity φExt (c t)) t := by
      have h1 := intervalIntegral.integral_hasDerivAt_right
        ((hcomp_cont_all.mono
          (by rw [uIcc_of_le ht1.1.le]; exact Icc_subset_Icc_right ht1.2.le)).intervalIntegrable)
        ⟨Icc 0 1, hnhds, hcomp_cont_all.aestronglyMeasurable measurableSet_Icc⟩
        (hcomp_cont_all.continuousAt hnhds)
      simpa using h1.const_add y
    rw [← hφExt_eq (c t) (hc_in t (Ioo_subset_Icc_self ht))]
    exact hftc.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds fun s hs ↦ h_int_all s hs)
  have hc_deriv_zero : HasDerivWithinAt c (streamVelocity φ y) (Ici 0) 0 := by
    have hmem_ici : Icc 0 1 ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE zero_lt_one
    have hmeas : StronglyMeasurableAtFilter (fun τ ↦ streamVelocity φExt (c τ)) (𝓝[>] 0) volume :=
      ⟨Icc 0 1, Icc_mem_nhdsGT zero_lt_one, hcomp_cont_all.aestronglyMeasurable measurableSet_Icc⟩
    have hcont0 : ContinuousWithinAt (fun τ ↦ streamVelocity φExt (c τ)) (Ioi 0) 0 :=
      ((hcomp_cont_all 0 (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin hmem_ici).mono
        Ioi_subset_Ici_self
    have hftc : HasDerivWithinAt (fun s ↦ y + ∫ τ in (0 : ℝ)..s, streamVelocity φExt (c τ))
        (streamVelocity φExt (c 0)) (Ici 0) 0 := by
      have h1 := intervalIntegral.integral_hasDerivWithinAt_right
        (a := (0 : ℝ)) (b := (0 : ℝ)) (s := Ici 0) (by simp) hmeas hcont0
      simpa using h1.const_add y
    rw [← hc0, ← hφExt_eq (c 0) (hc_in 0 (left_mem_Icc.mpr hδ₁_pos.le))]
    exact hftc.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hmem_ici fun s hs ↦ h_int_all s hs)
      (h_int_all 0 (left_mem_Icc.mpr zero_le_one))
  have hφ_const : ∀ t ∈ Icc 0 δ₁, φ (c t) = 0 := by
    intro t ht
    have hcont_φc : ContinuousOn (fun s ↦ φ (c s)) (Icc 0 δ₁) :=
      hφ.continuous.comp_continuousOn (hc_cont.mono (Icc_subset_Icc_right (min_le_right _ _)))
    have hderiv_zero : ∀ s ∈ Ioo 0 δ₁, HasDerivAt (fun τ ↦ φ (c τ)) 0 s := fun s hs ↦ by
      have hcomp :=
        ((hφ.differentiable (by norm_num) (c s)).hasGradientAt.hasFDerivAt).comp_hasDerivAt
          s (hc_deriv_Ioo s hs)
      refine hcomp.congr_deriv ?_
      change ⟪gradient φ (c s), streamVelocity φ (c s)⟫_ℝ = 0
      rw [streamVelocity_def, inner_self_symplecticJ]
    have h_eq : φ (c t) = φ (c 0) := by
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · rfl
      · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ φ (c s)) (fun _ ↦ 0) hlt
          (hcont_φc.mono (Icc_subset_Icc_right ht.2))
          (fun s hs ↦ hderiv_zero s ⟨hs.1, hs.2.trans_le ht.2⟩)
        exact sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_pos.mpr hlt).ne')
    rw [h_eq, hc0]
    exact (mem_frontier_iff_zero_of_defining hΩ.isOpen hV_open hφ hdef hyV hgrad).mp hyF
  have hh_zero : ∀ t ∈ Icc 0 δ₁, h k (c t) = 0 := fun t ht ↦ by
    have hc_cl : c t ∈ Metric.closedBall y r :=
      (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (half_le_self hr_pos.le))) (hc_in t ht)
    have hcV₁ : c t ∈ V₁ := hr_sub hc_cl
    have hcF : c t ∈ frontier Ω :=
      (mem_frontier_iff_zero_of_defining hΩ.isOpen hV_open hφ hdef hcV₁.1.1 hcV₁.1.2).mpr
        (hφ_const t ht)
    exact hb'.2.2.2.1 k (c t) hcF
  have hd_zero : HasDerivWithinAt (fun s ↦ h k (c s)) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Icc_mem_nhdsGE hδ₁_pos) hh_zero)
      (hh_zero 0 (left_mem_Icc.mpr hδ₁_pos.le))
  have hd_chain : HasDerivWithinAt (fun s ↦ h k (c s))
      ⟪gradient (h k) y, streamVelocity φ y⟫_ℝ (Ici 0) 0 := by
    have hhk_diff : DifferentiableAt ℝ (h k) (c 0) := by
      rw [hc0]
      exact ((hb'.2.2.1 k).contDiffAt (hb'.1.mem_nhds (hb'.2.1 hyF.1))).differentiableAt (by simp)
    have hcomp := (hhk_diff.hasGradientAt.hasFDerivAt).comp_hasDerivWithinAt 0 hc_deriv_zero
    refine hcomp.congr_deriv ?_
    change ⟪gradient (h k) (c 0), streamVelocity φ y⟫_ℝ = ⟪gradient (h k) y, streamVelocity φ y⟫_ℝ
    rw [hc0]
  have hu0 : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici (0 : ℝ)
  have hunique : ⟪gradient (h k) y, streamVelocity φ y⟫_ℝ = 0 :=
    (hd_chain.derivWithin hu0).symm.trans (hd_zero.derivWithin hu0)
  rw [streamVelocity_def, inner_symplecticJ_left, neg_eq_zero]
  simpa only [streamVelocity_def] using hunique

/-- Tangency of any linear-combination stream velocity field to the $C^2$ boundary (`eq:incomp_bc`):
$\langle J\nabla(\sum_{k=1}^N c_k h_k)(y), \nabla \varphi(y) \rangle = 0$ at every boundary point
$y \in V \cap \partial\Omega$ with $\nabla \varphi(y) \ne 0$. -/
theorem inner_streamVelocity_streamFun_gradient_defining_eq_zero
    {Ω W V : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (hV_open : IsOpen V) (hφ : ContDiff ℝ 2 φ) (hdef : V ∩ Ω = V ∩ {x | φ x < 0})
    (c : Fin N → ℝ) {y : EuclideanSpace ℝ (Fin 2)}
    (hyV : y ∈ V) (hyF : y ∈ frontier Ω) (hgrad : gradient φ y ≠ 0) :
    ⟪streamVelocity (fun z ↦ ∑ k : Fin N, c k * h k z) y, gradient φ y⟫_ℝ = 0 := by
  have hb' := isStreamBasis_def Ω W h ▸ hb
  have hfd : HasFDerivAt (fun z ↦ ∑ k : Fin N, c k * h k z)
      (InnerProductSpace.toDual ℝ _ (∑ k : Fin N, c k • gradient (h k) y)) y := by
    rw [map_sum]
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    rw [map_smul]
    exact (((hb'.2.2.1 k).contDiffAt (hb'.1.mem_nhds (hb'.2.1 hyF.1))).differentiableAt
      (by simp)).hasGradientAt.hasFDerivAt.const_mul (c k)
  have hgrad_sum : gradient (fun z ↦ ∑ k : Fin N, c k * h k z) y =
      ∑ k : Fin N, c k • gradient (h k) y := by
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hfd.hasGradientAt.gradient
  rw [streamVelocity_def, hgrad_sum, map_sum, sum_inner]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_smul, inner_smul_left, RCLike.conj_to_real]
  have hk := inner_streamVelocity_gradient_defining_eq_zero hΩ hb hV_open hφ hdef k hyV hyF hgrad
  rw [streamVelocity_def] at hk
  rw [hk, mul_zero]

/-- Existence of a local $C^2$ boundary defining chart $(U, \varphi)$ at every
$y \in \partial\Omega$ such that both the basis velocity fields and every linear-combination
stream velocity field $\mathbf{v} = J\nabla(\sum_{k=1}^N c_k h_k)$ are tangent to
$\partial\Omega$ (`eq:incomp_bc`). -/
theorem exists_defining_inner_streamVelocity_eq_zero
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    {y : EuclideanSpace ℝ (Fin 2)} (hyF : y ∈ frontier Ω) (c : Fin N → ℝ) :
    ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      y ∈ U ∧ ContDiff ℝ 2 φ ∧ gradient φ y ≠ 0 ∧
      Ω ∩ (U : Set _) = {x ∈ (U : Set _) | φ x < 0} ∧
      frontier Ω ∩ (U : Set _) = {x ∈ (U : Set _) | φ x = 0} ∧
      (∀ k : Fin N, ⟪streamVelocity (h k) y, gradient φ y⟫_ℝ = 0) ∧
      ⟪streamVelocity (fun z ↦ ∑ k : Fin N, c k * h k z) y, gradient φ y⟫_ℝ = 0 := by
  obtain ⟨U, φ, hyU, hφ, hfd, hdef, hfr⟩ := hΩ.2.2.2 y hyF
  have hgrad := gradient_ne_zero_of_fderiv_ne_zero hfd
  have hdef' : (U : Set _) ∩ Ω = (U : Set _) ∩ {x | φ x < 0} := by
    rw [Set.inter_comm]; exact hdef
  refine ⟨U, φ, hyU, hφ, hgrad, hdef, hfr, fun k ↦ ?_, ?_⟩
  · exact inner_streamVelocity_gradient_defining_eq_zero hΩ hb U.isOpen hφ hdef' k hyU hyF hgrad
  · exact inner_streamVelocity_streamFun_gradient_defining_eq_zero hΩ hb U.isOpen hφ hdef' c
      hyU hyF hgrad

/-- Quantitative local tangency bound near a boundary point $x_0 \in \partial\Omega$:
$|\langle J\nabla h_k(x), \nabla \varphi(x) \rangle| \le C_k |\varphi(x)|$ on a ball around
$x_0$. -/
private lemma exists_ball_abs_inner_le_mul_abs_defining
    {Ω W V : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (hV_open : IsOpen V) (hφ : ContDiff ℝ 2 φ) (hdef : V ∩ Ω = V ∩ {x | φ x < 0})
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀V : x₀ ∈ V) (hx₀F : x₀ ∈ frontier Ω)
    (hgrad₀ : gradient φ x₀ ≠ 0) :
    ∃ (r₁ : ℝ) (C : Fin N → ℝ), 0 < r₁ ∧ (∀ k, 0 ≤ C k) ∧
      Metric.ball x₀ r₁ ⊆ V ∩ {x | gradient φ x ≠ 0} ∧
      (∀ k, ∀ x ∈ Metric.ball x₀ r₁, extBasis hΩ hb k =ᶠ[𝓝 x] h k) ∧
      (∀ k, ∀ x ∈ Metric.ball x₀ r₁,
        |⟪streamVelocity (h k) x, gradient φ x⟫_ℝ| ≤ C k * |φ x|) := by
  have hb' := isStreamBasis_def Ω W h ▸ hb
  obtain ⟨U, hU_open, hU_sub, hU_eq⟩ := extBasis_eqOn_nhds_closure hΩ hb
  let η : ℝ := ‖gradient φ x₀‖
  have hη_pos : 0 < η := norm_pos_iff.mpr hgrad₀
  let e : EuclideanSpace ℝ (Fin 2) := η⁻¹ • gradient φ x₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη_pos), inv_mul_cancel₀ hη_pos.ne']
  have hgrad_cont : Continuous (gradient φ) :=
    ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.continuous).comp
      (hφ.continuous_fderiv (by norm_num))
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    V ∩ {x | gradient φ x ≠ 0} ∩ W ∩ U ∩ {x | η / 2 < ⟪gradient φ x, e⟫_ℝ}
  have hS_open : IsOpen S :=
    (((hV_open.inter (isOpen_ne_fun hgrad_cont continuous_const)).inter hb'.1).inter hU_open).inter
      (isOpen_lt continuous_const (hgrad_cont.inner continuous_const))
  have hx₀S : x₀ ∈ S := by
    refine ⟨⟨⟨⟨hx₀V, hgrad₀⟩, hb'.2.1 hx₀F.1⟩, hU_sub hx₀F.1⟩, ?_⟩
    change η / 2 < ⟪gradient φ x₀, e⟫_ℝ
    have hval : ⟪gradient φ x₀, e⟫_ℝ = η := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      change η⁻¹ * η ^ 2 = η
      field_simp [hη_pos.ne']
    rw [hval]
    linarith
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hS_open.mem_nhds hx₀S)
  let r₀ : ℝ := R / 2
  have hr₀_pos : 0 < r₀ := half_pos hR_pos
  have hlip_g : ∀ k : Fin N, ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ Metric.closedBall x₀ R, ∀ y ∈ Metric.closedBall x₀ R,
        |⟪streamVelocity (h k) x, gradient φ x⟫_ℝ -
          ⟪streamVelocity (h k) y, gradient φ y⟫_ℝ| ≤ L * ‖x - y‖ := fun k ↦ by
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪streamVelocity (h k) x, gradient φ x⟫_ℝ
    have hg_smooth : ContDiffOn ℝ 1 g W := by
      intro x hx
      have hv_at : ContDiffAt ℝ 1 (streamVelocity (h k)) x := by
        have hv_eq : streamVelocity (h k) = fun y ↦ symplecticJ (gradient (h k) y) :=
          funext fun y ↦ streamVelocity_def (h k) y
        rw [hv_eq]
        refine symplecticJ.contDiff.contDiffAt.comp x ?_
        exact ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff.contDiffAt).comp
          x (((hb'.2.2.1 k).contDiffAt (hb'.1.mem_nhds hx)).fderiv_right (m := 1) (by simp))
      have hgp_at : ContDiffAt ℝ 1 (gradient φ) x :=
        ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff.contDiffAt).comp x
          (hφ.contDiffAt.fderiv_right (m := 1) (by norm_num))
      exact (hv_at.inner ℝ hgp_at).contDiffWithinAt
    have hfd_cont : ContinuousOn (fun x ↦ ‖fderiv ℝ g x‖) (Metric.closedBall x₀ R) := by
      have hsub_W : Metric.closedBall x₀ R ⊆ W := fun x hx ↦ (hR_sub hx).1.1.2
      exact ((hg_smooth.continuousOn_fderiv_of_isOpen hb'.1 le_rfl).mono hsub_W).norm
    obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall x₀ R).bddAbove_image hfd_cont
    let L := max L₀ 0
    refine ⟨L, le_max_right _ _, fun x hx y hy ↦ ?_⟩
    have hlip := (convex_closedBall x₀ R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z hz ↦
        (hg_smooth.contDiffAt (hb'.1.mem_nhds (hR_sub hz).1.1.2)).differentiableAt one_ne_zero)
      (C := Real.toNNReal L)
      (fun z hz ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L (le_max_right _ _)]
        exact (hL₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _))
    simpa only [g, Real.dist_eq, dist_eq_norm, Real.norm_eq_abs,
      Real.coe_toNNReal L (le_max_right _ _)] using hlip.dist_le_mul x hx y hy
  choose L hL_nn hL_le using hlip_g
  have hφx₀ : φ x₀ = 0 :=
    (mem_frontier_iff_zero_of_defining hΩ.isOpen hV_open hφ hdef hx₀V hgrad₀).mp hx₀F
  have hφ_small : {x | |φ x| < r₀ * (η / 2)} ∈ 𝓝 x₀ := by
    have hcont : Continuous (fun x ↦ |φ x|) := hφ.continuous.abs
    exact (isOpen_lt hcont continuous_const).mem_nhds
      (by change |φ x₀| < r₀ * (η / 2); rw [hφx₀, abs_zero]; positivity)
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hφ_small
  let r₁ : ℝ := min r₀ r₂
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos hr₂_pos
  have hr₁_sub_R : Metric.ball x₀ r₁ ⊆ Metric.closedBall x₀ R := fun x hx ↦ by
    have hdist : dist x x₀ ≤ r₀ := (Metric.mem_ball.mp hx).le.trans (min_le_left _ _)
    exact Metric.mem_closedBall.mpr (by dsimp only [r₀] at hdist; linarith)
  refine ⟨r₁, fun k ↦ (2 / η) * L k, hr₁_pos,
    fun k ↦ mul_nonneg (by positivity) (hL_nn k),
    fun x hx ↦ (hR_sub (hr₁_sub_R hx)).1.1.1,
    fun k x hx ↦
      Filter.eventuallyEq_of_mem (hU_open.mem_nhds (hR_sub (hr₁_sub_R hx)).1.2) (hU_eq k),
    fun k x hx ↦ ?_⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ x + s • e
  have hγ_in : ∀ s ∈ Icc (-r₀) r₀, γ s ∈ Metric.closedBall x₀ R := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hx_le : ‖x - x₀‖ ≤ r₀ := by
      simpa [dist_eq_norm] using (Metric.mem_ball.mp hx).le.trans (min_le_left _ _)
    have hs_le : |s| ≤ r₀ := abs_le.mpr hs
    calc ‖x + s • e - x₀‖
      _ = ‖(x - x₀) + s • e‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖s • e‖ := norm_add_le _ _
      _ = ‖x - x₀‖ + |s| := by rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one]
      _ ≤ r₀ + r₀ := add_le_add hx_le hs_le
      _ = R := by dsimp only [r₀]; ring
  have hderiv_φγ : ∀ s : ℝ, HasDerivAt (fun τ ↦ φ (γ τ)) ⟪gradient φ (γ s), e⟫_ℝ s := fun s ↦ by
    have h1 : HasDerivAt γ e s := by
      simpa only [γ, one_smul] using ((hasDerivAt_id' s).smul_const e).const_add x
    have h2 :=
      ((hφ.differentiable (by norm_num) (γ s)).hasGradientAt.hasFDerivAt).comp_hasDerivAt s h1
    exact h2.congr_deriv rfl
  have hderiv_ge : ∀ s ∈ Icc (-r₀) r₀, η / 2 ≤ ⟪gradient φ (γ s), e⟫_ℝ := fun s hs ↦
    (hR_sub (hγ_in s hs)).2.le
  have hφ_x_lt : |φ x| < r₀ * (η / 2) :=
    hr₂_sub (Metric.ball_subset_ball (min_le_right _ _) hx)
  have hcont_φγ : ContinuousOn (fun s ↦ φ (γ s)) (Icc (-r₀) r₀) :=
    (hφ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  have hpos_r₀ : 0 ≤ φ (γ r₀) := by
    have hmvt := mul_sub_le_of_le_hasDerivAt hr₀_pos.le
      (hcont_φγ.mono (Icc_subset_Icc_left (by linarith)))
      (fun s _ ↦ hderiv_φγ s)
      (fun s hs ↦ hderiv_ge s ⟨by linarith [hs.1], hs.2.le⟩)
    have hγ0 : γ 0 = x := by simp [γ]
    rw [hγ0, sub_zero] at hmvt
    linarith [(abs_lt.mp hφ_x_lt).1]
  have hneg_r₀ : φ (γ (-r₀)) ≤ 0 := by
    have hmvt := mul_sub_le_of_le_hasDerivAt (by linarith : -r₀ ≤ 0)
      (hcont_φγ.mono (Icc_subset_Icc_right hr₀_pos.le))
      (fun s _ ↦ hderiv_φγ s)
      (fun s hs ↦ hderiv_ge s ⟨hs.1.le, by linarith [hs.2]⟩)
    have hγ0 : γ 0 = x := by simp [γ]
    rw [hγ0, sub_neg_eq_add, zero_add] at hmvt
    linarith [(abs_lt.mp hφ_x_lt).2]
  obtain ⟨sStar, hsStar_mem, hφ_sStar⟩ :=
    intermediate_value_Icc (by linarith : -r₀ ≤ r₀) hcont_φγ ⟨hneg_r₀, hpos_r₀⟩
  let y : EuclideanSpace ℝ (Fin 2) := γ sStar
  have hy_in : y ∈ Metric.closedBall x₀ R := hγ_in sStar hsStar_mem
  have hyS := hR_sub hy_in
  have hyF : y ∈ frontier Ω :=
    (mem_frontier_iff_zero_of_defining hΩ.isOpen hV_open hφ hdef hyS.1.1.1.1 hyS.1.1.1.2).mpr
      hφ_sStar
  have hg_y : ⟪streamVelocity (h k) y, gradient φ y⟫_ℝ = 0 :=
    inner_streamVelocity_gradient_defining_eq_zero hΩ hb hV_open hφ hdef k
      hyS.1.1.1.1 hyF hyS.1.1.1.2
  have hdist_le : (η / 2) * |sStar| ≤ |φ x| := by
    rcases le_total 0 sStar with hs_nn | hs_np
    · have hmvt := mul_sub_le_of_le_hasDerivAt hs_nn
        (hcont_φγ.mono (Icc_subset_Icc (by linarith) hsStar_mem.2))
        (fun s _ ↦ hderiv_φγ s)
        (fun s hs ↦ hderiv_ge s ⟨by linarith [hs.1], hs.2.le.trans hsStar_mem.2⟩)
      have hγ0 : γ 0 = x := by simp [γ]
      rw [hγ0, show φ (γ sStar) = 0 from hφ_sStar, sub_zero, zero_sub] at hmvt
      rw [abs_of_nonneg hs_nn]
      exact hmvt.trans (neg_le_abs _)
    · have hmvt := mul_sub_le_of_le_hasDerivAt hs_np
        (hcont_φγ.mono (Icc_subset_Icc hsStar_mem.1 hr₀_pos.le))
        (fun s _ ↦ hderiv_φγ s)
        (fun s hs ↦ hderiv_ge s ⟨hsStar_mem.1.trans hs.1.le, hs.2.le.trans hr₀_pos.le⟩)
      have hγ0 : γ 0 = x := by simp [γ]
      rw [hγ0, show φ (γ sStar) = 0 from hφ_sStar, sub_zero, zero_sub] at hmvt
      rw [abs_of_nonpos hs_np]
      exact hmvt.trans (le_abs_self _)
  have hnorm_xy : ‖x - y‖ = |sStar| := by
    have : x - y = -(sStar • e) := by simp [y, γ]
    rw [this, norm_neg, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
  have hxy_le : ‖x - y‖ ≤ (2 / η) * |φ x| := by
    rw [hnorm_xy]
    have hmul : (2 / η) * ((η / 2) * |sStar|) ≤ (2 / η) * |φ x| :=
      mul_le_mul_of_nonneg_left hdist_le (by positivity)
    have hcancel : (2 / η) * ((η / 2) * |sStar|) = |sStar| := by field_simp [hη_pos.ne']
    rwa [hcancel] at hmul
  calc |⟪streamVelocity (h k) x, gradient φ x⟫_ℝ|
    _ = |⟪streamVelocity (h k) x, gradient φ x⟫_ℝ - ⟪streamVelocity (h k) y, gradient φ y⟫_ℝ| := by
        rw [hg_y, sub_zero]
    _ ≤ L k * ‖x - y‖ := hL_le k x (hr₁_sub_R hx) y hy_in
    _ ≤ L k * ((2 / η) * |φ x|) := mul_le_mul_of_nonneg_left hxy_le (hL_nn k)
    _ = (2 / η) * L k * |φ x| := by ring

/-- Core invariance lemma: any forward Carathéodory trajectory driven by a linear combination of
the extended basis velocity fields that starts in $\overline{\Omega}$ remains in
$\overline{\Omega}$ for all $t \in [a, b]$. -/
private lemma closure_invariant_of_ae_deriv {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {w : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ}
    (hab : a ≤ b) (hx_ac : AbsolutelyContinuousOnInterval x a b)
    (hw_int : IntegrableOn (fun t ↦ ‖w t‖) (Icc a b))
    (hx_deriv : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt x (∑ k : Fin N, w t k • streamVelocity (extBasis hΩ hb k) (x t)) t)
    (hx_init : x a ∈ closure Ω) :
    ∀ t ∈ Icc a b, x t ∈ closure Ω := by
  have hx_cont : ContinuousOn x (Icc a b) := by
    simpa [uIcc_of_le hab] using hx_ac.continuousOn
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁, hxt₁⟩ := hnot
  let S : Set ℝ := {t ∈ Icc a t₁ | x t ∈ closure Ω}
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, ht₁.1⟩, hx_init⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ Icc a t₁ :=
    ⟨le_csSup hS_bdd ⟨⟨le_rfl, ht₁.1⟩, hx_init⟩, csSup_le hS_ne fun _ ht ↦ ht.1.2⟩
  have hS_closed : IsClosed S := by
    have hcont_t₁ : ContinuousOn x (Icc a t₁) := hx_cont.mono (Icc_subset_Icc_right ht₁.2)
    exact hcont_t₁.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_closure (s := Ω))
  have ht₀_S : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hxt₀_cl : x t₀ ∈ closure Ω := ht₀_S.2
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.2 fun heq ↦ hxt₁ (heq ▸ hxt₀_cl)
  have hout : ∀ t ∈ Ioc t₀ t₁, x t ∉ closure Ω := fun t ht hmem ↦
    not_lt_of_ge (le_csSup hS_bdd ⟨⟨ht₀_mem.1.trans ht.1.le, ht.2⟩, hmem⟩) ht.1
  have ht₀_ab : t₀ ∈ Icc a b := ⟨ht₀_mem.1, ht₀_mem.2.trans ht₁.2⟩
  have hxt₀_notΩ : x t₀ ∉ Ω := by
    intro hmemΩ
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hx_cont t₀ ht₀_ab).eventually (hΩ.isOpen.mem_nhds hmemΩ))
    let t' := min (t₀ + δ / 2) t₁
    have ht'_gt : t₀ < t' := lt_min (by linarith) ht₀_lt
    have ht'_le : t' ≤ t₁ := min_le_right _ _
    have ht'_dist : dist t' t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht'_gt)]
      linarith [min_le_left (t₀ + δ / 2) t₁]
    have ht'_ab : t' ∈ Icc a b := ⟨ht₀_mem.1.trans ht'_gt.le, ht'_le.trans ht₁.2⟩
    exact hout t' ⟨ht'_gt, ht'_le⟩ (subset_closure (hδ_sub ⟨ht'_dist, ht'_ab⟩))
  have hxt₀_F : x t₀ ∈ frontier Ω := by
    rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hxt₀_cl, hxt₀_notΩ⟩
  obtain ⟨U, φ, hx₀U, hφ, hfd₀, hdefU, _⟩ := hΩ.2.2.2 (x t₀) hxt₀_F
  let V : Set (EuclideanSpace ℝ (Fin 2)) := (U : Set _)
  have hV_open : IsOpen V := U.isOpen
  have hx₀V : x t₀ ∈ V := hx₀U
  have hgrad₀ : gradient φ (x t₀) ≠ 0 := gradient_ne_zero_of_fderiv_ne_zero hfd₀
  have hdef : V ∩ Ω = V ∩ {x | φ x < 0} := by rw [Set.inter_comm]; exact hdefU
  obtain ⟨r₁, C, hr₁_pos, hC_nn, hball_sub, hball_ext, hball_bound⟩ :=
    exists_ball_abs_inner_le_mul_abs_defining hΩ hb hV_open hφ hdef hx₀V hxt₀_F hgrad₀
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hx_cont t₀ ht₀_ab).eventually (Metric.ball_mem_nhds (x t₀) hr₁_pos))
  let t₂ : ℝ := min (t₀ + δ / 2) t₁
  have ht₂_gt : t₀ < t₂ := lt_min (by linarith) ht₀_lt
  have ht₂_le : t₂ ≤ t₁ := min_le_right _ _
  have hx_in_ball : ∀ t ∈ Icc t₀ t₂, x t ∈ Metric.ball (x t₀) r₁ := fun t ht ↦ by
    have ht_ab : t ∈ Icc a b := ⟨ht₀_mem.1.trans ht.1, ht.2.trans (ht₂_le.trans ht₁.2)⟩
    have htd : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2, min_le_left (t₀ + δ / 2) t₁]
    exact hδ_sub ⟨htd, ht_ab⟩
  have hφ_t₀ : φ (x t₀) = 0 :=
    (mem_frontier_iff_zero_of_defining hΩ.isOpen hV_open hφ hdef hx₀V hgrad₀).mp hxt₀_F
  have hφ_pos : ∀ t ∈ Ioc t₀ t₂, 0 < φ (x t) := fun t ht ↦ by
    have hball := hx_in_ball t ⟨ht.1.le, ht.2⟩
    have hmemV := hball_sub hball
    have hnot_cl : x t ∉ closure Ω := hout t ⟨ht.1, ht.2.trans ht₂_le⟩
    rw [mem_closure_iff_nonpos_of_defining hV_open hφ hdef hmemV.1 hmemV.2] at hnot_cl
    exact not_le.mp hnot_cl
  have hφ_nn : ∀ t ∈ Icc t₀ t₂, 0 ≤ φ (x t) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · exact hφ_t₀.ge
    · exact (hφ_pos t ⟨hlt, ht.2⟩).le
  have hsub_ab : Icc t₀ t₂ ⊆ Icc a b := Icc_subset_Icc ht₀_mem.1 (ht₂_le.trans ht₁.2)
  have hx_ac_sub : AbsolutelyContinuousOnInterval x t₀ t₂ :=
    hx_ac.mono (by rw [uIcc_of_le ht₂_gt.le, uIcc_of_le hab]; exact hsub_ab)
  have hφx_ac : AbsolutelyContinuousOnInterval (fun t ↦ φ (x t)) t₀ t₂ :=
    hx_ac_sub.comp_of_contDiffAt fun _ _ ↦ (hφ.of_le (by norm_num)).contDiffAt
  let g : ℝ → ℝ := fun t ↦
    ∑ k : Fin N, w t k * ⟪streamVelocity (extBasis hΩ hb k) (x t), gradient φ (x t)⟫_ℝ
  have hφx_deriv : ∀ᵐ t ∂volume.restrict (Icc t₀ t₂), HasDerivAt (fun s ↦ φ (x s)) (g t) t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_ab hx_deriv] with t ht
    have hcomp :=
      ((hφ.differentiable (by norm_num) (x t)).hasGradientAt.hasFDerivAt).comp_hasDerivAt t ht
    refine hcomp.congr_deriv ?_
    change ⟪gradient φ (x t),
      ∑ k : Fin N, w t k • streamVelocity (extBasis hΩ hb k) (x t)⟫_ℝ = g t
    simp only [g, inner_sum, inner_smul_right, real_inner_comm]
  have hg_int : IntegrableOn g (Icc t₀ t₂) := by
    have hM_bound : ∀ k : Fin N, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc t₀ t₂,
        |⟪streamVelocity (extBasis hΩ hb k) (x t), gradient φ (x t)⟫_ℝ| ≤ M := fun k ↦ by
      have hcont_k : ContinuousOn
          (fun t ↦ |⟪streamVelocity (extBasis hΩ hb k) (x t), gradient φ (x t)⟫_ℝ|)
          (Icc t₀ t₂) := by
        have hv_eq : streamVelocity (extBasis hΩ hb k) =
            fun y ↦ symplecticJ (gradient (extBasis hΩ hb k) y) :=
          funext fun y ↦ streamVelocity_def _ y
        have hv_cont : Continuous (streamVelocity (extBasis hΩ hb k)) := by
          rw [hv_eq]
          exact symplecticJ.continuous.comp
            (((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.continuous).comp
              ((contDiff_extBasis hΩ hb k).continuous_fderiv (by simp)))
        have hgp_cont : Continuous (gradient φ) :=
          ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.continuous).comp
            (hφ.continuous_fderiv (by norm_num))
        exact ((hv_cont.comp_continuousOn (hx_cont.mono hsub_ab)).inner
          (hgp_cont.comp_continuousOn (hx_cont.mono hsub_ab))).abs
      obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hcont_k
      exact ⟨max M₀ 0, le_max_right _ _, fun t ht ↦ (hM₀ ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩
    choose Mk hMk_nn hMk_le using hM_bound
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Icc t₀ t₂)) := by
      have hderiv_eq : (fun t ↦ deriv (fun s ↦ φ (x s)) t) =ᵐ[volume.restrict (Icc t₀ t₂)] g := by
        filter_upwards [hφx_deriv] with t ht; exact ht.deriv
      have hderiv_int : IntegrableOn (deriv (fun s ↦ φ (x s))) (Icc t₀ t₂) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht₂_gt.le).mp hφx_ac.intervalIntegrable_deriv
      exact hderiv_int.aestronglyMeasurable.congr hderiv_eq
    refine Integrable.mono' ((hw_int.mono_set hsub_ab).const_mul (∑ k : Fin N, Mk k)) hg_meas ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [Real.norm_eq_abs]
    calc |g t|
      _ ≤ ∑ k : Fin N, |w t k * ⟪streamVelocity (extBasis hΩ hb k) (x t), gradient φ (x t)⟫_ℝ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin N, ‖w t‖ * Mk k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (PiLp.norm_apply_le (w t) k) (hMk_le k t ht) (abs_nonneg _)
            (norm_nonneg _)
      _ = (∑ k : Fin N, Mk k) * ‖w t‖ := by rw [← Finset.mul_sum, mul_comm]
  have hφx_int_eq :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht₂_gt.le
      hg_int).mp ⟨hφx_ac, hφx_deriv⟩
  let K : ℝ → ℝ := fun t ↦ (∑ k : Fin N, C k) * ‖w t‖
  have hK_int : IntegrableOn K (Icc t₀ t₂) := (hw_int.mono_set hsub_ab).const_mul _
  have hK_nn : ∀ᵐ t ∂volume.restrict (Icc t₀ t₂), 0 ≤ K t :=
    Eventually.of_forall fun t ↦ mul_nonneg (Finset.sum_nonneg fun k _ ↦ hC_nn k) (norm_nonneg _)
  have hgr : ∀ t ∈ Icc t₀ t₂, φ (x t) ≤ 0 + ∫ s in t₀..t, K s * φ (x s) := by
    intro t ht
    rw [zero_add, hφx_int_eq t ht, hφ_t₀, zero_add]
    have hg_i : IntervalIntegrable g volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hg_int.mono_set (Icc_subset_Icc_right ht.2))
    have hKφ_i : IntervalIntegrable (fun s ↦ K s * φ (x s)) volume t₀ t := by
      have hcont_φx : ContinuousOn (fun s ↦ φ (x s)) (Icc t₀ t₂) :=
        hφ.continuous.comp_continuousOn (hx_cont.mono hsub_ab)
      obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.bddAbove_image hcont_φx.abs
      have hKφ_int : IntegrableOn (fun s ↦ K s * φ (x s)) (Icc t₀ t₂) := by
        refine Integrable.mono' (hK_int.const_mul (max Mφ 0))
          (hK_int.aestronglyMeasurable.mul (hcont_φx.aestronglyMeasurable measurableSet_Icc)) ?_
        rw [ae_restrict_iff' measurableSet_Icc]
        refine Eventually.of_forall fun s hs ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
          (mul_nonneg (Finset.sum_nonneg fun k _ ↦ hC_nn k) (norm_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((hMφ ⟨s, hs, rfl⟩).trans (le_max_left _ _))
          (mul_nonneg (Finset.sum_nonneg fun k _ ↦ hC_nn k) (norm_nonneg _))
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hKφ_int.mono_set (Icc_subset_Icc_right ht.2))
    refine intervalIntegral.integral_mono_on ht.1 hg_i hKφ_i fun s hs ↦ ?_
    have hs₂ : s ∈ Icc t₀ t₂ := ⟨hs.1, hs.2.trans ht.2⟩
    have hball := hx_in_ball s hs₂
    have hvel_eq : ∀ k : Fin N,
        streamVelocity (extBasis hΩ hb k) (x s) = streamVelocity (h k) (x s) := fun k ↦ by
      simp only [streamVelocity_def, gradient, (hball_ext k (x s) hball).fderiv_eq]
    calc g s
      _ ≤ |g s| := le_abs_self _
      _ ≤ ∑ k : Fin N, |w s k * ⟪streamVelocity (extBasis hΩ hb k) (x s), gradient φ (x s)⟫_ℝ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin N, ‖w s‖ * (C k * φ (x s)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, hvel_eq k]
          have hle := hball_bound k (x s) hball
          rw [abs_of_nonneg (hφ_nn s hs₂)] at hle
          exact mul_le_mul (PiLp.norm_apply_le (w s) k) hle (abs_nonneg _) (norm_nonneg _)
      _ = K s * φ (x s) := by
          simp only [K, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hle_zero := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (hφ.continuous.comp_continuousOn (hx_cont.mono hsub_ab)) hK_int hK_nn hgr t₂
    (right_mem_Icc.mpr ht₂_gt.le)
  rw [zero_mul] at hle_zero
  have hle_zero' : φ (x t₂) ≤ 0 := hle_zero
  linarith [hφ_pos t₂ ⟨ht₂_gt, le_rfl⟩]

/-- **Flow invariance of $\overline{\Omega}$** (Theorem `prop:H3`(i), Step 2): for every
$x_0 \in \overline{\Omega}$ and $t \in [0, T]$, the Hamiltonian flow satisfies
$\Phi_\psi(t; x_0) \in \overline{\Omega}$. -/
theorem hamiltonianFlow_mem_closure {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ closure Ω)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    hamiltonianFlow hΩ hb hT u t x₀ ∈ closure Ω :=
  closure_invariant_of_ae_deriv hΩ hb hT
    (absolutelyContinuousOnInterval_hamiltonianFlow hΩ hb hT u x₀)
    (integrableOn_norm_control u)
    (by
      filter_upwards [ae_hasDerivAt_hamiltonianFlow_ext hΩ hb hT u x₀] with τ hτ
      simpa only [extVelocityField_def] using hτ)
    (by rw [hamiltonianFlow_zero]; exact hx₀) t ht

/-- Backward flow invariance of $\overline{\Omega}$: for every $x \in \overline{\Omega}$ and
$t \in [0, T]$, $\Phi_\psi(t; \cdot)^{-1}(x) \in \overline{\Omega}$. -/
theorem hamiltonianFlowInv_mem_closure {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) {t : ℝ} (ht : t ∈ Icc 0 T)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω) :
    hamiltonianFlowInv hΩ hb hT u ht x ∈ closure Ω := by
  let x₀ := hamiltonianFlowInv hΩ hb hT u ht x
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ hamiltonianFlow hΩ hb hT u τ x₀
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ y (t - r)
  have hf := (isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT u).choose_spec.2
  have hmap_Icc : MapsTo (fun r : ℝ ↦ t - r) (Icc 0 t) (Icc 0 t) := fun r hr ↦
    ⟨sub_nonneg.mpr hr.2, sub_le_self t hr.1⟩
  have hmp : MeasurePreserving (fun r : ℝ ↦ t - r)
      (volume.restrict (Icc 0 t)) (volume.restrict (Icc 0 t)) := by
    have hvol := Measure.measurePreserving_sub_left volume t
    have hpre : (fun r : ℝ ↦ t - r) ⁻¹' Icc 0 t = Icc 0 t := by
      ext r; simp only [mem_preimage, mem_Icc]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    refine ⟨hvol.measurable, ?_⟩
    conv_lhs => rw [← hpre]
    rw [← Measure.restrict_map hvol.measurable measurableSet_Icc, hvol.map_eq]
  have hw_int : IntegrableOn (fun r ↦ ‖-(u (t - r))‖) (Icc 0 t) := by
    have h1 : Integrable (fun r ↦ ‖u r‖) (volume.restrict (Icc 0 t)) :=
      (integrableOn_norm_control u).mono_set (Icc_subset_Icc_right ht.2)
    have h2 := hmp.integrable_comp_of_integrable h1
    change Integrable (fun r ↦ ‖-(u (t - r))‖) (volume.restrict (Icc 0 t))
    simpa only [Function.comp_def, norm_neg] using h2
  have hy_int_all : IntegrableOn (fun τ ↦ extVelocityField hΩ hb u τ (y τ)) (Icc 0 T) :=
    hf.integrableOn_comp (continuousOn_hamiltonianFlow hΩ hb hT u x₀)
  have hy_int_t : IntegrableOn (fun τ ↦ extVelocityField hΩ hb u τ (y τ)) (Icc 0 t) :=
    hy_int_all.mono_set (Icc_subset_Icc_right ht.2)
  have hz_int : IntegrableOn (fun r ↦ -extVelocityField hΩ hb u (t - r) (z r)) (Icc 0 t) :=
    (hmp.integrable_comp_of_integrable hy_int_t).neg
  have hz_eq : ∀ r ∈ Icc 0 t,
      z r = z 0 + ∫ s in (0 : ℝ)..r, -extVelocityField hΩ hb u (t - s) (z s) := by
    intro r hr
    have hcomp : (∫ s in (0 : ℝ)..r, -extVelocityField hΩ hb u (t - s) (z s)) =
        -∫ τ in (t - r)..t, extVelocityField hΩ hb u τ (y τ) := by
      rw [intervalIntegral.integral_neg]; congr 1
      simpa only [z, sub_zero] using
        intervalIntegral.integral_comp_sub_left
          (fun τ ↦ extVelocityField hΩ hb u τ (y τ)) t (a := 0) (b := r)
    have hsplit : (∫ τ in (0 : ℝ)..(t - r), extVelocityField hΩ hb u τ (y τ)) +
        (∫ τ in (t - r)..t, extVelocityField hΩ hb u τ (y τ)) =
        ∫ τ in (0 : ℝ)..t, extVelocityField hΩ hb u τ (y τ) :=
      intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (sub_nonneg.mpr hr.2)).mpr
          (hy_int_t.mono_set (Icc_subset_Icc_right (sub_le_self t hr.1))))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (sub_le_self t hr.1)).mpr
          (hy_int_t.mono_set (Icc_subset_Icc_left (sub_nonneg.mpr hr.2))))
    have hy_tr : y (t - r) = x₀ + ∫ τ in (0 : ℝ)..(t - r), extVelocityField hΩ hb u τ (y τ) :=
      hamiltonianFlow_eq_add_intervalIntegral_ext hΩ hb hT u x₀
        ⟨sub_nonneg.mpr hr.2, (sub_le_self t hr.1).trans ht.2⟩
    have hy_t : y t = x₀ + ∫ τ in (0 : ℝ)..t, extVelocityField hΩ hb u τ (y τ) :=
      hamiltonianFlow_eq_add_intervalIntegral_ext hΩ hb hT u x₀ ht
    change y (t - r) = y (t - 0) + _
    rw [sub_zero, hcomp, hy_tr, hy_t, ← hsplit]
    abel
  obtain ⟨hz_ac, hz_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht.1
      hz_int).mpr hz_eq
  have hz0_cl : z 0 ∈ closure Ω := by
    change hamiltonianFlow hΩ hb hT u (t - 0) x₀ ∈ closure Ω
    rw [sub_zero, hamiltonianFlow_hamiltonianFlowInv hΩ hb hT u ht x]
    exact hx
  have hres := closure_invariant_of_ae_deriv hΩ hb ht.1 hz_ac hw_int
    (by
      filter_upwards [hz_deriv] with r hr
      have hneg : -extVelocityField hΩ hb u (t - r) (z r) =
          ∑ k : Fin N, (-(u (t - r))) k • streamVelocity (extBasis hΩ hb k) (z r) := by
        rw [extVelocityField_def, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by simp [neg_smul]
      rwa [hneg] at hr)
    hz0_cl t (right_mem_Icc.mpr ht.1)
  simpa only [z, y, sub_self, hamiltonianFlow_zero] using hres

/-- Bijectivity of the Hamiltonian flow map $\Phi_\psi(t; \cdot) : \overline{\Omega} \to
\overline{\Omega}$ for every $t \in [0, T]$. -/
theorem hamiltonianFlow_bijOn_closure {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    BijOn (hamiltonianFlow hΩ hb hT u t) (closure Ω) (closure Ω) := by
  refine ⟨fun x hx ↦ hamiltonianFlow_mem_closure hΩ hb hT u hx ht,
    fun x₁ _ x₂ _ heq ↦ ?_, fun y hy ↦ ?_⟩
  · have h1 := hamiltonianFlowInv_hamiltonianFlow hΩ hb hT u ht x₁
    have h2 := hamiltonianFlowInv_hamiltonianFlow hΩ hb hT u ht x₂
    rw [← h1, heq, h2]
  · exact ⟨hamiltonianFlowInv hΩ hb hT u ht y,
      hamiltonianFlowInv_mem_closure hΩ hb hT u ht hy,
      hamiltonianFlow_hamiltonianFlowInv hΩ hb hT u ht y⟩

/-- On $\overline{\Omega}$, the Hamiltonian flow satisfies the exact un-cut-off integral equation
$\Phi_\psi(t; x_0) = x_0 +
\int_0^t \sum_{k=1}^N u_k(\tau)\,J\nabla h_k(\Phi_\psi(\tau; x_0))\,d\tau$. -/
theorem hamiltonianFlow_eq_add_intervalIntegral {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ closure Ω)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    hamiltonianFlow hΩ hb hT u t x₀ =
      x₀ + ∫ τ in (0 : ℝ)..t,
        ∑ k : Fin N, u τ k • streamVelocity (h k) (hamiltonianFlow hΩ hb hT u τ x₀) := by
  rw [hamiltonianFlow_eq_add_intervalIntegral_ext hΩ hb hT u x₀ ht]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le ht.1] at hτ
  exact extVelocityField_eq_on_closure hΩ hb u τ
    (hamiltonianFlow_mem_closure hΩ hb hT u hx₀ ⟨hτ.1, hτ.2.trans ht.2⟩)

/-- Almost-everywhere differential equation satisfied by $\Phi_\psi(\cdot; x_0)$ on $[0, T]$ for
$x_0 \in \overline{\Omega}$. -/
theorem ae_hasDerivAt_hamiltonianFlow {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ closure Ω) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun τ ↦ hamiltonianFlow hΩ hb hT u τ x₀)
        (∑ k : Fin N, u t k • streamVelocity (h k) (hamiltonianFlow hΩ hb hT u t x₀)) t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
    (ae_hasDerivAt_hamiltonianFlow_ext hΩ hb hT u x₀)] with t ht hmem
  have heq := extVelocityField_eq_on_closure hΩ hb u t
    (hamiltonianFlow_mem_closure hΩ hb hT u hx₀ hmem)
  exact (ht hmem).congr_deriv heq

/-- Cutoff-independent uniqueness of the Hamiltonian flow on $\overline{\Omega}$: any continuous
trajectory $x : [0, T] \to \overline{\Omega}$ solving the un-cut-off integral equation coincides
with `hamiltonianFlow` on $[0, T]$. -/
theorem hamiltonianFlow_unique {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_cl : ∀ t ∈ Icc 0 T, x t ∈ closure Ω)
    (hx_sol : ∀ t ∈ Icc 0 T,
      x t = x₀ + ∫ τ in (0 : ℝ)..t, ∑ k : Fin N, u τ k • streamVelocity (h k) (x τ)) :
    EqOn x (fun t ↦ hamiltonianFlow hΩ hb hT u t x₀) (Icc 0 T) := by
  have hf := (isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT u).choose_spec.2
  have hx0 : x 0 = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hx_sol 0 (left_mem_Icc.mpr hT)
  have hx_ext : ∀ t ∈ Icc 0 T,
      x t = x 0 + ∫ τ in (0 : ℝ)..t, extVelocityField hΩ hb u τ (x τ) := fun t ht ↦ by
    rw [hx0, hx_sol t ht]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ
    exact (extVelocityField_eq_on_closure hΩ hb u τ (hx_cl τ ⟨hτ.1, hτ.2.trans ht.2⟩)).symm
  have hflow_ext : ∀ t ∈ Icc 0 T,
      hamiltonianFlow hΩ hb hT u t x₀ =
        hamiltonianFlow hΩ hb hT u 0 x₀ +
          ∫ τ in (0 : ℝ)..t,
            extVelocityField hΩ hb u τ (hamiltonianFlow hΩ hb hT u τ x₀) := fun t ht ↦ by
    rw [hamiltonianFlow_zero]
    exact hamiltonianFlow_eq_add_intervalIntegral_ext hΩ hb hT u x₀ ht
  intro t ht
  have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral hf hx_cont
    (continuousOn_hamiltonianFlow hΩ hb hT u x₀)
    (hf.integrableOn_comp (continuousOn_hamiltonianFlow hΩ hb hT u x₀))
    hx_ext hflow_ext t ht
  simp only [hx0, hamiltonianFlow_zero, sub_self, norm_zero, intervalIntegral.integral_zero,
    add_zero, zero_mul] at hbound
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hbound)

end BoundaryInvariance

end Papers.arxiv_2605_04688
