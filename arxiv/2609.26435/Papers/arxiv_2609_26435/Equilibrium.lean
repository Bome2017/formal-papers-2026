module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Geissler, Shreya Jha, Ricardo
   Baptista, Benjamin Peherstorfer, "One-Step Generative Surrogate Models via Block-Triangular
   Joint Drifting", arXiv:2609.26435 (v1), https://arxiv.org/abs/2609.26435v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26435.Defs
public import Papers.arxiv_2609_26435.DriftingField
public import Papers.arxiv_2609_26435.FirstVariation
public import Papers.arxiv_2609_26435.PotentialVariation

import Mathlib.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.SameDerivative
import TauCeti.MeasureTheory.OptimalTransport.Brenier

/-!
# Zero-Temperature Equilibrium Characterization of Projected Joint Drifting

Formalizes Theorem 1 of `arXiv:2609.26435v1`: for
unregularized (`ε = 0`) quadratic Sinkhorn drifting on `Joint n = WithLp 2 (State n × State n)`,
within the class of `P₂` joint distributions having a fixed first marginal `μ_t` and positive
bounded Lebesgue densities on a bounded open convex product domain `Ω₁ × Ω₂`, the second-block
projected drifting field `projectedDriftField 0 p_t q` vanishes `q`-almost everywhere if and only
if `q = p_t`.

## Main declarations

- `Papers.arxiv_2609_26435.projectedEquilibriumW2`: Theorem 1.
- `Papers.arxiv_2609_26435.exists_nontrivial_projectedEquilibriumW2`: joint-hypothesis
  non-vacuity witness on a non-degenerate product ball in `Joint 1`.

## Source correspondence

- `maintext.tex` (`arXiv:2609.26435v1`), Section 3.5:
  - Theorem 1 (`\label{thm:ProjectedEquilibriumW2}`, lines 350–601): `projectedEquilibriumW2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2609_26435

section EquilibriumW2

private lemma open_bdd_convex_prod_joint {n : ℕ} {Ω₁ Ω₂ : Set (State n)}
    (hΩ₁_open : IsOpen Ω₁) (hΩ₁_bdd : Bornology.IsBounded Ω₁) (hΩ₁_conv : Convex ℝ Ω₁)
    (hΩ₂_open : IsOpen Ω₂) (hΩ₂_bdd : Bornology.IsBounded Ω₂) (hΩ₂_conv : Convex ℝ Ω₂) :
    let Ω : Set (Joint n) := (WithLp.toLp 2) '' (Ω₁ ×ˢ Ω₂)
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧
      closure Ω = (WithLp.toLp 2) '' (closure Ω₁ ×ˢ closure Ω₂) := by
  intro Ω
  let e : Joint n ≃ₜ State n × State n :=
    (WithLp.linearEquiv 2 ℝ (State n × State n)).toContinuousLinearEquiv.toHomeomorph
  have hpre : Ω = e ⁻¹' (Ω₁ ×ˢ Ω₂) := by
    ext z
    simp only [Ω, e, Set.mem_image, Set.mem_preimage, Set.mem_prod,
      ContinuousLinearEquiv.coe_toHomeomorph]
    constructor
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      exact hxy
    · intro hxy
      exact ⟨WithLp.ofLp z, hxy, rfl⟩
  have hopen : IsOpen Ω := hpre ▸ (hΩ₁_open.prod hΩ₂_open).preimage e.continuous
  have hbdd : Bornology.IsBounded Ω := by
    obtain ⟨R₁, hR₁⟩ := hΩ₁_bdd.subset_closedBall (0 : State n)
    obtain ⟨R₂, hR₂⟩ := hΩ₂_bdd.subset_closedBall (0 : State n)
    refine (Metric.isBounded_closedBall (x := (0 : Joint n))
      (r := max R₁ 0 + max R₂ 0)).subset ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx' : ‖x‖ ≤ max R₁ 0 := by
      have := hR₁ hx
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    have hy' : ‖y‖ ≤ max R₂ 0 := by
      have := hR₂ hy
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    have hsq : ‖WithLp.toLp 2 (x, y)‖ ^ 2 ≤ (max R₁ 0 + max R₂ 0) ^ 2 := by
      rw [norm_toLp_joint_sq]
      nlinarith [norm_nonneg x, norm_nonneg y, le_max_right R₁ 0, le_max_right R₂ 0]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have hconv : Convex ℝ Ω := by
    let L : (State n × State n) →ₗ[ℝ] Joint n :=
      (WithLp.linearEquiv 2 ℝ (State n × State n)).symm.toLinearMap
    have himg : Ω = L '' (Ω₁ ×ˢ Ω₂) := rfl
    rw [himg]
    exact (hΩ₁_conv.prod hΩ₂_conv).linear_image L
  have hcl : closure Ω = (WithLp.toLp 2) '' (closure Ω₁ ×ˢ closure Ω₂) := by
    have himg : Ω = e.symm '' (Ω₁ ×ˢ Ω₂) := rfl
    rw [himg, ← e.symm.image_closure, closure_prod_eq]
    rfl
  exact ⟨hopen, hbdd, hconv, hcl⟩

private lemma fst_volume_absolutelyContinuous {n : ℕ} {ν : Measure (Joint n)}
    (hν : ν ≪ volume) : ν.map (firstBlockProj n) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
  rw [Measure.map_apply (measurable_firstBlockProj n) hs]
  refine hν ?_
  have hpre : (firstBlockProj n) ⁻¹' s = (WithLp.ofLp) ⁻¹' (s ×ˢ Set.univ) := by
    ext z
    simp [firstBlockProj_apply]
  rw [hpre, (WithLp.volume_preserving_ofLp (State n) (State n)).measure_preimage
    (hs.prod MeasurableSet.univ).nullMeasurableSet]
  have hprod : (volume : Measure (State n × State n)) =
      (volume : Measure (State n)).prod (volume : Measure (State n)) :=
    Measure.volume_eq_prod _ _
  rw [hprod, Measure.prod_prod, hvol, zero_mul]

private lemma gradient_slice_snd_eq {n : ℕ} {u : Joint n → ℝ} {y₁ y₂ : State n}
    (hu : DifferentiableAt ℝ u (WithLp.toLp 2 (y₁, y₂))) :
    gradient (fun x₂ : State n ↦ u (WithLp.toLp 2 (y₁, x₂))) y₂ =
      secondBlockProj n (gradient u (WithLp.toLp 2 (y₁, y₂))) := by
  let ι₂ : State n →L[ℝ] Joint n :=
    (WithLp.linearEquiv 2 ℝ (State n × State n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
      |>.comp (ContinuousLinearMap.inr ℝ (State n) (State n))
  have haff : ∀ x₂ : State n, WithLp.toLp 2 (y₁, x₂) = WithLp.toLp 2 (y₁, 0) + ι₂ x₂ := by
    intro x₂
    apply (WithLp.equiv 2 (State n × State n)).injective
    simp [ι₂]
  have hι₂_deriv : HasFDerivAt (fun x₂ : State n ↦ WithLp.toLp 2 (y₁, x₂)) ι₂ y₂ := by
    have h1 : HasFDerivAt (fun x₂ : State n ↦ WithLp.toLp 2 (y₁, 0) + ι₂ x₂) ι₂ y₂ :=
      (ι₂.hasFDerivAt).const_add _
    simpa only [funext haff] using h1
  have hcomp : HasFDerivAt (fun x₂ : State n ↦ u (WithLp.toLp 2 (y₁, x₂)))
      ((fderiv ℝ u (WithLp.toLp 2 (y₁, y₂))).comp ι₂) y₂ :=
    hu.hasFDerivAt.comp y₂ hι₂_deriv
  apply (InnerProductSpace.toDual ℝ (State n)).injective
  rw [toDual_gradient, hcomp.fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
  simp [ι₂, secondBlockProj_apply]

private lemma gradient_add_half_norm_sq_eq {n : ℕ} {h : State n → ℝ} {y₁ y₂ : State n}
    (hh : DifferentiableAt ℝ h y₁) :
    DifferentiableAt ℝ (fun z : Joint n ↦ h (firstBlockProj n z) + ‖secondBlockProj n z‖ ^ 2 / 2)
      (WithLp.toLp 2 (y₁, y₂)) ∧
    gradient (fun z : Joint n ↦ h (firstBlockProj n z) + ‖secondBlockProj n z‖ ^ 2 / 2)
      (WithLp.toLp 2 (y₁, y₂)) = WithLp.toLp 2 (gradient h y₁, y₂) := by
  let z₀ : Joint n := WithLp.toLp 2 (y₁, y₂)
  have h1' : HasFDerivAt h (fderiv ℝ h y₁) (firstBlockProj n z₀) := by
    dsimp only [z₀]
    rw [firstBlockProj_apply]
    exact hh.hasFDerivAt
  have hd₁ : HasFDerivAt (fun z : Joint n ↦ h (firstBlockProj n z))
      ((fderiv ℝ h y₁).comp (firstBlockProj n)) z₀ :=
    h1'.comp z₀ (firstBlockProj n).hasFDerivAt
  have hq : HasFDerivAt (fun x : State n ↦ ‖x‖ ^ 2 / 2) (innerSL ℝ y₂) y₂ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have heq : (fun v : State n ↦ ‖y₂ + v‖ ^ 2 / 2 - ‖y₂‖ ^ 2 / 2 - innerSL ℝ y₂ v) =
        fun v : State n ↦ ‖v‖ ^ 2 / 2 := by
      ext v
      rw [norm_add_sq_real, innerSL_apply_apply]
      ring
    rw [heq, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : State n) (by positivity : (0 : ℝ) < 2 * c)] with v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : ‖v‖ ^ 2 ≤ (2 * c) * ‖v‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hv.le (norm_nonneg v)
    linarith
  have hq' : HasFDerivAt (fun x : State n ↦ ‖x‖ ^ 2 / 2) (innerSL ℝ y₂) (secondBlockProj n z₀) := by
    dsimp only [z₀]
    rw [secondBlockProj_apply]
    exact hq
  have hd₂ : HasFDerivAt (fun z : Joint n ↦ ‖secondBlockProj n z‖ ^ 2 / 2)
      ((innerSL ℝ y₂).comp (secondBlockProj n)) z₀ :=
    hq'.comp z₀ (secondBlockProj n).hasFDerivAt
  have hsum : HasFDerivAt (fun z : Joint n ↦ h (firstBlockProj n z) + ‖secondBlockProj n z‖ ^ 2 / 2)
      ((fderiv ℝ h y₁).comp (firstBlockProj n) + (innerSL ℝ y₂).comp (secondBlockProj n)) z₀ :=
    hd₁.add hd₂
  refine ⟨hsum.differentiableAt, ?_⟩
  apply (InnerProductSpace.toDual ℝ (Joint n)).injective
  rw [toDual_gradient, hsum.fderiv]
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
  simp [firstBlockProj_apply, secondBlockProj_apply, WithLp.prod_inner_apply]

private lemma gradient_eq_of_eqOn_nhds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) {f g : E → ℝ}
    (heq : U.EqOn f g) (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ g x ∧ gradient g x = gradient f x := by
  have h_ev : g =ᶠ[𝓝 x] f := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ (heq hy).symm
  have hg : DifferentiableAt ℝ g x := hf.congr_of_eventuallyEq h_ev
  refine ⟨hg, ?_⟩
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, toDual_gradient, h_ev.fderiv_eq]

private lemma eqOn_open_of_ae_volume_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : Set E} (hU : IsOpen U) {f g : E → ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hae : f =ᵐ[volume.restrict U] g) : U.EqOn f g := by
  intro x hx
  by_contra hne
  have hopen_diff : IsOpen ({y ∈ U | f y ≠ g y}) := by
    have hpre : {y ∈ U | f y ≠ g y} = U ∩ (fun y ↦ (f y, g y)) ⁻¹' {p : ℝ × ℝ | p.1 ≠ p.2} := rfl
    rw [hpre]
    exact ContinuousOn.isOpen_inter_preimage (hf.prodMk hg) hU
      (isOpen_ne_fun continuous_fst continuous_snd)
  have hpos : 0 < volume ({y ∈ U | f y ≠ g y}) :=
    hopen_diff.measure_pos volume ⟨x, hx, hne⟩
  have hzero : volume ({y ∈ U | f y ≠ g y}) = 0 := by
    have hr : (volume.restrict U) {y | f y ≠ g y} = 0 := ae_iff.1 hae
    rwa [Measure.restrict_apply' hU.measurableSet, Set.inter_comm] at hr
  exact hpos.ne' hzero

/-- **Theorem 1 (`\label{thm:ProjectedEquilibriumW2}`, zero-temperature equilibrium characterization
of projected joint drifting)**: fix `ε = 0` and a time step `t`, and let `p_t, q ∈ P₂(Joint n)`
have the same first marginal `μ_t` and be supported on the closure of `Ω₁ × Ω₂` for bounded, open,
convex sets `Ω₁, Ω₂ ⊆ State n`, with Lebesgue densities bounded above and bounded away from zero
on `Ω₁ × Ω₂` (`\eqref{eq:BoundedDensities}`). Then the projected drifting field
`projectedDriftField 0 p_t q` vanishes `measureOf q`-almost everywhere if and only if `q = p_t`. -/
theorem projectedEquilibriumW2 {n : ℕ}
    {Ω₁ Ω₂ : Set (State n)}
    (hΩ₁_open : IsOpen Ω₁) (hΩ₁_bdd : Bornology.IsBounded Ω₁) (hΩ₁_conv : Convex ℝ Ω₁)
    (hΩ₂_open : IsOpen Ω₂) (hΩ₂_bdd : Bornology.IsBounded Ω₂) (hΩ₂_conv : Convex ℝ Ω₂)
    {q p_t : TauCeti.WassersteinSpace 2 (Joint n)} {μ_t : Measure (State n)}
    (hq_fst : (measureOf q).map (firstBlockProj n) = μ_t)
    (hp_fst : (measureOf p_t).map (firstBlockProj n) = μ_t)
    (hq_supp : (measureOf q) (closure ((WithLp.toLp 2) '' (Ω₁ ×ˢ Ω₂)))ᶜ = 0)
    (hp_supp : (measureOf p_t) (closure ((WithLp.toLp 2) '' (Ω₁ ×ˢ Ω₂)))ᶜ = 0)
    (hq_ac : measureOf q ≪ volume) (hp_ac : measureOf p_t ≪ volume)
    {c_lo c_hi : ℝ≥0} (hc_lo : 0 < c_lo)
    (hq_lo : ∀ᵐ y ∂volume, y ∈ (WithLp.toLp 2) '' (Ω₁ ×ˢ Ω₂) →
      (c_lo : ℝ≥0∞) ≤ (measureOf q).rnDeriv volume y)
    (_hq_hi : ∀ᵐ y ∂volume, y ∈ (WithLp.toLp 2) '' (Ω₁ ×ˢ Ω₂) →
      (measureOf q).rnDeriv volume y ≤ (c_hi : ℝ≥0∞))
    (hp_lo : ∀ᵐ y ∂volume, y ∈ (WithLp.toLp 2) '' (Ω₁ ×ˢ Ω₂) →
      (c_lo : ℝ≥0∞) ≤ (measureOf p_t).rnDeriv volume y)
    (_hp_hi : ∀ᵐ y ∂volume, y ∈ (WithLp.toLp 2) '' (Ω₁ ×ˢ Ω₂) →
      (measureOf p_t).rnDeriv volume y ≤ (c_hi : ℝ≥0∞)) :
    (∀ᵐ y ∂measureOf q, projectedDriftField 0 p_t q y = 0) ↔ q = p_t := by
  let Ω : Set (Joint n) := (WithLp.toLp 2) '' (Ω₁ ×ˢ Ω₂)
  obtain ⟨hΩ_open, hΩ_bdd, hΩ_conv, hΩ_cl⟩ :=
    open_bdd_convex_prod_joint hΩ₁_open hΩ₁_bdd hΩ₁_conv hΩ₂_open hΩ₂_bdd hΩ₂_conv
  constructor
  · -- Converse direction: `PV⁰_{p_t, q} = 0` `q`-a.e. implies `q = p_t`
    intro hproj_zero
    -- Step 1: Represent `V⁰_{p_t, q} = ∇u - id` for a finite convex potential `u`
    obtain ⟨u, hu_conv, hgrad_law, _, hdrift⟩ :=
      exists_convex_potential_driftField_zero hΩ_open hΩ_bdd hΩ_conv hΩ_open hΩ_bdd hΩ_conv
        hq_supp hq_ac hc_lo hq_lo hp_supp hp_ac hc_lo hp_lo
    -- Step 2: Show `secondBlockProj n (gradient u y) = secondBlockProj n y` `volume`-a.e. on `Ω`
    have hT2_q : ∀ᵐ y ∂measureOf q,
        secondBlockProj n (gradient u y) = secondBlockProj n y := by
      filter_upwards [hproj_zero, hdrift] with y hpy hdy
      rw [projectedDriftField_def, hdy, map_sub] at hpy
      have hsub0 : blockSecondProj n (gradient u y) = blockSecondProj n y := sub_eq_zero.1 hpy
      have h1 := congrArg (secondBlockProj n) hsub0
      simpa only [secondBlockProj_blockSecondProj] using h1
    have hT2_vol : ∀ᵐ y ∂volume.restrict Ω,
        secondBlockProj n (gradient u y) = secondBlockProj n y :=
      (ae_volume_restrict_le_of_rnDeriv_ge hc_lo hq_lo).ae_le hT2_q
    -- Rademacher differentiability of `u` `volume`-a.e.
    have hu_epi : Convex ℝ {p : Joint n × ℝ | (u p.1 : EReal) ≤ p.2} := by
      simpa only [EReal.coe_le_coe_iff, Set.mem_univ, true_and] using hu_conv.convex_epigraph
    have hu_diff_vol : ∀ᵐ y ∂volume, DifferentiableAt ℝ u y := by
      filter_upwards [TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal (μ := volume)
        hu_epi (fun _ ↦ EReal.coe_ne_bot _)] with y hy
      have hdy := (hy (EReal.coe_ne_top _)).2
      have hfun : (fun x' ↦ ((u x' : EReal)).toReal) = u := funext fun _ ↦ rfl
      rwa [hfun] at hdy
    -- Nonemptiness of `Ω₁` and `Ω₂`
    have hΩ_ne : Ω.Nonempty := by
      have hcl_ne : (closure Ω).Nonempty := nonempty_of_measure_compl_eq_zero hq_supp
      rwa [closure_nonempty_iff] at hcl_ne
    obtain ⟨y₀, ⟨y₁₀, y₂₀⟩, ⟨hy₁₀, hy₂₀⟩, rfl⟩ := hΩ_ne
    -- Step 3: Slice `u(y₁, ·)` on `Ω₂` for `volume`-a.e. `y₁ ∈ Ω₁` via `SameDerivative`
    have hbad_null : (volume : Measure (State n × State n))
        {p : State n × State n | p ∈ Ω₁ ×ˢ Ω₂ ∧
          ¬(DifferentiableAt ℝ u (WithLp.toLp 2 p) ∧
            secondBlockProj n (gradient u (WithLp.toLp 2 p)) = p.2)} = 0 := by
      have hnull_pre : (volume : Measure (Joint n)) ((WithLp.ofLp) ⁻¹'
          {p : State n × State n | p ∈ Ω₁ ×ˢ Ω₂ ∧
            ¬(DifferentiableAt ℝ u (WithLp.toLp 2 p) ∧
              secondBlockProj n (gradient u (WithLp.toLp 2 p)) = p.2)}) = 0 := by
        have hsub : (WithLp.ofLp) ⁻¹' {p : State n × State n | p ∈ Ω₁ ×ˢ Ω₂ ∧
              ¬(DifferentiableAt ℝ u (WithLp.toLp 2 p) ∧
                secondBlockProj n (gradient u (WithLp.toLp 2 p)) = p.2)} ⊆
            {y : Joint n | ¬DifferentiableAt ℝ u y} ∪
            (Ω ∩ {y : Joint n | secondBlockProj n (gradient u y) ≠ secondBlockProj n y}) := by
          intro y hy
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, WithLp.toLp_ofLp] at hy
          by_cases hdy : DifferentiableAt ℝ u y
          · refine Or.inr ⟨⟨WithLp.ofLp y, hy.1, rfl⟩, ?_⟩
            intro heq
            rw [secondBlockProj_apply n y] at heq
            exact hy.2 ⟨hdy, heq⟩
          · exact Or.inl hdy
        refine measure_mono_null hsub ?_
        rw [measure_union_null_iff]
        refine ⟨ae_iff.1 hu_diff_vol, ?_⟩
        have hr : (volume.restrict Ω)
            {y : Joint n | secondBlockProj n (gradient u y) = secondBlockProj n y}ᶜ = 0 :=
          ae_iff.1 hT2_vol
        rwa [Measure.restrict_apply' hΩ_open.measurableSet, Set.inter_comm] at hr
      have hpre_eq : ((WithLp.toLp 2) ⁻¹' ((WithLp.ofLp) ⁻¹'
          {p : State n × State n | p ∈ Ω₁ ×ˢ Ω₂ ∧
            ¬(DifferentiableAt ℝ u (WithLp.toLp 2 p) ∧
              secondBlockProj n (gradient u (WithLp.toLp 2 p)) = p.2)})) =
          {p : State n × State n | p ∈ Ω₁ ×ˢ Ω₂ ∧
            ¬(DifferentiableAt ℝ u (WithLp.toLp 2 p) ∧
              secondBlockProj n (gradient u (WithLp.toLp 2 p)) = p.2)} := rfl
      rw [← hpre_eq, (WithLp.volume_preserving_toLp (State n) (State n)).measure_preimage
        (NullMeasurableSet.of_null hnull_pre), hnull_pre]
    have hprod_vol : (volume : Measure (State n × State n)) =
        (volume : Measure (State n)).prod (volume : Measure (State n)) :=
      Measure.volume_eq_prod _ _
    rw [hprod_vol] at hbad_null
    have hae_pair : ∀ᵐ p ∂((volume : Measure (State n)).prod (volume : Measure (State n))),
        p ∈ Ω₁ ×ˢ Ω₂ → DifferentiableAt ℝ u (WithLp.toLp 2 p) ∧
          secondBlockProj n (gradient u (WithLp.toLp 2 p)) = p.2 := by
      rw [ae_iff]
      convert hbad_null using 2
      ext p
      simp [not_imp, and_assoc]
    have hae_slice : ∀ᵐ y₁ ∂(volume : Measure (State n)),
        ∀ᵐ y₂ ∂(volume : Measure (State n)),
          (y₁, y₂) ∈ Ω₁ ×ˢ Ω₂ → DifferentiableAt ℝ u (WithLp.toLp 2 (y₁, y₂)) ∧
            secondBlockProj n (gradient u (WithLp.toLp 2 (y₁, y₂))) = y₂ :=
      Measure.ae_ae_of_ae_prod hae_pair
    let h : State n → ℝ := fun y₁ ↦ u (WithLp.toLp 2 (y₁, y₂₀)) - ‖y₂₀‖ ^ 2 / 2
    have hsplit_ae : ∀ᵐ y₁ ∂volume.restrict Ω₁,
        ∀ y₂ ∈ Ω₂, u (WithLp.toLp 2 (y₁, y₂)) = h y₁ + ‖y₂‖ ^ 2 / 2 := by
      rw [ae_restrict_iff' hΩ₁_open.measurableSet]
      filter_upwards [hae_slice] with y₁ hy₁_slice hy₁
      let u_sl : State n → ℝ := fun x₂ ↦ u (WithLp.toLp 2 (y₁, x₂))
      let q_sl : State n → ℝ := fun x₂ ↦ ‖x₂‖ ^ 2 / 2
      have hu_sl_conv : ConvexOn ℝ Set.univ u_sl := by
        refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
        have hlin : WithLp.toLp 2 (y₁, a • x + b • y) =
            a • WithLp.toLp 2 (y₁, x) + b • WithLp.toLp 2 (y₁, y) := by
          apply (WithLp.equiv 2 (State n × State n)).injective
          change (y₁, a • x + b • y) = (a • y₁ + b • y₁, a • x + b • y)
          rw [← add_smul, hab, one_smul]
        dsimp only [u_sl]
        rw [hlin]
        exact hu_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
      have hq_sl_conv : ConvexOn ℝ Set.univ q_sl := by
        refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
        dsimp only [q_sl]
        simp only [smul_eq_mul]
        have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
            Real.norm_of_nonneg hb])
        have hsq1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hsq2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
          have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
              (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
            rw [hab, one_mul]
          have hnn : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := by positivity
          linarith
        linarith
      have hu_sl_epi : Convex ℝ {p : State n × ℝ | (u_sl p.1 : EReal) ≤ p.2} := by
        simpa only [EReal.coe_le_coe_iff, Set.mem_univ, true_and] using hu_sl_conv.convex_epigraph
      have hq_sl_epi : Convex ℝ {p : State n × ℝ | (q_sl p.1 : EReal) ≤ p.2} := by
        simpa only [EReal.coe_le_coe_iff, Set.mem_univ, true_and] using hq_sl_conv.convex_epigraph
      have hgrad_ae_Ω₂ :
          (∇ fun x₂ ↦ ((u_sl x₂ : EReal)).toReal) =ᵐ[volume.restrict Ω₂]
            ∇ fun x₂ ↦ ((q_sl x₂ : EReal)).toReal := by
        change ∀ᵐ y₂ ∂volume.restrict Ω₂,
          (∇ fun x₂ ↦ ((u_sl x₂ : EReal)).toReal) y₂ =
            (∇ fun x₂ ↦ ((q_sl x₂ : EReal)).toReal) y₂
        rw [ae_restrict_iff' hΩ₂_open.measurableSet]
        filter_upwards [hy₁_slice] with y₂ hy₂_p hy₂
        obtain ⟨hdu, hsnd⟩ := hy₂_p ⟨hy₁, hy₂⟩
        have hfun_u : (fun x₂ ↦ ((u_sl x₂ : EReal)).toReal) = u_sl := funext fun _ ↦ rfl
        have hfun_q : (fun x₂ ↦ ((q_sl x₂ : EReal)).toReal) = q_sl := funext fun _ ↦ rfl
        rw [hfun_u, hfun_q, gradient_slice_snd_eq hdu, hsnd]
        -- `gradient q_sl y₂ = y₂`
        apply (InnerProductSpace.toDual ℝ (State n)).injective
        rw [toDual_gradient]
        have hq_d : HasFDerivAt q_sl (innerSL ℝ y₂) y₂ := by
          rw [hasFDerivAt_iff_isLittleO_nhds_zero]
          have heq : (fun v : State n ↦ q_sl (y₂ + v) - q_sl y₂ - innerSL ℝ y₂ v) =
              fun v : State n ↦ ‖v‖ ^ 2 / 2 := by
            ext v
            dsimp only [q_sl]
            rw [norm_add_sq_real, innerSL_apply_apply]
            ring
          rw [heq, Asymptotics.isLittleO_iff]
          intro c hc
          filter_upwards [Metric.ball_mem_nhds (0 : State n) (by positivity : (0 : ℝ) < 2 * c)]
            with v hv
          rw [Metric.mem_ball, dist_zero_right] at hv
          rw [Real.norm_of_nonneg (by positivity)]
          have hsq : ‖v‖ ^ 2 ≤ (2 * c) * ‖v‖ := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right hv.le (norm_nonneg v)
          linarith
        rw [hq_d.fderiv]
        ext v
        simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
      obtain ⟨c, hc⟩ := IsOpen.exists_eq_add_of_gradient_ae_eq
        hΩ₂_open hΩ₂_conv.isPreconnected hu_sl_epi (fun _ ↦ EReal.coe_ne_bot _)
        hq_sl_epi (fun _ ↦ EReal.coe_ne_bot _)
        (fun _ _ ↦ EReal.coe_ne_top _) (fun _ _ ↦ EReal.coe_ne_top _)
        (Measure.absolutelyContinuous_of_le
          (Measure.restrict_le_self : volume.restrict Ω₂ ≤ volume))
        hgrad_ae_Ω₂
      have hc0 : u_sl y₂₀ = q_sl y₂₀ + c := by
        have h0 := hc hy₂₀
        simpa only [← EReal.coe_add, EReal.coe_eq_coe_iff] using h0
      intro y₂ hy₂
      have hy2 : u_sl y₂ = q_sl y₂ + c := by
        have h2 := hc hy₂
        simpa only [← EReal.coe_add, EReal.coe_eq_coe_iff] using h2
      dsimp only [u_sl, q_sl, h] at hc0 hy2 ⊢
      linarith
    -- Extend `u(y₁, y₂) = h y₁ + ‖y₂‖²/2` to all `(y₁, y₂) ∈ Ω₁ ×ˢ Ω₂` by continuity of `u`
    have hu_cont : Continuous u := by
      simpa only [interior_univ, continuousOn_univ] using hu_conv.continuousOn_interior
    have hh_cont : Continuous h := by
      have h1 : Continuous fun y₁ : State n ↦ u (WithLp.toLp 2 (y₁, y₂₀)) :=
        hu_cont.comp ((@WithLp.prod_continuous_toLp 2 (State n) (State n) _ _).comp
          (continuous_id.prodMk continuous_const))
      exact h1.sub continuous_const
    have hsplit_all : ∀ y₁ ∈ Ω₁, ∀ y₂ ∈ Ω₂,
        u (WithLp.toLp 2 (y₁, y₂)) = h y₁ + ‖y₂‖ ^ 2 / 2 := by
      intro y₁ hy₁ y₂ hy₂
      have hf_cont : ContinuousOn (fun x₁ : State n ↦ u (WithLp.toLp 2 (x₁, y₂))) Ω₁ :=
        (hu_cont.comp ((@WithLp.prod_continuous_toLp 2 (State n) (State n) _ _).comp
          (continuous_id.prodMk continuous_const))).continuousOn
      have hg_cont : ContinuousOn (fun x₁ : State n ↦ h x₁ + ‖y₂‖ ^ 2 / 2) Ω₁ :=
        (hh_cont.add continuous_const).continuousOn
      refine eqOn_open_of_ae_volume_eq hΩ₁_open hf_cont hg_cont ?_ hy₁
      filter_upwards [hsplit_ae] with x₁ hx₁
      exact hx₁ y₂ hy₂
    -- Step 4: Identify `gradient u` on `Ω` as `(gradient h y₁, y₂)`
    have hh_conv : ConvexOn ℝ Set.univ h := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hlin : WithLp.toLp 2 (a • x + b • y, y₂₀) =
          a • WithLp.toLp 2 (x, y₂₀) + b • WithLp.toLp 2 (y, y₂₀) := by
        apply (WithLp.equiv 2 (State n × State n)).injective
        change (a • x + b • y, y₂₀) = (a • x + b • y, a • y₂₀ + b • y₂₀)
        rw [← add_smul, hab, one_smul]
      dsimp only [h]
      rw [hlin]
      have hcu := hu_conv.2 (Set.mem_univ (WithLp.toLp 2 (x, y₂₀)))
        (Set.mem_univ (WithLp.toLp 2 (y, y₂₀))) ha hb hab
      have hcq : ‖y₂₀‖ ^ 2 / 2 = a * (‖y₂₀‖ ^ 2 / 2) + b * (‖y₂₀‖ ^ 2 / 2) := by
        calc ‖y₂₀‖ ^ 2 / 2 = (a + b) * (‖y₂₀‖ ^ 2 / 2) := by rw [hab, one_mul]
          _ = a * (‖y₂₀‖ ^ 2 / 2) + b * (‖y₂₀‖ ^ 2 / 2) := by ring
      simp only [smul_eq_mul] at hcu ⊢
      linarith
    have hh_epi : Convex ℝ {p : State n × ℝ | (h p.1 : EReal) ≤ p.2} := by
      simpa only [EReal.coe_le_coe_iff, Set.mem_univ, true_and] using hh_conv.convex_epigraph
    have hh_diff_vol : ∀ᵐ y₁ ∂volume, DifferentiableAt ℝ h y₁ := by
      filter_upwards [TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal (μ := volume)
        hh_epi (fun _ ↦ EReal.coe_ne_bot _)] with y₁ hy₁
      have hdy := (hy₁ (EReal.coe_ne_top _)).2
      have hfun : (fun x' ↦ ((h x' : EReal)).toReal) = h := funext fun _ ↦ rfl
      rwa [hfun] at hdy
    have hμt_ac : μ_t ≪ volume := hq_fst ▸ fst_volume_absolutelyContinuous hq_ac
    have hh_diff_μt : ∀ᵐ y₁ ∂μ_t, DifferentiableAt ℝ h y₁ := hμt_ac.ae_le hh_diff_vol
    have hq_in_Ω : ∀ᵐ z ∂measureOf q, z ∈ Ω := by
      have hfr : (measureOf q) (frontier Ω) = 0 := hq_ac (hΩ_conv.addHaar_frontier volume)
      have hdiff_eq : closure Ω \ frontier Ω = Ω := by
        rw [frontier, hΩ_open.interior_eq, Set.sdiff_sdiff_right_self,
          Set.inter_eq_right.2 subset_closure]
      have hfr_compl : (measureOf q) ((frontier Ω)ᶜ)ᶜ = 0 := by
        rw [compl_compl]
        exact hfr
      filter_upwards [ae_mem_of_measure_compl_eq_zero hq_supp,
        ae_mem_of_measure_compl_eq_zero hfr_compl] with z hz1 hz2
      rw [← hdiff_eq]
      exact ⟨hz1, hz2⟩
    have hh_diff_q_fst : ∀ᵐ z ∂measureOf q, DifferentiableAt ℝ h (firstBlockProj n z) := by
      refine ae_of_ae_map (μ := measureOf q) (p := fun y₁ ↦ DifferentiableAt ℝ h y₁)
        (measurable_firstBlockProj n).aemeasurable ?_
      rw [hq_fst]
      exact hh_diff_μt
    have hgrad_u_on_Ω : ∀ᵐ z ∂measureOf q,
        gradient u z = WithLp.toLp 2 (gradient h (firstBlockProj n z), secondBlockProj n z) := by
      filter_upwards [hq_in_Ω, hh_diff_q_fst] with z hz hdz
      obtain ⟨⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩, rfl⟩ := hz
      simp only [firstBlockProj_apply, secondBlockProj_apply] at hdz ⊢
      obtain ⟨hd_sum, hgrad_sum⟩ := gradient_add_half_norm_sq_eq (y₂ := y₂) hdz
      have heq_on : Ω.EqOn (fun w ↦ h (firstBlockProj n w) + ‖secondBlockProj n w‖ ^ 2 / 2) u := by
        rintro _ ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, rfl⟩
        simp only [firstBlockProj_apply, secondBlockProj_apply]
        exact (hsplit_all x₁ hx₁ x₂ hx₂).symm
      have hz_mem : WithLp.toLp 2 (y₁, y₂) ∈ Ω := ⟨(y₁, y₂), ⟨hy₁, hy₂⟩, rfl⟩
      have hgrad_eq := (gradient_eq_of_eqOn_nhds hΩ_open hz_mem heq_on hd_sum).2
      rw [hgrad_eq, hgrad_sum]
    -- Step 5: Show `gradient h =ᵐ[μ_t] id` via quadratic optimality on `(μ_t, μ_t)`
    have : IsProbabilityMeasure μ_t := by
      rw [← hq_fst]
      exact ⟨by rw [Measure.map_apply (measurable_firstBlockProj n) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hgrad_h_law : HasLaw (gradient h) μ_t μ_t := by
      have hmeas_h : Measurable (gradient h) := TauCeti.measurable_gradient h
      refine ⟨hmeas_h.aemeasurable, ?_⟩
      have hcomp_ae : (firstBlockProj n ∘ gradient u) =ᵐ[measureOf q]
          (gradient h ∘ firstBlockProj n) := by
        filter_upwards [hgrad_u_on_Ω] with z hz
        simp [hz]
      calc μ_t.map (gradient h)
          = ((measureOf q).map (firstBlockProj n)).map (gradient h) := by rw [hq_fst]
        _ = (measureOf q).map (gradient h ∘ firstBlockProj n) :=
              Measure.map_map hmeas_h (measurable_firstBlockProj n)
        _ = (measureOf q).map (firstBlockProj n ∘ gradient u) :=
              Measure.map_congr hcomp_ae.symm
        _ = ((measureOf q).map (gradient u)).map (firstBlockProj n) :=
              (Measure.map_map (measurable_firstBlockProj n) (TauCeti.measurable_gradient u)).symm
        _ = (measureOf p_t).map (firstBlockProj n) := by rw [hgrad_law.map_eq]
        _ = μ_t := hp_fst
    have hμt_supp : μ_t (closure Ω₁)ᶜ = 0 := by
      rw [← hq_fst, Measure.map_apply (measurable_firstBlockProj n)
        isClosed_closure.measurableSet.compl]
      refine measure_mono_null (fun z hz ↦ ?_) hq_supp
      intro hcl_z
      rw [hΩ_cl] at hcl_z
      obtain ⟨⟨x₁, x₂⟩, ⟨hx₁, _⟩, rfl⟩ := hcl_z
      exact hz (by simpa only [firstBlockProj_apply] using hx₁)
    have hμt_mem2 : MemLp id 2 μ_t := by
      obtain ⟨R₁, hR₁⟩ := (isCompact_closure_of_isBounded hΩ₁_bdd).isBounded.subset_closedBall
        (0 : State n)
      refine MemLp.of_bound aestronglyMeasurable_id (max R₁ 0) ?_
      filter_upwards [ae_mem_of_measure_compl_eq_zero hμt_supp] with x₁ hx₁
      have := hR₁ hx₁
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    have hh_diff_eren : ∀ᵐ y₁ ∂μ_t,
        (fun x' ↦ (h x' : EReal)) y₁ ≠ ⊤ ∧
          DifferentiableAt ℝ (fun x' ↦ ((h x' : EReal)).toReal) y₁ := by
      filter_upwards [hh_diff_μt] with y₁ hdy
      exact ⟨EReal.coe_ne_top _, hdy⟩
    have hopt_h : TauCeti.IsKantorovichOptimalTransportMap
        (fun z : State n × State n ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        μ_t μ_t (gradient h) :=
      TauCeti.isKantorovichOptimalTransportMap_gradient hμt_mem2 hμt_mem2 hh_epi
        (fun _ ↦ EReal.coe_ne_bot _) hh_diff_eren hgrad_h_law
    have hcost_μt : TauCeti.transportCost
        (fun z : State n × State n ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ_t μ_t = 0 := by
      have hdiag_meas : Measurable (fun x : State n ↦ (x, x)) := measurable_id.prodMk measurable_id
      have hid_coup : TauCeti.IsCoupling (μ_t.map fun x ↦ (x, x)) μ_t μ_t :=
        ⟨by rw [Measure.fst, Measure.map_map measurable_fst hdiag_meas]; exact Measure.map_id,
         by rw [Measure.snd, Measure.map_map measurable_snd hdiag_meas]; exact Measure.map_id⟩
      have hle0 := TauCeti.transportCost_le_lintegral hid_coup
        (fun z : State n × State n ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      have hlin_id : ∫⁻ z : State n × State n, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)
          ∂(μ_t.map fun x ↦ (x, x)) =
          ∫⁻ x : State n, ENNReal.ofReal (‖x - x‖ ^ 2 / 2) ∂μ_t :=
        lintegral_map TauCeti.continuous_ofReal_norm_sub_sq_div_two.measurable hdiag_meas
      rw [hlin_id] at hle0
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, ENNReal.ofReal_zero, lintegral_zero, nonpos_iff_eq_zero] at hle0
      exact hle0
    have hmap_cost_h := hopt_h.transportMapCost_eq
    rw [TauCeti.transportMapCost_def, hcost_μt] at hmap_cost_h
    have hgrad_h_id : gradient h =ᵐ[μ_t] id := by
      have hae0 := (lintegral_eq_zero_iff
        (TauCeti.continuous_ofReal_norm_sub_sq_div_two.measurable.comp
          (measurable_id.prodMk (TauCeti.measurable_gradient h)))).1 hmap_cost_h
      filter_upwards [hae0] with y₁ hy₁
      dsimp only [Function.comp_apply, id_eq] at hy₁
      simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hy₁
      have hsq : ‖y₁ - gradient h y₁‖ ^ 2 ≤ 0 := by linarith
      have hnorm0 : ‖y₁ - gradient h y₁‖ = 0 := sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))
      exact (sub_eq_zero.1 (norm_eq_zero.1 hnorm0)).symm
    -- Step 6: Conclude `gradient u =ᵐ[measureOf q] id` and hence `q = p_t`
    have hgrad_h_q : ∀ᵐ z ∂measureOf q, gradient h (firstBlockProj n z) = firstBlockProj n z := by
      refine ae_of_ae_map (μ := measureOf q) (p := fun y₁ ↦ gradient h y₁ = y₁)
        (measurable_firstBlockProj n).aemeasurable ?_
      rw [hq_fst]
      exact hgrad_h_id
    have hgrad_u_id : gradient u =ᵐ[measureOf q] id := by
      filter_upwards [hgrad_u_on_Ω, hgrad_h_q] with z hz1 hz2
      rw [hz1, hz2]
      simp only [firstBlockProj_apply, secondBlockProj_apply, id_eq]
    rw [← measureOf_inj]
    calc measureOf q
        = (measureOf q).map id := Measure.map_id.symm
      _ = (measureOf q).map (gradient u) := Measure.map_congr hgrad_u_id.symm
      _ = measureOf p_t := hgrad_law.map_eq
  · -- Forward direction: `q = p_t` implies `PV⁰_{p_t, q} = 0` `q`-a.e.
    rintro rfl
    exact projectedDriftField_eq_zero_ae_of_driftField_eq_zero_ae
      (driftField_zero_self_ae_eq_zero hΩ_open hΩ_bdd hΩ_conv hq_supp hq_ac hc_lo hq_lo)

/-- **Joint-hypothesis non-vacuity witness for Theorem 1 (`projectedEquilibriumW2`)**:
for `n = 1` and `Ω₁ = Ω₂ = Metric.ball (0 : State 1) 1`, the normalized Lebesgue measure on
`Ω₁ × Ω₂` is a non-Dirac element of `TauCeti.WassersteinSpace 2 (Joint 1)` satisfying every
support, marginal, and two-sided density hypothesis of `projectedEquilibriumW2` with
`c_lo = c_hi = (volume Ω).toNNReal⁻¹ > 0`, and its zero-temperature projected drifting field
vanishes almost everywhere. -/
theorem exists_nontrivial_projectedEquilibriumW2 :
    ∃ (Ω₁ Ω₂ : Set (State 1)) (q : TauCeti.WassersteinSpace 2 (Joint 1))
      (μ_t : Measure (State 1)) (c_lo c_hi : ℝ≥0),
      IsOpen Ω₁ ∧ Bornology.IsBounded Ω₁ ∧ Convex ℝ Ω₁ ∧
      IsOpen Ω₂ ∧ Bornology.IsBounded Ω₂ ∧ Convex ℝ Ω₂ ∧
      0 < c_lo ∧
      (measureOf q).map (firstBlockProj 1) = μ_t ∧
      (measureOf q) (closure ((WithLp.toLp 2) '' (Ω₁ ×ˢ Ω₂)))ᶜ = 0 ∧
      measureOf q ≪ volume ∧
      (∀ᵐ y ∂volume, y ∈ (WithLp.toLp 2) '' (Ω₁ ×ˢ Ω₂) →
        (c_lo : ℝ≥0∞) ≤ (measureOf q).rnDeriv volume y) ∧
      (∀ᵐ y ∂volume, y ∈ (WithLp.toLp 2) '' (Ω₁ ×ˢ Ω₂) →
        (measureOf q).rnDeriv volume y ≤ (c_hi : ℝ≥0∞)) ∧
      (∀ x : Joint 1, measureOf q ≠ Measure.dirac x) ∧
      ∀ᵐ y ∂measureOf q, projectedDriftField 0 q q y = 0 := by
  let Ω₁ : Set (State 1) := Metric.ball 0 1
  let Ω₂ : Set (State 1) := Metric.ball 0 1
  let Ω : Set (Joint 1) := (WithLp.toLp 2) '' (Ω₁ ×ˢ Ω₂)
  obtain ⟨hΩ_open, hΩ_bdd, hΩ_conv, _⟩ :=
    open_bdd_convex_prod_joint Metric.isOpen_ball Metric.isBounded_ball (convex_ball 0 1)
      Metric.isOpen_ball Metric.isBounded_ball (convex_ball 0 1)
  have h0_mem : (WithLp.toLp 2 ((0 : State 1), (0 : State 1))) ∈ Ω :=
    ⟨(0, 0), ⟨Metric.mem_ball_self zero_lt_one, Metric.mem_ball_self zero_lt_one⟩, rfl⟩
  have hV_pos : 0 < volume Ω := hΩ_open.measure_pos volume ⟨_, h0_mem⟩
  have hV_lt_top : volume Ω < ⊤ := hΩ_bdd.measure_lt_top
  let c : ℝ≥0 := (volume Ω).toNNReal⁻¹
  have hc_pos : 0 < c := by
    rw [inv_pos]
    exact ENNReal.toNNReal_pos hV_pos.ne' hV_lt_top.ne
  have hc_coe : (c : ℝ≥0∞) = (volume Ω)⁻¹ := by
    rw [ENNReal.coe_inv (ENNReal.toNNReal_pos hV_pos.ne' hV_lt_top.ne).ne',
      ENNReal.coe_toNNReal hV_lt_top.ne]
  let μ_box : Measure (Joint 1) := (c : ℝ≥0∞) • volume.restrict Ω
  have hμ_prob : IsProbabilityMeasure μ_box := by
    refine ⟨?_⟩
    simp only [μ_box, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hc_coe]
    exact ENNReal.inv_mul_cancel hV_pos.ne' hV_lt_top.ne
  have hμ_supp : μ_box (closure Ω)ᶜ = 0 := by
    have hempty : (closure Ω)ᶜ ∩ Ω = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      exact fun hnc hz ↦ hnc (subset_closure hz)
    dsimp only [μ_box]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply' hΩ_open.measurableSet, hempty,
      measure_empty, mul_zero]
  have hμ_ac : μ_box ≪ volume :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
  have hμ_fin2 : TauCeti.HasFiniteMoment 2 ((⟨μ_box, hμ_prob⟩ : ProbabilityMeasure (Joint 1)) :
      Measure (Joint 1)) := by
    have hΩ_supp : μ_box Ωᶜ = 0 := by
      dsimp only [μ_box]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply' hΩ_open.measurableSet,
        Set.compl_inter_self, measure_empty, mul_zero]
    exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : Joint 1) hΩ_bdd
      (ae_mem_of_measure_compl_eq_zero hΩ_supp)
  let q : TauCeti.WassersteinSpace 2 (Joint 1) :=
    TauCeti.WassersteinSpace.mk ⟨μ_box, hμ_prob⟩ hμ_fin2
  have hq_prob : (q : ProbabilityMeasure (Joint 1)) = ⟨μ_box, hμ_prob⟩ :=
    TauCeti.WassersteinSpace.coe_mk ⟨μ_box, hμ_prob⟩ hμ_fin2
  have hq_eq : measureOf q = μ_box := by
    rw [measureOf_def]
    exact congrArg Subtype.val hq_prob
  have hrn : μ_box.rnDeriv volume =ᵐ[volume] Ω.indicator fun _ ↦ (c : ℝ≥0∞) := by
    have hwd : μ_box = volume.withDensity (Ω.indicator fun _ ↦ (c : ℝ≥0∞)) := by
      rw [withDensity_indicator hΩ_open.measurableSet, withDensity_const]
    rw [hwd]
    exact Measure.rnDeriv_withDensity volume (measurable_const.indicator hΩ_open.measurableSet)
  have hq_lo : ∀ᵐ y ∂volume, y ∈ Ω → (c : ℝ≥0∞) ≤ (measureOf q).rnDeriv volume y := by
    rw [hq_eq]
    filter_upwards [hrn] with y hy hyΩ
    rw [hy, Set.indicator_of_mem hyΩ]
  have hq_hi : ∀ᵐ y ∂volume, y ∈ Ω → (measureOf q).rnDeriv volume y ≤ (c : ℝ≥0∞) := by
    rw [hq_eq]
    filter_upwards [hrn] with y hy hyΩ
    rw [hy, Set.indicator_of_mem hyΩ]
  have hnot_dirac : ∀ x : Joint 1, measureOf q ≠ Measure.dirac x := by
    intro x heq
    have hsingle : μ_box {x} = 0 := by
      have hv0 : volume ({x} : Set (Joint 1)) = 0 := measure_singleton x
      dsimp only [μ_box]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply' hΩ_open.measurableSet,
        measure_mono_null Set.inter_subset_left hv0, mul_zero]
    have hd1 : (Measure.dirac x) {x} = 1 := by simp [Measure.dirac_apply']
    rw [hq_eq] at heq
    rw [heq, hd1] at hsingle
    exact one_ne_zero hsingle
  have hq_supp' : (measureOf q) (closure Ω)ᶜ = 0 := hq_eq ▸ hμ_supp
  have hq_ac' : measureOf q ≪ volume := hq_eq ▸ hμ_ac
  refine ⟨Ω₁, Ω₂, q, (measureOf q).map (firstBlockProj 1), c, c,
    Metric.isOpen_ball, Metric.isBounded_ball, convex_ball 0 1,
    Metric.isOpen_ball, Metric.isBounded_ball, convex_ball 0 1,
    hc_pos, rfl, hq_supp', hq_ac', hq_lo, hq_hi, hnot_dirac, ?_⟩
  exact (projectedEquilibriumW2 Metric.isOpen_ball Metric.isBounded_ball (convex_ball 0 1)
    Metric.isOpen_ball Metric.isBounded_ball (convex_ball 0 1) rfl rfl hq_supp' hq_supp'
    hq_ac' hq_ac' hc_pos hq_lo hq_hi hq_lo hq_hi).2 rfl

end EquilibriumW2

end Papers.arxiv_2609_26435

end
