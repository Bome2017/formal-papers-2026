module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Di Gregorio, Guido Carnevale,
   Giuseppe Notarstefano, "Safe Control of Feedback-Interconnected Systems via Singular
   Perturbations", arXiv:2604.02132v2, https://arxiv.org/abs/2604.02132. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02132.InterconnectedSystem

import PaperLib.Analysis.ODE.NagumoViability

/-!
# Singular Perturbations for Safety: Error-Coordinate Bounds & Composite CBF Inequality

Formalization of the error-coordinate dynamics (equations (20a)–(25)), compactness bounds,
slow and boundary-layer Lie-derivative estimates (equations (23)–(24)), critical timescale
threshold `singularPerturbationThreshold`, and combined composite barrier Lie-derivative bound
(equations (26)–(32)) in Section V and Appendix A of `arXiv:2604.02132v2`.

## Main declarations

* `Papers.arxiv_2604_02132.closedLoopEquilibrium`,
  `Papers.arxiv_2604_02132.closedLoopReducedSlow`,
  `Papers.arxiv_2604_02132.closedLoopReducedFast`,
  `Papers.arxiv_2604_02132.errorCompositeBarrier`
* `Papers.arxiv_2604_02132.exists_compact_reduced_bounds`,
  `Papers.arxiv_2604_02132.slow_cbf_lie_bound`,
  `Papers.arxiv_2604_02132.boundaryLayer_lyapunov_lie_bound`
* `Papers.arxiv_2604_02132.singularPerturbationThreshold`,
  `Papers.arxiv_2604_02132.pos_singularPerturbationThreshold`,
  `Papers.arxiv_2604_02132.compositeBarrier_lie_bound`
-/

@[expose] public section

namespace Papers.arxiv_2604_02132

open Filter Function InnerProductSpace Metric ODE Set
open scoped NNReal RealInnerProductSpace Topology

/-! ## 1. Closed-Loop Reduced/Error Definitions and Compactness Bounds -/

section ClosedLoopDefs

variable {n p m : ℕ}

/-- Closed-loop fast equilibrium map `zeq x (π x)` (`\eqref{eq:zeqcl}`). -/
def closedLoopEquilibrium
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  zeq x (π x)

/-- Closed-loop slow dynamics `f x (ztilde + zeq x (π x)) (π x)` in error coordinates
(`\eqref{eq:scl}`). -/
def closedLoopReducedSlow
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (ztilde : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin n) :=
  f x (ztilde + closedLoopEquilibrium zeq π x) (π x)

/-- Closed-loop fast dynamics `g (ztilde + zeq x (π x)) x (π x)` in error coordinates
(`\eqref{eq:fcl}`). -/
def closedLoopReducedFast
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p))
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ztilde : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin p) :=
  g (ztilde + closedLoopEquilibrium zeq π x) x (π x)

/-- Composite barrier expressed in slow and fast error coordinates `h x - U ztilde`
(`\eqref{eq:tilde_V}`). -/
def errorCompositeBarrier (h : EuclideanSpace ℝ (Fin n) → ℝ) (U : EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ztilde : EuclideanSpace ℝ (Fin p)) : ℝ :=
  h x - U ztilde

theorem closedLoopEquilibrium_def
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : closedLoopEquilibrium zeq π x = zeq x (π x) := rfl
@[simp, grind =] theorem closedLoopEquilibrium_apply
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : closedLoopEquilibrium zeq π x = zeq x (π x) := rfl

theorem closedLoopReducedSlow_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (ztilde : EuclideanSpace ℝ (Fin p)) :
    closedLoopReducedSlow f zeq π x ztilde =
      f x (ztilde + closedLoopEquilibrium zeq π x) (π x) := rfl
@[simp, grind =] theorem closedLoopReducedSlow_apply
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (ztilde : EuclideanSpace ℝ (Fin p)) :
    closedLoopReducedSlow f zeq π x ztilde =
      f x (ztilde + closedLoopEquilibrium zeq π x) (π x) := rfl

theorem closedLoopReducedFast_def
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p))
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ztilde : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) :
    closedLoopReducedFast g zeq π ztilde x =
      g (ztilde + closedLoopEquilibrium zeq π x) x (π x) := rfl
@[simp, grind =] theorem closedLoopReducedFast_apply
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p))
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ztilde : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) :
    closedLoopReducedFast g zeq π ztilde x =
      g (ztilde + closedLoopEquilibrium zeq π x) x (π x) := rfl

theorem errorCompositeBarrier_def (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin p) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ztilde : EuclideanSpace ℝ (Fin p)) :
    errorCompositeBarrier h U x ztilde = h x - U ztilde := rfl
@[simp, grind =] theorem errorCompositeBarrier_apply (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin p) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ztilde : EuclideanSpace ℝ (Fin p)) :
    errorCompositeBarrier h U x ztilde = h x - U ztilde := rfl

theorem closedLoopReducedSlow_zero
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    closedLoopReducedSlow f zeq π x 0 = reducedDynamics f zeq x (π x) := by simp

@[simp] theorem closedLoopReducedFast_eq_boundaryLayerDynamics
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p))
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ztilde : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) :
    closedLoopReducedFast g zeq π ztilde x = boundaryLayerDynamics g zeq ztilde x (π x) := rfl

@[simp] theorem errorCompositeBarrier_sub_eq_compositeBarrier
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (U : EuclideanSpace ℝ (Fin p) → ℝ)
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin p)) :
    errorCompositeBarrier h U x (z - closedLoopEquilibrium zeq π x) =
      compositeBarrier h U zeq π x z := rfl

end ClosedLoopDefs

/-! ## 2. Compactness Supremum Bounds and Lie-Derivative Estimates -/

section Estimates

variable {n p m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin p)}
  {Sx : Set (EuclideanSpace ℝ (Fin n))} {Uset : Set (EuclideanSpace ℝ (Fin m))}
  {h : EuclideanSpace ℝ (Fin n) → ℝ} {U : EuclideanSpace ℝ (Fin p) → ℝ}
  {zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
  {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {α : ℝ → ℝ} {Lf Lg Lπ Lα η b₁ b₂ b₃ b₄ : ℝ}

private lemma norm_fderivWithin_pi_le
    (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zeroSuperlevelSet h) :
    ‖fderivWithin ℝ π (zeroSuperlevelSet h) x‖ ≤ Lπ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hcbf.nonneg_Lπ fun w ↦ ?_
  have hw_tan : w ∈ tangentConeAt ℝ≥0 (zeroSuperlevelSet h) x ∨
      -w ∈ tangentConeAt ℝ≥0 (zeroSuperlevelSet h) x := by
    rcases (mem_zeroSuperlevelSet_iff.mp hx).eq_or_lt with hx0 | hpos
    · have hzl : x ∈ zeroLevelSet h := mem_zeroLevelSet_iff.mpr hx0.symm
      rcases le_total 0 ⟪gradient h x, w⟫_ℝ with hw | hw
      · exact Or.inl <| mem_tangentConeAt_zeroSuperlevelSet_of_mem_zeroLevelSet
          (hcbf.contDiff_h.differentiable one_ne_zero x) hzl
          (hcbf.gradient_ne_zero_of_mem_zeroLevelSet hzl) hw
      · exact Or.inr <| mem_tangentConeAt_zeroSuperlevelSet_of_mem_zeroLevelSet
          (hcbf.contDiff_h.differentiable one_ne_zero x) hzl
          (hcbf.gradient_ne_zero_of_mem_zeroLevelSet hzl) (by rw [inner_neg_right]; linarith)
    · left
      rw [tangentConeAt_eq_univ_of_mem_interior
        (strictPos_subset_interior_zeroSuperlevelSet hcbf.contDiff_h.continuous hpos)]
      exact mem_univ _
  have hbound_dir : ∀ v : EuclideanSpace ℝ (Fin n),
      v ∈ tangentConeAt ℝ≥0 (zeroSuperlevelSet h) x →
        ‖fderivWithin ℝ π (zeroSuperlevelSet h) x v‖ ≤ Lπ * ‖v‖ := by
    intro v hv
    obtain ⟨δ, y, hδ_pos, hδ_tend, hy_mem, hy_tend⟩ := mem_tangentConeAt_nnreal_iff_seq.mp hv
    have hd : HasFDerivWithinAt π (fderivWithin ℝ π (zeroSuperlevelSet h) x)
        (zeroSuperlevelSet h) x :=
      (hcbf.differentiableOn_π x hx).hasFDerivWithinAt
    have hy_sub_tend : Tendsto (fun k : ℕ ↦ y k - x) atTop (𝓝 0) := by
      have hmul : Tendsto (fun k : ℕ ↦ δ k • ((δ k)⁻¹ • (y k - x))) atTop (𝓝 ((0 : ℝ) • v)) :=
        hδ_tend.smul hy_tend
      rw [zero_smul] at hmul
      refine hmul.congr fun k ↦ ?_
      rw [smul_smul, mul_inv_cancel₀ (hδ_pos k).ne', one_smul]
    have hy_nhds : Tendsto y atTop (𝓝[zeroSuperlevelSet h] x) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, .of_forall hy_mem⟩
      simpa using hy_sub_tend.add_const x
    have ho_y : (fun k : ℕ ↦ π (y k) - π x -
        fderivWithin ℝ π (zeroSuperlevelSet h) x (y k - x)) =o[atTop]
        (fun k : ℕ ↦ y k - x) :=
      hd.isLittleO.comp_tendsto hy_nhds
    have hO_y : (fun k : ℕ ↦ y k - x) =O[atTop] δ := by
      rw [Asymptotics.isBigO_iff]
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy_tend 1 zero_lt_one
      refine ⟨‖v‖ + 1, Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩⟩
      have h1 : ‖(δ k)⁻¹ • (y k - x)‖ ≤ ‖v‖ + 1 := by
        have hd1 := hN k hk
        rw [dist_eq_norm] at hd1
        have := norm_sub_norm_le ((δ k)⁻¹ • (y k - x)) v
        linarith
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hδ_pos k))] at h1
      rw [Real.norm_eq_abs, abs_of_pos (hδ_pos k)]
      calc ‖y k - x‖ = δ k * ((δ k)⁻¹ * ‖y k - x‖) := by
            rw [← mul_assoc, mul_inv_cancel₀ (hδ_pos k).ne', one_mul]
        _ ≤ δ k * (‖v‖ + 1) := mul_le_mul_of_nonneg_left h1 (hδ_pos k).le
        _ = (‖v‖ + 1) * δ k := by ring
    have ho_δ : (fun k : ℕ ↦ π (y k) - π x -
        fderivWithin ℝ π (zeroSuperlevelSet h) x (y k - x)) =o[atTop] δ :=
      ho_y.trans_isBigO hO_y
    have hdiff_tend : Tendsto (fun k : ℕ ↦ (δ k)⁻¹ • (π (y k) - π x) -
        fderivWithin ℝ π (zeroSuperlevelSet h) x ((δ k)⁻¹ • (y k - x))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have ho_lim := ho_δ.norm_left.tendsto_div_nhds_zero
      refine ho_lim.congr fun k ↦ ?_
      rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hδ_pos k)), div_eq_inv_mul]
    have hlin_tend : Tendsto (fun k : ℕ ↦
        fderivWithin ℝ π (zeroSuperlevelSet h) x ((δ k)⁻¹ • (y k - x))) atTop
        (𝓝 (fderivWithin ℝ π (zeroSuperlevelSet h) x v)) :=
      ((fderivWithin ℝ π (zeroSuperlevelSet h) x).continuous.tendsto v).comp hy_tend
    have hslope_tend : Tendsto (fun k : ℕ ↦ (δ k)⁻¹ • (π (y k) - π x)) atTop
        (𝓝 (fderivWithin ℝ π (zeroSuperlevelSet h) x v)) := by
      simpa using hdiff_tend.add hlin_tend
    have hnorm_tend : Tendsto (fun k : ℕ ↦ ‖(δ k)⁻¹ • (π (y k) - π x)‖) atTop
        (𝓝 ‖fderivWithin ℝ π (zeroSuperlevelSet h) x v‖) := hslope_tend.norm
    have hrhs_tend : Tendsto (fun k : ℕ ↦ Lπ * ‖(δ k)⁻¹ • (y k - x)‖) atTop (𝓝 (Lπ * ‖v‖)) :=
      tendsto_const_nhds.mul hy_tend.norm
    refine le_of_tendsto_of_tendsto hnorm_tend hrhs_tend (.of_forall fun k ↦ ?_)
    dsimp only
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hδ_pos k))]
    have hlip := hcbf.lipschitz_π (hy_mem k) hx
    calc (δ k)⁻¹ * ‖π (y k) - π x‖ ≤ (δ k)⁻¹ * (Lπ * ‖y k - x‖) :=
          mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (hδ_pos k).le)
      _ = Lπ * ((δ k)⁻¹ * ‖y k - x‖) := by ring
  rcases hw_tan with hw | hnw
  · exact hbound_dir w hw
  · have h1 := hbound_dir (-w) hnw
    simpa [map_neg, norm_neg] using h1

/-- Chain-rule Fréchet derivative of `closedLoopEquilibrium zeq π` within `zeroSuperlevelSet h`. -/
theorem hasFDerivWithinAt_closedLoopEquilibrium
    (heq : IsFastEquilibriumMap g Sx Uset zeq)
    (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zeroSuperlevelSet h) :
    HasFDerivWithinAt (closedLoopEquilibrium zeq π)
      ((fderiv ℝ (Function.uncurry zeq) (x, π x)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod
          (fderivWithin ℝ π (zeroSuperlevelSet h) x)))
      (zeroSuperlevelSet h) x := by
  have hzeq_d : DifferentiableAt ℝ (Function.uncurry zeq) (x, π x) :=
    heq.differentiableAt (hcbf.zeroSuperlevelSet_subset hx) (hcbf.mapsTo_π hx)
  have hπ_d : HasFDerivWithinAt π (fderivWithin ℝ π (zeroSuperlevelSet h) x)
      (zeroSuperlevelSet h) x :=
    (hcbf.differentiableOn_π x hx).hasFDerivWithinAt
  have hpair : HasFDerivWithinAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, π y))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod
        (fderivWithin ℝ π (zeroSuperlevelSet h) x))
      (zeroSuperlevelSet h) x :=
    (hasFDerivWithinAt_id x (zeroSuperlevelSet h)).prodMk hπ_d
  exact hzeq_d.hasFDerivAt.comp_hasFDerivWithinAt x hpair

/-- Formula for `fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) x`. -/
theorem fderivWithin_closedLoopEquilibrium_eq
    (heq : IsFastEquilibriumMap g Sx Uset zeq)
    (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zeroSuperlevelSet h) :
    fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) x =
      (fderiv ℝ (Function.uncurry zeq) (x, π x)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod
          (fderivWithin ℝ π (zeroSuperlevelSet h) x)) :=
  (hasFDerivWithinAt_closedLoopEquilibrium heq hcbf hx).fderivWithin
    (hcbf.uniqueDiffOn_zeroSuperlevelSet x hx)

/-- Compactness bounds (`\eqref{eq:bound_phi}`, `\eqref{eq:nabla_W_alpha_W}`,
`\eqref{eq:zeqcl_lip}`): existence of finite nonnegative bounds `Lrs, Lh, Lzeq ≥ 0` on
`zeroSuperlevelSet h` for the reduced closed-loop field, barrier gradient, and equilibrium-map
Jacobian operator norm. -/
theorem exists_compact_reduced_bounds
    (hlip : IsLipschitzInterconnected f g Lf Lg)
    (heq : IsFastEquilibriumMap g Sx Uset zeq)
    (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η) :
    ∃ Lrs Lh Lzeq : ℝ, 0 ≤ Lrs ∧ 0 ≤ Lh ∧ 0 ≤ Lzeq ∧
      (∀ x ∈ zeroSuperlevelSet h, ‖reducedDynamics f zeq x (π x)‖ ≤ Lrs) ∧
      (∀ x ∈ zeroSuperlevelSet h, ‖gradient h x‖ ≤ Lh) ∧
      (∀ x ∈ zeroSuperlevelSet h,
        ‖fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) x‖ ≤ Lzeq) := by
  have hzeq_cont : ContinuousOn (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) := fun x hx ↦
    ContinuousAt.comp_continuousWithinAt (g := Function.uncurry zeq) (f := fun y ↦ (y, π y))
      (heq.continuousAt (hcbf.zeroSuperlevelSet_subset hx) (hcbf.mapsTo_π hx))
      (continuousWithinAt_id.prodMk (hcbf.continuousOn_π x hx))
  have hrs_cont : ContinuousOn (fun x ↦ reducedDynamics f zeq x (π x)) (zeroSuperlevelSet h) :=
    hlip.continuous_uncurry_f.comp_continuousOn
      (continuousOn_id.prodMk (hzeq_cont.prodMk hcbf.continuousOn_π))
  obtain ⟨M₁, hM₁⟩ :=
    (hcbf.isCompact_zeroSuperlevelSet.image_of_continuousOn hrs_cont.norm).bddAbove
  have hgrad_cont : Continuous (fun x ↦ gradient h x) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hcbf.contDiff_h.continuous_fderiv one_ne_zero)
  obtain ⟨M₂, hM₂⟩ :=
    (hcbf.isCompact_zeroSuperlevelSet.image_of_continuousOn hgrad_cont.continuousOn.norm).bddAbove
  have hDf_cont : ContinuousOn (fun x ↦ fderiv ℝ (Function.uncurry zeq) (x, π x))
      (zeroSuperlevelSet h) := fun x hx ↦ by
    have hcd := heq.contDiffAt (hcbf.zeroSuperlevelSet_subset hx) (hcbf.mapsTo_π hx)
    exact ContinuousAt.comp_continuousWithinAt
      (g := fderiv ℝ (Function.uncurry zeq)) (f := fun x' ↦ (x', π x'))
      (hcd.continuousAt_fderiv one_ne_zero)
      (continuousWithinAt_id.prodMk (hcbf.continuousOn_π x hx))
  obtain ⟨M₃, hM₃⟩ :=
    (hcbf.isCompact_zeroSuperlevelSet.image_of_continuousOn hDf_cont.norm).bddAbove
  let Lrs : ℝ := max M₁ 0
  let Lh : ℝ := max M₂ 0
  let Lzeq : ℝ := max M₃ 0 * (1 + Lπ)
  refine ⟨Lrs, Lh, Lzeq, le_max_right _ _, le_max_right _ _,
    mul_nonneg (le_max_right _ _) (by linarith [hcbf.nonneg_Lπ]), ?_, ?_, ?_⟩
  · intro x hx; exact (hM₁ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · intro x hx; exact (hM₂ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · intro x hx
    rw [fderivWithin_closedLoopEquilibrium_eq heq hcbf hx]
    have hcomp := ContinuousLinearMap.opNorm_comp_le
      (fderiv ℝ (Function.uncurry zeq) (x, π x))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod
        (fderivWithin ℝ π (zeroSuperlevelSet h) x))
    have hprod : ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod
        (fderivWithin ℝ π (zeroSuperlevelSet h) x)‖ ≤ 1 + Lπ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [hcbf.nonneg_Lπ]) fun w ↦ ?_
      rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
      simp only [ContinuousLinearMap.coe_id', id_eq]
      have h1 : ‖w‖ ≤ (1 + Lπ) * ‖w‖ := by nlinarith [hcbf.nonneg_Lπ, norm_nonneg w]
      have h2 : ‖fderivWithin ℝ π (zeroSuperlevelSet h) x w‖ ≤ (1 + Lπ) * ‖w‖ := by
        have hw := norm_fderivWithin_pi_le hcbf hx
        have happly := ContinuousLinearMap.le_opNorm
          (fderivWithin ℝ π (zeroSuperlevelSet h) x) w
        nlinarith [norm_nonneg w]
      exact max_le h1 h2
    have hM3x : ‖fderiv ℝ (Function.uncurry zeq) (x, π x)‖ ≤ max M₃ 0 :=
      (hM₃ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    calc ‖(fderiv ℝ (Function.uncurry zeq) (x, π x)).comp
            ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod
              (fderivWithin ℝ π (zeroSuperlevelSet h) x))‖
        ≤ ‖fderiv ℝ (Function.uncurry zeq) (x, π x)‖ *
            ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod
              (fderivWithin ℝ π (zeroSuperlevelSet h) x)‖ := hcomp
      _ ≤ max M₃ 0 * (1 + Lπ) :=
          mul_le_mul hM3x hprod (norm_nonneg _) (le_max_right _ _)

/-- Slow-subsystem CBF Lie-derivative bound (`\eqref{eq:deltaW}`):
`⟪gradient h x, closedLoopReducedSlow f zeq π x ztilde⟫_ℝ ≥ -α (h x) + η - Lh * Lf * ‖ztilde‖`. -/
theorem slow_cbf_lie_bound
    (hlip : IsLipschitzInterconnected f g Lf Lg)
    (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η)
    {Lh : ℝ} (hLh_nn : 0 ≤ Lh) (hLh : ∀ x ∈ zeroSuperlevelSet h, ‖gradient h x‖ ≤ Lh)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zeroSuperlevelSet h)
    (ztilde : EuclideanSpace ℝ (Fin p)) :
    -α (h x) + η - Lh * Lf * ‖ztilde‖ ≤
      ⟪gradient h x, closedLoopReducedSlow f zeq π x ztilde⟫_ℝ := by
  have hsplit : ⟪gradient h x, closedLoopReducedSlow f zeq π x ztilde⟫_ℝ =
      ⟪gradient h x, reducedDynamics f zeq x (π x)⟫_ℝ +
        ⟪gradient h x, closedLoopReducedSlow f zeq π x ztilde -
          reducedDynamics f zeq x (π x)⟫_ℝ := by
    rw [← inner_add_right, add_sub_cancel]
  have hpert_norm : ‖closedLoopReducedSlow f zeq π x ztilde -
      reducedDynamics f zeq x (π x)‖ ≤ Lf * ‖ztilde‖ := by
    rw [closedLoopReducedSlow_apply, reducedDynamics_apply, closedLoopEquilibrium_apply]
    simpa using hlip.norm_f_sub_le_mid x (ztilde + zeq x (π x)) (zeq x (π x)) (π x)
  have hcs : -⟪gradient h x, closedLoopReducedSlow f zeq π x ztilde -
      reducedDynamics f zeq x (π x)⟫_ℝ ≤ Lh * Lf * ‖ztilde‖ := by
    calc -⟪gradient h x, closedLoopReducedSlow f zeq π x ztilde -
            reducedDynamics f zeq x (π x)⟫_ℝ
        ≤ ‖gradient h x‖ * ‖closedLoopReducedSlow f zeq π x ztilde -
            reducedDynamics f zeq x (π x)‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      _ ≤ Lh * (Lf * ‖ztilde‖) :=
          mul_le_mul (hLh x hx) hpert_norm (norm_nonneg _) hLh_nn
      _ = Lh * Lf * ‖ztilde‖ := by ring
  linarith [hcbf.robust_cbf_ineq hx]

/-- Boundary-layer Lyapunov Lie-derivative bound (`\eqref{eq:DeltaU}`):
`ε⁻¹ * ⟪gradient U ztilde, closedLoopReducedFast g zeq π ztilde x⟫_ℝ -
  ⟪gradient U ztilde, Dzeq (closedLoopReducedSlow f zeq π x ztilde)⟫_ℝ ≤
    -(b₃ / ε) * ‖ztilde‖ ^ 2 + b₄ * Lzeq * Lrs * ‖ztilde‖ + b₄ * Lzeq * Lf * ‖ztilde‖ ^ 2`. -/
theorem boundaryLayer_lyapunov_lie_bound
    (hlip : IsLipschitzInterconnected f g Lf Lg)
    (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η)
    (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄)
    {Lrs Lzeq : ℝ} (hLzeq_nn : 0 ≤ Lzeq)
    (hLrs : ∀ x ∈ zeroSuperlevelSet h, ‖reducedDynamics f zeq x (π x)‖ ≤ Lrs)
    (hLzeq : ∀ x ∈ zeroSuperlevelSet h,
      ‖fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) x‖ ≤ Lzeq)
    {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zeroSuperlevelSet h)
    (ztilde : EuclideanSpace ℝ (Fin p)) :
    ε⁻¹ * ⟪gradient U ztilde, closedLoopReducedFast g zeq π ztilde x⟫_ℝ -
        ⟪gradient U ztilde,
          fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) x
            (closedLoopReducedSlow f zeq π x ztilde)⟫_ℝ ≤
      -(b₃ / ε) * ‖ztilde‖ ^ 2 + b₄ * Lzeq * Lrs * ‖ztilde‖ +
        b₄ * Lzeq * Lf * ‖ztilde‖ ^ 2 := by
  have hbl : ε⁻¹ * ⟪gradient U ztilde, closedLoopReducedFast g zeq π ztilde x⟫_ℝ ≤
      -(b₃ / ε) * ‖ztilde‖ ^ 2 := by
    rw [closedLoopReducedFast_eq_boundaryLayerDynamics]
    have h1 := mul_le_mul_of_nonneg_left
      (hU.lie_le ztilde (hcbf.zeroSuperlevelSet_subset hx) (hcbf.mapsTo_π hx))
      (inv_nonneg.mpr hε.le)
    convert h1 using 1; ring
  have hslow_norm : ‖closedLoopReducedSlow f zeq π x ztilde‖ ≤ Lrs + Lf * ‖ztilde‖ := by
    have htri : ‖closedLoopReducedSlow f zeq π x ztilde‖ ≤
        ‖reducedDynamics f zeq x (π x)‖ +
          ‖closedLoopReducedSlow f zeq π x ztilde - reducedDynamics f zeq x (π x)‖ := by
      simpa [sub_add_cancel] using
        norm_add_le (reducedDynamics f zeq x (π x))
          (closedLoopReducedSlow f zeq π x ztilde - reducedDynamics f zeq x (π x))
    have hpert : ‖closedLoopReducedSlow f zeq π x ztilde -
        reducedDynamics f zeq x (π x)‖ ≤ Lf * ‖ztilde‖ := by
      rw [closedLoopReducedSlow_apply, reducedDynamics_apply, closedLoopEquilibrium_apply]
      simpa using hlip.norm_f_sub_le_mid x (ztilde + zeq x (π x)) (zeq x (π x)) (π x)
    linarith [hLrs x hx]
  have hdrift : -⟪gradient U ztilde,
      fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) x
        (closedLoopReducedSlow f zeq π x ztilde)⟫_ℝ ≤
      b₄ * Lzeq * Lrs * ‖ztilde‖ + b₄ * Lzeq * Lf * ‖ztilde‖ ^ 2 := by
    have hcs : -⟪gradient U ztilde,
        fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) x
          (closedLoopReducedSlow f zeq π x ztilde)⟫_ℝ ≤
        ‖gradient U ztilde‖ *
          ‖fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) x
            (closedLoopReducedSlow f zeq π x ztilde)‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hop : ‖fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) x
        (closedLoopReducedSlow f zeq π x ztilde)‖ ≤
        Lzeq * (Lrs + Lf * ‖ztilde‖) := by
      calc ‖fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) x
              (closedLoopReducedSlow f zeq π x ztilde)‖
          ≤ ‖fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) x‖ *
              ‖closedLoopReducedSlow f zeq π x ztilde‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ Lzeq * (Lrs + Lf * ‖ztilde‖) :=
            mul_le_mul (hLzeq x hx) hslow_norm (norm_nonneg _) hLzeq_nn
    have hgradU : ‖gradient U ztilde‖ ≤ b₄ * ‖ztilde‖ := hU.norm_gradient_le ztilde
    have hprod : ‖gradient U ztilde‖ *
        ‖fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) x
          (closedLoopReducedSlow f zeq π x ztilde)‖ ≤
        (b₄ * ‖ztilde‖) * (Lzeq * (Lrs + Lf * ‖ztilde‖)) :=
      mul_le_mul hgradU hop (norm_nonneg _) (mul_nonneg hU.pos_b₄.le (norm_nonneg _))
    linarith [show (b₄ * ‖ztilde‖) * (Lzeq * (Lrs + Lf * ‖ztilde‖)) =
      b₄ * Lzeq * Lrs * ‖ztilde‖ + b₄ * Lzeq * Lf * ‖ztilde‖ ^ 2 by ring]
  linarith

end Estimates

/-! ## 3. Singular-Perturbation Threshold and Composite CBF Forward Invariance -/

section MainResult

variable {n p m : ℕ}

/-- Explicit positive timescale-separation threshold $\bar{\epsilon} > 0$ guaranteeing forward
invariance of the composite safe set (`\eqref{eq:lie_V_generic}`–`\eqref{eq:last}`, with `ν = 1/2`
and guarded positive denominator). -/
noncomputable def singularPerturbationThreshold (b₂ b₃ b₄ Lf Lα η Lrs Lh Lzeq : ℝ) : ℝ :=
  let K₁ := Lh * Lf + b₄ * Lzeq * Lrs
  let K₂ := b₄ * Lzeq * Lf
  min (2 * η * b₃ / (K₁ ^ 2 + 4 * η * K₂ + 1)) (b₃ / (2 * Lα * b₂))

theorem singularPerturbationThreshold_def (b₂ b₃ b₄ Lf Lα η Lrs Lh Lzeq : ℝ) :
    singularPerturbationThreshold b₂ b₃ b₄ Lf Lα η Lrs Lh Lzeq =
      let K₁ := Lh * Lf + b₄ * Lzeq * Lrs
      let K₂ := b₄ * Lzeq * Lf
      min (2 * η * b₃ / (K₁ ^ 2 + 4 * η * K₂ + 1)) (b₃ / (2 * Lα * b₂)) := rfl

/-- Strict positivity `0 < singularPerturbationThreshold ...` under positive Lyapunov,
Lipschitz-`α`, and safety-margin constants. -/
theorem pos_singularPerturbationThreshold {b₂ b₃ b₄ Lf Lα η Lrs Lh Lzeq : ℝ}
    (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hb₄ : 0 < b₄) (hLf : 0 < Lf) (hLα : 0 < Lα) (hη : 0 < η)
    (hLrs : 0 ≤ Lrs) (hLh : 0 ≤ Lh) (hLzeq : 0 ≤ Lzeq) :
    0 < singularPerturbationThreshold b₂ b₃ b₄ Lf Lα η Lrs Lh Lzeq := by
  dsimp only [singularPerturbationThreshold]
  have hK₁ : 0 ≤ Lh * Lf + b₄ * Lzeq * Lrs := by positivity
  have hK₂ : 0 ≤ b₄ * Lzeq * Lf := by positivity
  exact lt_min (div_pos (by positivity) (by positivity)) (div_pos hb₃ (by positivity))

private lemma composite_quadratic_bound {b₂ b₃ b₄ Lf Lα η Lrs Lh Lzeq ε r : ℝ}
    (hb₂ : 0 < b₂) (hb₄ : 0 < b₄) (hLf : 0 < Lf) (hLα : 0 < Lα) (hη : 0 < η)
    (hLrs : 0 ≤ Lrs) (hLh : 0 ≤ Lh) (hLzeq : 0 ≤ Lzeq)
    (hε_pos : 0 < ε) (hε_lt : ε < singularPerturbationThreshold b₂ b₃ b₄ Lf Lα η Lrs Lh Lzeq) :
    0 ≤ η + (b₃ / ε - b₄ * Lzeq * Lf) * r ^ 2 -
      (Lh * Lf + b₄ * Lzeq * Lrs) * r - Lα * b₂ * r ^ 2 := by
  dsimp only [singularPerturbationThreshold] at hε_lt
  set K₁ : ℝ := Lh * Lf + b₄ * Lzeq * Lrs
  set K₂ : ℝ := b₄ * Lzeq * Lf
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  have h1 : ε < 2 * η * b₃ / (K₁ ^ 2 + 4 * η * K₂ + 1) :=
    lt_of_lt_of_le hε_lt (min_le_left _ _)
  have h2 : ε < b₃ / (2 * Lα * b₂) := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hden1 : 0 < K₁ ^ 2 + 4 * η * K₂ + 1 := by positivity
  have hmul1 : ε * (K₁ ^ 2 + 4 * η * K₂ + 1) < 2 * η * b₃ := (lt_div_iff₀ hden1).mp h1
  have hmul2 : ε * (2 * Lα * b₂) < b₃ := (lt_div_iff₀ (by positivity)).mp h2
  set A : ℝ := b₃ / (2 * ε) - K₂
  have hA_pos : 0 < A := by
    have : K₂ < b₃ / (2 * ε) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hdisc : K₁ ^ 2 < 4 * η * A := by
    have h4A : 4 * η * A = 2 * η * b₃ / ε - 4 * η * K₂ := by
      dsimp [A]; field_simp [hε_pos.ne']; ring
    rw [h4A, lt_sub_iff_add_lt, lt_div_iff₀ hε_pos]; nlinarith
  have hquad1 : 0 ≤ η + A * r ^ 2 - K₁ * r := by
    have hsq : 4 * A * (η + A * r ^ 2 - K₁ * r) = (4 * η * A - K₁ ^ 2) + (2 * A * r - K₁) ^ 2 := by
      ring
    have hpos4 : 0 < 4 * A * (η + A * r ^ 2 - K₁ * r) := by nlinarith [sq_nonneg (2 * A * r - K₁)]
    exact nonneg_of_mul_nonneg_right hpos4.le (by positivity)
  have hquad2 : 0 ≤ (b₃ / (2 * ε) - Lα * b₂) * r ^ 2 := by
    have hcoef : 0 ≤ b₃ / (2 * ε) - Lα * b₂ := by
      rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
    exact mul_nonneg hcoef (sq_nonneg r)
  have hid : η + (b₃ / ε - K₂) * r ^ 2 - K₁ * r - Lα * b₂ * r ^ 2 =
      (η + A * r ^ 2 - K₁ * r) + (b₃ / (2 * ε) - Lα * b₂) * r ^ 2 := by
    dsimp [A]; field_simp [hε_pos.ne']; ring
  linarith

section FlattenedBarrier

variable {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin p)}
  {Sx : Set (EuclideanSpace ℝ (Fin n))} {Uset : Set (EuclideanSpace ℝ (Fin m))}
  {h : EuclideanSpace ℝ (Fin n) → ℝ} {U : EuclideanSpace ℝ (Fin p) → ℝ}
  {zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
  {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {α : ℝ → ℝ} {Lf Lg Lπ Lα η b₁ b₂ b₃ b₄ ε : ℝ}

/-- Combined Lie-derivative lower bound (`\eqref{eq:deltaV_generic}`–`\eqref{eq:last}`) along the
closed-loop error dynamics for `(x, z) ∈ compositeSafeSet h U zeq π` and
`0 < ε < singularPerturbationThreshold ...`. -/
theorem compositeBarrier_lie_bound
    (hlip : IsLipschitzInterconnected f g Lf Lg)
    (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η)
    (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄)
    {Lrs Lh Lzeq : ℝ} (hLrs_nn : 0 ≤ Lrs) (hLh_nn : 0 ≤ Lh) (hLzeq_nn : 0 ≤ Lzeq)
    (hLrs : ∀ x ∈ zeroSuperlevelSet h, ‖reducedDynamics f zeq x (π x)‖ ≤ Lrs)
    (hLh : ∀ x ∈ zeroSuperlevelSet h, ‖gradient h x‖ ≤ Lh)
    (hLzeq : ∀ x ∈ zeroSuperlevelSet h,
      ‖fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) x‖ ≤ Lzeq)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < singularPerturbationThreshold b₂ b₃ b₄ Lf Lα η Lrs Lh Lzeq)
    {x : EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin p)}
    (hxz : (x, z) ∈ compositeSafeSet h U zeq π) :
    -α (compositeBarrier h U zeq π x z) ≤
      ⟪gradient h x, f x z (π x)⟫_ℝ -
        ⟪gradient U (z - closedLoopEquilibrium zeq π x),
          ε⁻¹ • g z x (π x) -
            fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) x
              (f x z (π x))⟫_ℝ := by
  have hx : x ∈ zeroSuperlevelSet h :=
    fst_mem_zeroSuperlevelSet_of_mem_compositeSafeSet hU.nonneg hxz
  set ztilde : EuclideanSpace ℝ (Fin p) := z - closedLoopEquilibrium zeq π x
  have hz_eq : z = ztilde + closedLoopEquilibrium zeq π x := (sub_add_cancel z _).symm
  have hslow_eq : f x z (π x) = closedLoopReducedSlow f zeq π x ztilde := by
    rw [closedLoopReducedSlow_apply, ← hz_eq]
  have hfast_eq : g z x (π x) = closedLoopReducedFast g zeq π ztilde x := by
    rw [closedLoopReducedFast_apply, ← hz_eq]
  have hslow := slow_cbf_lie_bound hlip hcbf hLh_nn hLh hx ztilde
  have hfast := boundaryLayer_lyapunov_lie_bound hlip hcbf hU hLzeq_nn hLrs hLzeq hε_pos
    hx ztilde
  have hα_lip : α (h x) ≤ α (compositeBarrier h U zeq π x z) + Lα * b₂ * ‖ztilde‖ ^ 2 := by
    have hV_nn : 0 ≤ compositeBarrier h U zeq π x z := mem_compositeSafeSet_iff.mp hxz
    have hh_nn : 0 ≤ h x := mem_zeroSuperlevelSet_iff.mp hx
    have hdiff : |α (h x) - α (compositeBarrier h U zeq π x z)| ≤
        Lα * |h x - compositeBarrier h U zeq π x z| :=
      hcbf.lipschitz_α hh_nn hV_nn
    have hsub : h x - compositeBarrier h U zeq π x z = U ztilde := by
      rw [compositeBarrier_apply]; dsimp only [ztilde, closedLoopEquilibrium]; ring
    rw [hsub, abs_of_nonneg (hU.nonneg ztilde)] at hdiff
    have h1 : α (h x) - α (compositeBarrier h U zeq π x z) ≤ Lα * U ztilde :=
      (le_abs_self _).trans hdiff
    have h2 : Lα * U ztilde ≤ Lα * (b₂ * ‖ztilde‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hU.upper_bound ztilde) hcbf.nonneg_Lα
    linarith [show Lα * (b₂ * ‖ztilde‖ ^ 2) = Lα * b₂ * ‖ztilde‖ ^ 2 by ring]
  have hquad := composite_quadratic_bound hU.pos_b₂ hU.pos_b₄ hlip.pos_Lf hcbf.pos_Lα
    hcbf.pos_η hLrs_nn hLh_nn hLzeq_nn hε_pos hε_lt (r := ‖ztilde‖)
  rw [hslow_eq, hfast_eq, inner_sub_right, real_inner_smul_right]
  linarith


end FlattenedBarrier

end MainResult

end Papers.arxiv_2604_02132
