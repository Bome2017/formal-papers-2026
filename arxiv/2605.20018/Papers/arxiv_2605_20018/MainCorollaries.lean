module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José G. Llorente, Artur Nicolau, "The Law
   of the iterated logaritm for smooth functions", arXiv:2605.20018,
   https://arxiv.org/abs/2605.20018. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2605_20018.MainTheorems

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic

/-!
# Main LIL Corollaries, Makarov Upper Bound, Remark 1, Sharpness, and Non-Vacuity Witnesses

This module proves the remaining Section 1 corollaries, remarks, sharpness example, and joint
non-vacuity witnesses of Llorente and Nicolau (*The Law of the Iterated Logarithm for smooth
functions*, `arXiv:2605.20018`, Section 1, `main.tex`, lines 283–299) under standard Lean axioms:

* **Equation `(1.10)` specialization** (`corollary_lil_bloch_inv_sqrt_log`, `\label{laplac1/2}`):
  Makarov's LIL `(1.1)` for smooth Bloch functions with
  `y^3 |∇ Δ u(x, y)| ≤ C₀ (log(1/y))^{-1/2}`.
* **Sharpness of `(1.10)`** (`sharpness_bloch_log_power`, `main.tex:287`): for `1 / 2 < α < 1`,
  `u(x, y) = (log(e + 1 / y))^α` is smooth on `ℝ^{d+1}_+`, belongs to `B_α`, satisfies
  `y^3 |∇ Δ u(x, y)| ≤ C (log(e / y))^{α - 1}`, and violates `(1.1)` at every `x ∈ ℝ^d`.
* **Theorem A upper bound** (`theorem_makarov_upper`, `\label{mak}`, `\label{lil}`): Makarov's
  upper LIL for harmonic Bloch functions on the upper half-space.
* **Remark 1** (`theorem_main_lil_inKClass`, `corollary_lil_inKClass`): full-space LIL for the
  class `K_{ψ, η}` under `HasKIntegralBound ψ η A'`.
* Joint non-degenerate non-vacuity witnesses (`exists_nonconstant_harmonic_bloch_witness` and
  `exists_nonharmonic_inBEClass_inKClass_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_20018

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped InnerProductSpace Laplacian Gradient Interval

/-! ### 1. Equation `(1.10)` Specialization and Theorem A Upper Bound -/

/-- **Equation `(1.10)` specialization (`laplac1/2`)**: a smooth Bloch function satisfying
`y^3 |∇ Δ u(x, y)| ≤ C₀ (log(1/y))^{-1/2}` on `0 < y < 1` obeys Makarov's LIL `(1.1)` for a.e.
`x ∈ ℝ^d`. -/
theorem corollary_lil_bloch_inv_sqrt_log {d : ℕ} {B C₀ : ℝ} (hB : 0 < B) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
      ContDiffOn ℝ 3 u (UpperHalfSpaceRd d) →
      InBClass (fun _ ↦ B) u →
      (∀ (x : EuclideanSpace ℝ (Fin d)) {y : ℝ}, y ∈ Ioo (0 : ℝ) 1 →
        y ^ 3 * gradLaplacianNormHalfSpace u x y ≤ C₀ / Real.sqrt (Real.log (1 / y))) →
      ∀ᵐ x ∂volume,
        Filter.limsup (fun y ↦
          ((|u (x, y)| /
            Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))) : ℝ) :
            EReal)) (𝓝[>] (0 : ℝ)) ≤ (C : EReal) := by
  let B' : ℝ := max B (C₀ / Real.sqrt (Real.log 2))
  have hB' : 0 < B' := hB.trans_le (le_max_left _ _)
  let ε₁ : ℝ → ℝ := fun y ↦ C₀ / Real.sqrt (Real.log (2 / y))
  have hε₁_le : ∀ y ∈ Ioc (0 : ℝ) 1, ε₁ y ≤ B' := fun y hy ↦ by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2y : 2 ≤ 2 / y := by rw [le_div_iff₀ hy.1]; linarith [hy.2]
    have hle : C₀ / Real.sqrt (Real.log (2 / y)) ≤ C₀ / Real.sqrt (Real.log 2) :=
      div_le_div_of_nonneg_left hC₀ (Real.sqrt_pos.mpr hlog2_pos)
        (Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) h2y))
    exact hle.trans (le_max_right _ _)
  have hlim₁ : Filter.limsup (fun y ↦
      ((ε₁ y * Real.sqrt (Real.log (1 / y) / Real.log (Real.log (Real.log (1 / y)))) : ℝ) :
        EReal)) (𝓝[>] (0 : ℝ)) ≤ (0 : EReal) := by
    have hlog_top := tendsto_log_one_div_atTop
    have hlll_top : Tendsto (fun y : ℝ ↦ Real.log (Real.log (Real.log (1 / y)))) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hlog_top)
    have hzero : Tendsto (fun y : ℝ ↦ C₀ / Real.sqrt (Real.log (Real.log (Real.log (1 / y)))))
        (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hlll_top)
    refine ereal_limsup_le_of_eventually_lt fun r hr ↦ ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hlog_top.eventually_gt_atTop 0,
      hlll_top.eventually_gt_atTop 0, hzero.eventually (gt_mem_nhds hr)]
      with y hy hlog_pos hlll_pos hzr
    have hle_log : Real.log (1 / y) ≤ Real.log (2 / y) :=
      Real.log_le_log (div_pos one_pos hy.1) (div_le_div_of_nonneg_right (by norm_num) hy.1.le)
    have hbound : ε₁ y * Real.sqrt (Real.log (1 / y) / Real.log (Real.log (Real.log (1 / y)))) ≤
        C₀ / Real.sqrt (Real.log (Real.log (Real.log (1 / y)))) := by
      dsimp only [ε₁]
      rw [Real.sqrt_div hlog_pos.le]
      have hdiv_le : Real.sqrt (Real.log (1 / y)) / Real.sqrt (Real.log (2 / y)) ≤ 1 :=
        (div_le_one (Real.sqrt_pos.mpr (hlog_pos.trans_le hle_log))).mpr (Real.sqrt_le_sqrt hle_log)
      calc
        C₀ / Real.sqrt (Real.log (2 / y)) *
            (Real.sqrt (Real.log (1 / y)) / Real.sqrt (Real.log (Real.log (Real.log (1 / y)))))
            = (C₀ / Real.sqrt (Real.log (Real.log (Real.log (1 / y))))) *
                (Real.sqrt (Real.log (1 / y)) / Real.sqrt (Real.log (2 / y))) := by ring
        _ ≤ (C₀ / Real.sqrt (Real.log (Real.log (Real.log (1 / y))))) * 1 :=
              mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = C₀ / Real.sqrt (Real.log (Real.log (Real.log (1 / y)))) := mul_one _
    exact hbound.trans_lt hzr
  obtain ⟨C, hC, hcor⟩ := corollary_lil_bloch (d := d) hB' le_rfl
  refine ⟨C, hC, fun u hu3 huB huE ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ u ((2 : ℝ)⁻¹ • p.1, (2 : ℝ)⁻¹ * p.2)
  have hlift_v : liftHalfSpace v = fun z ↦ liftHalfSpace u ((2 : ℝ)⁻¹ • z) := by
    funext z
    rw [liftHalfSpace_apply, liftHalfSpace_apply, map_smul]
    rfl
  have hv3 : ContDiffOn ℝ 3 v (UpperHalfSpaceRd d) := by
    let T : EuclideanSpace ℝ (Fin d) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
      (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d) × ℝ)
    have hsc : ContDiff ℝ 3 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ((2 : ℝ)⁻¹ • p.1, (2 : ℝ)⁻¹ * p.2)) := T.contDiff
    exact hu3.comp hsc.contDiffOn fun p hp ↦
      mem_upperHalfSpaceRd.mpr (mul_pos (by norm_num) (mem_upperHalfSpaceRd.mp hp))
  have hvB : InBClass (fun _ ↦ B') v := by
    refine (inBClass_iff _ _).mpr ⟨hv3.of_le (by norm_num), fun x y hy ↦ ?_⟩
    have hgrad : gradNormHalfSpace v x y =
        (2 : ℝ)⁻¹ * gradNormHalfSpace u ((2 : ℝ)⁻¹ • x) ((2 : ℝ)⁻¹ * y) := by
      rw [gradNormHalfSpace_def, gradNormHalfSpace_def, hlift_v]
      have hfd : fderiv ℝ (fun z ↦ liftHalfSpace u ((2 : ℝ)⁻¹ • z)) (halfSpaceEquiv d (x, y)) =
          (2 : ℝ)⁻¹ • fderiv ℝ (liftHalfSpace u) ((2 : ℝ)⁻¹ • halfSpaceEquiv d (x, y)) := by
        have hdiff : DifferentiableAt ℝ (liftHalfSpace u) ((2 : ℝ)⁻¹ • halfSpaceEquiv d (x,
          y)) := by
          have hmem : ((2 : ℝ)⁻¹ • x, (2 : ℝ)⁻¹ * y) ∈ UpperHalfSpaceRd d :=
            mem_upperHalfSpaceRd.mpr (mul_pos (by norm_num) hy.1)
          have h1 : DifferentiableAt ℝ u ((2 : ℝ)⁻¹ • x, (2 : ℝ)⁻¹ * y) :=
            (hu3.contDiffAt ((isOpen_upperHalfSpaceRd d).mem_nhds hmem)).differentiableAt
              (by norm_num)
          have h2 : (halfSpaceEquiv d).symm ((2 : ℝ)⁻¹ • halfSpaceEquiv d (x, y)) =
              ((2 : ℝ)⁻¹ • x, (2 : ℝ)⁻¹ * y) := by
            rw [map_smul, ContinuousLinearEquiv.symm_apply_apply]; rfl
          rw [liftHalfSpace_def]
          exact (h2.symm ▸ h1).comp _ (halfSpaceEquiv d).symm.differentiableAt
        have hcomp : HasFDerivAt (fun z ↦ liftHalfSpace u ((2 : ℝ)⁻¹ • z))
            ((fderiv ℝ (liftHalfSpace u) ((2 : ℝ)⁻¹ • halfSpaceEquiv d (x, y))).comp
              ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))))
            (halfSpaceEquiv d (x, y)) :=
          hdiff.hasFDerivAt.comp _ ((hasFDerivAt_id _).const_smul (2 : ℝ)⁻¹)
        rw [hcomp.fderiv]
        ext w; simp
      rw [hfd, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹), ← map_smul]
      rfl
    rw [hgrad, ← mul_assoc, mul_comm y (2 : ℝ)⁻¹]
    exact (((inBClass_iff _ _).mp huB).2 ((2 : ℝ)⁻¹ • x)
      ⟨mul_pos (by norm_num) hy.1, by linarith [hy.2]⟩).trans (le_max_left _ _)
  have hvE : InBEClass (fun _ ↦ B') ε₁ v := by
    refine (inBEClass_iff _ _ _).mpr ⟨hv3, hvB, fun x y hy ↦ ?_⟩
    have hgradL : gradLaplacianNormHalfSpace v x y =
        (2 : ℝ)⁻¹ ^ 3 * gradLaplacianNormHalfSpace u ((2 : ℝ)⁻¹ • x) ((2 : ℝ)⁻¹ * y) := by
      rw [gradLaplacianNormHalfSpace_def, gradLaplacianNormHalfSpace_def, hlift_v,
        TauCeti.laplacian_comp_smul_right]
      have hΔ_diff : DifferentiableAt ℝ (Δ (liftHalfSpace u))
          ((2 : ℝ)⁻¹ • halfSpaceEquiv d (x, y)) := by
        let e := halfSpaceEquiv d
        have he_open : IsOpen (e '' UpperHalfSpaceRd d) :=
          e.toHomeomorph.isOpenMap _ (isOpen_upperHalfSpaceRd d)
        have hlift3 : ContDiffOn ℝ 3 (liftHalfSpace u) (e '' UpperHalfSpaceRd d) := by
          rw [liftHalfSpace_def]
          exact hu3.comp e.symm.contDiff.contDiffOn fun z hz ↦ by
            rcases hz with ⟨p, hp, rfl⟩; simpa [e] using hp
        have hΔ_cd : ContDiffOn ℝ 1 (Δ (liftHalfSpace u)) (e '' UpperHalfSpaceRd d) := by
          have hf2 := hlift3.fderiv_of_isOpen he_open (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
          have hf1 := hf2.fderiv_of_isOpen he_open (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
          rw [show Δ (liftHalfSpace u) = TauCeti.traceL ∘ fderiv ℝ (fderiv ℝ (liftHalfSpace u))
            from funext (TauCeti.laplacian_eq_traceL _)]
          exact (TauCeti.traceL.contDiff.of_le le_top).contDiffOn.comp hf1 (mapsTo_univ _ _)
        have hmem : (2 : ℝ)⁻¹ • e (x, y) ∈ e '' UpperHalfSpaceRd d := by
          rw [← map_smul]
          exact mem_image_of_mem e (mem_upperHalfSpaceRd.mpr (mul_pos (by norm_num) hy.1))
        exact (hΔ_cd.contDiffAt (he_open.mem_nhds hmem)).differentiableAt one_ne_zero
      have hcomp : HasFDerivAt (fun z ↦ (2 : ℝ)⁻¹ ^ 2 • Δ (liftHalfSpace u) ((2 : ℝ)⁻¹ • z))
          ((2 : ℝ)⁻¹ ^ 3 • fderiv ℝ (Δ (liftHalfSpace u)) ((2 : ℝ)⁻¹ • halfSpaceEquiv d (x, y)))
          (halfSpaceEquiv d (x, y)) := by
        have h1 : HasFDerivAt (fun z ↦ Δ (liftHalfSpace u) ((2 : ℝ)⁻¹ • z))
            ((fderiv ℝ (Δ (liftHalfSpace u)) ((2 : ℝ)⁻¹ • halfSpaceEquiv d (x, y))).comp
              ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 1)))))
            (halfSpaceEquiv d (x, y)) :=
          hΔ_diff.hasFDerivAt.comp _ ((hasFDerivAt_id _).const_smul (2 : ℝ)⁻¹)
        convert h1.const_smul ((2 : ℝ)⁻¹ ^ 2) using 1
        ext w; simp; ring
      rw [hcomp.fderiv, norm_smul, Real.norm_of_nonneg (by positivity), ← map_smul]
      rfl
    rw [hgradL, ← mul_assoc, ← mul_pow, mul_comm y (2 : ℝ)⁻¹]
    have hdiv_eq : 1 / ((2 : ℝ)⁻¹ * y) = 2 / y := by field_simp [hy.1.ne']
    have hmem_half : (2 : ℝ)⁻¹ * y ∈ Ioo (0 : ℝ) 1 :=
      ⟨mul_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) hy.1, by linarith [hy.2]⟩
    simpa [ε₁, hdiv_eq] using huE ((2 : ℝ)⁻¹ • x) hmem_half
  have hae_v := hcor ε₁ hε₁_le hlim₁ v hvE
  let e2 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ (2 : ℝ) • x
  have hqmp : QuasiMeasurePreserving e2 volume volume := by
    refine ⟨(continuous_const_smul (2 : ℝ)).measurable.aemeasurable,
      Measure.AbsolutelyContinuous.mk ?_⟩
    intro s hs hμs
    rw [Measure.map_apply (continuous_const_smul (2 : ℝ)).measurable hs,
      Measure.addHaar_preimage_smul volume (by norm_num : (2 : ℝ) ≠ 0) s, hμs, mul_zero]
  filter_upwards [hqmp.ae hae_v] with x hx
  have hv_eval : ∀ y : ℝ, v (e2 x, 2 * y) = u (x, y) := fun y ↦ by
    dsimp only [v, e2]
    rw [smul_smul, show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, one_smul,
      show (2 : ℝ)⁻¹ * (2 * y) = y by ring]
  have hmap_2 : Tendsto (fun y : ℝ ↦ 2 * y) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun y hy ↦ mul_pos two_pos hy⟩
    have hc : Continuous (fun y : ℝ ↦ (2 : ℝ) * y) := continuous_const.mul continuous_id
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlimsup_2 : Filter.limsup (fun y ↦
      ((|u (x, y)| /
        Real.sqrt (Real.log (1 / (2 * y)) *
          Real.log (Real.log (Real.log (1 / (2 * y))))) : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
      (C : EReal) := by
    refine ereal_limsup_le_of_eventually_lt fun r hr ↦ ?_
    filter_upwards [hmap_2.eventually (eventually_lt_of_ereal_limsup_le hx hr)] with y hy
    simpa only [hv_eval] using hy
  have hlog_top := tendsto_log_one_div_atTop
  have hll_top : Tendsto (fun y : ℝ ↦ Real.log (Real.log (1 / y))) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hlll_top : Tendsto (fun y : ℝ ↦ Real.log (Real.log (Real.log (1 / y)))) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hll_top
  have hratio_2 : Tendsto (fun y : ℝ ↦
      Real.sqrt (Real.log (1 / (2 * y)) * Real.log (Real.log (Real.log (1 / (2 * y))))) /
      Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y))))) (𝓝[>] (0 : ℝ))
      (𝓝 1) := by
    have h1 : Tendsto (fun y : ℝ ↦ Real.log (1 / (2 * y)) / Real.log (1 / y)) (𝓝[>] 0) (𝓝 1) := by
      have hsub : Tendsto (fun y : ℝ ↦ 1 - Real.log 2 / Real.log (1 / y)) (𝓝[>] 0) (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_top)
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hlog_top.eventually_gt_atTop 0] with y hy hlp
      rw [show 1 / (2 * y) =
        (1 / y) / 2 by ring, Real.log_div (div_pos one_pos hy.1).ne' two_ne_zero,
        sub_div, div_self hlp.ne']
    have h2 : Tendsto (fun y : ℝ ↦ Real.log (Real.log (Real.log (1 / (2 * y)))) /
        Real.log (Real.log (Real.log (1 / y)))) (𝓝[>] 0) (𝓝 1) := by
      have hll_ratio : Tendsto (fun y : ℝ ↦ Real.log (Real.log (1 / (2 * y))) /
          Real.log (Real.log (1 / y))) (𝓝[>] 0) (𝓝 1) := by
        have h_log_h1 : Tendsto (fun y : ℝ ↦ Real.log (Real.log (1 / (2 * y)) / Real.log (1 / y)))
            (𝓝[>] 0) (𝓝 0) := by
          simpa only [Function.comp_def, Real.log_one] using
            (Real.continuousAt_log one_ne_zero).tendsto.comp h1
        have hadd : Tendsto (fun y : ℝ ↦ 1 + Real.log (Real.log (1 / (2 * y)) / Real.log (1 / y)) /
            Real.log (Real.log (1 / y))) (𝓝[>] 0) (𝓝 1) := by
          simpa using tendsto_const_nhds.add (h_log_h1.div_atTop hll_top)
        refine hadd.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4),
          hlog_top.eventually_gt_atTop 1, hll_top.eventually_gt_atTop 0] with y hy hlp hllp
        have hlog2y_pos : 0 < Real.log (1 / (2 * y)) :=
          Real.log_pos ((one_lt_div (mul_pos two_pos hy.1)).mpr (by linarith [hy.2]))
        rw [Real.log_div hlog2y_pos.ne' (zero_lt_one.trans hlp).ne', sub_div, div_self hllp.ne']
        ring
      have h_log_h2 : Tendsto (fun y : ℝ ↦ Real.log (Real.log (Real.log (1 / (2 * y))) /
          Real.log (Real.log (1 / y)))) (𝓝[>] 0) (𝓝 0) := by
        simpa only [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hll_ratio
      have hadd2 : Tendsto (fun y : ℝ ↦ 1 + Real.log (Real.log (Real.log (1 / (2 * y))) /
          Real.log (Real.log (1 / y))) / Real.log (Real.log (Real.log (1 / y)))) (𝓝[>] 0) (𝓝 1)
            := by
        simpa using tendsto_const_nhds.add (h_log_h2.div_atTop hlll_top)
      refine hadd2.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4),
        (hlog_top.comp hmap_2).eventually_gt_atTop (Real.exp 1),
        hll_top.eventually_gt_atTop 0, hlll_top.eventually_gt_atTop 0]
        with y _ h2y_big hllp hlllp
      have hll2y_pos : 0 < Real.log (Real.log (1 / (2 * y))) :=
        Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans h2y_big)
      rw [Real.log_div hll2y_pos.ne' hllp.ne', sub_div, div_self hlllp.ne']
      ring
    have hprod : Tendsto (fun y : ℝ ↦ Real.sqrt ((Real.log (1 / (2 * y)) / Real.log (1 / y)) *
        (Real.log (Real.log (Real.log (1 / (2 * y)))) /
          Real.log (Real.log (Real.log (1 / y)))))) (𝓝[>] 0) (𝓝 1) := by
      have h12 : Tendsto (fun y : ℝ ↦ (Real.log (1 / (2 * y)) / Real.log (1 / y)) *
          (Real.log (Real.log (Real.log (1 / (2 * y)))) /
            Real.log (Real.log (Real.log (1 / y))))) (𝓝[>] 0) (𝓝 1) := by
        simpa only [mul_one] using h1.mul h2
      simpa only [Function.comp_def, Real.sqrt_one] using
        (Real.continuous_sqrt.tendsto 1).comp h12
    refine hprod.congr' ?_
    filter_upwards [hlog_top.eventually_gt_atTop 0, hlll_top.eventually_gt_atTop 0,
      (hlog_top.comp hmap_2).eventually_gt_atTop 0,
      (hlll_top.comp hmap_2).eventually_gt_atTop 0] with y h1p h3p h12p h32p
    dsimp only [Function.comp_def] at h12p h32p
    rw [show (Real.log (1 / (2 * y)) / Real.log (1 / y)) *
        (Real.log (Real.log (Real.log (1 / (2 * y)))) /
          Real.log (Real.log (Real.log (1 / y)))) =
        (Real.log (1 / (2 * y)) * Real.log (Real.log (Real.log (1 / (2 * y))))) /
        (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))) by ring,
      Real.sqrt_div (mul_nonneg h12p.le h32p.le)]
  have hmul := ereal_limsup_mul_tendsto
    (f := fun y ↦ |u (x, y)| /
      Real.sqrt (Real.log (1 / (2 * y)) * Real.log (Real.log (Real.log (1 / (2 * y))))))
    (g := fun y ↦
      Real.sqrt (Real.log (1 / (2 * y)) * Real.log (Real.log (Real.log (1 / (2 * y))))) /
      Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))))
    (by
      filter_upwards [(hlog_top.comp hmap_2).eventually_gt_atTop 0,
        (hlll_top.comp hmap_2).eventually_gt_atTop 0] with y _ _
      exact div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    (by
      filter_upwards [hlog_top.eventually_gt_atTop 0, hlll_top.eventually_gt_atTop 0,
        (hlog_top.comp hmap_2).eventually_gt_atTop 0,
        (hlll_top.comp hmap_2).eventually_gt_atTop 0] with y h1p h3p h12p h32p
      exact div_pos (Real.sqrt_pos.mpr (mul_pos h12p h32p)) (Real.sqrt_pos.mpr (mul_pos h1p h3p)))
    hC.le zero_lt_one hlimsup_2 hratio_2
  have hcongr : (fun y ↦ ((|u (x, y)| /
        Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))) : ℝ) : EReal)) =ᶠ[
      𝓝[>] (0 : ℝ)]
      fun y ↦ (((|u (x, y)| /
          Real.sqrt (Real.log (1 / (2 * y)) * Real.log (Real.log (Real.log (1 / (2 * y)))))) *
        (Real.sqrt (Real.log (1 / (2 * y)) * Real.log (Real.log (Real.log (1 / (2 * y))))) /
          Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y))))) : ℝ) : EReal) := by
    filter_upwards [(hlog_top.comp hmap_2).eventually_gt_atTop 0,
      (hlll_top.comp hmap_2).eventually_gt_atTop 0] with y h12p h32p
    dsimp only [Function.comp_def] at h12p h32p
    rw [div_mul_div_cancel₀ (Real.sqrt_pos.mpr (mul_pos h12p h32p)).ne']
  simpa only [mul_one] using (Filter.limsup_congr hcongr).le.trans hmul

/-- **Theorem A upper bound (`mak`, `(1.1)`)**: Makarov's Law of the Iterated Logarithm for
harmonic Bloch functions in the upper half-space $\mathbb{R}^{d+1}_+$. -/
theorem theorem_makarov_upper {d : ℕ} {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
      InnerProductSpace.HarmonicOnNhd (liftHalfSpace u)
        {z : EuclideanSpace ℝ (Fin (d + 1)) | 0 < z (Fin.last d)} →
      InBClass (fun _ ↦ B) u →
      ∀ᵐ x ∂volume,
        Filter.limsup (fun y ↦
          ((|u (x, y)| /
            Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))) : ℝ) :
            EReal)) (𝓝[>] (0 : ℝ)) ≤ (C : EReal) := by
  have hlim0 : Filter.limsup (fun y ↦
      (((0 : ℝ) * Real.sqrt (Real.log (1 / y) / Real.log (Real.log (Real.log (1 / y)))) : ℝ) :
        EReal)) (𝓝[>] (0 : ℝ)) ≤ (0 : EReal) := by
    simp
  obtain ⟨C, hC, hcor⟩ := corollary_lil_bloch (d := d) hB le_rfl
  refine ⟨C, hC, fun u hu_harm huB ↦ hcor (fun _ ↦ 0) (fun _ _ ↦ hB.le) hlim0 u ?_⟩
  let H : Set (EuclideanSpace ℝ (Fin (d + 1))) := {z | 0 < z (Fin.last d)}
  have hH_open : IsOpen H :=
    isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last d)).continuous
  have h3_lift : ContDiffOn ℝ 3 (liftHalfSpace u) H :=
    (hu_harm.analyticOnNhd.contDiffOn hH_open.uniqueDiffOn).of_le le_top
  have h3_u : ContDiffOn ℝ 3 u (UpperHalfSpaceRd d) := by
    have hcomp : u = liftHalfSpace u ∘ halfSpaceEquiv d := by
      funext p; rw [Function.comp_apply, liftHalfSpace_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    rw [hcomp]
    refine h3_lift.comp (halfSpaceEquiv d).contDiff.contDiffOn fun p hp ↦ ?_
    change 0 < (halfSpaceEquiv d (p.1, p.2)) (Fin.last d)
    rw [halfSpaceEquiv_apply_last]
    exact mem_upperHalfSpaceRd.mp hp
  refine (inBEClass_iff _ _ _).mpr ⟨h3_u, huB, fun x y hy ↦ ?_⟩
  have hmem : halfSpaceEquiv d (x, y) ∈ H := by
    change 0 < (halfSpaceEquiv d (x, y)) (Fin.last d)
    rw [halfSpaceEquiv_apply_last]
    exact hy.1
  have hev_zero : Δ (liftHalfSpace u) =ᶠ[𝓝 (halfSpaceEquiv d (x, y))] fun _ ↦ (0 : ℝ) :=
    (hu_harm _ hmem).2
  have hfderiv_zero : fderiv ℝ (Δ (liftHalfSpace u)) (halfSpaceEquiv d (x, y)) = 0 := by
    rw [hev_zero.fderiv_eq, fderiv_const_apply]
  rw [gradLaplacianNormHalfSpace_def, hfderiv_zero, norm_zero, mul_zero]

/-! ### 2. Remark 1: Full-Space LIL in $\mathcal{K}_{\psi, \eta}$ -/

/-- **Remark 1, first part (`main.tex`, lines 293–298)**: full-space LIL `(1.7)` for the class
`K_{ψ, η}` under `HasKIntegralBound ψ η A'`. -/
theorem theorem_main_lil_inKClass {d : ℕ} {ψ η : ℝ → ℝ} {A A' : ℝ}
    (hψ : IsNonincreasingGauge ψ) (hA : HasIntegralAverageBound ψ A)
    (hK : HasKIntegralBound ψ η A') :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ, InKClass ψ η u →
      ∀ᵐ x ∂volume,
        Filter.limsup (fun y ↦
          ((|u (x, y) - ∫ t in y..1, t * laplacianHalfSpace u x t| /
            Real.sqrt (squareFunctionPsi ψ y *
              Real.log (Real.log (squareFunctionPsi ψ y))) : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
          (C : EReal) := by
  obtain ⟨C, hC, hcube⟩ := ae_limsup_main_on_unitCubeRd_of_inKClass (d := d) hψ hA hK
  refine ⟨C, hC, fun u hu ↦ ae_of_ae_unitCubeRd_translate fun a ↦ ?_⟩
  filter_upwards [hcube (fun p ↦ u (p.1 + a, p.2)) (inKClass_translate hu a)] with x hx hxQ
  have hlap : ∀ t : ℝ, laplacianHalfSpace (fun p ↦ u (p.1 + a, p.2)) x t =
      laplacianHalfSpace u (x + a) t :=
    fun t ↦ laplacianHalfSpace_translate a u x t
  simpa only [hlap] using hx hxQ

/-- **Remark 1, second part (`main.tex`, lines 293–298)**: for `u ∈ K_{ψ, η}` under
`HasKIntegralBound ψ η A'`, the Laplacian integral is bounded by
`A' ψ(y) = o(√(Ψ(y) log log Ψ(y)))`, so
`limsup_{y → 0⁺} |u(x, y)| / √(Ψ(y) log log Ψ(y)) ≤ C` for a.e. `x ∈ ℝ^d`. -/
theorem corollary_lil_inKClass {d : ℕ} {ψ η : ℝ → ℝ} {A A' : ℝ}
    (hψ : IsNonincreasingGauge ψ) (hA : HasIntegralAverageBound ψ A)
    (hK : HasKIntegralBound ψ η A') :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ, InKClass ψ η u →
      ∀ᵐ x ∂volume,
        Filter.limsup (fun y ↦
          ((|u (x, y)| /
            Real.sqrt (squareFunctionPsi ψ y *
              Real.log (Real.log (squareFunctionPsi ψ y))) : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
          (C : EReal) := by
  obtain ⟨C, hC, hmain⟩ := theorem_main_lil_inKClass (d := d) hψ hA hK
  obtain ⟨hψ_pos, _⟩ := (isNonincreasingGauge_iff ψ).mp hψ
  obtain ⟨hA_pos, _⟩ := (hasIntegralAverageBound_iff ψ A).mp hA
  obtain ⟨hA'_pos, hK_bound⟩ := (hasKIntegralBound_iff ψ η A').mp hK
  let D : ℝ → ℝ := fun y ↦
    Real.sqrt (squareFunctionPsi ψ y * Real.log (Real.log (squareFunctionPsi ψ y)))
  have hPsi_top := tendsto_squareFunctionPsi_atTop hψ
  have hll_top : Tendsto (fun y ↦ Real.log (Real.log (squareFunctionPsi ψ y))) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hPsi_top)
  have hD_top : Tendsto D (𝓝[>] 0) atTop := tendsto_sqrt_squareFunctionPsi_log_log_atTop hψ
  have herr_zero : Tendsto (fun y ↦ A' * ψ y / D y) (𝓝[>] 0) (𝓝 0) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hup : Tendsto (fun y ↦ (A' * (2 * A / Real.sqrt (Real.log 2))) /
        Real.sqrt (Real.log (Real.log (squareFunctionPsi ψ y)))) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hll_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hD_top.eventually_gt_atTop 0] with y hy hDp
      exact div_nonneg (mul_nonneg hA'_pos.le (hψ_pos y hy).le) hDp.le
    · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
        hPsi_top.eventually_gt_atTop 0, hll_top.eventually_gt_atTop 0] with y hy hPp hllp
      have hsq := squareFunctionPsi_ge_const_mul_sq hψ hA hy
      have hψ_le : ψ y ≤ (2 * A / Real.sqrt (Real.log 2)) * Real.sqrt (squareFunctionPsi ψ y) := by
        have h1 : ψ y ^ 2 ≤ (4 * A ^ 2 / Real.log 2) * squareFunctionPsi ψ y := by
          rw [div_mul_eq_mul_div] at hsq
          have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * A ^ 2)).mp hsq
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
        have hrew : (2 * A / Real.sqrt (Real.log 2)) * Real.sqrt (squareFunctionPsi ψ y) =
            Real.sqrt ((4 * A ^ 2 / Real.log 2) * squareFunctionPsi ψ y) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
            show (4 : ℝ) * A ^ 2 = (2 * A) ^ 2 by ring, Real.sqrt_sq (by positivity)]
        rw [hrew, ← Real.sqrt_sq (hψ_pos y ⟨hy.1, by linarith [hy.2]⟩).le]
        exact Real.sqrt_le_sqrt h1
      have hD_eq : D y = Real.sqrt (squareFunctionPsi ψ y) *
          Real.sqrt (Real.log (Real.log (squareFunctionPsi ψ y))) := by
        simp only [D, Real.sqrt_mul hPp.le]
      rw [hD_eq]
      calc
        A' * ψ y / (Real.sqrt (squareFunctionPsi ψ y) *
            Real.sqrt (Real.log (Real.log (squareFunctionPsi ψ y))))
            ≤ A' * ((2 * A / Real.sqrt (Real.log 2)) * Real.sqrt (squareFunctionPsi ψ y)) /
                (Real.sqrt (squareFunctionPsi ψ y) *
                  Real.sqrt (Real.log (Real.log (squareFunctionPsi ψ y)))) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hψ_le hA'_pos.le)
                (by positivity)
        _ = (A' * (2 * A / Real.sqrt (Real.log 2))) /
              Real.sqrt (Real.log (Real.log (squareFunctionPsi ψ y))) := by
              have hsp : Real.sqrt (squareFunctionPsi ψ y) ≠ 0 := (Real.sqrt_pos.mpr hPp).ne'
              field_simp [hsp]
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  obtain ⟨hu2, _, hK_u⟩ := (inKClass_iff ψ η u).mp hu
  filter_upwards [hmain u hu] with x hx
  refine ereal_limsup_le_of_eventually_lt fun r hr ↦ ?_
  let δ : ℝ := (r - C) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have h1 := eventually_lt_of_ereal_limsup_le hx (by linarith : C < C + δ)
  have h2 := herr_zero.eventually (gt_mem_nhds hδ)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hD_top.eventually_gt_atTop 0, h1, h2]
    with y hy hDp h1y h2y
  have hint_Δ : IntervalIntegrable (fun t ↦ t * laplacianHalfSpace u x t) volume y 1 := by
    have hlift2 : ContDiffOn ℝ 2 (liftHalfSpace u) (halfSpaceEquiv d '' UpperHalfSpaceRd d) := by
      rw [liftHalfSpace_def]
      exact hu2.comp (halfSpaceEquiv d).symm.contDiff.contDiffOn fun z hz ↦ by
        rcases hz with ⟨p, hp, rfl⟩; simpa using hp
    have he_open := (halfSpaceEquiv d).toHomeomorph.isOpenMap _ (isOpen_upperHalfSpaceRd d)
    have hcont : ContinuousOn (fun t : ℝ ↦ t * laplacianHalfSpace u x t) (Icc y 1) := by
      refine continuousOn_id.mul ?_
      have hmap : MapsTo (fun t : ℝ ↦ halfSpaceEquiv d (x, t)) (Icc y 1)
          (halfSpaceEquiv d '' UpperHalfSpaceRd d) := fun t ht ↦
        mem_image_of_mem _ (mem_upperHalfSpaceRd.mpr (hy.1.trans_le ht.1))
      exact ((hlift2.continuousOn_laplacian he_open).comp
        ((halfSpaceEquiv d).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        hmap).congr fun t _ ↦ laplacianHalfSpace_def u x t
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hy.2).mpr hcont.integrableOn_Icc
  have hlap_le : |∫ t in y..1, t * laplacianHalfSpace u x t| ≤ A' * ψ y := by
    obtain ⟨hint_η, hη_le⟩ := hK_bound y hy
    calc
      |∫ t in y..1, t * laplacianHalfSpace u x t|
          ≤ ∫ t in y..1, |t * laplacianHalfSpace u x t| :=
            intervalIntegral.abs_integral_le_integral_abs hy.2
      _ ≤ ∫ t in y..1, η t / t := by
            refine intervalIntegral.integral_mono_on hy.2 hint_Δ.abs hint_η fun t ht ↦ ?_
            have ht0 : 0 < t := hy.1.trans_le ht.1
            rw [abs_mul, abs_of_pos ht0]
            calc
              t * |laplacianHalfSpace u x t|
                  = (t ^ 2 * |laplacianHalfSpace u x t|) / t := by field_simp [ht0.ne']
              _ ≤ η t / t := div_le_div_of_nonneg_right (hK_u x ⟨ht0, ht.2⟩) ht0.le
      _ ≤ A' * ψ y := hη_le
  have htri : |u (x, y)| ≤ |u (x, y) - ∫ t in y..1, t * laplacianHalfSpace u x t| +
      |∫ t in y..1, t * laplacianHalfSpace u x t| := by
    simpa using abs_add_le (u (x, y) - ∫ t in y..1, t * laplacianHalfSpace u x t)
      (∫ t in y..1, t * laplacianHalfSpace u x t)
  have hdiv : |u (x, y)| / D y ≤
      |u (x, y) - ∫ t in y..1, t * laplacianHalfSpace u x t| / D y + A' * ψ y / D y := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (htri.trans (add_le_add le_rfl hlap_le)) hDp.le
  dsimp only [D, δ] at h1y h2y hdiv ⊢
  linarith

/-! ### 3. Coordinate Calculus Helpers and Sharpness of `(1.10)` -/

private lemma laplacian_comp_coord_at {n : ℕ} (i : Fin n) {F : ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F (z i)) :
    Δ (fun w : EuclideanSpace ℝ (Fin n) ↦ F (w i)) z = deriv (deriv F) (z i) := by
  let q : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hq_cd : ContDiffAt ℝ 2 q z := q.contDiff.contDiffAt
  have hq_lap : Δ (⇑q) z = 0 := by
    rw [TauCeti.laplacian_eq_traceL]
    have hfd : fderiv ℝ (⇑q) = fun _ ↦ q := funext fun _ ↦ q.fderiv
    rw [hfd, fderiv_const_apply, map_zero]
  have hq_grad : ‖∇ (⇑q) z‖ = 1 := by
    have hgrad : ∇ (⇑q) z = EuclideanSpace.single i (1 : ℝ) := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [gradient, toDual_symm_apply, q.fderiv]
      simp [q, EuclideanSpace.inner_single_left]
    rw [hgrad]
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hcomp := ContDiffAt.laplacian_comp (F := F) (q := ⇑q) (x := z) hF hq_cd
  change Δ (F ∘ q) z = deriv (deriv F) (z i)
  rw [hcomp, hq_grad, hq_lap]
  simp [q]

private lemma gradient_comp_coord {n : ℕ} (i : Fin n) {F : ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F (z i)) :
    ∇ (fun w : EuclideanSpace ℝ (Fin n) ↦ F (w i)) z =
      deriv F (z i) • EuclideanSpace.single i (1 : ℝ) := by
  let q : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hfd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ F (w i))
      (deriv F (z i) • q) z := by
    have h1 := hF.hasDerivAt.comp_hasFDerivAt z q.hasFDerivAt
    simpa [q, Function.comp_def] using h1
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [gradient, toDual_symm_apply, hfd.fderiv, smul_apply, smul_eq_mul,
    inner_smul_left]
  simp [q, EuclideanSpace.inner_single_left]

private lemma opNorm_proj_le_one {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) v i

/-- **Remark 1, constant-gauge specialization (`main.tex`, line 298)**: when `ψ ≡ B > 0` is
constant and `η` satisfies `(1.11)` (`∫_y^1 η(t)/t dt ≤ A' B`), then `Ψ(y) = B^2 log(1/y)` and
Makarov's LIL `(1.1)` holds for every `u ∈ K_{B, η}` and a.e. `x ∈ ℝ^d`. -/
theorem corollary_lil_inKClass_const {d : ℕ} {B A' : ℝ} {η : ℝ → ℝ}
    (hB : 0 < B) (hK : HasKIntegralBound (fun _ ↦ B) η A') :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ, InKClass (fun _ ↦ B) η u →
      ∀ᵐ x ∂volume,
        Filter.limsup (fun y ↦
          ((|u (x, y)| /
            Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))) : ℝ) :
            EReal)) (𝓝[>] (0 : ℝ)) ≤ (C : EReal) := by
  obtain ⟨C₁, hC₁, hcor⟩ := corollary_lil_inKClass (d := d) (isNonincreasingGauge_const hB)
    (hasIntegralAverageBound_const B) hK
  have hlog_top : Tendsto (fun y : ℝ ↦ Real.log (1 / y)) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_log_one_div_atTop
  have hlll_top : Tendsto (fun y : ℝ ↦ Real.log (Real.log (Real.log (1 / y)))) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hlog_top)
  have hD_B_top := tendsto_sqrt_squareFunctionPsi_log_log_atTop (isNonincreasingGauge_const hB)
  have hll_ratio : Tendsto (fun X : ℝ ↦
      Real.log (Real.log (B ^ 2 * X)) / Real.log (Real.log X)) atTop (𝓝 1) := by
    have hll_X : Tendsto (fun X : ℝ ↦ Real.log (Real.log X)) atTop atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    have hdiv_log : Tendsto (fun X : ℝ ↦ Real.log (B ^ 2) / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h1p : Tendsto (fun X : ℝ ↦ Real.log (1 + Real.log (B ^ 2) / Real.log X)) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp
        (by simpa using tendsto_const_nhds.add hdiv_log :
          Tendsto (fun X : ℝ ↦ 1 + Real.log (B ^ 2) / Real.log X) atTop (𝓝 1))
      simpa only [Function.comp_def, Real.log_one] using h
    have hadd : Tendsto (fun X : ℝ ↦
        1 + Real.log (1 + Real.log (B ^ 2) / Real.log X) / Real.log (Real.log X)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (h1p.div_atTop hll_X)
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 (Real.exp (|Real.log (B ^ 2)| + 2))),
      hll_X.eventually_gt_atTop 0] with X hX hllp
    have hX0 : 0 < X := zero_lt_one.trans ((le_max_left _ _).trans_lt hX)
    have hlogX_big : |Real.log (B ^ 2)| + 2 < Real.log X := by
      rw [← Real.log_exp (|Real.log (B ^ 2)| + 2)]
      exact Real.log_lt_log (Real.exp_pos _) ((le_max_right _ _).trans_lt hX)
    have hlogX_pos : 0 < Real.log X := by linarith [abs_nonneg (Real.log (B ^ 2))]
    have h1p_pos : 0 < 1 + Real.log (B ^ 2) / Real.log X := by
      have hle : -(Real.log (B ^ 2) / Real.log X) < 1 := by
        rw [← neg_div, div_lt_one hlogX_pos]
        linarith [neg_le_abs (Real.log (B ^ 2)), le_abs_self (Real.log (B ^ 2))]
      linarith
    have hrew : Real.log (B ^ 2 * X) = Real.log X * (1 + Real.log (B ^ 2) / Real.log X) := by
      rw [Real.log_mul (sq_pos_of_pos hB).ne' hX0.ne']
      field_simp [hlogX_pos.ne']; ring
    rw [hrew, Real.log_mul hlogX_pos.ne' h1p_pos.ne', add_div, div_self hllp.ne']
  have hratio : Tendsto (fun y : ℝ ↦
      Real.sqrt (squareFunctionPsi (fun _ ↦ B) y *
        Real.log (Real.log (squareFunctionPsi (fun _ ↦ B) y))) /
      Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))))
      (𝓝[>] (0 : ℝ)) (𝓝 B) := by
    have hbase : Tendsto (fun y : ℝ ↦
        B * Real.sqrt (Real.log (Real.log (B ^ 2 * Real.log (1 / y))) /
          Real.log (Real.log (Real.log (1 / y))))) (𝓝[>] 0) (𝓝 B) := by
      simpa [Real.sqrt_one, mul_one] using
        (((Real.continuous_sqrt.tendsto 1).comp (hll_ratio.comp hlog_top)).const_mul B)
    have hllB_top : Tendsto (fun y : ℝ ↦ Real.log (Real.log (B ^ 2 * Real.log (1 / y))))
        (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
        (hlog_top.const_mul_atTop (sq_pos_of_pos hB)))
    refine hbase.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hlog_top.eventually_gt_atTop 0,
      hlll_top.eventually_gt_atTop 0, hllB_top.eventually_gt_atTop 0]
      with y hy hlp hlllp hllBp
    have hpsi : squareFunctionPsi (fun _ ↦ B) y = B ^ 2 * Real.log (1 / y) := by
      rw [squareFunctionPsi_def,
        show (fun t : ℝ ↦ B ^ 2 / t) = fun t ↦ B ^ 2 * t⁻¹ from funext fun t ↦ div_eq_mul_inv _ _,
        intervalIntegral.integral_const_mul, integral_inv_of_pos hy.1 zero_lt_one]
    rw [hpsi,
      show B ^ 2 * Real.log (1 / y) * Real.log (Real.log (B ^ 2 * Real.log (1 / y))) =
        B ^ 2 * (Real.log (1 / y) * Real.log (Real.log (B ^ 2 * Real.log (1 / y)))) by ring,
      Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB.le, mul_div_assoc,
      ← Real.sqrt_div (mul_nonneg hlp.le hllBp.le), mul_div_mul_left _ _ hlp.ne']
  refine ⟨C₁ * B, mul_pos hC₁ hB, fun u hu ↦ ?_⟩
  filter_upwards [hcor u hu] with x hx
  have hmul := ereal_limsup_mul_tendsto
    (hf_nn := Eventually.of_forall fun y ↦ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    (hg_pos := by
      filter_upwards [hD_B_top.eventually_gt_atTop 0, hlog_top.eventually_gt_atTop 0,
        hlll_top.eventually_gt_atTop 0] with y h1 h2 h3
      exact div_pos h1 (Real.sqrt_pos.mpr (mul_pos h2 h3)))
    hC₁.le hB hx hratio
  refine (Filter.limsup_congr ?_).le.trans hmul
  filter_upwards [hD_B_top.eventually_gt_atTop 0] with y hDp
  congr 1; exact (div_mul_div_cancel₀ hDp.ne').symm

/-- **Counterexample to literal `(1.1)` in Remark 1 (`main.tex`, line 298)**: for non-constant
`ψ(y) = y^{-1/2}` and `η(y) = (3/4) y^{-1/2}`, `ψ` satisfies `(1.2)` and `(1.4)` (`A = 2`),
`η` satisfies `(1.11)` (`A' = 3/2`), and `u(x, y) = y^{-1/2}` lies in `K_{ψ, η}`, yet
`|u(x, y)| / √(log(1/y) log log log(1/y)) → +∞` as `y → 0⁺` at every `x ∈ ℝ^d`, so the literal
logarithmic LIL `(1.1)` fails (the valid conclusion is `corollary_lil_inKClass` with
`√(Ψ(y) log log Ψ(y))`). -/
theorem not_literal_lil_inKClass (d : ℕ) :
    let ψ : ℝ → ℝ := fun y ↦ y ^ (-(1 / 2 : ℝ))
    let η : ℝ → ℝ := fun y ↦ (3 / 4 : ℝ) * y ^ (-(1 / 2 : ℝ))
    let u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ p.2 ^ (-(1 / 2 : ℝ))
    IsNonincreasingGauge ψ ∧
    HasIntegralAverageBound ψ 2 ∧
    HasKIntegralBound ψ η (3 / 2) ∧
    InKClass ψ η u ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      Tendsto (fun y : ℝ ↦ |u (x, y)| /
        Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))))
        (𝓝[>] (0 : ℝ)) atTop) ∧
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      Filter.limsup (fun y : ℝ ↦
        ((|u (x, y)| /
          Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))) : ℝ) :
          EReal)) (𝓝[>] (0 : ℝ)) ≤ (C : EReal) := by
  intro ψ η u
  have hψ : IsNonincreasingGauge ψ := by
    refine (isNonincreasingGauge_iff ψ).mpr ⟨fun y hy ↦ Real.rpow_pos_of_pos hy.1 _, ?_⟩
    intro a ha b hb hab
    exact Real.rpow_le_rpow_of_nonpos ha.1 hab (by norm_num)
  have hA : HasIntegralAverageBound ψ 2 := by
    refine (hasIntegralAverageBound_iff ψ 2).mpr ⟨by norm_num, fun y hy ↦ ?_⟩
    have hint : IntervalIntegrable ψ volume 0 y :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
    refine ⟨hint, ?_⟩
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    norm_num
    have h1 : y⁻¹ * y ^ (1 / 2 : ℝ) = y ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one y, ← Real.rpow_add hy.1]
      norm_num
    have h2 : y⁻¹ * (y ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) = 2 * (y⁻¹ * y ^ (1 / 2 : ℝ)) := by ring
    dsimp only [ψ]
    linarith
  have hK : HasKIntegralBound ψ η (3 / 2) := by
    refine (hasKIntegralBound_iff ψ η (3 / 2)).mpr ⟨by norm_num, fun y hy ↦ ?_⟩
    have h0 : (0 : ℝ) ∉ uIcc y 1 := by
      rw [uIcc_of_le hy.2]; exact fun h ↦ hy.1.not_ge h.1
    have hcongr : EqOn (fun t : ℝ ↦ η t / t) (fun t : ℝ ↦ (3 / 4 : ℝ) * t ^ (-(3 / 2 : ℝ)))
        (uIcc y 1) := by
      intro t ht
      rw [uIcc_of_le hy.2] at ht
      have ht0 : 0 < t := hy.1.trans_le ht.1
      dsimp only [η]
      rw [mul_div_assoc]
      congr 1
      rw [div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht0]
      norm_num
    have hint_pow : IntervalIntegrable (fun t : ℝ ↦ (3 / 4 : ℝ) * t ^ (-(3 / 2 : ℝ)))
        volume y 1 :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul _
    have hint : IntervalIntegrable (fun t : ℝ ↦ η t / t) volume y 1 :=
      hint_pow.congr (hcongr.symm.mono Set.uIoc_subset_uIcc)
    refine ⟨hint, ?_⟩
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
    norm_num
    have hpos : 0 < y ^ (-(2 : ℝ)⁻¹) := Real.rpow_pos_of_pos hy.1 _
    linarith
  have hF_cd : ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Ioi (0 : ℝ)) :=
    contDiffOn_id.rpow_const_of_ne fun t ht ↦ ht.ne'
  have hu2 : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d) :=
    hF_cd.comp contDiff_snd.contDiffOn fun p hp ↦ mem_upperHalfSpaceRd.mp hp
  have hlift : liftHalfSpace u = fun z ↦ (z (Fin.last d)) ^ (-(1 / 2 : ℝ)) := by
    funext z
    rw [liftHalfSpace_apply]
    have h1 : ((halfSpaceEquiv d).symm z).2 = z (Fin.last d) := by
      simpa using (halfSpaceEquiv_apply_last d ((halfSpaceEquiv d).symm z).1
        ((halfSpaceEquiv d).symm z).2).symm
    simp only [u, h1]
  have hd1 : ∀ {t : ℝ}, 0 < t →
      HasDerivAt (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) t := by
    intro t ht
    exact (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ht.ne')).congr_deriv
      (by norm_num)
  have huB : InBClass ψ u := by
    refine (inBClass_iff ψ u).mpr ⟨hu2.of_le (by norm_num), fun x y hy ↦ ?_⟩
    rw [gradNormHalfSpace_def, hlift]
    set z := halfSpaceEquiv d (x, y)
    have hz : z (Fin.last d) = y := halfSpaceEquiv_apply_last d x y
    have hz_pos : 0 < (EuclideanSpace.proj (Fin.last d) :
        EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) z := by
      simpa [hz] using hy.1
    have hfd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦
        (w (Fin.last d)) ^ (-(1 / 2 : ℝ)))
        ((-(1 / 2 : ℝ) * y ^ (-(3 / 2 : ℝ))) • (EuclideanSpace.proj (Fin.last d) :
          EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)) z := by
      have h := (hd1 hz_pos).comp_hasFDerivAt z
        (EuclideanSpace.proj (Fin.last d) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).hasFDerivAt
      simpa [Function.comp_def, hz] using h
    rw [hfd.fderiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (Real.rpow_pos_of_pos hy.1 _)]
    have hprod : y * (1 / 2 * y ^ (-(3 / 2 : ℝ))) = (1 / 2 : ℝ) * ψ y := by
      have h1 : y * y ^ (-(3 / 2 : ℝ)) = y ^ (-(1 / 2 : ℝ)) := by
        calc y * y ^ (-(3 / 2 : ℝ))
          _ = y ^ (1 : ℝ) * y ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = y ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hy.1]; norm_num
      dsimp only [ψ]; linarith
    have hle1 : y * (1 / 2 * y ^ (-(3 / 2 : ℝ)) *
        ‖(EuclideanSpace.proj (Fin.last d) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)‖) ≤
        y * (1 / 2 * y ^ (-(3 / 2 : ℝ))) := by
      have hnn : 0 ≤ y * (1 / 2 * y ^ (-(3 / 2 : ℝ))) :=
        mul_nonneg hy.1.le (mul_nonneg (by norm_num) (Real.rpow_nonneg hy.1.le _))
      calc y * (1 / 2 * y ^ (-(3 / 2 : ℝ)) *
            ‖(EuclideanSpace.proj (Fin.last d) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)‖)
        _ = (y * (1 / 2 * y ^ (-(3 / 2 : ℝ)))) *
            ‖(EuclideanSpace.proj (Fin.last d) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)‖ := by ring
        _ ≤ (y * (1 / 2 * y ^ (-(3 / 2 : ℝ)))) * 1 :=
            mul_le_mul_of_nonneg_left (opNorm_proj_le_one (Fin.last d)) hnn
        _ = y * (1 / 2 * y ^ (-(3 / 2 : ℝ))) := mul_one _
    have hψ_pos : 0 < ψ y := Real.rpow_pos_of_pos hy.1 _
    linarith
  have huK : InKClass ψ η u := by
    refine (inKClass_iff ψ η u).mpr ⟨hu2, huB, fun x y hy ↦ ?_⟩
    rw [laplacianHalfSpace_def, hlift]
    set z := halfSpaceEquiv d (x, y)
    have hz : z (Fin.last d) = y := halfSpaceEquiv_apply_last d x y
    have hF_at : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (z (Fin.last d)) :=
      hF_cd.contDiffAt (isOpen_Ioi.mem_nhds (hz ▸ hy.1))
    rw [laplacian_comp_coord_at (Fin.last d) hF_at, hz]
    have hderiv_ev : deriv (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) =ᶠ[𝓝 y]
        fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy.1] with t ht
      exact (hd1 ht).deriv
    have hd2 : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)))
        ((3 / 4 : ℝ) * y ^ (-(5 / 2 : ℝ))) y := by
      have h := (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hy.1.ne')).const_mul
        (-(1 / 2 : ℝ))
      convert h using 1; norm_num; ring
    rw [hderiv_ev.deriv_eq, hd2.deriv,
      abs_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hy.1 _))]
    have hpow : y ^ 2 * y ^ (-(5 / 2 : ℝ)) = y ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy.1]; norm_num
    dsimp only [η]
    calc y ^ 2 * ((3 / 4 : ℝ) * y ^ (-(5 / 2 : ℝ)))
      _ = (3 / 4 : ℝ) * (y ^ 2 * y ^ (-(5 / 2 : ℝ))) := by ring
      _ = (3 / 4 : ℝ) * y ^ (-(1 / 2 : ℝ)) := by rw [hpow]
      _ ≤ (3 / 4 : ℝ) * y ^ (-(1 / 2 : ℝ)) := le_rfl
  have hdiv : ∀ x : EuclideanSpace ℝ (Fin d),
      Tendsto (fun y : ℝ ↦ |u (x, y)| /
        Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))))
        (𝓝[>] (0 : ℝ)) atTop := by
    intro x
    have hlog_top : Tendsto (fun y : ℝ ↦ Real.log (1 / y)) (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_log_one_div_atTop
    have hlll_top : Tendsto (fun y : ℝ ↦ Real.log (Real.log (Real.log (1 / y)))) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hlog_top)
    have hpow_top : Tendsto (fun y : ℝ ↦ (1 / 4 : ℝ) * y ^ (-(1 / 4 : ℝ))) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun t : ℝ ↦ t ^ (1 / 4 : ℝ)) atTop atTop :=
        tendsto_rpow_atTop (by norm_num)
      have h2 := (h1.comp tendsto_inv_nhdsGT_zero).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      dsimp only [Function.comp_def]
      rw [Real.inv_rpow (le_of_lt hy), Real.rpow_neg (le_of_lt hy)]
    refine tendsto_atTop_mono' _ ?_ hpow_top
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hlog_top.eventually_gt_atTop (Real.exp 1),
      hlll_top.eventually_gt_atTop 0] with y hy hXe hlllp
    set X := Real.log (1 / y)
    have hX_pos : 0 < X := (Real.exp_pos 1).trans hXe
    have hlogX_pos : 0 < Real.log X := by
      have h := Real.log_lt_log (Real.exp_pos 1) hXe; rw [Real.log_exp] at h; linarith
    have hlll_le : Real.log (Real.log X) ≤ X := by
      have h1 := Real.log_le_sub_one_of_pos hlogX_pos
      have h2 := Real.log_le_sub_one_of_pos hX_pos
      linarith
    have hden_le : Real.sqrt (X * Real.log (Real.log X)) ≤ X := by
      have hsq : X * Real.log (Real.log X) ≤ X ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hX_pos.le)
    have hden_pos : 0 < Real.sqrt (X * Real.log (Real.log X)) :=
      Real.sqrt_pos.mpr (mul_pos hX_pos hlllp)
    have hX_le : X ≤ 4 * y ^ (-(1 / 4 : ℝ)) := by
      have hq_pos : 0 < y ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hy.1 _
      have hlog_eq : X = 4 * Real.log (y ^ (-(1 / 4 : ℝ))) := by
        dsimp only [X]
        rw [one_div, Real.log_inv, Real.log_rpow hy.1]; ring
      have hle := Real.log_le_sub_one_of_pos hq_pos
      linarith
    have habs_u : |u (x, y)| = y ^ (-(1 / 2 : ℝ)) := abs_of_pos (Real.rpow_pos_of_pos hy.1 _)
    have hprod : y ^ (-(1 / 4 : ℝ)) * y ^ (-(1 / 4 : ℝ)) = y ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hy.1]; norm_num
    have hq_nn : 0 ≤ (1 / 4 : ℝ) * y ^ (-(1 / 4 : ℝ)) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hy.1.le _)
    rw [habs_u, le_div_iff₀ hden_pos]
    calc (1 / 4 : ℝ) * y ^ (-(1 / 4 : ℝ)) * Real.sqrt (X * Real.log (Real.log X))
      _ ≤ (1 / 4 : ℝ) * y ^ (-(1 / 4 : ℝ)) * X := mul_le_mul_of_nonneg_left hden_le hq_nn
      _ ≤ (1 / 4 : ℝ) * y ^ (-(1 / 4 : ℝ)) * (4 * y ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hX_le hq_nn
      _ = y ^ (-(1 / 4 : ℝ)) * y ^ (-(1 / 4 : ℝ)) := by ring
      _ = y ^ (-(1 / 2 : ℝ)) := hprod
  refine ⟨hψ, hA, hK, huK, hdiv, ?_⟩
  rintro ⟨C, _, hC⟩
  have hne : (volume : Measure (EuclideanSpace ℝ (Fin d))) ≠ 0 := by
    intro h0
    have hpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) Set.univ :=
      isOpen_univ.measure_pos _ Set.univ_nonempty
    simp [h0] at hpos
  have : (ae (volume : Measure (EuclideanSpace ℝ (Fin d)))).NeBot :=
    ae_neBot.mpr hne
  obtain ⟨x, hx⟩ := hC.exists
  have hlt := eventually_lt_of_ereal_limsup_le hx (lt_add_one C)
  have hgt := (hdiv x).eventually_gt_atTop (C + 1)
  obtain ⟨y, hy1, hy2⟩ := (hlt.and hgt).exists
  linarith

/-- **Sharpness of `(1.10)` (`main.tex`, line 287)**: for every `1 / 2 < α < 1`, the smooth
function `u(x, y) = (log(e + 1 / y))^α` on `UpperHalfSpaceRd d` (which is `C^∞` on the entire
upper half-space and asymptotically `(log(1 / y))^α` as `y → 0⁺`) belongs to
`InBClass (fun _ ↦ α) u`, satisfies `y^3 |∇ Δ u(x, y)| ≤ C (log(e / y))^{α - 1}` for all
`y ∈ (0, 1]`, and violates Makarov's LIL `(1.1)` at every `x ∈ ℝ^d`. -/
theorem sharpness_bloch_log_power {d : ℕ} {α : ℝ} (hα_gt : 1 / 2 < α) (hα_lt : α < 1) :
    let u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ (Real.log (Real.exp 1 + 1 / p.2)) ^ α
    ContDiffOn ℝ 3 u (UpperHalfSpaceRd d) ∧
    InBClass (fun _ ↦ α) u ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin d)), ∀ y ∈ Ioc (0 : ℝ) 1,
      y ^ 3 * gradLaplacianNormHalfSpace u x y ≤ C * (Real.log (Real.exp 1 / y)) ^ (α - 1)) ∧
    ∀ x : EuclideanSpace ℝ (Fin d),
      Tendsto (fun y ↦ |u (x, y)| /
        Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))))
        (𝓝[>] (0 : ℝ)) atTop := by
  intro u
  have hα_pos : 0 < α := by linarith
  let L : ℝ → ℝ := fun t ↦ Real.log (Real.exp 1 + 1 / t)
  let q : ℝ → ℝ := fun t ↦ (Real.exp 1 * t + 1)⁻¹
  let F : ℝ → ℝ := fun t ↦ (L t) ^ α
  let L1 : ℝ → ℝ := fun t ↦ -q t / t
  let L2 : ℝ → ℝ := fun t ↦ q t * (2 - q t) / t ^ 2
  let L3 : ℝ → ℝ := fun t ↦ -2 * q t * (3 - 3 * q t + q t ^ 2) / t ^ 3
  let F1 : ℝ → ℝ := fun t ↦ α * (L t) ^ (α - 1) * L1 t
  let F2 : ℝ → ℝ := fun t ↦ α * (α - 1) * (L t) ^ (α - 2) * (L1 t) ^ 2 +
    α * (L t) ^ (α - 1) * L2 t
  let F3 : ℝ → ℝ := fun t ↦
    α * (α - 1) * (α - 2) * (L t) ^ (α - 3) * (L1 t) ^ 3 +
    3 * α * (α - 1) * (L t) ^ (α - 2) * L1 t * L2 t +
    α * (L t) ^ (α - 1) * L3 t
  have hL_gt1 : ∀ {t : ℝ}, 0 < t → 1 < L t := fun {t} ht ↦ by
    have hlt : Real.exp 1 < Real.exp 1 + 1 / t := lt_add_of_pos_right _ (div_pos one_pos ht)
    simpa only [L, Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlt
  have hq_pos : ∀ {t : ℝ}, 0 < t → 0 < q t := fun {t} ht ↦
    inv_pos.mpr (by positivity)
  have hq_lt1 : ∀ {t : ℝ}, 0 < t → q t < 1 := fun {t} ht ↦
    inv_lt_one_of_one_lt₀ (by linarith [mul_pos (Real.exp_pos 1) ht])
  have hF_cd : ContDiffOn ℝ 3 F (Ioi (0 : ℝ)) := by
    have harg : ContDiffOn ℝ 3 (fun t : ℝ ↦ Real.exp 1 + 1 / t) (Ioi (0 : ℝ)) :=
      contDiffOn_const.add (contDiffOn_const.div contDiffOn_id fun t ht ↦ ht.ne')
    have hL_cd : ContDiffOn ℝ 3 L (Ioi (0 : ℝ)) :=
      harg.log fun t ht ↦ (add_pos (Real.exp_pos 1) (div_pos one_pos ht)).ne'
    exact hL_cd.rpow_const_of_ne fun t ht ↦ (zero_lt_one.trans (hL_gt1 ht)).ne'
  have hu3 : ContDiffOn ℝ 3 u (UpperHalfSpaceRd d) :=
    hF_cd.comp contDiff_snd.contDiffOn fun p hp ↦ mem_upperHalfSpaceRd.mp hp
  have hdL : ∀ {t : ℝ}, 0 < t → HasDerivAt L (L1 t) t := fun {t} ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp 1 + 1 / s) (-(t ^ 2)⁻¹) t := by
      simpa [one_div] using (hasDerivAt_inv ht.ne').const_add (Real.exp 1)
    have hden : Real.exp 1 + 1 / t ≠ 0 := (add_pos (Real.exp_pos 1) (div_pos one_pos ht)).ne'
    have h2 := (Real.hasDerivAt_log hden).comp t h1
    refine h2.congr_deriv ?_
    have het : Real.exp 1 * t + 1 ≠ 0 := (by positivity : 0 < Real.exp 1 * t + 1).ne'
    dsimp only [L1, q]; field_simp [ht.ne', het]
  have hdq : ∀ {t : ℝ}, 0 < t → HasDerivAt q (-(Real.exp 1) * q t ^ 2) t := fun {t} ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp 1 * s + 1) (Real.exp 1) t := by
      simpa using ((hasDerivAt_id t).const_mul (Real.exp 1)).add_const 1
    have het : Real.exp 1 * t + 1 ≠ 0 := (by positivity : 0 < Real.exp 1 * t + 1).ne'
    exact (h1.inv het).congr_deriv (by dsimp only [q]; field_simp [het])
  have hdL1 : ∀ {t : ℝ}, 0 < t → HasDerivAt L1 (L2 t) t := fun {t} ht ↦ by
    have h : HasDerivAt (fun s ↦ -q s / s)
        ((-(-Real.exp 1 * q t ^ 2) * t - (-q t) * 1) / t ^ 2) t :=
      ((hdq ht).neg).div (hasDerivAt_id t) ht.ne'
    refine h.congr_deriv ?_
    have het : Real.exp 1 * t + 1 ≠ 0 := (by positivity : 0 < Real.exp 1 * t + 1).ne'
    dsimp only [L2, q]; field_simp [ht.ne', het]; ring
  have hdL2 : ∀ {t : ℝ}, 0 < t → HasDerivAt L2 (L3 t) t := fun {t} ht ↦ by
    have hnum : HasDerivAt (fun s ↦ q s * (2 - q s))
        ((-(Real.exp 1) * q t ^ 2) * (2 - 2 * q t)) t := by
      have h := (hdq ht).mul ((hdq ht).const_sub 2)
      exact h.congr_deriv (by ring)
    have hden : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h := hnum.div hden (pow_ne_zero 2 ht.ne')
    refine h.congr_deriv ?_
    have het : Real.exp 1 * t + 1 ≠ 0 := (by positivity : 0 < Real.exp 1 * t + 1).ne'
    dsimp only [L3, q]; field_simp [ht.ne', het]; ring
  have hdF : ∀ {t : ℝ}, 0 < t → HasDerivAt F (F1 t) t := fun {t} ht ↦ by
    have h := (Real.hasDerivAt_rpow_const (p := α)
      (Or.inl (zero_lt_one.trans (hL_gt1 ht)).ne')).comp t (hdL ht)
    simpa only [F, F1, Function.comp_def] using h
  have hdF1 : ∀ {t : ℝ}, 0 < t → HasDerivAt F1 (F2 t) t := fun {t} ht ↦ by
    have hp : HasDerivAt (fun s ↦ α * (L s) ^ (α - 1))
        (α * (α - 1) * (L t) ^ (α - 2) * L1 t) t := by
      have h := ((Real.hasDerivAt_rpow_const (p := α - 1)
        (Or.inl (zero_lt_one.trans (hL_gt1 ht)).ne')).comp t (hdL ht)).const_mul α
      refine h.congr_deriv ?_
      rw [show α - 1 - 1 = α - 2 by ring]; ring
    exact (hp.mul (hdL1 ht)).congr_deriv (by dsimp only [F2]; ring)
  have hdF2 : ∀ {t : ℝ}, 0 < t → HasDerivAt F2 (F3 t) t := fun {t} ht ↦ by
    have hp2 : HasDerivAt (fun s ↦ (L s) ^ (α - 2))
        ((α - 2) * (L t) ^ (α - 3) * L1 t) t := by
      have h := (Real.hasDerivAt_rpow_const (p := α - 2)
        (Or.inl (zero_lt_one.trans (hL_gt1 ht)).ne')).comp t (hdL ht)
      refine h.congr_deriv ?_
      rw [show α - 2 - 1 = α - 3 by ring]
    have hL1sq : HasDerivAt (fun s ↦ (L1 s) ^ 2) (2 * L1 t * L2 t) t :=
      ((hdL1 ht).pow 2).congr_deriv (by simp)
    have hterm1 : HasDerivAt (fun s ↦ α * (α - 1) * (L s) ^ (α - 2) * (L1 s) ^ 2)
        (α * (α - 1) * (α - 2) * (L t) ^ (α - 3) * (L1 t) ^ 3 +
          2 * α * (α - 1) * (L t) ^ (α - 2) * L1 t * L2 t) t := by
      exact ((hp2.const_mul (α * (α - 1))).mul hL1sq).congr_deriv (by ring)
    have hp1 : HasDerivAt (fun s ↦ α * (L s) ^ (α - 1))
        (α * (α - 1) * (L t) ^ (α - 2) * L1 t) t := by
      have h := ((Real.hasDerivAt_rpow_const (p := α - 1)
        (Or.inl (zero_lt_one.trans (hL_gt1 ht)).ne')).comp t (hdL ht)).const_mul α
      refine h.congr_deriv ?_
      rw [show α - 1 - 1 = α - 2 by ring]; ring
    have hterm2 := hp1.mul (hdL2 ht)
    exact (hterm1.add hterm2).congr_deriv (by dsimp only [F3]; ring)
  have hlift_u : liftHalfSpace u = fun z ↦ F (z (Fin.last d)) := by
    funext z
    rw [liftHalfSpace_apply]
    have hlast : ((halfSpaceEquiv d).symm z).2 = z (Fin.last d) := by
      simpa using (halfSpaceEquiv_apply_last d ((halfSpaceEquiv d).symm z).1
        ((halfSpaceEquiv d).symm z).2).symm
    simp only [u, F, L, hlast]
  have huB : InBClass (fun _ ↦ α) u := by
    refine (inBClass_iff _ _).mpr ⟨hu3.of_le (by norm_num), fun x y hy ↦ ?_⟩
    rw [gradNormHalfSpace_def, hlift_u]
    set z := halfSpaceEquiv d (x, y)
    have hz : z (Fin.last d) = y := halfSpaceEquiv_apply_last d x y
    have hfd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ F (w (Fin.last d)))
        (F1 y • (EuclideanSpace.proj (Fin.last d) :
          EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)) z := by
      have h := (hz ▸ hdF hy.1).comp_hasFDerivAt z
        (EuclideanSpace.proj (Fin.last d) :
          EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).hasFDerivAt
      simpa only [Function.comp_def, hz, PiLp.proj_apply] using h
    rw [hfd.fderiv, norm_smul, Real.norm_eq_abs]
    have hF1_le : y * |F1 y| ≤ α := by
      have hL1_le : (L y) ^ (α - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (hL_gt1 hy.1).le (by linarith)
      have hq_nn : 0 ≤ q y := (hq_pos hy.1).le
      have h1 : y * |F1 y| = α * (L y) ^ (α - 1) * q y := by
        dsimp only [F1, L1]
        rw [abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos hα_pos,
          abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans (hL_gt1 hy.1)) _),
          abs_of_pos (hq_pos hy.1), abs_of_pos hy.1]
        field_simp [hy.1.ne']
      rw [h1]
      have hL_q : (L y) ^ (α - 1) * q y ≤ 1 :=
        (mul_le_of_le_one_left hq_nn hL1_le).trans (hq_lt1 hy.1).le
      calc α * (L y) ^ (α - 1) * q y
          = α * ((L y) ^ (α - 1) * q y) := by ring
        _ ≤ α * 1 := mul_le_mul_of_nonneg_left hL_q hα_pos.le
        _ = α := mul_one α
    have hproj := opNorm_proj_le_one (Fin.last d)
    have hstep : y * (|F1 y| * ‖(EuclideanSpace.proj (Fin.last d) :
        EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)‖) ≤ y * |F1 y| :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) hproj) hy.1.le
    exact hstep.trans hF1_le
  refine ⟨hu3, huB, ⟨28, by norm_num, fun x y hy ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [gradLaplacianNormHalfSpace_def, hlift_u]
    set z := halfSpaceEquiv d (x, y)
    have hz : z (Fin.last d) = y := halfSpaceEquiv_apply_last d x y
    have hev_lap : Δ (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ F (w (Fin.last d))) =ᶠ[𝓝 z]
        fun w ↦ F2 (w (Fin.last d)) := by
      have hopen : IsOpen {w : EuclideanSpace ℝ (Fin (d + 1)) | 0 < w (Fin.last d)} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last d)).continuous
      filter_upwards [hopen.mem_nhds (by simpa [hz] using hy.1)] with w hw
      have hcd2 : ContDiffAt ℝ 2 F (w (Fin.last d)) :=
        (hF_cd.contDiffAt (isOpen_Ioi.mem_nhds hw)).of_le (by norm_num)
      rw [laplacian_comp_coord_at (Fin.last d) hcd2]
      have hderiv_eq : deriv F =ᶠ[𝓝 (w (Fin.last d))] F1 := by
        filter_upwards [isOpen_Ioi.mem_nhds hw] with t ht
        exact (hdF ht).deriv
      rw [hderiv_eq.deriv_eq, (hdF1 hw).deriv]
    have hfd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ F2 (w (Fin.last d)))
        (F3 y • (EuclideanSpace.proj (Fin.last d) :
          EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)) z := by
      have h := (hz ▸ hdF2 hy.1).comp_hasFDerivAt z
        (EuclideanSpace.proj (Fin.last d) :
          EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).hasFDerivAt
      simpa only [Function.comp_def, hz, PiLp.proj_apply] using h
    rw [hev_lap.fderiv_eq, hfd.fderiv, norm_smul, Real.norm_eq_abs]
    have hL_ge1 : 1 ≤ L y := (hL_gt1 hy.1).le
    have hL_pos : 0 < L y := zero_lt_one.trans (hL_gt1 hy.1)
    have hL3_le : (L y) ^ (α - 3) ≤ (L y) ^ (α - 1) :=
      Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
    have hL2_le : (L y) ^ (α - 2) ≤ (L y) ^ (α - 1) :=
      Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
    have hq0 := hq_pos hy.1
    have hq1 := hq_lt1 hy.1
    have hF3_bound : y ^ 3 * |F3 y| ≤ 14 * (L y) ^ (α - 1) := by
      have hy3_eq : y ^ 3 * F3 y =
          α * (α - 1) * (α - 2) * (L y) ^ (α - 3) * (-q y) ^ 3 +
          3 * α * (α - 1) * (L y) ^ (α - 2) * (-q y) * (q y * (2 - q y)) +
          α * (L y) ^ (α - 1) * (-2 * q y * (3 - 3 * q y + q y ^ 2)) := by
        dsimp only [F3, L1, L2, L3]; field_simp [hy.1.ne']
      rw [← abs_of_pos (pow_pos hy.1 3), ← abs_mul, hy3_eq]
      have ht1 : |α * (α - 1) * (α - 2) * (L y) ^ (α - 3) * (-q y) ^ 3| ≤ 2 * (L y) ^ (α - 1) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos hα_pos,
          abs_of_neg (by linarith : α - 1 < 0), abs_of_neg (by linarith : α - 2 < 0),
          abs_of_pos (Real.rpow_pos_of_pos hL_pos _), abs_of_pos hq0]
        have hq3 : q y ^ 3 ≤ 1 := pow_le_one₀ hq0.le hq1.le
        have hc1_nn : 0 ≤ α * -(α - 1) := mul_nonneg hα_pos.le (by linarith)
        have hc1 : α * -(α - 1) ≤ 1 := by nlinarith
        have hcoeff : α * -(α - 1) * -(α - 2) ≤ 2 := by nlinarith
        have hLp : 0 ≤ (L y) ^ (α - 3) := (Real.rpow_pos_of_pos hL_pos _).le
        calc α * -(α - 1) * -(α - 2) * (L y) ^ (α - 3) * q y ^ 3
            ≤ (2 * (L y) ^ (α - 3)) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hcoeff hLp) hq3 (pow_nonneg hq0.le 3)
                (mul_nonneg zero_le_two hLp)
          _ ≤ 2 * (L y) ^ (α - 1) := by linarith
      have ht2 : |3 * α * (α - 1) * (L y) ^ (α - 2) * (-q y) * (q y * (2 - q y))| ≤
          6 * (L y) ^ (α - 1) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_pos hα_pos, abs_of_neg (by linarith : α - 1 < 0),
          abs_of_pos (Real.rpow_pos_of_pos hL_pos _), abs_of_pos hq0,
            abs_of_pos (by linarith : 0 < 2 - q y)]
        have hq2 : q y * (q y * (2 - q y)) ≤ 2 := by nlinarith
        have hc2 : 3 * α * -(α - 1) ≤ 3 := by nlinarith
        have hLp : 0 ≤ (L y) ^ (α - 2) := (Real.rpow_pos_of_pos hL_pos _).le
        have h1 : 3 * α * -(α - 1) * (L y) ^ (α - 2) * q y * (q y * (2 - q y)) =
            (3 * α * -(α - 1)) * (L y) ^ (α - 2) * (q y * (q y * (2 - q y))) := by ring
        rw [h1]
        have h2 : (3 * α * -(α - 1)) * (L y) ^ (α - 2) ≤ 3 * (L y) ^ (α - 1) := by nlinarith
        have hq2_nn : 0 ≤ q y * (q y * (2 - q y)) := by nlinarith
        calc (3 * α * -(α - 1)) * (L y) ^ (α - 2) * (q y * (q y * (2 - q y)))
            ≤ (3 * (L y) ^ (α - 1)) * 2 :=
              mul_le_mul h2 hq2 hq2_nn (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hL_pos _).le)
          _ = 6 * (L y) ^ (α - 1) := by ring
      have ht3 : |α * (L y) ^ (α - 1) * (-2 * q y * (3 - 3 * q y + q y ^ 2))| ≤
          6 * (L y) ^ (α - 1) := by
        have hpoly_pos : 0 < 3 - 3 * q y + q y ^ 2 := by nlinarith
        have hpoly_le : 3 - 3 * q y + q y ^ 2 ≤ 3 := by nlinarith
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hα_pos,
          abs_of_pos (Real.rpow_pos_of_pos hL_pos _), abs_of_pos two_pos, abs_of_pos hq0,
          abs_of_pos hpoly_pos]
        have hqpoly : 2 * q y * (3 - 3 * q y + q y ^ 2) ≤ 6 := by nlinarith
        have hLp : 0 ≤ (L y) ^ (α - 1) := (Real.rpow_pos_of_pos hL_pos _).le
        have hαL : α * (L y) ^ (α - 1) ≤ (L y) ^ (α - 1) := by nlinarith
        have hqpoly_nn : 0 ≤ 2 * q y * (3 - 3 * q y + q y ^ 2) := by nlinarith
        calc α * (L y) ^ (α - 1) * (2 * q y * (3 - 3 * q y + q y ^ 2))
            ≤ (L y) ^ (α - 1) * 6 := mul_le_mul hαL hqpoly hqpoly_nn hLp
          _ = 6 * (L y) ^ (α - 1) := by ring
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
        |>.trans (by linarith)
    have hL_comp : (L y) ^ (α - 1) ≤ 2 * (Real.log (Real.exp 1 / y)) ^ (α - 1) := by
      have hlog_ey : Real.log (Real.exp 1 / y) = 1 + Real.log (1 / y) := by
        rw [Real.log_div (Real.exp_pos 1).ne' hy.1.ne', Real.log_exp, one_div, Real.log_inv]; ring
      have hlog_ey_pos : 0 < Real.log (Real.exp 1 / y) := by
        rw [hlog_ey]; linarith [Real.log_nonneg ((one_le_div hy.1).mpr hy.2)]
      have hL_ge_log : Real.log (1 / y) ≤ L y :=
        Real.log_le_log (div_pos one_pos hy.1) (le_add_of_nonneg_left (Real.exp_pos 1).le)
      have hhalf_le : (1 / 2) * Real.log (Real.exp 1 / y) ≤ L y := by linarith
      have hrp := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hlog_ey_pos) hhalf_le
        (by linarith : α - 1 ≤ 0)
      rw [Real.mul_rpow (by norm_num) hlog_ey_pos.le] at hrp
      have h2pow : (1 / 2 : ℝ) ^ (α - 1) ≤ 2 := by
        rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num),
          show -(α - 1) = 1 - α by ring]
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : 1 - α ≤ 1)
      exact hrp.trans (mul_le_mul_of_nonneg_right h2pow
        (Real.rpow_nonneg hlog_ey_pos.le _))
    have hproj := opNorm_proj_le_one (Fin.last d)
    have hstep : y ^ 3 * (|F3 y| * ‖(EuclideanSpace.proj (Fin.last d) :
        EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)‖) ≤ y ^ 3 * |F3 y| :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) hproj) (pow_pos hy.1 3).le
    linarith [hstep, hF3_bound, hL_comp]
  · set δ : ℝ := α - 1 / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hlog_top := tendsto_log_one_div_atTop
    have hll_top : Tendsto (fun y : ℝ ↦ Real.log (Real.log (1 / y))) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp hlog_top
    have hlll_top : Tendsto (fun y : ℝ ↦ Real.log (Real.log (Real.log (1 / y)))) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp hll_top
    have hpow_top : Tendsto (fun y : ℝ ↦ (Real.log (1 / y)) ^ (δ / 2)) (𝓝[>] 0) atTop :=
      (tendsto_rpow_atTop (by positivity : 0 < δ / 2)).comp hlog_top
    have ho := (isLittleO_log_rpow_atTop hδ).bound zero_lt_one
    refine tendsto_atTop_mono' _ ?_ hpow_top
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hlog_top.eventually_gt_atTop 1,
      hll_top.eventually_gt_atTop 0, hlll_top.eventually_gt_atTop 0,
      hlog_top.eventually ho] with y hy hX1 hllp hlllp hbound
    set X := Real.log (1 / y)
    have hX0 : 0 < X := zero_lt_one.trans hX1
    have hlog_le : Real.log X ≤ X ^ δ := by
      have h1 := hbound
      rw [Real.norm_of_nonneg (Real.log_nonneg hX1.le), one_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at h1
      exact h1
    have hlll_le : Real.log (Real.log X) ≤ X ^ δ :=
      ((Real.log_le_sub_one_of_pos hllp).trans (by linarith)).trans hlog_le
    have hden_le : Real.sqrt (X * Real.log (Real.log X)) ≤ X ^ ((1 + δ) / 2) := by
      have hprod_le : X * Real.log (Real.log X) ≤ X ^ (1 + δ) := by
        rw [Real.rpow_add hX0, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left hlll_le hX0.le
      calc Real.sqrt (X * Real.log (Real.log X))
            ≤ Real.sqrt (X ^ (1 + δ)) := Real.sqrt_le_sqrt hprod_le
        _ = (X ^ (1 + δ)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
        _ = X ^ ((1 + δ) / 2) := by rw [← Real.rpow_mul hX0.le]; ring_nf
    have hnum_ge : X ^ α ≤ |u (x, y)| := by
      have hXL : X ≤ L y :=
        Real.log_le_log (div_pos one_pos hy.1) (le_add_of_nonneg_left (Real.exp_pos 1).le)
      have hu_pos : 0 < (L y) ^ α := Real.rpow_pos_of_pos (zero_lt_one.trans (hL_gt1 hy.1)) _
      dsimp only [u]
      dsimp only [L] at hu_pos
      rw [abs_of_pos hu_pos]
      exact Real.rpow_le_rpow hX0.le hXL hα_pos.le
    calc X ^ (δ / 2)
          = X ^ α / X ^ ((1 + δ) / 2) := by
            rw [← Real.rpow_sub hX0]
            congr 1; dsimp [δ]; ring
      _ ≤ |u (x, y)| / Real.sqrt (X * Real.log (Real.log X)) :=
            div_le_div₀ (abs_nonneg _) hnum_ge (Real.sqrt_pos.mpr (mul_pos hX0 hlllp)) hden_le

/-! ### 4. Non-Vacuity Witnesses -/

/-- Non-degenerate harmonic Bloch witness for `d ≥ 1`: `u(x, y) = e^{-y} sin(x₀)` is non-constant,
harmonic on `ℝ^{d+1}_+`, belongs to `B_1`, `B_{1, 0}`, and `K_{1, 0}`, and jointly inhabits the
hypotheses of Theorem A, Theorem 1.1, Corollaries 1.1–1.2, and Remark 1. -/
theorem exists_nonconstant_harmonic_bloch_witness {d : ℕ} (hd : 0 < d) :
    ∃ u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
      (∃ p ∈ UpperHalfSpaceRd d, ∃ q ∈ UpperHalfSpaceRd d, u p ≠ u q) ∧
      InnerProductSpace.HarmonicOnNhd (liftHalfSpace u)
        {z : EuclideanSpace ℝ (Fin (d + 1)) | 0 < z (Fin.last d)} ∧
      InBClass (fun _ ↦ 1) u ∧
      InBEClass (fun _ ↦ 1) (fun _ ↦ 0) u ∧
      InKClass (fun _ ↦ 1) (fun _ ↦ 0) u := by
  let i₀ : Fin d := ⟨0, hd⟩
  let u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ Real.exp (-p.2) * Real.sin (p.1 i₀)
  have hlift : liftHalfSpace u = fun z ↦
      Real.exp (-z (Fin.last d)) * Real.sin (z (Fin.castSucc i₀)) := by
    funext z
    rw [liftHalfSpace_apply]
    have h1 : ((halfSpaceEquiv d).symm z).2 = z (Fin.last d) := by
      simpa using (halfSpaceEquiv_apply_last d ((halfSpaceEquiv d).symm z).1
        ((halfSpaceEquiv d).symm z).2).symm
    have h2 : ((halfSpaceEquiv d).symm z).1 i₀ = z (Fin.castSucc i₀) := by
      simpa using (halfSpaceEquiv_apply_castSucc d ((halfSpaceEquiv d).symm z).1
        ((halfSpaceEquiv d).symm z).2 i₀).symm
    simp only [u, h1, h2]
  have hf_cd : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦
      Real.exp (-z (Fin.last d))) :=
    Real.contDiff_exp.comp
      (EuclideanSpace.proj (Fin.last d) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).contDiff.neg
  have hg_cd : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦
      Real.sin (z (Fin.castSucc i₀))) :=
    Real.contDiff_sin.comp
      (EuclideanSpace.proj (Fin.castSucc i₀) :
        EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).contDiff
  have hlift_cd : ContDiff ℝ ⊤ (liftHalfSpace u) := by
    rw [hlift]; exact hf_cd.mul hg_cd
  have hlap_zero : ∀ z : EuclideanSpace ℝ (Fin (d + 1)), Δ (liftHalfSpace u) z = 0 := by
    intro z
    rw [hlift]
    have h1 : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦
        Real.exp (-w (Fin.last d))) z := (hf_cd.of_le le_top).contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦
        Real.sin (w (Fin.castSucc i₀))) z := (hg_cd.of_le le_top).contDiffAt
    rw [h1.laplacian_fun_mul h2]
    have hΔf : Δ (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ Real.exp (-w (Fin.last d))) z =
        Real.exp (-z (Fin.last d)) := by
      have hF : ContDiff ℝ 2 (fun t : ℝ ↦ Real.exp (-t)) :=
        Real.contDiff_exp.comp contDiff_id.neg
      rw [laplacian_comp_coord_at (Fin.last d) hF.contDiffAt]
      have hd1 : deriv (fun t : ℝ ↦ Real.exp (-t)) = fun t ↦ -Real.exp (-t) :=
        funext fun t ↦ by simpa using ((hasDerivAt_id t).neg.exp).deriv
      rw [hd1]
      simpa using (((hasDerivAt_id (z (Fin.last d))).neg.exp).neg).deriv
    have hΔg : Δ (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ Real.sin (w (Fin.castSucc i₀))) z =
        -Real.sin (z (Fin.castSucc i₀)) := by
      rw [laplacian_comp_coord_at (Fin.castSucc i₀) (Real.contDiff_sin.of_le le_top).contDiffAt]
      have hd1 : deriv Real.sin = Real.cos := funext fun t ↦ (Real.hasDerivAt_sin t).deriv
      rw [hd1, (Real.hasDerivAt_cos (z (Fin.castSucc i₀))).deriv]
    have hgf : ∇ (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ Real.exp (-w (Fin.last d))) z =
        (-Real.exp (-z (Fin.last d))) • EuclideanSpace.single (Fin.last d) (1 : ℝ) := by
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-z (Fin.last d)))
          (z (Fin.last d)) := by
        simpa using (hasDerivAt_id (z (Fin.last d))).neg.exp
      have h := gradient_comp_coord (Fin.last d) hd.differentiableAt
      rwa [hd.deriv] at h
    have hgg : ∇ (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ Real.sin (w (Fin.castSucc i₀))) z =
        Real.cos (z (Fin.castSucc i₀)) • EuclideanSpace.single (Fin.castSucc i₀) (1 : ℝ) := by
      have h := gradient_comp_coord (Fin.castSucc i₀) (F := Real.sin)
        (Real.hasDerivAt_sin (z (Fin.castSucc i₀))).differentiableAt
      rwa [(Real.hasDerivAt_sin _).deriv] at h
    have hinner : ⟪∇ (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ Real.exp (-w (Fin.last d))) z,
        ∇ (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ Real.sin (w (Fin.castSucc i₀))) z⟫_ℝ = 0 := by
      rw [hgf, hgg, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left]
      simp [Fin.castSucc_ne_last i₀]
    rw [hΔf, hΔg, hinner]; ring
  have hharm : InnerProductSpace.HarmonicOnNhd (liftHalfSpace u)
      {z : EuclideanSpace ℝ (Fin (d + 1)) | 0 < z (Fin.last d)} := fun z _ ↦
    ⟨(hlift_cd.of_le le_top).contDiffAt, Filter.Eventually.of_forall hlap_zero⟩
  have hu_cd : ContDiff ℝ ⊤ u := by
    have hcomp : u = liftHalfSpace u ∘ halfSpaceEquiv d := by
      funext p; rw [Function.comp_apply, liftHalfSpace_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    rw [hcomp]; exact hlift_cd.comp (halfSpaceEquiv d).contDiff
  have huB : InBClass (fun _ ↦ 1) u := by
    refine (inBClass_iff _ _).mpr ⟨(hu_cd.of_le le_top).contDiffOn, fun x y hy ↦ ?_⟩
    rw [gradNormHalfSpace_def]
    set z := halfSpaceEquiv d (x, y)
    have hfd : HasFDerivAt (liftHalfSpace u)
        ((-Real.exp (-z (Fin.last d)) * Real.sin (z (Fin.castSucc i₀))) •
            (EuclideanSpace.proj (Fin.last d) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) +
          (Real.exp (-z (Fin.last d)) * Real.cos (z (Fin.castSucc i₀))) •
            (EuclideanSpace.proj (Fin.castSucc i₀) :
              EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)) z := by
      rw [hlift]
      have hf1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ Real.exp (-w (Fin.last d)))
          ((-Real.exp (-z (Fin.last d))) •
            (EuclideanSpace.proj (Fin.last d) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)) z := by
        have h := ((hasDerivAt_id (z (Fin.last d))).neg.exp).comp_hasFDerivAt z
          (EuclideanSpace.proj (Fin.last d) :
            EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).hasFDerivAt
        simpa [Function.comp_def, mul_comm] using h
      have hg1 : HasFDerivAt
          (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ Real.sin (w (Fin.castSucc i₀)))
          (Real.cos (z (Fin.castSucc i₀)) •
            (EuclideanSpace.proj (Fin.castSucc i₀) :
              EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)) z := by
        have h := (Real.hasDerivAt_sin (z (Fin.castSucc i₀))).comp_hasFDerivAt z
          (EuclideanSpace.proj (Fin.castSucc i₀) :
            EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).hasFDerivAt
        simpa [Function.comp_def] using h
      convert hf1.mul hg1 using 1
      ext v; simp; ring
    have hnorm : ‖fderiv ℝ (liftHalfSpace u) z‖ ≤ 1 := by
      rw [hfd.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      have hlast : z (Fin.last d) = y := halfSpaceEquiv_apply_last d x y
      have hexp_le : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hy.1])
      have hcs : |-(Real.sin (z (Fin.castSucc i₀))) * v (Fin.last d) +
          Real.cos (z (Fin.castSucc i₀)) * v (Fin.castSucc i₀)| ≤ ‖v‖ := by
        have hsq : (-(Real.sin (z (Fin.castSucc i₀))) * v (Fin.last d) +
            Real.cos (z (Fin.castSucc i₀)) * v (Fin.castSucc i₀)) ^ 2 ≤
            (v (Fin.last d) ^ 2 + v (Fin.castSucc i₀) ^ 2) := by
          have hsc := Real.sin_sq_add_cos_sq (z (Fin.castSucc i₀))
          nlinarith [sq_nonneg (Real.cos (z (Fin.castSucc i₀)) * v (Fin.last d) +
            Real.sin (z (Fin.castSucc i₀)) * v (Fin.castSucc i₀))]
        have hv_sum : v (Fin.last d) ^ 2 + v (Fin.castSucc i₀) ^ 2 ≤ ‖v‖ ^ 2 := by
          have hnorm_sq : ‖v‖ ^ 2 = ∑ j : Fin (d + 1), v j ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            simp [Real.norm_eq_abs, sq_abs]
          rw [hnorm_sq]
          have hsum := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ ({Fin.last d, Fin.castSucc i₀} : Finset (Fin (d + 1))))
            fun j _ _ ↦ sq_nonneg (v j)
          rwa [Finset.sum_pair (Fin.castSucc_ne_last i₀).symm] at hsum
        rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg v), sq_abs]
        exact hsq.trans hv_sum
      simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, Real.norm_eq_abs, hlast]
      rw [show -Real.exp (-y) * Real.sin (z (Fin.castSucc i₀)) * v (Fin.last d) +
          Real.exp (-y) * Real.cos (z (Fin.castSucc i₀)) * v (Fin.castSucc i₀) =
          Real.exp (-y) * (-Real.sin (z (Fin.castSucc i₀)) * v (Fin.last d) +
            Real.cos (z (Fin.castSucc i₀)) * v (Fin.castSucc i₀)) by ring,
        abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hexp_le hcs (abs_nonneg _) zero_le_one
    nlinarith [hy.1, hy.2, norm_nonneg (fderiv ℝ (liftHalfSpace u) z)]
  refine ⟨u, ?_, hharm, huB, ?_, ?_⟩
  · refine ⟨(0, 1), mem_upperHalfSpaceRd.mpr zero_lt_one,
      ((Real.pi / 2) • EuclideanSpace.single i₀ (1 : ℝ), 1),
      mem_upperHalfSpaceRd.mpr zero_lt_one, ?_⟩
    simp [u, Real.sin_zero, Real.sin_pi_div_two, (Real.exp_pos _).ne]
  · refine (inBEClass_iff _ _ _).mpr ⟨(hu_cd.of_le le_top).contDiffOn, huB, fun x y _ ↦ ?_⟩
    rw [gradLaplacianNormHalfSpace_def, show Δ (liftHalfSpace u) = fun _ ↦ (0 : ℝ) from
      funext hlap_zero, fderiv_const_apply, norm_zero, mul_zero]
  · refine (inKClass_iff _ _ _).mpr ⟨(hu_cd.of_le le_top).contDiffOn, huB, fun x y _ ↦ ?_⟩
    rw [laplacianHalfSpace_def, hlap_zero, abs_zero, mul_zero]

/-- Non-harmonic smooth witness for every dimension `d : ℕ`: `u(x, y) = e^{-y}` has strictly
nonzero Laplacian `Δ u(x, y) = e^{-y}` and jointly inhabits `InBEClass (fun _ ↦ 1) id`,
`InKClass (fun _ ↦ 1) id`, `HasKIntegralBound (fun _ ↦ 1) id 1`, and the hypotheses of
Theorem 1.1, Corollaries 1.1–1.2, and Remark 1. -/
theorem exists_nonharmonic_inBEClass_inKClass_witness (d : ℕ) :
    ∃ u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
      laplacianHalfSpace u 0 1 ≠ 0 ∧
      IsNonincreasingGauge (fun _ : ℝ ↦ (1 : ℝ)) ∧
      IsGaugeDominated (fun y : ℝ ↦ y) (fun _ : ℝ ↦ (1 : ℝ)) ∧
      HasIntegralAverageBound (fun _ : ℝ ↦ (1 : ℝ)) 1 ∧
      HasKIntegralBound (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ y) 1 ∧
      InBEClass (fun _ ↦ (1 : ℝ)) (fun y : ℝ ↦ y) u ∧
      InKClass (fun _ ↦ (1 : ℝ)) (fun y : ℝ ↦ y) u := by
  let u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ Real.exp (-p.2)
  have hlift : liftHalfSpace u = fun z ↦ Real.exp (-z (Fin.last d)) := by
    funext z
    rw [liftHalfSpace_apply]
    have h1 : ((halfSpaceEquiv d).symm z).2 = z (Fin.last d) := by
      simpa using (halfSpaceEquiv_apply_last d ((halfSpaceEquiv d).symm z).1
        ((halfSpaceEquiv d).symm z).2).symm
    simp only [u, h1]
  have hu_cd : ContDiff ℝ ⊤ u := Real.contDiff_exp.comp contDiff_snd.neg
  have hlap_eq : Δ (liftHalfSpace u) = fun z ↦ Real.exp (-z (Fin.last d)) := by
    funext z
    rw [hlift]
    have hF : ContDiff ℝ 2 (fun t : ℝ ↦ Real.exp (-t)) := Real.contDiff_exp.comp contDiff_id.neg
    rw [laplacian_comp_coord_at (Fin.last d) hF.contDiffAt]
    have hd1 : deriv (fun t : ℝ ↦ Real.exp (-t)) = fun t ↦ -Real.exp (-t) :=
      funext fun t ↦ by simpa using ((hasDerivAt_id t).neg.exp).deriv
    rw [hd1]
    simpa using (((hasDerivAt_id (z (Fin.last d))).neg.exp).neg).deriv
  have hgrad_le : ∀ (x : EuclideanSpace ℝ (Fin d)) {y : ℝ}, 0 < y →
      ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ Real.exp (-z (Fin.last d)))
        (halfSpaceEquiv d (x, y))‖ ≤ 1 := by
    intro x y hy
    set z := halfSpaceEquiv d (x, y)
    have hfd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ Real.exp (-w (Fin.last d)))
        ((-Real.exp (-z (Fin.last d))) • (EuclideanSpace.proj (Fin.last d) :
          EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)) z := by
      have h := ((hasDerivAt_id (z (Fin.last d))).neg.exp).comp_hasFDerivAt z
        (EuclideanSpace.proj (Fin.last d) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).hasFDerivAt
      simpa [Function.comp_def, mul_comm] using h
    rw [hfd.fderiv, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-z (Fin.last d)) ≤ 1 := by
      rw [halfSpaceEquiv_apply_last]; exact Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-z (Fin.last d)), opNorm_proj_le_one (Fin.last d),
      norm_nonneg (EuclideanSpace.proj (Fin.last d) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)]
  have huB : InBClass (fun _ ↦ 1) u := by
    refine (inBClass_iff _ _).mpr ⟨(hu_cd.of_le le_top).contDiffOn, fun x y hy ↦ ?_⟩
    rw [gradNormHalfSpace_def, hlift]
    nlinarith [hgrad_le x hy.1, hy.1, hy.2, norm_nonneg (fderiv ℝ
      (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ Real.exp (-z (Fin.last d)))
      (halfSpaceEquiv d (x, y)))]
  refine ⟨u, ?_, isNonincreasingGauge_const zero_lt_one,
    (isGaugeDominated_iff _ _).mpr fun _ hy ↦ hy.2,
    hasIntegralAverageBound_const 1, ?_, ?_, ?_⟩
  · rw [laplacianHalfSpace_def, hlap_eq]
    exact (Real.exp_pos _).ne'
  · refine (hasKIntegralBound_iff _ _ _).mpr ⟨zero_lt_one, fun y hy ↦ ?_⟩
    have hcongr : ∀ t ∈ Ioc y 1, t / t = (1 : ℝ) := fun t ht ↦ div_self (hy.1.trans ht.1).ne'
    have hint : IntervalIntegrable (fun t : ℝ ↦ t / t) volume y 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy.2]
      exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun t ht ↦ (hcongr t ht).symm) measurableSet_Ioc
    refine ⟨hint, ?_⟩
    rw [intervalIntegral.integral_of_le hy.2, setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le hy.2, intervalIntegral.integral_const, smul_eq_mul]
    linarith [hy.1]
  · refine (inBEClass_iff _ _ _).mpr ⟨(hu_cd.of_le le_top).contDiffOn, huB, fun x y hy ↦ ?_⟩
    rw [gradLaplacianNormHalfSpace_def, hlap_eq]
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    have hy3_le : y ^ 3 ≤ y := by nlinarith [hy.1, hy2]
    nlinarith [hgrad_le x hy.1, hy.1, hy3_le, norm_nonneg (fderiv ℝ
      (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ Real.exp (-z (Fin.last d)))
      (halfSpaceEquiv d (x, y)))]
  · refine (inKClass_iff _ _ _).mpr ⟨(hu_cd.of_le le_top).contDiffOn, huB, fun x y hy ↦ ?_⟩
    rw [laplacianHalfSpace_def, hlap_eq]
    dsimp only
    rw [halfSpaceEquiv_apply_last, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hy.1])
    have hy2_le : y ^ 2 ≤ y := by nlinarith [hy.1, hy.2]
    exact (mul_le_mul hy2_le hexp_le (Real.exp_pos _).le hy.1.le).trans (mul_one y).le

end Papers.arxiv_2605_20018

end
