/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Cissé, "Structural Compatibility and
   Uniform Stability of Temporally Degenerate Parabolic Systems", arXiv:2609.03136 (v1),
   https://arxiv.org/abs/2609.03136. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Papers.arxiv_2609_03136.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Structural Compatibility and Operator Factorization

Trace obstruction induced by strong temporal degeneracy, the operator compatibility principle for
singular evolution solutions, the geometric kernel-range characterization of compatibility
factorization, and the finite-rank structural obstruction from Sections 3–4 of Amadou Cissé,
*Structural Compatibility and Uniform Stability of Temporally Degenerate Parabolic Systems*
(`arXiv:2609.03136v1`).

## Main declarations

* `Papers.arxiv_2609_03136.trace_obstruction`: trace vanishing at `t = 0` for continuous curves
  integrable against `α(t)⁻¹` under strong temporal degeneracy.
* `Papers.arxiv_2609_03136.compatibilityDefect_eq_zero_iff`,
  `Papers.arxiv_2609_03136.compatibility_principle_defect`,
  `Papers.arxiv_2609_03136.compatibility_principle`: dense regular solvability forces
  `A₁ - B K₀ C = 0`.
* `Papers.arxiv_2609_03136.isSingularEvolutionSolution_iff_isStrongRegularSolutionOn`:
  equivalence of singular and regular evolution solutions when `A₁ = B K₀ C`.
* `Papers.arxiv_2609_03136.compatibilityGain`,
  `Papers.arxiv_2609_03136.operator_factorization_iff`: geometric kernel-range factorization
  theorem.
* `Papers.arxiv_2609_03136.finite_rank_of_compatibility`: finite-rank obstruction and rank bound
  `rank(A₁) ≤ min m p`.

## Source correspondence

Corresponds to Sections 3–4 of `sn-article.tex`
(`arXiv:2609.03136v1`): , ,
, , ,
and .

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_03136

open Filter MeasureTheory Module Submodule Topology
open scoped ENNReal InnerProductSpace LinearPMap

/-! ### Section 3: Trace obstruction and compatibility principle -/

section CompatibilityPrinciple

/-- **Trace obstruction induced by strong temporal degeneracy**.
If `α` satisfies strong temporal degeneracy on `[0, T]`, `h : ℝ → X` is continuous on `[0, T]`,
and `t ↦ (α t)⁻¹ • h t` is Bochner integrable on `(0, T)`, then `h 0 = 0`. -/
theorem trace_obstruction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℝ} {α : ℝ → ℝ} (hα : IsStrongTemporalDegeneracy T α) {h : ℝ → X}
    (hh_cont : ContinuousOn h (Set.Icc 0 T))
    (hh_int : IntegrableOn (fun t ↦ (α t)⁻¹ • h t) (Set.Ioo 0 T) volume) :
    h 0 = 0 := by
  by_contra h0
  have hnorm_pos : 0 < ‖h 0‖ := norm_pos_iff.mpr h0
  have hT : 0 < T := hα.pos_T
  have hca : ContinuousWithinAt h (Set.Icc 0 T) 0 := hh_cont 0 ⟨le_rfl, hT.le⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hca
  obtain ⟨η, hη_pos, hη⟩ := hca (‖h 0‖ / 2) (half_pos hnorm_pos)
  set δ : ℝ := min T (η / 2)
  have hδ_pos : 0 < δ := lt_min hT (half_pos hη_pos)
  have hδ_le : δ ≤ T := min_le_left T (η / 2)
  have hδ_mem : δ ∈ Set.Ioc 0 T := ⟨hδ_pos, hδ_le⟩
  have hsub_Ioc : Set.Ioo 0 δ ⊆ Set.Ioc 0 T := fun _ ht ↦ ⟨ht.1, ht.2.le.trans hδ_le⟩
  have hsub_Icc : Set.Ioo 0 δ ⊆ Set.Icc 0 T := fun _ ht ↦ ⟨ht.1.le, ht.2.le.trans hδ_le⟩
  have hcont_inv : ContinuousOn (fun t ↦ (α t)⁻¹) (Set.Ioo 0 δ) :=
    (hα.continuousOn.mono hsub_Icc).inv₀ fun t ht ↦ (hα.alpha_pos (hsub_Ioc ht)).ne'
  have haesm : AEStronglyMeasurable (fun t ↦ (α t)⁻¹) (volume.restrict (Set.Ioo 0 δ)) :=
    hcont_inv.aestronglyMeasurable measurableSet_Ioo
  have hint_dom :
      IntegrableOn (fun t ↦ (2 / ‖h 0‖) * ‖(α t)⁻¹ • h t‖) (Set.Ioo 0 δ) volume :=
    (hh_int.mono_set (Set.Ioo_subset_Ioo_right hδ_le)).norm.const_mul (2 / ‖h 0‖)
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 δ)),
      ‖(α t)⁻¹‖ ≤ (2 / ‖h 0‖) * ‖(α t)⁻¹ • h t‖ := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
    have ht_dist : dist t 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le ((min_le_right T (η / 2)).trans (half_lt_self hη_pos).le)
    have hdist : dist (h t) (h 0) < ‖h 0‖ / 2 := hη (hsub_Icc ht) ht_dist
    have hnorm_lower : ‖h 0‖ / 2 ≤ ‖h t‖ := by
      have htri : ‖h 0‖ - ‖h t‖ ≤ dist (h t) (h 0) := by
        rw [dist_comm, dist_eq_norm]
        exact norm_sub_norm_le (h 0) (h t)
      linarith
    have hα_pos : 0 < α t := hα.alpha_pos (hsub_Ioc ht)
    have hinv_nonneg : 0 ≤ (α t)⁻¹ := inv_nonneg.mpr hα_pos.le
    rw [Real.norm_of_nonneg hinv_nonneg, norm_smul, Real.norm_of_nonneg hinv_nonneg]
    calc
      (α t)⁻¹ = (2 / ‖h 0‖) * ((α t)⁻¹ * (‖h 0‖ / 2)) := by
        field_simp [hnorm_pos.ne']
      _ ≤ (2 / ‖h 0‖) * ((α t)⁻¹ * ‖h t‖) := by
        gcongr
  exact hα.not_integrableOn_inv hδ_mem (hint_dom.mono' haesm hbound)

/-- Vanishing of the compatibility defect is equivalent to the factorization identity
`A₁ = B.comp (K₀.comp C)`. -/
theorem compatibilityDefect_eq_zero_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m p : ℕ} (A₁ : X →L[ℝ] X) (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X)
    (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (K₀ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    compatibilityDefect A₁ B C K₀ = 0 ↔ A₁ = B.comp (K₀.comp C) := by
  rw [compatibilityDefect_def, sub_eq_zero]

private lemma continuousOn_temporalRatio {T : ℝ} {α β : ℝ → ℝ} {dMinus dPlus : ℝ}
    (h_adm : IsAdmissibleTemporal T α β dMinus dPlus) :
    ContinuousOn (temporalRatio α β) (Set.Ioo 0 T) := by
  rw [temporalRatio_def]
  exact (h_adm.contDiffOn_beta.continuousOn.mono Set.Ioo_subset_Ioc_self).div
    (h_adm.contDiffOn_alpha.continuousOn.mono Set.Ioo_subset_Ioc_self)
    fun t ht ↦ (h_adm.alpha_pos (Set.Ioo_subset_Ioc_self ht)).ne'

private lemma integrableOn_temporalRatio_smul {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : ℝ} {α β : ℝ → ℝ} {dMinus dPlus : ℝ}
    (h_adm : IsAdmissibleTemporal T α β dMinus dPlus) {g : ℝ → X}
    (hg : IntegrableOn g (Set.Ioo 0 T) volume) :
    IntegrableOn (fun t ↦ temporalRatio α β t • g t) (Set.Ioo 0 T) volume := by
  have haesm_d : AEStronglyMeasurable (temporalRatio α β) (volume.restrict (Set.Ioo 0 T)) :=
    (continuousOn_temporalRatio h_adm).aestronglyMeasurable measurableSet_Ioo
  have hint_bound : IntegrableOn (fun t ↦ dPlus * ‖g t‖) (Set.Ioo 0 T) volume :=
    hg.norm.const_mul dPlus
  refine hint_bound.mono' (haesm_d.smul hg.aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
  have hb := h_adm.ratio_bounds (Set.Ioo_subset_Ioc_self ht)
  have hd_nonneg : 0 ≤ temporalRatio α β t := h_adm.dMinus_pos.le.trans hb.1
  rw [norm_smul, Real.norm_of_nonneg hd_nonneg]
  exact mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _)

/-- **Operator compatibility principle** (defect form, ).
If `IsAdmissibleTemporal` and `IsStrongTemporalDegeneracy` hold and the singular evolution equation
admits a `W^{1,1}` regular solution for every initial datum `z₀` in a dense subset `𝒟 ⊆ X`, then
`compatibilityDefect A₁ B C K₀ = 0`. -/
theorem compatibility_principle_defect {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {T : ℝ} {α β : ℝ → ℝ} {dMinus dPlus : ℝ}
    (h_adm : IsAdmissibleTemporal T α β dMinus dPlus)
    (h_deg : IsStrongTemporalDegeneracy T α)
    {m p : ℕ} {A₀ : X →ₗ.[ℝ] X} {A₁ Aᵣ : X →L[ℝ] X}
    {B : EuclideanSpace ℝ (Fin m) →L[ℝ] X} {C : X →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {K₀ K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {𝒟 : Set X} (h𝒟 : Dense 𝒟)
    (hsol : ∀ z₀ ∈ 𝒟, ∃ z z' : ℝ → X,
      IsSingularEvolutionSolution T α (temporalRatio α β) A₀
        (compatibilityDefect A₁ B C K₀) (regularFeedbackOp Aᵣ B C K₁) z₀ z z') :
    compatibilityDefect A₁ B C K₀ = 0 := by
  let D : X →L[ℝ] X := compatibilityDefect A₁ B C K₀
  let L : X →L[ℝ] X := regularFeedbackOp Aᵣ B C K₁
  have hD_dense : ∀ z₀ ∈ 𝒟, D z₀ = 0 := by
    intro z₀ hz₀
    obtain ⟨z, z', hz⟩ := hsol z₀ hz₀
    rw [isSingularEvolutionSolution_def] at hz
    obtain ⟨hw1p, hz0, g, hg_int, hg_ae⟩ := hz
    have hint_z' : IntegrableOn z' (Set.Ioo 0 T) volume := hw1p.integrableOn_deriv le_rfl
    have hint_z : IntegrableOn z (Set.Ioo 0 T) volume :=
      (hw1p.integrableOn_Ioc le_rfl).mono_set Set.Ioo_subset_Ioc_self
    have hint_dg : IntegrableOn (fun t ↦ temporalRatio α β t • g t) (Set.Ioo 0 T) volume :=
      integrableOn_temporalRatio_smul h_adm hg_int
    have hint_Lz : IntegrableOn (fun t ↦ L (z t)) (Set.Ioo 0 T) volume := L.integrable_comp hint_z
    have hint_rhs :
        IntegrableOn (fun t ↦ -(z' t + temporalRatio α β t • g t + L (z t)))
          (Set.Ioo 0 T) volume :=
      ((hint_z'.add hint_dg).add hint_Lz).neg
    have hae_eq : (fun t ↦ (α t)⁻¹ • D (z t)) =ᵐ[volume.restrict (Set.Ioo 0 T)]
        fun t ↦ -(z' t + temporalRatio α β t • g t + L (z t)) := by
      filter_upwards [hg_ae] with t ht
      obtain ⟨_, _, h_pde⟩ := ht
      apply eq_neg_of_add_eq_zero_left
      rw [← h_pde]
      abel
    have hint_Dz : IntegrableOn (fun t ↦ (α t)⁻¹ • D (z t)) (Set.Ioo 0 T) volume :=
      hint_rhs.congr_fun_ae hae_eq.symm
    have hcont_Dz : ContinuousOn (fun t ↦ D (z t)) (Set.Icc 0 T) :=
      D.continuous.comp_continuousOn hw1p.continuousOn
    have hD0 : D (z 0) = 0 := trace_obstruction h_deg hcont_Dz hint_Dz
    rwa [hz0] at hD0
  have h_eq : (D : X → X) = fun _ ↦ (0 : X) :=
    D.continuous.ext_on h𝒟 continuous_const hD_dense
  ext x
  exact congrFun h_eq x

/-- **Operator compatibility principle**.
If `IsAdmissibleTemporal` and `IsStrongTemporalDegeneracy` hold and the singular evolution equation
admits a `W^{1,1}` regular solution for every initial datum `z₀` in a dense subset `𝒟 ⊆ X`, then
`A₁ = B.comp (K₀.comp C)`. -/
theorem compatibility_principle {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {T : ℝ} {α β : ℝ → ℝ} {dMinus dPlus : ℝ}
    (h_adm : IsAdmissibleTemporal T α β dMinus dPlus)
    (h_deg : IsStrongTemporalDegeneracy T α)
    {m p : ℕ} {A₀ : X →ₗ.[ℝ] X} {A₁ Aᵣ : X →L[ℝ] X}
    {B : EuclideanSpace ℝ (Fin m) →L[ℝ] X} {C : X →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {K₀ K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {𝒟 : Set X} (h𝒟 : Dense 𝒟)
    (hsol : ∀ z₀ ∈ 𝒟, ∃ z z' : ℝ → X,
      IsSingularEvolutionSolution T α (temporalRatio α β) A₀
        (compatibilityDefect A₁ B C K₀) (regularFeedbackOp Aᵣ B C K₁) z₀ z z') :
    A₁ = B.comp (K₀.comp C) :=
  (compatibilityDefect_eq_zero_iff A₁ B C K₀).mp
    (compatibility_principle_defect h_adm h_deg h𝒟 hsol)

/-- Under the compatibility identity `A₁ = B K₀ C`, singular evolution solutions and `W^{1,1}`
strong regular solutions on `[0, T]` with initial datum `z₀` coincide. -/
theorem isSingularEvolutionSolution_iff_isStrongRegularSolutionOn {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] {T : ℝ} {α β : ℝ → ℝ} {dMinus dPlus : ℝ}
    (h_adm : IsAdmissibleTemporal T α β dMinus dPlus)
    {m p : ℕ} {A₀ : X →ₗ.[ℝ] X} {A₁ Aᵣ : X →L[ℝ] X}
    {B : EuclideanSpace ℝ (Fin m) →L[ℝ] X} {C : X →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {K₀ K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hcompat : A₁ = B.comp (K₀.comp C)) {z₀ : X} {z z' : ℝ → X} :
    IsSingularEvolutionSolution T α (temporalRatio α β) A₀
      (compatibilityDefect A₁ B C K₀) (regularFeedbackOp Aᵣ B C K₁) z₀ z z' ↔
      IsStrongRegularSolutionOn 0 T (temporalRatio α β) A₀
        (regularFeedbackOp Aᵣ B C K₁) z z' ∧ z 0 = z₀ := by
  have hdef_D : compatibilityDefect A₁ B C K₀ = 0 :=
    (compatibilityDefect_eq_zero_iff A₁ B C K₀).mpr hcompat
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 T
  let L : X →L[ℝ] X := regularFeedbackOp Aᵣ B C K₁
  constructor
  · intro hsol
    rw [isSingularEvolutionSolution_def] at hsol
    obtain ⟨hw1p, hz0, g, _, hg_ae⟩ := hsol
    rw [isStrongRegularSolutionOn_def]
    refine ⟨⟨h_adm.pos_T.le, hw1p.continuousOn,
      (memLp_one_iff_integrable).mp hw1p.memLp, hw1p.integrableOn_deriv le_rfl,
      hw1p.hasWeakLineDerivOn, ?_⟩, hz0⟩
    filter_upwards [hg_ae] with t ht
    obtain ⟨hdom, hg_eq, h_pde⟩ := ht
    refine ⟨hdom, ?_⟩
    rw [hdef_D, zero_apply, smul_zero, add_zero] at h_pde
    rwa [← hg_eq]
  · rintro ⟨hreg, hz0⟩
    rw [isStrongRegularSolutionOn_def] at hreg
    obtain ⟨_, hcont, hint_z, hint_z', hweak, hae_reg⟩ := hreg
    have hw1p : SemigroupTheory.IsW1pInterval 1 T z z' :=
      SemigroupTheory.isW1pInterval_iff.mpr
        ⟨hcont, (memLp_one_iff_integrable).mpr hint_z,
          (memLp_one_iff_integrable).mpr hint_z', hweak⟩
    let g : ℝ → X := fun t ↦ -(temporalRatio α β t)⁻¹ • (z' t + L (z t))
    have hd_inv_cont : ContinuousOn (fun t ↦ (temporalRatio α β t)⁻¹) (Set.Ioo 0 T) :=
      (continuousOn_temporalRatio h_adm).inv₀ fun t ht ↦
        (h_adm.dMinus_pos.trans_le (h_adm.ratio_bounds (Set.Ioo_subset_Ioc_self ht)).1).ne'
    have haesm_inv :
        AEStronglyMeasurable (fun t ↦ -(temporalRatio α β t)⁻¹) (volume.restrict (Set.Ioo 0 T)) :=
      hd_inv_cont.neg.aestronglyMeasurable measurableSet_Ioo
    have hint_sum : IntegrableOn (fun t ↦ z' t + L (z t)) (Set.Ioo 0 T) volume :=
      hint_z'.add (L.integrable_comp hint_z)
    have hg_int : IntegrableOn g (Set.Ioo 0 T) volume := by
      refine (hint_sum.norm.const_mul dMinus⁻¹).mono'
        (haesm_inv.smul hint_sum.aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
      have hb := h_adm.ratio_bounds (Set.Ioo_subset_Ioc_self ht)
      have hd_pos : 0 < temporalRatio α β t := h_adm.dMinus_pos.trans_le hb.1
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le)]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ h_adm.dMinus_pos hb.1) (norm_nonneg _)
    rw [isSingularEvolutionSolution_def]
    refine ⟨hw1p, hz0, g, hg_int, ?_⟩
    filter_upwards [hae_reg, ae_restrict_mem measurableSet_Ioo] with t ht_reg ht_mem
    obtain ⟨hdom, h_eq⟩ := ht_reg
    have hd_ne : temporalRatio α β t ≠ 0 :=
      (h_adm.dMinus_pos.trans_le (h_adm.ratio_bounds (Set.Ioo_subset_Ioc_self ht_mem)).1).ne'
    refine ⟨hdom, ?_, ?_⟩
    · have hsmul : temporalRatio α β t • A₀ ⟨z t, hdom⟩ = -(z' t + L (z t)) :=
        eq_neg_of_add_eq_zero_left (by rw [← h_eq]; abel)
      rw [← inv_smul_smul₀ hd_ne (A₀ ⟨z t, hdom⟩), hsmul]
      simp only [g, smul_neg, neg_smul]
    · have hdg : temporalRatio α β t • g t = -(z' t + L (z t)) := by
        simp only [g, neg_smul, smul_neg, smul_inv_smul₀ hd_ne]
      rw [hdef_D, zero_apply, smul_zero, add_zero, hdg]
      abel

end CompatibilityPrinciple

/-! ### Section 4: Operator factorization and finite-rank obstruction -/

section Factorization

/-- Auxiliary lifting `Ã : range C →L[ℝ] X` satisfying `Ã (C x) = A₁ x` under
`ker C ≤ ker A₁`. -/
private def factoredReactionMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℕ} (A₁ : X →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (hker : LinearMap.ker (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) ≤
      LinearMap.ker (A₁ : X →ₗ[ℝ] X)) :
    LinearMap.range (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) →L[ℝ] X :=
  let liftA₁ : (X ⧸ LinearMap.ker (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p))) →ₗ[ℝ] X :=
    (LinearMap.ker (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p))).liftQ (A₁ : X →ₗ[ℝ] X) hker
  let tildeLin : LinearMap.range (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) →ₗ[ℝ] X :=
    liftA₁.comp (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).quotKerEquivRange.symm.toLinearMap
  tildeLin.toContinuousLinearMap

private lemma factoredReactionMap_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℕ} (A₁ : X →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (hker : LinearMap.ker (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) ≤
      LinearMap.ker (A₁ : X →ₗ[ℝ] X)) (x : X) :
    factoredReactionMap A₁ C hker ⟨C x, x, rfl⟩ = A₁ x := by
  have he : (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).quotKerEquivRange
      (Submodule.Quotient.mk x) = ⟨C x, x, rfl⟩ :=
    Subtype.ext ((C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).quotKerEquivRange_apply_mk x)
  change ((LinearMap.ker (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p))).liftQ (A₁ : X →ₗ[ℝ] X) hker)
      ((C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).quotKerEquivRange.symm ⟨C x, x, rfl⟩) = A₁ x
  rw [← he, LinearEquiv.symm_apply_apply]
  exact Submodule.liftQ_apply _ _ _

private lemma factoredReactionMap_mem_range {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℕ} (A₁ : X →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (hker : LinearMap.ker (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) ≤
      LinearMap.ker (A₁ : X →ₗ[ℝ] X))
    (y : LinearMap.range (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p))) :
    factoredReactionMap A₁ C hker y ∈ LinearMap.range (A₁ : X →ₗ[ℝ] X) := by
  obtain ⟨x, hx⟩ := y.2
  have hy : y = ⟨C x, x, rfl⟩ := Subtype.ext hx.symm
  rw [hy, factoredReactionMap_apply]
  exact ⟨x, rfl⟩

/-- Linear isomorphism `(ker B)ᗮ ≃ₗ[ℝ] range B`. -/
private def actuatorOrthogonalEquiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) :
    (LinearMap.ker (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X))ᗮ ≃ₗ[ℝ]
      LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X) :=
  let kerB := LinearMap.ker (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X)
  let Bres : kerBᗮ →ₗ[ℝ] LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X) :=
    (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X).rangeRestrict.comp kerBᗮ.subtype
  have hbij : Function.Bijective Bres := by
    constructor
    · intro u v huv
      have huv_sub : (u : EuclideanSpace ℝ (Fin m)) - (v : EuclideanSpace ℝ (Fin m)) ∈
          kerB ⊓ kerBᗮ := by
        refine ⟨?_, kerBᗮ.sub_mem u.2 v.2⟩
        change B ((u : EuclideanSpace ℝ (Fin m)) - (v : EuclideanSpace ℝ (Fin m))) = 0
        have hB : B (u : EuclideanSpace ℝ (Fin m)) = B (v : EuclideanSpace ℝ (Fin m)) :=
          congrArg Subtype.val huv
        rw [map_sub, hB, sub_self]
      rw [Submodule.inf_orthogonal_eq_bot] at huv_sub
      exact Subtype.ext (sub_eq_zero.mp huv_sub)
    · rintro ⟨_, v, rfl⟩
      refine ⟨⟨v - kerB.starProjection v, kerB.sub_starProjection_mem_orthogonal v⟩, ?_⟩
      apply Subtype.ext
      change B (v - kerB.starProjection v) = B v
      have hBp : B (kerB.starProjection v) = 0 := kerB.starProjection_apply_mem v
      rw [map_sub, hBp, sub_zero]
  LinearEquiv.ofBijective Bres hbij

/-- Auxiliary right inverse `R_B : range B →L[ℝ] ℝ^m` obtained by inverting `B` on `(ker B)ᗮ`. -/
private def actuatorRightInverse {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) :
    LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  let eB := actuatorOrthogonalEquiv B
  have _ : FiniteDimensional ℝ
      (LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X)) :=
    eB.finiteDimensional
  ((LinearMap.ker (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X))ᗮ.subtype.comp
    eB.symm.toLinearMap).toContinuousLinearMap

private lemma actuatorRightInverse_mem_orthogonal {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {m : ℕ} (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X)
    (y : LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X)) :
    actuatorRightInverse B y ∈ (LinearMap.ker (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X))ᗮ :=
  Submodule.coe_mem _

private lemma apply_actuatorRightInverse {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X)
    (y : LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X)) :
    B (actuatorRightInverse B y) = (y : X) := by
  dsimp [actuatorRightInverse]
  have he : actuatorOrthogonalEquiv B ((actuatorOrthogonalEquiv B).symm y) = y :=
    (actuatorOrthogonalEquiv B).apply_symm_apply y
  exact congrArg Subtype.val he

/-- Constructive compatibility feedback gain `K₀ = R_B ∘ Ã ∘ P_C` solving `A₁ = B K₀ C` when
`ker C ≤ ker A₁` and `range A₁ ≤ range B`. -/
def compatibilityGain {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m p : ℕ} (A₁ : X →L[ℝ] X) (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X)
    (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (hker : LinearMap.ker (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) ≤
      LinearMap.ker (A₁ : X →ₗ[ℝ] X))
    (hrange : LinearMap.range (A₁ : X →ₗ[ℝ] X) ≤
      LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X)) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  let tildeA := factoredReactionMap A₁ C hker
  let ranC := LinearMap.range (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
  let liftRan : ranC →L[ℝ] LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X) :=
    (LinearMap.codRestrict (LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X))
      tildeA.toLinearMap
      fun y ↦ hrange (factoredReactionMap_mem_range A₁ C hker y)).toContinuousLinearMap
  let PC : EuclideanSpace ℝ (Fin p) →L[ℝ] ranC :=
    ranC.starProjection.codRestrict ranC ranC.starProjection_apply_mem
  (actuatorRightInverse B).comp (liftRan.comp PC)

/-- The constructive compatibility feedback gain satisfies `A₁ = B.comp (K₀.comp C)`. -/
theorem compatibilityGain_spec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m p : ℕ} (A₁ : X →L[ℝ] X) (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X)
    (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (hker : LinearMap.ker (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) ≤
      LinearMap.ker (A₁ : X →ₗ[ℝ] X))
    (hrange : LinearMap.range (A₁ : X →ₗ[ℝ] X) ≤
      LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X)) :
    A₁ = B.comp ((compatibilityGain A₁ B C hker hrange).comp C) := by
  ext x
  symm
  dsimp [compatibilityGain]
  set ranC := LinearMap.range (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
  have hPC : ranC.starProjection.codRestrict ranC ranC.starProjection_apply_mem (C x) =
      ⟨C x, x, rfl⟩ := by
    apply Subtype.ext
    exact Submodule.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
  rw [hPC, apply_actuatorRightInverse]
  exact factoredReactionMap_apply A₁ C hker x

/-- The image of `compatibilityGain` is contained in `(ker B)ᗮ`. -/
theorem compatibilityGain_mem_ker_orthogonal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m p : ℕ} (A₁ : X →L[ℝ] X) (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X)
    (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (hker : LinearMap.ker (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) ≤
      LinearMap.ker (A₁ : X →ₗ[ℝ] X))
    (hrange : LinearMap.range (A₁ : X →ₗ[ℝ] X) ≤
      LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X))
    (y : EuclideanSpace ℝ (Fin p)) :
    compatibilityGain A₁ B C hker hrange y ∈
      (LinearMap.ker (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X))ᗮ :=
  actuatorRightInverse_mem_orthogonal B _

/-- `compatibilityGain` vanishes on `(range C)ᗮ`. -/
theorem compatibilityGain_eq_zero_of_mem_range_orthogonal {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {m p : ℕ} (A₁ : X →L[ℝ] X) (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X)
    (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (hker : LinearMap.ker (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) ≤
      LinearMap.ker (A₁ : X →ₗ[ℝ] X))
    (hrange : LinearMap.range (A₁ : X →ₗ[ℝ] X) ≤
      LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X))
    {y : EuclideanSpace ℝ (Fin p)}
    (hy : y ∈ (LinearMap.range (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p)))ᗮ) :
    compatibilityGain A₁ B C hker hrange y = 0 := by
  dsimp [compatibilityGain]
  set ranC := LinearMap.range (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
  have hPC : ranC.starProjection.codRestrict ranC ranC.starProjection_apply_mem y = 0 := by
    apply Subtype.ext
    change ranC.starProjection y = 0
    exact (Submodule.starProjection_apply_eq_zero_iff ranC).mpr hy
  rw [hPC, map_zero, map_zero]

/-- **Operator factorization theorem**.
There exists `K₀ : ℝ^p →L[ℝ] ℝ^m` such that `A₁ = B K₀ C` if and only if
`ker C ≤ ker A₁` and `range A₁ ≤ range B`. -/
theorem operator_factorization_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m p : ℕ} (A₁ : X →L[ℝ] X) (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X)
    (C : X →L[ℝ] EuclideanSpace ℝ (Fin p)) :
    (∃ K₀ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m),
      A₁ = B.comp (K₀.comp C)) ↔
      LinearMap.ker (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) ≤
        LinearMap.ker (A₁ : X →ₗ[ℝ] X) ∧
      LinearMap.range (A₁ : X →ₗ[ℝ] X) ≤
        LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X) := by
  constructor
  · rintro ⟨K₀, rfl⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      have hCx : C x = 0 := hx
      change B (K₀ (C x)) = 0
      rw [hCx, map_zero, map_zero]
    · rintro _ ⟨x, rfl⟩
      exact ⟨K₀ (C x), rfl⟩
  · rintro ⟨hker, hrange⟩
    exact ⟨compatibilityGain A₁ B C hker hrange, compatibilityGain_spec A₁ B C hker hrange⟩

/-- **Finite-rank structural obstruction**.
If the compatibility equation `A₁ = B K₀ C` admits a solution, then `A₁` has finite rank and
`Module.finrank ℝ (LinearMap.range (A₁ : X →ₗ[ℝ] X)) ≤ min m p`. -/
theorem finite_rank_of_compatibility {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m p : ℕ} {A₁ : X →L[ℝ] X} {B : EuclideanSpace ℝ (Fin m) →L[ℝ] X}
    {C : X →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (h : ∃ K₀ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m),
      A₁ = B.comp (K₀.comp C)) :
    (A₁ : X →ₗ[ℝ] X).HasFiniteRange ∧
      Module.finrank ℝ (LinearMap.range (A₁ : X →ₗ[ℝ] X)) ≤ min m p := by
  rcases h with ⟨K₀, rfl⟩
  have hle_B : LinearMap.range ((B.comp (K₀.comp C) : X →L[ℝ] X) : X →ₗ[ℝ] X) ≤
      LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X) :=
    LinearMap.range_comp_le_range (K₀.comp C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
      (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X)
  have hle_BK₀ : LinearMap.range ((B.comp (K₀.comp C) : X →L[ℝ] X) : X →ₗ[ℝ] X) ≤
      LinearMap.range ((B.comp K₀ : EuclideanSpace ℝ (Fin p) →L[ℝ] X) :
        EuclideanSpace ℝ (Fin p) →ₗ[ℝ] X) := by
    rw [← ContinuousLinearMap.comp_assoc]
    exact LinearMap.range_comp_le_range (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
      ((B.comp K₀ : EuclideanSpace ℝ (Fin p) →L[ℝ] X) : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] X)
  have _ : FiniteDimensional ℝ (LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X)) :=
    LinearMap.finiteDimensional_range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X)
  have _ : FiniteDimensional ℝ
      (LinearMap.range ((B.comp K₀ : EuclideanSpace ℝ (Fin p) →L[ℝ] X) :
        EuclideanSpace ℝ (Fin p) →ₗ[ℝ] X)) :=
    LinearMap.finiteDimensional_range _
  refine ⟨?_, ?_⟩
  · rw [LinearMap.hasFiniteRange_iff_range, Submodule.fg_iff_finiteDimensional]
    exact Submodule.finiteDimensional_of_le hle_B
  · refine le_min ?_ ?_
    · calc
        Module.finrank ℝ (LinearMap.range ((B.comp (K₀.comp C) : X →L[ℝ] X) : X →ₗ[ℝ] X))
            ≤ Module.finrank ℝ (LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X)) :=
          Submodule.finrank_mono hle_B
        _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) :=
          LinearMap.finrank_range_le (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X)
        _ = m := finrank_euclideanSpace_fin
    · calc
        Module.finrank ℝ (LinearMap.range ((B.comp (K₀.comp C) : X →L[ℝ] X) : X →ₗ[ℝ] X))
            ≤ Module.finrank ℝ (LinearMap.range ((B.comp K₀ : EuclideanSpace ℝ (Fin p) →L[ℝ] X) :
                EuclideanSpace ℝ (Fin p) →ₗ[ℝ] X)) :=
          Submodule.finrank_mono hle_BK₀
        _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) :=
          LinearMap.finrank_range_le
            ((B.comp K₀ : EuclideanSpace ℝ (Fin p) →L[ℝ] X) : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] X)
        _ = p := finrank_euclideanSpace_fin

end Factorization

end Papers.arxiv_2609_03136

end
