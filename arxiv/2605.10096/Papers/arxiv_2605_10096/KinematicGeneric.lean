module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Randomly Shifted Steinhaus
   Longimeters and Buffon Discrepancy", arXiv:2605.10096, https://arxiv.org/abs/2605.10096.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10096.Defs

import PaperLib.Geometry.Integral.BuffonNeedle
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2605_10096.LengthConcentration

/-!
# Generic Line Intersections and Kinematic Null Sets

Kinematic measure null-set lemmas, convex-body chord representation, finite-segment-union
essential-supremum extraction, and exact generic-line intersection counting for randomly shifted
Steinhaus longimeters (`arXiv:2605.10096`).

## Main declarations

* `Papers.arxiv_2605_10096.kinematicMeasure_dir_eq_zero`
* `Papers.arxiv_2605_10096.kinematicMeasure_hit_singleton_eq_zero`
* `Papers.arxiv_2605_10096.hausdorffMeasure_real_line_inter_convexBody_le_diam`
* `Papers.arxiv_2605_10096.IsFiniteSegmentUnion.ae_discrepancy_le_buffonDiscrepancy`
* `Papers.arxiv_2605_10096.nonSupportingShifts`
* `Papers.arxiv_2605_10096.ae_generic_line_discrepancy`

## Source correspondence

* `Buffon_Discrepancy.tex` (`arXiv:2605.10096`):
  - Section 1 (Introduction): `IsFiniteSegmentUnion.ae_discrepancy_le_buffonDiscrepancy`,
    `hausdorffMeasure_real_line_inter_convexBody_le_diam`.
  - Section 6 (The Discrepancy Bound): `ae_generic_line_discrepancy`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2605_10096

/-! ### 1. Planar orthogonality and kinematic measure null sets -/

private noncomputable def orthVec (ν : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-ν 1, ν 0]

private lemma orthVec_apply_zero (ν : EuclideanSpace ℝ (Fin 2)) : orthVec ν 0 = -ν 1 := rfl
private lemma orthVec_apply_one (ν : EuclideanSpace ℝ (Fin 2)) : orthVec ν 1 = ν 0 := rfl

private lemma inner_eq_sum_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_eq_sum_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_two]
  ring

private lemma inner_self_orthVec (ν : EuclideanSpace ℝ (Fin 2)) :
    ⟪ν, orthVec ν⟫_ℝ = 0 := by
  rw [inner_eq_sum_two, orthVec_apply_zero, orthVec_apply_one]
  ring

private lemma inner_orthVec_self (ν : EuclideanSpace ℝ (Fin 2)) :
    ⟪orthVec ν, ν⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_orthVec]

private lemma norm_orthVec {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) :
    ‖orthVec ν‖ = 1 := by
  have hsq : ‖orthVec ν‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_two, orthVec_apply_zero, orthVec_apply_one]
    have h1 : ‖ν‖ ^ 2 = 1 := by rw [hν, one_pow]
    rw [norm_sq_eq_sum_two] at h1
    linarith
  nlinarith [norm_nonneg (orthVec ν)]

private lemma eq_inner_smul_add_orth_smul {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x = ⟪x, ν⟫_ℝ • ν + ⟪x, orthVec ν⟫_ℝ • orthVec ν := by
  have hν2 : ν 0 ^ 2 + ν 1 ^ 2 = 1 := by
    rw [← norm_sq_eq_sum_two, hν, one_pow]
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_sum_two,
      orthVec_apply_zero, orthVec_apply_one]
    change x 0 = (x 0 * ν 0 + x 1 * ν 1) * ν 0 + (x 0 * -ν 1 + x 1 * ν 0) * -ν 1
    linear_combination -(x 0) * hν2
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_sum_two,
      orthVec_apply_zero, orthVec_apply_one]
    change x 1 = (x 0 * ν 0 + x 1 * ν 1) * ν 1 + (x 0 * -ν 1 + x 1 * ν 0) * ν 0
    linear_combination -(x 1) * hν2

private lemma orth_eq_or_neg_of_inner_eq_zero {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    u = orthVec v ∨ u = -orthVec v := by
  have hrepr := eq_inner_smul_add_orth_smul hv u
  rw [huv, zero_smul, zero_add] at hrepr
  have hsq : ⟪u, orthVec v⟫_ℝ ^ 2 = 1 := by
    have hn : ‖⟪u, orthVec v⟫_ℝ • orthVec v‖ = 1 := by rw [← hrepr, hu]
    rw [norm_smul, norm_orthVec hv, mul_one, Real.norm_eq_abs] at hn
    have h2 := congrArg (· ^ 2) hn
    simpa [sq_abs] using h2
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · left; simpa [h1] using hrepr
  · right; simpa [h1] using hrepr

private lemma mem_span_singleton_unit_iff {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {t : ℝ} (ht : t ≠ 0) (htv : t • v ∈ ℝ ∙ u) :
    u = v ∨ u = -v := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp htv
  have hvu : v = (c / t) • u := by
    calc
      v = t⁻¹ • (t • v) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = t⁻¹ • (c • u) := by rw [← hc]
      _ = (c / t) • u := by rw [smul_smul, div_eq_inv_mul]
  have hsq : (c / t) ^ 2 = 1 := by
    have hn : ‖(c / t) • u‖ = 1 := by rw [← hvu, hv]
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at hn
    have h2 := congrArg (· ^ 2) hn
    simpa [sq_abs] using h2
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · left; rw [hvu, h1, one_smul]
  · right; rw [hvu, h1, neg_one_smul, neg_neg]

private lemma span_singleton_ne_top (u : EuclideanSpace ℝ (Fin 2)) :
    (ℝ ∙ u) ≠ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := by
  intro htop
  have hfin : Module.finrank ℝ (ℝ ∙ u) = 2 := by
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  by_cases hu : u = 0
  · subst hu
    simp at htop
  · have h1 := finrank_span_singleton (K := ℝ) hu
    omega

private lemma orthogonal_singleton_ne_top {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    (ℝ ∙ v)ᗮ ≠ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := by
  intro htop
  have hvmem : v ∈ (ℝ ∙ v)ᗮ := by rw [htop]; trivial
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq] at hvmem
  exact hv (norm_eq_zero.mp (sq_eq_zero_iff.mp hvmem))

private lemma volume_affine_line_eq_zero (u p : EuclideanSpace ℝ (Fin 2)) :
    volume {z : EuclideanSpace ℝ (Fin 2) | z - p ∈ ℝ ∙ u} = 0 := by
  have heq : {z : EuclideanSpace ℝ (Fin 2) | z - p ∈ ℝ ∙ u} =
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z + (-p)) ⁻¹'
        (ℝ ∙ u : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext z
    simp [sub_eq_add_neg]
  rw [heq, MeasureTheory.measure_preimage_add_right volume (-p)]
  exact MeasureTheory.Measure.addHaar_submodule volume (ℝ ∙ u) (span_singleton_ne_top u)

private lemma volume_hyperplane_eq_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (c : ℝ) :
    volume {z : EuclideanSpace ℝ (Fin 2) | ⟪z, v⟫_ℝ = c} = 0 := by
  have hv2 : ⟪v, v⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  let p : EuclideanSpace ℝ (Fin 2) := (c / ⟪v, v⟫_ℝ) • v
  have hp : ⟪p, v⟫_ℝ = c := by
    simp only [p, real_inner_smul_left]
    field_simp [hv2]
  have heq : {z : EuclideanSpace ℝ (Fin 2) | ⟪z, v⟫_ℝ = c} =
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z + (-p)) ⁻¹'
        ((ℝ ∙ v)ᗮ : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [← sub_eq_add_neg, inner_sub_right]
    have hz1 : ⟪v, z⟫_ℝ = ⟪z, v⟫_ℝ := real_inner_comm _ _
    have hp1 : ⟪v, p⟫_ℝ = c := (real_inner_comm _ _).trans hp
    rw [hz1, hp1, sub_eq_zero]
  rw [heq, MeasureTheory.measure_preimage_add_right volume (-p)]
  exact MeasureTheory.Measure.addHaar_submodule volume (ℝ ∙ v)ᗮ (orthogonal_singleton_ne_top hv)

/-- The set of oriented lines in a fixed direction `v` has kinematic measure zero. -/
theorem kinematicMeasure_dir_eq_zero (v : EuclideanSpace ℝ (Fin 2)) :
    OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))
      {ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2)) | ℓ.dir.1 = v} = 0 := by
  let S : Set (OrientedLine (EuclideanSpace ℝ (Fin 2))) := {ℓ | ℓ.dir.1 = v}
  let U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := {u | u.1 = v}
  have hS_closed : IsClosed S := isClosed_eq (continuous_subtype_val.comp continuous_fst)
    continuous_const
  have hU_meas : MeasurableSet U :=
    (isClosed_eq continuous_subtype_val continuous_const).measurableSet
  let f : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun θ ↦ ⟨polarUnitVec θ, polarUnitVec_mem_sphere θ⟩
  have hf_meas : Measurable f :=
    Measurable.subtype_mk continuous_polarUnitVec.measurable
  have hsub_sing : (f ⁻¹' U ∩ Set.Ioc 0 (2 * Real.pi)).Subsingleton := by
    intro θ₁ h₁ θ₂ h₂
    have hp₁ : polarUnitVec θ₁ = v := h₁.1
    have hp₂ : polarUnitVec θ₂ = v := h₂.1
    have hcos : Real.cos θ₁ = Real.cos θ₂ := by
      simpa [polarUnitVec_apply_zero] using
        congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) (hp₁.trans hp₂.symm)
    have hsin : Real.sin θ₁ = Real.sin θ₂ := by
      simpa [polarUnitVec_apply_one] using
        congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) (hp₁.trans hp₂.symm)
    have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_sin, hcos, hsin]
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hm_re : θ₁ = θ₂ + (m : ℝ) * (2 * Real.pi) := by
      have hdiv := congrArg (fun z : ℂ ↦ (z / Complex.I).re) hm
      have h1 : (((θ₁ : ℂ) * Complex.I) / Complex.I).re = θ₁ := by
        simp [mul_div_cancel_right₀ _ Complex.I_ne_zero]
      have h2 : (((θ₂ : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I)) /
          Complex.I).re = θ₂ + (m : ℝ) * (2 * Real.pi) := by
        have : ((θ₂ : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I)) / Complex.I =
            (θ₂ : ℂ) + (m : ℂ) * (2 * Real.pi : ℂ) := by
          field_simp [Complex.I_ne_zero]
        rw [this]
        norm_cast
      linarith
    have hm_abs : |(m : ℝ)| < 1 := by
      have hdiff : θ₁ - θ₂ = (m : ℝ) * (2 * Real.pi) := by linarith
      have hlt : |θ₁ - θ₂| < 2 * Real.pi := by
        rw [abs_lt]
        constructor <;> linarith [h₁.2.1, h₁.2.2, h₂.2.1, h₂.2.2]
      rw [hdiff, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
      exact (mul_lt_iff_lt_one_left Real.two_pi_pos).mp hlt
    have hm_zero : m = 0 := by
      have hlt : |m| < 1 := by exact_mod_cast hm_abs
      rcases abs_lt.mp hlt with ⟨_, _⟩
      omega
    rw [hm_re, hm_zero]
    simp
  have hU_zero : (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere U = 0 := by
    rw [← map_polarUnitVec_restrict_Ioc_eq_toSphere, Measure.map_apply hf_meas hU_meas,
      Measure.restrict_apply (hf_meas hU_meas)]
    exact hsub_sing.finite.measure_zero _
  rw [OrientedLine.kinematicMeasure_apply hS_closed.measurableSet]
  have hsub : S ∩ OrientedLine.kinematicFundDomain (EuclideanSpace ℝ (Fin 2)) ⊆
      U ×ˢ Set.univ := fun ℓ hℓ ↦ ⟨hℓ.1, Set.mem_univ _⟩
  refine measure_mono_null hsub ?_
  rw [Measure.prod_prod, hU_zero, zero_mul]

/-- The set of oriented lines passing through a fixed point `p ∈ ℝ²` has kinematic measure zero. -/
theorem kinematicMeasure_hit_singleton_eq_zero (p : EuclideanSpace ℝ (Fin 2)) :
    OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))
      {ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2)) | p ∈ ℓ.carrier} = 0 := by
  let S : Set (OrientedLine (EuclideanSpace ℝ (Fin 2))) := {ℓ | p ∈ ℓ.carrier}
  have hcont_orth :
      Continuous (fun ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2)) ↦ ℓ.orthBase) := by
    rw [funext OrientedLine.orthBase_def]
    exact continuous_snd.sub
      (Continuous.smul
        (Continuous.inner (𝕜 := ℝ) (continuous_subtype_val.comp continuous_fst) continuous_snd)
        (continuous_subtype_val.comp continuous_fst))
  have hcont_orth_p :
      Continuous (fun ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2)) ↦
        OrientedLine.orthBase (ℓ.dir, p)) := by
    have hfun : (fun ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2)) ↦
          OrientedLine.orthBase (ℓ.dir, p)) =
        fun ℓ ↦ p - ⟪(ℓ.dir : EuclideanSpace ℝ (Fin 2)), p⟫_ℝ •
          (ℓ.dir : EuclideanSpace ℝ (Fin 2)) := by
      ext ℓ i
      simp [OrientedLine.orthBase_mk]
    rw [hfun]
    exact continuous_const.sub
      (Continuous.smul
        (Continuous.inner (𝕜 := ℝ) (continuous_subtype_val.comp continuous_fst) continuous_const)
        (continuous_subtype_val.comp continuous_fst))
  have hS_closed : IsClosed S := by
    have heq : S = {ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2)) |
        OrientedLine.orthBase (ℓ.dir, p) = ℓ.orthBase} := by
      ext ℓ
      exact OrientedLine.mem_carrier_iff_orthBase_mk_eq ℓ
    rw [heq]
    exact isClosed_eq hcont_orth_p hcont_orth
  have hSK_meas : MeasurableSet
      (S ∩ OrientedLine.kinematicFundDomain (EuclideanSpace ℝ (Fin 2))) :=
    hS_closed.measurableSet.inter OrientedLine.measurableSet_kinematicFundDomain
  rw [OrientedLine.kinematicMeasure_apply hS_closed.measurableSet, Measure.prod_apply hSK_meas]
  have hzero : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      volume (Prod.mk u ⁻¹'
        (S ∩ OrientedLine.kinematicFundDomain (EuclideanSpace ℝ (Fin 2)))) = 0 := by
    intro u
    have hsub : Prod.mk u ⁻¹'
        (S ∩ OrientedLine.kinematicFundDomain (EuclideanSpace ℝ (Fin 2))) ⊆
        {z : EuclideanSpace ℝ (Fin 2) | z - p ∈ ℝ ∙ (u : EuclideanSpace ℝ (Fin 2))} := by
      intro z hz
      have hmem : p ∈ OrientedLine.carrier (E := EuclideanSpace ℝ (Fin 2)) (u, z) := hz.1
      rw [OrientedLine.mem_carrier_iff_sub_base_mem_span,
        OrientedLine.base_mk, OrientedLine.dir_mk] at hmem
      rw [Set.mem_ofPred_eq, ← neg_sub p z]
      exact Submodule.neg_mem _ hmem
    exact measure_mono_null hsub (volume_affine_line_eq_zero (u : EuclideanSpace ℝ (Fin 2)) p)
  simp_rw [hzero]
  simp

private lemma exists_mem_line_inter_interior (Ω : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hΩ : (interior (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    {ν : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hmeet : ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩
      {x : EuclideanSpace ℝ (Fin 2) | ⟪x, ν⟫_ℝ = c}).Nonempty)
    (hmin : c ≠ sInf ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, ν⟫_ℝ) ''
      (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (hmax : c ≠ sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, ν⟫_ℝ) ''
      (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    ({x : EuclideanSpace ℝ (Fin 2) | ⟪x, ν⟫_ℝ = c} ∩
      interior (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
  let S : Set ℝ := (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, ν⟫_ℝ) ''
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, ν⟫_ℝ) :=
    continuous_id.inner continuous_const
  have hSc : IsCompact S := Ω.isCompact.image hcont
  have hSne : S.Nonempty := Ω.nonempty.image _
  obtain ⟨x_hit, hxΩ, hxc⟩ := hmeet
  have hcS : c ∈ S := ⟨x_hit, hxΩ, hxc⟩
  have hlt_min : sInf S < c := lt_of_le_of_ne (csInf_le hSc.bddBelow hcS) hmin.symm
  have hlt_max : c < sSup S := lt_of_le_of_ne (le_csSup hSc.bddAbove hcS) hmax
  obtain ⟨x₁, hx₁, hx₁_min⟩ := Ω.isCompact.exists_isMinOn Ω.nonempty hcont.continuousOn
  obtain ⟨x₂, hx₂, hx₂_max⟩ := Ω.isCompact.exists_isMaxOn Ω.nonempty hcont.continuousOn
  have hm₁ : ⟪x₁, ν⟫_ℝ = sInf S := by
    refine le_antisymm ?_ (csInf_le hSc.bddBelow ⟨x₁, hx₁, rfl⟩)
    exact le_csInf hSne fun y ⟨z, hz, hy⟩ ↦ hy ▸ hx₁_min hz
  have hm₂ : ⟪x₂, ν⟫_ℝ = sSup S := by
    refine le_antisymm (le_csSup hSc.bddAbove ⟨x₂, hx₂, rfl⟩) ?_
    exact csSup_le hSne fun y ⟨z, hz, hy⟩ ↦ hy ▸ hx₂_max hz
  obtain ⟨w₀, hw₀⟩ := hΩ
  let r : ℝ := min (c - sInf S) (sSup S - c)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  let K : ℝ := |⟪w₀, ν⟫_ℝ - sInf S| + |⟪w₀, ν⟫_ℝ - sSup S| + 1
  have hK : 1 ≤ K := by
    have : 0 ≤ |⟪w₀, ν⟫_ℝ - sInf S| := abs_nonneg _
    have : 0 ≤ |⟪w₀, ν⟫_ℝ - sSup S| := abs_nonneg _
    linarith
  let δ : ℝ := min (1 / 2) (r / (2 * K))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδK : δ * K ≤ r / 2 := by
    have h1 : δ ≤ r / (2 * K) := min_le_right _ _
    have h2 : δ * K ≤ (r / (2 * K)) * K := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hK_ne : K ≠ 0 := by linarith
    refine h2.trans_eq ?_
    field_simp [hK_ne]
  let w₁ : EuclideanSpace ℝ (Fin 2) := (1 - δ) • x₁ + δ • w₀
  let w₂ : EuclideanSpace ℝ (Fin 2) := (1 - δ) • x₂ + δ • w₀
  have hw₁ : w₁ ∈ interior (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    Ω.convex.combo_self_interior_mem_interior hx₁ hw₀ (by linarith) hδ_pos (by ring)
  have hw₂ : w₂ ∈ interior (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    Ω.convex.combo_self_interior_mem_interior hx₂ hw₀ (by linarith) hδ_pos (by ring)
  have hw₁_lt : ⟪w₁, ν⟫_ℝ < c := by
    have heq : ⟪w₁, ν⟫_ℝ = sInf S + δ * (⟪w₀, ν⟫_ℝ - sInf S) := by
      simp only [w₁, inner_add_left, real_inner_smul_left, hm₁]
      ring
    have h1 : δ * (⟪w₀, ν⟫_ℝ - sInf S) ≤ δ * K := by
      refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
      exact (le_abs_self _).trans (by dsimp [K]; linarith [abs_nonneg (⟪w₀, ν⟫_ℝ - sSup S)])
    have hr1 : r ≤ c - sInf S := min_le_left _ _
    linarith
  have hw₂_gt : c < ⟪w₂, ν⟫_ℝ := by
    have heq : ⟪w₂, ν⟫_ℝ = sSup S + δ * (⟪w₀, ν⟫_ℝ - sSup S) := by
      simp only [w₂, inner_add_left, real_inner_smul_left, hm₂]
      ring
    have h1 : -(δ * K) ≤ δ * (⟪w₀, ν⟫_ℝ - sSup S) := by
      have hab : -K ≤ ⟪w₀, ν⟫_ℝ - sSup S := by
        have := neg_abs_le (⟪w₀, ν⟫_ℝ - sSup S)
        dsimp [K]
        linarith [abs_nonneg (⟪w₀, ν⟫_ℝ - sInf S)]
      have := mul_le_mul_of_nonneg_left hab hδ_pos.le
      linarith
    have hr2 : r ≤ sSup S - c := min_le_right _ _
    linarith
  let t : ℝ := (c - ⟪w₁, ν⟫_ℝ) / (⟪w₂, ν⟫_ℝ - ⟪w₁, ν⟫_ℝ)
  have hden : 0 < ⟪w₂, ν⟫_ℝ - ⟪w₁, ν⟫_ℝ := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  let w : EuclideanSpace ℝ (Fin 2) := (1 - t) • w₁ + t • w₂
  have hw_int : w ∈ interior (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    Ω.convex.interior hw₁ hw₂ (by linarith) ht0 (by ring)
  have hw_c : ⟪w, ν⟫_ℝ = c := by
    simp only [w, inner_add_left, real_inner_smul_left, t]
    field_simp [hden.ne']
    ring
  exact ⟨w, hw_c, hw_int⟩

private lemma kinematicMeasure_supporting_eq_zero (Ω : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hΩ : (interior (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))
      {ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2)) |
        (ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
          ℓ.carrier ∩ interior (Ω : Set (EuclideanSpace ℝ (Fin 2))) = ∅} = 0 := by
  let A : Set (OrientedLine (EuclideanSpace ℝ (Fin 2))) :=
    {ℓ | (ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty}
  let B : Set (OrientedLine (EuclideanSpace ℝ (Fin 2))) :=
    {ℓ | (ℓ.carrier ∩ interior (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty}
  have hA_closed : IsClosed A := by
    have heq : A = planarLineHitSet
        (complexEuclideanEquiv.symm '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
      ext ℓ
      rw [mem_planarLineHitSet_iff]
      simp only [A, Set.image_image, LinearIsometryEquiv.apply_symm_apply, Set.image_id',
        mem_ofPred_eq]
    rw [heq]
    exact isClosed_planarLineHitSet_of_isCompact
      (Ω.isCompact.image complexEuclideanEquiv.symm.continuous)
  have hB_open : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro ℓ₀ hℓ₀
    obtain ⟨x₀, hx₀_car, hx₀_int⟩ := hℓ₀
    let g : OrientedLine (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun ℓ ↦ ℓ.orthBase + ⟪(ℓ.dir : EuclideanSpace ℝ (Fin 2)), x₀⟫_ℝ •
        (ℓ.dir : EuclideanSpace ℝ (Fin 2))
    have hg_cont : Continuous g := by
      have hcont_orth :
          Continuous (fun ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2)) ↦ ℓ.orthBase) := by
        rw [funext OrientedLine.orthBase_def]
        exact continuous_snd.sub
          (Continuous.smul
            (Continuous.inner (𝕜 := ℝ) (continuous_subtype_val.comp continuous_fst) continuous_snd)
            (continuous_subtype_val.comp continuous_fst))
      exact hcont_orth.add
        (Continuous.smul
          (Continuous.inner (𝕜 := ℝ) (continuous_subtype_val.comp continuous_fst) continuous_const)
          (continuous_subtype_val.comp continuous_fst))
    have hg0 : g ℓ₀ = x₀ := by
      have horth := (OrientedLine.mem_carrier_iff_orthBase_mk_eq ℓ₀).mp hx₀_car
      simp only [g, ← horth, OrientedLine.orthBase_mk, sub_add_cancel]
    have hpre : g ⁻¹' interior (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝓝 ℓ₀ :=
      hg_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hg0 ▸ hx₀_int))
    refine Filter.mem_of_superset hpre fun ℓ hℓ ↦ ?_
    exact ⟨g ℓ, ℓ.param_mem_carrier ⟪(ℓ.dir : EuclideanSpace ℝ (Fin 2)), x₀⟫_ℝ, hℓ⟩
  have hAB_closed : IsClosed (A ∩ Bᶜ) := hA_closed.inter hB_open.isClosed_compl
  have hAB_eq : {ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2)) |
      (ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
        ℓ.carrier ∩ interior (Ω : Set (EuclideanSpace ℝ (Fin 2))) = ∅} = A ∩ Bᶜ := by
    ext ℓ
    simp [A, B, Set.not_nonempty_iff_eq_empty]
  rw [hAB_eq, OrientedLine.kinematicMeasure_apply hAB_closed.measurableSet]
  have hSK_meas : MeasurableSet
      ((A ∩ Bᶜ) ∩ OrientedLine.kinematicFundDomain (EuclideanSpace ℝ (Fin 2))) :=
    hAB_closed.measurableSet.inter OrientedLine.measurableSet_kinematicFundDomain
  rw [Measure.prod_apply hSK_meas]
  have hzero : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      volume (Prod.mk u ⁻¹'
        ((A ∩ Bᶜ) ∩ OrientedLine.kinematicFundDomain (EuclideanSpace ℝ (Fin 2)))) = 0 := by
    intro u
    let v : EuclideanSpace ℝ (Fin 2) := orthVec (u : EuclideanSpace ℝ (Fin 2))
    have hv : ‖v‖ = 1 := norm_orthVec (mem_sphere_zero_iff_norm.mp u.2)
    let m : ℝ := sInf ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, v⟫_ℝ) ''
      (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    let M : ℝ := sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, v⟫_ℝ) ''
      (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    have hsub : Prod.mk u ⁻¹'
        ((A ∩ Bᶜ) ∩ OrientedLine.kinematicFundDomain (EuclideanSpace ℝ (Fin 2))) ⊆
        {z : EuclideanSpace ℝ (Fin 2) | ⟪z, v⟫_ℝ = m} ∪
          {z : EuclideanSpace ℝ (Fin 2) | ⟪z, v⟫_ℝ = M} := by
      intro z hz
      rcases hz.1 with ⟨⟨x_hit, hx_car, hxΩ⟩, hx_nint⟩
      rw [mem_compl_iff, mem_ofPred_eq] at hx_nint
      have hxv : ⟪x_hit, v⟫_ℝ = ⟪z, v⟫_ℝ := by
        rw [OrientedLine.mem_carrier_iff_sub_base_mem_span] at hx_car
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hx_car
        have heq : x_hit = z + t • (u : EuclideanSpace ℝ (Fin 2)) := by
          have := congrArg (· + z) ht
          simpa [sub_add_cancel, add_comm] using this.symm
        rw [heq, inner_add_left, real_inner_smul_left, inner_self_orthVec, mul_zero, add_zero]
      by_contra hnot
      simp only [mem_union, mem_ofPred_eq, not_or] at hnot
      obtain ⟨w, hw_v, hw_int⟩ := exists_mem_line_inter_interior Ω hΩ ⟨x_hit, hxΩ, hxv⟩
        hnot.1 hnot.2
      have hw_car : w ∈ OrientedLine.carrier (E := EuclideanSpace ℝ (Fin 2)) (u, z) := by
        rw [OrientedLine.mem_carrier_iff_sub_base_mem_span]
        have hrepr := eq_inner_smul_add_orth_smul (mem_sphere_zero_iff_norm.mp u.2) (w - z)
        have h0 : ⟪w - z, v⟫_ℝ = 0 := by rw [inner_sub_left, hw_v, sub_self]
        rw [h0, zero_smul, add_zero] at hrepr
        exact Submodule.mem_span_singleton.mpr
          ⟨⟪w - z, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ, hrepr.symm⟩
      exact hx_nint ⟨w, hw_car, hw_int⟩
    have hv_ne : v ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hv
      norm_num at hv
    refine measure_mono_null hsub ?_
    rw [measure_union_null (volume_hyperplane_eq_zero hv_ne m) (volume_hyperplane_eq_zero hv_ne M)]
  simp_rw [hzero]
  simp

/-! ### 2. Convex body chord parameterization and discrepancy a.e. bound -/

private lemma convex_line_preimage (Ω : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (p v : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ {t : ℝ | p + t • v ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))} := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, smul_eq_mul]
  have hcomb : p + (a * t₁ + b * t₂) • v = a • (p + t₁ • v) + b • (p + t₂ • v) := by
    have h1 : (a + b) • p = p := by rw [hab, one_smul]
    calc
      p + (a * t₁ + b * t₂) • v = (a + b) • p + ((a * t₁) • v + (b * t₂) • v) := by
        rw [h1, add_smul]
      _ = (a • p + (a * t₁) • v) + (b • p + (b * t₂) • v) := by rw [add_smul]; abel
      _ = a • (p + t₁ • v) + b • (p + t₂ • v) := by simp only [smul_add, smul_smul]
  rw [hcomb]
  exact Ω.convex ht₁ ht₂ ha hb hab

private lemma isCompact_line_preimage (Ω : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    IsCompact {t : ℝ | p + t • v ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))} := by
  let I : Set ℝ := {t : ℝ | p + t • v ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))}
  have hcont : Continuous (fun t : ℝ ↦ p + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hclosed : IsClosed I := Ω.isClosed.preimage hcont
  obtain ⟨M, -, hM⟩ := Ω.isCompact.isBounded.exists_pos_norm_le
  have hbdd : Bornology.IsBounded I := by
    refine Metric.isBounded_iff.mpr ⟨2 * (M + ‖p‖), fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    have hn : ∀ t ∈ I, |t| ≤ M + ‖p‖ := fun t ht ↦ by
      have h1 : ‖t • v‖ ≤ ‖p + t • v‖ + ‖p‖ := by
        have := norm_sub_le (p + t • v) p
        simpa [add_sub_cancel_left] using this
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs] at h1
      linarith [hM (p + t • v) ht]
    have htri := abs_sub_le t₁ 0 t₂
    rw [sub_zero, zero_sub, abs_neg] at htri
    rw [Real.dist_eq]
    linarith [hn t₁ ht₁, hn t₂ ht₂]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private lemma orientedLine_param_combo (ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2))) (a b θ : ℝ) :
    (1 - θ) • ℓ.param a + θ • ℓ.param b = ℓ.param ((1 - θ) * a + θ * b) := by
  simp only [ℓ.param_apply, smul_add, smul_smul]
  have h1 : (1 - θ) • ℓ.orthBase + θ • ℓ.orthBase = ℓ.orthBase := by
    rw [← add_smul, sub_add_cancel, one_smul]
  calc
    ((1 - θ) • ℓ.orthBase + ((1 - θ) * a) • (ℓ.dir : EuclideanSpace ℝ (Fin 2))) +
        (θ • ℓ.orthBase + (θ * b) • (ℓ.dir : EuclideanSpace ℝ (Fin 2))) =
        ((1 - θ) • ℓ.orthBase + θ • ℓ.orthBase) +
          ((1 - θ) * a + θ * b) • (ℓ.dir : EuclideanSpace ℝ (Fin 2)) := by rw [add_smul]; abel
    _ = ℓ.orthBase + ((1 - θ) * a + θ * b) • (ℓ.dir : EuclideanSpace ℝ (Fin 2)) := by rw [h1]

private lemma line_inter_convexBody_Icc (Ω : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2)))
    (hemp : (ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    let I : Set ℝ := {t : ℝ | ℓ.param t ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))}
    I = Set.Icc (sInf I) (sSup I) ∧ sInf I ≤ sSup I ∧ IsCompact I := by
  let I : Set ℝ := {t : ℝ | ℓ.param t ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))}
  have hI_eq_def : I = {t : ℝ | ℓ.orthBase + t • (ℓ.dir : EuclideanSpace ℝ (Fin 2)) ∈
      (Ω : Set (EuclideanSpace ℝ (Fin 2)))} := by
    ext t
    simp only [I, Set.mem_ofPred_eq, ℓ.param_apply]
  have hIc : IsCompact I := by
    rw [hI_eq_def]
    exact isCompact_line_preimage Ω ℓ.orthBase (mem_sphere_zero_iff_norm.mp ℓ.dir.2)
  have hIconv : Convex ℝ I := by
    rw [hI_eq_def]
    exact convex_line_preimage Ω ℓ.orthBase (ℓ.dir : EuclideanSpace ℝ (Fin 2))
  obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := hemp
  have hIne : I.Nonempty := ⟨t₀, ht₀⟩
  have hI_eq : I = Set.Icc (sInf I) (sSup I) :=
    eq_Icc_csInf_csSup_of_connected_bdd_closed (hIconv.isConnected hIne)
      hIc.bddBelow hIc.bddAbove hIc.isClosed
  exact ⟨hI_eq, csInf_le_csSup hIne hIc.bddBelow hIc.bddAbove, hIc⟩

/-- The `1`-dimensional Hausdorff measure of any chord `ℓ.carrier ∩ Ω` of a convex body `Ω`
is at most the diameter `Metric.diam Ω`. -/
theorem hausdorffMeasure_real_line_inter_convexBody_le_diam
    (Ω : ConvexBody (EuclideanSpace ℝ (Fin 2))) (ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2))) :
    (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
      (ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
      Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  by_cases hemp : (ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty
  · obtain ⟨hI_eq, hab, _⟩ := line_inter_convexBody_Icc Ω ℓ hemp
    set I : Set ℝ := {t : ℝ | ℓ.param t ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))}
    set a : ℝ := sInf I
    set b : ℝ := sSup I
    have ha_mem : a ∈ I := (congrArg (a ∈ ·) hI_eq).mpr ⟨le_rfl, hab⟩
    have hb_mem : b ∈ I := (congrArg (b ∈ ·) hI_eq).mpr ⟨hab, le_rfl⟩
    have hsub : ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        segment ℝ (ℓ.param a) (ℓ.param b) := by
      intro z ⟨hz_car, htΩ⟩
      rw [OrientedLine.carrier_def] at hz_car
      obtain ⟨t, rfl⟩ := hz_car
      have htIcc : t ∈ Set.Icc a b := hI_eq ▸ htΩ
      rcases eq_or_lt_of_le hab with heq | hab_lt
      · have hteq : t = a := le_antisymm (htIcc.2.trans_eq heq.symm) htIcc.1
        rw [hteq]
        exact left_mem_segment ℝ _ _
      · rw [segment_eq_image]
        let θ : ℝ := (t - a) / (b - a)
        have hden : 0 < b - a := sub_pos.mpr hab_lt
        refine ⟨θ, ⟨div_nonneg (sub_nonneg.mpr htIcc.1) hden.le,
          (div_le_one hden).mpr (by linarith [htIcc.2])⟩, ?_⟩
        dsimp only
        rw [orientedLine_param_combo]
        have h2 : (1 - θ) * a + θ * b = t := by
          dsimp [θ]
          field_simp [hden.ne']
          ring
        rw [h2]
    have hle : (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
        (ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
        (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (segment ℝ (ℓ.param a) (ℓ.param b)) := by
      refine MeasureTheory.measureReal_mono hsub ?_
      rw [MeasureTheory.hausdorffMeasure_segment]
      exact edist_ne_top _ _
    refine hle.trans ?_
    rw [MeasureTheory.measureReal_def, MeasureTheory.hausdorffMeasure_segment, edist_dist,
      ENNReal.toReal_ofReal dist_nonneg]
    exact Metric.dist_le_diam_of_mem Ω.isBounded ha_mem hb_mem
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp, Metric.diam_nonneg]

private lemma line_inter_segment_subsingleton {ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2))}
    {a b : EuclideanSpace ℝ (Fin 2)}
    (hdir : ℓ.dir.1 ≠ ‖b - a‖⁻¹ • (b - a) ∧ ℓ.dir.1 ≠ -(‖b - a‖⁻¹ • (b - a))) :
    (ℓ.carrier ∩ segment ℝ a b).Subsingleton := by
  intro z₁ hz₁ z₂ hz₂
  by_contra hne
  have hab : a ≠ b := by
    rintro rfl
    simp only [segment_same, mem_inter_iff, mem_singleton_iff] at hz₁ hz₂
    exact hne (hz₁.2.trans hz₂.2.symm)
  have hnorm_ab : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
  let w : EuclideanSpace ℝ (Fin 2) := ‖b - a‖⁻¹ • (b - a)
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hnorm_ab]
  obtain ⟨t₁, rfl⟩ := hz₁.1
  obtain ⟨t₂, rfl⟩ := hz₂.1
  have ht_ne : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (by rw [h])
  have hmem_seg₁ := hz₁.2
  have hmem_seg₂ := hz₂.2
  rw [segment_eq_image'] at hmem_seg₁ hmem_seg₂
  obtain ⟨θ₁, -, hθ₁⟩ := hmem_seg₁
  obtain ⟨θ₂, -, hθ₂⟩ := hmem_seg₂
  dsimp only at hθ₁ hθ₂
  have hdiff1 : ℓ.param t₁ - ℓ.param t₂ = (t₁ - t₂) • (ℓ.dir : EuclideanSpace ℝ (Fin 2)) := by
    simp only [ℓ.param_apply]
    rw [sub_smul]
    abel
  have hdiff2 : ℓ.param t₁ - ℓ.param t₂ = (θ₁ - θ₂) • (b - a) := by
    calc
      ℓ.param t₁ - ℓ.param t₂ = (a + θ₁ • (b - a)) - (a + θ₂ • (b - a)) := by rw [hθ₁, hθ₂]
      _ = (θ₁ - θ₂) • (b - a) := by rw [sub_smul]; abel
  have hθ_ne : θ₁ - θ₂ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hdiff2
    have hnorm := congrArg norm hdiff1
    rw [hdiff2, norm_zero, norm_smul, mem_sphere_zero_iff_norm.mp ℓ.dir.2, mul_one,
      Real.norm_eq_abs] at hnorm
    exact ht_ne (abs_eq_zero.mp hnorm.symm)
  have hspan : ((θ₁ - θ₂) * ‖b - a‖) • w ∈ ℝ ∙ (ℓ.dir : EuclideanSpace ℝ (Fin 2)) := by
    have hsm : ((θ₁ - θ₂) * ‖b - a‖) • w = (t₁ - t₂) • (ℓ.dir : EuclideanSpace ℝ (Fin 2)) := by
      calc
        ((θ₁ - θ₂) * ‖b - a‖) • w = (θ₁ - θ₂) • (‖b - a‖ • w) := by rw [mul_smul]
        _ = (θ₁ - θ₂) • (b - a) := by
            simp only [w, smul_smul, mul_inv_cancel₀ hnorm_ab, one_smul]
        _ = (t₁ - t₂) • (ℓ.dir : EuclideanSpace ℝ (Fin 2)) := hdiff2.symm.trans hdiff1
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hmul_ne : (θ₁ - θ₂) * ‖b - a‖ ≠ 0 := mul_ne_zero hθ_ne hnorm_ab
  rcases mem_span_singleton_unit_iff (mem_sphere_zero_iff_norm.mp ℓ.dir.2) hw hmul_ne hspan with
    h | h
  · exact hdir.1 h
  · exact hdir.2 h

/-- For any finite union of closed segments `S`, the discrepancy integrand is bounded a.e. under
`kinematicMeasure`, so its pointwise absolute discrepancy is a.e. bounded by
`buffonDiscrepancy Ω S`. -/
theorem IsFiniteSegmentUnion.ae_discrepancy_le_buffonDiscrepancy
    (Ω : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsFiniteSegmentUnion S) :
    ∀ᵐ ℓ ∂(OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))),
      |((ℓ.carrier ∩ S).ncard : ℝ) -
        (2 * (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real S /
          (Real.pi * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))))) *
          (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
            (ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2))))| ≤
        buffonDiscrepancy Ω S := by
  obtain ⟨F, rfl⟩ := (isFiniteSegmentUnion_def S).mp hS
  let badDirs : Finset (EuclideanSpace ℝ (Fin 2)) :=
    F.image (fun p ↦ ‖p.2 - p.1‖⁻¹ • (p.2 - p.1)) ∪
      F.image (fun p ↦ -(‖p.2 - p.1‖⁻¹ • (p.2 - p.1)))
  have hae_dir : ∀ᵐ ℓ ∂(OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))),
      ∀ v ∈ badDirs, ℓ.dir.1 ≠ v := by
    rw [ae_iff]
    refine measure_mono_null (fun ℓ hℓ ↦ ?_)
      ((MeasureTheory.measure_biUnion_null_iff badDirs.countable_toSet).mpr
        fun v _ ↦ kinematicMeasure_dir_eq_zero v)
    simp only [mem_ofPred_eq, not_forall, not_not] at hℓ
    rcases hℓ with ⟨v, hv, hdir⟩
    exact Set.mem_biUnion hv hdir
  let c : ℝ :=
    (F.card : ℝ) +
      |2 * (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (⋃ p ∈ F, segment ℝ p.1 p.2) /
        (Real.pi * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))))| *
        Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hae_bd : ∀ᵐ ℓ ∂(OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))),
      |((ℓ.carrier ∩ (⋃ p ∈ F, segment ℝ p.1 p.2)).ncard : ℝ) -
        (2 * (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (⋃ p ∈ F, segment ℝ p.1 p.2) /
          (Real.pi * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))))) *
          (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
            (ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2))))| ≤ c := by
    filter_upwards [hae_dir] with ℓ hℓ
    have hncard_le : (ℓ.carrier ∩ (⋃ p ∈ F, segment ℝ p.1 p.2)).ncard ≤ F.card := by
      have heq : ℓ.carrier ∩ (⋃ p ∈ F, segment ℝ p.1 p.2) =
          ⋃ p ∈ F, (ℓ.carrier ∩ segment ℝ p.1 p.2) := by
        ext z
        simp
      rw [heq]
      refine (Finset.set_ncard_biUnion_le F _).trans ?_
      have hterm : ∀ p ∈ F, (ℓ.carrier ∩ segment ℝ p.1 p.2).ncard ≤ 1 := fun p hp ↦ by
        have hsub := line_inter_segment_subsingleton
          ⟨hℓ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)),
           hℓ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))⟩
        exact (Set.ncard_le_one hsub.finite).mpr hsub
      simpa using Finset.sum_le_sum hterm
    have hncard_real :
        ((ℓ.carrier ∩ (⋃ p ∈ F, segment ℝ p.1 p.2)).ncard : ℝ) ≤ F.card := by
      exact_mod_cast hncard_le
    have hdiam := hausdorffMeasure_real_line_inter_convexBody_le_diam Ω ℓ
    have hmul :
        |(2 * (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (⋃ p ∈ F, segment ℝ p.1 p.2) /
            (Real.pi * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))))) *
            (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
              (ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2))))| ≤
          |2 * (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (⋃ p ∈ F, segment ℝ p.1 p.2) /
            (Real.pi * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))))| *
            Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [abs_mul, abs_of_nonneg MeasureTheory.measureReal_nonneg]
      exact mul_le_mul_of_nonneg_left hdiam (abs_nonneg _)
    have htri := abs_sub ((ℓ.carrier ∩ (⋃ p ∈ F, segment ℝ p.1 p.2)).ncard : ℝ)
      ((2 * (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (⋃ p ∈ F, segment ℝ p.1 p.2) /
        (Real.pi * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))))) *
        (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
          (ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    have habs_card :
        |((ℓ.carrier ∩ (⋃ p ∈ F, segment ℝ p.1 p.2)).ncard : ℝ)| =
          ((ℓ.carrier ∩ (⋃ p ∈ F, segment ℝ p.1 p.2)).ncard : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [habs_card] at htri
    linarith
  have hbdd : Filter.IsBoundedUnder (· ≤ ·)
      (ae (OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))))
      (fun ℓ ↦ |((ℓ.carrier ∩ (⋃ p ∈ F, segment ℝ p.1 p.2)).ncard : ℝ) -
        (2 * (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (⋃ p ∈ F, segment ℝ p.1 p.2) /
          (Real.pi * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))))) *
          (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
            (ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2))))|) :=
    ⟨c, hae_bd⟩
  rw [buffonDiscrepancy_def]
  exact ae_le_essSup hbdd

/-! ### 3. Non-supporting shifts and exact generic-line intersection counts -/

private lemma line_inter_frontier_finite_of_nonSupporting
    (Ω : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hΩ : (interior (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) {c : ℝ}
    (hmin : c ≠ sInf ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, ν⟫_ℝ) ''
      (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (hmax : c ≠ sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, ν⟫_ℝ) ''
      (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    (((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ {x | ⟪x, ν⟫_ℝ = c}) ∩
      frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Finite := by
  by_cases hmeet : ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ {x | ⟪x, ν⟫_ℝ = c}).Nonempty
  · obtain ⟨x₀, hx₀_c, hx₀_int⟩ := exists_mem_line_inter_interior Ω hΩ hmeet hmin hmax
    let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x₀ + t • orthVec ν
    let I : Set ℝ := f ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    have hIc : IsCompact I := isCompact_line_preimage Ω x₀ (norm_orthVec hν)
    have hIconv : Convex ℝ I := convex_line_preimage Ω x₀ (orthVec ν)
    have h0_mem : (0 : ℝ) ∈ I := by
      change x₀ + (0 : ℝ) • orthVec ν ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      simpa using interior_subset hx₀_int
    have hI_eq : I = Set.Icc (sInf I) (sSup I) :=
      eq_Icc_csInf_csSup_of_connected_bdd_closed (hIconv.isConnected ⟨0, h0_mem⟩)
        hIc.bddBelow hIc.bddAbove hIc.isClosed
    have hmem_line : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ {x | ⟪x, ν⟫_ℝ = c},
        ∃ t ∈ I, f t = x := by
      intro x ⟨hxΩ, hxc⟩
      have h0 : ⟪x - x₀, ν⟫_ℝ = 0 := by rw [inner_sub_left, hxc, hx₀_c, sub_self]
      have hrepr := eq_inner_smul_add_orth_smul hν (x - x₀)
      rw [h0, zero_smul, zero_add] at hrepr
      refine ⟨⟪x - x₀, orthVec ν⟫_ℝ, ?_, ?_⟩
      · change f ⟪x - x₀, orthVec ν⟫_ℝ ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
        have hfx : f ⟪x - x₀, orthVec ν⟫_ℝ = x := by simp only [f, ← hrepr, add_sub_cancel]
        rwa [hfx]
      · simp only [f, ← hrepr, add_sub_cancel]
    have hsub : (((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ {x | ⟪x, ν⟫_ℝ = c}) ∩
        frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ⊆ {f (sInf I), f (sSup I)} := by
      intro x ⟨⟨hxΩ, hxc⟩, hx_fr⟩
      obtain ⟨t, htI, rfl⟩ := hmem_line x ⟨hxΩ, hxc⟩
      rw [hI_eq] at htI
      have h0_Icc : (0 : ℝ) ∈ Set.Icc (sInf I) (sSup I) := hI_eq ▸ h0_mem
      have hnot_int : f t ∉ interior (Ω : Set (EuclideanSpace ℝ (Fin 2))) := hx_fr.2
      by_cases ht_lt0 : t < 0
      · rcases eq_or_lt_of_le htI.1 with rfl | hlt
        · exact Or.inl rfl
        · exfalso
          let α : ℝ := (t - sInf I) / (0 - sInf I)
          have hden : 0 < 0 - sInf I := by linarith
          have hα0 : 0 < α := div_pos (by linarith) hden
          have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith)
          have hcomb : (1 - α) • f (sInf I) + α • f 0 = f t := by
            simp only [f, zero_smul, add_zero, smul_add, smul_smul]
            have h1 : (1 - α) • x₀ + α • x₀ = x₀ := by
              rw [← add_smul, sub_add_cancel, one_smul]
            have h2 : (1 - α) * sInf I = t := by
              have hne : 0 - sInf I ≠ 0 := hden.ne'
              dsimp [α]; field_simp [hne]; ring
            calc
              ((1 - α) • x₀ + ((1 - α) * sInf I) • orthVec ν) + α • x₀ =
                  ((1 - α) • x₀ + α • x₀) + ((1 - α) * sInf I) • orthVec ν := by abel
              _ = x₀ + t • orthVec ν := by rw [h1, h2]
          have hsInf_mem : f (sInf I) ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
            (congrArg (sInf I ∈ ·) hI_eq).mpr ⟨le_rfl, h0_Icc.1.trans h0_Icc.2⟩
          have hf0 : f 0 = x₀ := by simp [f]
          have h1mα : 0 ≤ 1 - α := by linarith
          have hsum1 : (1 - α) + α = 1 := by ring
          have hint : (1 - α) • f (sInf I) + α • x₀ ∈
              interior (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
            Ω.convex.combo_self_interior_mem_interior hsInf_mem hx₀_int h1mα hα0 hsum1
          rw [hf0] at hcomb
          exact hnot_int (hcomb ▸ hint)
      · push Not at ht_lt0
        rcases eq_or_lt_of_le ht_lt0 with rfl | ht_pos
        · exact absurd hx₀_int (by simpa [f] using hnot_int)
        · rcases eq_or_lt_of_le htI.2 with rfl | hlt
          · exact Or.inr rfl
          · exfalso
            let α : ℝ := (sSup I - t) / (sSup I - 0)
            have hden : 0 < sSup I - 0 := by linarith
            have hα0 : 0 < α := div_pos (by linarith) hden
            have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith)
            have hcomb : α • f 0 + (1 - α) • f (sSup I) = f t := by
              simp only [f, zero_smul, add_zero, smul_add, smul_smul]
              have h1 : α • x₀ + (1 - α) • x₀ = x₀ := by
                rw [← add_smul, add_sub_cancel, one_smul]
              have h2 : (1 - α) * sSup I = t := by
                have hne : sSup I - 0 ≠ 0 := hden.ne'
                dsimp [α]; field_simp [hne]; ring
              calc
                α • x₀ + ((1 - α) • x₀ + ((1 - α) * sSup I) • orthVec ν) =
                    (α • x₀ + (1 - α) • x₀) + ((1 - α) * sSup I) • orthVec ν := by abel
                _ = x₀ + t • orthVec ν := by rw [h1, h2]
            have hsSup_mem : f (sSup I) ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
              (congrArg (sSup I ∈ ·) hI_eq).mpr ⟨h0_Icc.1.trans h0_Icc.2, le_rfl⟩
            have hf0 : f 0 = x₀ := by simp [f]
            have h1mα : 0 ≤ 1 - α := by linarith
            have hsum2 : α + (1 - α) = 1 := by ring
            have hint : α • x₀ + (1 - α) • f (sSup I) ∈
                interior (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
              Ω.convex.combo_interior_self_mem_interior hx₀_int hsSup_mem hα0 h1mα hsum2
            rw [hf0] at hcomb
            exact hnot_int (hcomb ▸ hint)
    exact (Set.toFinite ({f (sInf I), f (sSup I)} : Set (EuclideanSpace ℝ (Fin 2)))).subset hsub
  · rw [Set.not_nonempty_iff_eq_empty] at hmeet
    simp [hmeet]

/-- Shift vectors `u : Fin n → ℝ` for which no line of any shifted family `shiftedLineFamily`
coincides with either supporting line of `Ω` orthogonal to `dirVec n k`. -/
def nonSupportingShifts (Ω : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) (ε : ℝ) :
    Set (Fin n → ℝ) :=
  {u : Fin n → ℝ |
    ∀ k : Fin n, ∀ q : ℤ,
      ε * ((q : ℝ) + Int.fract (u k)) ≠
          sInf ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, dirVec n k⟫_ℝ) '' Ω) ∧
        ε * ((q : ℝ) + Int.fract (u k)) ≠
          sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, dirVec n k⟫_ℝ) '' Ω)}

/-- `nonSupportingShifts Ω n ε` is measurable and has full `uniformShiftMeasure n`-probability
for any `ε > 0`. -/
theorem measurableSet_and_prob_nonSupportingShifts
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    MeasurableSet (nonSupportingShifts Ω n ε) ∧
      (uniformShiftMeasure n).real (nonSupportingShifts Ω n ε) = 1 := by
  let projMinVal : Fin n → ℝ := fun k ↦
    sInf ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, dirVec n k⟫_ℝ) '' Ω)
  let projMaxVal : Fin n → ℝ := fun k ↦
    sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, dirVec n k⟫_ℝ) '' Ω)
  let badVal : Fin n → Set ℝ := fun k ↦
    ⋃ q : ℤ, {projMinVal k / ε - (q : ℝ), projMaxVal k / ε - (q : ℝ)}
  have hbad_count : ∀ k : Fin n, (badVal k).Countable := fun k ↦
    Set.countable_iUnion fun _ ↦ (Set.toFinite _).countable
  have hbad_meas : ∀ k : Fin n, MeasurableSet (badVal k) := fun k ↦
    (hbad_count k).measurableSet
  have hbad_zero : ∀ k : Fin n,
      (TauCeti.Probability.uniformMeasure 0 1) (badVal k) = 0 := fun k ↦ by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hvol : volume (badVal k ∩ Set.Ioc (0 : ℝ) 1) = 0 :=
      measure_mono_null Set.inter_subset_left ((hbad_count k).measure_zero volume)
    rw [hvol, mul_zero]
  let badSet : Set (Fin n → ℝ) := ⋃ k : Fin n, (fun u : Fin n → ℝ ↦ u k) ⁻¹' badVal k
  have hbadSet_meas : MeasurableSet badSet :=
    MeasurableSet.iUnion fun k ↦ (hbad_meas k).preimage (measurable_pi_apply k)
  have hbadSet_zero : uniformShiftMeasure n badSet = 0 := by
    refine measure_iUnion_null fun k ↦ ?_
    have mp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) k
    rw [uniformShiftMeasure_def, ← Measure.map_apply (measurable_pi_apply k) (hbad_meas k),
      mp.map_eq]
    exact hbad_zero k
  let good : Set (Fin n → ℝ) :=
    {u : Fin n → ℝ | ∀ k : Fin n, u k ∈ Set.Ico (0 : ℝ) 1} ∩ badSetᶜ
  have hgood_eq : good =
      (⋂ k : Fin n, (fun u : Fin n → ℝ ↦ u k) ⁻¹' Set.Ico (0 : ℝ) 1) ∩ badSetᶜ := by
    ext u
    simp [good]
  have hgood_meas : MeasurableSet good := by
    rw [hgood_eq]
    exact (MeasurableSet.iInter fun k ↦
      (measurableSet_Ico : MeasurableSet (Set.Ico (0 : ℝ) 1)).preimage
        (measurable_pi_apply k)).inter hbadSet_meas.compl
  have hgood_sub : good ⊆ nonSupportingShifts Ω n ε := by
    rintro u ⟨hIco, hnbad⟩ k q
    have hu_eq : Int.fract (u k) = u k := Int.fract_eq_self.mpr (hIco k)
    have hnot : u k ∉ badVal k := fun hk ↦ hnbad (Set.mem_iUnion.mpr ⟨k, hk⟩)
    rw [hu_eq]
    constructor <;> intro heq <;> apply hnot <;> refine Set.mem_iUnion.mpr ⟨q, ?_⟩
    · rw [Set.mem_insert_iff]
      left
      have hdiv : (q : ℝ) + u k = projMinVal k / ε := (eq_div_iff hε.ne').mpr (by linarith [heq])
      linarith
    · rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      right
      have hdiv : (q : ℝ) + u k = projMaxVal k / ε := (eq_div_iff hε.ne').mpr (by linarith [heq])
      linarith
  have hnon_eq : nonSupportingShifts Ω n ε =
      ⋂ k : Fin n, ⋂ q : ℤ,
        ((fun u : Fin n → ℝ ↦ ε * ((q : ℝ) + Int.fract (u k))) ⁻¹' {projMinVal k}ᶜ) ∩
        ((fun u : Fin n → ℝ ↦ ε * ((q : ℝ) + Int.fract (u k))) ⁻¹' {projMaxVal k}ᶜ) := by
    ext u
    simp [nonSupportingShifts, projMinVal, projMaxVal]
  have hnon_meas : MeasurableSet (nonSupportingShifts Ω n ε) := by
    rw [hnon_eq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun q ↦ ?_
    have hm : Measurable fun u : Fin n → ℝ ↦ ε * ((q : ℝ) + Int.fract (u k)) :=
      measurable_const.mul (measurable_const.add (measurable_pi_apply k).fract)
    exact (hm (MeasurableSet.singleton _).compl).inter (hm (MeasurableSet.singleton _).compl)
  have hgood_prob : (uniformShiftMeasure n).real good = 1 := by
    have hae_Ico := ae_mem_Ico_uniformShiftMeasure n
    have hae_nbad : ∀ᵐ u ∂(uniformShiftMeasure n), u ∈ badSetᶜ := by
      rw [ae_iff]
      have heq : {u : Fin n → ℝ | ¬ u ∈ badSetᶜ} = badSet := by ext u; simp
      rw [heq]
      exact hbadSet_zero
    have hae_good : ∀ᵐ u ∂(uniformShiftMeasure n), u ∈ good := hae_Ico.and hae_nbad
    have hcompl_zero : (uniformShiftMeasure n).real goodᶜ = 0 := by
      rw [MeasureTheory.measureReal_def]
      have h0 : uniformShiftMeasure n goodᶜ = 0 := ae_iff.mp hae_good
      rw [h0, ENNReal.toReal_zero]
    have hsub := MeasureTheory.probReal_compl_eq_one_sub (μ := uniformShiftMeasure n) hgood_meas
    linarith
  have hnon_prob : (uniformShiftMeasure n).real (nonSupportingShifts Ω n ε) = 1 := by
    have hle : (uniformShiftMeasure n).real (nonSupportingShifts Ω n ε) ≤ 1 := by
      have hsub := MeasureTheory.measureReal_mono (μ := uniformShiftMeasure n)
        (Set.subset_univ (nonSupportingShifts Ω n ε))
      rwa [MeasureTheory.probReal_univ] at hsub
    exact le_antisymm hle (hgood_prob ▸ MeasureTheory.measureReal_mono hgood_sub)
  exact ⟨hnon_meas, hnon_prob⟩

private lemma finite_steinhausSet_inter_frontier (Ω : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hΩ : (interior (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {u : Fin n → ℝ} (hu : u ∈ nonSupportingShifts (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε) :
    (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u ∩
      frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Finite := by
  obtain ⟨M, -, hM⟩ := Ω.isCompact.isBounded.exists_pos_norm_le
  have hunion : steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u ∩
        frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      ⋃ k : Fin n, ⋃ q ∈ lineIndexBound M ε,
        (((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩
            {x | ⟪x, dirVec n k⟫_ℝ = ε * ((q : ℝ) + Int.fract (u k))}) ∩
          frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    intro x ⟨hxS, hx_fr⟩
    rw [mem_steinhausSet_iff] at hxS
    rcases hxS with ⟨hxΩ, k, hxk⟩
    rw [mem_shiftedLineFamily_iff] at hxk
    rcases hxk with ⟨q, hxq⟩
    have hf : (⌊u k⌋ : ℝ) + Int.fract (u k) = u k := Int.floor_add_fract (u k)
    let q' : ℤ := q + ⌊u k⌋
    have hxq' : ⟪x, dirVec n k⟫_ℝ = ε * ((q' : ℝ) + Int.fract (u k)) := by
      rw [hxq]; push_cast [q']; rw [add_assoc, hf]
    have hle : |⟪x, dirVec n k⟫_ℝ| ≤ M :=
      (abs_real_inner_le_norm x (dirVec n k)).trans (by simpa [norm_dirVec] using hM x hxΩ)
    have hq'_mem : q' ∈ lineIndexBound M ε := by
      have h1 : -M ≤ ε * ((q' : ℝ) + Int.fract (u k)) := (abs_le.mp hle).1.trans_eq hxq'
      have h2 : ε * ((q' : ℝ) + Int.fract (u k)) ≤ M := hxq'.symm.trans_le (abs_le.mp hle).2
      have hq1 : -M / ε - 1 ≤ (q' : ℝ) := by
        have hdiv : -M / ε ≤ (q' : ℝ) + Int.fract (u k) := by rw [div_le_iff₀ hε]; linarith
        linarith [(Int.fract_lt_one (u k)).le]
      have hq2 : (q' : ℝ) ≤ M / ε := by
        have hdiv : (q' : ℝ) + Int.fract (u k) ≤ M / ε := by rw [le_div_iff₀ hε]; linarith
        linarith [Int.fract_nonneg (u k)]
      rw [lineIndexBound_def, Finset.mem_Icc]
      exact ⟨Int.cast_le.mp ((Int.floor_le (-M / ε - 1)).trans hq1),
        Int.cast_le.mp (hq2.trans (Int.le_ceil (M / ε)))⟩
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨q', hq'_mem, ⟨hxΩ, hxq'⟩, hx_fr⟩⟩
  refine Set.Finite.subset ?_ hunion
  refine Set.finite_iUnion fun k ↦ (lineIndexBound M ε).finite_toSet.biUnion' fun q _ ↦ ?_
  exact line_inter_frontier_finite_of_nonSupporting Ω hΩ (norm_dirVec n k)
    (hu k q).1 (hu k q).2

private lemma line_inter_convexBody_eq_segment (Ω : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2)))
    (hmeet : (ℓ.carrier ∩ interior (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    ∃ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ∃ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ∃ a b : ℝ, a < b ∧ x = ℓ.param a ∧ y = ℓ.param b ∧
        x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
        y ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2))) = segment ℝ x y ∧
        (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
          (ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) = b - a ∧
        y - x = (b - a) • (ℓ.dir : EuclideanSpace ℝ (Fin 2)) := by
  let I : Set ℝ := {t : ℝ | ℓ.param t ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))}
  have hcont : Continuous ℓ.param := by
    have hfun : ℓ.param = fun t : ℝ ↦
        ℓ.orthBase + t • (ℓ.dir : EuclideanSpace ℝ (Fin 2)) := funext fun t ↦ ℓ.param_apply t
    rw [hfun]
    exact continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨z₀, hz₀_car, hz₀_int⟩ := hmeet
  obtain ⟨hI_eq, _, hIc⟩ := line_inter_convexBody_Icc Ω ℓ ⟨z₀, hz₀_car, interior_subset hz₀_int⟩
  obtain ⟨t₀, rfl⟩ := hz₀_car
  have ht₀_nhds : I ∈ 𝓝 t₀ :=
    Filter.mem_of_superset (hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hz₀_int))
      fun _ ht ↦ interior_subset (s := (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ht
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp ht₀_nhds
  set a : ℝ := sInf I
  set b : ℝ := sSup I
  have ha_lt : a < t₀ := by
    have hmem : t₀ - δ / 2 ∈ I := hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
        abs_of_pos (half_pos hδ_pos)]
      linarith)
    have hle : a ≤ t₀ - δ / 2 := csInf_le hIc.bddBelow hmem
    linarith
  have hb_gt : t₀ < b := by
    have hmem : t₀ + δ / 2 ∈ I := hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
      linarith)
    have hle : t₀ + δ / 2 ≤ b := le_csSup hIc.bddAbove hmem
    linarith
  have hab : a < b := ha_lt.trans hb_gt
  have ha_mem : a ∈ I := (congrArg (a ∈ ·) hI_eq).mpr ⟨le_rfl, hab.le⟩
  have hb_mem : b ∈ I := (congrArg (b ∈ ·) hI_eq).mpr ⟨hab.le, le_rfl⟩
  have hfr_a : ℓ.param a ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨subset_closure ha_mem, fun hint ↦ ?_⟩
    have hnhds : I ∈ 𝓝 a :=
      Filter.mem_of_superset (hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint))
        fun _ ht ↦ interior_subset (s := (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ht
    obtain ⟨δ', hδ', hsub'⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem' : a - δ' / 2 ∈ I := hsub' (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ')]
      linarith)
    linarith [csInf_le hIc.bddBelow hmem']
  have hfr_b : ℓ.param b ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨subset_closure hb_mem, fun hint ↦ ?_⟩
    have hnhds : I ∈ 𝓝 b :=
      Filter.mem_of_superset (hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint))
        fun _ ht ↦ interior_subset (s := (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ht
    obtain ⟨δ', hδ', hsub'⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem' : b + δ' / 2 ∈ I := hsub' (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ')]
      linarith)
    linarith [le_csSup hIc.bddAbove hmem']
  have hseg : ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2))) =
      segment ℝ (ℓ.param a) (ℓ.param b) := by
    ext z
    simp only [mem_inter_iff, OrientedLine.carrier_def, mem_range, segment_eq_image]
    constructor
    · rintro ⟨⟨t, rfl⟩, htΩ⟩
      have htIcc : t ∈ Set.Icc a b := hI_eq ▸ htΩ
      let θ : ℝ := (t - a) / (b - a)
      have hden : 0 < b - a := sub_pos.mpr hab
      refine ⟨θ, ⟨div_nonneg (sub_nonneg.mpr htIcc.1) hden.le,
        (div_le_one hden).mpr (by linarith [htIcc.2])⟩, ?_⟩
      dsimp only
      rw [orientedLine_param_combo]
      have h2 : (1 - θ) * a + θ * b = t := by dsimp [θ]; field_simp [hden.ne']; ring
      rw [h2]
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨⟨(1 - θ) * a + θ * b, (orientedLine_param_combo ℓ a b θ).symm⟩, ?_⟩
      exact Ω.convex ha_mem hb_mem (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)
  have hlen : (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
      (ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) = b - a := by
    rw [hseg, MeasureTheory.measureReal_def, MeasureTheory.hausdorffMeasure_segment, edist_dist,
      ENNReal.toReal_ofReal dist_nonneg, dist_eq_norm, ℓ.param_apply, ℓ.param_apply]
    have hsub : (ℓ.orthBase + a • (ℓ.dir : EuclideanSpace ℝ (Fin 2))) -
        (ℓ.orthBase + b • (ℓ.dir : EuclideanSpace ℝ (Fin 2))) =
        (a - b) • (ℓ.dir : EuclideanSpace ℝ (Fin 2)) := by
      rw [sub_smul]; abel
    rw [hsub, norm_smul, mem_sphere_zero_iff_norm.mp ℓ.dir.2, mul_one, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hab)]
    ring
  have hvec : ℓ.param b - ℓ.param a = (b - a) • (ℓ.dir : EuclideanSpace ℝ (Fin 2)) := by
    simp only [ℓ.param_apply]
    rw [sub_smul]
    abel
  exact ⟨ℓ.param a, hfr_a, ℓ.param b, hfr_b, a, b, hab, rfl, rfl, ha_mem, hb_mem, hseg,
    hlen, hvec⟩

private lemma ncard_inter_steinhausSet_eq_sum (Ω : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    {n : ℕ} {ε : ℝ} (hε : 0 < ε) {u : Fin n → ℝ}
    {ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2))} {a b : ℝ} (hab : a < b)
    (hx_fr : ℓ.param a ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hy_fr : ℓ.param b ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hseg : ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2))) =
      segment ℝ (ℓ.param a) (ℓ.param b))
    (hdir : ∀ k : Fin n, ⟪(ℓ.dir : EuclideanSpace ℝ (Fin 2)), dirVec n k⟫_ℝ ≠ 0)
    (hfr : ∀ p ∈ steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u ∩
      frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))), p ∉ ℓ.carrier)
    (hpair : ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ →
      ∀ p ∈ ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ shiftedLineFamily n ε (u k₁) k₁) ∩
        ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ shiftedLineFamily n ε (u k₂) k₂),
        p ∉ ℓ.carrier) :
    (ℓ.carrier ∩ steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u).ncard =
      ∑ k : Fin n, intersectionCount n ε (u k) k (ℓ.param a) (ℓ.param b) := by
  let x := ℓ.param a
  let y := ℓ.param b
  let piece : Fin n → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
    ℓ.carrier ∩ ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ shiftedLineFamily n ε (u k) k)
  have hdecomp : ℓ.carrier ∩ steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u =
      ⋃ k : Fin n, piece k := by
    ext z
    simp [piece, mem_steinhausSet_iff]
  have hpiece_eq : ∀ k : Fin n,
      (piece k).ncard = intersectionCount n ε (u k) k x y ∧ (piece k).Finite := by
    intro k
    let c : ℝ := ⟪(ℓ.dir : EuclideanSpace ℝ (Fin 2)), dirVec n k⟫_ℝ
    have hc : c ≠ 0 := hdir k
    let α₀ : ℝ := ⟪ℓ.orthBase, dirVec n k⟫_ℝ
    have hparam_inner : ∀ t : ℝ, ⟪ℓ.param t, dirVec n k⟫_ℝ = α₀ + t * c := fun t ↦ by
      rw [ℓ.param_apply, inner_add_left, real_inner_smul_left]
    have hx_not : x ∉ shiftedLineFamily n ε (u k) k := by
      intro hxL
      have hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
        have hmem : x ∈ segment ℝ x y := left_mem_segment ℝ x y
        rw [← hseg] at hmem
        exact hmem.2
      exact hfr x ⟨mem_steinhausSet_iff.mpr ⟨hxΩ, k, hxL⟩, hx_fr⟩ (ℓ.param_mem_carrier a)
    have hy_not : y ∉ shiftedLineFamily n ε (u k) k := by
      intro hyL
      have hyΩ : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
        have hmem : y ∈ segment ℝ x y := right_mem_segment ℝ x y
        rw [← hseg] at hmem
        exact hmem.2
      exact hfr y ⟨mem_steinhausSet_iff.mpr ⟨hyΩ, k, hyL⟩, hy_fr⟩ (ℓ.param_mem_carrier b)
    have hneq_end : ∀ q : ℤ,
        ε * ((q : ℝ) + u k) ≠ projMin n k x y ∧ ε * ((q : ℝ) + u k) ≠ projMax n k x y := by
      intro q
      rw [projMin_def, projMax_def]
      constructor
      · intro h
        rcases min_cases ⟪x, dirVec n k⟫_ℝ ⟪y, dirVec n k⟫_ℝ with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · exact hx_not (mem_shiftedLineFamily_iff.mpr ⟨q, by linarith⟩)
        · exact hy_not (mem_shiftedLineFamily_iff.mpr ⟨q, by linarith⟩)
      · intro h
        rcases max_cases ⟪x, dirVec n k⟫_ℝ ⟪y, dirVec n k⟫_ℝ with ⟨hmax, _⟩ | ⟨hmax, _⟩
        · exact hx_not (mem_shiftedLineFamily_iff.mpr ⟨q, by linarith⟩)
        · exact hy_not (mem_shiftedLineFamily_iff.mpr ⟨q, by linarith⟩)
    let B : Set ℤ :=
      {q : ℤ | ε * ((q : ℝ) + u k) ∈ Set.Ico (projMin n k x y) (projMax n k x y)}
    have hB_fin : B.Finite := by
      let M₁ : ℤ := ⌊projMin n k x y / ε - u k⌋
      let M₂ : ℤ := ⌈projMax n k x y / ε - u k⌉
      refine (Finset.Icc M₁ M₂).finite_toSet.subset fun q hq ↦ ?_
      rw [Finset.coe_Icc, Set.mem_Icc]
      have h1 : projMin n k x y / ε - u k ≤ (q : ℝ) := by
        have := (div_le_iff₀ hε).mpr (by linarith [hq.1] : projMin n k x y ≤ ((q : ℝ) + u k) * ε)
        linarith
      have h2 : (q : ℝ) ≤ projMax n k x y / ε - u k := by
        have := (le_div_iff₀ hε).mpr (by linarith [hq.2] : ((q : ℝ) + u k) * ε ≤ projMax n k x y)
        linarith
      exact ⟨Int.cast_le.mp ((Int.floor_le _).trans h1),
        Int.cast_le.mp (h2.trans (Int.le_ceil _))⟩
    have hseg_param : ∀ t : ℝ, ℓ.param t ∈ segment ℝ x y ↔ t ∈ Set.Icc a b := by
      intro t
      rw [← hseg, mem_inter_iff]
      refine ⟨fun ⟨_, htΩ⟩ ↦ ?_, fun ht ↦ ⟨ℓ.param_mem_carrier t, ?_⟩⟩
      · have hmem : ℓ.param t ∈ segment ℝ x y := hseg ▸ ⟨ℓ.param_mem_carrier t, htΩ⟩
        rw [segment_eq_image] at hmem
        obtain ⟨θ, hθ, hpeq⟩ := hmem
        dsimp only at hpeq
        rw [orientedLine_param_combo] at hpeq
        have hteq := ℓ.param_injective hpeq.symm
        rw [hteq]
        exact ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩
      · let θ : ℝ := (t - a) / (b - a)
        have hden : 0 < b - a := sub_pos.mpr hab
        have hmem : ℓ.param t ∈ segment ℝ x y := by
          rw [segment_eq_image]
          refine ⟨θ, ⟨div_nonneg (sub_nonneg.mpr ht.1) hden.le,
            (div_le_one hden).mpr (by linarith [ht.2])⟩, ?_⟩
          dsimp only
          rw [orientedLine_param_combo]
          have h2 : (1 - θ) * a + θ * b = t := by dsimp [θ]; field_simp [hden.ne']; ring
          rw [h2]
        exact (hseg ▸ hmem).2
    let φ : ℤ → EuclideanSpace ℝ (Fin 2) := fun q ↦ ℓ.param ((ε * ((q : ℝ) + u k) - α₀) / c)
    have hbij : Set.BijOn φ B (piece k) := by
      refine ⟨fun q hq ↦ ?_, fun q₁ _ q₂ _ hqeq ↦ ?_, fun z hz ↦ ?_⟩
      · have hmin_lt : projMin n k x y < ε * ((q : ℝ) + u k) :=
          lt_of_le_of_ne hq.1 (hneq_end q).1.symm
        have hmax_gt : ε * ((q : ℝ) + u k) < projMax n k x y := hq.2
        let t : ℝ := (ε * ((q : ℝ) + u k) - α₀) / c
        have ht_inner : ⟪ℓ.param t, dirVec n k⟫_ℝ = ε * ((q : ℝ) + u k) := by
          rw [hparam_inner]
          dsimp [t]
          field_simp [hc]
          ring
        have ht_Icc : t ∈ Set.Icc a b := by
          rw [projMin_def] at hmin_lt
          rw [projMax_def] at hmax_gt
          have h1a : ⟪x, dirVec n k⟫_ℝ = α₀ + a * c := hparam_inner a
          have h1b : ⟪y, dirVec n k⟫_ℝ = α₀ + b * c := hparam_inner b
          have h1t : ⟪ℓ.param t, dirVec n k⟫_ℝ = α₀ + t * c := hparam_inner t
          rw [h1a, h1b] at hmin_lt hmax_gt
          rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
          · have h1 : α₀ + b * c < α₀ + t * c := by
              have hlt : min (α₀ + a * c) (α₀ + b * c) = α₀ + b * c :=
                min_eq_right (by nlinarith)
              linarith [ht_inner, h1t]
            have h2 : α₀ + t * c < α₀ + a * c := by
              have hmax : max (α₀ + a * c) (α₀ + b * c) = α₀ + a * c :=
                max_eq_left (by nlinarith)
              linarith [ht_inner, h1t]
            exact ⟨by nlinarith, by nlinarith⟩
          · have h1 : α₀ + a * c < α₀ + t * c := by
              have hlt : min (α₀ + a * c) (α₀ + b * c) = α₀ + a * c :=
                min_eq_left (by nlinarith)
              linarith [ht_inner, h1t]
            have h2 : α₀ + t * c < α₀ + b * c := by
              have hmax : max (α₀ + a * c) (α₀ + b * c) = α₀ + b * c :=
                max_eq_right (by nlinarith)
              linarith [ht_inner, h1t]
            exact ⟨by nlinarith, by nlinarith⟩
        have hmem_seg : ℓ.param t ∈ ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
          hseg.symm ▸ (hseg_param t).mpr ht_Icc
        exact ⟨hmem_seg.1, hmem_seg.2, mem_shiftedLineFamily_iff.mpr ⟨q, ht_inner⟩⟩
      · have hteq := ℓ.param_injective hqeq
        have hinner : ε * ((q₁ : ℝ) + u k) = ε * ((q₂ : ℝ) + u k) := by
          have h1 := congrArg (fun t ↦ α₀ + t * c) hteq
          have h2 : ∀ q : ℤ, α₀ + ((ε * ((q : ℝ) + u k) - α₀) / c) * c =
              ε * ((q : ℝ) + u k) := fun q ↦ by
            field_simp [hc]
            ring
          linarith [h2 q₁, h2 q₂]
        have hq_real : (q₁ : ℝ) = (q₂ : ℝ) := by
          have := mul_right_injective₀ hε.ne' hinner
          linarith
        exact_mod_cast hq_real
      · rcases hz with ⟨hz_car, hzΩ, hzL⟩
        obtain ⟨t, hzteq⟩ := hz_car
        have htIcc : t ∈ Set.Icc a b :=
          (hseg_param t).mp (hseg ▸ ⟨hzteq ▸ ℓ.param_mem_carrier t, hzteq.symm ▸ hzΩ⟩)
        obtain ⟨q, hq⟩ := mem_shiftedLineFamily_iff.mp hzL
        have hinner : α₀ + t * c = ε * ((q : ℝ) + u k) := by
          rw [← hparam_inner t, hzteq, hq]
        have hmin_le : projMin n k x y ≤ ε * ((q : ℝ) + u k) := by
          rw [projMin_def, ← hinner, hparam_inner a, hparam_inner b]
          rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
          · exact min_le_of_right_le (by nlinarith [htIcc.2])
          · exact min_le_of_left_le (by nlinarith [htIcc.1])
        have hle_max : ε * ((q : ℝ) + u k) ≤ projMax n k x y := by
          rw [projMax_def, ← hinner, hparam_inner a, hparam_inner b]
          rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
          · exact le_max_of_le_left (by nlinarith [htIcc.1])
          · exact le_max_of_le_right (by nlinarith [htIcc.2])
        have hlt_max : ε * ((q : ℝ) + u k) < projMax n k x y :=
          lt_of_le_of_ne hle_max (hneq_end q).2
        refine ⟨q, ⟨hmin_le, hlt_max⟩, ?_⟩
        dsimp only [φ]
        have hteq : (α₀ + t * c - α₀) / c = t := by field_simp [hc]; ring
        rw [← hinner, hteq, hzteq]
    have hfin : (piece k).Finite := hB_fin.image φ |>.subset fun z hz ↦ by
      obtain ⟨q, hq, rfl⟩ := hbij.surjOn hz
      exact ⟨q, hq, rfl⟩
    rw [intersectionCount_def]
    exact ⟨(Set.ncard_congr (fun q _ ↦ φ q) (fun q hq ↦ hbij.mapsTo hq)
      (fun q₁ q₂ hq₁ hq₂ h ↦ hbij.injOn hq₁ hq₂ h)
      (fun z hz ↦ by obtain ⟨q, hq, hqz⟩ := hbij.surjOn hz; exact ⟨q, hq, hqz⟩)).symm, hfin⟩
  have hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (piece k₁) (piece k₂) := by
    intro k₁ k₂ hk
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    exact hpair k₁ k₂ hk p ⟨hp₁.2, hp₂.2⟩ hp₁.1
  rw [hdecomp, Set.ncard_iUnion_of_finite (fun k ↦ (hpiece_eq k).2) hdisj,
    finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun k _ ↦ (hpiece_eq k).1

/-- For any non-supporting shift `u ∈ nonSupportingShifts Ω n ε`, for `kinematicMeasure`-a.e. line
`ℓ`, either `ℓ.carrier ∩ Ω = ∅` or `ℓ.carrier ∩ Ω = segment ℝ x y` with exact intersection count
`(ℓ.carrier ∩ steinhausSet Ω n ε u).ncard = ∑ k : Fin n, intersectionCount n ε (u k) k x y`. -/
theorem ae_generic_line_discrepancy (Ω : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hΩ : (interior (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {u : Fin n → ℝ} (hu_non : u ∈ nonSupportingShifts (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε) :
    ∀ᵐ ℓ ∂(OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))),
      ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2))) = ∅ ∨
        ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ∃ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), ∃ a b : ℝ,
            a < b ∧ ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2))) = segment ℝ x y ∧
            (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
              (ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) = b - a ∧
            y - x = (b - a) • (ℓ.dir : EuclideanSpace ℝ (Fin 2)) ∧
            (ℓ.carrier ∩ steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u).ncard =
              ∑ k : Fin n, intersectionCount n ε (u k) k x y := by
  have hae_supp : ∀ᵐ ℓ ∂(OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))),
      ¬((ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
        ℓ.carrier ∩ interior (Ω : Set (EuclideanSpace ℝ (Fin 2))) = ∅) := by
    rw [ae_iff]
    simpa [not_not] using kinematicMeasure_supporting_eq_zero Ω hΩ
  have hae_dir : ∀ᵐ ℓ ∂(OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))),
      ∀ k : Fin n, ⟪(ℓ.dir : EuclideanSpace ℝ (Fin 2)), dirVec n k⟫_ℝ ≠ 0 := by
    let badDirs : Finset (EuclideanSpace ℝ (Fin 2)) :=
      Finset.univ.image (fun k : Fin n ↦ orthVec (dirVec n k)) ∪
        Finset.univ.image (fun k : Fin n ↦ -orthVec (dirVec n k))
    have hae_bd : ∀ᵐ ℓ ∂(OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))),
        ∀ v ∈ badDirs, ℓ.dir.1 ≠ v := by
      rw [ae_iff]
      refine measure_mono_null (fun ℓ hℓ ↦ ?_)
        ((MeasureTheory.measure_biUnion_null_iff badDirs.countable_toSet).mpr
          fun v _ ↦ kinematicMeasure_dir_eq_zero v)
      simp only [mem_ofPred_eq, not_forall, not_not] at hℓ
      rcases hℓ with ⟨v, hv, hdir⟩
      exact Set.mem_biUnion hv hdir
    filter_upwards [hae_bd] with ℓ hℓ k h0
    have hcases := orth_eq_or_neg_of_inner_eq_zero (mem_sphere_zero_iff_norm.mp ℓ.dir.2)
      (norm_dirVec n k) h0
    rcases hcases with h | h
    · exact hℓ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))) h
    · exact hℓ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))) h
  have hfr_fin :
      (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u ∩
        frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Finite :=
    finite_steinhausSet_inter_frontier Ω hΩ hε hu_non
  have hae_fr : ∀ᵐ ℓ ∂(OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))),
      ∀ p ∈ steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u ∩
        frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))), p ∉ ℓ.carrier := by
    rw [ae_iff]
    refine measure_mono_null (fun ℓ hℓ ↦ ?_)
      ((MeasureTheory.measure_biUnion_null_iff hfr_fin.countable).mpr
        fun p _ ↦ kinematicMeasure_hit_singleton_eq_zero p)
    simp only [mem_ofPred_eq, not_forall, not_not] at hℓ
    rcases hℓ with ⟨p, hp, hcar⟩
    exact Set.mem_biUnion hp hcar
  let pairSet : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ (k₁ : Fin n), ⋃ (k₂ : Fin n), ⋃ (_ : k₁ ≠ k₂),
      ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ shiftedLineFamily n ε (u k₁) k₁) ∩
        ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ shiftedLineFamily n ε (u k₂) k₂)
  have hpair_fin : pairSet.Finite := by
    refine Set.finite_iUnion fun k₁ ↦ Set.finite_iUnion fun k₂ ↦ Set.finite_iUnion fun hk ↦ ?_
    exact finite_inter_shiftedLineFamily_of_ne Ω.isCompact hε (u k₁) (u k₂) hk
  have hae_pair : ∀ᵐ ℓ ∂(OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))),
      ∀ p ∈ pairSet, p ∉ ℓ.carrier := by
    rw [ae_iff]
    refine measure_mono_null (fun ℓ hℓ ↦ ?_)
      ((MeasureTheory.measure_biUnion_null_iff hpair_fin.countable).mpr
        fun p _ ↦ kinematicMeasure_hit_singleton_eq_zero p)
    simp only [mem_ofPred_eq, not_forall, not_not] at hℓ
    rcases hℓ with ⟨p, hp, hcar⟩
    exact Set.mem_biUnion hp hcar
  filter_upwards [hae_supp, hae_dir, hae_fr, hae_pair] with ℓ hsupp hdir hfr hpair
  by_cases hmeet : (ℓ.carrier ∩ interior (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty
  · right
    obtain ⟨x, hx_fr, y, hy_fr, a, b, hab, rfl, rfl, hxΩ, hyΩ, hseg, hlen, hvec⟩ :=
      line_inter_convexBody_eq_segment Ω ℓ hmeet
    have hncard := ncard_inter_steinhausSet_eq_sum Ω hε hab hx_fr hy_fr hseg hdir hfr
      fun k₁ k₂ hk p hp ↦ hpair p (Set.mem_iUnion.mpr ⟨k₁, Set.mem_iUnion.mpr
        ⟨k₂, Set.mem_iUnion.mpr ⟨hk, hp⟩⟩⟩)
    exact ⟨ℓ.param a, hxΩ, ℓ.param b, hyΩ, a, b, hab, hseg, hlen, hvec, hncard⟩
  · left
    rw [Set.not_nonempty_iff_eq_empty] at hmeet
    by_contra hemp
    exact hsupp ⟨Set.nonempty_iff_ne_empty.mpr hemp, hmeet⟩

end Papers.arxiv_2605_10096
