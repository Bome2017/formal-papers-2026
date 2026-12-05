module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2603_11092.NegativeRefraction.EllipsoidMeasure
public import Papers.arxiv_2603_11092.NegativeRefraction.HyperboloidMeasure
public import Papers.arxiv_2603_11092.NegativeRefraction.MongeAmpereInequality

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# End-to-End Monge–Ampère Inequality for Weak Solutions and Literal Counterexamples

Applies the local Monge–Ampère inequality and chart-to-refractor normal identification from
`MongeAmpereInequality` together with the inverse function theorem and dual singular-set nullity
to derive the repaired Monge–Ampère determinant bound directly from `IsHyperboloidWeakSolution`
(`κ < -1`) and `IsEllipsoidWeakSolution` (`-1 < κ < 0`), and provides compiling counterexamples to
the unrescaled literal inequality `(5.6)`.

## Main declarations

* **Weak-solution Monge–Ampère bounds**: `mongeAmpere_of_isHyperboloidWeakSolution`,
  `mongeAmpere_of_isEllipsoidWeakSolution`.
* **Counterexamples to literal `(5.6)`**: `counterexample_thm5_1_literal`,
  `counterexample_thm5_1_weakSolution`.

## Source correspondence

Formalizes `manuscript.tex` (`arXiv:2603.11092v1`), Section 5
(`\label{thm5.1}`, `\label{5.24}`–`\label{5.29}`).

## Source notes

In `arXiv:2603.11092v1`, literal `(5.6)` omits the absolute values `|ω|` and
`|1 - h⁻¹ * ((ρ / (1 - |x|²)) • x - p) ⬝ᵥ ∇_p h|` as well as the spherical area factor
`(1 - |x|²)` in the denominator; `counterexample_thm5_1_literal` and
`counterexample_thm5_1_weakSolution` verify that both the literal form (`-1/3`) and the `|ω|`-only
adjustment (`1/3`) fail on a constant-radius weak solution (`|det(D²ρ + C⁻¹ B)| = 4/9`).
-/

@[expose] public section
open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Matrix Pointwise Topology
noncomputable section
namespace Papers.arxiv_2603_11092

private theorem mongeAmpere_of_weak_measure {m : ℕ} (hm : 1 ≤ m) {κ : ℝ} (hκ : κ < 0)
    {S Sstar : Set (UnitSphere (m + 1))} (refMap : UnitSphere (m + 1) → Set (UnitSphere (m + 1)))
    (traceMap : Set (UnitSphere (m + 1)) → Set (UnitSphere (m + 1)))
    (dualSing singSet : Set (UnitSphere (m + 1)))
    (dirAt : UnitSphere (m + 1) → UnitSphere (m + 1)) (tFn : UnitSphere (m + 1) → ℝ)
    {U₀ : Set (Fin m → ℝ)} (hU₀_open : IsOpen U₀) (hU₀_sub : U₀ ⊆ unitBall m)
    {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ U₀) (hUS : upperSphereUnit '' U₀ ⊆ S)
    {f g : UnitSphere (m + 1) → ℝ} {ρChart : (Fin m → ℝ) → ℝ}
    (hρ_c2 : ContDiffAt ℝ 2 ρChart x₀) (hρ_pos : 0 < ρChart x₀)
    (ht : 0 < (ρChart x₀ / Real.sqrt (normalRadicand x₀ (ρChart x₀) (coordGrad ρChart x₀))) ^ 2 -
      (1 - κ ^ 2))
    (hden : 1 - (refractorAuxH κ x₀ (ρChart x₀) (coordGrad ρChart x₀))⁻¹ *
      ((ρChart x₀ / (1 - x₀ ⬝ᵥ x₀)) • x₀ - coordGrad ρChart x₀) ⬝ᵥ
        refractorGradPH κ x₀ (ρChart x₀) (coordGrad ρChart x₀) ≠ 0)
    (hf_nn : ∀ u ∈ S, 0 ≤ f u) (hf_cont : ContinuousAt f (upperSphereUnit x₀))
    (hf_int : IntegrableOn f S (sphereMeasure (m + 1))) (hg_nn : ∀ u ∈ Sstar, 0 ≤ g u)
    (hg_int : IntegrableOn g Sstar (sphereMeasure (m + 1)))
    (hg_cont : ∀ u : UnitSphere (m + 1), (u : EuclideanSpace ℝ (Fin (m + 1))) =
      refractorMap κ ρChart x₀ → 0 < g u ∧ ContinuousAt g u)
    (ht_range : ∀ z ∈ S, 0 ≤ tFn z ∧ tFn z ≤ 1) (ht_contOn : ContinuousOn tFn (S \ singSet))
    (hdir_mem : ∀ z ∈ S, dirAt z ∈ refMap z) (href_sub : ∀ z ∈ S, ∀ m' ∈ refMap z, m' ∈ Sstar)
    (href_eq : ∀ {x : Fin m → ℝ}, x ∈ U₀ → DifferentiableAt ℝ ρChart x → 0 < ρChart x →
      ∀ m' ∈ refMap (upperSphereUnit x),
        (m' : EuclideanSpace ℝ (Fin (m + 1))) = refractorMap κ ρChart x)
    (hdual_null : sphereMeasure (m + 1) dualSing = 0)
    (htrace_spec : ∀ F z, z ∈ traceMap F → z ∈ S ∧ ∃ m' ∈ F, m' ∈ refMap z)
    (hdual_spec : ∀ m' ∈ Sstar, ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ →
      m' ∈ refMap z₁ → m' ∈ refMap z₂ → m' ∈ dualSing)
    (hsing_spec : ∀ z ∈ S, z ∈ singSet → ∃ m₁ ∈ refMap z, ∃ m₂ ∈ refMap z, m₁ ≠ m₂)
    (hweak : ∀ ω, MeasurableSet ω → ω ⊆ Sstar →
      (((sphereMeasure (m + 1)).restrict Sstar).withDensity (fun u ↦ ENNReal.ofReal (g u))) ω ≤
        ENNReal.ofReal (∫ z in traceMap ω, f z * tFn z ∂(sphereMeasure (m + 1)))) :
    let p := coordGrad ρChart x₀; let h := refractorAuxH κ x₀ (ρChart x₀) p
    let ω := refractorAuxOmega κ x₀ (ρChart x₀) p; let dph := refractorGradPH κ x₀ (ρChart x₀) p
    |(coordHessian ρChart x₀ + refractorMatCInv x₀ p dph (ρChart x₀) h *
      refractorMatB x₀ p (refractorGradXH κ x₀ (ρChart x₀) p) (ρChart x₀) h
        (refractorDerivZH κ x₀ (ρChart x₀) p)).det| ≤
      f (upperSphereUnit x₀) * tFn (upperSphereUnit x₀) * |κ| ^ (m - 1) * |ω| /
        (g (dirAt (upperSphereUnit x₀)) * (1 - x₀ ⬝ᵥ x₀) * h ^ m *
          |1 - h⁻¹ * ((ρChart x₀ / (1 - x₀ ⬝ᵥ x₀)) • x₀ - p) ⬝ᵥ dph|) := by
  intro p h ω dph
  let E := EuclideanSpace ℝ (Fin (m + 1)); let X₀ := upperSphereUnit x₀; let T₀ := dirAt X₀
  let B := refractorMatB x₀ p (refractorGradXH κ x₀ (ρChart x₀) p) (ρChart x₀) h
    (refractorDerivZH κ x₀ (ρChart x₀) p)
  let CInv := refractorMatCInv x₀ p dph (ρChart x₀) h
  have hρ_diff : DifferentiableAt ℝ ρChart x₀ := hρ_c2.differentiableAt (by norm_num)
  obtain ⟨hg_pos, hg_c⟩ :=
    hg_cont T₀ (href_eq hx₀ hρ_diff hρ_pos T₀ (hdir_mem X₀ (hUS ⟨x₀, hx₀, rfl⟩)))
  by_cases hdet : (coordHessian ρChart x₀ + CInv * B).det = 0
  · rw [hdet, abs_zero]
    have hf₀ := hf_nn X₀ (hUS ⟨x₀, hx₀, rfl⟩); have ht₀ := (ht_range X₀ (hUS ⟨x₀, hx₀, rfl⟩)).1
    have h1x_pos : 0 < 1 - x₀ ⬝ᵥ x₀ := sub_pos.mpr (hU₀_sub hx₀)
    have hh_pos : 0 < h := refractorAuxH_pos κ p (hU₀_sub hx₀) hρ_pos; positivity
  · obtain ⟨hdiff_ρ, hdiff_grad, hρ_ev, ht_ev, hmat_c, hmap_c⟩ :=
      refractor_c2_cont_data hκ.ne (hU₀_sub hx₀) hρ_c2 hρ_pos ht
    have hω_ne : ω ≠ 0 :=
      refractorAuxOmega_ne_zero_of_den_ne_zero hκ.ne (hU₀_sub hx₀) hρ_pos ht hden
    let M : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun x ↦ κ⁻¹ • (refractorMatB x
        (coordGrad ρChart x) (refractorGradXH κ x (ρChart x) (coordGrad ρChart x)) (ρChart x)
        (refractorAuxH κ x (ρChart x) (coordGrad ρChart x))
        (refractorDerivZH κ x (ρChart x) (coordGrad ρChart x)) +
      refractorMatC x (coordGrad ρChart x) (refractorGradPH κ x (ρChart x) (coordGrad ρChart x))
        (ρChart x) (refractorAuxH κ x (ρChart x) (coordGrad ρChart x)) * coordHessian ρChart x)
    let L : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :=
      { toFun := fun A ↦ (Matrix.toLin' A).toContinuousLinearMap
        map_add' := fun A B ↦ by ext v i; simp [Matrix.toLin'_apply]
        map_smul' := fun c A ↦ by ext v i; simp [Matrix.toLin'_apply] }
    have hder : ∀ᶠ x in 𝓝 x₀, HasFDerivAt (refractorProjMap κ ρChart) (L (M x)) x := by
      filter_upwards [hU₀_open.mem_nhds hx₀, hdiff_ρ, hdiff_grad, hρ_ev, ht_ev] with
        x hx h1 h2 h3 h4
      exact hasFDerivAt_refractorProjMap hκ.ne (hU₀_sub hx) h3 h1 h2 h4
    have hstrict0 := hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hder
      (L.continuous_of_finiteDimensional.continuousAt.comp hmat_c)
    have hF'_det : (L (M x₀)).det ≠ 0 := by
      change (Matrix.toLin' (M x₀)).toContinuousLinearMap.det ≠ 0
      rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin']
      have hh_pos := refractorAuxH_pos κ p (hU₀_sub hx₀) hρ_pos
      have h1x_pos : 0 < 1 - x₀ ⬝ᵥ x₀ := sub_pos.mpr (hU₀_sub hx₀)
      have hC_det : (refractorMatC x₀ p dph (ρChart x₀) h).det ≠ 0 := by
        rw [det_refractorMatC _ _ _ hh_pos.ne' h1x_pos.ne', Fintype.card_fin]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero m hh_pos.ne') h1x_pos.ne') hden
      dsimp [M]; rw [det_inv_smul_refractorMatC_add_mul hh_pos.ne' h1x_pos.ne' hden,
        Fintype.card_fin, add_comm (CInv * B)]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero m (inv_ne_zero hκ.ne)) hC_det) hdet
    let f'₀ := (L (M x₀)).toContinuousLinearEquivOfDetNeZero hF'_det
    have hstrict : HasStrictFDerivAt (refractorProjMap κ ρChart)
        (f'₀ : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) x₀ := by simpa [f'₀] using hstrict0
    let e := hstrict.toOpenPartialHomeomorph (refractorProjMap κ ρChart)
    let sgn : ℝ := if 0 < refractorMap κ ρChart x₀ (Fin.last m) then 1 else -1
    have hsgn : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hlast_ne : refractorMap κ ρChart x₀ (Fin.last m) ≠ 0 := by
      rw [refractorMap_def, refractDir_upperSphere_last κ _ (hU₀_sub hx₀).le]
      exact mul_ne_zero (mul_ne_zero (inv_ne_zero hκ.ne) hω_ne)
        (Real.sqrt_pos.mpr (sub_pos.mpr (hU₀_sub hx₀))).ne'
    have hsgn_pos : 0 < sgn * refractorMap κ ρChart x₀ (Fin.last m) := by
      dsimp [sgn]; split_ifs with hpos
      · simpa using hpos
      · have := lt_of_le_of_ne (le_of_not_gt hpos) hlast_ne; linarith
    have hsgn_cont : ContinuousAt (fun x ↦ sgn * refractorMap κ ρChart x (Fin.last m)) x₀ :=
      continuousAt_const.mul
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Fin.last m)).continuousAt.comp hmap_c)
    obtain ⟨W, hW_sub, hW_open, hx₀W⟩ := _root_.mem_nhds_iff.mp
      (Filter.inter_mem (hU₀_open.mem_nhds hx₀) (Filter.inter_mem
        (e.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source)
        (Filter.inter_mem (hdiff_ρ.and hρ_ev)
          (hsgn_cont.eventually (isOpen_Ioi.mem_nhds hsgn_pos)))))
    have hWU₀ : W ⊆ U₀ := fun x hx ↦ (hW_sub hx).1
    have hProj_inj : InjOn (refractorProjMap κ ρChart) W :=
      (e.injOn.mono fun x hx ↦ (hW_sub hx).2.1).congr fun _ _ ↦ rfl
    have hProj_open : ∀ U, IsOpen U → U ⊆ W → IsOpen (refractorProjMap κ ρChart '' U) :=
      fun U hU hUW ↦ by
        simpa [e] using e.isOpen_image_of_subset_source hU (hUW.trans fun x hx ↦ (hW_sub hx).2.1)
    let T : (Fin m → ℝ) → UnitSphere (m + 1) := fun x ↦ dirAt (upperSphereUnit x)
    have hW_mem_eq : ∀ x ∈ W, ∀ m' ∈ refMap (upperSphereUnit x),
        (m' : E) = refractorMap κ ρChart x :=
      fun x hxW m' hm' ↦ href_eq (hWU₀ hxW) (hW_sub hxW).2.2.1.1 (hW_sub hxW).2.2.1.2 m' hm'
    have hT_mem : ∀ x ∈ W, T x ∈ refMap (upperSphereUnit x) :=
      fun x hxW ↦ hdir_mem _ (hUS ⟨x, hWU₀ hxW, rfl⟩)
    have hT_sstar : ∀ x ∈ W, T x ∈ Sstar :=
      fun x hxW ↦ href_sub _ (hUS ⟨x, hWU₀ hxW, rfl⟩) _ (hT_mem x hxW)
    have hT_eq : ∀ x ∈ W, (T x : E) = refractorMap κ ρChart x :=
      fun x hxW ↦ hW_mem_eq x hxW (T x) (hT_mem x hxW)
    have hT_inj : InjOn T W := fun x₁ hx₁ x₂ hx₂ heq ↦ hProj_inj hx₁ hx₂ (funext fun i ↦ by
      rw [refractorProjMap_apply, refractorProjMap_apply, ← hT_eq x₁ hx₁, ← hT_eq x₂ hx₂, heq])
    have hW_nonsing : upperSphereUnit '' W ⊆ S \ singSet := by
      rintro _ ⟨x, hxW, rfl⟩; refine ⟨hUS ⟨x, hWU₀ hxW, rfl⟩, fun hsing ↦ ?_⟩
      obtain ⟨m₁, hm₁, m₂, hm₂, hne⟩ := hsing_spec _ (hUS ⟨x, hWU₀ hxW, rfl⟩) hsing
      exact hne (Subtype.ext ((hW_mem_eq x hxW m₁ hm₁).trans (hW_mem_eq x hxW m₂ hm₂).symm))
    have hW_im_open := isOpen_upperSphereUnit_image hW_open (hWU₀.trans hU₀_sub)
    have ht_cont : ContinuousAt tFn X₀ := ht_contOn.continuousAt
      (Filter.mem_of_superset (hW_im_open.mem_nhds ⟨x₀, hx₀W, rfl⟩) hW_nonsing)
    have hf_int_W := hf_int.mono_set (Set.Subset.trans (Set.image_mono hWU₀) hUS)
    have hft_int : IntegrableOn (fun u ↦ f u * tFn u) (upperSphereUnit '' W)
        (sphereMeasure (m + 1)) := by
      refine Integrable.mono hf_int_W (hf_int_W.1.mul
        ((ht_contOn.mono hW_nonsing).aestronglyMeasurable hW_im_open.measurableSet)) ?_
      filter_upwards [ae_restrict_mem hW_im_open.measurableSet] with z hz
      have hzS := hUS (Set.image_mono hWU₀ hz)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ht_range z hzS).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (ht_range z hzS).2
    have hg_int_W : IntegrableOn g (T '' W) (sphereMeasure (m + 1)) :=
      hg_int.mono_set (by rintro _ ⟨x, hxW, rfl⟩; exact hT_sstar x hxW)
    have hEnergy : ∀ U, IsOpen U → U ⊆ W → ∫ u in T '' U, g u ∂(sphereMeasure (m + 1)) ≤
        ∫ u in upperSphereUnit '' U, f u * tFn u ∂(sphereMeasure (m + 1)) := by
      intro U hU hUW
      have hTU_open : IsOpen (T '' U) := by
        have hTU_eq : T '' U = hemisphereLiftSet sgn (refractorProjMap κ ρChart '' U) := by
          ext u; constructor
          · rintro ⟨x, hxU, rfl⟩; refine ⟨?_, x, hxU, funext fun i ↦ ?_⟩
            · rw [mem_hemisphereSet_iff, hT_eq x (hUW hxU)]; exact (hW_sub (hUW hxU)).2.2.2
            · rw [sphereProj_apply, hT_eq x (hUW hxU), refractorProjMap_apply]
          · rintro ⟨huH, x, hxU, hx_eq⟩
            have hTxH : T x ∈ hemisphereSet m sgn := by
              rw [mem_hemisphereSet_iff, hT_eq x (hUW hxU)]; exact (hW_sub (hUW hxU)).2.2.2
            have hsp : sphereProj (T x) = sphereProj u := by
              rw [← hx_eq]; ext i; rw [sphereProj_apply, hT_eq x (hUW hxU), refractorProjMap_apply]
            refine ⟨x, hxU, ?_⟩; rw [← (eq_hemisphereUnit_sphereProj hsgn hTxH).2.2,
              ← (eq_hemisphereUnit_sphereProj hsgn huH).2.2, hsp]
        rw [hTU_eq, show hemisphereLiftSet sgn (refractorProjMap κ ρChart '' U) =
            hemisphereSet m sgn ∩ sphereProj ⁻¹' (refractorProjMap κ ρChart '' U) by
          ext u; simp [mem_hemisphereLiftSet_iff]]
        exact (isOpen_hemisphereSet m sgn).inter ((hProj_open U hU hUW).preimage
          (continuous_pi fun i ↦
            (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i.castSucc).comp continuous_subtype_val))
      obtain ⟨E_star, hE_sub, hE_meas, hE_null⟩ := exists_measurable_superset_of_null hdual_null
      let ω' := (T '' U) \ E_star
      have hω'_meas : MeasurableSet ω' := hTU_open.measurableSet.diff hE_meas
      have hTU_Sstar : T '' U ⊆ Sstar := by rintro _ ⟨x, hxU, rfl⟩; exact hT_sstar x (hUW hxU)
      have hω'_Sstar : ω' ⊆ Sstar := Set.sdiff_subset.trans hTU_Sstar
      have hω'_ae : ω' =ᵐ[sphereMeasure (m + 1)] T '' U := ae_eq_set.mpr
        ⟨by rw [show ω' \ (T '' U) = ∅ by ext u; simp [ω'], measure_empty],
         measure_mono_null (fun u hu ↦ by by_contra hc; exact hu.2 ⟨hu.1, hc⟩) hE_null⟩
      have hμ_ω' : (((sphereMeasure (m + 1)).restrict Sstar).withDensity
          (fun u ↦ ENNReal.ofReal (g u))) ω' =
          ENNReal.ofReal (∫ u in T '' U, g u ∂(sphereMeasure (m + 1))) := by
        rw [withDensity_apply _ hω'_meas, Measure.restrict_restrict_of_subset hω'_Sstar,
          Measure.restrict_congr_set hω'_ae]
        exact (ofReal_integral_eq_lintegral_ofReal (hg_int.mono_set hTU_Sstar)
          (ae_restrict_of_forall_mem hTU_open.measurableSet fun u hu ↦ hg_nn u (hTU_Sstar hu))).symm
      have htr_sub : traceMap ω' ⊆ upperSphereUnit '' U := by
        intro z hz; obtain ⟨hzS, m', ⟨⟨x, hxU, rfl⟩, hmE⟩, hm'_ref⟩ := htrace_spec ω' z hz
        by_cases hzx : z = upperSphereUnit x
        · exact hzx ▸ ⟨x, hxU, rfl⟩
        · exact absurd (hE_sub (hdual_spec (T x) (hT_sstar x (hUW hxU)) z hzS (upperSphereUnit x)
            (hUS ⟨x, hWU₀ (hUW hxU), rfl⟩) hzx hm'_ref (hT_mem x (hUW hxU)))) hmE
      have hU_nn : ∀ᵐ z ∂(sphereMeasure (m + 1)).restrict (upperSphereUnit '' U),
          0 ≤ f z * tFn z := ae_restrict_of_forall_mem
        (isOpen_upperSphereUnit_image hU (hUW.trans (hWU₀.trans hU₀_sub))).measurableSet fun z hz ↦
          mul_nonneg (hf_nn z (hUS (Set.image_mono (hUW.trans hWU₀) hz)))
            (ht_range z (hUS (Set.image_mono (hUW.trans hWU₀) hz))).1
      have hG_nn := integral_nonneg_of_ae (ae_mono (Measure.restrict_mono htr_sub le_rfl) hU_nn)
      have hμ_le := hweak ω' hω'_meas hω'_Sstar
      rw [hμ_ω', ENNReal.ofReal_le_ofReal_iff hG_nn] at hμ_le
      exact hμ_le.trans (setIntegral_mono_set (hft_int.mono_set (Set.image_mono hUW)) hU_nn
        (Eventually.of_forall htr_sub))
    exact mongeAmpere_inequality_of_energy_inequality hm hκ hW_open (hWU₀.trans hU₀_sub) hx₀W
      hρ_c2 hρ_pos ht hden hT_eq hT_inj hft_int hg_int_W hf_cont ht_cont hg_c hg_pos hEnergy

/-- Repaired Monge–Ampère determinant bound for `C^2` hyperboloid weak solutions (`κ < -1`) with
density `g` on `Sstar`. -/
theorem mongeAmpere_of_isHyperboloidWeakSolution {m : ℕ} (hm : 1 ≤ m) {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere (m + 1))} (hS : IsCompact S) (hSstar : IsClosed Sstar)
    (hSstar_null : sphereMeasure (m + 1) (Sstar \ interior Sstar) = 0)
    (hsep : ∀ x ∈ S, ∀ m' ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin (m + 1))), (m' : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ)
    {U₀ : Set (Fin m → ℝ)} (hU₀_open : IsOpen U₀) (hU₀_sub : U₀ ⊆ unitBall m)
    {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ U₀) (hUS : upperSphereUnit '' U₀ ⊆ S)
    {f g ρ : UnitSphere (m + 1) → ℝ} (hρ_c2 : ContDiffAt ℝ 2 (fun x ↦ ρ (upperSphereUnit x)) x₀)
    (hden : 1 - (refractorAuxH κ x₀ (ρ (upperSphereUnit x₀))
        (coordGrad (fun x ↦ ρ (upperSphereUnit x)) x₀))⁻¹ *
        ((ρ (upperSphereUnit x₀) / (1 - x₀ ⬝ᵥ x₀)) • x₀ -
          coordGrad (fun x ↦ ρ (upperSphereUnit x)) x₀) ⬝ᵥ
        refractorGradPH κ x₀ (ρ (upperSphereUnit x₀))
          (coordGrad (fun x ↦ ρ (upperSphereUnit x)) x₀) ≠ 0)
    (hf_nn : ∀ u ∈ S, 0 ≤ f u) (hf_cont : ContinuousAt f (upperSphereUnit x₀))
    (hf_int : IntegrableOn f S (sphereMeasure (m + 1)))
    (hg_nn : ∀ u ∈ Sstar, 0 ≤ g u) (hg_int : IntegrableOn g Sstar (sphereMeasure (m + 1)))
    (hg_cont : ∀ u : UnitSphere (m + 1),
      (u : EuclideanSpace ℝ (Fin (m + 1))) = refractorMap κ (fun x ↦ ρ (upperSphereUnit x)) x₀ →
        0 < g u ∧ ContinuousAt g u)
    (hsol : IsHyperboloidWeakSolution κ σ α β S Sstar f
      (((sphereMeasure (m + 1)).restrict Sstar).withDensity (fun u ↦ ENNReal.ofReal (g u))) ρ) :
    let ρChart : (Fin m → ℝ) → ℝ := fun x ↦ ρ (upperSphereUnit x)
    let p := coordGrad ρChart x₀; let h := refractorAuxH κ x₀ (ρChart x₀) p
    let ω := refractorAuxOmega κ x₀ (ρChart x₀) p; let dxh := refractorGradXH κ x₀ (ρChart x₀) p
    let hz := refractorDerivZH κ x₀ (ρChart x₀) p; let dph := refractorGradPH κ x₀ (ρChart x₀) p
    let B := refractorMatB x₀ p dxh (ρChart x₀) h hz
    let CInv := refractorMatCInv x₀ p dph (ρChart x₀) h
    let X₀ := upperSphereUnit x₀; let T₀ := hyperboloidDirAt κ S Sstar ρ X₀
    |(coordHessian ρChart x₀ + CInv * B).det| ≤
      f X₀ * hyperboloidFresnelTransmit κ σ α β S Sstar ρ X₀ * |κ| ^ (m - 1) * |ω| /
        (g T₀ * (1 - x₀ ⬝ᵥ x₀) * h ^ m *
          |1 - h⁻¹ * ((ρChart x₀ / (1 - x₀ ⬝ᵥ x₀)) • x₀ - p) ⬝ᵥ dph|) := by
  have hρ_pos : 0 < ρ (upperSphereUnit x₀) :=
    hsol.1.pos (by linarith) hε hsep (hUS ⟨x₀, hx₀, rfl⟩)
  have ht : 0 < (ρ (upperSphereUnit x₀) / Real.sqrt (normalRadicand x₀ (ρ (upperSphereUnit x₀))
      (coordGrad (fun x ↦ ρ (upperSphereUnit x)) x₀))) ^ 2 - (1 - κ ^ 2) := by
    have hκsq : 1 < κ ^ 2 := by nlinarith
    nlinarith [sq_nonneg (ρ (upperSphereUnit x₀) / Real.sqrt (normalRadicand x₀
      (ρ (upperSphereUnit x₀)) (coordGrad (fun x ↦ ρ (upperSphereUnit x)) x₀)))]
  exact mongeAmpere_of_weak_measure hm (by linarith) (hyperboloidRefractorMap κ S Sstar ρ)
    (hyperboloidTraceMap κ S Sstar ρ) (hyperboloidDualSingularSet κ S Sstar ρ)
    (hyperboloidSingularSet κ S Sstar ρ) (hyperboloidDirAt κ S Sstar ρ)
    (hyperboloidFresnelTransmit κ σ α β S Sstar ρ) hU₀_open hU₀_sub hx₀ hUS hρ_c2 hρ_pos ht
    hden hf_nn hf_cont hf_int hg_nn hg_int hg_cont
    (fun z hzS ↦ ⟨hyperboloidFresnelTransmit_nonneg hκ hσ hε hα hβ hαβ hsep hsol.1 hzS,
      (hyperboloidFresnelTransmit_mem_Icc hκ hσ hε hα hβ hαβ hsep hsol.1 hzS).2⟩)
    (continuousOn_hyperboloidFresnelTransmit hκ hσ hε hSstar hsep hsol.1)
    (fun z hzS ↦ hyperboloidDirAt_mem hsol.1 hzS) (fun _ _ _ hm' ↦ hm'.1)
    (fun hx hdiff hpos m' hm' ↦ (isHyperboloidRefractor_eq_refractorMap hκ hε hU₀_open hU₀_sub hx
      hUS hdiff hpos (hsep _ (hUS ⟨_, hx, rfl⟩) m' hm'.1) hm'.2.choose_spec).1)
    (sphereMeasure_hyperboloidDualSingularSet_eq_zero hκ hε hS hSstar hSstar_null hsep hsol.1)
    (fun F z hz ↦ (mem_hyperboloidTraceMap_iff ..).mp hz)
    (fun m' hm' z₁ hz₁ z₂ hz₂ hne h₁ h₂ ↦
      (mem_hyperboloidDualSingularSet_iff ..).mpr ⟨hm', z₁, hz₁, z₂, hz₂, hne, h₁, h₂⟩)
    (fun z _ ⟨_, m₁, hm₁, m₂, hm₂, hne⟩ ↦ ⟨m₁, hm₁, m₂, hm₂, hne⟩) hsol.2

/-- Repaired Monge–Ampère determinant bound for `C^2` ellipsoid weak solutions (`-1 < κ < 0`) with
density `g` on `Sstar`. -/
theorem mongeAmpere_of_isEllipsoidWeakSolution {m : ℕ} (hm : 1 ≤ m) {κ σ ε α β : ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) (hε : 0 < ε) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) {S Sstar : Set (UnitSphere (m + 1))} (hS : IsCompact S)
    (hSstar : IsClosed Sstar) (hSstar_null : sphereMeasure (m + 1) (Sstar \ interior Sstar) = 0)
    (hsep : ∀ x ∈ S, ∀ m' ∈ Sstar,
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin (m + 1))), (m' : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ)
    {U₀ : Set (Fin m → ℝ)} (hU₀_open : IsOpen U₀) (hU₀_sub : U₀ ⊆ unitBall m)
    {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ U₀) (hUS : upperSphereUnit '' U₀ ⊆ S)
    {f g ρ : UnitSphere (m + 1) → ℝ} (hρ_c2 : ContDiffAt ℝ 2 (fun x ↦ ρ (upperSphereUnit x)) x₀)
    (hden : 1 - (refractorAuxH κ x₀ (ρ (upperSphereUnit x₀))
        (coordGrad (fun x ↦ ρ (upperSphereUnit x)) x₀))⁻¹ *
        ((ρ (upperSphereUnit x₀) / (1 - x₀ ⬝ᵥ x₀)) • x₀ -
          coordGrad (fun x ↦ ρ (upperSphereUnit x)) x₀) ⬝ᵥ
        refractorGradPH κ x₀ (ρ (upperSphereUnit x₀))
          (coordGrad (fun x ↦ ρ (upperSphereUnit x)) x₀) ≠ 0)
    (hf_nn : ∀ u ∈ S, 0 ≤ f u) (hf_cont : ContinuousAt f (upperSphereUnit x₀))
    (hf_int : IntegrableOn f S (sphereMeasure (m + 1)))
    (hg_nn : ∀ u ∈ Sstar, 0 ≤ g u) (hg_int : IntegrableOn g Sstar (sphereMeasure (m + 1)))
    (hg_cont : ∀ u : UnitSphere (m + 1),
      (u : EuclideanSpace ℝ (Fin (m + 1))) = refractorMap κ (fun x ↦ ρ (upperSphereUnit x)) x₀ →
        0 < g u ∧ ContinuousAt g u)
    (hsol : IsEllipsoidWeakSolution κ σ α β S Sstar f
      (((sphereMeasure (m + 1)).restrict Sstar).withDensity (fun u ↦ ENNReal.ofReal (g u))) ρ) :
    let ρChart : (Fin m → ℝ) → ℝ := fun x ↦ ρ (upperSphereUnit x)
    let p := coordGrad ρChart x₀; let h := refractorAuxH κ x₀ (ρChart x₀) p
    let ω := refractorAuxOmega κ x₀ (ρChart x₀) p; let dxh := refractorGradXH κ x₀ (ρChart x₀) p
    let hz := refractorDerivZH κ x₀ (ρChart x₀) p; let dph := refractorGradPH κ x₀ (ρChart x₀) p
    let B := refractorMatB x₀ p dxh (ρChart x₀) h hz
    let CInv := refractorMatCInv x₀ p dph (ρChart x₀) h
    let X₀ := upperSphereUnit x₀; let T₀ := ellipsoidDirAt κ S Sstar ρ X₀
    |(coordHessian ρChart x₀ + CInv * B).det| ≤
      f X₀ * ellipsoidFresnelTransmit κ σ α β S Sstar ρ X₀ * |κ| ^ (m - 1) * |ω| /
        (g T₀ * (1 - x₀ ⬝ᵥ x₀) * h ^ m *
          |1 - h⁻¹ * ((ρChart x₀ / (1 - x₀ ⬝ᵥ x₀)) • x₀ - p) ⬝ᵥ dph|) := by
  have hadm : ∀ x ∈ S, ∀ m' ∈ Sstar, κ ≤ ⟪(x : EuclideanSpace ℝ (Fin (m + 1))),
      (m' : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ := fun x hx m' hm' ↦ by linarith [hsep x hx m' hm']
  have hρ_pos : 0 < ρ (upperSphereUnit x₀) :=
    isEllipsoidRefractor_pos hκ₁ hκ₂ hsol.1 (hUS ⟨x₀, hx₀, rfl⟩)
  have hT₀_mem := ellipsoidDirAt_mem_of_isEllipsoidRefractor hsol.1 (hUS ⟨x₀, hx₀, rfl⟩)
  have ht := (isEllipsoidRefractor_eq_refractorMap hκ₁ hκ₂ hε hU₀_open hU₀_sub hx₀ hUS
    (hρ_c2.differentiableAt (by norm_num)) hρ_pos
    (hsep _ (hUS ⟨x₀, hx₀, rfl⟩) _ hT₀_mem.1) hT₀_mem.2.choose_spec).2
  exact mongeAmpere_of_weak_measure hm hκ₂ (ellipsoidRefractorMap κ S Sstar ρ)
    (ellipsoidTraceMap κ S Sstar ρ) (ellipsoidDualSingularSet κ S Sstar ρ)
    (ellipsoidSingularSet κ S Sstar ρ) (ellipsoidDirAt κ S Sstar ρ)
    (ellipsoidFresnelTransmit κ σ α β S Sstar ρ) hU₀_open hU₀_sub hx₀ hUS hρ_c2 hρ_pos ht
    hden hf_nn hf_cont hf_int hg_nn hg_int hg_cont
    (fun z hzS ↦ ⟨ellipsoidFresnelTransmit_nonneg_of_mem hκ₁ hκ₂ hσ hα hβ hαβ hadm hsol.1 hzS,
      by rw [ellipsoidFresnelTransmit_def]; exact fresnelTransmit_le_one hα hβ⟩)
    (continuousOn_ellipsoidFresnelTransmit hκ₁ hκ₂ hσ hSstar hadm hsol.1)
    (fun z hzS ↦ ellipsoidDirAt_mem_of_isEllipsoidRefractor hsol.1 hzS) (fun _ _ _ hm' ↦ hm'.1)
    (fun hx hdiff hpos m' hm' ↦ (isEllipsoidRefractor_eq_refractorMap hκ₁ hκ₂ hε hU₀_open hU₀_sub
      hx hUS hdiff hpos (hsep _ (hUS ⟨_, hx, rfl⟩) m' hm'.1) hm'.2.choose_spec).1)
    (sphereMeasure_ellipsoidDualSingularSet_eq_zero hκ₁ hκ₂ hS hSstar hSstar_null hadm hsol.1)
    (fun F z hz ↦ (mem_ellipsoidTraceMap_iff ..).mp hz)
    (fun m' hm' z₁ hz₁ z₂ hz₂ hne h₁ h₂ ↦
      (mem_ellipsoidDualSingularSet_iff ..).mpr ⟨hm', z₁, hz₁, z₂, hz₂, hne, h₁, h₂⟩)
    (fun z _ ⟨_, m₁, hm₁, m₂, hm₂, hne⟩ ↦ ⟨m₁, hm₁, m₂, hm₂, hne⟩) hsol.2

/-- Counterexample on `UnitSphere 2` (`m = 1`, `κ = -1 / 2`, `ρ ≡ 1`, `x₀ = (1 / 2)`) showing
that both the unrescaled signed and `|ω|`-adjusted bounds (`-1 / 3` and `1 / 3`) fall strictly
below `|det(D²ρ + C⁻¹ B)| = 4 / 9`, while the fully rescaled bound matches `4 / 9`. -/
theorem counterexample_thm5_1_literal :
    let κ : ℝ := -1 / 2; let ρ : (Fin 1 → ℝ) → ℝ := fun _ ↦ 1
    let x₀ : Fin 1 → ℝ := fun _ ↦ 1 / 2; let U₀ : Set (Fin 1 → ℝ) := Metric.ball x₀ (1 / 4)
    let p := coordGrad ρ x₀; let h := refractorAuxH κ x₀ (ρ x₀) p
    let ω := refractorAuxOmega κ x₀ (ρ x₀) p; let dxh := refractorGradXH κ x₀ (ρ x₀) p
    let hz := refractorDerivZH κ x₀ (ρ x₀) p; let dph := refractorGradPH κ x₀ (ρ x₀) p
    let B := refractorMatB x₀ p dxh (ρ x₀) h hz; let CInv := refractorMatCInv x₀ p dph (ρ x₀) h
    let fVal : ℝ := 1; let tVal : ℝ := 1; let gVal : ℝ := 1
    x₀ ∈ U₀ ∧ U₀ ⊆ unitBall 1 ∧
      (∀ x ∈ U₀, (upperSphereUnit x : EuclideanSpace ℝ (Fin 2)) = refractorMap κ ρ x) ∧
      InjOn upperSphereUnit U₀ ∧
      |(refractorFullJacobian κ ρ x₀).det| = fVal * tVal / (Real.sqrt (1 - x₀ ⬝ᵥ x₀) * gVal) ∧
      |(coordHessian ρ x₀ + CInv * B).det| = 4 / 9 ∧
      fVal * tVal * |κ| ^ (1 - 1) * ω /
        (gVal * h ^ 1 * (1 - h⁻¹ * ((ρ x₀ / (1 - x₀ ⬝ᵥ x₀)) • x₀ - p) ⬝ᵥ dph)) = -1 / 3 ∧
      fVal * tVal * |κ| ^ (1 - 1) * |ω| /
        (gVal * h ^ 1 * (1 - h⁻¹ * ((ρ x₀ / (1 - x₀ ⬝ᵥ x₀)) • x₀ - p) ⬝ᵥ dph)) = 1 / 3 ∧
      fVal * tVal * |κ| ^ (1 - 1) * |ω| / (gVal * (1 - x₀ ⬝ᵥ x₀) * h ^ 1 *
        |1 - h⁻¹ * ((ρ x₀ / (1 - x₀ ⬝ᵥ x₀)) • x₀ - p) ⬝ᵥ dph|) = 4 / 9 := by
  intro κ ρ x₀ U₀ p h ω dxh hz dph B CInv fVal tVal gVal
  have hx₀_dot : x₀ ⬝ᵥ x₀ = 1 / 4 := by norm_num [x₀, dotProduct]
  have hx₀_lt : x₀ ⬝ᵥ x₀ < 1 := by rw [hx₀_dot]; norm_num
  have hp_all : ∀ x : Fin 1 → ℝ, coordGrad ρ x = 0 := fun x ↦ funext fun i ↦ by
    rw [coordGrad_apply]; simp [ρ]
  have hp0 : p = 0 := hp_all x₀
  have hhess0 : coordHessian ρ x₀ = 0 := by ext i j; rw [coordHessian_apply]; simp [hp_all]
  have hU₀_sub : U₀ ⊆ unitBall 1 := fun x hxU ↦ by
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 4)] at hxU
    have hx0 := abs_lt.mp (Real.dist_eq (x 0) (x₀ 0) ▸ hxU 0)
    have hval : 1 / 4 < x 0 ∧ x 0 < 3 / 4 := by simp only [x₀] at hx0; constructor <;> linarith
    rw [mem_unitBall_iff]; simp only [dotProduct, Fin.sum_univ_one]; nlinarith
  have hQ0 : normalRadicand x₀ (ρ x₀) p = 1 := by rw [normalRadicand_def, hp0]; simp [ρ]
  have ht0 : 0 < (ρ x₀ / Real.sqrt (normalRadicand x₀ (ρ x₀) p)) ^ 2 - (1 - κ ^ 2) := by
    rw [hQ0]; norm_num [ρ, κ]
  have hh_val : h = 3 / 2 := by
    change refractorAuxH κ x₀ (ρ x₀) p = 3 / 2
    rw [refractorAuxH_def, hQ0]; norm_num [ρ, κ, refractionPhi_one]
  have hω_val : ω = -1 / 2 := by
    change refractorAuxOmega κ x₀ (ρ x₀) p = -1 / 2
    rw [refractorAuxOmega_def, show refractorAuxH κ x₀ (ρ x₀) p = 3 / 2 from hh_val, hp0]
    simp [ρ]; norm_num
  obtain ⟨hdxh_eq, -, hdph_eq⟩ :=
    refractorAuxH_partials_eq (by norm_num [κ]) (by linarith [hQ0]) ht0
  have hdph0 : dph = 0 := by change refractorGradPH κ x₀ (ρ x₀) p = 0; rw [hdph_eq, hp0]; simp
  have hdxh0 : dxh = 0 := by change refractorGradXH κ x₀ (ρ x₀) p = 0; rw [hdxh_eq, hp0]; simp
  have hmap_eq : ∀ x ∈ U₀, (upperSphereUnit x : EuclideanSpace ℝ (Fin 2)) = refractorMap κ ρ x := by
    intro x hxU; have hx_lt := hU₀_sub hxU
    have hnu : refractorOuterNormal x (coordGrad ρ x) (ρ x) = upperSphereLift x := by
      rw [hp_all x]; ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
        simp [refractorOuterNormal_def, normalRadicand_def, ρ, upperSphereLift_def]
    rw [upperSphereUnit_coe_of_le hx_lt.le, refractorMap_def, hnu,
      refractDir_self_of_neg (by norm_num [κ]) (upperSphereLift_norm_eq_one hx_lt.le)]
  refine ⟨Metric.mem_ball_self (by norm_num), hU₀_sub, hmap_eq, fun x₁ hx₁ x₂ hx₂ heq ↦ by
      have h1 :=
        congrArg (fun u : UnitSphere 2 ↦ (u : EuclideanSpace ℝ (Fin 2)) (Fin.castSucc 0)) heq
      rw [upperSphereUnit_coe_of_le (hU₀_sub hx₁).le, upperSphereUnit_coe_of_le (hU₀_sub hx₂).le,
        upperSphereLift_castSucc, upperSphereLift_castSucc] at h1
      ext i; rw [Fin.eq_zero i]; exact h1, ?_, ?_, ?_, ?_, ?_⟩
  · have hy_ev : refractorProjMap κ ρ =ᶠ[𝓝 x₀] id :=
      eventually_of_mem
        (isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)))
        fun x hxU ↦ funext fun i ↦ by
          rw [refractorProjMap_apply, ← hmap_eq x hxU,
            upperSphereUnit_coe_of_le (hU₀_sub hxU).le, upperSphereLift_castSucc]; rfl
    have hDy : vecJacobian (refractorProjMap κ ρ) x₀ = 1 := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, vecJacobian_apply]
      have h0 : (fun u ↦ refractorProjMap κ ρ u 0) =ᶠ[𝓝 x₀]
          (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)) := hy_ev.mono fun u hu ↦ congrFun hu 0
      rw [h0.fderiv_eq, ContinuousLinearMap.fderiv]; simp
    have hlast_val : refractorMap κ ρ x₀ (Fin.last 1) = Real.sqrt (1 - x₀ ⬝ᵥ x₀) := by
      rw [← hmap_eq x₀ (Metric.mem_ball_self (by norm_num)), upperSphereUnit_coe_of_le hx₀_lt.le,
        upperSphereLift_last]
    have hgrad_diff : DifferentiableAt ℝ (coordGrad ρ) x₀ := by
      rw [show coordGrad ρ = 0 from funext hp_all]; exact differentiableAt_const _
    rw [det_refractorFullJacobian_eq (by norm_num [κ]) hx₀_lt (by norm_num [ρ])
      (differentiableAt_const (1 : ℝ)) hgrad_diff ht0 (by rw [hlast_val]; exact
      (Real.sqrt_pos.mpr (sub_pos.mpr hx₀_lt)).ne'), hDy, Matrix.det_one, mul_one, hlast_val,
      abs_inv, abs_of_pos (Real.sqrt_pos.mpr (sub_pos.mpr hx₀_lt)), ← one_div]
    norm_num [fVal, tVal, gVal]
  · have hB00 : B 0 0 = -1 / 2 := by simp [B, refractorMatB_def, hp0, hdxh0, hh_val, ρ]; norm_num
    have hC00 : CInv 0 0 = 8 / 9 := by
      simp [CInv, refractorMatCInv_def, refractorMatN_def, hp0, hdph0, hh_val, hx₀_dot,
        Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]; norm_num [x₀]
    rw [Matrix.det_fin_one, Matrix.add_apply, hhess0, Matrix.zero_apply, zero_add,
      Matrix.mul_apply, Fin.sum_univ_one, hC00, hB00]; norm_num
  · rw [hh_val, hω_val, hp0, hdph0]; norm_num [κ, fVal, tVal, gVal]
  · rw [hh_val, hω_val, hp0, hdph0]; norm_num [κ, fVal, tVal, gVal]
  · rw [hh_val, hω_val, hp0, hdph0, hx₀_dot]; norm_num [κ, fVal, tVal, gVal]

/-- Explicit smooth `IsEllipsoidWeakSolution` on a spherical cap in `UnitSphere 2` verifying every
hypothesis of `mongeAmpere_of_isEllipsoidWeakSolution`, where the unrescaled signed (`-1 / 3`) and
`|ω|`-adjusted (`1 / 3`) bounds fall strictly below `|det(D²ρ + C⁻¹ B)| = 4 / 9`. -/
theorem counterexample_thm5_1_weakSolution :
    let κ : ℝ := -1 / 2; let σ : ℝ := 1; let ε : ℝ := 1 / 2
    let α : ℝ := 1 / 2; let β : ℝ := 1 / 2
    let x₀ : Fin 1 → ℝ := fun _ ↦ 1 / 2; let U₀ : Set (Fin 1 → ℝ) := Metric.ball x₀ (1 / 4)
    let S : Set (UnitSphere 2) := upperSphereUnit '' Metric.closedBall x₀ (1 / 4)
    let Sstar : Set (UnitSphere 2) := S
    let f : UnitSphere 2 → ℝ := fun _ ↦ 1; let g : UnitSphere 2 → ℝ := fun _ ↦ 1
    let ρ : UnitSphere 2 → ℝ := fun _ ↦ 1
    let μ := ((sphereMeasure 2).restrict Sstar).withDensity (fun u ↦ ENNReal.ofReal (g u))
    let ρChart : (Fin 1 → ℝ) → ℝ := fun x ↦ ρ (upperSphereUnit x)
    let p := coordGrad ρChart x₀; let h := refractorAuxH κ x₀ (ρChart x₀) p
    let ω := refractorAuxOmega κ x₀ (ρChart x₀) p; let dph := refractorGradPH κ x₀ (ρChart x₀) p
    let B := refractorMatB x₀ p (refractorGradXH κ x₀ (ρChart x₀) p) (ρChart x₀) h
      (refractorDerivZH κ x₀ (ρChart x₀) p)
    let CInv := refractorMatCInv x₀ p dph (ρChart x₀) h
    let X₀ := upperSphereUnit x₀; let T₀ := ellipsoidDirAt κ S Sstar ρ X₀
    IsCompact S ∧ IsClosed Sstar ∧ sphereMeasure 2 (Sstar \ interior Sstar) = 0 ∧
      (∀ x ∈ S, ∀ m' ∈ Sstar, κ + ε ≤
        ⟪(x : EuclideanSpace ℝ (Fin 2)), (m' : EuclideanSpace ℝ (Fin 2))⟫_ℝ) ∧
      x₀ ∈ U₀ ∧ U₀ ⊆ unitBall 1 ∧ upperSphereUnit '' U₀ ⊆ S ∧
      IsEllipsoidWeakSolution κ σ α β S Sstar f μ ρ ∧
      ContDiffAt ℝ 2 ρChart x₀ ∧ ω ≠ 0 ∧
      1 - h⁻¹ * ((ρChart x₀ / (1 - x₀ ⬝ᵥ x₀)) • x₀ - p) ⬝ᵥ dph ≠ 0 ∧
      T₀ = X₀ ∧ ellipsoidFresnelTransmit κ σ α β S Sstar ρ X₀ = 1 ∧
      |(coordHessian ρChart x₀ + CInv * B).det| = 4 / 9 ∧
      f X₀ * ellipsoidFresnelTransmit κ σ α β S Sstar ρ X₀ * |κ| ^ (1 - 1) * ω /
        (g T₀ * h ^ 1 * (1 - h⁻¹ * ((ρChart x₀ / (1 - x₀ ⬝ᵥ x₀)) • x₀ - p) ⬝ᵥ dph)) = -1 / 3 ∧
      f X₀ * ellipsoidFresnelTransmit κ σ α β S Sstar ρ X₀ * |κ| ^ (1 - 1) * |ω| /
        (g T₀ * h ^ 1 * (1 - h⁻¹ * ((ρChart x₀ / (1 - x₀ ⬝ᵥ x₀)) • x₀ - p) ⬝ᵥ dph)) = 1 / 3 ∧
      f X₀ * ellipsoidFresnelTransmit κ σ α β S Sstar ρ X₀ * |κ| ^ (1 - 1) * |ω| /
        (g T₀ * (1 - x₀ ⬝ᵥ x₀) * h ^ 1 *
          |1 - h⁻¹ * ((ρChart x₀ / (1 - x₀ ⬝ᵥ x₀)) • x₀ - p) ⬝ᵥ dph|) = 4 / 9 := by
  intro κ σ ε α β x₀ U₀ S Sstar f g ρ μ ρChart p h ω dph B CInv X₀ T₀
  let E := EuclideanSpace ℝ (Fin 2)
  have hK_sub : Metric.closedBall x₀ (1 / 4) ⊆ unitBall 1 := fun x hxK ↦ by
    rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hxK
    have hx0 := abs_le.mp (Real.dist_eq (x 0) (x₀ 0) ▸ hxK 0)
    have hval : 1 / 4 ≤ x 0 ∧ x 0 ≤ 3 / 4 := by simp only [x₀] at hx0; constructor <;> linarith
    rw [mem_unitBall_iff]; simp only [dotProduct, Fin.sum_univ_one]; nlinarith
  have hS_comp : IsCompact S :=
    (isCompact_closedBall x₀ (1 / 4)).image (continuous_hemisphereUnit 1 (by norm_num))
  have hU₀_sub : U₀ ⊆ unitBall 1 := Metric.ball_subset_closedBall.trans hK_sub
  have hUS : upperSphereUnit '' U₀ ⊆ S := Set.image_mono Metric.ball_subset_closedBall
  have hSstar_null : sphereMeasure 2 (Sstar \ interior Sstar) = 0 := by
    let u₁ : UnitSphere 2 := upperSphereUnit (fun _ ↦ 1 / 4)
    let u₂ : UnitSphere 2 := upperSphereUnit (fun _ ↦ 3 / 4)
    have hU_open := isOpen_upperSphereUnit_image (isOpen_ball : IsOpen U₀) hU₀_sub
    have hsub : Sstar \ interior Sstar ⊆ {u₁} ∪ {u₂} := by
      rintro u ⟨⟨x, hxK, rfl⟩, hu_not⟩
      have hx_not : x ∉ U₀ := fun hxU ↦ hu_not (interior_maximal hUS hU_open ⟨x, hxU, rfl⟩)
      rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hxK
      rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 4)] at hx_not
      push Not at hx_not; obtain ⟨i, hi⟩ := hx_not; rw [Fin.eq_zero i] at hi
      have hdist : dist (x 0) (x₀ 0) = 1 / 4 := le_antisymm (hxK 0) hi
      rw [Real.dist_eq] at hdist
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4) |>.mp hdist with h1 | h2
      · right; congr 1; ext j; rw [Fin.eq_zero j]; simp only [x₀] at h1; linarith
      · left; congr 1; ext j; rw [Fin.eq_zero j]; simp only [x₀] at h2; linarith
    have hsing : ∀ u : UnitSphere 2, sphereMeasure 2 {u} = 0 := fun u ↦
      measure_mono_null (fun z hz ↦ by
        rw [Set.mem_singleton_iff.mp hz]; change ⟪(u : E), (u : E)⟫_ℝ = 1
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow])
        (sphereMeasure_inner_eq_zero (by norm_num) u 1)
    exact measure_mono_null hsub (measure_union_null (hsing u₁) (hsing u₂))
  have hsep : ∀ x ∈ S, ∀ m' ∈ Sstar, κ + ε ≤ ⟪(x : E), (m' : E)⟫_ℝ := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hx_le := hK_sub hx; have hy_le := hK_sub hy
    rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hx hy
    have hx0 := (abs_le.mp (Real.dist_eq (x 0) (x₀ 0) ▸ hx 0)).1
    have hy0 := (abs_le.mp (Real.dist_eq (y 0) (x₀ 0) ▸ hy 0)).1; simp only [x₀] at hx0 hy0
    rw [upperSphereUnit_coe_of_le hx_le.le, upperSphereUnit_coe_of_le hy_le.le]
    simp_rw [upperSphereLift_def]; rw [liftVec_inner, dotProduct, Fin.sum_univ_one]
    have hmul1 : (1 / 4 : ℝ) * (1 / 4) ≤ x 0 * y 0 :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have hmul2 : 0 ≤ Real.sqrt (1 - x ⬝ᵥ x) * Real.sqrt (1 - y ⬝ᵥ y) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith [show κ + ε = 0 by norm_num [κ, ε]]
  have hsupp_self : ∀ z ∈ S, IsSupportingEllipsoid κ S ρ z z (3 / 2) := fun z _ ↦
    ⟨by norm_num, by rw [ellipsoidRadius_def, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere, one_pow]; norm_num [κ, ρ], fun y _ ↦ by
      have hden_pos := one_sub_mul_inner_pos_of_neg_one_lt_unit
        (by norm_num [κ] : -1 < κ) (by norm_num [κ] : κ < 0) z y
      dsimp only [ρ]; rw [ellipsoidRadius_def]
      exact (one_le_div hden_pos).mpr
        ((one_sub_mul_inner_le (by norm_num [κ] : κ < 0) z y).trans_eq (by norm_num [κ]))⟩
  have hrefr : IsEllipsoidRefractor κ S Sstar ρ :=
    ⟨continuousOn_const, fun z hz ↦ ⟨z, hz, 3 / 2, hsupp_self z hz⟩⟩
  have hrefMap_eq : ∀ y ∈ S, ∀ m' ∈ ellipsoidRefractorMap κ S Sstar ρ y, m' = y := by
    intro y _ m' ⟨hm'S, b', hb'⟩
    have hb'_eq := supporting_ellipsoid_b_eq (by norm_num [κ]) (by norm_num [κ]) hb'
    have hm'_le := hb'.2.2 m' hm'S
    rw [ellipsoidRadius_def, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere m', one_pow,
      le_div_iff₀ (by norm_num [κ] : (0 : ℝ) < 1 - κ * 1)] at hm'_le
    have hinner_ge : 1 ≤ ⟪(m' : E), (y : E)⟫_ℝ := by simp only [ρ, κ] at hb'_eq hm'_le; linarith
    have hsq : ‖(m' : E) - (y : E)‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere m', norm_eq_of_mem_sphere y, one_pow]; linarith
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by nlinarith [norm_nonneg ((m' : E) - (y : E))]) (norm_nonneg _))))
  have hDir_eq : ∀ y ∈ S, ellipsoidDirAt κ S Sstar ρ y = y := fun y hy ↦
    hrefMap_eq y hy _ (ellipsoidDirAt_mem_of_isEllipsoidRefractor hrefr hy)
  have htrans_eq : ∀ y ∈ S, ellipsoidFresnelTransmit κ σ α β S Sstar ρ y = 1 := fun y hy ↦ by
    rw [ellipsoidFresnelTransmit_def, hDir_eq y hy, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere y, one_pow, fresnelTransmit_def, fresnelReflect_def,
      fresnelP_one (by norm_num [κ]), fresnelQ_one (by norm_num [κ])]
    norm_num [σ]
  have hsol : IsEllipsoidWeakSolution κ σ α β S Sstar f μ ρ := by
    refine ⟨hrefr, fun ω' hω'_meas hω'_sub ↦ ?_⟩
    have htr_eq : ellipsoidTraceMap κ S Sstar ρ ω' = ω' := by
      ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · obtain ⟨hzS, m', hm'ω', hm'ref⟩ := (mem_ellipsoidTraceMap_iff ..).mp hz
        rwa [← hrefMap_eq z hzS m' hm'ref]
      · exact (mem_ellipsoidTraceMap_iff ..).mpr
          ⟨hω'_sub hz, z, hz, hω'_sub hz, 3 / 2, hsupp_self z (hω'_sub hz)⟩
    have hμ_eq : μ ω' = sphereMeasure 2 ω' := by
      simp only [μ]; rw [withDensity_apply _ hω'_meas, Measure.restrict_restrict_of_subset hω'_sub]
      simp [g]
    have hval_eq : ellipsoidRefractorMeasureVal κ σ α β S Sstar ρ f ω' =
        (sphereMeasure 2).real ω' := by
      rw [ellipsoidRefractorMeasureVal_def, htr_eq, setIntegral_congr_fun hω'_meas fun z hz ↦ by
        rw [htrans_eq z (hω'_sub hz), one_mul]]
      simp [Measure.real_def]
    rw [hμ_eq, hval_eq, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  obtain ⟨hx₀_mem, _, _, _, _, hdet_eq, _⟩ := counterexample_thm5_1_literal
  have hT₀_eq : T₀ = X₀ := hDir_eq X₀ (hUS ⟨x₀, hx₀_mem, rfl⟩)
  have ht_X₀ : ellipsoidFresnelTransmit κ σ α β S Sstar ρ X₀ = 1 :=
    htrans_eq X₀ (hUS ⟨x₀, hx₀_mem, rfl⟩)
  have hp0 : p = 0 := by
    change coordGrad ρChart x₀ = 0; funext i; rw [coordGrad_apply]; simp [ρChart, ρ]
  have hQ0 : normalRadicand x₀ (ρChart x₀) p = 1 := by
    rw [normalRadicand_def, hp0]; simp [ρChart, ρ]
  have ht0 : 0 < (ρChart x₀ / Real.sqrt (normalRadicand x₀ (ρChart x₀) p)) ^ 2 - (1 - κ ^ 2) := by
    rw [hQ0]; norm_num [ρChart, ρ, κ]
  have hh_val : h = 3 / 2 := by
    change refractorAuxH κ x₀ (ρChart x₀) p = 3 / 2
    rw [refractorAuxH_def, hQ0]; norm_num [ρChart, ρ, κ, refractionPhi_one]
  have hω_val : ω = -1 / 2 := by
    change refractorAuxOmega κ x₀ (ρChart x₀) p = -1 / 2
    rw [refractorAuxOmega_def, show refractorAuxH κ x₀ (ρChart x₀) p = 3 / 2 from hh_val, hp0]
    simp [ρChart, ρ]; norm_num
  have hdph0 : dph = 0 := by
    obtain ⟨-, -, hdph_eq⟩ := refractorAuxH_partials_eq (by norm_num [κ]) (by linarith [hQ0]) ht0
    change refractorGradPH κ x₀ (ρChart x₀) p = 0; rw [hdph_eq, hp0]; simp
  have hx₀_dot : x₀ ⬝ᵥ x₀ = 1 / 4 := by norm_num [x₀, dotProduct]
  refine ⟨hS_comp, hS_comp.isClosed, hSstar_null, hsep, hx₀_mem, hU₀_sub, hUS, hsol,
    contDiffAt_const, by rw [hω_val]; norm_num, by rw [hh_val, hp0, hdph0]; norm_num,
    hT₀_eq, ht_X₀, hdet_eq, ?_, ?_, ?_⟩
  · rw [hh_val, hω_val, hp0, hdph0, ht_X₀]; simp [κ, f, g, ρChart, ρ]; norm_num
  · rw [hh_val, hω_val, hp0, hdph0, ht_X₀]; simp [κ, f, g, ρChart, ρ]; norm_num
  · rw [hh_val, hω_val, hp0, hdph0, ht_X₀, hx₀_dot]; simp [κ, f, g, ρChart, ρ]; norm_num

end Papers.arxiv_2603_11092
