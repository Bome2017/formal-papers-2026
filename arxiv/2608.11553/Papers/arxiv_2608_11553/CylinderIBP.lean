module

/- Source paper attribution (adapted work):
Title: Pure-swirl loss of boundedness under $L^1_tL^2_x$ forcing: exact mixed-norm ranges
Authors: Hugo Beirão da Veiga, Jiaqi Yang
Source: arXiv:2608.11553 (August 2026), https://arxiv.org/abs/2608.11553
Copyright: Copyright (c) 2026 Hugo Beirão da Veiga, Jiaqi Yang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2608_11553.WeakSpaces
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Cylindrical Integration by Parts and Boundary Vanishing Identities

Fubini and one-dimensional fundamental theorem of calculus integration-by-parts identities on the
unit circular cylinder $D = B_2(0, 1) \times (0, 1)$: orthogonality of $H$ to gradients of $C^1$
potentials, and integration by parts of $\int_D \Delta v \cdot u\,dx$ against $V$ under mixed
no-slip ($\Gamma_V$) and free-slip ($\Gamma_H$) boundary conditions.

## Main declarations

* `setIntegral_inner_gradient_eq_zero_of_scriptV`
* `setIntegral_inner_gradient_eq_zero_of_mem_H`
* `setIntegral_inner_laplacian_eq_neg_velGradPairing_of_scriptV`
* `setIntegral_inner_laplacian_eq_neg_velGradPairing_of_mem_V`

## Source correspondence (`main.tex`)

* Section 4 (`\label{prop:extension}` pressure and viscous boundary-term vanishing):
  `setIntegral_inner_gradient_eq_zero_of_mem_H`,
  `setIntegral_inner_laplacian_eq_neg_velGradPairing_of_mem_V`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_11553

open EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace Laplacian
  MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### Integration by parts on the cylinder `D` via Fubini + 1D FTC -/

private noncomputable def cylVec3Equiv2 : Vec3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

private noncomputable def cylVec3Equiv0 : Vec3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

private lemma cylVec3Equiv2_apply (x : Vec3) : cylVec3Equiv2 x = (x 2, (x 0, x 1)) := rfl

private lemma cylVec3Equiv0_apply (x : Vec3) : cylVec3Equiv0 x = (x 0, (x 1, x 2)) := rfl

private lemma cylVec3Equiv2_symm_apply (p : ℝ × (ℝ × ℝ)) :
    cylVec3Equiv2.symm p = WithLp.toLp 2 ![p.2.1, p.2.2, p.1] := by
  apply cylVec3Equiv2.injective
  rw [cylVec3Equiv2.apply_symm_apply, cylVec3Equiv2_apply]
  rfl

private lemma cylVec3Equiv0_symm_apply (p : ℝ × (ℝ × ℝ)) :
    cylVec3Equiv0.symm p = WithLp.toLp 2 ![p.1, p.2.1, p.2.2] := by
  apply cylVec3Equiv0.injective
  rw [cylVec3Equiv0.apply_symm_apply, cylVec3Equiv0_apply]
  rfl

private lemma measurePreserving_cylVec3Equiv (k : Fin 3) :
    MeasurePreserving
      (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) k)).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow))
      (volume : Measure Vec3)
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) k
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  have h4 := (h3.comp h2).comp h1
  refine ⟨?_, ?_⟩
  · exact ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      MeasurableEquiv.finTwoArrow).measurable.comp
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) k).measurable.comp
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable))
  · have heq : ⇑(((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) k)).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)) =
        (Prod.map id (⇑MeasurableEquiv.finTwoArrow) ∘
          ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) k)) ∘
          ⇑(MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm := rfl
    rw [heq]
    simpa [Measure.volume_eq_prod] using h4.map_eq

private lemma measurePreserving_cylVec3Equiv2 :
    MeasurePreserving cylVec3Equiv2 (volume : Measure Vec3)
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) :=
  measurePreserving_cylVec3Equiv 2

private lemma measurePreserving_cylVec3Equiv0 :
    MeasurePreserving cylVec3Equiv0 (volume : Measure Vec3)
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) :=
  measurePreserving_cylVec3Equiv 0

private lemma setIntegral_fderiv_cylBasisZ_eq_zero {U : Set Vec3} (hU : IsOpen U)
    (hc : cylinderClosure ⊆ U) {g : Vec3 → ℝ} (hg : ContDiffOn ℝ 1 g U)
    (hH : ∀ x ∈ horizontalBoundary, g x = 0) :
    ∫ x in cylinderSet, fderiv ℝ g x TauCeti.PDE.cylBasisZ = 0 := by
  have hcont_fd : ContinuousOn (fun x ↦ fderiv ℝ g x TauCeti.PDE.cylBasisZ) U :=
    (hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hint : IntegrableOn (fun x ↦ fderiv ℝ g x TauCeti.PDE.cylBasisZ) cylinderSet volume :=
    integrableOn_cyl_of_continuousOn hc hcont_fd
  let S2 : Set (ℝ × ℝ) := {xy : ℝ × ℝ | xy.1 ^ 2 + xy.2 ^ 2 < 1}
  let Dsplit : Set (ℝ × (ℝ × ℝ)) := Ioo (0 : ℝ) 1 ×ˢ S2
  have hpre : cylinderSet = cylVec3Equiv2 ⁻¹' Dsplit := by
    ext x
    simp only [mem_cylinderSet_iff, mem_preimage, Dsplit, mem_prod, mem_Ioo, S2, mem_ofPred_eq,
      cylVec3Equiv2_apply]
    have hrad_lt : TauCeti.PDE.cylRadius x < 1 ↔ x 0 ^ 2 + x 1 ^ 2 < 1 := by
      rw [TauCeti.PDE.cylRadius_def, Real.sqrt_lt' one_pos]; norm_num
    rw [hrad_lt]; tauto
  have hmp := measurePreserving_cylVec3Equiv2
  have hint_prod : IntegrableOn (fun p ↦ fderiv ℝ g (cylVec3Equiv2.symm p) TauCeti.PDE.cylBasisZ)
      Dsplit ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
    have heq : (fun x ↦ fderiv ℝ g x TauCeti.PDE.cylBasisZ) =
        (fun p ↦ fderiv ℝ g (cylVec3Equiv2.symm p) TauCeti.PDE.cylBasisZ) ∘ cylVec3Equiv2 :=
      funext fun x ↦ by simp
    rw [hpre, heq] at hint
    exact (hmp.integrableOn_comp_preimage cylVec3Equiv2.measurableEmbedding).mp hint
  have heq_vol :
      ∫ x in cylinderSet, fderiv ℝ g x TauCeti.PDE.cylBasisZ =
        ∫ p in Dsplit, fderiv ℝ g (cylVec3Equiv2.symm p) TauCeti.PDE.cylBasisZ
          ∂((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
    have heq : (fun x ↦ fderiv ℝ g x TauCeti.PDE.cylBasisZ) =
        fun x ↦ fderiv ℝ g (cylVec3Equiv2.symm (cylVec3Equiv2 x)) TauCeti.PDE.cylBasisZ :=
      funext fun x ↦ by simp
    conv_lhs => rw [hpre, heq]
    exact hmp.setIntegral_preimage_emb (E := ℝ) cylVec3Equiv2.measurableEmbedding
      (fun p ↦ fderiv ℝ g (cylVec3Equiv2.symm p) TauCeti.PDE.cylBasisZ) Dsplit
  have hint_prod' : Integrable
      (Function.uncurry fun z xy ↦
        fderiv ℝ g (cylVec3Equiv2.symm (z, xy)) TauCeti.PDE.cylBasisZ)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict S2)) := by
    change Integrable (fun p : ℝ × (ℝ × ℝ) ↦
        fderiv ℝ g (cylVec3Equiv2.symm p) TauCeti.PDE.cylBasisZ)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict S2))
    rw [Measure.prod_restrict (s := Ioo (0 : ℝ) 1) (t := S2)]; exact hint_prod
  rw [heq_vol, setIntegral_prod _ hint_prod, integral_integral_swap hint_prod']
  refine setIntegral_eq_zero_of_forall_eq_zero fun xy hxy ↦ ?_
  have hxy_rad : xy.1 ^ 2 + xy.2 ^ 2 < 1 := hxy
  let γ : ℝ → Vec3 := fun z ↦ cylVec3Equiv2.symm (z, xy)
  have hγ_mem : ∀ z ∈ Icc (0 : ℝ) 1, γ z ∈ cylinderClosure := fun z hz ↦ by
    refine ⟨?_, ?_, ?_⟩
    · rw [TauCeti.PDE.cylRadius_def]
      change Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2) ≤ 1
      simpa [γ, cylVec3Equiv2_symm_apply] using (Real.sqrt_le_one).mpr hxy_rad.le
    · simpa [γ, cylVec3Equiv2_symm_apply] using hz.1
    · simpa [γ, cylVec3Equiv2_symm_apply] using hz.2
  have hγ_deriv : ∀ z ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ g (γ t)) (fderiv ℝ g (γ z) TauCeti.PDE.cylBasisZ) z := fun z hz ↦ by
    rw [uIcc_of_le zero_le_one] at hz
    have hdiff : DifferentiableAt ℝ g (γ z) :=
      (hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hc (hγ_mem z hz)))
    have hline : HasDerivAt γ TauCeti.PDE.cylBasisZ z := by
      let v₀ : Vec3 := WithLp.toLp 2 ![xy.1, xy.2, (0 : ℝ)]
      have hconst : HasDerivAt (fun _ : ℝ ↦ v₀) 0 z := hasDerivAt_const z _
      have hsm : HasDerivAt (fun t : ℝ ↦ t • TauCeti.PDE.cylBasisZ) TauCeti.PDE.cylBasisZ z := by
        simpa using (hasDerivAt_id z).smul_const TauCeti.PDE.cylBasisZ
      have heq_γ : γ = fun t ↦ v₀ + t • TauCeti.PDE.cylBasisZ := by
        ext t i; fin_cases i <;> simp [γ, v₀, cylVec3Equiv2_symm_apply]
      rw [heq_γ]; simpa using hconst.fun_add hsm
    exact hdiff.hasFDerivAt.comp_hasDerivAt z hline
  have hγ_cont : ContinuousOn (fun z ↦ fderiv ℝ g (γ z) TauCeti.PDE.cylBasisZ) (Icc 0 1) := by
    have hcont_γ : Continuous γ := by
      have heq_γ : γ = fun z : ℝ ↦ WithLp.toLp 2 ![xy.1, xy.2, z] := by
        ext z i; fin_cases i <;> simp [γ, cylVec3Equiv2_symm_apply]
      rw [heq_γ]
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
      fin_cases i <;> [exact continuous_const; exact continuous_const; exact continuous_id]
    exact hcont_fd.comp hcont_γ.continuousOn fun z hz ↦ hc (hγ_mem z hz)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv
    (hγ_cont.intervalIntegrable_of_Icc zero_le_one)
  have h0_mem : γ 0 ∈ horizontalBoundary := ⟨by
    rw [TauCeti.PDE.cylRadius_def]
    simpa [γ, cylVec3Equiv2_symm_apply, Real.sqrt_lt' one_pos] using hxy_rad,
    Or.inl (by simp [γ, cylVec3Equiv2_symm_apply])⟩
  have h1_mem : γ 1 ∈ horizontalBoundary := ⟨by
    rw [TauCeti.PDE.cylRadius_def]
    simpa [γ, cylVec3Equiv2_symm_apply, Real.sqrt_lt' one_pos] using hxy_rad,
    Or.inr (by simp [γ, cylVec3Equiv2_symm_apply])⟩
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hftc,
    hH _ h1_mem, hH _ h0_mem, sub_zero]

private lemma setIntegral_fderiv_single_zero_eq_zero {U : Set Vec3} (hU : IsOpen U)
    (hc : cylinderClosure ⊆ U) {g : Vec3 → ℝ} (hg : ContDiffOn ℝ 1 g U)
    (hV : ∀ x ∈ verticalBoundary, g x = 0) :
    ∫ x in cylinderSet, fderiv ℝ g x (single 0 (1 : ℝ)) = 0 := by
  have hcont_fd : ContinuousOn (fun x ↦ fderiv ℝ g x (single 0 (1 : ℝ))) U :=
    (hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hint : IntegrableOn (fun x ↦ fderiv ℝ g x (single 0 (1 : ℝ))) cylinderSet volume :=
    integrableOn_cyl_of_continuousOn hc hcont_fd
  let S0 : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  let Dsplit : Set (ℝ × (ℝ × ℝ)) :=
    {p : ℝ × (ℝ × ℝ) | p.2 ∈ S0 ∧ |p.1| < Real.sqrt (1 - p.2.1 ^ 2)}
  have hDsplit_meas : MeasurableSet Dsplit :=
    ((measurableSet_Ioo.prod measurableSet_Ioo).preimage measurable_snd).inter
      (measurableSet_lt continuous_fst.abs.measurable
        ((continuous_const.sub ((continuous_fst.comp continuous_snd).pow 2)).sqrt).measurable)
  have hpre : cylinderSet = cylVec3Equiv0 ⁻¹' Dsplit := by
    ext x
    simp only [mem_cylinderSet_iff, mem_preimage, Dsplit, mem_ofPred_eq, cylVec3Equiv0_apply,
      S0, mem_prod, mem_Ioo]
    have hrad_lt : TauCeti.PDE.cylRadius x < 1 ↔ x 0 ^ 2 + x 1 ^ 2 < 1 := by
      rw [TauCeti.PDE.cylRadius_def, Real.sqrt_lt' one_pos]; norm_num
    rw [hrad_lt]
    constructor
    · rintro ⟨hxy, hz1, hz2⟩
      have hx1_sq : x 1 ^ 2 < 1 := by nlinarith [sq_nonneg (x 0)]
      have hlt : |x 0| < Real.sqrt (1 - x 1 ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt_sqrt_iff (sq_nonneg _)]; linarith
      exact ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨hz1, hz2⟩⟩, hlt⟩
    · rintro ⟨⟨⟨_, _⟩, ⟨hz1, hz2⟩⟩, hlt⟩
      have hpos : 0 ≤ 1 - x 1 ^ 2 := by nlinarith
      have hsq : x 0 ^ 2 < 1 - x 1 ^ 2 := by
        rw [← sq_abs (x 0)]
        have hlt2 := sq_lt_sq' (by linarith [abs_nonneg (x 0), Real.sqrt_nonneg (1 - x 1 ^ 2)]) hlt
        rwa [Real.sq_sqrt hpos] at hlt2
      exact ⟨by linarith, hz1, hz2⟩
  have hmp := measurePreserving_cylVec3Equiv0
  have heq_fn : (fun x ↦ fderiv ℝ g x (single 0 (1 : ℝ))) =
      (fun p ↦ fderiv ℝ g (cylVec3Equiv0.symm p) (single 0 (1 : ℝ))) ∘ cylVec3Equiv0 :=
    funext fun x ↦ by simp
  have hint_prod : Integrable (fun p : ℝ × (ℝ × ℝ) ↦
      Dsplit.indicator (fun q ↦ fderiv ℝ g (cylVec3Equiv0.symm q) (single 0 (1 : ℝ))) p)
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
    rw [hpre, heq_fn] at hint
    exact ((hmp.integrableOn_comp_preimage cylVec3Equiv0.measurableEmbedding).mp
      hint).integrable_indicator hDsplit_meas
  have heq_vol :
      ∫ x in cylinderSet, fderiv ℝ g x (single 0 (1 : ℝ)) =
        ∫ p : ℝ × (ℝ × ℝ),
          Dsplit.indicator (fun q ↦ fderiv ℝ g (cylVec3Equiv0.symm q) (single 0 (1 : ℝ))) p
            ∂((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
    have heq' : (fun x ↦ fderiv ℝ g x (single 0 (1 : ℝ))) =
        fun x ↦ fderiv ℝ g (cylVec3Equiv0.symm (cylVec3Equiv0 x)) (single 0 (1 : ℝ)) :=
      funext fun x ↦ by simp
    conv_lhs => rw [hpre, heq']
    have hpre_int := hmp.setIntegral_preimage_emb cylVec3Equiv0.measurableEmbedding
      (fun q ↦ fderiv ℝ g (cylVec3Equiv0.symm q) (single 0 (1 : ℝ))) Dsplit
    rw [hpre_int, integral_indicator hDsplit_meas]
  rw [heq_vol, integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun yz ↦ ?_)
  change ∫ t : ℝ, Dsplit.indicator
    (fun q ↦ fderiv ℝ g (cylVec3Equiv0.symm q) (single 0 (1 : ℝ))) (t, yz) = 0
  by_cases hyz : yz ∈ S0
  · let L : ℝ := Real.sqrt (1 - yz.1 ^ 2)
    have hL_pos : 0 < L := Real.sqrt_pos.mpr (by nlinarith [hyz.1.1, hyz.1.2])
    have hind_eq :
        (fun t : ℝ ↦ Dsplit.indicator (fun q ↦ fderiv ℝ g (cylVec3Equiv0.symm q) (single 0 (1 : ℝ)))
          (t, yz)) =
          (Ioo (-L) L).indicator
            (fun t ↦ fderiv ℝ g (cylVec3Equiv0.symm (t, yz)) (single 0 (1 : ℝ))) := by
      ext t
      have hmem : (t, yz) ∈ Dsplit ↔ t ∈ Ioo (-L) L := by
        simp only [Dsplit, mem_ofPred_eq, hyz, true_and, mem_Ioo, abs_lt, L]
      by_cases ht : t ∈ Ioo (-L) L
      · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht]
      · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht]
    rw [hind_eq, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    let γ : ℝ → Vec3 := fun t ↦ cylVec3Equiv0.symm (t, yz)
    have hLsq : L ^ 2 = 1 - yz.1 ^ 2 := Real.sq_sqrt (by nlinarith [hyz.1.1, hyz.1.2])
    have hγ_mem : ∀ t ∈ Icc (-L) L, γ t ∈ cylinderClosure := fun t ht ↦ by
      refine ⟨?_, ?_, ?_⟩
      · rw [TauCeti.PDE.cylRadius_def]
        have htsq : t ^ 2 ≤ L ^ 2 := by nlinarith [ht.1, ht.2]
        simpa [γ, cylVec3Equiv0_symm_apply, Real.sqrt_le_one] using show t ^ 2 + yz.1 ^ 2 ≤ 1 by
          linarith
      · simpa [γ, cylVec3Equiv0_symm_apply] using hyz.2.1.le
      · simpa [γ, cylVec3Equiv0_symm_apply] using hyz.2.2.le
    have hγ_deriv : ∀ t ∈ uIcc (-L) L,
        HasDerivAt (fun s ↦ g (γ s)) (fderiv ℝ g (γ t) (single 0 (1 : ℝ))) t := fun t ht ↦ by
      rw [uIcc_of_le (by linarith)] at ht
      have hdiff : DifferentiableAt ℝ g (γ t) :=
        (hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hc (hγ_mem t ht)))
      have hline : HasDerivAt γ (single 0 (1 : ℝ)) t := by
        let v₀ : Vec3 := WithLp.toLp 2 ![(0 : ℝ), yz.1, yz.2]
        let e₀ : Vec3 := single (0 : Fin 3) (1 : ℝ)
        have hconst : HasDerivAt (fun _ : ℝ ↦ v₀) 0 t := hasDerivAt_const t _
        have hsm : HasDerivAt (fun s : ℝ ↦ s • e₀) e₀ t := by
          simpa using (hasDerivAt_id t).smul_const e₀
        have heq_γ : γ = fun s ↦ v₀ + s • e₀ := by
          ext s i; fin_cases i <;> simp [γ, v₀, e₀, cylVec3Equiv0_symm_apply]
        rw [heq_γ]; simpa [e₀] using hconst.fun_add hsm
      exact hdiff.hasFDerivAt.comp_hasDerivAt t hline
    have hγ_cont : ContinuousOn (fun t ↦ fderiv ℝ g (γ t) (single 0 (1 : ℝ))) (Icc (-L) L) := by
      have hcont_γ : Continuous γ := by
        have heq_γ : γ = fun t : ℝ ↦ WithLp.toLp 2 ![t, yz.1, yz.2] := by
          ext t i; fin_cases i <;> simp [γ, cylVec3Equiv0_symm_apply]
        rw [heq_γ]
        refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
        fin_cases i <;> [exact continuous_id; exact continuous_const; exact continuous_const]
      exact hcont_fd.comp hcont_γ.continuousOn fun t ht ↦ hc (hγ_mem t ht)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv
      (hγ_cont.intervalIntegrable_of_Icc (by linarith))
    have hnegL_mem : γ (-L) ∈ verticalBoundary := ⟨by
      rw [TauCeti.PDE.cylRadius_def]
      have h1 : (-L) ^ 2 + yz.1 ^ 2 = 1 := by rw [neg_sq, hLsq]; ring
      simpa [γ, cylVec3Equiv0_symm_apply] using congrArg Real.sqrt h1,
      by simpa [γ, cylVec3Equiv0_symm_apply] using hyz.2.1,
      by simpa [γ, cylVec3Equiv0_symm_apply] using hyz.2.2⟩
    have hposL_mem : γ L ∈ verticalBoundary := ⟨by
      rw [TauCeti.PDE.cylRadius_def]
      have h1 : L ^ 2 + yz.1 ^ 2 = 1 := by rw [hLsq]; ring
      simpa [γ, cylVec3Equiv0_symm_apply] using congrArg Real.sqrt h1,
      by simpa [γ, cylVec3Equiv0_symm_apply] using hyz.2.1,
      by simpa [γ, cylVec3Equiv0_symm_apply] using hyz.2.2⟩
    rw [hftc, hV _ hposL_mem, hV _ hnegL_mem, sub_zero]
  · have hind_zero :
        (fun t : ℝ ↦ Dsplit.indicator (fun q ↦ fderiv ℝ g (cylVec3Equiv0.symm q) (single 0 (1 : ℝ)))
          (t, yz)) = fun _ ↦ (0 : ℝ) := by
      ext t
      exact Set.indicator_of_notMem (M := ℝ) (fun (h : (t, yz) ∈ Dsplit) ↦ hyz h.1) _
    rw [hind_zero, integral_zero]

private noncomputable def swap01 : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) (1 : Fin 3))

private lemma swap01_apply (x : Vec3) :
    swap01 x = WithLp.toLp 2 ![x 1, x 0, x 2] := by
  ext i
  fin_cases i
  · simp [swap01, LinearIsometryEquiv.piLpCongrLeft_apply]
  · simp [swap01, LinearIsometryEquiv.piLpCongrLeft_apply]
  · change x (Equiv.swap (0 : Fin 3) 1 2) = x 2
    rfl

private lemma swap01_cylRadius (x : Vec3) :
    TauCeti.PDE.cylRadius (swap01 x) = TauCeti.PDE.cylRadius x := by
  rw [TauCeti.PDE.cylRadius_def, TauCeti.PDE.cylRadius_def, swap01_apply]
  congr 1; simp [add_comm]

private lemma setIntegral_fderiv_single_one_eq_zero {U : Set Vec3} (hU : IsOpen U)
    (hc : cylinderClosure ⊆ U) {g : Vec3 → ℝ} (hg : ContDiffOn ℝ 1 g U)
    (hV : ∀ x ∈ verticalBoundary, g x = 0) :
    ∫ x in cylinderSet, fderiv ℝ g x (single 1 (1 : ℝ)) = 0 := by
  let g' : Vec3 → ℝ := g ∘ swap01
  let U' : Set Vec3 := swap01 ⁻¹' U
  have hU' : IsOpen U' := hU.preimage swap01.continuous
  have hc' : cylinderClosure ⊆ U' := fun x hx ↦ hc ⟨by
    rw [swap01_cylRadius]; exact hx.1, by simp [swap01_apply, hx.2.1],
    by simp [swap01_apply, hx.2.2]⟩
  have hg' : ContDiffOn ℝ 1 g' U' :=
    hg.comp swap01.toContinuousLinearEquiv.contDiff.contDiffOn (mapsTo_preimage _ _)
  have hV' : ∀ x ∈ verticalBoundary, g' x = 0 := fun x hx ↦ hV (swap01 x) ⟨by
    rw [swap01_cylRadius]; exact hx.1, by simp [swap01_apply, hx.2.1],
    by simp [swap01_apply, hx.2.2]⟩
  have h0 := setIntegral_fderiv_single_zero_eq_zero hU' hc' hg' hV'
  have hmp : MeasurePreserving swap01 volume volume := swap01.measurePreserving
  have hpre : swap01 ⁻¹' cylinderSet = cylinderSet := by
    ext x
    have hx2 : (swap01 x) 2 = x 2 := by simp [swap01_apply]
    simp only [mem_preimage, mem_cylinderSet_iff, swap01_cylRadius, hx2]
  have hfderiv_eq : ∀ x ∈ cylinderSet,
      fderiv ℝ g' x (single 0 (1 : ℝ)) = fderiv ℝ g (swap01 x) (single 1 (1 : ℝ)) := by
    intro x hx
    have hdiff : DifferentiableAt ℝ g (swap01 x) :=
      (hg.differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (hc (cylinderSet_subset_cylinderClosure (by rwa [← hpre] at hx))))
    have hcomp := hdiff.hasFDerivAt.comp x swap01.toContinuousLinearEquiv.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    congr 1; ext i; fin_cases i <;> simp [swap01_apply]
  rw [setIntegral_congr_fun measurableSet_cylinderSet hfderiv_eq] at h0
  have hset_eq :
      ∫ x in cylinderSet, fderiv ℝ g (swap01 x) (single 1 (1 : ℝ)) =
        ∫ y in cylinderSet, fderiv ℝ g y (single 1 (1 : ℝ)) := by
    conv_lhs => rw [← hpre]
    exact hmp.setIntegral_preimage_emb swap01.toHomeomorph.measurableEmbedding
      (fun y ↦ fderiv ℝ g y (single 1 (1 : ℝ))) cylinderSet
  linarith

private lemma setIntegral_fderiv_coord_eq_zero {U : Set Vec3} (hU : IsOpen U)
    (hc : cylinderClosure ⊆ U) {g : Vec3 → ℝ} (hg : ContDiffOn ℝ 1 g U) (j : Fin 3)
    (hV : j ≠ 2 → ∀ x ∈ verticalBoundary, g x = 0)
    (hH : j = 2 → ∀ x ∈ horizontalBoundary, g x = 0) :
    ∫ x in cylinderSet, fderiv ℝ g x (single j (1 : ℝ)) = 0 := by
  fin_cases j
  · exact setIntegral_fderiv_single_zero_eq_zero hU hc hg (hV (by decide))
  · exact setIntegral_fderiv_single_one_eq_zero hU hc hg (hV (by decide))
  · have hsingle : (single (2 : Fin 3) (1 : ℝ)) = TauCeti.PDE.cylBasisZ := by
      ext k; fin_cases k <;>
        simp [TauCeti.PDE.cylBasisZ_zero, TauCeti.PDE.cylBasisZ_one, TauCeti.PDE.cylBasisZ_two]
    have hZ := setIntegral_fderiv_cylBasisZ_eq_zero hU hc hg (hH rfl)
    change ∫ x in cylinderSet, fderiv ℝ g x (single (2 : Fin 3) (1 : ℝ)) = 0
    rwa [hsingle]

/-- Orthogonality $\int_D \psi \cdot \nabla q\,dx = 0$ for $\psi \in \mathscr{V}$ and $q \in
C^1(\overline{D})$. -/
theorem setIntegral_inner_gradient_eq_zero_of_scriptV (ψ : scriptV) {U : Set Vec3}
    (hU : IsOpen U) (hc : cylinderClosure ⊆ U) {q : Vec3 → ℝ} (hq : ContDiffOn ℝ 1 q U) :
    ∫ x in cylinderSet, ⟪(ψ : Vec3 → Vec3) x, ∇ q x⟫_ℝ = 0 := by
  obtain ⟨⟨U₁, hU₁, hc₁, hcd₁⟩, hdiv, hV, hH⟩ := ψ.2
  let U₀ : Set Vec3 := U₁ ∩ U
  have hU₀ : IsOpen U₀ := hU₁.inter hU
  have hc₀ : cylinderClosure ⊆ U₀ := subset_inter hc₁ hc
  have hcomp_term (j : Fin 3) :
      ∫ x in cylinderSet, fderiv ℝ (fun y ↦ q y * (ψ : Vec3 → Vec3) y j) x (single j (1 : ℝ)) =
        0 := by
    have hcd : ContDiffOn ℝ 1 (fun y ↦ q y * (ψ : Vec3 → Vec3) y j) U₀ :=
      (hq.mono inter_subset_right).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn
          (hcd₁.of_le (WithTop.coe_le_coe.mpr le_top))).mono inter_subset_left)
    refine setIntegral_fderiv_coord_eq_zero hU₀ hc₀ hcd j
      (fun _ x hx ↦ by simp [hV x hx]) (fun hj x hx ↦ ?_)
    have hz : (ψ : Vec3 → Vec3) x 2 = 0 := by
      have h := hH x hx
      have hinner2 : ⟪(ψ : Vec3 → Vec3) x, TauCeti.PDE.cylBasisZ⟫_ℝ = (ψ : Vec3 → Vec3) x 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [TauCeti.PDE.cylBasisZ_zero, TauCeti.PDE.cylBasisZ_one, TauCeti.PDE.cylBasisZ_two]
      rcases hx.2 with hx0 | hx1
      · rw [horizontalNormal_zero hx0, inner_neg_right, hinner2, neg_eq_zero] at h; exact h
      · rw [horizontalNormal_one hx1, hinner2] at h; exact h
    rw [hj, hz, mul_zero]
  have hprod_eq : ∀ x ∈ cylinderSet,
      ⟪(ψ : Vec3 → Vec3) x, ∇ q x⟫_ℝ =
        ∑ j : Fin 3, fderiv ℝ (fun y ↦ q y * (ψ : Vec3 → Vec3) y j) x (single j (1 : ℝ)) := by
    intro x hx
    have hqx : DifferentiableAt ℝ q x :=
      (hq.differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (hc (cylinderSet_subset_cylinderClosure hx)))
    have hψx : DifferentiableAt ℝ (ψ : Vec3 → Vec3) x :=
      (hcd₁.differentiableOn (by simp)).differentiableAt
        (hU₁.mem_nhds (hc₁ (cylinderSet_subset_cylinderClosure hx)))
    have htr : ∑ j : Fin 3, fderiv ℝ (fun y ↦ (ψ : Vec3 → Vec3) y j) x (single j (1 : ℝ)) = 0 := by
      have hdivx := hdiv x hx
      rw [TauCeti.PDE.pointwiseDiv_apply] at hdivx
      let b := EuclideanSpace.basisFun (Fin 3) ℝ
      rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace, Fin.sum_univ_three] at hdivx
      have hbi (j : Fin 3) : b j = single j (1 : ℝ) := by
        ext k; simp [b, EuclideanSpace.basisFun_apply]
      have hcomp (j : Fin 3) :
          fderiv ℝ (fun y ↦ (ψ : Vec3 → Vec3) y j) x (single j (1 : ℝ)) =
            fderiv ℝ (ψ : Vec3 → Vec3) x (b j) j := by
        rw [hbi]
        have hf := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hψx.hasFDerivAt
        exact congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L (single j 1)) hf.fderiv
      simp_rw [Fin.sum_univ_three, hcomp]
      simpa [LinearMap.toMatrix_apply, b] using hdivx
    have hstep (j : Fin 3) :
        fderiv ℝ (fun y ↦ q y * (ψ : Vec3 → Vec3) y j) x (single j (1 : ℝ)) =
          ∇ q x j * (ψ : Vec3 → Vec3) x j +
            q x * fderiv ℝ (fun y ↦ (ψ : Vec3 → Vec3) y j) x (single j (1 : ℝ)) := by
      have hψj : DifferentiableAt ℝ (fun y ↦ (ψ : Vec3 → Vec3) y j) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hψx
      have hmul := hqx.hasFDerivAt.mul hψj.hasFDerivAt
      change (fderiv ℝ (q * fun y ↦ (ψ : Vec3 → Vec3) y j) x) (single j (1 : ℝ)) = _
      rw [hmul.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, ← inner_gradient_left]
      have h1 : ⟪∇ (fun y ↦ (ψ : Vec3 → Vec3) y j) x, single j (1 : ℝ)⟫_ℝ =
          fderiv ℝ (fun y ↦ (ψ : Vec3 → Vec3) y j) x (single j (1 : ℝ)) := by
        rw [inner_gradient_left]
      have h2 : ⟪∇ q x, single j (1 : ℝ)⟫_ℝ = ∇ q x j := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; fin_cases j <;> simp
      rw [h1, h2]
      ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, htr, mul_zero, add_zero,
      PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  have hint_j (j : Fin 3) :
      IntegrableOn (fun x ↦ fderiv ℝ (fun y ↦ q y * (ψ : Vec3 → Vec3) y j) x (single j (1 : ℝ)))
        cylinderSet volume := by
    have hcd : ContDiffOn ℝ 1 (fun y ↦ q y * (ψ : Vec3 → Vec3) y j) U₀ :=
      (hq.mono inter_subset_right).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn
          (hcd₁.of_le (WithTop.coe_le_coe.mpr le_top))).mono inter_subset_left)
    exact integrableOn_cyl_of_continuousOn hc₀
      ((hcd.continuousOn_fderiv_of_isOpen hU₀ le_rfl).clm_apply continuousOn_const)
  rw [setIntegral_congr_fun measurableSet_cylinderSet hprod_eq, integrable_sum_fin3 hint_j]
  simp [hcomp_term]

/-- Orthogonality $\int_D u \cdot \nabla q\,dx = 0$ for every $u \in H$ and $q \in
C^1(\overline{D})$. -/
theorem setIntegral_inner_gradient_eq_zero_of_mem_H (u : CylH) {U : Set Vec3} (hU : IsOpen U)
    (hc : cylinderClosure ⊆ U) {q : Vec3 → ℝ} (hq : ContDiffOn ℝ 1 q U) :
    ∫ x in cylinderSet, ⟪(u.1 : Vec3 → Vec3) x, ∇ q x⟫_ℝ = 0 := by
  have hgrad_memLp : MemLp (∇ q) 2 cylDomainMeas := by
    have hfd := hq.fderiv_of_isOpen hU (m := 0) (by norm_num)
    exact memLp_of_contDiffOn_open_cylinderClosure hU hc
      ((toDual ℝ Vec3).symm.contDiff.comp_contDiffOn hfd)
  let qLp : CylL2 := hgrad_memLp.toLp (∇ q)
  let Φ : CylL2 →L[ℝ] ℝ := innerSL ℝ qLp
  have hΦ_eq (w : CylL2) : Φ w = ∫ x in cylinderSet, ⟪(w : Vec3 → Vec3) x, ∇ q x⟫_ℝ := by
    simp only [Φ, innerSL_apply_apply]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_memLp.coeFn_toLp] with x hx
    rw [hx, real_inner_comm]
  have hzero_range : (LinearMap.range toCylL2ₗ : Set CylL2) ⊆ LinearMap.ker Φ.toLinearMap := by
    rintro _ ⟨ψ, rfl⟩
    change Φ (toCylL2ₗ ψ) = 0
    rw [hΦ_eq]
    have hcongr : ∫ x in cylinderSet, ⟪(toCylL2ₗ ψ : Vec3 → Vec3) x, ∇ q x⟫_ℝ =
        ∫ x in cylinderSet, ⟪(ψ : Vec3 → Vec3) x, ∇ q x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [toCylL2ₗ_coeFn_ae ψ] with x hx
      rw [hx]
    rw [hcongr]
    exact setIntegral_inner_gradient_eq_zero_of_scriptV ψ hU hc hq
  have hcl : (u.1 : CylL2) ∈ closure (Set.range toCylL2ₗ) := by
    have hu : (u.1 : CylL2) ∈ ((LinearMap.range toCylL2ₗ).topologicalClosure : Set CylL2) := u.2
    rwa [Submodule.topologicalClosure_coe, LinearMap.coe_range] at hu
  have hker : u.1 ∈ LinearMap.ker Φ.toLinearMap :=
    closure_minimal hzero_range Φ.isClosed_ker hcl
  rw [← hΦ_eq u.1]
  exact hker

/-- Viscous integration by parts $\int_D \Delta v \cdot \psi\,dx = -\int_D \nabla v :
\nabla \psi\,dx$ for $v \in C^2(\overline{D})$ satisfying the cylinder boundary conditions and
$\psi \in \mathscr{V}$. -/
theorem setIntegral_inner_laplacian_eq_neg_velGradPairing_of_scriptV {U : Set Vec3}
    (hU : IsOpen U) (hc : cylinderClosure ⊆ U) {v : Vec3 → Vec3} (hv : ContDiffOn ℝ 2 v U)
    (hv_bdry : SatisfiesCylinderBoundary v) (ψ : scriptV) :
    ∫ x in cylinderSet, ⟪Δ v x, (ψ : Vec3 → Vec3) x⟫_ℝ =
      -∫ x in cylinderSet,
        velGradPairing (velGradOfField v x) (velGradOfField (ψ : Vec3 → Vec3) x) := by
  obtain ⟨⟨U₁, hU₁, hc₁, hcd₁⟩, -, hV, hH⟩ := ψ.2
  let U₀ : Set Vec3 := U ∩ U₁
  have hU₀ : IsOpen U₀ := hU.inter hU₁
  have hc₀ : cylinderClosure ⊆ U₀ := subset_inter hc hc₁
  have hHU₀ : horizontalBoundary ⊆ U := horizontalBoundary_subset_cylinderClosure.trans hc
  have hdz := (satisfiesHorizontalFreeSlip_iff_derivZ hU hHU₀ (hv.differentiableOn
    (by simp))).mp hv_bdry.2
  have hψ_z : ∀ x ∈ horizontalBoundary, (ψ : Vec3 → Vec3) x 2 = 0 := fun x hx ↦ by
    have h := hH x hx
    have hinner2 : ⟪(ψ : Vec3 → Vec3) x, TauCeti.PDE.cylBasisZ⟫_ℝ = (ψ : Vec3 → Vec3) x 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [TauCeti.PDE.cylBasisZ_zero, TauCeti.PDE.cylBasisZ_one, TauCeti.PDE.cylBasisZ_two]
    rcases hx.2 with hx0 | hx1
    · rw [horizontalNormal_zero hx0, inner_neg_right, hinner2, neg_eq_zero] at h; exact h
    · rw [horizontalNormal_one hx1, hinner2] at h; exact h
  have hprod_cd (i j : Fin 3) : ContDiffOn ℝ 1
      (fun y ↦ (ψ : Vec3 → Vec3) y i * fderiv ℝ (fun z ↦ v z i) y (single j 1)) U₀ := by
    have hvi_cd : ContDiffOn ℝ 2 (fun z ↦ v z i) U :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hv
    have hdv_cd : ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ (fun z ↦ v z i) y (single j 1)) U :=
      (hvi_cd.fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply contDiffOn_const
    have hψi_cd : ContDiffOn ℝ 1 (fun y ↦ (ψ : Vec3 → Vec3) y i) U₁ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hcd₁).of_le
        (WithTop.coe_le_coe.mpr le_top)
    exact (hψi_cd.mono inter_subset_right).mul (hdv_cd.mono inter_subset_left)
  have hcomp_term (i j : Fin 3) :
      ∫ x in cylinderSet,
          fderiv ℝ (fun y ↦ (ψ : Vec3 → Vec3) y i * fderiv ℝ (fun z ↦ v z i) y (single j 1))
            x (single j 1) = 0 := by
    refine setIntegral_fderiv_coord_eq_zero hU₀ hc₀ (hprod_cd i j) j
      (fun _ x hx ↦ by simp [hV x hx]) (fun hj x hx ↦ ?_)
    have hdz' := hdz x hx
    have hψz' := hψ_z x hx
    have hsingle2 : (single (2 : Fin 3) (1 : ℝ)) = TauCeti.PDE.cylBasisZ := by
      ext k; fin_cases k <;>
        simp [TauCeti.PDE.cylBasisZ_zero, TauCeti.PDE.cylBasisZ_one, TauCeti.PDE.cylBasisZ_two]
    fin_cases i
    · change (ψ : Vec3 → Vec3) x 0 * fderiv ℝ (fun z ↦ v z 0) x (single j 1) = 0
      rw [hj, hsingle2, hdz'.2.1, mul_zero]
    · change (ψ : Vec3 → Vec3) x 1 * fderiv ℝ (fun z ↦ v z 1) x (single j 1) = 0
      rw [hj, hsingle2, hdz'.2.2, mul_zero]
    · change (ψ : Vec3 → Vec3) x 2 * fderiv ℝ (fun z ↦ v z 2) x (single j 1) = 0
      rw [hψz', zero_mul]
  have hptwise : ∀ x ∈ cylinderSet,
      ⟪Δ v x, (ψ : Vec3 → Vec3) x⟫_ℝ +
          velGradPairing (velGradOfField v x) (velGradOfField (ψ : Vec3 → Vec3) x) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          fderiv ℝ (fun y ↦ (ψ : Vec3 → Vec3) y i * fderiv ℝ (fun z ↦ v z i) y (single j 1))
            x (single j 1) := by
    intro x hx
    have hxU : x ∈ U := hc (cylinderSet_subset_cylinderClosure hx)
    have hxU₁ : x ∈ U₁ := hc₁ (cylinderSet_subset_cylinderClosure hx)
    have hv_at : ContDiffAt ℝ 2 v x := hv.contDiffAt (hU.mem_nhds hxU)
    have hψ_at : ContDiffAt ℝ 1 (ψ : Vec3 → Vec3) x :=
      (hcd₁.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (hU₁.mem_nhds hxU₁)
    have hlap_coord (i : Fin 3) :
        Δ v x i = ∑ j : Fin 3,
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z i) y (single j 1)) x (single j 1) := by
      let hb : OrthonormalBasis (Fin 3) ℝ Vec3 := EuclideanSpace.basisFun (Fin 3) ℝ
      have hdv_diff : DifferentiableAt ℝ (fderiv ℝ v) x :=
        (hv_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply hb hdv_diff]
      change (WithLp.ofLp (∑ j : Fin 3, (fderiv ℝ (fun y ↦ (fderiv ℝ v y) (hb j)) x) (hb j))) i = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hbj : hb j = single j (1 : ℝ) := by ext k; simp [hb, EuclideanSpace.basisFun_apply]
      rw [hbj]
      have hev_cl : (fun y ↦ fderiv ℝ (fun z ↦ v z i) y (single j 1)) =ᶠ[𝓝 x]
          fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) (fderiv ℝ v y (single j 1)) := by
        filter_upwards [hU.mem_nhds hxU] with y hy
        have hdy := (hv.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hy)
        have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y hdy.hasFDerivAt
        exact congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L (single j 1)) hcomp.fderiv
      rw [hev_cl.fderiv_eq]
      have hfd_apply : DifferentiableAt ℝ (fun y ↦ fderiv ℝ v y (single j 1)) x :=
        hdv_diff.clm_apply (differentiableAt_const _)
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hfd_apply.hasFDerivAt
      exact (congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L (single j 1)) hproj.fderiv).symm
    have hgrad_coord (f : Vec3 → ℝ) (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
        ∇ f x j = fderiv ℝ f x (single j 1) := by
      have hj : ∇ f x j = ⟪∇ f x, single j (1 : ℝ)⟫_ℝ := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; fin_cases j <;> simp
      rw [hj, inner_gradient_left]
    have hprod_ij (i j : Fin 3) :
        fderiv ℝ (fun y ↦ (ψ : Vec3 → Vec3) y i * fderiv ℝ (fun z ↦ v z i) y (single j 1))
            x (single j 1) =
          fderiv ℝ (fun y ↦ (ψ : Vec3 → Vec3) y i) x (single j 1) *
              fderiv ℝ (fun z ↦ v z i) x (single j 1) +
            (ψ : Vec3 → Vec3) x i *
              fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z i) y (single j 1)) x (single j 1) := by
      have hψi : DifferentiableAt ℝ (fun y ↦ (ψ : Vec3 → Vec3) y i) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
          (hψ_at.differentiableAt one_ne_zero)
      have hdvi : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z i) y (single j 1)) x := by
        have hvi_cd : ContDiffAt ℝ 2 (fun z ↦ v z i) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hv_at
        exact ((hvi_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero).clm_apply (differentiableAt_const _)
      have hmul := hψi.hasFDerivAt.mul hdvi.hasFDerivAt
      change (fderiv ℝ ((fun y ↦ (ψ : Vec3 → Vec3) y i) *
        fun y ↦ fderiv ℝ (fun z ↦ v z i) y (single j 1)) x) (single j 1) = _
      rw [hmul.fderiv]
      simp [add_comm, mul_comm]
    rw [PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial, velGradPairing_apply, velGradOfField_def]
    have hvi_diff (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ v y i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
        (hv_at.differentiableAt (by norm_num))
    have hψi_diff (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ (ψ : Vec3 → Vec3) y i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x (hψ_at.differentiableAt one_ne_zero)
    simp_rw [hlap_coord, Finset.mul_sum]
    have hsum_row (i : Fin 3) :
        (∑ j : Fin 3, (ψ : Vec3 → Vec3) x i *
            fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z i) y (single j 1)) x (single j 1)) +
          ∑ j : Fin 3, ∇ (fun y ↦ v y i) x j * ∇ (fun y ↦ (ψ : Vec3 → Vec3) y i) x j =
          ∑ j : Fin 3, fderiv ℝ (fun y ↦ (ψ : Vec3 → Vec3) y i *
            fderiv ℝ (fun z ↦ v z i) y (single j 1)) x (single j 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hgrad_coord _ (hvi_diff i) j, hgrad_coord _ (hψi_diff i) j, hprod_ij]
      ring
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hsum_row i
  have hint_lhs : IntegrableOn (fun x ↦ ⟪Δ v x, (ψ : Vec3 → Vec3) x⟫_ℝ) cylinderSet volume :=
    integrableOn_cyl_of_continuousOn hc₀
      (((hv.continuousOn_laplacian hU).mono inter_subset_left).inner
        (hcd₁.continuousOn.mono inter_subset_right))
  have hint_rhs :
      IntegrableOn
        (fun x ↦ velGradPairing (velGradOfField v x) (velGradOfField (ψ : Vec3 → Vec3) x))
        cylinderSet volume := by
    have hv_ij (i j : Fin 3) : ContinuousOn (fun x ↦ velGradOfField v x i j) U :=
      (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn
        (velGradOfField_contDiffOn_zero hU (hv.of_le (by norm_num))).continuousOn)
    have hψ_ij (i j : Fin 3) : ContinuousOn (fun x ↦ velGradOfField (ψ : Vec3 → Vec3) x i j) U₁ :=
      (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn
        (velGradOfField_contDiffOn_zero hU₁ (hcd₁.of_le (by simp))).continuousOn)
    exact integrableOn_cyl_of_continuousOn hc₀ (continuousOn_sum_fin3 fun i ↦
      continuousOn_sum_fin3 fun j ↦ ((hv_ij i j).mono inter_subset_left).mul
        ((hψ_ij i j).mono inter_subset_right))
  have hint_ij (i j : Fin 3) :
      IntegrableOn
        (fun x ↦ fderiv ℝ (fun y ↦ (ψ : Vec3 → Vec3) y i * fderiv ℝ (fun z ↦ v z i) y (single j 1))
          x (single j 1)) cylinderSet volume :=
    integrableOn_cyl_of_continuousOn hc₀
      (((hprod_cd i j).continuousOn_fderiv_of_isOpen hU₀ le_rfl).clm_apply continuousOn_const)
  have hint_i (i : Fin 3) :
      IntegrableOn (fun x ↦ ∑ j : Fin 3,
          fderiv ℝ (fun y ↦ (ψ : Vec3 → Vec3) y i * fderiv ℝ (fun z ↦ v z i) y (single j 1))
            x (single j 1)) cylinderSet volume := by
    have heq : (fun x ↦ ∑ j : Fin 3, fderiv ℝ (fun y ↦ (ψ : Vec3 → Vec3) y i *
        fderiv ℝ (fun z ↦ v z i) y (single j 1)) x (single j 1)) =
        fun x ↦ (fderiv ℝ (fun y ↦ (ψ : Vec3 → Vec3) y i * fderiv ℝ (fun z ↦ v z i) y
          (single 0 1)) x (single 0 1) +
        fderiv ℝ (fun y ↦ (ψ : Vec3 → Vec3) y i * fderiv ℝ (fun z ↦ v z i) y
          (single 1 1)) x (single 1 1)) +
        fderiv ℝ (fun y ↦ (ψ : Vec3 → Vec3) y i * fderiv ℝ (fun z ↦ v z i) y
          (single 2 1)) x (single 2 1) := by
      ext x; exact Fin.sum_univ_three _
    rw [heq]; exact ((hint_ij i 0).add (hint_ij i 1)).add (hint_ij i 2)
  have hsum_zero :
      ∫ x in cylinderSet, (⟪Δ v x, (ψ : Vec3 → Vec3) x⟫_ℝ +
          velGradPairing (velGradOfField v x) (velGradOfField (ψ : Vec3 → Vec3) x)) = 0 := by
    rw [setIntegral_congr_fun measurableSet_cylinderSet hptwise, integrable_sum_fin3 hint_i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integrable_sum_fin3 (hint_ij i)]
    exact Finset.sum_eq_zero fun j _ ↦ hcomp_term i j
  rw [integral_add hint_lhs hint_rhs] at hsum_zero
  linarith

/-- Viscous integration by parts $\int_D \Delta v \cdot u\,dx = -\int_D \nabla v : \nabla u\,dx$
extending by $H^1$-density from $\mathscr{V}$ to every $u \in V$. -/
theorem setIntegral_inner_laplacian_eq_neg_velGradPairing_of_mem_V {U : Set Vec3}
    (hU : IsOpen U) (hc : cylinderClosure ⊆ U) {v : Vec3 → Vec3} (hv : ContDiffOn ℝ 2 v U)
    (hv_bdry : SatisfiesCylinderBoundary v) (u : CylV) :
    ∫ x in cylinderSet, ⟪Δ v x, ((h1ToL2 u : CylL2) : Vec3 → Vec3) x⟫_ℝ =
      -∫ x in cylinderSet, velGradPairing (velGradOfField v x) (weakGrad u.1 x) := by
  let vH1 : CylH1Ambient := toCylH1OfContDiff hU hc (hv.of_le (by norm_num))
  have hΔ_memLp : MemLp (Δ v) 2 cylDomainMeas := by
    have hcont : ContinuousOn (Δ v) U := hv.continuousOn_laplacian hU
    have haes : AEStronglyMeasurable (Δ v) cylDomainMeas :=
      (hcont.aestronglyMeasurable hU.measurableSet).mono_measure
        (Measure.restrict_mono (cylinderSet_subset_cylinderClosure.trans hc) le_rfl)
    obtain ⟨C, hC⟩ := isCompact_cylinderClosure.exists_bound_of_continuousOn (hcont.mono hc)
    exact MemLp.of_bound haes C (by
      filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
      exact hC x (cylinderSet_subset_cylinderClosure hx))
  let ΔLp : CylL2 := hΔ_memLp.toLp (Δ v)
  let Φ : CylH1Ambient → ℝ := fun w ↦ ⟪ΔLp, cylH1Value w⟫_ℝ + cylH1GradInner vH1 w
  have hΦ_cont : Continuous Φ :=
    ((innerSL ℝ ΔLp).continuous.comp cylH1Value.continuous).add
      (continuous_cylH1GradInner_right vH1)
  have hΦ_eq (w : CylH1Ambient) :
      Φ w = (∫ x in cylinderSet, ⟪Δ v x, (cylH1Value w : Vec3 → Vec3) x⟫_ℝ) +
        ∫ x in cylinderSet, velGradPairing (velGradOfField v x) (weakGrad w x) := by
    have hae_Δ : ∀ᵐ x ∂volume, x ∈ cylinderSet →
        ⟪ΔLp x, (cylH1Value w : Vec3 → Vec3) x⟫_ℝ = ⟪Δ v x, (cylH1Value w : Vec3 → Vec3) x⟫_ℝ :=
      (ae_restrict_iff' measurableSet_cylinderSet).mp (by
        filter_upwards [hΔ_memLp.coeFn_toLp] with x hx
        rw [hx])
    have hae_grad : ∀ᵐ x ∂volume, x ∈ cylinderSet →
        velGradPairing (weakGrad vH1 x) (weakGrad w x) =
          velGradPairing (velGradOfField v x) (weakGrad w x) :=
      (ae_restrict_iff' measurableSet_cylinderSet).mp (by
        filter_upwards [weakGrad_toCylH1OfContDiff_ae hU hc (hv.of_le (by norm_num))] with x hx
        rw [hx])
    dsimp only [Φ]
    rw [L2.inner_def, cylH1GradInner_eq_integral]
    change (∫ x in cylinderSet, ⟪ΔLp x, (cylH1Value w : Vec3 → Vec3) x⟫_ℝ) +
        (∫ x in cylinderSet, velGradPairing (weakGrad vH1 x) (weakGrad w x)) = _
    rw [setIntegral_congr_ae measurableSet_cylinderSet hae_Δ,
      setIntegral_congr_ae measurableSet_cylinderSet hae_grad]
  have hzero_range : Set.range toCylH1ₗ ⊆ Φ ⁻¹' {(0 : ℝ)} := by
    rintro _ ⟨ψ, rfl⟩
    change Φ (toCylH1ₗ ψ) = 0
    rw [hΦ_eq, cylH1Value_toCylH1ₗ]
    have hae1 : ∀ᵐ x ∂volume, x ∈ cylinderSet →
        ⟪Δ v x, ((toCylL2ₗ ψ : CylL2) : Vec3 → Vec3) x⟫_ℝ = ⟪Δ v x, (ψ : Vec3 → Vec3) x⟫_ℝ :=
      (ae_restrict_iff' measurableSet_cylinderSet).mp (by
        filter_upwards [toCylL2ₗ_coeFn_ae ψ] with x hx
        rw [hx])
    have hae2 : ∀ᵐ x ∂volume, x ∈ cylinderSet →
        velGradPairing (velGradOfField v x) (weakGrad (toCylH1ₗ ψ) x) =
          velGradPairing (velGradOfField v x) (velGradOfField (ψ : Vec3 → Vec3) x) :=
      (ae_restrict_iff' measurableSet_cylinderSet).mp (by
        filter_upwards [weakGrad_toCylH1ₗ_ae ψ] with x hx
        rw [hx])
    rw [setIntegral_congr_ae measurableSet_cylinderSet hae1,
      setIntegral_congr_ae measurableSet_cylinderSet hae2,
      setIntegral_inner_laplacian_eq_neg_velGradPairing_of_scriptV hU hc hv hv_bdry ψ,
      neg_add_cancel]
  have hcl : (u.1 : CylH1Ambient) ∈ closure (Set.range toCylH1ₗ) := by
    have hu : (u.1 : CylH1Ambient) ∈
        ((LinearMap.range toCylH1ₗ).topologicalClosure : Set CylH1Ambient) := u.2
    rwa [Submodule.topologicalClosure_coe, LinearMap.coe_range] at hu
  have hΦ_zero : Φ u.1 = 0 :=
    closure_minimal hzero_range (isClosed_singleton.preimage hΦ_cont) hcl
  have hu_eq :
      (∫ x in cylinderSet, ⟪Δ v x, ((h1ToL2 u : CylL2) : Vec3 → Vec3) x⟫_ℝ) +
        (∫ x in cylinderSet, velGradPairing (velGradOfField v x) (weakGrad u.1 x)) = 0 := by
    have hval : ((h1ToL2 u : CylL2) : Vec3 → Vec3) = (cylH1Value u.1 : Vec3 → Vec3) := by
      dsimp only [h1ToL2]
      rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hval, ← hΦ_eq u.1, hΦ_zero]
  exact eq_neg_of_add_eq_zero_left hu_eq

end Papers.arxiv_2608_11553
