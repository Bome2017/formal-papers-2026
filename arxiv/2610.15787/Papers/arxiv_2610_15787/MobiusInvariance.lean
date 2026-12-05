/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Jarosław Mederski,
   "Explicit counterexamples to Frank-Loss optimizer conjectures for critical Dirac and vector
   Sobolev inequalities", arXiv:2610.15787, https://arxiv.org/abs/2610.15787. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15787.MobiusGroup

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Geometry.Euclidean.Inversion

/-!
# Möbius Conformal Invariance of the Vector Sobolev Quotient (Section 5)

This module formalizes Lemma `lem:vector-conformal-invariance` from Section 5 of
`arXiv:2610.15787` (`Frank_Loss_conjectures17.tex`):
1. `L^d` and `L^{d/2}` norm preservation for `MobiusTransform.pullbackOneForm` and
   `MobiusTransform.pullbackTwoForm` via Jacobian change of variables.
2. Smooth exterior-derivative commutation away from the pole, extension across the pole via
   `C_c^∞` density (`exists_contDiff_hasCompactSupport_tendsto_curlSpaceD`), invariance of weak
   `L^d` gradients, and conformal invariance of `gaugeSeminormD`, `curlNormD`, `R_d_v`, and `Q_d_v`.

## Source correspondence

* `Frank_Loss_conjectures17.tex` (Section 5, lines 971--1021):
  `lem:vector-conformal-invariance` and its consequence for scaling + `L^d`-gradient shifts.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_15787

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix Topology

/-! ### 1. Quasi-measure preservation, measurability, and `L^d`/`L^{d/2}` isometries -/

section LpIsometry

private lemma single_apply {n : ℕ} (i j : Fin n) (a : ℝ) :
    (EuclideanSpace.single i a : EuclideanSpace ℝ (Fin n)) j = if j = i then a else 0 := by
  simp only [EuclideanSpace.single, PiLp.single_apply]

private lemma adjoint_conformal {d : ℕ} {lam : ℝ}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ContinuousLinearMap.adjoint (lam • O.toContinuousLinearEquiv.toContinuousLinearMap) =
      lam • O.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [smul_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, real_inner_smul_left, real_inner_smul_right]
  congr 1
  rw [← O.inner_map_map u (O.symm v), O.apply_symm_apply]

private lemma measurable_eval {d : ℕ} (F : MobiusTransform d) : Measurable F.eval := by
  induction F with
  | id => exact measurable_id
  | trans a => exact measurable_id.add measurable_const
  | orth O => exact O.continuous.measurable
  | dil c hc => exact measurable_id.const_smul c
  | inv =>
    let E := EuclideanSpace ℝ (Fin d)
    have hinv : (MobiusTransform.inv : MobiusTransform d).eval = fun x : E ↦
        ((1 / dist x (0 : E)) ^ 2) • (x - (0 : E)) + (0 : E) := by
      ext1 x
      rw [eval_inv]
      rfl
    rw [hinv]
    refine Measurable.add ?_ measurable_const
    have hsc : Measurable (fun x : E ↦ (1 / dist x (0 : E)) ^ 2) :=
      (measurable_const.div ((continuous_id (X := E)).dist continuous_const).measurable).pow_const
        2
    exact hsc.smul (measurable_id.sub measurable_const)
  | comp F G ihF ihG => exact ihF.comp ihG

/-- Null sets have null preimages under `F.eval` (`1 ≤ d`). -/
theorem MobiusTransform.quasiMeasurePreserving {d : ℕ} (hd : 1 ≤ d) (F : MobiusTransform d) :
    QuasiMeasurePreserving F.eval volume volume := by
  let E := EuclideanSpace ℝ (Fin d)
  have hmeas_eval : Measurable F.eval := measurable_eval F
  refine ⟨hmeas_eval.aemeasurable, Measure.AbsolutelyContinuous.mk fun N hN_meas hN_null ↦ ?_⟩
  rw [Measure.map_apply hmeas_eval hN_meas]
  obtain ⟨S, hS_fin, hS_inj, hS_diff, _, _, hS_fd⟩ := F.regularity
  have hS_null : volume S = 0 := volume_finite_eq_zero hd hS_fin
  have hSc_meas : MeasurableSet Sᶜ := hS_fin.isClosed.isOpen_compl.measurableSet
  have hderiv : ∀ x ∈ Sᶜ, HasFDerivWithinAt F.eval (fderiv ℝ F.eval x) Sᶜ x := fun x hx ↦
    ((hS_diff x hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hint := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSc_meas hderiv
    hS_inj (N.indicator (1 : E → ℝ≥0∞))
  have hzero_lhs : ∫⁻ y in F.eval '' Sᶜ, N.indicator (1 : E → ℝ≥0∞) y ∂volume = 0 :=
    le_antisymm ((setLIntegral_le_lintegral _ _).trans_eq (by simp [hN_meas, hN_null]))
      zero_le
  rw [hzero_lhs] at hint
  have hae : ∀ᵐ x ∂(volume.restrict Sᶜ),
      ENNReal.ofReal |(fderiv ℝ F.eval x).det| * N.indicator (1 : E → ℝ≥0∞) (F.eval x) = 0 :=
    (lintegral_eq_zero_iff (by
      have hm1 : Measurable fun x : E ↦ ENNReal.ofReal |(fderiv ℝ F.eval x).det| :=
        ENNReal.measurable_ofReal.comp
          (continuous_abs.measurable.comp
            ((ContinuousLinearMap.continuous_det.measurable).comp (measurable_fderiv ℝ F.eval)))
      have hm2 : Measurable fun x : E ↦ N.indicator (1 : E → ℝ≥0∞) (F.eval x) :=
        (measurable_const.indicator hN_meas).comp hmeas_eval
      exact hm1.mul hm2)).1 hint.symm
  have hSc_pre : volume (Sᶜ ∩ F.eval ⁻¹' N) = 0 := by
    have hpre_meas : MeasurableSet (Sᶜ ∩ F.eval ⁻¹' N) :=
      hSc_meas.inter (hN_meas.preimage hmeas_eval)
    rw [← show (volume.restrict Sᶜ) (Sᶜ ∩ F.eval ⁻¹' N) = volume (Sᶜ ∩ F.eval ⁻¹' N) by
      rw [Measure.restrict_apply hpre_meas]
      congr 1; ext x; simp only [mem_inter_iff]; tauto]
    rw [ae_iff] at hae
    refine le_antisymm ?_ zero_le
    refine (measure_mono fun x hx ↦ ?_).trans hae.le
    rcases hx with ⟨hxSc, hxN⟩
    obtain ⟨lam, O, hlam, hfd⟩ := hS_fd x hxSc
    have hdet : |(fderiv ℝ F.eval x).det| = lam ^ d := by
      rw [hfd]; exact abs_det_conformal hlam.le O
    have hpos : ENNReal.ofReal |(fderiv ℝ F.eval x).det| ≠ 0 := by
      rw [hdet]; exact ENNReal.ofReal_ne_zero_iff.2 (pow_pos hlam d)
    simp only [Set.mem_ofPred_eq, mul_eq_zero, hpos, false_or]
    have hmem : F.eval x ∈ N := hxN
    simp [hmem]
  have hsub : F.eval ⁻¹' N ⊆ S ∪ (Sᶜ ∩ F.eval ⁻¹' N) := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact Or.inl hxS
    · exact Or.inr ⟨hxS, hx⟩
  exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans (by
    rw [hS_null, hSc_pre, zero_add]))) zero_le

/-- `F.pullbackOneForm` preserves `AEStronglyMeasurable` (`1 ≤ d`). -/
theorem aestronglyMeasurable_pullbackOneForm {d : ℕ} (hd : 1 ≤ d) (F : MobiusTransform d)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA : AEStronglyMeasurable A volume) :
    AEStronglyMeasurable (F.pullbackOneForm A) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let A₀ := hA.mk A
  have hA₀_meas : StronglyMeasurable A₀ := hA.stronglyMeasurable_mk
  have hA_ae : A =ᵐ[volume] A₀ := hA.ae_eq_mk
  have hcomp_ae : (fun x ↦ F.pullbackOneForm A x) =ᵐ[volume] fun x ↦ F.pullbackOneForm A₀ x := by
    filter_upwards [(F.quasiMeasurePreserving hd).ae hA_ae] with x hx
    simp only [pullbackOneForm_apply]; rw [hx]
  have hrepr : ∀ (L : E →L[ℝ] E) (y : E),
      L.adjoint y = ∑ j : Fin d, ⟪y, L (EuclideanSpace.single j 1)⟫_ℝ •
        EuclideanSpace.single j (1 : ℝ) := fun L y ↦ by
    ext k
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj.symm])
      (fun h ↦ absurd (Finset.mem_univ k) h), single_apply, ite_eq_left rfl,
      mul_one, ← ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_single_right]
    simp
  have hmeas0 : Measurable (fun x : E ↦ F.pullbackOneForm A₀ x) := by
    have heq : (fun x : E ↦ F.pullbackOneForm A₀ x) = fun x ↦ ∑ j : Fin d,
        ⟪A₀ (F.eval x), fderiv ℝ F.eval x (EuclideanSpace.single j 1)⟫_ℝ •
          EuclideanSpace.single j (1 : ℝ) :=
      funext fun x ↦ by rw [pullbackOneForm_apply]; exact hrepr _ _
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hm_A : Measurable fun x : E ↦ A₀ (F.eval x) :=
      hA₀_meas.measurable.comp (measurable_eval F)
    have hm_fd : Measurable fun x : E ↦ fderiv ℝ F.eval x (EuclideanSpace.single j 1) :=
      ((ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j 1)).continuous.measurable).comp
        (measurable_fderiv ℝ F.eval)
    exact ((continuous_inner (𝕜 := ℝ)).measurable.comp (hm_A.prodMk hm_fd)).smul measurable_const
  exact hmeas0.aestronglyMeasurable.congr hcomp_ae.symm

/-- `F.pullbackTwoForm` preserves `AEStronglyMeasurable` (`1 ≤ d`). -/
theorem aestronglyMeasurable_pullbackTwoForm {d : ℕ} (hd : 1 ≤ d) (F : MobiusTransform d)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    (hB : AEStronglyMeasurable B volume) :
    AEStronglyMeasurable (F.pullbackTwoForm B) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let B₀ := hB.mk B
  have hB₀_meas : StronglyMeasurable B₀ := hB.stronglyMeasurable_mk
  have hB_ae : B =ᵐ[volume] B₀ := hB.ae_eq_mk
  have hcomp_ae : (fun x ↦ F.pullbackTwoForm B x) =ᵐ[volume] fun x ↦ F.pullbackTwoForm B₀ x := by
    filter_upwards [(F.quasiMeasurePreserving hd).ae hB_ae] with x hx
    simp only [pullbackTwoForm_apply]; rw [hx]
  have hmeas0 : Measurable (fun x : E ↦ F.pullbackTwoForm B₀ x) := by
    have heq : (fun x : E ↦ F.pullbackTwoForm B₀ x) = fun x ↦ ∑ p : AntisymPair d,
        ⟪wedgeVec (fderiv ℝ F.eval x (EuclideanSpace.single p.1.1 1))
          (fderiv ℝ F.eval x (EuclideanSpace.single p.1.2 1)), B₀ (F.eval x)⟫_ℝ •
          EuclideanSpace.single p (1 : ℝ) := by
      ext1 x; ext p
      simp only [pullbackTwoForm_apply, pullbackTwoFormLin_apply, WithLp.ofLp_sum,
        Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single p
        (fun q _ hq ↦ by simp [EuclideanSpace.single, hq.symm])
        (fun h ↦ absurd (Finset.mem_univ p) h)]
      simp [EuclideanSpace.single]
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun p _ ↦ ?_
    have hm_u : Measurable fun x : E ↦ fderiv ℝ F.eval x (EuclideanSpace.single p.1.1 1) :=
      ((ContinuousLinearMap.apply ℝ E (EuclideanSpace.single p.1.1 1)).continuous.measurable).comp
        (measurable_fderiv ℝ F.eval)
    have hm_v : Measurable fun x : E ↦ fderiv ℝ F.eval x (EuclideanSpace.single p.1.2 1) :=
      ((ContinuousLinearMap.apply ℝ E (EuclideanSpace.single p.1.2 1)).continuous.measurable).comp
        (measurable_fderiv ℝ F.eval)
    have hm_w : Measurable fun x : E ↦
        wedgeVec (fderiv ℝ F.eval x (EuclideanSpace.single p.1.1 1))
          (fderiv ℝ F.eval x (EuclideanSpace.single p.1.2 1)) := by
      have hw : (fun x : E ↦ wedgeVec (fderiv ℝ F.eval x (EuclideanSpace.single p.1.1 1))
          (fderiv ℝ F.eval x (EuclideanSpace.single p.1.2 1))) = fun x ↦ ∑ q : AntisymPair d,
          (fderiv ℝ F.eval x (EuclideanSpace.single p.1.1 1) q.1.1 *
            fderiv ℝ F.eval x (EuclideanSpace.single p.1.2 1) q.1.2 -
          fderiv ℝ F.eval x (EuclideanSpace.single p.1.1 1) q.1.2 *
            fderiv ℝ F.eval x (EuclideanSpace.single p.1.2 1) q.1.1) •
            EuclideanSpace.single q (1 : ℝ) := by
        ext1 x; ext q
        simp only [wedgeVec_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single q
          (fun r _ hr ↦ by simp [EuclideanSpace.single, hr.symm])
          (fun h ↦ absurd (Finset.mem_univ q) h)]
        simp [EuclideanSpace.single]
      rw [hw]
      refine Finset.measurable_sum Finset.univ fun q _ ↦ ?_
      have hm_u1 := ((EuclideanSpace.proj q.1.1 : E →L[ℝ] ℝ).continuous.measurable).comp hm_u
      have hm_u2 := ((EuclideanSpace.proj q.1.2 : E →L[ℝ] ℝ).continuous.measurable).comp hm_u
      have hm_v1 := ((EuclideanSpace.proj q.1.1 : E →L[ℝ] ℝ).continuous.measurable).comp hm_v
      have hm_v2 := ((EuclideanSpace.proj q.1.2 : E →L[ℝ] ℝ).continuous.measurable).comp hm_v
      exact ((hm_u1.mul hm_v2).sub (hm_u2.mul hm_v1)).smul measurable_const
    have hm_B : Measurable fun x : E ↦ B₀ (F.eval x) :=
      hB₀_meas.measurable.comp (measurable_eval F)
    exact ((continuous_inner (𝕜 := ℝ)).measurable.comp (hm_w.prodMk hm_B)).smul measurable_const
  exact hmeas0.aestronglyMeasurable.congr hcomp_ae.symm

private lemma setLIntegral_eq_lintegral_of_compl_null {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs_meas : MeasurableSet s) (hs0 : μ sᶜ = 0)
    (g : α → ℝ≥0∞) :
    ∫⁻ x in s, g x ∂μ = ∫⁻ x, g x ∂μ := by
  have h := lintegral_add_compl g hs_meas (μ := μ)
  rw [setLIntegral_measure_zero sᶜ g hs0, add_zero] at h
  exact h

/-- `F.pullbackOneForm` preserves `eLpNorm` in `L^d` (`1 ≤ d`). -/
theorem eLpNorm_pullbackOneForm {d : ℕ} (hd : 1 ≤ d) (F : MobiusTransform d)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA : AEStronglyMeasurable A volume) :
    eLpNorm (F.pullbackOneForm A) (ENNReal.ofReal d) volume =
      eLpNorm A (ENNReal.ofReal d) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hFA_meas := aestronglyMeasurable_pullbackOneForm hd F hA
  obtain ⟨S, hS_fin, hS_inj, hS_diff, hS_im, _, hS_fd⟩ := F.regularity
  have hS_null : volume S = 0 := volume_finite_eq_zero hd hS_fin
  have hSc_im_null : volume (F.eval '' Sᶜ)ᶜ = 0 := volume_finite_eq_zero hd hS_im
  have hSc_meas : MeasurableSet Sᶜ := hS_fin.isClosed.isOpen_compl.measurableSet
  have him_meas : MeasurableSet (F.eval '' Sᶜ) :=
    MeasurableSet.of_compl (hS_im.isClosed.measurableSet)
  have hderiv : ∀ x ∈ Sᶜ, HasFDerivWithinAt F.eval (fderiv ℝ F.eval x) Sᶜ x := fun x hx ↦
    ((hS_diff x hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSc_meas hderiv
    hS_inj (fun y ↦ ‖A y‖ₑ ^ (d : ℝ))
  have hLHS : ∫⁻ y in F.eval '' Sᶜ, ‖A y‖ₑ ^ (d : ℝ) ∂volume =
      ∫⁻ y, ‖A y‖ₑ ^ (d : ℝ) ∂volume :=
    setLIntegral_eq_lintegral_of_compl_null him_meas hSc_im_null _
  have hRHS : ∫⁻ x in Sᶜ, ENNReal.ofReal |(fderiv ℝ F.eval x).det| *
        ‖A (F.eval x)‖ₑ ^ (d : ℝ) ∂volume =
      ∫⁻ x, ‖F.pullbackOneForm A x‖ₑ ^ (d : ℝ) ∂volume := by
    have hset : ∫⁻ x in Sᶜ, ‖F.pullbackOneForm A x‖ₑ ^ (d : ℝ) ∂volume =
        ∫⁻ x, ‖F.pullbackOneForm A x‖ₑ ^ (d : ℝ) ∂volume :=
      setLIntegral_eq_lintegral_of_compl_null hSc_meas (by simpa only [compl_compl] using hS_null) _
    rw [← hset]
    refine setLIntegral_congr_fun hSc_meas fun x hx ↦ ?_
    obtain ⟨lam, O, hlam, hfd⟩ := hS_fd x hx
    have hdet : |(fderiv ℝ F.eval x).det| = lam ^ d := by
      rw [hfd]; exact abs_det_conformal hlam.le O
    have hnorm : ‖F.pullbackOneForm A x‖ = lam * ‖A (F.eval x)‖ := by
      rw [pullbackOneForm_apply, hfd, adjoint_conformal O, smul_apply,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        norm_smul, Real.norm_of_nonneg hlam.le, O.symm.norm_map]
    have he1 : ‖F.pullbackOneForm A x‖ₑ ^ (d : ℝ) =
        ENNReal.ofReal (lam ^ d) * ‖A (F.eval x)‖ₑ ^ (d : ℝ) := by
      rw [← ofReal_norm, hnorm, ← ofReal_norm, ENNReal.ofReal_mul hlam.le,
        ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg d),
        ENNReal.ofReal_rpow_of_nonneg hlam.le (Nat.cast_nonneg d), Real.rpow_natCast]
    rw [hdet, he1]
  have heq : ∫⁻ x, ‖F.pullbackOneForm A x‖ₑ ^ (d : ℝ) ∂volume =
      ∫⁻ y, ‖A y‖ₑ ^ (d : ℝ) ∂volume := by
    rw [← hRHS, ← hchg, hLHS]
  have hp0 : ENNReal.ofReal (d : ℝ) ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hd_pos
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hFA_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hA,
    ENNReal.toReal_ofReal hd_pos.le, heq]

/-- `F.pullbackOneForm` preserves `lpNorm d` (`1 ≤ d`). -/
theorem lpNorm_pullbackOneForm {d : ℕ} (hd : 1 ≤ d) (F : MobiusTransform d)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA : AEStronglyMeasurable A volume) :
    lpNorm d (F.pullbackOneForm A) = lpNorm d A := by
  simp only [lpNorm_def, eLpNorm_pullbackOneForm hd F hA]

/-- `F.pullbackOneForm` preserves `MemLp` in `L^d` (`1 ≤ d`). -/
theorem memLp_pullbackOneForm_iff {d : ℕ} (hd : 1 ≤ d) (F : MobiusTransform d)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA : AEStronglyMeasurable A volume) :
    MemLp (F.pullbackOneForm A) (ENNReal.ofReal d) volume ↔
      MemLp A (ENNReal.ofReal d) volume := by
  change eLpNorm (F.pullbackOneForm A) (ENNReal.ofReal d) volume < ⊤ ↔
    eLpNorm A (ENNReal.ofReal d) volume < ⊤
  rw [eLpNorm_pullbackOneForm hd F hA]

/-- `F.pullbackTwoForm` preserves `eLpNorm` in `L^{d/2}` (`2 ≤ d`). -/
theorem eLpNorm_pullbackTwoForm {d : ℕ} (hd : 2 ≤ d) (F : MobiusTransform d)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    (hB : AEStronglyMeasurable B volume) :
    eLpNorm (F.pullbackTwoForm B) (ENNReal.ofReal ((d : ℝ) / 2)) volume =
      eLpNorm B (ENNReal.ofReal ((d : ℝ) / 2)) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  have hd1 : 1 ≤ d := by omega
  have hd2_pos : (0 : ℝ) < (d : ℝ) / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hFB_meas := aestronglyMeasurable_pullbackTwoForm hd1 F hB
  obtain ⟨S, hS_fin, hS_inj, hS_diff, hS_im, _, hS_fd⟩ := F.regularity
  have hS_null : volume S = 0 := volume_finite_eq_zero hd1 hS_fin
  have hSc_im_null : volume (F.eval '' Sᶜ)ᶜ = 0 := volume_finite_eq_zero hd1 hS_im
  have hSc_meas : MeasurableSet Sᶜ := hS_fin.isClosed.isOpen_compl.measurableSet
  have him_meas : MeasurableSet (F.eval '' Sᶜ) :=
    MeasurableSet.of_compl (hS_im.isClosed.measurableSet)
  have hderiv : ∀ x ∈ Sᶜ, HasFDerivWithinAt F.eval (fderiv ℝ F.eval x) Sᶜ x := fun x hx ↦
    ((hS_diff x hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSc_meas hderiv
    hS_inj (fun y ↦ ‖B y‖ₑ ^ ((d : ℝ) / 2))
  have hLHS : ∫⁻ y in F.eval '' Sᶜ, ‖B y‖ₑ ^ ((d : ℝ) / 2) ∂volume =
      ∫⁻ y, ‖B y‖ₑ ^ ((d : ℝ) / 2) ∂volume :=
    setLIntegral_eq_lintegral_of_compl_null him_meas hSc_im_null _
  have hRHS : ∫⁻ x in Sᶜ, ENNReal.ofReal |(fderiv ℝ F.eval x).det| *
        ‖B (F.eval x)‖ₑ ^ ((d : ℝ) / 2) ∂volume =
      ∫⁻ x, ‖F.pullbackTwoForm B x‖ₑ ^ ((d : ℝ) / 2) ∂volume := by
    have hset : ∫⁻ x in Sᶜ, ‖F.pullbackTwoForm B x‖ₑ ^ ((d : ℝ) / 2) ∂volume =
        ∫⁻ x, ‖F.pullbackTwoForm B x‖ₑ ^ ((d : ℝ) / 2) ∂volume :=
      setLIntegral_eq_lintegral_of_compl_null hSc_meas (by simpa only [compl_compl] using hS_null) _
    rw [← hset]
    refine setLIntegral_congr_fun hSc_meas fun x hx ↦ ?_
    obtain ⟨lam, O, hlam, hfd⟩ := hS_fd x hx
    have hdet : |(fderiv ℝ F.eval x).det| = lam ^ d := by
      rw [hfd]; exact abs_det_conformal hlam.le O
    have hnorm : ‖F.pullbackTwoForm B x‖ = lam ^ 2 * ‖B (F.eval x)‖ := by
      rw [pullbackTwoForm_apply, hfd]
      exact norm_pullbackTwoFormLin_conformal lam O (B (F.eval x))
    have he1 : ‖F.pullbackTwoForm B x‖ₑ ^ ((d : ℝ) / 2) =
        ENNReal.ofReal (lam ^ d) * ‖B (F.eval x)‖ₑ ^ ((d : ℝ) / 2) := by
      rw [← ofReal_norm, hnorm, ← ofReal_norm, ENNReal.ofReal_mul (sq_nonneg lam),
        ENNReal.mul_rpow_of_nonneg _ _ hd2_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg lam) hd2_pos.le]
      congr 2
      rw [← Real.rpow_natCast lam 2, ← Real.rpow_mul hlam.le, ← Real.rpow_natCast lam d]
      congr 1
      ring
    rw [hdet, he1]
  have heq : ∫⁻ x, ‖F.pullbackTwoForm B x‖ₑ ^ ((d : ℝ) / 2) ∂volume =
      ∫⁻ y, ‖B y‖ₑ ^ ((d : ℝ) / 2) ∂volume := by
    rw [← hRHS, ← hchg, hLHS]
  have hp0 : ENNReal.ofReal ((d : ℝ) / 2) ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hd2_pos
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hFB_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hB,
    ENNReal.toReal_ofReal hd2_pos.le, heq]

/-- `F.pullbackTwoForm` preserves `lpNorm (d / 2)` (`2 ≤ d`). -/
theorem lpNorm_pullbackTwoForm {d : ℕ} (hd : 2 ≤ d) (F : MobiusTransform d)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    (hB : AEStronglyMeasurable B volume) :
    lpNorm ((d : ℝ) / 2) (F.pullbackTwoForm B) = lpNorm ((d : ℝ) / 2) B := by
  simp only [lpNorm_def, eLpNorm_pullbackTwoForm hd F hB]

/-- `F.pullbackTwoForm` preserves `MemLp` in `L^{d/2}` (`2 ≤ d`). -/
theorem memLp_pullbackTwoForm_iff {d : ℕ} (hd : 2 ≤ d) (F : MobiusTransform d)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    (hB : AEStronglyMeasurable B volume) :
    MemLp (F.pullbackTwoForm B) (ENNReal.ofReal ((d : ℝ) / 2)) volume ↔
      MemLp B (ENNReal.ofReal ((d : ℝ) / 2)) volume := by
  change eLpNorm (F.pullbackTwoForm B) (ENNReal.ofReal ((d : ℝ) / 2)) volume < ⊤ ↔
    eLpNorm B (ENNReal.ofReal ((d : ℝ) / 2)) volume < ⊤
  rw [eLpNorm_pullbackTwoForm hd F hB]

end LpIsometry

/-! ### 2. Exterior derivative commutation, gradient invariance, and conformal theorem -/

section ConformalInvariance

private lemma extDerivClassic_pullbackOneForm_of_contDiffAt {d : ℕ}
    {f g A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    (hg : g =ᶠ[𝓝 x] fun y ↦ (ContinuousLinearMap.adjoint (fderiv ℝ f y)) (A (f y))) :
    ContDiffAt ℝ (⊤ : ℕ∞) g x ∧
      extDerivClassic g x = pullbackTwoFormLin (fderiv ℝ f x) (extDerivClassic A (f x)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let e : Fin d → E := fun j ↦ EuclideanSpace.single j 1
  have hf_diff : HasFDerivAt f (fderiv ℝ f x) x :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hfd_cont : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ f) x :=
    hf.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  have hfdd_diff : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    (hfd_cont.differentiableAt (by simp)).hasFDerivAt
  have hA_diff : HasFDerivAt A (fderiv ℝ A (f x)) (f x) :=
    (hA.differentiable (by simp) (f x)).hasFDerivAt
  have hAf_diff : HasFDerivAt (fun y ↦ A (f y)) ((fderiv ℝ A (f x)).comp (fderiv ℝ f x)) x :=
    hA_diff.comp x hf_diff
  have hrepr : g =ᶠ[𝓝 x] fun y ↦ ∑ j : Fin d, ⟪A (f y), fderiv ℝ f y (e j)⟫_ℝ • e j := by
    refine hg.mono fun y hy ↦ ?_
    rw [hy]
    ext k
    dsimp only [E]
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [e, hj.symm])
      (fun h ↦ absurd (Finset.mem_univ k) h), show (e k).ofLp k = 1 from by simp [e],
      mul_one, ← ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_single_right]
    simp
  have hcoord_cont (j : Fin d) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ ⟪A (f y), fderiv ℝ f y (e j)⟫_ℝ) x := by
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ A (f y)) x := hA.contDiffAt.comp x hf
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ fderiv ℝ f y (e j)) x :=
      (ContinuousLinearMap.apply ℝ E (e j)).contDiff.contDiffAt.comp x hfd_cont
    exact h1.inner ℝ h2
  have hg_cont : ContDiffAt ℝ (⊤ : ℕ∞) g x := by
    refine (ContDiffAt.sum fun j _ ↦ (hcoord_cont j).smul contDiffAt_const).congr_of_eventuallyEq
      hrepr
  have hcoord_fd (j : Fin d) :
      HasFDerivAt (fun y ↦ ⟪A (f y), fderiv ℝ f y (e j)⟫_ℝ)
        (fderivInnerCLM ℝ (A (f x), fderiv ℝ f x (e j)) ∘L
          ((fderiv ℝ A (f x)).comp (fderiv ℝ f x)).prod
            ((ContinuousLinearMap.apply ℝ E (e j)).comp (fderiv ℝ (fderiv ℝ f) x))) x :=
    hAf_diff.inner ℝ ((ContinuousLinearMap.apply ℝ E (e j)).hasFDerivAt.comp x hfdd_diff)
  have hg_fd : HasFDerivAt g (∑ j : Fin d,
      (fderivInnerCLM ℝ (A (f x), fderiv ℝ f x (e j)) ∘L
        ((fderiv ℝ A (f x)).comp (fderiv ℝ f x)).prod
          ((ContinuousLinearMap.apply ℝ E (e j)).comp (fderiv ℝ (fderiv ℝ f) x))).smulRight
        (e j)) x :=
    (HasFDerivAt.sum fun j _ ↦ (hcoord_fd j).smul_const (e j)).congr_of_eventuallyEq
      (hrepr.mono fun y hy ↦ by simp [hy, Finset.sum_apply])
  have hsymm_all : ∀ u v : E, fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u :=
    fun u v ↦ (hf.isSymmSndFDerivAt (by simp)).eq u v
  have hcomp_deriv (i j : Fin d) :
      fderiv ℝ g x (e i) j =
        ⟪A (f x), fderiv ℝ (fderiv ℝ f) x (e i) (e j)⟫_ℝ +
          ⟪fderiv ℝ A (f x) (fderiv ℝ f x (e i)), fderiv ℝ f x (e j)⟫_ℝ := by
    rw [hg_fd.fderiv]
    simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply]
    simp_rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [e, hk.symm])
      (fun h ↦ absurd (Finset.mem_univ j) h), show (e j).ofLp j = 1 from by simp [e],
      mul_one, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply]
  refine ⟨hg_cont, ?_⟩
  ext p
  rw [extDerivClassic_apply, pullbackTwoFormLin_apply]
  change fderiv ℝ g x (e p.1.1) p.1.2 - fderiv ℝ g x (e p.1.2) p.1.1 = _
  rw [hcomp_deriv p.1.1 p.1.2, hcomp_deriv p.1.2 p.1.1, hsymm_all (e p.1.1) (e p.1.2)]
  have hsub : ⟪A (f x), fderiv ℝ (fderiv ℝ f) x (e p.1.2) (e p.1.1)⟫_ℝ +
      ⟪fderiv ℝ A (f x) (fderiv ℝ f x (e p.1.1)), fderiv ℝ f x (e p.1.2)⟫_ℝ -
      (⟪A (f x), fderiv ℝ (fderiv ℝ f) x (e p.1.2) (e p.1.1)⟫_ℝ +
        ⟪fderiv ℝ A (f x) (fderiv ℝ f x (e p.1.2)), fderiv ℝ f x (e p.1.1)⟫_ℝ) =
      ⟪fderiv ℝ A (f x) (fderiv ℝ f x (e p.1.1)), fderiv ℝ f x (e p.1.2)⟫_ℝ -
        ⟪fderiv ℝ A (f x) (fderiv ℝ f x (e p.1.2)), fderiv ℝ f x (e p.1.1)⟫_ℝ := by ring
  rw [hsub, inner_fderiv_sub_wedgeVec]
  congr 1
  ext q
  simp only [extDerivClassic_apply]

private lemma hasWeakExtDeriv_pullback_inv_contDiff {d : ℕ} (hd : 1 ≤ d)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hAc : HasCompactSupport A) :
    HasWeakExtDeriv (MobiusTransform.inv.pullbackOneForm A)
      (MobiusTransform.inv.pullbackTwoForm (extDerivClassic A)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F := (MobiusTransform.inv : MobiusTransform d)
  obtain ⟨R₀, hR₀⟩ := hAc.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right R₀ 1)
  have hR_sub : tsupport A ⊆ closedBall (0 : E) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1))
  let A' : E → E := fun x ↦ if x = 0 then 0 else F.pullbackOneForm A x
  let B' : E → EuclideanSpace ℝ (AntisymPair d) :=
    fun x ↦ if x = 0 then 0 else F.pullbackTwoForm (extDerivClassic A) x
  have hvanish_ball : ∀ x ∈ ball (0 : E) R⁻¹, A' x = 0 ∧ B' x = 0 := fun x hx ↦ by
    by_cases hx0 : x = 0
    · simp [A', B', hx0]
    · have hlt : ‖x‖ < R⁻¹ := by rwa [mem_ball, dist_zero_right] at hx
      have hinv_gt : R < ‖EuclideanGeometry.inversion (0 : E) 1 x‖ := by
        have h := (EuclideanGeometry.inv_lt_norm_inversion_iff (inv_pos.mpr hR_pos) hx0).2 hlt
        rwa [inv_inv] at h
      have hnot_cb : EuclideanGeometry.inversion (0 : E) 1 x ∉ closedBall (0 : E) R := by
        simpa [mem_closedBall, dist_zero_right, not_le] using hinv_gt
      have hnot_ts : EuclideanGeometry.inversion (0 : E) 1 x ∉ tsupport A := fun h ↦
        hnot_cb (hR_sub h)
      have hA0 : A (EuclideanGeometry.inversion (0 : E) 1 x) = 0 :=
        image_eq_zero_of_notMem_tsupport hnot_ts
      have hB0 : extDerivClassic A (EuclideanGeometry.inversion (0 : E) 1 x) = 0 := by
        ext p; simp [extDerivClassic_apply, fderiv_of_notMem_tsupport ℝ hnot_ts]
      have hFA0 : F.pullbackOneForm A x = 0 := by
        simp [pullbackOneForm_apply, F, hA0]
      have hFB0 : F.pullbackTwoForm (extDerivClassic A) x = 0 := by
        ext p; simp [pullbackTwoForm_apply, F, hB0]
      refine ⟨?_, ?_⟩
      · dsimp only [A']; rw [ite_eq_right fun h ↦ absurd h hx0]; exact hFA0
      · dsimp only [B']; rw [ite_eq_right fun h ↦ absurd h hx0]; exact hFB0
  have hcomm_pt (x : E) :
      ContDiffAt ℝ (⊤ : ℕ∞) A' x ∧ extDerivClassic A' x = B' x := by
    by_cases hx0 : x = 0
    · subst hx0
      have hev : A' =ᶠ[𝓝 (0 : E)] 0 := Filter.eventually_of_mem
        (isOpen_ball.mem_nhds (mem_ball_self (inv_pos.mpr hR_pos))) fun y hy ↦
        (hvanish_ball y hy).1
      have hB0 : B' 0 = 0 := by simp [B']
      refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, ?_⟩
      ext p
      have hfd0 : fderiv ℝ A' 0 = 0 := by
        rw [hev.fderiv_eq, show (0 : E → E) = fun _ ↦ 0 from rfl, fderiv_const_apply]
      simp [extDerivClassic_apply, hfd0, hB0]
    · have hopen : ({0}ᶜ : Set E) ∈ 𝓝 x := isClosed_singleton.isOpen_compl.mem_nhds hx0
      have hev : A' =ᶠ[𝓝 x]
          fun y ↦ (ContinuousLinearMap.adjoint (fderiv ℝ F.eval y)) (A (F.eval y)) :=
        Filter.eventually_of_mem hopen fun y hy ↦ by
          have hy0 : y ≠ 0 := by simpa using hy
          simp [A', hy0, pullbackOneForm_apply]
      have hf_diff : ContDiffAt ℝ (⊤ : ℕ∞) F.eval x := by
        rw [show F.eval = EuclideanGeometry.inversion (0 : E) 1 from funext eval_inv]
        exact EuclideanGeometry.contDiffAt_inversion hx0
      obtain ⟨hc, hext⟩ := extDerivClassic_pullbackOneForm_of_contDiffAt hf_diff hA hev
      refine ⟨hc, ?_⟩
      rw [hext]
      simp [B', hx0, pullbackTwoForm_apply]
  have hA'_diff : ContDiff ℝ 1 A' :=
    (contDiff_iff_contDiffAt.2 fun x ↦ ((hcomm_pt x).1.of_le (by simp)))
  have hB'_eq : extDerivClassic A' = B' := funext fun x ↦ (hcomm_pt x).2
  have hweak' : HasWeakExtDeriv A' B' := hB'_eq ▸ hasWeakExtDeriv_of_contDiff hA'_diff
  have hae : ∀ᵐ x : E, x ≠ 0 :=
    ae_iff.2 (by
      simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
      exact volume_finite_eq_zero hd (finite_singleton (0 : E)))
  refine hweak'.congr_ae ?_ ?_
  · filter_upwards [hae] with x hx
    dsimp only [A']; exact ite_eq_right fun h ↦ absurd h hx
  · filter_upwards [hae] with x hx
    dsimp only [B']; exact ite_eq_right fun h ↦ absurd h hx

private lemma hasWeakExtDeriv_pullback_gen_contDiff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) :
    HasWeakExtDeriv
      (fun x ↦ (ContinuousLinearMap.adjoint (fderiv ℝ f x)) (A (f x)))
      (fun x ↦ pullbackTwoFormLin (fderiv ℝ f x) (extDerivClassic A (f x))) := by
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (ContinuousLinearMap.adjoint (fderiv ℝ f x)) (A (f x))
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      ContDiffAt ℝ (⊤ : ℕ∞) g x ∧
        extDerivClassic g x = pullbackTwoFormLin (fderiv ℝ f x) (extDerivClassic A (f x)) :=
    extDerivClassic_pullbackOneForm_of_contDiffAt hf.contDiffAt hA (.of_forall fun _ ↦ rfl)
  have hg_diff : ContDiff ℝ 1 g :=
    contDiff_iff_contDiffAt.2 fun x ↦ (hpt x).1.of_le (by simp)
  have hext : extDerivClassic g = fun x ↦
      pullbackTwoFormLin (fderiv ℝ f x) (extDerivClassic A (f x)) :=
    funext fun x ↦ (hpt x).2
  exact hext ▸ hasWeakExtDeriv_of_contDiff hg_diff

private lemma hasWeakExtDeriv_pullback_of_contDiff {d : ℕ}
    (G : MobiusTransform d) {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (heq : G.eval = f)
    {A₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA₀ : ContDiff ℝ (⊤ : ℕ∞) A₀) :
    HasWeakExtDeriv (G.pullbackOneForm A₀) (G.pullbackTwoForm (extDerivClassic A₀)) := by
  have h1 : G.pullbackOneForm A₀ =
      fun x ↦ (ContinuousLinearMap.adjoint (fderiv ℝ f x)) (A₀ (f x)) := by
    ext1 x; simp [pullbackOneForm_apply, heq]
  have h2 : G.pullbackTwoForm (extDerivClassic A₀) =
      fun x ↦ pullbackTwoFormLin (fderiv ℝ f x) (extDerivClassic A₀ (f x)) := by
    ext1 x; simp [pullbackTwoForm_apply, heq]
  rw [h1, h2]
  exact hasWeakExtDeriv_pullback_gen_contDiff hf hA₀

/-- Conformal pullback commutes with `HasWeakExtDeriv` on `Y_d` (`2 ≤ d`). -/
theorem hasWeakExtDeriv_pullback {d : ℕ} (hd : 2 ≤ d) (F : MobiusTransform d)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    (hB : HasWeakExtDeriv A B)
    (hA : MemLp A (ENNReal.ofReal d) volume)
    (hBm : MemLp B (ENNReal.ofReal ((d : ℝ) / 2)) volume) :
    HasWeakExtDeriv (F.pullbackOneForm A) (F.pullbackTwoForm B) := by
  have hd1 : 1 ≤ d := by omega
  have gen_step : ∀ (G : MobiusTransform d),
      (∀ (A₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        ContDiff ℝ (⊤ : ℕ∞) A₀ → HasCompactSupport A₀ →
          HasWeakExtDeriv (G.pullbackOneForm A₀)
            (G.pullbackTwoForm (extDerivClassic A₀))) →
      ∀ {A₀ B₀}, HasWeakExtDeriv A₀ B₀ → MemLp A₀ (ENNReal.ofReal d) volume →
        MemLp B₀ (ENNReal.ofReal ((d : ℝ) / 2)) volume →
        HasWeakExtDeriv (G.pullbackOneForm A₀) (G.pullbackTwoForm B₀) := by
    intro G hG_smooth A₀ B₀ hB₀ hA₀ hBm₀
    have hex_seq (n : ℕ) : ∃ An : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        ContDiff ℝ (⊤ : ℕ∞) An ∧ HasCompactSupport An ∧
        lpNorm d (A₀ - An) < 1 / (n + 1 : ℝ) ∧
        lpNorm ((d : ℝ) / 2) (B₀ - extDerivClassic An) < 1 / (n + 1 : ℝ) :=
      exists_contDiff_hasCompactSupport_tendsto_curlSpaceD hd hB₀ hA₀ hBm₀ (by positivity)
    choose An hAn_diff hAn_cpt hAn_A hAn_B using hex_seq
    have hAn_mem (n : ℕ) : MemLp (An n) (ENNReal.ofReal d) volume :=
      (hAn_diff n).continuous.memLp_of_hasCompactSupport (hAn_cpt n)
    have hBn_mem (n : ℕ) : MemLp (extDerivClassic (An n)) (ENNReal.ofReal ((d : ℝ) / 2)) volume :=
      (contDiff_extDerivClassic (hAn_diff n)).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_extDerivClassic (hAn_cpt n))
    have ht_inv : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have htA : Tendsto (fun n ↦ lpNorm d (G.pullbackOneForm (An n) - G.pullbackOneForm A₀))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_inv
        (fun _ ↦ lpNorm_nonneg _ _) fun n ↦ ?_
      rw [← pullbackOneForm_sub, lpNorm_pullbackOneForm hd1 G
        ((hAn_mem n).sub hA₀).aestronglyMeasurable,
        show An n - A₀ = -(A₀ - An n) from (neg_sub _ _).symm, lpNorm_neg]
      exact (hAn_A n).le
    have htB : Tendsto (fun n ↦ lpNorm ((d : ℝ) / 2)
        (G.pullbackTwoForm (extDerivClassic (An n)) - G.pullbackTwoForm B₀)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_inv
        (fun _ ↦ lpNorm_nonneg _ _) fun n ↦ ?_
      rw [← pullbackTwoForm_sub, lpNorm_pullbackTwoForm hd G
        ((hBn_mem n).sub hBm₀).aestronglyMeasurable,
        show extDerivClassic (An n) - B₀ = -(B₀ - extDerivClassic (An n)) from
          (neg_sub _ _).symm,
        lpNorm_neg]
      exact (hAn_B n).le
    exact hasWeakExtDeriv_of_tendsto_lpNorm hd
      (fun n ↦ hG_smooth (An n) (hAn_diff n) (hAn_cpt n))
      ((memLp_pullbackOneForm_iff hd1 G hA₀.aestronglyMeasurable).2 hA₀)
      ((memLp_pullbackTwoForm_iff hd G hBm₀.aestronglyMeasurable).2 hBm₀)
      (fun n ↦ (memLp_pullbackOneForm_iff hd1 G (hAn_mem n).aestronglyMeasurable).2 (hAn_mem n))
      (fun n ↦ (memLp_pullbackTwoForm_iff hd G (hBn_mem n).aestronglyMeasurable).2 (hBn_mem n))
      htA htB
  induction F generalizing A B with
  | id =>
    exact gen_step .id (fun A₀ hA₀ _ ↦
      hasWeakExtDeriv_pullback_of_contDiff .id contDiff_id (funext eval_id) hA₀) hB hA hBm
  | trans a =>
    exact gen_step (.trans a) (fun A₀ hA₀ _ ↦
      hasWeakExtDeriv_pullback_of_contDiff (.trans a) (contDiff_id.add contDiff_const)
        (funext (eval_trans a)) hA₀) hB hA hBm
  | orth O =>
    exact gen_step (.orth O) (fun A₀ hA₀ _ ↦
      hasWeakExtDeriv_pullback_of_contDiff (.orth O)
        O.toContinuousLinearEquiv.toContinuousLinearMap.contDiff (funext (eval_orth O)) hA₀)
      hB hA hBm
  | dil c hc =>
    exact gen_step (.dil c hc) (fun A₀ hA₀ _ ↦
      hasWeakExtDeriv_pullback_of_contDiff (.dil c hc)
        (c • ContinuousLinearMap.id ℝ _).contDiff
        (funext fun x ↦ by simp [eval_dil hc]) hA₀) hB hA hBm
  | inv =>
    exact gen_step .inv (fun _ hA₀ hAc₀ ↦ hasWeakExtDeriv_pullback_inv_contDiff hd1 hA₀ hAc₀)
      hB hA hBm
  | comp F G ihF ihG =>
    have hFA := ihF hB hA hBm
    have hFA_mem := (memLp_pullbackOneForm_iff hd1 F hA.aestronglyMeasurable).2 hA
    have hFB_mem := (memLp_pullbackTwoForm_iff hd F hBm.aestronglyMeasurable).2 hBm
    have hGFA := ihG hFA hFA_mem hFB_mem
    exact hGFA.congr_ae (pullbackOneForm_comp_ae hd1 F G A).symm
      (pullbackTwoForm_comp_ae hd1 F G B).symm

/-- Conformal pullback maps weak `L^d` gradients into weak `L^d` gradients (`2 ≤ d`). -/
theorem hasWeakFDerivOn_pullbackOneForm {d : ℕ} (hd : 2 ≤ d) (F : MobiusTransform d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : HasWeakFDerivOn volume ⊤ φ fun x ↦ innerSL ℝ (G x))
    (hG : MemLp G (ENNReal.ofReal d) volume) :
    ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      HasWeakFDerivOn volume ⊤ ψ fun x ↦ innerSL ℝ (F.pullbackOneForm G x) := by
  have hG0 : HasWeakExtDeriv G 0 :=
    (hasWeakExtDeriv_zero_iff_isDistributionalCurlFree G).2
      (MeasureTheory.HasWeakFDerivOn.isDistributionalCurlFree hφ)
  have hFG0 : HasWeakExtDeriv (F.pullbackOneForm G) 0 := by
    simpa only [pullbackTwoForm_zero] using
      hasWeakExtDeriv_pullback hd F hG0 hG MemLp.zero
  obtain ⟨ψ, _, hψ⟩ := exists_hasWeakFDerivOn_of_isDistributionalCurlFree
    ((hasWeakExtDeriv_zero_iff_isDistributionalCurlFree _).1 hFG0)
  exact ⟨ψ, hψ⟩

/-- Gauge-seminorm conformal invariance `|||F^* A|||_d = |||A|||_d` (`2 ≤ d`, `A ∈ L^d`). -/
theorem gaugeSeminormD_pullback {d : ℕ} (hd : 2 ≤ d) (F : MobiusTransform d)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA : MemLp A (ENNReal.ofReal d) volume) :
    gaugeSeminormD d (F.pullbackOneForm A) = gaugeSeminormD d A := by
  have hd1 : 1 ≤ d := by omega
  have hle : ∀ (H : MobiusTransform d)
      {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      MemLp C (ENNReal.ofReal d) volume →
      gaugeSeminormD d (H.pullbackOneForm C) ≤ gaugeSeminormD d C := by
    intro H C hC
    have hne : {r : ℝ | ∃ (φ : EuclideanSpace ℝ (Fin d) → ℝ)
        (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        HasWeakFDerivOn volume ⊤ φ (fun x ↦ innerSL ℝ (G x)) ∧
          MemLp G (ENNReal.ofReal d) volume ∧ r = lpNorm d (C - G)}.Nonempty := by
      have hz : (fun x : EuclideanSpace ℝ (Fin d) ↦
          innerSL ℝ ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)) = 0 := by
        funext x; simp
      exact ⟨lpNorm d C, 0, 0, hz ▸ hasWeakFDerivOn_zero, MemLp.zero, by simp⟩
    have hbdd : BddBelow {r : ℝ | ∃ (φ : EuclideanSpace ℝ (Fin d) → ℝ)
        (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        HasWeakFDerivOn volume ⊤ φ (fun x ↦ innerSL ℝ (G x)) ∧
          MemLp G (ENNReal.ofReal d) volume ∧
          r = lpNorm d (H.pullbackOneForm C - G)} :=
      ⟨0, fun r ⟨_, _, _, _, hr⟩ ↦ hr ▸ lpNorm_nonneg _ _⟩
    rw [gaugeSeminormD_def, gaugeSeminormD_def, gaugeSeminorm_def, gaugeSeminorm_def]
    refine le_csInf hne ?_
    rintro r ⟨φ, G, hφ, hG, rfl⟩
    obtain ⟨ψ, hψ⟩ := hasWeakFDerivOn_pullbackOneForm hd H hφ hG
    have hHG : MemLp (H.pullbackOneForm G) (ENNReal.ofReal d) volume :=
      (memLp_pullbackOneForm_iff hd1 H hG.aestronglyMeasurable).2 hG
    have hnorm : lpNorm d (H.pullbackOneForm C - H.pullbackOneForm G) = lpNorm d (C - G) := by
      rw [← pullbackOneForm_sub, lpNorm_pullbackOneForm hd1 H (hC.sub hG).aestronglyMeasurable]
    exact hnorm ▸ csInf_le hbdd ⟨ψ, H.pullbackOneForm G, hψ, hHG, rfl⟩
  have h1 := hle F hA
  have hFA_mem : MemLp (F.pullbackOneForm A) (ENNReal.ofReal d) volume :=
    (memLp_pullbackOneForm_iff hd1 F hA.aestronglyMeasurable).2 hA
  have h2 := hle F.symm hFA_mem
  have heq : gaugeSeminormD d (F.symm.pullbackOneForm (F.pullbackOneForm A)) =
      gaugeSeminormD d A := by
    rw [gaugeSeminormD_def, gaugeSeminormD_def]
    exact gaugeSeminorm_congr_ae (symm_pullbackOneForm_ae hd1 F A)
  rw [heq] at h2
  exact le_antisymm h1 h2

/-- Gauge-seminorm shift invariance `|||A + G|||_d = |||A|||_d` for any weak `L^d` gradient `G`. -/
theorem gaugeSeminormD_add_gradient {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : HasWeakFDerivOn volume ⊤ φ fun x ↦ innerSL ℝ (G x))
    (hG : MemLp G (ENNReal.ofReal d) volume) :
    gaugeSeminormD d (A + G) = gaugeSeminormD d A := by
  have hsub_add : ∀ (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
      {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      HasWeakFDerivOn volume ⊤ ψ (fun x ↦ innerSL ℝ (H x)) →
      MemLp H (ENNReal.ofReal d) volume →
      gaugeSeminormD d (C + H) ≤ gaugeSeminormD d C := by
    intro C ψ H hψ hH
    have hz : (fun x : EuclideanSpace ℝ (Fin d) ↦
        innerSL ℝ ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)) = 0 := by
      funext x; simp
    have hne : {r : ℝ | ∃ (χ : EuclideanSpace ℝ (Fin d) → ℝ)
        (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        HasWeakFDerivOn volume ⊤ χ (fun x ↦ innerSL ℝ (K x)) ∧
          MemLp K (ENNReal.ofReal d) volume ∧ r = lpNorm d (C - K)}.Nonempty :=
      ⟨lpNorm d C, 0, 0, hz ▸ hasWeakFDerivOn_zero, MemLp.zero, by simp⟩
    have hbdd : BddBelow {r : ℝ | ∃ (χ : EuclideanSpace ℝ (Fin d) → ℝ)
        (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        HasWeakFDerivOn volume ⊤ χ (fun x ↦ innerSL ℝ (K x)) ∧
          MemLp K (ENNReal.ofReal d) volume ∧ r = lpNorm d (C + H - K)} :=
      ⟨0, fun r ⟨_, _, _, _, hr⟩ ↦ hr ▸ lpNorm_nonneg _ _⟩
    rw [gaugeSeminormD_def, gaugeSeminormD_def, gaugeSeminorm_def, gaugeSeminorm_def]
    refine le_csInf hne ?_
    rintro r ⟨χ, K, hχ, hK, rfl⟩
    have hsum_fd : HasWeakFDerivOn volume ⊤ (χ + ψ) fun x ↦ innerSL ℝ ((K + H) x) := by
      convert hχ.add hψ using 1
      funext x; ext v; simp [add_apply]
    have hnorm : lpNorm d (C + H - (K + H)) = lpNorm d (C - K) := by
      congr 1; ext1 x; simp [add_sub_add_right_eq_sub]
    exact hnorm ▸ csInf_le hbdd ⟨χ + ψ, K + H, hsum_fd, hK.add hH, rfl⟩
  have hneg : HasWeakFDerivOn volume ⊤ (-φ) fun x ↦ innerSL ℝ ((-G) x) := by
    convert hφ.neg using 1
    funext x; ext v; simp
  have h1 := hsub_add A hφ hG
  have h2 := hsub_add (A + G) hneg hG.neg
  rw [add_neg_cancel_right] at h2
  exact le_antisymm h1 h2

/-- Homogeneity of `gaugeSeminormD` under scalar multiplication. -/
theorem gaugeSeminormD_smul {d : ℕ} (c : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    gaugeSeminormD d (c • A) = |c| * gaugeSeminormD d A := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, abs_zero, zero_mul, gaugeSeminormD_def]
    exact le_antisymm (by simpa using gaugeSeminorm_le_lpNorm d (d : ℝ) 0)
      (gaugeSeminorm_nonneg _ _ _)
  · have hpos : 0 < |c| := abs_pos.2 hc
    have hle : ∀ (s : ℝ) (hs : s ≠ 0)
        (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        gaugeSeminormD d (s • C) ≤ |s| * gaugeSeminormD d C := by
      intro s hs C
      have hz : (fun x : EuclideanSpace ℝ (Fin d) ↦
          innerSL ℝ ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)) = 0 := by
        funext x; simp
      have hne : {r : ℝ | ∃ (φ : EuclideanSpace ℝ (Fin d) → ℝ)
          (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          HasWeakFDerivOn volume ⊤ φ (fun x ↦ innerSL ℝ (G x)) ∧
            MemLp G (ENNReal.ofReal d) volume ∧ r = lpNorm d (C - G)}.Nonempty :=
        ⟨lpNorm d C, 0, 0, hz ▸ hasWeakFDerivOn_zero, MemLp.zero, by simp⟩
      have hbdd : BddBelow {r : ℝ | ∃ (φ : EuclideanSpace ℝ (Fin d) → ℝ)
          (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          HasWeakFDerivOn volume ⊤ φ (fun x ↦ innerSL ℝ (G x)) ∧
            MemLp G (ENNReal.ofReal d) volume ∧ r = lpNorm d (s • C - G)} :=
        ⟨0, fun r ⟨_, _, _, _, hr⟩ ↦ hr ▸ lpNorm_nonneg _ _⟩
      rw [gaugeSeminormD_def, gaugeSeminormD_def, gaugeSeminorm_def, gaugeSeminorm_def,
        ← div_le_iff₀' (abs_pos.2 hs)]
      refine le_csInf hne ?_
      rintro r ⟨φ, G, hφ, hG, rfl⟩
      have hsφ : HasWeakFDerivOn volume ⊤ (s • φ) fun x ↦ innerSL ℝ ((s • G) x) := by
        convert hφ.const_smul s using 1
        funext x; ext v; simp [smul_apply]
      have hnorm : lpNorm d (s • C - s • G) = |s| * lpNorm d (C - G) := by
        rw [← smul_sub, lpNorm_smul]
      rw [div_le_iff₀' (abs_pos.2 hs), ← hnorm]
      exact csInf_le hbdd ⟨s • φ, s • G, hsφ, hG.const_smul s, rfl⟩
    have h1 := hle c hc A
    have h2 := hle c⁻¹ (inv_ne_zero hc) (c • A)
    rw [inv_smul_smul₀ hc, abs_inv] at h2
    have h2' : |c| * gaugeSeminormD d A ≤ gaugeSeminormD d (c • A) := by
      rwa [← le_inv_mul_iff₀ hpos]
    exact le_antisymm h1 h2'

/-- **Lemma `lem:vector-conformal-invariance`**: for `d ≥ 3` and any Möbius transformation `F`,
`F^*` maps `Y_d` bijectively onto itself (up to `=ᵐ` via `F.symm.pullbackOneForm`), preserves
`HasWeakExtDeriv`, `curlNormD`, `gaugeSeminormD`, `R_d_v`, and `Q_d_v`. -/
theorem lem_vector_conformal_invariance {d : ℕ} (hd : 3 ≤ d) (F : MobiusTransform d) :
    (∀ A, MemCurlSpaceD d A → MemCurlSpaceD d (F.pullbackOneForm A)) ∧
    (∀ A, MemCurlSpaceD d A → F.symm.pullbackOneForm (F.pullbackOneForm A) =ᵐ[volume] A ∧
      F.pullbackOneForm (F.symm.pullbackOneForm A) =ᵐ[volume] A) ∧
    (∀ {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
       {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)},
      HasWeakExtDeriv A B → MemLp A (ENNReal.ofReal d) volume →
        MemLp B (ENNReal.ofReal ((d : ℝ) / 2)) volume →
        HasWeakExtDeriv (F.pullbackOneForm A) (F.pullbackTwoForm B) ∧
        MemLp (F.pullbackOneForm A) (ENNReal.ofReal d) volume ∧
        MemLp (F.pullbackTwoForm B) (ENNReal.ofReal ((d : ℝ) / 2)) volume ∧
        (¬ (F.pullbackTwoForm B =ᵐ[volume] 0) ↔ ¬ (B =ᵐ[volume] 0)) ∧
        curlNormD d (F.pullbackTwoForm B) = curlNormD d B ∧
        gaugeSeminormD d (F.pullbackOneForm A) = gaugeSeminormD d A ∧
        R_d_v d (F.pullbackOneForm A) (F.pullbackTwoForm B) = R_d_v d A B ∧
        Q_d_v d (F.pullbackOneForm A) (F.pullbackTwoForm B) = Q_d_v d A B) := by
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hd2_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro A hmem
    rw [memCurlSpaceD_def] at hmem ⊢
    rcases hmem with ⟨hA, B, hB, hBm⟩
    exact ⟨(memLp_pullbackOneForm_iff hd1 F hA.aestronglyMeasurable).2 hA,
      F.pullbackTwoForm B, hasWeakExtDeriv_pullback hd2 F hB hA hBm,
      (memLp_pullbackTwoForm_iff hd2 F hBm.aestronglyMeasurable).2 hBm⟩
  · intro A _
    exact ⟨symm_pullbackOneForm_ae hd1 F A, pullbackOneForm_symm_ae hd1 F A⟩
  · intro A B hB hA hBm
    have hFB_ext := hasWeakExtDeriv_pullback hd2 F hB hA hBm
    have hFA_mem := (memLp_pullbackOneForm_iff hd1 F hA.aestronglyMeasurable).2 hA
    have hFB_mem := (memLp_pullbackTwoForm_iff hd2 F hBm.aestronglyMeasurable).2 hBm
    have hcurl : curlNormD d (F.pullbackTwoForm B) = curlNormD d B := by
      simp only [curlNormD_def]
      exact lpNorm_pullbackTwoForm hd2 F hBm.aestronglyMeasurable
    have hgauge : gaugeSeminormD d (F.pullbackOneForm A) = gaugeSeminormD d A :=
      gaugeSeminormD_pullback hd2 F hA
    have hne : ¬ (F.pullbackTwoForm B =ᵐ[volume] 0) ↔ ¬ (B =ᵐ[volume] 0) := by
      refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hlp : lpNorm ((d : ℝ) / 2) B = 0 := by
          rw [← lpNorm_pullbackTwoForm hd2 F hBm.aestronglyMeasurable,
            lpNorm_congr_ae h, lpNorm_zero]
        have h' := lpNorm_pos_of_not_ae_zero hd2_pos hBm
        exact by_contra fun hn ↦ (h' hn).ne' hlp
      · have hlp : lpNorm ((d : ℝ) / 2) (F.pullbackTwoForm B) = 0 := by
          rw [lpNorm_pullbackTwoForm hd2 F hBm.aestronglyMeasurable, lpNorm_congr_ae h, lpNorm_zero]
        have h' := lpNorm_pos_of_not_ae_zero hd2_pos hFB_mem
        exact by_contra fun hn ↦ (h' hn).ne' hlp
    have hR : R_d_v d (F.pullbackOneForm A) (F.pullbackTwoForm B) = R_d_v d A B := by
      simp only [R_d_v_def, hcurl, hgauge]
    have hQ : Q_d_v d (F.pullbackOneForm A) (F.pullbackTwoForm B) = Q_d_v d A B := by
      simp only [Q_d_v_def, hR]
    exact ⟨hFB_ext, hFA_mem, hFB_mem, hne, hcurl, hgauge, hR, hQ⟩

end ConformalInvariance

end Papers.arxiv_2610_15787
