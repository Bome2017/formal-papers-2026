/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongrong Chen, Guokuan Shao, Jujie Wu, Wei
   Xia, "Energy asymptotics of holomorphic functions with application to Calderón-Zygmund theory in
   $\mathbb{C}$", arXiv:2609.02601, https://arxiv.org/abs/2609.02601. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Analysis.Complex.LocalNormalForm
public import TauCeti.Analysis.Complex.Wirtinger.Weak
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.AreaFormula.Integral

/-!
# Shared foundations for `arxiv-2609.02601`

Distributional Poisson operator `HasWeakLaplacianOn`, localization for `HasWeakLaplacianOn` and
`TauCeti.HasWeakConjWirtingerDerivOn`, real-versus-complex weak derivative bridges, shrunk
holomorphic local normal-form coordinate balls, and one-dimensional Hausdorff curve integration.

## Main declarations

* `Papers.arxiv_2609_02601.HasWeakLaplacianOn`: distributional equation `Δ u = g` on `Ω`.
* `Papers.arxiv_2609_02601.hasWeakLaplacianOn_iff_locally`: open-cover localization of `Δ u = g`.
* `Papers.arxiv_2609_02601.hasWeakFDerivOn_of_hasWeakConjWirtingerDerivOn_ofReal`: recovers
  `HasWeakFDerivOn` for a real-valued function from its distributional `∂̄` derivative.
* `Papers.arxiv_2609_02601.memLpLoc_second_fderiv_of_memWkpLoc`: identifies the order-2 weak
  derivative with the classical second Fréchet derivative on the `C²` locus.
* `Papers.arxiv_2609_02601.exists_openPartialHomeomorph_ball_pow`: local holomorphic coordinate
  mapping onto `Metric.ball 0 r₀` reducing `f` to `w^m`.
* `Papers.arxiv_2609_02601.setIntegral_hausdorffMeasure_one_image`: `μH[1]` integral change of
  variables for injective differentiable curves `ℝ → ℂ`.
-/

public noncomputable section

open Complex Filter InnerProductSpace LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Laplacian Topology

namespace Papers.arxiv_2609_02601

/-! ### Distributional Laplacian and localization -/

section WeakLaplacian

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω Ω' : Opens ℂ} {u u₁ u₂ g g₁ g₂ : ℂ → F}

/-- Distributional Poisson equation `Δ u = g` on `Ω : Opens ℂ`: both `u` and `g` are locally
integrable on `Ω` and `∫ Δ φ • u = ∫ φ • g` for all compactly supported smooth real test
functions `φ : 𝓓(Ω, ℝ)`. -/
def HasWeakLaplacianOn (Ω : Opens ℂ) (u g : ℂ → F) : Prop :=
  LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn g Ω volume ∧
    ∀ φ : 𝓓(Ω, ℝ), ∫ z, Δ (φ : ℂ → ℝ) z • u z = ∫ z, (φ : ℂ → ℝ) z • g z

theorem hasWeakLaplacianOn_def :
    HasWeakLaplacianOn Ω u g =
      (LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn g Ω volume ∧
        ∀ φ : 𝓓(Ω, ℝ), ∫ z, Δ (φ : ℂ → ℝ) z • u z = ∫ z, (φ : ℂ → ℝ) z • g z) := by
  rfl

@[simp]
theorem hasWeakLaplacianOn_iff :
    HasWeakLaplacianOn Ω u g ↔
      LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn g Ω volume ∧
        ∀ φ : 𝓓(Ω, ℝ), ∫ z, Δ (φ : ℂ → ℝ) z • u z = ∫ z, (φ : ℂ → ℝ) z • g z := by
  rfl

theorem hasWeakLaplacianOn_zero_iff_weaklyHarmonicOn :
    HasWeakLaplacianOn Ω u 0 ↔ TauCeti.WeaklyHarmonicOn volume Ω u := by
  rw [hasWeakLaplacianOn_iff, TauCeti.weaklyHarmonicOn_iff]
  exact ⟨fun ⟨hu, _, h⟩ ↦ ⟨hu, fun φ ↦ by simpa using h φ⟩,
    fun ⟨hu, h⟩ ↦ ⟨hu, continuousOn_const.locallyIntegrableOn Ω.isOpen.measurableSet,
      fun φ ↦ by simpa using h φ⟩⟩

theorem HasWeakLaplacianOn.locallyIntegrableOn (h : HasWeakLaplacianOn Ω u g) :
    LocallyIntegrableOn u Ω volume :=
  h.1

theorem HasWeakLaplacianOn.locallyIntegrableOn_rhs (h : HasWeakLaplacianOn Ω u g) :
    LocallyIntegrableOn g Ω volume :=
  h.2.1

theorem HasWeakLaplacianOn.integral_laplacian_smul_eq (h : HasWeakLaplacianOn Ω u g)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ z, Δ (φ : ℂ → ℝ) z • u z = ∫ z, (φ : ℂ → ℝ) z • g z :=
  h.2.2 φ

theorem HasWeakLaplacianOn.mono (h : HasWeakLaplacianOn Ω u g) (hΩ : Ω' ≤ Ω) :
    HasWeakLaplacianOn Ω' u g :=
  ⟨h.1.mono_set hΩ, h.2.1.mono_set hΩ, fun φ ↦
    h.2.2 ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩⟩

private theorem integrable_testFunction_smul {w : ℂ → F} (hw : LocallyIntegrableOn w Ω volume)
    (φ : 𝓓(Ω, ℝ)) : Integrable (fun z ↦ (φ : ℂ → ℝ) z • w z) :=
  TestFunction.integrable_smul φ hw

private theorem integrable_laplacian_testFunction_smul {w : ℂ → F}
    (hw : LocallyIntegrableOn w Ω volume) (φ : 𝓓(Ω, ℝ)) :
    Integrable (fun z ↦ Δ (φ : ℂ → ℝ) z • w z) := by
  simpa only [TestFunction.laplacianCLM_apply] using
    TestFunction.integrable_smul (laplacianCLM ℝ ℂ 𝓓(Ω, ℝ) φ) hw

theorem HasWeakLaplacianOn.congr_ae (h : HasWeakLaplacianOn Ω u₁ g₁)
    (hu : u₁ =ᵐ[volume.restrict Ω] u₂) (hg : g₁ =ᵐ[volume.restrict Ω] g₂) :
    HasWeakLaplacianOn Ω u₂ g₂ := by
  refine ⟨h.1.congr hu, h.2.1.congr hg, fun φ ↦ ?_⟩
  have hL : ∫ z, Δ (φ : ℂ → ℝ) z • u₂ z = ∫ z, Δ (φ : ℂ → ℝ) z • u₁ z := by
    refine integral_congr_ae ?_
    filter_upwards [ae_imp_of_ae_restrict hu] with z hz
    by_cases hzΩ : z ∈ (Ω : Set ℂ)
    · rw [hz hzΩ]
    · rw [image_eq_zero_of_notMem_tsupport fun h' ↦
        hzΩ (φ.tsupport_subset (TauCeti.tsupport_laplacian_subset _ h'))]
      simp
  have hR : ∫ z, (φ : ℂ → ℝ) z • g₂ z = ∫ z, (φ : ℂ → ℝ) z • g₁ z := by
    refine integral_congr_ae ?_
    filter_upwards [ae_imp_of_ae_restrict hg] with z hz
    by_cases hzΩ : z ∈ (Ω : Set ℂ)
    · rw [hz hzΩ]
    · rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hzΩ (φ.tsupport_subset h')]
      simp
  rw [hL, h.2.2 φ, hR]

theorem HasWeakLaplacianOn.add (h₁ : HasWeakLaplacianOn Ω u₁ g₁)
    (h₂ : HasWeakLaplacianOn Ω u₂ g₂) :
    HasWeakLaplacianOn Ω (u₁ + u₂) (g₁ + g₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ ↦ ?_⟩
  simp only [Pi.add_apply, smul_add]
  rw [integral_add (integrable_laplacian_testFunction_smul h₁.1 φ)
      (integrable_laplacian_testFunction_smul h₂.1 φ),
    integral_add (integrable_testFunction_smul h₁.2.1 φ) (integrable_testFunction_smul h₂.2.1 φ),
    h₁.2.2 φ, h₂.2.2 φ]

theorem HasWeakLaplacianOn.neg (h : HasWeakLaplacianOn Ω u g) :
    HasWeakLaplacianOn Ω (-u) (-g) := by
  refine ⟨h.1.neg, h.2.1.neg, fun φ ↦ ?_⟩
  simp only [Pi.neg_apply, smul_neg, integral_neg, h.2.2 φ]

theorem HasWeakLaplacianOn.sub (h₁ : HasWeakLaplacianOn Ω u₁ g₁)
    (h₂ : HasWeakLaplacianOn Ω u₂ g₂) :
    HasWeakLaplacianOn Ω (u₁ - u₂) (g₁ - g₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem hasWeakLaplacianOn_of_contDiffOn (hu : ContDiffOn ℝ 2 u Ω) :
    HasWeakLaplacianOn Ω u (Δ u) := by
  refine ⟨hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet,
    (hu.continuousOn_laplacian Ω.isOpen).locallyIntegrableOn Ω.isOpen.measurableSet, fun φ ↦ ?_⟩
  exact hu.integral_laplacian_smul_eq_integral_smul_laplacian φ

/-- Localization of `HasWeakLaplacianOn`: checking `Δ u = g` locally near each point of `Ω`
implies `HasWeakLaplacianOn Ω u g`. -/
theorem hasWeakLaplacianOn_iff_locally :
    HasWeakLaplacianOn Ω u g ↔
      ∀ z ∈ (Ω : Set ℂ), ∃ V : Opens ℂ, z ∈ V ∧ HasWeakLaplacianOn V u g := by
  constructor
  · exact fun h z hz ↦ ⟨Ω, hz, h⟩
  · intro h
    have hu : LocallyIntegrableOn u Ω volume := by
      intro z hz
      obtain ⟨V, hzV, hV⟩ := h z hz
      have hi := hV.locallyIntegrableOn z hzV
      rw [V.isOpen.nhdsWithin_eq hzV] at hi
      exact hi.filter_mono nhdsWithin_le_nhds
    have hg : LocallyIntegrableOn g Ω volume := by
      intro z hz
      obtain ⟨V, hzV, hV⟩ := h z hz
      have hi := hV.locallyIntegrableOn_rhs z hzV
      rw [V.isOpen.nhdsWithin_eq hzV] at hi
      exact hi.filter_mono nhdsWithin_le_nhds
    let T : 𝓓(Ω, ℝ) →+ F := AddMonoidHom.ofClass (
      (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) volume u).comp
        (laplacianCLM ℝ ℂ 𝓓(Ω, ℝ) : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ)) -
      TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) volume g)
    have hT (φ : 𝓓(Ω, ℝ)) : T φ =
        (∫ z, Δ (φ : ℂ → ℝ) z • u z) - ∫ z, (φ : ℂ → ℝ) z • g z := by
      simp only [T, AddMonoidHom.coe_ofClass, sub_apply, ContinuousLinearMap.comp_apply,
        TestFunction.integralAgainstBilinCLM_eq_integral hu,
        TestFunction.integralAgainstBilinCLM_eq_integral hg, ContinuousLinearMap.lsmul_apply,
        TestFunction.laplacianCLM_apply]
    have hzero := AddMonoidHom.eq_zero_of_locally_vanishing T fun z hz ↦ ?_
    · refine ⟨hu, hg, fun φ ↦ ?_⟩
      apply sub_eq_zero.1
      simpa only [← hT, AddMonoidHom.zero_apply] using DFunLike.congr_fun hzero φ
    · obtain ⟨V, hzV, hV⟩ := h z hz
      refine ⟨V, V.isOpen, hzV, fun φ hφ ↦ ?_⟩
      let ψ : 𝓓(V, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
      rw [hT]
      exact sub_eq_zero.2 (hV.integral_laplacian_smul_eq ψ)

end WeakLaplacian

section ComplexRealBridge

/-- Localization of `TauCeti.HasWeakConjWirtingerDerivOn`: checking `∂̄ u = g` locally near each
point of `Ω` implies `HasWeakConjWirtingerDerivOn volume Ω u g`. -/
theorem hasWeakConjWirtingerDerivOn_iff_locally {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {Ω : Opens ℂ} {u g : ℂ → F} :
    TauCeti.HasWeakConjWirtingerDerivOn volume Ω u g ↔
      ∀ z ∈ (Ω : Set ℂ), ∃ V : Opens ℂ, z ∈ V ∧
        TauCeti.HasWeakConjWirtingerDerivOn volume V u g := by
  constructor
  · exact fun h z hz ↦ ⟨Ω, hz, h⟩
  · intro h
    have hu : LocallyIntegrableOn u Ω volume := by
      intro z hz
      obtain ⟨V, hzV, hV⟩ := h z hz
      have hi := hV.locallyIntegrableOn z hzV
      rw [V.isOpen.nhdsWithin_eq hzV] at hi
      exact hi.filter_mono nhdsWithin_le_nhds
    have hg : LocallyIntegrableOn g Ω volume := by
      intro z hz
      obtain ⟨V, hzV, hV⟩ := h z hz
      have hi := hV.locallyIntegrableOn_deriv z hzV
      rw [V.isOpen.nhdsWithin_eq hzV] at hi
      exact hi.filter_mono nhdsWithin_le_nhds
    let L1 : 𝓓(Ω, ℝ) →L[ℝ] F :=
      (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) volume u).comp
        (TestFunction.lineDerivCLM ℝ (1 : ℂ) : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ))
    let LI : 𝓓(Ω, ℝ) →L[ℝ] F := (I • ContinuousLinearMap.id ℝ F).comp
      ((TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) volume u).comp
        (TestFunction.lineDerivCLM ℝ (I : ℂ) : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ)))
    let LG : 𝓓(Ω, ℝ) →L[ℝ] F := ((2 : ℂ) • ContinuousLinearMap.id ℝ F).comp
      (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) volume g)
    let T : 𝓓(Ω, ℝ) →+ F := AddMonoidHom.ofClass ((L1 + LI) + LG)
    have hT (φ : 𝓓(Ω, ℝ)) : T φ =
        (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z) +
          I • (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z I • u z) +
          (2 : ℂ) • ∫ z, (φ : ℂ → ℝ) z • g z := by
      simp only [T, L1, LI, LG, AddMonoidHom.coe_ofClass, add_apply,
        ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        TestFunction.integralAgainstBilinCLM_eq_integral hu,
        TestFunction.integralAgainstBilinCLM_eq_integral hg,
        ContinuousLinearMap.lsmul_apply, TestFunction.lineDerivCLM_apply_of_le le_top]
    have hzero := AddMonoidHom.eq_zero_of_locally_vanishing T fun z hz ↦ ?_
    · refine TauCeti.hasWeakConjWirtingerDerivOn_iff.2 ⟨inferInstance, hu, hg, fun φ ↦ ?_⟩
      have hφ := DFunLike.congr_fun hzero φ
      rw [hT, AddMonoidHom.zero_apply, add_eq_zero_iff_eq_neg] at hφ
      exact hφ.trans (neg_smul (2 : ℂ) _).symm
    · obtain ⟨V, hzV, hV⟩ := h z hz
      refine ⟨V, V.isOpen, hzV, fun φ hφ ↦ ?_⟩
      let ψ : 𝓓(V, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
      rw [hT, add_eq_zero_iff_eq_neg]
      have hψ := hV.integral_lineDeriv_smul_add_I_smul_eq_neg_two_smul_integral_smul ψ
      rw [neg_smul] at hψ
      exact hψ

/-- For a real-valued function `u : ℂ → ℝ`, a distributional `∂̄` derivative `h : ℂ → ℂ` of
`z ↦ (u z : ℂ)` yields the real weak Fréchet derivative
`z ↦ 2 • ((h z).re • Complex.reCLM + (h z).im • Complex.imCLM)`. -/
theorem hasWeakFDerivOn_of_hasWeakConjWirtingerDerivOn_ofReal {Ω : Opens ℂ}
    {u : ℂ → ℝ} {h : ℂ → ℂ}
    (hw : TauCeti.HasWeakConjWirtingerDerivOn volume Ω (fun z ↦ (u z : ℂ)) h) :
    TauCeti.HasWeakFDerivOn volume Ω u
      (fun z ↦ 2 • ((h z).re • Complex.reCLM + (h z).im • Complex.imCLM)) := by
  have hu_loc : LocallyIntegrableOn u Ω volume := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      hw.locallyIntegrableOn.continuousOn_clm_apply (A := fun _ : ℂ ↦ Complex.reCLM)
        Ω.isOpen.isLocallyClosed continuousOn_const
  have hh_re : LocallyIntegrableOn (fun z ↦ 2 * (h z).re) Ω volume := by
    simpa only [smul_apply, Complex.reCLM_apply, smul_eq_mul] using
      hw.locallyIntegrableOn_deriv.continuousOn_clm_apply
        (A := fun _ : ℂ ↦ (2 : ℝ) • Complex.reCLM) Ω.isOpen.isLocallyClosed continuousOn_const
  have hh_im : LocallyIntegrableOn (fun z ↦ 2 * (h z).im) Ω volume := by
    simpa only [smul_apply, Complex.imCLM_apply, smul_eq_mul] using
      hw.locallyIntegrableOn_deriv.continuousOn_clm_apply
        (A := fun _ : ℂ ↦ (2 : ℝ) • Complex.imCLM) Ω.isOpen.isLocallyClosed continuousOn_const
  have hx : TauCeti.HasWeakLineDerivOn volume Ω u (fun z ↦ 2 * (h z).re) 1 := by
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hu_loc, hh_re, fun φ ↦ ?_⟩
    have heq := hw.integral_lineDeriv_smul_add_I_smul_eq_neg_two_smul_integral_smul φ
    have hre := congrArg Complex.re heq
    have hI1 : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z 1 • (u z : ℂ)) :=
      TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hw.locallyIntegrableOn φ 1
    have hII : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z I • (u z : ℂ)) :=
      TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hw.locallyIntegrableOn φ I
    have hIg : Integrable (fun z ↦ (φ : ℂ → ℝ) z • h z) :=
      TestFunction.integrable_smul φ hw.locallyIntegrableOn_deriv
    have h1 : (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • (u z : ℂ)).re =
        ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI1]
      simp [Complex.reCLM_apply]
    have h2 : (I • ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z I • (u z : ℂ)).re = 0 := by
      rw [smul_eq_mul, Complex.I_mul_re, ← Complex.imCLM_apply,
        ← Complex.imCLM.integral_comp_comm hII]
      simp [Complex.imCLM_apply]
    have h3 : (-(2 : ℂ) • ∫ z, (φ : ℂ → ℝ) z • h z).re =
        -∫ z, (φ : ℂ → ℝ) z • (2 * (h z).re) := by
      rw [neg_smul, Complex.neg_re, ← Complex.ofReal_ofNat, smul_eq_mul,
        Complex.re_ofReal_mul, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hIg]
      simp [Complex.reCLM_apply, ← integral_const_mul, mul_left_comm]
    rw [Complex.add_re, h1, h2, add_zero, h3] at hre
    exact hre
  have hy : TauCeti.HasWeakLineDerivOn volume Ω u (fun z ↦ 2 * (h z).im) I := by
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hu_loc, hh_im, fun φ ↦ ?_⟩
    have heq := hw.integral_lineDeriv_smul_add_I_smul_eq_neg_two_smul_integral_smul φ
    have him := congrArg Complex.im heq
    have hI1 : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z 1 • (u z : ℂ)) :=
      TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hw.locallyIntegrableOn φ 1
    have hII : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z I • (u z : ℂ)) :=
      TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hw.locallyIntegrableOn φ I
    have hIg : Integrable (fun z ↦ (φ : ℂ → ℝ) z • h z) :=
      TestFunction.integrable_smul φ hw.locallyIntegrableOn_deriv
    have h1 : (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • (u z : ℂ)).im = 0 := by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hI1]
      simp [Complex.imCLM_apply]
    have h2 : (I • ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z I • (u z : ℂ)).im =
        ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z I • u z := by
      rw [smul_eq_mul, Complex.I_mul_im, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm hII]
      simp [Complex.reCLM_apply]
    have h3 : (-(2 : ℂ) • ∫ z, (φ : ℂ → ℝ) z • h z).im =
        -∫ z, (φ : ℂ → ℝ) z • (2 * (h z).im) := by
      rw [neg_smul, Complex.neg_im, ← Complex.ofReal_ofNat, smul_eq_mul,
        Complex.im_ofReal_mul, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hIg]
      simp [Complex.imCLM_apply, ← integral_const_mul, mul_left_comm]
    rw [Complex.add_im, h1, h2, zero_add, h3] at him
    exact him
  refine Complex.orthonormalBasisOneI.toBasis.hasWeakFDerivOn_of_forall hu_loc fun i ↦ ?_
  fin_cases i
  · simpa [Complex.toBasis_orthonormalBasisOneI, Complex.coe_orthonormalBasisOneI] using hx
  · simpa [Complex.toBasis_orthonormalBasisOneI, Complex.coe_orthonormalBasisOneI] using hy

/-- Local `W^{k,p}` membership is equivalent for a real-valued function `u : ℂ → ℝ` and its
complexification `z ↦ (u z : ℂ)`. -/
theorem memWkpLoc_ofReal_iff (p : ℝ≥0∞) (U : Set ℂ) (k : ℕ) (u : ℂ → ℝ) :
    TauCeti.MemWkpLoc p U k (fun z ↦ (u z : ℂ)) ↔ TauCeti.MemWkpLoc p U k u := by
  constructor
  · intro h
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using h.clm_comp Complex.reCLM
  · intro h
    simpa only [Complex.ofRealCLM_apply] using h.clm_comp Complex.ofRealCLM

/-- If `u ∈ W^{1,p}_{loc}(Ω)` and `u` is `C¹` on an open subset `V ⊆ Ω`, then any weak derivative of
`u` agrees a.e. on `V` with `fderiv ℝ u`. -/
theorem hasWeakFDerivOn_ae_eq_fderiv_of_isOpen {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {Ω V : Opens ℂ} (hVΩ : V ≤ Ω)
    {u : ℂ → F} {D₁ : ℂ → ℂ →L[ℝ] F} (hD₁ : TauCeti.HasWeakFDerivOn volume Ω u D₁)
    (hu : ContDiffOn ℝ 1 u V) :
    D₁ =ᵐ[volume.restrict V] fderiv ℝ u := by
  have hcl : TauCeti.HasWeakFDerivOn volume V u (fderiv ℝ u) := by
    have := hu.memWkpLoc (p := ⊤) (U := (V : Set ℂ)) le_rfl
    obtain ⟨D, hD, -⟩ := this.exists_weakFDeriv_of_isOpen
    have hD' : D =ᵐ[volume.restrict V] fderiv ℝ u := by
      refine hD.ae_eq_fderiv ?_ ?_
      · exact (hu.continuousOn_fderiv_of_isOpen V.isOpen le_rfl).locallyIntegrableOn
          V.isOpen.measurableSet
      · intro z hz
        exact (hu.differentiableOn one_ne_zero).differentiableAt (V.isOpen.mem_nhds hz)
    exact hD.congr_ae_deriv hD'
  exact (hD₁.mono hVΩ).ae_eq hcl

/-- If `u ∈ W^{2,p}_{loc}(V)` and `u` is `C²` on `V \ s` where `s` is closed of measure zero,
then `fderiv ℝ (fderiv ℝ u)` is locally `Lᵖ` on `V`. -/
theorem memLpLoc_second_fderiv_of_memWkpLoc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞} {V : Opens ℂ}
    {s : Set ℂ} (hs : volume s = 0) {u : ℂ → F} (hu2 : TauCeti.MemWkpLoc p V 2 u)
    (hC2 : ContDiffOn ℝ 2 u ((V : Set ℂ) \ s)) (hs_cl : IsClosed s) :
    TauCeti.MemLpLoc p V (fderiv ℝ (fderiv ℝ u)) := by
  obtain ⟨D₁, hD₁, hD₁w⟩ := hu2.exists_weakFDeriv_of_isOpen
  obtain ⟨D₂, hD₂, hD₂p⟩ := hD₁w.exists_weakFDeriv_of_isOpen
  let V₀ : Opens ℂ := ⟨(V : Set ℂ) \ s, V.isOpen.sdiff hs_cl⟩
  have hV₀ : V₀ ≤ V := sdiff_subset
  have hD₁_eq : D₁ =ᵐ[volume.restrict V₀] fderiv ℝ u :=
    hasWeakFDerivOn_ae_eq_fderiv_of_isOpen hV₀ hD₁ (hC2.of_le (by norm_num))
  have hD₂_V₀ : TauCeti.HasWeakFDerivOn volume V₀ (fderiv ℝ u) D₂ :=
    (hD₂.mono hV₀).congr_ae hD₁_eq
  have hD₂_eq_V₀ : D₂ =ᵐ[volume.restrict V₀] fderiv ℝ (fderiv ℝ u) := by
    have hD₁_c2 : ContDiffOn ℝ 1 (fderiv ℝ u) V₀ :=
      hC2.fderiv_of_isOpen V₀.isOpen (m := 1) (by norm_num)
    have hloc2 : LocallyIntegrableOn (fderiv ℝ (fderiv ℝ u)) V₀ volume :=
      (hD₁_c2.continuousOn_fderiv_of_isOpen V₀.isOpen le_rfl).locallyIntegrableOn
        V₀.isOpen.measurableSet
    refine hD₂_V₀.ae_eq_fderiv hloc2 fun z hz ↦ ?_
    exact (hD₁_c2.differentiableOn one_ne_zero).differentiableAt (V₀.isOpen.mem_nhds hz)
  have hV_eq : volume.restrict (V₀ : Set ℂ) = volume.restrict (V : Set ℂ) := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [compl_mem_ae_iff.mpr hs] with z hz
    by_cases hzV : z ∈ (V : Set ℂ) <;> simp [V₀, hzV, show z ∉ s from hz]
  rw [hV_eq] at hD₂_eq_V₀
  exact (TauCeti.memWkpLoc_zero_iff.1 hD₂p).congr_ae hD₂_eq_V₀

/-- Pure second Wirtinger derivative `∂_z^2 u` is bounded pointwise by `‖fderiv ℝ (fderiv ℝ u) z‖`
at `C²` points `z` for complex-valued functions `u : ℂ → F`. -/
theorem norm_wirtingerDeriv_wirtingerDeriv_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] {u : ℂ → G} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    ‖TauCeti.wirtingerDeriv (fun w ↦ TauCeti.wirtingerDeriv u w 1) z 1‖ ≤
      ‖fderiv ℝ (fderiv ℝ u) z‖ := by
  have hD : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : ∀ w, TauCeti.wirtingerDeriv u w 1 =
      (2 : ℂ)⁻¹ • (fderiv ℝ u w 1 - I • fderiv ℝ u w I) := fun w ↦ by
    rw [TauCeti.wirtingerDeriv_apply]
    simp
  have hd : ∀ v : ℂ, fderiv ℝ (fun w ↦ TauCeti.wirtingerDeriv u w 1) z v =
      (2 : ℂ)⁻¹ • (fderiv ℝ (fderiv ℝ u) z v 1 - I • fderiv ℝ (fderiv ℝ u) z v I) := by
    intro v
    have hfun : (fun w ↦ TauCeti.wirtingerDeriv u w 1) =
        (2 : ℂ)⁻¹ • ((fun w ↦ fderiv ℝ u w 1) - I • fun w ↦ fderiv ℝ u w I) := funext h1
    have hd1 := hD.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)
    have hdI := hD.hasFDerivAt.clm_apply (hasFDerivAt_const (I : ℂ) z)
    have hsm := (hd1.sub (hdI.const_smul I)).const_smul (2 : ℂ)⁻¹
    rw [← hfun] at hsm
    simpa [smul_sub] using DFunLike.congr_fun hsm.fderiv v
  rw [TauCeti.wirtingerDeriv_apply]
  simp only [smul_eq_mul, mul_one, hd 1, hd I]
  have hnorm : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 →
      ‖fderiv ℝ (fderiv ℝ u) z a b‖ ≤ ‖fderiv ℝ (fderiv ℝ u) z‖ := by
    intro a b ha hb
    calc ‖fderiv ℝ (fderiv ℝ u) z a b‖
        ≤ ‖fderiv ℝ (fderiv ℝ u) z a‖ * ‖b‖ := (fderiv ℝ (fderiv ℝ u) z a).le_opNorm b
      _ = ‖fderiv ℝ (fderiv ℝ u) z a‖ := by rw [hb, mul_one]
      _ ≤ ‖fderiv ℝ (fderiv ℝ u) z‖ * ‖a‖ := (fderiv ℝ (fderiv ℝ u) z).le_opNorm a
      _ = ‖fderiv ℝ (fderiv ℝ u) z‖ := by rw [ha, mul_one]
  calc ‖(2 : ℂ)⁻¹ • ((2 : ℂ)⁻¹ • (fderiv ℝ (fderiv ℝ u) z 1 1 -
          I • fderiv ℝ (fderiv ℝ u) z 1 I) -
        I • ((2 : ℂ)⁻¹ • (fderiv ℝ (fderiv ℝ u) z I 1 -
          I • fderiv ℝ (fderiv ℝ u) z I I)))‖
      = (1 / 4 : ℝ) * ‖(fderiv ℝ (fderiv ℝ u) z 1 1 - I • fderiv ℝ (fderiv ℝ u) z 1 I) -
          I • (fderiv ℝ (fderiv ℝ u) z I 1 - I • fderiv ℝ (fderiv ℝ u) z I I)‖ := by
        have h4 : ∀ x : G, (2 : ℂ)⁻¹ • ((2 : ℂ)⁻¹ • x) = ((4 : ℂ)⁻¹) • x := fun x ↦ by
          rw [smul_smul]; norm_num
        rw [smul_comm I (2 : ℂ)⁻¹, ← smul_sub, h4, norm_smul]
        norm_num
    _ ≤ (1 / 4 : ℝ) * (‖fderiv ℝ (fderiv ℝ u) z 1 1 - I • fderiv ℝ (fderiv ℝ u) z 1 I‖ +
          ‖I • (fderiv ℝ (fderiv ℝ u) z I 1 - I • fderiv ℝ (fderiv ℝ u) z I I)‖) := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (1 / 4 : ℝ) * ((‖fderiv ℝ (fderiv ℝ u) z 1 1‖ + ‖I • fderiv ℝ (fderiv ℝ u) z 1 I‖) +
          (‖fderiv ℝ (fderiv ℝ u) z I 1‖ + ‖I • fderiv ℝ (fderiv ℝ u) z I I‖)) := by
        gcongr
        · exact norm_sub_le _ _
        · rw [norm_smul, norm_I, one_mul]; exact norm_sub_le _ _
    _ ≤ (1 / 4 : ℝ) * ((‖fderiv ℝ (fderiv ℝ u) z‖ + ‖fderiv ℝ (fderiv ℝ u) z‖) +
          (‖fderiv ℝ (fderiv ℝ u) z‖ + ‖fderiv ℝ (fderiv ℝ u) z‖)) := by
        gcongr
        · exact hnorm 1 1 (by simp) (by simp)
        · rw [norm_smul, norm_I, one_mul]; exact hnorm 1 I (by simp) (by simp)
        · exact hnorm I 1 (by simp) (by simp)
        · rw [norm_smul, norm_I, one_mul]; exact hnorm I I (by simp) (by simp)
    _ = ‖fderiv ℝ (fderiv ℝ u) z‖ := by ring

end ComplexRealBridge

/-! ### Local holomorphic normal form on open balls -/

section LocalNormalForm

/-- Given a holomorphic function `f` on an open connected set `U` with `∃ z ∈ U, f z ≠ 0`, `f` has
only finitely many zeros on any compact subset `K ⊆ U`, and every zero `z₀ ∈ U` has finite positive
multiplicity `0 < analyticOrderNatAt f z₀`. -/
theorem finite_zeros_of_isCompact {f : ℂ → ℂ} {U K : Set ℂ} (hUo : IsOpen U)
    (hUc : IsPreconnected U) (hf : DifferentiableOn ℂ f U) (hf0 : ∃ z ∈ U, f z ≠ 0)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    {z ∈ K | f z = 0}.Finite ∧
      ∀ z₀ ∈ U, f z₀ = 0 → 0 < analyticOrderNatAt f z₀ ∧ analyticOrderAt f z₀ ≠ ⊤ := by
  have hfa : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hUo
  obtain ⟨w, hwU, hfw⟩ := hf0
  refine ⟨AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact
    hfa hUc hwU hfw hK hKU, fun z₀ hz₀ hfz₀ ↦ ?_⟩
  have hntop : analyticOrderAt f z₀ ≠ ⊤ := by
    intro htop
    have hz_ev : ∀ᶠ z in 𝓝 z₀, f z = 0 := analyticOrderAt_eq_top.mp htop
    have hEq0 := hfa.eqOn_zero_of_preconnected_of_frequently_eq_zero hUc hz₀
      (hz_ev.filter_mono nhdsWithin_le_nhds).frequently
    exact hfw (hEq0 hwU)
  refine ⟨?_, hntop⟩
  rw [Nat.pos_iff_ne_zero, ← Nat.cast_ne_zero (R := ℕ∞), Nat.cast_analyticOrderNatAt hntop]
  exact ((hfa z₀ hz₀).analyticOrderAt_ne_zero).mpr hfz₀

/-- At a zero `z₀` of finite positive multiplicity `m`, `f` admits a biholomorphic local coordinate
`e : B → Metric.ball 0 r₀` inside any prescribed neighborhood `W` such that `e z₀ = 0`,
`f z = e z ^ m` on `B`, and `deriv e` and `deriv e.symm` are uniformly bounded above and away from
zero. -/
theorem exists_openPartialHomeomorph_ball_pow {f : ℂ → ℂ} {z₀ : ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f z₀) (hm : 0 < m) (horder : analyticOrderAt f z₀ = m) (hf0 : f z₀ = 0)
    {W : Set ℂ} (hW : W ∈ 𝓝 z₀) :
    ∃ (r₀ : ℝ) (e : OpenPartialHomeomorph ℂ ℂ),
      0 < r₀ ∧ z₀ ∈ e.source ∧ e z₀ = 0 ∧ e.source ⊆ W ∧ e.target = Metric.ball 0 r₀ ∧
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm (Metric.ball 0 r₀) ∧
      (∀ z ∈ e.source, f z = e z ^ m) ∧
      (∀ z ∈ e.source, deriv e z ≠ 0) ∧
      (∀ w ∈ Metric.ball 0 r₀, deriv e.symm w ≠ 0) ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
        (∀ z ∈ e.source, c₁ ≤ ‖deriv e z‖ ∧ ‖deriv e z‖ ≤ c₂) ∧
        (∀ w ∈ Metric.ball 0 r₀, c₁ ≤ ‖deriv e.symm w‖ ∧ ‖deriv e.symm w‖ ≤ c₂) := by
  have hord' : analyticOrderAt (fun z ↦ f z - f z₀) z₀ = m := by
    simpa [hf0] using horder
  obtain ⟨e₀, hz₀, he₀0, he₀W, he₀a, he₀sa, he₀pow⟩ :=
    hf.exists_openPartialHomeomorph_sub_eq_pow hm hord' hW
  have h0t : (0 : ℂ) ∈ e₀.target := by simpa [he₀0] using e₀.map_source hz₀
  have hinv_deriv : deriv e₀.symm 0 * deriv e₀ z₀ = 1 := by
    have hs := (he₀sa 0 h0t).differentiableAt.hasDerivAt
    rw [← he₀0] at hs
    have hcomp := hs.comp z₀ (he₀a z₀ hz₀).differentiableAt.hasDerivAt
    have hId : (e₀.symm ∘ e₀) =ᶠ[𝓝 z₀] id := by
      filter_upwards [e₀.open_source.mem_nhds hz₀] with z hz
      exact e₀.left_inv hz
    have h1 : deriv (e₀.symm ∘ e₀) z₀ = 1 :=
      (hId.hasDerivAt_iff.mpr (hasDerivAt_id z₀)).deriv
    rw [hcomp.deriv, he₀0] at h1
    exact h1
  have hderiv0 : deriv e₀ z₀ ≠ 0 := right_ne_zero_of_mul (hinv_deriv ▸ one_ne_zero)
  have hderiv_s0 : deriv e₀.symm 0 ≠ 0 := left_ne_zero_of_mul (hinv_deriv ▸ one_ne_zero)
  have hcont_d : ContinuousAt (fun z ↦ ‖deriv e₀ z‖) z₀ :=
    (he₀a z₀ hz₀).deriv.continuousAt.norm
  have hcont_ds : ContinuousAt (fun w ↦ ‖deriv e₀.symm w‖) 0 :=
    (he₀sa 0 h0t).deriv.continuousAt.norm
  have hpos_d : 0 < ‖deriv e₀ z₀‖ := norm_pos_iff.mpr hderiv0
  have hpos_ds : 0 < ‖deriv e₀.symm 0‖ := norm_pos_iff.mpr hderiv_s0
  let m0 := min (‖deriv e₀ z₀‖ / 2) (‖deriv e₀.symm 0‖ / 2)
  let M0 := max (2 * ‖deriv e₀ z₀‖) (2 * ‖deriv e₀.symm 0‖)
  have hm0 : 0 < m0 := lt_min (half_pos hpos_d) (half_pos hpos_ds)
  have hm0M0 : m0 ≤ M0 :=
    le_trans (min_le_left _ _) (le_trans (by linarith [hpos_d]) (le_max_left _ _))
  have hnhds_t :
      (e₀.target ∩ {w | m0 ≤ ‖deriv e₀.symm w‖ ∧ ‖deriv e₀.symm w‖ ≤ M0}) ∈ 𝓝 (0 : ℂ) := by
    refine inter_mem (e₀.open_target.mem_nhds h0t) ?_
    exact hcont_ds.preimage_mem_nhds (Icc_mem_nhds
      (lt_of_le_of_lt (min_le_right _ _) (by linarith [hpos_ds]))
      (lt_of_lt_of_le (by linarith [hpos_ds]) (le_max_right _ _)))
  have hnhds_s : (e₀.source ∩ {z | m0 ≤ ‖deriv e₀ z‖ ∧ ‖deriv e₀ z‖ ≤ M0}) ∈ 𝓝 z₀ := by
    refine inter_mem (e₀.open_source.mem_nhds hz₀) ?_
    exact hcont_d.preimage_mem_nhds (Icc_mem_nhds
      (lt_of_le_of_lt (min_le_left _ _) (by linarith [hpos_d]))
      (lt_of_lt_of_le (by linarith [hpos_d]) (le_max_left _ _)))
  have hpre :
      e₀.symm ⁻¹' (e₀.source ∩ {z | m0 ≤ ‖deriv e₀ z‖ ∧ ‖deriv e₀ z‖ ≤ M0}) ∈ 𝓝 (0 : ℂ) := by
    have hs_t : ContinuousAt e₀.symm 0 := (he₀sa 0 h0t).continuousAt
    rw [← show e₀.symm 0 = z₀ by simpa [he₀0] using e₀.left_inv hz₀] at hnhds_s
    exact hs_t.preimage_mem_nhds hnhds_s
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hnhds_t hpre)
  have himg : e₀.symm '' Metric.ball 0 r₀ = e₀.source ∩ e₀ ⁻¹' Metric.ball 0 r₀ := by
    ext z
    simp only [mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hwt : w ∈ e₀.target := (hball hw).1.1
      exact ⟨e₀.map_target hwt, by simpa [e₀.right_inv hwt] using hw⟩
    · rintro ⟨hz, hez⟩
      exact ⟨e₀ z, hez, e₀.left_inv hz⟩
  let e : OpenPartialHomeomorph ℂ ℂ :=
    e₀.restrOpen (e₀.symm '' Metric.ball 0 r₀) (by
      rw [himg]
      exact e₀.continuousOn.isOpen_inter_preimage e₀.open_source Metric.isOpen_ball)
  have he_src : e.source = e₀.source ∩ (e₀.symm '' Metric.ball 0 r₀) := by simp [e]
  have he_tgt : e.target = Metric.ball 0 r₀ := by
    have ht : e.target = e₀.target ∩ e₀.symm ⁻¹' (e₀.symm '' Metric.ball 0 r₀) := by simp [e]
    rw [ht]
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_image]
    constructor
    · rintro ⟨hw, y, hy, hyw⟩
      rwa [e₀.symm.injOn (hball hy).1.1 hw hyw] at hy
    · intro hw
      exact ⟨(hball hw).1.1, w, hw, rfl⟩
  refine ⟨r₀, e, hr₀, ?_, ?_, ?_, he_tgt, ?_, ?_, ?_, ?_, ?_, m0, M0, hm0, hm0M0, ?_, ?_⟩
  · rw [he_src]
    exact ⟨hz₀, 0, Metric.mem_ball_self hr₀, by simpa [he₀0] using e₀.left_inv hz₀⟩
  · simp [e, he₀0]
  · intro z hz
    rw [he_src] at hz
    exact he₀W hz.1
  · intro z hz
    rw [he_src] at hz
    exact he₀a z hz.1
  · intro w hw
    exact he₀sa w (hball hw).1.1
  · intro z hz
    rw [he_src] at hz
    simpa [e, hf0] using he₀pow z hz.1
  · intro z hz
    have hdz : deriv e z = deriv e₀ z :=
      (Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hz) fun _ _ ↦ rfl).deriv_eq
    rw [hdz]
    rw [he_src] at hz
    obtain ⟨w, hw, hwe⟩ := hz.2
    have hmem : m0 ≤ ‖deriv e₀ z‖ := hwe ▸ (hball hw).2.2.1
    intro h0
    rw [h0, norm_zero] at hmem
    linarith [hm0]
  · intro w hw
    have hds : deriv e.symm w = deriv e₀.symm w :=
      (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw) fun _ _ ↦ rfl).deriv_eq
    rw [hds]
    have hmem : m0 ≤ ‖deriv e₀.symm w‖ := (hball hw).1.2.1
    intro h0
    rw [h0, norm_zero] at hmem
    linarith [hm0]
  · intro z hz
    have hdz : deriv e z = deriv e₀ z :=
      (Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hz) fun _ _ ↦ rfl).deriv_eq
    rw [he_src] at hz
    obtain ⟨w, hw, hwe⟩ := hz.2
    rw [hdz, ← hwe]
    exact (hball hw).2.2
  · intro w hw
    have hds : deriv e.symm w = deriv e₀.symm w :=
      (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw) fun _ _ ↦ rfl).deriv_eq
    simpa [hds] using (hball hw).1.2

end LocalNormalForm

/-! ### One-dimensional Hausdorff curve integrals -/

section HausdorffCurve

/-- For a differentiable curve `γ : ℝ → ℂ`, the rectangular Jacobian `(fderiv ℝ γ θ).normDet`
equals `‖deriv γ θ‖`. -/
theorem normDet_fderiv_real_complex (γ : ℝ → ℂ) (θ : ℝ) :
    ((fderiv ℝ γ θ : ℝ →L[ℝ] ℂ) : ℝ →ₗ[ℝ] ℂ).normDet = ‖deriv γ θ‖ := by
  have hsq : (((fderiv ℝ γ θ : ℝ →L[ℝ] ℂ) : ℝ →ₗ[ℝ] ℂ).normDet) ^ 2 = ‖deriv γ θ‖ ^ 2 := by
    let b := OrthonormalBasis.singleton Unit ℝ
    have hgram := LinearMap.normDet_sq_eq_det_gram
      ((fderiv ℝ γ θ : ℝ →L[ℝ] ℂ) : ℝ →ₗ[ℝ] ℂ) b
    have hdet : (Matrix.gram ℝ (fun i ↦ (fderiv ℝ γ θ : ℝ →L[ℝ] ℂ) (b i))).det =
        ⟪fderiv ℝ γ θ (b ()), fderiv ℝ γ θ (b ())⟫_ℝ := by
      rw [Matrix.det_unique, Matrix.gram_apply]
    have hdet_cast :
        (((fderiv ℝ γ θ : ℝ →L[ℝ] ℂ) : ℝ →ₗ[ℝ] ℂ).normDet) ^ 2 =
          ⟪fderiv ℝ γ θ (b ()), fderiv ℝ γ θ (b ())⟫_ℝ := by
      exact_mod_cast (hgram.trans hdet)
    have h1 : fderiv ℝ γ θ (b ()) = deriv γ θ := by
      rw [OrthonormalBasis.coe_singleton, Pi.one_apply, fderiv_eq_smul_deriv, one_smul]
    rw [h1, real_inner_self_eq_norm_sq] at hdet_cast
    exact hdet_cast
  have hnonneg1 : 0 ≤ ((fderiv ℝ γ θ : ℝ →L[ℝ] ℂ) : ℝ →ₗ[ℝ] ℂ).normDet :=
    LinearMap.normDet_nonneg _
  nlinarith [norm_nonneg (deriv γ θ)]

/-- `1`-dimensional Hausdorff measure of the image of a measurable set `s ⊆ ℝ` under an injective
regular curve `γ : ℝ → ℂ` equals `∫⁻ θ in s, ‖deriv γ θ‖ₑ`. -/
theorem hausdorffMeasure_one_image_eq_lintegral {γ : ℝ → ℂ} {s : Set ℝ}
    (hs : MeasurableSet s) (hd : ∀ θ ∈ s, DifferentiableAt ℝ γ θ)
    (hdne : ∀ θ ∈ s, deriv γ θ ≠ 0) (hinj : InjOn γ s) :
    μH[1] (γ '' s) = ∫⁻ θ in s, ‖deriv γ θ‖ₑ := by
  rw [← Measure.euclideanHausdorffMeasure_one]
  have hinj_f : ∀ θ ∈ s, Function.Injective (fderiv ℝ γ θ) := fun θ hθ ↦
    ((LinearMap.normDet_ne_zero_tfae ((fderiv ℝ γ θ : ℝ →L[ℝ] ℂ) : ℝ →ₗ[ℝ] ℂ)).out 1 5).mp (by
      rw [normDet_fderiv_real_complex]
      exact norm_ne_zero_iff.mpr (hdne θ hθ))
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have harea := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
    (f := γ) hs hd hinj_f hinj
  rw [hfin] at harea
  rw [← harea]
  refine setLIntegral_congr_fun hs fun θ _ ↦ ?_
  rw [normDet_fderiv_real_complex, ofReal_norm]

/-- Bochner integral over a regular injective curve `γ '' s` against `μH[1]` equals the weighted
parameter integral `∫ θ in s, ‖deriv γ θ‖ • g (γ θ)`. -/
theorem setIntegral_hausdorffMeasure_one_image {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {γ : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hd : ∀ θ ∈ s, DifferentiableAt ℝ γ θ) (hdne : ∀ θ ∈ s, deriv γ θ ≠ 0)
    (hinj : InjOn γ s) (g : ℂ → F) :
    ∫ z in γ '' s, g z ∂μH[1] = ∫ θ in s, ‖deriv γ θ‖ • g (γ θ) := by
  rw [← Measure.euclideanHausdorffMeasure_one]
  have hinj_f : ∀ θ ∈ s, Function.Injective (fderiv ℝ γ θ) := fun θ hθ ↦
    ((LinearMap.normDet_ne_zero_tfae ((fderiv ℝ γ θ : ℝ →L[ℝ] ℂ) : ℝ →ₗ[ℝ] ℂ)).out 1 5).mp (by
      rw [normDet_fderiv_real_complex]
      exact norm_ne_zero_iff.mpr (hdne θ hθ))
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have harea := TauCeti.integral_image_eq_integral_normDet_fderiv_smul
    (f := γ) hs hd hinj_f hinj g
  rw [hfin] at harea
  rw [harea]
  refine setIntegral_congr_fun hs fun θ _ ↦ ?_
  rw [normDet_fderiv_real_complex]

end HausdorffCurve

end Papers.arxiv_2609_02601
