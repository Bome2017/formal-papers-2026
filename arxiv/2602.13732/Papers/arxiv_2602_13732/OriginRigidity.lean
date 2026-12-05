module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chika Hayashida, Joe Kamimoto, "Unbounded
   Reinhardt domains with finite-dimensional Bergman spaces in $\C^n$", arXiv:2602.13732,
   https://arxiv.org/abs/2602.13732, DOI: https://doi.org/10.1007/s12220-025-02297-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13732.BergmanInvariants

import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.RealDeriv
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.MeasureTheory.Group.Integral

/-!
# Biholomorphic Transformation Laws and Origin Linearity

This module formalizes under standard Lean axioms the two-domain Bergman transformation laws and
origin-linearity theorems on open domains in `EuclideanSpace ℂ (Fin n)` following Hayashida and
Kamimoto (after Ishi--Kai, Kim--Ninh--Yamamori, and Yamamori):

1. Two-domain biholomorphic transformation laws for `Complex.bergmanKernel`, `bergmanTMatrix`, and
   `bergmanInvariantB` under `Complex.IsBiholomorphicOn F Ω₁ Ω₂`.
2. Origin linearity of origin-fixing biholomorphisms between domains whose Bergman kernel and
   `T`-matrix are constant in `z` along `(z, 0)` with positive-definite origin `T`-matrix.
3. Verification of both origin constancy and positive-definiteness conditions on every open
   connected Reinhardt domain `Ω` containing `0` whose Bergman space contains `1, z_1, …, z_n`
   (without assuming `A²(Ω)` is finite-dimensional), yielding origin linearity for Reinhardt
   domains.

## Main declarations

* `Papers.arxiv_2602_13732.bergmanKernel_of_isBiholomorphicOn`,
  `Papers.arxiv_2602_13732.bergmanKernel_ne_zero_iff_of_isBiholomorphicOn`,
  `Papers.arxiv_2602_13732.bergmanTMatrix_of_isBiholomorphicOn`,
  `Papers.arxiv_2602_13732.bergmanInvariantB_of_isBiholomorphicOn`:
  two-domain biholomorphic transformation laws.
* `Papers.arxiv_2602_13732.eq_fderiv_zero_of_isBiholomorphicOn_origin`,
  `Papers.arxiv_2602_13732.exists_continuousLinearEquiv_of_isBiholomorphicOn_origin`:
  origin-fixing biholomorphisms between domains satisfying the origin Bergman conditions are
  restrictions of continuous `ℂ`-linear equivalences.
* `Papers.arxiv_2602_13732.memLp_const_one_iff_measure_lt_top`,
  `Papers.arxiv_2602_13732.reinhardt_re_bergmanKernel_origin_pos`,
  `Papers.arxiv_2602_13732.reinhardt_bergmanKernel_origin_eq`,
  `Papers.arxiv_2602_13732.reinhardt_conjWirtingerDeriv_bergmanKernel_origin`,
  `Papers.arxiv_2602_13732.reinhardt_bergmanTMatrix_origin_apply`,
  `Papers.arxiv_2602_13732.reinhardt_bergmanTMatrix_origin_eq_diagonal`,
  `Papers.arxiv_2602_13732.reinhardt_bergmanTMatrix_origin_eq`,
  `Papers.arxiv_2602_13732.reinhardt_bergmanTMatrix_origin_posDef`,
  `Papers.arxiv_2602_13732.reinhardt_bergman_origin_conditions`,
  `Papers.arxiv_2602_13732.eq_fderiv_zero_of_isBiholomorphicOn_reinhardt_origin`,
  `Papers.arxiv_2602_13732.exists_continuousLinearEquiv_of_isBiholomorphicOn_reinhardt_origin`:
  verification of the origin Bergman conditions on Reinhardt domains containing `0` whose Bergman
  space contains `1, z_1, …, z_n`, and the resulting Reinhardt origin-linearity theorems.

## Source correspondence

In `hsc251010.tex` (`arXiv:2602.13732`):

* Section 4, transformation laws (lines 689--705) and `\label{eqn:4.2}` (lines 708--713):
  `bergmanKernel_of_isBiholomorphicOn`, `bergmanTMatrix_of_isBiholomorphicOn`,
  `bergmanInvariantB_of_isBiholomorphicOn`.
* Section 4, Theorem 4.1 (lines 719--734): `eq_fderiv_zero_of_isBiholomorphicOn_origin`,
  `exists_continuousLinearEquiv_of_isBiholomorphicOn_origin`.
* Section 4, Lemma 4.2 (lines 749--757): `memLp_const_one_iff_measure_lt_top`,
  `reinhardt_re_bergmanKernel_origin_pos`, `reinhardt_bergmanKernel_origin_eq`,
  `reinhardt_bergmanTMatrix_origin_apply`, `reinhardt_bergmanTMatrix_origin_eq_diagonal`,
  `reinhardt_bergmanTMatrix_origin_eq`, `reinhardt_bergmanTMatrix_origin_posDef`,
  `reinhardt_bergman_origin_conditions`, `eq_fderiv_zero_of_isBiholomorphicOn_reinhardt_origin`,
  `exists_continuousLinearEquiv_of_isBiholomorphicOn_reinhardt_origin`.

## Formalization Notes

None.
-/

public section

open Filter Function Matrix MeasureTheory Metric Set
open scoped ComplexConjugate ComplexOrder ENNReal Matrix Topology

namespace Papers.arxiv_2602_13732

/-! ### Part 1: Two-Domain Biholomorphic Transformation Laws -/

private lemma differentiableOn_det_fderiv_eucl {n : ℕ}
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) :
    DifferentiableOn ℂ (fun x ↦ LinearMap.det (fderiv ℂ F x).toLinearMap) U := fun x hx ↦ by
  have hc2 : ContDiffAt ℂ 2 F x :=
    (hF.contDiffOn_of_finiteDimensional hU).contDiffAt (hU.mem_nhds hx)
  exact (((ContinuousLinearMap.contDiff_det (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin n))
    (r := 1)).differentiable one_ne_zero (fderiv ℂ F x)).comp x
      ((hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero)).differentiableWithinAt

private lemma abs_det_fderiv_real_eq_norm_sq_eucl {n : ℕ}
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {x : EuclideanSpace ℂ (Fin n)}
    (hd : DifferentiableAt ℂ F x) :
    |(fderiv ℝ F x).det| = ‖LinearMap.det (fderiv ℂ F x).toLinearMap‖ ^ 2 := by
  rw [hd.fderiv_restrictScalars ℝ, ContinuousLinearMap.det,
    ContinuousLinearMap.coe_restrictScalars, LinearMap.det_restrictScalars_eq_normSq,
    Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]

private lemma memLp_pullback_of_isBiholomorphicOn {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} [μ.IsAddHaarMeasure]
    {Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))} (hΩ₁ : IsOpen Ω₁)
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hF : Complex.IsBiholomorphicOn F Ω₁ Ω₂)
    {h : EuclideanSpace ℂ (Fin n) → ℂ} (hh : DifferentiableOn ℂ h Ω₂)
    (hm : MemLp h 2 (μ.restrict Ω₂)) :
    MemLp (fun x ↦ h (F x) * LinearMap.det (fderiv ℂ F x).toLinearMap) 2 (μ.restrict Ω₁) := by
  have : FiniteDimensional ℝ (EuclideanSpace ℂ (Fin n)) :=
    Module.Finite.trans ℂ (EuclideanSpace ℂ (Fin n))
  obtain ⟨hFd, hbij, -, -, -, -⟩ := Complex.isBiholomorphicOn_iff.mp hF
  let P : EuclideanSpace ℂ (Fin n) → ℂ :=
    fun x ↦ h (F x) * LinearMap.det (fderiv ℂ F x).toLinearMap
  have hPm : AEStronglyMeasurable P (μ.restrict Ω₁) :=
    ((hh.comp hFd hbij.mapsTo).mul
      (differentiableOn_det_fderiv_eucl hΩ₁ hFd)).continuousOn.aestronglyMeasurable
      hΩ₁.measurableSet
  rw [memLp_two_iff_integrable_sq_norm hPm]
  have hsq_h : IntegrableOn (fun y ↦ ‖h y‖ ^ 2) (F '' Ω₁) μ := by
    rw [hbij.image_eq]
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hjac := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hΩ₁.measurableSet
    (fun x hx ↦ ((hFd.differentiableAt (hΩ₁.mem_nhds hx)).restrictScalars ℝ).hasFDerivAt
      |>.hasFDerivWithinAt) hbij.injOn (fun y ↦ ‖h y‖ ^ 2)).mp hsq_h
  refine hjac.congr_fun (fun x hx ↦ ?_) hΩ₁.measurableSet
  dsimp only
  rw [abs_det_fderiv_real_eq_norm_sq_eucl (hFd.differentiableAt (hΩ₁.mem_nhds hx)), smul_eq_mul]
  simp only [P, norm_mul, mul_pow, mul_comm]

private lemma det_jacobianMatrix_ne_zero_of_isBiholomorphicOn {n : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hF : Complex.IsBiholomorphicOn F Ω₁ Ω₂) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω₁) :
    (jacobianMatrix F z).det ≠ 0 := by
  obtain ⟨G, hG_bihol, hleft, -⟩ := hF.exists_symm
  obtain ⟨hFd, hbij, -, -, -, -⟩ := Complex.isBiholomorphicOn_iff.mp hF
  obtain ⟨hGd, -, -, -, -, -⟩ := Complex.isBiholomorphicOn_iff.mp hG_bihol
  have hcomp := jacobianMatrix_comp (hFd.differentiableAt (hΩ₁.mem_nhds hz))
    (hGd.differentiableAt (hΩ₂.mem_nhds (hbij.mapsTo hz)))
  have hev : (G ∘ F) =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (hΩ₁.mem_nhds hz) fun x hx ↦ hleft hx
  have hid : jacobianMatrix (G ∘ F) z = 1 := by
    rw [jacobianMatrix_eq_toMatrix, hev.fderiv_eq, fderiv_id]
    exact LinearMap.toMatrix_id _
  rw [hid] at hcomp
  intro h0
  have h1 := congrArg Matrix.det hcomp
  rw [Matrix.det_one, Matrix.det_mul, h0, mul_zero] at h1
  exact one_ne_zero h1

private lemma isUnit_jacobianMatrix_of_isBiholomorphicOn {n : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hF : Complex.IsBiholomorphicOn F Ω₁ Ω₂) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω₁) :
    IsUnit (jacobianMatrix F z) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_jacobianMatrix_ne_zero_of_isBiholomorphicOn hΩ₁ hΩ₂ hF hz))

/-- **Two-domain biholomorphic transformation law for the Bergman kernel**: for open subsets
`Ω₁, Ω₂ ⊆ EuclideanSpace ℂ (Fin n)`, an additive Haar measure `μ`, and a biholomorphism
`hF : Complex.IsBiholomorphicOn F Ω₁ Ω₂`,
`K_{Ω₁}(z, w) = conj (det J_F(w)) * K_{Ω₂}(F z, F w) * det J_F(z)` for all `z, w ∈ Ω₁`. -/
theorem bergmanKernel_of_isBiholomorphicOn {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} [μ.IsAddHaarMeasure]
    {Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hF : Complex.IsBiholomorphicOn F Ω₁ Ω₂)
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω₁) (hw : w ∈ Ω₁) :
    Complex.bergmanKernel μ Ω₁ z w =
      conj (jacobianMatrix F w).det * Complex.bergmanKernel μ Ω₂ (F z) (F w) *
        (jacobianMatrix F z).det := by
  have : FiniteDimensional ℝ (EuclideanSpace ℂ (Fin n)) :=
    Module.Finite.trans ℂ (EuclideanSpace ℂ (Fin n))
  obtain ⟨G, hG_bihol, hleft, -⟩ := hF.exists_symm
  obtain ⟨hFd, hbij, -, -, -, -⟩ := Complex.isBiholomorphicOn_iff.mp hF
  obtain ⟨hGd, hGbij, -, -, -, -⟩ := Complex.isBiholomorphicOn_iff.mp hG_bihol
  let JF : EuclideanSpace ℂ (Fin n) → ℂ := fun x ↦ LinearMap.det (fderiv ℂ F x).toLinearMap
  let JG : EuclideanSpace ℂ (Fin n) → ℂ := fun y ↦ LinearMap.det (fderiv ℂ G y).toLinearMap
  have hJ_mul : ∀ x ∈ Ω₁, JG (F x) * JF x = 1 := fun x hx ↦ by
    have hcomp := jacobianMatrix_comp (hFd.differentiableAt (hΩ₁.mem_nhds hx))
      (hGd.differentiableAt (hΩ₂.mem_nhds (hbij.mapsTo hx)))
    have hev : (G ∘ F) =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem (hΩ₁.mem_nhds hx) fun y hy ↦ hleft hy
    have hid : jacobianMatrix (G ∘ F) x = 1 := by
      rw [jacobianMatrix_eq_toMatrix, hev.fderiv_eq, fderiv_id]
      exact LinearMap.toMatrix_id _
    have hdet := congrArg Matrix.det (hid.symm.trans hcomp)
    rwa [Matrix.det_one, Matrix.det_mul, det_jacobianMatrix_eq, det_jacobianMatrix_eq, eq_comm]
      at hdet
  have hJF_ne : ∀ x ∈ Ω₁, JF x ≠ 0 := fun x hx h0 ↦
    zero_ne_one ((mul_eq_zero_of_right (JG (F x)) h0).symm.trans (hJ_mul x hx))
  have hFw : F w ∈ Ω₂ := hbij.mapsTo hw
  let kFw : EuclideanSpace ℂ (Fin n) → ℂ := fun y ↦ Complex.bergmanKernel μ Ω₂ y (F w)
  let g : EuclideanSpace ℂ (Fin n) → ℂ := fun x ↦ conj (JF w) * kFw (F x) * JF x
  have hg_eq : g = fun x ↦ (kFw (F x) * JF x) * conj (JF w) := by ext x; ring
  have hgd : DifferentiableOn ℂ g Ω₁ :=
    hg_eq ▸ (((Complex.differentiableOn_bergmanKernel_left (μ := μ) hΩ₂ hFw).comp hFd
      hbij.mapsTo |>.mul (differentiableOn_det_fderiv_eucl hΩ₁ hFd)).mul_const _)
  have hgm : MemLp g 2 (μ.restrict Ω₁) :=
    hg_eq ▸ (memLp_pullback_of_isBiholomorphicOn hΩ₁ hF
      (Complex.differentiableOn_bergmanKernel_left (μ := μ) hΩ₂ hFw)
      (Complex.memLp_bergmanKernel_left (μ := μ) hΩ₂ hFw)).mul_const _
  rw [det_jacobianMatrix_eq, det_jacobianMatrix_eq]
  refine Complex.eq_bergmanKernel_of_reproducing hΩ₁ hw hgd hgm (fun f hfd hfm ↦ ?_) z hz
  let fG : EuclideanSpace ℂ (Fin n) → ℂ := fun y ↦ f (G y) * JG y
  have hfGd : DifferentiableOn ℂ fG Ω₂ :=
    (hfd.comp hGd hGbij.mapsTo).mul (differentiableOn_det_fderiv_eucl hΩ₂ hGd)
  have hrep_fG : ∫ y in Ω₂, Complex.bergmanKernel μ Ω₂ (F w) y * fG y ∂μ = f w * (JF w)⁻¹ := by
    rw [Complex.integral_bergmanKernel_mul_eq hΩ₂ hFw hfGd
      (memLp_pullback_of_isBiholomorphicOn hΩ₂ hG_bihol hfd hfm)]
    dsimp only [fG]
    rw [hleft hw, eq_inv_of_mul_eq_one_left (hJ_mul w hw)]
  have hchg : ∫ y in Ω₂, Complex.bergmanKernel μ Ω₂ (F w) y * fG y ∂μ =
      ∫ x in Ω₁, conj (kFw (F x) * JF x) * f x ∂μ := by
    have himg := integral_image_eq_integral_abs_det_fderiv_smul μ hΩ₁.measurableSet
      (fun x hx ↦ ((hFd.differentiableAt (hΩ₁.mem_nhds hx)).restrictScalars ℝ).hasFDerivAt
        |>.hasFDerivWithinAt) hbij.injOn (fun y ↦ Complex.bergmanKernel μ Ω₂ (F w) y * fG y)
    rw [hbij.image_eq] at himg
    rw [himg]
    refine setIntegral_congr_fun hΩ₁.measurableSet fun x hx ↦ ?_
    have hnormJ : ((‖LinearMap.det (fderiv ℂ F x).toLinearMap‖ ^ 2 : ℝ) : ℂ) =
        conj (JF x) * JF x := by
      dsimp only [JF]
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [abs_det_fderiv_real_eq_norm_sq_eucl (hFd.differentiableAt (hΩ₁.mem_nhds hx)),
      Complex.real_smul, hnormJ, Complex.bergmanKernel_conj_symm μ Ω₂ (F x) (F w)]
    dsimp only [fG, kFw]
    rw [hleft hx, eq_inv_of_mul_eq_one_left (hJ_mul x hx), map_mul]
    calc (conj (JF x) * JF x) *
            (conj (Complex.bergmanKernel μ Ω₂ (F x) (F w)) * (f x * (JF x)⁻¹))
        = (conj (Complex.bergmanKernel μ Ω₂ (F x) (F w)) * conj (JF x)) * f x *
            (JF x * (JF x)⁻¹) := by ring
      _ = (conj (Complex.bergmanKernel μ Ω₂ (F x) (F w)) * conj (JF x)) * f x := by
            rw [mul_inv_cancel₀ (hJF_ne x hx), mul_one]
  have hgoal : ∀ x ∈ Ω₁, conj (g x) * f x = JF w * (conj (kFw (F x) * JF x) * f x) := fun x _ ↦ by
    simp only [g, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  rw [setIntegral_congr_fun hΩ₁.measurableSet hgoal, integral_const_mul, ← hchg, hrep_fG,
    mul_comm (f w), ← mul_assoc, mul_inv_cancel₀ (hJF_ne w hw), one_mul]

/-- Under a biholomorphism `hF : Complex.IsBiholomorphicOn F Ω₁ Ω₂` between open domains,
`Complex.bergmanKernel μ Ω₁ z w ≠ 0` iff `Complex.bergmanKernel μ Ω₂ (F z) (F w) ≠ 0`. -/
theorem bergmanKernel_ne_zero_iff_of_isBiholomorphicOn {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} [μ.IsAddHaarMeasure]
    {Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hF : Complex.IsBiholomorphicOn F Ω₁ Ω₂)
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω₁) (hw : w ∈ Ω₁) :
    Complex.bergmanKernel μ Ω₁ z w ≠ 0 ↔ Complex.bergmanKernel μ Ω₂ (F z) (F w) ≠ 0 := by
  rw [bergmanKernel_of_isBiholomorphicOn hΩ₁ hΩ₂ hF hz hw]
  have hJz := det_jacobianMatrix_ne_zero_of_isBiholomorphicOn hΩ₁ hΩ₂ hF hz
  have hJw : conj (jacobianMatrix F w).det ≠ 0 :=
    star_ne_zero.mpr (det_jacobianMatrix_ne_zero_of_isBiholomorphicOn hΩ₁ hΩ₂ hF hw)
  simp [hJw, hJz]

/-- **Two-domain biholomorphic transformation law for `bergmanTMatrix`**: for open subsets
`Ω₁, Ω₂ ⊆ EuclideanSpace ℂ (Fin n)`, an additive Haar measure `μ`, a biholomorphism
`hF : Complex.IsBiholomorphicOn F Ω₁ Ω₂`, and `z, w ∈ Ω₁` with `K_{Ω₁}(z, w) ≠ 0`,
`T_{Ω₁}(z, w) = (J_F(w))ᴴ * T_{Ω₂}(F z, F w) * J_F(z)`. -/
theorem bergmanTMatrix_of_isBiholomorphicOn {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} [μ.IsAddHaarMeasure]
    {Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hF : Complex.IsBiholomorphicOn F Ω₁ Ω₂)
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω₁) (hw : w ∈ Ω₁)
    (hK : Complex.bergmanKernel μ Ω₁ z w ≠ 0) :
    bergmanTMatrix μ Ω₁ z w =
      (jacobianMatrix F w)ᴴ * bergmanTMatrix μ Ω₂ (F z) (F w) * jacobianMatrix F z := by
  let E := EuclideanSpace ℂ (Fin n)
  obtain ⟨hFd, hbij, -, -, -, -⟩ := Complex.isBiholomorphicOn_iff.mp hF
  have hFz : F z ∈ Ω₂ := hbij.mapsTo hz
  have hFw : F w ∈ Ω₂ := hbij.mapsTo hw
  have hK₂ : Complex.bergmanKernel μ Ω₂ (F z) (F w) ≠ 0 :=
    (bergmanKernel_ne_zero_iff_of_isBiholomorphicOn hΩ₁ hΩ₂ hF hz hw).mp hK
  let D : E → ℂ := fun x ↦ (jacobianMatrix F x).det
  have hD_diff : DifferentiableOn ℂ D Ω₁ :=
    (differentiableOn_det_fderiv_eucl hΩ₁ hFd).congr fun x _ ↦ det_jacobianMatrix_eq F x
  have hDz_ne : D z ≠ 0 := det_jacobianMatrix_ne_zero_of_isBiholomorphicOn hΩ₁ hΩ₂ hF hz
  ext j k
  rw [bergmanTMatrix_apply]
  have hK₁_cont : ContinuousAt (fun w' ↦ Complex.bergmanKernel μ Ω₁ z w') w :=
    (differentiableAt_bergmanKernel_snd μ hΩ₁ hz hw).continuousAt
  let ψ : Fin n → E → ℂ := fun b y ↦
    (Complex.bergmanKernel μ Ω₂ (F z) y)⁻¹ *
      TauCeti.wirtingerDeriv (fun y' ↦ Complex.bergmanKernel μ Ω₂ y' y) (F z)
        (EuclideanSpace.single b 1)
  let C_det : ℂ := (D z)⁻¹ * fderiv ℂ D z (EuclideanSpace.single k 1)
  have hev_w : (fun w' ↦ (Complex.bergmanKernel μ Ω₁ z w')⁻¹ *
        TauCeti.wirtingerDeriv (fun z' ↦ Complex.bergmanKernel μ Ω₁ z' w') z
          (EuclideanSpace.single k 1)) =ᶠ[𝓝 w]
      fun w' ↦ (∑ b : Fin n, jacobianMatrix F z b k * ψ b (F w')) + C_det := by
    filter_upwards [hΩ₁.mem_nhds hw, hK₁_cont.eventually_ne hK] with w' hw' hKw'
    have hFw' : F w' ∈ Ω₂ := hbij.mapsTo hw'
    have hK₂_w' : Complex.bergmanKernel μ Ω₂ (F z) (F w') ≠ 0 :=
      (bergmanKernel_ne_zero_iff_of_isBiholomorphicOn hΩ₁ hΩ₂ hF hz hw').mp hKw'
    let c : ℂ := conj (D w')
    have hc_ne : c ≠ 0 :=
      star_ne_zero.mpr (det_jacobianMatrix_ne_zero_of_isBiholomorphicOn hΩ₁ hΩ₂ hF hw')
    let A : E → ℂ := fun z' ↦ Complex.bergmanKernel μ Ω₂ (F z') (F w')
    have hA_diff : DifferentiableAt ℂ A z :=
      ((Complex.differentiableOn_bergmanKernel_left hΩ₂ hFw').differentiableAt
        (hΩ₂.mem_nhds hFz)).comp z (hFd.differentiableAt (hΩ₁.mem_nhds hz))
    have hD_at : DifferentiableAt ℂ D z := hD_diff.differentiableAt (hΩ₁.mem_nhds hz)
    have hev_z : (fun z' ↦ Complex.bergmanKernel μ Ω₁ z' w') =ᶠ[𝓝 z]
        fun z' ↦ c * (A z' * D z') := by
      filter_upwards [hΩ₁.mem_nhds hz] with z' hz'
      rw [bergmanKernel_of_isBiholomorphicOn hΩ₁ hΩ₂ hF hz' hw']
      dsimp [c, A, D]
      ring
    have hwirt_z : TauCeti.wirtingerDeriv (fun z' ↦ Complex.bergmanKernel μ Ω₁ z' w') z
        (EuclideanSpace.single k 1) =
        c * (fderiv ℂ A z (EuclideanSpace.single k 1) * D z +
          A z * fderiv ℂ D z (EuclideanSpace.single k 1)) := by
      rw [hev_z.wirtingerDeriv_eq]
      have hfd : HasFDerivAt (fun z' ↦ c * (A z' * D z'))
          (c • ((A z) • fderiv ℂ D z + (D z) • fderiv ℂ A z)) z := by
        simpa [smul_add, add_comm] using
          ((hA_diff.hasFDerivAt.mul hD_at.hasFDerivAt).const_mul c)
      rw [hfd.differentiableAt.wirtingerDeriv_eq_fderiv, hfd.fderiv]
      simp only [FunLike.coe_smul, add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hK₁_val : Complex.bergmanKernel μ Ω₁ z w' = c * A z * D z := by
      rw [bergmanKernel_of_isBiholomorphicOn hΩ₁ hΩ₂ hF hz hw']
    have hquot : (Complex.bergmanKernel μ Ω₁ z w')⁻¹ *
        TauCeti.wirtingerDeriv (fun z' ↦ Complex.bergmanKernel μ Ω₁ z' w') z
          (EuclideanSpace.single k 1) =
        (A z)⁻¹ * fderiv ℂ A z (EuclideanSpace.single k 1) + C_det := by
      rw [hK₁_val, hwirt_z]
      dsimp [C_det]
      have hAz_ne : A z ≠ 0 := hK₂_w'
      field_simp [hc_ne, hAz_ne, hDz_ne]
    rw [hquot]
    congr 1
    have hA_chain : fderiv ℂ A z (EuclideanSpace.single k 1) =
        TauCeti.wirtingerDeriv (fun y' ↦ Complex.bergmanKernel μ Ω₂ y' (F w')) (F z)
          (fderiv ℂ F z (EuclideanSpace.single k 1)) := by
      have hk₂_at : DifferentiableAt ℂ (fun y' ↦ Complex.bergmanKernel μ Ω₂ y' (F w')) (F z) :=
        (Complex.differentiableOn_bergmanKernel_left hΩ₂ hFw').differentiableAt (hΩ₂.mem_nhds hFz)
      rw [hk₂_at.wirtingerDeriv_eq_fderiv]
      change fderiv ℂ ((fun y' ↦ Complex.bergmanKernel μ Ω₂ y' (F w')) ∘ F) z
        (EuclideanSpace.single k 1) = _
      rw [fderiv_comp z hk₂_at (hFd.differentiableAt (hΩ₁.mem_nhds hz)),
        ContinuousLinearMap.comp_apply]
    have hvec_sum : fderiv ℂ F z (EuclideanSpace.single k 1) =
        ∑ b : Fin n, jacobianMatrix F z b k • EuclideanSpace.single b 1 := by
      simpa [jacobianMatrix_apply] using
        ((EuclideanSpace.basisFun (Fin n) ℂ).sum_repr
          (fderiv ℂ F z (EuclideanSpace.single k 1))).symm
    rw [hA_chain, hvec_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
    dsimp [ψ, A]
    ring
  rw [hev_w.conjWirtingerDeriv_eq]
  have hψ_diff : ∀ b : Fin n, DifferentiableAt ℝ (ψ b) (F w) := fun b ↦
    ((differentiableAt_bergmanKernel_snd μ hΩ₂ hFz hFw).inv hK₂).mul
      (hasFDerivAt_wirtingerDeriv_fst (contDiffAt_bergmanKernel_prod μ hΩ₂ hFz hFw (m := 2))
        (EuclideanSpace.single b 1)).differentiableAt
  have hF_at_w : DifferentiableAt ℂ F w := hFd.differentiableAt (hΩ₁.mem_nhds hw)
  have hsum_diff : DifferentiableAt ℝ
      (fun w' ↦ ∑ b : Fin n, jacobianMatrix F z b k * ψ b (F w')) w :=
    DifferentiableAt.fun_sum fun b _ ↦
      ((hψ_diff b).comp w (hF_at_w.restrictScalars ℝ)).const_mul _
  rw [show (fun w' ↦ (∑ b : Fin n, jacobianMatrix F z b k * ψ b (F w')) + C_det) =
      (fun w' ↦ ∑ b : Fin n, jacobianMatrix F z b k * ψ b (F w')) + fun _ ↦ C_det from rfl,
    TauCeti.conjWirtingerDeriv_add hsum_diff (differentiableAt_const C_det),
    conjWirtingerDeriv_const_fn, add_zero]
  have hsum_wirt := TauCeti.conjWirtingerDeriv_fun_sum
    (g := fun b w' ↦ jacobianMatrix F z b k * ψ b (F w')) (x := w) (s := Finset.univ)
    fun b _ ↦ ((hψ_diff b).comp w (hF_at_w.restrictScalars ℝ)).const_mul _
  rw [hsum_wirt, sum_apply]
  have hvec_w : fderiv ℂ F w (EuclideanSpace.single j 1) =
      ∑ a : Fin n, jacobianMatrix F w a j • EuclideanSpace.single a 1 := by
    simpa [jacobianMatrix_apply] using
      ((EuclideanSpace.basisFun (Fin n) ℂ).sum_repr
        (fderiv ℂ F w (EuclideanSpace.single j 1))).symm
  have hterm : ∀ b : Fin n,
      TauCeti.conjWirtingerDeriv (fun w' ↦ jacobianMatrix F z b k * ψ b (F w')) w
        (EuclideanSpace.single j 1) =
        ∑ a : Fin n, conj (jacobianMatrix F w a j) *
          bergmanTMatrix μ Ω₂ (F z) (F w) a b * jacobianMatrix F z b k := by
    intro b
    have hsmul : (fun w' ↦ jacobianMatrix F z b k * ψ b (F w')) =
        jacobianMatrix F z b k • (ψ b ∘ F) := rfl
    rw [hsmul, TauCeti.conjWirtingerDeriv_const_smul, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul,
      conjWirtingerDeriv_comp_differentiableAt_complex (hψ_diff b) hF_at_w,
      hvec_w, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ContinuousLinearMap.map_smulₛₗ, smul_eq_mul]
    dsimp [ψ]
    rw [← bergmanTMatrix_apply]
    ring
  simp_rw [hterm]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, starRingEnd_apply]

/-- **Two-domain biholomorphic invariance of `bergmanInvariantB`**: for open subsets
`Ω₁, Ω₂ ⊆ EuclideanSpace ℂ (Fin n)`, an additive Haar measure `μ`, a biholomorphism
`hF : Complex.IsBiholomorphicOn F Ω₁ Ω₂`, and `z ∈ Ω₁`,
`bergmanInvariantB μ Ω₁ z = bergmanInvariantB μ Ω₂ (F z)`. -/
theorem bergmanInvariantB_of_isBiholomorphicOn {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} [μ.IsAddHaarMeasure]
    {Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hF : Complex.IsBiholomorphicOn F Ω₁ Ω₂)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω₁) :
    bergmanInvariantB μ Ω₁ z = bergmanInvariantB μ Ω₂ (F z) := by
  have hJz_ne : (jacobianMatrix F z).det ≠ 0 :=
    det_jacobianMatrix_ne_zero_of_isBiholomorphicOn hΩ₁ hΩ₂ hF hz
  have hnorm_pos : 0 < ‖(jacobianMatrix F z).det‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr hJz_ne) 2
  have hconj_mul : conj (jacobianMatrix F z).det * (jacobianMatrix F z).det =
      ((‖(jacobianMatrix F z).det‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  by_cases hK : Complex.bergmanKernel μ Ω₁ z z = 0
  · have hK₂ : Complex.bergmanKernel μ Ω₂ (F z) (F z) = 0 := by
      by_contra hK₂_ne
      exact ((bergmanKernel_ne_zero_iff_of_isBiholomorphicOn hΩ₁ hΩ₂ hF hz hz).mpr hK₂_ne) hK
    simp [bergmanInvariantB_def, hK, hK₂]
  · have hT := bergmanTMatrix_of_isBiholomorphicOn hΩ₁ hΩ₂ hF hz hz hK
    have hdetT : (bergmanTMatrix μ Ω₁ z z).det =
        ((‖(jacobianMatrix F z).det‖ ^ 2 : ℝ) : ℂ) * (bergmanTMatrix μ Ω₂ (F z) (F z)).det := by
      rw [hT, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
      calc (conj (jacobianMatrix F z).det * (bergmanTMatrix μ Ω₂ (F z) (F z)).det) *
              (jacobianMatrix F z).det
          = (conj (jacobianMatrix F z).det * (jacobianMatrix F z).det) *
              (bergmanTMatrix μ Ω₂ (F z) (F z)).det := by ring
        _ = ((‖(jacobianMatrix F z).det‖ ^ 2 : ℝ) : ℂ) *
              (bergmanTMatrix μ Ω₂ (F z) (F z)).det := by rw [hconj_mul]
    have hKK : Complex.bergmanKernel μ Ω₁ z z =
        ((‖(jacobianMatrix F z).det‖ ^ 2 : ℝ) : ℂ) * Complex.bergmanKernel μ Ω₂ (F z) (F z) := by
      rw [bergmanKernel_of_isBiholomorphicOn hΩ₁ hΩ₂ hF hz hz]
      calc (conj (jacobianMatrix F z).det * Complex.bergmanKernel μ Ω₂ (F z) (F z)) *
              (jacobianMatrix F z).det
          = (conj (jacobianMatrix F z).det * (jacobianMatrix F z).det) *
              Complex.bergmanKernel μ Ω₂ (F z) (F z) := by ring
        _ = ((‖(jacobianMatrix F z).det‖ ^ 2 : ℝ) : ℂ) *
              Complex.bergmanKernel μ Ω₂ (F z) (F z) := by rw [hconj_mul]
    have hreT : (bergmanTMatrix μ Ω₁ z z).det.re =
        ‖(jacobianMatrix F z).det‖ ^ 2 * (bergmanTMatrix μ Ω₂ (F z) (F z)).det.re := by
      have h := congrArg Complex.re hdetT
      rwa [Complex.re_ofReal_mul] at h
    have hreK : (Complex.bergmanKernel μ Ω₁ z z).re =
        ‖(jacobianMatrix F z).det‖ ^ 2 * (Complex.bergmanKernel μ Ω₂ (F z) (F z)).re := by
      have h := congrArg Complex.re hKK
      rwa [Complex.re_ofReal_mul] at h
    rw [bergmanInvariantB_def, bergmanInvariantB_def, hreT, hreK,
      mul_div_mul_left _ _ hnorm_pos.ne']

/-! ### Part 2: Origin Linearity of Biholomorphisms under Bergman Origin Constancy -/

/-- **Origin linearity under Bergman origin constancy**: if `Ω₁, Ω₂ ⊆ EuclideanSpace ℂ (Fin n)` are
open domains (`Ω₁` connected and containing `0`) such that `K_{Ω₁}(z, 0) = K_{Ω₁}(0, 0)` with
`0 < (K_{Ω₁}(0, 0)).re`, `T_{Ω₁}(z, 0) = T_{Ω₁}(0, 0)` on `Ω₁`, and `T_{Ω₂}(w, 0) = T_{Ω₂}(0, 0)`
on `Ω₂` with `(T_{Ω₂}(0, 0)).PosDef`, then every biholomorphism `F : Ω₁ → Ω₂` satisfying `F 0 = 0`
satisfies `F z = fderiv ℂ F 0 z` for all `z ∈ Ω₁`. -/
theorem eq_fderiv_zero_of_isBiholomorphicOn_origin {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} [μ.IsAddHaarMeasure]
    {Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ₁ : IsOpen Ω₁) (hconn₁ : IsConnected Ω₁) (h0₁ : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω₁)
    (hΩ₂ : IsOpen Ω₂)
    (hK₁_pos : 0 < (Complex.bergmanKernel μ Ω₁ 0 0).re)
    (hK₁ : ∀ z ∈ Ω₁, Complex.bergmanKernel μ Ω₁ z 0 = Complex.bergmanKernel μ Ω₁ 0 0)
    (hT₁ : ∀ z ∈ Ω₁, bergmanTMatrix μ Ω₁ z 0 = bergmanTMatrix μ Ω₁ 0 0)
    (hT₂_pos : (bergmanTMatrix μ Ω₂ 0 0).PosDef)
    (hT₂ : ∀ w ∈ Ω₂, bergmanTMatrix μ Ω₂ w 0 = bergmanTMatrix μ Ω₂ 0 0)
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hF : Complex.IsBiholomorphicOn F Ω₁ Ω₂) (hF0 : F 0 = 0) :
    ∀ z ∈ Ω₁, F z = fderiv ℂ F 0 z := by
  obtain ⟨hFd, hbij, -, -, -, -⟩ := Complex.isBiholomorphicOn_iff.mp hF
  have hK₀_ne : Complex.bergmanKernel μ Ω₁ 0 0 ≠ 0 :=
    fun h0 ↦ hK₁_pos.ne' (by simp [h0])
  have hJ0_unit : IsUnit (jacobianMatrix F 0)ᴴ :=
    (isUnit_jacobianMatrix_of_isBiholomorphicOn hΩ₁ hΩ₂ hF h0₁).star
  have hT₂_unit : IsUnit (bergmanTMatrix μ Ω₂ 0 0) := hT₂_pos.isUnit
  have hprod_unit : IsUnit ((jacobianMatrix F 0)ᴴ * bergmanTMatrix μ Ω₂ 0 0) :=
    hJ0_unit.mul hT₂_unit
  have hrel : ∀ z ∈ Ω₁,
      ((jacobianMatrix F 0)ᴴ * bergmanTMatrix μ Ω₂ 0 0) * jacobianMatrix F z =
        bergmanTMatrix μ Ω₁ 0 0 := by
    intro z hz
    have hKz_ne : Complex.bergmanKernel μ Ω₁ z 0 ≠ 0 := hK₁ z hz ▸ hK₀_ne
    have htr := bergmanTMatrix_of_isBiholomorphicOn hΩ₁ hΩ₂ hF hz h0₁ hKz_ne
    rw [hT₁ z hz, hF0, hT₂ (F z) (hbij.mapsTo hz)] at htr
    exact htr.symm
  have hfderiv_eq : ∀ z ∈ Ω₁, fderiv ℂ F z = fderiv ℂ F 0 := by
    intro z hz
    apply eq_of_jacobianMatrix_eq
    exact hprod_unit.mul_left_cancel ((hrel z hz).trans (hrel 0 h0₁).symm)
  intro z hz
  exact hΩ₁.eqOn_of_fderiv_eq hconn₁.isPreconnected hFd (fderiv ℂ F 0).differentiableOn
    (fun x hx ↦ (hfderiv_eq x hx).trans ((fderiv ℂ F 0).fderiv).symm)
    h0₁ (by simp [hF0]) hz

/-- Bundled linear-equivalence form of `eq_fderiv_zero_of_isBiholomorphicOn_origin`: under the
origin Bergman hypotheses, any biholomorphism `F : Ω₁ → Ω₂` with `F 0 = 0` agrees on `Ω₁` with a
continuous `ℂ`-linear isomorphism `L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n)`
satisfying `L '' Ω₁ = Ω₂`. -/
theorem exists_continuousLinearEquiv_of_isBiholomorphicOn_origin {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} [μ.IsAddHaarMeasure]
    {Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ₁ : IsOpen Ω₁) (hconn₁ : IsConnected Ω₁) (h0₁ : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω₁)
    (hΩ₂ : IsOpen Ω₂)
    (hK₁_pos : 0 < (Complex.bergmanKernel μ Ω₁ 0 0).re)
    (hK₁ : ∀ z ∈ Ω₁, Complex.bergmanKernel μ Ω₁ z 0 = Complex.bergmanKernel μ Ω₁ 0 0)
    (hT₁ : ∀ z ∈ Ω₁, bergmanTMatrix μ Ω₁ z 0 = bergmanTMatrix μ Ω₁ 0 0)
    (hT₂_pos : (bergmanTMatrix μ Ω₂ 0 0).PosDef)
    (hT₂ : ∀ w ∈ Ω₂, bergmanTMatrix μ Ω₂ w 0 = bergmanTMatrix μ Ω₂ 0 0)
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hF : Complex.IsBiholomorphicOn F Ω₁ Ω₂) (hF0 : F 0 = 0) :
    ∃ L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n),
      EqOn F L Ω₁ ∧ L '' Ω₁ = Ω₂ := by
  obtain ⟨G, hG_bihol, hleft, hright⟩ := hF.exists_symm
  obtain ⟨hFd, hbij, -, -, -, -⟩ := Complex.isBiholomorphicOn_iff.mp hF
  obtain ⟨hGd, hGbij, -, -, -, -⟩ := Complex.isBiholomorphicOn_iff.mp hG_bihol
  let L := Complex.fderivEquivOfOpen hΩ₁ hΩ₂ hbij.mapsTo hGbij.mapsTo hleft hright hFd hGd h0₁
  have heq : EqOn F L Ω₁ := fun z hz ↦ by
    rw [eq_fderiv_zero_of_isBiholomorphicOn_origin hΩ₁ hconn₁ h0₁ hΩ₂ hK₁_pos hK₁ hT₁ hT₂_pos
      hT₂ hF hF0 z hz]
    exact (Complex.fderivEquivOfOpen_apply hΩ₁ hΩ₂ hbij.mapsTo hGbij.mapsTo hleft hright hFd hGd
      h0₁ z).symm
  exact ⟨L, heq, (image_congr heq).symm.trans hbij.image_eq⟩

/-! ### Part 3: Verification of the Origin Bergman Conditions on Reinhardt Domains -/

/-- The constant function `1` belongs to `L²(μ.restrict Ω)` iff `μ Ω < ⊤`. -/
theorem memLp_const_one_iff_measure_lt_top {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (Ω : Set E) :
    MemLp (fun _ : E ↦ (1 : ℂ)) 2 (μ.restrict Ω) ↔ μ Ω < ⊤ := by
  constructor
  · intro h1
    have hint : Integrable (fun _ : E ↦ ‖(1 : ℂ)‖ ^ 2) (μ.restrict Ω) :=
      (memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).mp h1
    have hfin : IsFiniteMeasure (μ.restrict Ω) := by simpa [integrable_const_iff] using hint
    simpa [Measure.restrict_apply_univ] using hfin.measure_univ_lt_top
  · intro hfin
    have : IsFiniteMeasure (μ.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    exact memLp_const 1

/-- On an open connected Reinhardt domain `Ω ⊆ EuclideanSpace ℂ (Fin n)` containing `0` whose
Bergman space contains `1`, `(Complex.bergmanKernel (complexVolume n) Ω 0 0).re > 0`. -/
theorem reinhardt_re_bergmanKernel_origin_pos {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω) (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    (h1 : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2 ((complexVolume n).restrict Ω)) :
    0 < (Complex.bergmanKernel (complexVolume n) Ω 0 0).re := by
  have hfin : complexVolume n Ω < ⊤ :=
    (memLp_const_one_iff_measure_lt_top (complexVolume n) Ω).mp h1
  have hvol_pos : 0 < (complexVolume n).real Ω :=
    ENNReal.toReal_pos (hΩ.measure_pos (complexVolume n) ⟨0, h0⟩).ne' hfin.ne
  rw [reinhardt_bergmanKernel_zero_right hΩ hconn h0 hR hfin h0, ← Complex.ofReal_inv,
    Complex.ofReal_re]
  exact inv_pos.mpr hvol_pos

/-- On an open connected Reinhardt domain `Ω ⊆ EuclideanSpace ℂ (Fin n)` containing `0` whose
Bergman space contains `1`, `K_Ω(z, 0) = K_Ω(0, 0)` for every `z ∈ Ω`. -/
theorem reinhardt_bergmanKernel_origin_eq {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω) (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    (h1 : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2 ((complexVolume n).restrict Ω))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    Complex.bergmanKernel (complexVolume n) Ω z 0 =
      Complex.bergmanKernel (complexVolume n) Ω 0 0 := by
  have hfin : complexVolume n Ω < ⊤ :=
    (memLp_const_one_iff_measure_lt_top (complexVolume n) Ω).mp h1
  rw [reinhardt_bergmanKernel_zero_right hΩ hconn h0 hR hfin hz,
    reinhardt_bergmanKernel_zero_right hΩ hconn h0 hR hfin h0]

/-- On an open connected Reinhardt domain `Ω ⊆ EuclideanSpace ℂ (Fin n)` containing `0` on which
the `j`-th coordinate function `z ↦ z j` is square-integrable, the conjugate Wirtinger derivative
of `w ↦ K_Ω(z, w)` at `w = 0` in direction `single j 1` equals `(∫ w in Ω, ‖w j‖² dV)⁻¹ * z j` for
all `z ∈ Ω` (without any finite-dimensionality hypothesis on `A²(Ω)`). -/
theorem reinhardt_conjWirtingerDeriv_bergmanKernel_origin {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω) (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    (j : Fin n)
    (hzj : MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ z j) 2 ((complexVolume n).restrict Ω))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    TauCeti.conjWirtingerDeriv (fun w ↦ Complex.bergmanKernel (complexVolume n) Ω z w) 0
        (EuclideanSpace.single j 1) =
      (((∫ w in Ω, ‖w j‖ ^ 2 ∂(complexVolume n) : ℝ)⁻¹ : ℝ) : ℂ) * z j := by
  have hmon_eq : monomialFn (Pi.single j 1 : Fin n → ℕ) =
      fun w : EuclideanSpace ℂ (Fin n) ↦ w j := by
    ext w
    simp [monomialFn_single]
  have hIj_pos : 0 < ∫ w in Ω, ‖w j‖ ^ 2 ∂(complexVolume n) := by
    have hm : MemLp (monomialFn (Pi.single j 1 : Fin n → ℕ)) 2 ((complexVolume n).restrict Ω) :=
      hmon_eq.symm ▸ hzj
    simpa [hmon_eq] using integral_norm_monomialFn_sq_pos hΩ ⟨0, h0⟩ hm
  let f : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦ Complex.bergmanKernel (complexVolume n) Ω w z
  have hf : DifferentiableOn ℂ f Ω := Complex.differentiableOn_bergmanKernel_left hΩ hz
  have hfm : MemLp f 2 ((complexVolume n).restrict Ω) :=
    Complex.memLp_bergmanKernel_left hΩ hz
  have hid := reinhardt_integral_conj_coord_mul_eq hΩ hconn h0 hR j hzj hf hfm
  have hconj_id := congrArg (starRingEnd ℂ) hid
  have hlhs : conj (∫ w in Ω, conj (w j) * f w ∂(complexVolume n)) = z j := by
    rw [← integral_conj]
    have hcongr : ∀ w ∈ Ω, conj (conj (w j) * f w) =
        Complex.bergmanKernel (complexVolume n) Ω z w * w j := fun w _ ↦ by
      dsimp [f]
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
        Complex.bergmanKernel_conj_symm (complexVolume n) Ω z w, Complex.conj_conj, mul_comm]
    rw [setIntegral_congr_fun hΩ.measurableSet hcongr]
    have hproj : DifferentiableOn ℂ (fun w : EuclideanSpace ℂ (Fin n) ↦ w j) Ω :=
      (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).differentiable.differentiableOn
    exact Complex.integral_bergmanKernel_mul_eq hΩ hz hproj hzj
  have hrhs : conj (((∫ w in Ω, ‖w j‖ ^ 2 ∂(complexVolume n) : ℝ) : ℂ) *
        fderiv ℂ f 0 (EuclideanSpace.single j 1)) =
      ((∫ w in Ω, ‖w j‖ ^ 2 ∂(complexVolume n) : ℝ) : ℂ) *
        TauCeti.conjWirtingerDeriv (fun w ↦ Complex.bergmanKernel (complexVolume n) Ω z w) 0
          (EuclideanSpace.single j 1) := by
    rw [map_mul, Complex.conj_ofReal]
    congr 1
    have hkf : (fun w ↦ Complex.bergmanKernel (complexVolume n) Ω z w) = fun w ↦ conj (f w) := by
      ext w
      dsimp [f]
      rw [Complex.bergmanKernel_conj_symm (complexVolume n) Ω w z]
    rw [hkf, conjWirtingerDeriv_conj_of_differentiableAt (hf.differentiableAt (hΩ.mem_nhds h0))]
  rw [hlhs, hrhs] at hconj_id
  have hIj_ne : ((∫ w in Ω, ‖w j‖ ^ 2 ∂(complexVolume n) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hIj_pos.ne'
  apply mul_left_cancel₀ hIj_ne
  rw [hconj_id.symm, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hIj_ne, one_mul]

/-- Explicit entry formula for `bergmanTMatrix (complexVolume n) Ω z 0` on an open connected
Reinhardt domain `Ω ⊆ EuclideanSpace ℂ (Fin n)` containing `0` whose Bergman space contains
`1, z_1, …, z_n`: `(T_Ω(z, 0))_{j, k} = vol(Ω) / ∫_Ω ‖w_j‖² dV` on the diagonal `j = k` and `0`
off the diagonal, for every `z ∈ Ω`. -/
theorem reinhardt_bergmanTMatrix_origin_apply {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω) (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    (h1 : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2 ((complexVolume n).restrict Ω))
    (hz_coord : ∀ i : Fin n,
      MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ z i) 2 ((complexVolume n).restrict Ω))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) (j k : Fin n) :
    bergmanTMatrix (complexVolume n) Ω z 0 j k =
      if j = k then
        (((complexVolume n).real Ω / ∫ w in Ω, ‖w j‖ ^ 2 ∂(complexVolume n) : ℝ) : ℂ)
      else 0 := by
  have hfin : complexVolume n Ω < ⊤ :=
    (memLp_const_one_iff_measure_lt_top (complexVolume n) Ω).mp h1
  have hvol_pos : 0 < (complexVolume n).real Ω :=
    ENNReal.toReal_pos (hΩ.measure_pos (complexVolume n) ⟨0, h0⟩).ne' hfin.ne
  have hKz0 : Complex.bergmanKernel (complexVolume n) Ω z 0 =
      (((complexVolume n).real Ω)⁻¹ : ℂ) :=
    reinhardt_bergmanKernel_zero_right hΩ hconn h0 hR hfin hz
  have hKz0_ne : Complex.bergmanKernel (complexVolume n) Ω z 0 ≠ 0 := by
    rw [hKz0]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hvol_pos.ne')
  rw [bergmanTMatrix_apply_eq_quotient (complexVolume n) hΩ hz h0 hKz0_ne j k]
  have hev_z0 : (fun z' ↦ Complex.bergmanKernel (complexVolume n) Ω z' 0) =ᶠ[𝓝 z]
      fun _ ↦ (((complexVolume n).real Ω)⁻¹ : ℂ) :=
    Filter.eventually_of_mem (hΩ.mem_nhds hz) fun z' hz' ↦
      reinhardt_bergmanKernel_zero_right hΩ hconn h0 hR hfin hz'
  have hwirt_z0 : TauCeti.wirtingerDeriv (fun z' ↦ Complex.bergmanKernel (complexVolume n) Ω z' 0)
      z (EuclideanSpace.single k 1) = 0 := by
    rw [hev_z0.wirtingerDeriv_eq, wirtingerDeriv_const_fn]
    rfl
  rw [hwirt_z0, mul_zero, mul_zero, sub_zero,
    conjWirtingerDeriv_wirtingerDeriv_prod_comm
      (contDiffAt_bergmanKernel_prod (complexVolume n) hΩ hz h0 (m := 2))
      (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)]
  let cj : ℂ := (((∫ w in Ω, ‖w j‖ ^ 2 ∂(complexVolume n) : ℝ)⁻¹ : ℝ) : ℂ)
  have hev_lin : (fun z' ↦ TauCeti.conjWirtingerDeriv
        (fun w' ↦ Complex.bergmanKernel (complexVolume n) Ω z' w') 0
          (EuclideanSpace.single j 1)) =ᶠ[𝓝 z]
      fun z' : EuclideanSpace ℂ (Fin n) ↦ cj * z' j :=
    Filter.eventually_of_mem (hΩ.mem_nhds hz) fun z' hz' ↦
      reinhardt_conjWirtingerDeriv_bergmanKernel_origin hΩ hconn h0 hR j (hz_coord j) hz'
  have hlin_clm : (fun z' : EuclideanSpace ℂ (Fin n) ↦ cj * z' j) =
      ⇑(cj • (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ)) := rfl
  rw [hev_lin.wirtingerDeriv_eq, hlin_clm,
    (cj • (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ)).differentiableAt
      |>.wirtingerDeriv_eq_fderiv,
    ContinuousLinearMap.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hKz0, inv_inv]
  change (((complexVolume n).real Ω : ℝ) : ℂ) *
      (cj * (EuclideanSpace.single k (1 : ℂ) : EuclideanSpace ℂ (Fin n)) j) = _
  by_cases hjk : j = k
  · subst hjk
    simp [cj, div_eq_mul_inv]
  · simp [hjk]

/-- Diagonal matrix representation of `bergmanTMatrix (complexVolume n) Ω z 0` on an open connected
Reinhardt domain `Ω` containing `0` with `1, z_1, …, z_n ∈ A²(Ω)`. -/
theorem reinhardt_bergmanTMatrix_origin_eq_diagonal {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω) (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    (h1 : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2 ((complexVolume n).restrict Ω))
    (hz_coord : ∀ i : Fin n,
      MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ z i) 2 ((complexVolume n).restrict Ω))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    bergmanTMatrix (complexVolume n) Ω z 0 =
      Matrix.diagonal fun j : Fin n ↦
        (((complexVolume n).real Ω / ∫ w in Ω, ‖w j‖ ^ 2 ∂(complexVolume n) : ℝ) : ℂ) := by
  ext j k
  rw [reinhardt_bergmanTMatrix_origin_apply hΩ hconn h0 hR h1 hz_coord hz j k,
    Matrix.diagonal_apply]

/-- On an open connected Reinhardt domain `Ω` containing `0` with `1, z_1, …, z_n ∈ A²(Ω)`,
`T_Ω(z, 0) = T_Ω(0, 0)` for every `z ∈ Ω`. -/
theorem reinhardt_bergmanTMatrix_origin_eq {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω) (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    (h1 : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2 ((complexVolume n).restrict Ω))
    (hz_coord : ∀ i : Fin n,
      MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ z i) 2 ((complexVolume n).restrict Ω))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    bergmanTMatrix (complexVolume n) Ω z 0 = bergmanTMatrix (complexVolume n) Ω 0 0 := by
  rw [reinhardt_bergmanTMatrix_origin_eq_diagonal hΩ hconn h0 hR h1 hz_coord hz,
    reinhardt_bergmanTMatrix_origin_eq_diagonal hΩ hconn h0 hR h1 hz_coord h0]

/-- On an open connected Reinhardt domain `Ω` containing `0` with `1, z_1, …, z_n ∈ A²(Ω)`, the
origin Bergman `T`-matrix `T_Ω(0, 0)` is positive definite. -/
theorem reinhardt_bergmanTMatrix_origin_posDef {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω) (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    (h1 : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2 ((complexVolume n).restrict Ω))
    (hz_coord : ∀ i : Fin n,
      MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ z i) 2 ((complexVolume n).restrict Ω)) :
    (bergmanTMatrix (complexVolume n) Ω 0 0).PosDef := by
  have hfin : complexVolume n Ω < ⊤ :=
    (memLp_const_one_iff_measure_lt_top (complexVolume n) Ω).mp h1
  have hvol_pos : 0 < (complexVolume n).real Ω :=
    ENNReal.toReal_pos (hΩ.measure_pos (complexVolume n) ⟨0, h0⟩).ne' hfin.ne
  rw [reinhardt_bergmanTMatrix_origin_eq_diagonal hΩ hconn h0 hR h1 hz_coord h0]
  refine Matrix.PosDef.diagonal fun j ↦ ?_
  have hmon_eq : monomialFn (Pi.single j 1 : Fin n → ℕ) =
      fun w : EuclideanSpace ℂ (Fin n) ↦ w j := by
    ext w
    simp [monomialFn_single]
  have hIj_pos : 0 < ∫ w in Ω, ‖w j‖ ^ 2 ∂(complexVolume n) := by
    have hm : MemLp (monomialFn (Pi.single j 1 : Fin n → ℕ)) 2 ((complexVolume n).restrict Ω) :=
      hmon_eq.symm ▸ hz_coord j
    simpa [hmon_eq] using integral_norm_monomialFn_sq_pos hΩ ⟨0, h0⟩ hm
  rw [Complex.lt_def]
  exact ⟨div_pos hvol_pos hIj_pos, rfl⟩

/-- Combined statement verifying both origin Bergman conditions on any open connected Reinhardt
domain `Ω ⊆ EuclideanSpace ℂ (Fin n)` containing `0` whose Bergman space contains
`1, z_1, …, z_n`:
(i) `0 < (K_Ω(0, 0)).re` and `∀ z ∈ Ω, K_Ω(z, 0) = K_Ω(0, 0)`;
(ii) `(T_Ω(0, 0)).PosDef` and `∀ z ∈ Ω, T_Ω(z, 0) = T_Ω(0, 0)`. -/
theorem reinhardt_bergman_origin_conditions {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω) (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    (h1 : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2 ((complexVolume n).restrict Ω))
    (hz_coord : ∀ i : Fin n,
      MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ z i) 2 ((complexVolume n).restrict Ω)) :
    0 < (Complex.bergmanKernel (complexVolume n) Ω 0 0).re ∧
      (∀ z ∈ Ω, Complex.bergmanKernel (complexVolume n) Ω z 0 =
        Complex.bergmanKernel (complexVolume n) Ω 0 0) ∧
      (bergmanTMatrix (complexVolume n) Ω 0 0).PosDef ∧
      (∀ z ∈ Ω, bergmanTMatrix (complexVolume n) Ω z 0 =
        bergmanTMatrix (complexVolume n) Ω 0 0) :=
  ⟨reinhardt_re_bergmanKernel_origin_pos hΩ hconn h0 hR h1,
    fun _ hz ↦ reinhardt_bergmanKernel_origin_eq hΩ hconn h0 hR h1 hz,
    reinhardt_bergmanTMatrix_origin_posDef hΩ hconn h0 hR h1 hz_coord,
    fun _ hz ↦ reinhardt_bergmanTMatrix_origin_eq hΩ hconn h0 hR h1 hz_coord hz⟩

/-- Every origin-fixing biholomorphism `F : Ω₁ → Ω₂` (`F 0 = 0`) between two open connected
Reinhardt domains `Ω₁, Ω₂ ⊆ EuclideanSpace ℂ (Fin n)` containing `0` whose Bergman spaces contain
`1, z_1, …, z_n` satisfies `F z = fderiv ℂ F 0 z` for all `z ∈ Ω₁`. -/
theorem eq_fderiv_zero_of_isBiholomorphicOn_reinhardt_origin {n : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ₁ : IsOpen Ω₁) (hconn₁ : IsConnected Ω₁) (h0₁ : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω₁)
    (hR₁ : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω₁))
    (h1₁ : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2 ((complexVolume n).restrict Ω₁))
    (hz₁ : ∀ i : Fin n,
      MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ z i) 2 ((complexVolume n).restrict Ω₁))
    (hΩ₂ : IsOpen Ω₂) (hR₂ : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω₂))
    (h1₂ : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2 ((complexVolume n).restrict Ω₂))
    (hz₂ : ∀ i : Fin n,
      MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ z i) 2 ((complexVolume n).restrict Ω₂))
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hF : Complex.IsBiholomorphicOn F Ω₁ Ω₂) (hF0 : F 0 = 0) :
    ∀ z ∈ Ω₁, F z = fderiv ℂ F 0 z := by
  obtain ⟨hFd, hbij, -, -, -, -⟩ := Complex.isBiholomorphicOn_iff.mp hF
  have hconn₂ : IsConnected Ω₂ := hbij.image_eq ▸ hconn₁.image F hFd.continuousOn
  have h0₂ : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω₂ := hF0 ▸ hbij.mapsTo h0₁
  exact eq_fderiv_zero_of_isBiholomorphicOn_origin hΩ₁ hconn₁ h0₁ hΩ₂
    (reinhardt_re_bergmanKernel_origin_pos hΩ₁ hconn₁ h0₁ hR₁ h1₁)
    (fun _ hz ↦ reinhardt_bergmanKernel_origin_eq hΩ₁ hconn₁ h0₁ hR₁ h1₁ hz)
    (fun _ hz ↦ reinhardt_bergmanTMatrix_origin_eq hΩ₁ hconn₁ h0₁ hR₁ h1₁ hz₁ hz)
    (reinhardt_bergmanTMatrix_origin_posDef hΩ₂ hconn₂ h0₂ hR₂ h1₂ hz₂)
    (fun _ hw ↦ reinhardt_bergmanTMatrix_origin_eq hΩ₂ hconn₂ h0₂ hR₂ h1₂ hz₂ hw)
    hF hF0

/-- Bundled continuous-linear-equivalence form of
`eq_fderiv_zero_of_isBiholomorphicOn_reinhardt_origin`. -/
theorem exists_continuousLinearEquiv_of_isBiholomorphicOn_reinhardt_origin {n : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ₁ : IsOpen Ω₁) (hconn₁ : IsConnected Ω₁) (h0₁ : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω₁)
    (hR₁ : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω₁))
    (h1₁ : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2 ((complexVolume n).restrict Ω₁))
    (hz₁ : ∀ i : Fin n,
      MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ z i) 2 ((complexVolume n).restrict Ω₁))
    (hΩ₂ : IsOpen Ω₂) (hR₂ : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω₂))
    (h1₂ : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2 ((complexVolume n).restrict Ω₂))
    (hz₂ : ∀ i : Fin n,
      MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ z i) 2 ((complexVolume n).restrict Ω₂))
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hF : Complex.IsBiholomorphicOn F Ω₁ Ω₂) (hF0 : F 0 = 0) :
    ∃ L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n),
      EqOn F L Ω₁ ∧ L '' Ω₁ = Ω₂ := by
  obtain ⟨hFd, hbij, -, -, -, -⟩ := Complex.isBiholomorphicOn_iff.mp hF
  have hconn₂ : IsConnected Ω₂ := hbij.image_eq ▸ hconn₁.image F hFd.continuousOn
  have h0₂ : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω₂ := hF0 ▸ hbij.mapsTo h0₁
  exact exists_continuousLinearEquiv_of_isBiholomorphicOn_origin hΩ₁ hconn₁ h0₁ hΩ₂
    (reinhardt_re_bergmanKernel_origin_pos hΩ₁ hconn₁ h0₁ hR₁ h1₁)
    (fun _ hz ↦ reinhardt_bergmanKernel_origin_eq hΩ₁ hconn₁ h0₁ hR₁ h1₁ hz)
    (fun _ hz ↦ reinhardt_bergmanTMatrix_origin_eq hΩ₁ hconn₁ h0₁ hR₁ h1₁ hz₁ hz)
    (reinhardt_bergmanTMatrix_origin_posDef hΩ₂ hconn₂ h0₂ hR₂ h1₂ hz₂)
    (fun _ hw ↦ reinhardt_bergmanTMatrix_origin_eq hΩ₂ hconn₂ h0₂ hR₂ h1₂ hz₂ hw)
    hF hF0

end Papers.arxiv_2602_13732
