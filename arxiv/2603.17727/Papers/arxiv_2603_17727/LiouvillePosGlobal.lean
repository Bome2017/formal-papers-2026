module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Akamine, Wonjoo Lee, Seong-Deog
   Yang, "Bernstein-type Theorems for constant mean curvature surfaces in the three-dimensional
   light cone", arXiv:2603.17727, https://arxiv.org/abs/2603.17727. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17727.LiouvillePosLocal

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible

/-!
# Global Classification for `c e^{-2ω} ω_{z\bar{z}} = 1` (Fact 4.4 (2))

This module completes Fact 4.4 (2) (`\label{Liouville}`, `\eqref{Eq:202507202003}`) of
Akamine–Lee–Yang (`arXiv:2603.17727v1`):
1. `not_exists_hyperbolicDevMap_univ` and `not_exists_liouville_pos_univ`: non-existence of global
   hyperbolic developing maps and global `C²` solutions to `c e^{-2ω} ω_{z\bar{z}} = 1` (`c > 0`)
   on all of `ℂ` (Ahlfors–Schwarz lemma).
2. `exists_hyperbolicDevMap_of_liouville_pos_ne_univ`: Riemann-mapping pullback from `ball 0 1` to
   any proper simply connected open domain `𝒰 ≠ univ`.
3. `liouville_pos_of_hyperbolicDevMap`: converse PDE derivation from `e^ω = √c |g_z| / |1 - |g|²|`.
4. `liouville_pos_classification`: complete equivalence and `SU(1,1)` uniqueness.

## Main declarations

* `not_exists_hyperbolicDevMap_univ`, `not_exists_liouville_pos_univ`
* `exists_hyperbolicDevMap_of_liouville_pos_ne_univ`, `liouville_pos_of_hyperbolicDevMap`
* `liouville_pos_classification`, `not_su11_only_uniqueness_liouville_pos`

## Source correspondence

* `BernsteinTypeTheoremsInLightCone.tex` (`arXiv:2603.17727v1`),
  Section 4.2, Fact 4.4 (2) (`\label{Liouville}`, `\eqref{Eq:202507202003}`).

-/

public noncomputable section

open Complex Filter Function Metric OnePoint Set Topology
open scoped Manifold

namespace Papers.arxiv_2603_17727


/-! ### 5. Non-Existence on `ℂ` and Global Classification on Simply Connected Domains -/

section GlobalHyperbolicLiouville

/-- **No hyperbolic developing map exists on all of `ℂ`**: any holomorphic map from `ℂ` into
`ℂ̂ \ 𝕊¹` preserving a Poincaré conformal metric would map `ℂ` (after optional inversion
`w ↦ 1/w`) into the bounded unit disk `ball 0 1`, hence be constant by Liouville's theorem. -/
theorem not_exists_hyperbolicDevMap_univ (ρ : ℂ → ℝ) :
    ¬ ∃ g : ℂ → OnePoint ℂ, IsHyperbolicDevMap ρ g Set.univ := by
  have hbounded : ∀ f : ℂ → OnePoint ℂ, IsHyperbolicDevMap ρ f Set.univ →
      (∀ z : ℂ, f z ≠ ∞ ∧ ‖OnePoint.affineChart (f z)‖ < 1) → False := by
    intro f hf hfin
    let h : ℂ → ℂ := OnePoint.affineChart ∘ f
    have hdiff : Differentiable ℂ h := by
      intro z
      have hmd := hf.1.1.mdifferentiableAt (isOpen_univ.mem_nhds (Set.mem_univ z))
      have haff_mem :=
        IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) ((0 : ℂ) : OnePoint ℂ)
      rw [OnePoint.chartAt_coe] at haff_mem
      have haff := mdifferentiableAt_of_mem_maximalAtlas haff_mem
        (by rw [OnePoint.affineChart_source]; exact (hfin z).1)
      exact mdifferentiableAt_iff_differentiableAt.mp (haff.comp z hmd)
    obtain ⟨c₀, hc₀⟩ := hdiff.exists_const_forall_eq_of_bounded
      (isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨z, rfl⟩; exact (hfin z).2.le⟩)
    have hfun_const : h = fun _ ↦ c₀ := funext hc₀
    have hd0 : deriv h 0 = 0 := by rw [hfun_const]; simp
    exact hf.1.2.1 0 (Set.mem_univ 0) (hfin 0).1 hd0
  rintro ⟨g, hg⟩
  rcases hyperbolicDevMap_dichotomy isOpen_univ isPreconnected_univ hg with hin | hout
  · exact hbounded g hg (fun z ↦ hin z (Set.mem_univ z))
  · refine hbounded (fun z ↦ swapGL • g z) (isHyperbolicDevMap_smul_swapGL isOpen_univ hg)
      fun z ↦ ?_
    rcases hout z (Set.mem_univ z) with heq | hgt
    · simp [heq, swapGL_smul_infty, OnePoint.affineChart_coe]
    · cases hgz : g z with
      | infty => simp [swapGL_smul_infty, OnePoint.affineChart_coe]
      | coe w =>
        rw [hgz, OnePoint.affineChart_coe] at hgt
        have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        simp only [swapGL_smul_coe, hw0, ↓reduceIte, OnePoint.affineChart_coe, norm_inv]
        exact ⟨OnePoint.coe_ne_infty _, inv_lt_one_of_one_lt₀ hgt⟩

private lemma fderiv_real_of_differentiableAt_complex {ϕ : ℂ → ℂ} {w : ℂ}
    (hϕ : DifferentiableAt ℂ ϕ w) :
    fderiv ℝ ϕ w 1 = deriv ϕ w ∧ fderiv ℝ ϕ w Complex.I = Complex.I * deriv ϕ w := by
  have hfd : ((ContinuousLinearMap.toSpanSingleton ℂ (deriv ϕ w)).restrictScalars ℝ) =
      fderiv ℝ ϕ w :=
    (hϕ.hasDerivAt.hasFDerivAt.restrictScalars ℝ).unique (hϕ.restrictScalars ℝ).hasFDerivAt
  refine ⟨?_, ?_⟩
  · simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) hfd.symm
  · simpa [mul_comm] using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L Complex.I) hfd.symm

private lemma realDerivZ_comp_holo {u : ℂ → ℝ} {ϕ : ℂ → ℂ} {w : ℂ}
    (hu : DifferentiableAt ℝ u (ϕ w)) (hϕ : DifferentiableAt ℂ ϕ w) :
    realDerivZ (u ∘ ϕ) w = realDerivZ u (ϕ w) * deriv ϕ w := by
  have hϕR : DifferentiableAt ℝ ϕ w := hϕ.restrictScalars ℝ
  have hcomp : HasFDerivAt (u ∘ ϕ) ((fderiv ℝ u (ϕ w)).comp (fderiv ℝ ϕ w)) w :=
    hu.hasFDerivAt.comp w hϕR.hasFDerivAt
  rw [realDerivZ_eq_fderiv, realDerivZ_eq_fderiv, hcomp.fderiv]
  obtain ⟨hϕ_one, hϕ_I⟩ := fderiv_real_of_differentiableAt_complex hϕ
  simp only [ContinuousLinearMap.comp_apply, hϕ_one, hϕ_I]
  set d := deriv ϕ w
  have hd_decomp : d = (d.re : ℝ) • (1 : ℂ) + (d.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  rw [hd_decomp]
  have hId_decomp : Complex.I * ((d.re : ℝ) • (1 : ℂ) + (d.im : ℝ) • Complex.I) =
      (-d.im : ℝ) • (1 : ℂ) + (d.re : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  rw [hId_decomp, map_add, _root_.map_smul, _root_.map_smul,
    map_add, _root_.map_smul, _root_.map_smul]
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_neg]
  ring_nf; rw [Complex.I_sq]; ring

private lemma realDerivZZbar_comp_holo {u : ℂ → ℝ} {ϕ : ℂ → ℂ} {U V : Set ℂ}
    (hUo : IsOpen U) (hVo : IsOpen V) (hϕ : DifferentiableOn ℂ ϕ U)
    (hu : ContDiffOn ℝ 2 u V) {w : ℂ} (hw : w ∈ U) (hϕw : ϕ w ∈ V) :
    realDerivZZbar (u ∘ ϕ) w = realDerivZZbar u (ϕ w) * ‖deriv ϕ w‖ ^ 2 := by
  have hϕa : AnalyticAt ℂ ϕ w := hϕ.analyticAt (hUo.mem_nhds hw)
  have hev_ϕ : ∀ᶠ ζ in 𝓝 w, DifferentiableAt ℂ ϕ ζ :=
    hϕ.eventually_differentiableAt (hUo.mem_nhds hw)
  have hev_u : ∀ᶠ ζ in 𝓝 w, DifferentiableAt ℝ u (ϕ ζ) :=
    hϕa.continuousAt.eventually
      ((hu.differentiableOn (by norm_num)).eventually_differentiableAt (hVo.mem_nhds hϕw))
  have hev_z : realDerivZ (u ∘ ϕ) =ᶠ[𝓝 w] (realDerivZ u ∘ ϕ) * deriv ϕ := by
    filter_upwards [hev_ϕ, hev_u] with ζ hϕζ huζ
    exact realDerivZ_comp_holo huζ hϕζ
  have hu_at : ContDiffAt ℝ 2 u (ϕ w) := hu.contDiffAt (hVo.mem_nhds hϕw)
  rw [realDerivZZbar_def,
    show derivZZbar (fun y ↦ ((u ∘ ϕ) y : ℂ)) w = derivZbar (realDerivZ (u ∘ ϕ)) w from rfl,
    Filter.EventuallyEq.derivZbar_eq hev_z]
  have hUz_cd1 : ContDiffAt ℝ 1 (realDerivZ u) (ϕ w) := by
    have h1 : ContDiffAt ℝ 1 (fun y ↦ ((fderiv ℝ u y 1 : ℂ) -
        Complex.I * (fderiv ℝ u y Complex.I : ℂ)) / 2) (ϕ w) := by
      have hf := hu_at.fderiv_right (m := 1) (by norm_num)
      exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp (ϕ w)
        (hf.clm_apply contDiffAt_const)).sub
        (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp (ϕ w)
          (hf.clm_apply contDiffAt_const)))).div_const 2
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ realDerivZ_eq_fderiv u y)
  have hUz_d : DifferentiableAt ℝ (realDerivZ u) (ϕ w) := hUz_cd1.differentiableAt (by norm_num)
  have hϕd : DifferentiableAt ℝ ϕ w := hϕa.differentiableAt.restrictScalars ℝ
  have hdϕ_d : DifferentiableAt ℂ (deriv ϕ) w := hϕa.deriv.differentiableAt
  have hdϕ_dR : DifferentiableAt ℝ (deriv ϕ) w := hdϕ_d.restrictScalars ℝ
  rw [show (realDerivZ u ∘ ϕ * deriv ϕ) = fun ζ ↦ (realDerivZ u ∘ ϕ) ζ * deriv ϕ ζ from rfl,
    derivZbar_mul (hUz_d.comp w hϕd) hdϕ_dR, derivZbar_eq_zero_of_differentiableAt hdϕ_d,
    mul_zero, add_zero]
  have hcomp : HasFDerivAt (fun ζ ↦ realDerivZ u (ϕ ζ))
      ((fderiv ℝ (realDerivZ u) (ϕ w)).comp (fderiv ℝ ϕ w)) w :=
    hUz_d.hasFDerivAt.comp w hϕd.hasFDerivAt
  have hZb_comp : derivZbar (fun ζ ↦ realDerivZ u (ϕ ζ)) w =
      derivZbar (realDerivZ u) (ϕ w) * star (deriv ϕ w) := by
    rw [derivZbar_eq_fderiv, derivZbar_eq_fderiv, hcomp.fderiv]
    obtain ⟨hϕ_one, hϕ_I⟩ := fderiv_real_of_differentiableAt_complex hϕa.differentiableAt
    simp only [ContinuousLinearMap.comp_apply, hϕ_one, hϕ_I]
    set d := deriv ϕ w
    have hd_decomp : d = (d.re : ℝ) • (1 : ℂ) + (d.im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    rw [hd_decomp]
    have hId_decomp : Complex.I * ((d.re : ℝ) • (1 : ℂ) + (d.im : ℝ) • Complex.I) =
        (-d.im : ℝ) • (1 : ℂ) + (d.re : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    rw [hId_decomp, map_add, _root_.map_smul, _root_.map_smul,
      map_add, _root_.map_smul, _root_.map_smul]
    simp only [Complex.real_smul, Complex.star_def, map_add, map_mul, map_one,
      Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, smul_eq_mul]
    ring_nf; rw [Complex.I_sq]; ring
  have hmul : starRingEnd ℂ (deriv ϕ w) * deriv ϕ w = ((‖deriv ϕ w‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [show derivZbar (realDerivZ u ∘ ϕ) w = derivZbar (fun ζ ↦ realDerivZ u (ϕ ζ)) w from rfl,
    hZb_comp, show derivZbar (realDerivZ u) (ϕ w) = derivZZbar (fun y ↦ (u y : ℂ)) (ϕ w) from rfl,
    mul_assoc, Complex.star_def, hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, ← realDerivZZbar_def]

private lemma realDerivZZbar_re_holo {L : ℂ → ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hL : DifferentiableOn ℂ L U) {w : ℂ} (hw : w ∈ U) :
    realDerivZZbar (fun ζ ↦ (L ζ).re) w = 0 := by
  have hLa : AnalyticAt ℂ L w := hL.analyticAt (hUo.mem_nhds hw)
  have hre_eq : (fun ζ ↦ ((L ζ).re : ℂ)) = fun ζ ↦ (2 : ℂ)⁻¹ * (L ζ + star (L ζ)) := by
    ext ζ; simp [Complex.add_conj]
  have hev_z : realDerivZ (fun ζ ↦ (L ζ).re) =ᶠ[𝓝 w] fun ζ ↦ (2 : ℂ)⁻¹ * deriv L ζ := by
    filter_upwards [hL.eventually_differentiableAt (hUo.mem_nhds hw)] with ζ hLζ
    rw [realDerivZ_def, Filter.EventuallyEq.derivZ_eq
      (Filter.Eventually.of_forall fun y ↦ congrFun hre_eq y)]
    have hLζR : DifferentiableAt ℝ L ζ := hLζ.restrictScalars ℝ
    have hstar_d : DifferentiableAt ℝ (fun y ↦ star (L y)) ζ :=
      Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp ζ hLζR
    rw [show (fun y ↦ (2 : ℂ)⁻¹ * (L y + star (L y))) =
        fun y ↦ (2 : ℂ)⁻¹ • (L y + star (L y)) from rfl,
      derivZ_const_smul, derivZ_add hLζR hstar_d,
      derivZ_eq_deriv_of_differentiableAt hLζ, smul_eq_mul]
    have hstar_z : derivZ (fun y ↦ star (L y)) ζ = 0 := by
      have hcomp := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp ζ hLζR.hasFDerivAt
      rw [derivZ_eq_fderiv,
        show (fun y ↦ star (L y)) = ⇑Complex.conjCLE.toContinuousLinearMap ∘ L from rfl,
        hcomp.fderiv]
      obtain ⟨h1, hI⟩ := fderiv_real_of_differentiableAt_complex hLζ
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, h1, hI,
        Complex.conjCLE_apply, map_mul, Complex.conj_I, smul_eq_mul]
      ring_nf; rw [Complex.I_sq]; ring
    rw [hstar_z, add_zero]
  rw [realDerivZZbar_def,
    show derivZZbar (fun y ↦ ((L y).re : ℂ)) w = derivZbar (realDerivZ (fun ζ ↦ (L ζ).re)) w from
      rfl,
    Filter.EventuallyEq.derivZbar_eq hev_z]
  have hd_holo : DifferentiableAt ℂ (fun ζ ↦ (2 : ℂ)⁻¹ * deriv L ζ) w :=
    hLa.deriv.differentiableAt.const_mul _
  rw [derivZbar_eq_zero_of_differentiableAt hd_holo, Complex.zero_re]

private lemma realDerivZ_norm_sq_id (y : ℂ) :
    realDerivZ (fun w : ℂ ↦ ‖w‖ ^ 2) y = star y := by
  simpa using realDerivZ_norm_sq (differentiableAt_id : DifferentiableAt ℂ id y)

private lemma realDerivZZbar_norm_sq (ζ : ℂ) :
    realDerivZZbar (fun y : ℂ ↦ ‖y‖ ^ 2) ζ = 1 := by
  have hev_z : derivZ (fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) = fun y ↦ star y :=
    funext realDerivZ_norm_sq_id
  rw [realDerivZZbar_def, derivZZbar_def, hev_z, derivZbar_eq_fderiv]
  have hfd : fderiv ℝ (fun y : ℂ ↦ star y) ζ = Complex.conjCLE.toContinuousLinearMap :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.fderiv
  rw [hfd]; simp; norm_num

private lemma realDerivZZbar_log_one_sub_norm_sq {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    realDerivZZbar (fun y : ℂ ↦ Real.log (1 - ‖y‖ ^ 2)) ζ = -1 / (1 - ‖ζ‖ ^ 2) ^ 2 := by
  have hpos : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  have hcd : ContDiff ℝ 2 (fun y : ℂ ↦ 1 - ‖y‖ ^ 2) := by
    have heq : (fun y : ℂ ↦ 1 - ‖y‖ ^ 2) = fun y : ℂ ↦ 1 - (y.re ^ 2 + y.im ^ 2) := by
      ext y; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq]
    exact contDiff_const.sub ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))
  have hnsq_cd : ContDiffAt ℝ 2 (fun y : ℂ ↦ ‖y‖ ^ 2) ζ := by
    have : (fun y : ℂ ↦ ‖y‖ ^ 2) = fun y : ℂ ↦ y.re ^ 2 + y.im ^ 2 := by
      ext y; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [this]; exact ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).contDiffAt
  rw [realDerivZZbar_log hpos hcd.contDiffAt,
    realDerivZ_sub (differentiableAt_const (1 : ℝ)) (hnsq_cd.differentiableAt (by norm_num)),
    realDerivZ_const, zero_sub, realDerivZ_norm_sq_id, norm_neg, norm_star,
    realDerivZZbar_sub contDiffAt_const hnsq_cd,
    realDerivZZbar_const, zero_sub, realDerivZZbar_norm_sq]
  ring

private lemma realDerivZZbar_log_norm_sq_sub_one {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    realDerivZZbar (fun y : ℂ ↦ Real.log (‖y‖ ^ 2 - 1)) ζ = -1 / (‖ζ‖ ^ 2 - 1) ^ 2 := by
  have hpos : 0 < ‖ζ‖ ^ 2 - 1 := by nlinarith [norm_nonneg ζ]
  have hcd : ContDiff ℝ 2 (fun y : ℂ ↦ ‖y‖ ^ 2 - 1) := by
    have heq : (fun y : ℂ ↦ ‖y‖ ^ 2 - 1) = fun y : ℂ ↦ (y.re ^ 2 + y.im ^ 2) - 1 := by
      ext y; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq]
    exact ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).sub contDiff_const
  have hnsq_cd : ContDiffAt ℝ 2 (fun y : ℂ ↦ ‖y‖ ^ 2) ζ := by
    have : (fun y : ℂ ↦ ‖y‖ ^ 2) = fun y : ℂ ↦ y.re ^ 2 + y.im ^ 2 := by
      ext y; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [this]; exact ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).contDiffAt
  rw [realDerivZZbar_log hpos hcd.contDiffAt,
    realDerivZ_sub (hnsq_cd.differentiableAt (by norm_num)) (differentiableAt_const (1 : ℝ)),
    realDerivZ_const, sub_zero, realDerivZ_norm_sq_id,
    norm_star, realDerivZZbar_sub hnsq_cd contDiffAt_const, realDerivZZbar_const, sub_zero,
    realDerivZZbar_norm_sq]
  ring

/-- **Existence of hyperbolic developing map on any proper simply connected open domain
`U ≠ univ`**: pulled back along the Riemann mapping `e : U ≃ ball 0 1`. -/
theorem exists_hyperbolicDevMap_of_liouville_pos_ne_univ {c : ℝ} (hc : 0 < c) {ω : ℂ → ℝ}
    {U : Set ℂ} (hUo : IsOpen U) (hUsc : IsSimplyConnected U) (hU_ne : U ≠ Set.univ)
    (hω : ContDiffOn ℝ 2 ω U)
    (hliouv : ∀ z ∈ U, c * Real.exp (-2 * ω z) * realDerivZZbar ω z = 1) :
    ∃ g : ℂ → OnePoint ℂ,
      IsHyperbolicDevMap (fun w ↦ (4 / c) * Real.exp (2 * ω w)) g U := by
  by_cases hUemp : U = ∅
  · subst hUemp
    exact ⟨fun _ ↦ ((0 : ℂ) : OnePoint ℂ),
      ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩,
      fun _ h ↦ False.elim h, fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩
  obtain ⟨e, he_src, he_tgt, he_diff, he_symm_diff, -, -⟩ :=
    TauCeti.riemannMapping_openPartialHomeomorph hUo hUsc hU_ne
  let ρ : ℂ → ℝ := fun z ↦ (4 / c) * Real.exp (2 * ω z)
  let ρB : ℂ → ℝ := fun w ↦ ρ (e.symm w) * ‖deriv e.symm w‖ ^ 2
  have he_symm_maps : MapsTo e.symm (ball (0 : ℂ) 1) U := fun w hw ↦
    he_src ▸ e.map_target (he_tgt.symm ▸ hw)
  have he_maps : MapsTo e U (ball (0 : ℂ) 1) := fun z hz ↦
    he_tgt ▸ e.map_source (he_src.symm ▸ hz)
  have hd_symm_ne : ∀ w ∈ ball (0 : ℂ) 1, deriv e.symm w ≠ 0 := by
    intro w hw
    have hw_tgt : w ∈ e.target := by rwa [he_tgt]
    have hcomp_ev : (e ∘ e.symm) =ᶠ[𝓝 w] id := by
      filter_upwards [e.open_target.mem_nhds hw_tgt] with y hy
      exact e.right_inv hy
    have h1 := Filter.EventuallyEq.deriv_eq hcomp_ev
    have hde : DifferentiableAt ℂ e (e.symm w) :=
      he_diff.differentiableAt (hUo.mem_nhds (he_symm_maps hw))
    have hdes : DifferentiableAt ℂ e.symm w :=
      he_symm_diff.differentiableAt (isOpen_ball.mem_nhds hw)
    rw [deriv_id, deriv_comp w hde hdes] at h1
    exact right_ne_zero_of_mul_eq_one h1
  have hρB_pos : ∀ w ∈ ball (0 : ℂ) 1, 0 < ρB w := fun w hw ↦
    mul_pos (mul_pos (div_pos (by norm_num) hc) (Real.exp_pos _))
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hd_symm_ne w hw)))
  have hd_symm_diff : DifferentiableOn ℂ (deriv e.symm) (ball (0 : ℂ) 1) :=
    fun w hw ↦ DifferentiableAt.differentiableWithinAt
      ((he_symm_diff.analyticAt (isOpen_ball.mem_nhds hw)).deriv.differentiableAt)
  obtain ⟨L, hL_diff, -, hL_exp⟩ :=
    exists_holomorphic_log_of_isSimplyConnected isOpen_ball
      (@SimplyConnectedSpace.ofContractible (ball (0 : ℂ) 1) _
        (StarConvex.contractibleSpace (convex_ball (0 : ℂ) 1 (Metric.mem_ball_self zero_lt_one))
          ⟨0, Metric.mem_ball_self zero_lt_one⟩))
      hd_symm_diff hd_symm_ne
  have hlog_ρB : ∀ w ∈ ball (0 : ℂ) 1,
      Real.log (ρB w) = Real.log (4 / c) + 2 * ω (e.symm w) + 2 * (L w).re := by
    intro w hw
    dsimp only [ρB, ρ]
    have h1 : 0 < (4 / c) * Real.exp (2 * ω (e.symm w)) :=
      mul_pos (div_pos (by norm_num) hc) (Real.exp_pos _)
    have h2 : 0 < ‖deriv e.symm w‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hd_symm_ne w hw))
    rw [Real.log_mul h1.ne' h2.ne',
      Real.log_mul (div_pos (by norm_num) hc).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_pow, ← hL_exp w hw, Complex.norm_exp, Real.log_exp]
    ring
  have hcd_log_ρB : ∀ w ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 2 (fun y ↦ Real.log (ρB y)) w := by
    intro w hw
    have hev : (fun y ↦ Real.log (ρB y)) =ᶠ[𝓝 w]
        fun y ↦ Real.log (4 / c) + 2 * ω (e.symm y) + 2 * (L y).re :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) hlog_ρB
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hω_cd : ContDiffAt ℝ 2 ω (e.symm w) :=
      hω.contDiffAt (hUo.mem_nhds (he_symm_maps hw))
    have hes_cd : ContDiffAt ℝ 2 e.symm w :=
      (AnalyticAt.contDiffAt (n := 2)
        (he_symm_diff.analyticAt (isOpen_ball.mem_nhds hw))).restrict_scalars ℝ
    have hL_cd : ContDiffAt ℝ 2 L w :=
      (AnalyticAt.contDiffAt (n := 2)
        (hL_diff.analyticAt (isOpen_ball.mem_nhds hw))).restrict_scalars ℝ
    simpa [smul_eq_mul] using (contDiffAt_const.add ((hω_cd.comp w hes_cd).const_smul (2 : ℝ))).add
      ((Complex.reCLM.contDiff.contDiffAt.comp w hL_cd).const_smul (2 : ℝ))
  have hcurv_ρB : ∀ w ∈ ball (0 : ℂ) 1,
      TauCeti.RiemannSurface.complexLaplacian (fun y ↦ Real.log (ρB y)) w = 2 * ρB w := by
    intro w hw
    have hev : (fun y ↦ Real.log (ρB y)) =ᶠ[𝓝 w]
        fun y ↦ Real.log (4 / c) + 2 * (ω ∘ e.symm) y + 2 * (L y).re :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) hlog_ρB
    have hLre_cd : ContDiffAt ℝ 2 (fun y ↦ (L y).re) w :=
      Complex.reCLM.contDiff.contDiffAt.comp w
        ((AnalyticAt.contDiffAt (n := 2)
          (hL_diff.analyticAt (isOpen_ball.mem_nhds hw))).restrict_scalars ℝ)
    have hωes_cd : ContDiffAt ℝ 2 (ω ∘ e.symm) w :=
      (hω.contDiffAt (hUo.mem_nhds (he_symm_maps hw))).comp w
        ((AnalyticAt.contDiffAt (n := 2)
          (he_symm_diff.analyticAt (isOpen_ball.mem_nhds hw))).restrict_scalars ℝ)
    rw [complexLaplacian_eq_four_mul_realDerivZZbar (hcd_log_ρB w hw),
      Filter.EventuallyEq.realDerivZZbar_eq hev,
      realDerivZZbar_add (contDiffAt_const.add (contDiffAt_const.mul hωes_cd))
        (contDiffAt_const.mul hLre_cd),
      realDerivZZbar_add contDiffAt_const (contDiffAt_const.mul hωes_cd),
      realDerivZZbar_const, zero_add,
      realDerivZZbar_const_mul, realDerivZZbar_const_mul,
      realDerivZZbar_comp_holo isOpen_ball hUo he_symm_diff hω hw (he_symm_maps hw),
      realDerivZZbar_re_holo isOpen_ball hL_diff hw]
    have hz := hliouv (e.symm w) (he_symm_maps hw)
    have hexp_prod : Real.exp (-2 * ω (e.symm w)) * Real.exp (2 * ω (e.symm w)) = 1 := by
      rw [← Real.exp_add]; simp
    have hzzb : realDerivZZbar ω (e.symm w) = (1 / c) * Real.exp (2 * ω (e.symm w)) := by
      calc realDerivZZbar ω (e.symm w)
          = (c * (Real.exp (-2 * ω (e.symm w)) * Real.exp (2 * ω (e.symm w))) *
              realDerivZZbar ω (e.symm w)) / c := by
            rw [hexp_prod, mul_one]; field_simp [hc.ne']
        _ = (c * Real.exp (-2 * ω (e.symm w)) * realDerivZZbar ω (e.symm w) *
              Real.exp (2 * ω (e.symm w))) / c := by ring
        _ = (1 * Real.exp (2 * ω (e.symm w))) / c := by rw [hz]
        _ = (1 / c) * Real.exp (2 * ω (e.symm w)) := by ring
    dsimp only [ρB, ρ]
    rw [hzzb]; ring
  obtain ⟨fB, hfB, hfB_in⟩ :=
    exists_local_hyperbolic_dev_map zero_lt_one hρB_pos hcd_log_ρB hcurv_ρB
  refine ⟨fB ∘ e, ⟨fun z hz ↦ ?_, fun z hz _ ↦ ?_, fun z hz heq ↦ ?_⟩,
    fun z hz _ ↦ (hfB_in (e z) (he_maps hz)).2.ne,
    fun z hz _ ↦ ?_, fun z hz heq ↦ absurd heq (hfB_in (e z) (he_maps hz)).1⟩
  · have hmd_fB : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) fB (e z) :=
      hfB.1.1.mdifferentiableAt (isOpen_ball.mem_nhds (he_maps hz))
    have hmd_e : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z :=
      mdifferentiableAt_iff_differentiableAt.mpr (he_diff.differentiableAt (hUo.mem_nhds hz))
    exact (hmd_fB.comp z hmd_e).mdifferentiableWithinAt
  · have hw : e z ∈ ball (0 : ℂ) 1 := he_maps hz
    have haff_fB : DifferentiableAt ℂ (OnePoint.affineChart ∘ fB) (e z) := by
      have hmd := hfB.1.1.mdifferentiableAt (isOpen_ball.mem_nhds hw)
      have haff_mem :=
        IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) ((0 : ℂ) : OnePoint ℂ)
      rw [OnePoint.chartAt_coe] at haff_mem
      have haff := mdifferentiableAt_of_mem_maximalAtlas haff_mem
        (by rw [OnePoint.affineChart_source]; exact (hfB_in (e z) hw).1)
      exact mdifferentiableAt_iff_differentiableAt.mp (haff.comp (e z) hmd)
    have hde : DifferentiableAt ℂ e z := he_diff.differentiableAt (hUo.mem_nhds hz)
    have hcomp_der : deriv (OnePoint.affineChart ∘ (fB ∘ e)) z =
        deriv (OnePoint.affineChart ∘ fB) (e z) * deriv e z :=
      deriv_comp z haff_fB hde
    have hsymm_eq : e.symm (e z) = z := e.left_inv (by rwa [he_src])
    have hder_prod : deriv e.symm (e z) * deriv e z = 1 := by
      have hev_id : (e.symm ∘ e) =ᶠ[𝓝 z] id :=
        Filter.eventuallyEq_of_mem (hUo.mem_nhds hz) fun y hy ↦ e.left_inv (by rwa [he_src])
      have hdes : DifferentiableAt ℂ e.symm (e z) :=
        he_symm_diff.differentiableAt (isOpen_ball.mem_nhds hw)
      have h2 := Filter.EventuallyEq.deriv_eq hev_id
      rw [deriv_id, deriv_comp z hdes hde] at h2
      exact h2
    rw [hcomp_der]
    exact mul_ne_zero (hfB.1.2.1 (e z) hw (hfB_in (e z) hw).1)
      (right_ne_zero_of_mul_eq_one hder_prod)
  · exact absurd heq (hfB_in (e z) (he_maps hz)).1
  · have hw : e z ∈ ball (0 : ℂ) 1 := he_maps hz
    have h1 := hfB.2.2.1 (e z) hw (hfB_in (e z) hw).1
    have haff_fB : DifferentiableAt ℂ (OnePoint.affineChart ∘ fB) (e z) := by
      have hmd := hfB.1.1.mdifferentiableAt (isOpen_ball.mem_nhds hw)
      have haff_mem :=
        IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) ((0 : ℂ) : OnePoint ℂ)
      rw [OnePoint.chartAt_coe] at haff_mem
      have haff := mdifferentiableAt_of_mem_maximalAtlas haff_mem
        (by rw [OnePoint.affineChart_source]; exact (hfB_in (e z) hw).1)
      exact mdifferentiableAt_iff_differentiableAt.mp (haff.comp (e z) hmd)
    have hde : DifferentiableAt ℂ e z := he_diff.differentiableAt (hUo.mem_nhds hz)
    have hcomp_der : deriv (OnePoint.affineChart ∘ (fB ∘ e)) z =
        deriv (OnePoint.affineChart ∘ fB) (e z) * deriv e z :=
      deriv_comp z haff_fB hde
    have hsymm_eq : e.symm (e z) = z := e.left_inv (by rwa [he_src])
    have hder_prod : deriv e.symm (e z) * deriv e z = 1 := by
      have hev_id : (e.symm ∘ e) =ᶠ[𝓝 z] id :=
        Filter.eventuallyEq_of_mem (hUo.mem_nhds hz) fun y hy ↦ e.left_inv (by rwa [he_src])
      have hdes : DifferentiableAt ℂ e.symm (e z) :=
        he_symm_diff.differentiableAt (isOpen_ball.mem_nhds hw)
      have h2 := Filter.EventuallyEq.deriv_eq hev_id
      rw [deriv_id, deriv_comp z hdes hde] at h2
      exact h2
    dsimp only [ρB] at h1
    simp only [Function.comp_apply]
    rw [hcomp_der, norm_mul, mul_pow, ← mul_assoc]
    calc (4 / (1 - ‖OnePoint.affineChart (fB (e z))‖ ^ 2) ^ 2) *
          ‖deriv (OnePoint.affineChart ∘ fB) (e z)‖ ^ 2 * ‖deriv e z‖ ^ 2
        = ρ (e.symm (e z)) * ‖deriv e.symm (e z)‖ ^ 2 * ‖deriv e z‖ ^ 2 := by rw [h1]
      _ = ρ z * ‖deriv e.symm (e z)‖ ^ 2 * ‖deriv e z‖ ^ 2 := by rw [hsymm_eq]
      _ = ρ z * (‖deriv e.symm (e z) * deriv e z‖ ^ 2) := by rw [norm_mul, mul_pow]; ring
      _ = ρ z := by rw [hder_prod, norm_one, one_pow, mul_one]

/-- **Converse of Fact 4.4 (2)**: any hyperbolic developing map `g : ℂ → OnePoint ℂ` for
`ρ = (4 / c) e^{2ω}` (`c > 0`) implies that `ω` solves `c e^{-2ω} ω_{z\bar{z}} = 1`. -/
theorem liouville_pos_of_hyperbolicDevMap {c : ℝ} (hc : 0 < c) {ω : ℂ → ℝ} {U : Set ℂ}
    (hUo : IsOpen U) (hω : ContDiffOn ℝ 2 ω U) {g : ℂ → OnePoint ℂ}
    (hdev : IsHyperbolicDevMap (fun w ↦ (4 / c) * Real.exp (2 * ω w)) g U) :
    ∀ z ∈ U, c * Real.exp (-2 * ω z) * realDerivZZbar ω z = 1 := by
  have hfinite : ∀ {f : ℂ → OnePoint ℂ},
      IsHyperbolicDevMap (fun w ↦ (4 / c) * Real.exp (2 * ω w)) f U →
      ∀ {z : ℂ}, z ∈ U → f z ≠ ∞ →
        c * Real.exp (-2 * ω z) * realDerivZZbar ω z = 1 := by
    intro f hf z hz hne
    have hcont_f : ContinuousAt f z := (hf.1.1.mdifferentiableAt (hUo.mem_nhds hz)).continuousAt
    obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp
      (hUo.inter isOpen_interior) z ⟨hz, mem_interior_iff_mem_nhds.mpr
        (hcont_f.eventually (isOpen_ne.mem_nhds hne))⟩
    let h : ℂ → ℂ := OnePoint.affineChart ∘ f
    have hh_diff : DifferentiableOn ℂ h (ball z r) := by
      intro w hw
      have hwne : f w ≠ ∞ := interior_subset (hball_sub hw).2
      have hmd := hf.1.1.mdifferentiableAt (hUo.mem_nhds (hball_sub hw).1)
      have haff_mem :=
        IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) ((0 : ℂ) : OnePoint ℂ)
      rw [OnePoint.chartAt_coe] at haff_mem
      have haff := mdifferentiableAt_of_mem_maximalAtlas haff_mem
        (by rw [OnePoint.affineChart_source]; exact hwne)
      exact (mdifferentiableAt_iff_differentiableAt.mp (haff.comp w hmd)).differentiableWithinAt
    have hdh_diff : DifferentiableOn ℂ (deriv h) (ball z r) := fun w hw ↦
      DifferentiableAt.differentiableWithinAt
        ((hh_diff.analyticAt (isOpen_ball.mem_nhds hw)).deriv.differentiableAt)
    have hdh_ne : ∀ w ∈ ball z r, deriv h w ≠ 0 := fun w hw ↦
      hf.1.2.1 w (hball_sub hw).1 (interior_subset (hball_sub hw).2)
    obtain ⟨L, hL_diff, -, hL_exp⟩ :=
      exists_holomorphic_log_of_isSimplyConnected isOpen_ball
        (@SimplyConnectedSpace.ofContractible (ball z r) _
          (StarConvex.contractibleSpace (convex_ball z r (Metric.mem_ball_self hr))
            ⟨z, Metric.mem_ball_self hr⟩))
        hdh_diff hdh_ne
    have hω_eq : ∀ w ∈ ball z r,
        ω w = (1 / 2 : ℝ) * Real.log c + (L w).re - Real.log |1 - ‖h w‖ ^ 2| := by
      intro w hw
      have hwU := (hball_sub hw).1
      have hwne : f w ≠ ∞ := interior_subset (hball_sub hw).2
      have hform_or := ((isHyperbolicDevMap_iff_meromorphicImmersion_and_formula hc hUo
        hω.continuousOn).mp hf).2.2 w hwU hwne
      have hform : Real.exp (ω w) = Real.sqrt c * ‖deriv h w‖ / |1 - ‖h w‖ ^ 2| := by
        rcases hform_or with ⟨hltw, heqw⟩ | ⟨hgtw, heqw⟩
        · have hltw' : ‖h w‖ < 1 := hltw
          have hposw : 0 < 1 - ‖h w‖ ^ 2 := by nlinarith [norm_nonneg (h w)]
          rw [abs_of_pos hposw]; exact heqw
        · have hgtw' : 1 < ‖h w‖ := hgtw
          have hnegw : 1 - ‖h w‖ ^ 2 < 0 := by nlinarith [norm_nonneg (h w)]
          have habs : |1 - ‖h w‖ ^ 2| = ‖h w‖ ^ 2 - 1 := by rw [abs_of_neg hnegw]; ring
          rw [habs]; exact heqw
      have h1 := congrArg Real.log hform
      have hnum_pos : 0 < Real.sqrt c * ‖deriv h w‖ :=
        mul_pos (Real.sqrt_pos.mpr hc) (norm_pos_iff.mpr (hdh_ne w hw))
      have hne1 : ‖h w‖ ≠ 1 := hf.2.1 w hwU hwne
      have habs_ne : |1 - ‖h w‖ ^ 2| ≠ 0 := by
        rw [abs_ne_zero, sub_ne_zero]
        intro hsq1
        rcases sq_eq_one_iff.mp hsq1.symm with h1 | h1
        · exact hne1 h1
        · linarith [norm_nonneg (h w)]
      rw [Real.log_exp, Real.log_div hnum_pos.ne' habs_ne,
        Real.log_mul (Real.sqrt_pos.mpr hc).ne' (norm_pos_iff.mpr (hdh_ne w hw)).ne',
        Real.log_sqrt hc.le, ← hL_exp w hw, Complex.norm_exp, Real.log_exp] at h1
      linarith
    have hLre_cd : ContDiffAt ℝ 2 (fun w ↦ (L w).re) z :=
      Complex.reCLM.contDiff.contDiffAt.comp z
        ((AnalyticAt.contDiffAt (n := 2)
          (hL_diff.analyticAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))).restrict_scalars ℝ)
    have hh_cd : ContDiffAt ℝ 2 h z :=
      (AnalyticAt.contDiffAt (n := 2)
        (hh_diff.analyticAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))).restrict_scalars ℝ
    have hzzb_ω : realDerivZZbar ω z = ‖deriv h z‖ ^ 2 / (1 - ‖h z‖ ^ 2) ^ 2 := by
      rcases lt_or_gt_of_ne (hf.2.1 z hz hne) with hlt | hgt
      · have hlt' : ‖h z‖ < 1 := hlt
        have hev_ω : ω =ᶠ[𝓝 z] fun w ↦
            (1 / 2 : ℝ) * Real.log c + (L w).re -
              ((fun y : ℂ ↦ Real.log (1 - ‖y‖ ^ 2)) ∘ h) w := by
          have hlt_ev : ∀ᶠ w in 𝓝 z, ‖h w‖ < 1 :=
            (hh_diff.differentiableAt (isOpen_ball.mem_nhds
              (Metric.mem_ball_self hr))).continuousAt.norm.eventually (gt_mem_nhds hlt')
          filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hr), hlt_ev] with w hw hwlt
          rw [hω_eq w hw]
          have hposw : 0 < 1 - ‖h w‖ ^ 2 := by nlinarith [norm_nonneg (h w)]
          simp [Function.comp_apply, abs_of_pos hposw]
        have hlog_cd : ContDiffOn ℝ 2 (fun y : ℂ ↦ Real.log (1 - ‖y‖ ^ 2)) (ball (0 : ℂ) 1) := by
          have heq : (fun y : ℂ ↦ 1 - ‖y‖ ^ 2) = fun y : ℂ ↦ 1 - (y.re ^ 2 + y.im ^ 2) := by
            ext y; rw [Complex.sq_norm, Complex.normSq_apply]; ring
          have hpoly : ContDiff ℝ 2 (fun y : ℂ ↦ 1 - (y.re ^ 2 + y.im ^ 2)) :=
            contDiff_const.sub ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))
          have hcomp := Real.contDiffOn_log.comp (hpoly.contDiffOn (s := ball (0 : ℂ) 1))
            (fun y hy ↦ by
              simp only [Metric.mem_ball, dist_zero_right] at hy
              have h1 : y.re ^ 2 + y.im ^ 2 = ‖y‖ ^ 2 := by
                rw [Complex.sq_norm, Complex.normSq_apply]; ring
              have hysq : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
              exact ne_of_gt (by rw [h1]; linarith))
          have hfun_eq : (Real.log ∘ fun y : ℂ ↦ 1 - (y.re ^ 2 + y.im ^ 2)) =
              fun y : ℂ ↦ Real.log (1 - ‖y‖ ^ 2) := by
            ext y; simp only [Function.comp_apply, ← congrFun heq y]
          rwa [hfun_eq] at hcomp
        have hhz_ball : h z ∈ ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hlt'
        rw [Filter.EventuallyEq.realDerivZZbar_eq hev_ω,
          realDerivZZbar_sub (contDiffAt_const.add hLre_cd)
            ((hlog_cd.contDiffAt (isOpen_ball.mem_nhds hhz_ball)).comp z hh_cd),
          realDerivZZbar_add contDiffAt_const hLre_cd, realDerivZZbar_const, zero_add,
          realDerivZZbar_re_holo isOpen_ball hL_diff (Metric.mem_ball_self hr),
          realDerivZZbar_comp_holo isOpen_ball isOpen_ball hh_diff hlog_cd
            (Metric.mem_ball_self hr) hhz_ball,
          realDerivZZbar_log_one_sub_norm_sq hlt']
        ring
      · have hgt' : 1 < ‖h z‖ := hgt
        have hev_ω : ω =ᶠ[𝓝 z] fun w ↦
            (1 / 2 : ℝ) * Real.log c + (L w).re -
              ((fun y : ℂ ↦ Real.log (‖y‖ ^ 2 - 1)) ∘ h) w := by
          have hgt_ev : ∀ᶠ w in 𝓝 z, 1 < ‖h w‖ :=
            (hh_diff.differentiableAt (isOpen_ball.mem_nhds
              (Metric.mem_ball_self hr))).continuousAt.norm.eventually (lt_mem_nhds hgt')
          filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hr), hgt_ev] with w hw hwgt
          rw [hω_eq w hw]
          have hnegw : 1 - ‖h w‖ ^ 2 < 0 := by nlinarith [norm_nonneg (h w)]
          have habs : |1 - ‖h w‖ ^ 2| = ‖h w‖ ^ 2 - 1 := by
            rw [abs_of_neg hnegw]; ring
          simp [Function.comp_apply, habs]
        let V : Set ℂ := {y : ℂ | 1 < ‖y‖}
        have hVo : IsOpen V := isOpen_lt continuous_const continuous_norm
        have hlog_cd : ContDiffOn ℝ 2 (fun y : ℂ ↦ Real.log (‖y‖ ^ 2 - 1)) V := by
          have heq : (fun y : ℂ ↦ ‖y‖ ^ 2 - 1) = fun y : ℂ ↦ (y.re ^ 2 + y.im ^ 2) - 1 := by
            ext y; rw [Complex.sq_norm, Complex.normSq_apply]; ring
          have hpoly : ContDiff ℝ 2 (fun y : ℂ ↦ (y.re ^ 2 + y.im ^ 2) - 1) :=
            ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).sub contDiff_const
          have hcomp := Real.contDiffOn_log.comp (hpoly.contDiffOn (s := V))
            (fun y hy ↦ by
              have h1 : y.re ^ 2 + y.im ^ 2 = ‖y‖ ^ 2 := by
                rw [Complex.sq_norm, Complex.normSq_apply]; ring
              have hy' : 1 < ‖y‖ := hy
              have hysq : 1 < ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
              exact ne_of_gt (by rw [h1]; linarith))
          have hfun_eq : (Real.log ∘ fun y : ℂ ↦ (y.re ^ 2 + y.im ^ 2) - 1) =
              fun y : ℂ ↦ Real.log (‖y‖ ^ 2 - 1) := by
            ext y; simp only [Function.comp_apply, ← congrFun heq y]
          rwa [hfun_eq] at hcomp
        rw [Filter.EventuallyEq.realDerivZZbar_eq hev_ω,
          realDerivZZbar_sub (contDiffAt_const.add hLre_cd)
            ((hlog_cd.contDiffAt (hVo.mem_nhds hgt')).comp z hh_cd),
          realDerivZZbar_add contDiffAt_const hLre_cd, realDerivZZbar_const, zero_add,
          realDerivZZbar_re_holo isOpen_ball hL_diff (Metric.mem_ball_self hr),
          realDerivZZbar_comp_holo isOpen_ball hVo hh_diff hlog_cd
            (Metric.mem_ball_self hr) hgt',
          realDerivZZbar_log_norm_sq_sub_one hgt']
        have hsq_eq : (‖h z‖ ^ 2 - 1) ^ 2 = (1 - ‖h z‖ ^ 2) ^ 2 := by ring
        rw [hsq_eq]; ring
    rw [hzzb_ω]
    have hmet_z := hf.2.2.1 z hz hne
    change (4 / (1 - ‖h z‖ ^ 2) ^ 2) * ‖deriv h z‖ ^ 2 = (4 / c) * Real.exp (2 * ω z) at hmet_z
    have hden_ne : (1 - ‖h z‖ ^ 2) ^ 2 ≠ 0 := by
      intro h0
      have hsq1 : ‖h z‖ ^ 2 = 1 := by linarith [sq_eq_zero_iff.mp h0]
      rcases sq_eq_one_iff.mp hsq1 with h1 | h1
      · exact hf.2.1 z hz hne h1
      · linarith [norm_nonneg (h z)]
    have hval : ‖deriv h z‖ ^ 2 / (1 - ‖h z‖ ^ 2) ^ 2 = (1 / c) * Real.exp (2 * ω z) := by
      field_simp [hden_ne] at hmet_z ⊢; linarith
    rw [hval]
    have hexp_prod : Real.exp (-2 * ω z) * Real.exp (2 * ω z) = 1 := by
      rw [← Real.exp_add]; simp
    calc c * Real.exp (-2 * ω z) * ((1 / c) * Real.exp (2 * ω z))
        = (c * (1 / c)) * (Real.exp (-2 * ω z) * Real.exp (2 * ω z)) := by ring
      _ = 1 * 1 := by rw [mul_one_div_cancel hc.ne', hexp_prod]
      _ = 1 := by ring
  intro z hz
  by_cases hne : g z = ∞
  · have hdev' := isHyperbolicDevMap_smul_swapGL hUo hdev
    have hne' : swapGL • g z ≠ ∞ := by
      rw [hne, swapGL_smul_infty]; exact OnePoint.coe_ne_infty 0
    exact hfinite hdev' hz hne'
  · exact hfinite hdev hz hne

/-- **Ahlfors–Schwarz non-existence of entire solutions to `c e^{-2ω} ω_{z\bar{z}} = 1`**:
no `C²` function `ω : ℂ → ℝ` solves `c e^{-2ω} ω_{z\bar{z}} = 1` (`c > 0`) on all of `ℂ`. -/
theorem not_exists_liouville_pos_univ {c : ℝ} (hc : 0 < c) :
    ¬ ∃ ω : ℂ → ℝ, ContDiff ℝ 2 ω ∧
      ∀ z : ℂ, c * Real.exp (-2 * ω z) * realDerivZZbar ω z = 1 := by
  rintro ⟨ω, hω, hliouv⟩
  let ρ : ℂ → ℝ := fun z ↦ (4 / c) * Real.exp (2 * ω z)
  have hρ_pos : ∀ z : ℂ, 0 < ρ z := fun z ↦
    mul_pos (div_pos (by norm_num) hc) (Real.exp_pos _)
  let R : ℝ := Real.sqrt (8 / ρ 0) + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  have hlog_eq : (fun w ↦ Real.log (ρ w)) = fun w ↦ Real.log (4 / c) + 2 * ω w := by
    ext w
    dsimp only [ρ]
    rw [Real.log_mul (div_pos (by norm_num) hc).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hcd_log : ContDiff ℝ 2 (fun w ↦ Real.log (ρ w)) := by
    rw [hlog_eq]
    exact contDiff_const.add (contDiff_const.mul hω)
  have hcurv : ∀ z ∈ ball (0 : ℂ) R,
      TauCeti.RiemannSurface.complexLaplacian (fun w ↦ Real.log (ρ w)) z = 2 * ρ z := by
    intro z _
    rw [complexLaplacian_eq_four_mul_realDerivZZbar hcd_log.contDiffAt, hlog_eq,
      realDerivZZbar_add contDiffAt_const (contDiffAt_const.mul hω.contDiffAt),
      realDerivZZbar_const, zero_add, realDerivZZbar_const_mul]
    have hz := hliouv z
    have hexp_prod : Real.exp (-2 * ω z) * Real.exp (2 * ω z) = 1 := by
      rw [← Real.exp_add]; simp
    have hzzb : realDerivZZbar ω z = (1 / c) * Real.exp (2 * ω z) := by
      calc realDerivZZbar ω z
          = (c * (Real.exp (-2 * ω z) * Real.exp (2 * ω z)) * realDerivZZbar ω z) / c := by
            rw [hexp_prod, mul_one]; field_simp [hc.ne']
        _ = (c * Real.exp (-2 * ω z) * realDerivZZbar ω z * Real.exp (2 * ω z)) / c := by ring
        _ = (1 * Real.exp (2 * ω z)) / c := by rw [hz]
        _ = (1 / c) * Real.exp (2 * ω z) := by ring
    dsimp only [ρ]
    rw [hzzb]; ring
  obtain ⟨f, hf, hf_in⟩ :=
    exists_local_hyperbolic_dev_map hR (fun z _ ↦ hρ_pos z)
      (fun z _ ↦ hcd_log.contDiffAt) hcurv
  let U₀ : GL (Fin 2) ℂ := su11MoveToZero (hf_in 0 (Metric.mem_ball_self hR)).2
  have hU₀ : IsSU11 U₀ := isSU11_su11MoveToZero _
  set g : ℂ → OnePoint ℂ := fun z ↦ U₀ • f z
  obtain ⟨hg, hg_in⟩ := isHyperbolicDevMap_smul_su11_unitDisc isOpen_ball hf hf_in hU₀
  have hg0 : g 0 = ((0 : ℂ) : OnePoint ℂ) := by
    cases hfz : f 0 with
    | infty => exact absurd hfz (hf_in 0 (Metric.mem_ball_self hR)).1
    | coe w =>
      have hw : ‖w‖ < 1 := by
        simpa [hfz, OnePoint.affineChart_coe] using (hf_in 0 (Metric.mem_ball_self hR)).2
      simp only [g, hfz, U₀, su11MoveToZero_smul_coe hw w hw, OnePoint.affineChart_coe, sub_self,
        zero_div]
  let h : ℂ → ℂ := OnePoint.affineChart ∘ g
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) R) := by
    intro z hz
    have hmd := hg.1.1.mdifferentiableAt (isOpen_ball.mem_nhds hz)
    have haff_mem :=
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) ((0 : ℂ) : OnePoint ℂ)
    rw [OnePoint.chartAt_coe] at haff_mem
    have haff := mdifferentiableAt_of_mem_maximalAtlas haff_mem
      (by rw [OnePoint.affineChart_source]; exact (hg_in z hz).1)
    exact (mdifferentiableAt_iff_differentiableAt.mp (haff.comp z hmd)).differentiableWithinAt
  have hh0 : h 0 = 0 := by simp [h, hg0, OnePoint.affineChart_coe]
  have hh_met0 : 4 * ‖deriv h 0‖ ^ 2 = ρ 0 := by
    have h1 := hg.2.2.1 0 (Metric.mem_ball_self hR) (hg_in 0 (Metric.mem_ball_self hR)).1
    change (4 / (1 - ‖h 0‖ ^ 2) ^ 2) * ‖deriv h 0‖ ^ 2 = ρ 0 at h1
    rw [hh0] at h1
    norm_num at h1
    exact h1
  let ϕ : ℂ → ℂ := fun w ↦ h ((R : ℂ) * w)
  have hmaps_ball : MapsTo (fun w : ℂ ↦ (R : ℂ) * w) (ball (0 : ℂ) 1) (ball (0 : ℂ) R) := by
    intro w hw
    simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR.le] at hw ⊢
    nlinarith
  have hϕ_diff : DifferentiableOn ℂ ϕ (ball (0 : ℂ) 1) :=
    hh_diff.comp (differentiable_id.const_mul (R : ℂ)).differentiableOn hmaps_ball
  have hϕ_maps : MapsTo ϕ (ball (0 : ℂ) 1) (closedBall (ϕ 0) 1) := by
    intro w hw
    have hϕ0 : ϕ 0 = 0 := by simp [ϕ, hh0]
    rw [hϕ0, Metric.mem_closedBall, dist_zero_right]
    exact (hg_in ((R : ℂ) * w) (hmaps_ball hw)).2.le
  have hschwarz : ‖deriv ϕ 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hϕ_diff hϕ_maps zero_lt_one
  have hdϕ0 : deriv ϕ 0 = (R : ℂ) * deriv h 0 := by
    have hdh := hh_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
    have hdh0 : HasDerivAt h (deriv h ((R : ℂ) * 0)) ((R : ℂ) * 0) := by
      simpa using hdh.hasDerivAt
    have h1 : HasDerivAt (fun w : ℂ ↦ (R : ℂ) * w) (R : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (R : ℂ)
    have h2 : HasDerivAt (h ∘ fun w : ℂ ↦ (R : ℂ) * w) (deriv h ((R : ℂ) * 0) * (R : ℂ)) 0 :=
      hdh0.comp (0 : ℂ) h1
    change deriv (h ∘ fun w : ℂ ↦ (R : ℂ) * w) 0 = _
    rw [h2.deriv, mul_zero, mul_comm]
  rw [hdϕ0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le] at hschwarz
  have hbound : R ^ 2 * ρ 0 ≤ 4 := by
    have hsq : (R * ‖deriv h 0‖) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hschwarz 2
    calc R ^ 2 * ρ 0 = 4 * (R * ‖deriv h 0‖) ^ 2 := by rw [← hh_met0]; ring
      _ ≤ 4 * 1 ^ 2 := by gcongr
      _ = 4 := by norm_num
  have hR_gt : Real.sqrt (8 / ρ 0) < R := by dsimp only [R]; linarith
  have hR_sq : 8 / ρ 0 < R ^ 2 := by
    calc 8 / ρ 0 = (Real.sqrt (8 / ρ 0)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ < R ^ 2 := pow_lt_pow_left₀ hR_gt (Real.sqrt_nonneg _) two_ne_zero
  have hgt8 : 8 < R ^ 2 * ρ 0 := by
    have := (div_lt_iff₀ (hρ_pos 0)).mp hR_sq
    linarith
  linarith

/-- **Fact 4.4 (2) (`\label{Liouville}`, `\eqref{Eq:202507202003}`)**:
Let `ω` be `C²` on a simply connected open domain `𝒰 ⊆ ℂ`, and `c > 0`. Then
`c e^{-2ω} ω_{z\bar{z}} = 1` on `𝒰` if and only if there exists a meromorphic immersion
`g : ℂ → OnePoint ℂ` on `𝒰` into `ℂ̂ \ 𝕊¹` satisfying `e^{ω(z)} = √c |g_z(z)| / (1 - |g(z)|²)`
(for `|g| < 1`) or `e^{ω(z)} = √c |g_z(z)| / (|g(z)|² - 1)` (for `|g| > 1`) at all finite points
(equivalently `IsHyperbolicDevMap ((4 / c) * Real.exp (2 * ω ·)) g 𝒰`).
Moreover, when `𝒰` is connected, any two such developing maps `g₁, g₂` are related up to `SU(1,1)`
(and unit-circle inversion `swapGL : w ↦ 1/w` when mapping to opposite components of `ℂ̂ \ 𝕊¹`). -/
theorem liouville_pos_classification {c : ℝ} (hc : 0 < c) {ω : ℂ → ℝ} {U : Set ℂ}
    (hUo : IsOpen U) (hUsc : IsSimplyConnected U) (hω : ContDiffOn ℝ 2 ω U) :
    ((∀ z ∈ U, c * Real.exp (-2 * ω z) * realDerivZZbar ω z = 1) ↔
      ∃ g : ℂ → OnePoint ℂ,
        IsMeromorphicImmersionOn g U ∧
          (∀ z ∈ U, g z ≠ ∞ → ‖OnePoint.affineChart (g z)‖ ≠ 1) ∧
          ∀ z ∈ U, g z ≠ ∞ →
            (‖OnePoint.affineChart (g z)‖ < 1 ∧
              Real.exp (ω z) =
                Real.sqrt c * ‖deriv (OnePoint.affineChart ∘ g) z‖ /
                  (1 - ‖OnePoint.affineChart (g z)‖ ^ 2)) ∨
            (1 < ‖OnePoint.affineChart (g z)‖ ∧
              Real.exp (ω z) =
                Real.sqrt c * ‖deriv (OnePoint.affineChart ∘ g) z‖ /
                  (‖OnePoint.affineChart (g z)‖ ^ 2 - 1))) ∧
    (IsPreconnected U → ∀ {g₁ g₂ : ℂ → OnePoint ℂ},
      IsHyperbolicDevMap (fun w ↦ (4 / c) * Real.exp (2 * ω w)) g₁ U →
      IsHyperbolicDevMap (fun w ↦ (4 / c) * Real.exp (2 * ω w)) g₂ U →
      (∃ B : GL (Fin 2) ℂ, IsSU11 B ∧ ∀ z ∈ U, g₂ z = B • g₁ z) ∨
      (∃ B : GL (Fin 2) ℂ, IsSU11 B ∧ ∀ z ∈ U, g₂ z = (swapGL * B) • g₁ z)) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro hliouv
      have hU_ne : U ≠ Set.univ := by
        intro huniv
        subst huniv
        exact not_exists_liouville_pos_univ hc ⟨ω, contDiffOn_univ.mp hω,
          fun z ↦ hliouv z (Set.mem_univ z)⟩
      obtain ⟨g, hdev⟩ :=
        exists_hyperbolicDevMap_of_liouville_pos_ne_univ hc hUo hUsc hU_ne hω hliouv
      exact ⟨g, (isHyperbolicDevMap_iff_meromorphicImmersion_and_formula hc hUo
        hω.continuousOn).mp hdev⟩
    · rintro ⟨g, hg⟩
      have hdev := (isHyperbolicDevMap_iff_meromorphicImmersion_and_formula hc hUo
        hω.continuousOn).mpr hg
      exact liouville_pos_of_hyperbolicDevMap hc hUo hω hdev
  · intro hUc g₁ g₂ hg₁ hg₂
    by_cases hUne : U.Nonempty
    · exact psu11_rigidity_onePoint hUo hUc hUne hg₁ hg₂
    · rw [Set.not_nonempty_iff_eq_empty] at hUne
      subst hUne
      exact Or.inl ⟨1, isSU11_one, fun _ h ↦ False.elim h⟩

/-- **Fact 4.4 (2) (`BernsteinTypeTheoremsInLightCone.tex` line 649)**:
Fact 4.4 (2) (`\label{Liouville}`) states that a meromorphic immersion
`g : 𝒰 → ℂ̂ \ 𝕊¹` satisfying `\eqref{Eq:202507202003}` is unique up to Möbius transformations
`B ∈ SU(1,1)` alone. On the simply connected unit disk `𝒰 = ball 0 1` with `c = 1` and
`ω(z) = -ln(1 - |z|²)`, both `g₁(z) = z` (into `{|w| < 1}`) and `g₂(z) = 1/z = swapGL • z`
(into `{|w| > 1} ∪ {∞}`) satisfy `c e^{-2ω} ω_{z\bar{z}} = 1` and `\eqref{Eq:202507202003}`,
yet no `B ∈ SU(1,1)` satisfies `g₂(z) = B • g₁(z)` on `ball 0 1`. -/
theorem not_su11_only_uniqueness_liouville_pos :
    ∃ (c : ℝ) (U : Set ℂ) (ω : ℂ → ℝ) (g₁ g₂ : ℂ → OnePoint ℂ),
      0 < c ∧ IsOpen U ∧ IsSimplyConnected U ∧ IsPreconnected U ∧ ContDiffOn ℝ 2 ω U ∧
      (∀ z ∈ U, c * Real.exp (-2 * ω z) * realDerivZZbar ω z = 1) ∧
      IsHyperbolicDevMap (fun w ↦ (4 / c) * Real.exp (2 * ω w)) g₁ U ∧
      IsHyperbolicDevMap (fun w ↦ (4 / c) * Real.exp (2 * ω w)) g₂ U ∧
      ¬ ∃ B : GL (Fin 2) ℂ, IsSU11 B ∧ ∀ z ∈ U, g₂ z = B • g₁ z := by
  let U : Set ℂ := Metric.ball 0 1
  let ω : ℂ → ℝ := fun z ↦ -Real.log (1 - ‖z‖ ^ 2)
  let g₁ : ℂ → OnePoint ℂ := fun z ↦ (z : OnePoint ℂ)
  let g₂ : ℂ → OnePoint ℂ := fun z ↦ swapGL • (z : OnePoint ℂ)
  have hUsc : IsSimplyConnected U :=
    @SimplyConnectedSpace.ofContractible (ball (0 : ℂ) 1) _
      (StarConvex.contractibleSpace (convex_ball (0 : ℂ) 1 (Metric.mem_ball_self zero_lt_one))
        ⟨0, Metric.mem_ball_self zero_lt_one⟩)
  have hUc : IsPreconnected U := (convex_ball (0 : ℂ) 1).isPreconnected
  have hden_pos : ∀ z ∈ U, 0 < 1 - ‖z‖ ^ 2 := fun z hz ↦ by
    have hlt : ‖z‖ < 1 := by simpa [U] using hz
    nlinarith [norm_nonneg z]
  have hω : ContDiffOn ℝ 2 ω U := by
    have hnorm : (fun z : ℂ ↦ 1 - ‖z‖ ^ 2) = fun z ↦ 1 - (z.re ^ 2 + z.im ^ 2) := by
      ext z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h1 : ContDiff ℝ 2 (fun z : ℂ ↦ 1 - ‖z‖ ^ 2) := by
      rw [hnorm]
      exact contDiff_const.sub ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))
    exact (h1.contDiffOn.log fun z hz ↦ (hden_pos z hz).ne').neg
  have hg₁ : IsHyperbolicDevMap (fun w ↦ (4 / (1 : ℝ)) * Real.exp (2 * ω w)) g₁ U := by
    refine (isHyperbolicDevMap_iff_meromorphicImmersion_and_formula one_pos isOpen_ball
      hω.continuousOn).mpr ⟨?_, ?_, ?_⟩
    · exact (isMeromorphicImmersionOn_coe_iff isOpen_ball).mpr
        ⟨differentiableOn_id, fun z _ ↦ by simp⟩
    · intro z hz _
      have hlt : ‖z‖ < 1 := by simpa [U] using hz
      simpa [g₁, OnePoint.affineChart_coe] using hlt.ne
    · intro z hz _
      have hlt : ‖z‖ < 1 := by simpa [U] using hz
      have hpos : 0 < 1 - ‖z‖ ^ 2 := hden_pos z hz
      left
      refine ⟨by simpa [g₁, OnePoint.affineChart_coe] using hlt, ?_⟩
      have hcomp : OnePoint.affineChart ∘ g₁ = id := by
        ext w; simp [g₁, OnePoint.affineChart_coe]
      rw [hcomp, (hasDerivAt_id z).deriv, norm_one, Real.sqrt_one, mul_one,
        show OnePoint.affineChart (g₁ z) = z from OnePoint.affineChart_coe z]
      dsimp only [ω]
      rw [Real.exp_neg, Real.exp_log hpos, one_div]
  have hg₂ : IsHyperbolicDevMap (fun w ↦ (4 / (1 : ℝ)) * Real.exp (2 * ω w)) g₂ U :=
    isHyperbolicDevMap_smul_swapGL isOpen_ball hg₁
  have hliouv : ∀ z ∈ U, 1 * Real.exp (-2 * ω z) * realDerivZZbar ω z = 1 :=
    liouville_pos_of_hyperbolicDevMap one_pos isOpen_ball hω hg₁
  refine ⟨1, U, ω, g₁, g₂, one_pos, isOpen_ball, hUsc, hUc, hω, hliouv, hg₁, hg₂, ?_⟩
  rintro ⟨B, hB, hact⟩
  have hg₁_in : ∀ z ∈ U, g₁ z ≠ ∞ ∧ ‖OnePoint.affineChart (g₁ z)‖ < 1 := fun z hz ↦
    ⟨OnePoint.coe_ne_infty z, by simpa [U, g₁, OnePoint.affineChart_coe] using hz⟩
  have h0_ne : B • g₁ 0 ≠ ∞ :=
    ((isHyperbolicDevMap_smul_su11_unitDisc isOpen_ball hg₁ hg₁_in hB).2 0
      (Metric.mem_ball_self zero_lt_one)).1
  have h0_eq : g₂ 0 = ∞ := by simp [g₂, swapGL_smul_coe]
  exact h0_ne ((hact 0 (Metric.mem_ball_self zero_lt_one)).symm.trans h0_eq)

end GlobalHyperbolicLiouville

end Papers.arxiv_2603_17727
