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

public import Papers.arxiv_2603_17727.GraphCurvature
public import PaperLib.Geometry.StrebelDessinModuli.ConeLiouvilleMap
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Conformal
import Mathlib.Analysis.Convex.Contractible

/-!
# Conformal Equations in `ω = -ln τ` and Liouville's Formula for `c e^{-2ω} ω_{z\bar{z}} = -1`

This module formalizes the conformal curvature equations in terms of the conformal factor
`ω = -ln τ` (`\eqref{Eq:202601140915PM}`, `\eqref{Eq:202507101519}`, `\eqref{Eq:202507101527}`) and
the first half of Fact 4.4 (`\label{Liouville}`, `\eqref{Eq:202507202002}`) of Akamine–Lee–Yang
(`arXiv:2603.17727v1`).

## Main declarations

* `isHorosphereGraphOn_exp_neg_iff`: `τ = e^{-ω}` defines a horosphere graph on `U` iff `U` is
  open and `ω` is `C²` on `U`.
* `hopfDiff_horosphereGraph_exp_neg`, `meanCurvature_horosphereGraph_exp_neg`,
  `meanCurvature_sq_sub_gaussianCurvature_exp_neg`, `cmc_horosphereGraph_exp_neg_iff`: the
  conformal Gauss–Codazzi–Mainardi equations `Q = -ω_z² + ω_{zz}`, `H = 2 e^{-2ω} ω_{z\bar{z}}`,
  and `H² - K = 4 e^{-4ω} |-ω_z² + ω_{zz}|²` (`\eqref{Eq:202507101519}`, `\eqref{Eq:202507101527}`).
* `isSphericalDevMap_iff_meromorphicImmersion_and_formula`: equivalence between spherical
  developing maps for density `(4 / c) e^{2ω}` and meromorphic immersions `g : ℂ → OnePoint ℂ`
  satisfying `e^{ω} = √c |g_z| / (1 + |g|²)`.
* `liouville_neg_classification`: complete characterization of solutions to
  `c e^{-2ω} ω_{z\bar{z}} = -1` (`c > 0`) on a simply connected open domain `𝒰 ⊆ ℂ` via
  `e^{ω} = √c |g_z| / (1 + |g|²)`, unique up to Möbius transformations `g ↦ A ⋆ g` with
  `A ∈ SU(2)` (Fact 4.4 (1), `\label{Liouville}`, `\eqref{Eq:202507202002}`).

## Source correspondence

* `BernsteinTypeTheoremsInLightCone.tex` (`arXiv:2603.17727v1`),
  Section 4 (`\eqref{Eq:202601140915PM}`, `\eqref{Eq:202507101519}`, `\eqref{Eq:202507101527}`,
  Fact 4.4 (1) `\label{Liouville}`, `\eqref{Eq:202507202002}`).

-/

public noncomputable section

open Complex Filter Function Metric OnePoint Set Topology
open scoped ComplexConjugate Manifold MatrixGroups

namespace Papers.arxiv_2603_17727

/-! ### 1. Conformal Equations in `ω = -ln τ` (`\eqref{Eq:202507101519}`) -/

section OmegaConformalEquations

/-- `τ = fun w ↦ Real.exp (-ω w)` defines a horosphere graph on `U` iff `U` is open and `ω` is
`C²` on `U`. -/
theorem isHorosphereGraphOn_exp_neg_iff {ω : ℂ → ℝ} {U : Set ℂ} :
    IsHorosphereGraphOn (fun w ↦ Real.exp (-ω w)) U ↔ IsOpen U ∧ ContDiffOn ℝ 2 ω U := by
  rw [isHorosphereGraphOn_iff]
  refine ⟨fun ⟨hUo, hcd, _⟩ ↦ ⟨hUo, ?_⟩,
    fun ⟨hUo, hcd⟩ ↦ ⟨hUo, (Real.contDiff_exp.comp_contDiffOn hcd.neg), fun _ _ ↦ Real.exp_pos _⟩⟩
  have hlog : ω = fun w ↦ -Real.log (Real.exp (-ω w)) := by
    ext w; rw [Real.log_exp, neg_neg]
  rw [hlog]
  exact (Real.contDiffOn_log.comp hcd (fun _ _ ↦ (Real.exp_pos _).ne')).neg

/-- **Hopf differential in `ω = -ln τ` (`\eqref{Eq:202507101519}`)**:
`Q = -ω_z² + ω_{zz}`. -/
theorem hopfDiff_horosphereGraph_exp_neg {ω : ℂ → ℝ} {U : Set ℂ}
    (hUo : IsOpen U) (hω : ContDiffOn ℝ 2 ω U) {z : ℂ} (hz : z ∈ U) :
    hopfDiff (horosphereGraph (fun w ↦ Real.exp (-ω w)))
        (graphGaussMap (fun w ↦ Real.exp (-ω w))) z =
      -(realDerivZ ω z) ^ 2 + realDerivZZ ω z := by
  have hτ : IsHorosphereGraphOn (fun w ↦ Real.exp (-ω w)) U :=
    isHorosphereGraphOn_exp_neg_iff.mpr ⟨hUo, hω⟩
  rw [hopfDiff_horosphereGraph hτ hz]
  have hωcd : ContDiffAt ℝ 2 ω z := hω.contDiffAt (hUo.mem_nhds hz)
  have hneg_z : realDerivZ (fun w ↦ -ω w) z = -realDerivZ ω z := realDerivZ_neg ω z
  have hneg_zz : realDerivZZ (fun w ↦ -ω w) z = -realDerivZZ ω z := realDerivZZ_neg ω z
  rw [realDerivZZ_exp hωcd.neg, hneg_z, hneg_zz]
  have hexp_ne : ((Real.exp (-ω z) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  field_simp [hexp_ne]; ring

/-- **Mean curvature in `ω = -ln τ` (`\eqref{Eq:202507101519}`, `\eqref{Eq:202507101527}`)**:
`H = 2 e^{-2ω} ω_{z\bar{z}}`. -/
theorem meanCurvature_horosphereGraph_exp_neg {ω : ℂ → ℝ} {U : Set ℂ}
    (hUo : IsOpen U) (hω3 : ContDiffOn ℝ 3 ω U) {z : ℂ} (hz : z ∈ U) :
    meanCurvature (horosphereGraph (fun w ↦ Real.exp (-ω w)))
        (graphGaussMap (fun w ↦ Real.exp (-ω w))) ω z =
      2 * Real.exp (-2 * ω z) * realDerivZZbar ω z := by
  have hω2 : ContDiffOn ℝ 2 ω U := hω3.of_le (by norm_num)
  have hτ : IsHorosphereGraphOn (fun w ↦ Real.exp (-ω w)) U :=
    isHorosphereGraphOn_exp_neg_iff.mpr ⟨hUo, hω2⟩
  have hτ3 : ContDiffOn ℝ 3 (fun w ↦ Real.exp (-ω w)) U :=
    Real.contDiff_exp.comp_contDiffOn hω3.neg
  have hlog_eq : (fun w ↦ -Real.log (Real.exp (-ω w))) = ω := by
    ext w; rw [Real.log_exp, neg_neg]
  have hmc := meanCurvature_horosphereGraph hτ hτ3 hz
  rw [hlog_eq] at hmc
  rw [hmc]
  have hlog_pos : (fun w ↦ Real.log (Real.exp (-ω w))) = fun w ↦ -ω w := by
    ext w; exact Real.log_exp (-ω w)
  rw [hlog_pos, realDerivZZbar_neg]
  have hexp_sq : (Real.exp (-ω z)) ^ 2 = Real.exp (-2 * ω z) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp_sq]; ring

/-- **Gauss equation in `ω = -ln τ` (`\eqref{Eq:202507101519}`)**:
`H² - K = 4 e^{-4ω} |-ω_z² + ω_{zz}|²`. -/
theorem meanCurvature_sq_sub_gaussianCurvature_exp_neg {ω : ℂ → ℝ} {U : Set ℂ}
    (hUo : IsOpen U) (hω : ContDiffOn ℝ 2 ω U) {z : ℂ} (hz : z ∈ U) :
    (meanCurvature (horosphereGraph (fun w ↦ Real.exp (-ω w)))
        (graphGaussMap (fun w ↦ Real.exp (-ω w))) ω z) ^ 2 -
      gaussianCurvature (horosphereGraph (fun w ↦ Real.exp (-ω w)))
        (graphGaussMap (fun w ↦ Real.exp (-ω w))) ω z =
      4 * Real.exp (-4 * ω z) * ‖-(realDerivZ ω z) ^ 2 + realDerivZZ ω z‖ ^ 2 := by
  rw [gaussianCurvature_def, hopfDiff_horosphereGraph_exp_neg hUo hω hz]; ring

/-- **CMC PDE (`\eqref{Eq:202507101527}`)**: the horosphere graph of `τ = e^{-ω}` has constant mean
curvature `H₀` on `U` iff `2 e^{-2ω} ω_{z\bar{z}} = H₀` everywhere on `U`. -/
theorem cmc_horosphereGraph_exp_neg_iff {ω : ℂ → ℝ} {U : Set ℂ}
    (hUo : IsOpen U) (hω3 : ContDiffOn ℝ 3 ω U) (H₀ : ℝ) :
    (∀ z ∈ U, meanCurvature (horosphereGraph (fun w ↦ Real.exp (-ω w)))
        (graphGaussMap (fun w ↦ Real.exp (-ω w))) ω z = H₀) ↔
      ∀ z ∈ U, 2 * Real.exp (-2 * ω z) * realDerivZZbar ω z = H₀ := by
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · rw [← meanCurvature_horosphereGraph_exp_neg hUo hω3 hz]; exact h z hz
  · rw [meanCurvature_horosphereGraph_exp_neg hUo hω3 hz]; exact h z hz

end OmegaConformalEquations

/-! ### 2. Holomorphic Pullback and Harmonic Logarithm Helpers -/

section HolomorphicChain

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
      exact ((ofRealCLM.contDiff.contDiffAt.comp (ϕ w) (hf.clm_apply contDiffAt_const)).sub
        (contDiffAt_const.mul
          (ofRealCLM.contDiff.contDiffAt.comp (ϕ w) (hf.clm_apply contDiffAt_const)))).div_const 2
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
      conjCLE.toContinuousLinearMap.differentiableAt.comp ζ hLζR
    rw [show (fun y ↦ (2 : ℂ)⁻¹ * (L y + star (L y))) =
        fun y ↦ (2 : ℂ)⁻¹ • (L y + star (L y)) from rfl,
      derivZ_const_smul, derivZ_add hLζR hstar_d,
      derivZ_eq_deriv_of_differentiableAt hLζ, smul_eq_mul]
    have hstar_z : derivZ (fun y ↦ star (L y)) ζ = 0 := by
      have hcomp := conjCLE.toContinuousLinearMap.hasFDerivAt.comp ζ hLζR.hasFDerivAt
      rw [derivZ_eq_fderiv,
        show (fun y ↦ star (L y)) = ⇑conjCLE.toContinuousLinearMap ∘ L from rfl,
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

private lemma realDerivZ_one_add_norm_sq (y : ℂ) :
    realDerivZ (fun w : ℂ ↦ 1 + ‖w‖ ^ 2) y = star y := by
  have heq : (fun w : ℂ ↦ 1 + ‖w‖ ^ 2) = fun w : ℂ ↦ 1 + w.re ^ 2 + w.im ^ 2 := by
    ext w; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hcd : ContDiff ℝ 2 (fun w : ℂ ↦ 1 + w.re ^ 2 + w.im ^ 2) :=
    (contDiff_const.add (Complex.reCLM.contDiff.pow 2)).add (Complex.imCLM.contDiff.pow 2)
  have hdu : HasDerivAt (fun r : ℝ ↦ 1 + (y + (r : ℂ)).re ^ 2 + (y + (r : ℂ)).im ^ 2)
      (2 * y.re) 0 := by
    convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
      (((hasDerivAt_id (0 : ℝ)).const_add y.re).pow 2))
      |>.add (hasDerivAt_const (0 : ℝ) (y.im ^ 2)) using 1
    · ext r; simp
    · simp [id]
  have hdv : HasDerivAt (fun r : ℝ ↦ 1 + (y + (r : ℂ) * Complex.I).re ^ 2 +
      (y + (r : ℂ) * Complex.I).im ^ 2) (2 * y.im) 0 := by
    convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_const (0 : ℝ) (y.re ^ 2))).add
      (((hasDerivAt_id (0 : ℝ)).const_add y.im).pow 2) using 1
    · ext r; simp
    · simp [id]
  have hfd_u :=
    ((hcd.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add y))
  have hfd_v :=
    ((hcd.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add y))
  have hfu : fderiv ℝ (fun w : ℂ ↦ 1 + w.re ^ 2 + w.im ^ 2) y 1 = 2 * y.re := by
    simpa using hfd_u.unique hdu
  have hfv : fderiv ℝ (fun w : ℂ ↦ 1 + w.re ^ 2 + w.im ^ 2) y Complex.I = 2 * y.im := by
    simpa using hfd_v.unique hdv
  have hcomp_c := (Complex.ofRealCLM.hasFDerivAt.comp y
    (hcd.differentiable (by norm_num)).differentiableAt.hasFDerivAt).fderiv
  have hfc (v : ℂ) : fderiv ℝ (⇑Complex.ofRealCLM ∘ fun w : ℂ ↦ 1 + w.re ^ 2 + w.im ^ 2) y v =
      ((fderiv ℝ (fun w : ℂ ↦ 1 + w.re ^ 2 + w.im ^ 2) y v : ℝ) : ℂ) := by
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) hcomp_c
  rw [realDerivZ_def,
    show (fun w : ℂ ↦ ((1 + ‖w‖ ^ 2 : ℝ) : ℂ)) =
      ⇑Complex.ofRealCLM ∘ fun w : ℂ ↦ 1 + w.re ^ 2 + w.im ^ 2 from funext fun w ↦ by
      simp [congrFun heq w],
    derivZ_eq_fderiv, hfc 1, hfc Complex.I, hfu, hfv]
  apply Complex.ext <;> simp

private lemma realDerivZZbar_log_one_add_norm_sq (ζ : ℂ) :
    realDerivZZbar (fun y : ℂ ↦ Real.log (1 + ‖y‖ ^ 2)) ζ = 1 / (1 + ‖ζ‖ ^ 2) ^ 2 := by
  have hpos : ∀ y : ℂ, 0 < 1 + ‖y‖ ^ 2 := fun y ↦ by positivity
  have hcd : ContDiff ℝ 2 (fun y : ℂ ↦ 1 + ‖y‖ ^ 2) := by
    have heq : (fun y : ℂ ↦ 1 + ‖y‖ ^ 2) = fun y : ℂ ↦ 1 + (y.re ^ 2 + y.im ^ 2) := by
      ext y; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq]
    exact contDiff_const.add
      ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))
  rw [realDerivZZbar_log (hpos ζ) hcd.contDiffAt, realDerivZ_one_add_norm_sq]
  have h2 : realDerivZZbar (fun y : ℂ ↦ 1 + ‖y‖ ^ 2) ζ = 1 := by
    have hev_z : derivZ (fun w : ℂ ↦ ((1 + ‖w‖ ^ 2 : ℝ) : ℂ)) = fun y ↦ star y :=
      funext realDerivZ_one_add_norm_sq
    rw [realDerivZZbar_def, derivZZbar_def, hev_z, derivZbar_eq_fderiv]
    have hfd : fderiv ℝ (fun y : ℂ ↦ star y) ζ = conjCLE.toContinuousLinearMap :=
      conjCLE.toContinuousLinearMap.hasFDerivAt.fderiv
    rw [hfd]; simp; norm_num
  rw [h2, norm_star]
  have hden : 1 + ‖ζ‖ ^ 2 ≠ 0 := (hpos ζ).ne'
  field_simp [hden]; ring

end HolomorphicChain

/-! ### 3. Spherical Developing Maps & Liouville's Formula (`\eqref{Eq:202507202002}`) -/

section LiouvilleNegative

/-- Equivalence between `IsSphericalDevMap ((4 / c) * Real.exp (2 * ω ·)) g U`
and `IsMeromorphicImmersionOn g U` together with `e^{ω(z)} = √c |g_z(z)| / (1 + |g(z)|²)`
(`\eqref{Eq:202507202002}`). -/
theorem isSphericalDevMap_iff_meromorphicImmersion_and_formula {c : ℝ} (hc : 0 < c)
    {ω : ℂ → ℝ} {U : Set ℂ} (hUo : IsOpen U) (hω_cont : ContinuousOn ω U)
    {g : ℂ → OnePoint ℂ} :
    TauCeti.RiemannSurface.IsSphericalDevMap (fun w ↦ (4 / c) * Real.exp (2 * ω w)) g U ↔
      IsMeromorphicImmersionOn g U ∧
        ∀ z ∈ U, g z ≠ ∞ →
          Real.exp (ω z) =
            Real.sqrt c * ‖deriv (OnePoint.affineChart ∘ g) z‖ /
              (1 + ‖OnePoint.affineChart (g z)‖ ^ 2) := by
  constructor
  · intro hdev
    refine ⟨⟨hdev.1, fun z hz hne ↦ ?_, fun z hz heq ↦ ?_⟩, fun z hz hne ↦ ?_⟩
    · have h1 := hdev.2.1 z hz hne
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at h1
      have hpos : 0 < (4 / c) * Real.exp (2 * ω z) :=
        mul_pos (div_pos (by norm_num) hc) (Real.exp_pos _)
      linarith
    · have h1 := hdev.2.2 z hz heq
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at h1
      have hpos : 0 < (4 / c) * Real.exp (2 * ω z) :=
        mul_pos (div_pos (by norm_num) hc) (Real.exp_pos _)
      linarith
    · have h1 := hdev.2.1 z hz hne
      rw [TauCeti.RiemannSurface.roundSphereDensity_def] at h1
      have hsq : (Real.sqrt c * ‖deriv (OnePoint.affineChart ∘ g) z‖ /
          (1 + ‖OnePoint.affineChart (g z)‖ ^ 2)) ^ 2 = (Real.exp (ω z)) ^ 2 := by
        have hc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
        have hexp_sq : (Real.exp (ω z)) ^ 2 = Real.exp (2 * ω z) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [div_pow, mul_pow, hc_sq, hexp_sq]
        have hden : (1 + ‖OnePoint.affineChart (g z)‖ ^ 2) ^ 2 ≠ 0 := by positivity
        field_simp [hden] at h1 ⊢; linarith
      have hrhs_nn : 0 ≤ Real.sqrt c * ‖deriv (OnePoint.affineChart ∘ g) z‖ /
          (1 + ‖OnePoint.affineChart (g z)‖ ^ 2) := by positivity
      nlinarith [Real.exp_pos (ω z)]
  · rintro ⟨hg, hform⟩
    refine ⟨hg.1, fun z hz hne ↦ ?_, fun z hz heq ↦ ?_⟩
    · have hf := hform z hz hne
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hf
      have hc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
      have hexp_sq : (Real.exp (ω z)) ^ 2 = Real.exp (2 * ω z) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [TauCeti.RiemannSurface.roundSphereDensity_def]
      rw [div_pow, mul_pow, hc_sq, hexp_sq] at hsq
      have hden : (1 + ‖OnePoint.affineChart (g z)‖ ^ 2) ^ 2 ≠ 0 := by positivity
      field_simp [hden] at hsq ⊢; linarith
    · -- At `g z = ∞`, deduce `4 * ‖deriv (invChart ∘ g) z‖ ^ 2 = (4 / c) * Real.exp (2 * ω z)`
      -- by continuity from punctured neighborhoods.
      have hcont_g : ContinuousAt g z :=
        (hg.1.mdifferentiableAt (hUo.mem_nhds hz)).continuousAt
      have hev_near_inf : ∀ᶠ w in 𝓝 z, g w ∈ ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) :=
        hcont_g.eventually (isOpen_ne.mem_nhds (by rw [heq]; exact (OnePoint.coe_ne_infty 0).symm))
      let V : Set ℂ := U ∩ g ⁻¹' ({((0 : ℂ) : OnePoint ℂ)}ᶜ)
      have hVo : IsOpen V := isOpen_iff_mem_nhds.mpr fun w hw ↦
        Filter.inter_mem (hUo.mem_nhds hw.1)
          ((hg.1.mdifferentiableAt (hUo.mem_nhds hw.1)).continuousAt.eventually
            (isOpen_ne.mem_nhds hw.2))
      have hinv_md_on : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (OnePoint.invChart ∘ g) V := by
        intro w hw
        have hmdw := hg.1.mdifferentiableAt (hUo.mem_nhds hw.1)
        have hinv_mem := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (∞ : OnePoint ℂ)
        rw [OnePoint.chartAt_infty] at hinv_mem
        have hinv := mdifferentiableAt_of_mem_maximalAtlas hinv_mem (by
          rw [OnePoint.invChart_source]; exact hw.2)
        exact (hinv.comp w hmdw).mdifferentiableWithinAt
      have hinv_diff_on : DifferentiableOn ℂ (OnePoint.invChart ∘ g) V :=
        fun w hw ↦ (mdifferentiableAt_iff_differentiableAt.mp
          (hinv_md_on.mdifferentiableAt (hVo.mem_nhds hw))).differentiableWithinAt
      have hinv_a : AnalyticAt ℂ (OnePoint.invChart ∘ g) z :=
        hinv_diff_on.analyticAt (hVo.mem_nhds
          ⟨hz, show g z ≠ ((0 : ℂ) : OnePoint ℂ) by rw [heq]; exact (OnePoint.coe_ne_infty 0).symm⟩)
      have hinv_der0 : deriv (OnePoint.invChart ∘ g) z ≠ 0 := hg.2.2 z hz heq
      have hord_ne_top : analyticOrderAt (OnePoint.invChart ∘ g) z ≠ ⊤ := by
        rw [ne_eq, analyticOrderAt_eq_top]
        exact fun h0 ↦ hinv_der0 (by
          have hd0 : deriv (OnePoint.invChart ∘ g) z = deriv (0 : ℂ → ℂ) z :=
            Filter.EventuallyEq.deriv_eq h0
          simpa using hd0)
      obtain ⟨q, hq_an, hq0, hdeq⟩ := hinv_a.analyticOrderAt_ne_top.mp hord_ne_top
      have hev_ne0 : ∀ᶠ w in 𝓝[≠] z, (OnePoint.invChart ∘ g) w ≠ 0 := by
        have hq_ne : ∀ᶠ w in 𝓝[≠] z, q w ≠ 0 :=
          nhdsWithin_le_nhds (hq_an.continuousAt.eventually_ne hq0)
        have hsub_ne : ∀ᶠ w in 𝓝[≠] z, w - z ≠ 0 :=
          eventually_nhdsWithin_of_forall fun _ hw ↦ sub_ne_zero.mpr hw
        filter_upwards [nhdsWithin_le_nhds hdeq, hq_ne, hsub_ne] with w hw hqw hwz
        rw [hw, smul_eq_mul]
        exact mul_ne_zero (pow_ne_zero _ hwz) hqw
      have hev_eq :
          (fun w ↦ (4 / (1 + ‖(OnePoint.invChart ∘ g) w‖ ^ 2) ^ 2) *
            ‖deriv (OnePoint.invChart ∘ g) w‖ ^ 2) =ᶠ[𝓝[≠] z]
          fun w ↦ (4 / c) * Real.exp (2 * ω w) := by
        have hU_nhds : U ∈ 𝓝[≠] z := nhdsWithin_le_nhds (hUo.mem_nhds hz)
        have hinf_nhds : {w | g w ≠ ((0 : ℂ) : OnePoint ℂ)} ∈ 𝓝[≠] z :=
          nhdsWithin_le_nhds hev_near_inf
        have hda : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ (OnePoint.invChart ∘ g) w :=
          nhdsWithin_le_nhds
            ((AnalyticAt.eventually_analyticAt hinv_a).mono fun _ h ↦ h.differentiableAt)
        filter_upwards [hU_nhds, hinf_nhds, hev_ne0, hda] with w hwU hwg0 hinvw hdw
        have hw_ne_inf : g w ≠ ∞ := fun hwi ↦ hinvw (by simp [hwi])
        have haff_inv : OnePoint.affineChart (g w) = ((OnePoint.invChart ∘ g) w)⁻¹ := by
          cases hgw : g w with
          | infty => exact absurd hgw hw_ne_inf
          | coe ζ =>
            simp only [Function.comp_apply, hgw, OnePoint.affineChart_coe, OnePoint.invChart_coe ζ,
              inv_inv]
        have haff_ev : (OnePoint.affineChart ∘ g) =ᶠ[𝓝 w]
            fun y ↦ ((OnePoint.invChart ∘ g) y)⁻¹ := by
          have hg_cont_w : ContinuousAt g w :=
            (hg.1.mdifferentiableAt (hUo.mem_nhds hwU)).continuousAt
          have hne_inf_w : ∀ᶠ y in 𝓝 w, g y ≠ ∞ :=
            hg_cont_w.eventually (isOpen_ne.mem_nhds hw_ne_inf)
          have hne0_w : ∀ᶠ y in 𝓝 w, (OnePoint.invChart ∘ g) y ≠ 0 :=
            hdw.continuousAt.eventually (isOpen_ne.mem_nhds hinvw)
          filter_upwards [hne_inf_w, hne0_w] with y hyi hy0
          cases hgy : g y with
          | infty => exact absurd hgy hyi
          | coe ζ =>
            simp only [Function.comp_apply, hgy, OnePoint.affineChart_coe, OnePoint.invChart_coe ζ,
              inv_inv]
        have hder_aff : deriv (OnePoint.affineChart ∘ g) w =
            -deriv (OnePoint.invChart ∘ g) w / ((OnePoint.invChart ∘ g) w) ^ 2 := by
          rw [haff_ev.deriv_eq]
          exact (hdw.hasDerivAt.inv hinvw).deriv
        have hmet_w : TauCeti.RiemannSurface.roundSphereDensity (OnePoint.affineChart (g w)) *
            ‖deriv (OnePoint.affineChart ∘ g) w‖ ^ 2 = (4 / c) * Real.exp (2 * ω w) := by
          have hf := hform w hwU hw_ne_inf
          have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hf
          have hc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
          have hexp_sq : (Real.exp (ω w)) ^ 2 = Real.exp (2 * ω w) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          rw [TauCeti.RiemannSurface.roundSphereDensity_def]
          rw [div_pow, mul_pow, hc_sq, hexp_sq] at hsq
          have hden : (1 + ‖OnePoint.affineChart (g w)‖ ^ 2) ^ 2 ≠ 0 := by positivity
          field_simp [hden] at hsq ⊢; linarith
        rw [haff_inv, TauCeti.RiemannSurface.roundSphereDensity_inv hinvw, hder_aff,
          norm_div, norm_neg, norm_pow, div_pow, ← pow_mul,
          TauCeti.RiemannSurface.roundSphereDensity_def] at hmet_w
        have hinv_norm_ne : ‖(OnePoint.invChart ∘ g) w‖ ^ 4 ≠ 0 :=
          pow_ne_zero 4 (norm_ne_zero_iff.mpr hinvw)
        have hden1_ne : (1 + ‖(OnePoint.invChart ∘ g) w‖ ^ 2) ^ 2 ≠ 0 := by positivity
        field_simp [hinv_norm_ne, hden1_ne] at hmet_w ⊢
        apply mul_left_cancel₀ hinv_norm_ne
        ring_nf at hmet_w ⊢
        linear_combination hmet_w
      have hlhs_cont :
          ContinuousWithinAt
            (fun w ↦ (4 / (1 + ‖(OnePoint.invChart ∘ g) w‖ ^ 2) ^ 2) *
              ‖deriv (OnePoint.invChart ∘ g) w‖ ^ 2) {z}ᶜ z := by
        have hnum_cont : ContinuousAt (fun w ↦ ‖deriv (OnePoint.invChart ∘ g) w‖ ^ 2) z :=
          hinv_a.deriv.continuousAt.norm.pow 2
        have hden_cont : ContinuousAt (fun w ↦ (1 + ‖(OnePoint.invChart ∘ g) w‖ ^ 2) ^ 2) z :=
          (continuousAt_const.add (hinv_a.continuousAt.norm.pow 2)).pow 2
        have hden_ne : (1 + ‖(OnePoint.invChart ∘ g) z‖ ^ 2) ^ 2 ≠ 0 := by positivity
        exact ((continuousAt_const.div hden_cont hden_ne).mul hnum_cont).continuousWithinAt
      have hrhs_cont : ContinuousWithinAt (fun w ↦ (4 / c) * Real.exp (2 * ω w)) {z}ᶜ z := by
        have h1 : Continuous (fun x : ℝ ↦ (4 / c) * Real.exp (2 * x)) := by fun_prop
        exact (h1.continuousAt.comp (hω_cont.continuousAt (hUo.mem_nhds hz))).continuousWithinAt
      have hne_bot : NeBot (𝓝[{z}ᶜ] z) := (inferInstance : NeBot (𝓝[≠] z))
      have h0 : (OnePoint.invChart ∘ g) z = 0 := by simp [heq]
      have hlim := tendsto_nhds_unique (hlhs_cont.tendsto.congr' hev_eq) hrhs_cont.tendsto
      rw [h0] at hlim
      norm_num at hlim
      exact hlim

/-- **Existence of global spherical developing map on `ℂ` (`U = univ`)**:
if `ω : ℂ → ℝ` is `C²` on `ℂ` and solves `c e^{-2ω} ω_{z\bar{z}} = -1` (`c > 0`), there exists
`g : ℂ → OnePoint ℂ` satisfying `IsSphericalDevMap ((4 / c) * Real.exp (2 * ω ·)) g Set.univ`. -/
theorem exists_sphericalDevMap_of_liouville_neg_univ {c : ℝ} (hc : 0 < c) {ω : ℂ → ℝ}
    (hω : ContDiff ℝ 2 ω) (hliouv : ∀ z : ℂ, c * Real.exp (-2 * ω z) * realDerivZZbar ω z = -1) :
    ∃ g : ℂ → OnePoint ℂ,
      TauCeti.RiemannSurface.IsSphericalDevMap
        (fun w ↦ (4 / c) * Real.exp (2 * ω w)) g Set.univ := by
  let ρ : ℂ → ℝ := fun w ↦ (4 / c) * Real.exp (2 * ω w)
  have hpos : ∀ z : ℂ, 0 < ρ z := fun z ↦ mul_pos (div_pos (by norm_num) hc) (Real.exp_pos _)
  have hlog_eq : (fun w ↦ Real.log (ρ w)) = fun w ↦ Real.log (4 / c) + 2 * ω w := by
    ext w; dsimp [ρ]
    rw [Real.log_mul (div_pos (by norm_num) hc).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hcd_log : ContDiff ℝ 2 (fun w ↦ Real.log (ρ w)) := by
    rw [hlog_eq]
    simpa [smul_eq_mul] using contDiff_const.add (hω.const_smul (2 : ℝ))
  have hcurv : ∀ z : ℂ,
      TauCeti.RiemannSurface.complexLaplacian (fun w ↦ Real.log (ρ w)) z = -2 * ρ z := by
    intro z
    rw [complexLaplacian_eq_four_mul_realDerivZZbar (hcd_log.contDiffAt), hlog_eq,
      realDerivZZbar_add contDiffAt_const (contDiffAt_const.mul hω.contDiffAt),
      realDerivZZbar_const, zero_add, realDerivZZbar_const_mul]
    have hz := hliouv z
    have hexp_prod : Real.exp (-2 * ω z) * Real.exp (2 * ω z) = 1 := by
      rw [← Real.exp_add]; simp
    have hzzb : realDerivZZbar ω z = -(1 / c) * Real.exp (2 * ω z) := by
      calc realDerivZZbar ω z
          = (c * (Real.exp (-2 * ω z) * Real.exp (2 * ω z)) * realDerivZZbar ω z) / c := by
            rw [hexp_prod, mul_one]; field_simp [hc.ne']
        _ = (c * Real.exp (-2 * ω z) * realDerivZZbar ω z * Real.exp (2 * ω z)) / c := by ring
        _ = (-1 * Real.exp (2 * ω z)) / c := by rw [hz]
        _ = -(1 / c) * Real.exp (2 * ω z) := by ring
    dsimp [ρ]; rw [hzzb]; ring
  -- Construct local developing maps `f_n` on `ball 0 (n + 1)` and glue inductively via `SU(2)`.
  have hex_ball : ∀ n : ℕ, ∃ f : ℂ → OnePoint ℂ,
      TauCeti.RiemannSurface.IsSphericalDevMap ρ f (ball (0 : ℂ) (n + 1 : ℝ)) := fun n ↦
    TauCeti.RiemannSurface.exists_local_developing_map (by positivity)
      (fun z _ ↦ hpos z) (fun z _ ↦ hcd_log.contDiffAt) (fun z _ ↦ hcurv z)
  choose f hf using hex_ball
  let seq : ∀ n : ℕ,
      { g : ℂ → OnePoint ℂ //
        TauCeti.RiemannSurface.IsSphericalDevMap ρ g (ball (0 : ℂ) (n + 1 : ℝ)) } :=
    Nat.rec ⟨f 0, hf 0⟩ fun n ih ↦
      let h_ex := TauCeti.RiemannSurface.psu2_rigidity_onePoint isOpen_ball
        (convex_ball (0 : ℂ) (n + 1 : ℝ)).isPreconnected
        ⟨0, Metric.mem_ball_self (by positivity)⟩
        (fun z _ ↦ hpos z)
        ((hf (n + 1)).mono (Metric.ball_subset_ball (by norm_cast; omega)))
        ih.2
      ⟨fun z ↦ Classical.choose h_ex • f (n + 1) z,
        (hf (n + 1)).smul_su2 isOpen_ball (Classical.choose_spec h_ex).1⟩
  have hseq_step : ∀ (n : ℕ) {z : ℂ}, z ∈ ball (0 : ℂ) (n + 1 : ℝ) →
      (seq (n + 1)).1 z = (seq n).1 z := by
    intro n z hz
    dsimp only [seq]
    set h_ex := TauCeti.RiemannSurface.psu2_rigidity_onePoint isOpen_ball
      (convex_ball (0 : ℂ) (n + 1 : ℝ)).isPreconnected
      ⟨0, Metric.mem_ball_self (by positivity)⟩
      (fun z _ ↦ hpos z)
      ((hf (n + 1)).mono (Metric.ball_subset_ball (by norm_cast; omega)))
      (seq n).2
    exact ((Classical.choose_spec h_ex).2 z hz).symm
  have hseq_agree : ∀ {m n : ℕ}, m ≤ n → ∀ {z : ℂ}, z ∈ ball (0 : ℂ) (m + 1 : ℝ) →
      (seq n).1 z = (seq m).1 z := by
    intro m n hmn
    induction hmn with
    | refl => intro z _; rfl
    | @step k hmk ih =>
        intro z hz
        have hzk : z ∈ ball (0 : ℂ) (k + 1 : ℝ) :=
          Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hmk 1) hz
        rw [hseq_step k hzk, ih hz]
  let g : ℂ → OnePoint ℂ := fun z ↦ (seq ⌊‖z‖⌋₊).1 z
  refine ⟨g, fun z _ ↦ ?_, fun z _ hne ↦ ?_, fun z _ heq ↦ ?_⟩
  · set N := ⌊‖z‖⌋₊
    have hzN : z ∈ ball (0 : ℂ) (N + 1 : ℝ) := by
      simp only [Metric.mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖z‖
    have hev : g =ᶠ[𝓝 z] (seq N).1 :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzN) fun w hw ↦ by
        simp only [Metric.mem_ball, dist_zero_right] at hw
        have hw' : ‖w‖ < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hw
        have hm_le : ⌊‖w‖⌋₊ ≤ N := Nat.le_of_lt_succ ((Nat.floor_lt (norm_nonneg w)).mpr hw')
        have hwm : w ∈ ball (0 : ℂ) (⌊‖w‖⌋₊ + 1 : ℝ) := by
          simp only [Metric.mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖w‖
        exact (hseq_agree hm_le hwm).symm
    exact ((seq N).2.1.mdifferentiableAt (isOpen_ball.mem_nhds hzN)).congr_of_eventuallyEq
      hev |>.mdifferentiableWithinAt
  · set N := ⌊‖z‖⌋₊
    have hzN : z ∈ ball (0 : ℂ) (N + 1 : ℝ) := by
      simp only [Metric.mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖z‖
    have hev : g =ᶠ[𝓝 z] (seq N).1 :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzN) fun w hw ↦ by
        simp only [Metric.mem_ball, dist_zero_right] at hw
        have hw' : ‖w‖ < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hw
        have hm_le : ⌊‖w‖⌋₊ ≤ N := Nat.le_of_lt_succ ((Nat.floor_lt (norm_nonneg w)).mpr hw')
        have hwm : w ∈ ball (0 : ℂ) (⌊‖w‖⌋₊ + 1 : ℝ) := by
          simp only [Metric.mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖w‖
        exact (hseq_agree hm_le hwm).symm
    have haff_ev : (OnePoint.affineChart ∘ g) =ᶠ[𝓝 z] (OnePoint.affineChart ∘ (seq N).1) :=
      hev.fun_comp OnePoint.affineChart
    rw [hev.eq_of_nhds, haff_ev.deriv_eq]
    exact (seq N).2.2.1 z hzN (by rwa [← hev.eq_of_nhds])
  · set N := ⌊‖z‖⌋₊
    have hzN : z ∈ ball (0 : ℂ) (N + 1 : ℝ) := by
      simp only [Metric.mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖z‖
    have hev : g =ᶠ[𝓝 z] (seq N).1 :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzN) fun w hw ↦ by
        simp only [Metric.mem_ball, dist_zero_right] at hw
        have hw' : ‖w‖ < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hw
        have hm_le : ⌊‖w‖⌋₊ ≤ N := Nat.le_of_lt_succ ((Nat.floor_lt (norm_nonneg w)).mpr hw')
        have hwm : w ∈ ball (0 : ℂ) (⌊‖w‖⌋₊ + 1 : ℝ) := by
          simp only [Metric.mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖w‖
        exact (hseq_agree hm_le hwm).symm
    have hinv_ev : (OnePoint.invChart ∘ g) =ᶠ[𝓝 z] (OnePoint.invChart ∘ (seq N).1) :=
      hev.fun_comp OnePoint.invChart
    rw [hinv_ev.deriv_eq]
    exact (seq N).2.2.2 z hzN (by rwa [← hev.eq_of_nhds])

/-- **Existence of spherical developing map on any proper simply connected open domain `U ≠ univ`**:
pulled back along the Riemann mapping `e : U ≃ ball 0 1`. -/
theorem exists_sphericalDevMap_of_liouville_neg_ne_univ {c : ℝ} (hc : 0 < c) {ω : ℂ → ℝ}
    {U : Set ℂ} (hUo : IsOpen U) (hUsc : IsSimplyConnected U) (hU_ne : U ≠ Set.univ)
    (hω : ContDiffOn ℝ 2 ω U)
    (hliouv : ∀ z ∈ U, c * Real.exp (-2 * ω z) * realDerivZZbar ω z = -1) :
    ∃ g : ℂ → OnePoint ℂ,
      TauCeti.RiemannSurface.IsSphericalDevMap (fun w ↦ (4 / c) * Real.exp (2 * ω w)) g U := by
  by_cases hUemp : U = ∅
  · subst hUemp
    exact ⟨fun z ↦ (z : OnePoint ℂ), fun _ h ↦ False.elim h, fun _ h ↦ False.elim h,
      fun _ h ↦ False.elim h⟩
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
  -- Holomorphic logarithm `L` of `deriv e.symm` on `ball 0 1` gives
  -- `log ‖deriv e.symm w‖ = (L w).re`.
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
      TauCeti.RiemannSurface.complexLaplacian (fun y ↦ Real.log (ρB y)) w = -2 * ρB w := by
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
    have hzzb : realDerivZZbar ω (e.symm w) = -(1 / c) * Real.exp (2 * ω (e.symm w)) := by
      calc realDerivZZbar ω (e.symm w)
          = (c * (Real.exp (-2 * ω (e.symm w)) * Real.exp (2 * ω (e.symm w))) *
              realDerivZZbar ω (e.symm w)) / c := by
            rw [hexp_prod, mul_one]; field_simp [hc.ne']
        _ = (c * Real.exp (-2 * ω (e.symm w)) * realDerivZZbar ω (e.symm w) *
              Real.exp (2 * ω (e.symm w))) / c := by ring
        _ = (-1 * Real.exp (2 * ω (e.symm w))) / c := by rw [hz]
        _ = -(1 / c) * Real.exp (2 * ω (e.symm w)) := by ring
    dsimp only [ρB, ρ]
    rw [hzzb]; ring
  obtain ⟨fB, hfB⟩ :=
    TauCeti.RiemannSurface.exists_local_developing_map zero_lt_one hρB_pos hcd_log_ρB hcurv_ρB
  refine ⟨fB ∘ e, fun z hz ↦ ?_, fun z hz hne ↦ ?_, fun z hz heq ↦ ?_⟩
  · have hmd_fB : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) fB (e z) :=
      hfB.1.mdifferentiableAt (isOpen_ball.mem_nhds (he_maps hz))
    have hmd_e : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z :=
      mdifferentiableAt_iff_differentiableAt.mpr (he_diff.differentiableAt (hUo.mem_nhds hz))
    exact (hmd_fB.comp z hmd_e).mdifferentiableWithinAt
  · have hw : e z ∈ ball (0 : ℂ) 1 := he_maps hz
    have h1 := hfB.2.1 (e z) hw hne
    have haff_fB : DifferentiableAt ℂ (OnePoint.affineChart ∘ fB) (e z) :=
      hfB.differentiableAt_affine isOpen_ball hw hne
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
    rw [hsymm_eq] at h1
    calc TauCeti.RiemannSurface.roundSphereDensity (OnePoint.affineChart (fB (e z))) *
          ‖deriv (OnePoint.affineChart ∘ fB) (e z)‖ ^ 2 * ‖deriv e z‖ ^ 2
        = ρ z * ‖deriv e.symm (e z)‖ ^ 2 * ‖deriv e z‖ ^ 2 := by rw [h1]
      _ = ρ z * (‖deriv e.symm (e z) * deriv e z‖ ^ 2) := by rw [norm_mul, mul_pow]; ring
      _ = ρ z := by rw [hder_prod, norm_one, one_pow, mul_one]
  · have hw : e z ∈ ball (0 : ℂ) 1 := he_maps hz
    have h1 := hfB.2.2 (e z) hw heq
    have hinv_fB : DifferentiableAt ℂ (OnePoint.invChart ∘ fB) (e z) :=
      hfB.differentiableAt_inv isOpen_ball hw heq
    have hde : DifferentiableAt ℂ e z := he_diff.differentiableAt (hUo.mem_nhds hz)
    have hcomp_der : deriv (OnePoint.invChart ∘ (fB ∘ e)) z =
        deriv (OnePoint.invChart ∘ fB) (e z) * deriv e z :=
      deriv_comp z hinv_fB hde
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
    rw [hcomp_der, norm_mul, mul_pow, ← mul_assoc]
    rw [hsymm_eq] at h1
    calc 4 * ‖deriv (OnePoint.invChart ∘ fB) (e z)‖ ^ 2 * ‖deriv e z‖ ^ 2
        = ρ z * ‖deriv e.symm (e z)‖ ^ 2 * ‖deriv e z‖ ^ 2 := by rw [h1]
      _ = ρ z * (‖deriv e.symm (e z) * deriv e z‖ ^ 2) := by rw [norm_mul, mul_pow]; ring
      _ = ρ z := by rw [hder_prod, norm_one, one_pow, mul_one]

/-- **Converse of Fact 4.4 (1)**: any spherical developing map `g : ℂ → OnePoint ℂ` for
`ρ = (4 / c) e^{2ω}` (`c > 0`) implies that `ω` solves `c e^{-2ω} ω_{z\bar{z}} = -1`. -/
theorem liouville_neg_of_sphericalDevMap {c : ℝ} (hc : 0 < c) {ω : ℂ → ℝ} {U : Set ℂ}
    (hUo : IsOpen U) (hω : ContDiffOn ℝ 2 ω U) {g : ℂ → OnePoint ℂ}
    (hdev : TauCeti.RiemannSurface.IsSphericalDevMap (fun w ↦ (4 / c) * Real.exp (2 * ω w)) g U) :
    ∀ z ∈ U, c * Real.exp (-2 * ω z) * realDerivZZbar ω z = -1 := by
  -- Helper proving the PDE at points `z ∈ U` where `g z ≠ ∞`.
  have hfinite : ∀ {f : ℂ → OnePoint ℂ},
      TauCeti.RiemannSurface.IsSphericalDevMap (fun w ↦ (4 / c) * Real.exp (2 * ω w)) f U →
      ∀ {z : ℂ}, z ∈ U → f z ≠ ∞ →
        c * Real.exp (-2 * ω z) * realDerivZZbar ω z = -1 := by
    intro f hf z hz hne
    have hcont_f : ContinuousAt f z := (hf.1.mdifferentiableAt (hUo.mem_nhds hz)).continuousAt
    obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp
      (hUo.inter isOpen_interior) z ⟨hz, mem_interior_iff_mem_nhds.mpr
        (hcont_f.eventually (isOpen_ne.mem_nhds hne))⟩
    let h : ℂ → ℂ := OnePoint.affineChart ∘ f
    have hh_diff : DifferentiableOn ℂ h (ball z r) := fun w hw ↦
      DifferentiableAt.differentiableWithinAt
        (hf.differentiableAt_affine hUo (hball_sub hw).1 (interior_subset (hball_sub hw).2))
    have hdh_diff : DifferentiableOn ℂ (deriv h) (ball z r) := fun w hw ↦
      DifferentiableAt.differentiableWithinAt
        ((hh_diff.analyticAt (isOpen_ball.mem_nhds hw)).deriv.differentiableAt)
    have hdh_ne : ∀ w ∈ ball z r, deriv h w ≠ 0 := by
      intro w hw h0
      have hwU := (hball_sub hw).1
      have hwne : f w ≠ ∞ := interior_subset (hball_sub hw).2
      have hmet := hf.2.1 w hwU hwne
      change TauCeti.RiemannSurface.roundSphereDensity (h w) * ‖deriv h w‖ ^ 2 = _ at hmet
      rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at hmet
      have hpos : 0 < (4 / c) * Real.exp (2 * ω w) :=
        mul_pos (div_pos (by norm_num) hc) (Real.exp_pos _)
      linarith
    obtain ⟨L, hL_diff, -, hL_exp⟩ :=
      exists_holomorphic_log_of_isSimplyConnected isOpen_ball
        (@SimplyConnectedSpace.ofContractible (ball z r) _
          (StarConvex.contractibleSpace (convex_ball z r (Metric.mem_ball_self hr))
            ⟨z, Metric.mem_ball_self hr⟩))
        hdh_diff hdh_ne
    have hω_eq : ∀ w ∈ ball z r,
        ω w = (1 / 2 : ℝ) * Real.log c + (L w).re - Real.log (1 + ‖h w‖ ^ 2) := by
      intro w hw
      have hwU := (hball_sub hw).1
      have hwne : f w ≠ ∞ := interior_subset (hball_sub hw).2
      have hform := (isSphericalDevMap_iff_meromorphicImmersion_and_formula hc hUo
        hω.continuousOn).mp hf |>.2 w hwU hwne
      change Real.exp (ω w) = Real.sqrt c * ‖deriv h w‖ / (1 + ‖h w‖ ^ 2) at hform
      have h1 := congrArg Real.log hform
      have hnum_pos : 0 < Real.sqrt c * ‖deriv h w‖ :=
        mul_pos (Real.sqrt_pos.mpr hc) (norm_pos_iff.mpr (hdh_ne w hw))
      have hden_pos : 0 < 1 + ‖h w‖ ^ 2 := by positivity
      rw [Real.log_exp, Real.log_div hnum_pos.ne' hden_pos.ne',
        Real.log_mul (Real.sqrt_pos.mpr hc).ne' (norm_pos_iff.mpr (hdh_ne w hw)).ne',
        Real.log_sqrt hc.le, ← hL_exp w hw, Complex.norm_exp, Real.log_exp] at h1
      linarith
    have hev_ω : ω =ᶠ[𝓝 z] fun w ↦
        (1 / 2 : ℝ) * Real.log c + (L w).re -
          ((fun y : ℂ ↦ Real.log (1 + ‖y‖ ^ 2)) ∘ h) w :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (Metric.mem_ball_self hr)) hω_eq
    have hlog_cd : ContDiffOn ℝ 2 (fun y : ℂ ↦ Real.log (1 + ‖y‖ ^ 2)) Set.univ := by
      have heq : (fun y : ℂ ↦ 1 + ‖y‖ ^ 2) = fun y : ℂ ↦ 1 + y.re ^ 2 + y.im ^ 2 := by
        ext y; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hpoly : ContDiff ℝ 2 (fun y : ℂ ↦ 1 + y.re ^ 2 + y.im ^ 2) :=
        (contDiff_const.add (Complex.reCLM.contDiff.pow 2)).add
          (Complex.imCLM.contDiff.pow 2)
      have hcomp := Real.contDiffOn_log.comp (hpoly.contDiffOn (s := Set.univ))
        (fun y _ ↦ (by positivity : 1 + y.re ^ 2 + y.im ^ 2 ≠ 0))
      have hfun_eq : (Real.log ∘ fun y : ℂ ↦ 1 + y.re ^ 2 + y.im ^ 2) =
          fun y : ℂ ↦ Real.log (1 + ‖y‖ ^ 2) := by
        ext y; simp only [Function.comp_apply, ← congrFun heq y]
      rwa [hfun_eq] at hcomp
    have hLre_cd : ContDiffAt ℝ 2 (fun w ↦ (L w).re) z :=
      Complex.reCLM.contDiff.contDiffAt.comp z
        ((AnalyticAt.contDiffAt (n := 2)
          (hL_diff.analyticAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))).restrict_scalars ℝ)
    have hh_cd : ContDiffAt ℝ 2 h z :=
      (AnalyticAt.contDiffAt (n := 2)
        (hh_diff.analyticAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))).restrict_scalars ℝ
    rw [Filter.EventuallyEq.realDerivZZbar_eq hev_ω,
      realDerivZZbar_sub (contDiffAt_const.add hLre_cd)
        ((hlog_cd.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ _))).comp z hh_cd),
      realDerivZZbar_add contDiffAt_const hLre_cd, realDerivZZbar_const, zero_add,
      realDerivZZbar_re_holo isOpen_ball hL_diff (Metric.mem_ball_self hr),
      realDerivZZbar_comp_holo isOpen_ball isOpen_univ hh_diff hlog_cd
        (Metric.mem_ball_self hr) (Set.mem_univ _),
      realDerivZZbar_log_one_add_norm_sq, zero_sub]
    have hmet_z := hf.2.1 z hz hne
    change TauCeti.RiemannSurface.roundSphereDensity (h z) * ‖deriv h z‖ ^ 2 =
      (4 / c) * Real.exp (2 * ω z) at hmet_z
    rw [TauCeti.RiemannSurface.roundSphereDensity_def] at hmet_z
    have hden_ne : (1 + ‖h z‖ ^ 2) ^ 2 ≠ 0 := by positivity
    have hval : 1 / (1 + ‖h z‖ ^ 2) ^ 2 * ‖deriv h z‖ ^ 2 = (1 / c) * Real.exp (2 * ω z) := by
      field_simp [hden_ne] at hmet_z ⊢; linarith
    rw [hval]
    have hexp_prod : Real.exp (-2 * ω z) * Real.exp (2 * ω z) = 1 := by
      rw [← Real.exp_add]; simp
    calc c * Real.exp (-2 * ω z) * -((1 / c) * Real.exp (2 * ω z))
        = -(c * (1 / c)) * (Real.exp (-2 * ω z) * Real.exp (2 * ω z)) := by ring
      _ = -1 * 1 := by rw [mul_one_div_cancel hc.ne', hexp_prod]
      _ = -1 := by ring
  intro z hz
  by_cases hne : g z = ∞
  · -- Transform `g` by `su2InvGL ∈ SU(2)` so `su2InvGL • g` is finite (`0`) at `z`.
    have hdev' := hdev.smul_su2 hUo TauCeti.RiemannSurface.isSU2_su2InvGL
    have hne' : TauCeti.RiemannSurface.su2InvGL • g z ≠ ∞ := by
      rw [hne, TauCeti.RiemannSurface.su2InvGL_smul_infty]
      exact OnePoint.coe_ne_infty 0
    exact hfinite hdev' hz hne'
  · exact hfinite hdev hz hne

/-- **Fact 4.4 (1) (`\label{Liouville}`, `\eqref{Eq:202507202002}`)**:
Let `ω` be `C²` on a simply connected open domain `𝒰 ⊆ ℂ`, and `c > 0`. Then
`c e^{-2ω} ω_{z\bar{z}} = -1` on `𝒰` if and only if there exists a meromorphic immersion
`g : ℂ → OnePoint ℂ` on `𝒰` satisfying `e^{ω(z)} = √c |g_z(z)| / (1 + |g(z)|²)` at all finite
points (equivalently `IsSphericalDevMap ((4 / c) * Real.exp (2 * ω ·)) g 𝒰`).
Moreover, when `𝒰` is connected, any two such developing maps `g₁, g₂` are related by
`g₂ z = A • g₁ z` for some `A ∈ SU(2)`. -/
theorem liouville_neg_classification {c : ℝ} (hc : 0 < c) {ω : ℂ → ℝ} {U : Set ℂ}
    (hUo : IsOpen U) (hUsc : IsSimplyConnected U) (hω : ContDiffOn ℝ 2 ω U) :
    ((∀ z ∈ U, c * Real.exp (-2 * ω z) * realDerivZZbar ω z = -1) ↔
      ∃ g : ℂ → OnePoint ℂ,
        IsMeromorphicImmersionOn g U ∧
          ∀ z ∈ U, g z ≠ ∞ →
            Real.exp (ω z) =
              Real.sqrt c * ‖deriv (OnePoint.affineChart ∘ g) z‖ /
                (1 + ‖OnePoint.affineChart (g z)‖ ^ 2)) ∧
    (IsPreconnected U → ∀ {g₁ g₂ : ℂ → OnePoint ℂ},
      TauCeti.RiemannSurface.IsSphericalDevMap (fun w ↦ (4 / c) * Real.exp (2 * ω w)) g₁ U →
      TauCeti.RiemannSurface.IsSphericalDevMap (fun w ↦ (4 / c) * Real.exp (2 * ω w)) g₂ U →
      ∃ A : GL (Fin 2) ℂ, TauCeti.RiemannSurface.IsSU2 A ∧ ∀ z ∈ U, g₂ z = A • g₁ z) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro hliouv
      obtain ⟨g, hdev⟩ : ∃ g : ℂ → OnePoint ℂ,
          TauCeti.RiemannSurface.IsSphericalDevMap (fun w ↦ (4 / c) * Real.exp (2 * ω w)) g U := by
        by_cases hU_univ : U = Set.univ
        · subst hU_univ
          exact exists_sphericalDevMap_of_liouville_neg_univ hc
            (contDiffOn_univ.mp hω) (fun z ↦ hliouv z (Set.mem_univ z))
        · exact exists_sphericalDevMap_of_liouville_neg_ne_univ hc hUo hUsc hU_univ hω hliouv
      exact ⟨g, (isSphericalDevMap_iff_meromorphicImmersion_and_formula hc hUo
        hω.continuousOn).mp hdev⟩
    · rintro ⟨g, hg⟩
      have hdev := (isSphericalDevMap_iff_meromorphicImmersion_and_formula hc hUo
        hω.continuousOn).mpr hg
      exact liouville_neg_of_sphericalDevMap hc hUo hω hdev
  · intro hUc g₁ g₂ hg₁ hg₂
    by_cases hUne : U.Nonempty
    · exact TauCeti.RiemannSurface.psu2_rigidity_onePoint hUo hUc hUne
        (fun z _ ↦ mul_pos (div_pos (by norm_num) hc) (Real.exp_pos _)) hg₁ hg₂
    · rw [Set.not_nonempty_iff_eq_empty] at hUne
      subst hUne
      exact ⟨1, TauCeti.RiemannSurface.isSU2_one, fun _ h ↦ False.elim h⟩

end LiouvilleNegative

end Papers.arxiv_2603_17727

