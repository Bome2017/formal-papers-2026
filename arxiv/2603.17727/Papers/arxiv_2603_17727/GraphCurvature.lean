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

public import Papers.arxiv_2603_17727.SurfaceGeometry

/-!
# Weingarten Equation, Gauss–Codazzi Equations, and Horosphere Graph Curvatures

Continuation of Section 2.4 of `arXiv:2603.17727v1`:

1. **Weingarten and Gauss equations**: the third Gauss–Weingarten equation
   `G_z = -H X_z - 2 Q e^{-2ω} X_{\bar{z}}` (`gaussWeingarten_G_Z`), the Gauss equation
   `2 ω_{z\bar{z}} = H e^{2ω}` (`gauss_equation`), and harmonicity of `ω` for ZMC surfaces
   (`realDerivZZbar_eq_zero_of_isZMCSurfaceOn`).
2. **Explicit horosphere graph formulas**: the lightlike Gauss map `graphGaussMap τ` of the
   horosphere graph `X(z) = Φ(z, τ(z))`, its first fundamental form (`\eqref{Eq:202601180922AM}`),
   Hopf differential `Q = -τ_{zz} / τ`, mean curvature `H = -2 τ² (ln τ)_{z\bar{z}}`, and Gaussian
   curvature identity `H² - K = 4 τ² |τ_{zz}|²` (`\eqref{Eq:202601180923AM}`).

## Main declarations

* `gaussWeingarten_G_Z`: Weingarten equation `G_z = -H X_z - 2 Q e^{-2ω} X_{\bar{z}}`.
* `gauss_equation`, `realDerivZZbar_eq_zero_of_isZMCSurfaceOn`: the Gauss equation and harmonicity
  of `ω` for ZMC surfaces.
* `graphGaussMap`, `isLightlikeGaussMapOn_graphGaussMap`: explicit lightlike Gauss map of a
  horosphere graph `X(z) = Φ(z, τ(z))`.
* `isConformalLightConeImmersionOn_horosphereGraph`: conformality and first fundamental form of a
  horosphere graph.
* `hopfDiff_horosphereGraph`, `meanCurvature_horosphereGraph`,
  `gaussianCurvature_horosphereGraph`: `Q`, `H`, and `H² - K` for horosphere graphs.

## Source correspondence

* `BernsteinTypeTheoremsInLightCone.tex` (`arXiv:2603.17727v1`),
  Section 2.4 (`\label{Sec.2}`):
  - `\eqref{Eq:202601281208PM}`: `gaussWeingarten_G_Z`, `gauss_equation`,
    `realDerivZZbar_eq_zero_of_isZMCSurfaceOn`.
  - `\eqref{Eq:202601180922AM}`: `isConformalLightConeImmersionOn_horosphereGraph`.
  - `\eqref{Eq:202601180923AM}`: `hopfDiff_horosphereGraph`, `meanCurvature_horosphereGraph`,
    `gaussianCurvature_horosphereGraph`.

-/

public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2603_17727

/-! ### 1. Weingarten and Gauss–Codazzi Equations -/

section WeingartenAndCodazzi

private lemma isHermitian_fderiv_of_isHermitian {X : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hH : ∀ w, (X w).IsHermitian) {z : ℂ} (hXd : DifferentiableAt ℝ X z) (v : ℂ) :
    (fderiv ℝ X z v).IsHermitian := by
  have hstar_eq : (fun w ↦ star (X w)) = X := funext fun w ↦ (hH w).eq
  have hcomp : HasFDerivAt (fun w ↦ star (X w))
      ((starL ℝ).toContinuousLinearMap.comp (fderiv ℝ X z)) z :=
    (starL ℝ).hasFDerivAt.comp z hXd.hasFDerivAt
  have hfd : fderiv ℝ (fun w ↦ star (X w)) z =
      (starL ℝ).toContinuousLinearMap.comp (fderiv ℝ X z) := hcomp.fderiv
  rw [hstar_eq] at hfd
  have hv := congrArg (fun L : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ ↦ L v) hfd
  exact Matrix.isHermitian_iff_isSelfAdjoint.mpr hv.symm

private lemma isHermitian_local_derivU {X : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hXd : DifferentiableOn ℝ X U) (hXH : ∀ w ∈ U, (X w).IsHermitian)
    {z : ℂ} (hz : z ∈ U) : (partialU X z).IsHermitian := by
  classical
  let X' : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦ if w ∈ U then X w else X z
  have hev : X' =ᶠ[𝓝 z] X :=
    Filter.Eventually.mono (hUo.mem_nhds hz) fun w hw ↦ ite_eq_left_iff.mpr fun h ↦ absurd hw h
  have hX'H : ∀ w, (X' w).IsHermitian := fun w ↦ by
    dsimp only [X']; split_ifs with hw
    · exact hXH w hw
    · exact hXH z hz
  have hX'd : DifferentiableAt ℝ X' z :=
    (hXd.differentiableAt (hUo.mem_nhds hz)).congr_of_eventuallyEq hev
  change ((fderiv ℝ X z) 1).IsHermitian
  rw [← hev.fderiv_eq (𝕜 := ℝ)]
  exact isHermitian_fderiv_of_isHermitian hX'H hX'd 1

private lemma isHermitian_local_derivV {X : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hXd : DifferentiableOn ℝ X U) (hXH : ∀ w ∈ U, (X w).IsHermitian)
    {z : ℂ} (hz : z ∈ U) : (partialV X z).IsHermitian := by
  classical
  let X' : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦ if w ∈ U then X w else X z
  have hev : X' =ᶠ[𝓝 z] X :=
    Filter.Eventually.mono (hUo.mem_nhds hz) fun w hw ↦ ite_eq_left_iff.mpr fun h ↦ absurd hw h
  have hX'H : ∀ w, (X' w).IsHermitian := fun w ↦ by
    dsimp only [X']; split_ifs with hw
    · exact hXH w hw
    · exact hXH z hz
  have hX'd : DifferentiableAt ℝ X' z :=
    (hXd.differentiableAt (hUo.mem_nhds hz)).congr_of_eventuallyEq hev
  change ((fderiv ℝ X z) Complex.I).IsHermitian
  rw [← hev.fderiv_eq (𝕜 := ℝ)]
  exact isHermitian_fderiv_of_isHermitian hX'H hX'd Complex.I

/-- Third Gauss–Weingarten equation: `G_z = -H X_z - 2 Q e^{-2ω} X_{\bar{z}}`
(`\eqref{Eq:202601281208PM}`). -/
theorem gaussWeingarten_G_Z {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    (hG : IsLightlikeGaussMapOn X G U) (hGcd : ContDiffOn ℝ 2 G U) {z : ℂ} (hz : z ∈ U) :
    derivZ G z = -(meanCurvature X G ω z : ℂ) • derivZ X z -
      (2 * hopfDiff X G z * ((Real.exp (-2 * ω z) : ℝ) : ℂ)) • derivZbar X z := by
  have hXd : DifferentiableAt ℝ X z :=
    (hX.2.1.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hz)
  have hGd : DifferentiableAt ℝ G z :=
    (hGcd.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hz)
  have hGz_G : hermInnerC (derivZ G z) (G z) = 0 := by
    have hev : (fun w ↦ hermInnerC (G w) (G w)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) :=
      Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦ by
        dsimp only
        rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG w hw).1).1
          (mem_lightConeNeg_iff.mp (hG w hw).1).1,
          (mem_lightConeNeg_iff.mp (hG w hw).1).2.1, Complex.ofReal_zero]
    have h1 := derivZ_hermInnerC hGd hGd
    rw [Filter.EventuallyEq.derivZ_eq hev, derivZ_const, hermInnerC_comm (G z) (derivZ G z)] at h1
    linear_combination -h1 / 2
  have hGz_X : hermInnerC (derivZ G z) (X z) = 0 := by
    have hev : (fun w ↦ hermInnerC (G w) (X w)) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) :=
      Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦ by
        dsimp only
        rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG w hw).1).1
          (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1, (hG w hw).2.2.2, Complex.ofReal_one]
    have h1 := derivZ_hermInnerC hGd hXd
    have hGXz : hermInnerC (G z) (derivZ X z) = 0 := by
      have huC : hermInnerC (G z) (partialU X z) = 0 := by
        rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG z hz).1).1
          (isHermitian_local_derivU hX.1 (hX.2.1.differentiableOn (by norm_num))
            (fun w hw ↦ (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1) hz),
          (hG z hz).2.1, Complex.ofReal_zero]
      have hvC : hermInnerC (G z) (partialV X z) = 0 := by
        rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG z hz).1).1
          (isHermitian_local_derivV hX.1 (hX.2.1.differentiableOn (by norm_num))
            (fun w hw ↦ (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1) hz),
          (hG z hz).2.2.1, Complex.ofReal_zero]
      rw [derivZ_eq_partialU_sub_partialV, hermInnerC_smul_right, hermInnerC_sub_right,
        hermInnerC_smul_right, huC, hvC]; ring
    rw [Filter.EventuallyEq.derivZ_eq hev, derivZ_const, hGXz, add_zero] at h1
    exact h1.symm
  have hGz_Xz : hermInnerC (derivZ G z) (derivZ X z) = -hopfDiff X G z := by
    have hev : (fun w ↦ hermInnerC (G w) (derivZ X w)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hX.1.mem_nhds hz] with w hw
      have huC : hermInnerC (G w) (partialU X w) = 0 := by
        rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG w hw).1).1
          (isHermitian_local_derivU hX.1 (hX.2.1.differentiableOn (by norm_num))
            (fun y hy ↦ (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1) hw),
          (hG w hw).2.1, Complex.ofReal_zero]
      have hvC : hermInnerC (G w) (partialV X w) = 0 := by
        rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG w hw).1).1
          (isHermitian_local_derivV hX.1 (hX.2.1.differentiableOn (by norm_num))
            (fun y hy ↦ (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1) hw),
          (hG w hw).2.2.1, Complex.ofReal_zero]
      rw [derivZ_eq_partialU_sub_partialV, hermInnerC_smul_right, hermInnerC_sub_right,
        hermInnerC_smul_right, huC, hvC]; ring
    have hDz_diff : DifferentiableAt ℝ (derivZ X) z := by
      have hXcd2 : ContDiffAt ℝ 2 X z :=
        (hX.2.1.contDiffAt (hX.1.mem_nhds hz)).of_le (by norm_num)
      have hf := (hXcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      exact (((hf.clm_apply (differentiableAt_const 1)).sub
        ((hf.clm_apply (differentiableAt_const Complex.I)).const_smul Complex.I)).const_smul
          (2 : ℂ)⁻¹).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun w ↦ derivZ_eq_fderiv X w)
    have h1 := derivZ_hermInnerC hGd hDz_diff
    rw [Filter.EventuallyEq.derivZ_eq hev, derivZ_const, ← derivZZ_def, ← hopfDiff_def] at h1
    linear_combination -h1
  have hGz_Xzb : hermInnerC (derivZ G z) (derivZbar X z) =
      -((meanCurvature X G ω z / 2 * Real.exp (2 * ω z) : ℝ) : ℂ) := by
    have hev : (fun w ↦ hermInnerC (G w) (derivZbar X w)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hX.1.mem_nhds hz] with w hw
      have huC : hermInnerC (G w) (partialU X w) = 0 := by
        rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG w hw).1).1
          (isHermitian_local_derivU hX.1 (hX.2.1.differentiableOn (by norm_num))
            (fun y hy ↦ (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1) hw),
          (hG w hw).2.1, Complex.ofReal_zero]
      have hvC : hermInnerC (G w) (partialV X w) = 0 := by
        rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG w hw).1).1
          (isHermitian_local_derivV hX.1 (hX.2.1.differentiableOn (by norm_num))
            (fun y hy ↦ (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1) hw),
          (hG w hw).2.2.1, Complex.ofReal_zero]
      rw [derivZbar_eq_partialU_add_partialV, hermInnerC_smul_right, hermInnerC_add_right,
        hermInnerC_smul_right, huC, hvC]; ring
    have hXcd2 : ContDiffAt ℝ 2 X z :=
      (hX.2.1.contDiffAt (hX.1.mem_nhds hz)).of_le (by norm_num)
    have hDzb_diff : DifferentiableAt ℝ (derivZbar X) z := by
      have hf := (hXcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      exact (((hf.clm_apply (differentiableAt_const 1)).add
        ((hf.clm_apply (differentiableAt_const Complex.I)).const_smul Complex.I)).const_smul
          (2 : ℂ)⁻¹).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun w ↦ derivZbar_eq_fderiv X w)
    have h1 := derivZ_hermInnerC hGd hDzb_diff
    rw [Filter.EventuallyEq.derivZ_eq hev, derivZ_const, derivZ_derivZbar_comm hXcd2,
      gaussWeingarten_ZZbar hX hG hz, hermInnerC_sub_right, hermInnerC_smul_right,
      hermInnerC_smul_right] at h1
    have hGX : hermInnerC (G z) (X z) = 1 := by
      rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG z hz).1).1
        (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1, (hG z hz).2.2.2, Complex.ofReal_one]
    have hGG : hermInnerC (G z) (G z) = 0 := by
      rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG z hz).1).1
        (mem_lightConeNeg_iff.mp (hG z hz).1).1,
        (mem_lightConeNeg_iff.mp (hG z hz).1).2.1, Complex.ofReal_zero]
    rw [hGX, hGG] at h1
    linear_combination -h1
  have hexp_cancel : ((Real.exp (-2 * ω z) : ℝ) : ℂ) * ((Real.exp (2 * ω z) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show -2 * ω z + 2 * ω z = 0 by ring,
      Real.exp_zero, Complex.ofReal_one]
  have hexp := hermInnerC_frame_expansion hX hG hz (derivZ G z)
  rw [hGz_G, hGz_X, hGz_Xzb, hGz_Xz] at hexp
  rw [hexp, zero_smul, zero_smul, zero_add, zero_add, sub_eq_add_neg, ← neg_smul]
  congr 1
  · congr 1
    calc 2 * ((Real.exp (-2 * ω z) : ℝ) : ℂ) *
          -(((meanCurvature X G ω z / 2 * Real.exp (2 * ω z) : ℝ) : ℂ))
        = -(meanCurvature X G ω z : ℂ) *
            (((Real.exp (-2 * ω z) : ℝ) : ℂ) * ((Real.exp (2 * ω z) : ℝ) : ℂ)) := by
          rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
      _ = -(meanCurvature X G ω z : ℂ) := by rw [hexp_cancel, mul_one]
  · congr 1; ring

/-- Gauss equation: `2 ω_{z\bar{z}} = H e^{2ω}`. -/
theorem gauss_equation {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    (hG : IsLightlikeGaussMapOn X G U) {z : ℂ} (hz : z ∈ U) :
    2 * realDerivZZbar ω z = meanCurvature X G ω z * Real.exp (2 * ω z) := by
  have hXcd3 : ContDiffAt ℝ 3 X z := hX.2.1.contDiffAt (hX.1.mem_nhds hz)
  have hXcd2 : ContDiffAt ℝ 2 X z := hXcd3.of_le (by norm_num)
  have hωcd2 : ContDiffAt ℝ 2 ω z := hX.2.2.1.contDiffAt (hX.1.mem_nhds hz)
  -- Differentiate `⟨X_z, X_{\bar{z}}⟩ = e^{2ω}/2` with `∂_z` then `∂_{\bar{z}}`.
  have hev2 : (fun w ↦ hermInnerC (derivZZ X w) (derivZbar X w)) =ᶠ[𝓝 z]
      fun w ↦ realDerivZ ω w * ((Real.exp (2 * ω w) : ℝ) : ℂ) := by
    filter_upwards [hX.1.mem_nhds hz] with w hw
    have hev1w : (fun y ↦ hermInnerC (derivZ X y) (derivZbar X y)) =ᶠ[𝓝 w]
        fun y ↦ ((Real.exp (2 * ω y) : ℝ) : ℂ) / 2 :=
      Filter.Eventually.mono (hX.1.mem_nhds hw) fun y hy ↦ (hermInnerC_derivZ_laws hX hy).2
    have hXcd2w : ContDiffAt ℝ 2 X w :=
      (hX.2.1.contDiffAt (hX.1.mem_nhds hw)).of_le (by norm_num)
    have hDz_w : DifferentiableAt ℝ (derivZ X) w := by
      have hf := (hXcd2w.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      exact (((hf.clm_apply (differentiableAt_const 1)).sub
        ((hf.clm_apply (differentiableAt_const Complex.I)).const_smul Complex.I)).const_smul
          (2 : ℂ)⁻¹).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y ↦ derivZ_eq_fderiv X y)
    have hDzb_w : DifferentiableAt ℝ (derivZbar X) w := by
      have hf := (hXcd2w.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      exact (((hf.clm_apply (differentiableAt_const 1)).add
        ((hf.clm_apply (differentiableAt_const Complex.I)).const_smul Complex.I)).const_smul
          (2 : ℂ)⁻¹).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y ↦ derivZbar_eq_fderiv X y)
    have hωdw : DifferentiableAt ℝ ω w :=
      (hX.2.2.1.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hw)
    have h1 := derivZ_hermInnerC hDz_w hDzb_w
    have hrhs : derivZ (fun y ↦ ((Real.exp (2 * ω y) : ℝ) : ℂ) / 2) w =
        realDerivZ ω w * ((Real.exp (2 * ω w) : ℝ) : ℂ) := by
      have hdiv : (fun y ↦ ((Real.exp (2 * ω y) : ℝ) : ℂ) / 2) =
          fun y ↦ (1 / 2 : ℂ) * ((Real.exp (2 * ω y) : ℝ) : ℂ) := funext fun _ ↦ by ring
      have hexp_d : DifferentiableAt ℝ (fun y ↦ ((Real.exp (2 * ω y) : ℝ) : ℂ)) w :=
        (Complex.differentiable_exp.differentiableAt.comp w
          (ofRealCLM.differentiableAt.comp w (hωdw.const_mul 2))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y ↦ Complex.ofReal_exp (2 * ω y))
      rw [hdiv, derivZ_mul (differentiableAt_const _) hexp_d, derivZ_const, zero_mul, zero_add,
        ← realDerivZ_def, realDerivZ_exp (hωdw.const_mul 2), realDerivZ_const_mul]; push_cast; ring
    have hXzzb_Xz : hermInnerC (derivZZbar X w) (derivZ X w) = 0 := by
      have hev0 : (fun y ↦ hermInnerC (derivZ X y) (derivZ X y)) =ᶠ[𝓝 w] fun _ ↦ (0 : ℂ) :=
        Filter.Eventually.mono (hX.1.mem_nhds hw) fun y hy ↦ (hermInnerC_derivZ_laws hX hy).1
      have h0 := derivZbar_hermInnerC hDz_w hDz_w
      rw [Filter.EventuallyEq.derivZbar_eq hev0, derivZbar_const, ← derivZZbar_def,
        hermInnerC_comm (derivZ X w) (derivZZbar X w)] at h0
      linear_combination -h0 / 2
    rw [Filter.EventuallyEq.derivZ_eq hev1w, hrhs, derivZ_derivZbar_comm hXcd2w,
      hermInnerC_comm (derivZ X w) (derivZZbar X w), hXzzb_Xz, add_zero] at h1
    exact h1.symm
  -- Differentiate `hev2` with `∂_{\bar{z}}` and compare real parts.
  have hDzz_diff : DifferentiableAt ℝ (derivZZ X) z := by
    have hDz_cd2 : ContDiffAt ℝ 2 (derivZ X) z := by
      have h1 : ContDiffAt ℝ 2 (fun w ↦ (2 : ℂ)⁻¹ • (fderiv ℝ X w 1 -
          Complex.I • fderiv ℝ X w Complex.I)) z := by
        have hf := hXcd3.fderiv_right (m := 2) (by norm_num)
        exact ((hf.clm_apply (contDiffAt_const)).sub
          ((hf.clm_apply (contDiffAt_const)).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ derivZ_eq_fderiv X w)
    have hf := (hDz_cd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact (((hf.clm_apply (differentiableAt_const 1)).sub
      ((hf.clm_apply (differentiableAt_const Complex.I)).const_smul Complex.I)).const_smul
        (2 : ℂ)⁻¹).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w ↦ derivZ_eq_fderiv _ w)
  have hDzb_diff : DifferentiableAt ℝ (derivZbar X) z := by
    have hf := (hXcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact (((hf.clm_apply (differentiableAt_const 1)).add
      ((hf.clm_apply (differentiableAt_const Complex.I)).const_smul Complex.I)).const_smul
        (2 : ℂ)⁻¹).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w ↦ derivZbar_eq_fderiv X w)
  have hDz_cd1 : ContDiffAt ℝ 1 (realDerivZ ω) z := by
    have h1 : ContDiffAt ℝ 1 (fun w ↦ ((fderiv ℝ ω w 1 : ℂ) -
        Complex.I * (fderiv ℝ ω w Complex.I : ℂ)) / 2) z := by
      have hf := hωcd2.fderiv_right (m := 1) (by norm_num)
      exact ((ofRealCLM.contDiff.contDiffAt.comp z (hf.clm_apply contDiffAt_const)).sub
        (contDiffAt_const.mul
          (ofRealCLM.contDiff.contDiffAt.comp z (hf.clm_apply contDiffAt_const)))).div_const 2
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ realDerivZ_eq_fderiv ω w)
  have hlhs := derivZbar_hermInnerC hDzz_diff hDzb_diff
  have hrhs := derivZbar_mul (hDz_cd1.differentiableAt (by norm_num))
    (ofRealCLM.differentiableAt.comp z
      ((Real.hasDerivAt_exp (2 * ω z)).differentiableAt.comp z
        ((hωcd2.differentiableAt (by norm_num)).const_mul 2)))
  rw [Filter.EventuallyEq.derivZbar_eq hev2] at hlhs
  change derivZbar (fun w ↦ realDerivZ ω w * (⇑ofRealCLM ∘ Real.exp ∘ fun y ↦ 2 * ω y) w) z = _
    at hlhs
  rw [hrhs] at hlhs
  -- Evaluate `derivZZbar X z` via `gaussWeingarten_ZZbar` and `derivZbar (derivZZ X) z`.
  have hcomm3 : derivZbar (derivZZ X) z = derivZ (derivZZbar X) z := by
    have hDz_cd2 : ContDiffAt ℝ 2 (derivZ X) z := by
      have h1 : ContDiffAt ℝ 2 (fun w ↦ (2 : ℂ)⁻¹ • (fderiv ℝ X w 1 -
          Complex.I • fderiv ℝ X w Complex.I)) z := by
        have hf := hXcd3.fderiv_right (m := 2) (by norm_num)
        exact ((hf.clm_apply (contDiffAt_const)).sub
          ((hf.clm_apply (contDiffAt_const)).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ derivZ_eq_fderiv X w)
    exact (derivZ_derivZbar_comm hDz_cd2).symm
  -- Use `⟨X_{z\bar{z}}, X_{\bar{z}}⟩ = 0` to differentiate `⟨X_{z\bar{z}}, X_{\bar{z}}⟩ = 0`
  -- with respect to `∂_z`.
  have hXzzb_Xzb_eq : hermInnerC (derivZ (derivZZbar X) z) (derivZbar X z) +
      hermInnerC (derivZZbar X z) (derivZ (derivZbar X) z) = 0 := by
    have hev0 : (fun w ↦ hermInnerC (derivZZbar X w) (derivZbar X w)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hX.1.mem_nhds hz] with w hw
      have h1 := gaussWeingarten_ZZbar hX hG hw
      rw [h1, hermInnerC_sub_left, hermInnerC_smul_left, hermInnerC_smul_left]
      have hXXzb : hermInnerC (X w) (derivZbar X w) = 0 := by
        have hXcd2w : ContDiffAt ℝ 2 X w :=
          (hX.2.1.contDiffAt (hX.1.mem_nhds hw)).of_le (by norm_num)
        have hXdw := hXcd2w.differentiableAt (by norm_num)
        have hevX : (fun y ↦ hermInnerC (X y) (X y)) =ᶠ[𝓝 w] fun _ ↦ (0 : ℂ) := by
          rw [Filter.EventuallyEq]
          filter_upwards [hX.1.mem_nhds hw] with y hy
          rw [hermInnerC_of_isHermitian (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1
            (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1,
            (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).2.1, Complex.ofReal_zero]
        have h0 := derivZbar_hermInnerC hXdw hXdw
        rw [Filter.EventuallyEq.derivZbar_eq hevX, derivZbar_const,
          hermInnerC_comm (X w) (derivZbar X w)] at h0
        rw [hermInnerC_comm (X w) (derivZbar X w)]
        linear_combination -h0 / 2
      have hGXzb : hermInnerC (G w) (derivZbar X w) = 0 := by
        have huC : hermInnerC (G w) (partialU X w) = 0 := by
          rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG w hw).1).1
            (isHermitian_local_derivU hX.1 (hX.2.1.differentiableOn (by norm_num))
              (fun y hy ↦ (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1) hw),
            (hG w hw).2.1, Complex.ofReal_zero]
        have hvC : hermInnerC (G w) (partialV X w) = 0 := by
          rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG w hw).1).1
            (isHermitian_local_derivV hX.1 (hX.2.1.differentiableOn (by norm_num))
              (fun y hy ↦ (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1) hw),
            (hG w hw).2.2.1, Complex.ofReal_zero]
        rw [derivZbar_eq_partialU_add_partialV, hermInnerC_smul_right, hermInnerC_add_right,
          hermInnerC_smul_right, huC, hvC]; ring
      rw [hXXzb, hGXzb]; ring
    have hDzzb_diff : DifferentiableAt ℝ (derivZZbar X) z := by
      have hDz_cd2 : ContDiffAt ℝ 2 (derivZ X) z := by
        have h1 : ContDiffAt ℝ 2 (fun w ↦ (2 : ℂ)⁻¹ • (fderiv ℝ X w 1 -
            Complex.I • fderiv ℝ X w Complex.I)) z := by
          have hf := hXcd3.fderiv_right (m := 2) (by norm_num)
          exact ((hf.clm_apply (contDiffAt_const)).sub
            ((hf.clm_apply (contDiffAt_const)).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
        exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ derivZ_eq_fderiv X w)
      have hf := (hDz_cd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      exact (((hf.clm_apply (differentiableAt_const 1)).add
        ((hf.clm_apply (differentiableAt_const Complex.I)).const_smul Complex.I)).const_smul
          (2 : ℂ)⁻¹).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun w ↦ derivZbar_eq_fderiv _ w)
    have h0 := derivZ_hermInnerC hDzzb_diff hDzb_diff
    rw [Filter.EventuallyEq.derivZ_eq hev0, derivZ_const] at h0
    exact h0.symm
  rw [hcomm3] at hlhs
  have hXX : hermInnerC (X z) (X z) = 0 := by
    rw [hermInnerC_of_isHermitian (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1
      (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1,
      (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).2.1, Complex.ofReal_zero]
  have hGG : hermInnerC (G z) (G z) = 0 := by
    rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG z hz).1).1
      (mem_lightConeNeg_iff.mp (hG z hz).1).1,
      (mem_lightConeNeg_iff.mp (hG z hz).1).2.1, Complex.ofReal_zero]
  have hXG : hermInnerC (X z) (G z) = 1 := by
    rw [hermInnerC_of_isHermitian (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1
      (mem_lightConeNeg_iff.mp (hG z hz).1).1, hermInner_comm,
      (hG z hz).2.2.2, Complex.ofReal_one]
  have hXzX : hermInnerC (derivZ X z) (X z) = 0 := by
    have hXdw := hXcd2.differentiableAt (by norm_num)
    have hevX : (fun y ↦ hermInnerC (X y) (X y)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      rw [Filter.EventuallyEq]
      filter_upwards [hX.1.mem_nhds hz] with y hy
      rw [hermInnerC_of_isHermitian (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1
        (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1,
        (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).2.1, Complex.ofReal_zero]
    have h0 := derivZ_hermInnerC hXdw hXdw
    rw [Filter.EventuallyEq.derivZ_eq hevX, derivZ_const,
      hermInnerC_comm (X z) (derivZ X z)] at h0
    linear_combination -h0 / 2
  have hXzbX : hermInnerC (derivZbar X z) (X z) = 0 := by
    have hXdw := hXcd2.differentiableAt (by norm_num)
    have hevX : (fun y ↦ hermInnerC (X y) (X y)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      rw [Filter.EventuallyEq]
      filter_upwards [hX.1.mem_nhds hz] with y hy
      rw [hermInnerC_of_isHermitian (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1
        (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1,
        (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).2.1, Complex.ofReal_zero]
    have h0 := derivZbar_hermInnerC hXdw hXdw
    rw [Filter.EventuallyEq.derivZbar_eq hevX, derivZbar_const,
      hermInnerC_comm (X z) (derivZbar X z)] at h0
    linear_combination -h0 / 2
  -- First term on RHS of `hlhs`: `⟨X_{z\bar{z}z}, X_{\bar{z}}⟩ = (H / 2) e^{4ω}`.
  have hterm1 : hermInnerC (derivZ (derivZZbar X) z) (derivZbar X z) =
      ((Real.exp (2 * ω z) : ℝ) : ℂ) *
        ((meanCurvature X G ω z / 2 * Real.exp (2 * ω z) : ℝ) : ℂ) := by
    have h2 := gaussWeingarten_ZZbar hX hG hz
    have hself : hermInnerC (derivZZbar X z) (derivZZbar X z) =
        -((Real.exp (2 * ω z) : ℝ) : ℂ) *
          ((meanCurvature X G ω z / 2 * Real.exp (2 * ω z) : ℝ) : ℂ) := by
      rw [h2, hermInnerC_sub_left, hermInnerC_sub_right, hermInnerC_sub_right,
        hermInnerC_smul_left, hermInnerC_smul_left, hermInnerC_smul_left, hermInnerC_smul_left,
        hermInnerC_smul_right, hermInnerC_smul_right, hermInnerC_smul_right, hermInnerC_smul_right,
        hermInnerC_comm (G z) (X z), hXX, hGG, hXG]
      push_cast; ring
    have hswap : hermInnerC (derivZ (derivZZbar X) z) (derivZbar X z) =
        -hermInnerC (derivZZbar X z) (derivZZbar X z) := by
      have h3 := hXzzb_Xzb_eq
      rw [derivZ_derivZbar_comm hXcd2,
        hermInnerC_comm (derivZZbar X z) (derivZZbar X z)] at h3
      linear_combination h3
    rw [hswap, hself]; ring
  -- Second term on RHS of `hlhs`: `⟨X_{zz}, X_{\bar{z}\bar{z}}⟩ = 2 |ω_z|² e^{2ω}`.
  have hterm2 : hermInnerC (derivZZ X z) (derivZbar (derivZbar X) z) =
      ((Real.exp (2 * ω z) : ℝ) : ℂ) * (2 * ((‖realDerivZ ω z‖ ^ 2 : ℝ) : ℂ)) := by
    have hconj_dz : ∀ w ∈ U, (derivZ X w).conjTranspose = derivZbar X w := by
      intro w hw
      have huH := isHermitian_local_derivU hX.1 (hX.2.1.differentiableOn (by norm_num))
        (fun y hy ↦ (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1) hw
      have hvH := isHermitian_local_derivV hX.1 (hX.2.1.differentiableOn (by norm_num))
        (fun y hy ↦ (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1) hw
      rw [derivZ_eq_partialU_sub_partialV, derivZbar_eq_partialU_add_partialV]
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        smul_eq_mul, star_mul, star_sub, huH.apply i j, hvH.apply i j, Complex.star_def,
        Complex.conj_I, map_inv₀, map_ofNat]
      ring
    have hev_conj : derivZbar X =ᶠ[𝓝 z] fun w ↦ (derivZ X w).conjTranspose := by
      rw [Filter.EventuallyEq]
      filter_upwards [hX.1.mem_nhds hz] with w hw
      exact (hconj_dz w hw).symm
    have hDz_diff : DifferentiableAt ℝ (derivZ X) z := by
      have h1 : DifferentiableAt ℝ (fun w ↦ (2 : ℂ)⁻¹ • (fderiv ℝ X w 1 -
          Complex.I • fderiv ℝ X w Complex.I)) z := by
        have hf := (hXcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        exact ((hf.clm_apply (differentiableAt_const 1)).sub
          ((hf.clm_apply (differentiableAt_const Complex.I)).const_smul Complex.I)).const_smul
          (2 : ℂ)⁻¹
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ derivZ_eq_fderiv X w)
    let conjLM : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
      { toFun := Matrix.conjTranspose
        map_add' := Matrix.conjTranspose_add
        map_smul' := fun r M ↦ by ext i j; simp [Complex.real_smul] }
    have hconj_clm : HasFDerivAt (fun w ↦ (derivZ X w).conjTranspose)
        (conjLM.toContinuousLinearMap.comp (fderiv ℝ (derivZ X) z)) z :=
      conjLM.toContinuousLinearMap.hasFDerivAt.comp z hDz_diff.hasFDerivAt
    have hdzz_conj : derivZbar (derivZbar X) z = (derivZZ X z).conjTranspose := by
      rw [Filter.EventuallyEq.derivZbar_eq hev_conj, derivZbar_eq_fderiv,
        derivZZ_def, derivZ_eq_fderiv]
      have hLHS :
          fderiv ℝ (fun w ↦ (derivZ X w).conjTranspose) z 1 +
            Complex.I • fderiv ℝ (fun w ↦ (derivZ X w).conjTranspose) z Complex.I =
          (conjLM.toContinuousLinearMap.comp (fderiv ℝ (derivZ X) z)) 1 +
            Complex.I • (conjLM.toContinuousLinearMap.comp (fderiv ℝ (derivZ X) z)) Complex.I := by
        refine congrArg₂ (· + Complex.I • ·) ?_ ?_
        · exact congrArg (fun L ↦ L 1) hconj_clm.fderiv
        · exact congrArg (fun L ↦ L Complex.I) hconj_clm.fderiv
      trans (2 : ℂ)⁻¹ •
        ((conjLM.toContinuousLinearMap.comp (fderiv ℝ (derivZ X) z)) 1 +
          Complex.I • (conjLM.toContinuousLinearMap.comp (fderiv ℝ (derivZ X) z)) Complex.I)
      · exact congrArg ((2 : ℂ)⁻¹ • ·) hLHS
      ext i j
      simp only [conjLM, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
        smul_eq_mul, star_mul, star_sub, Complex.star_def, Complex.conj_I, map_inv₀, map_ofNat]
      set a := (fderiv ℝ (derivZ X) z) 1 j i
      set b := (fderiv ℝ (derivZ X) z) Complex.I j i
      change (2 : ℂ)⁻¹ * ((starRingEnd ℂ) a + Complex.I * (starRingEnd ℂ) b) =
        ((starRingEnd ℂ) a - (starRingEnd ℂ) b * -Complex.I) * (2 : ℂ)⁻¹
      ring
    have h1 := gaussWeingarten_ZZ hX hG hz
    have h1_conj : derivZbar (derivZbar X) z =
        (2 * star (realDerivZ ω z)) • derivZbar X z + star (hopfDiff X G z) • X z := by
      rw [hdzz_conj, h1]
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        star_add, star_mul, star_ofNat, (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1.apply i j]
      rw [← hconj_dz z hz]
      simp only [Matrix.conjTranspose_apply]
      ring
    have hXz_Xzb := (hermInnerC_derivZ_laws hX hz).2
    have hnorm_sq : realDerivZ ω z * star (realDerivZ ω z) = ((‖realDerivZ ω z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h1_conj, hermInnerC_add_left, hermInnerC_add_right, hermInnerC_add_right,
      hermInnerC_smul_left, hermInnerC_smul_right,
      hermInnerC_smul_left, hermInnerC_smul_right, hermInnerC_smul_left, hermInnerC_smul_right,
      hermInnerC_smul_left, hermInnerC_smul_right, hXzX, hermInnerC_comm (X z) (derivZbar X z),
      hXzbX, hXX, hXz_Xzb, ← hnorm_sq]
    ring
  have hexp_der : derivZbar (fun w ↦ ((Real.exp (2 * ω w) : ℝ) : ℂ)) z =
      ((Real.exp (2 * ω z) : ℝ) : ℂ) * (2 * star (realDerivZ ω z)) := by
    have hωd : DifferentiableAt ℝ ω z := hωcd2.differentiableAt (by norm_num)
    have h1 := HasDerivAt.comp_hasFDerivAt z (Real.hasDerivAt_exp (2 * ω z))
      ((hωd.hasFDerivAt).const_mul 2)
    have hcomp := ofRealCLM.hasFDerivAt.comp z h1
    rw [derivZbar_eq_fderiv, realDerivZ_eq_fderiv]
    have hLHS :
        fderiv ℝ (fun w ↦ ((Real.exp (2 * ω w) : ℝ) : ℂ)) z 1 +
          Complex.I • fderiv ℝ (fun w ↦ ((Real.exp (2 * ω w) : ℝ) : ℂ)) z Complex.I =
        (ofRealCLM.comp (Real.exp (2 * ω z) • ((2 : ℝ) • fderiv ℝ ω z))) 1 +
          Complex.I •
            (ofRealCLM.comp (Real.exp (2 * ω z) • ((2 : ℝ) • fderiv ℝ ω z))) Complex.I := by
      refine congrArg₂ (· + Complex.I • ·) ?_ ?_
      · exact congrArg (fun L ↦ L 1) hcomp.fderiv
      · exact congrArg (fun L ↦ L Complex.I) hcomp.fderiv
    trans (2 : ℂ)⁻¹ •
      ((ofRealCLM.comp (Real.exp (2 * ω z) • ((2 : ℝ) • fderiv ℝ ω z))) 1 +
        Complex.I •
          (ofRealCLM.comp (Real.exp (2 * ω z) • ((2 : ℝ) • fderiv ℝ ω z))) Complex.I)
    · exact congrArg ((2 : ℂ)⁻¹ • ·) hLHS
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply,
      smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.star_def, map_mul, map_sub, map_div₀, map_ofNat,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  have hnorm_sq : realDerivZ ω z * star (realDerivZ ω z) = ((‖realDerivZ ω z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change derivZZbar (fun w ↦ (ω w : ℂ)) z * ((Real.exp (2 * ω z) : ℝ) : ℂ) +
    realDerivZ ω z * derivZbar (fun w ↦ ((Real.exp (2 * ω w) : ℝ) : ℂ)) z = _ at hlhs
  rw [derivZZbar_ofReal hωcd2, hexp_der, hterm1, hterm2] at hlhs
  have heqC : ((Real.exp (2 * ω z) : ℝ) : ℂ) * ((realDerivZZbar ω z : ℂ) +
      2 * ((‖realDerivZ ω z‖ ^ 2 : ℝ) : ℂ)) =
      ((Real.exp (2 * ω z) : ℝ) : ℂ) *
        (((meanCurvature X G ω z / 2 * Real.exp (2 * ω z) : ℝ) : ℂ) +
          2 * ((‖realDerivZ ω z‖ ^ 2 : ℝ) : ℂ)) := by
    have hmul_lhs : (realDerivZZbar ω z : ℂ) * ((Real.exp (2 * ω z) : ℝ) : ℂ) +
        realDerivZ ω z * (((Real.exp (2 * ω z) : ℝ) : ℂ) * (2 * star (realDerivZ ω z))) =
        ((Real.exp (2 * ω z) : ℝ) : ℂ) * ((realDerivZZbar ω z : ℂ) +
          2 * ((‖realDerivZ ω z‖ ^ 2 : ℝ) : ℂ)) := by
      calc (realDerivZZbar ω z : ℂ) * ((Real.exp (2 * ω z) : ℝ) : ℂ) +
            realDerivZ ω z * (((Real.exp (2 * ω z) : ℝ) : ℂ) * (2 * star (realDerivZ ω z)))
          = ((Real.exp (2 * ω z) : ℝ) : ℂ) * ((realDerivZZbar ω z : ℂ) +
              2 * (realDerivZ ω z * star (realDerivZ ω z))) := by ring
        _ = _ := by rw [hnorm_sq]
    rw [← hmul_lhs, hlhs]
    ring
  have hexp_ne : ((Real.exp (2 * ω z) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hcancel := mul_left_cancel₀ hexp_ne heqC
  have hre := congrArg Complex.re hcancel
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hre
  linarith

/-- For a ZMC conformal surface (`H ≡ 0`), `ω` is harmonic (`realDerivZZbar ω z = 0`). -/
theorem realDerivZZbar_eq_zero_of_isZMCSurfaceOn {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    (hG : IsLightlikeGaussMapOn X G U) (hZMC : IsZMCSurfaceOn X G ω U) {z : ℂ} (hz : z ∈ U) :
    realDerivZZbar ω z = 0 := by
  have hg := gauss_equation hX hG hz
  rw [hZMC z hz, zero_mul] at hg
  linarith

end WeingartenAndCodazzi

/-! ### 2. Explicit Curvature Formulas for Horosphere Graphs -/

section HorosphereGraphCurvature

/-- Explicit lightlike Gauss map `G(z)` of the horosphere graph `X(z) = Φ(z, τ(z))`. -/
@[expose] def graphGaussMap (τ : ℂ → ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c : ℝ := -2 * ‖realDerivZ τ z‖ ^ 2 / τ z
  let b : ℂ := 2 * realDerivZbar τ z + (c : ℂ) * z
  let a : ℝ := -2 * τ z + c * ‖z‖ ^ 2 + 4 * (realDerivZ τ z * z).re
  Matrix.of ![![(a : ℂ), b], ![star b, (c : ℂ)]]
@[simp, grind =] lemma graphGaussMap_zero_zero (τ : ℂ → ℝ) (z : ℂ) :
    graphGaussMap τ z 0 0 =
      ((-2 * τ z + (-2 * ‖realDerivZ τ z‖ ^ 2 / τ z) * ‖z‖ ^ 2 +
        4 * (realDerivZ τ z * z).re : ℝ) : ℂ) := by rfl
@[simp, grind =] lemma graphGaussMap_zero_one (τ : ℂ → ℝ) (z : ℂ) :
    graphGaussMap τ z 0 1 =
      2 * realDerivZbar τ z + ((-2 * ‖realDerivZ τ z‖ ^ 2 / τ z : ℝ) : ℂ) * z := by rfl
@[simp, grind =] lemma graphGaussMap_one_zero (τ : ℂ → ℝ) (z : ℂ) :
    graphGaussMap τ z 1 0 =
      star (2 * realDerivZbar τ z + ((-2 * ‖realDerivZ τ z‖ ^ 2 / τ z : ℝ) : ℂ) * z) := by rfl
@[simp, grind =] lemma graphGaussMap_one_one (τ : ℂ → ℝ) (z : ℂ) :
    graphGaussMap τ z 1 1 = ((-2 * ‖realDerivZ τ z‖ ^ 2 / τ z : ℝ) : ℂ) := by rfl

private lemma isHermitian_graphGaussMap (τ : ℂ → ℝ) (z : ℂ) :
    (graphGaussMap τ z).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [graphGaussMap]

private lemma hermInner_graphGaussMap_self {τ : ℂ → ℝ} {z : ℂ} (hτ : τ z ≠ 0) :
    hermInner (graphGaussMap τ z) (graphGaussMap τ z) = 0 := by
  rw [hermInner_def, hermInnerC_self, Matrix.det_fin_two]
  dsimp only [graphGaussMap, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  set c : ℝ := -2 * ‖realDerivZ τ z‖ ^ 2 / τ z
  set b : ℂ := 2 * realDerivZbar τ z + (c : ℂ) * z
  set a : ℝ := -2 * τ z + c * ‖z‖ ^ 2 + 4 * (realDerivZ τ z * z).re
  have hb_sq : (b * star b).re = 4 * ‖realDerivZ τ z‖ ^ 2 + 4 * c * (realDerivZ τ z * z).re +
      c ^ 2 * ‖z‖ ^ 2 := by
    have h1 : b * star b = ((Complex.normSq b : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    rw [h1, Complex.ofReal_re, Complex.normSq_apply]
    dsimp only [b]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, realDerivZbar_eq_star,
      Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, add_zero,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [Complex.neg_re, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re, hb_sq]
  dsimp only [a, c]; field_simp [hτ]; ring

private lemma differentiableAt_halfSpaceBase (z : ℂ) : DifferentiableAt ℝ halfSpaceBase z := by
  change DifferentiableAt ℝ (fun w i j ↦ halfSpaceBase w i j) z
  rw [differentiableAt_pi]; intro i; rw [differentiableAt_pi]; intro j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hnorm_sq : (fun w : ℂ ↦ halfSpaceBase w 0 0) =
        fun w ↦ ((w.re ^ 2 + w.im ^ 2 : ℝ) : ℂ) := by
      ext w; rw [halfSpaceBase_zero_zero, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    rw [hnorm_sq]
    exact ofRealCLM.differentiableAt.comp z
      ((Complex.reCLM.differentiableAt.pow 2).add (Complex.imCLM.differentiableAt.pow 2))
  · simp [halfSpaceBase_zero_one]
  · have hconj_eq : (fun w : ℂ ↦ halfSpaceBase w 1 0) = fun w ↦ conjCLE w := by
      ext w; simp [halfSpaceBase_one_zero]
    rw [hconj_eq]; exact conjCLE.differentiableAt
  · simp [halfSpaceBase_one_one]

private lemma contDiff_halfSpaceBase : ContDiff ℝ 3 halfSpaceBase := by
  change ContDiff ℝ 3 (fun w i j ↦ halfSpaceBase w i j)
  rw [contDiff_pi]; intro i; rw [contDiff_pi]; intro j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have heq : (fun w : ℂ ↦ halfSpaceBase w 0 0) =
        fun w ↦ ((w.re ^ 2 + w.im ^ 2 : ℝ) : ℂ) := by
      ext w; rw [halfSpaceBase_zero_zero, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    rw [heq]
    exact ofRealCLM.contDiff.comp
      ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))
  · have heq : (fun w : ℂ ↦ halfSpaceBase w 0 1) = id := by ext w; simp [halfSpaceBase_zero_one]
    rw [heq]; exact contDiff_id
  · have hconj_eq : (fun w : ℂ ↦ halfSpaceBase w 1 0) = fun w ↦ conjCLE w := by
      ext w; simp [halfSpaceBase_one_zero]
    rw [hconj_eq]; exact conjCLE.contDiff
  · simpa [halfSpaceBase_one_one] using contDiff_const

private lemma hasFDerivAt_halfSpaceBase (z : ℂ) :
    HasFDerivAt (fun w (i j : Fin 2) ↦ halfSpaceBase w i j)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
        if i = 0 ∧ j = 0 then
          ofRealCLM.comp ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM)
        else if i = 0 ∧ j = 1 then ContinuousLinearMap.id ℝ ℂ
        else if i = 1 ∧ j = 0 then conjCLE.toContinuousLinearMap
        else 0) z := by
  refine hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, and_self, ↓reduceIte,
    zero_ne_one, one_ne_zero, and_false, false_and]
  · have hnorm_sq : (fun w : ℂ ↦ halfSpaceBase w 0 0) =
        fun w ↦ ((w.re ^ 2 + w.im ^ 2 : ℝ) : ℂ) := by
      ext w; rw [halfSpaceBase_zero_zero, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    rw [hnorm_sq]
    have hd1 : HasFDerivAt (fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2)
        ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
      have hre : HasFDerivAt (fun w : ℂ ↦ w.re ^ 2) ((2 * z.re) • Complex.reCLM) z := by
        simpa [two_nsmul, add_smul] using (Complex.reCLM.hasFDerivAt (x := z)).pow 2
      have him : HasFDerivAt (fun w : ℂ ↦ w.im ^ 2) ((2 * z.im) • Complex.imCLM) z := by
        simpa [two_nsmul, add_smul] using (Complex.imCLM.hasFDerivAt (x := z)).pow 2
      exact hre.add him
    exact (ofRealCLM.hasFDerivAt (x := z.re ^ 2 + z.im ^ 2)).comp z hd1
  · have heq : (fun w : ℂ ↦ halfSpaceBase w 0 1) = fun w ↦ w := by
      ext w; simp [halfSpaceBase_zero_one]
    rw [heq]; exact hasFDerivAt_id z
  · have heq : (fun w : ℂ ↦ halfSpaceBase w 1 0) = fun w ↦ conjCLE w := by
      ext w; simp [halfSpaceBase_one_zero]
    rw [heq]; exact conjCLE.toContinuousLinearMap.hasFDerivAt
  · have heq : (fun w : ℂ ↦ halfSpaceBase w 1 1) = fun _ ↦ (1 : ℂ) := by
      ext w; simp [halfSpaceBase_one_one]
    rw [heq]; exact hasFDerivAt_const (1 : ℂ) z

private lemma partialU_halfSpaceBase (z : ℂ) :
    partialU halfSpaceBase z = Matrix.of ![![((2 * z.re : ℝ) : ℂ), 1], ![1, 0]] := by
  rw [partialU_def]
  change fderiv ℝ (fun w (i j : Fin 2) ↦ halfSpaceBase w i j) z 1 = _
  rw [(hasFDerivAt_halfSpaceBase z).fderiv]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma partialV_halfSpaceBase (z : ℂ) :
    partialV halfSpaceBase z =
      Matrix.of ![![((2 * z.im : ℝ) : ℂ), Complex.I], ![-Complex.I, 0]] := by
  rw [partialV_def]
  change fderiv ℝ (fun w (i j : Fin 2) ↦ halfSpaceBase w i j) z Complex.I = _
  rw [(hasFDerivAt_halfSpaceBase z).fderiv]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `graphGaussMap τ` is the lightlike Gauss map of `horosphereGraph τ` on `U` whenever `τ > 0` is
`C²` on an open set `U`. -/
theorem isLightlikeGaussMapOn_graphGaussMap {τ : ℂ → ℝ} {U : Set ℂ}
    (hτ : IsHorosphereGraphOn τ U) :
    IsLightlikeGaussMapOn (horosphereGraph τ) (graphGaussMap τ) U := by
  obtain ⟨hUo, hτcd, hτpos⟩ := isHorosphereGraphOn_iff.mp hτ
  intro z hz
  have hτz : 0 < τ z := hτpos z hz
  have hτd : DifferentiableAt ℝ τ z :=
    (hτcd.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hz)
  have hnull := hermInner_graphGaussMap_self hτz.ne'
  have hGH := isHermitian_graphGaussMap τ z
  -- Compute `⟨G z, X z⟩ = 1`.
  have hGX : hermInner (graphGaussMap τ z) (horosphereGraph τ z) = 1 := by
    rw [horosphereGraph_apply, hermInner_smul_right, hermInner_def, hermInnerC_eq_entries,
      halfSpaceBase_zero_zero, halfSpaceBase_zero_one, halfSpaceBase_one_zero,
      halfSpaceBase_one_one]
    dsimp only [graphGaussMap, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    set c : ℝ := -2 * ‖realDerivZ τ z‖ ^ 2 / τ z
    set b : ℂ := 2 * realDerivZbar τ z + (c : ℂ) * z
    set a : ℝ := -2 * τ z + c * ‖z‖ ^ 2 + 4 * (realDerivZ τ z * z).re
    have hbz : (b * star z + star b * z).re = 4 * (realDerivZ τ z * z).re + 2 * c * ‖z‖ ^ 2 := by
      have hconj : star (b * star z) = star b * z := by simp
      rw [← hconj, Complex.add_re, Complex.star_def, Complex.conj_re]
      dsimp only [b]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
        realDerivZbar_eq_star, Complex.star_def, Complex.conj_re, Complex.conj_im,
        zero_mul, sub_zero, Complex.sq_norm, Complex.normSq_apply]
      ring
    have hre1 : (-(1 / 2 : ℂ) * (↑a * 1 + ↑c * ↑(‖z‖ ^ 2) - b * star z - star b * z)).re =
        -(1 / 2) * (a + c * ‖z‖ ^ 2 - (b * star z + star b * z).re) := by
      have hsub : ↑a * 1 + ↑c * ↑(‖z‖ ^ 2) - b * star z - star b * z =
          (↑a + ↑c * ↑(‖z‖ ^ 2) - (b * star z + star b * z) : ℂ) := by ring
      rw [hsub]
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.one_re, Complex.one_im, Complex.sub_re, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_div, neg_zero, zero_mul, sub_zero]
    rw [hre1, hbz]
    dsimp only [a]; field_simp [hτz.ne']; ring
  -- Compute `partialU (horosphereGraph τ) z` and `partialV (horosphereGraph τ) z`.
  have hinv_d : HasDerivAt (fun r : ℝ ↦ r⁻¹) (-(τ z) ^ 2)⁻¹ (τ z) := by
    simpa [neg_div] using hasDerivAt_inv hτz.ne'
  have hτinv_fd : HasFDerivAt (fun w ↦ (τ w)⁻¹) ((-(τ z) ^ 2)⁻¹ • fderiv ℝ τ z) z :=
    (hinv_d.hasFDerivAt.comp z hτd.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by
        simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          smul_eq_mul, mul_comm])
  have hX_fd : HasFDerivAt (horosphereGraph τ)
      (((-(τ z) ^ 2)⁻¹ • fderiv ℝ τ z).smulRight (halfSpaceBase z) +
        (τ z)⁻¹ • fderiv ℝ halfSpaceBase z) z := by
    have heq : horosphereGraph τ = fun w ↦ (τ w)⁻¹ • halfSpaceBase w :=
      funext (horosphereGraph_apply τ)
    rw [heq]
    exact (hτinv_fd.smul (differentiableAt_halfSpaceBase z).hasFDerivAt).congr_fderiv
      (add_comm _ _)
  have hXu : partialU (horosphereGraph τ) z =
      ((-(τ z) ^ 2)⁻¹ * fderiv ℝ τ z 1) • halfSpaceBase z +
        (τ z)⁻¹ • Matrix.of ![![((2 * z.re : ℝ) : ℂ), 1], ![1, 0]] := by
    change (fderiv ℝ (horosphereGraph τ) z) 1 = _
    rw [hX_fd.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    congr 2
    exact partialU_halfSpaceBase z
  have hXv : partialV (horosphereGraph τ) z =
      ((-(τ z) ^ 2)⁻¹ * fderiv ℝ τ z Complex.I) • halfSpaceBase z +
        (τ z)⁻¹ • Matrix.of ![![((2 * z.im : ℝ) : ℂ), Complex.I], ![-Complex.I, 0]] := by
    change (fderiv ℝ (horosphereGraph τ) z) Complex.I = _
    rw [hX_fd.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    congr 2
    exact partialV_halfSpaceBase z
  have hGu : hermInner (graphGaussMap τ z) (partialU (horosphereGraph τ) z) = 0 := by
    rw [hXu, hermInner_add_right, hermInner_smul_right, hermInner_smul_right,
      show hermInner (graphGaussMap τ z) (halfSpaceBase z) = τ z by
        have h1 := hGX; rw [horosphereGraph_apply, hermInner_smul_right] at h1
        simpa using (inv_mul_eq_iff_eq_mul₀ hτz.ne').mp h1]
    rw [hermInner_def, hermInnerC_eq_entries]
    dsimp only [graphGaussMap, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    set c : ℝ := -2 * ‖realDerivZ τ z‖ ^ 2 / τ z
    set b : ℂ := 2 * realDerivZbar τ z + (c : ℂ) * z
    have hbre : b.re + (star b).re = 2 * (fderiv ℝ τ z) 1 + 2 * c * z.re := by
      have h1 : (b + star b).re = 2 * (fderiv ℝ τ z) 1 + 2 * c * z.re := by
        dsimp only [b]; rw [realDerivZbar_eq_fderiv]
        simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.div_ofNat_re,
          Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
          Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, one_mul, add_zero]
        ring
      simpa only [Complex.add_re] using h1
    simp only [Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.neg_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im,
      zero_div, neg_zero, mul_zero, mul_one, sub_zero, zero_mul, zero_add]
    have hlin : -(1 / 2) * (c * (2 * z.re) - b.re - (star b).re) =
        (fderiv ℝ τ z) 1 := by linarith
    rw [hlin]
    field_simp [hτz.ne']; ring
  have hGv : hermInner (graphGaussMap τ z) (partialV (horosphereGraph τ) z) = 0 := by
    rw [hXv, hermInner_add_right, hermInner_smul_right, hermInner_smul_right,
      show hermInner (graphGaussMap τ z) (halfSpaceBase z) = τ z by
        have h1 := hGX; rw [horosphereGraph_apply, hermInner_smul_right] at h1
        simpa using (inv_mul_eq_iff_eq_mul₀ hτz.ne').mp h1]
    rw [hermInner_def, hermInnerC_eq_entries]
    dsimp only [graphGaussMap, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    set c : ℝ := -2 * ‖realDerivZ τ z‖ ^ 2 / τ z
    set b : ℂ := 2 * realDerivZbar τ z + (c : ℂ) * z
    have hbim : (b * -Complex.I).re + (star b * Complex.I).re =
        2 * (fderiv ℝ τ z) Complex.I + 2 * c * z.im := by
      have h1 : (b * (-Complex.I) + star b * Complex.I).re =
          2 * (fderiv ℝ τ z) Complex.I + 2 * c * z.im := by
        dsimp only [b]; rw [realDerivZbar_eq_fderiv]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
        ring
      simpa only [Complex.add_re] using h1
    simp only [Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.neg_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_div, neg_zero, mul_zero, mul_one, sub_zero, zero_mul, zero_add]
    have hlin : -(1 / 2) * (c * (2 * z.im) - (0 - b.im * -1) - (0 - (star b).im)) =
        (fderiv ℝ τ z) Complex.I := by
      have hbim' : b.im - (star b).im = 2 * (fderiv ℝ τ z) Complex.I + 2 * c * z.im := by
        have := hbim
        simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
          mul_zero, mul_neg, mul_one, zero_sub] at this
        linarith
      linarith
    rw [hlin]
    field_simp [hτz.ne']; ring
  refine ⟨mem_lightConeNeg_iff.mpr ⟨hGH, hnull, ?_⟩, hGu, hGv, hGX⟩
  -- Trace of `graphGaussMap τ z` is negative because multiplying by `τ z > 0` yields
  -- `-2 (τ z - |τ_z| |z|)² - 4 τ z (|τ_z| |z| - Re(τ_z z)) - 2 |τ_z|² < 0`.
  simp only [graphGaussMap, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.add_re, Complex.ofReal_re]
  set c : ℝ := -2 * ‖realDerivZ τ z‖ ^ 2 / τ z
  have hc_id : c * τ z = -2 * ‖realDerivZ τ z‖ ^ 2 := div_mul_cancel₀ _ hτz.ne'
  have hcs : (realDerivZ τ z * z).re ≤ ‖realDerivZ τ z‖ * ‖z‖ :=
    (Complex.re_le_norm _).trans_eq (norm_mul _ _)
  have hnonzero : 0 < (τ z - ‖realDerivZ τ z‖ * ‖z‖) ^ 2 + ‖realDerivZ τ z‖ ^ 2 := by
    have hs1 : 0 ≤ (τ z - ‖realDerivZ τ z‖ * ‖z‖) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ ‖realDerivZ τ z‖ ^ 2 := sq_nonneg _
    by_cases h2 : ‖realDerivZ τ z‖ = 0
    · rw [h2, zero_mul, sub_zero, zero_pow two_ne_zero, add_zero]
      exact sq_pos_of_pos hτz
    · have h2pos : 0 < ‖realDerivZ τ z‖ ^ 2 := sq_pos_of_ne_zero h2
      linarith
  have hprod_neg :
      τ z * (-2 * τ z + c * ‖z‖ ^ 2 + 4 * (realDerivZ τ z * z).re + c) < 0 := by
    have hexp : τ z * (-2 * τ z + c * ‖z‖ ^ 2 + 4 * (realDerivZ τ z * z).re + c) =
        -2 * (τ z - ‖realDerivZ τ z‖ * ‖z‖) ^ 2 -
          4 * τ z * (‖realDerivZ τ z‖ * ‖z‖ - (realDerivZ τ z * z).re) -
          2 * ‖realDerivZ τ z‖ ^ 2 := by
      calc τ z * (-2 * τ z + c * ‖z‖ ^ 2 + 4 * (realDerivZ τ z * z).re + c)
          = -2 * (τ z) ^ 2 + (c * τ z) * ‖z‖ ^ 2 + 4 * τ z * (realDerivZ τ z * z).re +
              (c * τ z) := by ring
        _ = -2 * (τ z) ^ 2 + (-2 * ‖realDerivZ τ z‖ ^ 2) * ‖z‖ ^ 2 +
              4 * τ z * (realDerivZ τ z * z).re + (-2 * ‖realDerivZ τ z‖ ^ 2) := by
              rw [hc_id]
        _ = -2 * (τ z - ‖realDerivZ τ z‖ * ‖z‖) ^ 2 -
              4 * τ z * (‖realDerivZ τ z‖ * ‖z‖ - (realDerivZ τ z * z).re) -
              2 * ‖realDerivZ τ z‖ ^ 2 := by ring
    rw [hexp]
    have hcs_term : 0 ≤ 4 * τ z * (‖realDerivZ τ z‖ * ‖z‖ - (realDerivZ τ z * z).re) :=
      mul_nonneg (mul_nonneg (by norm_num) hτz.le) (sub_nonneg.mpr hcs)
    linarith
  rcases mul_neg_iff.mp hprod_neg with ⟨_, hneg⟩ | ⟨hneg_τ, _⟩
  · exact hneg
  · exfalso; linarith

/-- Every `C³` positive height function `τ` on an open set `U` defines a conformal spacelike
immersion `horosphereGraph τ` into `ℚ³₊` with conformal factor `ω = -ln τ`
(`\eqref{Eq:202601180922AM}`). -/
theorem isConformalLightConeImmersionOn_horosphereGraph {τ : ℂ → ℝ} {U : Set ℂ}
    (hUo : IsOpen U) (hτcd : ContDiffOn ℝ 3 τ U) (hτpos : ∀ z ∈ U, 0 < τ z) :
    IsConformalLightConeImmersionOn (horosphereGraph τ) (fun z ↦ -Real.log (τ z)) U := by
  refine ⟨hUo, ?_, ?_, ?_, ?_⟩
  · -- `horosphereGraph τ z = (τ z)⁻¹ • halfSpaceBase z` is `C³` on `U`.
    have hinv : ContDiffOn ℝ 3 (fun z ↦ (τ z)⁻¹) U :=
      fun z hz ↦ ((contDiffAt_inv ℝ (hτpos z hz).ne').comp z
        (hτcd.contDiffAt (hUo.mem_nhds hz))).contDiffWithinAt
    have heq : horosphereGraph τ = fun z ↦ (τ z)⁻¹ • halfSpaceBase z :=
      funext (horosphereGraph_apply τ)
    rw [heq]; exact hinv.smul (contDiff_halfSpaceBase.contDiffOn)
  · intro z hz
    exact (((Real.contDiffAt_log.mpr (hτpos z hz).ne').comp z
      ((hτcd.contDiffAt (hUo.mem_nhds hz)).of_le (by norm_num))).neg).contDiffWithinAt
  · intro z hz
    rw [horosphereGraph_def, halfSpaceMapC_def]
    refine smul_mem_lightConePos (inv_pos.mpr (hτpos z hz)) ?_
    rw [mem_lightConePos_iff]
    refine ⟨Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, ?_, ?_⟩
    · rw [hermInner_def, hermInnerC_self, Matrix.det_fin_two]
      simp [Complex.mul_conj, Complex.sq_norm]
    · simp only [Matrix.trace_fin_two, halfSpaceBase_zero_zero, halfSpaceBase_one_one,
        Complex.add_re, Complex.ofReal_re, Complex.one_re]
      linarith [sq_nonneg ‖z‖]
  · intro z hz
    have hτz : 0 < τ z := hτpos z hz
    have hτd : DifferentiableAt ℝ τ z :=
      (hτcd.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hz)
    have hexp : Real.exp (-(2 * Real.log (τ z))) = (τ z)⁻¹ ^ 2 := by
      rw [show -(2 * Real.log (τ z)) = Real.log ((τ z)⁻¹ ^ 2) by
        rw [Real.log_pow, Real.log_inv]; ring, Real.exp_log (sq_pos_of_pos (inv_pos.mpr hτz))]
    -- Compute `firstFundForm (horosphereGraph τ) z` using `halfSpaceMetric_pullback`.
    have hz1 : z + ((id (0 : ℝ) : ℝ) : ℂ) = z := by simp
    have hz2 : z + ((id (0 : ℝ) : ℝ) : ℂ) * Complex.I = z := by simp
    have hz3 : z + ((id (0 : ℝ) : ℝ) : ℂ) * (1 + Complex.I) = z := by simp
    have h1 := halfSpaceMetric_pullback
      (u := fun r : ℝ ↦ (z + (r : ℂ)).re) (v := fun r : ℝ ↦ (z + (r : ℂ)).im)
      (t := fun r : ℝ ↦ τ (z + (r : ℂ))) (s := 0)
      (by fun_prop) (by fun_prop)
      ((hz1 ▸ hτd).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z).differentiableAt)
      (by simpa using hτz)
    have h2 := halfSpaceMetric_pullback
      (u := fun r : ℝ ↦ (z + (r : ℂ) * Complex.I).re)
      (v := fun r : ℝ ↦ (z + (r : ℂ) * Complex.I).im)
      (t := fun r : ℝ ↦ τ (z + (r : ℂ) * Complex.I)) (s := 0)
      (by fun_prop) (by fun_prop)
      ((hz2 ▸ hτd).comp (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add z).differentiableAt)
      (by simpa using hτz)
    have h3 := halfSpaceMetric_pullback
      (u := fun r : ℝ ↦ (z + (r : ℂ) * (1 + Complex.I)).re)
      (v := fun r : ℝ ↦ (z + (r : ℂ) * (1 + Complex.I)).im)
      (t := fun r : ℝ ↦ τ (z + (r : ℂ) * (1 + Complex.I))) (s := 0)
      (by fun_prop) (by fun_prop)
      ((hz3 ▸ hτd).comp (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (1 + Complex.I)).const_add
          z).differentiableAt)
      (by simpa using hτz)
    have hcurve_u : (fun r : ℝ ↦ halfSpaceMap ((z + (r : ℂ)).re) ((z + (r : ℂ)).im)
        (τ (z + (r : ℂ)))) = fun r : ℝ ↦ horosphereGraph τ (z + (r : ℂ)) := by
      ext r; rw [horosphereGraph_def, halfSpaceMap_def]; congr 1; apply Complex.ext <;> simp
    have hcurve_v : (fun r : ℝ ↦ halfSpaceMap ((z + (r : ℂ) * Complex.I).re)
        ((z + (r : ℂ) * Complex.I).im) (τ (z + (r : ℂ) * Complex.I))) =
        fun r : ℝ ↦ horosphereGraph τ (z + (r : ℂ) * Complex.I) := by
      ext r; rw [horosphereGraph_def, halfSpaceMap_def]; congr 1; apply Complex.ext <;> simp
    have hcurve_uv : (fun r : ℝ ↦ halfSpaceMap ((z + (r : ℂ) * (1 + Complex.I)).re)
        ((z + (r : ℂ) * (1 + Complex.I)).im) (τ (z + (r : ℂ) * (1 + Complex.I)))) =
        fun r : ℝ ↦ horosphereGraph τ (z + (r : ℂ) * (1 + Complex.I)) := by
      ext r; rw [horosphereGraph_def, halfSpaceMap_def]; congr 1
      apply Complex.ext <;> simp
    have hXd : DifferentiableAt ℝ (horosphereGraph τ) z := by
      have heq : horosphereGraph τ = fun w ↦ (τ w)⁻¹ • halfSpaceBase w :=
        funext (horosphereGraph_apply τ)
      rw [heq]; exact (hτd.inv hτz.ne').smul (differentiableAt_halfSpaceBase z)
    have hu_line : HasDerivAt (fun r : ℝ ↦ z + (r : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z
    have hv_line : HasDerivAt (fun r : ℝ ↦ z + (r : ℂ) * Complex.I) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add z
    have huv_line : HasDerivAt (fun r : ℝ ↦ z + (r : ℂ) * (1 + Complex.I)) (1 + Complex.I) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (1 + Complex.I)).const_add z
    have hXd0 : HasFDerivAt (horosphereGraph τ) (fderiv ℝ (horosphereGraph τ) z) (z + (0 : ℝ)) := by
      simpa using hXd.hasFDerivAt
    have hXdI : HasFDerivAt (horosphereGraph τ) (fderiv ℝ (horosphereGraph τ) z)
        (z + (0 : ℝ) * Complex.I) := by
      simpa using hXd.hasFDerivAt
    have hXd1I : HasFDerivAt (horosphereGraph τ) (fderiv ℝ (horosphereGraph τ) z)
        (z + (0 : ℝ) * (1 + Complex.I)) := by
      simpa using hXd.hasFDerivAt
    have hdu : deriv (fun r : ℝ ↦ horosphereGraph τ (z + (r : ℂ))) 0 =
        partialU (horosphereGraph τ) z := by
      rw [partialU_def]
      exact (hXd0.comp_hasDerivAt (0 : ℝ) hu_line).deriv
    have hdv : deriv (fun r : ℝ ↦ horosphereGraph τ (z + (r : ℂ) * Complex.I)) 0 =
        partialV (horosphereGraph τ) z := by
      rw [partialV_def]
      exact (hXdI.comp_hasDerivAt (0 : ℝ) hv_line).deriv
    have hduv : deriv (fun r : ℝ ↦ horosphereGraph τ (z + (r : ℂ) * (1 + Complex.I))) 0 =
        partialU (horosphereGraph τ) z + partialV (horosphereGraph τ) z := by
      rw [partialU_def, partialV_def, ← ContinuousLinearMap.map_add]
      exact (hXd1I.comp_hasDerivAt (0 : ℝ) huv_line).deriv
    rw [hcurve_u, hdu] at h1
    rw [hcurve_v, hdv] at h2
    rw [hcurve_uv, hduv] at h3
    have hdu1 : deriv (fun r : ℝ ↦ (z + (r : ℂ)).re) 0 = 1 :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hu_line).deriv
    have hdv1 : deriv (fun r : ℝ ↦ (z + (r : ℂ)).im) 0 = 0 :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hu_line).deriv
    have hdu2 : deriv (fun r : ℝ ↦ (z + (r : ℂ) * Complex.I).re) 0 = 0 :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv_line).deriv
    have hdv2 : deriv (fun r : ℝ ↦ (z + (r : ℂ) * Complex.I).im) 0 = 1 :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv_line).deriv
    have hdu3 : deriv (fun r : ℝ ↦ (z + (r : ℂ) * (1 + Complex.I)).re) 0 = 1 := by
      have hd := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) huv_line).deriv
      change deriv (fun r : ℝ ↦ (z + (r : ℂ) * (1 + Complex.I)).re) 0 =
        Complex.reCLM (1 + Complex.I) at hd
      rw [hd]; simp
    have hdv3 : deriv (fun r : ℝ ↦ (z + (r : ℂ) * (1 + Complex.I)).im) 0 = 1 := by
      have hd := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) huv_line).deriv
      change deriv (fun r : ℝ ↦ (z + (r : ℂ) * (1 + Complex.I)).im) 0 =
        Complex.imCLM (1 + Complex.I) at hd
      rw [hd]; simp
    rw [hdu1, hdv1] at h1; rw [hdu2, hdv2] at h2; rw [hdu3, hdv3] at h3
    simp only [zero_pow two_ne_zero, one_pow, add_zero, zero_add, Complex.ofReal_zero,
      zero_mul] at h1 h2 h3
    have huu_eq : hermInner (partialU (horosphereGraph τ) z) (partialU (horosphereGraph τ) z) =
        (τ z)⁻¹ ^ 2 := h1.trans (by rw [one_div, inv_pow])
    have hvv_eq : hermInner (partialV (horosphereGraph τ) z) (partialV (horosphereGraph τ) z) =
        (τ z)⁻¹ ^ 2 := h2.trans (by rw [one_div, inv_pow])
    have huv_eq :
        hermInner (partialU (horosphereGraph τ) z) (partialV (horosphereGraph τ) z) = 0 := by
      rw [hermInner_add_left, hermInner_add_right, hermInner_add_right,
        hermInner_comm (partialV _ z) (partialU _ z), huu_eq, hvv_eq] at h3
      have hsum : (1 + 1) / (τ z) ^ 2 = 2 * (τ z)⁻¹ ^ 2 := by rw [inv_pow]; ring
      linarith
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [firstFundForm_def, hexp, huu_eq, huv_eq, hvv_eq, hermInner_comm]

/-- Hopf differential of a horosphere graph: `Q = -τ_{zz} / τ` (`\eqref{Eq:202601180923AM}`). -/
theorem hopfDiff_horosphereGraph {τ : ℂ → ℝ} {U : Set ℂ}
    (hτ : IsHorosphereGraphOn τ U) {z : ℂ} (hz : z ∈ U) :
    hopfDiff (horosphereGraph τ) (graphGaussMap τ) z = -realDerivZZ τ z / (τ z : ℂ) := by
  obtain ⟨hUo, hτcd, hτpos⟩ := isHorosphereGraphOn_iff.mp hτ
  have hτz : 0 < τ z := hτpos z hz
  have hτne : (τ z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτz.ne'
  have hτcd2 : ContDiffAt ℝ 2 τ z := hτcd.contDiffAt (hUo.mem_nhds hz)
  have hτd_nhds : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ τ w :=
    Filter.Eventually.mono (hUo.mem_nhds hz) fun w hw ↦
      (hτcd.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hw)
  have hτpos_nhds : ∀ᶠ w in 𝓝 z, 0 < τ w :=
    Filter.Eventually.mono (hUo.mem_nhds hz) fun w hw ↦ hτpos w hw
  have hbase_z_all : ∀ w : ℂ, derivZ halfSpaceBase w = Matrix.of ![![star w, 1], ![0, 0]] := by
    intro w
    rw [derivZ_eq_partialU_sub_partialV, partialU_halfSpaceBase w, partialV_halfSpaceBase w]
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp; ring
  -- Compute `derivZ (horosphereGraph τ) w` near `z`.
  have hXz_ev : derivZ (horosphereGraph τ) =ᶠ[𝓝 z] fun w ↦
      (-realDerivZ τ w / (τ w : ℂ) ^ 2) • halfSpaceBase w +
        ((τ w)⁻¹ : ℝ) • Matrix.of ![![star w, 1], ![0, 0]] := by
    filter_upwards [hτd_nhds, hτpos_nhds] with w hwd hwpos
    have hwcd : DifferentiableAt ℝ (fun y ↦ (τ y : ℂ)) w := ofRealCLM.differentiableAt.comp w hwd
    have hwinvd : DifferentiableAt ℝ (fun y ↦ (((τ y)⁻¹ : ℝ) : ℂ)) w :=
      ofRealCLM.differentiableAt.comp w (hwd.inv hwpos.ne')
    have hinv_z : derivZ (fun y ↦ (((τ y)⁻¹ : ℝ) : ℂ)) w = -realDerivZ τ w / (τ w : ℂ) ^ 2 := by
      have hev : (fun y ↦ (((τ y)⁻¹ : ℝ) : ℂ)) = fun y ↦ ((τ y : ℂ))⁻¹ :=
        funext fun y ↦ Complex.ofReal_inv (τ y)
      rw [hev, derivZ_inv hwcd (Complex.ofReal_ne_zero.mpr hwpos.ne'), realDerivZ_def]
    have heq : horosphereGraph τ = fun y ↦ (((τ y)⁻¹ : ℝ) : ℂ) • halfSpaceBase y := by
      ext y i j; simp [horosphereGraph_apply, Complex.real_smul]
    rw [heq, derivZ_smul hwinvd (differentiableAt_halfSpaceBase w), hinv_z, hbase_z_all w, add_comm]
    ext i j; simp [Complex.real_smul]
  rw [hopfDiff_def, derivZZ_def, Filter.EventuallyEq.derivZ_eq hXz_ev]
  -- Differentiate the two terms of `derivZ (horosphereGraph τ)` at `z`.
  have hDz_cd1 : ContDiffAt ℝ 1 (realDerivZ τ) z := by
    have h1 : ContDiffAt ℝ 1 (fun w ↦ ((fderiv ℝ τ w 1 : ℂ) -
        Complex.I * (fderiv ℝ τ w Complex.I : ℂ)) / 2) z := by
      have hf := hτcd2.fderiv_right (m := 1) (by norm_num)
      exact ((ofRealCLM.contDiff.contDiffAt.comp z (hf.clm_apply contDiffAt_const)).sub
        (contDiffAt_const.mul
          (ofRealCLM.contDiff.contDiffAt.comp z (hf.clm_apply contDiffAt_const)))).div_const 2
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ realDerivZ_eq_fderiv τ w)
  have hDz_neg_d : DifferentiableAt ℝ (fun w ↦ -realDerivZ τ w) z :=
    (hDz_cd1.differentiableAt (by norm_num)).neg
  have hτd : DifferentiableAt ℝ τ z := hτcd2.differentiableAt (by norm_num)
  have hτc_d : DifferentiableAt ℝ (fun w ↦ (τ w : ℂ)) z := ofRealCLM.differentiableAt.comp z hτd
  have hτc_sq_d : DifferentiableAt ℝ (fun w ↦ (τ w : ℂ) ^ 2) z := by
    have hsq : (fun w ↦ (τ w : ℂ) ^ 2) = fun w ↦ (τ w : ℂ) * (τ w : ℂ) := funext fun _ ↦ sq _
    rw [hsq]; exact hτc_d.mul hτc_d
  have hM2_d : DifferentiableAt ℝ (fun w : ℂ ↦ Matrix.of ![![star w, 1], ![0, 0]]) z := by
    change DifferentiableAt ℝ (fun w : ℂ ↦ fun i j ↦ (Matrix.of ![![star w, 1], ![0, 0]]) i j) z
    rw [differentiableAt_pi]; intro i; rw [differentiableAt_pi]; intro j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have hconj_eq : (fun w : ℂ ↦ (Matrix.of ![![star w, (1 : ℂ)], ![0, 0]]) 0 0) =
          fun w ↦ conjCLE w := by ext w; simp
      rw [hconj_eq]; exact conjCLE.differentiableAt
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact differentiableAt_const _
  have hcoeff1_d : DifferentiableAt ℝ (fun w ↦ -realDerivZ τ w / (τ w : ℂ) ^ 2) z := by
    have heq : (fun w ↦ -realDerivZ τ w / (τ w : ℂ) ^ 2) =
        fun w ↦ (-realDerivZ τ w) * ((τ w : ℂ) ^ 2)⁻¹ := funext fun _ ↦ div_eq_mul_inv _ _
    rw [heq]; exact hDz_neg_d.mul (hτc_sq_d.inv (pow_ne_zero 2 hτne))
  have hcoeff2_d : DifferentiableAt ℝ (fun w ↦ (((τ w)⁻¹ : ℝ) : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z (hτd.inv hτz.ne')
  have hM2_z : derivZ (fun w ↦ Matrix.of ![![star w, 1], ![0, 0]]) z = 0 := by
    have hM2_fd : HasFDerivAt (fun w : ℂ ↦ fun i j : Fin 2 ↦
        (Matrix.of ![![star w, (1 : ℂ)], ![0, 0]]) i j)
        (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
          if i = 0 ∧ j = 0 then conjCLE.toContinuousLinearMap else 0) z := by
      refine hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, and_self, ↓reduceIte,
        one_ne_zero, and_false, false_and]
      · have hconj_eq : (fun w : ℂ ↦ (Matrix.of ![![star w, (1 : ℂ)], ![0, 0]]) 0 0) =
            fun w ↦ conjCLE w := by ext w; simp
        rw [hconj_eq]; exact conjCLE.toContinuousLinearMap.hasFDerivAt
      · have heq : (fun w : ℂ ↦ (Matrix.of ![![star w, (1 : ℂ)], ![0, 0]]) 0 1) = fun _ ↦ 1 := by
          ext w; simp
        rw [heq]; exact hasFDerivAt_const _ z
      · have heq : (fun w : ℂ ↦ (Matrix.of ![![star w, (1 : ℂ)], ![0, 0]]) 1 0) = fun _ ↦ 0 := by
          ext w; simp
        rw [heq]; exact hasFDerivAt_const _ z
      · have heq : (fun w : ℂ ↦ (Matrix.of ![![star w, (1 : ℂ)], ![0, 0]]) 1 1) = fun _ ↦ 0 := by
          ext w; simp
        rw [heq]; exact hasFDerivAt_const _ z
    rw [derivZ_eq_partialU_sub_partialV, partialU_def, partialV_def]
    change (2 : ℂ)⁻¹ • (fderiv ℝ (fun w : ℂ ↦ fun i j ↦ (Matrix.of ![![star w, 1], ![0, 0]]) i j)
      z 1 - Complex.I • fderiv ℝ (fun w : ℂ ↦ fun i j ↦ (Matrix.of ![![star w, 1], ![0, 0]]) i j)
      z Complex.I) = _
    rw [hM2_fd.fderiv]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hcoeff1_z : derivZ (fun w ↦ -realDerivZ τ w / (τ w : ℂ) ^ 2) z =
      (-realDerivZZ τ z * (τ z : ℂ) + 2 * (realDerivZ τ z) ^ 2) / (τ z : ℂ) ^ 3 := by
    have heq : (fun w ↦ -realDerivZ τ w / (τ w : ℂ) ^ 2) =
        fun w ↦ (-realDerivZ τ w) * ((τ w : ℂ) ^ 2)⁻¹ := funext fun _ ↦ div_eq_mul_inv _ _
    have hinv_d : DifferentiableAt ℝ (fun w ↦ ((τ w : ℂ) ^ 2)⁻¹) z :=
      hτc_sq_d.inv (pow_ne_zero 2 hτne)
    rw [heq, derivZ_mul hDz_neg_d hinv_d, derivZ_neg]
    change -realDerivZZ τ z * ((τ z : ℂ) ^ 2)⁻¹ +
      -realDerivZ τ z * derivZ (fun w ↦ ((τ w : ℂ) ^ 2)⁻¹) z = _
    rw [derivZ_inv hτc_sq_d (pow_ne_zero 2 hτne)]
    have hpow_z : derivZ (fun w ↦ (τ w : ℂ) ^ 2) z = 2 * (τ z : ℂ) * realDerivZ τ z := by
      have hsq : (fun w ↦ (τ w : ℂ) ^ 2) = fun w ↦ (τ w : ℂ) * (τ w : ℂ) := funext fun _ ↦ sq _
      rw [hsq, derivZ_mul hτc_d hτc_d, ← realDerivZ_def]; ring
    rw [hpow_z]; field_simp [hτne]
  have hcoeff2_z : derivZ (fun w ↦ (((τ w)⁻¹ : ℝ) : ℂ)) z = -realDerivZ τ z / (τ z : ℂ) ^ 2 := by
    have hev : (fun y ↦ (((τ y)⁻¹ : ℝ) : ℂ)) = fun y ↦ ((τ y : ℂ))⁻¹ :=
      funext fun y ↦ Complex.ofReal_inv (τ y)
    rw [hev, derivZ_inv hτc_d hτne, realDerivZ_def]
  have hterm1 : derivZ (fun w ↦ (-realDerivZ τ w / (τ w : ℂ) ^ 2) • halfSpaceBase w) z =
      ((-realDerivZZ τ z * (τ z : ℂ) + 2 * (realDerivZ τ z) ^ 2) / (τ z : ℂ) ^ 3) •
        halfSpaceBase z +
        (-realDerivZ τ z / (τ z : ℂ) ^ 2) • Matrix.of ![![star z, 1], ![0, 0]] := by
    rw [derivZ_smul hcoeff1_d (differentiableAt_halfSpaceBase z), hcoeff1_z, hbase_z_all z,
      add_comm]
  have hterm2 : derivZ (fun w ↦ (((τ w)⁻¹ : ℝ) : ℂ) • Matrix.of ![![star w, 1], ![0, 0]]) z =
      (-realDerivZ τ z / (τ z : ℂ) ^ 2) • Matrix.of ![![star z, 1], ![0, 0]] := by
    rw [derivZ_smul hcoeff2_d hM2_d, hcoeff2_z, hM2_z, smul_zero, zero_add]
  have hd_t1 : DifferentiableAt ℝ (fun w ↦ (-realDerivZ τ w / (τ w : ℂ) ^ 2) • halfSpaceBase w) z :=
    hcoeff1_d.smul (differentiableAt_halfSpaceBase z)
  have hd_t2 : DifferentiableAt ℝ
      (fun w ↦ (((τ w)⁻¹ : ℝ) : ℂ) • Matrix.of ![![star w, 1], ![0, 0]]) z :=
    hcoeff2_d.smul hM2_d
  have hsum : derivZ (fun w ↦ (-realDerivZ τ w / (τ w : ℂ) ^ 2) • halfSpaceBase w +
      (((τ w)⁻¹ : ℝ) : ℂ) • Matrix.of ![![star w, 1], ![0, 0]]) z =
      ((-realDerivZZ τ z * (τ z : ℂ) + 2 * (realDerivZ τ z) ^ 2) / (τ z : ℂ) ^ 3) •
        halfSpaceBase z +
        (-realDerivZ τ z / (τ z : ℂ) ^ 2) • Matrix.of ![![star z, 1], ![0, 0]] +
        (-realDerivZ τ z / (τ z : ℂ) ^ 2) • Matrix.of ![![star z, 1], ![0, 0]] := by
    rw [derivZ_add hd_t1 hd_t2, hterm1, hterm2]
  rw [show derivZ (fun w ↦ (-realDerivZ τ w / (τ w : ℂ) ^ 2) • halfSpaceBase w +
      ((τ w)⁻¹ : ℝ) • Matrix.of ![![star w, 1], ![0, 0]]) z =
      ((-realDerivZZ τ z * (τ z : ℂ) + 2 * (realDerivZ τ z) ^ 2) / (τ z : ℂ) ^ 3) •
        halfSpaceBase z +
        (-realDerivZ τ z / (τ z : ℂ) ^ 2) • Matrix.of ![![star z, 1], ![0, 0]] +
        (-realDerivZ τ z / (τ z : ℂ) ^ 2) • Matrix.of ![![star z, 1], ![0, 0]] from hsum]
  rw [hermInnerC_add_right, hermInnerC_add_right, hermInnerC_smul_right, hermInnerC_smul_right]
  have hGbase : hermInnerC (graphGaussMap τ z) (halfSpaceBase z) = (τ z : ℂ) := by
    have h1 := (isLightlikeGaussMapOn_graphGaussMap hτ z hz).2.2.2
    rw [horosphereGraph_apply, hermInner_smul_right] at h1
    rw [hermInnerC_of_isHermitian (isHermitian_graphGaussMap τ z)
      (by refine Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)]
    congr 1; simpa using (inv_mul_eq_iff_eq_mul₀ hτz.ne').mp h1
  have hGM2 : hermInnerC (graphGaussMap τ z) (Matrix.of ![![star z, 1], ![0, 0]]) =
      realDerivZ τ z := by
    rw [hermInnerC_eq_entries]
    dsimp only [graphGaussMap, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    set c : ℝ := -2 * ‖realDerivZ τ z‖ ^ 2 / τ z
    set b : ℂ := 2 * realDerivZbar τ z + (c : ℂ) * z
    have hstarb : star b = 2 * realDerivZ τ z + (c : ℂ) * star z := by
      dsimp only [b]; rw [realDerivZbar_eq_star]; simp
    rw [hstarb]; ring
  rw [hGbase, hGM2]; field_simp [hτne]; ring

/-- Mean curvature of a horosphere graph: `H = -2 τ² (ln τ)_{z\bar{z}}`
(`\eqref{Eq:202601180923AM}`). -/
theorem meanCurvature_horosphereGraph {τ : ℂ → ℝ} {U : Set ℂ}
    (hτ : IsHorosphereGraphOn τ U) (hτ3 : ContDiffOn ℝ 3 τ U) {z : ℂ} (hz : z ∈ U) :
    meanCurvature (horosphereGraph τ) (graphGaussMap τ) (fun w ↦ -Real.log (τ w)) z =
      -2 * (τ z) ^ 2 * realDerivZZbar (fun w ↦ Real.log (τ w)) z := by
  obtain ⟨hUo, hτcd, hτpos⟩ := isHorosphereGraphOn_iff.mp hτ
  have hconf := isConformalLightConeImmersionOn_horosphereGraph hUo hτ3 hτpos
  have hG := isLightlikeGaussMapOn_graphGaussMap hτ
  have hg := gauss_equation hconf hG hz
  have hωcd2 : ContDiffAt ℝ 2 (fun w ↦ Real.log (τ w)) z :=
    (Real.contDiffAt_log.mpr (hτpos z hz).ne').comp z (hτcd.contDiffAt (hUo.mem_nhds hz))
  have hneg_zzb : realDerivZZbar (fun w ↦ -Real.log (τ w)) z =
      -realDerivZZbar (fun w ↦ Real.log (τ w)) z := realDerivZZbar_neg _ z
  have hexp : Real.exp (2 * -Real.log (τ z)) = (τ z)⁻¹ ^ 2 := by
    rw [show 2 * -Real.log (τ z) = Real.log ((τ z)⁻¹ ^ 2) by
      rw [Real.log_pow, Real.log_inv]; ring,
      Real.exp_log (sq_pos_of_pos (inv_pos.mpr (hτpos z hz)))]
  rw [hneg_zzb, hexp] at hg
  have hτne : τ z ≠ 0 := (hτpos z hz).ne'
  field_simp [hτne] at hg ⊢; linarith

/-- Gaussian curvature identity for a horosphere graph: `H² - K = 4 τ² |τ_{zz}|²`
(`\eqref{Eq:202601180923AM}`). -/
theorem gaussianCurvature_horosphereGraph {τ : ℂ → ℝ} {U : Set ℂ}
    (hτ : IsHorosphereGraphOn τ U) {z : ℂ} (hz : z ∈ U) :
    (meanCurvature (horosphereGraph τ) (graphGaussMap τ) (fun w ↦ -Real.log (τ w)) z) ^ 2 -
      gaussianCurvature (horosphereGraph τ) (graphGaussMap τ) (fun w ↦ -Real.log (τ w)) z =
        4 * (τ z) ^ 2 * ‖realDerivZZ τ z‖ ^ 2 := by
  obtain ⟨_, _, hτpos⟩ := isHorosphereGraphOn_iff.mp hτ
  rw [gaussianCurvature_def, hopfDiff_horosphereGraph hτ hz]
  have hτz : 0 < τ z := hτpos z hz
  have hexp : Real.exp (-4 * -Real.log (τ z)) = (τ z) ^ 4 := by
    rw [show -4 * -Real.log (τ z) = Real.log ((τ z) ^ 4) by rw [Real.log_pow]; ring,
      Real.exp_log (pow_pos hτz 4)]
  rw [hexp, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hτz.le, div_pow]
  field_simp [hτz.ne']; ring

end HorosphereGraphCurvature

end Papers.arxiv_2603_17727
