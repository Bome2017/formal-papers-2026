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

public import Papers.arxiv_2603_17727.HyperplaneGraphs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Codazzi Equation, Horosphere Graph Second Fundamental Form, and Totally Umbilic Hyperplanes

This module completes the formalization of Section 2.4 (`\label{Sec.2}`), Section 3.1, and
Section 3.2 remarks of Akamine–Lee–Yang (`arXiv:2603.17727v1`):

1. **Codazzi equation (`\eqref{Eq:202601281208PM}`) and CMC/ZMC consequences (Section 2.4)**:
   - `codazzi_equation`: `H_z = 2 Q_{\bar{z}} e^{-2\omega}`.
   - `differentiableOn_hopfDiff_of_isCMCSurfaceOn`, `differentiableOn_hopfDiff_iff_isCMCSurfaceOn`:
     on a connected open domain, `H` is constant if and only if `Q` is holomorphic.
   - `complexLaplacian_eq_zero_of_isZMCSurfaceOn`: for any ZMC surface, the induced metric
     `e^{2ω}(du² + dv²)` is flat (`Δω = 0`).
2. **Explicit second fundamental form of a horosphere graph (`\eqref{Eq:202601180922AM}`)**:
   - `secondFundForm_horosphereGraph`:
     `A_{ij} = ((τ_u² + τ_v²) / (2 τ²)) δ_{ij} - τ_{ij} / τ`.
3. **Totally umbilic and totally geodesic hyperplane sections (Section 3.1 & 3.2)**:
   - `hopfDiff_hyperplaneHeight` and `isTotallyUmbilicOn_hyperplaneHeight`: every sphere,
     horosphere, and hypersphere graph is totally umbilic (`Q ≡ 0`).
   - `isTotallyGeodesicOn_hyperplaneHeight_of_lightlike` and
     `isTotallyGeodesicOn_horosphereGraph_const`: every horosphere graph (`(L-i)` or `(L-ii)`) is
     totally geodesic (`A ≡ 0`).
   - `not_hyperplane_timelike_iff_meanCurvature_neg`: counterexample to the swapped timelike vs
     spacelike wording at `BernsteinTypeTheoremsInLightCone.tex` line 527.

## Main declarations

* `codazzi_equation`, `differentiableOn_hopfDiff_iff_isCMCSurfaceOn`,
  `complexLaplacian_eq_zero_of_isZMCSurfaceOn`: Codazzi equation and CMC/ZMC corollaries.
* `secondFundForm_horosphereGraph`: second fundamental form formula `\eqref{Eq:202601180922AM}`.
* `hopfDiff_hyperplaneHeight`, `isTotallyUmbilicOn_hyperplaneHeight`,
  `isTotallyGeodesicOn_hyperplaneHeight_of_lightlike`, `isTotallyGeodesicOn_horosphereGraph_const`:
  totally umbilic and totally geodesic properties of hyperplane graphs.
* `not_hyperplane_timelike_iff_meanCurvature_neg`: refutation of the sign swap on line 527.

## Source correspondence

* `BernsteinTypeTheoremsInLightCone.tex` (`arXiv:2603.17727v1`),
  Section 2.4 (`\eqref{Eq:202601281208PM}`, `\eqref{Eq:202601180922AM}`, line 364),
  Section 3.1 (lines 396, 453), and Section 3.2 (line 527).

-/

public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2603_17727

/-! ### 1. Codazzi Equation and Holomorphicity of the Hopf Differential -/

section CodazziEquation

private lemma isHermitian_fderiv_local {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hFd : DifferentiableOn ℝ F U) (hFH : ∀ w ∈ U, (F w).IsHermitian)
    {z : ℂ} (hz : z ∈ U) (v : ℂ) : (fderiv ℝ F z v).IsHermitian := by
  classical
  let F' : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦ if w ∈ U then F w else F z
  have hev : F' =ᶠ[𝓝 z] F :=
    Filter.Eventually.mono (hUo.mem_nhds hz) fun w hw ↦ ite_eq_left_iff.mpr fun h ↦ absurd hw h
  have hF'H : ∀ w, (F' w).IsHermitian := fun w ↦ by
    dsimp only [F']; split_ifs with hw
    · exact hFH w hw
    · exact hFH z hz
  have hF'd : DifferentiableAt ℝ F' z :=
    (hFd.differentiableAt (hUo.mem_nhds hz)).congr_of_eventuallyEq hev
  have hstar_eq : (fun w ↦ star (F' w)) = F' := funext fun w ↦ (hF'H w).eq
  have hcomp : HasFDerivAt (fun w ↦ star (F' w))
      ((starL ℝ).toContinuousLinearMap.comp (fderiv ℝ F' z)) z :=
    (starL ℝ).hasFDerivAt.comp z hF'd.hasFDerivAt
  have hfd : fderiv ℝ F' z = (starL ℝ).toContinuousLinearMap.comp (fderiv ℝ F' z) := by
    simpa only [hstar_eq] using hcomp.fderiv
  have hv := congrArg (fun L : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ ↦ L v) hfd
  rw [← hev.fderiv_eq (𝕜 := ℝ)]
  exact Matrix.isHermitian_iff_isSelfAdjoint.mpr hv.symm

private lemma derivZbar_eq_conjTranspose_derivZ {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {U : Set ℂ} (hUo : IsOpen U) (hFd : DifferentiableOn ℝ F U)
    (hFH : ∀ w ∈ U, (F w).IsHermitian) {z : ℂ} (hz : z ∈ U) :
    derivZbar F z = (derivZ F z)ᴴ := by
  have huH : (partialU F z).IsHermitian := isHermitian_fderiv_local hUo hFd hFH hz 1
  have hvH : (partialV F z).IsHermitian := isHermitian_fderiv_local hUo hFd hFH hz Complex.I
  rw [derivZ_eq_partialU_sub_partialV, derivZbar_eq_partialU_add_partialV]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    smul_eq_mul, star_mul, star_sub, huH.apply i j, hvH.apply i j, Complex.star_def,
    Complex.conj_I, map_inv₀, map_ofNat]
  ring

private lemma hermInnerC_derivZ_hermitian_eq_zero {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    (hG : IsLightlikeGaussMapOn X G U) {z : ℂ} (hz : z ∈ U) :
    hermInnerC (G z) (derivZ X z) = 0 ∧ hermInnerC (G z) (derivZbar X z) = 0 ∧
      hermInnerC (derivZ X z) (X z) = 0 ∧ hermInnerC (derivZbar X z) (X z) = 0 := by
  have hXd : DifferentiableAt ℝ X z :=
    (hX.2.1.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hz)
  have huH : (partialU X z).IsHermitian :=
    isHermitian_fderiv_local hX.1 (hX.2.1.differentiableOn (by norm_num))
      (fun w hw ↦ (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1) hz 1
  have hvH : (partialV X z).IsHermitian :=
    isHermitian_fderiv_local hX.1 (hX.2.1.differentiableOn (by norm_num))
      (fun w hw ↦ (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1) hz Complex.I
  have hGuC : hermInnerC (G z) (partialU X z) = 0 := by
    rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG z hz).1).1 huH,
      (hG z hz).2.1, Complex.ofReal_zero]
  have hGvC : hermInnerC (G z) (partialV X z) = 0 := by
    rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG z hz).1).1 hvH,
      (hG z hz).2.2.1, Complex.ofReal_zero]
  have hevX : (fun w ↦ hermInnerC (X w) (X w)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) :=
    Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦ by
      dsimp only
      rw [hermInnerC_of_isHermitian (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1
        (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1,
        (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).2.1, Complex.ofReal_zero]
  have hXz_X : hermInnerC (derivZ X z) (X z) = 0 := by
    have h0 := derivZ_hermInnerC hXd hXd
    rw [Filter.EventuallyEq.derivZ_eq hevX, derivZ_const,
      hermInnerC_comm (X z) (derivZ X z)] at h0
    linear_combination -h0 / 2
  have hXzb_X : hermInnerC (derivZbar X z) (X z) = 0 := by
    have h0 := derivZbar_hermInnerC hXd hXd
    rw [Filter.EventuallyEq.derivZbar_eq hevX, derivZbar_const,
      hermInnerC_comm (X z) (derivZbar X z)] at h0
    linear_combination -h0 / 2
  refine ⟨?_, ?_, hXz_X, hXzb_X⟩
  · rw [derivZ_eq_partialU_sub_partialV, hermInnerC_smul_right, hermInnerC_sub_right,
      hermInnerC_smul_right, hGuC, hGvC]; ring
  · rw [derivZbar_eq_partialU_add_partialV, hermInnerC_smul_right, hermInnerC_add_right,
      hermInnerC_smul_right, hGuC, hGvC]; ring

private lemma differentiableAt_derivZZ_and_derivZZbar {X : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {U : Set ℂ} (hUo : IsOpen U) (hXcd : ContDiffOn ℝ 3 X U) {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℝ (derivZZ X) z ∧ DifferentiableAt ℝ (derivZZbar X) z ∧
      ContDiffAt ℝ 2 (derivZ X) z := by
  have hXcd3 : ContDiffAt ℝ 3 X z := hXcd.contDiffAt (hUo.mem_nhds hz)
  have hDz_cd2 : ContDiffAt ℝ 2 (derivZ X) z := by
    have h1 : ContDiffAt ℝ 2 (fun w ↦ (2 : ℂ)⁻¹ • (fderiv ℝ X w 1 -
        Complex.I • fderiv ℝ X w Complex.I)) z := by
      have hf := hXcd3.fderiv_right (m := 2) (by norm_num)
      exact ((hf.clm_apply contDiffAt_const).sub
        ((hf.clm_apply contDiffAt_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ derivZ_eq_fderiv X w)
  have hf := (hDz_cd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDzz_d : DifferentiableAt ℝ (derivZZ X) z :=
    (((hf.clm_apply (differentiableAt_const 1)).sub
      ((hf.clm_apply (differentiableAt_const Complex.I)).const_smul Complex.I)).const_smul
        (2 : ℂ)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ derivZ_eq_fderiv (derivZ X) w)
  have hDzzb_d : DifferentiableAt ℝ (derivZZbar X) z :=
    (((hf.clm_apply (differentiableAt_const 1)).add
      ((hf.clm_apply (differentiableAt_const Complex.I)).const_smul Complex.I)).const_smul
        (2 : ℂ)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ derivZbar_eq_fderiv (derivZ X) w)
  exact ⟨hDzz_d, hDzzb_d, hDz_cd2⟩

private lemma differentiableOn_meanCurvature_of_contDiffOn
    {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {ω : ℂ → ℝ} {U : Set ℂ}
    (hX : IsConformalLightConeImmersionOn X ω U) (hGcd : ContDiffOn ℝ 2 G U) :
    DifferentiableOn ℝ (meanCurvature X G ω) U := by
  intro z hz
  have hωd : DifferentiableAt ℝ ω z :=
    (hX.2.2.1.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hz)
  have hGd : DifferentiableAt ℝ G z :=
    (hGcd.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hz)
  obtain ⟨_, hDzzb_d, _⟩ := differentiableAt_derivZZ_and_derivZZbar hX.1 hX.2.1 hz
  have hpair_d : DifferentiableAt ℝ (fun w ↦ hermInnerC (G w) (derivZZbar X w)) z := by
    have hGe : ∀ i j, DifferentiableAt ℝ (fun w ↦ G w i j) z := fun i j ↦
      (differentiableAt_pi.mp ((differentiableAt_pi.mp hGd) i)) j
    have hDe : ∀ i j, DifferentiableAt ℝ (fun w ↦ derivZZbar X w i j) z := fun i j ↦
      (differentiableAt_pi.mp ((differentiableAt_pi.mp hDzzb_d) i)) j
    have heq : (fun w ↦ hermInnerC (G w) (derivZZbar X w)) =
        fun w ↦ -(1 / 2 : ℂ) * (G w 0 0 * derivZZbar X w 1 1 +
          G w 1 1 * derivZZbar X w 0 0 - G w 0 1 * derivZZbar X w 1 0 -
          G w 1 0 * derivZZbar X w 0 1) := by
      ext w; exact hermInnerC_eq_entries (G w) (derivZZbar X w)
    rw [heq]; fun_prop
  have hexp_d : DifferentiableAt ℝ (fun w ↦ 2 * Real.exp (-2 * ω w)) z :=
    (Real.differentiable_exp.differentiableAt.comp z (hωd.const_mul (-2))).const_mul 2
  exact (hexp_d.mul (Complex.reCLM.differentiableAt.comp z hpair_d)).differentiableWithinAt

/-- **Codazzi equation (`\eqref{Eq:202601281208PM}`)**:
`H_z = 2 Q_{\bar{z}} e^{-2\omega}` for any conformal spacelike immersion `X` into `ℚ³₊` with
`C²` lightlike Gauss map `G`. -/
theorem codazzi_equation {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    (hG : IsLightlikeGaussMapOn X G U) (hGcd : ContDiffOn ℝ 2 G U) {z : ℂ} (hz : z ∈ U) :
    realDerivZ (meanCurvature X G ω) z =
      2 * derivZbar (hopfDiff X G) z * ((Real.exp (-2 * ω z) : ℝ) : ℂ) := by
  have hGd : DifferentiableAt ℝ G z :=
    (hGcd.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hz)
  have hωd : DifferentiableAt ℝ ω z :=
    (hX.2.2.1.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hz)
  have hHd : DifferentiableAt ℝ (meanCurvature X G ω) z :=
    (differentiableOn_meanCurvature_of_contDiffOn hX hGcd).differentiableAt (hX.1.mem_nhds hz)
  obtain ⟨hDzz_d, hDzzb_d, hDz_cd2⟩ := differentiableAt_derivZZ_and_derivZZbar hX.1 hX.2.1 hz
  have hQ_eq : hopfDiff X G = fun w ↦ hermInnerC (G w) (derivZZ X w) :=
    funext (hopfDiff_def X G)
  have hQzb : derivZbar (hopfDiff X G) z =
      hermInnerC (derivZbar G z) (derivZZ X z) + hermInnerC (G z) (derivZbar (derivZZ X) z) := by
    rw [hQ_eq]; exact derivZbar_hermInnerC hGd hDzz_d
  have hconjX : (derivZ X z)ᴴ = derivZbar X z :=
    (derivZbar_eq_conjTranspose_derivZ hX.1 (hX.2.1.differentiableOn (by norm_num))
      (fun w hw ↦ (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1) hz).symm
  have hconjXzb : (derivZbar X z)ᴴ = derivZ X z := by
    rw [← hconjX, Matrix.conjTranspose_conjTranspose]
  have hGzb : derivZbar G z =
      -(meanCurvature X G ω z : ℂ) • derivZbar X z -
        (2 * star (hopfDiff X G z) * ((Real.exp (-2 * ω z) : ℝ) : ℂ)) • derivZ X z := by
    rw [derivZbar_eq_conjTranspose_derivZ hX.1 (hGcd.differentiableOn (by norm_num))
      (fun w hw ↦ (mem_lightConeNeg_iff.mp (hG w hw).1).1) hz,
      gaussWeingarten_G_Z hX hG hGcd hz]
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      star_sub, star_mul, star_neg, star_ofNat, Complex.star_def, Complex.conj_ofReal]
    have h1 := congrFun (congrFun hconjX i) j
    have h2 := congrFun (congrFun hconjXzb i) j
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h1 h2
    rw [h1, h2]; ring
  obtain ⟨hG_Xz, hG_Xzb, hXz_X, hXzb_X⟩ := hermInnerC_derivZ_hermitian_eq_zero hX hG hz
  obtain ⟨hXzz, hXz_Xzb⟩ := hermInnerC_derivZ_laws hX hz
  have hXzb_Xzb : hermInnerC (derivZbar X z) (derivZbar X z) = 0 := by
    have hcon := hconjX
    have hev : (derivZbar X z) = (derivZ X z)ᴴ := hcon.symm
    have h1 : hermInnerC (derivZbar X z) (derivZbar X z) =
        star (hermInnerC (derivZ X z) (derivZ X z)) := by
      have huH : (partialU X z).IsHermitian :=
        isHermitian_fderiv_local hX.1 (hX.2.1.differentiableOn (by norm_num))
          (fun w hw ↦ (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1) hz 1
      have hvH : (partialV X z).IsHermitian :=
        isHermitian_fderiv_local hX.1 (hX.2.1.differentiableOn (by norm_num))
          (fun w hw ↦ (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1) hz Complex.I
      rw [derivZbar_eq_partialU_add_partialV, derivZ_eq_partialU_sub_partialV]
      have hadd : (2 : ℂ)⁻¹ • (partialU X z + Complex.I • partialV X z) =
          (2 : ℂ)⁻¹ • partialU X z + ((2 : ℂ)⁻¹ * Complex.I) • partialV X z := by module
      have hsub : (2 : ℂ)⁻¹ • (partialU X z - Complex.I • partialV X z) =
          (2 : ℂ)⁻¹ • partialU X z + (-(2 : ℂ)⁻¹ * Complex.I) • partialV X z := by module
      rw [hadd, hsub]
      simp only [hermInnerC_add_left, hermInnerC_add_right, hermInnerC_smul_left,
        hermInnerC_smul_right, hermInnerC_of_isHermitian huH huH,
        hermInnerC_of_isHermitian huH hvH, hermInnerC_of_isHermitian hvH huH,
        hermInnerC_of_isHermitian hvH hvH, star_add, star_mul, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I, map_neg, map_inv₀, map_ofNat]
      ring
    rw [h1, hXzz, star_zero]
  have hterm1 : hermInnerC (derivZbar G z) (derivZZ X z) =
      -(meanCurvature X G ω z : ℂ) * realDerivZ ω z * ((Real.exp (2 * ω z) : ℝ) : ℂ) := by
    rw [hGzb, gaussWeingarten_ZZ hX hG hz, hermInnerC_sub_left, hermInnerC_add_right,
      hermInnerC_add_right, hermInnerC_smul_left, hermInnerC_smul_right,
      hermInnerC_smul_left, hermInnerC_smul_right, hermInnerC_smul_left, hermInnerC_smul_right,
      hermInnerC_smul_left, hermInnerC_smul_right, hXzb_X, hXz_X,
      hermInnerC_comm (derivZbar X z) (derivZ X z), hXz_Xzb, hXzz]
    ring
  have hev_inner : (fun w ↦ hermInnerC (G w) (derivZZbar X w)) =ᶠ[𝓝 z]
      fun w ↦ ((meanCurvature X G ω w : ℂ) / 2) * ((Real.exp (2 * ω w) : ℝ) : ℂ) := by
    filter_upwards [hX.1.mem_nhds hz] with w hw
    have hgw := gaussWeingarten_ZZbar hX hG hw
    have hGX : hermInnerC (G w) (X w) = 1 := by
      rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG w hw).1).1
        (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1, (hG w hw).2.2.2, Complex.ofReal_one]
    have hGG : hermInnerC (G w) (G w) = 0 := by
      rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG w hw).1).1
        (mem_lightConeNeg_iff.mp (hG w hw).1).1,
        (mem_lightConeNeg_iff.mp (hG w hw).1).2.1, Complex.ofReal_zero]
    rw [hgw, hermInnerC_sub_right, hermInnerC_smul_right, hermInnerC_smul_right, hGX, hGG]
    push_cast; ring
  have hdiff_lhs := derivZ_hermInnerC hGd hDzzb_d
  have hGz_zzb : hermInnerC (derivZ G z) (derivZZbar X z) = 0 := by
    have hGX : hermInnerC (X z) (G z) = 1 := by
      rw [hermInnerC_of_isHermitian (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1
        (mem_lightConeNeg_iff.mp (hG z hz).1).1, hermInner_comm,
        (hG z hz).2.2.2, Complex.ofReal_one]
    rw [gaussWeingarten_G_Z hX hG hGcd hz, gaussWeingarten_ZZbar hX hG hz,
      hermInnerC_sub_left, hermInnerC_sub_right, hermInnerC_sub_right,
      hermInnerC_smul_left, hermInnerC_smul_right, hermInnerC_smul_left, hermInnerC_smul_right,
      hermInnerC_smul_left, hermInnerC_smul_right, hermInnerC_smul_left, hermInnerC_smul_right,
      hXz_X, hXzb_X, hermInnerC_comm (derivZ X z) (G z), hG_Xz,
      hermInnerC_comm (derivZbar X z) (G z), hG_Xzb]
    ring
  have hHc_d : DifferentiableAt ℝ (fun w ↦ (meanCurvature X G ω w : ℂ) / 2) z := by
    have heq : (fun w ↦ (meanCurvature X G ω w : ℂ) / 2) =
        fun w ↦ ((2⁻¹ : ℝ) : ℂ) * ofRealCLM (meanCurvature X G ω w) := funext fun w ↦ by
      rw [ofRealCLM_apply]; push_cast; ring
    rw [heq]
    exact (ofRealCLM.differentiableAt.comp z hHd).const_mul _
  have hexp_d : DifferentiableAt ℝ (fun w ↦ ((Real.exp (2 * ω w) : ℝ) : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z
      ((Real.differentiable_exp.differentiableAt.comp z (hωd.const_mul 2)))
  have hprod_z :
      derivZ (fun w ↦ ((meanCurvature X G ω w : ℂ) / 2) * ((Real.exp (2 * ω w) : ℝ) : ℂ)) z =
        (realDerivZ (meanCurvature X G ω) z / 2 +
          (meanCurvature X G ω z : ℂ) * realDerivZ ω z) * ((Real.exp (2 * ω z) : ℝ) : ℂ) := by
    rw [derivZ_mul hHc_d hexp_d]
    have h1 : derivZ (fun w ↦ (meanCurvature X G ω w : ℂ) / 2) z =
        realDerivZ (meanCurvature X G ω) z / 2 := by
      have heq : (fun w ↦ (meanCurvature X G ω w : ℂ) / 2) =
          fun w ↦ (2 : ℂ)⁻¹ • (meanCurvature X G ω w : ℂ) := funext fun _ ↦ by
        simp only [smul_eq_mul]; ring
      rw [heq, derivZ_const_smul, ← realDerivZ_def]; simp only [smul_eq_mul]; ring
    have h2 : derivZ (fun w ↦ ((Real.exp (2 * ω w) : ℝ) : ℂ)) z =
        (Real.exp (2 * ω z) : ℂ) * (2 * realDerivZ ω z) := by
      rw [← realDerivZ_def, realDerivZ_exp (hωd.const_mul 2), realDerivZ_const_mul]
      push_cast; ring
    rw [h1, h2]; ring
  have hterm2 : hermInnerC (G z) (derivZbar (derivZZ X) z) =
      (realDerivZ (meanCurvature X G ω) z / 2 +
        (meanCurvature X G ω z : ℂ) * realDerivZ ω z) * ((Real.exp (2 * ω z) : ℝ) : ℂ) := by
    have hcomm : derivZbar (derivZZ X) z = derivZ (derivZZbar X) z :=
      (derivZ_derivZbar_comm hDz_cd2).symm
    rw [hcomm]
    rw [Filter.EventuallyEq.derivZ_eq hev_inner, hprod_z, hGz_zzb, zero_add] at hdiff_lhs
    exact hdiff_lhs.symm
  rw [hQzb, hterm1, hterm2]
  have hexp_cancel : ((Real.exp (2 * ω z) : ℝ) : ℂ) * ((Real.exp (-2 * ω z) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show 2 * ω z + -2 * ω z = 0 by ring,
      Real.exp_zero, Complex.ofReal_one]
  calc realDerivZ (meanCurvature X G ω) z
      = realDerivZ (meanCurvature X G ω) z *
          (((Real.exp (2 * ω z) : ℝ) : ℂ) * ((Real.exp (-2 * ω z) : ℝ) : ℂ)) := by
        rw [hexp_cancel, mul_one]
    _ = _ := by ring

/-- If `X` has constant mean curvature on an open set `U`, then its Hopf differential `Q` is
complex differentiable (holomorphic) on `U` (Section 2.4). -/
theorem differentiableOn_hopfDiff_of_isCMCSurfaceOn {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {H₀ : ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    (hG : IsLightlikeGaussMapOn X G U) (hGcd : ContDiffOn ℝ 2 G U)
    (hcmc : IsCMCSurfaceOn X G ω H₀ U) : DifferentiableOn ℂ (hopfDiff X G) U := by
  intro z hz
  have hGd : DifferentiableAt ℝ G z :=
    (hGcd.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hz)
  obtain ⟨hDzz_d, _, _⟩ := differentiableAt_derivZZ_and_derivZZbar hX.1 hX.2.1 hz
  have hQd : DifferentiableAt ℝ (hopfDiff X G) z := by
    have hGe : ∀ i j, DifferentiableAt ℝ (fun w ↦ G w i j) z := fun i j ↦
      (differentiableAt_pi.mp ((differentiableAt_pi.mp hGd) i)) j
    have hDe : ∀ i j, DifferentiableAt ℝ (fun w ↦ derivZZ X w i j) z := fun i j ↦
      (differentiableAt_pi.mp ((differentiableAt_pi.mp hDzz_d) i)) j
    have heq : hopfDiff X G = fun w ↦ -(1 / 2 : ℂ) * (G w 0 0 * derivZZ X w 1 1 +
        G w 1 1 * derivZZ X w 0 0 - G w 0 1 * derivZZ X w 1 0 -
        G w 1 0 * derivZZ X w 0 1) := by
      ext w; exact hermInnerC_eq_entries (G w) (derivZZ X w)
    rw [heq]; fun_prop
  have hev_H : meanCurvature X G ω =ᶠ[𝓝 z] fun _ ↦ H₀ :=
    Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦ hcmc w hw
  have hHz0 : realDerivZ (meanCurvature X G ω) z = 0 := by
    rw [Filter.EventuallyEq.realDerivZ_eq hev_H, realDerivZ_const]
  have hcod := codazzi_equation hX hG hGcd hz
  rw [hHz0] at hcod
  have hexp_ne : ((Real.exp (-2 * ω z) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hQzb0 : derivZbar (hopfDiff X G) z = 0 := by
    have h1 := (mul_eq_zero.mp hcod.symm).resolve_right hexp_ne
    exact (mul_eq_zero.mp h1).resolve_left two_ne_zero
  exact ((differentiableAt_complex_iff_derivZbar_eq_zero hQd).mpr hQzb0).differentiableWithinAt

/-- On a connected open set `U`, `hopfDiff X G` is holomorphic on `U` if and only if `X` has
constant mean curvature on `U` (Section 2.4). -/
theorem differentiableOn_hopfDiff_iff_isCMCSurfaceOn {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    (hG : IsLightlikeGaussMapOn X G U) (hGcd : ContDiffOn ℝ 2 G U) (hUc : IsPreconnected U) :
    DifferentiableOn ℂ (hopfDiff X G) U ↔ ∃ H₀ : ℝ, IsCMCSurfaceOn X G ω H₀ U := by
  refine ⟨fun hQ ↦ ?_, fun ⟨H₀, hcmc⟩ ↦ differentiableOn_hopfDiff_of_isCMCSurfaceOn hX hG hGcd hcmc⟩
  by_cases hUne : U.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hUne
    have hHd : DifferentiableOn ℝ (meanCurvature X G ω) U :=
      differentiableOn_meanCurvature_of_contDiffOn hX hGcd
    have hf0 : ∀ z ∈ U, fderiv ℝ (meanCurvature X G ω) z = 0 := by
      intro z hz
      have hQat : DifferentiableAt ℂ (hopfDiff X G) z := hQ.differentiableAt (hX.1.mem_nhds hz)
      have hQzb0 : derivZbar (hopfDiff X G) z = 0 := derivZbar_eq_zero_of_differentiableAt hQat
      have hHz0 : realDerivZ (meanCurvature X G ω) z = 0 := by
        rw [codazzi_equation hX hG hGcd hz, hQzb0, mul_zero, zero_mul]
      rw [realDerivZ_eq_fderiv] at hHz0
      have hsum : ((fderiv ℝ (meanCurvature X G ω) z 1 : ℂ) -
          Complex.I * (fderiv ℝ (meanCurvature X G ω) z Complex.I : ℂ)) = 0 := by
        linear_combination 2 * hHz0
      have hre := congrArg Complex.re hsum
      have him := congrArg Complex.im hsum
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, Complex.sub_im, Complex.mul_im,
        one_mul, Complex.zero_im] at hre him
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
        apply Complex.ext <;> simp
      rw [hv, map_add, map_smul, map_smul, hre, show fderiv ℝ (meanCurvature X G ω) z Complex.I = 0
        from by linarith]
      simp
    refine ⟨meanCurvature X G ω z₀, fun z hz ↦ ?_⟩
    exact hX.1.is_const_of_fderiv_eq_zero hUc hHd hf0 hz hz₀
  · rw [Set.not_nonempty_iff_eq_empty] at hUne
    subst hUne
    exact ⟨0, fun _ h ↦ False.elim h⟩

/-- For any ZMC surface, the conformal factor `ω` is harmonic (`Δω = 0`), so the induced metric
`e^{2ω}(du² + dv²)` is flat (Section 2.4). -/
theorem complexLaplacian_eq_zero_of_isZMCSurfaceOn {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    (hG : IsLightlikeGaussMapOn X G U) (hZMC : IsZMCSurfaceOn X G ω U) {z : ℂ} (hz : z ∈ U) :
    TauCeti.RiemannSurface.complexLaplacian ω z = 0 := by
  have hωcd2 : ContDiffAt ℝ 2 ω z := hX.2.2.1.contDiffAt (hX.1.mem_nhds hz)
  rw [complexLaplacian_eq_four_mul_realDerivZZbar hωcd2,
    realDerivZZbar_eq_zero_of_isZMCSurfaceOn hX hG hZMC hz, mul_zero]

end CodazziEquation

/-! ### 2. Second Fundamental Form of a Horosphere Graph (`\eqref{Eq:202601180922AM}`) -/

section HorosphereSecondFundForm

/-- **Second fundamental form of a horosphere graph (`\eqref{Eq:202601180922AM}`)**:
for a `C³` positive height function `τ` on an open set `U ⊆ ℂ`, the second fundamental form of
`X(z) = Φ(z, τ(z))` is
`((τ_u² + τ_v²) / (2 τ²)) I₂ - τ⁻¹ (τ_{ij})`. -/
theorem secondFundForm_horosphereGraph {τ : ℂ → ℝ} {U : Set ℂ}
    (hτ : IsHorosphereGraphOn τ U) (hτ3 : ContDiffOn ℝ 3 τ U) {z : ℂ} (hz : z ∈ U) :
    secondFundForm (horosphereGraph τ) (graphGaussMap τ) z =
      (((fderiv ℝ τ z 1 ^ 2 + fderiv ℝ τ z Complex.I ^ 2) / (2 * τ z ^ 2)) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
        (τ z)⁻¹ •
          Matrix.of ![![fderiv ℝ (fderiv ℝ τ) z 1 1, fderiv ℝ (fderiv ℝ τ) z 1 Complex.I],
            ![fderiv ℝ (fderiv ℝ τ) z 1 Complex.I,
              fderiv ℝ (fderiv ℝ τ) z Complex.I Complex.I]] := by
  obtain ⟨hUo, hτcd2, hτpos⟩ := isHorosphereGraphOn_iff.mp hτ
  have hτz : 0 < τ z := hτpos z hz
  have hτne : τ z ≠ 0 := hτz.ne'
  have hconf := isConformalLightConeImmersionOn_horosphereGraph hUo hτ3 hτpos
  have hG := isLightlikeGaussMapOn_graphGaussMap hτ
  have hXcd2 : ContDiffAt ℝ 2 (horosphereGraph τ) z :=
    (hconf.2.1.contDiffAt (hUo.mem_nhds hz)).of_le (by norm_num)
  have hτcd2_at : ContDiffAt ℝ 2 τ z := hτcd2.contDiffAt (hUo.mem_nhds hz)
  have hHerm2 :
      (partialUU (horosphereGraph τ) z).IsHermitian ∧
      (partialUV (horosphereGraph τ) z).IsHermitian ∧
      (partialVV (horosphereGraph τ) z).IsHermitian := by
    have hXH_ev : ∀ᶠ w in 𝓝 z, (horosphereGraph τ w).IsHermitian :=
      Filter.Eventually.mono (hUo.mem_nhds hz) fun w hw ↦
        (mem_lightConePos_iff.mp (hconf.2.2.2.1 w hw)).1
    have hXd_ev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ (horosphereGraph τ) w :=
      (hXcd2.eventually (by norm_num)).mono fun w hw ↦ hw.differentiableAt (by norm_num)
    have h1H (v : ℂ) : ∀ᶠ w in 𝓝 z, (fderiv ℝ (horosphereGraph τ) w v).IsHermitian := by
      filter_upwards [hXH_ev.eventually_nhds, hXd_ev] with w hHw hdw
      have hstar : (fun y ↦ star (horosphereGraph τ y)) =ᶠ[𝓝 w] horosphereGraph τ :=
        hHw.mono fun y hy ↦ hy.eq
      have hcomp := (starL ℝ).hasFDerivAt.comp w hdw.hasFDerivAt
      have hfd := hstar.fderiv_eq.symm.trans hcomp.fderiv
      have hv := congrArg (fun L : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ ↦ L v) hfd
      exact Matrix.isHermitian_iff_isSelfAdjoint.mpr hv.symm
    have h1d (v : ℂ) : DifferentiableAt ℝ (fun w ↦ fderiv ℝ (horosphereGraph τ) w v) z :=
      ((hXcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
        (differentiableAt_const v)
    have hderivH {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
        (hF_ev : ∀ᶠ w in 𝓝 z, (F w).IsHermitian) (hFd : DifferentiableAt ℝ F z) (v : ℂ) :
        (fderiv ℝ F z v).IsHermitian := by
      have hstar : (fun y ↦ star (F y)) =ᶠ[𝓝 z] F := hF_ev.mono fun y hy ↦ hy.eq
      have hcomp := (starL ℝ).hasFDerivAt.comp z hFd.hasFDerivAt
      have hfd := hstar.fderiv_eq.symm.trans hcomp.fderiv
      have hv := congrArg (fun L : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ ↦ L v) hfd
      exact Matrix.isHermitian_iff_isSelfAdjoint.mpr hv.symm
    refine ⟨?_, ?_, ?_⟩
    · rw [partialUU_def, partialU_def]; exact hderivH (h1H 1) (h1d 1) 1
    · rw [partialUV_def, partialU_def]; exact hderivH (h1H Complex.I) (h1d Complex.I) 1
    · rw [partialVV_def, partialV_def]; exact hderivH (h1H Complex.I) (h1d Complex.I) Complex.I
  obtain ⟨huuH, huvH, hvvH⟩ := hHerm2
  have hGH : (graphGaussMap τ z).IsHermitian := (mem_lightConeNeg_iff.mp (hG z hz).1).1
  set A00 : ℝ := hermInner (graphGaussMap τ z) (partialUU (horosphereGraph τ) z)
  set A01 : ℝ := hermInner (graphGaussMap τ z) (partialUV (horosphereGraph τ) z)
  set A11 : ℝ := hermInner (graphGaussMap τ z) (partialVV (horosphereGraph τ) z)
  have huuC : hermInnerC (graphGaussMap τ z) (partialUU (horosphereGraph τ) z) = (A00 : ℂ) :=
    hermInnerC_of_isHermitian hGH huuH
  have huvC : hermInnerC (graphGaussMap τ z) (partialUV (horosphereGraph τ) z) = (A01 : ℂ) :=
    hermInnerC_of_isHermitian hGH huvH
  have hvvC : hermInnerC (graphGaussMap τ z) (partialVV (horosphereGraph τ) z) = (A11 : ℂ) :=
    hermInnerC_of_isHermitian hGH hvvH
  have hQ_eq := hopfDiff_horosphereGraph hτ hz
  rw [hopfDiff_def, derivZZ_eq_partialUU_sub_partialVV_sub_partialUV hXcd2, hermInnerC_smul_right,
    hermInnerC_sub_right, hermInnerC_sub_right, hermInnerC_smul_right, huuC, huvC, hvvC,
    realDerivZZ_eq_sndFDeriv hτcd2_at] at hQ_eq
  have hQre := congrArg Complex.re hQ_eq
  have hQim := congrArg Complex.im hQ_eq
  simp only [Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.neg_re, Complex.neg_im,
    mul_zero, sub_zero, zero_mul, add_zero, zero_add, normSq_ofNat] at hQre hQim
  have hdiff_A : A00 - A11 =
      -(fderiv ℝ (fderiv ℝ τ) z 1 1 - fderiv ℝ (fderiv ℝ τ) z Complex.I Complex.I) / τ z := by
    field_simp [hτne] at hQre ⊢; linarith
  have hA01_eq : A01 = -fderiv ℝ (fderiv ℝ τ) z 1 Complex.I / τ z := by
    field_simp [hτne] at hQim ⊢; linarith
  have hH_eq := meanCurvature_horosphereGraph hτ hτ3 hz
  rw [meanCurvature_def, derivZZbar_eq_partialUU_add_partialVV hXcd2, hermInnerC_smul_right,
    hermInnerC_add_right, huuC, hvvC, realDerivZZbar_log hτz hτcd2_at,
    realDerivZZbar_eq_sndFDeriv hτcd2_at, norm_realDerivZ_sq] at hH_eq
  have hexp_eq : Real.exp (-2 * -Real.log (τ z)) = (τ z) ^ 2 := by
    rw [show -2 * -Real.log (τ z) = Real.log ((τ z) ^ 2) by rw [Real.log_pow]; ring,
      Real.exp_log (sq_pos_of_pos hτz)]
  rw [hexp_eq] at hH_eq
  simp only [Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    add_zero, normSq_ofNat] at hH_eq
  have hsum_A : A00 + A11 =
      (fderiv ℝ τ z 1 ^ 2 + fderiv ℝ τ z Complex.I ^ 2) / τ z ^ 2 -
        (fderiv ℝ (fderiv ℝ τ) z 1 1 + fderiv ℝ (fderiv ℝ τ) z Complex.I Complex.I) / τ z := by
    field_simp [hτne] at hH_eq ⊢; linarith
  have hA00_eq : A00 =
      (fderiv ℝ τ z 1 ^ 2 + fderiv ℝ τ z Complex.I ^ 2) / (2 * τ z ^ 2) -
        (τ z)⁻¹ * fderiv ℝ (fderiv ℝ τ) z 1 1 := by
    calc A00 = ((A00 + A11) + (A00 - A11)) / 2 := by ring
      _ = ((fderiv ℝ τ z 1 ^ 2 + fderiv ℝ τ z Complex.I ^ 2) / τ z ^ 2 -
          (fderiv ℝ (fderiv ℝ τ) z 1 1 + fderiv ℝ (fderiv ℝ τ) z Complex.I Complex.I) / τ z +
          (-(fderiv ℝ (fderiv ℝ τ) z 1 1 - fderiv ℝ (fderiv ℝ τ) z Complex.I Complex.I) / τ z)) /
          2 := by rw [hsum_A, hdiff_A]
      _ = _ := by field_simp [hτne]; ring
  have hA11_eq : A11 =
      (fderiv ℝ τ z 1 ^ 2 + fderiv ℝ τ z Complex.I ^ 2) / (2 * τ z ^ 2) -
        (τ z)⁻¹ * fderiv ℝ (fderiv ℝ τ) z Complex.I Complex.I := by
    calc A11 = ((A00 + A11) - (A00 - A11)) / 2 := by ring
      _ = ((fderiv ℝ τ z 1 ^ 2 + fderiv ℝ τ z Complex.I ^ 2) / τ z ^ 2 -
          (fderiv ℝ (fderiv ℝ τ) z 1 1 + fderiv ℝ (fderiv ℝ τ) z Complex.I Complex.I) / τ z -
          (-(fderiv ℝ (fderiv ℝ τ) z 1 1 - fderiv ℝ (fderiv ℝ τ) z Complex.I Complex.I) / τ z)) /
          2 := by rw [hsum_A, hdiff_A]
      _ = _ := by field_simp [hτne]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [secondFundForm_def, A00, A01, A11, hA00_eq, hA01_eq, hA11_eq, div_eq_inv_mul, mul_comm]

end HorosphereSecondFundForm

/-! ### 3. Totally Umbilic and Totally Geodesic Hyperplane Graphs -/

section HyperplaneUmbilics

private lemma fderiv_hyperplaneHeight (a b c d : ℝ) :
    fderiv ℝ (hyperplaneHeight a b c d) = fun w : ℂ ↦
      (2 * a * w.re + c) • Complex.reCLM + (2 * a * w.im + d) • Complex.imCLM := by
  have hτ_eq : hyperplaneHeight a b c d =
      fun w : ℂ ↦ a * (w.re ^ 2 + w.im ^ 2) + b + c * w.re + d * w.im := by
    ext w
    simp only [hyperplaneHeight_def, Complex.sq_norm, Complex.normSq_apply]; ring
  ext w v
  have hd : HasFDerivAt (hyperplaneHeight a b c d) ((2 * a * w.re + c) • Complex.reCLM +
      (2 * a * w.im + d) • Complex.imCLM) w := by
    rw [hτ_eq]
    have hre : HasFDerivAt (fun y : ℂ ↦ y.re) Complex.reCLM w := Complex.reCLM.hasFDerivAt
    have him : HasFDerivAt (fun y : ℂ ↦ y.im) Complex.imCLM w := Complex.imCLM.hasFDerivAt
    have h1 := ((((hre.pow 2).add (him.pow 2)).const_mul a).add (hasFDerivAt_const b w)).add
      (hre.const_mul c) |>.add (him.const_mul d)
    convert h1 using 1
    ext u; simp; ring
  rw [hd.fderiv]

private lemma sndFDeriv_hyperplaneHeight (a b c d : ℝ) (z : ℂ) :
    fderiv ℝ (fderiv ℝ (hyperplaneHeight a b c d)) z =
      (2 * a) • (Complex.reCLM.smulRight Complex.reCLM +
        Complex.imCLM.smulRight Complex.imCLM) := by
  have hd : HasFDerivAt (fderiv ℝ (hyperplaneHeight a b c d))
      ((2 * a) • (Complex.reCLM.smulRight Complex.reCLM +
        Complex.imCLM.smulRight Complex.imCLM)) z := by
    rw [fderiv_hyperplaneHeight a b c d]
    have hre : HasFDerivAt (fun y : ℂ ↦ 2 * a * y.re + c) ((2 * a) • Complex.reCLM) z := by
      simpa [smul_smul] using (Complex.reCLM.hasFDerivAt.const_mul (2 * a)).add_const c
    have him : HasFDerivAt (fun y : ℂ ↦ 2 * a * y.im + d) ((2 * a) • Complex.imCLM) z := by
      simpa [smul_smul] using (Complex.imCLM.hasFDerivAt.const_mul (2 * a)).add_const d
    convert (hre.smul_const Complex.reCLM).add (him.smul_const Complex.imCLM) using 1
    ext u v; simp; ring
  exact hd.fderiv

/-- For any hyperplane graph `τ = hyperplaneHeight a b c d`, `τ_{zz} = 0` everywhere on `ℂ`. -/
theorem realDerivZZ_hyperplaneHeight (a b c d : ℝ) (z : ℂ) :
    realDerivZZ (hyperplaneHeight a b c d) z = 0 := by
  have hcd : ContDiff ℝ 2 (hyperplaneHeight a b c d) :=
    (contDiff_hyperplaneHeight a b c d).of_le le_top
  rw [realDerivZZ_eq_sndFDeriv hcd.contDiffAt, sndFDeriv_hyperplaneHeight a b c d z]
  simp

/-- **Hopf differential of any hyperplane graph (`Section 3.1`, line 396)**:
wherever `0 < hyperplaneHeight a b c d z`, the Hopf differential vanishes (`Q = 0`). -/
theorem hopfDiff_hyperplaneHeight (a b c d : ℝ) {z : ℂ} (hz : 0 < hyperplaneHeight a b c d z) :
    hopfDiff (horosphereGraph (hyperplaneHeight a b c d))
      (graphGaussMap (hyperplaneHeight a b c d)) z = 0 := by
  have hcd : ContDiff ℝ 2 (hyperplaneHeight a b c d) :=
    (contDiff_hyperplaneHeight a b c d).of_le le_top
  have hopen : IsOpen { w : ℂ | 0 < hyperplaneHeight a b c d w } :=
    isOpen_lt continuous_const hcd.continuous
  have hτ_on : IsHorosphereGraphOn (hyperplaneHeight a b c d)
      { w : ℂ | 0 < hyperplaneHeight a b c d w } :=
    isHorosphereGraphOn_iff.mpr ⟨hopen, hcd.contDiffOn, fun _ hw ↦ hw⟩
  rw [hopfDiff_horosphereGraph hτ_on hz, realDerivZZ_hyperplaneHeight, neg_zero, zero_div]

/-- Every hyperplane graph (sphere, horosphere, or hypersphere in half-space coordinates) is
totally umbilic on its positivity domain `{z : ℂ | 0 < hyperplaneHeight a b c d z}`. -/
theorem isTotallyUmbilicOn_hyperplaneHeight (a b c d : ℝ) :
    IsTotallyUmbilicOn (horosphereGraph (hyperplaneHeight a b c d))
      (graphGaussMap (hyperplaneHeight a b c d)) { z : ℂ | 0 < hyperplaneHeight a b c d z } :=
  fun _ hz ↦ hopfDiff_hyperplaneHeight a b c d hz

/-- Every lightlike hyperplane graph (`(L-i)` or `(L-ii)`, i.e. `-4ab + c² + d² = 0`) is totally
geodesic (`secondFundForm = 0`) on its positivity domain (Sections 1 & 3.1). -/
theorem isTotallyGeodesicOn_hyperplaneHeight_of_lightlike {a b c d : ℝ}
    (hlight : -4 * a * b + c ^ 2 + d ^ 2 = 0) :
    IsTotallyGeodesicOn (horosphereGraph (hyperplaneHeight a b c d))
      (graphGaussMap (hyperplaneHeight a b c d)) { z : ℂ | 0 < hyperplaneHeight a b c d z } := by
  intro z hz
  let τ := hyperplaneHeight a b c d
  have hcd : ContDiff ℝ 2 τ := (contDiff_hyperplaneHeight a b c d).of_le le_top
  have hcd3 : ContDiff ℝ 3 τ := (contDiff_hyperplaneHeight a b c d).of_le le_top
  have hopen : IsOpen { w : ℂ | 0 < τ w } := isOpen_lt continuous_const hcd.continuous
  have hτ_on : IsHorosphereGraphOn τ { w : ℂ | 0 < τ w } :=
    isHorosphereGraphOn_iff.mpr ⟨hopen, hcd.contDiffOn, fun _ hw ↦ hw⟩
  rw [secondFundForm_horosphereGraph hτ_on hcd3.contDiffOn hz]
  have hf1 := fderiv_hyperplaneHeight a b c d
  have hf2 := sndFDeriv_hyperplaneHeight a b c d z
  have hu : fderiv ℝ τ z 1 = 2 * a * z.re + c := by rw [hf1]; simp
  have hv : fderiv ℝ τ z Complex.I = 2 * a * z.im + d := by rw [hf1]; simp
  have huu : fderiv ℝ (fderiv ℝ τ) z 1 1 = 2 * a := by rw [hf2]; simp
  have huv : fderiv ℝ (fderiv ℝ τ) z 1 Complex.I = 0 := by rw [hf2]; simp
  have hvv : fderiv ℝ (fderiv ℝ τ) z Complex.I Complex.I = 2 * a := by rw [hf2]; simp
  have hτz : τ z = a * (z.re ^ 2 + z.im ^ 2) + b + c * z.re + d * z.im := by
    simp only [τ, hyperplaneHeight_def, Complex.sq_norm, Complex.normSq_apply]; ring
  have hgrad : fderiv ℝ τ z 1 ^ 2 + fderiv ℝ τ z Complex.I ^ 2 = 4 * a * τ z := by
    rw [hu, hv, hτz]; linarith
  have hτne : τ z ≠ 0 := hz.ne'
  rw [hgrad, huu, huv, hvv]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hτne] <;> ring

/-- Every parallel horosphere `horosphereGraph (fun _ ↦ t₀)` (`t₀ > 0`) is totally geodesic on
all of `ℂ`. -/
theorem isTotallyGeodesicOn_horosphereGraph_const {t₀ : ℝ} (ht₀ : 0 < t₀) :
    IsTotallyGeodesicOn (horosphereGraph (fun _ ↦ t₀))
      (graphGaussMap (fun _ ↦ t₀)) Set.univ := by
  have hlight : -4 * (0 : ℝ) * t₀ + 0 ^ 2 + 0 ^ 2 = 0 := by ring
  have hsub := isTotallyGeodesicOn_hyperplaneHeight_of_lightlike hlight
  have heq_f : hyperplaneHeight 0 t₀ 0 0 = fun _ : ℂ ↦ t₀ := by
    ext z; simp [hyperplaneHeight_def]
  have heq_dom : { z : ℂ | 0 < hyperplaneHeight 0 t₀ 0 0 z } = Set.univ := by
    ext z; simp [heq_f, ht₀]
  rw [heq_dom, heq_f] at hsub
  exact hsub

/-- **Counterexample to the timelike/spacelike swap at `BernsteinTypeTheoremsInLightCone.tex`
line 527**: line 527 states that the hyperplane `Π` is timelike if and only if `H < 0`; however,
for `a = b = 1`, `c = d = 0`, the hyperplane `lorentzHyperplane (hyperplaneNormal 1 1 0 0) 1`
has entire horosphere graph of constant mean curvature `H = -2 < 0`, while its normal vector
satisfies `⟨\vec{n}, \vec{n}⟩ = -4 < 0` (so `Π` is spacelike, not timelike). -/
theorem not_hyperplane_timelike_iff_meanCurvature_neg :
    ¬ (∀ a b c d : ℝ, IsEntireHorosphereGraph (hyperplaneHeight a b c d) →
        ((∀ z : ℂ, meanCurvature (horosphereGraph (hyperplaneHeight a b c d))
            (graphGaussMap (hyperplaneHeight a b c d))
            (fun w ↦ -Real.log (hyperplaneHeight a b c d w)) z < 0) ↔
          0 < hermInner (hyperplaneNormal a b c d) (hyperplaneNormal a b c d))) := by
  intro h
  have hent : IsEntireHorosphereGraph (hyperplaneHeight 1 1 0 0) :=
    (isEntireHorosphereGraph_hyperplaneHeight_iff 1 1 0 0).mpr (Or.inl ⟨one_pos, by norm_num⟩)
  have hiff := h 1 1 0 0 hent
  have hneg : ∀ z : ℂ, meanCurvature (horosphereGraph (hyperplaneHeight 1 1 0 0))
      (graphGaussMap (hyperplaneHeight 1 1 0 0))
      (fun w ↦ -Real.log (hyperplaneHeight 1 1 0 0 w)) z < 0 := fun z ↦ by
    have hpos : 0 < hyperplaneHeight 1 1 0 0 z := (isEntireHorosphereGraph_iff.mp hent).2 z
    rw [meanCurvature_hyperplaneHeight 1 1 0 0 hpos]
    norm_num
  have htimelike := hiff.mp hneg
  rw [hermInner_hyperplaneNormal_self] at htimelike
  norm_num at htimelike

end HyperplaneUmbilics

end Papers.arxiv_2603_17727
