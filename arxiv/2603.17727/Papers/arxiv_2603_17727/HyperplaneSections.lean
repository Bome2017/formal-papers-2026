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

/-!
# Hyperplane Sections, Totally Umbilic Surfaces, and Horosphere Congruence in $\mathbb{Q}^3_+$

Formalization of Section 3.1 (`\label{Spheres}`) of `arXiv:2603.17727v1`:

1. **Totally umbilic and totally geodesic surfaces**: Proposition 3.2
   (`\label{Prop:202601150810PM}`), showing that any connected totally umbilic conformal spacelike
   surface in $\mathbb{Q}^3_+$ has constant mean curvature $H$ and lies in a lightlike hyperplane
   ($H = 0$, horosphere), spacelike hyperplane ($H < 0$, sphere), or timelike hyperplane
   ($H > 0$, hypersphere), and that any connected totally geodesic surface lies in a horosphere.
2. **Congruence of parallel horospheres**: explicit $\mathrm{SL}(2, \mathbb{C})$ diagonal scaling
   `\eqref{Eq:202601260727PM}` mapping the standard horosphere $\Pi_1 \cap \mathbb{Q}^3_+$ onto
   every parallel horosphere $\Pi_t \cap \mathbb{Q}^3_+$ ($t > 0$).

## Main declarations

* `IsTotallyUmbilicOn`, `IsTotallyGeodesicOn`,
  `isTotallyUmbilicOn_and_isZMCSurfaceOn_of_isTotallyGeodesicOn`,
  `totallyUmbilic_classification`, `totallyGeodesic_classification`: Proposition 3.2.
* `diagScaleSL2`, `sl2Action_diagScaleSL2_halfSpaceBase`,
  `areCongruentInLightCone_parallelHorosphere`: congruence of parallel horospheres.

## Source correspondence

* `BernsteinTypeTheoremsInLightCone.tex` (`arXiv:2603.17727v1`),
  Section 3.1 (`\label{Spheres}`):
  - `\label{Prop:202601150810PM}`: `IsTotallyUmbilicOn`, `IsTotallyGeodesicOn`,
    `totallyUmbilic_classification`, `totallyGeodesic_classification`.
  - `\eqref{Eq:202601260727PM}`: `diagScaleSL2`, `sl2Action_diagScaleSL2_halfSpaceBase`,
    `areCongruentInLightCone_parallelHorosphere`.

-/

public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2603_17727

/-! ### 1. Totally Umbilic and Totally Geodesic Surfaces (Proposition 3.2) -/

section TotallyUmbilic

private lemma isHermitian_fderiv_of_isHermitian {X : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {z : ℂ} (hH : ∀ᶠ w in 𝓝 z, (X w).IsHermitian) (hXd : DifferentiableAt ℝ X z) (v : ℂ) :
    (fderiv ℝ X z v).IsHermitian := by
  have hstar_eq : (fun w ↦ star (X w)) =ᶠ[𝓝 z] X := hH.mono fun w hw ↦ hw.eq
  have hcomp : HasFDerivAt (fun w ↦ star (X w))
      ((starL ℝ).toContinuousLinearMap.comp (fderiv ℝ X z)) z :=
    (starL ℝ).hasFDerivAt.comp z hXd.hasFDerivAt
  have hfd : fderiv ℝ X z =
      (starL ℝ).toContinuousLinearMap.comp (fderiv ℝ X z) :=
    hstar_eq.fderiv_eq.symm.trans hcomp.fderiv
  have hv := congrArg (fun L : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ ↦ L v) hfd
  exact Matrix.isHermitian_iff_isSelfAdjoint.mpr hv.symm

/-- A conformal spacelike surface `X` with lightlike Gauss map `G` is *totally umbilic* on `U` if
its Hopf differential `hopfDiff X G` vanishes identically on `U`. -/
@[expose] def IsTotallyUmbilicOn (X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (U : Set ℂ) : Prop :=
  ∀ z ∈ U, hopfDiff X G z = 0

/-- A conformal spacelike surface `X` with lightlike Gauss map `G` is *totally geodesic* on `U` if
its second fundamental form `secondFundForm X G` vanishes identically on `U`. -/
@[expose] def IsTotallyGeodesicOn (X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (U : Set ℂ) : Prop :=
  ∀ z ∈ U, secondFundForm X G z = 0

/-- Every totally geodesic surface is both totally umbilic and zero mean curvature (ZMC). -/
theorem isTotallyUmbilicOn_and_isZMCSurfaceOn_of_isTotallyGeodesicOn
    {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {ω : ℂ → ℝ} {U : Set ℂ}
    (hX : IsConformalLightConeImmersionOn X ω U) (hG : IsLightlikeGaussMapOn X G U)
    (hgeo : IsTotallyGeodesicOn X G U) :
    IsTotallyUmbilicOn X G U ∧ IsZMCSurfaceOn X G ω U := by
  have hHerm2 (z : ℂ) (hz : z ∈ U) :
      (partialUU X z).IsHermitian ∧ (partialUV X z).IsHermitian ∧ (partialVV X z).IsHermitian := by
    have hXcd3 : ContDiffAt ℝ 3 X z := hX.2.1.contDiffAt (hX.1.mem_nhds hz)
    have hXcd2 : ContDiffAt ℝ 2 X z := hXcd3.of_le (by norm_num)
    have hXH_ev : ∀ᶠ w in 𝓝 z, (X w).IsHermitian :=
      Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦
        (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1
    have hXd_ev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ X w :=
      (hXcd2.eventually (by norm_num)).mono fun w hw ↦ hw.differentiableAt (by norm_num)
    have h1H (v : ℂ) : ∀ᶠ w in 𝓝 z, (fderiv ℝ X w v).IsHermitian := by
      filter_upwards [hXH_ev.eventually_nhds, hXd_ev] with w hHw hdw
      exact isHermitian_fderiv_of_isHermitian hHw hdw v
    have h1d (v : ℂ) : DifferentiableAt ℝ (fun w ↦ fderiv ℝ X w v) z :=
      ((hXcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
        (differentiableAt_const v)
    refine ⟨?_, ?_, ?_⟩
    · rw [partialUU_def, partialU_def]
      exact isHermitian_fderiv_of_isHermitian (h1H 1) (h1d 1) 1
    · rw [partialUV_def, partialU_def]
      exact isHermitian_fderiv_of_isHermitian (h1H Complex.I) (h1d Complex.I) 1
    · rw [partialVV_def, partialV_def]
      exact isHermitian_fderiv_of_isHermitian (h1H Complex.I) (h1d Complex.I) Complex.I
  have hQ0 : ∀ z ∈ U, hopfDiff X G z = 0 := fun z hz ↦ by
    have hXcd2 : ContDiffAt ℝ 2 X z :=
      (hX.2.1.contDiffAt (hX.1.mem_nhds hz)).of_le (by norm_num)
    have h00 : hermInner (G z) (partialUU X z) = 0 := by
      simpa [secondFundForm_def] using congrFun (congrFun (hgeo z hz) 0) 0
    have h01 : hermInner (G z) (partialUV X z) = 0 := by
      simpa [secondFundForm_def] using congrFun (congrFun (hgeo z hz) 0) 1
    have h11 : hermInner (G z) (partialVV X z) = 0 := by
      simpa [secondFundForm_def] using congrFun (congrFun (hgeo z hz) 1) 1
    obtain ⟨huuH, huvH, hvvH⟩ := hHerm2 z hz
    have huuC : hermInnerC (G z) (partialUU X z) = 0 := by
      rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG z hz).1).1 huuH,
        h00, Complex.ofReal_zero]
    have huvC : hermInnerC (G z) (partialUV X z) = 0 := by
      rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG z hz).1).1 huvH,
        h01, Complex.ofReal_zero]
    have hvvC : hermInnerC (G z) (partialVV X z) = 0 := by
      rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG z hz).1).1 hvvH,
        h11, Complex.ofReal_zero]
    rw [hopfDiff_def, derivZZ_eq_partialUU_sub_partialVV_sub_partialUV hXcd2, hermInnerC_smul_right,
      hermInnerC_sub_right, hermInnerC_sub_right, hermInnerC_smul_right, huuC, huvC, hvvC]
    ring
  refine ⟨hQ0, fun z hz ↦ ?_⟩
  have hXcd2 : ContDiffAt ℝ 2 X z :=
    (hX.2.1.contDiffAt (hX.1.mem_nhds hz)).of_le (by norm_num)
  have h00 : hermInner (G z) (partialUU X z) = 0 := by
    simpa [secondFundForm_def] using congrFun (congrFun (hgeo z hz) 0) 0
  have h11 : hermInner (G z) (partialVV X z) = 0 := by
    simpa [secondFundForm_def] using congrFun (congrFun (hgeo z hz) 1) 1
  obtain ⟨huuH, _, hvvH⟩ := hHerm2 z hz
  have huuC : hermInnerC (G z) (partialUU X z) = 0 := by
    rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG z hz).1).1 huuH,
      h00, Complex.ofReal_zero]
  have hvvC : hermInnerC (G z) (partialVV X z) = 0 := by
    rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG z hz).1).1 hvvH,
      h11, Complex.ofReal_zero]
  rw [meanCurvature_def, derivZZbar_eq_partialUU_add_partialVV hXcd2, hermInnerC_smul_right,
    hermInnerC_add_right, huuC, hvvC]
  simp

/-- **Proposition 3.2 (`\label{Prop:202601150810PM}`)**: Any connected totally umbilic conformal
spacelike surface in `ℚ³₊` has constant mean curvature `H₀`, and its image lies in a lightlike
hyperplane (`H₀ = 0`, horosphere), a spacelike hyperplane (`H₀ < 0`, sphere), or a timelike
hyperplane (`H₀ > 0`, hypersphere). -/
theorem totallyUmbilic_classification {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    (hG : IsLightlikeGaussMapOn X G U) (hGcd : ContDiffOn ℝ 2 G U)
    (hUconn : IsPreconnected U) (hUne : U.Nonempty) (humb : IsTotallyUmbilicOn X G U) :
    ∃ H₀ : ℝ, (∀ z ∈ U, meanCurvature X G ω z = H₀) ∧
      ((H₀ = 0 ∧ ∃ G₀ ∈ lightConeNeg, ∀ z ∈ U, X z ∈ lorentzHyperplane G₀ 1) ∨
       (H₀ < 0 ∧ ∃ d : Matrix (Fin 2) (Fin 2) ℂ, d.IsHermitian ∧ hermInner d d < 0 ∧
          ∀ z ∈ U, X z ∈ lorentzHyperplane d (1 / H₀)) ∨
       (0 < H₀ ∧ ∃ d : Matrix (Fin 2) (Fin 2) ℂ, d.IsHermitian ∧ 0 < hermInner d d ∧
          ∀ z ∈ U, X z ∈ lorentzHyperplane d (1 / H₀))) := by
  classical
  -- Step 1: On `U`, `G_z = -H X_z`, so `G_u = -H X_u` and `G_v = -H X_v`.
  have hGz_eq : ∀ z ∈ U, derivZ G z = -(meanCurvature X G ω z : ℂ) • derivZ X z := fun z hz ↦ by
    have hgw := gaussWeingarten_G_Z hX hG hGcd hz
    rw [humb z hz] at hgw; simpa using hgw
  have hGu_eq : ∀ z ∈ U, partialU G z = (-meanCurvature X G ω z) • partialU X z := fun z hz ↦ by
    have hGd : DifferentiableAt ℝ G z := (hGcd.differentiableOn (by norm_num)).differentiableAt
      (hX.1.mem_nhds hz)
    have hXd : DifferentiableAt ℝ X z := (hX.2.1.differentiableOn (by norm_num)).differentiableAt
      (hX.1.mem_nhds hz)
    have h1 := hGz_eq z hz
    have hsum : partialU G z = derivZ G z + derivZbar G z := partialU_eq_derivZ_add_derivZbar G z
    have hconjG : derivZbar G z = (derivZ G z)ᴴ := by
      have hGH_ev : ∀ᶠ w in 𝓝 z, (G w).IsHermitian :=
        Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦
          (mem_lightConeNeg_iff.mp (hG w hw).1).1
      have hGuH : (partialU G z).IsHermitian := by
        rw [partialU_def]; exact isHermitian_fderiv_of_isHermitian hGH_ev hGd 1
      have hGvH : (partialV G z).IsHermitian := by
        rw [partialV_def]; exact isHermitian_fderiv_of_isHermitian hGH_ev hGd Complex.I
      ext i j; rw [derivZ_eq_partialU_sub_partialV, derivZbar_eq_partialU_add_partialV]
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        star_smul, star_sub, Complex.star_def, Complex.conj_I, map_inv₀, map_ofNat,
        hGuH.apply i j, hGvH.apply i j]
      ring
    have hconjX : derivZbar X z = (derivZ X z)ᴴ := by
      have hXH_ev : ∀ᶠ w in 𝓝 z, (X w).IsHermitian :=
        Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦
          (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1
      have hXuH : (partialU X z).IsHermitian := by
        rw [partialU_def]; exact isHermitian_fderiv_of_isHermitian hXH_ev hXd 1
      have hXvH : (partialV X z).IsHermitian := by
        rw [partialV_def]; exact isHermitian_fderiv_of_isHermitian hXH_ev hXd Complex.I
      ext i j; rw [derivZ_eq_partialU_sub_partialV, derivZbar_eq_partialU_add_partialV]
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        star_smul, star_sub, Complex.star_def, Complex.conj_I, map_inv₀, map_ofNat,
        hXuH.apply i j, hXvH.apply i j]
      ring
    rw [hsum, hconjG, h1, Matrix.conjTranspose_smul, ← hconjX, partialU_eq_derivZ_add_derivZbar X z]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_neg, Complex.star_def, map_neg, Complex.conj_ofReal]
    ring
  have hGv_eq : ∀ z ∈ U, partialV G z = (-meanCurvature X G ω z) • partialV X z := fun z hz ↦ by
    have h1 := hGz_eq z hz
    have hGu := hGu_eq z hz
    rw [derivZ_eq_partialU_sub_partialV, derivZ_eq_partialU_sub_partialV, hGu] at h1
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_neg] at hij
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h2 : (-meanCurvature X G ω z : ℂ) * partialU X z i j -
        Complex.I * partialV G z i j =
        (-meanCurvature X G ω z : ℂ) * partialU X z i j -
          Complex.I * ((-meanCurvature X G ω z : ℂ) * partialV X z i j) := by
      linear_combination 2 * hij
    have h3 : Complex.I * partialV G z i j =
        Complex.I * ((-meanCurvature X G ω z : ℂ) * partialV X z i j) := by linear_combination -h2
    simpa [Complex.real_smul] using mul_left_cancel₀ hI h3
  -- Step 2: `H` is constant on `U` (`H_u = 0` and `H_v = 0` from `G_{uv} = G_{vu}`).
  have hH_const : ∃ H₀ : ℝ, ∀ z ∈ U, meanCurvature X G ω z = H₀ := by
    let H := meanCurvature X G ω
    have hH_diff : DifferentiableOn ℝ H U := by
      intro z hz
      have hωcd2 : ContDiffAt ℝ 2 ω z := hX.2.2.1.contDiffAt (hX.1.mem_nhds hz)
      have hGcd2 : ContDiffAt ℝ 2 G z := hGcd.contDiffAt (hX.1.mem_nhds hz)
      have hXcd3 : ContDiffAt ℝ 3 X z := hX.2.1.contDiffAt (hX.1.mem_nhds hz)
      have hDzzb_d : DifferentiableAt ℝ (derivZZbar X) z := by
        have hDz_cd2 : ContDiffAt ℝ 2 (derivZ X) z := by
          have h1 : ContDiffAt ℝ 2 (fun w ↦ (2 : ℂ)⁻¹ • (fderiv ℝ X w 1 -
              Complex.I • fderiv ℝ X w Complex.I)) z := by
            have hf := hXcd3.fderiv_right (m := 2) (by norm_num)
            exact ((hf.clm_apply contDiffAt_const).sub
              ((hf.clm_apply contDiffAt_const).const_smul Complex.I)).const_smul _
          exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ derivZ_eq_fderiv X w)
        have hf := (hDz_cd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        exact (((hf.clm_apply (differentiableAt_const 1)).add
          ((hf.clm_apply (differentiableAt_const Complex.I)).const_smul Complex.I)).const_smul
            (2 : ℂ)⁻¹).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w ↦ derivZbar_eq_fderiv (derivZ X) w)
      have hpair_d : DifferentiableAt ℝ (fun w ↦ hermInnerC (G w) (derivZZbar X w)) z := by
        have hGe : ∀ i j, DifferentiableAt ℝ (fun w ↦ G w i j) z := fun i j ↦
          (differentiableAt_pi.mp ((differentiableAt_pi.mp
            (hGcd2.differentiableAt (by norm_num))) i)) j
        have hDe : ∀ i j, DifferentiableAt ℝ (fun w ↦ derivZZbar X w i j) z := fun i j ↦
          (differentiableAt_pi.mp ((differentiableAt_pi.mp hDzzb_d) i)) j
        have heq : (fun w ↦ hermInnerC (G w) (derivZZbar X w)) =
            fun w ↦ -(1 / 2 : ℂ) * (G w 0 0 * derivZZbar X w 1 1 +
              G w 1 1 * derivZZbar X w 0 0 - G w 0 1 * derivZZbar X w 1 0 -
              G w 1 0 * derivZZbar X w 0 1) := by
          ext w; exact hermInnerC_eq_entries (G w) (derivZZbar X w)
        rw [heq]; fun_prop
      have hexp_d : DifferentiableAt ℝ (fun w ↦ 2 * Real.exp (-2 * ω w)) z :=
        ((Real.differentiable_exp.differentiableAt.comp z
          ((hωcd2.differentiableAt (by norm_num)).const_mul (-2))).const_mul 2)
      exact ((hexp_d.mul (Complex.reCLM.differentiableAt.comp z hpair_d))).differentiableWithinAt
    have hH_fderiv_zero : ∀ z ∈ U, fderiv ℝ H z = 0 := fun z hz ↦ by
      have hGcd2 : ContDiffAt ℝ 2 G z := hGcd.contDiffAt (hX.1.mem_nhds hz)
      have hXcd3 : ContDiffAt ℝ 3 X z := hX.2.1.contDiffAt (hX.1.mem_nhds hz)
      have hXcd2 : ContDiffAt ℝ 2 X z := hXcd3.of_le (by norm_num)
      have hHd : DifferentiableAt ℝ H z := hH_diff.differentiableAt (hX.1.mem_nhds hz)
      have hXu_d : DifferentiableAt ℝ (partialU X) z :=
        ((hXcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
          (differentiableAt_const 1)
      have hXv_d : DifferentiableAt ℝ (partialV X) z :=
        ((hXcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
          (differentiableAt_const Complex.I)
      have hev_u : partialU G =ᶠ[𝓝 z] fun w ↦ (-H w) • partialU X w :=
        Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦ hGu_eq w hw
      have hev_v : partialV G =ᶠ[𝓝 z] fun w ↦ (-H w) • partialV X w :=
        Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦ hGv_eq w hw
      have hGvu : partialV (partialU G) z =
          (-(fderiv ℝ H z Complex.I)) • partialU X z + (-H z) • partialV (partialU X) z := by
        ext i j
        have hev_ij : (fun w ↦ partialU G w i j) =ᶠ[𝓝 z]
            fun w ↦ ((-H w : ℝ) : ℂ) * partialU X w i j :=
          hev_u.mono fun w hw ↦ by
            simpa [Matrix.smul_apply, Complex.real_smul] using congrFun (congrFun hw i) j
        have h1d : HasFDerivAt (fun w ↦ ((-H w : ℝ) : ℂ))
            (Complex.ofRealCLM.comp (-fderiv ℝ H z)) z :=
          Complex.ofRealCLM.hasFDerivAt.comp z hHd.hasFDerivAt.neg
        have h2d : HasFDerivAt (fun w ↦ partialU X w i j)
            (fderiv ℝ (fun w ↦ partialU X w i j) z) z :=
          ((differentiableAt_pi.mp ((differentiableAt_pi.mp hXu_d) i)) j).hasFDerivAt
        have hfd_ij : fderiv ℝ (partialU G) z Complex.I i j =
            fderiv ℝ (fun w ↦ partialU G w i j) z Complex.I := by
          have hD := (hGcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
          have hDu := hD.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)
          have hcomp : HasFDerivAt (fun w ↦ partialU G w i j)
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) j).comp
                ((ContinuousLinearMap.proj (R := ℝ)
                  (φ := fun _ : Fin 2 ↦ Fin 2 → ℂ) i).comp (fderiv ℝ (partialU G) z))) z :=
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) j).hasFDerivAt.comp z
              ((ContinuousLinearMap.proj (R := ℝ)
                (φ := fun _ : Fin 2 ↦ Fin 2 → ℂ) i).hasFDerivAt.comp z
                (hDu.fderiv ▸ hDu)))
          exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L Complex.I) hcomp.fderiv.symm
        have hfd_xij : fderiv ℝ (partialU X) z Complex.I i j =
            fderiv ℝ (fun w ↦ partialU X w i j) z Complex.I := by
          have hcomp : HasFDerivAt (fun w ↦ partialU X w i j)
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) j).comp
                ((ContinuousLinearMap.proj (R := ℝ)
                  (φ := fun _ : Fin 2 ↦ Fin 2 → ℂ) i).comp (fderiv ℝ (partialU X) z))) z :=
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) j).hasFDerivAt.comp z
              ((ContinuousLinearMap.proj (R := ℝ)
                (φ := fun _ : Fin 2 ↦ Fin 2 → ℂ) i).hasFDerivAt.comp z
                hXu_d.hasFDerivAt))
          exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L Complex.I) hcomp.fderiv.symm
        change fderiv ℝ (partialU G) z Complex.I i j =
          ((-(fderiv ℝ H z Complex.I)) • partialU X z +
            (-H z) • fderiv ℝ (partialU X) z Complex.I) i j
        simp only [Matrix.add_apply, Matrix.smul_apply]
        rw [hfd_ij, hfd_xij, hev_ij.fderiv_eq,
          show (fun w ↦ ((-H w : ℝ) : ℂ) * partialU X w i j) =
            (fun w ↦ ((-H w : ℝ) : ℂ)) * fun w ↦ partialU X w i j from rfl,
          (h1d.mul h2d).fderiv]
        simp [Complex.real_smul]
        ring
      have hG_symm : partialUV G z = partialV (partialU G) z := by
        have hu_eq : partialU G = fun w ↦ fderiv ℝ G w 1 := funext fun w ↦ partialU_def G w
        rw [partialUV_eq_sndFDeriv hGcd2, partialV_def, hu_eq]
        have hD := (hGcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        have h1 := congrArg (fun L : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ ↦ L Complex.I)
          (hD.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)).fderiv
        refine ((hGcd2.isSymmSndFDerivAt (by norm_num)).eq 1 Complex.I).trans ?_
        convert h1.symm
        · simp; rfl
        · rfl
      have hX_symm : partialUV X z = partialV (partialU X) z := by
        have hu_eq : partialU X = fun w ↦ fderiv ℝ X w 1 := funext fun w ↦ partialU_def X w
        rw [partialUV_eq_sndFDeriv hXcd2, partialV_def, hu_eq]
        have hD := (hXcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        have h1 := congrArg (fun L : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ ↦ L Complex.I)
          (hD.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)).fderiv
        refine ((hXcd2.isSymmSndFDerivAt (by norm_num)).eq 1 Complex.I).trans ?_
        convert h1.symm
        · simp; rfl
        · rfl
      have hGuv' : partialUV G z =
          (-(fderiv ℝ H z 1)) • partialV X z + (-H z) • partialUV X z := by
        ext i j
        have hev_ij : (fun w ↦ partialV G w i j) =ᶠ[𝓝 z]
            fun w ↦ ((-H w : ℝ) : ℂ) * partialV X w i j :=
          hev_v.mono fun w hw ↦ by
            simpa [Matrix.smul_apply, Complex.real_smul] using congrFun (congrFun hw i) j
        have h1d : HasFDerivAt (fun w ↦ ((-H w : ℝ) : ℂ))
            (Complex.ofRealCLM.comp (-fderiv ℝ H z)) z :=
          Complex.ofRealCLM.hasFDerivAt.comp z hHd.hasFDerivAt.neg
        have h2d : HasFDerivAt (fun w ↦ partialV X w i j)
            (fderiv ℝ (fun w ↦ partialV X w i j) z) z :=
          ((differentiableAt_pi.mp ((differentiableAt_pi.mp hXv_d) i)) j).hasFDerivAt
        have hfd_ij : fderiv ℝ (partialV G) z 1 i j =
            fderiv ℝ (fun w ↦ partialV G w i j) z 1 := by
          have hD := (hGcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
          have hDv := hD.hasFDerivAt.clm_apply (hasFDerivAt_const Complex.I z)
          have hcomp : HasFDerivAt (fun w ↦ partialV G w i j)
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) j).comp
                ((ContinuousLinearMap.proj (R := ℝ)
                  (φ := fun _ : Fin 2 ↦ Fin 2 → ℂ) i).comp (fderiv ℝ (partialV G) z))) z :=
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) j).hasFDerivAt.comp z
              ((ContinuousLinearMap.proj (R := ℝ)
                (φ := fun _ : Fin 2 ↦ Fin 2 → ℂ) i).hasFDerivAt.comp z
                (hDv.fderiv ▸ hDv)))
          exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) hcomp.fderiv.symm
        have hfd_xij : fderiv ℝ (partialV X) z 1 i j =
            fderiv ℝ (fun w ↦ partialV X w i j) z 1 := by
          have hcomp : HasFDerivAt (fun w ↦ partialV X w i j)
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) j).comp
                ((ContinuousLinearMap.proj (R := ℝ)
                  (φ := fun _ : Fin 2 ↦ Fin 2 → ℂ) i).comp (fderiv ℝ (partialV X) z))) z :=
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) j).hasFDerivAt.comp z
              ((ContinuousLinearMap.proj (R := ℝ)
                (φ := fun _ : Fin 2 ↦ Fin 2 → ℂ) i).hasFDerivAt.comp z
                hXv_d.hasFDerivAt))
          exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) hcomp.fderiv.symm
        change fderiv ℝ (partialV G) z 1 i j =
          ((-(fderiv ℝ H z 1)) • partialV X z + (-H z) • fderiv ℝ (partialV X) z 1) i j
        simp only [Matrix.add_apply, Matrix.smul_apply]
        rw [hfd_ij, hfd_xij, hev_ij.fderiv_eq,
          show (fun w ↦ ((-H w : ℝ) : ℂ) * partialV X w i j) =
            (fun w ↦ ((-H w : ℝ) : ℂ)) * fun w ↦ partialV X w i j from rfl,
          (h1d.mul h2d).fderiv]
        simp [Complex.real_smul]
        ring
      rw [hGuv', hGvu, hX_symm] at hG_symm
      have hlin : (-(fderiv ℝ H z 1)) • partialV X z =
          (-(fderiv ℝ H z Complex.I)) • partialU X z := by
        ext i j
        have hij := congrFun (congrFun hG_symm i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
          Complex.ofReal_neg] at hij ⊢
        linear_combination hij
      have hffz := hX.2.2.2.2 z hz
      have huu : hermInner (partialU X z) (partialU X z) = Real.exp (2 * ω z) := by
        simpa [firstFundForm_def] using congrFun (congrFun hffz 0) 0
      have huv : hermInner (partialU X z) (partialV X z) = 0 := by
        simpa [firstFundForm_def] using congrFun (congrFun hffz 0) 1
      have hvv : hermInner (partialV X z) (partialV X z) = Real.exp (2 * ω z) := by
        simpa [firstFundForm_def] using congrFun (congrFun hffz 1) 1
      have hinner_u := congrArg (hermInner (partialU X z)) hlin
      have hinner_v := congrArg (hermInner (partialV X z)) hlin
      rw [hermInner_smul_right, hermInner_smul_right, huv, huu, mul_zero] at hinner_u
      rw [hermInner_smul_right, hermInner_smul_right, hvv,
        hermInner_comm (partialV X z) (partialU X z),
        huv, mul_zero] at hinner_v
      have hexp_ne : Real.exp (2 * ω z) ≠ 0 := (Real.exp_pos _).ne'
      have hHv0 : fderiv ℝ H z Complex.I = 0 := by
        have h := (mul_eq_zero.mp hinner_u.symm).resolve_right hexp_ne; linarith
      have hHu0 : fderiv ℝ H z 1 = 0 := by
        have h := (mul_eq_zero.mp hinner_v).resolve_right hexp_ne; linarith
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hv_decomp : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
        apply Complex.ext <;> simp
      rw [hv_decomp, map_add, map_smul, map_smul, hHu0, hHv0]
      simp
    obtain ⟨z₀, hz₀⟩ := hUne
    refine ⟨H z₀, fun z hz ↦ ?_⟩
    exact hX.1.is_const_of_fderiv_eq_zero hUconn hH_diff hH_fderiv_zero hz hz₀
  obtain ⟨H₀, hH₀⟩ := hH_const
  refine ⟨H₀, hH₀, ?_⟩
  obtain ⟨z₀, hz₀⟩ := hUne
  rcases lt_trichotomy H₀ 0 with hHneg | rfl | hHpos
  · -- Case `H₀ < 0`: `d := X z + H₀⁻¹ • G z` is constant and timelike (`⟨d, d⟩ = 2 / H₀ < 0`).
    right; left
    refine ⟨hHneg, ?_⟩
    let D : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ X z + H₀⁻¹ • G z
    have hD_diff : DifferentiableOn ℝ D U :=
      (hX.2.1.differentiableOn (by norm_num)).add
        (DifferentiableOn.const_smul (hGcd.differentiableOn (by norm_num)) H₀⁻¹)
    have hD_fderiv : ∀ z ∈ U, fderiv ℝ D z = 0 := fun z hz ↦ by
      have hXd := (hX.2.1.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hz)
      have hGd := (hGcd.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hz)
      have h1 : fderiv ℝ D z = fderiv ℝ X z + H₀⁻¹ • fderiv ℝ G z :=
        (hXd.hasFDerivAt.add (hGd.hasFDerivAt.const_smul H₀⁻¹)).fderiv
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [zero_apply]
      have hv_decomp : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
        apply Complex.ext <;> simp
      rw [hv_decomp, map_add, map_smul, map_smul, h1]
      simp only [add_apply, smul_apply]
      change v.re • (partialU X z + H₀⁻¹ • partialU G z) +
        v.im • (partialV X z + H₀⁻¹ • partialV G z) = 0
      rw [hGu_eq z hz, hGv_eq z hz, hH₀ z hz]
      ext i j; simp [Complex.real_smul]; field_simp [hHneg.ne]; ring
    have hD_const : ∀ z ∈ U, D z = D z₀ := fun z hz ↦
      hX.1.is_const_of_fderiv_eq_zero hUconn hD_diff hD_fderiv hz hz₀
    refine ⟨D z₀, (mem_lightConePos_iff.mp (hX.2.2.2.1 z₀ hz₀)).1.add
      ((mem_lightConeNeg_iff.mp (hG z₀ hz₀).1).1.smul (IsSelfAdjoint.all _)), ?_, ?_⟩
    · dsimp only [D]
      rw [hermInner_add_left, hermInner_add_right, hermInner_add_right, hermInner_smul_left,
        hermInner_smul_right, hermInner_smul_left, hermInner_smul_right,
        (mem_lightConePos_iff.mp (hX.2.2.2.1 z₀ hz₀)).2.1,
        (mem_lightConeNeg_iff.mp (hG z₀ hz₀).1).2.1, hermInner_comm (X z₀) (G z₀),
        (hG z₀ hz₀).2.2.2]
      have h2 : H₀⁻¹ * 1 + (H₀⁻¹ * 1 + H₀⁻¹ * (H₀⁻¹ * 0)) = 2 / H₀ := by ring
      rw [zero_add, h2]
      exact div_neg_of_pos_of_neg two_pos hHneg
    · intro z hz
      rw [mem_lorentzHyperplane_iff, ← hD_const z hz]
      refine ⟨(mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1, ?_⟩
      dsimp only [D]
      rw [hermInner_add_right, hermInner_smul_right,
        (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).2.1,
        hermInner_comm (X z) (G z), (hG z hz).2.2.2]
      ring
  · -- Case `H₀ = 0`: `G` is constant on `U`, and `⟨X z, G z₀⟩ = 1`.
    left; refine ⟨rfl, ?_⟩
    have hG_diff : DifferentiableOn ℝ G U := hGcd.differentiableOn (by norm_num)
    have hG_fderiv : ∀ z ∈ U, fderiv ℝ G z = 0 := fun z hz ↦ by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [zero_apply]
      have hv_decomp : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
        apply Complex.ext <;> simp
      rw [hv_decomp, map_add, map_smul, map_smul]
      change v.re • partialU G z + v.im • partialV G z = 0
      rw [hGu_eq z hz, hGv_eq z hz, hH₀ z hz]
      simp
    have hG_const : ∀ z ∈ U, G z = G z₀ := fun z hz ↦
      hX.1.is_const_of_fderiv_eq_zero hUconn hG_diff hG_fderiv hz hz₀
    refine ⟨G z₀, (hG z₀ hz₀).1, fun z hz ↦ ?_⟩
    rw [mem_lorentzHyperplane_iff]
    exact ⟨(mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1, by
      rw [← hG_const z hz, hermInner_comm, (hG z hz).2.2.2]⟩
  · -- Case `0 < H₀`: `d := X z + H₀⁻¹ • G z` is constant and spacelike (`⟨d, d⟩ = 2 / H₀ > 0`).
    right; right
    refine ⟨hHpos, ?_⟩
    let D : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ X z + H₀⁻¹ • G z
    have hD_diff : DifferentiableOn ℝ D U :=
      (hX.2.1.differentiableOn (by norm_num)).add
        (DifferentiableOn.const_smul (hGcd.differentiableOn (by norm_num)) H₀⁻¹)
    have hD_fderiv : ∀ z ∈ U, fderiv ℝ D z = 0 := fun z hz ↦ by
      have hXd := (hX.2.1.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hz)
      have hGd := (hGcd.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hz)
      have h1 : fderiv ℝ D z = fderiv ℝ X z + H₀⁻¹ • fderiv ℝ G z :=
        (hXd.hasFDerivAt.add (hGd.hasFDerivAt.const_smul H₀⁻¹)).fderiv
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [zero_apply]
      have hv_decomp : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
        apply Complex.ext <;> simp
      rw [hv_decomp, map_add, map_smul, map_smul, h1]
      simp only [add_apply, smul_apply]
      change v.re • (partialU X z + H₀⁻¹ • partialU G z) +
        v.im • (partialV X z + H₀⁻¹ • partialV G z) = 0
      rw [hGu_eq z hz, hGv_eq z hz, hH₀ z hz]
      ext i j; simp [Complex.real_smul]; field_simp [hHpos.ne']; ring
    have hD_const : ∀ z ∈ U, D z = D z₀ := fun z hz ↦
      hX.1.is_const_of_fderiv_eq_zero hUconn hD_diff hD_fderiv hz hz₀
    refine ⟨D z₀, (mem_lightConePos_iff.mp (hX.2.2.2.1 z₀ hz₀)).1.add
      ((mem_lightConeNeg_iff.mp (hG z₀ hz₀).1).1.smul (IsSelfAdjoint.all _)), ?_, ?_⟩
    · dsimp only [D]
      rw [hermInner_add_left, hermInner_add_right, hermInner_add_right, hermInner_smul_left,
        hermInner_smul_right, hermInner_smul_left, hermInner_smul_right,
        (mem_lightConePos_iff.mp (hX.2.2.2.1 z₀ hz₀)).2.1,
        (mem_lightConeNeg_iff.mp (hG z₀ hz₀).1).2.1, hermInner_comm (X z₀) (G z₀),
        (hG z₀ hz₀).2.2.2]
      have h2 : H₀⁻¹ * 1 + (H₀⁻¹ * 1 + H₀⁻¹ * (H₀⁻¹ * 0)) = 2 / H₀ := by ring
      rw [zero_add, h2]
      exact div_pos two_pos hHpos
    · intro z hz
      rw [mem_lorentzHyperplane_iff, ← hD_const z hz]
      refine ⟨(mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1, ?_⟩
      dsimp only [D]
      rw [hermInner_add_right, hermInner_smul_right,
        (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).2.1,
        hermInner_comm (X z) (G z), (hG z hz).2.2.2]
      ring

/-- Corollary of Proposition 3.2: every connected totally geodesic conformal spacelike surface
in `ℚ³₊` lies in a lightlike hyperplane (horosphere). -/
theorem totallyGeodesic_classification {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    (hG : IsLightlikeGaussMapOn X G U) (hGcd : ContDiffOn ℝ 2 G U)
    (hUconn : IsPreconnected U) (hUne : U.Nonempty) (hgeo : IsTotallyGeodesicOn X G U) :
    ∃ G₀ ∈ lightConeNeg, ∀ z ∈ U, X z ∈ lorentzHyperplane G₀ 1 := by
  obtain ⟨humb, hzmc⟩ := isTotallyUmbilicOn_and_isZMCSurfaceOn_of_isTotallyGeodesicOn hX hG hgeo
  obtain ⟨H₀, hH₀, hcases⟩ := totallyUmbilic_classification hX hG hGcd hUconn hUne humb
  obtain ⟨z₀, hz₀⟩ := hUne
  have hH0 : H₀ = 0 := (hH₀ z₀ hz₀).symm.trans (hzmc z₀ hz₀)
  rcases hcases with ⟨_, hG₀⟩ | ⟨hneg, _⟩ | ⟨hpos, _⟩
  · exact hG₀
  · linarith
  · linarith

end TotallyUmbilic

/-! ### 2. Congruence of Parallel Horospheres (`\eqref{Eq:202601260727PM}`) -/

section ParallelHorospheres

/-- Diagonal `SL(2, ℂ)` scaling matrix `diag(√t, 1/√t)` for `0 < t`. -/
@[expose] def diagScaleSL2 (t : ℝ) (ht : 0 < t) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![(Real.sqrt t : ℂ), 0], ![0, ((Real.sqrt t)⁻¹ : ℂ)]], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, sub_zero]
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ht))⟩

/-- `sl2Action (diagScaleSL2 t ht)` maps `halfSpaceMapC z 1` to `halfSpaceMapC (t • z) t`. -/
theorem sl2Action_diagScaleSL2_halfSpaceBase {t : ℝ} (ht : 0 < t) (z : ℂ) :
    sl2Action (diagScaleSL2 t ht) (halfSpaceBase z) = halfSpaceMapC ((t : ℂ) * z) t := by
  have hs_ne : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
  have hs_c : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
  have hs_sq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by
    exact_mod_cast Real.sq_sqrt ht.le
  rw [sl2Action_def]
  ext i j; fin_cases i <;> fin_cases j
  · suffices ((Real.sqrt t : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) * (Real.sqrt t : ℂ) =
        ((t⁻¹ : ℝ) : ℂ) * (((|t| * ‖z‖) ^ 2 : ℝ) : ℂ) by
      simpa [diagScaleSL2, halfSpaceMapC_def, halfSpaceBase_def,
        Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
    have h1 : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) := by rw [← sq, hs_sq]
    have htc : ((t⁻¹ : ℝ) : ℂ) = (t : ℂ)⁻¹ := by push_cast; rfl
    rw [abs_of_pos ht, htc]
    calc ((Real.sqrt t : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) * (Real.sqrt t : ℂ)
        = ((Real.sqrt t : ℂ) * (Real.sqrt t : ℂ)) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by ring
      _ = (t : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [h1]
      _ = (t : ℂ)⁻¹ * (((t * ‖z‖) ^ 2 : ℝ) : ℂ) := by
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  · suffices ((Real.sqrt t : ℂ) * z) * ((Real.sqrt t : ℂ)⁻¹) = ((t⁻¹ : ℝ) : ℂ) * ((t : ℂ) * z) by
      simpa [diagScaleSL2, halfSpaceMapC_def, halfSpaceBase_def,
        Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
    have htc : ((t⁻¹ : ℝ) : ℂ) = (t : ℂ)⁻¹ := by push_cast; rfl
    rw [htc]; field_simp [hs_c, Complex.ofReal_ne_zero.mpr ht.ne']
  · suffices (((Real.sqrt t : ℂ)⁻¹) * star z) * (Real.sqrt t : ℂ) =
        ((t⁻¹ : ℝ) : ℂ) * star ((t : ℂ) * z) by
      simpa [diagScaleSL2, halfSpaceMapC_def, halfSpaceBase_def,
        Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
    have htc : ((t⁻¹ : ℝ) : ℂ) = (t : ℂ)⁻¹ := by push_cast; rfl
    rw [htc, star_mul, Complex.star_def, Complex.conj_ofReal]
    field_simp [hs_c, Complex.ofReal_ne_zero.mpr ht.ne']
  · suffices ((Real.sqrt t : ℂ)⁻¹) * ((Real.sqrt t : ℂ)⁻¹) = ((t⁻¹ : ℝ) : ℂ) by
      simpa [diagScaleSL2, halfSpaceMapC_def, halfSpaceBase_def,
        Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
    have htc : ((t⁻¹ : ℝ) : ℂ) = (t : ℂ)⁻¹ := by push_cast; rfl
    rw [htc, ← mul_inv, ← sq, hs_sq]

/-- `sl2Action (diagScaleSL2 t ht)` carries `standardHorosphere` onto `parallelHorosphere t`, so
all parallel horospheres are congruent in `ℚ³₊`. -/
theorem areCongruentInLightCone_parallelHorosphere {t : ℝ} (ht : 0 < t) :
    AreCongruentInLightCone standardHorosphere (parallelHorosphere t) := by
  rw [areCongruentInLightCone_iff (fun _ h ↦ (mem_standardHorosphere_iff.mp h).1)]
  refine ⟨diagScaleSL2 t ht, Or.inl ?_⟩
  let invSL : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨Matrix.of ![![((Real.sqrt t)⁻¹ : ℂ), 0], ![0, (Real.sqrt t : ℂ)]], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, sub_zero]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ht))⟩
  have hmul_inv : diagScaleSL2 t ht * invSL = 1 := by
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
    fin_cases i <;> fin_cases j <;>
      simp [diagScaleSL2, invSL, Matrix.mul_apply, Fin.sum_univ_two,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ht)),
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ht))]
  have hinv_eq : (diagScaleSL2 t ht)⁻¹ = invSL := inv_eq_of_mul_eq_one_right hmul_inv
  refine Set.ext fun X ↦ ?_
  constructor
  · intro h
    have hXl : X ∈ lightConePos := (mem_parallelHorosphere_iff.mp h).1
    have hX11 : (X 1 1).re = 1 / t := (mem_parallelHorosphere_iff.mp h).2
    refine (Set.mem_image _ _ _).mpr ⟨sl2Action invSL X, ?_, ?_⟩
    · refine mem_standardHorosphere_iff.mpr
        ⟨(sl2Action_mem_lightConePos_iff invSL).mpr hXl, ?_⟩
      have hre : (sl2Action invSL X 1 1).re = Real.sqrt t * (X 1 1).re * Real.sqrt t := by
        rw [sl2Action_def]
        dsimp only [invSL]
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      rw [hre, hX11]
      have hs_sq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
      field_simp [ht.ne', Real.sqrt_ne_zero'.mpr ht]; linarith [hs_sq]
    · rw [← hinv_eq]; exact sl2Action_sl2Action_inv (diagScaleSL2 t ht) X
  · intro h
    rcases (Set.mem_image _ _ _).mp h with ⟨Y, hY, hYX⟩
    have hYl : Y ∈ lightConePos := (mem_standardHorosphere_iff.mp hY).1
    have hY11 : (Y 1 1).re = 1 := (mem_standardHorosphere_iff.mp hY).2
    rw [← hYX]
    refine mem_parallelHorosphere_iff.mpr
      ⟨(sl2Action_mem_lightConePos_iff (diagScaleSL2 t ht)).mpr hYl, ?_⟩
    have hre : (sl2Action (diagScaleSL2 t ht) Y 1 1).re =
        (Real.sqrt t)⁻¹ * (Y 1 1).re * (Real.sqrt t)⁻¹ := by
      rw [sl2Action_def]
      dsimp only [diagScaleSL2]
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rw [hre, hY11]
    have hs_sq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
    field_simp [ht.ne', Real.sqrt_ne_zero'.mpr ht]
    linarith [hs_sq]

end ParallelHorospheres

end Papers.arxiv_2603_17727
