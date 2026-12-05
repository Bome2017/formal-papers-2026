module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, "The Naito--Okuda--Ouyang Biconcave
   Red Blood Cell Profile as a Finite-Energy Unbranched Weak Immersion with Point-Force
   Residues", arXiv:2609.28278, https://arxiv.org/abs/2609.28278. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28278.AnnulusDivergence

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Annulus Green Identity and Induced NOO Area Measure

Formalization of the Appendix A annulus Green identity and the `nooAreaMeasure` local
integrability framework for Proposition 2.1 (`\label{prop:distribution}`) in Hao Wu,
*The Naito--Okuda--Ouyang Biconcave Red Blood Cell Profile as a Finite-Energy Unbranched Weak
Immersion with Point-Force Residues* (`JCP_rev10b-3-2-2.tex`,
`arXiv:2609.28278`).

## Main declarations

- **Appendix A annulus Green identity**: `hasDerivAt_polar_radial`,
  `integral_annulus_twoMeanCurvature_laplaceBeltrami_sub`.
- **Area measure bridge and `L¹_loc` integrability**:
  `setIntegral_nooAreaMeasure`, `integral_nooAreaMeasure`, `locallyIntegrableOn_nooAreaMeasure_iff`,
  `locallyIntegrableOn_twoMeanCurvature_nooAreaMeasure`,
  `locallyIntegrableOn_meanCurvature_nooAreaMeasure`,
  `locallyIntegrableOn_gaussCurvature_nooAreaMeasure`,
  `locallyIntegrableOn_nonlinTerm_nooAreaMeasure`.

## Source correspondence

- Section 2.4 (`\label{sec:residue}`, lines 265–283) and Appendix A (`lines 511–527`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_28278

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

/-! ### Appendix A annulus Green identity -/

/-- Radial derivative of `r ↦ f (polarPlaneVec r θ)` at `(ρ, θ)`. -/
theorem hasDerivAt_polar_radial {f : Plane2 → ℝ} {ρ θ : ℝ}
    (hf : DifferentiableAt ℝ f (polarPlaneVec ρ θ)) :
    HasDerivAt (fun r ↦ f (polarPlaneVec r θ))
      (fderiv ℝ f (polarPlaneVec ρ θ)
        (Real.cos θ • planeBasisVec 0 + Real.sin θ • planeBasisVec 1)) ρ :=
  hf.hasFDerivAt.comp_hasDerivAt ρ (hasDerivAt_polarPlaneVec_fst ρ θ)

/-- Appendix A Green's identity on the annulus `A_{ε, R} = {x | ε < ‖x‖ ∧ ‖x‖ < R}` for
`u = 2H` and `φ ∈ C_c^2(B_R)` vanishing for `r₁ ≤ ‖x‖` (`0 < ε < r₁ < R`):
`∫_{A_{ε, R}} (2H Δ_g φ - φ Δ_g(2H)) dA` equals the inner `∂D_ε` conormal boundary flux integral. -/
theorem integral_annulus_twoMeanCurvature_laplaceBeltrami_sub {c₀ ρB z₀ R r₁ ε : ℝ}
    (hρB : 0 < ρB) (hε : 0 < ε) (hεr₁ : ε < r₁) (hr₁R : r₁ < R)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1)
    {φ : Plane2 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_vanish : ∀ x : Plane2, r₁ ≤ ‖x‖ → φ x = 0) :
    let X := nooGraphImmersion c₀ ρB z₀
    ∫ x in {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R},
        (twoMeanCurvature X x * immersionLaplaceBeltrami X φ x -
          φ x * immersionLaplaceBeltrami X (twoMeanCurvature X) x) * areaDensity X x =
      (-∫ θ in (-Real.pi)..Real.pi,
        twoMeanCurvature X (polarPlaneVec ε θ) *
          (nooCosPsi c₀ ρB ε * deriv (fun ρ ↦ φ (polarPlaneVec ρ θ)) ε) * ε) +
      ∫ θ in (-Real.pi)..Real.pi,
        φ (polarPlaneVec ε θ) * (nooCosPsi c₀ ρB ε * (2 * c₀ / ε)) * ε := by
  classical
  intro X
  let U : Set Plane2 := {x : Plane2 | 0 < ‖x‖ ∧ ‖x‖ < R}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hX4 : ContDiffOn ℝ 4 X U := contDiffOn_nooGraphImmersion hρB hq 4
  have hX2 : ContDiffOn ℝ 2 X U := hX4.of_le (by norm_num)
  have hX_sum : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) X U := by convert hX2; norm_num
  have hx_ne : ∀ x ∈ U, areaDensity X x ≠ 0 := fun x hx ↦
    nooGraphImmersion_areaDensity_ne_zero hρB hq hx.2
  have h2H_cd : ContDiffOn ℝ 2 (twoMeanCurvature X) U :=
    contDiffOn_twoMeanCurvature hU_open hX4 hx_ne
  let F : Fin 2 → Plane2 → ℝ := fun i x ↦
    if x ∈ U then
      areaDensity X x * ∑ j : Fin 2, (immersionMetric X x)⁻¹ i j *
        (twoMeanCurvature X x * fderiv ℝ φ x (planeBasisVec j) -
          φ x * fderiv ℝ (twoMeanCurvature X) x (planeBasisVec j))
    else 0
  have hF_cd : ∀ i : Fin 2, ContDiffOn ℝ 1 (F i) U := by
    intro i x hx
    have hxU := hU_open.mem_nhds hx
    have hev : F i =ᶠ[𝓝 x] fun y ↦
        areaDensity X y * ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j *
          (twoMeanCurvature X y * fderiv ℝ φ y (planeBasisVec j) -
            φ y * fderiv ℝ (twoMeanCurvature X) y (planeBasisVec j)) := by
      filter_upwards [hxU] with y hy
      simp [F, hy]
    refine (ContDiffAt.congr_of_eventuallyEq ?_ hev).contDiffWithinAt
    have hρ := (contDiffOn_areaDensity hU_open hX_sum hx_ne).contDiffAt hxU
    have hginv := fun j ↦ (contDiffOn_inv_immersionMetric hU_open hX2 hx_ne i j).contDiffAt hxU
    have h2H1 : ContDiffAt ℝ 1 (twoMeanCurvature X) x :=
      (h2H_cd.contDiffAt hxU).of_le (by norm_num)
    have hd2H : ContDiffAt ℝ 1 (fderiv ℝ (twoMeanCurvature X)) x :=
      (h2H_cd.contDiffAt hxU).fderiv_right (by norm_num)
    have hφ1 : ContDiffAt ℝ 1 φ x := hφ.contDiffAt.of_le (by norm_num)
    have hdφ : ContDiffAt ℝ 1 (fderiv ℝ φ) x := hφ.contDiffAt.fderiv_right (by norm_num)
    exact hρ.mul (ContDiffAt.sum fun j _ ↦ (hginv j).mul
      ((h2H1.mul (hdφ.clm_apply contDiffAt_const)).sub
        (hφ1.mul (hd2H.clm_apply contDiffAt_const))))
  have hF_vanish : ∀ x : Plane2, (r₁ + R) / 2 ≤ ‖x‖ → F 0 x = 0 ∧ F 1 x = 0 := by
    intro x hx
    have hr₁_lt : r₁ < ‖x‖ := by linarith
    have hnhds : {y : Plane2 | r₁ < ‖y‖} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hr₁_lt
    have hev0 : φ =ᶠ[𝓝 x] 0 := Eventually.mono hnhds fun y hy ↦ hφ_vanish y hy.le
    have h0x : φ x = 0 := hφ_vanish x hr₁_lt.le
    have hfdx : fderiv ℝ φ x = 0 := by rw [hev0.fderiv_eq]; simp
    constructor <;> (dsimp only [F]; split_ifs <;> simp [h0x, hfdx])
  have hdiv_eq : EqOn (fun x ↦ fderiv ℝ (F 0) x (planeBasisVec 0) +
      fderiv ℝ (F 1) x (planeBasisVec 1))
      (fun x ↦ (twoMeanCurvature X x * immersionLaplaceBeltrami X φ x -
        φ x * immersionLaplaceBeltrami X (twoMeanCurvature X) x) * areaDensity X x)
      {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R} := by
    intro x hx
    have hxU : x ∈ U := ⟨hε.trans hx.1, hx.2⟩
    have hxU_nhds := hU_open.mem_nhds hxU
    have hρ_ne := hx_ne x hxU
    let Aφ : Fin 2 → Plane2 → ℝ := fun i z ↦
      areaDensity X z * ∑ j : Fin 2, (immersionMetric X z)⁻¹ i j * fderiv ℝ φ z (planeBasisVec j)
    let Au : Fin 2 → Plane2 → ℝ := fun i z ↦
      areaDensity X z * ∑ j : Fin 2,
        (immersionMetric X z)⁻¹ i j * fderiv ℝ (twoMeanCurvature X) z (planeBasisVec j)
    have hA_diff : ∀ i : Fin 2, DifferentiableAt ℝ (Aφ i) x ∧ DifferentiableAt ℝ (Au i) x := by
      intro i
      have hρ :=
        ((contDiffOn_areaDensity hU_open hX_sum hx_ne).contDiffAt hxU_nhds).differentiableAt
          one_ne_zero
      have hginv := fun j ↦
        ((contDiffOn_inv_immersionMetric hU_open hX2 hx_ne i j).contDiffAt
          hxU_nhds).differentiableAt one_ne_zero
      have hdφ : DifferentiableAt ℝ (fderiv ℝ φ) x :=
        (hφ.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
      have hdu : DifferentiableAt ℝ (fderiv ℝ (twoMeanCurvature X)) x :=
        ((h2H_cd.contDiffAt hxU_nhds).fderiv_right (by norm_num)).differentiableAt one_ne_zero
      constructor
      · have hsum : DifferentiableAt ℝ (fun z ↦ ∑ j : Fin 2,
            (immersionMetric X z)⁻¹ i j * fderiv ℝ φ z (planeBasisVec j)) x := by
          rw [show (fun z ↦ ∑ j : Fin 2,
              (immersionMetric X z)⁻¹ i j * fderiv ℝ φ z (planeBasisVec j)) =
              ((fun z ↦ (immersionMetric X z)⁻¹ i 0) * fun z ↦ fderiv ℝ φ z (planeBasisVec 0)) +
              ((fun z ↦ (immersionMetric X z)⁻¹ i 1) * fun z ↦ fderiv ℝ φ z (planeBasisVec 1)) by
            ext z; simp [Fin.sum_univ_two]]
          exact ((hginv 0).mul (hdφ.clm_apply (differentiableAt_const _))).add
            ((hginv 1).mul (hdφ.clm_apply (differentiableAt_const _)))
        exact hρ.mul hsum
      · have hsum : DifferentiableAt ℝ (fun z ↦ ∑ j : Fin 2,
            (immersionMetric X z)⁻¹ i j *
              fderiv ℝ (twoMeanCurvature X) z (planeBasisVec j)) x := by
          rw [show (fun z ↦ ∑ j : Fin 2,
              (immersionMetric X z)⁻¹ i j * fderiv ℝ (twoMeanCurvature X) z (planeBasisVec j)) =
              ((fun z ↦ (immersionMetric X z)⁻¹ i 0) *
                fun z ↦ fderiv ℝ (twoMeanCurvature X) z (planeBasisVec 0)) +
              ((fun z ↦ (immersionMetric X z)⁻¹ i 1) *
                fun z ↦ fderiv ℝ (twoMeanCurvature X) z (planeBasisVec 1)) by
            ext z; simp [Fin.sum_univ_two]]
          exact ((hginv 0).mul (hdu.clm_apply (differentiableAt_const _))).add
            ((hginv 1).mul (hdu.clm_apply (differentiableAt_const _)))
        exact hρ.mul hsum
    have hu_diff : DifferentiableAt ℝ (twoMeanCurvature X) x :=
      (h2H_cd.contDiffAt hxU_nhds).differentiableAt (by norm_num)
    have hφ_diff : DifferentiableAt ℝ φ x := hφ.differentiable (by norm_num) x
    have hterm : ∀ i : Fin 2,
        fderiv ℝ (F i) x (planeBasisVec i) =
          (fderiv ℝ (twoMeanCurvature X) x (planeBasisVec i) * Aφ i x +
            twoMeanCurvature X x * fderiv ℝ (Aφ i) x (planeBasisVec i)) -
          (fderiv ℝ φ x (planeBasisVec i) * Au i x +
            φ x * fderiv ℝ (Au i) x (planeBasisVec i)) := by
      intro i
      have hev : F i =ᶠ[𝓝 x] twoMeanCurvature X * Aφ i - φ * Au i := by
        filter_upwards [hxU_nhds] with z hz
        dsimp only [F, Pi.sub_apply, Pi.mul_apply, Aφ, Au]
        simp only [hz, ↓reduceIte, Fin.sum_univ_two]
        ring
      have hfd := ((hu_diff.hasFDerivAt.mul (hA_diff i).1.hasFDerivAt).sub
        (hφ_diff.hasFDerivAt.mul (hA_diff i).2.hasFDerivAt)).fderiv
      rw [hev.fderiv_eq, hfd]
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
      ring
    dsimp only
    rw [hterm 0, hterm 1, immersionLaplaceBeltrami_def, immersionLaplaceBeltrami_def]
    have hsym_inv : (immersionMetric X x)⁻¹ 1 0 = (immersionMetric X x)⁻¹ 0 1 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1)
        (immersionMetric_symm X x).inv.eq
    have hcross_cancel :
        (fderiv ℝ (twoMeanCurvature X) x (planeBasisVec 0) * Aφ 0 x +
            fderiv ℝ (twoMeanCurvature X) x (planeBasisVec 1) * Aφ 1 x) -
          (fderiv ℝ φ x (planeBasisVec 0) * Au 0 x +
            fderiv ℝ φ x (planeBasisVec 1) * Au 1 x) = 0 := by
      simp only [Aφ, Au, Fin.sum_univ_two, hsym_inv]; ring
    have hsum_lap :
        twoMeanCurvature X x *
            (fderiv ℝ (Aφ 0) x (planeBasisVec 0) + fderiv ℝ (Aφ 1) x (planeBasisVec 1)) -
          φ x * (fderiv ℝ (Au 0) x (planeBasisVec 0) + fderiv ℝ (Au 1) x (planeBasisVec 1)) =
        (twoMeanCurvature X x * ((areaDensity X x)⁻¹ *
            ∑ i : Fin 2, fderiv ℝ (Aφ i) x (planeBasisVec i)) -
          φ x * ((areaDensity X x)⁻¹ *
            ∑ i : Fin 2, fderiv ℝ (Au i) x (planeBasisVec i))) * areaDensity X x := by
      simp only [Fin.sum_univ_two]
      field_simp [hρ_ne]
    linarith
  have hr₂_lt : (r₁ + R) / 2 < R := by linarith
  have hr₁_lt : ε < (r₁ + R) / 2 := by linarith
  have hdiv_int := integral_annulus_div_plane2 hε hr₁_lt hr₂_lt (hF_cd 0) (hF_cd 1) hF_vanish
  have hA_meas : MeasurableSet {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R} :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  rw [← setIntegral_congr_fun hA_meas hdiv_eq, hdiv_int]
  have hbdry_eq : ∀ θ : ℝ,
      (F 0 (polarPlaneVec ε θ) * Real.cos θ + F 1 (polarPlaneVec ε θ) * Real.sin θ) * ε =
        twoMeanCurvature X (polarPlaneVec ε θ) *
          (nooCosPsi c₀ ρB ε * deriv (fun ρ ↦ φ (polarPlaneVec ρ θ)) ε) * ε -
        φ (polarPlaneVec ε θ) * (nooCosPsi c₀ ρB ε * (2 * c₀ / ε)) * ε := by
    intro θ
    let x := polarPlaneVec ε θ
    have hx_norm : ‖x‖ = ε := norm_polarPlaneVec hε.le θ
    have hx_p : 0 < ‖x‖ ∧ ‖x‖ < R := by rw [hx_norm]; exact ⟨hε, hεr₁.trans hr₁R⟩
    have hxU : x ∈ U := hx_p
    have hcos_pos : 0 < nooCosPsi c₀ ρB ε :=
      nooCosPsi_pos_of_abs_lt_one (hq ε ⟨hε, hεr₁.trans hr₁R⟩)
    have hginv_x :
        areaDensity X x • (immersionMetric X x)⁻¹ =
          Matrix.of fun i j : Fin 2 ↦
            (if i = j then 1 / nooCosPsi c₀ ρB ε else 0) -
              (c₀ ^ 2 * nooLog ρB ε ^ 2 / nooCosPsi c₀ ρB ε) * (x i * x j) := by
      have h := nooGraphImmersion_areaDensity_smul_inv_metric (z₀ := z₀) hρB hq hx_p
      rwa [hx_norm] at h
    have hF_eval : ∀ i : Fin 2, F i x =
        ∑ j : Fin 2, (areaDensity X x • (immersionMetric X x)⁻¹) i j *
          (twoMeanCurvature X x * fderiv ℝ φ x (planeBasisVec j) -
            φ x * fderiv ℝ (twoMeanCurvature X) x (planeBasisVec j)) := by
      intro i
      dsimp only [F]
      simp only [hxU, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hrad_eig : ∀ i : Fin 2,
        Real.cos θ * (areaDensity X x • (immersionMetric X x)⁻¹) 0 i +
          Real.sin θ * (areaDensity X x • (immersionMetric X x)⁻¹) 1 i =
          nooCosPsi c₀ ρB ε * (if i = 0 then Real.cos θ else Real.sin θ) := by
      intro i
      rw [hginv_x]
      have hx0 : x 0 = ε * Real.cos θ := polarPlaneVec_apply_zero ε θ
      have hx1 : x 1 = ε * Real.sin θ := polarPlaneVec_apply_one ε θ
      have hcos_sq : nooCosPsi c₀ ρB ε ^ 2 = 1 - nooQ c₀ ρB ε ^ 2 := by
        rw [nooCosPsi_def, Real.sq_sqrt]
        nlinarith [abs_lt.mp (hq ε ⟨hε, hεr₁.trans hr₁R⟩)]
      have hq_id : c₀ ^ 2 * nooLog ρB ε ^ 2 * ε ^ 2 = nooQ c₀ ρB ε ^ 2 := by
        rw [nooQ_def]; ring
      have hsc := Real.sin_sq_add_cos_sq θ
      rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl <;>
        simp only [Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero, hx0, hx1]
      · field_simp [hcos_pos.ne']
        linear_combination -Real.cos θ * hcos_sq - Real.cos θ * hq_id -
          Real.cos θ * (c₀ ^ 2 * nooLog ρB ε ^ 2 * ε ^ 2) * hsc
      · field_simp [hcos_pos.ne']
        linear_combination -Real.sin θ * hcos_sq - Real.sin θ * hq_id -
          Real.sin θ * (c₀ ^ 2 * nooLog ρB ε ^ 2 * ε ^ 2) * hsc
    have hdφ_rad : deriv (fun ρ ↦ φ (polarPlaneVec ρ θ)) ε =
        fderiv ℝ φ x (planeBasisVec 0) * Real.cos θ +
          fderiv ℝ φ x (planeBasisVec 1) * Real.sin θ := by
      have hd := (hasDerivAt_polar_radial (ρ := ε) (θ := θ)
        (hφ.differentiable (by norm_num) x)).deriv
      rw [hd]
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    have hdu_rad : fderiv ℝ (twoMeanCurvature X) x (planeBasisVec 0) * Real.cos θ +
        fderiv ℝ (twoMeanCurvature X) x (planeBasisVec 1) * Real.sin θ = 2 * c₀ / ε := by
      have hev_u : twoMeanCurvature X =ᶠ[𝓝 x] fun y ↦ c₀ * (2 * nooLog ρB ‖y‖ + 1) := by
        filter_upwards [hU_open.mem_nhds hxU] with y hy
        exact nooGraphImmersion_twoMeanCurvature_eq hρB hq hy
      have hnorm_d : HasFDerivAt (fun y : Plane2 ↦ ‖y‖) ((‖x‖⁻¹) • innerSL ℝ x) x :=
        TauCeti.hasFDerivAt_norm_of_ne (norm_pos_iff.mp hx_p.1)
      have hu_d : HasFDerivAt (fun y : Plane2 ↦ c₀ * (2 * nooLog ρB ‖y‖ + 1))
          ((2 * c₀ / ‖x‖ ^ 2) • innerSL ℝ x) x := by
        have hL := (hasDerivAt_nooLog hρB hx_p.1).comp_hasFDerivAt x hnorm_d
        have hc := ((hL.const_mul 2).add_const 1).const_mul c₀
        refine hc.congr_fderiv ?_
        ext w
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
        field_simp [hx_p.1.ne']
      rw [hev_u.fderiv_eq, hu_d.fderiv]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, hx_norm]
      have hir0 : inner ℝ x (planeBasisVec 0) = ε * Real.cos θ := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [planeBasisVec_apply, x]
      have hir1 : inner ℝ x (planeBasisVec 1) = ε * Real.sin θ := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [planeBasisVec_apply, x]
      have hsc := Real.sin_sq_add_cos_sq θ
      calc (2 * c₀ / ε ^ 2) * inner ℝ x (planeBasisVec 0) * Real.cos θ +
            (2 * c₀ / ε ^ 2) * inner ℝ x (planeBasisVec 1) * Real.sin θ
          = (2 * c₀ / ε) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
            rw [hir0, hir1]
            field_simp [hε.ne']
            ring
        _ = 2 * c₀ / ε := by rw [hsc, mul_one]
    rw [hF_eval 0, hF_eval 1, Fin.sum_univ_two, Fin.sum_univ_two]
    have hlin : (∑ j : Fin 2, (areaDensity X x • (immersionMetric X x)⁻¹) 0 j *
          (twoMeanCurvature X x * fderiv ℝ φ x (planeBasisVec j) -
            φ x * fderiv ℝ (twoMeanCurvature X) x (planeBasisVec j))) * Real.cos θ +
        (∑ j : Fin 2, (areaDensity X x • (immersionMetric X x)⁻¹) 1 j *
          (twoMeanCurvature X x * fderiv ℝ φ x (planeBasisVec j) -
            φ x * fderiv ℝ (twoMeanCurvature X) x (planeBasisVec j))) * Real.sin θ =
        (Real.cos θ * (areaDensity X x • (immersionMetric X x)⁻¹) 0 0 +
            Real.sin θ * (areaDensity X x • (immersionMetric X x)⁻¹) 1 0) *
          (twoMeanCurvature X x * fderiv ℝ φ x (planeBasisVec 0) -
            φ x * fderiv ℝ (twoMeanCurvature X) x (planeBasisVec 0)) +
        (Real.cos θ * (areaDensity X x • (immersionMetric X x)⁻¹) 0 1 +
            Real.sin θ * (areaDensity X x • (immersionMetric X x)⁻¹) 1 1) *
          (twoMeanCurvature X x * fderiv ℝ φ x (planeBasisVec 1) -
            φ x * fderiv ℝ (twoMeanCurvature X) x (planeBasisVec 1)) := by
      simp only [Fin.sum_univ_two]; ring
    simp only [Fin.sum_univ_two] at hlin
    dsimp only [x] at hlin hrad_eig hdφ_rad hdu_rad ⊢
    rw [hlin, hrad_eig 0, hrad_eig 1]
    simp only [↓reduceIte, one_ne_zero]
    rw [hdφ_rad]
    linear_combination -nooCosPsi c₀ ρB ε * φ (polarPlaneVec ε θ) * ε * hdu_rad
  have hcont_t1 : Continuous (fun θ : ℝ ↦ twoMeanCurvature X (polarPlaneVec ε θ) *
      (nooCosPsi c₀ ρB ε * deriv (fun ρ ↦ φ (polarPlaneVec ρ θ)) ε) * ε) := by
    have h2H_eq : ∀ θ : ℝ, twoMeanCurvature X (polarPlaneVec ε θ) = c₀ * (2 * nooLog ρB ε + 1) := by
      intro θ
      have hpx : 0 < ‖polarPlaneVec ε θ‖ ∧ ‖polarPlaneVec ε θ‖ < R := by
        rw [norm_polarPlaneVec hε.le θ]; exact ⟨hε, hεr₁.trans hr₁R⟩
      rw [nooGraphImmersion_twoMeanCurvature_eq hρB hq hpx, norm_polarPlaneVec hε.le θ]
    have hd_eq : ∀ θ : ℝ, deriv (fun ρ ↦ φ (polarPlaneVec ρ θ)) ε =
        fderiv ℝ φ (polarPlaneVec ε θ) (planeBasisVec 0) * Real.cos θ +
          fderiv ℝ φ (polarPlaneVec ε θ) (planeBasisVec 1) * Real.sin θ := by
      intro θ
      rw [(hasDerivAt_polar_radial (hφ.differentiable (by norm_num) _)).deriv]
      simp only [map_add, map_smul, smul_eq_mul]; ring
    simp_rw [h2H_eq, hd_eq]
    have hc0 : Continuous (fun θ : ℝ ↦ fderiv ℝ φ (polarPlaneVec ε θ) (planeBasisVec 0)) :=
      ((hφ.continuous_fderiv (by norm_num)).comp
        (continuous_polarPlaneVec_uncurry.comp (continuous_const.prodMk continuous_id))).clm_apply
        continuous_const
    have hc1 : Continuous (fun θ : ℝ ↦ fderiv ℝ φ (polarPlaneVec ε θ) (planeBasisVec 1)) :=
      ((hφ.continuous_fderiv (by norm_num)).comp
        (continuous_polarPlaneVec_uncurry.comp (continuous_const.prodMk continuous_id))).clm_apply
        continuous_const
    exact (continuous_const.mul (continuous_const.mul
      ((hc0.mul Real.continuous_cos).add (hc1.mul Real.continuous_sin)))).mul continuous_const
  have hcont_t2 : Continuous (fun θ : ℝ ↦
      φ (polarPlaneVec ε θ) * (nooCosPsi c₀ ρB ε * (2 * c₀ / ε)) * ε) :=
    ((hφ.continuous.comp (continuous_polarPlaneVec_uncurry.comp
      (continuous_const.prodMk continuous_id))).mul continuous_const).mul continuous_const
  rw [intervalIntegral.integral_congr (fun θ _ ↦ hbdry_eq θ),
    intervalIntegral.integral_sub (hcont_t1.intervalIntegrable _ _)
      (hcont_t2.intervalIntegrable _ _)]
  rw [neg_sub, sub_eq_add_neg, add_comm]

/-! ### `nooAreaMeasure` integration bridge and local integrability -/

private lemma measurable_nooAreaDensity (c₀ ρB : ℝ) :
    Measurable fun x : Plane2 ↦ ENNReal.ofReal (1 / nooCosPsi c₀ ρB ‖x‖) := by
  have hm : Measurable (fun x : Plane2 ↦ 1 / nooCosPsi c₀ ρB ‖x‖) := by
    simp_rw [nooCosPsi_def, nooQ_def, nooLog_def]
    measurability
  exact ENNReal.measurable_ofReal.comp hm

private lemma nooAreaDensity_ae_eq_areaDensity {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {s : Set Plane2}
    (hs : s ⊆ Metric.ball (0 : Plane2) R) :
    (fun x : Plane2 ↦ (ENNReal.ofReal (1 / nooCosPsi c₀ ρB ‖x‖)).toReal) =ᵐ[
        volume.restrict s]
      areaDensity (nooGraphImmersion c₀ ρB z₀) := by
  have hball : (fun x : Plane2 ↦ (ENNReal.ofReal (1 / nooCosPsi c₀ ρB ‖x‖)).toReal) =ᵐ[
      volume.restrict (Metric.ball (0 : Plane2) R)]
      areaDensity (nooGraphImmersion c₀ ρB z₀) := by
    have hset : Metric.ball (0 : Plane2) R \ {0} =ᵐ[volume] Metric.ball (0 : Plane2) R := by
      rw [ae_eq_set]
      exact ⟨by simp, measure_mono_null (fun x hx ↦ by
        simp only [Set.mem_sdiff, not_and, not_not] at hx; exact hx.2 hx.1) (measure_singleton 0)⟩
    rw [← Measure.restrict_congr_set hset]
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet]
      with x hx
    have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
    have hcos_pos : 0 < nooCosPsi c₀ ρB ‖x‖ := nooCosPsi_pos_of_abs_lt_one (hq ‖x‖ ⟨hx0, hxR⟩)
    rw [ENNReal.toReal_ofReal (div_nonneg zero_le_one hcos_pos.le),
      nooGraphImmersion_areaDensity_eq hρB hq ⟨hx0, hxR⟩]
  exact ae_mono (Measure.restrict_mono hs le_rfl) hball

/-- Set integral against `nooAreaMeasure c₀ ρB Ω` equals the weighted Euclidean integral with
`areaDensity (nooGraphImmersion c₀ ρB z₀)` on any measurable `s ⊆ Ω`. -/
theorem setIntegral_nooAreaMeasure {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {Ω : Opens Plane2}
    (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R) {s : Set Plane2}
    (hs_meas : MeasurableSet s) (hsΩ : s ⊆ Ω) (g : Plane2 → ℝ) :
    ∫ x in s, g x ∂nooAreaMeasure c₀ ρB Ω =
      ∫ x in s, g x * areaDensity (nooGraphImmersion c₀ ρB z₀) x := by
  rw [nooAreaMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (measurable_nooAreaDensity c₀ ρB) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g hs_meas,
    Measure.restrict_restrict hs_meas, inter_eq_self_of_subset_left hsΩ]
  refine integral_congr_ae ?_
  filter_upwards [nooAreaDensity_ae_eq_areaDensity (z₀ := z₀) hρB hq (hsΩ.trans hΩ)] with x hx
  rw [smul_eq_mul, hx, mul_comm]

/-- Global integral against `nooAreaMeasure c₀ ρB Ω` equals the Euclidean set integral over `Ω`
against `areaDensity (nooGraphImmersion c₀ ρB z₀)`. -/
theorem integral_nooAreaMeasure {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {Ω : Opens Plane2}
    (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R) (g : Plane2 → ℝ) :
    ∫ x, g x ∂nooAreaMeasure c₀ ρB Ω =
      ∫ x in (Ω : Set Plane2), g x * areaDensity (nooGraphImmersion c₀ ρB z₀) x := by
  rw [nooAreaMeasure_def, ← setIntegral_univ, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (measurable_nooAreaDensity c₀ ρB) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g
    MeasurableSet.univ, Measure.restrict_univ]
  refine integral_congr_ae ?_
  filter_upwards [nooAreaDensity_ae_eq_areaDensity (z₀ := z₀) hρB hq hΩ] with x hx
  rw [smul_eq_mul, hx, mul_comm]

/-- Any nonempty compact subset of `Metric.ball 0 R` lies inside `Metric.ball 0 r₀` for some
`r₀ ∈ (0, R)`. -/
theorem exists_ball_radius_of_compact_subset {R : ℝ} {K : Set Plane2}
    (hK : IsCompact K) (hKR : K ⊆ Metric.ball (0 : Plane2) R) (hKne : K.Nonempty) :
    ∃ r₀ ∈ Ioo 0 R, K ⊆ Metric.ball (0 : Plane2) r₀ := by
  obtain ⟨x_max, hx_max, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hxR : ‖x_max‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hKR hx_max
  refine ⟨(‖x_max‖ + R) / 2, ⟨by linarith [norm_nonneg x_max], by linarith⟩, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hmx : ‖x‖ ≤ ‖x_max‖ := hmax hx
  linarith

/-- Uniform positive lower bound `m ≤ cos ψ(‖x‖) ≤ 1` on `Metric.ball 0 r₀` for `0 < r₀ < R`. -/
theorem cosPsi_bounds_on_ball {c₀ ρB R r₀ : ℝ} (hρB : 0 < ρB) (hr₀ : 0 < r₀)
    (hr₀R : r₀ < R) (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) :
    ∃ m > 0, ∀ x ∈ Metric.ball (0 : Plane2) r₀,
      m ≤ nooCosPsi c₀ ρB ‖x‖ ∧ nooCosPsi c₀ ρB ‖x‖ ≤ 1 := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_cosPsi_pos_lowerBound hρB hr₀ hr₀R hq
  refine ⟨min c₁ 1, lt_min hc₁_pos zero_lt_one, fun x hx ↦ ?_⟩
  have hle1 : nooCosPsi c₀ ρB ‖x‖ ≤ 1 := by
    rw [nooCosPsi_def, Real.sqrt_le_one]
    nlinarith [sq_nonneg (nooQ c₀ ρB ‖x‖)]
  rcases eq_or_ne x 0 with rfl | hx0
  · refine ⟨(min_le_right c₁ 1).trans_eq ?_, hle1⟩
    simp [nooCosPsi_def, nooQ_def]
  · have hx_mem : ‖x‖ ∈ Ioo 0 r₀ := ⟨norm_pos_iff.mpr hx0, by simpa [dist_zero_right] using hx⟩
    exact ⟨(min_le_left c₁ 1).trans (hc₁ ‖x‖ ⟨hx_mem.1.le, hx_mem.2.le⟩), hle1⟩

/-- Equivalence of local integrability on `Ω ⊆ Metric.ball 0 R` with respect to
`nooAreaMeasure c₀ ρB Ω` and Lebesgue `volume`. -/
theorem locallyIntegrableOn_nooAreaMeasure_iff {c₀ ρB R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {Ω : Opens Plane2}
    (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R) (g : Plane2 → ℝ) :
    LocallyIntegrableOn g Ω (nooAreaMeasure c₀ ρB Ω) ↔ LocallyIntegrableOn g Ω volume := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed,
    locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  refine forall₃_congr fun K hKΩ hK ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [integrableOn_empty]
  obtain ⟨r₀, ⟨hr₀_pos, hr₀R⟩, hKr₀⟩ := exists_ball_radius_of_compact_subset hK (hKΩ.trans hΩ) hKne
  obtain ⟨m, hm_pos, hm⟩ := cosPsi_bounds_on_ball hρB hr₀_pos hr₀R hq
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  let w : Plane2 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (1 / nooCosPsi c₀ ρB ‖x‖)
  have hrest : (nooAreaMeasure c₀ ρB Ω).restrict K = (volume.restrict K).withDensity w := by
    rw [nooAreaMeasure_def, restrict_withDensity hK_meas, Measure.restrict_restrict hK_meas,
      inter_eq_self_of_subset_left hKΩ]
  change Integrable g ((nooAreaMeasure c₀ ρB Ω).restrict K) ↔ Integrable g (volume.restrict K)
  rw [hrest, integrable_withDensity_iff (measurable_nooAreaDensity c₀ ρB)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hw_bd : ∀ x ∈ K, 1 ≤ (w x).toReal ∧ (w x).toReal ≤ m⁻¹ := fun x hx ↦ by
    obtain ⟨hm1, hm2⟩ := hm x (hKr₀ hx)
    have hcos_pos : 0 < nooCosPsi c₀ ρB ‖x‖ := hm_pos.trans_le hm1
    have h1 : 1 ≤ 1 / nooCosPsi c₀ ρB ‖x‖ := (one_le_div hcos_pos).mpr hm2
    have h2 : 1 / nooCosPsi c₀ ρB ‖x‖ ≤ m⁻¹ := by
      rw [one_div]; exact inv_anti₀ hm_pos hm1
    dsimp only [w]
    rw [ENNReal.toReal_ofReal (by positivity)]
    exact ⟨h1, h2⟩
  have hw_meas : Measurable (fun x : Plane2 ↦ (w x).toReal) :=
    (measurable_nooAreaDensity c₀ ρB).ennreal_toReal
  constructor
  · intro hgw
    have hpos : ∀ x ∈ K, (w x).toReal ≠ 0 := fun x hx ↦ by linarith [(hw_bd x hx).1]
    have hae_eq : (fun x ↦ (g x * (w x).toReal) * (w x).toReal⁻¹) =ᵐ[volume.restrict K] g := by
      filter_upwards [ae_restrict_mem hK_meas] with x hx
      field_simp [hpos x hx]
    have haesm : AEStronglyMeasurable g (volume.restrict K) :=
      (hgw.aestronglyMeasurable.mul hw_meas.inv.aestronglyMeasurable).congr hae_eq
    refine hgw.mono haesm ?_
    filter_upwards [ae_restrict_mem hK_meas] with x hx
    have h1 := (hw_bd x hx).1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (zero_lt_one.trans_le h1)]
    exact le_mul_of_one_le_right (abs_nonneg _) h1
  · intro hg
    have haesm : AEStronglyMeasurable (fun x ↦ g x * (w x).toReal) (volume.restrict K) :=
      hg.aestronglyMeasurable.mul hw_meas.aestronglyMeasurable
    refine (hg.const_mul m⁻¹).mono haesm ?_
    filter_upwards [ae_restrict_mem hK_meas] with x hx
    have h1 := (hw_bd x hx).1
    have h2 := (hw_bd x hx).2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (zero_le_one.trans h1), abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    calc |g x| * (w x).toReal ≤ |g x| * m⁻¹ := by gcongr
      _ = m⁻¹ * |g x| := mul_comm _ _

/-- Elementary bound `|log(‖x‖ / ρB)| ≤ (1 + |log ρB|) (1 + |log ‖x‖|)`. -/
theorem abs_nooLog_le (ρB : ℝ) (x : Plane2) :
    |nooLog ρB ‖x‖| ≤ (1 + |Real.log ρB|) * (1 + |Real.log ‖x‖|) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [norm_zero, nooLog_def, zero_div, Real.log_zero, abs_zero]
    positivity
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have h1 : |nooLog ρB ‖x‖| ≤ |Real.log ‖x‖| + |Real.log ρB| := by
      rw [nooLog_def]
      rcases le_or_gt ρB 0 with hρB | hρB
      · have : ‖x‖ / ρB ≤ 0 := div_nonpos_of_nonneg_of_nonpos hx_pos.le hρB
        rcases eq_or_lt_of_le hρB with rfl | hlt
        · simp
        · simp [Real.log_div hx_pos.ne' hlt.ne]
          linarith [abs_sub (Real.log ‖x‖) (Real.log ρB)]
      · rw [Real.log_div hx_pos.ne' hρB.ne']
        exact abs_sub _ _
    have h2 : |Real.log ‖x‖| + |Real.log ρB| ≤ (1 + |Real.log ρB|) * (1 + |Real.log ‖x‖|) := by
      nlinarith [abs_nonneg (Real.log ‖x‖), abs_nonneg (Real.log ρB)]
    exact h1.trans h2

/-- Any measurable function bounded a.e. on subballs `Metric.ball 0 r₀` by
`C (1 + |log ‖x‖|)^q` (`q ≥ 0`) is locally integrable on `Ω ⊆ Metric.ball 0 R`. -/
theorem locallyIntegrableOn_of_abs_le_log_pow {R q : ℝ} (hq : 0 ≤ q)
    {Ω : Opens Plane2} (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R)
    {f : Plane2 → ℝ} (hf_meas : Measurable f)
    (hbd : ∀ r₀ ∈ Ioo 0 R, ∃ C ≥ 0, ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane2) r₀),
      |f x| ≤ C * (1 + |Real.log ‖x‖|) ^ q) :
    LocallyIntegrableOn f Ω volume := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro K hKΩ hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact integrableOn_empty
  obtain ⟨r₀, hr₀, hKr₀⟩ := exists_ball_radius_of_compact_subset hK (hKΩ.trans hΩ) hKne
  obtain ⟨C, _, hC⟩ := hbd r₀ hr₀
  have hlog := (integrableOn_ball_one_add_abs_log_rpow hr₀.1 hq).const_mul C
  refine IntegrableOn.mono_set (hlog.mono' hf_meas.aestronglyMeasurable ?_) hKr₀
  filter_upwards [hC] with x hx
  rw [Real.norm_eq_abs]
  exact hx

/-- `twoMeanCurvature (nooGraphImmersion c₀ ρB z₀)` is locally integrable with respect to
`nooAreaMeasure c₀ ρB Ω`. -/
theorem locallyIntegrableOn_twoMeanCurvature_nooAreaMeasure {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {Ω : Opens Plane2}
    (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R) :
    LocallyIntegrableOn (twoMeanCurvature (nooGraphImmersion c₀ ρB z₀)) Ω
      (nooAreaMeasure c₀ ρB Ω) := by
  rw [locallyIntegrableOn_nooAreaMeasure_iff hρB hq hΩ]
  let g : Plane2 → ℝ := fun x ↦ c₀ * (2 * nooLog ρB ‖x‖ + 1)
  have hg_meas : Measurable g := by
    dsimp only [g]; simp_rw [nooLog_def]; measurability
  have hg_loc : LocallyIntegrableOn g Ω volume := by
    refine locallyIntegrableOn_of_abs_le_log_pow zero_le_one hΩ hg_meas fun r₀ _ ↦ ?_
    refine ⟨|c₀| * (2 * (1 + |Real.log ρB|) + 1), by positivity, ae_of_all _ fun x ↦ ?_⟩
    have hL := abs_nooLog_le ρB x
    have h1 : (1 : ℝ) ≤ 1 + |Real.log ‖x‖| := le_add_of_nonneg_right (abs_nonneg _)
    dsimp only [g]
    rw [abs_mul, Real.rpow_one]
    calc |c₀| * |2 * nooLog ρB ‖x‖ + 1|
        ≤ |c₀| * (2 * |nooLog ρB ‖x‖| + 1) := by
          gcongr; exact (abs_add_le _ _).trans (by simp [abs_mul])
      _ ≤ |c₀| * (2 * ((1 + |Real.log ρB|) * (1 + |Real.log ‖x‖|)) + (1 + |Real.log ‖x‖|)) := by
          gcongr
      _ = |c₀| * (2 * (1 + |Real.log ρB|) + 1) * (1 + |Real.log ‖x‖|) := by ring
  refine hg_loc.congr ?_
  have hset : (Ω : Set Plane2) \ {0} =ᵐ[volume] (Ω : Set Plane2) := by
    rw [ae_eq_set]
    exact ⟨by simp, measure_mono_null (fun x hx ↦ by
      simp only [Set.mem_sdiff, not_and, not_not] at hx; exact hx.2 hx.1) (measure_singleton 0)⟩
  rw [← Measure.restrict_congr_set hset]
  filter_upwards [ae_restrict_mem (Ω.isOpen.sdiff isClosed_singleton).measurableSet] with x hx
  have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hΩ hx.1
  exact (nooGraphImmersion_twoMeanCurvature_eq hρB hq ⟨norm_pos_iff.mpr hx.2, hxR⟩).symm

/-- `meanCurvature (nooGraphImmersion c₀ ρB z₀)` is locally integrable with respect to
`nooAreaMeasure c₀ ρB Ω`. -/
theorem locallyIntegrableOn_meanCurvature_nooAreaMeasure {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {Ω : Opens Plane2}
    (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R) :
    LocallyIntegrableOn (meanCurvature (nooGraphImmersion c₀ ρB z₀)) Ω
      (nooAreaMeasure c₀ ρB Ω) := by
  have h := (locallyIntegrableOn_twoMeanCurvature_nooAreaMeasure (z₀ := z₀) hρB hq hΩ).smul
    (2⁻¹ : ℝ)
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, meanCurvature_def, div_eq_inv_mul]

/-- `gaussCurvature (nooGraphImmersion c₀ ρB z₀)` is locally integrable with respect to
`nooAreaMeasure c₀ ρB Ω`. -/
theorem locallyIntegrableOn_gaussCurvature_nooAreaMeasure {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {Ω : Opens Plane2}
    (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R) :
    LocallyIntegrableOn (gaussCurvature (nooGraphImmersion c₀ ρB z₀)) Ω
      (nooAreaMeasure c₀ ρB Ω) := by
  rw [locallyIntegrableOn_nooAreaMeasure_iff hρB hq hΩ]
  let g : Plane2 → ℝ := fun x ↦ c₀ ^ 2 * nooLog ρB ‖x‖ * (nooLog ρB ‖x‖ + 1)
  have hg_meas : Measurable g := by
    dsimp only [g]; simp_rw [nooLog_def]; measurability
  have hg_loc : LocallyIntegrableOn g Ω volume := by
    refine locallyIntegrableOn_of_abs_le_log_pow (q := 2) (by norm_num) hΩ hg_meas fun r₀ _ ↦ ?_
    let M := 1 + |Real.log ρB|
    refine ⟨c₀ ^ 2 * M * (M + 1), by positivity, ae_of_all _ fun x ↦ ?_⟩
    have hL := abs_nooLog_le ρB x
    have hpos : (1 : ℝ) ≤ 1 + |Real.log ‖x‖| := le_add_of_nonneg_right (abs_nonneg _)
    dsimp only [g]
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg c₀)]
    have hL1 : |nooLog ρB ‖x‖ + 1| ≤ (M + 1) * (1 + |Real.log ‖x‖|) := by
      calc |nooLog ρB ‖x‖ + 1| ≤ |nooLog ρB ‖x‖| + |(1 : ℝ)| := abs_add_le _ _
        _ = |nooLog ρB ‖x‖| + 1 := by simp
        _ ≤ M * (1 + |Real.log ‖x‖|) + 1 * (1 + |Real.log ‖x‖|) := by
            gcongr; simp [hpos]
        _ = (M + 1) * (1 + |Real.log ‖x‖|) := by ring
    calc c₀ ^ 2 * |nooLog ρB ‖x‖| * |nooLog ρB ‖x‖ + 1|
        ≤ c₀ ^ 2 * (M * (1 + |Real.log ‖x‖|)) * ((M + 1) * (1 + |Real.log ‖x‖|)) := by gcongr
      _ = c₀ ^ 2 * M * (M + 1) * (1 + |Real.log ‖x‖|) ^ (2 : ℝ) := by
          rw [Real.rpow_two]; ring
  refine hg_loc.congr ?_
  have hset : (Ω : Set Plane2) \ {0} =ᵐ[volume] (Ω : Set Plane2) := by
    rw [ae_eq_set]
    exact ⟨by simp, measure_mono_null (fun x hx ↦ by
      simp only [Set.mem_sdiff, not_and, not_not] at hx; exact hx.2 hx.1) (measure_singleton 0)⟩
  rw [← Measure.restrict_congr_set hset]
  filter_upwards [ae_restrict_mem (Ω.isOpen.sdiff isClosed_singleton).measurableSet] with x hx
  have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hΩ hx.1
  exact (nooGraphImmersion_gaussCurvature_eq hρB hq ⟨norm_pos_iff.mpr hx.2, hxR⟩).symm

/-- The nonlinear Canham--Helfrich term `(2H - c₀)(2H² - 2K + c₀ H)` equals `2 c₀ K` a.e. on `Ω`
and is locally integrable with respect to `nooAreaMeasure c₀ ρB Ω`. -/
theorem locallyIntegrableOn_nonlinTerm_nooAreaMeasure {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {Ω : Opens Plane2}
    (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) R) :
    let X := nooGraphImmersion c₀ ρB z₀
    LocallyIntegrableOn
      (fun x ↦ (twoMeanCurvature X x - c₀) *
        (2 * meanCurvature X x ^ 2 - 2 * gaussCurvature X x + c₀ * meanCurvature X x))
      Ω (nooAreaMeasure c₀ ρB Ω) := by
  intro X
  have hK := (locallyIntegrableOn_gaussCurvature_nooAreaMeasure (z₀ := z₀) hρB hq hΩ).smul
    (2 * c₀)
  refine hK.congr ?_
  have hnull : (nooAreaMeasure c₀ ρB Ω) {0} = 0 := by
    rw [nooAreaMeasure_def, withDensity_apply _ (measurableSet_singleton (0 : Plane2)),
      setLIntegral_measure_zero _ _ (by simp)]
  have hae : (Ω : Set Plane2) \ {0} =ᵐ[nooAreaMeasure c₀ ρB Ω] (Ω : Set Plane2) := by
    rw [ae_eq_set]
    exact ⟨by simp, measure_mono_null (fun x hx ↦ by
      simp only [Set.mem_sdiff, not_and, not_not] at hx; exact hx.2 hx.1) hnull⟩
  rw [← Measure.restrict_congr_set hae]
  filter_upwards [ae_restrict_mem (Ω.isOpen.sdiff isClosed_singleton).measurableSet] with x hx
  have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hΩ hx.1
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
  have hlap := nooGraphImmersion_laplaceBeltrami_twoMeanCurvature (z₀ := z₀) hρB hq ⟨hx0, hxR⟩
  have hech := nooGraphImmersion_eulerLagrangeCH_eq_zero (z₀ := z₀) hρB hq ⟨hx0, hxR⟩
  rw [eulerLagrangeCH_def, hlap] at hech
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

end Papers.arxiv_2609_28278
