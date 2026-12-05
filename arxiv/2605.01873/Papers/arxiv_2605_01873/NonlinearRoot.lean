module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov,
   "Threshold Decomposition of Vorticity Stretching and Palinstrophy",
   arXiv:2605.01873 (arXiv:2605.01873v3), https://arxiv.org/abs/2605.01873v3.
   Original paper copyright (c) 2026 Rishad Shahmurov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2605_01873.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Function.Coarea.Real

/-!
# Nonlinear Vorticity Root and Parabolic Scaling

Formalizes the nonlinear vorticity root $Z_p = f^{p/2}\xi = f^{p/2-1}\omega$, its pointwise
gradient identity $|\nabla Z_p|^2 = \frac{p^2}{4} f^{p-2}|\nabla f|^2 + f^p|\nabla\xi|^2$ on
$\{f > 0\}$, the critical $p = 3/2$ two-sided comparison
$\frac{16\nu}{9}\iint_{I \cap \{f > 0\}} |\nabla Z|^2 \le
\widehat{\mathfrak{Q}}_{3/2,I}^{\mathrm{diss}} \le
2\nu\iint_{I \cap \{f > 0\}} |\nabla Z|^2$, and the parabolic rescaling law
$\widehat{\mathfrak{Q}}_p^{\mathrm{diss}}[u_r; I] = r^{2p-3}
\widehat{\mathfrak{Q}}_p^{\mathrm{diss}}[u; Q_r]$ identifying the scale-critical exponent
$p_c = 3/2$ for `arXiv:2605.01873v3`.

## Main declarations
* `nonlinearVorticityRoot`, `nonlinearVorticityRoot_eq_rpow_smul_vorticity`,
  `velGradNormSq_nonlinearVorticityRoot_eq`
* `dissipativeLayerCake_three_halves_bounds`, `dissipativeLayerCakeReal_three_halves_bounds`
* `rescaledVel`, `vorticity_rescaledVel_eq`, `vorticityMag_rescaledVel_eq`,
  `vorticityDir_rescaledVel_eq`, `dissipativeLayerCake_rescaledVel`,
  `scale_critical_exponent_iff`

## Source correspondence
* `\label{prop:root}` — `nonlinearVorticityRoot`, `velGradNormSq_nonlinearVorticityRoot_eq`,
  `dissipativeLayerCake_three_halves_bounds`, `dissipativeLayerCakeReal_three_halves_bounds`
* `\label{prop:scaling}` — `rescaledVel`, `dissipativeLayerCake_rescaledVel`,
  `scale_critical_exponent_iff`

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2605_01873

open EuclideanSpace IncompressibleNavierStokes MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Nonlinear vorticity root $Z_p = f^{p/2}\xi$ -/

/-- Nonlinear vorticity root $Z_p(x, t) = f(x, t)^{p/2} \xi(x, t)$ for $p \in \mathbb{R}$,
defined to vanish where $f(x, t) = 0$. -/
def nonlinearVorticityRoot (p : ℝ) (u : Spacetime3 → Vec3) (z : Spacetime3) : Vec3 :=
  vorticityMag u z ^ (p / 2) • vorticityDir u z

lemma nonlinearVorticityRoot_def (p : ℝ) (u : Spacetime3 → Vec3) (z : Spacetime3) :
    nonlinearVorticityRoot p u z = vorticityMag u z ^ (p / 2) • vorticityDir u z := rfl

@[simp, grind =]
lemma nonlinearVorticityRoot_apply (p : ℝ) (u : Spacetime3 → Vec3) (z : Spacetime3) :
    nonlinearVorticityRoot p u z = vorticityMag u z ^ (p / 2) • vorticityDir u z := rfl

/-- At every point where $f(z) > 0$, $Z_p(z) = f(z)^{p/2 - 1} \omega(z)$. -/
theorem nonlinearVorticityRoot_eq_rpow_smul_vorticity {p : ℝ} {u : Spacetime3 → Vec3}
    {z : Spacetime3} (hf : 0 < vorticityMag u z) :
    nonlinearVorticityRoot p u z = vorticityMag u z ^ (p / 2 - 1) • vorticity u z := by
  rw [nonlinearVorticityRoot_def, vorticityDir_def, smul_smul, ← Real.rpow_neg_one,
    ← Real.rpow_add hf, sub_eq_add_neg]

private lemma vorticity_slice_hasFDerivAt_norm {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u)
    {z : Spacetime3} (hf : 0 < vorticityMag u z) :
    DifferentiableAt ℝ (fun y ↦ vorticity u (y, z.2)) z.1 ∧
    vorticity u z ≠ 0 ∧
    HasFDerivAt (fun y ↦ ‖vorticity u (y, z.2)‖)
      ((‖vorticity u z‖)⁻¹ •
        (innerSL ℝ (vorticity u z)).comp (fderiv ℝ (fun y ↦ vorticity u (y, z.2)) z.1)) z.1 := by
  let w : Vec3 → Vec3 := fun y ↦ vorticity u (y, z.2)
  have hw_cd : ContDiff ℝ 1 w :=
    (hu.comp (contDiff_id.prodMk contDiff_const)).vecCurl (by norm_num)
  have hwd : DifferentiableAt ℝ w z.1 := (hw_cd.differentiable one_ne_zero) z.1
  have hwz_ne : w z.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [← vorticityMag_def]; exact hf.ne')
  exact ⟨hwd, hwz_ne, hasFDerivAt_norm_comp_of_ne_zero hwd hwz_ne⟩

private lemma fderiv_vorticityDir_slice_apply {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u)
    {z : Spacetime3} (hf : 0 < vorticityMag u z) (j : Fin 3) :
    fderiv ℝ (fun y ↦ vorticityDir u (y, z.2)) z.1 (single j 1) =
      (vorticityMag u z)⁻¹ • (fderiv ℝ (fun y ↦ vorticity u (y, z.2)) z.1 (single j 1) -
        (∇ (fun y ↦ vorticityMag u (y, z.2)) z.1 j) • vorticityDir u z) := by
  obtain ⟨hwd, hwz_ne, hnd⟩ := vorticity_slice_hasFDerivAt_norm hu hf
  let w : Vec3 → Vec3 := fun y ↦ vorticity u (y, z.2)
  have hf_ne : vorticityMag u z ≠ 0 := hf.ne'
  have hinv : HasFDerivAt (fun y ↦ (‖w y‖)⁻¹)
      (-(‖w z.1‖ ^ 2)⁻¹ • ((‖w z.1‖)⁻¹ • (innerSL ℝ (w z.1)).comp (fderiv ℝ w z.1))) z.1 := by
    convert (hasDerivAt_inv (norm_ne_zero_iff.mpr hwz_ne)).comp_hasFDerivAt z.1 hnd using 1
    ext v; simp [w]
  have hsmul := hinv.smul hwd.hasFDerivAt
  have hgj : ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1 j =
      (vorticityMag u z)⁻¹ * ⟪w z.1, fderiv ℝ w z.1 (single j 1)⟫ := by
    rw [gradient_apply_eq_fderiv]
    change fderiv ℝ (fun y ↦ ‖w y‖) z.1 (single j 1) = _
    rw [hnd.fderiv]; simp [w]
  have hv_eq : (fun y ↦ vorticityDir u (y, z.2)) = (fun y ↦ (‖w y‖)⁻¹) • w :=
    funext fun y ↦ by rw [vorticityDir_def, vorticityMag_def]; rfl
  rw [hv_eq, hsmul.fderiv]
  ext i
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul, hgj]
  have hnorm_eq : ‖w z.1‖ = vorticityMag u z := (vorticityMag_def u z).symm
  rw [hnorm_eq]
  change _ = (vorticityMag u z)⁻¹ * (_ - _ * ((vorticityMag u z)⁻¹ * w z.1 i))
  field_simp [hf_ne]; ring

private lemma inner_vorticityDir_fderiv_slice_eq_zero {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u)
    {z : Spacetime3} (hf : 0 < vorticityMag u z) (j : Fin 3) :
    ⟪vorticityDir u z, fderiv ℝ (fun y ↦ vorticityDir u (y, z.2)) z.1 (single j 1)⟫ = 0 := by
  obtain ⟨_, hwz_ne, hnd⟩ := vorticity_slice_hasFDerivAt_norm hu hf
  let w : Vec3 → Vec3 := fun y ↦ vorticity u (y, z.2)
  have hunit : ‖vorticityDir u z‖ ^ 2 = 1 := by
    rw [vorticityDir_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf.le),
      vorticityMag_def, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwz_ne), one_pow]
  have hgj : ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1 j =
      ⟪vorticityDir u z, fderiv ℝ w z.1 (single j 1)⟫ := by
    rw [gradient_apply_eq_fderiv]
    change fderiv ℝ (fun y ↦ ‖w y‖) z.1 (single j 1) = _
    rw [hnd.fderiv]; simp [vorticityDir_def, w, inner_smul_left]
  rw [fderiv_vorticityDir_slice_apply hu hf j, inner_smul_right, inner_sub_right,
    inner_smul_right, real_inner_self_eq_norm_sq, hunit, mul_one, hgj, sub_self, mul_zero]

/-- Pointwise gradient identity for the nonlinear vorticity root $Z_p = f^{p/2}\xi$:
at every point $z$ with $f(z) > 0$,
$|\nabla Z_p(z)|_{\mathrm{HS}}^2 = \frac{p^2}{4} f(z)^{p-2} |\nabla f(z)|^2 +
f(z)^p |\nabla\xi(z)|_{\mathrm{HS}}^2$. -/
theorem velGradNormSq_nonlinearVorticityRoot_eq {p : ℝ} {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) {z : Spacetime3} (hf : 0 < vorticityMag u z) :
    velGradNormSq (spatialVelGrad (nonlinearVorticityRoot p u) z) =
      (p ^ 2 / 4) * vorticityMag u z ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 +
        vorticityMag u z ^ p * velGradNormSq (spatialVelGrad (vorticityDir u) z) := by
  obtain ⟨hwd, hwz_ne, hnd⟩ := vorticity_slice_hasFDerivAt_norm hu hf
  let w : Vec3 → Vec3 := fun y ↦ vorticity u (y, z.2)
  have hf_ne : vorticityMag u z ≠ 0 := hf.ne'
  have hdir_diff : DifferentiableAt ℝ (fun y ↦ vorticityDir u (y, z.2)) z.1 := by
    have hv_eq : (fun y ↦ vorticityDir u (y, z.2)) = (fun y ↦ (‖w y‖)⁻¹) • w :=
      funext fun y ↦ by rw [vorticityDir_def, vorticityMag_def]; rfl
    rw [hv_eq]
    exact (hnd.differentiableAt.inv (norm_ne_zero_iff.mpr hwz_ne)).smul hwd
  have hg_fderiv : HasFDerivAt (fun y ↦ vorticityMag u (y, z.2) ^ (p / 2))
      (((p / 2) * vorticityMag u z ^ (p / 2 - 1)) •
        ((‖w z.1‖)⁻¹ • (innerSL ℝ (w z.1)).comp (fderiv ℝ w z.1))) z.1 := by
    have hrp : HasDerivAt (fun r : ℝ ↦ r ^ (p / 2))
        ((p / 2) * vorticityMag u z ^ (p / 2 - 1)) (vorticityMag u z) :=
      Real.hasDerivAt_rpow_const (Or.inl hf_ne)
    exact hrp.comp_hasFDerivAt z.1 hnd
  have hZ_diff : DifferentiableAt ℝ (fun y ↦ nonlinearVorticityRoot p u (y, z.2)) z.1 :=
    hg_fderiv.differentiableAt.smul hdir_diff
  have hunit : ‖vorticityDir u z‖ ^ 2 = 1 := by
    rw [vorticityDir_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf.le),
      vorticityMag_def, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwz_ne), one_pow]
  have hg_val : ∀ j : Fin 3,
      ((p / 2) * vorticityMag u z ^ (p / 2 - 1)) *
        (((‖w z.1‖)⁻¹ • (innerSL ℝ (w z.1)).comp (fderiv ℝ w z.1)) (single j 1)) =
      (p / 2) * vorticityMag u z ^ (p / 2 - 1) * ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1 j :=
    fun j ↦ by
      rw [gradient_apply_eq_fderiv]
      change _ = (p / 2) * vorticityMag u z ^ (p / 2 - 1) *
        fderiv ℝ (fun y ↦ ‖w y‖) z.1 (single j 1)
      rw [hnd.fderiv]
  have hZ_col : ∀ j : Fin 3,
      fderiv ℝ (fun y ↦ nonlinearVorticityRoot p u (y, z.2)) z.1 (single j 1) =
        ((p / 2) * vorticityMag u z ^ (p / 2 - 1) *
          ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1 j) • vorticityDir u z +
          vorticityMag u z ^ (p / 2) •
            fderiv ℝ (fun y ↦ vorticityDir u (y, z.2)) z.1 (single j 1) := fun j ↦ by
    have hsm := hg_fderiv.smul hdir_diff.hasFDerivAt
    change fderiv ℝ ((fun y ↦ vorticityMag u (y, z.2) ^ (p / 2)) •
      (fun y ↦ vorticityDir u (y, z.2))) z.1 (single j 1) = _
    rw [hsm.fderiv]
    simp only [Prod.mk.eta, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul]
    have hgv := hg_val j
    simp only [smul_apply, smul_eq_mul] at hgv
    rw [hgv, add_comm]
  have hsq_half : (vorticityMag u z ^ (p / 2 - 1)) ^ 2 = vorticityMag u z ^ (p - 2) := by
    rw [← Real.rpow_natCast (vorticityMag u z ^ (p / 2 - 1)) 2, ← Real.rpow_mul hf.le]
    congr 1; ring
  have hsq_p : (vorticityMag u z ^ (p / 2)) ^ 2 = vorticityMag u z ^ p := by
    rw [← Real.rpow_natCast (vorticityMag u z ^ (p / 2)) 2, ← Real.rpow_mul hf.le]
    congr 1; ring
  have hcol : ∀ j : Fin 3,
      ∑ i : Fin 3, spatialVelGrad (nonlinearVorticityRoot p u) z i j ^ 2 =
        (p ^ 2 / 4) * vorticityMag u z ^ (p - 2) *
          (∇ (fun y ↦ vorticityMag u (y, z.2)) z.1 j) ^ 2 +
        vorticityMag u z ^ p *
          ∑ i : Fin 3, spatialVelGrad (vorticityDir u) z i j ^ 2 := fun j ↦ by
    have h1 : ∑ i : Fin 3, spatialVelGrad (nonlinearVorticityRoot p u) z i j ^ 2 =
        ‖fderiv ℝ (fun y ↦ nonlinearVorticityRoot p u (y, z.2)) z.1 (single j 1)‖ ^ 2 := by
      simp_rw [spatialVelGrad_eq_spatialGradVec, spatialGradVec_apply_eq_fderiv hZ_diff,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have h2 : ∑ i : Fin 3, spatialVelGrad (vorticityDir u) z i j ^ 2 =
        ‖fderiv ℝ (fun y ↦ vorticityDir u (y, z.2)) z.1 (single j 1)‖ ^ 2 := by
      simp_rw [spatialVelGrad_eq_spatialGradVec, spatialGradVec_apply_eq_fderiv hdir_diff,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [h1, h2, hZ_col j, norm_add_sq_real, inner_smul_left, inner_smul_right,
      inner_vorticityDir_fderiv_slice_eq_zero hu hf j]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hunit, mul_one, mul_zero,
      add_zero]
    rw [hsq_half, hsq_p]; ring
  rw [velGradNormSq_apply, Finset.sum_comm]
  simp_rw [hcol, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← velGradNormSq_apply]
  congr 1; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

private lemma contDiff_one_vorticity_nr {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (vorticity u) := by
  rw [show vorticity u = fun w : Spacetime3 ↦ WithLp.toLp 2 fun m ↦
      fderiv ℝ (fun y ↦ u (y, w.2) (curlIndexPair m).2) w.1 (single (curlIndexPair m).1 1) -
        fderiv ℝ (fun y ↦ u (y, w.2) (curlIndexPair m).1) w.1 (single (curlIndexPair m).2 1) from
    funext fun w ↦ (vorticity_def u w).trans (vecCurl_def (fun x ↦ u (x, w.2)) w.1)]
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun m ↦ ?_)
  have hsf : ∀ (k a : Fin 3) (w : Spacetime3),
      fderiv ℝ (fun y ↦ u (y, w.2) k) w.1 (single a 1) =
        fderiv ℝ (fun q : Spacetime3 ↦ u q k) w (single a 1, 0) := fun k a w ↦ by
    have hc : HasFDerivAt (fun y : Vec3 ↦ (y, w.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) w.1 :=
      (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
    exact congr_arg (· (single a 1)) (((((proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hu).differentiable
      (by norm_num) w).hasFDerivAt).comp w.1 hc).fderiv
  simp_rw [hsf]; exact (((((proj _ : Vec3 →L[ℝ] ℝ).contDiff.comp hu).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiff_const).sub
    ((((proj _ : Vec3 →L[ℝ] ℝ).contDiff.comp hu).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiff_const))

private lemma measurable_ite_of_isOpen_continuousOn {U : Set Spacetime3} [DecidablePred (· ∈ U)]
    (hU : IsOpen U) {g : Spacetime3 → ℝ} (hg : ContinuousOn g U) :
    Measurable (fun z : Spacetime3 ↦ if z ∈ U then g z else 0) := by
  have heq : (fun z : Spacetime3 ↦ if z ∈ U then g z else 0) =
      Function.extend Subtype.val (U.domRestrict g) (fun _ ↦ 0) := by
    ext z
    by_cases hz : z ∈ U
    · simp [hz, Function.extend_val_apply]
    · simp [hz, Function.extend_apply']
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe hU.measurableSet).measurable_extend
    (continuousOn_iff_continuous_domRestrict.mp hg).measurable measurable_const

private lemma contDiff_one_norm_vorticity_sq_nr {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (fun q : Spacetime3 ↦ ‖vorticity u q‖ ^ 2) := by
  have hω_cd := contDiff_one_vorticity_nr hu
  rw [show (fun q : Spacetime3 ↦ ‖vorticity u q‖ ^ 2) =
      fun q ↦ ⟪vorticity u q, vorticity u q⟫ from
    funext fun q ↦ (real_inner_self_eq_norm_sq _).symm]
  exact hω_cd.inner ℝ hω_cd

private lemma measurable_rpow_mul_velGradNormSq_dir_nr {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) {r : ℝ} (hr : 0 < r) :
    Measurable (fun z : Spacetime3 ↦
      vorticityMag u z ^ r * velGradNormSq (spatialVelGrad (vorticityDir u) z)) := by
  have hf_cont : Continuous (vorticityMag u) := by
    rw [funext (vorticityMag_def u)]
    exact (contDiff_one_vorticity_nr hu).continuous.norm
  have hopen : IsOpen {z : Spacetime3 | 0 < vorticityMag u z} :=
    isOpen_lt continuous_const hf_cont
  have heq : (fun z : Spacetime3 ↦
      vorticityMag u z ^ r * velGradNormSq (spatialVelGrad (vorticityDir u) z)) =
      fun z ↦ if z ∈ {w : Spacetime3 | 0 < vorticityMag u w} then
        vorticityMag u z ^ r * velGradNormSq (spatialVelGrad (vorticityDir u) z)
      else 0 := funext fun z ↦ by
    simp only [mem_ofPred_eq]
    split_ifs with hp_z
    · rfl
    · have hf0 : vorticityMag u z = 0 :=
        le_antisymm (not_lt.mp hp_z) (by rw [vorticityMag_def]; exact norm_nonneg _)
      rw [hf0, Real.zero_rpow hr.ne', zero_mul]
  rw [heq]
  have hcont_dir : ContinuousOn (fun z : Spacetime3 ↦
      velGradNormSq (spatialVelGrad (vorticityDir u) z))
      {z : Spacetime3 | 0 < vorticityMag u z} := by
    have hω_cd := contDiff_one_vorticity_nr hu
    have hdir_cd_all : ∀ w ∈ {q : Spacetime3 | 0 < vorticityMag u q},
        ContDiffAt ℝ 1 (vorticityDir u) w := fun w hw ↦ by
      have hωw_ne : vorticity u w ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [← vorticityMag_def]; exact hw.ne')
      have heq2 : vorticityDir u = fun q : Spacetime3 ↦
          (‖vorticity u q‖ ^ 2) ^ (-(1 / 2 : ℝ)) • vorticity u q := by
        ext q
        rcases eq_or_lt_of_le (norm_nonneg (vorticity u q)) with h0 | hp_q
        · have hq0 : vorticity u q = 0 := norm_eq_zero.mp h0.symm
          simp [vorticityDir_def, hq0]
        · have hpow : (‖vorticity u q‖ ^ 2) ^ (-(1 / 2 : ℝ)) = ‖vorticity u q‖⁻¹ := by
            rw [← Real.rpow_natCast ‖vorticity u q‖ 2, ← Real.rpow_mul hp_q.le,
              show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
          rw [vorticityDir_def, vorticityMag_def, hpow]
      rw [heq2]
      have hpos_sq : ‖vorticity u w‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hωw_ne)).ne'
      exact ((((contDiff_one_norm_vorticity_sq_nr hu).contDiffAt (x := w)).rpow
        contDiffAt_const hpos_sq).smul (hω_cd.contDiffAt (x := w)))
    refine hopen.continuousOn_iff.mpr fun z hz ↦ ?_
    have hdir_cd := hdir_cd_all z hz
    have hcomp_cont : ∀ (i j : Fin 3),
        ContinuousAt (fun w : Spacetime3 ↦ spatialVelGrad (vorticityDir u) w i j ^ 2) z :=
      fun i j ↦ by
        have hev : (fun w : Spacetime3 ↦ spatialVelGrad (vorticityDir u) w i j ^ 2) =ᶠ[𝓝 z]
            fun w ↦ (fderiv ℝ (fun q : Spacetime3 ↦ vorticityDir u q i) w (single j 1, 0)) ^ 2 := by
          filter_upwards [hopen.mem_nhds hz] with w hw
          rw [spatialVelGrad_apply, gradient_apply_eq_fderiv]
          have hc : HasFDerivAt (fun y : Vec3 ↦ (y, w.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) w.1 :=
            (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
          have hpi : ContDiffAt ℝ 1 (fun q : Spacetime3 ↦ vorticityDir u q i) w :=
            (proj i : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp w (hdir_cd_all w hw)
          exact congr_arg (· ^ 2) (congr_arg (· (single j 1))
            (((hpi.differentiableAt one_ne_zero).hasFDerivAt).comp w.1 hc).fderiv)
        refine ContinuousAt.congr ?_ hev.symm
        have hpi_z : ContDiffAt ℝ 1 (fun q : Spacetime3 ↦ vorticityDir u q i) z :=
          (proj i : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp z hdir_cd
        exact ((hpi_z.fderiv_right (m := 0) (by norm_num)).clm_apply
          contDiffAt_const).continuousAt.pow 2
    rw [show (fun w : Spacetime3 ↦ velGradNormSq (spatialVelGrad (vorticityDir u) w)) =
        fun w ↦ ∑ i : Fin 3, ∑ j : Fin 3,
          spatialVelGrad (vorticityDir u) w i j ^ 2 from funext fun _ ↦ velGradNormSq_apply _]
    simp only [Fin.sum_univ_three]
    exact ((((hcomp_cont 0 0).add (hcomp_cont 0 1)).add (hcomp_cont 0 2)).add
      (((hcomp_cont 1 0).add (hcomp_cont 1 1)).add (hcomp_cont 1 2))).add
      (((hcomp_cont 2 0).add (hcomp_cont 2 1)).add (hcomp_cont 2 2))
  exact measurable_ite_of_isOpen_continuousOn hopen
    ((hf_cont.continuousOn.rpow continuousOn_const fun _ h ↦ Or.inl (ne_of_gt h)).mul hcont_dir)

/-- Two-sided critical comparison at $p = 3/2$ in $[0, \infty]$: for $\nu \ge 0$ and $C^2$ $u$,
with $Z = Z_{3/2} = f^{-1/4}\omega$ integrated on the active set $\{f > 0\}$ (where $\nabla Z$ is
defined weakly across $\{f = 0\}$ by zero extension),
$\frac{16\nu}{9}\iint_{I \cap \{f > 0\}} |\nabla Z|^2 \le
\widehat{\mathfrak{Q}}_{3/2,I}^{\mathrm{diss}} \le
2\nu\iint_{I \cap \{f > 0\}} |\nabla Z|^2$. -/
theorem dissipativeLayerCake_three_halves_bounds {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hν : 0 ≤ ν) (hu : ContDiff ℝ 2 u) :
    ENNReal.ofReal (16 * ν / 9) * (∫⁻ z in superlevelSlab u t₀ t₁ 0,
        ENNReal.ofReal (velGradNormSq (spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) z))) ≤
      dissipativeLayerCake ν (3 / 2) u t₀ t₁ ∧
    dissipativeLayerCake ν (3 / 2) u t₀ t₁ ≤
      ENNReal.ofReal (2 * ν) * (∫⁻ z in superlevelSlab u t₀ t₁ 0,
        ENNReal.ofReal (velGradNormSq (spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) z))) := by
  have hf_cont : Continuous (vorticityMag u) := by
    rw [funext (vorticityMag_def u)]
    exact (contDiff_one_vorticity_nr hu).continuous.norm
  have hm_sup : MeasurableSet (superlevelSlab u t₀ t₁ 0) := by
    have heq : superlevelSlab u t₀ t₁ 0 = spacetimeSlab t₀ t₁ ∩ {z | 0 < vorticityMag u z} := by
      ext z; simp [superlevelSlab_def, spacetimeSlab_def]
    rw [heq]
    exact (MeasurableSet.univ.prod measurableSet_Icc).inter
      (isOpen_lt continuous_const hf_cont).measurableSet
  have hm_slab : MeasurableSet (spacetimeSlab t₀ t₁) := by
    rw [spacetimeSlab_def]; exact MeasurableSet.univ.prod measurableSet_Icc
  have hm_dir : Measurable (fun z : Spacetime3 ↦
      ENNReal.ofReal (vorticityMag u z ^ (3 / 2 : ℝ) *
        velGradNormSq (spatialVelGrad (vorticityDir u) z))) :=
    ENNReal.measurable_ofReal.comp (measurable_rpow_mul_velGradNormSq_dir_nr hu (by norm_num))
  have hZ_lint : (∫⁻ z in superlevelSlab u t₀ t₁ 0,
      ENNReal.ofReal (velGradNormSq (spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) z))) =
      ENNReal.ofReal (9 / 16 : ℝ) * (∫⁻ z in spacetimeSlab t₀ t₁,
          ENNReal.ofReal (vorticityMag u z ^ (-(1 / 2 : ℝ)) *
            ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2)) +
        ∫⁻ z in spacetimeSlab t₀ t₁,
          ENNReal.ofReal (vorticityMag u z ^ (3 / 2 : ℝ) *
            velGradNormSq (spatialVelGrad (vorticityDir u) z)) := by
    have h_sup_to_slab : (∫⁻ z in superlevelSlab u t₀ t₁ 0,
        ENNReal.ofReal (velGradNormSq (spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) z))) =
        ∫⁻ z in spacetimeSlab t₀ t₁,
          (ENNReal.ofReal (9 / 16 : ℝ) *
            ENNReal.ofReal (vorticityMag u z ^ (-(1 / 2 : ℝ)) *
              ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) +
          ENNReal.ofReal (vorticityMag u z ^ (3 / 2 : ℝ) *
            velGradNormSq (spatialVelGrad (vorticityDir u) z))) := by
      rw [← lintegral_indicator hm_sup, ← lintegral_indicator hm_slab]
      refine lintegral_congr fun z ↦ ?_
      by_cases hzt : z.2 ∈ Icc t₀ t₁
      · by_cases hzf : 0 < vorticityMag u z
        · rw [indicator_of_mem (mem_superlevelSlab_iff.mpr ⟨hzt, hzf⟩),
            indicator_of_mem (mem_spacetimeSlab_iff.mpr hzt)]
          have h := velGradNormSq_nonlinearVorticityRoot_eq (p := 3 / 2) hu hzf
          rw [show ((3 / 2 : ℝ) ^ 2 / 4) = 9 / 16 by norm_num,
            show (3 / 2 : ℝ) - 2 = -(1 / 2 : ℝ) by norm_num, mul_assoc (9 / 16 : ℝ)] at h
          have hn1 : 0 ≤ (9 / 16 : ℝ) *
              (vorticityMag u z ^ (-(1 / 2 : ℝ)) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) :=
            mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg hzf.le _) (sq_nonneg _))
          have hn2 : 0 ≤ vorticityMag u z ^ (3 / 2 : ℝ) *
              velGradNormSq (spatialVelGrad (vorticityDir u) z) :=
            mul_nonneg (Real.rpow_nonneg hzf.le _) (velGradNormSq_nonneg _)
          rw [h, ENNReal.ofReal_add hn1 hn2, ENNReal.ofReal_mul (by norm_num)]
        · have hf0 : vorticityMag u z = 0 :=
            le_antisymm (not_lt.mp hzf) (by rw [vorticityMag_def]; exact norm_nonneg _)
          rw [indicator_of_notMem (fun hc ↦ hzf (mem_superlevelSlab_iff.mp hc).2),
            indicator_of_mem (mem_spacetimeSlab_iff.mpr hzt), hf0,
            Real.zero_rpow (by norm_num : (-(1 / 2 : ℝ)) ≠ 0),
            Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), zero_mul, zero_mul,
            ENNReal.ofReal_zero, mul_zero, add_zero]
      · rw [indicator_of_notMem (fun hc ↦ hzt (mem_superlevelSlab_iff.mp hc).1),
          indicator_of_notMem (fun hc ↦ hzt (mem_spacetimeSlab_iff.mp hc))]
    rw [h_sup_to_slab, lintegral_add_right _ hm_dir, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  set A : ℝ≥0∞ := ∫⁻ z in spacetimeSlab t₀ t₁,
    ENNReal.ofReal (vorticityMag u z ^ (3 / 2 : ℝ) *
      velGradNormSq (spatialVelGrad (vorticityDir u) z))
  set B : ℝ≥0∞ := ∫⁻ z in spacetimeSlab t₀ t₁,
    ENNReal.ofReal (vorticityMag u z ^ (-(1 / 2 : ℝ)) *
      ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2)
  have hd_eq : dissipativeLayerCake ν (3 / 2) u t₀ t₁ =
      ENNReal.ofReal (2 * ν) * A + ENNReal.ofReal ν * B := by
    rw [dissipativeLayerCake_def]
    have h1 : ν / ((3 / 2 : ℝ) - 1) = 2 * ν := by ring
    have h2 : (3 / 2 : ℝ) - 2 = -(1 / 2 : ℝ) := by norm_num
    rw [h1, h2]
  rw [hZ_lint, hd_eq]
  refine ⟨?_, ?_⟩
  · calc
      ENNReal.ofReal (16 * ν / 9) * (ENNReal.ofReal (9 / 16 : ℝ) * B + A)
        = (ENNReal.ofReal (16 * ν / 9) * ENNReal.ofReal (9 / 16 : ℝ)) * B +
            ENNReal.ofReal (16 * ν / 9) * A := by rw [mul_add, mul_assoc]
      _ = ENNReal.ofReal ν * B + ENNReal.ofReal (16 * ν / 9) * A := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring_nf
      _ ≤ ENNReal.ofReal ν * B + ENNReal.ofReal (2 * ν) * A := by
          gcongr
          linarith
      _ = ENNReal.ofReal (2 * ν) * A + ENNReal.ofReal ν * B := add_comm _ _
  · calc
      ENNReal.ofReal (2 * ν) * A + ENNReal.ofReal ν * B
        ≤ ENNReal.ofReal (2 * ν) * A + ENNReal.ofReal (18 * ν / 16) * B := by
          gcongr
          linarith
      _ = ENNReal.ofReal (2 * ν) * A +
            (ENNReal.ofReal (2 * ν) * ENNReal.ofReal (9 / 16 : ℝ)) * B := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring_nf
      _ = ENNReal.ofReal (2 * ν) * (ENNReal.ofReal (9 / 16 : ℝ) * B + A) := by
          rw [mul_add, mul_assoc, add_comm]

/-- Real-valued Bochner critical comparison at $p = 3/2$ when $\nu > 0$ and the critical
dissipation is finite. -/
theorem dissipativeLayerCakeReal_three_halves_bounds {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3}
    (hν : 0 < ν) (hu : ContDiff ℝ 2 u)
    (hfin : dissipativeLayerCake ν (3 / 2) u t₀ t₁ ≠ ⊤) :
    (16 * ν / 9) * (∫ z in superlevelSlab u t₀ t₁ 0,
        velGradNormSq (spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) z)) ≤
      dissipativeLayerCakeReal ν (3 / 2) u t₀ t₁ ∧
    dissipativeLayerCakeReal ν (3 / 2) u t₀ t₁ ≤
      (2 * ν) * (∫ z in superlevelSlab u t₀ t₁ 0,
        velGradNormSq (spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) z)) := by
  obtain ⟨hlow, hupp⟩ := dissipativeLayerCake_three_halves_bounds (t₀ := t₀) (t₁ := t₁) hν.le hu
  have hf_cont : Continuous (vorticityMag u) := by
    rw [funext (vorticityMag_def u)]
    exact (contDiff_one_vorticity_nr hu).continuous.norm
  have hZ_contOn : ContinuousOn
      (fun z : Spacetime3 ↦ velGradNormSq (spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) z))
      (superlevelSlab u t₀ t₁ 0) := by
    have hopen : IsOpen {z : Spacetime3 | 0 < vorticityMag u z} :=
      isOpen_lt continuous_const hf_cont
    have hω_cd := contDiff_one_vorticity_nr hu
    have hZ_cd_all : ∀ w ∈ {q : Spacetime3 | 0 < vorticityMag u q},
        ContDiffAt ℝ 1 (nonlinearVorticityRoot (3 / 2) u) w := fun w hw ↦ by
      have hωw_ne : vorticity u w ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [← vorticityMag_def]; exact hw.ne')
      have heq2 : nonlinearVorticityRoot (3 / 2) u = fun q : Spacetime3 ↦
          (‖vorticity u q‖ ^ 2) ^ (-(1 / 8 : ℝ)) • vorticity u q := by
        ext q
        rcases eq_or_lt_of_le (norm_nonneg (vorticity u q)) with h0 | hp_q
        · have hq0 : vorticity u q = 0 := norm_eq_zero.mp h0.symm
          simp [vorticityDir_def, hq0]
        · have hf_q : 0 < vorticityMag u q := by simpa [vorticityMag_def] using hp_q
          have hpow :
              (‖vorticity u q‖ ^ 2) ^ (-(1 / 8 : ℝ)) = ‖vorticity u q‖ ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_natCast ‖vorticity u q‖ 2, ← Real.rpow_mul hp_q.le]
            congr 1; norm_num
          rw [nonlinearVorticityRoot_eq_rpow_smul_vorticity hf_q, vorticityMag_def, hpow,
            show (3 / 2 : ℝ) / 2 - 1 = -(1 / 4 : ℝ) by norm_num]
      rw [heq2]
      have hpos_sq : ‖vorticity u w‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hωw_ne)).ne'
      exact ((((contDiff_one_norm_vorticity_sq_nr hu).contDiffAt (x := w)).rpow
        contDiffAt_const hpos_sq).smul (hω_cd.contDiffAt (x := w)))
    refine (hopen.continuousOn_iff.mpr fun z hz ↦ ?_).mono
      fun _ hz ↦ (mem_superlevelSlab_iff.mp hz).2
    have hZ_cd := hZ_cd_all z hz
    have hcomp_cont : ∀ (i j : Fin 3),
        ContinuousAt
          (fun w : Spacetime3 ↦ spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) w i j ^ 2) z :=
      fun i j ↦ by
        have hev : (fun w : Spacetime3 ↦
            spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) w i j ^ 2) =ᶠ[𝓝 z]
            fun w ↦ (fderiv ℝ (fun q : Spacetime3 ↦ nonlinearVorticityRoot (3 / 2) u q i) w
              (single j 1, 0)) ^ 2 := by
          filter_upwards [hopen.mem_nhds hz] with w hw
          rw [spatialVelGrad_apply, gradient_apply_eq_fderiv]
          have hc : HasFDerivAt (fun y : Vec3 ↦ (y, w.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) w.1 :=
            (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
          have hpi : ContDiffAt ℝ 1 (fun q : Spacetime3 ↦ nonlinearVorticityRoot (3 / 2) u q i) w :=
            (proj i : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp w (hZ_cd_all w hw)
          exact congr_arg (· ^ 2) (congr_arg (· (single j 1))
            (((hpi.differentiableAt one_ne_zero).hasFDerivAt).comp w.1 hc).fderiv)
        refine ContinuousAt.congr ?_ hev.symm
        have hpi_z : ContDiffAt ℝ 1 (fun q : Spacetime3 ↦ nonlinearVorticityRoot (3 / 2) u q i) z :=
          (proj i : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp z hZ_cd
        exact ((hpi_z.fderiv_right (m := 0) (by norm_num)).clm_apply
          contDiffAt_const).continuousAt.pow 2
    rw [show (fun w : Spacetime3 ↦
        velGradNormSq (spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) w)) =
        fun w ↦ ∑ i : Fin 3, ∑ j : Fin 3,
          spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) w i j ^ 2 from
      funext fun _ ↦ velGradNormSq_apply _]
    simp only [Fin.sum_univ_three]
    exact ((((hcomp_cont 0 0).add (hcomp_cont 0 1)).add (hcomp_cont 0 2)).add
      (((hcomp_cont 1 0).add (hcomp_cont 1 1)).add (hcomp_cont 1 2))).add
      (((hcomp_cont 2 0).add (hcomp_cont 2 1)).add (hcomp_cont 2 2))
  have hm_slab : MeasurableSet (spacetimeSlab t₀ t₁) := by
    rw [spacetimeSlab_def]; exact MeasurableSet.univ.prod measurableSet_Icc
  have hm_sup : MeasurableSet (superlevelSlab u t₀ t₁ 0) := by
    have heq : superlevelSlab u t₀ t₁ 0 = spacetimeSlab t₀ t₁ ∩ {z | 0 < vorticityMag u z} := by
      ext z; simp [superlevelSlab_def, spacetimeSlab_def]
    rw [heq]
    exact hm_slab.inter (isOpen_lt continuous_const hf_cont).measurableSet
  have hZ_lint_ne : (∫⁻ z in superlevelSlab u t₀ t₁ 0,
      ENNReal.ofReal
        (velGradNormSq (spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) z))) ≠ ⊤ := by
    have h16_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (16 * ν / 9) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hlt : ENNReal.ofReal (16 * ν / 9) * (∫⁻ z in superlevelSlab u t₀ t₁ 0,
        ENNReal.ofReal (velGradNormSq (spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) z))) < ⊤ :=
      lt_of_le_of_lt hlow (lt_top_iff_ne_top.mpr hfin)
    intro htop
    rw [htop, ENNReal.mul_top h16_pos.ne'] at hlt
    exact lt_irrefl ⊤ hlt
  have hZ_int_eq : (∫ z in superlevelSlab u t₀ t₁ 0,
      velGradNormSq (spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) z)) =
      (∫⁻ z in superlevelSlab u t₀ t₁ 0,
        ENNReal.ofReal
          (velGradNormSq (spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) z))).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ velGradNormSq_nonneg _)
      (hZ_contOn.aestronglyMeasurable hm_sup)
  have hd_real_eq : dissipativeLayerCakeReal ν (3 / 2) u t₀ t₁ =
      (dissipativeLayerCake ν (3 / 2) u t₀ t₁).toReal := by
    rw [dissipativeLayerCake_def] at hfin ⊢
    rw [dissipativeLayerCakeReal_def]
    obtain ⟨ht1, ht2⟩ := ENNReal.add_ne_top.mp hfin
    rw [ENNReal.toReal_add ht1 ht2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hν.le]
    have h_term1_ne : (∫⁻ z in spacetimeSlab t₀ t₁, ENNReal.ofReal
        (vorticityMag u z ^ (3 / 2 : ℝ) *
          velGradNormSq (spatialVelGrad (vorticityDir u) z))) ≠ ⊤ := by
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ν / ((3 / 2 : ℝ) - 1)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      intro htop; rw [htop, ENNReal.mul_top hpos.ne'] at ht1; exact ht1 rfl
    have h_term2_ne : (∫⁻ z in spacetimeSlab t₀ t₁, ENNReal.ofReal
        (vorticityMag u z ^ ((3 / 2 : ℝ) - 2) *
          ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2)) ≠ ⊤ := by
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ν := ENNReal.ofReal_pos.mpr hν
      intro htop; rw [htop, ENNReal.mul_top hpos.ne'] at ht2; exact ht2 rfl
    have h_t1 : (∫⁻ z in spacetimeSlab t₀ t₁, ENNReal.ofReal
        (vorticityMag u z ^ (3 / 2 : ℝ) *
          velGradNormSq (spatialVelGrad (vorticityDir u) z))).toReal =
        ∫ z in spacetimeSlab t₀ t₁,
          vorticityMag u z ^ (3 / 2 : ℝ) * velGradNormSq (spatialVelGrad (vorticityDir u) z) :=
      (integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun z ↦ mul_nonneg
          (Real.rpow_nonneg (by rw [vorticityMag_def]; exact norm_nonneg _) _)
          (velGradNormSq_nonneg _))
        (measurable_rpow_mul_velGradNormSq_dir_nr hu (by norm_num)).aestronglyMeasurable).symm
    have h_t2 : (∫⁻ z in spacetimeSlab t₀ t₁, ENNReal.ofReal
        (vorticityMag u z ^ ((3 / 2 : ℝ) - 2) *
          ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2)).toReal =
        ∫ z in spacetimeSlab t₀ t₁,
          vorticityMag u z ^ ((3 / 2 : ℝ) - 2) *
            ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 := by
      refine (integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun z ↦ mul_nonneg
          (Real.rpow_nonneg (by rw [vorticityMag_def]; exact norm_nonneg _) _)
          (sq_nonneg _)) ?_).symm
      have heq_pw : EqOn
          (fun z : Spacetime3 ↦ vorticityMag u z ^ ((3 / 2 : ℝ) - 2) *
            ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2)
          ((superlevelSlab u t₀ t₁ 0).indicator fun z : Spacetime3 ↦
            (16 / 9 : ℝ) * (velGradNormSq (spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) z) -
              vorticityMag u z ^ (3 / 2 : ℝ) * velGradNormSq (spatialVelGrad (vorticityDir u) z)))
          (spacetimeSlab t₀ t₁) := fun z hz ↦ by
        by_cases hzf : 0 < vorticityMag u z
        · rw [indicator_of_mem (mem_superlevelSlab_iff.mpr ⟨mem_spacetimeSlab_iff.mp hz, hzf⟩)]
          have h := velGradNormSq_nonlinearVorticityRoot_eq (p := 3 / 2) hu hzf
          linarith
        · have hf0 : vorticityMag u z = 0 :=
            le_antisymm (not_lt.mp hzf) (by rw [vorticityMag_def]; exact norm_nonneg _)
          rw [indicator_of_notMem (fun hc ↦ hzf (mem_superlevelSlab_iff.mp hc).2)]
          dsimp only
          rw [hf0, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) - 2 ≠ 0), zero_mul]
      refine AEStronglyMeasurable.congr ?_
        (ae_restrict_of_forall_mem hm_slab fun z hz ↦ (heq_pw hz).symm)
      have h_sub_meas : AEStronglyMeasurable
          (fun z : Spacetime3 ↦
            velGradNormSq (spatialVelGrad (nonlinearVorticityRoot (3 / 2) u) z) -
              vorticityMag u z ^ (3 / 2 : ℝ) * velGradNormSq (spatialVelGrad (vorticityDir u) z))
          (volume.restrict (superlevelSlab u t₀ t₁ 0)) :=
        (hZ_contOn.aestronglyMeasurable hm_sup).sub
          (measurable_rpow_mul_velGradNormSq_dir_nr hu (by norm_num)).aestronglyMeasurable
      exact ((aestronglyMeasurable_indicator_iff hm_sup).mpr (h_sub_meas.const_mul _)).restrict
    rw [h_t1, h_t2]
  rw [hZ_int_eq, hd_real_eq]
  refine ⟨?_, ?_⟩
  · have h1 := ENNReal.toReal_mono hfin hlow
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
  · have h2 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ_lint_ne) hupp
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2

/-! ### 2. Parabolic scaling and scale-critical exponent $p_c = 3/2$ -/

/-- Parabolic Navier–Stokes rescaling
$u_r(x, t) = r\,u(x_0 + r x, t_0 + r^2 t)$ around $(x_0, t_0)$ at scale $r \in \mathbb{R}$. -/
def rescaledVel (r : ℝ) (x₀ : Vec3) (t₀ : ℝ) (u : Spacetime3 → Vec3) (z : Spacetime3) : Vec3 :=
  r • u (x₀ + r • z.1, t₀ + r ^ 2 * z.2)

lemma rescaledVel_def (r : ℝ) (x₀ : Vec3) (t₀ : ℝ) (u : Spacetime3 → Vec3) (z : Spacetime3) :
    rescaledVel r x₀ t₀ u z = r • u (x₀ + r • z.1, t₀ + r ^ 2 * z.2) := rfl

@[simp, grind =]
lemma rescaledVel_apply (r : ℝ) (x₀ : Vec3) (t₀ : ℝ) (u : Spacetime3 → Vec3) (z : Spacetime3) :
    rescaledVel r x₀ t₀ u z = r • u (x₀ + r • z.1, t₀ + r ^ 2 * z.2) := rfl

private lemma fderiv_rescaled_spatial_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Vec3 → E) (r : ℝ) (x₀ x : Vec3) (j : Fin 3) :
    fderiv ℝ (fun y ↦ g (x₀ + r • y)) x (single j 1) =
      r • fderiv ℝ g (x₀ + r • x) (single j 1) := by
  have haff : HasFDerivAt (fun y : Vec3 ↦ x₀ + r • y) (r • ContinuousLinearMap.id ℝ Vec3) x := by
    have h1 : HasFDerivAt (fun y : Vec3 ↦ x₀ + r • y)
        (0 + r • ContinuousLinearMap.id ℝ Vec3) x :=
      (hasFDerivAt_const x₀ x).add ((hasFDerivAt_id (𝕜 := ℝ) (E := Vec3) x).const_smul r)
    rwa [zero_add] at h1
  by_cases hd : DifferentiableAt ℝ g (x₀ + r • x)
  · have hc : HasFDerivAt (fun y ↦ g (x₀ + r • y))
        ((fderiv ℝ g (x₀ + r • x)).comp (r • ContinuousLinearMap.id ℝ Vec3)) x :=
      hd.hasFDerivAt.comp x haff
    rw [hc.fderiv]
    simp
  · by_cases hr0 : r = 0
    · subst hr0; simp
    · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ g (x₀ + r • y)) x := by
        intro hd'
        have hinv : HasFDerivAt (fun X : Vec3 ↦ r⁻¹ • (X - x₀))
            (r⁻¹ • ContinuousLinearMap.id ℝ Vec3) (x₀ + r • x) := by
          have h1 : HasFDerivAt (fun X : Vec3 ↦ r⁻¹ • (X - x₀))
              (r⁻¹ • (ContinuousLinearMap.id ℝ Vec3 - 0)) (x₀ + r • x) :=
            ((hasFDerivAt_id (𝕜 := ℝ) (E := Vec3) (x₀ + r • x)).sub
              (hasFDerivAt_const x₀ (x₀ + r • x))).const_smul r⁻¹
          rwa [sub_zero] at h1
        have hpt : r⁻¹ • ((x₀ + r • x) - x₀) = x := by
          simp [smul_smul, inv_mul_cancel₀ hr0]
        have hd'1 : DifferentiableAt ℝ (fun y ↦ g (x₀ + r • y)) (r⁻¹ • ((x₀ + r • x) - x₀)) :=
          hpt.symm ▸ hd'
        have heq : g =ᶠ[𝓝 (x₀ + r • x)]
            ((fun y ↦ g (x₀ + r • y)) ∘ fun X : Vec3 ↦ r⁻¹ • (X - x₀)) :=
          Filter.Eventually.of_forall fun X ↦ by
            dsimp; simp [smul_smul, mul_inv_cancel₀ hr0]
        have hd_back : DifferentiableAt ℝ
            ((fun y ↦ g (x₀ + r • y)) ∘ fun X : Vec3 ↦ r⁻¹ • (X - x₀)) (x₀ + r • x) :=
          hd'1.comp (x₀ + r • x) hinv.differentiableAt
        exact hd (hd_back.congr_of_eventuallyEq heq)
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]; simp

private lemma fderiv_const_mul_real_apply (h : Vec3 → ℝ) (r : ℝ) (x : Vec3) (j : Fin 3) :
    fderiv ℝ (fun y ↦ r * h y) x (single j 1) = r * fderiv ℝ h x (single j 1) := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  · by_cases hd : DifferentiableAt ℝ h x
    · rw [(hd.hasFDerivAt.const_mul r).fderiv]; simp
    · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ r * h y) x := by
        intro hd'
        have heq : h = fun y ↦ r⁻¹ * (r * h y) := funext fun y ↦ by
          rw [← mul_assoc, inv_mul_cancel₀ hr0, one_mul]
        exact hd (heq ▸ hd'.const_mul r⁻¹)
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]; simp

/-- Vorticity transforms under parabolic rescaling as
$\omega_r(x, t) = r^2 \omega(x_0 + r x, t_0 + r^2 t)$. -/
theorem vorticity_rescaledVel_eq (r : ℝ) (x₀ : Vec3) (t₀ : ℝ) (u : Spacetime3 → Vec3)
    (x : Vec3) (t : ℝ) :
    vorticity (rescaledVel r x₀ t₀ u) (x, t) =
      r ^ 2 • vorticity u (x₀ + r • x, t₀ + r ^ 2 * t) := by
  ext m
  rw [vorticity_apply, vecCurl_apply, PiLp.smul_apply, vorticity_apply, vecCurl_apply,
    smul_eq_mul]
  have hcomp : ∀ (k : Fin 3) (j : Fin 3),
      fderiv ℝ (fun y ↦ rescaledVel r x₀ t₀ u (y, t) k) x (single j 1) =
        r ^ 2 * fderiv ℝ (fun y ↦ u (y, t₀ + r ^ 2 * t) k) (x₀ + r • x) (single j 1) :=
    fun k j ↦ by
      have heq : (fun y ↦ rescaledVel r x₀ t₀ u (y, t) k) =
          fun y ↦ r * (fun Y ↦ u (Y, t₀ + r ^ 2 * t) k) (x₀ + r • y) := rfl
      rw [heq, fderiv_const_mul_real_apply,
        fderiv_rescaled_spatial_apply (fun Y ↦ u (Y, t₀ + r ^ 2 * t) k)]
      simp [sq, mul_assoc]
  rw [hcomp, hcomp]; ring

/-- Vorticity magnitude transforms under parabolic rescaling as
$f_r(x, t) = r^2 f(x_0 + r x, t_0 + r^2 t)$. -/
theorem vorticityMag_rescaledVel_eq (r : ℝ) (x₀ : Vec3) (t₀ : ℝ)
    (u : Spacetime3 → Vec3) (x : Vec3) (t : ℝ) :
    vorticityMag (rescaledVel r x₀ t₀ u) (x, t) =
      r ^ 2 * vorticityMag u (x₀ + r • x, t₀ + r ^ 2 * t) := by
  rw [vorticityMag_def, vorticity_rescaledVel_eq, norm_smul, Real.norm_of_nonneg (sq_nonneg r),
    vorticityMag_def]

/-- Vorticity direction is scale-invariant ($r > 0$):
$\xi_r(x, t) = \xi(x_0 + r x, t_0 + r^2 t)$. -/
theorem vorticityDir_rescaledVel_eq {r : ℝ} (hr : 0 < r) (x₀ : Vec3) (t₀ : ℝ)
    (u : Spacetime3 → Vec3) (x : Vec3) (t : ℝ) :
    vorticityDir (rescaledVel r x₀ t₀ u) (x, t) =
      vorticityDir u (x₀ + r • x, t₀ + r ^ 2 * t) := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  rw [vorticityDir_def, vorticityMag_rescaledVel_eq r, vorticity_rescaledVel_eq,
    vorticityDir_def, mul_inv, smul_smul, mul_right_comm ((r ^ 2)⁻¹),
    inv_mul_cancel₀ hr2, one_mul]

private lemma velGradNormSq_vorticityDir_rescaledVel_eq {r : ℝ} (hr : 0 < r) (x₀ : Vec3) (t₀ : ℝ)
    (u : Spacetime3 → Vec3) (x : Vec3) (t : ℝ) :
    velGradNormSq (spatialVelGrad (vorticityDir (rescaledVel r x₀ t₀ u)) (x, t)) =
      r ^ 2 * velGradNormSq (spatialVelGrad (vorticityDir u) (x₀ + r • x, t₀ + r ^ 2 * t)) := by
  have hcol : ∀ (i j : Fin 3),
      spatialVelGrad (vorticityDir (rescaledVel r x₀ t₀ u)) (x, t) i j =
        r * spatialVelGrad (vorticityDir u) (x₀ + r • x, t₀ + r ^ 2 * t) i j := fun i j ↦ by
    rw [spatialVelGrad_apply, gradient_apply_eq_fderiv, spatialVelGrad_apply,
      gradient_apply_eq_fderiv]
    simp only
    have heq : (fun y ↦ vorticityDir (rescaledVel r x₀ t₀ u) (y, t) i) =
        fun y ↦ (fun Y ↦ vorticityDir u (Y, t₀ + r ^ 2 * t) i) (x₀ + r • y) :=
      funext fun y ↦ congr_arg (· i) (vorticityDir_rescaledVel_eq hr x₀ t₀ u y t)
    rw [heq, fderiv_rescaled_spatial_apply (fun Y ↦ vorticityDir u (Y, t₀ + r ^ 2 * t) i)]
    simp
  rw [velGradNormSq_apply, velGradNormSq_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hcol i j]; ring

private lemma norm_grad_vorticityMag_sq_rescaledVel_eq (r : ℝ) (x₀ : Vec3) (t₀ : ℝ)
    (u : Spacetime3 → Vec3) (x : Vec3) (t : ℝ) :
    ‖∇ (fun y ↦ vorticityMag (rescaledVel r x₀ t₀ u) (y, t)) x‖ ^ 2 =
      r ^ 6 * ‖∇ (fun y ↦ vorticityMag u (y, t₀ + r ^ 2 * t)) (x₀ + r • x)‖ ^ 2 := by
  have hcol : ∀ j : Fin 3,
      ∇ (fun y ↦ vorticityMag (rescaledVel r x₀ t₀ u) (y, t)) x j =
        r ^ 3 * ∇ (fun y ↦ vorticityMag u (y, t₀ + r ^ 2 * t)) (x₀ + r • x) j := fun j ↦ by
    rw [gradient_apply_eq_fderiv, gradient_apply_eq_fderiv]
    have heq : (fun y ↦ vorticityMag (rescaledVel r x₀ t₀ u) (y, t)) =
        fun y ↦ r ^ 2 * (fun Y ↦ vorticityMag u (Y, t₀ + r ^ 2 * t)) (x₀ + r • y) :=
      funext fun y ↦ vorticityMag_rescaledVel_eq r x₀ t₀ u y t
    rw [heq, fderiv_const_mul_real_apply,
      fderiv_rescaled_spatial_apply (fun Y ↦ vorticityMag u (Y, t₀ + r ^ 2 * t))]
    simp; ring
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, hcol j]; ring

private lemma lintegral_spatial_affine_eq {r : ℝ} (hr : 0 < r) (x₀ : Vec3) (g : Vec3 → ℝ≥0∞) :
    ∫⁻ x : Vec3, g (x₀ + r • x) = ENNReal.ofReal (r⁻¹ ^ 3) * ∫⁻ X : Vec3, g X := by
  let h_homeo : Vec3 ≃ₜ Vec3 := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft x₀)
  let e : Vec3 ≃ᵐ Vec3 := h_homeo.toMeasurableEquiv
  have he_apply : ∀ x : Vec3, e x = x₀ + r • x := fun x ↦ by
    simp [e, h_homeo]
  have hmap : Measure.map e volume = ENNReal.ofReal (r⁻¹ ^ 3) • (volume : Measure Vec3) := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, smul_apply, smul_eq_mul]
    have hpre : e ⁻¹' s = (r⁻¹ : ℝ) • ((-x₀) +ᵥ s) := by
      ext x
      rw [mem_preimage, he_apply, mem_smul_set]
      constructor
      · intro hx
        refine ⟨-x₀ + (x₀ + r • x), ⟨x₀ + r • x, hx, rfl⟩, ?_⟩
        simp [smul_smul, inv_mul_cancel₀ hr.ne']
      · rintro ⟨_, ⟨Y, hYs, rfl⟩, rfl⟩
        simpa [smul_smul, mul_inv_cancel₀ hr.ne'] using hYs
    have hfinrank : Module.finrank ℝ Vec3 = 3 :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).finrank_eq.trans (Module.finrank_fin_fun ℝ)
    rw [hpre, Measure.addHaar_smul volume r⁻¹ (-x₀ +ᵥ s),
      measure_vadd volume (-x₀) s, hfinrank, abs_of_nonneg (by positivity)]
  have h1 : (∫⁻ x : Vec3, g (x₀ + r • x)) = ∫⁻ x : Vec3, g (e x) := by
    simp_rw [he_apply]
  rw [h1, ← e.measurableEmbedding.lintegral_map, hmap, lintegral_smul_measure, smul_eq_mul]

private lemma lintegral_Icc_affine_eq {r : ℝ} (hr : 0 < r) (t₀ ta tb : ℝ) (h : ℝ → ℝ≥0∞) :
    ∫⁻ t in Icc ta tb, h (t₀ + r ^ 2 * t) =
      ENNReal.ofReal (r⁻¹ ^ 2) * ∫⁻ T in Icc (t₀ + r ^ 2 * ta) (t₀ + r ^ 2 * tb), h T := by
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hr2_ne : r ^ 2 ≠ 0 := hr2_pos.ne'
  let e : ℝ ≃ᵐ ℝ :=
    ((Homeomorph.mulLeft₀ (r ^ 2) hr2_ne).trans (Homeomorph.addLeft t₀)).toMeasurableEquiv
  have he_apply : ∀ t : ℝ, e t = t₀ + r ^ 2 * t := fun t ↦ by
    simp [e]
  have hmap : Measure.map e volume = ENNReal.ofReal (r⁻¹ ^ 2) • (volume : Measure ℝ) := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, smul_apply, smul_eq_mul]
    have hpre : e ⁻¹' s = (r ^ 2)⁻¹ • (-t₀ +ᵥ s) := by
      ext t
      rw [mem_preimage, he_apply, mem_smul_set]
      constructor
      · intro ht
        refine ⟨-t₀ + (t₀ + r ^ 2 * t), ⟨t₀ + r ^ 2 * t, ht, rfl⟩, ?_⟩
        simp [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr2_ne]
      · rintro ⟨_, ⟨T, hTs, rfl⟩, rfl⟩
        have h1 : t₀ + r ^ 2 * ((r ^ 2)⁻¹ • (-t₀ + T)) = T := by
          rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr2_ne]; ring
        dsimp only
        rw [vadd_eq_add]
        rwa [h1]
    rw [hpre, Measure.addHaar_smul volume (r ^ 2)⁻¹ (-t₀ +ᵥ s),
      measure_vadd volume (-t₀) s, Module.finrank_self, pow_one,
      abs_of_nonneg (by positivity), inv_pow]
  have himg : e '' Icc ta tb = Icc (t₀ + r ^ 2 * ta) (t₀ + r ^ 2 * tb) := by
    ext T
    simp only [mem_image, mem_Icc, he_apply]
    constructor
    · rintro ⟨t, ⟨hta, htb⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hTa, hTb⟩
      refine ⟨(r ^ 2)⁻¹ * (T - t₀), ⟨?_, ?_⟩, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left hTa (inv_nonneg.mpr hr2_pos.le)
        have h2 : (r ^ 2)⁻¹ * (t₀ + r ^ 2 * ta) = ta + (r ^ 2)⁻¹ * t₀ := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hr2_ne, one_mul, add_comm]
        linarith
      · have h1 := mul_le_mul_of_nonneg_left hTb (inv_nonneg.mpr hr2_pos.le)
        have h2 : (r ^ 2)⁻¹ * (t₀ + r ^ 2 * tb) = tb + (r ^ 2)⁻¹ * t₀ := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hr2_ne, one_mul, add_comm]
        linarith
      · rw [← mul_assoc, mul_inv_cancel₀ hr2_ne]; ring
  have h1 : (∫⁻ t in Icc ta tb, h (t₀ + r ^ 2 * t)) =
      ∫⁻ t, (Icc ta tb).indicator (fun s ↦ h (e s)) t := by
    rw [← lintegral_indicator measurableSet_Icc]
    simp_rw [he_apply]
  have h2 : (Icc ta tb).indicator (fun s ↦ h (e s)) =
      fun s ↦ (Icc (t₀ + r ^ 2 * ta) (t₀ + r ^ 2 * tb)).indicator h (e s) := by
    funext s
    by_cases hs : s ∈ Icc ta tb
    · rw [indicator_of_mem hs, indicator_of_mem (himg ▸ mem_image_of_mem e hs)]
    · have hnot : e s ∉ Icc (t₀ + r ^ 2 * ta) (t₀ + r ^ 2 * tb) := by
        rw [← himg]; rintro ⟨t, ht, hteq⟩; exact hs (e.injective hteq ▸ ht)
      rw [indicator_of_notMem hs, indicator_of_notMem hnot]
  rw [h1, h2, ← e.measurableEmbedding.lintegral_map, hmap, lintegral_smul_measure,
    lintegral_indicator measurableSet_Icc, smul_eq_mul]

private lemma contDiff_one_vorticityMag_nr {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
    Continuous (vorticityMag u) := by
  rw [funext (vorticityMag_def u)]
  exact (contDiff_one_vorticity_nr hu).continuous.norm

private lemma measurable_rpow_mul_grad_vorticityMag_sq_nr {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) (r : ℝ) :
    Measurable (fun z : Spacetime3 ↦
      vorticityMag u z ^ r * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) := by
  have hf_cont := contDiff_one_vorticityMag_nr hu
  have hopen : IsOpen {z : Spacetime3 | 0 < vorticityMag u z} := isOpen_lt continuous_const hf_cont
  have hω_cd := contDiff_one_vorticity_nr hu
  have hcont_grad : ContinuousOn (fun z : Spacetime3 ↦
      ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) {z : Spacetime3 | 0 < vorticityMag u z} := by
    have hf_cd_all : ∀ w ∈ {q : Spacetime3 | 0 < vorticityMag u q},
        ContDiffAt ℝ 1 (vorticityMag u) w := fun w hw ↦ by
      have hωw_ne : vorticity u w ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [← vorticityMag_def]; exact hw.ne')
      have heq2 : vorticityMag u = fun q : Spacetime3 ↦ (‖vorticity u q‖ ^ 2) ^ (1 / 2 : ℝ) := by
        ext q
        rw [vorticityMag_def, ← Real.rpow_natCast ‖vorticity u q‖ 2,
          ← Real.rpow_mul (norm_nonneg _)]
        norm_num
      rw [heq2]
      have hpos_sq : ‖vorticity u w‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hωw_ne)).ne'
      exact ((contDiff_one_norm_vorticity_sq_nr hu).contDiffAt (x := w)).rpow
        contDiffAt_const hpos_sq
    refine hopen.continuousOn_iff.mpr fun z hz ↦ ?_
    have hf_cd := hf_cd_all z hz
    have hcomp_cont : ∀ j : Fin 3,
        ContinuousAt (fun w : Spacetime3 ↦ ∇ (fun y ↦ vorticityMag u (y, w.2)) w.1 j ^ 2) z :=
      fun j ↦ by
        have hev : (fun w : Spacetime3 ↦ ∇ (fun y ↦ vorticityMag u (y, w.2)) w.1 j ^ 2) =ᶠ[𝓝 z]
            fun w ↦ (fderiv ℝ (vorticityMag u) w (single j 1, 0)) ^ 2 := by
          filter_upwards [hopen.mem_nhds hz] with w hw
          rw [gradient_apply_eq_fderiv]
          have hc : HasFDerivAt (fun y : Vec3 ↦ (y, w.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) w.1 :=
            (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
          exact congr_arg (· ^ 2) (congr_arg (· (single j 1))
            ((((hf_cd_all w hw).differentiableAt one_ne_zero).hasFDerivAt).comp w.1 hc).fderiv)
        refine ContinuousAt.congr ?_ hev.symm
        exact ((hf_cd.fderiv_right (m := 0) (by norm_num)).clm_apply
          contDiffAt_const).continuousAt.pow 2
    rw [show (fun w : Spacetime3 ↦ ‖∇ (fun y ↦ vorticityMag u (y, w.2)) w.1‖ ^ 2) =
        fun w ↦ ∑ j : Fin 3, ∇ (fun y ↦ vorticityMag u (y, w.2)) w.1 j ^ 2 from
      funext fun _ ↦ by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]]
    simp only [Fin.sum_univ_three]
    exact ((hcomp_cont 0).add (hcomp_cont 1)).add (hcomp_cont 2)
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Real.rpow_zero, one_mul]
    have heq : (fun z : Spacetime3 ↦ ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) =
        fun z ↦ if z ∈ {w : Spacetime3 | 0 < vorticityMag u w} then
          ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 else 0 := funext fun z ↦ by
      simp only [mem_ofPred_eq]
      split_ifs with hp_z
      · rfl
      · have hf0 : vorticityMag u z = 0 :=
          le_antisymm (not_lt.mp hp_z) (by rw [vorticityMag_def]; exact norm_nonneg _)
        have hw0 : vorticity u (z.1, z.2) = 0 :=
          norm_eq_zero.mp (by rw [← vorticityMag_def]; exact hf0)
        have hfn : (fun y ↦ vorticityMag u (y, z.2)) = fun y ↦ ‖vorticity u (y, z.2)‖ :=
          funext fun y ↦ vorticityMag_def u (y, z.2)
        rw [hfn, gradient_norm_eq_zero_of_eq_zero (w := fun y ↦ vorticity u (y, z.2)) hw0,
          norm_zero, sq, mul_zero]
    rw [heq]
    exact measurable_ite_of_isOpen_continuousOn hopen hcont_grad
  · have heq : (fun z : Spacetime3 ↦
        vorticityMag u z ^ r * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) =
        fun z ↦ if z ∈ {w : Spacetime3 | 0 < vorticityMag u w} then
          vorticityMag u z ^ r * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2
        else 0 := funext fun z ↦ by
      simp only [mem_ofPred_eq]
      split_ifs with hp_z
      · rfl
      · have hf0 : vorticityMag u z = 0 :=
          le_antisymm (not_lt.mp hp_z) (by rw [vorticityMag_def]; exact norm_nonneg _)
        rw [hf0, Real.zero_rpow hr0, zero_mul]
    rw [heq]
    exact measurable_ite_of_isOpen_continuousOn hopen
      ((hf_cont.continuousOn.rpow continuousOn_const fun _ h ↦ Or.inl (ne_of_gt h)).mul
        hcont_grad)

private lemma contDiff_rescaledVel (r : ℝ) (x₀ : Vec3) (t₀ : ℝ) {u : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) : ContDiff ℝ 2 (rescaledVel r x₀ t₀ u) := by
  have haff : ContDiff ℝ 2 (fun z : Spacetime3 ↦ (x₀ + r • z.1, t₀ + r ^ 2 * z.2)) :=
    ((contDiff_const (c := x₀)).add ((contDiff_const (c := r)).smul contDiff_fst)).prodMk
      ((contDiff_const (c := t₀)).add ((contDiff_const (c := r ^ 2)).mul contDiff_snd))
  exact (contDiff_const (c := r)).smul (hu.comp haff)

/-- Exact parabolic scaling law for the dissipative layer-cake functional:
under $u_r(x, t) = r\,u(x_0 + r x, t_0 + r^2 t)$ ($r > 0$),
$\widehat{\mathfrak{Q}}_p^{\mathrm{diss}}[u_r; [t_a, t_b]] =
r^{2p-3} \widehat{\mathfrak{Q}}_p^{\mathrm{diss}}[u; [t_0 + r^2 t_a, t_0 + r^2 t_b]]$. -/
theorem dissipativeLayerCake_rescaledVel {ν p r : ℝ} (hp : 1 < p) (hr : 0 < r)
    (x₀ : Vec3) (t₀ ta tb : ℝ) {u : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) :
    dissipativeLayerCake ν p (rescaledVel r x₀ t₀ u) ta tb =
      ENNReal.ofReal (r ^ (2 * p - 3)) *
        dissipativeLayerCake ν p u (t₀ + r ^ 2 * ta) (t₀ + r ^ 2 * tb) := by
  have h_slab : ∀ (s₀ s₁ : ℝ) {G : Spacetime3 → ℝ≥0∞}, Measurable G →
      (∫⁻ z in spacetimeSlab s₀ s₁, G z) = ∫⁻ t in Icc s₀ s₁, ∫⁻ x : Vec3, G (x, t) := by
    intro s₀ s₁ G hG
    rw [spacetimeSlab_def, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod_symm' G hG]
  have hr2_rpow : r ^ 2 = r ^ (2 : ℝ) := (Real.rpow_two r).symm
  have h_dir_pt : ∀ (x : Vec3) (t : ℝ),
      ENNReal.ofReal (vorticityMag (rescaledVel r x₀ t₀ u) (x, t) ^ p *
        velGradNormSq (spatialVelGrad (vorticityDir (rescaledVel r x₀ t₀ u)) (x, t))) =
      ENNReal.ofReal (r ^ (2 * p + 2)) *
        ENNReal.ofReal (vorticityMag u (x₀ + r • x, t₀ + r ^ 2 * t) ^ p *
          velGradNormSq (spatialVelGrad (vorticityDir u) (x₀ + r • x, t₀ + r ^ 2 * t))) := by
    intro x t
    rw [vorticityMag_rescaledVel_eq r, velGradNormSq_vorticityDir_rescaledVel_eq hr,
      Real.mul_rpow (sq_nonneg r) (by rw [vorticityMag_def]; exact norm_nonneg _),
      hr2_rpow, ← Real.rpow_mul hr.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc
      (r ^ ((2 : ℝ) * p) * vorticityMag u (x₀ + r • x, t₀ + r ^ (2 : ℝ) * t) ^ p) *
          (r ^ (2 : ℝ) *
            velGradNormSq (spatialVelGrad (vorticityDir u) (x₀ + r • x, t₀ + r ^ (2 : ℝ) * t)))
        = (r ^ ((2 : ℝ) * p) * r ^ (2 : ℝ)) *
            (vorticityMag u (x₀ + r • x, t₀ + r ^ (2 : ℝ) * t) ^ p *
              velGradNormSq
                (spatialVelGrad (vorticityDir u) (x₀ + r • x, t₀ + r ^ (2 : ℝ) * t))) := by
          ring
      _ = r ^ (2 * p + 2) *
            (vorticityMag u (x₀ + r • x, t₀ + r ^ (2 : ℝ) * t) ^ p *
              velGradNormSq
                (spatialVelGrad (vorticityDir u) (x₀ + r • x, t₀ + r ^ (2 : ℝ) * t))) := by
          rw [← Real.rpow_add hr]
  have h_amp_pt : ∀ (x : Vec3) (t : ℝ),
      ENNReal.ofReal (vorticityMag (rescaledVel r x₀ t₀ u) (x, t) ^ (p - 2) *
        ‖∇ (fun y ↦ vorticityMag (rescaledVel r x₀ t₀ u) (y, t)) x‖ ^ 2) =
      ENNReal.ofReal (r ^ (2 * p + 2)) *
        ENNReal.ofReal (vorticityMag u (x₀ + r • x, t₀ + r ^ 2 * t) ^ (p - 2) *
          ‖∇ (fun y ↦ vorticityMag u (y, t₀ + r ^ 2 * t)) (x₀ + r • x)‖ ^ 2) := by
    intro x t
    have hr6 : r ^ 6 = r ^ (6 : ℝ) := by
      have h6 : ((6 : ℕ) : ℝ) = 6 := Nat.cast_ofNat
      rw [← h6, Real.rpow_natCast]
    rw [vorticityMag_rescaledVel_eq r, norm_grad_vorticityMag_sq_rescaledVel_eq r,
      Real.mul_rpow (sq_nonneg r) (by rw [vorticityMag_def]; exact norm_nonneg _),
      hr2_rpow, hr6, ← Real.rpow_mul hr.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc
      (r ^ ((2 : ℝ) * (p - 2)) * vorticityMag u (x₀ + r • x, t₀ + r ^ (2 : ℝ) * t) ^ (p - 2)) *
          (r ^ (6 : ℝ) * ‖∇ (fun y ↦ vorticityMag u (y, t₀ + r ^ (2 : ℝ) * t)) (x₀ + r • x)‖ ^ 2)
        = (r ^ ((2 : ℝ) * (p - 2)) * r ^ (6 : ℝ)) *
            (vorticityMag u (x₀ + r • x, t₀ + r ^ (2 : ℝ) * t) ^ (p - 2) *
              ‖∇ (fun y ↦ vorticityMag u (y, t₀ + r ^ (2 : ℝ) * t)) (x₀ + r • x)‖ ^ 2) := by ring
      _ = r ^ (2 * p + 2) *
            (vorticityMag u (x₀ + r • x, t₀ + r ^ (2 : ℝ) * t) ^ (p - 2) *
              ‖∇ (fun y ↦ vorticityMag u (y, t₀ + r ^ (2 : ℝ) * t)) (x₀ + r • x)‖ ^ 2) := by
          rw [← Real.rpow_add hr]; congr 2; ring
  have hjac_comb : ENNReal.ofReal (r ^ (2 * p + 2)) *
      (ENNReal.ofReal (r⁻¹ ^ 2) * ENNReal.ofReal (r⁻¹ ^ 3)) = ENNReal.ofReal (r ^ (2 * p - 3)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hinv5 : r⁻¹ ^ 2 * r⁻¹ ^ 3 = r ^ (-(5 : ℝ)) := by
      rw [inv_pow, inv_pow, ← mul_inv, ← pow_add, ← Real.rpow_natCast r 5, ← Real.rpow_neg hr.le]
      norm_num
    rw [hinv5, ← Real.rpow_add hr]
    congr 1; ring
  have h_dir_int : (∫⁻ z in spacetimeSlab ta tb,
      ENNReal.ofReal (vorticityMag (rescaledVel r x₀ t₀ u) z ^ p *
        velGradNormSq (spatialVelGrad (vorticityDir (rescaledVel r x₀ t₀ u)) z))) =
      ENNReal.ofReal (r ^ (2 * p - 3)) *
        ∫⁻ z in spacetimeSlab (t₀ + r ^ 2 * ta) (t₀ + r ^ 2 * tb),
          ENNReal.ofReal (vorticityMag u z ^ p *
            velGradNormSq (spatialVelGrad (vorticityDir u) z)) := by
    rw [h_slab ta tb (G := fun z ↦ ENNReal.ofReal
          (vorticityMag (rescaledVel r x₀ t₀ u) z ^ p *
            velGradNormSq (spatialVelGrad (vorticityDir (rescaledVel r x₀ t₀ u)) z)))
        (ENNReal.measurable_ofReal.comp
          (measurable_rpow_mul_velGradNormSq_dir_nr
            (contDiff_rescaledVel r x₀ t₀ hu) (by linarith))),
      h_slab (t₀ + r ^ 2 * ta) (t₀ + r ^ 2 * tb) (G := fun z ↦ ENNReal.ofReal
          (vorticityMag u z ^ p * velGradNormSq (spatialVelGrad (vorticityDir u) z)))
        (ENNReal.measurable_ofReal.comp
          (measurable_rpow_mul_velGradNormSq_dir_nr hu (by linarith)))]
    simp_rw [h_dir_pt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h_x : ∀ t : ℝ, (∫⁻ x : Vec3, ENNReal.ofReal
        (vorticityMag u (x₀ + r • x, t₀ + r ^ 2 * t) ^ p *
          velGradNormSq (spatialVelGrad (vorticityDir u) (x₀ + r • x, t₀ + r ^ 2 * t)))) =
        ENNReal.ofReal (r⁻¹ ^ 3) * ∫⁻ X : Vec3, ENNReal.ofReal
          (vorticityMag u (X, t₀ + r ^ 2 * t) ^ p *
            velGradNormSq (spatialVelGrad (vorticityDir u) (X, t₀ + r ^ 2 * t))) := fun t ↦
      lintegral_spatial_affine_eq hr x₀ fun X ↦ ENNReal.ofReal
        (vorticityMag u (X, t₀ + r ^ 2 * t) ^ p *
          velGradNormSq (spatialVelGrad (vorticityDir u) (X, t₀ + r ^ 2 * t)))
    simp_rw [h_x, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lintegral_Icc_affine_eq hr t₀ ta tb (fun T ↦ ∫⁻ X : Vec3, ENNReal.ofReal
      (vorticityMag u (X, T) ^ p * velGradNormSq (spatialVelGrad (vorticityDir u) (X, T))))]
    calc
      ENNReal.ofReal (r ^ (2 * p + 2)) *
          (ENNReal.ofReal (r⁻¹ ^ 3) *
            (ENNReal.ofReal (r⁻¹ ^ 2) *
              ∫⁻ T in Icc (t₀ + r ^ 2 * ta) (t₀ + r ^ 2 * tb),
                ∫⁻ X : Vec3, ENNReal.ofReal (vorticityMag u (X, T) ^ p *
                  velGradNormSq (spatialVelGrad (vorticityDir u) (X, T)))))
        = (ENNReal.ofReal (r ^ (2 * p + 2)) *
            (ENNReal.ofReal (r⁻¹ ^ 2) * ENNReal.ofReal (r⁻¹ ^ 3))) *
            ∫⁻ T in Icc (t₀ + r ^ 2 * ta) (t₀ + r ^ 2 * tb),
              ∫⁻ X : Vec3, ENNReal.ofReal (vorticityMag u (X, T) ^ p *
                velGradNormSq (spatialVelGrad (vorticityDir u) (X, T))) := by ring
      _ = _ := by rw [hjac_comb]
  have h_amp_int : (∫⁻ z in spacetimeSlab ta tb,
      ENNReal.ofReal (vorticityMag (rescaledVel r x₀ t₀ u) z ^ (p - 2) *
        ‖∇ (fun y ↦ vorticityMag (rescaledVel r x₀ t₀ u) (y, z.2)) z.1‖ ^ 2)) =
      ENNReal.ofReal (r ^ (2 * p - 3)) *
        ∫⁻ z in spacetimeSlab (t₀ + r ^ 2 * ta) (t₀ + r ^ 2 * tb),
          ENNReal.ofReal (vorticityMag u z ^ (p - 2) *
            ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) := by
    rw [h_slab ta tb (G := fun z ↦ ENNReal.ofReal
          (vorticityMag (rescaledVel r x₀ t₀ u) z ^ (p - 2) *
            ‖∇ (fun y ↦ vorticityMag (rescaledVel r x₀ t₀ u) (y, z.2)) z.1‖ ^ 2))
        (ENNReal.measurable_ofReal.comp
          (measurable_rpow_mul_grad_vorticityMag_sq_nr (contDiff_rescaledVel r x₀ t₀ hu) (p - 2))),
      h_slab (t₀ + r ^ 2 * ta) (t₀ + r ^ 2 * tb) (G := fun z ↦ ENNReal.ofReal
          (vorticityMag u z ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2))
        (ENNReal.measurable_ofReal.comp
          (measurable_rpow_mul_grad_vorticityMag_sq_nr hu (p - 2)))]
    simp_rw [h_amp_pt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h_x : ∀ t : ℝ, (∫⁻ x : Vec3, ENNReal.ofReal
        (vorticityMag u (x₀ + r • x, t₀ + r ^ 2 * t) ^ (p - 2) *
          ‖∇ (fun y ↦ vorticityMag u (y, t₀ + r ^ 2 * t)) (x₀ + r • x)‖ ^ 2)) =
        ENNReal.ofReal (r⁻¹ ^ 3) * ∫⁻ X : Vec3, ENNReal.ofReal
          (vorticityMag u (X, t₀ + r ^ 2 * t) ^ (p - 2) *
            ‖∇ (fun y ↦ vorticityMag u (y, t₀ + r ^ 2 * t)) X‖ ^ 2) := fun t ↦
      lintegral_spatial_affine_eq hr x₀ fun X ↦ ENNReal.ofReal
        (vorticityMag u (X, t₀ + r ^ 2 * t) ^ (p - 2) *
          ‖∇ (fun y ↦ vorticityMag u (y, t₀ + r ^ 2 * t)) X‖ ^ 2)
    simp_rw [h_x, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lintegral_Icc_affine_eq hr t₀ ta tb (fun T ↦ ∫⁻ X : Vec3, ENNReal.ofReal
      (vorticityMag u (X, T) ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, T)) X‖ ^ 2))]
    calc
      ENNReal.ofReal (r ^ (2 * p + 2)) *
          (ENNReal.ofReal (r⁻¹ ^ 3) *
            (ENNReal.ofReal (r⁻¹ ^ 2) *
              ∫⁻ T in Icc (t₀ + r ^ 2 * ta) (t₀ + r ^ 2 * tb),
                ∫⁻ X : Vec3, ENNReal.ofReal (vorticityMag u (X, T) ^ (p - 2) *
                  ‖∇ (fun y ↦ vorticityMag u (y, T)) X‖ ^ 2)))
        = (ENNReal.ofReal (r ^ (2 * p + 2)) *
            (ENNReal.ofReal (r⁻¹ ^ 2) * ENNReal.ofReal (r⁻¹ ^ 3))) *
            ∫⁻ T in Icc (t₀ + r ^ 2 * ta) (t₀ + r ^ 2 * tb),
              ∫⁻ X : Vec3, ENNReal.ofReal (vorticityMag u (X, T) ^ (p - 2) *
                ‖∇ (fun y ↦ vorticityMag u (y, T)) X‖ ^ 2) := by ring
      _ = _ := by rw [hjac_comb]
  rw [dissipativeLayerCake_def, dissipativeLayerCake_def, h_dir_int, h_amp_int, mul_add]
  congr 1 <;> ring

/-- Scale-criticality characterization: for $r > 0$ with $r \ne 1$, the parabolic scaling factor
$r^{2p - 3}$ equals $1$ (equivalently $2p - 3 = 0$) if and only if $p = 3/2$. -/
theorem scale_critical_exponent_iff {r p : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    r ^ (2 * p - 3) = 1 ↔ p = 3 / 2 := by
  constructor
  · intro h
    have hlog : Real.log (r ^ (2 * p - 3)) = Real.log 1 := congr_arg Real.log h
    rw [Real.log_rpow hr, Real.log_one, mul_eq_zero] at hlog
    rcases hlog with h2p | hlogr
    · linarith
    · rw [Real.log_eq_zero] at hlogr
      rcases hlogr with rfl | rfl | hrneg
      · exact absurd rfl hr.ne'
      · exact absurd rfl hr1
      · linarith
  · rintro rfl
    norm_num

end Papers.arxiv_2605_01873
