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

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Papers.arxiv_2605_01873.Defs

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.DivCurlLiouville
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Smooth Navier–Stokes Beltrami Witnesses (ABC and Chandrasekhar–Kendall)

Constructs two smooth classical incompressible Navier–Stokes solution families on
$\mathbb{R}^3 \times \mathbb{R}$: the viscously decaying Arnold–Beltrami–Childress (ABC) Beltrami
flow `(abcVel ν, abcPress ν)` and the viscously decaying radial Chandrasekhar–Kendall Beltrami flow
`(ckVel ν, ckPress ν)`, establishing smoothness, non-degeneracy at the origin, uniform spatial
vorticity decay on compact time slabs, $L^p(\mathbb{R}^3)$ vorticity integrability for $p > 3$, and
space-time superlevel integrability of the vortex-stretching density.

## Main declarations
* `abcBase`, `abcVel`, `abcPress`, `isSmoothNavierStokesOn_abcVel`, `vorticityMag_abcVel_zero_pos`
* `sincSq`, `ckPotential`, `ckBase`, `ckVel`, `ckPress`, `isSmoothNavierStokesOn_ckVel`,
  `vorticity_ckVel_zero_ne_zero`, `hasUniformVorticityDecayOn_ckVel`,
  `integrable_vorticityMag_rpow_ckVel`, `integrableOn_stretching_ckVel`

## Source correspondence
* Smooth non-degenerate Navier–Stokes witness infrastructure supporting `\label{thm:threshold}` and
  `\label{thm:layercake}` in `arXiv:2605.01873v3`.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2605_01873

open EuclideanSpace IncompressibleNavierStokes MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff ENNReal Gradient Laplacian NNReal RealInnerProductSpace Topology

/-! ### 1. Arnold–Beltrami–Childress (ABC) smooth Navier–Stokes witness -/

/-- Spatial Arnold–Beltrami–Childress (ABC) Beltrami vector field
$w_{\mathrm{ABC}}(x) = (\sin x_2 + \cos x_1,\, \sin x_0 + \cos x_2,\, \sin x_1 + \cos x_0)$. -/
def abcBase (x : Vec3) : Vec3 :=
  !₂[Real.sin (x 2) + Real.cos (x 1),
     Real.sin (x 0) + Real.cos (x 2),
     Real.sin (x 1) + Real.cos (x 0)]

lemma abcBase_def (x : Vec3) :
    abcBase x = !₂[Real.sin (x 2) + Real.cos (x 1), Real.sin (x 0) + Real.cos (x 2),
      Real.sin (x 1) + Real.cos (x 0)] := rfl

@[simp, grind =] lemma abcBase_zero_coord (x : Vec3) :
    abcBase x 0 = Real.sin (x 2) + Real.cos (x 1) := rfl
@[simp, grind =] lemma abcBase_one_coord (x : Vec3) :
    abcBase x 1 = Real.sin (x 0) + Real.cos (x 2) := rfl
@[simp, grind =] lemma abcBase_two_coord (x : Vec3) :
    abcBase x 2 = Real.sin (x 1) + Real.cos (x 0) := rfl

/-- Viscously decaying Arnold–Beltrami–Childress space-time velocity field
$u_{\mathrm{ABC}}(x, t) = e^{-\nu t} w_{\mathrm{ABC}}(x)$. -/
def abcVel (ν : ℝ) (z : Spacetime3) : Vec3 := Real.exp (-ν * z.2) • abcBase z.1

lemma abcVel_def (ν : ℝ) (z : Spacetime3) : abcVel ν z = Real.exp (-ν * z.2) • abcBase z.1 := rfl
@[simp, grind =] lemma abcVel_apply (ν : ℝ) (z : Spacetime3) (i : Fin 3) :
    abcVel ν z i = Real.exp (-ν * z.2) * abcBase z.1 i := rfl

/-- Associated pressure
$p_{\mathrm{ABC}}(x, t) = -\frac{1}{2} e^{-2\nu t} \|w_{\mathrm{ABC}}(x)\|^2$
for the ABC Navier–Stokes flow. -/
def abcPress (ν : ℝ) (z : Spacetime3) : ℝ :=
  -(1 / 2 : ℝ) * Real.exp (-2 * ν * z.2) * ‖abcBase z.1‖ ^ 2

lemma abcPress_def (ν : ℝ) (z : Spacetime3) :
    abcPress ν z = -(1 / 2 : ℝ) * Real.exp (-2 * ν * z.2) * ‖abcBase z.1‖ ^ 2 := rfl
@[simp, grind =] lemma abcPress_apply (ν : ℝ) (z : Spacetime3) :
    abcPress ν z = -(1 / 2 : ℝ) * Real.exp (-2 * ν * z.2) * ‖abcBase z.1‖ ^ 2 := rfl

private lemma contDiff_abcBase : ContDiff ℝ ∞ abcBase := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact (Real.contDiff_sin.comp (proj 2 : Vec3 →L[ℝ] ℝ).contDiff).add
      (Real.contDiff_cos.comp (proj 1 : Vec3 →L[ℝ] ℝ).contDiff)
  · exact (Real.contDiff_sin.comp (proj 0 : Vec3 →L[ℝ] ℝ).contDiff).add
      (Real.contDiff_cos.comp (proj 2 : Vec3 →L[ℝ] ℝ).contDiff)
  · exact (Real.contDiff_sin.comp (proj 1 : Vec3 →L[ℝ] ℝ).contDiff).add
      (Real.contDiff_cos.comp (proj 0 : Vec3 →L[ℝ] ℝ).contDiff)

private lemma fderiv_sin_proj (k j : Fin 3) (x : Vec3) :
    fderiv ℝ (fun y : Vec3 ↦ Real.sin (y k)) x (single j 1) =
      if j = k then Real.cos (x k) else 0 := by
  have hd : HasFDerivAt (Real.sin ∘ ⇑(proj k : Vec3 →L[ℝ] ℝ))
      (Real.cos (x k) • (proj k : Vec3 →L[ℝ] ℝ)) x :=
    (Real.hasDerivAt_sin (x k)).comp_hasFDerivAt x (proj k : Vec3 →L[ℝ] ℝ).hasFDerivAt
  change fderiv ℝ (Real.sin ∘ ⇑(proj k : Vec3 →L[ℝ] ℝ)) x (single j 1) = _
  rw [hd.fderiv]; simp [eq_comm]

private lemma fderiv_cos_proj (k j : Fin 3) (x : Vec3) :
    fderiv ℝ (fun y : Vec3 ↦ Real.cos (y k)) x (single j 1) =
      if j = k then -Real.sin (x k) else 0 := by
  have hd : HasFDerivAt (Real.cos ∘ ⇑(proj k : Vec3 →L[ℝ] ℝ))
      ((-Real.sin (x k)) • (proj k : Vec3 →L[ℝ] ℝ)) x :=
    (Real.hasDerivAt_cos (x k)).comp_hasFDerivAt x (proj k : Vec3 →L[ℝ] ℝ).hasFDerivAt
  change fderiv ℝ (Real.cos ∘ ⇑(proj k : Vec3 →L[ℝ] ℝ)) x (single j 1) = _
  rw [hd.fderiv]; fin_cases j <;> fin_cases k <;> simp

private lemma fderiv_abcBase_coord (i j : Fin 3) (x : Vec3) :
    fderiv ℝ (fun y ↦ abcBase y i) x (single j 1) =
      match i, j with
      | 0, 1 => -Real.sin (x 1)
      | 0, 2 => Real.cos (x 2)
      | 1, 0 => Real.cos (x 0)
      | 1, 2 => -Real.sin (x 2)
      | 2, 0 => -Real.sin (x 0)
      | 2, 1 => Real.cos (x 1)
      | _, _ => 0 := by
  have hs : ∀ k : Fin 3, DifferentiableAt ℝ (fun y : Vec3 ↦ Real.sin (y k)) x :=
    fun k ↦ (Real.differentiableAt_sin.comp x (proj k : Vec3 →L[ℝ] ℝ).differentiableAt)
  have hc : ∀ k : Fin 3, DifferentiableAt ℝ (fun y : Vec3 ↦ Real.cos (y k)) x :=
    fun k ↦ (Real.differentiableAt_cos.comp x (proj k : Vec3 →L[ℝ] ℝ).differentiableAt)
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, abcBase_zero_coord, abcBase_one_coord,
      abcBase_two_coord]
  · rw [fderiv_fun_add (hs 2) (hc 1), add_apply, fderiv_sin_proj, fderiv_cos_proj]
    fin_cases j <;> simp
  · rw [fderiv_fun_add (hs 0) (hc 2), add_apply, fderiv_sin_proj, fderiv_cos_proj]
    fin_cases j <;> simp
  · rw [fderiv_fun_add (hs 1) (hc 0), add_apply, fderiv_sin_proj, fderiv_cos_proj]
    fin_cases j <;> simp

private lemma spatialDiv_abcBase_eq_zero (x : Vec3) : spatialDiv abcBase x = 0 := by
  rw [spatialDiv_apply, Fin.sum_univ_three, fderiv_abcBase_coord, fderiv_abcBase_coord,
    fderiv_abcBase_coord]
  norm_num

private lemma vecCurl_abcBase_eq_self (x : Vec3) : vecCurl abcBase x = abcBase x := by
  ext m
  rw [vecCurl_apply]
  fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curlIndexPair_zero, curlIndexPair_one,
      curlIndexPair_two]
  · rw [fderiv_abcBase_coord 2 1, fderiv_abcBase_coord 1 2]; simp [abcBase_zero_coord]; ring
  · rw [fderiv_abcBase_coord 0 2, fderiv_abcBase_coord 2 0]; simp [abcBase_one_coord]; ring
  · rw [fderiv_abcBase_coord 1 0, fderiv_abcBase_coord 0 1]; simp [abcBase_two_coord]; ring

/-- General Beltrami viscous Navier–Stokes criterion: if $w : \mathbb{R}^3 \to \mathbb{R}^3$ is
smooth, divergence-free, and satisfies $\nabla \times w = \lambda w$, then
$u(x, t) = e^{-\nu \lambda^2 t} w(x)$ with $p(x, t) = -\frac{1}{2} e^{-2\nu \lambda^2 t} \|w(x)\|^2$
is a global classical smooth incompressible Navier–Stokes solution on every slab $[t_0, t_1]$. -/
private lemma isSmoothNavierStokesOn_of_beltrami {ν t₀ t₁ lam : ℝ} {w : Vec3 → Vec3}
    (hw : ContDiff ℝ ∞ w) (hdiv : ∀ x, spatialDiv w x = 0)
    (hcurl : ∀ x, vecCurl w x = lam • w x) :
    IsSmoothNavierStokesOn ν t₀ t₁
      (fun z ↦ Real.exp (-ν * lam ^ 2 * z.2) • w z.1)
      (fun z ↦ -(1 / 2 : ℝ) * Real.exp (-2 * ν * lam ^ 2 * z.2) * ‖w z.1‖ ^ 2) := by
  let u : Spacetime3 → Vec3 := fun z ↦ Real.exp (-ν * lam ^ 2 * z.2) • w z.1
  let p : Spacetime3 → ℝ :=
    fun z ↦ -(1 / 2 : ℝ) * Real.exp (-2 * ν * lam ^ 2 * z.2) * ‖w z.1‖ ^ 2
  have hu_cd : ContDiff ℝ ∞ u :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).smul (hw.comp contDiff_fst)
  have hp_cd : ContDiff ℝ ∞ p :=
    ((contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))).mul
      ((hw.comp contDiff_fst).norm_sq ℝ))
  rw [isSmoothNavierStokesOn_iff]
  refine ⟨hu_cd, hp_cd, ?_, ?_⟩
  · intro z _
    have hlin : ∀ k : Fin 3,
        fderiv ℝ (fun x ↦ Real.exp (-ν * lam ^ 2 * z.2) * w x k) z.1 (single k 1) =
          Real.exp (-ν * lam ^ 2 * z.2) * fderiv ℝ (fun x ↦ w x k) z.1 (single k 1) := fun k ↦ by
      have hd : DifferentiableAt ℝ (fun x ↦ w x k) z.1 :=
        (((proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hw).differentiable (by simp)) z.1
      rw [fderiv_const_mul hd, smul_apply, smul_eq_mul]
    rw [spatialDiv_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, hlin, ← Finset.mul_sum, ← spatialDiv_apply,
      hdiv z.1, mul_zero]
  · intro z _
    let E1 : ℝ := Real.exp (-ν * lam ^ 2 * z.2)
    have hE2 : Real.exp (-2 * ν * lam ^ 2 * z.2) = E1 ^ 2 := by
      dsimp [E1]; rw [← Real.exp_nat_mul]; ring_nf
    have htd : timeDerivSpacetime u z = (-ν * lam ^ 2 * E1) • w z.1 := by
      have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-ν * lam ^ 2 * s)) (-ν * lam ^ 2 * E1) z.2 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -ν * lam ^ 2 * s) (-ν * lam ^ 2 * 1) z.2 :=
          (hasDerivAt_id z.2).const_mul (-ν * lam ^ 2)
        simpa [E1, mul_comm] using hlin.exp
      exact (he.smul_const (w z.1)).deriv
    have hlap_w : vecLaplacian w z.1 = -(lam ^ 2) • w z.1 := by
      have hid := laplacian_eq_gradient_spatialDiv_sub_vecCurl_vecCurl (hw.of_le (by simp)) z.1
      rw [show spatialDiv w = fun _ ↦ 0 from funext hdiv,
        show vecCurl w = fun x ↦ lam • w x from funext hcurl] at hid
      have hgrad0 : ∇ (fun _ : Vec3 ↦ (0 : ℝ)) z.1 = 0 := by
        ext j; rw [gradient_apply_eq_fderiv]; simp
      rw [hgrad0, vecCurl_smul_eq lam (hw.of_le (by simp)) z.1, hcurl z.1, zero_sub, smul_smul,
        ← sq, ← neg_smul] at hid
      ext i
      have hc := (hw.of_le (by simp) |>.contDiffAt (x := z.1)).laplacian_CLM_comp_left
        (l := (proj i : Vec3 →L[ℝ] ℝ))
      have hcomp : (⇑(proj i : Vec3 →L[ℝ] ℝ) ∘ w) = fun y ↦ w y i := rfl
      rw [vecLaplacian_apply, ← hcomp, hc]
      exact congr_arg (fun v : Vec3 ↦ v i) hid
    have hlap_u : vecLaplacian (fun x ↦ u (x, z.2)) z.1 = E1 • vecLaplacian w z.1 := by
      ext i
      rw [vecLaplacian_apply, PiLp.smul_apply, vecLaplacian_apply, smul_eq_mul]
      have hwi : ContDiffAt ℝ 2 (fun y ↦ w y i) z.1 :=
        (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hw).of_le (by simp)).contDiffAt
      simpa [u, E1, Function.comp_def] using
        hwi.laplacian_CLM_comp_left (l := ContinuousLinearMap.lsmul ℝ ℝ E1)
    have hconv_w : spatialConvection w w z.1 = (1 / 2 : ℝ) • ∇ (fun y ↦ ‖w y‖ ^ 2) z.1 := by
      have hwd : DifferentiableAt ℝ w z.1 := (hw.differentiable (by simp)) z.1
      have hnsq : HasFDerivAt (fun y ↦ ‖w y‖ ^ 2)
          ((2 : ℝ) • (innerSL ℝ (w z.1)).comp (fderiv ℝ w z.1)) z.1 := by
        convert hwd.hasFDerivAt.norm_sq using 1; ext v; simp [two_smul]
      have hgrad_nsq : ∀ i : Fin 3,
          ((1 / 2 : ℝ) • ∇ (fun y ↦ ‖w y‖ ^ 2) z.1) i =
            ∑ k : Fin 3, w z.1 k * fderiv ℝ (fun y ↦ w y k) z.1 (single i 1) := fun i ↦ by
        rw [PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_fderiv, hnsq.fderiv]
        simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
          PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        have hsum : ∑ k : Fin 3, fderiv ℝ w z.1 (single i 1) k * w z.1 k =
            ∑ k : Fin 3, w z.1 k * fderiv ℝ (fun y ↦ w y k) z.1 (single i 1) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [← spatialGradVec_apply_eq_fderiv hwd k i, spatialGradVec_apply,
              gradient_apply_eq_fderiv, mul_comm]
        linarith
      have hc0 := congr_arg (fun v : Vec3 ↦ v 0) (hcurl z.1)
      have hc1 := congr_arg (fun v : Vec3 ↦ v 1) (hcurl z.1)
      have hc2 := congr_arg (fun v : Vec3 ↦ v 2) (hcurl z.1)
      simp only [vecCurl_apply, curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two,
        PiLp.smul_apply, smul_eq_mul] at hc0 hc1 hc2
      ext i
      rw [spatialConvection_apply, hgrad_nsq i, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, gradient_apply_eq_fderiv, Fin.sum_univ_three]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · linear_combination -w z.1 1 * hc2 + w z.1 2 * hc1
      · linear_combination -w z.1 2 * hc0 + w z.1 0 * hc2
      · linear_combination -w z.1 0 * hc1 + w z.1 1 * hc0
    have hconv_u : spatialConvection (fun x ↦ u (x, z.2)) (fun x ↦ u (x, z.2)) z.1 =
        (E1 ^ 2) • spatialConvection w w z.1 := by
      ext i
      rw [spatialConvection_apply, PiLp.smul_apply, spatialConvection_apply, smul_eq_mul,
        PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd : DifferentiableAt ℝ (fun y ↦ w y i) z.1 :=
        (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hw).differentiable (by simp)) z.1
      simp only [RCLike.inner_apply, conj_trivial, u, PiLp.smul_apply, smul_eq_mul, E1]
      rw [gradient_apply_eq_fderiv, gradient_apply_eq_fderiv, fderiv_const_mul hd, smul_apply,
        smul_eq_mul]; ring
    have hgrad_p : ∇ (fun x ↦ p (x, z.2)) z.1 =
        (-(1 / 2 : ℝ) * E1 ^ 2) • ∇ (fun y ↦ ‖w y‖ ^ 2) z.1 := by
      ext j
      rw [gradient_apply_eq_fderiv, PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_fderiv]
      have hd : DifferentiableAt ℝ (fun y ↦ ‖w y‖ ^ 2) z.1 :=
        ((hw.norm_sq ℝ).differentiable (by simp)) z.1
      rw [show (fun x ↦ p (x, z.2)) = fun y ↦ (-(1 / 2 : ℝ) * E1 ^ 2) * ‖w y‖ ^ 2 from
        funext fun y ↦ by dsimp [p]; rw [hE2], fderiv_const_mul hd, smul_apply, smul_eq_mul]
    rw [htd, hconv_u, hconv_w, hgrad_p, hlap_u, hlap_w]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The viscously decaying ABC Beltrami flow `(abcVel ν, abcPress ν)` is a smooth classical
incompressible Navier–Stokes solution on every slab $\mathbb{R}^3 \times [t_0, t_1]$. -/
theorem isSmoothNavierStokesOn_abcVel (ν t₀ t₁ : ℝ) :
    IsSmoothNavierStokesOn ν t₀ t₁ (abcVel ν) (abcPress ν) := by
  have h := isSmoothNavierStokesOn_of_beltrami (ν := ν) (t₀ := t₀) (t₁ := t₁) (lam := 1)
    contDiff_abcBase spatialDiv_abcBase_eq_zero (fun x ↦ by simp [vecCurl_abcBase_eq_self])
  have hu : (fun z : Spacetime3 ↦ Real.exp (-ν * (1 : ℝ) ^ 2 * z.2) • abcBase z.1) =
      abcVel ν := funext fun z ↦ by simp [abcVel_def]
  have hp : (fun z : Spacetime3 ↦
      -(1 / 2 : ℝ) * Real.exp (-2 * ν * (1 : ℝ) ^ 2 * z.2) * ‖abcBase z.1‖ ^ 2) =
      abcPress ν := funext fun z ↦ by simp
  rwa [hu, hp] at h

/-- Non-degeneracy of the ABC flow at the space-time origin:
$\|\omega_{\mathrm{ABC}}(0, 0)\| > 0$. -/
theorem vorticityMag_abcVel_zero_pos (ν : ℝ) : 0 < vorticityMag (abcVel ν) (0, 0) := by
  have hv0 : vorticity (abcVel ν) (0, 0) = abcBase 0 := by
    rw [vorticity_def, show (fun x ↦ abcVel ν (x, 0)) = abcBase by ext x i; simp [abcVel_apply],
      vecCurl_abcBase_eq_self]
  rw [vorticityMag_def, hv0, norm_pos_iff]
  intro h0; have hc := congr_arg (fun v : Vec3 ↦ v 0) h0; simp [abcBase_zero_coord] at hc

/-! ### 2. Decaying Chandrasekhar–Kendall Beltrami witness in $C^\infty \cap L^p(\mathbb{R}^3)$ -/

/-- Even analytic extension $\mathrm{sincSq}(s)$ of $s^{-1/2} \sin(\sqrt{s})$, equal to
$\mathrm{sinc}(\sqrt{s})$ for $s \ge 0$ and $\mathrm{sinh}(\sqrt{-s})/\sqrt{-s}$ for $s < 0$,
defined globally via the entire power series $\sum_{n=0}^\infty (-1)^n s^n / (2n+1)!$. -/
def sincSq : ℝ → ℝ :=
  FormalMultilinearSeries.ofScalarsSum fun n ↦ (-1 : ℝ) ^ n / (Nat.factorial (2 * n + 1) : ℝ)

lemma sincSq_def :
    sincSq = FormalMultilinearSeries.ofScalarsSum
      (fun n ↦ (-1 : ℝ) ^ n / (Nat.factorial (2 * n + 1) : ℝ)) := rfl

@[simp, grind =]
lemma sincSq_zero : sincSq 0 = 1 := by simp [sincSq_def]

private lemma sincSq_radius_eq_top :
    (FormalMultilinearSeries.ofScalars ℝ
      (fun n : ℕ ↦ (-1 : ℝ) ^ n / (Nat.factorial (2 * n + 1) : ℝ))).radius = ⊤ := by
  let c : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n / (Nat.factorial (2 * n + 1) : ℝ)
  have hc_ne : ∀ᶠ n in atTop, c n ≠ 0 := Filter.Eventually.of_forall fun n ↦
    div_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℝ c hc_ne ?_
  have hnorm : ∀ n : ℕ, ‖c n‖ = 1 / (Nat.factorial (2 * n + 1) : ℝ) := fun n ↦ by simp [c]
  have hratio : (fun n : ℕ ↦ ‖c n.succ‖ / ‖c n‖) =
      fun n : ℕ ↦ 1 / (((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 3))) := funext fun n ↦ by
    rw [hnorm, hnorm]
    have hfac : Nat.factorial (2 * n.succ + 1) =
        (2 * n + 3) * ((2 * n + 2) * Nat.factorial (2 * n + 1)) := by
      have h1 : 2 * n.succ + 1 = (2 * n + 2) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
    rw [hfac]; push_cast
    have hf_pos : (0 : ℝ) < (Nat.factorial (2 * n + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hf_ne : (Nat.factorial (2 * n + 1) : ℝ) ≠ 0 := hf_pos.ne'
    field_simp
  rw [hratio]
  exact tendsto_const_nhds.div_atTop <| Tendsto.atTop_mul_atTop₀
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds)
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds)

lemma contDiff_sincSq : ContDiff ℝ ∞ sincSq := by
  let p := FormalMultilinearSeries.ofScalars ℝ
    (fun n : ℕ ↦ (-1 : ℝ) ^ n / (Nat.factorial (2 * n + 1) : ℝ))
  have han : AnalyticOnNhd ℝ p.sum univ := by simpa [sincSq_radius_eq_top, p] using p.analyticOnNhd
  exact han.contDiff

lemma sincSq_sq_eq_sinc (r : ℝ) : sincSq (r ^ 2) = Real.sinc r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [Real.sinc_of_ne_zero hr, eq_div_iff hr]
    have hsum := Real.hasSum_sin r
    have hterm : (fun n : ℕ ↦ (-1 : ℝ) ^ n * r ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ)) =
        fun n : ℕ ↦ ((r ^ 2) ^ n * ((-1 : ℝ) ^ n / (Nat.factorial (2 * n + 1) : ℝ))) * r :=
      funext fun n ↦ by rw [← pow_mul, pow_succ]; ring
    rw [hterm] at hsum
    have hp_sum : HasSum
        (fun n : ℕ ↦ (r ^ 2) ^ n * ((-1 : ℝ) ^ n / (Nat.factorial (2 * n + 1) : ℝ)))
        (sincSq (r ^ 2)) := by
      let p := FormalMultilinearSeries.ofScalars ℝ
        (fun n : ℕ ↦ (-1 : ℝ) ^ n / (Nat.factorial (2 * n + 1) : ℝ))
      have hmem : r ^ 2 ∈ Metric.eball (0 : ℝ) p.radius := by simp [p, sincSq_radius_eq_top]
      simpa [p, sincSq_def, FormalMultilinearSeries.ofScalarsSum,
        FormalMultilinearSeries.ofScalars_apply_eq] using p.hasSum hmem
    exact (hp_sum.mul_right r).unique hsum

private lemma deriv_sincSq_sq_of_pos {r : ℝ} (hr : 0 < r) :
    2 * r * deriv sincSq (r ^ 2) = (r * Real.cos r - Real.sin r) / r ^ 2 := by
  have hd_sincSq : DifferentiableAt ℝ sincSq (r ^ 2) :=
    (contDiff_sincSq.differentiable (by simp)) (r ^ 2)
  have hd_lhs : HasDerivAt (sincSq ∘ fun s : ℝ ↦ s ^ 2) (deriv sincSq (r ^ 2) * (2 * r)) r := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    exact HasDerivAt.comp (h₂ := sincSq) (h := fun s : ℝ ↦ s ^ 2) r hd_sincSq.hasDerivAt hsq
  have hd_rhs : HasDerivAt Real.sinc ((r * Real.cos r - Real.sin r) / r ^ 2) r := by
    have heq : Real.sinc =ᶠ[𝓝 r] fun s ↦ Real.sin s / s := by
      filter_upwards [eventually_ne_nhds hr.ne'] with s hs using Real.sinc_of_ne_zero hs
    refine (((Real.hasDerivAt_sin r).div (hasDerivAt_id r) hr.ne').congr_of_eventuallyEq
      heq).congr_deriv ?_
    dsimp only [id]; ring
  have hfun : (sincSq ∘ fun s : ℝ ↦ s ^ 2) = Real.sinc := funext sincSq_sq_eq_sinc
  rw [hfun] at hd_lhs
  linarith [hd_lhs.unique hd_rhs]

/-- Smooth scalar spherical Helmholtz potential $\Phi_{\mathrm{CK}}(x) = \mathrm{sinc}(\|x\|) =
\mathrm{sincSq}(\|x\|^2)$ on $\mathbb{R}^3$. -/
def ckPotential (x : Vec3) : ℝ := sincSq (‖x‖ ^ 2)

lemma ckPotential_def (x : Vec3) : ckPotential x = sincSq (‖x‖ ^ 2) := rfl

@[simp, grind =]
lemma ckPotential_apply (x : Vec3) : ckPotential x = Real.sinc ‖x‖ := sincSq_sq_eq_sinc ‖x‖

lemma contDiff_ckPotential : ContDiff ℝ ∞ ckPotential :=
  contDiff_sincSq.comp (contDiff_id.norm_sq ℝ)

private lemma laplacian_ckPotential_eq_neg (x : Vec3) :
    Δ ckPotential x = -ckPotential x := by
  have hcont : Continuous (fun y ↦ Δ ckPotential y + ckPotential y) :=
    (contDiff_ckPotential.laplacian (m := ∞) (by simp)).continuous.add
      contDiff_ckPotential.continuous
  suffices hne : ∀ y : Vec3, y ≠ 0 → Δ ckPotential y + ckPotential y = 0 by
    by_cases hx : x = 0
    · subst hx
      have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • single (0 : Fin 3) (1 : ℝ))
          atTop (𝓝 (0 : Vec3)) := by
        have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using ht.smul_const (single (0 : Fin 3) (1 : ℝ))
      have hval : ∀ n : ℕ,
          (Δ ckPotential (((n : ℝ) + 1)⁻¹ • single 0 1) +
            ckPotential (((n : ℝ) + 1)⁻¹ • single 0 1)) = 0 := fun n ↦
        hne _ fun h0 ↦ by
          have hc := congr_arg (fun v : Vec3 ↦ v 0) h0
          simp only [PiLp.smul_apply, PiLp.zero_apply, PiLp.single_apply, ite_true, smul_eq_mul,
            mul_one, inv_eq_zero] at hc
          linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hlim := (hcont.tendsto 0).comp hseq
      have hlim0 : Tendsto
          ((fun y ↦ Δ ckPotential y + ckPotential y) ∘
            fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • single (0 : Fin 3) (1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun n ↦ (hval n).symm
      linarith [tendsto_nhds_unique hlim hlim0]
    · linarith [hne x hx]
  intro y hy
  have hr_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hr_ne : ‖y‖ ≠ 0 := hr_pos.ne'
  have hnorm_cd : ContDiffAt ℝ 2 (fun z : Vec3 ↦ ‖z‖) y := contDiffAt_norm ℝ hy
  have hck_cd : ContDiffAt ℝ 2 ckPotential y := (contDiff_ckPotential.of_le (by simp)).contDiffAt
  have hmul_eq : (fun z : Vec3 ↦ ‖z‖ * ckPotential z) = fun z : Vec3 ↦ Real.sin ‖z‖ :=
    funext fun z ↦ by rw [ckPotential_apply, Real.mul_sinc]
  have hgeq : ∇ (fun z : Vec3 ↦ ‖z‖) y = (‖y‖)⁻¹ • y := by
    have hn : HasFDerivAt (fun z : Vec3 ↦ ‖z‖)
        ((‖y‖)⁻¹ • (innerSL ℝ y).comp (ContinuousLinearMap.id ℝ Vec3)) y := by
      have h1 := hasFDerivAt_norm_comp_of_ne_zero (w := fun z : Vec3 ↦ z)
        (hasFDerivAt_id y).differentiableAt hy
      rwa [fderiv_fun_id] at h1
    ext j; rw [gradient_apply_eq_fderiv, hn.fderiv]
    have hinner : ⟪y, single j (1 : ℝ)⟫ = y j := by simp [PiLp.inner_apply]
    simp [hinner]
  have hlap_sin : Δ (Real.sin ∘ fun z : Vec3 ↦ ‖z‖) y =
      -Real.sin ‖y‖ + Real.cos ‖y‖ * Δ (fun z : Vec3 ↦ ‖z‖) y := by
    have hcomp := (Real.contDiff_sin.contDiffAt (x := ‖y‖)).laplacian_comp hnorm_cd
    have hgrad_norm : ‖∇ (fun z : Vec3 ↦ ‖z‖) y‖ ^ 2 = 1 := by
      rw [hgeq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        inv_mul_cancel₀ hr_ne, one_pow]
    have hd1 : deriv Real.sin = Real.cos := Real.deriv_sin
    have hd2 : deriv (deriv Real.sin) ‖y‖ = -Real.sin ‖y‖ := by rw [hd1, Real.deriv_cos]
    rw [hcomp, hd2, hd1, hgrad_norm, mul_one]
  have hlap_norm : Δ (fun z : Vec3 ↦ ‖z‖) y = 2 / ‖y‖ := by
    have hl := TauCeti.laplacian_norm_rpow_of_ne (E := Vec3) 1 hy
    have hfin : Module.finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
    simp only [Real.rpow_one, hfin, Nat.cast_ofNat, one_mul,
      show (1 : ℝ) + 3 - 2 = 2 by norm_num, show (1 : ℝ) - 2 = -1 by norm_num,
      Real.rpow_neg_one] at hl
    rw [hl, div_eq_mul_inv]
  have hinner_grads : ⟪∇ (fun z : Vec3 ↦ ‖z‖) y, ∇ ckPotential y⟫ =
      (‖y‖ * Real.cos ‖y‖ - Real.sin ‖y‖) / ‖y‖ ^ 2 := by
    have hck_fderiv : HasFDerivAt ckPotential
        (deriv sincSq (‖y‖ ^ 2) • ((2 : ℕ) • innerSL ℝ y)) y :=
      (((contDiff_sincSq.differentiable (by simp)) (‖y‖ ^ 2)).hasDerivAt).comp_hasFDerivAt y
        (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    rw [real_inner_comm, inner_gradient_left, hck_fderiv.fderiv, hgeq]
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, smul_eq_mul,
      inner_smul_right, real_inner_self_eq_norm_sq]
    calc
      deriv sincSq (‖y‖ ^ 2) * (2 * (‖y‖⁻¹ * ‖y‖ ^ 2))
        = 2 * ‖y‖ * deriv sincSq (‖y‖ ^ 2) := by field_simp [hr_ne]
      _ = (‖y‖ * Real.cos ‖y‖ - Real.sin ‖y‖) / ‖y‖ ^ 2 := deriv_sincSq_sq_of_pos hr_pos
  have hleib := hnorm_cd.laplacian_fun_mul hck_cd
  change Δ (fun z : Vec3 ↦ ‖z‖ * ckPotential z) y = _ at hleib
  rw [hmul_eq] at hleib
  change Δ (Real.sin ∘ fun z : Vec3 ↦ ‖z‖) y = _ at hleib
  rw [hlap_sin, hinner_grads, hlap_norm, ckPotential_apply, Real.sinc_of_ne_zero hr_ne] at hleib
  have halg : ‖y‖ ^ 3 * (Δ ckPotential y + Real.sin ‖y‖ / ‖y‖) = 0 := by
    field_simp [hr_ne] at hleib ⊢; ring_nf at hleib ⊢; linarith
  have hzero := (mul_eq_zero.mp halg).resolve_left (pow_ne_zero 3 hr_ne)
  rwa [ckPotential_apply, Real.sinc_of_ne_zero hr_ne]

/-- Spatial Chandrasekhar–Kendall Beltrami base field
$w_{\mathrm{CK}}(x) = \nabla \times (\Phi_{\mathrm{CK}}(x) e_2) +
\nabla \times (\nabla \times (\Phi_{\mathrm{CK}}(x) e_2))$ on $\mathbb{R}^3$. -/
def ckBase (x : Vec3) : Vec3 :=
  vecCurl (fun y ↦ ckPotential y • single (2 : Fin 3) (1 : ℝ)) x +
    vecCurl (vecCurl (fun y ↦ ckPotential y • single (2 : Fin 3) (1 : ℝ))) x

lemma ckBase_def (x : Vec3) :
    ckBase x =
      vecCurl (fun y ↦ ckPotential y • single (2 : Fin 3) (1 : ℝ)) x +
        vecCurl (vecCurl (fun y ↦ ckPotential y • single (2 : Fin 3) (1 : ℝ))) x := rfl

/-- Viscously decaying Chandrasekhar–Kendall space-time velocity field
$u_{\mathrm{CK}}(x, t) = e^{-\nu t} w_{\mathrm{CK}}(x)$. -/
def ckVel (ν : ℝ) (z : Spacetime3) : Vec3 := Real.exp (-ν * z.2) • ckBase z.1

lemma ckVel_def (ν : ℝ) (z : Spacetime3) : ckVel ν z = Real.exp (-ν * z.2) • ckBase z.1 := rfl
@[simp, grind =] lemma ckVel_apply (ν : ℝ) (z : Spacetime3) (i : Fin 3) :
    ckVel ν z i = Real.exp (-ν * z.2) * ckBase z.1 i := rfl

/-- Associated pressure
$p_{\mathrm{CK}}(x, t) = -\frac{1}{2} e^{-2\nu t} \|w_{\mathrm{CK}}(x)\|^2$
for the Chandrasekhar–Kendall Navier–Stokes flow. -/
def ckPress (ν : ℝ) (z : Spacetime3) : ℝ :=
  -(1 / 2 : ℝ) * Real.exp (-2 * ν * z.2) * ‖ckBase z.1‖ ^ 2

lemma ckPress_def (ν : ℝ) (z : Spacetime3) :
    ckPress ν z = -(1 / 2 : ℝ) * Real.exp (-2 * ν * z.2) * ‖ckBase z.1‖ ^ 2 := rfl
@[simp, grind =] lemma ckPress_apply (ν : ℝ) (z : Spacetime3) :
    ckPress ν z = -(1 / 2 : ℝ) * Real.exp (-2 * ν * z.2) * ‖ckBase z.1‖ ^ 2 := rfl

private lemma contDiff_ckSeed :
    ContDiff ℝ ∞ (fun y : Vec3 ↦ ckPotential y • single (2 : Fin 3) (1 : ℝ)) :=
  contDiff_ckPotential.smul contDiff_const

lemma contDiff_ckBase : ContDiff ℝ ∞ ckBase :=
  (contDiff_ckSeed.vecCurl (m := ∞) (by simp)).add
    ((contDiff_ckSeed.vecCurl (m := ∞) (by simp)).vecCurl (m := ∞) (by simp))

private lemma vecCurl_ckBase_eq_self (x : Vec3) : vecCurl ckBase x = ckBase x := by
  let A : Vec3 → Vec3 := fun y ↦ ckPotential y • single (2 : Fin 3) (1 : ℝ)
  have hA_cd : ContDiff ℝ ∞ A := contDiff_ckSeed
  have hccA : ∀ y : Vec3, vecCurl (vecCurl A) y = ∇ (spatialDiv A) y - Δ A y := fun y ↦ by
    have hid := laplacian_eq_gradient_spatialDiv_sub_vecCurl_vecCurl (hA_cd.of_le (by simp)) y
    ext i; have h1 := congr_arg (fun v : Vec3 ↦ v i) hid; simp only [PiLp.sub_apply] at h1 ⊢
    linarith
  have hlapA : ∀ y : Vec3, Δ A y = -A y := fun y ↦ by
    let L : ℝ →L[ℝ] Vec3 :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (single (2 : Fin 3) (1 : ℝ))
    have hc := (contDiff_ckPotential.of_le (by simp) |>.contDiffAt (x := y)).laplacian_CLM_comp_left
      (l := L)
    have hcomp : ⇑L ∘ ckPotential = A := funext fun z ↦ by simp [L, A]
    rw [← hcomp, hc]; change L (Δ ckPotential y) = -A y
    rw [laplacian_ckPotential_eq_neg y]; simp [L, A]
  have hccA' : vecCurl (vecCurl A) = fun y ↦ ∇ (spatialDiv A) y + A y :=
    funext fun y ↦ by rw [hccA y, hlapA y, sub_neg_eq_add]
  have hdivA_cd : ContDiff ℝ ∞ (spatialDiv A) := hA_cd.spatialDiv (m := ∞) (by simp)
  have hcccA : vecCurl (vecCurl (vecCurl A)) x = vecCurl A x := by
    rw [hccA', vecCurl_add_eq ((hdivA_cd.gradient_right (m := ∞) (by simp)).of_le (by simp))
      (hA_cd.of_le (by simp)) x, vecCurl_gradient_eq_zero (hdivA_cd.of_le (by simp)) x, zero_add]
  change vecCurl (fun y ↦ vecCurl A y + vecCurl (vecCurl A) y) x =
    vecCurl A x + vecCurl (vecCurl A) x
  rw [vecCurl_add_eq ((hA_cd.vecCurl (m := ∞) (by simp)).of_le (by simp))
    (((hA_cd.vecCurl (m := ∞) (by simp)).vecCurl (m := ∞) (by simp)).of_le (by simp)) x,
    hcccA, add_comm]

private lemma spatialDiv_ckBase_eq_zero (x : Vec3) : spatialDiv ckBase x = 0 := by
  have heq : ckBase = vecCurl ckBase := funext fun y ↦ (vecCurl_ckBase_eq_self y).symm
  conv_lhs => rw [heq]
  exact spatialDiv_vecCurl_eq_zero (contDiff_ckBase.of_le (by simp)) x

/-- The viscously decaying Chandrasekhar–Kendall Beltrami flow `(ckVel ν, ckPress ν)` is a smooth
classical incompressible Navier–Stokes solution on every slab $\mathbb{R}^3 \times [t_0, t_1]$. -/
theorem isSmoothNavierStokesOn_ckVel (ν t₀ t₁ : ℝ) :
    IsSmoothNavierStokesOn ν t₀ t₁ (ckVel ν) (ckPress ν) := by
  have h := isSmoothNavierStokesOn_of_beltrami (ν := ν) (t₀ := t₀) (t₁ := t₁) (lam := 1)
    contDiff_ckBase spatialDiv_ckBase_eq_zero (fun x ↦ by simp [vecCurl_ckBase_eq_self])
  have hu : (fun z : Spacetime3 ↦ Real.exp (-ν * (1 : ℝ) ^ 2 * z.2) • ckBase z.1) =
      ckVel ν := funext fun z ↦ by simp [ckVel_def]
  have hp : (fun z : Spacetime3 ↦
      -(1 / 2 : ℝ) * Real.exp (-2 * ν * (1 : ℝ) ^ 2 * z.2) * ‖ckBase z.1‖ ^ 2) =
      ckPress ν := funext fun z ↦ by simp
  rwa [hu, hp] at h

private lemma vorticity_ckVel_eq (ν : ℝ) (z : Spacetime3) :
    vorticity (ckVel ν) z = Real.exp (-ν * z.2) • ckBase z.1 := by
  have hu : (fun x ↦ ckVel ν (x, z.2)) = fun x ↦ Real.exp (-ν * z.2) • ckBase x :=
    funext fun x ↦ ckVel_def ν (x, z.2)
  rw [vorticity_def, hu, vecCurl_smul_eq _ (contDiff_ckBase.of_le (by simp)) z.1,
    vecCurl_ckBase_eq_self]

private lemma deriv_sincSq_zero : deriv sincSq 0 = -(1 / 6 : ℝ) := by
  let c : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n / (Nat.factorial (2 * n + 1) : ℝ)
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : p.radius = ⊤ := sincSq_radius_eq_top
  have hfp : HasFPowerSeriesOnBall sincSq p 0 ⊤ := by
    simpa [sincSq_def, FormalMultilinearSeries.ofScalarsSum, p, hrad] using
      p.hasFPowerSeriesOnBall (by simp [hrad])
  have hd : deriv sincSq 0 = p.coeff 1 := hfp.hasFPowerSeriesAt.deriv
  rw [hd]; simp [p, c]; norm_num

private lemma abs_deriv_sincSq_sq_le_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    2 * r * |deriv sincSq (r ^ 2)| ≤ 2 / r := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have h1 := congr_arg abs (deriv_sincSq_sq_of_pos hr_pos)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * r), abs_div, abs_of_pos (sq_pos_of_pos hr_pos)]
    at h1
  rw [h1]
  have hnum : |r * Real.cos r - Real.sin r| ≤ 2 * r := by
    calc
      |r * Real.cos r - Real.sin r| ≤ |r * Real.cos r| + |Real.sin r| := abs_sub _ _
      _ = r * |Real.cos r| + |Real.sin r| := by rw [abs_mul, abs_of_pos hr_pos]
      _ ≤ r * 1 + 1 := add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one r) hr_pos.le)
          (Real.abs_sin_le_one r)
      _ ≤ 2 * r := by linarith
  calc
    |r * Real.cos r - Real.sin r| / r ^ 2 ≤ (2 * r) / r ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg r)
    _ = 2 / r := by field_simp [hr_pos.ne']

private lemma abs_deriv2_sincSq_sq_le_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    4 * r ^ 2 * |deriv (deriv sincSq) (r ^ 2)| ≤ 7 / r := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr_ne : r ≠ 0 := hr_pos.ne'
  let ds : ℝ → ℝ := deriv sincSq
  have hds_cd : ContDiff ℝ ∞ ds := (contDiff_infty_iff_deriv.mp contDiff_sincSq).2
  have hd_lhs : HasDerivAt (fun s : ℝ ↦ 2 * s * ds (s ^ 2))
      (2 * ds (r ^ 2) + 4 * r ^ 2 * deriv ds (r ^ 2)) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 r := by simpa using (hasDerivAt_id r).const_mul 2
    have h2 : HasDerivAt (ds ∘ fun s : ℝ ↦ s ^ 2) (deriv ds (r ^ 2) * (2 * r)) r := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      exact HasDerivAt.comp (h₂ := ds) (h := fun s : ℝ ↦ s ^ 2) r
        ((hds_cd.differentiable (by simp)) (r ^ 2)).hasDerivAt hsq
    refine (h1.mul h2).congr_deriv ?_; dsimp only [Function.comp_def]; ring
  have hd_rhs : HasDerivAt (fun s : ℝ ↦ (s * Real.cos s - Real.sin s) / s ^ 2)
      ((-r ^ 2 * Real.sin r - 2 * r * Real.cos r + 2 * Real.sin r) / r ^ 3) r := by
    have hnum : HasDerivAt (fun s : ℝ ↦ s * Real.cos s - Real.sin s) (-r * Real.sin r) r := by
      refine (((hasDerivAt_id r).mul (Real.hasDerivAt_cos r)).sub
        (Real.hasDerivAt_sin r)).congr_deriv ?_; dsimp only [id]; ring
    have hden : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    refine (hnum.div hden (pow_ne_zero 2 hr_ne)).congr_deriv ?_; field_simp [hr_ne]; ring
  have heq : (fun s : ℝ ↦ 2 * s * ds (s ^ 2)) =ᶠ[𝓝 r]
      fun s : ℝ ↦ (s * Real.cos s - Real.sin s) / s ^ 2 := by
    filter_upwards [eventually_gt_nhds hr_pos] with s hs using deriv_sincSq_sq_of_pos hs
  have huniq := (hd_lhs.congr_of_eventuallyEq heq.symm).unique hd_rhs
  have h2ds : 2 * ds (r ^ 2) = (r * Real.cos r - Real.sin r) / r ^ 3 := by
    have := deriv_sincSq_sq_of_pos hr_pos; field_simp [hr_ne] at this ⊢; linarith
  have h4 : 4 * r ^ 2 * deriv ds (r ^ 2) =
      (-r ^ 2 * Real.sin r - 3 * r * Real.cos r + 3 * Real.sin r) / r ^ 3 := by
    rw [h2ds] at huniq; field_simp [hr_ne] at huniq ⊢; linarith
  have h1 := congr_arg abs h4
  rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * r ^ 2), abs_div,
    abs_of_pos (pow_pos hr_pos 3)] at h1
  rw [h1]
  have hnum_le : |-r ^ 2 * Real.sin r - 3 * r * Real.cos r + 3 * Real.sin r| ≤ 7 * r ^ 2 := by
    have htri : |-r ^ 2 * Real.sin r - 3 * r * Real.cos r + 3 * Real.sin r| ≤
        |-r ^ 2 * Real.sin r| + |3 * r * Real.cos r| + |3 * Real.sin r| := by
      linarith [abs_add_le (-r ^ 2 * Real.sin r - 3 * r * Real.cos r) (3 * Real.sin r),
        abs_sub (-r ^ 2 * Real.sin r) (3 * r * Real.cos r)]
    have b1 : |-r ^ 2 * Real.sin r| ≤ r ^ 2 := by
      rw [neg_mul, abs_neg, abs_mul, abs_of_pos (sq_pos_of_pos hr_pos)]
      exact mul_le_of_le_one_right (sq_nonneg r) (Real.abs_sin_le_one r)
    have b2 : |3 * r * Real.cos r| ≤ 3 * r ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * r)]
      calc
        3 * r * |Real.cos r| ≤ 3 * r * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one r) (by positivity)
        _ ≤ 3 * r ^ 2 := by nlinarith
    have b3 : |3 * Real.sin r| ≤ 3 * r ^ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc
        3 * |Real.sin r| ≤ 3 * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one r) (by norm_num)
        _ ≤ 3 * r ^ 2 := by nlinarith
    linarith
  calc
    |-r ^ 2 * Real.sin r - 3 * r * Real.cos r + 3 * Real.sin r| / r ^ 3
      ≤ (7 * r ^ 2) / r ^ 3 := div_le_div_of_nonneg_right hnum_le (pow_nonneg hr_pos.le 3)
    _ = 7 / r := by field_simp [hr_ne]

private lemma fderiv_ckPotential_coord (j : Fin 3) (x : Vec3) :
    fderiv ℝ ckPotential x (single j 1) = 2 * deriv sincSq (‖x‖ ^ 2) * x j := by
  have hd : HasFDerivAt ckPotential
      (deriv sincSq (‖x‖ ^ 2) • ((2 : ℕ) • innerSL ℝ x)) x :=
    (((contDiff_sincSq.differentiable (by simp)) _).hasDerivAt).comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [hd.fderiv]
  have hxj : ⟪x, single j (1 : ℝ)⟫ = x j := by simp [PiLp.inner_apply]
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, hxj, smul_eq_mul]; ring

private lemma fderiv2_ckPotential_coord (i j : Fin 3) (x : Vec3) :
    fderiv ℝ (fun y ↦ fderiv ℝ ckPotential y (single j 1)) x (single i 1) =
      4 * deriv (deriv sincSq) (‖x‖ ^ 2) * x i * x j +
        2 * deriv sincSq (‖x‖ ^ 2) * if i = j then 1 else 0 := by
  let ds : ℝ → ℝ := deriv sincSq
  have hds_cd : ContDiff ℝ ∞ ds := (contDiff_infty_iff_deriv.mp contDiff_sincSq).2
  have hfun : (fun y ↦ fderiv ℝ ckPotential y (single j 1)) =
      fun y ↦ (2 * ds (‖y‖ ^ 2)) * y j := funext (fderiv_ckPotential_coord j)
  have hd1 : HasFDerivAt (fun y : Vec3 ↦ 2 * ds (‖y‖ ^ 2))
      ((2 : ℝ) • (deriv ds (‖x‖ ^ 2) • ((2 : ℕ) • innerSL ℝ x))) x :=
    (((hds_cd.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul 2
  have hd2 : HasFDerivAt (fun y : Vec3 ↦ y j) (proj j : Vec3 →L[ℝ] ℝ) x :=
    (proj j : Vec3 →L[ℝ] ℝ).hasFDerivAt
  have hprod := (hd1.mul hd2).fderiv
  change fderiv ℝ (fun y ↦ (2 * ds (‖y‖ ^ 2)) * y j) x = _ at hprod
  rw [hfun, hprod]
  have hxi : ⟪x, single i (1 : ℝ)⟫ = x i := by simp [PiLp.inner_apply]
  have hpj : (proj j : Vec3 →L[ℝ] ℝ) (single i 1) = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp
  simp only [add_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, hxi, hpj,
    smul_eq_mul, ds]
  ring

private lemma abs_coord_le_norm_vec3 (v : Vec3) (k : Fin 3) : |v k| ≤ ‖v‖ := by
  have hsq : |v k| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs] using
      Finset.single_le_sum (f := fun i : Fin 3 ↦ |v i| ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have hs := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs

private lemma ckBase_coord_eq (x : Vec3) :
    ckBase x 0 = fderiv ℝ ckPotential x (single 1 1) +
        fderiv ℝ (fun z ↦ fderiv ℝ ckPotential z (single 2 1)) x (single 0 1) ∧
    ckBase x 1 = -fderiv ℝ ckPotential x (single 0 1) +
        fderiv ℝ (fun z ↦ fderiv ℝ ckPotential z (single 2 1)) x (single 1 1) ∧
    ckBase x 2 = fderiv ℝ (fun z ↦ fderiv ℝ ckPotential z (single 2 1)) x (single 2 1) +
        ckPotential x := by
  let A : Vec3 → Vec3 := fun y ↦ ckPotential y • single (2 : Fin 3) (1 : ℝ)
  have hA_cd : ContDiff ℝ ∞ A := contDiff_ckSeed
  have hdivA : spatialDiv A = fun y ↦ fderiv ℝ ckPotential y (single 2 1) := funext fun y ↦ by
    rw [spatialDiv_apply, Fin.sum_univ_three]
    have h0 : (fun z ↦ A z 0) = fun _ ↦ 0 := funext fun z ↦ by simp [A]
    have h1 : (fun z ↦ A z 1) = fun _ ↦ 0 := funext fun z ↦ by simp [A]
    have h2 : (fun z ↦ A z 2) = ckPotential := funext fun z ↦ by simp [A]
    rw [h0, h1, h2]; simp
  have hcurlA : vecCurl A x 0 = fderiv ℝ ckPotential x (single 1 1) ∧
      vecCurl A x 1 = -fderiv ℝ ckPotential x (single 0 1) ∧
      vecCurl A x 2 = 0 := by
    have h0 : (fun z ↦ A z 0) = fun _ ↦ 0 := funext fun z ↦ by simp [A]
    have h1 : (fun z ↦ A z 1) = fun _ ↦ 0 := funext fun z ↦ by simp [A]
    have h2 : (fun z ↦ A z 2) = ckPotential := funext fun z ↦ by simp [A]
    refine ⟨?_, ?_, ?_⟩ <;> rw [vecCurl_apply] <;>
      simp [curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two, h0, h1, h2]
  have hccA : vecCurl (vecCurl A) x = ∇ (spatialDiv A) x + A x := by
    have hid := laplacian_eq_gradient_spatialDiv_sub_vecCurl_vecCurl (hA_cd.of_le (by simp)) x
    let L : ℝ →L[ℝ] Vec3 :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (single (2 : Fin 3) (1 : ℝ))
    have hc := (contDiff_ckPotential.of_le (by simp) |>.contDiffAt (x := x)).laplacian_CLM_comp_left
      (l := L)
    have hcomp : ⇑L ∘ ckPotential = A := funext fun z ↦ by simp [L, A]
    have hlap : Δ A x = -A x := by
      rw [← hcomp, hc]; change L (Δ ckPotential x) = -A x
      rw [laplacian_ckPotential_eq_neg x]; simp [L, A]
    ext i
    have hi := congr_arg (fun v : Vec3 ↦ v i) hid
    have hl := congr_arg (fun v : Vec3 ↦ v i) hlap
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply] at hi hl ⊢; linarith
  have hA0 : A x 0 = 0 := by simp [A]
  have hA1 : A x 1 = 0 := by simp [A]
  have hA2 : A x 2 = ckPotential x := by simp [A]
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [ckBase_def, PiLp.add_apply, hccA, PiLp.add_apply, gradient_apply_eq_fderiv, hdivA]
  · rw [hcurlA.1, hA0, add_zero]
  · rw [hcurlA.2.1, hA1, add_zero]
  · rw [hcurlA.2.2, zero_add, hA2]

/-- Non-degeneracy of the Chandrasekhar–Kendall flow at the space-time origin:
$\omega_{\mathrm{CK}}(0, 0) \ne 0$. -/
theorem vorticity_ckVel_zero_ne_zero (ν : ℝ) : vorticity (ckVel ν) (0, 0) ≠ 0 := by
  rw [vorticity_ckVel_eq]
  simp only [mul_zero, Real.exp_zero, one_smul]
  intro h0
  have hc2 := congr_arg (fun v : Vec3 ↦ v 2) h0
  rw [(ckBase_coord_eq 0).2.2, PiLp.zero_apply, fderiv2_ckPotential_coord] at hc2
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, PiLp.zero_apply,
    mul_zero, zero_add, ite_true, mul_one, deriv_sincSq_zero, ckPotential_def, sincSq_zero] at hc2
  norm_num at hc2

private lemma norm_ckBase_le_of_one_le {x : Vec3} (hx : 1 ≤ ‖x‖) :
    ‖ckBase x‖ ≤ 30 / ‖x‖ := by
  have hr_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  have hr_ne : ‖x‖ ≠ 0 := hr_pos.ne'
  have h1_pos : 0 < 1 / ‖x‖ := div_pos one_pos hr_pos
  have hck_le : |ckPotential x| ≤ 1 / ‖x‖ := by
    rw [ckPotential_apply, Real.sinc_of_ne_zero hr_ne, abs_div, abs_of_pos hr_pos]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one ‖x‖) hr_pos.le
  have hd1_le : ∀ j : Fin 3, |fderiv ℝ ckPotential x (single j 1)| ≤ 2 / ‖x‖ := fun j ↦ by
    rw [fderiv_ckPotential_coord, mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_mul]
    calc
      2 * (|deriv sincSq (‖x‖ ^ 2)| * |x j|)
        ≤ 2 * (|deriv sincSq (‖x‖ ^ 2)| * ‖x‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (abs_coord_le_norm_vec3 x j) (abs_nonneg _)) (by norm_num)
      _ = 2 * ‖x‖ * |deriv sincSq (‖x‖ ^ 2)| := by ring
      _ ≤ 2 / ‖x‖ := abs_deriv_sincSq_sq_le_of_one_le hx
  have hd2_le : ∀ i j : Fin 3,
      |fderiv ℝ (fun y ↦ fderiv ℝ ckPotential y (single j 1)) x (single i 1)| ≤ 9 / ‖x‖ :=
    fun i j ↦ by
      rw [fderiv2_ckPotential_coord]
      refine (abs_add_le _ _).trans ?_
      have t1 : |4 * deriv (deriv sincSq) (‖x‖ ^ 2) * x i * x j| ≤ 7 / ‖x‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have hi := abs_coord_le_norm_vec3 x i
        have hj := abs_coord_le_norm_vec3 x j
        calc
          4 * |deriv (deriv sincSq) (‖x‖ ^ 2)| * |x i| * |x j|
            ≤ 4 * |deriv (deriv sincSq) (‖x‖ ^ 2)| * ‖x‖ * ‖x‖ := by gcongr
          _ = 4 * ‖x‖ ^ 2 * |deriv (deriv sincSq) (‖x‖ ^ 2)| := by ring
          _ ≤ 7 / ‖x‖ := abs_deriv2_sincSq_sq_le_of_one_le hx
      have t2 : |2 * deriv sincSq (‖x‖ ^ 2) * if i = j then 1 else 0| ≤ 2 / ‖x‖ := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hite : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        calc
          2 * |deriv sincSq (‖x‖ ^ 2)| * |(if i = j then (1 : ℝ) else 0)|
            ≤ 2 * |deriv sincSq (‖x‖ ^ 2)| * 1 := by gcongr
          _ ≤ 2 * ‖x‖ * |deriv sincSq (‖x‖ ^ 2)| := by
              nlinarith [abs_nonneg (deriv sincSq (‖x‖ ^ 2))]
          _ ≤ 2 / ‖x‖ := abs_deriv_sincSq_sq_le_of_one_le hx
      calc
        |4 * deriv (deriv sincSq) (‖x‖ ^ 2) * x i * x j| +
            |2 * deriv sincSq (‖x‖ ^ 2) * if i = j then 1 else 0|
          ≤ 7 / ‖x‖ + 2 / ‖x‖ := add_le_add t1 t2
        _ = 9 / ‖x‖ := by ring
  obtain ⟨h0, h1, h2⟩ := ckBase_coord_eq x
  have c0 : |ckBase x 0| ≤ 12 / ‖x‖ := by
    rw [h0]
    calc
      |fderiv ℝ ckPotential x (single 1 1) +
          fderiv ℝ (fun z ↦ fderiv ℝ ckPotential z (single 2 1)) x (single 0 1)|
        ≤ 2 / ‖x‖ + 9 / ‖x‖ := (abs_add_le _ _).trans (add_le_add (hd1_le 1) (hd2_le 0 2))
      _ = 11 * (1 / ‖x‖) := by ring
      _ ≤ 12 * (1 / ‖x‖) := by linarith
      _ = 12 / ‖x‖ := by ring
  have c1 : |ckBase x 1| ≤ 12 / ‖x‖ := by
    rw [h1]
    calc
      |-fderiv ℝ ckPotential x (single 0 1) +
          fderiv ℝ (fun z ↦ fderiv ℝ ckPotential z (single 2 1)) x (single 1 1)|
        ≤ |-fderiv ℝ ckPotential x (single 0 1)| +
            |fderiv ℝ (fun z ↦ fderiv ℝ ckPotential z (single 2 1)) x (single 1 1)| :=
          abs_add_le _ _
      _ ≤ 2 / ‖x‖ + 9 / ‖x‖ := by rw [abs_neg]; exact add_le_add (hd1_le 0) (hd2_le 1 2)
      _ = 11 * (1 / ‖x‖) := by ring
      _ ≤ 12 * (1 / ‖x‖) := by linarith
      _ = 12 / ‖x‖ := by ring
  have c2 : |ckBase x 2| ≤ 12 / ‖x‖ := by
    rw [h2]
    calc
      |fderiv ℝ (fun z ↦ fderiv ℝ ckPotential z (single 2 1)) x (single 2 1) + ckPotential x|
        ≤ 9 / ‖x‖ + 1 / ‖x‖ := (abs_add_le _ _).trans (add_le_add (hd2_le 2 2) hck_le)
      _ = 10 * (1 / ‖x‖) := by ring
      _ ≤ 12 * (1 / ‖x‖) := by linarith
      _ = 12 / ‖x‖ := by ring
  have hsq : ‖ckBase x‖ ^ 2 ≤ (30 / ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    have s0 := pow_le_pow_left₀ (abs_nonneg _) c0 2
    have s1 := pow_le_pow_left₀ (abs_nonneg _) c1 2
    have s2 := pow_le_pow_left₀ (abs_nonneg _) c2 2
    have h432 : 3 * (12 / ‖x‖) ^ 2 ≤ (30 / ‖x‖) ^ 2 := by
      have : (0 : ℝ) ≤ 1 / ‖x‖ ^ 2 := by positivity
      ring_nf; nlinarith
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

private lemma exp_neg_mul_le_max_on_Icc (ν t₀ t₁ : ℝ) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    Real.exp (-ν * t) ≤ max (Real.exp (-ν * t₀)) (Real.exp (-ν * t₁)) := by
  rcases le_or_gt 0 (-ν) with hν | hν
  · exact le_max_of_le_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hν))
  · exact le_max_of_le_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.1 hν.le))

/-- Uniform spatial decay of the Chandrasekhar–Kendall vorticity magnitude on every compact slab
$[t_0, t_1]$. -/
theorem hasUniformVorticityDecayOn_ckVel (ν t₀ t₁ : ℝ) :
    HasUniformVorticityDecayOn t₀ t₁ (ckVel ν) := by
  rw [hasUniformVorticityDecayOn_iff]
  intro ε hε
  let Mt : ℝ := max (Real.exp (-ν * t₀)) (Real.exp (-ν * t₁))
  have hMt_pos : 0 < Mt := lt_max_of_lt_left (Real.exp_pos _)
  let R : ℝ := max 1 (30 * Mt / ε)
  refine ⟨R, lt_max_of_lt_left zero_lt_one, fun x hx t ht ↦ ?_⟩
  have hx1 : 1 ≤ ‖x‖ := (le_max_left 1 _).trans hx
  have hvort : vorticityMag (ckVel ν) (x, t) = Real.exp (-ν * t) * ‖ckBase x‖ := by
    rw [vorticityMag_def, vorticity_ckVel_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hvort]
  calc
    Real.exp (-ν * t) * ‖ckBase x‖
      ≤ Mt * (30 / ‖x‖) := mul_le_mul (exp_neg_mul_le_max_on_Icc ν t₀ t₁ ht)
          (norm_ckBase_le_of_one_le hx1) (norm_nonneg _) hMt_pos.le
    _ = 30 * Mt / ‖x‖ := by ring
    _ ≤ 30 * Mt / R := div_le_div_of_nonneg_left (by positivity) (lt_max_of_lt_left zero_lt_one) hx
    _ ≤ ε := by
        rw [div_le_iff₀ (lt_max_of_lt_left zero_lt_one)]
        calc
          30 * Mt = (30 * Mt / ε) * ε := by field_simp [hε.ne']
          _ ≤ R * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le
          _ = ε * R := mul_comm _ _

/-- Spatial $L^p(\mathbb{R}^3)$ integrability of $\|\omega_{\mathrm{CK}}(\cdot, t)\|^p$ for every
$p > 3$ and every $t \in \mathbb{R}$. -/
theorem integrable_vorticityMag_rpow_ckVel (ν t : ℝ) {p : ℝ} (hp : 3 < p) :
    Integrable (fun x : Vec3 ↦ vorticityMag (ckVel ν) (x, t) ^ p) volume := by
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Vec3) 1).exists_bound_of_continuousOn
    contDiff_ckBase.continuous.continuousOn
  let C : ℝ := max 60 (2 * |M0|)
  have hC_pos : 0 < C := lt_max_of_lt_left (by norm_num)
  have hC : ∀ x : Vec3, ‖ckBase x‖ ≤ C * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) := fun x ↦ by
    by_cases hx : 1 ≤ ‖x‖
    · have hr_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
      have hinv : 1 / ‖x‖ ≤ 2 * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
        have h1 : 1 + ‖x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by nlinarith
        have h2 : ((1 : ℝ) + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) ≤ 2 * ‖x‖ := by
          calc
            ((1 : ℝ) + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) ≤ ((2 * ‖x‖) ^ 2) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h1 (by norm_num)
            _ = 2 * ‖x‖ := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
        rw [Real.rpow_neg (by positivity), ← one_div]
        calc
          1 / ‖x‖ = 2 / (2 * ‖x‖) := by field_simp [hr_pos.ne']
          _ ≤ 2 / ((1 : ℝ) + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
          _ = 2 * (1 / ((1 : ℝ) + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) := by ring
      have hC60 : (60 : ℝ) ≤ C := le_max_left _ _
      calc
        ‖ckBase x‖ ≤ 30 * (1 / ‖x‖) := by
            simpa [div_eq_mul_inv] using norm_ckBase_le_of_one_le hx
        _ ≤ 30 * (2 * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ ≤ C * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
            have : (0 : ℝ) ≤ ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by positivity
            nlinarith
    · have hx_lt : ‖x‖ < 1 := lt_of_not_ge hx
      have hmem : x ∈ closedBall (0 : Vec3) 1 := by simp [hx_lt.le]
      have h1_le : (1 : ℝ) / 2 ≤ ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
        have hrp : ((1 : ℝ) + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) ≤ 2 := by
          calc
            ((1 : ℝ) + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) ≤ ((2 : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg x]) (by norm_num)
            _ = 2 := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
        rw [Real.rpow_neg (by positivity)]
        simpa [one_div] using inv_anti₀ (by positivity) hrp
      have hb0 : ‖ckBase x‖ ≤ |M0| := (hM0 x hmem).trans (le_abs_self M0)
      have hCM : 2 * |M0| ≤ C := le_max_right _ _
      calc
        ‖ckBase x‖ ≤ |M0| := hb0
        _ = (2 * |M0|) * (1 / 2) := by ring
        _ ≤ C * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul hCM h1_le (by norm_num) hC_pos.le
  have hfin : (Module.finrank ℝ Vec3 : ℝ) < p := by
    rw [finrank_euclideanSpace_fin]; exact_mod_cast hp
  have hint_base : Integrable (fun x : Vec3 ↦ ((1 : ℝ) + ‖x‖ ^ 2) ^ (-p / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq hfin
  have hp_pos : 0 < p := by linarith
  let K : ℝ := (Real.exp (-ν * t) * C) ^ p
  refine (hint_base.const_mul K).mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · have hv : (fun x : Vec3 ↦ vorticityMag (ckVel ν) (x, t) ^ p) =
        fun x ↦ (Real.exp (-ν * t) * ‖ckBase x‖) ^ p := funext fun x ↦ by
      rw [vorticityMag_def, vorticity_ckVel_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hv]
    exact ((continuous_const.mul contDiff_ckBase.continuous.norm).rpow_const
      fun _ ↦ Or.inr hp_pos.le).aestronglyMeasurable
  · have hv : vorticityMag (ckVel ν) (x, t) = Real.exp (-ν * t) * ‖ckBase x‖ := by
      rw [vorticityMag_def, vorticity_ckVel_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by rw [vorticityMag_def]; positivity) p), hv]
    calc
      (Real.exp (-ν * t) * ‖ckBase x‖) ^ p
        ≤ (Real.exp (-ν * t) * (C * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)))) ^ p :=
          Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_left (hC x) (Real.exp_pos _).le) hp_pos.le
      _ = K * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-p / 2) := by
          dsimp [K]
          rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by positivity)]
          congr 2; ring

/-- Space-time superlevel slab integrability of the vortex-stretching density $\alpha f$ for the
Chandrasekhar–Kendall flow above every positive threshold $a > 0$. -/
theorem integrableOn_stretching_ckVel (ν t₀ t₁ : ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun z : Spacetime3 ↦ stretchingRate (ckVel ν) z * vorticityMag (ckVel ν) z)
      (superlevelSlab (ckVel ν) t₀ t₁ a) volume := by
  by_cases ht_empty : t₁ < t₀
  · have hemp : superlevelSlab (ckVel ν) t₀ t₁ a = ∅ := by
      ext z
      simp only [mem_superlevelSlab_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro h; linarith
    rw [hemp]; exact integrableOn_empty
  have ht_le : t₀ ≤ t₁ := le_of_not_gt ht_empty
  let Mt : ℝ := max (Real.exp (-ν * t₀)) (Real.exp (-ν * t₁))
  have hMt_pos : 0 < Mt := lt_max_of_lt_left (Real.exp_pos _)
  let R : ℝ := max 1 (30 * Mt / a)
  let B : Set Spacetime3 := closedBall (0 : Vec3) R ×ˢ Icc t₀ t₁
  have hsub : superlevelSlab (ckVel ν) t₀ t₁ a ⊆ B := by
    intro z ⟨hzt, hza⟩
    refine ⟨?_, hzt⟩
    rw [mem_closedBall_zero_iff]
    by_contra hxR
    have hx_gt : R < ‖z.1‖ := lt_of_not_ge hxR
    have hx1 : 1 ≤ ‖z.1‖ := (le_max_left 1 _).trans hx_gt.le
    have hvort : vorticityMag (ckVel ν) z = Real.exp (-ν * z.2) * ‖ckBase z.1‖ := by
      rw [vorticityMag_def, vorticity_ckVel_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hle : vorticityMag (ckVel ν) z ≤ a := by
      calc
        vorticityMag (ckVel ν) z = Real.exp (-ν * z.2) * ‖ckBase z.1‖ := hvort
        _ ≤ Mt * (30 / ‖z.1‖) := mul_le_mul (exp_neg_mul_le_max_on_Icc ν t₀ t₁ hzt)
            (norm_ckBase_le_of_one_le hx1) (norm_nonneg _) hMt_pos.le
        _ = 30 * Mt / ‖z.1‖ := by ring
        _ ≤ 30 * Mt / R := div_le_div_of_nonneg_left (by positivity)
            (lt_max_of_lt_left zero_lt_one) hx_gt.le
        _ ≤ a := by
            rw [div_le_iff₀ (lt_max_of_lt_left zero_lt_one)]
            calc
              30 * Mt = (30 * Mt / a) * a := by field_simp [ha.ne']
              _ ≤ R * a := mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le
              _ = a * R := mul_comm _ _
    linarith
  have hvg_cont : ∀ i j : Fin 3, Continuous (fun z ↦ spatialVelGrad (ckVel ν) z i j) :=
    fun i j ↦ by
      have hv : (fun z : Spacetime3 ↦ spatialVelGrad (ckVel ν) z i j) =
          fun z ↦ Real.exp (-ν * z.2) * spatialGradVec ckBase z.1 i j := funext fun z ↦ by
        rw [spatialVelGrad_apply, spatialGradVec_apply, gradient_apply_eq_fderiv,
          gradient_apply_eq_fderiv]
        have hd : DifferentiableAt ℝ (fun y ↦ ckBase y i) z.1 :=
          (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_ckBase).differentiable (by simp)) z.1
        change fderiv ℝ (fun y ↦ Real.exp (-ν * z.2) * ckBase y i) z.1 (single j 1) = _
        rw [fderiv_const_mul hd, smul_apply, smul_eq_mul]
      rw [hv]
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
        (((proj j : Vec3 →L[ℝ] ℝ).continuous.comp
          (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_ckBase).gradient_right
            (m := ∞) (by simp)).continuous).comp continuous_fst)
  have hst_cont : ∀ i j : Fin 3, Continuous (fun z ↦ strainTensor (ckVel ν) z i j) :=
    fun i j ↦ continuous_const.mul ((hvg_cont i j).add (hvg_cont j i))
  have hmeas_fn : Measurable
      (fun z : Spacetime3 ↦ stretchingRate (ckVel ν) z * vorticityMag (ckVel ν) z) := by
    have hv_meas : Measurable (vorticity (ckVel ν)) := by
      have hv : vorticity (ckVel ν) = fun z : Spacetime3 ↦ Real.exp (-ν * z.2) • ckBase z.1 :=
        funext (vorticity_ckVel_eq ν)
      rw [hv]
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).smul
        (contDiff_ckBase.continuous.comp continuous_fst)).measurable
    have hmag_meas : Measurable (vorticityMag (ckVel ν)) := hv_meas.norm
    have hdir_meas : ∀ i : Fin 3, Measurable (fun z ↦ vorticityDir (ckVel ν) z i) := fun i ↦ by
      simp_rw [vorticityDir_apply]
      exact hmag_meas.inv.mul ((proj i : Vec3 →L[ℝ] ℝ).measurable.comp hv_meas)
    have hsr_meas : Measurable (stretchingRate (ckVel ν)) :=
      Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        ((hdir_meas i).mul (hst_cont i j).measurable).mul (hdir_meas j)
    exact hsr_meas.mul hmag_meas
  let G : Spacetime3 → ℝ := fun z ↦
    (∑ i : Fin 3, ∑ j : Fin 3, |strainTensor (ckVel ν) z i j|) * vorticityMag (ckVel ν) z
  have hG_cont : Continuous G := by
    have hv_cont : Continuous (vorticityMag (ckVel ν)) := by
      have hv : vorticityMag (ckVel ν) = fun z : Spacetime3 ↦ Real.exp (-ν * z.2) * ‖ckBase z.1‖ :=
        funext fun z ↦ by
          rw [vorticityMag_def, vorticity_ckVel_eq, norm_smul,
            Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [hv]
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
        (contDiff_ckBase.continuous.comp continuous_fst).norm
    have hsum_cont : Continuous
        (fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, |strainTensor (ckVel ν) z i j|) := by
      simp_rw [Fin.sum_univ_three]
      fun_prop
    exact hsum_cont.mul hv_cont
  have hB_compact : IsCompact B := (isCompact_closedBall 0 R).prod isCompact_Icc
  have hG_int : IntegrableOn G B volume := hG_cont.continuousOn.integrableOn_compact hB_compact
  have hIntB : IntegrableOn
      (fun z : Spacetime3 ↦ stretchingRate (ckVel ν) z * vorticityMag (ckVel ν) z) B volume := by
    refine hG_int.mono' hmeas_fn.aestronglyMeasurable ?_
    refine (ae_restrict_iff' hB_compact.isClosed.measurableSet).mpr
      (Filter.Eventually.of_forall fun z _ ↦ ?_)
    have hdir_le1 : ∀ k : Fin 3, |vorticityDir (ckVel ν) z k| ≤ 1 := fun k ↦ by
      by_cases h0 : vorticityMag (ckVel ν) z = 0
      · rw [vorticityDir_apply, h0, inv_zero, zero_mul, abs_zero]
        exact zero_le_one
      · have hpos : 0 ≤ (vorticityMag (ckVel ν) z)⁻¹ :=
          inv_nonneg.mpr (by rw [vorticityMag_def]; positivity)
        have hunit : ‖vorticityDir (ckVel ν) z‖ = 1 := by
          rw [vorticityDir_def, norm_smul, Real.norm_of_nonneg hpos, ← vorticityMag_def,
            inv_mul_cancel₀ h0]
        exact (abs_coord_le_norm_vec3 _ k).trans_eq hunit
    have hsr_le : |stretchingRate (ckVel ν) z| ≤
        ∑ i : Fin 3, ∑ j : Fin 3, |strainTensor (ckVel ν) z i j| := by
      rw [stretchingRate_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_mul]
      have h12 : |vorticityDir (ckVel ν) z i| * |strainTensor (ckVel ν) z i j| ≤
          1 * |strainTensor (ckVel ν) z i j| :=
        mul_le_mul_of_nonneg_right (hdir_le1 i) (abs_nonneg _)
      calc
        |vorticityDir (ckVel ν) z i| * |strainTensor (ckVel ν) z i j| *
            |vorticityDir (ckVel ν) z j|
          ≤ (1 * |strainTensor (ckVel ν) z i j|) * 1 :=
            mul_le_mul h12 (hdir_le1 j) (abs_nonneg _) (by positivity)
        _ = |strainTensor (ckVel ν) z i j| := by ring
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by rw [vorticityMag_def]; positivity : 0 ≤ vorticityMag (ckVel ν) z)]
    exact mul_le_mul_of_nonneg_right hsr_le (by rw [vorticityMag_def]; positivity)
  exact hIntB.mono_set hsub

end Papers.arxiv_2605_01873
