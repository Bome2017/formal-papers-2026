/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Distribution
   solutions of a static dispersion Schrödinger equation", arXiv:2607.05919,
   https://arxiv.org/abs/2607.05919. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_05919/README.md.
-/

public import Papers.arxiv_2607_05919.RegularityIntegrability
public import Papers.arxiv_2607_05919.AllenCahn
public import Papers.arxiv_2607_05919.SuperSolutions
public import Papers.arxiv_2607_05919.CoulombKernel
public import Papers.arxiv_2607_05919.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Differentiability, Radial Symmetry, and Fast Decay for `arXiv:2607.05919`

This module formalizes Sections 4.2–4.4 (`20236.tex:1347-1815`) and Theorem `\ref{th11}`
(`20236.tex:374-389`) of Tiantian Zhou and Yutian Lei, *"Distribution solutions of a static
dispersion Schrödinger equation"* (`arXiv:2607.05919`):

- `th6_1`: Theorem `\ref{th6.1}` (`20236.tex:1347-1489`), global Fréchet differentiability of
  positive solutions $u \in L^{3(q-1)/2}(\mathbb{R}^3)$ of `\eqref{A1}`.
- `halfSpace`, `reflectPlane`, `lem_moving_plane_dir`, `lem_moving_plane`: Lemma `\ref{lem}`
  (`20236.tex:1509-1552`), the moving-plane reflection integral identity for `\eqref{A1}`.
- `th11_ii`: Theorem `\ref{th11}`(ii) (`20236.tex:381-382, 1556-1693`), radial symmetry and
  monotone radial decrease about some center $x_0 \in \mathbb{R}^3$ via the method of moving
  planes in integral form.
- `th11_iii`: Theorem `\ref{th11}`(iii) (`20236.tex:384-389, 1696-1815`), sharp two-sided
  asymptotic decay $C^{-1} \mathcal{K}_a(x) \le u(x) \le C \mathcal{K}_a(x)$ for large $\|x\|$.
- `th11`: combined statement of Theorem `\ref{th11}`(i)–(iii) (`20236.tex:374-389`).
- `isIntegralSol_rescaled`: rescaling of pointwise scaled solutions $u = c \mathcal{K}_a * u^q$
  to unscaled solutions (`20236.tex:399-405`).

All results are proved under standard Lean axioms.

## Source correspondence

- Theorem `\ref{th6.1}` (`20236.tex:1347-1489`): `th6_1`.
- Lemma `\ref{lem}` (`20236.tex:1509-1552`): `halfSpace`, `reflectPlane`, `lem_moving_plane_dir`,
  `lem_moving_plane`.
- Theorem `\ref{th11}`(ii) (`20236.tex:381-382, 1556-1693`): `th11_ii`.
- Theorem `\ref{th11}`(iii) (`20236.tex:384-389, 1696-1815`): `th11_iii`.
- Theorem `\ref{th11}` (`20236.tex:374-389`): `th11`.
- Remark on scaled solutions (`20236.tex:399-405`): `isIntegralSol_rescaled`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05919

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Differentiability -/

/-- Every positive solution of the modified Coulomb integral equation belonging to
$L^{3(q-1)/2}(\mathbb{R}^3)$ is everywhere Fréchet differentiable on $\mathbb{R}^3$. -/
theorem th6_1 {a q : ℝ} (ha : 0 < a) (_hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsIntegralSol a q u)
    (_hu_mem : MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume) :
    Differentiable ℝ u := by
  intro x
  have hg := coulomb_hasGradientAt (cStar := 1) ha
    (fun y ↦ Real.rpow_nonneg (hsol.pos y).le q) hsol.integrable x
  have hfun : (fun z : EuclideanSpace ℝ (Fin 3) ↦
      (1 : ℝ) * ∫ y, coulombKernel a (z - y) * (u y) ^ q) = u := by
    funext z; rw [one_mul, ← hsol.eq z]
  rw [hfun] at hg
  exact hg.hasFDerivAt.differentiableAt

/-! ### Hyperplane Reflections and Moving-Plane Integral Identity -/

/-- Open half-space $\{x \in \mathbb{R}^3 : \langle x, e \rangle > \lambda\}$ determined by a
direction vector $e$ and threshold $\lambda \in \mathbb{R}$. -/
def halfSpace (e : EuclideanSpace ℝ (Fin 3)) (lam : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | lam < ⟪x, e⟫_ℝ}

theorem halfSpace_def (e : EuclideanSpace ℝ (Fin 3)) (lam : ℝ) :
    halfSpace e lam = {x | lam < ⟪x, e⟫_ℝ} := by rw [halfSpace]

@[simp]
theorem mem_halfSpace_iff (e : EuclideanSpace ℝ (Fin 3)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ halfSpace e lam ↔ lam < ⟪x, e⟫_ℝ := by rw [halfSpace_def]; exact Iff.rfl

/-- Orthogonal reflection across the affine hyperplane
$\{x \in \mathbb{R}^3 : \langle x, e \rangle = \lambda\}$ for a unit direction vector $e$. -/
def reflectPlane (e : EuclideanSpace ℝ (Fin 3)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x + (2 * (lam - ⟪x, e⟫_ℝ)) • e

theorem reflectPlane_def (e : EuclideanSpace ℝ (Fin 3)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    reflectPlane e lam x = x + (2 * (lam - ⟪x, e⟫_ℝ)) • e := by rw [reflectPlane]

/-- Inner product of a reflected point with the unit normal vector $e$. -/
theorem inner_reflectPlane {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪reflectPlane e lam x, e⟫_ℝ = 2 * lam - ⟪x, e⟫_ℝ := by
  rw [reflectPlane_def, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
  ring

/-- Reflection across a hyperplane with unit normal $e$ is an involution. -/
theorem reflectPlane_involutive {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    reflectPlane e lam (reflectPlane e lam x) = x := by
  rw [reflectPlane_def, inner_reflectPlane he, reflectPlane_def, add_assoc, ← add_smul]
  have hc : 2 * (lam - ⟪x, e⟫_ℝ) + 2 * (lam - (2 * lam - ⟪x, e⟫_ℝ)) = 0 := by ring
  rw [hc, zero_smul, add_zero]

private def reflectLinMap (e : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := v - (2 * ⟪v, e⟫_ℝ) • e
  map_add' v w := by rw [inner_add_left, mul_add, add_smul]; abel
  map_smul' c v := by
    simp only [RingHom.id_apply, real_inner_smul_left, smul_sub, smul_smul]; congr 2; ring

private lemma reflectLinMap_norm {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1)
    (v : EuclideanSpace ℝ (Fin 3)) : ‖reflectLinMap e v‖ = ‖v‖ := by
  have hsq : ‖reflectLinMap e v‖ ^ 2 = ‖v‖ ^ 2 := by
    change ‖v - (2 * ⟪v, e⟫_ℝ) • e‖ ^ 2 = ‖v‖ ^ 2
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, he, mul_one,
      sq_abs]
    ring
  nlinarith [norm_nonneg (reflectLinMap e v), norm_nonneg v]

private def reflectLinIso {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv := LinearEquiv.ofInvolutive (reflectLinMap e) fun v ↦ by
    change (v - (2 * ⟪v, e⟫_ℝ) • e) - (2 * ⟪v - (2 * ⟪v, e⟫_ℝ) • e, e⟫_ℝ) • e = v
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, sub_sub, ← add_smul]
    have hc : 2 * ⟪v, e⟫_ℝ + 2 * (⟪v, e⟫_ℝ - 2 * ⟪v, e⟫_ℝ * 1 ^ 2) = 0 := by ring
    rw [hc, zero_smul, sub_zero]
  norm_map' := reflectLinMap_norm he

private lemma reflectPlane_eq_linIso_add {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    reflectPlane e lam x = reflectLinIso he x + (2 * lam) • e := by
  rw [reflectPlane_def]
  change x + (2 * (lam - ⟪x, e⟫_ℝ)) • e = (x - (2 * ⟪x, e⟫_ℝ) • e) + (2 * lam) • e
  rw [mul_sub, sub_smul]; abel

/-- Hyperplane reflection is an isometry. -/
theorem norm_reflectPlane_sub_reflectPlane {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) (lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖reflectPlane e lam x - reflectPlane e lam y‖ = ‖x - y‖ := by
  rw [reflectPlane_eq_linIso_add he, reflectPlane_eq_linIso_add he, add_sub_add_right_eq_sub,
    ← map_sub, LinearIsometryEquiv.norm_map]

/-- Distance symmetry for reflection across a hyperplane: $\|x - y^\lambda\| = \|x^\lambda - y\|$.
-/
theorem norm_sub_reflectPlane {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) (lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖x - reflectPlane e lam y‖ = ‖reflectPlane e lam x - y‖ := by
  calc ‖x - reflectPlane e lam y‖
      = ‖reflectPlane e lam x - reflectPlane e lam (reflectPlane e lam y)‖ :=
        (norm_reflectPlane_sub_reflectPlane he lam x (reflectPlane e lam y)).symm
    _ = ‖reflectPlane e lam x - y‖ := by rw [reflectPlane_involutive he]

/-- Hyperplane reflection preserves Lebesgue measure on $\mathbb{R}^3$. -/
theorem measurePreserving_reflectPlane {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) (lam : ℝ) :
    MeasurePreserving (reflectPlane e lam) volume volume := by
  have hfun : reflectPlane e lam =
      (fun v ↦ v + (2 * lam) • e) ∘ (reflectLinIso he : _ → _) :=
    funext (reflectPlane_eq_linIso_add he lam)
  rw [hfun]
  exact (measurePreserving_add_right volume ((2 * lam) • e)).comp
    (reflectLinIso he).measurePreserving

/-- Points in the same open half-space are strictly closer to each other than to each other's
reflections across the bounding hyperplane. -/
theorem norm_sub_lt_norm_reflectPlane_sub {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) (lam : ℝ)
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ halfSpace e lam) (hy : y ∈ halfSpace e lam) :
    ‖x - y‖ < ‖reflectPlane e lam x - y‖ := by
  have hx' : 0 < ⟪x, e⟫_ℝ - lam := sub_pos.mpr hx
  have hy' : 0 < ⟪y, e⟫_ℝ - lam := sub_pos.mpr hy
  have hdiff : reflectPlane e lam x - y = (x - y) - (2 * (⟪x, e⟫_ℝ - lam)) • e := by
    rw [reflectPlane_def]
    have hneg : 2 * (lam - ⟪x, e⟫_ℝ) = -(2 * (⟪x, e⟫_ℝ - lam)) := by ring
    rw [hneg, neg_smul]; abel
  have hsq : ‖x - y‖ ^ 2 < ‖reflectPlane e lam x - y‖ ^ 2 := by
    have hrhs : ‖(x - y) - (2 * (⟪x, e⟫_ℝ - lam)) • e‖ ^ 2 =
        ‖x - y‖ ^ 2 + 4 * (⟪x, e⟫_ℝ - lam) * (⟪y, e⟫_ℝ - lam) := by
      rw [norm_sub_sq_real, real_inner_smul_right, inner_sub_left, norm_smul,
        Real.norm_eq_abs, he, mul_one, sq_abs]
      ring
    rw [hdiff, hrhs]
    linarith [mul_pos hx' hy']
  nlinarith [norm_nonneg (x - y), norm_nonneg (reflectPlane e lam x - y)]

/-- Strict radial decrease of the modified Coulomb kernel $\mathcal{K}_a$ as a function of the
Euclidean norm. -/
theorem coulombKernel_strictAnti_norm {a : ℝ} (ha : 0 < a)
    {z₁ z₂ : EuclideanSpace ℝ (Fin 3)} (h : ‖z₁‖ < ‖z₂‖) :
    coulombKernel a z₂ < coulombKernel a z₁ :=
  coulombKernel_lt_coulombKernel_of_norm_lt ha h

private lemma continuous_reflectPlane (e : EuclideanSpace ℝ (Fin 3)) (lam : ℝ) :
    Continuous (reflectPlane e lam) := by
  have h : reflectPlane e lam = fun x ↦ x + (2 * (lam - ⟪x, e⟫_ℝ)) • e :=
    funext (reflectPlane_def e lam)
  rw [h]
  fun_prop

private lemma measurableEmbedding_reflectPlane {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1)
    (lam : ℝ) : MeasurableEmbedding (reflectPlane e lam) :=
  ({ toFun := reflectPlane e lam
     invFun := reflectPlane e lam
     left_inv := reflectPlane_involutive he lam
     right_inv := reflectPlane_involutive he lam
     continuous_toFun := continuous_reflectPlane e lam
     continuous_invFun := continuous_reflectPlane e lam } :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)).measurableEmbedding

private lemma volume_hyperplane_eq_zero {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) (lam : ℝ) :
    volume {y : EuclideanSpace ℝ (Fin 3) | ⟪y, e⟫_ℝ = lam} = 0 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := LinearMap.ker (innerSL ℝ e).toLinearMap
  have hK_ne : K ≠ ⊤ := by
    intro htop
    have heK : e ∈ K := by rw [htop]; trivial
    have h0 : ⟪e, e⟫_ℝ = 0 := heK
    rw [real_inner_self_eq_norm_sq, he] at h0
    norm_num at h0
  have hpre : {y : EuclideanSpace ℝ (Fin 3) | ⟪y, e⟫_ℝ = lam} =
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ y - lam • e) ⁻¹'
        (K : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext y
    change ⟪y, e⟫_ℝ = lam ↔ ⟪e, y - lam • e⟫_ℝ = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
      one_pow, mul_one, real_inner_comm, sub_eq_zero]
  rw [hpre, (measurePreserving_sub_right volume (lam • e)).measure_preimage
    K.isClosed_of_finiteDimensional.measurableSet.nullMeasurableSet]
  exact Measure.addHaar_submodule volume K hK_ne

private lemma integrable_coulombKernel_reflect {a q : ℝ} {e : EuclideanSpace ℝ (Fin 3)}
    (he : ‖e‖ = 1) (lam : ℝ) {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsIntegralSol a q u)
    (z : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun y ↦ coulombKernel a (z - y) * (u (reflectPlane e lam y)) ^ q) volume := by
  have h1 := ((measurePreserving_reflectPlane he lam).integrable_comp_emb
    (measurableEmbedding_reflectPlane he lam)).mpr (hsol.integrable (reflectPlane e lam z))
  refine h1.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [Function.comp_apply, coulombKernel_def, norm_sub_reflectPlane he,
    reflectPlane_involutive he]

/-- Moving-plane integral identity in an arbitrary unit direction $e \in \mathbb{R}^3$. -/
theorem lem_moving_plane_dir {a q : ℝ} {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) (lam : ℝ)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsIntegralSol a q u)
    (x : EuclideanSpace ℝ (Fin 3)) :
    u x - u (reflectPlane e lam x) =
      ∫ y in halfSpace e lam,
        (coulombKernel a (x - y) - coulombKernel a (reflectPlane e lam x - y)) *
          ((u y) ^ q - (u (reflectPlane e lam y)) ^ q) := by
  have hH_meas : MeasurableSet (halfSpace e lam) :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hmp := measurePreserving_reflectPlane he lam
  have hemb := measurableEmbedding_reflectPlane he lam
  have hsplit : ∀ z : EuclideanSpace ℝ (Fin 3),
      u z = (∫ y in halfSpace e lam, coulombKernel a (z - y) * (u y) ^ q) +
        ∫ y in halfSpace e lam, coulombKernel a (reflectPlane e lam z - y) *
          (u (reflectPlane e lam y)) ^ q := by
    intro z
    rw [hsol.eq z, ← integral_add_compl hH_meas (hsol.integrable z)]
    congr 1
    let Hminus : Set (EuclideanSpace ℝ (Fin 3)) := {y | ⟪y, e⟫_ℝ < lam}
    have hcompl_ae : (halfSpace e lam)ᶜ =ᵐ[volume] Hminus := by
      have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin 3) ∂volume, ⟪y, e⟫_ℝ ≠ lam := by
        rw [ae_iff]; simpa using volume_hyperplane_eq_zero he lam
      filter_upwards [hae] with y hy
      rw [mem_compl_iff, mem_halfSpace_iff]
      exact ⟨fun hle ↦ lt_of_le_of_ne (not_lt.mp hle) hy,
        fun hlt ↦ not_lt.mpr (le_of_lt hlt)⟩
    rw [setIntegral_congr_set hcompl_ae]
    have himg : reflectPlane e lam '' halfSpace e lam = Hminus := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        change ⟪reflectPlane e lam w, e⟫_ℝ < lam
        rw [inner_reflectPlane he]
        linarith [mem_halfSpace_iff e lam w |>.mp hw]
      · intro hy
        refine ⟨reflectPlane e lam y, ?_, reflectPlane_involutive he lam y⟩
        rw [mem_halfSpace_iff, inner_reflectPlane he]
        have hy' : ⟪y, e⟫_ℝ < lam := hy
        linarith
    rw [← himg, hmp.setIntegral_image_emb hemb]
    refine setIntegral_congr_fun hH_meas fun y _ ↦ ?_
    simp only [coulombKernel_def, norm_sub_reflectPlane he]
  have hx_eq := hsplit x
  have hrx_eq := hsplit (reflectPlane e lam x)
  rw [reflectPlane_involutive he] at hrx_eq
  have hint1 : IntegrableOn (fun y ↦ coulombKernel a (x - y) * (u y) ^ q)
      (halfSpace e lam) volume := (hsol.integrable x).integrableOn
  have hint2 : IntegrableOn (fun y ↦ coulombKernel a (reflectPlane e lam x - y) *
      (u (reflectPlane e lam y)) ^ q) (halfSpace e lam) volume :=
    (integrable_coulombKernel_reflect he lam hsol (reflectPlane e lam x)).integrableOn
  have hint3 : IntegrableOn (fun y ↦ coulombKernel a (reflectPlane e lam x - y) * (u y) ^ q)
      (halfSpace e lam) volume := (hsol.integrable (reflectPlane e lam x)).integrableOn
  have hint4 : IntegrableOn (fun y ↦ coulombKernel a (x - y) * (u (reflectPlane e lam y)) ^ q)
      (halfSpace e lam) volume :=
    (integrable_coulombKernel_reflect he lam hsol x).integrableOn
  have hsum1 : IntegrableOn (fun y ↦ coulombKernel a (x - y) * (u y) ^ q +
      coulombKernel a (reflectPlane e lam x - y) * (u (reflectPlane e lam y)) ^ q)
      (halfSpace e lam) volume := hint1.add hint2
  have hsum2 : IntegrableOn (fun y ↦ coulombKernel a (reflectPlane e lam x - y) * (u y) ^ q +
      coulombKernel a (x - y) * (u (reflectPlane e lam y)) ^ q)
      (halfSpace e lam) volume := hint3.add hint4
  rw [hx_eq, hrx_eq, ← integral_add hint1 hint2, ← integral_add hint3 hint4,
    ← integral_sub hsum1 hsum2]
  refine setIntegral_congr_fun hH_meas fun y _ ↦ ?_
  ring

/-- Moving-plane integral identity in the first coordinate direction $e_1$. -/
theorem lem_moving_plane {a q : ℝ} (lam : ℝ)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsIntegralSol a q u)
    (x : EuclideanSpace ℝ (Fin 3)) :
    u x - u (reflectPlane (EuclideanSpace.single 0 1) lam x) =
      ∫ y in halfSpace (EuclideanSpace.single 0 1) lam,
        (coulombKernel a (x - y) -
          coulombKernel a (reflectPlane (EuclideanSpace.single 0 1) lam x - y)) *
          ((u y) ^ q - (u (reflectPlane (EuclideanSpace.single 0 1) lam y)) ^ q) :=
  lem_moving_plane_dir (by simp) lam hsol x

/-! ### Moving-Plane Contraction Helpers and Radial Symmetry -/

section MovingPlaneHelpers

private lemma integrable_rpow_of_memLp_pos {p : ℝ} (hp : 0 < p)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu_pos : ∀ x, 0 < u x)
    (hu_mem : MemLp u (ENNReal.ofReal p) volume) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 3) ↦ (u z) ^ p) volume := by
  have h1 := hu_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at h1
  exact h1.congr (Filter.Eventually.of_forall fun z ↦ by
    dsimp only; rw [Real.norm_of_nonneg (hu_pos z).le])

private lemma rpow_sub_rpow_le_mul_sub {q x y : ℝ} (hq : 1 < q) (hx : 0 ≤ x) (hxy : x ≤ y) :
    y ^ q - x ^ q ≤ q * y ^ (q - 1) * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  have hq0 : 0 < q := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q) (Icc x y) := fun t _ ↦
    (Real.continuousAt_rpow_const t q (Or.inr hq0.le)).continuousWithinAt
  have hderiv : ∀ t ∈ Ioo x y, HasDerivAt (fun s : ℝ ↦ s ^ q) (q * t ^ (q - 1)) t := fun t ht ↦ by
    simpa using Real.hasDerivAt_rpow_const (p := q) (Or.inl (hx.trans_lt ht.1).ne')
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
    (fun t ↦ q * t ^ (q - 1)) hlt hcont hderiv
  have hc_le : c ^ (q - 1) ≤ y ^ (q - 1) :=
    Real.rpow_le_rpow (hx.trans hc_mem.1.le) hc_mem.2.le (by linarith)
  exact (div_le_iff₀ (sub_pos.mpr hlt)).mp (hc_eq ▸ mul_le_mul_of_nonneg_left hc_le hq0.le)

private lemma exists_hls_const_sym {t : ℝ} (ht : 3 < t) :
    ∃ C : ℝ≥0, ∀ g : EuclideanSpace ℝ (Fin 3) → ℝ,
      eLpNorm (TauCeti.rieszPotential volume 2 g) (ENNReal.ofReal t) volume ≤
        (C : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal (3 * t / (3 + 2 * t))) volume := by
  have ht0 : 0 < t := by linarith
  have hr_gt1 : 1 < 3 * t / (3 + 2 * t) := (one_lt_div (by linarith)).mpr (by linarith)
  have hr0 : 0 < 3 * t / (3 + 2 * t) := zero_lt_one.trans hr_gt1
  let r_nn : ℝ≥0 := ⟨3 * t / (3 + 2 * t), hr0.le⟩
  let t_nn : ℝ≥0 := ⟨t, ht0.le⟩
  have hrel : (t_nn : ℝ)⁻¹ = (r_nn : ℝ)⁻¹ - (2 : ℝ) /
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
    change t⁻¹ = (3 * t / (3 + 2 * t))⁻¹ - 2 / (3 : ℕ)
    have h1 : (3 + 2 * t : ℝ) ≠ 0 := by linarith
    field_simp [ht0.ne', h1]; ring
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_rieszPotential_le
    (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ) volume (by norm_num : (0 : ℝ) < 2)
    (show (1 : ℝ≥0) < r_nn by exact_mod_cast hr_gt1) hrel
  refine ⟨C, fun g ↦ ?_⟩
  rw [ENNReal.ofReal_eq_coe_nnreal ht0.le, ENNReal.ofReal_eq_coe_nnreal hr0.le]
  exact hC g

private lemma holderTriple_three_half_sym {t : ℝ} (ht : 3 < t) :
    ENNReal.HolderTriple (ENNReal.ofReal (3 / 2 : ℝ)) (ENNReal.ofReal t)
      (ENNReal.ofReal (3 * t / (3 + 2 * t))) := by
  have ht0 : 0 < t := by linarith
  have hr0 : 0 < 3 * t / (3 + 2 * t) := by positivity
  let p_nn : ℝ≥0 := ⟨3 / 2, by norm_num⟩
  let t_nn : ℝ≥0 := ⟨t, ht0.le⟩
  let r_nn : ℝ≥0 := ⟨3 * t / (3 + 2 * t), hr0.le⟩
  have hr_nn_ne : r_nn ≠ 0 := fun h ↦ hr0.ne' (congrArg (·.1) h)
  change ENNReal.HolderTriple (ENNReal.ofReal (p_nn : ℝ)) (ENNReal.ofReal (t_nn : ℝ))
    (ENNReal.ofReal (r_nn : ℝ))
  rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
    ENNReal.holderTriple_coe_iff hr_nn_ne, ← NNReal.holderTriple_coe_iff]
  refine ⟨?_, by change (0 : ℝ) < 3 / 2; norm_num, ht0⟩
  change (3 / 2 : ℝ)⁻¹ + t⁻¹ = (3 * t / (3 + 2 * t))⁻¹
  have h1 : (3 + 2 * t : ℝ) ≠ 0 := by linarith
  field_simp [ht0.ne', h1]; ring

private lemma eLpNorm_rpow_sub_one_le_sym {q : ℝ} (hq3 : 3 < q)
    {v : EuclideanSpace ℝ (Fin 3) → ℝ} (hv_meas : AEStronglyMeasurable v volume)
    (hv_nn : ∀ x, 0 ≤ v x) :
    eLpNorm (fun x : EuclideanSpace ℝ (Fin 3) ↦ (v x) ^ (q - 1))
        (ENNReal.ofReal (3 / 2 : ℝ)) volume ≤
      eLpNorm v (ENNReal.ofReal (3 * (q - 1) / 2)) volume ^ (q - 1) := by
  have hq1 : 0 < q - 1 := by linarith
  have hp0 : 0 < 3 * (q - 1) / 2 := by linarith
  refine TauCeti.eLpNorm_le_eLpNorm_rpow hq1.le
    (hv_meas.aemeasurable.pow_const (q - 1)).aestronglyMeasurable ?_
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hv_nn x) _), Real.norm_of_nonneg (hv_nn x)])
  rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
    ← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_mul hq1.le]
  congr 1; field_simp [hq1.ne']

private lemma integrableOn_moving_plane_diff {a q : ℝ} {e : EuclideanSpace ℝ (Fin 3)}
    (he : ‖e‖ = 1) (lam : ℝ) {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsIntegralSol a q u)
    (x : EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn (fun y ↦
      (coulombKernel a (x - y) - coulombKernel a (reflectPlane e lam x - y)) *
        ((u y) ^ q - (u (reflectPlane e lam y)) ^ q)) (halfSpace e lam) volume := by
  have h1 := (hsol.integrable x).integrableOn (s := halfSpace e lam)
  have h2 := (integrable_coulombKernel_reflect he lam hsol x).integrableOn (s := halfSpace e lam)
  have h3 := (hsol.integrable (reflectPlane e lam x)).integrableOn (s := halfSpace e lam)
  have h4 := (integrable_coulombKernel_reflect he lam hsol
    (reflectPlane e lam x)).integrableOn (s := halfSpace e lam)
  have hH_meas : MeasurableSet (halfSpace e lam) :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  refine ((h1.sub h2).sub (h3.sub h4)).congr_fun (fun y _ ↦ ?_) hH_meas
  change (coulombKernel a (x - y) * (u y) ^ q -
      coulombKernel a (x - y) * (u (reflectPlane e lam y)) ^ q) -
    (coulombKernel a (reflectPlane e lam x - y) * (u y) ^ q -
      coulombKernel a (reflectPlane e lam x - y) * (u (reflectPlane e lam y)) ^ q) = _
  ring

private def negSet (u : EuclideanSpace ℝ (Fin 3) → ℝ) (e : EuclideanSpace ℝ (Fin 3))
    (lam : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ halfSpace e lam | u x < u (reflectPlane e lam x)}

private lemma isOpen_negSet {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : Continuous u)
    (e : EuclideanSpace ℝ (Fin 3)) (lam : ℝ) : IsOpen (negSet u e lam) :=
  (isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter
    (isOpen_lt hu (hu.comp (continuous_reflectPlane e lam)))

private lemma exists_small_negSet_empty {a q : ℝ} (ha : 0 < a) (hq3 : 3 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsIntegralSol a q u) (hu_cont : Continuous u)
    (hu_mem : MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {e : EuclideanSpace ℝ (Fin 3)}, ‖e‖ = 1 → ∀ lam : ℝ,
      eLpNorm (Set.indicator (reflectPlane e lam '' negSet u e lam) u)
          (ENNReal.ofReal (3 * (q - 1) / 2)) volume < ENNReal.ofReal δ →
        negSet u e lam = ∅ := by
  let p₀ : ℝ := 3 * (q - 1) / 2
  have hp₀_gt3 : 3 < p₀ := by dsimp only [p₀]; linarith
  have hp₀_pos : 0 < p₀ := by linarith
  have hq1 : 1 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  obtain ⟨C_hls, hC_hls⟩ := exists_hls_const_sym hp₀_gt3
  let M : ℝ := q * (C_hls : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := (2 * M) ^ (-(q - 1)⁻¹)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨δ, hδ_pos, fun {e} he lam hsmall ↦ ?_⟩
  let Sneg : Set (EuclideanSpace ℝ (Fin 3)) := negSet u e lam
  have hSneg_open : IsOpen Sneg := isOpen_negSet hu_cont e lam
  have hSneg_meas : MeasurableSet Sneg := hSneg_open.measurableSet
  have hSneg_sub : Sneg ⊆ halfSpace e lam := fun _ hy ↦ hy.1
  have hH_meas : MeasurableSet (halfSpace e lam) :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  let w : EuclideanSpace ℝ (Fin 3) → ℝ :=
    Set.indicator Sneg (fun z ↦ u (reflectPlane e lam z) - u z)
  let v : EuclideanSpace ℝ (Fin 3) → ℝ :=
    Set.indicator Sneg (fun z ↦ u (reflectPlane e lam z))
  have hmp := measurePreserving_reflectPlane he lam
  have hu_ref_mem : MemLp (u ∘ reflectPlane e lam) (ENNReal.ofReal p₀) volume :=
    hu_mem.comp_measurePreserving hmp
  have hw_mem : MemLp w (ENNReal.ofReal p₀) volume :=
    (hu_ref_mem.sub hu_mem).indicator hSneg_meas.nullMeasurableSet
  have hv_meas : AEStronglyMeasurable v volume :=
    hu_ref_mem.aestronglyMeasurable.indicator hSneg_meas
  have hv_nn : ∀ z, 0 ≤ v z := fun z ↦ by
    dsimp only [v]
    by_cases hz : z ∈ Sneg
    · rw [Set.indicator_of_mem hz]; exact (hsol.pos _).le
    · rw [Set.indicator_of_notMem hz]
  -- Pointwise enorm bound `‖w x‖ₑ ≤ q * I_2(v^(q-1) * w)(x)`
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖w x‖ₑ ≤ ENNReal.ofReal q *
        TauCeti.rieszPotential volume 2 (fun y ↦ (v y) ^ (q - 1) * w y) x := by
    intro x
    by_cases hx : x ∈ Sneg
    · have hxH : x ∈ halfSpace e lam := hx.1
      have hwx_pos : 0 < u (reflectPlane e lam x) - u x := sub_pos.mpr hx.2
      rw [show w x = u (reflectPlane e lam x) - u x from Set.indicator_of_mem hx _,
        Real.eNorm_eq_ofReal hwx_pos.le]
      let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
        (coulombKernel a (x - y) - coulombKernel a (reflectPlane e lam x - y)) *
          ((u (reflectPlane e lam y)) ^ q - (u y) ^ q)
      have hg_int_H : IntegrableOn g (halfSpace e lam) volume :=
        (integrableOn_moving_plane_diff he lam hsol x).neg.congr_fun
          (fun y _ ↦ by dsimp only [g, Pi.neg_apply]; ring) hH_meas
      have hwx_int : u (reflectPlane e lam x) - u x = ∫ y in halfSpace e lam, g y := by
        have hlem := lem_moving_plane_dir he lam hsol x
        rw [show u (reflectPlane e lam x) - u x = -(u x - u (reflectPlane e lam x)) by ring,
          hlem, ← integral_neg]
        exact setIntegral_congr_fun hH_meas fun y _ ↦ by dsimp only [g]; ring
      have hK_nn : ∀ y ∈ halfSpace e lam,
          0 ≤ coulombKernel a (x - y) - coulombKernel a (reflectPlane e lam x - y) :=
        fun y hy ↦ sub_nonneg.mpr (coulombKernel_strictAnti_norm ha
          (norm_sub_lt_norm_reflectPlane_sub he lam hxH hy)).le
      have hdiff_nonpos : ∫ y in halfSpace e lam \ Sneg, g y ≤ 0 := by
        refine setIntegral_nonpos (hH_meas.diff hSneg_meas) fun y hy ↦ ?_
        have hu_le : u (reflectPlane e lam y) ≤ u y :=
          not_lt.mp fun hlt ↦ hy.2 ⟨hy.1, hlt⟩
        exact mul_nonpos_of_nonneg_of_nonpos (hK_nn y hy.1)
          (sub_nonpos.mpr (Real.rpow_le_rpow (hsol.pos _).le hu_le (by linarith)))
      have hwx_le_int : u (reflectPlane e lam x) - u x ≤ ∫ y in Sneg, g y := by
        rw [hwx_int, ← Set.union_sdiff_cancel hSneg_sub,
          setIntegral_union disjoint_sdiff_self_right (hH_meas.diff hSneg_meas)
            (hg_int_H.mono_set hSneg_sub) (hg_int_H.mono_set Set.sdiff_subset)]
        linarith
      calc ENNReal.ofReal (u (reflectPlane e lam x) - u x)
          ≤ ENNReal.ofReal (∫ y in Sneg, g y) := ENNReal.ofReal_le_ofReal hwx_le_int
        _ = ∫⁻ y in Sneg, ENNReal.ofReal (g y) ∂volume := by
            rw [ofReal_integral_eq_lintegral_ofReal (hg_int_H.mono_set hSneg_sub)]
            filter_upwards [ae_restrict_mem hSneg_meas] with y hy
            exact mul_nonneg (hK_nn y hy.1)
              (sub_nonneg.mpr (Real.rpow_le_rpow (hsol.pos _).le hy.2.le (by linarith)))
        _ ≤ ∫⁻ y in Sneg, ENNReal.ofReal q *
              (‖x - y‖ₑ ^ ((2 : ℝ) - Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) *
                ‖(v y) ^ (q - 1) * w y‖ₑ) ∂volume := by
            refine lintegral_mono_ae ?_
            have hae_ne : ∀ᵐ y : EuclideanSpace ℝ (Fin 3) ∂volume, y ≠ x := by rw [ae_iff]; simp
            filter_upwards [ae_restrict_mem hSneg_meas, ae_restrict_of_ae hae_ne] with y hy hyne
            have hne : x - y ≠ 0 := sub_ne_zero.mpr hyne.symm
            have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hne
            have hK_le : coulombKernel a (x - y) - coulombKernel a (reflectPlane e lam x - y) ≤
                ‖x - y‖⁻¹ := by
              linarith [coulombKernel_le_inv_norm ha hne,
                coulombKernel_nonneg ha.le (reflectPlane e lam x - y)]
            have hpow_le : (u (reflectPlane e lam y)) ^ q - (u y) ^ q ≤
                q * (v y) ^ (q - 1) * w y := by
              simp only [v, w, Set.indicator_of_mem hy]
              exact rpow_sub_rpow_le_mul_sub hq1 (hsol.pos y).le hy.2.le
            have hvw_nn : 0 ≤ (v y) ^ (q - 1) * w y := by
              simp only [v, w, Set.indicator_of_mem hy]
              exact mul_nonneg (Real.rpow_nonneg (hsol.pos _).le _) (sub_nonneg.mpr hy.2.le)
            have hg_le : g y ≤ q * (‖x - y‖⁻¹ * ((v y) ^ (q - 1) * w y)) :=
              (mul_le_mul hK_le hpow_le
                (sub_nonneg.mpr (Real.rpow_le_rpow (hsol.pos _).le hy.2.le (by linarith)))
                (inv_nonneg.mpr hnorm_pos.le)).trans_eq (by ring)
            have hrpow_eq : ‖x - y‖ₑ ^ ((2 : ℝ) - Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) =
                ENNReal.ofReal ‖x - y‖⁻¹ := by
              rw [finrank_euclideanSpace_fin]
              norm_num
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hnorm_pos, Real.rpow_neg_one]
            rw [hrpow_eq, Real.eNorm_eq_ofReal hvw_nn,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hnorm_pos.le),
              ← ENNReal.ofReal_mul (by linarith)]
            exact ENNReal.ofReal_le_ofReal hg_le
        _ ≤ ∫⁻ y, ENNReal.ofReal q *
              (‖x - y‖ₑ ^ ((2 : ℝ) - Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) *
                ‖(v y) ^ (q - 1) * w y‖ₑ) ∂volume := setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal q *
              TauCeti.rieszPotential volume 2 (fun y ↦ (v y) ^ (q - 1) * w y) x := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, TauCeti.rieszPotential_def]
    · dsimp only [w]; rw [Set.indicator_of_notMem hx, eNorm_zero]; exact zero_le
  -- Apply HLS + Hölder to `w`
  have hv_eLp : eLpNorm v (ENNReal.ofReal p₀) volume =
      eLpNorm (Set.indicator (reflectPlane e lam '' Sneg) u) (ENNReal.ofReal p₀) volume := by
    have hcomp : v = (Set.indicator (reflectPlane e lam '' Sneg) u) ∘ reflectPlane e lam := by
      funext z
      simp only [v, Function.comp_apply]
      by_cases hz : z ∈ Sneg
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (mem_image_of_mem _ hz)]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem]
        rintro ⟨y, hy, hyz⟩
        have hzy : y = z := by
          simpa [reflectPlane_involutive he] using congrArg (reflectPlane e lam) hyz
        exact hz (hzy ▸ hy)
    rw [hcomp]
    exact eLpNorm_comp_measurePreserving
      (hu_mem.aestronglyMeasurable.indicator
        ((measurableEmbedding_reflectPlane he lam).measurableSet_image.mpr hSneg_meas)) hmp
  have : ENNReal.HolderTriple (ENNReal.ofReal (3 / 2 : ℝ)) (ENNReal.ofReal p₀)
      (ENNReal.ofReal (3 * p₀ / (3 + 2 * p₀))) := holderTriple_three_half_sym hp₀_gt3
  have hv_pow_meas : AEStronglyMeasurable (fun y ↦ (v y) ^ (q - 1)) volume :=
    (hv_meas.aemeasurable.pow_const (q - 1)).aestronglyMeasurable
  have hmul_eLp : eLpNorm (fun y ↦ (v y) ^ (q - 1) * w y)
        (ENNReal.ofReal (3 * p₀ / (3 + 2 * p₀))) volume ≤
      eLpNorm v (ENNReal.ofReal p₀) volume ^ (q - 1) * eLpNorm w (ENNReal.ofReal p₀) volume := by
    have hmul := MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
      (p := ENNReal.ofReal (3 / 2 : ℝ)) (q := ENNReal.ofReal p₀)
      (r := ENNReal.ofReal (3 * p₀ / (3 + 2 * p₀)))
      (fun x y : ℝ ↦ x * y) 1 continuous_mul hv_pow_meas hw_mem.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simp [norm_mul])
    simp only [ENNReal.coe_one, one_mul] at hmul
    exact hmul.trans (by gcongr; exact eLpNorm_rpow_sub_one_le_sym hq3 hv_meas hv_nn)
  have hcontr : eLpNorm w (ENNReal.ofReal p₀) volume ≤
      (ENNReal.ofReal q * (C_hls : ℝ≥0∞) * eLpNorm v (ENNReal.ofReal p₀) volume ^ (q - 1)) *
        eLpNorm w (ENNReal.ofReal p₀) volume := by
    have hq_enorm : ‖q‖ₑ = ENNReal.ofReal q := Real.eNorm_eq_ofReal (by linarith)
    calc eLpNorm w (ENNReal.ofReal p₀) volume
        ≤ eLpNorm (TauCeti.rieszPotential volume 2 (q • fun y ↦ (v y) ^ (q - 1) * w y))
            (ENNReal.ofReal p₀) volume := by
          refine eLpNorm_mono_eNorm hw_mem.aestronglyMeasurable fun x ↦ ?_
          simpa [TauCeti.rieszPotential_const_smul, hq_enorm] using hpt x
      _ ≤ (C_hls : ℝ≥0∞) *
            eLpNorm (q • fun y ↦ (v y) ^ (q - 1) * w y)
              (ENNReal.ofReal (3 * p₀ / (3 + 2 * p₀))) volume := hC_hls _
      _ = ENNReal.ofReal q * ((C_hls : ℝ≥0∞) *
            eLpNorm (fun y ↦ (v y) ^ (q - 1) * w y)
              (ENNReal.ofReal (3 * p₀ / (3 + 2 * p₀))) volume) := by
          rw [eLpNorm_const_smul, hq_enorm]; ring
      _ ≤ (ENNReal.ofReal q * (C_hls : ℝ≥0∞) * eLpNorm v (ENNReal.ofReal p₀) volume ^ (q - 1)) *
            eLpNorm w (ENNReal.ofReal p₀) volume := by
          rw [mul_assoc, mul_assoc]; gcongr
  have hcoeff_le : ENNReal.ofReal q * (C_hls : ℝ≥0∞) *
      eLpNorm v (ENNReal.ofReal p₀) volume ^ (q - 1) ≤ ENNReal.ofReal (1 / 2) := by
    have hv_lt : eLpNorm v (ENNReal.ofReal p₀) volume ^ (q - 1) ≤
        ENNReal.ofReal (δ ^ (q - 1)) := by
      rw [hv_eLp, ← ENNReal.ofReal_rpow_of_pos hδ_pos]
      exact ENNReal.rpow_le_rpow hsmall.le hq1_pos.le
    have hqC : ENNReal.ofReal q * (C_hls : ℝ≥0∞) ≤ ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by linarith)]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [M]; linarith)
    have hδpow : δ ^ (q - 1) = (2 * M)⁻¹ := by
      dsimp only [δ]
      rw [← Real.rpow_mul (by positivity), neg_mul, inv_mul_cancel₀ hq1_pos.ne', Real.rpow_neg_one]
    calc ENNReal.ofReal q * (C_hls : ℝ≥0∞) * eLpNorm v (ENNReal.ofReal p₀) volume ^ (q - 1)
        ≤ ENNReal.ofReal M * ENNReal.ofReal (δ ^ (q - 1)) := by gcongr
      _ = ENNReal.ofReal (M * (2 * M)⁻¹) := by rw [hδpow, ← ENNReal.ofReal_mul hM_pos.le]
      _ = ENNReal.ofReal (1 / 2) := by congr 1; field_simp [hM_pos.ne']
  have hw_zero : eLpNorm w (ENNReal.ofReal p₀) volume = 0 := by
    by_contra hne
    have hhalf_lt : ENNReal.ofReal (1 / 2) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    have hlt : ENNReal.ofReal (1 / 2) * eLpNorm w (ENNReal.ofReal p₀) volume <
        1 * eLpNorm w (ENNReal.ofReal p₀) volume :=
      ENNReal.mul_lt_mul_left hne hw_mem.eLpNorm_lt_top.ne hhalf_lt
    rw [one_mul] at hlt
    have hw_le_half : eLpNorm w (ENNReal.ofReal p₀) volume ≤
        ENNReal.ofReal (1 / 2) * eLpNorm w (ENNReal.ofReal p₀) volume :=
      hcontr.trans (by gcongr)
    exact (hw_le_half.trans_lt hlt).false
  have hw_ae : w =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp₀_pos).ne').mp hw_zero
  by_contra hne_empty
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hne_empty
  have hsub : Sneg ⊆ {y | w y ≠ 0} := fun y hy ↦ by
    dsimp only [w]; rw [Set.mem_ofPred_eq, Set.indicator_of_mem hy]; exact (sub_pos.mpr hy.2).ne'
  exact (hSneg_open.measure_pos volume ⟨x₀, hx₀⟩).ne' (measure_mono_null hsub (ae_iff.mp hw_ae))

private lemma tendsto_setIntegral_of_ae_notMem {p₀ : ℝ} (hp₀ : 0 < p₀)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu_pos : ∀ x, 0 < u x)
    (hu_mem : MemLp u (ENNReal.ofReal p₀) volume)
    (S : ℕ → Set (EuclideanSpace ℝ (Fin 3))) (hS : ∀ n, MeasurableSet (S n))
    (hlim : ∀ᵐ z ∂volume, ∀ᶠ n in atTop, z ∉ S n) :
    Tendsto (fun n ↦ ∫ z in S n, (u z) ^ p₀) atTop (𝓝 0) := by
  have hbound := integrable_rpow_of_memLp_pos hp₀ hu_pos hu_mem
  have h0 := MeasureTheory.tendsto_integral_of_dominated_convergence
    (F := fun n ↦ Set.indicator (S n) (fun z ↦ (u z) ^ p₀))
    (f := fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ))
    (fun z ↦ (u z) ^ p₀) (fun n ↦ hbound.aestronglyMeasurable.indicator (hS n)) hbound
    (fun n ↦ Filter.Eventually.of_forall fun z ↦ by
      by_cases hz : z ∈ S n
      · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (Real.rpow_nonneg (hu_pos z).le _)]
      · rw [Set.indicator_of_notMem hz, norm_zero]; exact Real.rpow_nonneg (hu_pos z).le _)
    (by
      filter_upwards [hlim] with z hz
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hz
      exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦
        Set.indicator_of_notMem (hN n hn) _)
  rw [integral_zero] at h0
  exact h0.congr fun n ↦ integral_indicator (hS n)

private lemma eLpNorm_indicator_lt_of_setIntegral_lt {p₀ δ : ℝ} (hp₀ : 0 < p₀) (hδ : 0 < δ)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu_pos : ∀ x, 0 < u x)
    (hu_mem : MemLp u (ENNReal.ofReal p₀) volume)
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : MeasurableSet A)
    (hint : ∫ z in A, (u z) ^ p₀ < δ ^ p₀) :
    eLpNorm (Set.indicator A u) (ENNReal.ofReal p₀) volume < ENNReal.ofReal δ := by
  have hp_ne0 : ENNReal.ofReal p₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀).ne'
  have hind_mem : MemLp (Set.indicator A u) (ENNReal.ofReal p₀) volume :=
    hu_mem.indicator hA.nullMeasurableSet
  have hF_int : Integrable (fun z ↦ ‖Set.indicator A u z‖ ^ p₀) volume := by
    simpa [ENNReal.toReal_ofReal hp₀.le] using
      hind_mem.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
  have hF_eq : ∫ z, ‖Set.indicator A u z‖ ^ p₀ = ∫ z in A, (u z) ^ p₀ := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Real.norm_of_nonneg (hu_pos z).le]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, norm_zero,
        Real.zero_rpow hp₀.ne']
  have hlint : ∫⁻ z, ‖Set.indicator A u z‖ₑ ^ p₀ ∂volume =
      ENNReal.ofReal (∫ z in A, (u z) ^ p₀) := by
    rw [← hF_eq, ofReal_integral_eq_lintegral_ofReal hF_int
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact lintegral_congr fun _ ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le, ofReal_norm]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
    hind_mem.aestronglyMeasurable, ENNReal.toReal_ofReal hp₀.le, hlint]
  calc (ENNReal.ofReal (∫ z in A, (u z) ^ p₀)) ^ (1 / p₀)
      < (ENNReal.ofReal (δ ^ p₀)) ^ (1 / p₀) :=
        ENNReal.rpow_lt_rpow ((ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hδ p₀)).mpr hint)
          (by positivity)
    _ = ENNReal.ofReal δ := by
        rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hδ p₀),
          ← Real.rpow_mul hδ.le, mul_one_div_cancel hp₀.ne', Real.rpow_one]

/-- For every unit direction $e$, the moving-plane process produces a critical hyperplane
$\langle x, e \rangle = \lambda_0(e)$ across which $u$ is symmetric and below which $u$ is
monotone in the direction $e$. -/
private lemma exists_moving_plane_sym {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsIntegralSol a q u)
    (hu_mem : MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume)
    {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) :
    ∃ lam₀ : ℝ,
      (∀ x, u (reflectPlane e lam₀ x) = u x) ∧
      ∀ μ ≤ lam₀, ∀ x ∈ halfSpace e μ, u (reflectPlane e μ x) ≤ u x := by
  have hq3 : 3 < q := by
    by_contra hle
    exact tha1_scaled_ae ha zero_lt_one hq (not_lt.mp hle) hsol.toScaledAE.toSuperSolAE
  let p₀ : ℝ := 3 * (q - 1) / 2
  have hp₀_pos : 0 < p₀ := by dsimp only [p₀]; linarith
  have hu_cont : Continuous u := continuous_of_isIntegralSol ha hq hsol hu_mem
  have hu_zero : Tendsto u (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) :=
    th2_1 ha hq hsol hu_mem
  have hint_up := integrable_rpow_of_memLp_pos hp₀_pos hsol.pos hu_mem
  obtain ⟨δ, hδ_pos, hcontr⟩ := exists_small_negSet_empty ha hq3 hsol hu_cont hu_mem
  have hδp_pos : 0 < δ ^ p₀ := Real.rpow_pos_of_pos hδ_pos p₀
  let S : Set ℝ := {lam : ℝ | ∀ μ ≤ lam, ∀ x ∈ halfSpace e μ, u (reflectPlane e μ x) ≤ u x}
  -- Step 1: `S` is nonempty (moving from `-∞`)
  have hS_ne : S.Nonempty := by
    let T : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun n ↦ {z | ⟪z, e⟫_ℝ < -(n : ℝ)}
    have htend := tendsto_setIntegral_of_ae_notMem hp₀_pos hsol.pos hu_mem T
      (fun _ ↦ (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet)
      (Filter.Eventually.of_forall fun z ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge (-⟪z, e⟫_ℝ)
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        simp only [T, Set.mem_ofPred_eq, not_lt]
        linarith [hN.trans (Nat.cast_le.mpr hn)])
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hδp_pos)).exists
    refine ⟨-(N : ℝ), fun μ hμ x hx ↦ ?_⟩
    have hsub : reflectPlane e μ '' negSet u e μ ⊆ T N := by
      rintro _ ⟨y, hy, rfl⟩
      simp only [T, Set.mem_ofPred_eq, inner_reflectPlane he]
      linarith [mem_halfSpace_iff e μ y |>.mp hy.1]
    have himg_meas : MeasurableSet (reflectPlane e μ '' negSet u e μ) :=
      (measurableEmbedding_reflectPlane he μ).measurableSet_image.mpr
        (isOpen_negSet hu_cont e μ).measurableSet
    have hint_lt : ∫ z in reflectPlane e μ '' negSet u e μ, (u z) ^ p₀ < δ ^ p₀ :=
      (setIntegral_mono_set hint_up.integrableOn
        (Filter.Eventually.of_forall fun z ↦ Real.rpow_nonneg (hsol.pos z).le _)
        (Filter.Eventually.of_forall fun _ hy ↦ hsub hy)).trans_lt hN
    have hempty := hcontr he μ
      (eLpNorm_indicator_lt_of_setIntegral_lt hp₀_pos hδ_pos hsol.pos hu_mem himg_meas hint_lt)
    by_contra hlt
    have hmem : x ∈ negSet u e μ := ⟨hx, not_le.mp hlt⟩
    rw [hempty] at hmem
    exact hmem
  -- Step 2: `S` is bounded above (using `u → 0` at `∞`)
  have hS_bdd : BddAbove S := by
    have hev := hu_zero.eventually (gt_mem_nhds (hsol.pos 0))
    rw [← Metric.cobounded_eq_cocompact,
      (Metric.hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin 3))).eventually_iff]
      at hev
    obtain ⟨R, -, hR⟩ := hev
    refine ⟨max R 0 / 2, fun lam hlam ↦ ?_⟩
    by_contra hgt; push Not at hgt
    have hlam_pos : 0 < lam := by linarith [le_max_right R 0]
    let x : EuclideanSpace ℝ (Fin 3) := (2 * lam) • e
    have hx_mem : x ∈ halfSpace e lam := by
      simp only [mem_halfSpace_iff, x, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
      linarith
    have hx_ref : reflectPlane e lam x = 0 := by
      simp only [reflectPlane_def, x, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
        ← add_smul]
      rw [show 2 * lam + 2 * (lam - 2 * lam * 1 ^ 2) = 0 by ring, zero_smul]
    have hx_norm : R < ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), he, mul_one]; linarith [le_max_left R 0]
    have hx_lt : u x < u 0 := hR (by simpa [mem_closedBall, dist_zero_right] using hx_norm)
    have hle : u 0 ≤ u x := hx_ref ▸ hlam lam le_rfl x hx_mem
    linarith
  let lam₀ : ℝ := sSup S
  -- Step 3: `lam₀ ∈ S` by continuity of `u`
  have hlam₀_mem : lam₀ ∈ S := by
    intro μ hμ x hx
    rcases hμ.lt_or_eq with hlt | rfl
    · obtain ⟨lam, hlamS, hμ_lt⟩ := exists_lt_of_lt_csSup hS_ne hlt
      exact hlamS μ hμ_lt.le x hx
    · by_contra hlt; push Not at hlt
      have hcont_lam : Continuous (fun t : ℝ ↦ u (reflectPlane e t x)) :=
        hu_cont.comp (continuous_const.add
          ((continuous_const.mul (continuous_id.sub continuous_const)).smul continuous_const))
      have hopen : IsOpen {t : ℝ | u x < u (reflectPlane e t x) ∧ t < ⟪x, e⟫_ℝ} :=
        (isOpen_lt continuous_const hcont_lam).inter (isOpen_lt continuous_id continuous_const)
      obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hopen lam₀ ⟨hlt, hx⟩
      obtain ⟨lam, hlamS, hlam_gt⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self lam₀ hr_pos)
      have hdist : dist lam lam₀ < r := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hS_bdd hlamS))]; linarith
      have hmem := hr hdist
      linarith [hlamS lam le_rfl x hmem.2, hmem.1]
  -- Step 4: Symmetry at `lam₀`
  have hsym : ∀ x, u (reflectPlane e lam₀ x) = u x := by
    suffices hH : ∀ x ∈ halfSpace e lam₀, u (reflectPlane e lam₀ x) = u x by
      intro x
      rcases lt_trichotomy lam₀ ⟪x, e⟫_ℝ with hlt | heq | hgt
      · exact hH x hlt
      · rw [show reflectPlane e lam₀ x = x by
          rw [reflectPlane_def, ← heq, sub_self, mul_zero, zero_smul, add_zero]]
      · have hrx : reflectPlane e lam₀ x ∈ halfSpace e lam₀ := by
          rw [mem_halfSpace_iff, inner_reflectPlane he]; linarith
        simpa [reflectPlane_involutive he] using (hH (reflectPlane e lam₀ x) hrx).symm
    by_contra hnot; push Not at hnot
    obtain ⟨y₀, hy₀H, hy₀_ne⟩ := hnot
    have hy₀_lt : u (reflectPlane e lam₀ y₀) < u y₀ :=
      lt_of_le_of_ne (hlam₀_mem lam₀ le_rfl y₀ hy₀H) hy₀_ne
    -- Strict inequality on `halfSpace e lam₀`
    have hstrict : ∀ x ∈ halfSpace e lam₀, u (reflectPlane e lam₀ x) < u x := by
      intro x hxH
      rw [← sub_pos, lem_moving_plane_dir he lam₀ hsol x]
      let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
        (coulombKernel a (x - y) - coulombKernel a (reflectPlane e lam₀ x - y)) *
          ((u y) ^ q - (u (reflectPlane e lam₀ y)) ^ q)
      have hH_open : IsOpen (halfSpace e lam₀) :=
        isOpen_lt continuous_const (continuous_id.inner continuous_const)
      have hF_nn : ∀ y ∈ halfSpace e lam₀, 0 ≤ F y := fun y hy ↦
        mul_nonneg (sub_nonneg.mpr (coulombKernel_strictAnti_norm ha
            (norm_sub_lt_norm_reflectPlane_sub he lam₀ hxH hy)).le)
          (sub_nonneg.mpr (Real.rpow_le_rpow (hsol.pos _).le (hlam₀_mem lam₀ le_rfl y hy) hq.le))
      have hF_cont : Continuous F :=
        (((continuous_coulombKernel ha).comp (continuous_const.sub continuous_id)).sub
          ((continuous_coulombKernel ha).comp (continuous_const.sub continuous_id))).mul
          ((Continuous.rpow_const hu_cont fun _ ↦ Or.inr hq.le).sub
            (Continuous.rpow_const (hu_cont.comp (continuous_reflectPlane e lam₀))
              fun _ ↦ Or.inr hq.le))
      have hF_y0 : 0 < F y₀ :=
        mul_pos (sub_pos.mpr (coulombKernel_strictAnti_norm ha
            (norm_sub_lt_norm_reflectPlane_sub he lam₀ hxH hy₀H)))
          (sub_pos.mpr (Real.rpow_lt_rpow (hsol.pos _).le hy₀_lt hq))
      rw [integral_pos_iff_support_of_nonneg_ae
        (by filter_upwards [ae_restrict_mem hH_open.measurableSet] with y hy; exact hF_nn y hy)
        (integrableOn_moving_plane_diff he lam₀ hsol x),
        Measure.restrict_apply' hH_open.measurableSet]
      exact ((hH_open.inter (isOpen_lt continuous_const hF_cont)).measure_pos volume
        ⟨y₀, hy₀H, hF_y0⟩).trans_le (measure_mono fun _ hy ↦ ⟨hy.2.ne', hy.1⟩)
    -- Tail `{z | R ≤ ‖z‖}` and slab `{z | |⟪z, e⟫ - lam₀| ≤ 2 * η}`
    let Tail : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun n ↦ {z | (n : ℝ) ≤ ‖z‖}
    have hTail_meas : ∀ n, MeasurableSet (Tail n) := fun _ ↦
      (isClosed_le continuous_const continuous_norm).measurableSet
    have htend_tail := tendsto_setIntegral_of_ae_notMem hp₀_pos hsol.pos hu_mem Tail hTail_meas
      (Filter.Eventually.of_forall fun z ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
        exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
          simp only [Tail, Set.mem_ofPred_eq, not_le]; exact hN.trans_le (Nat.cast_le.mpr hn)⟩)
    obtain ⟨N_R, hN_R⟩ := (htend_tail.eventually (gt_mem_nhds (half_pos hδp_pos))).exists
    let R : ℝ := (N_R : ℝ)
    let Slab : ℕ → Set (EuclideanSpace ℝ (Fin 3)) :=
      fun n ↦ {z | |⟪z, e⟫_ℝ - lam₀| ≤ 2 / ((n : ℝ) + 1)}
    have hSlab_meas : ∀ n, MeasurableSet (Slab n) := fun _ ↦
      (isClosed_le ((continuous_id.inner continuous_const).sub continuous_const).abs
        continuous_const).measurableSet
    have htend_slab := tendsto_setIntegral_of_ae_notMem hp₀_pos hsol.pos hu_mem Slab hSlab_meas
      (by
        have hae : ∀ᵐ z ∂volume, ⟪z, e⟫_ℝ ≠ lam₀ := by
          rw [ae_iff]; simpa using volume_hyperplane_eq_zero he lam₀
        filter_upwards [hae] with z hz
        have hpos : 0 < |⟪z, e⟫_ℝ - lam₀| := abs_pos.mpr (sub_ne_zero.mpr hz)
        obtain ⟨N, hN⟩ := exists_nat_gt (2 / |⟪z, e⟫_ℝ - lam₀|)
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        simp only [Slab, Set.mem_ofPred_eq, not_le]
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have h1 : 2 / |⟪z, e⟫_ℝ - lam₀| < (n : ℝ) + 1 := by
          linarith [hN.trans_le (Nat.cast_le.mpr hn)]
        exact ((div_lt_iff₀ hpos).mp h1).trans_eq (mul_comm _ _))
    obtain ⟨N_η, hN_η⟩ := (htend_slab.eventually (gt_mem_nhds (half_pos hδp_pos))).exists
    let η : ℝ := 1 / ((N_η : ℝ) + 1)
    have hη_pos : 0 < η := by positivity
    have hη_le1 : η ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) N_η])
    have hSlab_eq : Slab N_η = {z | |⟪z, e⟫_ℝ - lam₀| ≤ 2 * η} := by
      ext z; simp only [Slab, η, Set.mem_ofPred_eq]; ring_nf
    let R' : ℝ := R + 2 * (|lam₀| + 1)
    let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 R' ∩ {x | lam₀ + η ≤ ⟪x, e⟫_ℝ}
    have hK_compact : IsCompact K :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R').inter_right
        (isClosed_le continuous_const (continuous_id.inner continuous_const))
    -- Disjointness of `negSet u e lam` from `K` for `lam ∈ [lam₀, lam₀ + ε]`
    have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ε ≤ η / 2 ∧
        ∀ lam ∈ Icc lam₀ (lam₀ + ε), Disjoint (negSet u e lam) K := by
      by_cases hK_ne : K.Nonempty
      · let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ u x - u (reflectPlane e lam₀ x)
        obtain ⟨x₁, hx₁K, hx₁_min⟩ := hK_compact.exists_isMinOn hK_ne
          (hu_cont.sub (hu_cont.comp (continuous_reflectPlane e lam₀))).continuousOn
        have hm_pos : 0 < f x₁ :=
          sub_pos.mpr (hstrict x₁ (by
            have h1 : lam₀ + η ≤ ⟪x₁, e⟫_ℝ := hx₁K.2
            rw [mem_halfSpace_iff]; linarith))
        let B : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 (R' + 2 * (|lam₀| + 2))
        have huc : UniformContinuousOn u B :=
          (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hu_cont.continuousOn
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc (f x₁ / 2) (half_pos hm_pos)
        let ε : ℝ := min (η / 2) (min 1 (δ₁ / 4))
        refine ⟨ε, lt_min (half_pos hη_pos) (lt_min zero_lt_one (by positivity)),
          min_le_left _ _, fun lam hlam ↦ Set.disjoint_left.mpr fun x hx_neg hxK ↦ ?_⟩
        have hε_le1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
        have hε_leδ : ε ≤ δ₁ / 4 := (min_le_right _ _).trans (min_le_right _ _)
        have hxR' : ‖x‖ ≤ R' := by simpa [mem_closedBall, dist_zero_right] using hxK.1
        have hmemB : ∀ t ∈ Icc lam₀ (lam₀ + 1), reflectPlane e t x ∈ B := fun t ht ↦ by
          simp only [B, mem_closedBall, dist_zero_right]
          rw [reflectPlane_eq_linIso_add he]
          have ht_abs : |t| ≤ |lam₀| + 1 := abs_le.mpr
            ⟨by linarith [neg_abs_le lam₀, ht.1], by linarith [le_abs_self lam₀, ht.2]⟩
          calc ‖reflectLinIso he x + (2 * t) • e‖
              ≤ ‖reflectLinIso he x‖ + ‖(2 * t) • e‖ := norm_add_le _ _
            _ = ‖x‖ + 2 * |t| := by
                rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he, mul_one]
            _ ≤ R' + 2 * (|lam₀| + 2) := by linarith
        have hdist : dist (reflectPlane e lam x) (reflectPlane e lam₀ x) < δ₁ := by
          rw [dist_eq_norm, reflectPlane_def, reflectPlane_def,
            show x + (2 * (lam - ⟪x, e⟫_ℝ)) • e - (x + (2 * (lam₀ - ⟪x, e⟫_ℝ)) • e) =
              (2 * (lam - lam₀)) • e by rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring,
            norm_smul, Real.norm_of_nonneg (by linarith [hlam.1]), he, mul_one]
          linarith [hlam.2]
        have hclose := hδ₁ (reflectPlane e lam x)
          (hmemB lam ⟨hlam.1, hlam.2.trans (by linarith)⟩)
          (reflectPlane e lam₀ x) (hmemB lam₀ ⟨le_rfl, by linarith⟩) hdist
        rw [Real.dist_eq] at hclose
        have hmin : f x₁ ≤ u x - u (reflectPlane e lam₀ x) := hx₁_min hxK
        have hlt : u x < u (reflectPlane e lam x) := hx_neg.2
        linarith [(abs_lt.mp hclose).2]
      · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
        exact ⟨η / 2, half_pos hη_pos, le_rfl, fun _ _ ↦ by rw [hK_ne]; exact disjoint_empty _⟩
    obtain ⟨ε, hε_pos, hε_le, hdisj⟩ := hex_eps
    -- Push past `lam₀` to contradict `lam₀ = sSup S`
    have hmem_S : lam₀ + ε ∈ S := by
      intro μ hμ x hx
      by_cases hμ0 : μ ≤ lam₀
      · exact hlam₀_mem μ hμ0 x hx
      · push Not at hμ0
        have hsub : reflectPlane e μ '' negSet u e μ ⊆ Tail N_R ∪ Slab N_η := by
          rintro z ⟨w, hw, rfl⟩
          by_contra hnot_mem
          rw [mem_union, not_or] at hnot_mem
          have hzR : ‖reflectPlane e μ w‖ < R := by
            simpa [Tail, R, Set.mem_ofPred_eq] using hnot_mem.1
          have hzSlab : 2 * η < |⟪reflectPlane e μ w, e⟫_ℝ - lam₀| := by
            rw [hSlab_eq] at hnot_mem; simpa [Set.mem_ofPred_eq] using hnot_mem.2
          have hinner_lt : ⟪reflectPlane e μ w, e⟫_ℝ < μ := by
            rw [inner_reflectPlane he]; linarith [mem_halfSpace_iff e μ w |>.mp hw.1]
          have hinner_low : ⟪reflectPlane e μ w, e⟫_ℝ - lam₀ < -(2 * η) := by
            rcases lt_or_ge (⟪reflectPlane e μ w, e⟫_ℝ - lam₀) 0 with hneg | hnn
            · rw [abs_of_neg hneg] at hzSlab; linarith
            · rw [abs_of_nonneg hnn] at hzSlab; linarith
          have hw_inner : lam₀ + η ≤ ⟪w, e⟫_ℝ := by linarith [inner_reflectPlane he μ w]
          have hw_norm : ‖w‖ ≤ R' := by
            rw [(reflectPlane_involutive he μ w).symm, reflectPlane_eq_linIso_add he]
            have hμ_abs : |μ| ≤ |lam₀| + 1 := abs_le.mpr
              ⟨by linarith [neg_abs_le lam₀], by linarith [le_abs_self lam₀]⟩
            calc ‖reflectLinIso he (reflectPlane e μ w) + (2 * μ) • e‖
                ≤ ‖reflectLinIso he (reflectPlane e μ w)‖ + ‖(2 * μ) • e‖ := norm_add_le _ _
              _ = ‖reflectPlane e μ w‖ + 2 * |μ| := by
                  rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_mul,
                    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he, mul_one]
              _ ≤ R' := by dsimp only [R']; linarith
          exact Set.disjoint_left.mp (hdisj μ ⟨hμ0.le, hμ⟩) hw
            ⟨by simpa [mem_closedBall, dist_zero_right] using hw_norm, hw_inner⟩
        have himg_meas : MeasurableSet (reflectPlane e μ '' negSet u e μ) :=
          (measurableEmbedding_reflectPlane he μ).measurableSet_image.mpr
            (isOpen_negSet hu_cont e μ).measurableSet
        have hunion_le : ∫ z in Tail N_R ∪ Slab N_η, (u z) ^ p₀ ≤
            (∫ z in Tail N_R, (u z) ^ p₀) + ∫ z in Slab N_η, (u z) ^ p₀ := by
          rw [← Set.union_sdiff_self, setIntegral_union disjoint_sdiff_self_right
            ((hSlab_meas N_η).diff (hTail_meas N_R)) hint_up.integrableOn hint_up.integrableOn]
          exact add_le_add le_rfl (setIntegral_mono_set hint_up.integrableOn
            (Filter.Eventually.of_forall fun z ↦ Real.rpow_nonneg (hsol.pos z).le _)
            (Filter.Eventually.of_forall fun _ hy ↦ Set.sdiff_subset hy))
        have hint_lt : ∫ z in reflectPlane e μ '' negSet u e μ, (u z) ^ p₀ < δ ^ p₀ :=
          ((setIntegral_mono_set hint_up.integrableOn
            (Filter.Eventually.of_forall fun z ↦ Real.rpow_nonneg (hsol.pos z).le _)
            (Filter.Eventually.of_forall fun _ hy ↦ hsub hy)).trans hunion_le).trans_lt
            (by linarith [add_lt_add hN_R hN_η])
        have hempty := hcontr he μ
          (eLpNorm_indicator_lt_of_setIntegral_lt hp₀_pos hδ_pos hsol.pos hu_mem himg_meas hint_lt)
        by_contra hlt
        have hmem : x ∈ negSet u e μ := ⟨hx, not_le.mp hlt⟩
        rw [hempty] at hmem
        exact hmem
    linarith [le_csSup hS_bdd hmem_S]
  exact ⟨lam₀, hsym, hlam₀_mem⟩

end MovingPlaneHelpers

/-- Every positive solution of the modified Coulomb integral equation belonging to
$L^{3(q-1)/2}(\mathbb{R}^3)$ is radially symmetric and radially decreasing about some center
$x_0 \in \mathbb{R}^3$. -/
theorem th11_ii {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsIntegralSol a q u)
    (hu_mem : MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume) :
    ∃ x₀ : EuclideanSpace ℝ (Fin 3), IsRadialDecreasingAbout x₀ u := by
  have hu_zero : Tendsto u (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) :=
    th2_1 ha hq hsol hu_mem
  have hex : ∀ e : EuclideanSpace ℝ (Fin 3), ‖e‖ = 1 →
      ∃ lam₀ : ℝ,
        (∀ x, u (reflectPlane e lam₀ x) = u x) ∧
        ∀ μ ≤ lam₀, ∀ x ∈ halfSpace e μ, u (reflectPlane e μ x) ≤ u x :=
    fun _ he ↦ exists_moving_plane_sym ha hq hsol hu_mem he
  let e₀ : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have he₀ : ∀ i : Fin 3, ‖e₀ i‖ = 1 := fun i ↦ by simp [e₀]
  choose lam_coord hsym_coord _ using fun i : Fin 3 ↦ hex (e₀ i) (he₀ i)
  let x₀ : EuclideanSpace ℝ (Fin 3) := ∑ i : Fin 3, lam_coord i • e₀ i
  -- Central inversion about `x₀` preserves `u`
  have hinv : ∀ x : EuclideanSpace ℝ (Fin 3), u (2 • x₀ - x) = u x := by
    intro x
    let r : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun i ↦ reflectPlane (e₀ i) (lam_coord i)
    have hcoord : ∀ (i j : Fin 3) (y : EuclideanSpace ℝ (Fin 3)),
        (r i y) j = if j = i then 2 * lam_coord i - y i else y j := by
      intro i j y
      simp only [r, reflectPlane_def, e₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.inner_single_right, EuclideanSpace.single]
      by_cases hji : j = i
      · subst hji; simp; ring
      · simp [hji]
    have hcomp : r 0 (r 1 (r 2 x)) = 2 • x₀ - x := by
      ext j
      have hx₀j : x₀ j = lam_coord j := by
        simp [x₀, e₀, EuclideanSpace.single, Pi.single_apply]
      simp only [PiLp.sub_apply, PiLp.smul_apply, hx₀j]
      fin_cases j <;> simp [hcoord]
    rw [← hcomp, hsym_coord 0, hsym_coord 1, hsym_coord 2]
  -- Every critical hyperplane passes through `x₀`
  have hpass : ∀ {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) {lam₀ : ℝ},
      (∀ x, u (reflectPlane e lam₀ x) = u x) → lam₀ = ⟪x₀, e⟫_ℝ := by
    intro e he lam₀ hsym
    let d : ℝ := 2 * (lam₀ - ⟪x₀, e⟫_ℝ)
    have hstep : ∀ t : ℝ, u (x₀ + (t + d) • e) = u (x₀ + t • e) := by
      intro t
      have h1 : reflectPlane e lam₀ (2 • x₀ - (x₀ + t • e)) = x₀ + (t + d) • e := by
        rw [show 2 • x₀ - (x₀ + t • e) = x₀ - t • e by module, reflectPlane_def,
          inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
        dsimp only [d]; module
      rw [← h1, hsym, hinv]
    have hnat : ∀ n : ℕ, u (x₀ + ((n : ℝ) * d) • e) = u x₀ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show ((n + 1 : ℕ) : ℝ) * d = (n : ℝ) * d + d by push_cast; ring, hstep, ih]
    by_contra hne
    have hd_pos : 0 < |d| := abs_pos.mpr (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne))
    have htend_inf : Tendsto (fun n : ℕ ↦ x₀ + ((n : ℝ) * d) • e)
        atTop (cocompact (EuclideanSpace ℝ (Fin 3))) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
      intro b
      obtain ⟨N, hN⟩ := exists_nat_ge ((b + ‖x₀‖) / |d|)
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hnorm : ‖((n : ℝ) * d) • e‖ = (n : ℝ) * |d| := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), he, mul_one]
      have h1 : b + ‖x₀‖ ≤ (n : ℝ) * |d| :=
        (div_le_iff₀ hd_pos).mp (hN.trans (Nat.cast_le.mpr hn))
      have h2 := norm_sub_norm_le (((n : ℝ) * d) • e) (-x₀)
      rw [sub_neg_eq_add, norm_neg, hnorm, add_comm] at h2
      linarith
    have hconst : Tendsto (fun n : ℕ ↦ u (x₀ + ((n : ℝ) * d) • e)) atTop (𝓝 (u x₀)) := by
      simp_rw [hnat]; exact tendsto_const_nhds
    exact (hsol.pos x₀).ne' (tendsto_nhds_unique hconst (hu_zero.comp htend_inf))
  -- Radial symmetry
  have hrad : ∀ x y : EuclideanSpace ℝ (Fin 3), ‖x - x₀‖ = ‖y - x₀‖ → u x = u y := by
    intro x y hnorm
    by_cases hxy : x = y
    · rw [hxy]
    have hsub_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
    let e : EuclideanSpace ℝ (Fin 3) := ‖y - x‖⁻¹ • (y - x)
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsub_pos.le),
        inv_mul_cancel₀ hsub_pos.ne']
    obtain ⟨lam₀, hsym, -⟩ := hex e he
    have href : reflectPlane e lam₀ x = y := by
      rw [reflectPlane_def, hpass he hsym]
      have hinner : 2 * ⟪x₀ - x, y - x⟫_ℝ = ‖y - x‖ ^ 2 := by
        have hsq : ‖y - x₀‖ ^ 2 = ‖x - x₀‖ ^ 2 := by rw [hnorm]
        rw [show y - x₀ = (y - x) - (x₀ - x) by abel, show x - x₀ = -(x₀ - x) by abel,
          norm_neg, norm_sub_sq_real] at hsq
        rw [real_inner_comm]; linarith
      have hc : 2 * (⟪x₀, e⟫_ℝ - ⟪x, e⟫_ℝ) = ‖y - x‖ := by
        rw [← inner_sub_left]; dsimp only [e]; rw [real_inner_smul_right,
          show 2 * (‖y - x‖⁻¹ * ⟪x₀ - x, y - x⟫_ℝ) = ‖y - x‖⁻¹ * (2 * ⟪x₀ - x, y - x⟫_ℝ) by ring,
          hinner, sq, inv_mul_cancel_left₀ hsub_pos.ne']
      rw [hc]; dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hsub_pos.ne', one_smul]; abel
    rw [← href, hsym]
  -- Radial decrease
  refine ⟨x₀, IsRadialDecreasingAbout.mk' hrad fun x y hle ↦ ?_⟩
  rcases hle.eq_or_lt with heq | hlt
  · exact (hrad x y heq).symm.le
  obtain ⟨lam₀, hsym, hmono⟩ := hex (e₀ 0) (he₀ 0)
  let r : ℝ := ‖x - x₀‖
  let R : ℝ := ‖y - x₀‖
  let x' : EuclideanSpace ℝ (Fin 3) := x₀ - r • e₀ 0
  let y' : EuclideanSpace ℝ (Fin 3) := x₀ - R • e₀ 0
  let μ : ℝ := ⟪x₀, e₀ 0⟫_ℝ - (R + r) / 2
  have hx' : ‖x' - x₀‖ = ‖x - x₀‖ := by
    rw [show x' - x₀ = -(r • e₀ 0) by dsimp only [x']; abel, norm_neg, norm_smul,
      Real.norm_of_nonneg (norm_nonneg _), he₀ 0, mul_one]
  have hy' : ‖y' - x₀‖ = ‖y - x₀‖ := by
    rw [show y' - x₀ = -(R • e₀ 0) by dsimp only [y']; abel, norm_neg, norm_smul,
      Real.norm_of_nonneg (norm_nonneg _), he₀ 0, mul_one]
  have hμ_le : μ ≤ lam₀ := by
    rw [hpass (he₀ 0) hsym]
    dsimp only [μ, R, r]
    linarith [norm_nonneg (x - x₀), norm_nonneg (y - x₀)]
  have hx'_H : x' ∈ halfSpace (e₀ 0) μ := by
    simp only [mem_halfSpace_iff, x', μ, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he₀ 0, one_pow, mul_one]
    dsimp only [r, R]; linarith
  have href : reflectPlane (e₀ 0) μ x' = y' := by
    simp only [reflectPlane_def, x', y', μ, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he₀ 0, one_pow, mul_one]
    rw [show 2 * (⟪x₀, e₀ 0⟫_ℝ - (R + r) / 2 - (⟪x₀, e₀ 0⟫_ℝ - r)) = r - R by ring]; module
  rw [← hrad y' y hy', ← href, ← hrad x' x hx']
  exact hmono μ hμ_le x' hx'_H

/-! ### Asymptotic Decay Rate and Combined Theorem -/

private lemma coulombKernel_le_two_mul_of_half_norm_le {a : ℝ} (ha : 0 < a)
    {x z : EuclideanSpace ℝ (Fin 3)} (h : (1 / 2 : ℝ) * ‖x‖ ≤ ‖z‖) :
    coulombKernel a z ≤ 2 * coulombKernel a x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [coulombKernel_zero]; linarith [coulombKernel_le_inv ha z, inv_pos.mpr ha]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let w : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • x
  have hw_norm : ‖w‖ = (1 / 2 : ℝ) * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (by rw [hw_norm]; positivity)
  calc coulombKernel a z
      ≤ coulombKernel a w :=
        coulombKernel_le_coulombKernel_of_norm_le ha (by rw [hw_norm]; exact h)
    _ = (1 - Real.exp (-((1 / 2 : ℝ) * ‖x‖) / a)) / ((1 / 2 : ℝ) * ‖x‖) := by
        rw [coulombKernel_eq_of_ne_zero ha hw_ne, hw_norm]
    _ ≤ (1 - Real.exp (-‖x‖ / a)) / ((1 / 2 : ℝ) * ‖x‖) :=
        div_le_div_of_nonneg_right (sub_le_sub_left (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (by linarith) ha.le)) 1) (by positivity)
    _ = 2 * coulombKernel a x := by rw [coulombKernel_eq_of_ne_zero ha hx]; ring

private lemma isIntegralSol_translate {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsIntegralSol a q u) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    IsIntegralSol a q (fun x ↦ u (x + x₀)) := by
  have hmp := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 3))) x₀
  refine IsIntegralSol.mk' (hsol.aestronglyMeasurable.comp_measurePreserving hmp)
    (fun x ↦ hsol.pos (x + x₀)) (fun x ↦ ?_) (fun x ↦ ?_)
  · exact ((hsol.integrable (x + x₀)).comp_add_right x₀).congr (Filter.Eventually.of_forall fun y ↦
      by simp [show x + x₀ - (y + x₀) = x - y by abel])
  · rw [hsol.eq (x + x₀), ← integral_add_right_eq_self _ x₀]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
      by simp [show x + x₀ - (y + x₀) = x - y by abel])

/-- Fast asymptotic decay of positive solutions of the modified Coulomb integral equation
belonging to $L^{3(q-1)/2}(\mathbb{R}^3)$: $u(x) \asymp \mathcal{K}_a(x)$ as $\|x\| \to \infty$. -/
theorem th11_iii {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsIntegralSol a q u)
    (hu_mem : MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume) :
    ∃ C : ℝ, 1 < C ∧ ∃ R : ℝ, 0 < R ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), R ≤ ‖x‖ →
        C⁻¹ * coulombKernel a x ≤ u x ∧ u x ≤ C * coulombKernel a x := by
  have hq3 : 3 < q := by
    by_contra hle
    exact tha1_scaled_ae ha zero_lt_one hq (not_lt.mp hle) hsol.toScaledAE.toSuperSolAE
  -- Part 1: Lower bound `c₁ * K_a(x) ≤ u x` for `‖x‖ ≥ 2`
  have huq_int := integrable_rpow_of_isScaledIntegralSolAE ha zero_lt_one hq hsol.toScaledAE hu_mem
  let I₁ : ℝ := ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, (u y) ^ q
  have hI₁_pos : 0 < I₁ := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun y ↦ Real.rpow_nonneg (hsol.pos y).le q)
      huq_int.integrableOn]
    have hsupp : Function.support (fun y : EuclideanSpace ℝ (Fin 3) ↦ (u y) ^ q) = univ := by
      ext y; simp [(Real.rpow_pos_of_pos (hsol.pos y) q).ne']
    rw [hsupp, Measure.restrict_apply_univ]
    exact measure_ball_pos volume 0 zero_lt_one
  have h1exp_pos : 0 < 1 - Real.exp (-1 / a) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) ha))
  let c₁ : ℝ := ((1 - Real.exp (-1 / a)) / 2) * I₁
  have hc₁_pos : 0 < c₁ := by positivity
  have hlow : ∀ x : EuclideanSpace ℝ (Fin 3), 2 ≤ ‖x‖ → c₁ * coulombKernel a x ≤ u x := by
    intro x hx2
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith)
    have hK_low : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ((1 - Real.exp (-1 / a)) / 2) * coulombKernel a x ≤ coulombKernel a (x - y) := by
      intro y hy
      have hy1 : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy
      have hge1 : 1 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
      have hle2 : ‖x - y‖ ≤ 2 * ‖x‖ := by linarith [norm_sub_le x y]
      have hne : x - y ≠ 0 := norm_pos_iff.mp (by linarith)
      calc ((1 - Real.exp (-1 / a)) / 2) * coulombKernel a x
          ≤ ((1 - Real.exp (-1 / a)) / 2) * ‖x‖⁻¹ :=
            mul_le_mul_of_nonneg_left (coulombKernel_le_inv_norm ha hx_ne) (by positivity)
        _ = (1 - Real.exp (-1 / a)) / (2 * ‖x‖) := by ring
        _ ≤ (1 - Real.exp (-1 / a)) / ‖x - y‖ :=
            div_le_div_of_nonneg_left h1exp_pos.le (by linarith) hle2
        _ ≤ (1 - Real.exp (-‖x - y‖ / a)) / ‖x - y‖ :=
            div_le_div_of_nonneg_right (sub_le_sub_left (Real.exp_le_exp.mpr
              (div_le_div_of_nonneg_right (neg_le_neg hge1) ha.le)) 1) (by linarith)
        _ = coulombKernel a (x - y) := (coulombKernel_eq_of_ne_zero ha hne).symm
    rw [hsol.eq x]
    calc c₁ * coulombKernel a x
        = ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
            (((1 - Real.exp (-1 / a)) / 2) * coulombKernel a x) * (u y) ^ q := by
          rw [integral_const_mul]; dsimp only [c₁]; ring
      _ ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
            coulombKernel a (x - y) * (u y) ^ q :=
          setIntegral_mono_on (huq_int.integrableOn.const_mul _)
            (hsol.integrable x).integrableOn measurableSet_ball fun y hy ↦
            mul_le_mul_of_nonneg_right (hK_low y hy) (Real.rpow_nonneg (hsol.pos y).le q)
      _ ≤ ∫ y, coulombKernel a (x - y) * (u y) ^ q :=
          setIntegral_le_integral (hsol.integrable x) (Filter.Eventually.of_forall fun y ↦
            mul_nonneg (coulombKernel_nonneg ha.le _) (Real.rpow_nonneg (hsol.pos y).le q))
  -- Part 2: Upper bound via radial translation `v x := u (x + x₀)`
  obtain ⟨x₀, hx₀⟩ := th11_ii ha hq hsol hu_mem
  let v : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ u (x + x₀)
  have hv_sol : IsIntegralSol a q v := isIntegralSol_translate hsol x₀
  have hv_mem : MemLp v (ENNReal.ofReal (3 * (q - 1) / 2)) volume :=
    hu_mem.comp_measurePreserving (measurePreserving_add_right volume x₀)
  have hv_rad : IsRadialDecreasingAbout 0 v := IsRadialDecreasingAbout.mk'
    (fun _ _ hxy ↦ hx₀.radial (by simpa [sub_zero, add_sub_cancel_right] using hxy))
    (fun _ _ hxy ↦ hx₀.antitone (by simpa [sub_zero, add_sub_cancel_right] using hxy))
  let s : ℝ := (3 + q) / 2
  have hs3 : 3 < s := by dsimp only [s]; linarith
  have hs0 : 0 < s := by linarith
  let δ : ℝ := (q - s) / (2 * q)
  have hδ_pos : 0 < δ := div_pos (by dsimp only [s]; linarith) (by linarith)
  have hvs_int := integrable_rpow_of_memLp_pos hs0 hv_sol.pos ((th11_i ha hq hv_sol hv_mem).1 s hs3)
  have hvq_int :=
    integrable_rpow_of_isScaledIntegralSolAE ha zero_lt_one hq hv_sol.toScaledAE hv_mem
  let I_s : ℝ := ∫ z : EuclideanSpace ℝ (Fin 3), (v z) ^ s
  let I_q : ℝ := ∫ z : EuclideanSpace ℝ (Fin 3), (v z) ^ q
  have hIs_nn : 0 ≤ I_s := integral_nonneg fun z ↦ Real.rpow_nonneg (hv_sol.pos z).le s
  have hIq_nn : 0 ≤ I_q := integral_nonneg fun z ↦ Real.rpow_nonneg (hv_sol.pos z).le q
  let cB : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hcB_pos : 0 < cB :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let C_v : ℝ :=
    (I_s / cB) ^ (q / s) * (3 / 2 * cB) * (1 - Real.exp (-1 / a))⁻¹ + 2 * I_q
  have hCv_nn : 0 ≤ C_v := by positivity
  let R_v : ℝ := max 1 ((4 : ℝ) ^ δ⁻¹)
  have hv_up : ∀ x : EuclideanSpace ℝ (Fin 3), R_v ≤ ‖x‖ → v x ≤ C_v * coulombKernel a x := by
    intro x hxR
    have hx1 : 1 ≤ ‖x‖ := (le_max_left _ _).trans hxR
    have hx_pos : 0 < ‖x‖ := by linarith
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
    let t : ℝ := ‖x‖ ^ (-δ)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hx_pos _
    have ht_le : t ≤ 1 / 4 := by
      have hpow : (4 : ℝ) ≤ ‖x‖ ^ δ := calc
        (4 : ℝ) = ((4 : ℝ) ^ δ⁻¹) ^ δ := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hδ_pos.ne', Real.rpow_one]
        _ ≤ ‖x‖ ^ δ := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hxR) hδ_pos.le
      rw [show t = (‖x‖ ^ δ)⁻¹ from Real.rpow_neg hx_pos.le δ, one_div]
      exact inv_anti₀ (by norm_num) hpow
    let A : Set (EuclideanSpace ℝ (Fin 3)) := ball x ((1 - t) * ‖x‖)
    -- Radial upper bound on `v (t • x)`
    have hv_tx_bound : (v (t • x)) ^ q ≤
        (I_s / cB) ^ (q / s) * ‖x‖ ^ (-(1 - δ) * 3 * q / s) := by
      let r : ℝ := t * ‖x‖
      have hr_pos : 0 < r := mul_pos ht_pos hx_pos
      have hr_eq : r = ‖x‖ ^ (1 - δ) := by
        dsimp only [r, t]; rw [← Real.rpow_add_one hx_pos.ne']; ring_nf
      have hball_vol : volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) r) = r ^ (3 : ℝ) * cB := by
        rw [Measure.real, Measure.addHaar_ball (volume : Measure (EuclideanSpace ℝ (Fin 3)))
          (0 : EuclideanSpace ℝ (Fin 3)) hr_pos.le, finrank_euclideanSpace_fin,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        dsimp only [cB]; norm_cast
      have hv_tx_s : (v (t • x)) ^ s * (r ^ (3 : ℝ) * cB) ≤ I_s := calc
        (v (t • x)) ^ s * (r ^ (3 : ℝ) * cB)
            = ∫ _ in ball (0 : EuclideanSpace ℝ (Fin 3)) r, (v (t • x)) ^ s := by
              rw [setIntegral_const, smul_eq_mul, hball_vol, mul_comm]
        _ ≤ ∫ z in ball (0 : EuclideanSpace ℝ (Fin 3)) r, (v z) ^ s := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
              hvs_int.integrableOn measurableSet_ball fun z hz ↦ ?_
            have hz_le : ‖z - 0‖ ≤ ‖t • x - 0‖ := by
              rw [sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg ht_pos.le]
              exact (by simpa [mem_ball, dist_zero_right] using hz : ‖z‖ < r).le
            exact Real.rpow_le_rpow (hv_sol.pos _).le (hv_rad.antitone hz_le) hs0.le
        _ ≤ I_s := setIntegral_le_integral hvs_int
            (Filter.Eventually.of_forall fun z ↦ Real.rpow_nonneg (hv_sol.pos z).le s)
      have hv_tx_s' : (v (t • x)) ^ s ≤ (I_s / cB) * r ^ (-3 : ℝ) :=
        ((le_div_iff₀ (by positivity : 0 < r ^ (3 : ℝ) * cB)).mpr hv_tx_s).trans_eq
          (by rw [Real.rpow_neg hr_pos.le]; ring)
      calc (v (t • x)) ^ q
          = ((v (t • x)) ^ s) ^ (q / s) := by
            rw [← Real.rpow_mul (hv_sol.pos _).le, mul_div_cancel₀ _ hs0.ne']
        _ ≤ ((I_s / cB) * r ^ (-3 : ℝ)) ^ (q / s) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (hv_sol.pos _).le s) hv_tx_s' (by positivity)
        _ = (I_s / cB) ^ (q / s) * ‖x‖ ^ (-(1 - δ) * 3 * q / s) := by
            rw [Real.mul_rpow (div_nonneg hIs_nn hcB_pos.le) (Real.rpow_nonneg hr_pos.le _),
              hr_eq, ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hx_pos.le]
            congr 2; ring
    -- Integral over `A`
    have hA_int : ∫ y in A, coulombKernel a (x - y) * (v y) ^ q ≤
        (I_s / cB) ^ (q / s) * (3 / 2 * cB) * (1 - Real.exp (-1 / a))⁻¹ * coulombKernel a x := by
      have hK_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖ ^ (-1 : ℝ))
          (ball x ‖x‖) volume :=
        TauCeti.integrableOn_norm_sub_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num) x
      have hA_sub : A ⊆ ball x ‖x‖ := ball_subset_ball (by nlinarith)
      have hint_A_le : ∫ y in A, coulombKernel a (x - y) * (v y) ^ q ≤
          (v (t • x)) ^ q * ((3 / 2 * cB) * ‖x‖ ^ (2 : ℝ)) := by
        have hball_eval : ∫ y in ball x ‖x‖, ‖x - y‖ ^ (-1 : ℝ) = (3 / 2 * cB) * ‖x‖ ^ (2 : ℝ) := by
          rw [TauCeti.integral_norm_sub_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num)
            hx_pos.le x, finrank_euclideanSpace_fin]
          dsimp only [cB]; norm_num; ring
        rw [← hball_eval]
        calc ∫ y in A, coulombKernel a (x - y) * (v y) ^ q
            ≤ ∫ y in A, (v (t • x)) ^ q * ‖x - y‖ ^ (-1 : ℝ) := by
              refine setIntegral_mono_ae_restrict (hv_sol.integrable x).integrableOn
                ((hK_int.mono_set hA_sub).const_mul _) ?_
              have hae_ne : ∀ᵐ y : EuclideanSpace ℝ (Fin 3) ∂volume, y ≠ x := by rw [ae_iff]; simp
              filter_upwards [ae_restrict_mem measurableSet_ball,
                ae_restrict_of_ae hae_ne] with y hy hyne
              have hy_dist : ‖x - y‖ < (1 - t) * ‖x‖ := by
                simpa [A, mem_ball, dist_comm, dist_eq_norm] using hy
              have hy_ge : ‖t • x - 0‖ ≤ ‖y - 0‖ := by
                rw [sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg ht_pos.le]
                linarith [norm_sub_norm_le x y]
              have hK_le : coulombKernel a (x - y) ≤ ‖x - y‖ ^ (-1 : ℝ) := by
                rw [Real.rpow_neg_one]
                exact coulombKernel_le_inv_norm ha (sub_ne_zero.mpr hyne.symm)
              rw [mul_comm ((v (t • x)) ^ q)]
              exact mul_le_mul hK_le
                (Real.rpow_le_rpow (hv_sol.pos y).le (hv_rad.antitone hy_ge) hq.le)
                (Real.rpow_nonneg (hv_sol.pos y).le q) (Real.rpow_nonneg (norm_nonneg _) _)
          _ = (v (t • x)) ^ q * ∫ y in A, ‖x - y‖ ^ (-1 : ℝ) := integral_const_mul _ _
          _ ≤ (v (t • x)) ^ q * ∫ y in ball x ‖x‖, ‖x - y‖ ^ (-1 : ℝ) :=
              mul_le_mul_of_nonneg_left (setIntegral_mono_set hK_int
                (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                (Filter.Eventually.of_forall fun _ hy ↦ hA_sub hy))
                (Real.rpow_nonneg (hv_sol.pos _).le q)
      have hexp_lt : 2 - (1 - δ) * 3 * q / s < -1 := by
        have h1 : (1 - δ) * 3 * q / s = 3 * (q + s) / (2 * s) := by
          dsimp only [δ]; field_simp [hq.ne', hs0.ne']; ring
        rw [h1]
        have : 3 < 3 * (q + s) / (2 * s) := (lt_div_iff₀ (by positivity)).mpr
          (by dsimp only [s]; linarith)
        linarith
      have hpow_le : ‖x‖ ^ (2 - (1 - δ) * 3 * q / s) ≤
          (1 - Real.exp (-1 / a))⁻¹ * coulombKernel a x := calc
        ‖x‖ ^ (2 - (1 - δ) * 3 * q / s)
            ≤ ‖x‖ ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hexp_lt.le
        _ = (1 - Real.exp (-1 / a))⁻¹ * ((1 - Real.exp (-1 / a)) / ‖x‖) := by
            rw [Real.rpow_neg_one, ← mul_div_assoc, inv_mul_cancel₀ h1exp_pos.ne', one_div]
        _ ≤ (1 - Real.exp (-1 / a))⁻¹ * coulombKernel a x := by
            rw [coulombKernel_eq_of_ne_zero ha hx_ne]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (sub_le_sub_left (Real.exp_le_exp.mpr
                (div_le_div_of_nonneg_right (neg_le_neg hx1) ha.le)) 1) hx_pos.le)
              (inv_nonneg.mpr h1exp_pos.le)
      calc ∫ y in A, coulombKernel a (x - y) * (v y) ^ q
          ≤ ((I_s / cB) ^ (q / s) * ‖x‖ ^ (-(1 - δ) * 3 * q / s)) *
              ((3 / 2 * cB) * ‖x‖ ^ (2 : ℝ)) :=
            hint_A_le.trans (mul_le_mul_of_nonneg_right hv_tx_bound (by positivity))
        _ = (I_s / cB) ^ (q / s) * (3 / 2 * cB) * ‖x‖ ^ (2 - (1 - δ) * 3 * q / s) := by
            rw [show ((I_s / cB) ^ (q / s) * ‖x‖ ^ (-(1 - δ) * 3 * q / s)) *
                  ((3 / 2 * cB) * ‖x‖ ^ (2 : ℝ)) =
                (I_s / cB) ^ (q / s) * (3 / 2 * cB) *
                  (‖x‖ ^ (2 : ℝ) * ‖x‖ ^ (-(1 - δ) * 3 * q / s)) by ring,
              ← Real.rpow_add hx_pos]; ring_nf
        _ ≤ (I_s / cB) ^ (q / s) * (3 / 2 * cB) * (1 - Real.exp (-1 / a))⁻¹ *
              coulombKernel a x := by
            rw [mul_assoc ((I_s / cB) ^ (q / s) * (3 / 2 * cB))]
            exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    -- Integral over `Aᶜ`
    have hAc_int : ∫ y in Aᶜ, coulombKernel a (x - y) * (v y) ^ q ≤
        2 * I_q * coulombKernel a x := calc
      ∫ y in Aᶜ, coulombKernel a (x - y) * (v y) ^ q
          ≤ ∫ y in Aᶜ, (2 * coulombKernel a x) * (v y) ^ q := by
            refine setIntegral_mono_on (hv_sol.integrable x).integrableOn
              (hvq_int.integrableOn.const_mul _) measurableSet_ball.compl fun y hy ↦ ?_
            have hge : (1 - t) * ‖x‖ ≤ ‖x - y‖ := by
              simpa [A, mem_compl_iff, mem_ball, dist_comm, dist_eq_norm, not_lt] using hy
            exact mul_le_mul_of_nonneg_right
              (coulombKernel_le_two_mul_of_half_norm_le ha (by nlinarith))
              (Real.rpow_nonneg (hv_sol.pos y).le q)
      _ = (2 * coulombKernel a x) * ∫ y in Aᶜ, (v y) ^ q := integral_const_mul _ _
      _ ≤ (2 * coulombKernel a x) * I_q :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral hvq_int
            (Filter.Eventually.of_forall fun y ↦ Real.rpow_nonneg (hv_sol.pos y).le q))
            (mul_nonneg zero_le_two (coulombKernel_nonneg ha.le x))
      _ = 2 * I_q * coulombKernel a x := by ring
    rw [hv_sol.eq x, ← integral_add_compl measurableSet_ball (hv_sol.integrable x)]
    exact (add_le_add hA_int hAc_int).trans_eq (by dsimp only [C_v]; ring)
  -- Transfer upper bound back from `v` to `u`
  let R : ℝ := max 2 (max (2 * ‖x₀‖) (2 * R_v))
  let C : ℝ := max 2 (max c₁⁻¹ (2 * C_v))
  refine ⟨C, lt_of_lt_of_le one_lt_two (le_max_left _ _), R,
    lt_of_lt_of_le two_pos (le_max_left _ _), fun x hxR ↦ ⟨?_, ?_⟩⟩
  · have hCinv : C⁻¹ ≤ c₁ := (inv_le_comm₀ (by linarith [le_max_left 2 (max c₁⁻¹ (2 * C_v))])
      hc₁_pos).mpr ((le_max_left _ _).trans (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_right hCinv (coulombKernel_nonneg ha.le x)).trans
      (hlow x ((le_max_left _ _).trans hxR))
  · have h2x0 : 2 * ‖x₀‖ ≤ ‖x‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hxR
    have h2Rv : 2 * R_v ≤ ‖x‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hxR
    have hsub_ge_half : (1 / 2 : ℝ) * ‖x‖ ≤ ‖x - x₀‖ := by linarith [norm_sub_norm_le x x₀]
    calc u x = v (x - x₀) := by simp [v]
      _ ≤ C_v * coulombKernel a (x - x₀) := hv_up (x - x₀) (by linarith)
      _ ≤ C_v * (2 * coulombKernel a x) :=
          mul_le_mul_of_nonneg_left
            (coulombKernel_le_two_mul_of_half_norm_le ha hsub_ge_half) hCv_nn
      _ = (2 * C_v) * coulombKernel a x := by ring
      _ ≤ C * coulombKernel a x := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (coulombKernel_nonneg ha.le x)

/-- Combined integrability, radial symmetry, radial monotonicity, and asymptotic decay for
positive solutions of the modified Coulomb integral equation belonging to
$L^{3(q-1)/2}(\mathbb{R}^3)$. -/
theorem th11 {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsIntegralSol a q u)
    (hu_mem : MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume) :
    ((∀ s : ℝ, 3 < s → MemLp u (ENNReal.ofReal s) volume) ∧
      MemLp u ∞ volume ∧
      (∀ s : ℝ, 0 < s → s ≤ 3 → ¬ MemLp u (ENNReal.ofReal s) volume)) ∧
    (∃ x₀ : EuclideanSpace ℝ (Fin 3), IsRadialDecreasingAbout x₀ u) ∧
    (∃ C : ℝ, 1 < C ∧ ∃ R : ℝ, 0 < R ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), R ≤ ‖x‖ →
        C⁻¹ * coulombKernel a x ≤ u x ∧ u x ≤ C * coulombKernel a x) :=
  ⟨th11_i ha hq hsol hu_mem, th11_ii ha hq hsol hu_mem, th11_iii ha hq hsol hu_mem⟩

/-! ### Rescaling of Scaled Integral Solutions -/

/-- Rescaling a positive pointwise solution of $u = c \mathcal{K}_a * u^q$ ($c > 0$, $q > 1$) by
$c^{1 / (q - 1)}$ produces a positive pointwise solution of the unscaled modified Coulomb integral
equation. -/
theorem isIntegralSol_rescaled {a c q : ℝ} (hc : 0 < c) (hq : 1 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hmeas : AEStronglyMeasurable u volume)
    (hpos : ∀ x, 0 < u x)
    (hint : ∀ x, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume)
    (heq : ∀ x, u x = c * ∫ y, coulombKernel a (x - y) * (u y) ^ q) :
    IsIntegralSol a q (c ^ (1 / (q - 1)) • u) := by
  let k : ℝ := c ^ (1 / (q - 1))
  have hk_pos : 0 < k := Real.rpow_pos_of_pos hc _
  have hk_pow : k ^ q = k * c := by
    dsimp only [k]
    rw [← Real.rpow_mul hc.le, ← Real.rpow_add_one hc.ne']
    congr 1; field_simp [(sub_pos.mpr hq).ne']; ring
  refine IsIntegralSol.mk' (hmeas.const_smul k) (fun x ↦ mul_pos hk_pos (hpos x))
    (fun x ↦ ?_) (fun x ↦ ?_)
  · refine ((hint x).const_mul (k ^ q)).congr (Filter.Eventually.of_forall fun y ↦ ?_)
    change k ^ q * (coulombKernel a (x - y) * (u y) ^ q) =
      coulombKernel a (x - y) * (k * u y) ^ q
    rw [Real.mul_rpow hk_pos.le (hpos y).le]; ring
  · have hconv : (fun y ↦ coulombKernel a (x - y) * ((k • u) y) ^ q) =
        fun y ↦ k ^ q * (coulombKernel a (x - y) * (u y) ^ q) := by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul, Real.mul_rpow hk_pos.le (hpos y).le]; ring
    rw [hconv, integral_const_mul, hk_pow]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [heq x]; ring

end Papers.arxiv_2607_05919

end
