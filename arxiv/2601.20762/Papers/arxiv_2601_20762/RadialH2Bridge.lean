module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Basti, D. Ferretti, A. Teta, "A
   Zero-Range Model for the Efimov Effect in the Born-Oppenheimer Approximation",
   arXiv:2601.20762 (v1), https://arxiv.org/abs/2601.20762. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20762.Defs
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.LaplacianResolvent
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TestFunction.Schwartz
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Radial $C^2(\mathbb{R}^3) \to H^2(\mathbb{R}^3)$ Sobolev Bridge

Radial regularity and $H^2(\mathbb{R}^3)$ Sobolev bridge for `Papers.arxiv_2601_20762`:

1. **Radial $C^2$ lifting**: `contDiff_comp_norm_of_derivWithin_zero` and
   `contDiff_comp_norm_of_deriv_zero` lift $C^2([0, \infty))$ profiles with vanishing right
   derivative at $0$ to $C^2(\mathbb{R}^3)$ radial functions, with explicit Laplacians
   `laplacian_comp_norm_ne_zero` and `laplacian_comp_norm_zero_of_derivWithin_zero`.
2. **Classical-to-Sobolev $H^2$ bridge**: `exists_h2_of_contDiff_memLp` embeds any $C^2$
   function $f \in L^2(\mathbb{R}^3)$ with $\Delta f \in L^2(\mathbb{R}^3)$ into `H2R3` via
   distributional integration by parts
   (`ContDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian`) and the Laplacian resolvent
   equivalence (`memSobolev_add_two_iff_neg_laplacian_add_smul`).
3. **Radial eigenmode bridge**: `exists_radialMode_h2_eigenpair` promotes an exponentially
   decaying radial $C^2([0, \infty))$ mode solving the $s$-wave ODE to a nonzero
   rotation-invariant $H^2(\mathbb{R}^3)$ eigenmode.
-/

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff Distributions ENNReal InnerProductSpace Laplacian Real
  SchwartzMap Topology

public section

namespace Papers.arxiv_2601_20762

/-! ### Radial $C^2(\mathbb{R}^3)$ Regularity and Laplacian Formulas -/

private def innerBilin : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ := innerSL ℝ

private lemma innerBilin_apply (x y : Vec3) : innerBilin x y = ⟪x, y⟫_ℝ := rfl

private lemma derivWithin_Ici_eq_deriv {φ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    derivWithin φ (Ici 0) r = deriv φ r :=
  derivWithin_of_mem_nhds (Ici_mem_nhds hr)

private lemma radial_fderiv_formula {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hφ0 : derivWithin φ (Ici 0) 0 = 0) :
    ∀ y : Vec3, HasFDerivAt (fun z : Vec3 ↦ φ ‖z‖)
      ((derivWithin φ (Ici 0) ‖y‖ / ‖y‖) • innerSL ℝ y) y := by
  intro y
  by_cases hy : y = 0
  · subst hy
    simp only [map_zero, smul_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hφ_diff : HasDerivWithinAt φ 0 (Ici 0) 0 := by
      have hd := (hφ.differentiableOn (by norm_num) 0 (by simp)).hasDerivWithinAt
      rwa [hφ0] at hd
    have hlo : (fun t : ℝ ↦ φ t - φ 0) =o[𝓝[Ici 0] 0] (fun t : ℝ ↦ t) := by
      simpa using (hasDerivWithinAt_iff_isLittleO.mp hφ_diff)
    have hnorm : Tendsto (fun z : Vec3 ↦ ‖z‖) (𝓝 0) (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_norm.tendsto' 0 0 norm_zero) (Eventually.of_forall fun z ↦ norm_nonneg z)
    have hcomp := isLittleO_norm_right.mp (hlo.comp_tendsto hnorm)
    convert hcomp using 1
    ext z
    simp
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hφ_at : ContDiffAt ℝ 2 φ ‖y‖ := hφ.contDiffAt (Ici_mem_nhds hpos)
    have hcomp := (hφ_at.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt y
      (TauCeti.hasFDerivAt_norm_of_ne hy)
    rwa [div_eq_mul_inv, mul_smul, derivWithin_Ici_eq_deriv hpos]

private lemma radial_fderiv_hasFDerivAt_zero {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hφ0 : derivWithin φ (Ici 0) 0 = 0) :
    HasFDerivAt (fun y : Vec3 ↦ (derivWithin φ (Ici 0) ‖y‖ / ‖y‖) • innerSL ℝ y)
      (derivWithin (fun t ↦ derivWithin φ (Ici 0) t) (Ici 0) 0 • innerBilin) 0 := by
  set d₁ : ℝ → ℝ := derivWithin φ (Ici 0)
  set d₂ : ℝ := derivWithin d₁ (Ici 0) 0
  have hd₁ : ContDiffOn ℝ 1 d₁ (Ici 0) := hφ.derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have hd₁_diff0 : HasDerivWithinAt d₁ d₂ (Ici 0) 0 :=
    (hd₁.differentiableOn one_ne_zero 0 (by simp)).hasDerivWithinAt
  have hlo : (fun t : ℝ ↦ d₁ t - d₂ * t) =o[𝓝[Ici 0] 0] (fun t : ℝ ↦ t) := by
    simpa [hφ0, smul_eq_mul, mul_comm] using (hasDerivWithinAt_iff_isLittleO.mp hd₁_diff0)
  have hnorm : Tendsto (fun y : Vec3 ↦ ‖y‖) (𝓝 0) (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_norm.tendsto' 0 0 norm_zero) (Eventually.of_forall fun y ↦ norm_nonneg y)
  have hlo_vec : (fun y : Vec3 ↦ d₁ ‖y‖ - d₂ * ‖y‖) =o[𝓝 0] (fun y : Vec3 ↦ y) :=
    (isLittleO_norm_right.mp (hlo.comp_tendsto hnorm)).congr'
      (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO ?_ hlo_vec
  refine IsBigO.of_bound 1 (Eventually.of_forall fun y ↦ ?_)
  simp only [zero_add, map_zero, smul_zero, sub_zero, smul_apply, one_mul]
  by_cases hy : y = 0
  · subst hy
    simp [d₁, innerBilin]
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hdiff : (d₁ ‖y‖ / ‖y‖) • innerSL ℝ y - d₂ • innerBilin y =
        (d₁ ‖y‖ / ‖y‖ - d₂) • innerSL ℝ y := by
      ext v
      simp [innerBilin_apply, sub_mul]
    rw [hdiff, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, Real.norm_eq_abs]
    refine le_of_eq ?_
    calc |d₁ ‖y‖ / ‖y‖ - d₂| * ‖y‖
        = |d₁ ‖y‖ / ‖y‖ - d₂| * |‖y‖| := by rw [abs_of_pos hpos]
      _ = |(d₁ ‖y‖ / ‖y‖ - d₂) * ‖y‖| := (abs_mul _ _).symm
      _ = |d₁ ‖y‖ - d₂ * ‖y‖| := by rw [sub_mul, div_mul_cancel₀ _ hpos.ne']

private lemma radial_fderiv_hasFDerivAt_ne_zero {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    {y : Vec3} (hy : y ≠ 0) :
    HasFDerivAt (fun z : Vec3 ↦ (derivWithin φ (Ici 0) ‖z‖ / ‖z‖) • innerSL ℝ z)
      ((derivWithin φ (Ici 0) ‖y‖ / ‖y‖) • innerBilin +
        (((derivWithin (fun t ↦ derivWithin φ (Ici 0) t) (Ici 0) ‖y‖ -
            derivWithin φ (Ici 0) ‖y‖ / ‖y‖) / ‖y‖ ^ 2) • innerSL ℝ y).smulRight
          (innerSL ℝ y)) y := by
  set d₁ : ℝ → ℝ := derivWithin φ (Ici 0)
  set d₂ : ℝ → ℝ := derivWithin d₁ (Ici 0)
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hd₁ : ContDiffOn ℝ 1 d₁ (Ici 0) := hφ.derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have hd₁_at : HasDerivAt d₁ (d₂ ‖y‖) ‖y‖ := by
    have hd := ((hd₁.differentiableOn one_ne_zero).differentiableAt (Ici_mem_nhds hpos)).hasDerivAt
    rwa [← derivWithin_Ici_eq_deriv hpos] at hd
  have hg_at : HasDerivAt (fun t : ℝ ↦ d₁ t / t)
      ((d₂ ‖y‖ * ‖y‖ - d₁ ‖y‖ * 1) / ‖y‖ ^ 2) ‖y‖ :=
    hd₁_at.div (hasDerivAt_id ‖y‖) hpos.ne'
  have hα : HasFDerivAt (fun z : Vec3 ↦ d₁ ‖z‖ / ‖z‖)
      (((d₂ ‖y‖ - d₁ ‖y‖ / ‖y‖) / ‖y‖ ^ 2) • innerSL ℝ y) y := by
    have hcomp := hg_at.comp_hasFDerivAt y (TauCeti.hasFDerivAt_norm_of_ne hy)
    refine hcomp.congr_fderiv ?_
    rw [smul_smul]
    congr 1
    field_simp [hpos.ne']
  exact hα.smul (innerBilin.hasFDerivAt)

private lemma radial_fderiv_fderiv_continuousAt_zero {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hφ0 : derivWithin φ (Ici 0) 0 = 0) :
    ContinuousAt
      (fderiv ℝ (fun y : Vec3 ↦ (derivWithin φ (Ici 0) ‖y‖ / ‖y‖) • innerSL ℝ y)) 0 := by
  set d₁ : ℝ → ℝ := derivWithin φ (Ici 0)
  set d₂ : ℝ → ℝ := derivWithin d₁ (Ici 0)
  set df : Vec3 → (Vec3 →L[ℝ] ℝ) := fun y ↦ (d₁ ‖y‖ / ‖y‖) • innerSL ℝ y
  set A₀ : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ := d₂ 0 • innerBilin
  have hd₁ : ContDiffOn ℝ 1 d₁ (Ici 0) := hφ.derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have hd₁_diff0 : HasDerivWithinAt d₁ (d₂ 0) (Ici 0) 0 :=
    (hd₁.differentiableOn one_ne_zero 0 (by simp)).hasDerivWithinAt
  have hslope : Tendsto (fun t : ℝ ↦ d₁ t / t) (𝓝[Ioi 0] 0) (𝓝 (d₂ 0)) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope.mp hd₁_diff0).mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi 0) ↦ ⟨ht.le, ht.ne'⟩)
    refine h.congr fun t ↦ ?_
    simp [slope, hφ0, div_eq_inv_mul]
  have hd₂_cont : ContinuousWithinAt d₂ (Ici 0) 0 :=
    (hd₁.derivWithin (uniqueDiffOn_Ici 0) (m := 0) le_rfl).continuousOn.continuousWithinAt
      (by simp)
  have hnorm_nhds : Tendsto (fun y : Vec3 ↦ ‖y‖) (𝓝[≠] 0) (𝓝[Ioi 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_norm.tendsto' 0 0 norm_zero).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hy ↦ norm_pos_iff.mpr hy)
  have hnorm_nhds' : Tendsto (fun y : Vec3 ↦ ‖y‖) (𝓝[≠] 0) (𝓝[Ici 0] 0) :=
    hnorm_nhds.mono_right (nhdsWithin_mono 0 fun _ ht ↦ ht.le)
  have h1 : Tendsto (fun y : Vec3 ↦ |d₁ ‖y‖ / ‖y‖ - d₂ 0|) (𝓝[≠] 0) (𝓝 0) := by
    simpa [abs_zero] using ((hslope.comp hnorm_nhds).sub_const (d₂ 0)).abs
  have h2 : Tendsto (fun y : Vec3 ↦ |d₂ ‖y‖ - d₁ ‖y‖ / ‖y‖|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((hd₂_cont.tendsto.comp hnorm_nhds').sub (hslope.comp hnorm_nhds)).abs
  have hsum : Tendsto (fun y : Vec3 ↦ |d₁ ‖y‖ / ‖y‖ - d₂ 0| + |d₂ ‖y‖ - d₁ ‖y‖ / ‖y‖|)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using h1.add h2
  rw [continuousAt_iff_punctured_nhds, (radial_fderiv_hasFDerivAt_zero hφ hφ0).fderiv,
    Metric.tendsto_nhds]
  intro ε hε
  have hsmall := hsum.eventually (Iio_mem_nhds hε)
  filter_upwards [self_mem_nhdsWithin, hsmall] with y hy hbound
  rw [dist_eq_norm, (radial_fderiv_hasFDerivAt_ne_zero hφ hy).fderiv]
  refine lt_of_le_of_lt ?_ hbound
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hy_inner : ∀ a : Vec3, (innerSL ℝ y) a = ⟪y, a⟫_ℝ := fun _ ↦ rfl
  have heval :
      ((((d₁ ‖y‖ / ‖y‖) • innerBilin +
          (((d₂ ‖y‖ - d₁ ‖y‖ / ‖y‖) / ‖y‖ ^ 2) • innerSL ℝ y).smulRight (innerSL ℝ y)) -
        A₀) v) w =
      (d₁ ‖y‖ / ‖y‖ - d₂ 0) * ⟪v, w⟫_ℝ +
        ((d₂ ‖y‖ - d₁ ‖y‖ / ‖y‖) / ‖y‖ ^ 2) * ⟪y, v⟫_ℝ * ⟪y, w⟫_ℝ := by
    simp only [A₀, sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerBilin_apply, hy_inner, smul_eq_mul]
    ring
  rw [heval, Real.norm_eq_abs]
  have hb1 : |(d₁ ‖y‖ / ‖y‖ - d₂ 0) * ⟪v, w⟫_ℝ| ≤ |d₁ ‖y‖ / ‖y‖ - d₂ 0| * (‖v‖ * ‖w‖) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v w) (abs_nonneg _)
  have hb2 : |((d₂ ‖y‖ - d₁ ‖y‖ / ‖y‖) / ‖y‖ ^ 2) * ⟪y, v⟫_ℝ * ⟪y, w⟫_ℝ| ≤
      |d₂ ‖y‖ - d₁ ‖y‖ / ‖y‖| * (‖v‖ * ‖w‖) := by
    rw [abs_mul, abs_mul, abs_div, abs_sq]
    have h12 : |⟪y, v⟫_ℝ| * |⟪y, w⟫_ℝ| ≤ (‖y‖ * ‖v‖) * (‖y‖ * ‖w‖) :=
      mul_le_mul (abs_real_inner_le_norm y v) (abs_real_inner_le_norm y w)
        (abs_nonneg _) (by positivity)
    calc |d₂ ‖y‖ - d₁ ‖y‖ / ‖y‖| / ‖y‖ ^ 2 * |⟪y, v⟫_ℝ| * |⟪y, w⟫_ℝ|
        = (|d₂ ‖y‖ - d₁ ‖y‖ / ‖y‖| / ‖y‖ ^ 2) * (|⟪y, v⟫_ℝ| * |⟪y, w⟫_ℝ|) := by ring
      _ ≤ (|d₂ ‖y‖ - d₁ ‖y‖ / ‖y‖| / ‖y‖ ^ 2) * ((‖y‖ * ‖v‖) * (‖y‖ * ‖w‖)) :=
          mul_le_mul_of_nonneg_left h12 (by positivity)
      _ = |d₂ ‖y‖ - d₁ ‖y‖ / ‖y‖| * (‖v‖ * ‖w‖) := by field_simp [hpos.ne']
  calc |(d₁ ‖y‖ / ‖y‖ - d₂ 0) * ⟪v, w⟫_ℝ +
          ((d₂ ‖y‖ - d₁ ‖y‖ / ‖y‖) / ‖y‖ ^ 2) * ⟪y, v⟫_ℝ * ⟪y, w⟫_ℝ|
      ≤ |(d₁ ‖y‖ / ‖y‖ - d₂ 0) * ⟪v, w⟫_ℝ| +
          |((d₂ ‖y‖ - d₁ ‖y‖ / ‖y‖) / ‖y‖ ^ 2) * ⟪y, v⟫_ℝ * ⟪y, w⟫_ℝ| := abs_add_le _ _
    _ ≤ |d₁ ‖y‖ / ‖y‖ - d₂ 0| * (‖v‖ * ‖w‖) + |d₂ ‖y‖ - d₁ ‖y‖ / ‖y‖| * (‖v‖ * ‖w‖) :=
        add_le_add hb1 hb2
    _ = (|d₁ ‖y‖ / ‖y‖ - d₂ 0| + |d₂ ‖y‖ - d₁ ‖y‖ / ‖y‖|) * ‖v‖ * ‖w‖ := by ring

/-- Lifting a $C^2([0, \infty))$ profile with vanishing right derivative at $0$ to a globally
$C^2(\mathbb{R}^3)$ radial function $y \mapsto \varphi(\|y\|)$. -/
theorem contDiff_comp_norm_of_derivWithin_zero {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ici 0)) (hφ0 : derivWithin φ (Ici 0) 0 = 0) :
    ContDiff ℝ 2 (fun y : Vec3 ↦ φ ‖y‖) := by
  set df : Vec3 → (Vec3 →L[ℝ] ℝ) := fun y ↦ (derivWithin φ (Ici 0) ‖y‖ / ‖y‖) • innerSL ℝ y
  have h1 : ∀ y, HasFDerivAt (fun z : Vec3 ↦ φ ‖z‖) (df y) y :=
    radial_fderiv_formula hφ hφ0
  have hdiff : Differentiable ℝ (fun z : Vec3 ↦ φ ‖z‖) := fun y ↦ (h1 y).differentiableAt
  have hfderiv : fderiv ℝ (fun z : Vec3 ↦ φ ‖z‖) = df := funext fun y ↦ (h1 y).fderiv
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨hdiff, fun h ↦ by simp at h, ?_⟩
  rw [hfderiv, show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun y ↦ ?_, fun h ↦ by simp at h, contDiff_zero.mpr (continuous_iff_continuousAt.mpr ?_)⟩
  · by_cases hy : y = 0
    · subst hy
      exact (radial_fderiv_hasFDerivAt_zero hφ hφ0).differentiableAt
    · exact (radial_fderiv_hasFDerivAt_ne_zero hφ hy).differentiableAt
  · intro y
    by_cases hy : y = 0
    · subst hy
      exact radial_fderiv_fderiv_continuousAt_zero hφ hφ0
    · have hcont : ContDiffAt ℝ 2 (fun z : Vec3 ↦ φ ‖z‖) y :=
        (hφ.contDiffAt (Ici_mem_nhds (norm_pos_iff.mpr hy))).comp y (contDiffAt_norm ℝ hy)
      have hcont1 : ContDiffAt ℝ 1 (fderiv ℝ (fun z : Vec3 ↦ φ ‖z‖)) y :=
        hcont.fderiv_right (by norm_num)
      have hcont0 : ContinuousAt (fderiv ℝ (fderiv ℝ (fun z : Vec3 ↦ φ ‖z‖))) y :=
        (hcont1.fderiv_right (m := 0) le_rfl).continuousAt
      simpa [hfderiv] using hcont0

/-- Lifting a globally $C^2(\mathbb{R})$ profile with $\varphi'(0) = 0$ to a globally
$C^2(\mathbb{R}^3)$ radial function $y \mapsto \varphi(\|y\|)$. -/
theorem contDiff_comp_norm_of_deriv_zero {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφ0 : deriv φ 0 = 0) :
    ContDiff ℝ 2 (fun y : Vec3 ↦ φ ‖y‖) := by
  refine contDiff_comp_norm_of_derivWithin_zero hφ.contDiffOn ?_
  have hd := (hφ.differentiable (by norm_num) 0).hasDerivAt.hasDerivWithinAt (s := Ici 0)
  rw [hd.derivWithin (uniqueDiffWithinAt_Ici 0), hφ0]

/-- Radial Laplacian at the origin when $\varphi'(0^+) = 0$:
$\Delta(\varphi(\|\cdot\|))(0) = 3 \varphi''(0^+)$. -/
theorem laplacian_comp_norm_zero_of_derivWithin_zero {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ici 0)) (hφ0 : derivWithin φ (Ici 0) 0 = 0) :
    Δ (fun y : Vec3 ↦ φ ‖y‖) 0 =
      3 * derivWithin (fun t ↦ derivWithin φ (Ici 0) t) (Ici 0) 0 := by
  have hfderiv : fderiv ℝ (fun y : Vec3 ↦ φ ‖y‖) =
      fun y ↦ (derivWithin φ (Ici 0) ‖y‖ / ‖y‖) • innerSL ℝ y :=
    funext (fun y ↦ (radial_fderiv_formula hφ hφ0 y).fderiv)
  rw [TauCeti.laplacian_eq_traceL, hfderiv, (radial_fderiv_hasFDerivAt_zero hφ hφ0).fderiv,
    TauCeti.traceL_apply]
  simp [innerBilin_apply]

/-- Radial Laplacian away from the origin on $\mathbb{R}^3$:
$\Delta(\varphi(\|\cdot\|))(y) = \varphi''(\|y\|) + \frac{2}{\|y\|}\varphi'(\|y\|)$ for
$y \neq 0$. -/
theorem laplacian_comp_norm_ne_zero {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    {y : Vec3} (hy : y ≠ 0) :
    Δ (fun z : Vec3 ↦ φ ‖z‖) y = deriv (deriv φ) ‖y‖ + 2 * deriv φ ‖y‖ / ‖y‖ := by
  have h_at : ContDiffAt ℝ 2 φ ‖y‖ := hφ.contDiffAt (Ici_mem_nhds (norm_pos_iff.mpr hy))
  have h := h_at.laplacian_comp_norm hy
  have hdim : (Module.finrank ℝ Vec3 : ℝ) = 3 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  rw [hdim] at h
  norm_num at h
  exact h

/-! ### Classical $C^2 \cap L^2$ to $H^2(\mathbb{R}^3)$ Bridge -/

private lemma laplacian_comp_clm {G₁ G₂ : Type*}
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    (L : G₁ →L[ℝ] G₂) {u : Vec3 → G₁} (hu : ContDiff ℝ 2 u) (x : Vec3) :
    Δ (L ∘ u) x = L (Δ u x) := by
  set b := stdOrthonormalBasis ℝ Vec3
  have hu1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_right (by norm_num)).differentiable one_ne_zero x)
  have hLu : ContDiff ℝ 2 (L ∘ u) := L.contDiff.comp hu
  have hLu1 : DifferentiableAt ℝ (fderiv ℝ (L ∘ u)) x :=
    ((hLu.fderiv_right (by norm_num)).differentiable one_ne_zero x)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hLu1,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hu1, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfd : (fun z ↦ fderiv ℝ (L ∘ u) z (b i)) = fun z ↦ L (fderiv ℝ u z (b i)) := by
    ext z
    have hcomp := (L.hasFDerivAt.comp z (hu.differentiable (by norm_num) z).hasFDerivAt).fderiv
    simp [hcomp]
  rw [hfd]
  have hdiff1 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ u z (b i)) x :=
    hu1.clm_apply (differentiableAt_const (b i))
  have hcomp2 := (L.hasFDerivAt.comp x hdiff1.hasFDerivAt).fderiv
  change fderiv ℝ (L ∘ fun z ↦ fderiv ℝ u z (b i)) x (b i) = _
  rw [hcomp2]
  rfl

private lemma integral_laplacian_schwartz_eq {f : Vec3 → ℂ} (hf : ContDiff ℝ 2 f)
    (ψ : 𝓢(Vec3, ℂ)) (hsupp : HasCompactSupport (ψ : Vec3 → ℂ)) :
    ∫ x, Δ (ψ : Vec3 → ℂ) x * f x ∂volume = ∫ x, ψ x * Δ f x ∂volume := by
  set ψ_re : 𝓢(Vec3, ℝ) := ψ.postcompCLM Complex.reCLM
  set ψ_im : 𝓢(Vec3, ℝ) := ψ.postcompCLM Complex.imCLM
  have hψ_re_eq : (ψ_re : Vec3 → ℝ) = Complex.reCLM ∘ (ψ : Vec3 → ℂ) := rfl
  have hψ_im_eq : (ψ_im : Vec3 → ℝ) = Complex.imCLM ∘ (ψ : Vec3 → ℂ) := rfl
  have hsupp_re : HasCompactSupport (ψ_re : Vec3 → ℝ) := by
    rw [hψ_re_eq]
    exact hsupp.comp_left Complex.reCLM.map_zero
  have hsupp_im : HasCompactSupport (ψ_im : Vec3 → ℝ) := by
    rw [hψ_im_eq]
    exact hsupp.comp_left Complex.imCLM.map_zero
  set χ_re : 𝓓((⊤ : Opens Vec3), ℝ) := ψ_re.toTestFunction hsupp_re (subset_univ _)
  set χ_im : 𝓓((⊤ : Opens Vec3), ℝ) := ψ_im.toTestFunction hsupp_im (subset_univ _)
  have hχ_re_eq : (χ_re : Vec3 → ℝ) = Complex.reCLM ∘ (ψ : Vec3 → ℂ) := by
    rw [← hψ_re_eq]
    exact SchwartzMap.coe_toTestFunction ψ_re hsupp_re (subset_univ _)
  have hχ_im_eq : (χ_im : Vec3 → ℝ) = Complex.imCLM ∘ (ψ : Vec3 → ℂ) := by
    rw [← hψ_im_eq]
    exact SchwartzMap.coe_toTestFunction ψ_im hsupp_im (subset_univ _)
  have hΔ_re_eq : ∀ x : Vec3, Δ (χ_re : Vec3 → ℝ) x = (Δ (ψ : Vec3 → ℂ) x).re := by
    intro x
    rw [hχ_re_eq, laplacian_comp_clm Complex.reCLM (ψ.smooth 2) x]
    rfl
  have hΔ_im_eq : ∀ x : Vec3, Δ (χ_im : Vec3 → ℝ) x = (Δ (ψ : Vec3 → ℂ) x).im := by
    intro x
    rw [hχ_im_eq, laplacian_comp_clm Complex.imCLM (ψ.smooth 2) x]
    rfl
  have hΔψ : ∀ x : Vec3, Δ (ψ : Vec3 → ℂ) x =
      ((Δ (χ_re : Vec3 → ℝ) x : ℝ) : ℂ) + Complex.I * ((Δ (χ_im : Vec3 → ℝ) x : ℝ) : ℂ) := by
    intro x
    rw [hΔ_re_eq x, hΔ_im_eq x, mul_comm Complex.I]
    exact (Complex.re_add_im (Δ (ψ : Vec3 → ℂ) x)).symm
  have hψ_split : ∀ x : Vec3, ψ x =
      ((χ_re : Vec3 → ℝ) x : ℂ) + Complex.I * ((χ_im : Vec3 → ℝ) x : ℂ) := by
    intro x
    have hre : (χ_re : Vec3 → ℝ) x = (ψ x).re := by rw [hχ_re_eq]; rfl
    have him : (χ_im : Vec3 → ℝ) x = (ψ x).im := by rw [hχ_im_eq]; rfl
    rw [hre, him, mul_comm Complex.I]
    exact (Complex.re_add_im (ψ x)).symm
  have hΔ_cont_re : Continuous (Δ (χ_re : Vec3 → ℝ)) :=
    contDiff_zero.mp (χ_re.contDiff.laplacian (m := 0) (by norm_num))
  have hΔ_cont_im : Continuous (Δ (χ_im : Vec3 → ℝ)) :=
    contDiff_zero.mp (χ_im.contDiff.laplacian (m := 0) (by norm_num))
  have hint1_re : Integrable (fun x ↦ Δ (χ_re : Vec3 → ℝ) x • f x) volume := by
    have hcont : Continuous (fun x ↦ Δ (χ_re : Vec3 → ℝ) x • f x) := hΔ_cont_re.smul hf.continuous
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.laplacian χ_re.hasCompactSupport).smul_right
  have hint1_im : Integrable (fun x ↦ Complex.I * (Δ (χ_im : Vec3 → ℝ) x • f x)) volume := by
    have hcont : Continuous (fun x ↦ Δ (χ_im : Vec3 → ℝ) x • f x) := hΔ_cont_im.smul hf.continuous
    exact (hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.laplacian χ_im.hasCompactSupport).smul_right).const_mul Complex.I
  have hint2_re : Integrable (fun x ↦ (χ_re : Vec3 → ℝ) x • Δ f x) volume := by
    have hcont : Continuous (fun x ↦ (χ_re : Vec3 → ℝ) x • Δ f x) :=
      χ_re.continuous.smul hf.continuous_laplacian
    exact hcont.integrable_of_hasCompactSupport χ_re.hasCompactSupport.smul_right
  have hint2_im : Integrable (fun x ↦ Complex.I * ((χ_im : Vec3 → ℝ) x • Δ f x)) volume := by
    have hcont : Continuous (fun x ↦ (χ_im : Vec3 → ℝ) x • Δ f x) :=
      χ_im.continuous.smul hf.continuous_laplacian
    exact (hcont.integrable_of_hasCompactSupport χ_im.hasCompactSupport.smul_right).const_mul
      Complex.I
  have hibp_re := hf.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
    (μ := volume) χ_re
  have hibp_im := hf.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
    (μ := volume) χ_im
  calc ∫ x, Δ (ψ : Vec3 → ℂ) x * f x ∂volume
      = ∫ x, (Δ (χ_re : Vec3 → ℝ) x • f x +
          Complex.I * (Δ (χ_im : Vec3 → ℝ) x • f x)) ∂volume := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [hΔψ x, Complex.real_smul, Complex.real_smul]
        ring
    _ = (∫ x, Δ (χ_re : Vec3 → ℝ) x • f x ∂volume) +
          Complex.I * (∫ x, Δ (χ_im : Vec3 → ℝ) x • f x ∂volume) := by
        rw [integral_add hint1_re hint1_im, integral_const_mul]
    _ = (∫ x, (χ_re : Vec3 → ℝ) x • Δ f x ∂volume) +
          Complex.I * (∫ x, (χ_im : Vec3 → ℝ) x • Δ f x ∂volume) := by
        rw [hibp_re, hibp_im]
    _ = ∫ x, ((χ_re : Vec3 → ℝ) x • Δ f x +
          Complex.I * ((χ_im : Vec3 → ℝ) x • Δ f x)) ∂volume := by
        rw [integral_add hint2_re hint2_im, integral_const_mul]
    _ = ∫ x, ψ x * Δ f x ∂volume := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [hψ_split x, Complex.real_smul, Complex.real_smul]
        ring

private lemma laplacian_toTemperedDistribution_eq_of_contDiff {f : Vec3 → ℂ}
    (hf : ContDiff ℝ 2 f) (hfL2 : MemLp f 2 (volume : Measure Vec3))
    (hΔL2 : MemLp (Δ f) 2 (volume : Measure Vec3)) :
    Δ (hfL2.toLp f : 𝓢'(Vec3, ℂ)) = (hΔL2.toLp (Δ f) : 𝓢'(Vec3, ℂ)) := by
  ext φ
  have hfun : (fun ψ : 𝓢(Vec3, ℂ) ↦ (Δ (hfL2.toLp f : 𝓢'(Vec3, ℂ))) ψ) =
      (fun ψ : 𝓢(Vec3, ℂ) ↦ (hΔL2.toLp (Δ f) : 𝓢'(Vec3, ℂ)) ψ) := by
    refine Continuous.ext_on (SchwartzMap.dense_hasCompactSupport (E := Vec3) (F := ℂ))
      (Δ (hfL2.toLp f : 𝓢'(Vec3, ℂ))).continuous
      ((hΔL2.toLp (Δ f) : 𝓢'(Vec3, ℂ))).continuous ?_
    intro ψ hsupp
    change (Δ (hfL2.toLp f : 𝓢'(Vec3, ℂ))) ψ = (hΔL2.toLp (Δ f) : 𝓢'(Vec3, ℂ)) ψ
    rw [TemperedDistribution.laplacian_apply_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply]
    have hlhs : ∫ x, (Δ ψ) x • (hfL2.toLp f) x ∂volume =
        ∫ x, Δ (ψ : Vec3 → ℂ) x * f x ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hfL2.coeFn_toLp] with x hx
      rw [SchwartzMap.laplacian_apply, smul_eq_mul, hx]
    have hrhs : ∫ x, ψ x • (hΔL2.toLp (Δ f)) x ∂volume = ∫ x, ψ x * Δ f x ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hΔL2.coeFn_toLp] with x hx
      rw [smul_eq_mul, hx]
    rw [hlhs, hrhs]
    exact integral_laplacian_schwartz_eq hf ψ hsupp
  exact congr_fun hfun φ

/-- Embeds a $C^2(\mathbb{R}^3; \mathbb{C})$ function $f \in L^2(\mathbb{R}^3)$ with
$\Delta f \in L^2(\mathbb{R}^3)$ into `H2R3`, identifying its `L2R3` inclusion representative
with $f$ and its distributional Laplacian with $\Delta f$. -/
theorem exists_h2_of_contDiff_memLp {f : Vec3 → ℂ} (hf : ContDiff ℝ 2 f)
    (hfL2 : MemLp f 2 (volume : Measure Vec3))
    (hΔL2 : MemLp (Δ f) 2 (volume : Measure Vec3)) :
    ∃ (ψ : H2R3) (fLap : L2R3),
      (ψ : 𝓢'(Vec3, ℂ)) = (hfL2.toLp f : 𝓢'(Vec3, ℂ)) ∧
      (BesselPotentialSpace.inclusionLp (by norm_num : (0 : ℝ) ≤ 2) ψ : Vec3 → ℂ) =ᵐ[volume] f ∧
      (fLap : Vec3 → ℂ) =ᵐ[volume] Δ f ∧
      (fLap : 𝓢'(Vec3, ℂ)) = Δ (ψ : 𝓢'(Vec3, ℂ)) := by
  set fLp : L2R3 := hfL2.toLp f
  set fLap : L2R3 := hΔL2.toLp (Δ f)
  have hΔ : Δ (fLp : 𝓢'(Vec3, ℂ)) = (fLap : 𝓢'(Vec3, ℂ)) :=
    laplacian_toTemperedDistribution_eq_of_contDiff hf hfL2 hΔL2
  have hmem0 : TemperedDistribution.MemSobolev 0 2
      (-Δ (fLp : 𝓢'(Vec3, ℂ)) + (1 : ℝ) • (fLp : 𝓢'(Vec3, ℂ))) := by
    rw [hΔ, one_smul, neg_add_eq_sub, ← Lp.toTemperedDistribution_sub]
    exact TemperedDistribution.memSobolev_zero_iff.mpr ⟨fLp - fLap, rfl⟩
  have hmem2 : TemperedDistribution.MemSobolev 2 2 (fLp : 𝓢'(Vec3, ℂ)) := by
    rw [show (2 : ℝ) = 0 + 2 by norm_num]
    exact (TemperedDistribution.memSobolev_add_two_iff_neg_laplacian_add_smul (c := 1) (s := 0)
      one_pos).mpr hmem0
  refine ⟨hmem2.toBesselPotentialSpace, fLap, hmem2.toBesselPotentialSpace_toDistr, ?_,
    hΔL2.coeFn_toLp, ?_⟩
  · have hincl : BesselPotentialSpace.inclusionLp (by norm_num : (0 : ℝ) ≤ 2)
        hmem2.toBesselPotentialSpace = fLp := by
      rw [BesselPotentialSpace.inclusionLp_eq_iff, hmem2.toBesselPotentialSpace_toDistr]
    rw [hincl]
    exact hfL2.coeFn_toLp
  · rw [hmem2.toBesselPotentialSpace_toDistr, hΔ]

/-! ### Radial $s$-Wave Eigenmode to $H^2(\mathbb{R}^3)$ Eigenpair Bridge -/

private lemma exists_abs_boEffectivePotential_le {ν : ℝ} (hν : 0 < ν) (c : ThreeBodyCutoff) :
    ∃ M : ℝ, ∀ r ≥ 0, |boEffectivePotential ν c r| ≤ M := by
  set g : ℝ → ℝ := fun r ↦ Real.lambertW (Real.exp (c.θ r)) - c.θ r
  have hg0 : g 0 = 0 := by simp [g, c.at_zero]
  have hg_deriv : HasDerivAt g (-deriv c.θ 0 / 2) 0 := by
    have hθ : HasDerivAt c.θ (deriv c.θ 0) 0 :=
      ((c.smooth.differentiable (by simp)) 0).hasDerivAt
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (c.θ r)) (Real.exp 1 * deriv c.θ 0) 0 := by
      have h1 := (Real.hasDerivAt_exp (c.θ 0)).comp 0 hθ
      rwa [c.at_zero] at h1
    have hW_gt : -Real.exp (-1) < Real.exp 1 :=
      (neg_lt_zero.mpr (Real.exp_pos (-1))).trans (Real.exp_pos 1)
    have hW0 : HasDerivAt Real.lambertW (Real.exp (-1) / 2) (Real.exp (c.θ 0)) := by
      rw [c.at_zero]
      have h1 := Real.hasDerivAt_lambertW hW_gt
      rw [Real.lambertW_exp_one] at h1
      norm_num at h1
      exact h1
    refine ((hW0.comp 0 hexp).sub hθ).congr_deriv ?_
    have hexp_mul : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    calc (Real.exp (-1) / 2) * (Real.exp 1 * deriv c.θ 0) - deriv c.θ 0
        = ((Real.exp (-1) * Real.exp 1) / 2 - 1) * deriv c.θ 0 := by ring
      _ = -deriv c.θ 0 / 2 := by rw [hexp_mul]; ring
  have hslope : Tendsto (fun r : ℝ ↦ g r / r) (𝓝[≠] 0) (𝓝 (-deriv c.θ 0 / 2)) := by
    simpa [g, hg0, div_eq_inv_mul] using hg_deriv.tendsto_slope_zero
  have hnear : ∀ᶠ r : ℝ in 𝓝[≠] 0, |g r / r| < |deriv c.θ 0 / 2| + 1 := by
    refine hslope.abs.eventually (Iio_mem_nhds ?_)
    rw [neg_div, abs_neg]
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  set δ₀ : ℝ := min δ c.r₀
  have hδ₀ : 0 < δ₀ := lt_min hδ_pos c.hr₀
  have hcont_g : Continuous g := by
    refine Continuous.sub ?_ c.smooth.continuous
    rw [continuous_iff_continuousAt]
    intro r
    have hexp_gt : -Real.exp (-1) < Real.exp (c.θ r) :=
      (neg_lt_zero.mpr (Real.exp_pos (-1))).trans (Real.exp_pos _)
    exact (Real.continuousAt_lambertW hexp_gt).comp (f := fun t : ℝ ↦ Real.exp (c.θ t))
      (Real.continuous_exp.comp c.smooth.continuous).continuousAt
  have hcont_V : ContinuousOn (fun r : ℝ ↦ |boEffectivePotential ν c r|) (Icc δ₀ c.r₀) := by
    refine ContinuousOn.abs ?_
    have heq : EqOn (boEffectivePotential ν c) (fun r ↦ -(g r ^ 2) / (ν * r ^ 2)) (Icc δ₀ c.r₀) :=
      fun r hr ↦ boEffectivePotential_of_ne_zero ν c (lt_of_lt_of_le hδ₀ hr.1).ne'
    refine ContinuousOn.congr ?_ heq
    refine (hcont_g.pow 2).neg.continuousOn.div ?_ fun r hr ↦ ?_
    · fun_prop
    · exact mul_ne_zero hν.ne' (pow_ne_zero 2 (lt_of_lt_of_le hδ₀ hr.1).ne')
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hcont_V
  set M₀ : ℝ := (deriv c.θ 0) ^ 2 / (4 * ν)
  set M_near : ℝ := (|deriv c.θ 0 / 2| + 1) ^ 2 / ν
  set M_far : ℝ := (Real.lambertW 1) ^ 2 / (ν * c.r₀ ^ 2)
  refine ⟨max (max M₀ M_near) (max M₁ M_far), fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [boEffectivePotential_zero, abs_div, abs_neg, abs_sq, abs_of_pos (by positivity : 0 < 4 * ν)]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  · rcases lt_or_ge r δ₀ with hlt | hge
    · have hmem : r ∈ Metric.ball (0 : ℝ) δ ∩ ({0} : Set ℝ)ᶜ := by
        refine ⟨?_, hr_pos.ne'⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]
        exact lt_of_lt_of_le hlt (min_le_left _ _)
      have hgr : |g r / r| ≤ |deriv c.θ 0 / 2| + 1 := (hδ hmem).le
      rw [boEffectivePotential_of_ne_zero ν c hr_pos.ne']
      have hrew : |-(g r ^ 2) / (ν * r ^ 2)| = (g r / r) ^ 2 / ν := by
        rw [abs_div, abs_neg, abs_sq, abs_of_pos (mul_pos hν (sq_pos_of_pos hr_pos)), div_pow]
        ring
      rw [hrew]
      refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
      have hsq : (g r / r) ^ 2 ≤ (|deriv c.θ 0 / 2| + 1) ^ 2 := by
        rw [← sq_abs (g r / r)]
        exact pow_le_pow_left₀ (abs_nonneg _) hgr 2
      exact div_le_div_of_nonneg_right hsq hν.le
    · rcases le_or_gt r c.r₀ with hle | hgt
      · exact le_trans (hM₁ ⟨r, ⟨hge, hle⟩, rfl⟩)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      · rw [boEffectivePotential_of_ne_zero ν c hr_pos.ne', c.support_bound r hgt.le,
          Real.exp_zero, sub_zero, abs_div, abs_neg, abs_sq,
          abs_of_pos (mul_pos hν (sq_pos_of_pos hr_pos))]
        refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
        have hden : ν * c.r₀ ^ 2 ≤ ν * r ^ 2 :=
          mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [c.hr₀]) hgt.le) hν.le
        exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hν (sq_pos_of_pos c.hr₀)) hden

/-- Promotes a $C^2([0, \infty))$ exponentially decaying radial $s$-wave mode solving the radial
eigenvalue equation on $(0, \infty)$ and at $0$ to a nonzero rotation-invariant $H^2(\mathbb{R}^3)$
eigenmode. -/
theorem exists_radialMode_h2_eigenpair (p : MassParams) (c : ThreeBodyCutoff) {E_BO : ℝ}
    (hE : E_BO < 0) {ζ : ℝ → ℝ} (hζ_cd : ContDiffOn ℝ 2 ζ (Ici 0))
    (hζ_deriv0 : derivWithin ζ (Ici 0) 0 = 0) (hζ_ne : ∃ r ∈ Ioi (0 : ℝ), ζ r ≠ 0)
    (hζ_ode : ∀ r ∈ Ioi (0 : ℝ),
      -deriv (deriv ζ) r - (2 / r) * deriv ζ r +
        p.reducedMassY * boEffectivePotential p.reducedMassX c r * ζ r =
      p.reducedMassY * E_BO * ζ r)
    (hζ_ode0 :
      -(p.reducedMassY)⁻¹ * (3 * derivWithin (fun t ↦ derivWithin ζ (Ici 0) t) (Ici 0) 0) +
        boEffectivePotential p.reducedMassX c 0 * ζ 0 = E_BO * ζ 0)
    {r₀ C lam : ℝ} (_hr₀ : 0 < r₀) (hlam : 0 < lam)
    (hζ_decay : ∀ r > r₀, |ζ r| ≤ C * Real.exp (-lam * r)) :
    ∃ ψ : H2R3,
      E_BO < 0 ∧
      ψ ≠ 0 ∧
      (∃ fLap : L2R3,
        (fLap : 𝓢'(Vec3, ℂ)) = Δ (ψ : 𝓢'(Vec3, ℂ)) ∧
        ∀ᵐ y : Vec3 ∂volume,
          -(p.reducedMassY : ℂ)⁻¹ * fLap y +
            (boEffectivePotential p.reducedMassX c ‖y‖ : ℂ) *
              (BesselPotentialSpace.inclusionLp (by norm_num : (0 : ℝ) ≤ 2) ψ : Vec3 → ℂ) y =
          (E_BO : ℂ) *
            (BesselPotentialSpace.inclusionLp (by norm_num : (0 : ℝ) ≤ 2) ψ : Vec3 → ℂ) y) ∧
      (BesselPotentialSpace.inclusionLp (by norm_num : (0 : ℝ) ≤ 2) ψ : Vec3 → ℂ) =ᵐ[volume]
        (fun y ↦ (ζ ‖y‖ : ℂ)) ∧
      ∀ Q : Vec3 ≃ₗᵢ[ℝ] Vec3,
        (fun y ↦
          (BesselPotentialSpace.inclusionLp (by norm_num : (0 : ℝ) ≤ 2) ψ : Vec3 → ℂ) (Q y))
          =ᵐ[volume]
          (BesselPotentialSpace.inclusionLp (by norm_num : (0 : ℝ) ≤ 2) ψ : Vec3 → ℂ) := by
  set fR : Vec3 → ℝ := fun y ↦ ζ ‖y‖
  set f : Vec3 → ℂ := fun y ↦ (fR y : ℂ)
  have hfR_cd : ContDiff ℝ 2 fR := contDiff_comp_norm_of_derivWithin_zero hζ_cd hζ_deriv0
  have hf_cd : ContDiff ℝ 2 f := Complex.ofRealCLM.contDiff.comp hfR_cd
  have hdec : f =O[cocompact Vec3] fun y : Vec3 ↦ Real.exp (-(lam * ‖y‖)) := by
    refine IsBigO.of_bound (max |C| 0) ?_
    have hmem : (Metric.closedBall (0 : Vec3) r₀)ᶜ ∈ cocompact Vec3 :=
      (isCompact_closedBall (0 : Vec3) r₀).compl_mem_cocompact
    filter_upwards [hmem] with y hy
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, ← neg_mul]
    exact (hζ_decay ‖y‖ hy).trans
      (mul_le_mul_of_nonneg_right (le_trans (le_abs_self C) (le_max_left _ _)) (Real.exp_pos _).le)
  have hfL2 : MemLp f 2 (volume : Measure Vec3) :=
    hf_cd.continuous.memLp_of_isBigO_exp_neg_mul_norm hlam hdec 2
  have hΔ_point : ∀ y : Vec3, Δ f y =
      (p.reducedMassY : ℂ) * ((boEffectivePotential p.reducedMassX c ‖y‖ : ℂ) - (E_BO : ℂ)) *
        f y := by
    intro y
    have hclm : Δ f y = ((Δ fR y : ℝ) : ℂ) := laplacian_comp_clm Complex.ofRealCLM hfR_cd y
    rw [hclm]
    have hR : Δ fR y =
        p.reducedMassY * (boEffectivePotential p.reducedMassX c ‖y‖ - E_BO) * fR y := by
      by_cases hy : y = 0
      · subst hy
        rw [norm_zero, laplacian_comp_norm_zero_of_derivWithin_zero hζ_cd hζ_deriv0]
        have hμ : p.reducedMassY ≠ 0 := p.reducedMassY_pos.ne'
        have h3 := congrArg (fun t ↦ p.reducedMassY * t) hζ_ode0
        have h3' : -(p.reducedMassY * ((p.reducedMassY)⁻¹ *
            (3 * derivWithin (fun t ↦ derivWithin ζ (Ici 0) t) (Ici 0) 0))) +
            p.reducedMassY * boEffectivePotential p.reducedMassX c 0 * ζ 0 =
            p.reducedMassY * E_BO * ζ 0 := by
          linarith
        rw [← mul_assoc, mul_inv_cancel₀ hμ, one_mul] at h3'
        dsimp only [fR]
        rw [norm_zero]
        linarith
      · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        rw [laplacian_comp_norm_ne_zero hζ_cd hy]
        have hode := hζ_ode ‖y‖ hpos
        rw [show (2 / ‖y‖) * deriv ζ ‖y‖ = 2 * deriv ζ ‖y‖ / ‖y‖ by ring] at hode
        linarith
    rw [hR]
    push_cast
    ring
  obtain ⟨M, hM⟩ := exists_abs_boEffectivePotential_le p.reducedMassX_pos c
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl)
  have hΔL2 : MemLp (Δ f) 2 (volume : Measure Vec3) := by
    refine (hfL2.const_mul ((p.reducedMassY * (M + |E_BO|) : ℝ) : ℂ)).mono
      hf_cd.continuous_laplacian.aestronglyMeasurable ?_
    filter_upwards with y
    rw [hΔ_point y, norm_mul, norm_mul, norm_mul]
    have hμ : ‖(p.reducedMassY : ℂ)‖ = p.reducedMassY := by
      rw [Complex.norm_real, Real.norm_of_nonneg p.reducedMassY_pos.le]
    have hV : ‖(boEffectivePotential p.reducedMassX c ‖y‖ : ℂ) - (E_BO : ℂ)‖ ≤ M + |E_BO| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (hM ‖y‖ (norm_nonneg y)) le_rfl)
    have hC : ‖((p.reducedMassY * (M + |E_BO|) : ℝ) : ℂ)‖ = p.reducedMassY * (M + |E_BO|) := by
      rw [Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg p.reducedMassY_pos.le (add_nonneg hM0 (abs_nonneg _)))]
    rw [hμ, hC]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hV p.reducedMassY_pos.le) (norm_nonneg _)
  obtain ⟨ψ, fLap, _, hψ_ae, hLap_ae, hLap_dist⟩ := exists_h2_of_contDiff_memLp hf_cd hfL2 hΔL2
  refine ⟨ψ, hE, ?_, ⟨fLap, hLap_dist, ?_⟩, hψ_ae, ?_⟩
  · intro hψ0
    subst hψ0
    have hzero : (fun _ : Vec3 ↦ (0 : ℂ)) =ᵐ[volume] f := by
      have hz := Lp.coeFn_zero ℂ 2 (volume : Measure Vec3)
      have hincl0 : BesselPotentialSpace.inclusionLp (by norm_num : (0 : ℝ) ≤ 2) (0 : H2R3) = 0 :=
        map_zero _
      rw [hincl0] at hψ_ae
      exact hz.symm.trans hψ_ae
    obtain ⟨r, hr_pos, hr_ne⟩ := hζ_ne
    set y₀ : Vec3 := EuclideanSpace.single (0 : Fin 3) r
    have hy₀_norm : ‖y₀‖ = r := by
      change ‖(PiLp.single 2 (0 : Fin 3) r : EuclideanSpace ℝ (Fin 3))‖ = r
      rw [PiLp.norm_single, Real.norm_of_nonneg hr_pos.le]
    have hU_open : IsOpen {y : Vec3 | f y ≠ 0} := isOpen_ne.preimage hf_cd.continuous
    have hU_ne : {y : Vec3 | f y ≠ 0}.Nonempty :=
      ⟨y₀, by simp [f, fR, hy₀_norm, hr_ne]⟩
    have hpos_meas : 0 < volume {y : Vec3 | f y ≠ 0} :=
      hU_open.measure_pos volume hU_ne
    have hnull : volume {y : Vec3 | ¬((0 : ℂ) = f y)} = 0 := ae_iff.mp hzero
    have hsub : {y : Vec3 | f y ≠ 0} ⊆ {y : Vec3 | ¬((0 : ℂ) = f y)} := fun _ hy h0 ↦ hy h0.symm
    have hzero_meas : volume {y : Vec3 | f y ≠ 0} = 0 := measure_mono_null hsub hnull
    exact hpos_meas.ne' hzero_meas
  · filter_upwards [hψ_ae, hLap_ae] with y hyψ hyLap
    rw [hyψ, hyLap, hΔ_point y]
    have hμ : (p.reducedMassY : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.reducedMassY_pos.ne'
    field_simp [hμ]
    ring
  · intro Q
    have hcomp := Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp hψ_ae
    refine hcomp.trans ?_
    refine EventuallyEq.trans ?_ hψ_ae.symm
    exact Eventually.of_forall fun y ↦ by simp [f, fR, Q.norm_map]

/-- Corollary packaging `exists_radialMode_h2_eigenpair` as `IsSlowHamiltonianEigenpair` together
with $L^2(\mathbb{R}^3)$ agreement with $y \mapsto \zeta(\|y\|)$ and radial symmetry. -/
theorem exists_slowHamiltonianEigenpair_of_radialMode (p : MassParams) (c : ThreeBodyCutoff)
    {E_BO : ℝ} (hE : E_BO < 0) {ζ : ℝ → ℝ}
    (hζ_cd : ContDiffOn ℝ 2 ζ (Ici 0)) (hζ_deriv0 : derivWithin ζ (Ici 0) 0 = 0)
    (hζ_ne : ∃ r ∈ Ioi (0 : ℝ), ζ r ≠ 0)
    (hζ_ode : ∀ r ∈ Ioi (0 : ℝ),
      -deriv (deriv ζ) r - (2 / r) * deriv ζ r +
        p.reducedMassY * boEffectivePotential p.reducedMassX c r * ζ r =
        p.reducedMassY * E_BO * ζ r)
    (hζ_ode0 :
      -(p.reducedMassY)⁻¹ *
          (3 * derivWithin (fun t ↦ derivWithin ζ (Ici 0) t) (Ici 0) 0) +
        boEffectivePotential p.reducedMassX c 0 * ζ 0 = E_BO * ζ 0)
    {r₀ C lam : ℝ} (hr₀ : 0 < r₀) (hlam : 0 < lam)
    (hζ_decay : ∀ r : ℝ, r₀ < r → |ζ r| ≤ C * Real.exp (-lam * r)) :
    ∃ ψ : H2R3,
      IsSlowHamiltonianEigenpair p c E_BO ψ ∧
      (BesselPotentialSpace.inclusionLp (by norm_num : (0 : ℝ) ≤ 2) ψ : Vec3 → ℂ) =ᵐ[volume]
        (fun y ↦ (ζ ‖y‖ : ℂ)) ∧
      ∀ Q : Vec3 ≃ₗᵢ[ℝ] Vec3,
        (fun y ↦
          (BesselPotentialSpace.inclusionLp (by norm_num : (0 : ℝ) ≤ 2) ψ : Vec3 → ℂ) (Q y))
          =ᵐ[volume]
          (BesselPotentialSpace.inclusionLp (by norm_num : (0 : ℝ) ≤ 2) ψ : Vec3 → ℂ) := by
  obtain ⟨ψ, hE', hψ0, hLap, hae, hrad⟩ :=
    exists_radialMode_h2_eigenpair p c hE hζ_cd hζ_deriv0 hζ_ne hζ_ode hζ_ode0 hr₀ hlam hζ_decay
  exact ⟨ψ, ⟨hE', hψ0, hLap⟩, hae, hrad⟩

end Papers.arxiv_2601_20762

end
