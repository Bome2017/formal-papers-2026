module

/- Source paper attribution (adapted work):
Author: Abhishek Pandey
Title: A complete classification of isometries of quasihyperbolic domains
Source: arXiv:2611.24282 (v1), https://arxiv.org/abs/2611.24282v1
Copyright © 2026 Abhishek Pandey (retained under CC BY 4.0)
License: CC BY 4.0 — https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
Provided as-is without warranties (CC BY 4.0 Sec. 5); no author endorsement is implied.
-/

public import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicIsometryPillar

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Calculus.FDeriv.InfDist
import TauCeti.Geometry.Euclidean.Inversion

/-!
# Higher-Dimensional Classification of Quasihyperbolic Isometries

This module formalizes the higher-dimensional ($n \ge 3$) classification of surjective
quasihyperbolic isometries and its finite-inradius rigidity corollary (`sec:higher`,
`Thm:higher-dimension-classification`, `cor:inradius-all-dimensions`) of `arXiv:2611.24282v1`.

## Main declarations

- `Arxiv261124282.richard_inversion_cone`: direct proof of Richard's inversion-cone theorem
  in arbitrary finite-dimensional real inner product spaces: if unit inversion $J(y) = y / |y|^2$
  about $0 \notin D$ is a quasihyperbolic isometry $D \to J(D)$, then $0 \in \partial D$, $D$ is
  a positive cone ($t D = D$ and $\delta_D(t y) = t \delta_D(y)$ for $t > 0$), and $J(D) = D$.
- `Arxiv261124282.isQuasihyperbolicIsometry_inversion_cone`: converse proof that a similarity
  composed with inversion about a boundary cone vertex induces a surjective quasihyperbolic
  isometry.
- `Arxiv261124282.higher_dim_quasihyperbolicIsometry_classification`: characterization of
  surjective quasihyperbolic isometries in dimension $n \ge 3$ as either Euclidean similarities
  or similarities composed with unit inversion about a boundary cone vertex
  (`Thm:higher-dimension-classification`).
- `Arxiv261124282.inradius_eq_top_of_cone`,
  `Arxiv261124282.higher_dim_similarity_of_inradius_lt_top`: infinite inradius of cone domains
  and finite-inradius similarity rigidity in dimension $n \ge 3$ (`cor:inradius-all-dimensions`).

## Source correspondence

Read against `arXiv_QH-isometries.tex` (`arXiv:2611.24282v1`):

- `\label{Thm:higher-dimension-classification}`:
  `Arxiv261124282.richard_inversion_cone`,
  `Arxiv261124282.isQuasihyperbolicIsometry_inversion_cone`,
  `Arxiv261124282.higher_dim_quasihyperbolicIsometry_classification`.
- `\label{cor:inradius-all-dimensions}` ($n \ge 3$):
  `Arxiv261124282.higher_dim_similarity_of_inradius_lt_top`.

## Formalization Notes

None.
-/

namespace Arxiv261124282

@[expose] public section

open EuclideanGeometry Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

/-! ### Richard's inversion-cone theorem (`[R19]`) -/

section RichardInversionCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inversion_zero_one_apply (y : E) :
    inversion (0 : E) 1 y = (‖y‖ ^ 2)⁻¹ • y := by
  simp [inversion, dist_zero_right, one_div, inv_pow]

private lemma inversion_sub_eq (p x : E) :
    inversion p 1 x = p + inversion (0 : E) 1 (x - p) := by
  simp only [inversion, vsub_eq_sub, vadd_eq_add, sub_zero, dist_zero_right]
  rw [add_comm]
  congr 1
  simp [dist_eq_norm]

private lemma inversion_image_isOpen_isConnected_notMem {D : Set E} (hDo : IsOpen D)
    (hDc : IsConnected D) (h0 : (0 : E) ∉ D) :
    IsOpen (inversion (0 : E) 1 '' D) ∧ IsConnected (inversion (0 : E) 1 '' D) ∧
      (0 : E) ∉ inversion (0 : E) 1 '' D := by
  let J : E → E := inversion (0 : E) 1
  let D' : Set E := J '' D
  have hD0 : ∀ z ∈ D, z ≠ 0 := fun z hz h ↦ h0 (h ▸ hz)
  have h0' : (0 : E) ∉ D' := by
    rintro ⟨z, hz, hz0⟩
    exact hD0 z hz ((inversion_eq_center one_ne_zero).mp hz0)
  have hD'eq : D' = ({0}ᶜ : Set E) ∩ J ⁻¹' D := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(inversion_eq_center one_ne_zero).not.mpr (hD0 z hz),
        by dsimp only [J]; simpa [inversion_inversion (0 : E) one_ne_zero] using hz⟩
    · rintro ⟨_, hwD⟩
      exact ⟨J w, hwD, inversion_inversion (0 : E) one_ne_zero w⟩
  have hJ_cont : ContinuousOn J ({0}ᶜ : Set E) :=
    fun z hz ↦ (contDiffAt_inversion (n := 1) hz).continuousAt.continuousWithinAt
  have hD'o : IsOpen D' := by
    rw [hD'eq]
    exact hJ_cont.isOpen_inter_preimage isOpen_compl_singleton hDo
  have hD'c : IsConnected D' :=
    hDc.image J (fun z hz ↦ hJ_cont.mono hD0 z hz)
  exact ⟨hD'o, hD'c, h0'⟩

private lemma boundaryDist_inversion_of_isometry {D : Set E} (hDo : IsOpen D)
    (hDc : IsConnected D) (hDne : Dᶜ.Nonempty) (h0 : (0 : E) ∉ D)
    (hisom : ∀ x ∈ D, ∀ y ∈ D,
      quasihyperbolicDist (inversion (0 : E) 1 '' D)
        (inversion (0 : E) 1 x) (inversion (0 : E) 1 y) = quasihyperbolicDist D x y)
    {y : E} (hy : y ∈ D) :
    boundaryDist (inversion (0 : E) 1 '' D) (inversion (0 : E) 1 y) =
      (‖y‖ ^ 2)⁻¹ * boundaryDist D y := by
  let J : E → E := inversion (0 : E) 1
  let D' : Set E := J '' D
  obtain ⟨hD'o, hD'c, h0'⟩ := inversion_image_isOpen_isConnected_notMem hDo hDc h0
  have hD'ne : D'ᶜ.Nonempty := ⟨0, h0'⟩
  have hy0 : y ≠ 0 := fun h ↦ h0 (h ▸ hy)
  have hNontriv : Nontrivial E := ⟨⟨y, 0, hy0⟩⟩
  have hJ_cont : ContinuousOn J ({0}ᶜ : Set E) :=
    fun z hz ↦ (contDiffAt_inversion (n := 1) hz).continuousAt.continuousWithinAt
  have hlimD : Tendsto (fun z : E ↦ quasihyperbolicDist D y z / dist y z) (𝓝[≠] y)
      (𝓝 (quasihyperbolicDensity D y)) :=
    tendsto_quasihyperbolicDist_div_dist hDo hDc hDne hy
  have hJ_ten : Tendsto J (𝓝[≠] y) (𝓝[≠] (J y)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(hJ_cont.continuousAt (isOpen_compl_singleton.mem_nhds hy0)).tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hy0),
      self_mem_nhdsWithin] with z _ hzne hEq
    have hinv := congrArg J hEq
    dsimp only [J] at hinv
    rw [inversion_inversion (0 : E) one_ne_zero z,
      inversion_inversion (0 : E) one_ne_zero y] at hinv
    exact hzne hinv
  have hlimD' : Tendsto (fun z : E ↦ quasihyperbolicDist D' (J y) (J z) / dist (J y) (J z))
      (𝓝[≠] y) (𝓝 (quasihyperbolicDensity D' (J y))) :=
    (tendsto_quasihyperbolicDist_div_dist hD'o hD'c hD'ne (mem_image_of_mem J hy)).comp hJ_ten
  have hfd : HasFDerivAt J (fderiv ℝ J y) y :=
    (contDiffAt_inversion (n := 1) hy0).differentiableAt one_ne_zero |>.hasFDerivAt
  have hnorm_fd : ∀ v : E, ‖fderiv ℝ J y v‖ = (‖y‖ ^ 2)⁻¹ * ‖v‖ := fun v ↦ by
    rw [fderiv_inversion, smul_apply, norm_smul, Real.norm_eq_abs]
    simp [dist_zero_right, inv_pow, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖y‖))]
  have hdist_lim : Tendsto (fun z : E ↦ dist (J y) (J z) / dist y z) (𝓝[≠] y)
      (𝓝 ((‖y‖ ^ 2)⁻¹)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ho := (hasFDerivAt_iff_isLittleO.mp hfd).def (half_pos hε)
    filter_upwards [nhdsWithin_le_nhds ho, self_mem_nhdsWithin] with z hz hzne
    have hzd : 0 < dist z y := dist_pos.mpr hzne
    have h1 : |dist (J z) (J y) - (‖y‖ ^ 2)⁻¹ * dist z y| ≤
        ‖J z - J y - fderiv ℝ J y (z - y)‖ := by
      rw [dist_eq_norm, dist_eq_norm, ← hnorm_fd (z - y)]
      exact abs_norm_sub_norm_le _ _
    have h2 : |dist (J y) (J z) / dist y z - (‖y‖ ^ 2)⁻¹| ≤ ε / 2 := by
      rw [dist_comm (J y) (J z), dist_comm y z]
      have hdiv : dist (J z) (J y) / dist z y - (‖y‖ ^ 2)⁻¹ =
          (dist (J z) (J y) - (‖y‖ ^ 2)⁻¹ * dist z y) / dist z y := by
        have hdne : dist z y ≠ 0 := hzd.ne'
        field_simp
      rw [hdiv, abs_div, abs_of_pos hzd, div_le_iff₀ hzd]
      refine h1.trans ?_
      simpa [dist_eq_norm, mul_comm] using hz
    exact h2.trans_lt (half_lt_self hε)
  have hprod := hlimD'.mul hdist_lim
  have hprod' : Tendsto (fun z : E ↦ quasihyperbolicDist D y z / dist y z) (𝓝[≠] y)
      (𝓝 (quasihyperbolicDensity D' (J y) * (‖y‖ ^ 2)⁻¹)) := by
    refine hprod.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hDo.mem_nhds hy),
      nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hy0),
      self_mem_nhdsWithin] with z hzD _ hzne
    have hJne : J z ≠ J y := by
      intro hEq
      have hinv := congrArg J hEq
      dsimp only [J] at hinv
      rw [inversion_inversion (0 : E) one_ne_zero z,
        inversion_inversion (0 : E) one_ne_zero y] at hinv
      exact hzne hinv
    have hJdist : dist (J y) (J z) ≠ 0 := dist_ne_zero.mpr hJne.symm
    rw [hisom y hy z hzD]
    field_simp
  have hEq := tendsto_nhds_unique hlimD hprod'
  rw [quasihyperbolicDensity_def, quasihyperbolicDensity_def] at hEq
  have hδy : boundaryDist D y ≠ 0 := (boundaryDist_pos_of_isOpen hDo hDne hy).ne'
  have hδJy : boundaryDist D' (J y) ≠ 0 :=
    (boundaryDist_pos_of_isOpen hD'o hD'ne (mem_image_of_mem J hy)).ne'
  have hy_norm : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy0)
  rw [inv_eq_iff_eq_inv] at hEq
  rw [hEq, mul_inv, inv_inv, inv_inv]
  change boundaryDist D' (J y) = (‖y‖ ^ 2)⁻¹ * (boundaryDist D' (J y) * ‖y‖ ^ 2)
  rw [mul_comm (boundaryDist D' (J y)), ← mul_assoc, inv_mul_cancel₀ hy_norm, one_mul]

private lemma fderiv_boundaryDist_apply_self [FiniteDimensional ℝ E] {D : Set E} (hDo : IsOpen D)
    (hDc : IsConnected D) (hDne : Dᶜ.Nonempty) (h0 : (0 : E) ∉ D)
    (hbd : ∀ z ∈ D, boundaryDist (inversion (0 : E) 1 '' D) (inversion (0 : E) 1 z) =
      (‖z‖ ^ 2)⁻¹ * boundaryDist D z)
    {y : E} (hy : y ∈ D) (hd : DifferentiableAt ℝ (boundaryDist D) y) :
    fderiv ℝ (boundaryDist D) y y = boundaryDist D y := by
  let J : E → E := inversion (0 : E) 1
  let D' : Set E := J '' D
  let δ : E → ℝ := boundaryDist D
  let δ' : E → ℝ := boundaryDist D'
  obtain ⟨hD'o, -, h0'⟩ := inversion_image_isOpen_isConnected_notMem hDo hDc h0
  have hD'ne : D'ᶜ.Nonempty := ⟨0, h0'⟩
  have hy0 : y ≠ 0 := fun h ↦ h0 (h ▸ hy)
  have hJy0 : J y ≠ 0 := (inversion_eq_center one_ne_zero).not.mpr hy0
  have hJy_mem : J y ∈ D' := mem_image_of_mem J hy
  have hD'eq : ∀ w ∈ D', w ≠ 0 ∧ J w ∈ D := by
    rintro w ⟨z, hz, rfl⟩
    have hz0 : z ≠ 0 := fun h ↦ h0 (h ▸ hz)
    exact ⟨(inversion_eq_center one_ne_zero).not.mpr hz0,
      by dsimp only [J]; simpa [inversion_inversion (0 : E) one_ne_zero] using hz⟩
  have hd' : DifferentiableAt ℝ δ' (J y) := by
    let φ : E → ℝ := fun w ↦ ‖w‖ ^ 2 * δ (J w)
    have hφ_diff : DifferentiableAt ℝ φ (J y) := by
      have hJ_diff : DifferentiableAt ℝ J (J y) :=
        (contDiffAt_inversion (n := 1) hJy0).differentiableAt one_ne_zero
      have hJJ : J (J y) = y := inversion_inversion (0 : E) one_ne_zero y
      have hd_JJ : DifferentiableAt ℝ δ (J (J y)) := by simpa [hJJ] using hd
      have hcomp : DifferentiableAt ℝ (fun w ↦ δ (J w)) (J y) :=
        DifferentiableAt.comp (g := δ) (J y) hd_JJ hJ_diff
      exact (differentiableAt_id.norm_sq ℝ).mul hcomp
    have hφ_eq : φ =ᶠ[𝓝 (J y)] δ' := by
      filter_upwards [hD'o.mem_nhds hJy_mem] with w hw
      obtain ⟨_, hwD⟩ := hD'eq w hw
      dsimp only [φ, δ']
      have hJw : J (J w) = w := inversion_inversion (0 : E) one_ne_zero w
      have h1 : boundaryDist D' w = boundaryDist D' (J (J w)) := by rw [hJw]
      rw [h1, hbd (J w) hwD]
      have hnorm : ‖J w‖ = ‖w‖⁻¹ := norm_inversion_zero_one w
      rw [hnorm, inv_pow, inv_inv]
    exact hφ_diff.congr_of_eventuallyEq hφ_eq.symm
  have hy_ncl : y ∉ closure Dᶜ := by
    rw [hDo.isClosed_compl.closure_eq]
    exact notMem_compl_iff.mpr hy
  have hJy_ncl : J y ∉ closure D'ᶜ := by
    rw [hD'o.isClosed_compl.closure_eq]
    exact notMem_compl_iff.mpr hJy_mem
  have hn1 : ‖fderiv ℝ δ y‖ = 1 :=
    TauCeti.norm_fderiv_infDist_eq_one hDne hy_ncl hd
  have hn2 : ‖fderiv ℝ δ' (J y)‖ = 1 :=
    TauCeti.norm_fderiv_infDist_eq_one hD'ne hJy_ncl hd'
  have hfg_eq : (fun w ↦ δ' (J w)) =ᶠ[𝓝 y] (fun w ↦ (‖w‖ ^ 2)⁻¹ * δ w) := by
    filter_upwards [hDo.mem_nhds hy] with w hw
    exact hbd w hw
  have hJ_diff_y : DifferentiableAt ℝ J y :=
    (contDiffAt_inversion (n := 1) hy0).differentiableAt one_ne_zero
  have hLHS : HasFDerivAt (fun w ↦ δ' (J w))
      ((fderiv ℝ δ' (J y)).comp (fderiv ℝ J y)) y :=
    hd'.hasFDerivAt.comp y hJ_diff_y.hasFDerivAt
  have hy2_ne : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy0)
  have hsq : HasFDerivAt (fun w : E ↦ ‖w‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hinv : HasFDerivAt (fun w : E ↦ (‖w‖ ^ 2)⁻¹)
      (-((‖y‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ y)) y :=
    (hasDerivAt_inv hy2_ne).comp_hasFDerivAt y hsq
  have hRHS : HasFDerivAt (fun w ↦ (‖w‖ ^ 2)⁻¹ * δ w)
      ((‖y‖ ^ 2)⁻¹ • fderiv ℝ δ y +
        δ y • (-((‖y‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ y))) y :=
    hinv.mul hd.hasFDerivAt
  have hderiv_eq : (fderiv ℝ δ' (J y)).comp (fderiv ℝ J y) =
      (‖y‖ ^ 2)⁻¹ • fderiv ℝ δ y +
        δ y • (-((‖y‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ y)) :=
    (hLHS.congr_of_eventuallyEq hfg_eq.symm).unique hRHS
  let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (y - 0))ᗮ.reflection
  have hJ_fd : fderiv ℝ J y = (‖y‖ ^ 2)⁻¹ • (R : E →L[ℝ] E) := by
    rw [fderiv_inversion]
    simp [R, dist_zero_right, one_div, inv_pow]
  have hnorm_LHS : ‖(fderiv ℝ δ' (J y)).comp (fderiv ℝ J y)‖ = (‖y‖ ^ 2)⁻¹ := by
    rw [hJ_fd, ContinuousLinearMap.comp_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖y‖)),
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, hn2, mul_one]
  let v : E := (toDual ℝ E).symm (fderiv ℝ δ y)
  have hv_norm : ‖v‖ = 1 := by
    simpa [v] using hn1
  have hv_dual : fderiv ℝ δ y = (toDual ℝ E v : E →L[ℝ] ℝ) := by
    simp [v]
  have hy_dual : innerSL ℝ y = (toDual ℝ E y : E →L[ℝ] ℝ) := rfl
  let u : E := v - (2 * δ y / ‖y‖ ^ 2) • y
  have hRHS_dual : (‖y‖ ^ 2)⁻¹ • fderiv ℝ δ y +
      δ y • (-((‖y‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ y)) =
      (toDual ℝ E ((‖y‖ ^ 2)⁻¹ • u) : E →L[ℝ] ℝ) := by
    ext w
    simp only [u, hv_dual, hy_dual, add_apply, smul_apply, smul_eq_mul,
      toDual_apply_apply, inner_smul_left, inner_sub_left, RCLike.conj_to_real]
    have h4 : (‖y‖ ^ 2) ^ 2 = ‖y‖ ^ 4 := by ring
    field_simp
    ring
  have hnorm_RHS : ‖(‖y‖ ^ 2)⁻¹ • fderiv ℝ δ y +
      δ y • (-((‖y‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ y))‖ =
      (‖y‖ ^ 2)⁻¹ * ‖u‖ := by
    rw [hRHS_dual, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖y‖))]
  have hu_norm : ‖u‖ = 1 := by
    have h := hnorm_LHS.symm.trans ((congrArg norm hderiv_eq).trans hnorm_RHS)
    exact mul_left_cancel₀ (inv_ne_zero hy2_ne) (by simpa using h.symm)
  have hu_sq : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
  have hexpand : ‖u‖ ^ 2 = ‖v‖ ^ 2 - 4 * (δ y / ‖y‖ ^ 2) * ⟪v, y⟫ +
      4 * (δ y) ^ 2 / ‖y‖ ^ 2 := by
    dsimp only [u]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm y v]
    simp only [RCLike.conj_to_real]
    field_simp
    ring
  rw [hu_sq, hv_norm, one_pow] at hexpand
  have hδpos : 0 < δ y := boundaryDist_pos_of_isOpen hDo hDne hy
  have hynz : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy0) 2
  have hinner : ⟪v, y⟫ = δ y := by
    have h4 : 4 * (δ y / ‖y‖ ^ 2) * (⟪v, y⟫ - δ y) = 0 := by
      have : 4 * (δ y) ^ 2 / ‖y‖ ^ 2 =
          4 * (δ y / ‖y‖ ^ 2) * δ y := by ring
      linarith
    have hpos : 0 < 4 * (δ y / ‖y‖ ^ 2) := by positivity
    linarith [(mul_eq_zero.mp h4).resolve_left hpos.ne']
  rw [hv_dual]
  exact hinner

private lemma richard_inversion_cone_haar [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} (hDo : IsOpen D) (hDne : Dᶜ.Nonempty)
    (hstepA : ∀ y ∈ D, DifferentiableAt ℝ (boundaryDist D) y →
      fderiv ℝ (boundaryDist D) y y = boundaryDist D y)
    {x : E} (hx : x ∈ D) :
    ∀ t : ℝ, Real.exp t • x ∈ D ∧
      boundaryDist D (Real.exp t • x) = Real.exp t * boundaryDist D x := by
  have hlocal : ∀ x₀ ∈ D, ∃ h > 0, ∀ t ∈ Icc (-h) h,
      Real.exp t • x₀ ∈ D ∧ boundaryDist D (Real.exp t • x₀) = Real.exp t * boundaryDist D x₀ := by
    intro x₀ hx₀
    have hcont : Continuous (fun p : ℝ × E ↦ Real.exp p.1 • p.2) :=
      (Real.continuous_exp.comp continuous_fst).smul continuous_snd
    have hnhds : (fun p : ℝ × E ↦ Real.exp p.1 • p.2) ⁻¹' D ∈ 𝓝 ((0 : ℝ), x₀) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hDo.mem_nhds hx₀)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    rcases hnhds with ⟨U, hU, V, hV, hUV⟩
    obtain ⟨h, hh, hIh⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨r, hr, hVr⟩ := Metric.mem_nhds_iff.mp hV
    let h' : ℝ := h / 2
    have hh' : 0 < h' := half_pos hh
    have hmem : ∀ t ∈ Icc (-h') h', ∀ y ∈ ball x₀ r, Real.exp t • y ∈ D := by
      intro t ht y hy
      have htU : t ∈ U := hIh (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
        dsimp only [h'] at ht
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      exact hUV (mk_mem_prod htU (hVr hy))
    let N : Set E := {z : E | ¬ DifferentiableAt ℝ (boundaryDist D) z}
    have hN_null : μ N = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      simpa [N] using (lipschitzWith_one_boundaryDist D).ae_differentiableAt (μ := μ)
    obtain ⟨N₀, hNN₀, hN₀_meas, hN₀_null⟩ := exists_measurable_superset_of_null hN_null
    let S : Set (E × ℝ) := {p | Real.exp p.2 • p.1 ∈ N₀}
    have hS_cont : Continuous (fun p : E × ℝ ↦ Real.exp p.2 • p.1) :=
      (Real.continuous_exp.comp continuous_snd).smul continuous_fst
    have hS_meas : MeasurableSet S := hN₀_meas.preimage hS_cont.measurable
    have hS_swap_null : (volume.prod μ) (Prod.swap ⁻¹' S) = 0 := by
      have hS_swap_meas : MeasurableSet (Prod.swap ⁻¹' S) := hS_meas.preimage measurable_swap
      rw [Measure.prod_apply hS_swap_meas]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun t ↦ ?_)
      have hpre : Prod.mk t ⁻¹' (Prod.swap ⁻¹' S) = (Real.exp t • ·) ⁻¹' N₀ := by
        ext y; rfl
      dsimp only
      rw [hpre, Measure.addHaar_preimage_smul μ (Real.exp_pos t).ne', hN₀_null, mul_zero]
      rfl
    have hS_null : (μ.prod volume) S = 0 := by
      rw [← Measure.prod_swap, Measure.map_apply measurable_swap hS_meas]
      exact hS_swap_null
    have hae : ∀ᵐ y ∂μ, ∀ᵐ t ∂volume, Real.exp t • y ∉ N₀ := by
      have hae' : ∀ᵐ p ∂(μ.prod volume), p ∈ Sᶜ :=
        measure_eq_zero_iff_ae_notMem.mp hS_null
      simpa [S] using (Measure.ae_prod_mem_iff_ae_ae_mem hS_meas.compl).mp hae'
    have hG : ∀ y ∈ ball x₀ r, (∀ᵐ t ∂volume, Real.exp t • y ∉ N₀) →
        ∀ t ∈ Icc (-h') h',
          boundaryDist D (Real.exp t • y) = Real.exp t * boundaryDist D y := by
      intro y hy hae_y t ht
      let ψ : ℝ → ℝ := fun s ↦ Real.exp (-s) * boundaryDist D (Real.exp s • y)
      let K₁ : ℝ≥0 := ⟨Real.exp h', (Real.exp_pos h').le⟩
      have hLip₁ : LipschitzOnWith K₁ (fun s : ℝ ↦ Real.exp (-s)) (uIcc (-h') h') := by
        rw [uIcc_of_le (by linarith [hh'])]
        refine (convex_Icc (-h') h').lipschitzOnWith_of_nnNorm_hasDerivWithin_le
          (fun s _ ↦ ((Real.hasDerivAt_exp (-s)).comp s
            (hasDerivAt_neg s)).hasDerivWithinAt) fun s hs ↦ ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm, norm_mul, norm_neg, norm_one, mul_one,
          Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos (-s)).le]
        exact Real.exp_le_exp.mpr (by linarith [hs.1])
      let K₂ : ℝ≥0 := ⟨Real.exp h' * ‖y‖, by positivity⟩
      have hLip_flow : LipschitzOnWith K₂ (fun s : ℝ ↦ Real.exp s • y) (uIcc (-h') h') := by
        rw [uIcc_of_le (by linarith [hh'])]
        refine (convex_Icc (-h') h').lipschitzOnWith_of_nnNorm_hasDerivWithin_le
          (fun s _ ↦ ((Real.hasDerivAt_exp s).smul_const y).hasDerivWithinAt) fun s hs ↦ ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Real.exp_pos s).le]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs.2) (norm_nonneg y)
      have hLip₂ : LipschitzOnWith (1 * K₂) (fun s : ℝ ↦ boundaryDist D (Real.exp s • y))
          (uIcc (-h') h') :=
        (lipschitzWith_one_boundaryDist D).lipschitzOnWith.comp hLip_flow (mapsTo_univ _ _)
      have hAC₁ : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (-s)) (-h') h' :=
        hLip₁.absolutelyContinuousOnInterval
      have hAC₂ : AbsolutelyContinuousOnInterval
          (fun s : ℝ ↦ boundaryDist D (Real.exp s • y)) (-h') h' :=
        hLip₂.absolutelyContinuousOnInterval
      have hAC : AbsolutelyContinuousOnInterval ψ (-h') h' := hAC₁.fun_mul hAC₂
      have hae_deriv : ∀ᵐ s, s ∈ uIcc (-h') h' → HasDerivAt ψ 0 s := by
        filter_upwards [hae_y] with s hs_not hs_mem
        rw [uIcc_of_le (by linarith [hh'])] at hs_mem
        have hs_diff : DifferentiableAt ℝ (boundaryDist D) (Real.exp s • y) := by
          by_contra hnot
          exact hs_not (hNN₀ hnot)
        have hs_eq : fderiv ℝ (boundaryDist D) (Real.exp s • y) (Real.exp s • y) =
            boundaryDist D (Real.exp s • y) :=
          hstepA _ (hmem s hs_mem y hy) hs_diff
        have hcomp : HasDerivAt (fun u : ℝ ↦ boundaryDist D (Real.exp u • y))
            (boundaryDist D (Real.exp s • y)) s := by
          convert hs_diff.hasFDerivAt.comp_hasDerivAt s
            ((Real.hasDerivAt_exp s).smul_const y)
          · rfl
          · exact hs_eq.symm
        have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s := by
          convert (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
          · rfl
          · ring
        have hmul := hexp.mul hcomp
        convert hmul using 1
        ring
      obtain ⟨C, hC⟩ := hAC.const_of_ae_hasDerivAt_zero hae_deriv
      have h0_mem : (0 : ℝ) ∈ uIcc (-h') h' := by
        rw [uIcc_of_le (by linarith [hh'])]
        exact ⟨by linarith [hh'], by linarith [hh']⟩
      have ht_mem : t ∈ uIcc (-h') h' := by rwa [uIcc_of_le (by linarith [hh'])]
      have hψ_eq : ψ t = ψ 0 := (hC t ht_mem).trans (hC 0 h0_mem).symm
      dsimp only [ψ] at hψ_eq
      rw [neg_zero, Real.exp_zero, one_mul, one_smul] at hψ_eq
      calc boundaryDist D (Real.exp t • y)
          = Real.exp t * (Real.exp (-t) * boundaryDist D (Real.exp t • y)) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ = Real.exp t * boundaryDist D y := by rw [hψ_eq]
    have hdense_val : ∀ t ∈ Icc (-h') h',
        boundaryDist D (Real.exp t • x₀) = Real.exp t * boundaryDist D x₀ := by
      intro t ht
      let G : Set E := {y : E | ∀ᵐ s ∂volume, Real.exp s • y ∉ N₀}
      have hx₀_cl : x₀ ∈ closure G := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        let δ := min r ε
        have hδ : 0 < δ := lt_min hr hε
        have hpos : 0 < μ (ball x₀ δ) := isOpen_ball.measure_pos μ (nonempty_ball.mpr hδ)
        have hbad : μ (ball x₀ δ ∩ Gᶜ) = 0 := by
          refine measure_mono_null inter_subset_right ?_
          simpa [G, measure_eq_zero_iff_ae_notMem] using hae
        have hne : (ball x₀ δ ∩ G).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          have hsub : ball x₀ δ ⊆ ball x₀ δ ∩ Gᶜ := fun z hz ↦ ⟨hz, fun hG ↦ by
            have : z ∈ (∅ : Set E) := hempty ▸ ⟨hz, hG⟩
            exact this⟩
          have hzero : μ (ball x₀ δ) = 0 := measure_mono_null hsub hbad
          exact hpos.ne' hzero
        obtain ⟨y, hyδ, hyG⟩ := hne
        exact ⟨y, hyG, (mem_ball'.mp hyδ).trans_le (min_le_right _ _)⟩
      have hc1 : Continuous (fun y : E ↦ boundaryDist D (Real.exp t • y)) :=
        (continuous_boundaryDist D).comp (continuous_const.smul continuous_id)
      have hc2 : Continuous (fun y : E ↦ Real.exp t * boundaryDist D y) :=
        continuous_const.mul (continuous_boundaryDist D)
      have h_ev : ∀ δ > 0, ∃ y ∈ ball x₀ r ∩ G, dist x₀ y < δ := by
        intro δ hδ
        rw [Metric.mem_closure_iff] at hx₀_cl
        obtain ⟨y, hyG, hy_dist⟩ := hx₀_cl (min r δ) (lt_min hr hδ)
        refine ⟨y, ⟨mem_ball'.mpr (hy_dist.trans_le (min_le_left _ _)), hyG⟩,
          hy_dist.trans_le (min_le_right _ _)⟩
      have hseq : ∃ y : ℕ → E, (∀ n, y n ∈ ball x₀ r ∩ G) ∧ Tendsto y atTop (𝓝 x₀) := by
        choose y hy_mem hy_lt using fun n : ℕ ↦ h_ev ((n + 1 : ℝ)⁻¹) (by positivity)
        refine ⟨y, hy_mem, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
        obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hε
        refine ⟨N₁, fun n hn ↦ ?_⟩
        rw [dist_comm]
        refine (hy_lt n).trans_le ?_
        have h1 : (1 : ℝ) / ((N₁ : ℝ) + 1) ≤ ε := hN₁.le
        have h2 : ((n : ℝ) + 1)⁻¹ ≤ ((N₁ : ℝ) + 1)⁻¹ := by gcongr
        exact h2.trans (by simpa [one_div] using h1)
      obtain ⟨y, hy_mem, hy_lim⟩ := hseq
      have hlim1 : Tendsto (fun n ↦ boundaryDist D (Real.exp t • y n)) atTop
          (𝓝 (boundaryDist D (Real.exp t • x₀))) :=
        hc1.continuousAt.tendsto.comp hy_lim
      have hlim2 : Tendsto (fun n ↦ Real.exp t * boundaryDist D (y n)) atTop
          (𝓝 (Real.exp t * boundaryDist D x₀)) :=
        hc2.continuousAt.tendsto.comp hy_lim
      have hlim2' : Tendsto (fun n ↦ boundaryDist D (Real.exp t • y n)) atTop
          (𝓝 (Real.exp t * boundaryDist D x₀)) :=
        hlim2.congr fun n ↦ (hG (y n) (hy_mem n).1 (hy_mem n).2 t ht).symm
      exact tendsto_nhds_unique hlim1 hlim2'
    refine ⟨h', hh', fun t ht ↦ ⟨hmem t ht x₀ (mem_ball_self hr), hdense_val t ht⟩⟩
  let S_x : Set ℝ := {t : ℝ | Real.exp t • x ∈ D ∧
    boundaryDist D (Real.exp t • x) = Real.exp t * boundaryDist D x}
  have hS_open : IsOpen S_x := by
    rw [Metric.isOpen_iff]
    intro t₀ ht₀
    obtain ⟨h, hh, hloc⟩ := hlocal (Real.exp t₀ • x) ht₀.1
    refine ⟨h, hh, fun t ht ↦ ?_⟩
    have hs : t - t₀ ∈ Icc (-h) h := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hmem_s, hbd_s⟩ := hloc (t - t₀) hs
    have hexp_eq : Real.exp t • x = Real.exp (t - t₀) • (Real.exp t₀ • x) := by
      rw [smul_smul, ← Real.exp_add, sub_add_cancel]
    refine ⟨hexp_eq ▸ hmem_s, ?_⟩
    rw [hexp_eq, hbd_s, ht₀.2, ← mul_assoc, ← Real.exp_add, sub_add_cancel]
  have hS_closed : IsClosed S_x := by
    rw [← closure_subset_iff_isClosed]
    intro t₀ ht₀
    have hc1 : Continuous (fun t : ℝ ↦ boundaryDist D (Real.exp t • x)) :=
      (continuous_boundaryDist D).comp ((Real.continuous_exp).smul continuous_const)
    have hc2 : Continuous (fun t : ℝ ↦ Real.exp t * boundaryDist D x) :=
      Real.continuous_exp.mul continuous_const
    have hbd_eq : boundaryDist D (Real.exp t₀ • x) = Real.exp t₀ * boundaryDist D x := by
      have h_eqOn : EqOn (fun t : ℝ ↦ boundaryDist D (Real.exp t • x))
          (fun t : ℝ ↦ Real.exp t * boundaryDist D x) S_x := fun t ht ↦ ht.2
      exact h_eqOn.closure hc1 hc2 ht₀
    have hpos : 0 < boundaryDist D (Real.exp t₀ • x) := by
      rw [hbd_eq]
      exact mul_pos (Real.exp_pos t₀) (boundaryDist_pos_of_isOpen hDo hDne hx)
    exact ⟨(boundaryDist_pos_iff_of_isOpen hDo hDne).mp hpos, hbd_eq⟩
  have h0_mem : (0 : ℝ) ∈ S_x := by
    simp [S_x, hx]
  have hS_univ : S_x = univ :=
    (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, h0_mem⟩)
  intro t
  have ht_mem : t ∈ S_x := hS_univ.symm ▸ mem_univ t
  exact ht_mem

/-- **Richard's inversion-cone theorem** (`[R19]`): if $D \subsetneq E$ is an open
connected proper subset of a finite-dimensional real inner product space with $0 \notin D$, and
unit inversion $J(y) = y / |y|^2$ is a quasihyperbolic isometry from $D$ onto $J(D)$, then
$0 \in \partial D$, $D$ is a positive cone ($t D = D$ and $\delta_D(t y) = t \delta_D(y)$ for all
$t > 0$ and $y \in D$), and $J(D) = D$. -/
theorem richard_inversion_cone [FiniteDimensional ℝ E]
    {D : Set E} (hDo : IsOpen D) (hDc : IsConnected D) (hDne : Dᶜ.Nonempty) (h0 : (0 : E) ∉ D)
    (hisom : ∀ x ∈ D, ∀ y ∈ D,
      quasihyperbolicDist (inversion (0 : E) 1 '' D)
        (inversion (0 : E) 1 x) (inversion (0 : E) 1 y) = quasihyperbolicDist D x y) :
    (0 : E) ∈ frontier D ∧
      (∀ t : ℝ, 0 < t → (t • ·) '' D = D) ∧
      (∀ t : ℝ, 0 < t → ∀ y ∈ D, boundaryDist D (t • y) = t * boundaryDist D y) ∧
      inversion (0 : E) 1 '' D = D := by
  have hbd : ∀ y ∈ D, boundaryDist (inversion (0 : E) 1 '' D) (inversion (0 : E) 1 y) =
      (‖y‖ ^ 2)⁻¹ * boundaryDist D y :=
    fun y hy ↦ boundaryDist_inversion_of_isometry hDo hDc hDne h0 hisom hy
  have hstepA : ∀ y ∈ D, DifferentiableAt ℝ (boundaryDist D) y →
      fderiv ℝ (boundaryDist D) y y = boundaryDist D y :=
    fun y hy hd ↦ fderiv_boundaryDist_apply_self hDo hDc hDne h0 hbd hy hd
  have hflow : ∀ x ∈ D, ∀ t : ℝ, Real.exp t • x ∈ D ∧
      boundaryDist D (Real.exp t • x) = Real.exp t * boundaryDist D x := by
    let _ : MeasurableSpace E := borel E
    have _ : BorelSpace E := ⟨rfl⟩
    let w := Module.Basis.ofVectorSpace ℝ E
    intro x hx t
    exact richard_inversion_cone_haar w.addHaar hDo hDne hstepA hx t
  have hcone_mem : ∀ t : ℝ, 0 < t → ∀ y ∈ D,
      t • y ∈ D ∧ boundaryDist D (t • y) = t * boundaryDist D y := by
    intro t ht y hy
    simpa [Real.exp_log ht] using hflow y hy (Real.log t)
  have hcone_img : ∀ t : ℝ, 0 < t → (t • ·) '' D = D := by
    intro t ht
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hcone_mem t ht y hy).1
    · intro hz
      refine ⟨t⁻¹ • z, (hcone_mem t⁻¹ (inv_pos.mpr ht) z hz).1, ?_⟩
      dsimp only
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hcone_bd : ∀ t : ℝ, 0 < t → ∀ y ∈ D,
      boundaryDist D (t • y) = t * boundaryDist D y :=
    fun t ht y hy ↦ (hcone_mem t ht y hy).2
  have h0_front : (0 : E) ∈ frontier D := by
    refine ⟨?_, ?_⟩
    · rw [mem_closure_iff_nhds]
      intro U hU
      obtain ⟨x₀, hx₀⟩ := hDc.nonempty
      have hlim : Tendsto (fun t : ℝ ↦ Real.exp t • x₀) atBot (𝓝 ((0 : ℝ) • x₀)) :=
        Real.tendsto_exp_atBot.smul tendsto_const_nhds
      rw [zero_smul] at hlim
      obtain ⟨t, htU⟩ := (hlim.eventually hU).exists
      exact ⟨Real.exp t • x₀, htU, (hflow x₀ hx₀ t).1⟩
    · rwa [hDo.interior_eq]
  have hJ_img : inversion (0 : E) 1 '' D = D := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy0 : y ≠ 0 := fun h ↦ h0 (h ▸ hy)
      have hpos : 0 < (‖y‖ ^ 2)⁻¹ := inv_pos.mpr (pow_pos (norm_pos_iff.mpr hy0) 2)
      rw [inversion_zero_one_apply]
      exact (hcone_mem _ hpos y hy).1
    · intro hz
      have hz0 : z ≠ 0 := fun h ↦ h0 (h ▸ hz)
      have hpos : 0 < (‖z‖ ^ 2)⁻¹ := inv_pos.mpr (pow_pos (norm_pos_iff.mpr hz0) 2)
      refine ⟨inversion (0 : E) 1 z, ?_, inversion_inversion (0 : E) one_ne_zero z⟩
      rw [inversion_zero_one_apply]
      exact (hcone_mem _ hpos z hz).1
  exact ⟨h0_front, hcone_img, hcone_bd, hJ_img⟩

end RichardInversionCone

/-! ### Converse inversion-cone quasihyperbolic isometries -/

section ConverseInversionCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Converse inversion-cone quasihyperbolic isometry**: if $p \in \partial \Omega$, $b \in E$,
$c > 0$, $Q \in O(E)$, and $\Omega$ is a positive cone centered at $p$
($p + t(\Omega - p) = \Omega$ for all $t > 0$), then
$f(x) = b + c Q \frac{x - p}{|x - p|^2}$ is a bijective quasihyperbolic isometry from $\Omega$
onto $\Omega' = b + c Q(\Omega - p)$. -/
theorem isQuasihyperbolicIsometry_inversion_cone
    {Ω : Set E} (hΩo : IsOpen Ω) {p b : E} (hp : p ∈ frontier Ω)
    {c : ℝ} (hc : 0 < c) (Q : E ≃ₗᵢ[ℝ] E)
    (hcone : ∀ t : ℝ, 0 < t → (fun x ↦ p + t • (x - p)) '' Ω = Ω) :
    let f : E → E := fun x ↦ b + c • Q (inversion 0 1 (x - p))
    let Ω' : Set E := (fun x ↦ b + c • Q (x - p)) '' Ω
    Set.BijOn f Ω Ω' ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω, quasihyperbolicDist Ω' (f x) (f y) = quasihyperbolicDist Ω x y := by
  intro f Ω'
  let D : Set E := (-p + ·) '' Ω
  let J : E → E := inversion (0 : E) 1
  have hp_not : p ∉ Ω := by
    have := hp.2
    rwa [hΩo.interior_eq] at this
  have h0_not : (0 : E) ∉ D := by
    rintro ⟨x, hx, hx0⟩
    apply hp_not
    have : x = p := by
      have : -p + x = 0 := hx0
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using this)
    exact this ▸ hx
  have hDo : IsOpen D := by
    have hD_eq : D = (p + ·) ⁻¹' Ω := by
      ext y
      simp only [D, mem_image, mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [add_neg_cancel_left] using hx
      · intro hy
        exact ⟨p + y, hy, by simp⟩
    rw [hD_eq]
    exact hΩo.preimage (continuous_const.add continuous_id)
  have hD_cone : ∀ t : ℝ, 0 < t → (t • ·) '' D = D := by
    intro t ht
    ext y
    simp only [D, mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hmem : p + t • (x - p) ∈ Ω := by
        rw [← hcone t ht]
        exact ⟨x, hx, rfl⟩
      exact ⟨p + t • (x - p), hmem, by simp [sub_eq_add_neg, add_comm]⟩
    · rintro ⟨x, hx, rfl⟩
      have hmem : p + t⁻¹ • (x - p) ∈ Ω := by
        rw [← hcone t⁻¹ (inv_pos.mpr ht)]
        exact ⟨x, hx, rfl⟩
      refine ⟨t⁻¹ • (x - p), ⟨p + t⁻¹ • (x - p), hmem, by simp [sub_eq_add_neg]⟩, ?_⟩
      simp [sub_eq_add_neg, add_comm, smul_smul, mul_inv_cancel₀ ht.ne']
  have hD_bd : ∀ t : ℝ, 0 < t → ∀ y ∈ D, boundaryDist D (t • y) = t * boundaryDist D y := by
    intro t ht y _
    have h1 := boundaryDist_smul₀ ht.ne' D y
    rw [← image_smul, hD_cone t ht, abs_of_pos ht] at h1
    exact h1
  have hD0 : ∀ y ∈ D, y ≠ 0 := fun y hy h ↦ h0_not (h ▸ hy)
  have hJ_maps : MapsTo J D D := by
    intro y hy
    have hy0 := hD0 y hy
    have hpos : 0 < (‖y‖ ^ 2)⁻¹ := inv_pos.mpr (pow_pos (norm_pos_iff.mpr hy0) 2)
    dsimp only [J]
    rw [inversion_zero_one_apply, ← hD_cone _ hpos]
    exact ⟨y, hy, rfl⟩
  have hJ_left : LeftInvOn J J D := fun y _ ↦ inversion_inversion (0 : E) one_ne_zero y
  have hJ_right : RightInvOn J J D := fun y _ ↦ inversion_inversion (0 : E) one_ne_zero y
  have hJ_c1 : ContDiffOn ℝ 1 J D := fun y hy ↦
    (contDiffAt_inversion (n := 1) (hD0 y hy)).contDiffWithinAt
  have hJ_lam : ∀ y ∈ D, 0 < (‖y‖ ^ 2)⁻¹ := fun y hy ↦
    inv_pos.mpr (pow_pos (norm_pos_iff.mpr (hD0 y hy)) 2)
  have hJ_df : ∀ y ∈ D, ∀ v : E, ‖fderiv ℝ J y v‖ = (‖y‖ ^ 2)⁻¹ * ‖v‖ := fun y _ v ↦ by
    rw [fderiv_inversion, smul_apply, norm_smul, Real.norm_eq_abs]
    simp [dist_zero_right, inv_pow, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖y‖))]
  have hJ_bd : ∀ y ∈ D, boundaryDist D (J y) = (‖y‖ ^ 2)⁻¹ * boundaryDist D y := by
    intro y hy
    dsimp only [J]
    rw [inversion_zero_one_apply]
    exact hD_bd _ (hJ_lam y hy) y hy
  have hJ_isom : ∀ x ∈ D, ∀ y ∈ D,
      quasihyperbolicDist D (J x) (J y) = quasihyperbolicDist D x y :=
    fun x hx y hy ↦ quasihyperbolicDist_eq_of_c1_diffeo hDo hDo hJ_c1 hJ_c1 hJ_maps hJ_maps
      hJ_left hJ_right hJ_lam hJ_df hJ_bd hx hy
  have hΩ'_eq : Ω' = (fun y ↦ b + c • Q y) '' D := by
    ext z
    simp only [Ω', D, mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-p + x, ⟨x, hx, rfl⟩, by simp [sub_eq_add_neg, add_comm]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp [sub_eq_add_neg, add_comm]⟩
  have hT_bij : Set.BijOn (fun x ↦ -p + x) Ω D :=
    ⟨fun x hx ↦ ⟨x, hx, rfl⟩, fun x _ y _ hxy ↦ add_left_cancel hxy,
      fun _ hy ↦ hy⟩
  have hJ_bij : Set.BijOn J D D :=
    ⟨hJ_maps, fun x _ y _ hxy ↦ by
      have := congrArg J hxy
      simpa [J, inversion_inversion (0 : E) one_ne_zero] using this,
      fun y hy ↦ ⟨J y, hJ_maps hy, inversion_inversion (0 : E) one_ne_zero y⟩⟩
  obtain ⟨hS_bij, hS_isom⟩ := quasihyperbolicDist_similarity_bijOn b hc Q D
  rw [← hΩ'_eq] at hS_bij hS_isom
  have hf_eq : f = (fun y ↦ b + c • Q y) ∘ J ∘ (fun x ↦ -p + x) := by
    ext x
    simp [f, J, sub_eq_add_neg, add_comm]
  refine ⟨?_, fun x hx y hy ↦ ?_⟩
  · rw [hf_eq]
    exact hS_bij.comp (hJ_bij.comp hT_bij)
  · have hTx : -p + x ∈ D := ⟨x, hx, rfl⟩
    have hTy : -p + y ∈ D := ⟨y, hy, rfl⟩
    have hfx : f x = b + c • Q (J (-p + x)) := by simp [f, J, sub_eq_add_neg, add_comm]
    have hfy : f y = b + c • Q (J (-p + y)) := by simp [f, J, sub_eq_add_neg, add_comm]
    rw [hfx, hfy, hΩ'_eq, quasihyperbolicDist_similarity b hc Q D,
      hJ_isom (-p + x) hTx (-p + y) hTy, quasihyperbolicDist_add_left (-p) Ω x y]

end ConverseInversionCone

/-! ### Higher-dimensional classification (`Thm:higher-dimension-classification`) -/

section HigherDimClassification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Higher-dimensional classification of quasihyperbolic isometries**
(`Thm:higher-dimension-classification`): let $\dim_{\mathbb{R}} E \ge 3$, let
$\Omega, \Omega' \subsetneq E$ be proper connected open domains, and let $f : \Omega \to \Omega'$
be a surjective map. Then $f$ is a quasihyperbolic isometry if and only if either $f$ is the
restriction of a Euclidean similarity $x \mapsto b + c Q x$ ($c > 0$, $Q \in O(E)$), or there
exist $p \in \partial\Omega$, $b \in E$, $c > 0$, and $Q \in O(E)$ such that
$f(x) = b + c Q \frac{x - p}{|x - p|^2}$ on $\Omega$ and $p + t(\Omega - p) = \Omega$ for all
$t > 0$; in the second case, $\Omega' = b + c Q(\Omega - p)$. -/
theorem higher_dim_quasihyperbolicIsometry_classification
    (hdim : 3 ≤ Module.finrank ℝ E)
    {Ω Ω' : Set E} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : E → E} (hmaps : Set.MapsTo f Ω Ω') (hsurj : Set.SurjOn f Ω Ω') :
    (∀ x ∈ Ω, ∀ y ∈ Ω,
        quasihyperbolicDist Ω' (f x) (f y) = quasihyperbolicDist Ω x y) ↔
      (∃ (c : ℝ) (Q : E ≃ₗᵢ[ℝ] E) (b : E), 0 < c ∧ ∀ x ∈ Ω, f x = b + c • Q x) ∨
        (∃ (p b : E) (c : ℝ) (Q : E ≃ₗᵢ[ℝ] E),
          p ∈ frontier Ω ∧ 0 < c ∧
            (∀ t : ℝ, 0 < t → (fun x ↦ p + t • (x - p)) '' Ω = Ω) ∧
            (∀ x ∈ Ω, f x = b + c • Q (inversion 0 1 (x - p))) ∧
            Ω' = (fun x ↦ b + c • Q (x - p)) '' Ω) := by
  constructor
  · intro hisom
    have hinj : InjOn f Ω := by
      intro x hx y hy hxy
      have h0 : quasihyperbolicDist Ω x y = 0 := by
        rw [← hisom x hx y hy, hxy, quasihyperbolicDist_self]
      have hj0 : distRatio Ω x y = 0 := le_antisymm
        ((distRatio_le_quasihyperbolicDist hΩo hΩc hΩne hx hy).trans_eq h0)
        (distRatio_nonneg hΩo hΩne hx hy)
      exact (distRatio_eq_zero_iff hΩo hΩne hx hy).mp hj0
    have hbij : Set.BijOn f Ω Ω' := ⟨hmaps, hinj, hsurj⟩
    obtain ⟨r, A, a, hr, hcases⟩ :=
      martinOsgood_mobius_of_three_le_finrank hdim hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hbij hisom
    have hAsurj : Function.Surjective A :=
      LinearMap.surjective_of_injective (f := (A : E →ₗ[ℝ] E)) A.injective
    let Q : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ofSurjective A hAsurj
    have hQ : ∀ x : E, Q x = A x := fun x ↦ by
      rw [LinearIsometryEquiv.coe_ofSurjective A hAsurj]
    rcases hcases with hsim | ⟨p, hp_not, hinv⟩
    · left
      refine ⟨r, Q, a, hr, fun x hx ↦ ?_⟩
      rw [hsim x hx, hQ x, add_comm]
    · right
      let b : E := a + r • Q p
      have hf_eq : ∀ x ∈ Ω, f x = b + r • Q (inversion 0 1 (x - p)) := fun x hx ↦ by
        rw [hinv x hx, inversion_sub_eq p x, map_add, smul_add, ← hQ, ← hQ]
        dsimp only [b]
        abel
      let D : Set E := (-p + ·) '' Ω
      let J : E → E := inversion (0 : E) 1
      have hD_eq : D = (p + ·) ⁻¹' Ω := by
        ext y
        simp only [D, mem_image, mem_preimage]
        constructor
        · rintro ⟨x, hx, rfl⟩; simpa [add_neg_cancel_left] using hx
        · intro hy; exact ⟨p + y, hy, by simp⟩
      have hDo : IsOpen D := hD_eq ▸ hΩo.preimage (continuous_const.add continuous_id)
      have hDc : IsConnected D :=
        hΩc.image (-p + ·) (continuous_const.add continuous_id).continuousOn
      have h0_not : (0 : E) ∉ D := by
        rw [hD_eq, mem_preimage, add_zero]
        exact hp_not
      have hDne : Dᶜ.Nonempty := ⟨0, h0_not⟩
      have hΩ'_img : Ω' = (fun y ↦ b + r • Q y) '' (J '' D) := by
        rw [← hbij.image_eq]
        ext z
        simp only [mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨J (-p + x), ⟨-p + x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
          rw [hf_eq x hx]
          simp [J, sub_eq_add_neg, add_comm]
        · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
          refine ⟨x, hx, ?_⟩
          rw [hf_eq x hx]
          simp [J, sub_eq_add_neg, add_comm]
      have hJ_isom : ∀ u ∈ D, ∀ v ∈ D,
          quasihyperbolicDist (J '' D) (J u) (J v) = quasihyperbolicDist D u v := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        have hfx_eq : b + r • Q (J (-p + x)) = f x := by
          rw [hf_eq x hx]; simp [J, sub_eq_add_neg, add_comm]
        have hfy_eq : b + r • Q (J (-p + y)) = f y := by
          rw [hf_eq y hy]; simp [J, sub_eq_add_neg, add_comm]
        rw [← quasihyperbolicDist_similarity b hr Q (J '' D) (J (-p + x)) (J (-p + y)),
          ← hΩ'_img, hfx_eq, hfy_eq, hisom x hx y hy, ← quasihyperbolicDist_add_left (-p) Ω x y]
      obtain ⟨h0_front, hD_cone, -, hJ_img⟩ :=
        richard_inversion_cone hDo hDc hDne h0_not hJ_isom
      have hp_front : p ∈ frontier Ω := by
        let h_homeo := Homeomorph.addLeft p
        have himg : (h_homeo '' D) = Ω := by
          ext x
          simp only [h_homeo, Homeomorph.coe_addLeft, D, mem_image]
          constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [add_neg_cancel_left] using hy
          · intro hx; exact ⟨-p + x, ⟨x, hx, rfl⟩, by simp⟩
        rw [← himg, ← h_homeo.image_frontier]
        exact ⟨0, h0_front, by simp [h_homeo]⟩
      have hΩ_cone : ∀ t : ℝ, 0 < t → (fun x ↦ p + t • (x - p)) '' Ω = Ω := by
        intro t ht
        ext x
        simp only [mem_image]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hyD : -p + y ∈ D := ⟨y, hy, rfl⟩
          have hmem : t • (-p + y) ∈ D := by
            rw [← hD_cone t ht]
            exact ⟨-p + y, hyD, rfl⟩
          rcases hmem with ⟨z, hz, hz_eq⟩
          have : p + t • (y - p) = z := by
            have := congrArg (p + ·) hz_eq
            simpa [sub_eq_add_neg, add_comm] using this.symm
          exact this ▸ hz
        · intro hx
          have hxD : -p + x ∈ D := ⟨x, hx, rfl⟩
          have hmem : t⁻¹ • (-p + x) ∈ D := by
            rw [← hD_cone t⁻¹ (inv_pos.mpr ht)]
            exact ⟨-p + x, hxD, rfl⟩
          rcases hmem with ⟨y, hy, hy_eq⟩
          refine ⟨y, hy, ?_⟩
          have := congrArg (fun w ↦ p + t • w) hy_eq
          simpa [sub_eq_add_neg, add_comm, smul_smul, mul_inv_cancel₀ ht.ne'] using this
      have hΩ'_final : Ω' = (fun x ↦ b + r • Q (x - p)) '' Ω := by
        rw [hΩ'_img, hJ_img]
        ext z
        simp only [D, mem_image]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, by simp [add_comm, sub_eq_add_neg]⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨-p + x, ⟨x, hx, rfl⟩, by simp [add_comm, sub_eq_add_neg]⟩
      exact ⟨p, b, r, Q, hp_front, hr, hΩ_cone, hf_eq, hΩ'_final⟩
  · rintro (⟨c, Q, b, hc, hf_sim⟩ | ⟨p, b, c, Q, hp, hc, hcone, hf_inv, hΩ'_eq⟩)
    · have hΩ'_eq : Ω' = (fun x ↦ b + c • Q x) '' Ω := by
        rw [← hsurj.image_eq_of_mapsTo hmaps]
        ext z
        simp only [mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hf_sim x hx).symm⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hf_sim x hx⟩
      intro x hx y hy
      rw [hf_sim x hx, hf_sim y hy, hΩ'_eq, quasihyperbolicDist_similarity b hc Q Ω x y]
    · obtain ⟨-, hisom⟩ := isQuasihyperbolicIsometry_inversion_cone hΩo hp hc Q hcone
      intro x hx y hy
      rw [hf_inv x hx, hf_inv y hy, hΩ'_eq]
      exact hisom x hx y hy

end HigherDimClassification

section InradiusRigidity

/-- Any open proper cone domain $p + t(\Omega - p) = \Omega$ ($t > 0$) has infinite inradius. -/
theorem inradius_eq_top_of_cone
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩne_nonempty : Ω.Nonempty) (hΩne : Ωᶜ.Nonempty)
    {p : E} (hcone : ∀ t : ℝ, 0 < t → (fun x ↦ p + t • (x - p)) '' Ω = Ω) :
    inradius Ω = ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hΩne_nonempty
  have hδ₀ : 0 < boundaryDist Ω x₀ := boundaryDist_pos_of_isOpen hΩo hΩne hx₀
  have hmem : ∀ t : ℝ, 0 < t → p + t • (x₀ - p) ∈ Ω := fun t ht ↦ by
    rw [← hcone t ht]
    exact ⟨x₀, hx₀, rfl⟩
  have hbd : ∀ t : ℝ, 0 < t → boundaryDist Ω (p + t • (x₀ - p)) = t * boundaryDist Ω x₀ := by
    intro t ht
    have himg : (p + ·) '' (t • ((-p + ·) '' Ω)) = Ω := by
      rw [← image_smul, image_image, image_image]
      simpa [sub_eq_add_neg, add_comm] using hcone t ht
    calc boundaryDist Ω (p + t • (x₀ - p))
        = boundaryDist ((p + ·) '' (t • ((-p + ·) '' Ω))) (p + t • (-p + x₀)) := by
          rw [himg, add_comm (-p) x₀, ← sub_eq_add_neg]
      _ = boundaryDist (t • ((-p + ·) '' Ω)) (t • (-p + x₀)) := by
          rw [boundaryDist_add_left]
      _ = |t| * boundaryDist ((-p + ·) '' Ω) (-p + x₀) := boundaryDist_smul₀ ht.ne' _ _
      _ = t * boundaryDist Ω x₀ := by rw [abs_of_pos ht, boundaryDist_add_left]
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun M hM ↦ ?_
  by_contra! hlt
  let t : ℝ := (M.toReal + 1) / boundaryDist Ω x₀
  have ht : 0 < t := div_pos (by linarith [ENNReal.toReal_nonneg (a := M)]) hδ₀
  have hle1 : ENNReal.ofReal (t * boundaryDist Ω x₀) ≤ inradius Ω := by
    rw [← hbd t ht]
    exact boundaryDist_le_inradius (hmem t ht)
  have hle2 : ENNReal.ofReal (M.toReal + 1) ≤ inradius Ω := by
    have ht_eq : t * boundaryDist Ω x₀ = M.toReal + 1 := div_mul_cancel₀ _ hδ₀.ne'
    rwa [ht_eq] at hle1
  have hM_lt : M < ENNReal.ofReal (M.toReal + 1) := by
    nth_rw 1 [← ENNReal.ofReal_toReal hM.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := M)])).mpr
      (by linarith)
  exact (hM_lt.trans_le hle2).not_gt hlt

/-- **Higher-dimensional finite-inradius similarity rigidity**
(`cor:inradius-all-dimensions`, $n \ge 3$): in dimension
$\dim_{\mathbb{R}} E \ge 3$, every surjective quasihyperbolic isometry
$f : (\Omega, k_\Omega) \to (\Omega', k_{\Omega'})$ between proper connected open domains with
$\min(R_\Omega, R_{\Omega'}) < \infty$ is the restriction of a Euclidean similarity. -/
theorem higher_dim_similarity_of_inradius_lt_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E)
    {Ω Ω' : Set E} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : E → E} (hmaps : Set.MapsTo f Ω Ω') (hsurj : Set.SurjOn f Ω Ω')
    (hisom : ∀ x ∈ Ω, ∀ y ∈ Ω,
      quasihyperbolicDist Ω' (f x) (f y) = quasihyperbolicDist Ω x y)
    (hfin : min (inradius Ω) (inradius Ω') < ⊤) :
    ∃ (c : ℝ) (Q : E ≃ₗᵢ[ℝ] E) (b : E), 0 < c ∧ ∀ x ∈ Ω, f x = b + c • Q x := by
  rcases (higher_dim_quasihyperbolicIsometry_classification hdim hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne
      hmaps hsurj).mp hisom with hsim | ⟨p, b, c, Q, -, hc, hcone, -, hΩ'_eq⟩
  · exact hsim
  · have hRΩ : inradius Ω = ⊤ := inradius_eq_top_of_cone hΩo hΩc.nonempty hΩne hcone
    have hΩ'_sim : Ω' = (b + ·) '' (c • (Q '' ((-p + ·) '' Ω))) := by
      rw [hΩ'_eq]
      ext z
      simp only [mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨c • Q (-p + x), ⟨Q (-p + x), ⟨-p + x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩,
          by simp [sub_eq_add_neg, add_comm]⟩
      · rintro ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x, hx, by simp [sub_eq_add_neg, add_comm]⟩
    have hRΩ' : inradius Ω' = ⊤ := by
      rw [hΩ'_sim, inradius_add_left, inradius_smul₀ hc.ne', inradius_linearIsometry,
        inradius_add_left, hRΩ, abs_of_pos hc, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    rw [hRΩ, hRΩ', min_self] at hfin
    exact absurd hfin (lt_irrefl ⊤)

end InradiusRigidity

end

end Arxiv261124282
