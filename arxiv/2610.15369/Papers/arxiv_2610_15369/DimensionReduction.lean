module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rintaro Okahara, Kei Kobayashi, "Three
   Homoscedastic Gaussian Components Have at Most Four Modes", arXiv:2610.15369,
   https://arxiv.org/abs/2610.15369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15369.EquilateralSharpness
public import Papers.arxiv_2610_15369.WhiteningGeometry

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Orthogonal Dimension Reduction and Higher-Dimensional Sharpness

Orthogonal subspace decomposition and higher-dimensional sharpness constructions for Rintaro
Okahara and Kei Kobayashi, *Three Homoscedastic Gaussian Components Have at Most Four Modes*
(`arXiv:2610.15369`, `Four_Modes_arXiv_HTMLfix.tex`):

* **Orthogonal subspace factorization**: When the component means of an isotropic
  three-component Gaussian mixture on $\mathbb{R}^d$ lie in a two-dimensional linear subspace $P$,
  the density factors across $P \oplus P^\perp$ as a Gaussian transverse factor times the planar
  mixture on $P$, inducing an explicit bijection of mode sets (`modesSubspaceLinearIsometryEquiv`).
* **Planar reduction**: For any $d \ge 2$ and positive-definite covariance $S$, shifting by $\mu_2$,
  whitening by $S^{-1/2}$, and projecting onto a two-dimensional subspace containing the centered
  whitened means produces a planar isotropic mixture with the same mode cardinality and identical
  Euclidean triangle classification (`exists_planar_reduction_modes`).
* **Higher-dimensional sharpness**: Isometric coordinate embedding `embed2DtoRd` of $\mathbb{R}^2$
  into $\mathbb{R}^d$ ($d \ge 2$) followed by unwhitening realizes four modes in the acute class
  and three modes in the obtuse, right, and collinear classes for every $d \ge 2$ and $S \succ 0$.

## Main declarations

* `Papers.arxiv_2610_15369.homoscedasticThreeMixture_one_add_of_mem_orthogonal`,
  `Papers.arxiv_2610_15369.homoscedasticThreeMixture_one_isometry_add_orthogonal`,
  `Papers.arxiv_2610_15369.modesSubspaceLinearIsometryEquiv`,
  `Papers.arxiv_2610_15369.modes_subspace_linearIsometry_finite_iff`,
  `Papers.arxiv_2610_15369.ncard_modes_subspace_linearIsometry`.
* `Papers.arxiv_2610_15369.exists_two_dim_submodule_containing_range`,
  `Papers.arxiv_2610_15369.exists_planar_reduction_modes`.
* `Papers.arxiv_2610_15369.embed2DtoRd`,
  `Papers.arxiv_2610_15369.modesEmbed2DtoRdEquiv`,
  `Papers.arxiv_2610_15369.exists_finset_card_four_subset_modes_equilateral_highDim`,
  `Papers.arxiv_2610_15369.four_le_ncard_modes_equilateral_highDim`,
  `Papers.arxiv_2610_15369.exists_finset_card_three_subset_modes_highDim_of_separated`,
  `Papers.arxiv_2610_15369.three_le_ncard_modes_obtuse_highDim`,
  `Papers.arxiv_2610_15369.three_le_ncard_modes_right_highDim`,
  `Papers.arxiv_2610_15369.three_le_ncard_modes_collinear_highDim`.

## Source correspondence

* Section 1 `\label{cor:dimension}` (lines 99–106) and Section 6 (lines 807–830):
  `Papers.arxiv_2610_15369.homoscedasticThreeMixture_one_add_of_mem_orthogonal`,
  `Papers.arxiv_2610_15369.modesSubspaceLinearIsometryEquiv`,
  `Papers.arxiv_2610_15369.exists_two_dim_submodule_containing_range`,
  `Papers.arxiv_2610_15369.exists_planar_reduction_modes`,
  `Papers.arxiv_2610_15369.embed2DtoRd`,
  `Papers.arxiv_2610_15369.four_le_ncard_modes_equilateral_highDim`,
  `Papers.arxiv_2610_15369.three_le_ncard_modes_obtuse_highDim`,
  `Papers.arxiv_2610_15369.three_le_ncard_modes_right_highDim`,
  `Papers.arxiv_2610_15369.three_le_ncard_modes_collinear_highDim`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2610_15369

/-! ### Orthogonal Subspace Factorization and Mode Correspondence -/

section OrthogonalSubspace

variable {d : ℕ}

/-- When all component means lie in a linear subspace $P \le \mathbb{R}^d$, the isotropic
three-component Gaussian mixture factors across $u + v \in P \oplus P^\perp$ as
$e^{-\|v\|^2 / 2} f(u)$. -/
theorem homoscedasticThreeMixture_one_add_of_mem_orthogonal
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {ν : Fin 3 → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ν i ∈ P)
    (w : Fin 3 → ℝ) {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ P) (hv : v ∈ Pᗮ) :
    homoscedasticThreeMixture 1 ν w (u + v) =
      Real.exp (-‖v‖ ^ 2 / 2) * homoscedasticThreeMixture 1 ν w u := by
  rw [homoscedasticThreeMixture_one_apply, homoscedasticThreeMixture_one_apply,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have horth : ⟪u - ν i, v⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (P.sub_mem hu (hν i)) hv
  have hnorm : ‖(u + v) - ν i‖ ^ 2 = ‖u - ν i‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [show (u + v) - ν i = (u - ν i) + v by abel, norm_add_sq_real, horth]; ring
  rw [hnorm, show -(‖u - ν i‖ ^ 2 + ‖v‖ ^ 2) / 2 =
    -‖v‖ ^ 2 / 2 + -‖u - ν i‖ ^ 2 / 2 by ring, Real.exp_add]; ring

/-- Rewriting an isotropic mixture with means in a two-dimensional isometric image $e(\mathbb{R}^2)
= P$ at $e(z) + v$ ($v \in P^\perp$) in terms of the planar mixture on $\mathbb{R}^2$. -/
theorem homoscedasticThreeMixture_one_isometry_add_orthogonal
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] P)
    (ν₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (w : Fin 3 → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ Pᗮ) :
    homoscedasticThreeMixture 1 (fun i ↦ (e (ν₂ i) : EuclideanSpace ℝ (Fin d))) w
        ((e z : EuclideanSpace ℝ (Fin d)) + v) =
      ((2 * Real.pi) ^ (-((d : ℝ) - 2) / 2) * Real.exp (-‖v‖ ^ 2 / 2)) *
        homoscedasticThreeMixture 1 ν₂ w z := by
  let ν : Fin 3 → EuclideanSpace ℝ (Fin d) := fun i ↦ (e (ν₂ i) : EuclideanSpace ℝ (Fin d))
  rw [homoscedasticThreeMixture_one_add_of_mem_orthogonal P (fun i ↦ (e (ν₂ i)).2) w (e z).2 hv,
    homoscedasticThreeMixture_one_apply, homoscedasticThreeMixture_one_apply]
  have hpi : (2 * Real.pi) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi) ^ (-((d : ℝ) - 2) / 2) * (2 * Real.pi) ^ (-(2 : ℕ) / (2 : ℝ)) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; push_cast; ring
  have hsum : ∑ i : Fin 3, w i * Real.exp (-‖(e z : EuclideanSpace ℝ (Fin d)) - ν i‖ ^ 2 / 2) =
      ∑ i : Fin 3, w i * Real.exp (-‖z - ν₂ i‖ ^ 2 / 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnorm : ‖(e z : EuclideanSpace ℝ (Fin d)) - ν i‖ = ‖z - ν₂ i‖ := by
      have hsub : (e z : EuclideanSpace ℝ (Fin d)) - ν i =
          (e (z - ν₂ i) : EuclideanSpace ℝ (Fin d)) := by
        rw [map_sub, Submodule.coe_sub]
      rw [hsub]
      exact e.norm_map (z - ν₂ i)
    rw [hnorm]
  rw [hsum, hpi]; ring

private noncomputable def projPlanar (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] P) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (P.starProjection.codRestrict P (Submodule.starProjection_apply_mem P))

private lemma projPlanar_apply (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] P) (x : EuclideanSpace ℝ (Fin d)) :
    projPlanar P e x = e.symm ⟨P.starProjection x, Submodule.starProjection_apply_mem P x⟩ := rfl

private lemma coe_projPlanar (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] P) (x : EuclideanSpace ℝ (Fin d)) :
    (e (projPlanar P e x) : EuclideanSpace ℝ (Fin d)) = P.starProjection x := by
  rw [projPlanar_apply, e.apply_symm_apply]

private lemma projPlanar_coe (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] P) (z : EuclideanSpace ℝ (Fin 2)) :
    projPlanar P e (e z : EuclideanSpace ℝ (Fin d)) = z := by
  apply e.injective; apply Subtype.ext
  rw [coe_projPlanar, Submodule.starProjection_eq_self_iff.mpr (e z).2]

private lemma sub_coe_projPlanar_mem_orthogonal (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] P) (x : EuclideanSpace ℝ (Fin d)) :
    x - (e (projPlanar P e x) : EuclideanSpace ℝ (Fin d)) ∈ Pᗮ := by
  rw [coe_projPlanar]; exact Submodule.sub_starProjection_mem_orthogonal x

private lemma mem_modes_isometry_iff (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] P)
    (ν₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    (e z₀ : EuclideanSpace ℝ (Fin d)) ∈
        modes (homoscedasticThreeMixture 1 (fun i ↦ (e (ν₂ i) : EuclideanSpace ℝ (Fin d))) w) ↔
      z₀ ∈ modes (homoscedasticThreeMixture 1 ν₂ w) := by
  let g := homoscedasticThreeMixture 1 (fun i ↦ (e (ν₂ i) : EuclideanSpace ℝ (Fin d))) w
  let g₂ := homoscedasticThreeMixture 1 ν₂ w
  let cd : ℝ := (2 * Real.pi) ^ (-((d : ℝ) - 2) / 2)
  have hcd : 0 < cd := Real.rpow_pos_of_pos (by positivity) _
  have hg_zero (z : EuclideanSpace ℝ (Fin 2)) : g (e z : EuclideanSpace ℝ (Fin d)) = cd * g₂ z := by
    have h := homoscedasticThreeMixture_one_isometry_add_orthogonal P e ν₂ w z Pᗮ.zero_mem
    simpa [g, g₂, cd] using h
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · rw [mem_modes_iff, IsLocalMax, IsMaxFilter] at hz ⊢
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ (e z : EuclideanSpace ℝ (Fin d)) :=
      continuous_subtype_val.comp e.continuous
    filter_upwards [hcont.continuousAt.tendsto hz] with z hle
    change g (e z : EuclideanSpace ℝ (Fin d)) ≤ g (e z₀ : EuclideanSpace ℝ (Fin d)) at hle
    change g₂ z ≤ g₂ z₀
    rw [hg_zero z, hg_zero z₀] at hle
    exact le_of_mul_le_mul_left hle hcd
  · rw [mem_modes_iff, IsLocalMax, IsMaxFilter] at hz ⊢
    have hcont : ContinuousAt (projPlanar P e) (e z₀ : EuclideanSpace ℝ (Fin d)) :=
      (projPlanar P e).continuous.continuousAt
    rw [ContinuousAt, projPlanar_coe] at hcont
    filter_upwards [hcont hz] with x hle
    change g₂ (projPlanar P e x) ≤ g₂ z₀ at hle
    change g x ≤ g (e z₀ : EuclideanSpace ℝ (Fin d))
    let u := (e (projPlanar P e x) : EuclideanSpace ℝ (Fin d))
    let v := x - u
    have hv : v ∈ Pᗮ := sub_coe_projPlanar_mem_orthogonal P e x
    have hx_eq : x = u + v := by simp only [v]; abel
    have hgx : g x = (cd * Real.exp (-‖v‖ ^ 2 / 2)) * g₂ (projPlanar P e x) := by
      conv_lhs => rw [hx_eq]
      exact homoscedasticThreeMixture_one_isometry_add_orthogonal P e ν₂ w (projPlanar P e x) hv
    have hexp_le : Real.exp (-‖v‖ ^ 2 / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖v‖]
    have hg₂_nn : 0 ≤ g₂ (projPlanar P e x) :=
      homoscedasticThreeMixture_nonneg 1 ν₂ (fun i ↦ (hw i).le) _
    rw [hgx, hg_zero z₀]
    calc (cd * Real.exp (-‖v‖ ^ 2 / 2)) * g₂ (projPlanar P e x)
        ≤ (cd * 1) * g₂ z₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hcd.le) hle hg₂_nn (by positivity)
      _ = cd * g₂ z₀ := by ring

private lemma mem_subspace_of_mem_modes_isometry (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] P)
    (ν₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ modes (homoscedasticThreeMixture 1
      (fun i ↦ (e (ν₂ i) : EuclideanSpace ℝ (Fin d))) w)) :
    (e (projPlanar P e x₀) : EuclideanSpace ℝ (Fin d)) = x₀ := by
  by_contra hne
  let g := homoscedasticThreeMixture 1 (fun i ↦ (e (ν₂ i) : EuclideanSpace ℝ (Fin d))) w
  let g₂ := homoscedasticThreeMixture 1 ν₂ w
  let cd : ℝ := (2 * Real.pi) ^ (-((d : ℝ) - 2) / 2)
  have hcd : 0 < cd := Real.rpow_pos_of_pos (by positivity) _
  let u₀ := (e (projPlanar P e x₀) : EuclideanSpace ℝ (Fin d))
  let v₀ := x₀ - u₀
  have hv₀_mem : v₀ ∈ Pᗮ := sub_coe_projPlanar_mem_orthogonal P e x₀
  have hv₀_ne : v₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  have hg₂_pos : 0 < g₂ (projPlanar P e x₀) :=
    homoscedasticThreeMixture_pos Matrix.PosDef.one ν₂ hw _
  obtain ⟨δ, hδ, hmax⟩ := Metric.eventually_nhds_iff.mp hx₀
  set t := min (1 / 2 : ℝ) (δ / (2 * ‖v₀‖))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let xt := u₀ + (1 - t) • v₀
  have hdist : dist xt x₀ < δ := by
    have hsub : xt - x₀ = (-t) • v₀ := by
      dsimp only [xt, v₀]; rw [sub_smul, one_smul, neg_smul]; abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
    have ht_le : t ≤ δ / (2 * ‖v₀‖) := min_le_right _ _
    have hmul : t * (2 * ‖v₀‖) ≤ δ := (le_div_iff₀ (by positivity)).mp ht_le
    linarith
  have hxt_mem : (1 - t) • v₀ ∈ Pᗮ := Pᗮ.smul_mem (1 - t) hv₀_mem
  have hg_xt : g xt = (cd * Real.exp (-‖(1 - t) • v₀‖ ^ 2 / 2)) * g₂ (projPlanar P e x₀) :=
    homoscedasticThreeMixture_one_isometry_add_orthogonal P e ν₂ w (projPlanar P e x₀) hxt_mem
  have hg_x₀ : g x₀ = (cd * Real.exp (-‖v₀‖ ^ 2 / 2)) * g₂ (projPlanar P e x₀) := by
    conv_lhs => rw [show x₀ = u₀ + v₀ by simp only [v₀]; abel]
    exact homoscedasticThreeMixture_one_isometry_add_orthogonal P e ν₂ w (projPlanar P e x₀) hv₀_mem
  have hnorm_lt : ‖(1 - t) • v₀‖ ^ 2 < ‖v₀‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht_lt_one), mul_pow]
    have hsq : (1 - t) ^ 2 < 1 := by nlinarith
    nlinarith [sq_pos_of_pos hv₀_pos]
  have hexp_lt : Real.exp (-‖v₀‖ ^ 2 / 2) < Real.exp (-‖(1 - t) • v₀‖ ^ 2 / 2) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hgt : g x₀ < g xt := by
    rw [hg_x₀, hg_xt]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hexp_lt hcd) hg₂_pos
  linarith [hmax hdist]

/-- Explicit bijection between the modes of an isotropic three-component Gaussian mixture on
$\mathbb{R}^d$ whose means lie in $e(\mathbb{R}^2) = P$ and the modes of the corresponding
planar mixture on $\mathbb{R}^2$. -/
noncomputable def modesSubspaceLinearIsometryEquiv
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] P)
    (ν₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    modes (homoscedasticThreeMixture 1 (fun i ↦ (e (ν₂ i) : EuclideanSpace ℝ (Fin d))) w) ≃
      modes (homoscedasticThreeMixture 1 ν₂ w) where
  toFun x := ⟨projPlanar P e x.1, by
    rw [← mem_modes_isometry_iff P e ν₂ hw,
      mem_subspace_of_mem_modes_isometry P e ν₂ hw x.2]
    exact x.2⟩
  invFun z := ⟨(e z.1 : EuclideanSpace ℝ (Fin d)),
    (mem_modes_isometry_iff P e ν₂ hw z.1).mpr z.2⟩
  left_inv x := Subtype.ext (mem_subspace_of_mem_modes_isometry P e ν₂ hw x.2)
  right_inv z := Subtype.ext (projPlanar_coe P e z.1)

@[simp] theorem modesSubspaceLinearIsometryEquiv_symm_apply
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] P)
    (ν₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (z : modes (homoscedasticThreeMixture 1 ν₂ w)) :
    ((modesSubspaceLinearIsometryEquiv P e ν₂ hw).symm z : EuclideanSpace ℝ (Fin d)) =
      (e z.1 : EuclideanSpace ℝ (Fin d)) := by rfl

theorem modesSubspaceLinearIsometryEquiv_apply_eq
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] P)
    (ν₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (x : modes (homoscedasticThreeMixture 1
      (fun i ↦ (e (ν₂ i) : EuclideanSpace ℝ (Fin d))) w)) :
    (e ((modesSubspaceLinearIsometryEquiv P e ν₂ hw x).1) : EuclideanSpace ℝ (Fin d)) = x.1 :=
  mem_subspace_of_mem_modes_isometry P e ν₂ hw x.2

/-- Finiteness of `modes` is preserved under orthogonal reduction to a two-dimensional
subspace containing the means. -/
theorem modes_subspace_linearIsometry_finite_iff
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] P)
    (ν₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    (modes (homoscedasticThreeMixture 1
      (fun i ↦ (e (ν₂ i) : EuclideanSpace ℝ (Fin d))) w)).Finite ↔
      (modes (homoscedasticThreeMixture 1 ν₂ w)).Finite :=
  (modesSubspaceLinearIsometryEquiv P e ν₂ hw).finite_iff

/-- Exact mode count `Set.ncard` is preserved under orthogonal reduction to a two-dimensional
subspace containing the means. -/
theorem ncard_modes_subspace_linearIsometry
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] P)
    (ν₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    (modes (homoscedasticThreeMixture 1
      (fun i ↦ (e (ν₂ i) : EuclideanSpace ℝ (Fin d))) w)).ncard =
      (modes (homoscedasticThreeMixture 1 ν₂ w)).ncard :=
  Set.ncard_congr
    (fun x hx ↦ ((modesSubspaceLinearIsometryEquiv P e ν₂ hw ⟨x, hx⟩) : EuclideanSpace ℝ (Fin 2)))
    (fun x hx ↦ (modesSubspaceLinearIsometryEquiv P e ν₂ hw ⟨x, hx⟩).2)
    (fun _ _ _ _ hxy ↦ congrArg Subtype.val
      ((modesSubspaceLinearIsometryEquiv P e ν₂ hw).injective (Subtype.ext hxy)))
    (fun z hz ↦ ⟨((modesSubspaceLinearIsometryEquiv P e ν₂ hw).symm ⟨z, hz⟩ :
        EuclideanSpace ℝ (Fin d)),
      ((modesSubspaceLinearIsometryEquiv P e ν₂ hw).symm ⟨z, hz⟩).2,
      congrArg Subtype.val
        ((modesSubspaceLinearIsometryEquiv P e ν₂ hw).apply_symm_apply ⟨z, hz⟩)⟩)

end OrthogonalSubspace

/-! ### Two-Dimensional Subspace Extension and General Whitened Planar Reduction -/

section PlanarReduction

private lemma finrank_span_range_le_two {d : ℕ}
    {ν : Fin 3 → EuclideanSpace ℝ (Fin d)} (hν2 : ν 2 = 0) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range ν)) ≤ 2 := by
  have hsub : Submodule.span ℝ (Set.range ν) ≤
      Submodule.span ℝ ({ν 0, ν 1} : Set (EuclideanSpace ℝ (Fin d))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · change ν 2 ∈ Submodule.span ℝ ({ν 0, ν 1} : Set (EuclideanSpace ℝ (Fin d)))
      rw [hν2]; exact Submodule.zero_mem _
  calc Module.finrank ℝ (Submodule.span ℝ (Set.range ν))
      ≤ Module.finrank ℝ (Submodule.span ℝ ({ν 0, ν 1} : Set (EuclideanSpace ℝ (Fin d)))) :=
        Submodule.finrank_mono hsub
    _ ≤ ({ν 0, ν 1} : Set (EuclideanSpace ℝ (Fin d))).toFinset.card := finrank_span_le_card _
    _ ≤ 2 := by
        rw [Set.toFinset_insert, Set.toFinset_singleton]
        exact (Finset.card_insert_le _ _).trans (by simp)

/-- For $d \ge 2$ and any triple $\nu : \mathrm{Fin}\,3 \to \mathbb{R}^d$ with $\nu_2 = 0$, there
exists a two-dimensional linear subspace $P \le \mathbb{R}^d$, a linear isometry equivalence
$e : \mathbb{R}^2 \simeq_{li} P$, and planar means $\nu_2 : \mathrm{Fin}\,3 \to \mathbb{R}^2$
representing $\nu_i = e(\nu_{2,i})$. -/
theorem exists_two_dim_submodule_containing_range {d : ℕ} (hd : 2 ≤ d)
    {ν : Fin 3 → EuclideanSpace ℝ (Fin d)} (hν2 : ν 2 = 0) :
    ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] P)
      (ν₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      ∀ i, (e (ν₂ i) : EuclideanSpace ℝ (Fin d)) = ν i := by
  let S₀ := Submodule.span ℝ (Set.range ν)
  have hS₀_le : Module.finrank ℝ S₀ ≤ 2 := finrank_span_range_le_two hν2
  have hsum : Module.finrank ℝ S₀ + Module.finrank ℝ S₀ᗮ = d := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal S₀
  let k := 2 - Module.finrank ℝ S₀
  have hk_le : k ≤ Module.finrank ℝ S₀ᗮ := by omega
  let bQ := stdOrthonormalBasis ℝ S₀ᗮ
  let f : Fin k → S₀ᗮ := fun j ↦ bQ (Fin.castLE hk_le j)
  have hf_lin : LinearIndependent ℝ f :=
    bQ.toBasis.linearIndependent.comp (Fin.castLE hk_le) (Fin.castLE_injective hk_le)
  let Q₀ : Submodule ℝ S₀ᗮ := Submodule.span ℝ (Set.range f)
  have hQ₀_rank : Module.finrank ℝ Q₀ = k := by
    rw [finrank_span_eq_card hf_lin, Fintype.card_fin]
  let P : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := S₀ ⊔ Q₀.map S₀ᗮ.subtype
  have hdisj : Disjoint S₀ (Q₀.map S₀ᗮ.subtype) := by
    rw [Submodule.disjoint_def]
    rintro x hx ⟨y, _, rfl⟩
    exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hx y.2)
  have hP_rank : Module.finrank ℝ P = 2 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq S₀ (Q₀.map S₀ᗮ.subtype)
    rw [hdisj.eq_bot, finrank_bot, add_zero,
      Submodule.finrank_map_subtype_eq S₀ᗮ Q₀, hQ₀_rank] at hmod
    change Module.finrank ℝ P = Module.finrank ℝ S₀ + k at hmod
    omega
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] P :=
    ((stdOrthonormalBasis ℝ P).reindex (finCongr hP_rank)).repr.symm
  have hmem : ∀ i, ν i ∈ P := fun i ↦
    Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i))
  refine ⟨P, e, fun i ↦ e.symm ⟨ν i, hmem i⟩, fun i ↦ ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨ν i, hmem i⟩)

/-- **Orthogonal dimension reduction**: for every $d \ge 2$, positive-definite covariance $S$,
arbitrary means $\mu$, and positive weights $w$, there exist planar means
$\nu_2 : \mathrm{Fin}\,3 \to \mathbb{R}^2$ whose isotropic mixture has the same mode cardinality
and identical Euclidean triangle classification as the whitened means $S^{-1/2} \mu_i$. -/
theorem exists_planar_reduction_modes {d : ℕ} (hd : 2 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    ∃ ν₂ : Fin 3 → EuclideanSpace ℝ (Fin 2),
      Nonempty (modes (homoscedasticThreeMixture S μ w) ≃
        modes (homoscedasticThreeMixture 1 ν₂ w)) ∧
      ((modes (homoscedasticThreeMixture S μ w)).Finite ↔
        (modes (homoscedasticThreeMixture 1 ν₂ w)).Finite) ∧
      (modes (homoscedasticThreeMixture S μ w)).ncard =
        (modes (homoscedasticThreeMixture 1 ν₂ w)).ncard ∧
      (Collinear ℝ (Set.range ν₂) ↔ Collinear ℝ (Set.range (whitenedMeans S μ))) ∧
      (IsRightTriangle ν₂ ↔ IsRightTriangle (whitenedMeans S μ)) ∧
      (IsObtuseTriangle ν₂ ↔ IsObtuseTriangle (whitenedMeans S μ)) ∧
      (IsAcuteTriangle ν₂ ↔ IsAcuteTriangle (whitenedMeans S μ)) := by
  let ν : Fin 3 → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ whitenedMeans S μ i - whitenedMeans S μ 2
  obtain ⟨P, e, ν₂, hν₂⟩ :=
    exists_two_dim_submodule_containing_range hd (show ν 2 = 0 from sub_self _)
  have hfun_eq : (fun i ↦ (e (ν₂ i) : EuclideanSpace ℝ (Fin d))) = ν := funext hν₂
  let emb : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    P.subtypeₗᵢ.comp e.toLinearIsometry
  have hemb_eq : (fun i ↦ emb (ν₂ i)) = ν := funext hν₂
  have heqv_sub := modesSubspaceLinearIsometryEquiv P e ν₂ hw
  rw [hfun_eq] at heqv_sub
  have hfin_sub := modes_subspace_linearIsometry_finite_iff P e ν₂ hw
  rw [hfun_eq] at hfin_sub
  have hncard_sub := ncard_modes_subspace_linearIsometry P e ν₂ hw
  rw [hfun_eq] at hncard_sub
  have hfin_shift :
      (modes (homoscedasticThreeMixture S μ w)).Finite ↔
        (modes (homoscedasticThreeMixture 1 ν w)).Finite := by
    rw [modes_homoscedasticThreeMixture_finite_iff hS μ w,
      funext (homoscedasticThreeMixture_sub_right 1 (whitenedMeans S μ) w (whitenedMeans S μ 2))]
    exact (modes_comp_homeomorph_finite_iff (Homeomorph.addLeft (whitenedMeans S μ 2)) _).symm
  refine ⟨ν₂, ⟨(modesShiftedWhiteningEquiv hS μ w).trans heqv_sub⟩,
    hfin_shift.trans hfin_sub,
    (ncard_modes_homoscedasticThreeMixture_shifted hS μ w).trans hncard_sub,
    ?_, ?_, ?_, ?_⟩
  · rw [← collinear_range_linearIsometry_iff emb ν₂, hemb_eq]
    exact collinear_range_sub_right_iff (whitenedMeans S μ) (whitenedMeans S μ 2)
  · rw [← isRightTriangle_linearIsometry_iff emb ν₂, hemb_eq]
    exact isRightTriangle_sub_right_iff (whitenedMeans S μ) (whitenedMeans S μ 2)
  · rw [← isObtuseTriangle_linearIsometry_iff emb ν₂, hemb_eq]
    exact isObtuseTriangle_sub_right_iff (whitenedMeans S μ) (whitenedMeans S μ 2)
  · rw [← isAcuteTriangle_linearIsometry_iff emb ν₂, hemb_eq]
    exact isAcuteTriangle_sub_right_iff (whitenedMeans S μ) (whitenedMeans S μ 2)

end PlanarReduction

/-! ### Isometric Coordinate Embedding and Higher-Dimensional Sharpness -/

section HighDimSharpness

/-- Isometric linear embedding of $\mathbb{R}^2$ into $\mathbb{R}^d$ ($d \ge 2$) by padding
coordinates $k \ge 2$ with $0$. -/
noncomputable def embed2DtoRd {d : ℕ} (hd : 2 ≤ d) :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun z := WithLp.toLp 2 (fun k : Fin d ↦ if hk : (k : ℕ) < 2 then z ⟨k, hk⟩ else 0)
  map_add' x y := by
    ext k; dsimp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    ext k; dsimp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change ∑ k : Fin d, (if hk : (k : ℕ) < 2 then z ⟨k, hk⟩ else 0) ^ 2 = z 0 ^ 2 + z 1 ^ 2
    have hsplit : ∑ k : Fin d,
        (if hk : (k : ℕ) < 2 then z ⟨k, hk⟩ else 0) ^ 2 =
        ∑ k : Fin d, if (k : ℕ) < 2 then
          (if hk : (k : ℕ) < 2 then z ⟨k, hk⟩ else 0) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [hsplit, ← Finset.sum_filter]
    have hbij : Finset.sum (Finset.univ.filter fun k : Fin d ↦ (k : ℕ) < 2)
        (fun k ↦ (if hk : (k : ℕ) < 2 then z ⟨k, hk⟩ else 0) ^ 2) =
        z 0 ^ 2 + z 1 ^ 2 := by
      refine (Finset.sum_bij
        (fun (k : Fin d) (hk : k ∈ Finset.univ.filter fun k : Fin d ↦ (k : ℕ) < 2) ↦
          (⟨(k : ℕ), (Finset.mem_filter.mp hk).2⟩ : Fin 2))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ hab ↦ Fin.ext (congrArg (Fin.val : Fin 2 → ℕ) hab))
        (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hd⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
        (fun k hk ↦ ?_)).trans (Fin.sum_univ_two (fun j : Fin 2 ↦ z j ^ 2))
      simp only [(Finset.mem_filter.mp hk).2, ↓reduceDIte]
    exact hbij

theorem embed2DtoRd_def {d : ℕ} (hd : 2 ≤ d) :
    ⇑(embed2DtoRd hd) = fun z : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 (fun k : Fin d ↦ if hk : (k : ℕ) < 2 then z ⟨k, hk⟩ else 0) := by rfl

@[simp, grind =] theorem embed2DtoRd_apply {d : ℕ} (hd : 2 ≤ d)
    (z : EuclideanSpace ℝ (Fin 2)) (k : Fin d) :
    embed2DtoRd hd z k = if hk : (k : ℕ) < 2 then z ⟨k, hk⟩ else 0 := by rfl

/-- Mode bijection between an embedded planar isotropic mixture on $\mathbb{R}^d$ ($d \ge 2$) and
its planar mixture on $\mathbb{R}^2$. -/
noncomputable def modesEmbed2DtoRdEquiv {d : ℕ} (hd : 2 ≤ d)
    (ν₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    modes (homoscedasticThreeMixture 1 (fun i ↦ embed2DtoRd hd (ν₂ i)) w) ≃
      modes (homoscedasticThreeMixture 1 ν₂ w) :=
  modesSubspaceLinearIsometryEquiv
    (LinearMap.range (embed2DtoRd hd).toLinearMap) (embed2DtoRd hd).equivRange ν₂ hw

@[simp] theorem modesEmbed2DtoRdEquiv_symm_apply {d : ℕ} (hd : 2 ≤ d)
    (ν₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (z : modes (homoscedasticThreeMixture 1 ν₂ w)) :
    ((modesEmbed2DtoRdEquiv hd ν₂ hw).symm z : EuclideanSpace ℝ (Fin d)) =
      embed2DtoRd hd z.1 := by rfl

/-- Finiteness of `modes` is preserved under isometric embedding `embed2DtoRd`. -/
theorem modes_embed2DtoRd_finite_iff {d : ℕ} (hd : 2 ≤ d)
    (ν₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    (modes (homoscedasticThreeMixture 1 (fun i ↦ embed2DtoRd hd (ν₂ i)) w)).Finite ↔
      (modes (homoscedasticThreeMixture 1 ν₂ w)).Finite :=
  (modesEmbed2DtoRdEquiv hd ν₂ hw).finite_iff

/-- Exact mode count `Set.ncard` is preserved under isometric embedding `embed2DtoRd`. -/
theorem ncard_modes_embed2DtoRd {d : ℕ} (hd : 2 ≤ d)
    (ν₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    (modes (homoscedasticThreeMixture 1 (fun i ↦ embed2DtoRd hd (ν₂ i)) w)).ncard =
      (modes (homoscedasticThreeMixture 1 ν₂ w)).ncard :=
  ncard_modes_subspace_linearIsometry
    (LinearMap.range (embed2DtoRd hd).toLinearMap) (embed2DtoRd hd).equivRange ν₂ hw

/-- For every $d \ge 2$ and positive-definite $S$, embedding and unwhitening `equilateralMeans`
yields acute whitened means and an explicit four-element `Finset` inside `modes`. -/
theorem exists_finset_card_four_subset_modes_equilateral_highDim {d : ℕ} (hd : 2 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    let μ := fun i ↦ (whiteningCLE hS).symm (embed2DtoRd hd (equilateralMeans i))
    IsAcuteTriangle (whitenedMeans S μ) ∧
      ∃ M : Finset (EuclideanSpace ℝ (Fin d)), M.card = 4 ∧
        (M : Set (EuclideanSpace ℝ (Fin d))) ⊆
          modes (homoscedasticThreeMixture S μ uniformThreeWeights) := by
  intro μ
  have hν : whitenedMeans S μ = fun i ↦ embed2DtoRd hd (equilateralMeans i) :=
    whitenedMeans_whiteningCLE_symm hS _
  refine ⟨by rw [hν, isAcuteTriangle_linearIsometry_iff]
             exact isAcuteTriangle_equilateralMeans, ?_⟩
  let eqv := (modesWhiteningEquiv hS μ uniformThreeWeights).trans
    (hν ▸ modesEmbed2DtoRdEquiv hd equilateralMeans uniformThreeWeights_pos)
  let e : Fin 4 ↪ EuclideanSpace ℝ (Fin d) :=
    ⟨fun k ↦ (eqv.symm ⟨equilateralFourModes k,
        equilateralMixture_def ▸ equilateralFourModes_mem_modes k⟩ : EuclideanSpace ℝ (Fin d)),
      fun a b hab ↦ equilateralFourModes_injective
        (congrArg Subtype.val (eqv.symm.injective (Subtype.ext hab)))⟩
  refine ⟨Finset.univ.map e, by simp, fun z hz ↦ ?_⟩
  rw [Finset.coe_map, Finset.coe_univ, Set.image_univ] at hz; rcases hz with ⟨k, rfl⟩
  exact (eqv.symm ⟨equilateralFourModes k,
    equilateralMixture_def ▸ equilateralFourModes_mem_modes k⟩).2

/-- For every $d \ge 2$ and positive-definite $S$, the embedded equilateral mixture attains at
least $4$ modes whenever its mode set is finite. -/
theorem four_le_ncard_modes_equilateral_highDim {d : ℕ} (hd : 2 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    let μ := fun i ↦ (whiteningCLE hS).symm (embed2DtoRd hd (equilateralMeans i))
    IsAcuteTriangle (whitenedMeans S μ) ∧
      ((modes (homoscedasticThreeMixture S μ uniformThreeWeights)).Finite →
        4 ≤ (modes (homoscedasticThreeMixture S μ uniformThreeWeights)).ncard) := by
  intro μ
  refine ⟨(exists_finset_card_four_subset_modes_equilateral_highDim hd hS).1, fun hfin ↦ ?_⟩
  obtain ⟨M, hcard, hsub⟩ := (exists_finset_card_four_subset_modes_equilateral_highDim hd hS).2
  calc 4 = (M : Set (EuclideanSpace ℝ (Fin d))).ncard := by rw [Set.ncard_coe_finset, hcard]
    _ ≤ (modes (homoscedasticThreeMixture S μ uniformThreeWeights)).ncard :=
        Set.ncard_le_ncard hsub hfin

/-- Embedding and unwhitening any separated planar triple $\nu_2$ produces an explicit
three-element `Finset` inside `modes` for any $d \ge 2$ and positive-definite $S$. -/
theorem exists_finset_card_three_subset_modes_highDim_of_separated {d : ℕ} (hd : 2 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {ν₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hsep : ∀ i j, i ≠ j → 10 ≤ ‖ν₂ i - ν₂ j‖) :
    ∃ M : Finset (EuclideanSpace ℝ (Fin d)), M.card = 3 ∧
      (M : Set (EuclideanSpace ℝ (Fin d))) ⊆
        modes (homoscedasticThreeMixture S
          (fun i ↦ (whiteningCLE hS).symm (embed2DtoRd hd (ν₂ i))) uniformThreeWeights) := by
  let μ := fun i ↦ (whiteningCLE hS).symm (embed2DtoRd hd (ν₂ i))
  have hν : whitenedMeans S μ = fun i ↦ embed2DtoRd hd (ν₂ i) :=
    whitenedMeans_whiteningCLE_symm hS _
  obtain ⟨M₀, hcard₀, hsub₀⟩ := exists_finset_card_three_subset_modes_of_separated hsep
  refine ⟨M₀.map ⟨fun y ↦ (whiteningCLE hS).symm (embed2DtoRd hd y),
      (whiteningCLE hS).symm.injective.comp (embed2DtoRd hd).injective⟩,
    by simp [hcard₀], fun z hz ↦ ?_⟩
  rw [Finset.coe_map, Set.mem_image] at hz; rcases hz with ⟨y, hy, rfl⟩
  have h1 : embed2DtoRd hd y ∈
      modes (homoscedasticThreeMixture 1 (whitenedMeans S μ) uniformThreeWeights) := by
    rw [hν]
    exact ((modesEmbed2DtoRdEquiv hd ν₂ uniformThreeWeights_pos).symm ⟨y, hsub₀ hy⟩).2
  exact ((modesWhiteningEquiv hS μ uniformThreeWeights).symm ⟨embed2DtoRd hd y, h1⟩).2

private lemma three_le_ncard_modes_highDim_of_separated {d : ℕ} (hd : 2 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {ν₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hsep : ∀ i j, i ≠ j → 10 ≤ ‖ν₂ i - ν₂ j‖)
    (hfin : (modes (homoscedasticThreeMixture S
      (fun i ↦ (whiteningCLE hS).symm (embed2DtoRd hd (ν₂ i))) uniformThreeWeights)).Finite) :
    3 ≤ (modes (homoscedasticThreeMixture S
      (fun i ↦ (whiteningCLE hS).symm (embed2DtoRd hd (ν₂ i))) uniformThreeWeights)).ncard := by
  obtain ⟨M, hcard, hsub⟩ := exists_finset_card_three_subset_modes_highDim_of_separated hd hS hsep
  calc 3 = (M : Set (EuclideanSpace ℝ (Fin d))).ncard := by rw [Set.ncard_coe_finset, hcard]
    _ ≤ (modes (homoscedasticThreeMixture S
          (fun i ↦ (whiteningCLE hS).symm (embed2DtoRd hd (ν₂ i)))
          uniformThreeWeights)).ncard :=
        Set.ncard_le_ncard hsub hfin

/-- For every $d \ge 2$ and positive-definite $S$, embedding and unwhitening `obtuseSeparatedMeans`
yields obtuse whitened means with at least $3$ modes whenever its mode set is finite. -/
theorem three_le_ncard_modes_obtuse_highDim {d : ℕ} (hd : 2 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    let μ := fun i ↦ (whiteningCLE hS).symm (embed2DtoRd hd (obtuseSeparatedMeans i))
    IsObtuseTriangle (whitenedMeans S μ) ∧
      ((modes (homoscedasticThreeMixture S μ uniformThreeWeights)).Finite →
        3 ≤ (modes (homoscedasticThreeMixture S μ uniformThreeWeights)).ncard) :=
  ⟨by rw [whitenedMeans_whiteningCLE_symm, isObtuseTriangle_linearIsometry_iff]
      exact isObtuseTriangle_obtuseSeparatedMeans,
    three_le_ncard_modes_highDim_of_separated hd hS
      (fun _ _ ↦ ten_le_norm_obtuseSeparatedMeans_sub)⟩

/-- For every $d \ge 2$ and positive-definite $S$, embedding and unwhitening `rightSeparatedMeans`
yields right-triangle whitened means with at least $3$ modes whenever its mode set is finite. -/
theorem three_le_ncard_modes_right_highDim {d : ℕ} (hd : 2 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    let μ := fun i ↦ (whiteningCLE hS).symm (embed2DtoRd hd (rightSeparatedMeans i))
    IsRightTriangle (whitenedMeans S μ) ∧
      ((modes (homoscedasticThreeMixture S μ uniformThreeWeights)).Finite →
        3 ≤ (modes (homoscedasticThreeMixture S μ uniformThreeWeights)).ncard) :=
  ⟨by rw [whitenedMeans_whiteningCLE_symm, isRightTriangle_linearIsometry_iff]
      exact isRightTriangle_rightSeparatedMeans,
    three_le_ncard_modes_highDim_of_separated hd hS
      (fun _ _ ↦ ten_le_norm_rightSeparatedMeans_sub)⟩

/-- For every $d \ge 2$ and positive-definite $S$, embedding and unwhitening
`collinearSeparatedMeans` yields collinear whitened means with at least $3$ modes whenever its
mode set is finite. -/
theorem three_le_ncard_modes_collinear_highDim {d : ℕ} (hd : 2 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    let μ := fun i ↦ (whiteningCLE hS).symm (embed2DtoRd hd (collinearSeparatedMeans i))
    Collinear ℝ (Set.range (whitenedMeans S μ)) ∧
      ((modes (homoscedasticThreeMixture S μ uniformThreeWeights)).Finite →
        3 ≤ (modes (homoscedasticThreeMixture S μ uniformThreeWeights)).ncard) :=
  ⟨by rw [whitenedMeans_whiteningCLE_symm, collinear_range_linearIsometry_iff]
      exact collinear_collinearSeparatedMeans,
    three_le_ncard_modes_highDim_of_separated hd hS
      (fun _ _ ↦ ten_le_norm_collinearSeparatedMeans_sub)⟩

end HighDimSharpness

end Papers.arxiv_2610_15369
