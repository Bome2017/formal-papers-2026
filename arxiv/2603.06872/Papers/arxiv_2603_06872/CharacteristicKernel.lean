module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boumediene Hamzi, Houman Owhadi, Umesh Vaidya, "Kernel Methods for Some Transport Equations with
Application to Learning Kernels for the Approximation of Koopman Eigenfunctions: A Unified Approach
via Variational Methods, Green's Functions and the Method of Characteristics", arXiv:2603.06872
(2026-03-06, v1), https://arxiv.org/abs/2603.06872v1. Original paper copyright (c) 2026 Boumediene
Hamzi, Houman Owhadi, Umesh Vaidya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
proofs, and formalization notes translated into Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2603_06872.KernelGallery
public import Papers.arxiv_2603_06872.KoopmanLinearization

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characteristic Coordinate Kernels and Backward Laplace Coordinates

Formalization under standard Lean axioms of the rank-one characteristic-coordinate reproducing
kernels, their one-dimensional Kolmogorov RKHS inner-product geometry, backward Laplace
coordinates, uniform exponential truncation estimates, and exact orbit-derivative discrepancy
identities from Section 4.4 of `arXiv:2603.06872v1` (all declarations in
`namespace Papers.arxiv_2603_06872`).

## Main declarations

* `rankOneKernel_real_apply`, `rankOneKernel_symm`, `rankOneKernel_fin_sum_eq_sq`,
  `kolmogorovSpace_rankOneKernel_eq_smul`, `kolmogorovSpace_rankOneKernel_eq_span`,
  `kolmogorovSpaceRankOneEquiv`, `inner_kolmogorovSpaceRankOneEquiv_smul`,
  `norm_sq_kolmogorovSpaceRankOneEquiv_smul`, `rankOneKernel_inner_ne_div_l2_norm_sq`,
  `finrank_kolmogorovSpace_rankOneKernel`, `continuous_of_mem_kolmogorovSpace_rankOneKernel`:
  one-dimensional Kolmogorov RKHS structure, exact unit-norm feature inner product, and linear
  isometric equivalence with `ℝ` for rank-one product kernels `rankOneKernel ξ`.
* `paperCharCoord`, `paperTruncCharCoord`, `integrableOn_paperCharCoord`,
  `continuousOn_paperCharCoord`, `continuousOn_paperTruncCharCoord`, `paperCharKernel_properties`,
  `paperTruncCharKernel_properties`, `abs_paperTruncCharCoord_sub_le`, `abs_paperTruncResidual_le`,
  `tendstoUniformlyOn_paperTruncCharCoord`, `tendstoUniformlyOn_paperTruncResidual`,
  `hasDerivAt_paperTruncCharCoord_orbit`, `hasDerivAt_paperCharCoord_orbit`: regularity, kernel
  positive semidefiniteness, uniform exponential truncation convergence, and exact orbit-derivative
  identities for the backward Laplace coordinates.

## Source correspondence

* `main_koopman.tex` (`arXiv:2603.06872v1`, lines 1331–1547):
  - Rank-one characteristic kernel formula (`\label{eqn:kernel_path_integral}`, line 1333):
    `rankOneKernel_real_apply`, `rankOneKernel_symm`, `rankOneKernel_fin_sum_eq_sq`.
  - `\label{thm:char-kernel}` (lines 1337–1435): `kolmogorovSpace_rankOneKernel_eq_smul`,
    `kolmogorovSpace_rankOneKernel_eq_span`, `kolmogorovSpaceRankOneEquiv`,
    `inner_kolmogorovSpaceRankOneEquiv_smul`, `norm_sq_kolmogorovSpaceRankOneEquiv_smul`,
    `rankOneKernel_inner_ne_div_l2_norm_sq`, `finrank_kolmogorovSpace_rankOneKernel`,
    `continuous_of_mem_kolmogorovSpace_rankOneKernel`, `paperCharCoord`,
    `integrableOn_paperCharCoord`, `continuousOn_paperCharCoord`, `paperCharKernel_properties`,
    `hasDerivAt_paperCharCoord_orbit`.
  - `\label{thm:truncated-characteristic-kernel}` (lines 1442–1547): `paperTruncCharCoord`,
    `continuousOn_paperTruncCharCoord`, `paperTruncCharKernel_properties`,
    `abs_paperTruncCharCoord_sub_le`, `abs_paperTruncResidual_le`,
    `tendstoUniformlyOn_paperTruncCharCoord`, `tendstoUniformlyOn_paperTruncResidual`,
    `hasDerivAt_paperTruncCharCoord_orbit`.

## Formalization Notes

* `main_koopman.tex`, `\label{thm:char-kernel}` (Step 4, line 1391,
  `arXiv:2603.06872v1`) and `\label{thm:truncated-characteristic-kernel}` (Step 3, line 1489,
  `arXiv:2603.06872v1`): the proof writes the rank-one RKHS inner product on multiples `c₁ ξ`,
  `c₂ ξ` as `c₁ c₂ / ‖ξ‖²_{L²(Ω)}`. By the reproducing property `⟪K_x, K_y⟫ = K(x, y) = ξ(x) ξ(y)`,
  the canonical feature `ξ` has unit RKHS norm `‖ξ‖²_{H_K} = 1` and satisfies
  `⟪c₁ ξ, c₂ ξ⟫_{H_K} = c₁ c₂` independently of any measure on `Ω`
  (`inner_kolmogorovSpaceRankOneEquiv_smul`, `norm_sq_kolmogorovSpaceRankOneEquiv_smul`). On
  `Ω = [0, 2]` with `ξ = 1`, `‖ξ‖²_{L²([0, 2])} = 2`, so `(c₁ * c₂) / ∫_[0, 2] ξ² = 1 / 2 ≠ 1` at
  `c₁ = c₂ = 1` (`rankOneKernel_inner_ne_div_l2_norm_sq`).
* `main_koopman.tex`, `\label{thm:char-kernel}` (lines 1341 & 1349,
  `arXiv:2603.06872v1`) and `\label{thm:truncated-characteristic-kernel}` (lines 1446 & 1454–1456,
  `arXiv:2603.06872v1`): for `0 < lam`, integrating `e^{lam * s} w(f_nl(φ(s; x)))` over `(-∞, 0]`
  or `[-T, 0]` contributes the extra discrepancy term
  `2 * (w(f_nl(x)) - lam * ∫ e^{lam * s} w(f_nl(φ(s; x))) ds)` along orbits of `F = E_lin + f_nl`
  (`hasDerivAt_paperCharCoord_orbit`, `hasDerivAt_paperTruncCharCoord_orbit`). Repaired forward
  path-integral eigenfunctions and concrete nonlinear saddle counterexamples are formalized in
  `PathIntegralKernel` and `PathIntegralWitnesses`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_06872

open Dynamics.Semigroup Filter InnerProductSpace MeasureTheory RKHS Set Topology
open scoped BigOperators InnerProductSpace Interval NNReal

/-! ### 1. Rank-One Kolmogorov RKHS Structure and Inner-Product Geometry -/

section RankOneRKHS

/-- Real-valued specialization of `rankOneKernel`: `rankOneKernel ξ x y = ξ x * ξ y`. -/
theorem rankOneKernel_real_apply {X : Type*} (ξ : X → ℝ) (x y : X) :
    rankOneKernel ξ x y = ξ x * ξ y := by
  rw [rankOneKernel_apply, starRingEnd_apply, star_trivial]

/-- Real rank-one product kernels are symmetric: `rankOneKernel ξ x y = rankOneKernel ξ y x`. -/
theorem rankOneKernel_symm {X : Type*} (ξ : X → ℝ) (x y : X) :
    rankOneKernel ξ x y = rankOneKernel ξ y x := by
  rw [rankOneKernel_real_apply, rankOneKernel_real_apply, mul_comm]

/-- Finite quadratic forms of a real rank-one kernel factor as `(∑ i, c i * ξ (pts i)) ^ 2`. -/
theorem rankOneKernel_fin_sum_eq_sq {ι X : Type*} [Fintype ι] (ξ : X → ℝ) (pts : ι → X)
    (c : ι → ℝ) :
    ∑ i : ι, ∑ j : ι, c i * c j * rankOneKernel ξ (pts i) (pts j) =
      (∑ i : ι, c i * ξ (pts i)) ^ 2 := by
  simp only [rankOneKernel_real_apply, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma kerFun_rankOneKernel_apply {X : Type*} (ξ : X → ℝ) (y x : X) :
    kerFun (Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ)) y 1 x = ξ x * ξ y := by
  rw [kerFun_apply, thm1_forward (posSemidef_rankOneKernel ξ) x y, rankOneKernel_real_apply]

/-- When `ξ x₀ ≠ 0`, every `f` in `Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ)`
equals `(f x₀ / ξ x₀ ^ 2) • kerFun _ x₀ 1` and evaluates pointwise to `x ↦ (f x₀ / ξ x₀) * ξ x`. -/
theorem kolmogorovSpace_rankOneKernel_eq_smul {X : Type*} {ξ : X → ℝ} {x₀ : X} (hx₀ : ξ x₀ ≠ 0)
    (f : Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ)) :
    let H := Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ)
    f = (f x₀ / ξ x₀ ^ 2) • kerFun H x₀ 1 ∧ ∀ x : X, f x = (f x₀ / ξ x₀) * ξ x := by
  intro H
  have hker (y : X) : kerFun H y 1 = (ξ y / ξ x₀) • kerFun H x₀ 1 := by
    refine RKHS.ext fun x ↦ ?_
    rw [coe_smul, Pi.smul_apply, smul_eq_mul, kerFun_rankOneKernel_apply,
      kerFun_rankOneKernel_apply]
    field_simp [hx₀]
  have hrep (y : X) : ⟪kerFun H y 1, f⟫_ℝ = f y := by simp [kerFun_inner]
  have hval (x : X) : f x = (f x₀ / ξ x₀) * ξ x := by
    rw [← hrep x, hker x, inner_smul_left, starRingEnd_apply, star_trivial, hrep x₀]
    field_simp [hx₀]
  refine ⟨RKHS.ext fun x ↦ ?_, hval⟩
  rw [hval x, coe_smul, Pi.smul_apply, smul_eq_mul, kerFun_rankOneKernel_apply]
  field_simp [hx₀]

/-- When `ξ x₀ ≠ 0`, the Kolmogorov RKHS of `rankOneKernel ξ` is spanned by `kerFun _ x₀ 1`. -/
theorem kolmogorovSpace_rankOneKernel_eq_span {X : Type*} {ξ : X → ℝ} {x₀ : X} (hx₀ : ξ x₀ ≠ 0) :
    let H := Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ)
    Submodule.span ℝ ({kerFun H x₀ 1} : Set H) = ⊤ := by
  intro H
  rw [eq_top_iff]
  intro f _
  rw [(kolmogorovSpace_rankOneKernel_eq_smul hx₀ f).1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

private lemma norm_inv_smul_kerFun_rankOneKernel {X : Type*} {ξ : X → ℝ} {x₀ : X}
    (hx₀ : ξ x₀ ≠ 0) :
    ‖(ξ x₀)⁻¹ • kerFun (Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ)) x₀ 1‖ =
      1 := by
  have hk :
      ‖kerFun (Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ)) x₀ 1‖ = |ξ x₀| := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℝ),
      inner_kerFun_one, thm1_forward (posSemidef_rankOneKernel ξ) x₀ x₀,
      rankOneKernel_real_apply, RCLike.re_to_real, ← sq, Real.sqrt_sq_eq_abs]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, hk, inv_mul_cancel₀ (abs_ne_zero.mpr hx₀)]

/-- Linear isometric equivalence `ℝ ≃ₗᵢ[ℝ] KolmogorovSpace (posSemidef_rankOneKernel ξ)` sending
`c` to `c • ((ξ x₀)⁻¹ • kerFun _ x₀ 1)` (whose underlying function is `x ↦ c * ξ x`) when
`ξ x₀ ≠ 0`. -/
def kolmogorovSpaceRankOneEquiv {X : Type*} {ξ : X → ℝ} {x₀ : X} (hx₀ : ξ x₀ ≠ 0) :
    ℝ ≃ₗᵢ[ℝ] Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun c : ℝ ↦
        c • ((ξ x₀)⁻¹ •
          kerFun (Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ)) x₀ 1)
      invFun := fun f ↦ f x₀ / ξ x₀
      map_add' := fun a b ↦ add_smul a b _
      map_smul' := fun a b ↦ by simp [mul_smul]
      left_inv := fun c ↦ by
        dsimp only
        rw [coe_smul, coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          kerFun_rankOneKernel_apply]
        field_simp [hx₀]
      right_inv := fun f ↦ by
        dsimp only
        rw [smul_smul, show f x₀ / ξ x₀ * (ξ x₀)⁻¹ = f x₀ / ξ x₀ ^ 2 by ring]
        exact (kolmogorovSpace_rankOneKernel_eq_smul hx₀ f).1.symm }
    (fun c ↦ by rw [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, norm_smul,
      norm_inv_smul_kerFun_rankOneKernel hx₀, mul_one])
    (fun f ↦ by
      change ‖f x₀ / ξ x₀‖ ≤ ‖f‖
      have heq : (f x₀ / ξ x₀) • ((ξ x₀)⁻¹ •
          kerFun (Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ)) x₀ 1) = f := by
        rw [smul_smul, show f x₀ / ξ x₀ * (ξ x₀)⁻¹ = f x₀ / ξ x₀ ^ 2 by ring]
        exact (kolmogorovSpace_rankOneKernel_eq_smul hx₀ f).1.symm
      conv_rhs => rw [← heq, norm_smul, norm_inv_smul_kerFun_rankOneKernel hx₀, mul_one])

@[simp, grind =]
theorem kolmogorovSpaceRankOneEquiv_apply {X : Type*} {ξ : X → ℝ} {x₀ : X} (hx₀ : ξ x₀ ≠ 0)
    (c : ℝ) (x : X) : kolmogorovSpaceRankOneEquiv hx₀ c x = c * ξ x := by
  change (c • ((ξ x₀)⁻¹ •
    kerFun (Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ)) x₀ 1)) x = c * ξ x
  rw [coe_smul, coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    kerFun_rankOneKernel_apply]
  field_simp [hx₀]

/-- Exact RKHS inner product of scalar multiples of the canonical feature element
`φ_ξ := kolmogorovSpaceRankOneEquiv hx₀ 1` (evaluating pointwise to `ξ`): for all `c₁, c₂ : ℝ`,
`⟪c₁ • φ_ξ, c₂ • φ_ξ⟫_ℝ = c₁ * c₂`, independent of any ambient `L²` norm of `ξ`. -/
theorem inner_kolmogorovSpaceRankOneEquiv_smul {X : Type*} {ξ : X → ℝ} {x₀ : X} (hx₀ : ξ x₀ ≠ 0)
    (c₁ c₂ : ℝ) :
    let φξ := kolmogorovSpaceRankOneEquiv hx₀ 1
    ⟪c₁ • φξ, c₂ • φξ⟫_ℝ = c₁ * c₂ := by
  intro φξ
  have h1 : c₁ • φξ = kolmogorovSpaceRankOneEquiv hx₀ c₁ := by
    rw [← (kolmogorovSpaceRankOneEquiv hx₀).map_smul, smul_eq_mul, mul_one]
  have h2 : c₂ • φξ = kolmogorovSpaceRankOneEquiv hx₀ c₂ := by
    rw [← (kolmogorovSpaceRankOneEquiv hx₀).map_smul, smul_eq_mul, mul_one]
  rw [h1, h2, (kolmogorovSpaceRankOneEquiv hx₀).inner_map_map, real_inner_eq_re_inner,
    RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]

/-- Squared RKHS norm of a scalar multiple `c • kolmogorovSpaceRankOneEquiv hx₀ 1` of a nonzero
feature `ξ`: `‖c • φ_ξ‖ ^ 2 = c ^ 2`. -/
theorem norm_sq_kolmogorovSpaceRankOneEquiv_smul {X : Type*} {ξ : X → ℝ} {x₀ : X}
    (hx₀ : ξ x₀ ≠ 0) (c : ℝ) :
    ‖c • kolmogorovSpaceRankOneEquiv hx₀ 1‖ ^ 2 = c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_kolmogorovSpaceRankOneEquiv_smul hx₀ c c, sq]

/-- Counterexample to dividing the rank-one RKHS inner product by `‖ξ‖²_{L²(Ω)}`: on the compact
interval `Ω = Set.Icc (0 : ℝ) 2` with constant feature `ξ = 1` (`∫ x in Ω, ξ x ^ 2 = 2`), the
canonical RKHS element `φ_ξ` representing `ξ` satisfies `⟪(1 : ℝ) • φ_ξ, (1 : ℝ) • φ_ξ⟫_ℝ = 1`
whereas `((1 : ℝ) * 1) / ∫ x in Ω, ξ x ^ 2 = 1 / 2 ≠ 1`. -/
theorem rankOneKernel_inner_ne_div_l2_norm_sq :
    let Ω : Set ℝ := Icc (0 : ℝ) 2
    let ξ : ℝ → ℝ := fun _ ↦ 1
    let hx₀ : Ω.domRestrict ξ ⟨0, le_rfl, zero_le_two⟩ ≠ 0 := one_ne_zero
    let φξ := kolmogorovSpaceRankOneEquiv hx₀ 1
    (∀ x : Ω, φξ x = ξ x.1) ∧ (∫ x in Ω, ξ x ^ 2) = 2 ∧
      ⟪(1 : ℝ) • φξ, (1 : ℝ) • φξ⟫_ℝ = 1 ∧
      ((1 : ℝ) * 1) / (∫ x in Ω, ξ x ^ 2) = 1 / 2 ∧
      ((1 : ℝ) * 1) / (∫ x in Ω, ξ x ^ 2) ≠ ⟪(1 : ℝ) • φξ, (1 : ℝ) • φξ⟫_ℝ := by
  intro Ω ξ hx₀ φξ
  have hl2 : (∫ x in Ω, ξ x ^ 2) = 2 := by
    simp only [Ω, ξ, one_pow, setIntegral_const, Real.volume_real_Icc, sub_zero,
      max_eq_left zero_le_two, smul_eq_mul, mul_one]
  have hinner : ⟪(1 : ℝ) • φξ, (1 : ℝ) • φξ⟫_ℝ = 1 := by
    rw [inner_kolmogorovSpaceRankOneEquiv_smul hx₀ 1 1, mul_one]
  refine ⟨fun x ↦ ?_, hl2, hinner, by rw [hl2]; norm_num, ?_⟩
  · rw [kolmogorovSpaceRankOneEquiv_apply, one_mul]; rfl
  · rw [hl2, hinner]; norm_num

/-- For any nonzero feature `ξ : X → ℝ`, the Kolmogorov RKHS of `rankOneKernel ξ` has dimension
`1`. -/
theorem finrank_kolmogorovSpace_rankOneKernel {X : Type*} {ξ : X → ℝ} (hξ : ∃ x₀ : X, ξ x₀ ≠ 0) :
    Module.finrank ℝ (Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ)) = 1 := by
  obtain ⟨x₀, hx₀⟩ := hξ
  rw [← (kolmogorovSpaceRankOneEquiv hx₀).toLinearEquiv.finrank_eq, Module.finrank_self]

/-- When `ξ : X → ℝ` is continuous, every function in the Kolmogorov RKHS of `rankOneKernel ξ` is
continuous. -/
theorem continuous_of_mem_kolmogorovSpace_rankOneKernel {X : Type*} [TopologicalSpace X]
    {ξ : X → ℝ} (hξ : Continuous ξ)
    (f : Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ)) : Continuous f := by
  by_cases h : ∃ x₀ : X, ξ x₀ ≠ 0
  · obtain ⟨x₀, hx₀⟩ := h
    rw [show (f : X → ℝ) = fun x ↦ (f x₀ / ξ x₀) * ξ x from
      funext (kolmogorovSpace_rankOneKernel_eq_smul hx₀ f).2]
    exact continuous_const.mul hξ
  · push Not at h
    have hzero : (f : X → ℝ) = 0 := by
      ext x
      have hk0 : kerFun (Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ)) x 1 = 0 :=
        RKHS.ext fun y ↦ by rw [kerFun_rankOneKernel_apply, h y, zero_mul, coe_zero, Pi.zero_apply]
      have hrep : ⟪kerFun (Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ)) x 1,
          f⟫_ℝ = f x := by simp [kerFun_inner]
      rw [← hrep, hk0, inner_zero_left, Pi.zero_apply]
    exact hzero ▸ continuous_const

end RankOneRKHS

private lemma setIntegral_Iic_add_right (g : ℝ → ℝ) (t : ℝ) :
    (∫ s in Iic (0 : ℝ), g (s + t)) = ∫ u in Iic t, g u := by
  rw [← integral_indicator measurableSet_Iic, ← integral_sub_right_eq_self _ t,
    ← integral_indicator measurableSet_Iic]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
    simp only [indicator_apply, mem_Iic, sub_nonpos, sub_add_cancel])

private lemma hasDerivAt_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {f' g' : F} {x : ℝ} (hf : HasDerivAt f f' x)
    (hfg : ∀ t, f t = g t) (hd : f' = g') : HasDerivAt g g' x := by
  rw [← hd]
  exact hf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ (hfg t).symm)

/-! ### 2. Backward Laplace Coordinates, Truncation Bounds, and Orbit Discrepancy -/

section PaperBackwardCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Infinite-horizon backward Laplace coordinate
`paperCharCoord w fnl φ lam x = w x + ∫ s in Iic 0, exp (lam * s) * w (fnl (φ s x))`. -/
def paperCharCoord (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E) (lam : ℝ) (x : E) : ℝ :=
  w x + ∫ s in Iic (0 : ℝ), Real.exp (lam * s) * w (fnl (φ s x))

/-- Unfolding formula for `paperCharCoord`. -/
theorem paperCharCoord_def (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E) (lam : ℝ) (x : E) :
    paperCharCoord w fnl φ lam x =
      w x + ∫ s in Iic (0 : ℝ), Real.exp (lam * s) * w (fnl (φ s x)) := by rfl

@[simp, grind =]
theorem paperCharCoord_apply (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E) (lam : ℝ) (x : E) :
    paperCharCoord w fnl φ lam x =
      w x + ∫ s in Iic (0 : ℝ), Real.exp (lam * s) * w (fnl (φ s x)) := by rfl

/-- Finite-horizon truncated backward Laplace coordinate on `[-T, 0]`:
`paperTruncCharCoord w fnl φ lam T x = w x + ∫ s in Icc (-T) 0, exp (lam * s) * w (fnl (φ s x))`. -/
def paperTruncCharCoord (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E) (lam T : ℝ) (x : E) : ℝ :=
  w x + ∫ s in Icc (-T) (0 : ℝ), Real.exp (lam * s) * w (fnl (φ s x))

/-- Unfolding formula for `paperTruncCharCoord`. -/
theorem paperTruncCharCoord_def (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E) (lam T : ℝ)
    (x : E) : paperTruncCharCoord w fnl φ lam T x =
      w x + ∫ s in Icc (-T) (0 : ℝ), Real.exp (lam * s) * w (fnl (φ s x)) := by rfl

@[simp, grind =]
theorem paperTruncCharCoord_apply (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E) (lam T : ℝ)
    (x : E) : paperTruncCharCoord w fnl φ lam T x =
      w x + ∫ s in Icc (-T) (0 : ℝ), Real.exp (lam * s) * w (fnl (φ s x)) := by rfl

private lemma integrableOn_exp_mul_Iic {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (lam * s)) (Iic a) := by
  have hci : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t)) (Ici (-a)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (exp_neg_integrableOn_Ioi (-a) hlam)
  exact (hci.comp_neg_Iic (c := a)).congr_fun (fun s _ ↦ by simp [mul_neg]) measurableSet_Iic

private lemma integral_exp_mul_Iic {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    ∫ s in Iic a, Real.exp (lam * s) = Real.exp (lam * a) / lam := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (lam * s) / lam
  have hderiv : ∀ s ∈ Iic a, HasDerivAt g (Real.exp (lam * s)) s := fun s _ ↦
    hasDerivAt_congr
      (((Real.hasDerivAt_exp (lam * s)).comp s ((hasDerivAt_id s).const_mul lam)).div_const lam)
      (fun _ ↦ rfl) (by field_simp [hlam.ne'])
  have htend : Tendsto g atBot (𝓝 0) := by
    rw [show (0 : ℝ) = 0 / lam by simp]
    exact ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hlam)).div_const lam).congr
      fun _ ↦ rfl
  simpa only [g, sub_zero] using
    integral_Iic_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_mul_Iic hlam a) htend

/-- Absolute integrability on `(-∞, 0]` of `s ↦ exp (lam * s) * w (fnl (φ s x))` when `0 < lam` and
`w (fnl (φ · x))` is continuous and bounded on `(-∞, 0]`. -/
theorem integrableOn_paperCharCoord {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E} {lam M : ℝ}
    {x : E} (hlam : 0 < lam) (hcont : ContinuousOn (fun s : ℝ ↦ w (fnl (φ s x))) (Iic (0 : ℝ)))
    (hbound : ∀ s ≤ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (lam * s) * w (fnl (φ s x))) (Iic (0 : ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ Real.exp (lam * s) * w (fnl (φ s x)))
      (volume.restrict (Iic (0 : ℝ))) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      hcont).aestronglyMeasurable measurableSet_Iic
  refine ((integrableOn_exp_mul_Iic hlam 0).const_mul M).mono' hmeas
    ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hbound s hs) (Real.exp_pos _).le

private lemma continuousOn_setIntegral_exp_mul {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E}
    {lam M : ℝ} {Ω : Set E} {S : Set ℝ} (hS : MeasurableSet S) (hsub : S ⊆ Iic (0 : ℝ))
    (hlam : 0 < lam)
    (hcont : ContinuousOn (fun p : ℝ × E ↦ w (fnl (φ p.1 p.2))) (Iic (0 : ℝ) ×ˢ Ω))
    (hbound : ∀ x ∈ Ω, ∀ s ≤ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    ContinuousOn (fun x : E ↦ ∫ s in S, Real.exp (lam * s) * w (fnl (φ s x))) Ω := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro x₀
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict S)
    (fun s : ℝ ↦ M * Real.exp (lam * s)) (Filter.Eventually.of_forall fun x ↦ ?_)
    (Filter.Eventually.of_forall fun x ↦ ?_)
    (((integrableOn_exp_mul_Iic hlam 0).mono_set hsub).const_mul M) ?_
  · have hcx : ContinuousOn (fun s : ℝ ↦ w (fnl (φ s x.1))) S :=
      hcont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hsub hs, x.2⟩
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      hcx).aestronglyMeasurable hS
  · refine (ae_restrict_mem hS).mono fun s hs ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound x.1 x.2 s (hsub hs)) (Real.exp_pos _).le
  · refine (ae_restrict_mem hS).mono fun s hs ↦ ?_
    exact (continuous_const.mul (hcont.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) fun x ↦ ⟨hsub hs, x.2⟩)).tendsto x₀

/-- Continuity of `paperCharCoord` on `Ω` via dominated convergence when `0 < lam` and
`(s, x) ↦ w (fnl (φ s x))` is continuous and uniformly bounded on `(-∞, 0] × Ω`. -/
theorem continuousOn_paperCharCoord {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E} {lam M : ℝ}
    {Ω : Set E} (hlam : 0 < lam)
    (hcont : ContinuousOn (fun p : ℝ × E ↦ w (fnl (φ p.1 p.2))) (Iic (0 : ℝ) ×ˢ Ω))
    (hbound : ∀ x ∈ Ω, ∀ s ≤ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    ContinuousOn (paperCharCoord w fnl φ lam) Ω :=
  w.continuous.continuousOn.add
    (continuousOn_setIntegral_exp_mul measurableSet_Iic Subset.rfl hlam hcont hbound)

/-- Continuity of `paperTruncCharCoord` on `Ω` when `0 < lam` and
`(s, x) ↦ w (fnl (φ s x))` is continuous and bounded on `(-∞, 0] × Ω`. -/
theorem continuousOn_paperTruncCharCoord {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E}
    {lam T M : ℝ} {Ω : Set E} (hlam : 0 < lam)
    (hcont : ContinuousOn (fun p : ℝ × E ↦ w (fnl (φ p.1 p.2))) (Iic (0 : ℝ) ×ˢ Ω))
    (hbound : ∀ x ∈ Ω, ∀ s ≤ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    ContinuousOn (paperTruncCharCoord w fnl φ lam T) Ω :=
  w.continuous.continuousOn.add
    (continuousOn_setIntegral_exp_mul measurableSet_Icc Icc_subset_Iic_self hlam hcont hbound)

/-- Symmetry, joint continuity, and positive semidefiniteness on `Ω` of the rank-one kernel built
from `paperCharCoord`. -/
theorem paperCharKernel_properties {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E} {lam M : ℝ}
    {Ω : Set E} (hlam : 0 < lam) (hfnl : Continuous fnl) (hφ : Continuous (Function.uncurry φ))
    (hbound : ∀ x ∈ Ω, ∀ s ≤ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    let ξ : Ω → ℝ := fun x ↦ paperCharCoord w fnl φ lam x.1
    (∀ x y : Ω, rankOneKernel ξ x y = rankOneKernel ξ y x) ∧
      Continuous (Function.uncurry (rankOneKernel ξ)) ∧ Matrix.PosSemidef (rankOneKernel ξ) := by
  intro ξ
  have hξ : Continuous ξ := continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_paperCharCoord hlam (w.continuous.comp (hfnl.comp hφ)).continuousOn hbound)
  exact ⟨rankOneKernel_symm ξ, continuous_rankOneKernel hξ, posSemidef_rankOneKernel ξ⟩

/-- Symmetry, joint continuity, and positive semidefiniteness on `Ω` of the rank-one kernel built
from `paperTruncCharCoord`. -/
theorem paperTruncCharKernel_properties {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E}
    {lam T M : ℝ} {Ω : Set E} (hlam : 0 < lam) (hfnl : Continuous fnl)
    (hφ : Continuous (Function.uncurry φ))
    (hbound : ∀ x ∈ Ω, ∀ s ≤ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    let ξT : Ω → ℝ := fun x ↦ paperTruncCharCoord w fnl φ lam T x.1
    (∀ x y : Ω, rankOneKernel ξT x y = rankOneKernel ξT y x) ∧
      Continuous (Function.uncurry (rankOneKernel ξT)) ∧ Matrix.PosSemidef (rankOneKernel ξT) := by
  intro ξT
  have hξT : Continuous ξT := continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_paperTruncCharCoord hlam (w.continuous.comp (hfnl.comp hφ)).continuousOn hbound)
  exact ⟨rankOneKernel_symm ξT, continuous_rankOneKernel hξT, posSemidef_rankOneKernel ξT⟩

/-- Exponential truncation error bound: for `0 < lam`, `0 ≤ T`, and `|w (fnl (φ s x))| ≤ M` on
`(-∞, 0]`, `|paperTruncCharCoord ... T x - paperCharCoord ... x| ≤ (M / lam) * exp (-lam * T)`. -/
theorem abs_paperTruncCharCoord_sub_le {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E}
    {lam T M : ℝ} {x : E} (hlam : 0 < lam) (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun s : ℝ ↦ w (fnl (φ s x))) (Iic (0 : ℝ)))
    (hbound : ∀ s ≤ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    |paperTruncCharCoord w fnl φ lam T x - paperCharCoord w fnl φ lam x| ≤
      (M / lam) * Real.exp (-lam * T) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * w (fnl (φ s x))
  have hint : IntegrableOn g (Iic (0 : ℝ)) := integrableOn_paperCharCoord hlam hcont hbound
  have hsplit : ∫ s in Iic (0 : ℝ), g s = (∫ s in Iic (-T), g s) + ∫ s in Ioc (-T) 0, g s := by
    rw [← Iic_union_Ioc_eq_Iic (neg_nonpos.mpr hT), setIntegral_union (Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc (hint.mono_set (Iic_subset_Iic.mpr (neg_nonpos.mpr hT)))
      (hint.mono_set Ioc_subset_Iic_self)]
  have hdiff : paperTruncCharCoord w fnl φ lam T x - paperCharCoord w fnl φ lam x =
      -∫ s in Iic (-T), g s := by
    rw [paperTruncCharCoord_def, paperCharCoord_def, integral_Icc_eq_integral_Ioc, hsplit]; ring
  rw [hdiff, abs_neg, ← Real.norm_eq_abs]
  calc ‖∫ s in Iic (-T), g s‖
      ≤ ∫ s in Iic (-T), M * Real.exp (lam * s) :=
        norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic hlam (-T)).const_mul M)
          ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
            dsimp only [g]
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
            exact mul_le_mul_of_nonneg_right (hbound s (hs.trans (neg_nonpos.mpr hT)))
              (Real.exp_pos _).le)
    _ = (M / lam) * Real.exp (-lam * T) := by
        rw [integral_const_mul, integral_exp_mul_Iic hlam (-T), mul_neg, ← neg_mul]; ring

/-- Exponential decay bound on the boundary term `|-exp (-lam * T) * w (fnl (φ (-T) x))|` for
`0 ≤ T`. -/
theorem abs_paperTruncResidual_le {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E} {lam T M : ℝ}
    {x : E} (hT : 0 ≤ T) (hbound : ∀ s ≤ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    |-Real.exp (-lam * T) * w (fnl (φ (-T) x))| ≤ M * Real.exp (-lam * T) := by
  rw [neg_mul, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hbound (-T) (neg_nonpos.mpr hT)) (Real.exp_pos _).le

/-- Uniform convergence on `Ω` of `paperTruncCharCoord w fnl φ lam T` to `paperCharCoord` as
`T → ∞`. -/
theorem tendstoUniformlyOn_paperTruncCharCoord {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E}
    {lam M : ℝ} {Ω : Set E} (hlam : 0 < lam)
    (hcont : ∀ x ∈ Ω, ContinuousOn (fun s : ℝ ↦ w (fnl (φ s x))) (Iic (0 : ℝ)))
    (hbound : ∀ x ∈ Ω, ∀ s ≤ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    TendstoUniformlyOn (fun T x ↦ paperTruncCharCoord w fnl φ lam T x)
      (paperCharCoord w fnl φ lam) atTop Ω := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htend : Tendsto (fun T : ℝ ↦ (max M 0 / lam) * Real.exp (-lam * T)) atTop (𝓝 0) := by
    have hcomp := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))).const_mul (max M 0 / lam)
    rw [mul_zero] at hcomp
    exact hcomp.congr fun _ ↦ rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ), htend.eventually (gt_mem_nhds hε)] with T hT hTε
    x hx
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_paperTruncCharCoord_sub_le hlam hT (hcont x hx) fun s hs ↦
    (hbound x hx s hs).trans (le_max_left M 0)).trans_lt hTε

/-- Uniform convergence to `0` on `Ω` of `-exp (-lam * T) * w (fnl (φ (-T) x))` as `T → ∞`. -/
theorem tendstoUniformlyOn_paperTruncResidual {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E}
    {lam M : ℝ} {Ω : Set E} (hlam : 0 < lam)
    (hbound : ∀ x ∈ Ω, ∀ s ≤ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    TendstoUniformlyOn (fun T x ↦ -Real.exp (-lam * T) * w (fnl (φ (-T) x))) 0 atTop Ω := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htend : Tendsto (fun T : ℝ ↦ max M 0 * Real.exp (-lam * T)) atTop (𝓝 0) := by
    have hcomp := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))).const_mul (max M 0)
    rw [mul_zero] at hcomp
    exact hcomp.congr fun _ ↦ rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ), htend.eventually (gt_mem_nhds hε)] with T hT hTε
    x hx
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg]
  exact (abs_paperTruncResidual_le hT fun s hs ↦
    (hbound x hx s hs).trans (le_max_left M 0)).trans_lt hTε

/-- Exact orbit-derivative identity at `t = 0` for `paperTruncCharCoord` (`0 ≤ T`):
differentiating `t ↦ paperTruncCharCoord w fnl φ lam T (φ t x)` along `φ` produces the extra term
`2 * (w (fnl x) - lam * ∫ s in Icc (-T) 0, exp (lam * s) * w (fnl (φ s x)))`. -/
theorem hasDerivAt_paperTruncCharCoord_orbit {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ}
    {fnl : E → E} {φ : ℝ → E → E} {lam T : ℝ} {x : E} (hT : 0 ≤ T) (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hcont : Continuous (fun s : ℝ ↦ w (fnl (φ s x)))) :
    HasDerivAt (fun t : ℝ ↦ paperTruncCharCoord w fnl φ lam T (φ t x))
      (lam * paperTruncCharCoord w fnl φ lam T x - Real.exp (-lam * T) * w (fnl (φ (-T) x)) +
        2 * (w (fnl x) - lam * ∫ s in Icc (-T) (0 : ℝ), Real.exp (lam * s) * w (fnl (φ s x))))
      0 := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (lam * u) * w (fnl (φ u x))
  have hg : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcont
  have horb (t : ℝ) : paperTruncCharCoord w fnl φ lam T (φ t x) = w (φ t x) +
      Real.exp (-lam * t) * ((∫ u in (-T + t)..(0 : ℝ), g u) + ∫ u in (0 : ℝ)..t, g u) := by
    rw [paperTruncCharCoord_def, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (neg_nonpos.mpr hT)]
    have hcongr : (fun s : ℝ ↦ Real.exp (lam * s) * w (fnl (φ s (φ t x)))) =
        fun s : ℝ ↦ Real.exp (-lam * t) * g (s + t) := by
      ext s; dsimp only [g]
      rw [← hφ_add s t, ← mul_assoc, ← Real.exp_add,
        show -lam * t + lam * (s + t) = lam * s by ring]
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right,
      zero_add, ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _)]
  have hwφ : HasDerivAt (fun t : ℝ ↦ w (φ t x)) (lam * w x + w (fnl x)) 0 := by
    have hwE : w (E_lin x) = lam * w x := by simpa [smul_eq_mul] using DFunLike.congr_fun hw x
    refine hasDerivAt_congr (w.hasFDerivAt.comp_hasDerivAt 0 (hφ_ode 0)) (fun _ ↦ rfl) ?_
    rw [hφ0, show F x = E_lin x + fnl x by rw [hfnl]; abel, map_add, hwE]
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam) 0 :=
    hasDerivAt_congr ((Real.hasDerivAt_exp (-lam * (0 : ℝ))).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_mul (-lam))) (fun _ ↦ rfl) (by simp)
  have hI1 : HasDerivAt (fun t : ℝ ↦ ∫ u in (-T + t)..(0 : ℝ), g u) (-g (-T)) 0 := by
    have hl : HasDerivAt (fun a : ℝ ↦ ∫ u in a..(0 : ℝ), g u) (-g (-T + 0)) (-T + 0) := by
      simpa only [add_zero] using intervalIntegral.integral_hasDerivAt_left
        (hg.intervalIntegrable (-T) 0) (hg.stronglyMeasurableAtFilter volume (𝓝 (-T)))
        hg.continuousAt
    exact hasDerivAt_congr
      (hl.comp (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (-T)).add (hasDerivAt_id (0 : ℝ))))
      (fun _ ↦ rfl) (by simp)
  have hI2 : HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, g u) (g 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 0)
      (hg.stronglyMeasurableAtFilter volume (𝓝 0)) hg.continuousAt
  refine hasDerivAt_congr (hwφ.add (hexp.mul (hI1.add hI2))) (fun t ↦ (horb t).symm) ?_
  simp only [Pi.add_apply, add_zero, mul_zero, Real.exp_zero, one_mul,
    intervalIntegral.integral_same, intervalIntegral.integral_of_le (neg_nonpos.mpr hT),
    integral_Icc_eq_integral_Ioc, paperTruncCharCoord_def, g, hφ0, mul_neg, neg_mul]
  ring

/-- Exact orbit-derivative identity at `t = 0` for `paperCharCoord`:
differentiating `t ↦ paperCharCoord w fnl φ lam (φ t x)` along `F = E_lin + fnl` produces the extra
discrepancy `2 * (w (fnl x) - lam * ∫ s in Iic 0, exp (lam * s) * w (fnl (φ s x)))`. -/
theorem hasDerivAt_paperCharCoord_orbit {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ}
    {fnl : E → E} {φ : ℝ → E → E} {lam : ℝ} {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hint : IntegrableOn (fun s : ℝ ↦ Real.exp (lam * s) * w (fnl (φ s x))) (Iic (0 : ℝ)))
    (hcont : Continuous (fun s : ℝ ↦ w (fnl (φ s x)))) :
    HasDerivAt (fun t : ℝ ↦ paperCharCoord w fnl φ lam (φ t x))
      (lam * paperCharCoord w fnl φ lam x +
        2 * (w (fnl x) - lam * ∫ s in Iic (0 : ℝ), Real.exp (lam * s) * w (fnl (φ s x))))
      0 := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (lam * u) * w (fnl (φ u x))
  let I₀ : ℝ := ∫ s in Iic (0 : ℝ), g s
  have hg : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcont
  have horb (t : ℝ) : paperCharCoord w fnl φ lam (φ t x) =
      w (φ t x) + Real.exp (-lam * t) * (I₀ + ∫ u in (0 : ℝ)..t, g u) := by
    have hint_t : IntegrableOn g (Iic t) := by
      rcases le_total t 0 with ht | ht
      · exact hint.mono_set (Iic_subset_Iic.mpr ht)
      · rw [← Iic_union_Ioc_eq_Iic ht]
        exact hint.union (hg.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    have hcongr : (fun s : ℝ ↦ Real.exp (lam * s) * w (fnl (φ s (φ t x)))) =
        fun s : ℝ ↦ Real.exp (-lam * t) * g (s + t) := by
      ext s; dsimp only [g]
      rw [← hφ_add s t, ← mul_assoc, ← Real.exp_add,
        show -lam * t + lam * (s + t) = lam * s by ring]
    have hsub := intervalIntegral.integral_Iic_sub_Iic hint hint_t
    rw [paperCharCoord_def, hcongr, integral_const_mul, setIntegral_Iic_add_right,
      show ∫ u in Iic t, g u = I₀ + ∫ u in (0 : ℝ)..t, g u by dsimp only [I₀]; linarith]
  have hwφ : HasDerivAt (fun t : ℝ ↦ w (φ t x)) (lam * w x + w (fnl x)) 0 := by
    have hwE : w (E_lin x) = lam * w x := by simpa [smul_eq_mul] using DFunLike.congr_fun hw x
    refine hasDerivAt_congr (w.hasFDerivAt.comp_hasDerivAt 0 (hφ_ode 0)) (fun _ ↦ rfl) ?_
    rw [hφ0, show F x = E_lin x + fnl x by rw [hfnl]; abel, map_add, hwE]
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam) 0 :=
    hasDerivAt_congr ((Real.hasDerivAt_exp (-lam * (0 : ℝ))).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_mul (-lam))) (fun _ ↦ rfl) (by simp)
  have hI : HasDerivAt (fun t : ℝ ↦ I₀ + ∫ u in (0 : ℝ)..t, g u) (g 0) 0 :=
    hasDerivAt_congr ((hasDerivAt_const (0 : ℝ) I₀).add
      (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 0)
        (hg.stronglyMeasurableAtFilter volume (𝓝 0)) hg.continuousAt))
      (fun _ ↦ rfl) (zero_add (g 0))
  refine hasDerivAt_congr (hwφ.add (hexp.mul hI)) (fun t ↦ (horb t).symm) ?_
  rw [intervalIntegral.integral_same, add_zero, mul_zero, Real.exp_zero, one_mul,
    paperCharCoord_def]
  dsimp only [g, I₀]
  rw [mul_zero, Real.exp_zero, one_mul, hφ0]; ring

end PaperBackwardCoordinates

end Papers.arxiv_2603_06872
