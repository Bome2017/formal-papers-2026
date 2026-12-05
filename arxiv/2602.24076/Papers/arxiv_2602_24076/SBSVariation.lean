module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Borković, Michael H. Gfrerer,
   Roger A. Sauer, "A computational model for short-range van der Waals interactions between
   beams and shells", arXiv:2602.24076 (v1), https://arxiv.org/abs/2602.24076v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24076.AnalyticalPotentials
public import Papers.arxiv_2602_24076.KirchhoffLoveShell

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Variation of the Surrogate Beam-Shell Potential

This module formalizes Section 5, Appendix C, and the normal-increment identity of Appendix D of
Borković, Gfrerer, and Sauer (`arXiv:2602.24076v1`) on genuine smooth space curves
`ℝ → EuclideanSpace ℝ (Fin 3)` and shell midsurface parametrizations
`EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)`, proved under standard Lean axioms.
Consistent linearizations of the RF2 and RF1 formulations (Appendices D and E) are formalized in
`Papers.arxiv_2602_24076.SBSLinearizationRF2` and
`Papers.arxiv_2602_24076.SBSLinearizationRF1`.

## Main declarations

* `Papers.arxiv_2602_24076.sbsDistanceVec`, `Papers.arxiv_2602_24076.sbsDistance`,
  `Papers.arxiv_2602_24076.sbsNormal`, and `Papers.arxiv_2602_24076.IsClosestPointOrthogonal`:
  closest-point distance vector `\hat{d}`, scalar distance `d`, normalized direction `\hat{n}`,
  unilateral closest-point orthogonality from local distance minimization
  (`isClosestPointOrthogonal_of_isLocalMin`), collinearity with the shell unit normal
  (`sbsNormal_eq_unitNormal_or_neg`, `sbsNormal_eq_unitNormal_of_inner_pos`), first variations
  (`hasDerivAt_sbsDistanceVec`, `hasDerivAt_sbsDistance`), and complementary cosine kinematics
  (`sbsCosAngle`, `cos_eq_sbsCosAngle_of_compl`, `hasDerivAt_sbsCosAngle`).
* `Papers.arxiv_2602_24076.sbsShiftTensor`, `Papers.arxiv_2602_24076.sbsInvShiftTensor`, and
  `Papers.arxiv_2602_24076.sbsShiftedContravariant`: symmetric shift tensor
  `\hat{C}_{αβ} = \hat{g}_{αβ} - \hat{d} · \hat{r}_{S,αβ}` (`= \hat{g}_{αβ} - d \hat{b}_{αβ}`),
  shifted contravariant basis `\bar{\hat{g}}^β`, normal/distance orthogonality, variation of the
  orthogonality condition (`orthogonality_variation_eq`), and closest-point coordinate variation
  (`deriv_closestPoint_eq`).
* `Papers.arxiv_2602_24076.hasDerivAt_sbsNormal`,
  `Papers.arxiv_2602_24076.hasDerivAt_sbsBeamUnitTangent`,
  `Papers.arxiv_2602_24076.sbsDiskPlateReducedCosDeriv`,
  `Papers.arxiv_2602_24076.sbsForce`, `Papers.arxiv_2602_24076.sbsFCB`,
  `Papers.arxiv_2602_24076.sbsFC`, `Papers.arxiv_2602_24076.sbsFCS`,
  `Papers.arxiv_2602_24076.sbsVirtualWork_FF`, `Papers.arxiv_2602_24076.sbsVirtualWork_RF1`,
  and `Papers.arxiv_2602_24076.sbsVirtualWork_RF2`: normal and beam unit-tangent increments,
  nonsingular reduced cosine derivative on `diskPlateLaw6` at `\cos α = 0`, interaction force and
  work-conjugate moment vectors, pointwise and integrated FF / RF1 / RF2 virtual work functionals,
  and coincidence of formulations under perpendicular alignment.

## Source correspondence

* `beamshell03.tex`, Section 5.1 (`1969-2043`): closest-point orthogonality, variations
  `\delta\hat{d}`, `\delta d`, and
  `\delta\cos\alpha`.
* `beamshell03.tex`, Section 5.2 (`2045-2135`): reduced cosine potential derivative, interaction
  force and moments, and
  FF / RF1 / RF2 virtual work formulations. Note that `beamshell03.tex` (`2095`, `2099`, `4573`,
  `4582`, `4603`) writes `\sqrt{j_{\mathrm{B}}}`, `\sqrt{j}`, and `\sqrt{a}` interchangeably for
  the beam arc-length Jacobian `j_{\mathrm{B}} = \sqrt{a} = \|r_{\mathrm{B},1}\|` from
  `\label{eq:tangb}` (`782`, `841`), where `a = j = r_{\mathrm{B},1} · r_{\mathrm{B},1}` is the
  scalar metric determinant.
* `beamshell03.tex`, Appendix C (`4365-4408`, `\label{eq:der3r3}`–
  `\label{eq:derv3s23}`): variation of the orthogonality condition, shift tensor `\hat{C}_{αβ}`,
  and shifted contravariant basis `\bar{\hat{g}}^β`.
* `beamshell03.tex`, Appendix D (`4410-4458`):
  increment `\Delta\hat{n}` (consistent tangent operators `K_T^{RF2}` and `K_T^{RF1}` live in
  `SBSLinearizationRF2` and `SBSLinearizationRF1`).

## Formalization Notes

None (see `SBSLinearizationRF2` and `SBSLinearizationRF1` for the Appendices D–E errata).
-/

@[expose] public section

open Filter Function MeasureTheory Matrix ParametricSurface Real Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2602_24076

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Calculus helpers on Euclidean 3-space -/

section CalculusHelpers

private lemma hasDerivAt_zero_smul_of_continuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : ContinuousAt g (0 : ℝ)) :
    HasDerivAt (fun ε : ℝ ↦ ε • g ε) (g 0) (0 : ℝ) := by
  rw [hasDerivAt_iff_tendsto]
  have hnorm : Tendsto (fun ε : ℝ ↦ ‖g ε - g 0‖) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_zero_iff_norm_tendsto_zero.mp ((hg.sub continuousAt_const).tendsto.trans (by simp))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm
    (fun _ ↦ by positivity) fun ε ↦ ?_
  by_cases hε : ε = 0
  · simp [hε]
  · rw [sub_zero]
    have hsub : ε • g ε - (0 : ℝ) • g 0 - ε • g 0 = ε • (g ε - g 0) := by simp [smul_sub]
    rw [hsub, norm_smul, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hε), one_mul]

private lemma hasDerivAt_norm_vec {v : ℝ → ℝ³} {v' : ℝ³} {t₀ : ℝ}
    (hv : HasDerivAt v v' t₀) (hne : v t₀ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ‖v t‖) ⟪‖v t₀‖⁻¹ • v t₀, v'⟫ t₀ := by
  have hsq : HasDerivAt (fun t : ℝ ↦ ⟪v t, v t⟫) (2 * ⟪v t₀, v'⟫) t₀ :=
    (hv.inner ℝ hv).congr_deriv (by rw [real_inner_comm v' (v t₀)]; ring)
  have hpos : 0 < ‖v t₀‖ := norm_pos_iff.mpr hne
  have hvv : ⟪v t₀, v t₀⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 hpos.ne'
  have hcomp := (Real.hasDerivAt_sqrt hvv).comp t₀ hsq
  have hfn : (Real.sqrt ∘ fun t : ℝ ↦ ⟪v t, v t⟫) = fun t : ℝ ↦ ‖v t‖ := by
    funext t; change √⟪v t, v t⟫ = ‖v t‖
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hfn] at hcomp
  refine hcomp.congr_deriv ?_
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq hpos.le, real_inner_smul_left]
  field_simp [hpos.ne']

private lemma hasDerivAt_normalize {v : ℝ → ℝ³} {v' : ℝ³} {t₀ : ℝ}
    (hv : HasDerivAt v v' t₀) (hne : v t₀ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ‖v t‖⁻¹ • v t)
      ((1 / ‖v t₀‖) • (v' - ⟪‖v t₀‖⁻¹ • v t₀, v'⟫ • (‖v t₀‖⁻¹ • v t₀))) t₀ := by
  have hpos : 0 < ‖v t₀‖ := norm_pos_iff.mpr hne
  have hinv := (hasDerivAt_norm_vec hv hne).inv hpos.ne'
  refine (hinv.smul hv).congr_deriv ?_
  have hcoef : -⟪‖v t₀‖⁻¹ • v t₀, v'⟫ / ‖v t₀‖ ^ 2 =
      -(1 / ‖v t₀‖) * ⟪‖v t₀‖⁻¹ • v t₀, v'⟫ * ‖v t₀‖⁻¹ := by field_simp [hpos.ne']
  rw [hcoef, smul_sub, smul_smul, smul_smul]
  ext k
  simp only [Pi.inv_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem fderiv_prod_apply {φ : ℝ × ℝ → ℝ} {p v : ℝ × ℝ} :
    fderiv ℝ φ p v = fderiv ℝ φ p (1, 0) * v.1 + fderiv ℝ φ p (0, 1) * v.2 := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]; simp [mul_comm]

end CalculusHelpers

/-! ### Section 5.1: Closest-point projection, distance variation, and complementary angle -/

section ClosestPointAndDistanceVariation

/-- Distance vector `r_B(ξ) - r_S(θ)` from shell midsurface point `r_S(θ)` to beam point `r_B(ξ)`.
-/
def sbsDistanceVec (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ³ := r_B ξ - r_S θ

theorem sbsDistanceVec_def (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsDistanceVec r_B r_S ξ θ = r_B ξ - r_S θ := rfl

@[simp, grind =]
theorem sbsDistanceVec_apply (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsDistanceVec r_B r_S ξ θ = r_B ξ - r_S θ := rfl

/-- Euclidean distance `d = ‖r_B(ξ) - r_S(θ)‖` between a beam point and a shell midsurface point. -/
def sbsDistance (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ :=
  ‖sbsDistanceVec r_B r_S ξ θ‖

theorem sbsDistance_def (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsDistance r_B r_S ξ θ = ‖sbsDistanceVec r_B r_S ξ θ‖ := rfl

@[simp, grind =]
theorem sbsDistance_apply (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsDistance r_B r_S ξ θ = ‖r_B ξ - r_S θ‖ := rfl

theorem sbsDistance_nonneg (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    0 ≤ sbsDistance r_B r_S ξ θ := norm_nonneg _

/-- Normalized distance direction `\hat{n} = \hat{d} / d` at `(ξ, θ)`. -/
def sbsNormal (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ³ :=
  (sbsDistance r_B r_S ξ θ)⁻¹ • sbsDistanceVec r_B r_S ξ θ

theorem sbsNormal_def (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsNormal r_B r_S ξ θ = (sbsDistance r_B r_S ξ θ)⁻¹ • sbsDistanceVec r_B r_S ξ θ := rfl

@[grind =]
theorem sbsNormal_apply (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsNormal r_B r_S ξ θ = ‖r_B ξ - r_S θ‖⁻¹ • (r_B ξ - r_S θ) := rfl

theorem norm_sbsNormal {r_B : ℝ → ℝ³} {r_S : ℝ² → ℝ³} {ξ : ℝ} {θ : ℝ²}
    (hd : sbsDistance r_B r_S ξ θ ≠ 0) :
    ‖sbsNormal r_B r_S ξ θ‖ = 1 := by
  rw [sbsNormal_def, norm_smul, norm_inv, Real.norm_of_nonneg (sbsDistance_nonneg _ _ _ _),
    ← sbsDistance_def, inv_mul_cancel₀ hd]

theorem inner_self_sbsNormal {r_B : ℝ → ℝ³} {r_S : ℝ² → ℝ³} {ξ : ℝ} {θ : ℝ²}
    (hd : sbsDistance r_B r_S ξ θ ≠ 0) :
    ⟪sbsNormal r_B r_S ξ θ, sbsNormal r_B r_S ξ θ⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_sbsNormal hd, one_pow]

@[grind =]
theorem sbsDistance_smul_sbsNormal (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsDistance r_B r_S ξ θ • sbsNormal r_B r_S ξ θ = sbsDistanceVec r_B r_S ξ θ := by
  by_cases hd : sbsDistance r_B r_S ξ θ = 0
  · have hv : r_B ξ - r_S θ = 0 := norm_eq_zero.mp (by simpa using hd)
    simp [sbsNormal_def, hv]
  · rw [sbsNormal_def, smul_smul, mul_inv_cancel₀ hd, one_smul]

/-- Unilateral closest-point orthogonality condition: `r_B(ξ) - r_S(θ)` is orthogonal to both shell
midsurface tangent vectors `paramTangent r_S θ α` (`α ∈ {0, 1}`). -/
def IsClosestPointOrthogonal (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : Prop :=
  ∀ α : Fin 2, ⟪sbsDistanceVec r_B r_S ξ θ, paramTangent r_S θ α⟫ = 0

theorem isClosestPointOrthogonal_def (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    IsClosestPointOrthogonal r_B r_S ξ θ =
      (∀ α : Fin 2, ⟪sbsDistanceVec r_B r_S ξ θ, paramTangent r_S θ α⟫ = 0) := rfl

@[grind =]
theorem isClosestPointOrthogonal_iff (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    IsClosestPointOrthogonal r_B r_S ξ θ ↔
      ∀ α : Fin 2, ⟪sbsDistanceVec r_B r_S ξ θ, paramTangent r_S θ α⟫ = 0 := Iff.rfl

theorem inner_sbsNormal_paramTangent_of_orthogonal {r_B : ℝ → ℝ³} {r_S : ℝ² → ℝ³} {ξ : ℝ}
    {θ : ℝ²} (horth : IsClosestPointOrthogonal r_B r_S ξ θ) (α : Fin 2) :
    ⟪sbsNormal r_B r_S ξ θ, paramTangent r_S θ α⟫ = 0 := by
  rw [sbsNormal_def, real_inner_smul_left, horth α, mul_zero]

/-- **First-order optimality for closest-point projection.** If `θ` is a local minimum of
`q ↦ ‖r_B ξ - r_S q‖` and `r_S` is differentiable at `θ`, then `IsClosestPointOrthogonal` holds. -/
theorem isClosestPointOrthogonal_of_isLocalMin {r_B : ℝ → ℝ³} {r_S : ℝ² → ℝ³} {ξ : ℝ} {θ : ℝ²}
    (hmin : IsLocalMin (fun q : ℝ² ↦ ‖r_B ξ - r_S q‖) θ) (hr_S : DifferentiableAt ℝ r_S θ) :
    IsClosestPointOrthogonal r_B r_S ξ θ := by
  intro α
  let e : ℝ² := EuclideanSpace.single α 1
  let γ : ℝ → ℝ² := fun t ↦ θ + t • e
  have hγ0 : γ 0 = θ := by simp [γ]
  have hγ : HasDerivAt γ e (0 : ℝ) := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add θ
  have hmin_γ : IsLocalMin (fun t : ℝ ↦ ‖r_B ξ - r_S (γ t)‖) (0 : ℝ) := by
    have htend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 θ) := hγ0 ▸ hγ.continuousAt.tendsto
    filter_upwards [htend.eventually hmin] with t ht
    simpa [hγ0] using ht
  have hmin_sq : IsLocalMin (fun t : ℝ ↦ ⟪r_B ξ - r_S (γ t), r_B ξ - r_S (γ t)⟫) (0 : ℝ) := by
    refine Filter.Eventually.mono hmin_γ fun t ht ↦ ?_
    change ‖r_B ξ - r_S (γ 0)‖ ≤ ‖r_B ξ - r_S (γ t)‖ at ht
    change ⟪r_B ξ - r_S (γ 0), r_B ξ - r_S (γ 0)⟫ ≤ ⟪r_B ξ - r_S (γ t), r_B ξ - r_S (γ t)⟫
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hr_comp : HasDerivAt (fun t : ℝ ↦ r_B ξ - r_S (γ t)) (-paramTangent r_S θ α) (0 : ℝ) :=
    ((hasDerivAt_const (0 : ℝ) (r_B ξ)).sub
      (hr_S.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ hγ0.symm)).congr_deriv
      (by simp [paramTangent_def, e])
  have hd_sq : HasDerivAt (fun t : ℝ ↦ ⟪r_B ξ - r_S (γ t), r_B ξ - r_S (γ t)⟫)
      (-2 * ⟪sbsDistanceVec r_B r_S ξ θ, paramTangent r_S θ α⟫) (0 : ℝ) := by
    refine (hr_comp.inner ℝ hr_comp).congr_deriv ?_
    rw [hγ0, inner_neg_left, inner_neg_right, ← sbsDistanceVec_def,
      real_inner_comm (paramTangent r_S θ α) (sbsDistanceVec r_B r_S ξ θ)]
    ring
  linarith [hmin_sq.hasDerivAt_eq_zero hd_sq]

/-- At a regular shell point satisfying `IsClosestPointOrthogonal` with nonzero distance,
`sbsNormal` is collinear with `unitNormal` (`= unitNormal` or `= -unitNormal`). -/
theorem sbsNormal_eq_unitNormal_or_neg {r_B : ℝ → ℝ³} {r_S : ℝ² → ℝ³} {ξ : ℝ} {θ : ℝ²}
    (hnc : normalCross r_S θ ≠ 0) (hd : sbsDistance r_B r_S ξ θ ≠ 0)
    (horth : IsClosestPointOrthogonal r_B r_S ξ θ) :
    sbsNormal r_B r_S ξ θ = unitNormal r_S θ ∨ sbsNormal r_B r_S ξ θ = -unitNormal r_S θ := by
  have hmem : sbsDistanceVec r_B r_S ξ θ ∈ (fderiv ℝ r_S θ).rangeᗮ := by
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨v, rfl⟩
    rw [ContinuousLinearMap.coe_coe, fderiv_eq_sum_paramTangent, inner_sum]
    exact Finset.sum_eq_zero fun α _ ↦ by rw [real_inner_smul_right, horth α, mul_zero]
  have hcol := eq_smul_unitNormal_of_mem_orthogonal hnc hmem
  set c : ℝ := ⟪unitNormal r_S θ, sbsDistanceVec r_B r_S ξ θ⟫
  have hd_abs : sbsDistance r_B r_S ξ θ = |c| := by
    rw [sbsDistance_def, hcol, norm_smul, Real.norm_eq_abs, norm_unitNormal_of_ne_zero hnc, mul_one]
  have hc_ne : c ≠ 0 := fun hc0 ↦ hd (by rw [hd_abs, hc0, abs_zero])
  rcases lt_or_gt_of_ne hc_ne with hlt | hgt
  · right
    rw [sbsNormal_def, hcol, hd_abs, abs_of_neg hlt, smul_smul]
    have h1 : (-c)⁻¹ * c = -1 := by field_simp [hc_ne]
    rw [h1, neg_one_smul]
  · left
    rw [sbsNormal_def, hcol, hd_abs, abs_of_pos hgt, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]

/-- When `0 < ⟪sbsDistanceVec r_B r_S ξ θ, unitNormal r_S θ⟫`, closest-point orthogonality implies
`sbsNormal r_B r_S ξ θ = unitNormal r_S θ`. -/
theorem sbsNormal_eq_unitNormal_of_inner_pos {r_B : ℝ → ℝ³} {r_S : ℝ² → ℝ³} {ξ : ℝ} {θ : ℝ²}
    (hnc : normalCross r_S θ ≠ 0) (horth : IsClosestPointOrthogonal r_B r_S ξ θ)
    (hpos : 0 < ⟪sbsDistanceVec r_B r_S ξ θ, unitNormal r_S θ⟫) :
    sbsNormal r_B r_S ξ θ = unitNormal r_S θ := by
  have hd : sbsDistance r_B r_S ξ θ ≠ 0 := fun hd0 ↦ by
    have hv0 : sbsDistanceVec r_B r_S ξ θ = 0 := norm_eq_zero.mp hd0
    rw [hv0, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  rcases sbsNormal_eq_unitNormal_or_neg hnc hd horth with h | h
  · exact h
  · exfalso
    have hinner := congrArg (fun w ↦ ⟪w, unitNormal r_S θ⟫) h
    rw [sbsNormal_def, real_inner_smul_left, inner_neg_left,
      inner_self_unitNormal_of_ne_zero hnc] at hinner
    have hd_pos : 0 < sbsDistance r_B r_S ξ θ :=
      lt_of_le_of_ne (sbsDistance_nonneg _ _ _ _) (Ne.symm hd)
    have hprod : 0 < (sbsDistance r_B r_S ξ θ)⁻¹ *
        ⟪sbsDistanceVec r_B r_S ξ θ, unitNormal r_S θ⟫ := by positivity
    linarith

/-- **First variation of the closest-point distance vector.** -/
theorem hasDerivAt_sbsDistanceVec
    (r_B0 δu_B : ℝ → ℝ³) {r_S0 δu_S : ℝ² → ℝ³} (ξ : ℝ) {θcp : ℝ → ℝ²} {θ₀ : ℝ²}
    (hr_S0 : DifferentiableAt ℝ r_S0 θ₀) (hδu_S : ContinuousAt δu_S θ₀)
    (hθ : DifferentiableAt ℝ θcp (0 : ℝ)) (hθ0 : θcp 0 = θ₀) :
    HasDerivAt
      (fun ε : ℝ ↦ sbsDistanceVec (fun s ↦ r_B0 s + ε • δu_B s)
        (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε))
      (δu_B ξ - δu_S θ₀ - ∑ α : Fin 2, deriv θcp 0 α • paramTangent r_S0 θ₀ α) (0 : ℝ) := by
  have hB : HasDerivAt (fun ε : ℝ ↦ r_B0 ξ + ε • δu_B ξ) (δu_B ξ) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (δu_B ξ)).const_add (r_B0 ξ)
  have hS0 : HasDerivAt (fun ε : ℝ ↦ r_S0 (θcp ε))
      (∑ α : Fin 2, deriv θcp 0 α • paramTangent r_S0 θ₀ α) (0 : ℝ) := by
    have hc := hr_S0.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hθ.hasDerivAt hθ0.symm
    rwa [fderiv_eq_sum_paramTangent] at hc
  have hS1 : HasDerivAt (fun ε : ℝ ↦ ε • δu_S (θcp ε)) (δu_S θ₀) (0 : ℝ) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ δu_S (θcp ε)) (0 : ℝ) :=
      (hθ0 ▸ hδu_S).comp hθ.continuousAt
    simpa only [hθ0] using hasDerivAt_zero_smul_of_continuousAt hcont
  exact (hB.sub (hS0.add hS1)).congr_deriv (by abel)

/-- **First variation of the scalar closest-point distance.** Under `IsClosestPointOrthogonal`,
the tangential drift drops out identically, leaving
`δd = ⟪sbsNormal r_B0 r_S0 ξ θ₀, δu_B ξ - δu_S θ₀⟫`. -/
theorem hasDerivAt_sbsDistance
    (r_B0 δu_B : ℝ → ℝ³) {r_S0 δu_S : ℝ² → ℝ³} (ξ : ℝ) {θcp : ℝ → ℝ²} {θ₀ : ℝ²}
    (hr_S0 : DifferentiableAt ℝ r_S0 θ₀) (hδu_S : ContinuousAt δu_S θ₀)
    (hθ : DifferentiableAt ℝ θcp (0 : ℝ)) (hθ0 : θcp 0 = θ₀)
    (hd : sbsDistance r_B0 r_S0 ξ θ₀ ≠ 0) (horth : IsClosestPointOrthogonal r_B0 r_S0 ξ θ₀) :
    HasDerivAt
      (fun ε : ℝ ↦ sbsDistance (fun s ↦ r_B0 s + ε • δu_B s)
        (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε))
      ⟪sbsNormal r_B0 r_S0 ξ θ₀, δu_B ξ - δu_S θ₀⟫ (0 : ℝ) := by
  have hd_vec := hasDerivAt_sbsDistanceVec r_B0 δu_B ξ hr_S0 hδu_S hθ hθ0
  have hv0 : sbsDistanceVec (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s)
      (fun q ↦ r_S0 q + (0 : ℝ) • δu_S q) ξ (θcp 0) ≠ 0 := by
    change r_B0 ξ + (0 : ℝ) • δu_B ξ - (r_S0 (θcp 0) + (0 : ℝ) • δu_S (θcp 0)) ≠ 0
    simpa [hθ0, sbsDistance_def, sbsDistanceVec_def] using hd
  refine (hasDerivAt_norm_vec hd_vec hv0).congr_deriv ?_
  have hn0 : ‖sbsDistanceVec (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s)
      (fun q ↦ r_S0 q + (0 : ℝ) • δu_S q) ξ (θcp 0)‖⁻¹ •
      sbsDistanceVec (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s)
        (fun q ↦ r_S0 q + (0 : ℝ) • δu_S q) ξ (θcp 0) = sbsNormal r_B0 r_S0 ξ θ₀ := by
    simp [hθ0, sbsNormal_def]
  rw [hn0, inner_sub_right, inner_sum]
  have hdrop : ∑ α : Fin 2,
      ⟪sbsNormal r_B0 r_S0 ξ θ₀, deriv θcp 0 α • paramTangent r_S0 θ₀ α⟫ = 0 :=
    Finset.sum_eq_zero fun α _ ↦ by
      rw [real_inner_smul_right, inner_sbsNormal_paramTangent_of_orthogonal horth α, mul_zero]
  rw [hdrop, sub_zero]

/-- Cosine of the angle between the beam cross-section plane and the surrogate plate:
`cos α = √(1 - ⟪t, n₀⟫ ^ 2)`. -/
def sbsCosAngle (t n₀ : ℝ³) : ℝ := √(1 - ⟪t, n₀⟫ ^ 2)

theorem sbsCosAngle_def (t n₀ : ℝ³) : sbsCosAngle t n₀ = √(1 - ⟪t, n₀⟫ ^ 2) := rfl

@[simp, grind =]
theorem sbsCosAngle_apply (t n₀ : ℝ³) : sbsCosAngle t n₀ = √(1 - ⟪t, n₀⟫ ^ 2) := rfl

theorem sbsCosAngle_pos_of_abs_lt_one {t n₀ : ℝ³} (h : |⟪t, n₀⟫| < 1) : 0 < sbsCosAngle t n₀ := by
  rw [sbsCosAngle_def]
  have h1 := abs_lt.mp h
  exact Real.sqrt_pos.mpr (by nlinarith)

/-- **Complementary angle identity.** If `α + β = π / 2` with `0 ≤ α ≤ π / 2` and
`Real.cos β = ⟪t, n₀⟫`, then `Real.cos α = sbsCosAngle t n₀`. -/
theorem cos_eq_sbsCosAngle_of_compl {α β : ℝ} {t n₀ : ℝ³}
    (hcompl : α + β = π / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ π / 2) (hβ : Real.cos β = ⟪t, n₀⟫) :
    Real.cos α = sbsCosAngle t n₀ := by
  have hsin : ⟪t, n₀⟫ = Real.sin α := by
    rw [← hβ, show β = π / 2 - α by linarith, Real.cos_pi_div_two_sub]
  have hcos_nn : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα1⟩
  rw [sbsCosAngle_def, hsin, show 1 - Real.sin α ^ 2 = Real.cos α ^ 2 by
    linarith [Real.cos_sq_add_sin_sq α], Real.sqrt_sq hcos_nn]

/-- **First variation of `sbsCosAngle`.** When `|⟪t 0, n₀ 0⟫| < 1`, differentiating
`ε ↦ sbsCosAngle (t ε) (n₀ ε)` at `0` yields
`-(⟪t 0, n₀ 0⟫ / sbsCosAngle (t 0) (n₀ 0)) * (⟪n₀ 0, t'⟫ + ⟪t 0, n₀'⟫)`. -/
theorem hasDerivAt_sbsCosAngle {t n₀ : ℝ → ℝ³} {t' n₀' : ℝ³}
    (ht : HasDerivAt t t' (0 : ℝ)) (hn : HasDerivAt n₀ n₀' (0 : ℝ)) (habs : |⟪t 0, n₀ 0⟫| < 1) :
    HasDerivAt (fun ε : ℝ ↦ sbsCosAngle (t ε) (n₀ ε))
      (-(⟪t 0, n₀ 0⟫ / sbsCosAngle (t 0) (n₀ 0)) * (⟪n₀ 0, t'⟫ + ⟪t 0, n₀'⟫)) (0 : ℝ) := by
  have htn : HasDerivAt (fun ε : ℝ ↦ ⟪t ε, n₀ ε⟫) (⟪n₀ 0, t'⟫ + ⟪t 0, n₀'⟫) (0 : ℝ) :=
    (ht.inner ℝ hn).congr_deriv (by rw [real_inner_comm t' (n₀ 0), add_comm])
  have hsub : HasDerivAt (fun ε : ℝ ↦ 1 - ⟪t ε, n₀ ε⟫ ^ 2)
      (-(2 * ⟪t 0, n₀ 0⟫ * (⟪n₀ 0, t'⟫ + ⟪t 0, n₀'⟫))) (0 : ℝ) :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (htn.pow 2)).congr_deriv (by ring)
  have hc_pos : 0 < sbsCosAngle (t 0) (n₀ 0) := sbsCosAngle_pos_of_abs_lt_one habs
  have h1_ne : 1 - ⟪t 0, n₀ 0⟫ ^ 2 ≠ 0 := fun hz ↦ by
    rw [sbsCosAngle_def, hz, Real.sqrt_zero] at hc_pos; exact lt_irrefl 0 hc_pos
  refine ((Real.hasDerivAt_sqrt h1_ne).comp (0 : ℝ) hsub).congr_deriv ?_
  rw [← sbsCosAngle_def]; field_simp [hc_pos.ne']

end ClosestPointAndDistanceVariation

/-! ### Appendix C: Variation of the orthogonality condition and shift tensor -/

section ShiftTensorAndOrthogonalityVariation

/-- Symmetric `2 × 2` shift tensor `\hat{C}_{αβ} = \hat{g}_{αβ} - ⟪\hat{d}, \hat{r}_{S,αβ}⟫`. -/
def sbsShiftTensor (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦
    firstFundForm r_S θ α β - ⟪sbsDistanceVec r_B r_S ξ θ, paramSecondDeriv r_S θ α β⟫

theorem sbsShiftTensor_def (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsShiftTensor r_B r_S ξ θ = Matrix.of fun α β ↦
      firstFundForm r_S θ α β - ⟪sbsDistanceVec r_B r_S ξ θ, paramSecondDeriv r_S θ α β⟫ := rfl

@[simp, grind =]
theorem sbsShiftTensor_apply (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (α β : Fin 2) :
    sbsShiftTensor r_B r_S ξ θ α β =
      firstFundForm r_S θ α β - ⟪sbsDistanceVec r_B r_S ξ θ, paramSecondDeriv r_S θ α β⟫ := rfl

/-- At a `C²` shell point, `sbsShiftTensor` is symmetric. -/
theorem sbsShiftTensor_isSymm {r_B : ℝ → ℝ³} {r_S : ℝ² → ℝ³} {ξ : ℝ} {θ : ℝ²}
    (hr_S : ContDiffAt ℝ 2 r_S θ) : (sbsShiftTensor r_B r_S ξ θ).IsSymm := by
  ext α β
  simp only [Matrix.transpose_apply, sbsShiftTensor_apply,
    (firstFundForm_isSymm r_S θ).apply α β, paramSecondDeriv_comm hr_S β α]

/-- When `sbsDistanceVec r_B r_S ξ θ = d • unitNormal r_S θ`,
`sbsShiftTensor r_B r_S ξ θ α β = firstFundForm r_S θ α β - d * secondFundFormMat r_S θ α β`. -/
theorem sbsShiftTensor_eq_sub_secondFundForm {r_B : ℝ → ℝ³} {r_S : ℝ² → ℝ³} {ξ : ℝ} {θ : ℝ²}
    {d : ℝ} (hd : sbsDistanceVec r_B r_S ξ θ = d • unitNormal r_S θ) (α β : Fin 2) :
    sbsShiftTensor r_B r_S ξ θ α β =
      firstFundForm r_S θ α β - d * secondFundFormMat r_S θ α β := by
  rw [sbsShiftTensor_apply, hd, real_inner_smul_left, real_inner_comm, secondFundFormMat_apply]

/-- Contravariant inverse shift tensor `\hat{C}^{αβ} = (\hat{C}_{αβ})⁻¹`. -/
def sbsInvShiftTensor (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    Matrix (Fin 2) (Fin 2) ℝ := (sbsShiftTensor r_B r_S ξ θ)⁻¹

theorem sbsInvShiftTensor_def (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsInvShiftTensor r_B r_S ξ θ = (sbsShiftTensor r_B r_S ξ θ)⁻¹ := rfl

@[grind =]
theorem sbsInvShiftTensor_apply (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (α β : Fin 2) :
    sbsInvShiftTensor r_B r_S ξ θ α β = (sbsShiftTensor r_B r_S ξ θ)⁻¹ α β := rfl

theorem sbsInvShiftTensor_isSymm {r_B : ℝ → ℝ³} {r_S : ℝ² → ℝ³} {ξ : ℝ} {θ : ℝ²}
    (hr_S : ContDiffAt ℝ 2 r_S θ) : (sbsInvShiftTensor r_B r_S ξ θ).IsSymm :=
  (sbsShiftTensor_isSymm hr_S).inv

/-- Shifted contravariant tangent basis vector
`\bar{\hat{g}}^β = ∑ α, \hat{C}^{αβ} • \hat{g}_α`. -/
def sbsShiftedContravariant (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (β : Fin 2) : ℝ³ :=
  ∑ α : Fin 2, sbsInvShiftTensor r_B r_S ξ θ α β • paramTangent r_S θ α

theorem sbsShiftedContravariant_def (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (β : Fin 2) :
    sbsShiftedContravariant r_B r_S ξ θ β =
      ∑ α : Fin 2, sbsInvShiftTensor r_B r_S ξ θ α β • paramTangent r_S θ α := rfl

@[grind =]
theorem sbsShiftedContravariant_apply (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²)
    (β : Fin 2) :
    sbsShiftedContravariant r_B r_S ξ θ β =
      ∑ α : Fin 2, sbsInvShiftTensor r_B r_S ξ θ α β • paramTangent r_S θ α := rfl

/-- Each shifted contravariant vector is orthogonal to the shell unit normal. -/
@[simp]
theorem inner_sbsShiftedContravariant_unitNormal (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³)
    (ξ : ℝ) (θ : ℝ²) (β : Fin 2) :
    ⟪sbsShiftedContravariant r_B r_S ξ θ β, unitNormal r_S θ⟫ = 0 := by
  rw [sbsShiftedContravariant_def, sum_inner]; simp [real_inner_smul_left]

/-- Under `IsClosestPointOrthogonal`, each shifted contravariant vector is orthogonal to
`sbsDistanceVec`. -/
theorem inner_sbsShiftedContravariant_sbsDistanceVec {r_B : ℝ → ℝ³} {r_S : ℝ² → ℝ³}
    {ξ : ℝ} {θ : ℝ²} (horth : IsClosestPointOrthogonal r_B r_S ξ θ) (β : Fin 2) :
    ⟪sbsShiftedContravariant r_B r_S ξ θ β, sbsDistanceVec r_B r_S ξ θ⟫ = 0 := by
  rw [sbsShiftedContravariant_def, sum_inner]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [real_inner_smul_left, real_inner_comm, horth α, mul_zero]

private lemma hasDerivAt_deformed_paramTangent_comp
    {r_S0 δu_S : ℝ² → ℝ³} {θcp : ℝ → ℝ²} {θ₀ θ' : ℝ²}
    (hr_S0 : ContDiffAt ℝ 2 r_S0 θ₀) (hδu_S : ContDiffAt ℝ 1 δu_S θ₀)
    (hθ0 : θcp 0 = θ₀) (hθ : HasDerivAt θcp θ' (0 : ℝ)) (α : Fin 2) :
    HasDerivAt
      (fun ε : ℝ ↦ paramTangent (fun q ↦ r_S0 q + ε • δu_S q) (θcp ε) α)
      (paramTangent δu_S θ₀ α + ∑ β : Fin 2, θ' β • paramSecondDeriv r_S0 θ₀ β α) (0 : ℝ) := by
  have hev_r : ∀ᶠ q in 𝓝 θ₀, DifferentiableAt ℝ r_S0 q :=
    ((hr_S0.of_le (by norm_num)).eventually (by norm_num)).mono fun _ h ↦
      h.differentiableAt one_ne_zero
  have hev_δ : ∀ᶠ q in 𝓝 θ₀, DifferentiableAt ℝ δu_S q :=
    (hδu_S.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt one_ne_zero
  have hev_eq :
      (fun ε : ℝ ↦ paramTangent (fun q ↦ r_S0 q + ε • δu_S q) (θcp ε) α) =ᶠ[𝓝 (0 : ℝ)]
        fun ε : ℝ ↦ paramTangent r_S0 (θcp ε) α + ε • paramTangent δu_S (θcp ε) α := by
    have hθ_cont : Tendsto θcp (𝓝 (0 : ℝ)) (𝓝 θ₀) := hθ0 ▸ hθ.continuousAt.tendsto
    filter_upwards [hθ_cont.eventually hev_r, hθ_cont.eventually hev_δ] with ε hr hδ
    exact paramTangent_add_smul hr hδ ε α
  have hg0 := hasDerivAt_paramTangent_comp hθ0 hθ hr_S0 α
  have hq : ContinuousAt (fun q : ℝ² ↦ paramTangent δu_S q α) θ₀ := by
    have heval : ContinuousAt (fun L : ℝ² →L[ℝ] ℝ³ ↦ L (EuclideanSpace.single α (1 : ℝ)))
        (fderiv ℝ δu_S θ₀) :=
      (ContinuousLinearMap.apply ℝ ℝ³
        (EuclideanSpace.single α (1 : ℝ) : ℝ²)).continuous.continuousAt
    exact heval.comp (hδu_S.continuousAt_fderiv one_ne_zero)
  have hg1 : HasDerivAt (fun ε : ℝ ↦ ε • paramTangent δu_S (θcp ε) α)
      (paramTangent δu_S θ₀ α) (0 : ℝ) := by
    have hcomp : ContinuousAt (fun ε : ℝ ↦ paramTangent δu_S (θcp ε) α) (0 : ℝ) :=
      (hθ0 ▸ hq).comp hθ.continuousAt
    have h0 := hasDerivAt_zero_smul_of_continuousAt hcomp
    rwa [hθ0] at h0
  exact ((hg0.fun_add hg1).congr_deriv (by
    change (∑ l : Fin 2, θ' l • paramSecondDeriv r_S0 θ₀ l α) + paramTangent δu_S θ₀ α =
      paramTangent δu_S θ₀ α + ∑ β : Fin 2, θ' β • paramSecondDeriv r_S0 θ₀ β α
    abel)).congr_of_eventuallyEq hev_eq

/-- **Linearized variation of the closest-point orthogonality condition.** -/
theorem orthogonality_variation_eq
    (r_B0 δu_B : ℝ → ℝ³) {r_S0 δu_S : ℝ² → ℝ³} (ξ : ℝ) {θcp : ℝ → ℝ²} {θ₀ θ' : ℝ²}
    (horth : ∀ᶠ ε in 𝓝 (0 : ℝ), IsClosestPointOrthogonal (fun s ↦ r_B0 s + ε • δu_B s)
      (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε))
    (hθ0 : θcp 0 = θ₀) (hr_S0 : ContDiffAt ℝ 2 r_S0 θ₀) (hδu_S : ContDiffAt ℝ 1 δu_S θ₀)
    (hθ : HasDerivAt θcp θ' (0 : ℝ)) (α : Fin 2) :
    ⟪paramTangent r_S0 θ₀ α, δu_B ξ - δu_S θ₀⟫ +
      ⟪sbsDistanceVec r_B0 r_S0 ξ θ₀, paramTangent δu_S θ₀ α⟫ -
      ∑ β : Fin 2, sbsShiftTensor r_B0 r_S0 ξ θ₀ α β * θ' β = 0 := by
  have hr1 : DifferentiableAt ℝ r_S0 θ₀ := hr_S0.differentiableAt (by norm_num)
  have hδ0 : ContinuousAt δu_S θ₀ := (hδu_S.differentiableAt one_ne_zero).continuousAt
  have hd_raw := hasDerivAt_sbsDistanceVec r_B0 δu_B ξ hr1 hδ0 hθ.differentiableAt hθ0
  rw [hθ.deriv] at hd_raw
  have hg := hasDerivAt_deformed_paramTangent_comp hr_S0 hδu_S hθ0 hθ α
  have hev_zero :
      (fun ε : ℝ ↦ ⟪sbsDistanceVec (fun s ↦ r_B0 s + ε • δu_B s)
        (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε),
        paramTangent (fun q ↦ r_S0 q + ε • δu_S q) (θcp ε) α⟫) =ᶠ[𝓝 (0 : ℝ)]
        fun _ ↦ (0 : ℝ) := horth.mono fun ε hε ↦ hε α
  have hzero := (hd_raw.inner ℝ hg).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev_zero)
  simp only [zero_smul, add_zero, hθ0, ← sbsDistanceVec_apply] at hzero
  change ⟪sbsDistanceVec r_B0 r_S0 ξ θ₀,
      paramTangent δu_S θ₀ α + ∑ β : Fin 2, θ' β • paramSecondDeriv r_S0 θ₀ β α⟫ +
    ⟪δu_B ξ - δu_S θ₀ - ∑ β : Fin 2, θ' β • paramTangent r_S0 θ₀ β,
      paramTangent r_S0 θ₀ α⟫ = 0 at hzero
  rw [inner_add_right, inner_sum, inner_sub_left, sum_inner] at hzero
  have hshift :
      (∑ β : Fin 2, ⟪θ' β • paramTangent r_S0 θ₀ β, paramTangent r_S0 θ₀ α⟫) -
        (∑ β : Fin 2, ⟪sbsDistanceVec r_B0 r_S0 ξ θ₀, θ' β • paramSecondDeriv r_S0 θ₀ β α⟫) =
        ∑ β : Fin 2, sbsShiftTensor r_B0 r_S0 ξ θ₀ α β * θ' β := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [sbsShiftTensor_apply, firstFundForm_apply, paramSecondDeriv_comm hr_S0 β α,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (paramTangent r_S0 θ₀ β) (paramTangent r_S0 θ₀ α)]
    ring
  have hcomm : ⟪δu_B ξ - δu_S θ₀, paramTangent r_S0 θ₀ α⟫ =
      ⟪paramTangent r_S0 θ₀ α, δu_B ξ - δu_S θ₀⟫ := real_inner_comm _ _
  linarith [hzero, hshift, hcomm]

/-- **Variation of the closest-point parametric coordinates.** Solving
`orthogonality_variation_eq` when `sbsShiftTensor` is nonsingular gives
`θ' β = ⟪δu_B ξ - δu_S θ₀, \bar{\hat{g}}^β⟫ + ∑ α, \hat{C}^{αβ} ⟪\hat{d}, δ\hat{u}_{S,α}⟫`. -/
theorem deriv_closestPoint_eq
    (r_B0 δu_B : ℝ → ℝ³) {r_S0 δu_S : ℝ² → ℝ³} (ξ : ℝ) {θcp : ℝ → ℝ²} {θ₀ θ' : ℝ²}
    (horth : ∀ᶠ ε in 𝓝 (0 : ℝ), IsClosestPointOrthogonal (fun s ↦ r_B0 s + ε • δu_B s)
      (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε))
    (hθ0 : θcp 0 = θ₀) (hr_S0 : ContDiffAt ℝ 2 r_S0 θ₀) (hδu_S : ContDiffAt ℝ 1 δu_S θ₀)
    (hθ : HasDerivAt θcp θ' (0 : ℝ))
    (hdet : IsUnit (sbsShiftTensor r_B0 r_S0 ξ θ₀).det) (β : Fin 2) :
    θ' β = ⟪δu_B ξ - δu_S θ₀, sbsShiftedContravariant r_B0 r_S0 ξ θ₀ β⟫ +
      ∑ α : Fin 2, sbsInvShiftTensor r_B0 r_S0 ξ θ₀ α β *
        ⟪sbsDistanceVec r_B0 r_S0 ξ θ₀, paramTangent δu_S θ₀ α⟫ := by
  have heq : ∀ α : Fin 2, ∑ γ : Fin 2, sbsShiftTensor r_B0 r_S0 ξ θ₀ α γ * θ' γ =
      ⟪paramTangent r_S0 θ₀ α, δu_B ξ - δu_S θ₀⟫ +
        ⟪sbsDistanceVec r_B0 r_S0 ξ θ₀, paramTangent δu_S θ₀ α⟫ := fun α ↦ by
    linarith [orthogonality_variation_eq r_B0 δu_B ξ horth hθ0 hr_S0 hδu_S hθ α]
  have hinv_mul : sbsInvShiftTensor r_B0 r_S0 ξ θ₀ * sbsShiftTensor r_B0 r_S0 ξ θ₀ = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  have hsym := sbsInvShiftTensor_isSymm (r_B := r_B0) (ξ := ξ) hr_S0
  have hlhs : (∑ α : Fin 2, sbsInvShiftTensor r_B0 r_S0 ξ θ₀ α β *
      ∑ γ : Fin 2, sbsShiftTensor r_B0 r_S0 ξ θ₀ α γ * θ' γ) = θ' β := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hterm : ∀ γ : Fin 2, (∑ α : Fin 2, sbsInvShiftTensor r_B0 r_S0 ξ θ₀ α β *
        (sbsShiftTensor r_B0 r_S0 ξ θ₀ α γ * θ' γ)) =
        (if β = γ then (1 : ℝ) else 0) * θ' γ := fun γ ↦ by
      have hfac : (∑ α : Fin 2, sbsInvShiftTensor r_B0 r_S0 ξ θ₀ α β *
          (sbsShiftTensor r_B0 r_S0 ξ θ₀ α γ * θ' γ)) =
          (∑ α : Fin 2, sbsInvShiftTensor r_B0 r_S0 ξ θ₀ β α *
            sbsShiftTensor r_B0 r_S0 ξ θ₀ α γ) * θ' γ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ ↦ by rw [hsym.apply β α, mul_assoc]
      rw [hfac]
      congr 1
      have hmul := congrFun (congrFun hinv_mul β) γ
      simpa only [Matrix.mul_apply, Matrix.one_apply] using hmul
    simp_rw [hterm]; simp
  rw [← hlhs]; simp_rw [heq, mul_add, Finset.sum_add_distrib]; congr 1
  rw [sbsShiftedContravariant_def, inner_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [real_inner_smul_right, real_inner_comm (paramTangent r_S0 θ₀ α)]

end ShiftTensorAndOrthogonalityVariation

/-! ### Appendix D (increment of `\hat{n}`) and Section 5.2: Reduced potential and FF / RF1 / RF2 -/

section NormalIncrementAndVirtualWork

/-- **Consistent linear increment of the closest-point normal `sbsNormal`.** -/
theorem hasDerivAt_sbsNormal
    (r_B0 δu_B : ℝ → ℝ³) {r_S0 δu_S : ℝ² → ℝ³} (ξ : ℝ) {θcp : ℝ → ℝ²} {θ₀ : ℝ²}
    (horth : ∀ᶠ ε in 𝓝 (0 : ℝ), IsClosestPointOrthogonal (fun s ↦ r_B0 s + ε • δu_B s)
      (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε))
    (hθ0 : θcp 0 = θ₀) (hr_S0 : ContDiffAt ℝ 2 r_S0 θ₀) (hδu_S : ContDiffAt ℝ 1 δu_S θ₀)
    (hθ : DifferentiableAt ℝ θcp (0 : ℝ))
    (hdet : IsUnit (sbsShiftTensor r_B0 r_S0 ξ θ₀).det)
    (hd : sbsDistance r_B0 r_S0 ξ θ₀ ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦ sbsNormal (fun s ↦ r_B0 s + ε • δu_B s)
        (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε))
      ((1 / sbsDistance r_B0 r_S0 ξ θ₀) •
          ((δu_B ξ - δu_S θ₀) -
            (∑ α : Fin 2, ⟪δu_B ξ - δu_S θ₀, sbsShiftedContravariant r_B0 r_S0 ξ θ₀ α⟫ •
              paramTangent r_S0 θ₀ α) -
            ⟪sbsNormal r_B0 r_S0 ξ θ₀, δu_B ξ - δu_S θ₀⟫ • sbsNormal r_B0 r_S0 ξ θ₀) -
        ∑ β : Fin 2, ⟪sbsNormal r_B0 r_S0 ξ θ₀, paramTangent δu_S θ₀ β⟫ •
          sbsShiftedContravariant r_B0 r_S0 ξ θ₀ β) (0 : ℝ) := by
  have horth0 : IsClosestPointOrthogonal r_B0 r_S0 ξ θ₀ := by
    simpa [hθ0] using horth.self_of_nhds
  have hr1 : DifferentiableAt ℝ r_S0 θ₀ := hr_S0.differentiableAt (by norm_num)
  have hδ0 : ContinuousAt δu_S θ₀ := (hδu_S.differentiableAt one_ne_zero).continuousAt
  have hd_vec := hasDerivAt_sbsDistanceVec r_B0 δu_B ξ hr1 hδ0 hθ hθ0
  have hv0 : sbsDistanceVec (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s)
      (fun q ↦ r_S0 q + (0 : ℝ) • δu_S q) ξ (θcp 0) ≠ 0 := by
    change r_B0 ξ + (0 : ℝ) • δu_B ξ - (r_S0 (θcp 0) + (0 : ℝ) • δu_S (θcp 0)) ≠ 0
    simpa [hθ0, sbsDistance_def, sbsDistanceVec_def] using hd
  have hnorm : HasDerivAt (fun ε : ℝ ↦ sbsNormal (fun s ↦ r_B0 s + ε • δu_B s)
      (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε)) _ (0 : ℝ) :=
    (hasDerivAt_normalize hd_vec hv0).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine hnorm.congr_deriv ?_
  have hd0_eq : ‖sbsDistanceVec (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s)
      (fun q ↦ r_S0 q + (0 : ℝ) • δu_S q) ξ (θcp 0)‖ = sbsDistance r_B0 r_S0 ξ θ₀ := by
    simp [hθ0]
  have hn0_eq : (sbsDistance r_B0 r_S0 ξ θ₀)⁻¹ •
      sbsDistanceVec (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s)
        (fun q ↦ r_S0 q + (0 : ℝ) • δu_S q) ξ (θcp 0) = sbsNormal r_B0 r_S0 ξ θ₀ := by
    simp [hθ0, sbsNormal_def]
  rw [hd0_eq, hn0_eq]
  have hdrop : ⟪sbsNormal r_B0 r_S0 ξ θ₀,
      δu_B ξ - δu_S θ₀ - ∑ α : Fin 2, deriv θcp 0 α • paramTangent r_S0 θ₀ α⟫ =
      ⟪sbsNormal r_B0 r_S0 ξ θ₀, δu_B ξ - δu_S θ₀⟫ := by
    rw [inner_sub_right, inner_sum]
    have hz : ∑ α : Fin 2,
        ⟪sbsNormal r_B0 r_S0 ξ θ₀, deriv θcp 0 α • paramTangent r_S0 θ₀ α⟫ = 0 :=
      Finset.sum_eq_zero fun α _ ↦ by
        rw [real_inner_smul_right, inner_sbsNormal_paramTangent_of_orthogonal horth0 α, mul_zero]
    rw [hz, sub_zero]
  rw [hdrop]
  have hθ_eq : ∀ α : Fin 2, deriv θcp 0 α =
      ⟪δu_B ξ - δu_S θ₀, sbsShiftedContravariant r_B0 r_S0 ξ θ₀ α⟫ +
        ∑ β : Fin 2, sbsInvShiftTensor r_B0 r_S0 ξ θ₀ β α *
          ⟪sbsDistanceVec r_B0 r_S0 ξ θ₀, paramTangent δu_S θ₀ β⟫ :=
    fun α ↦ deriv_closestPoint_eq r_B0 δu_B ξ horth hθ0 hr_S0 hδu_S hθ.hasDerivAt hdet α
  have hsym := sbsInvShiftTensor_isSymm (r_B := r_B0) (ξ := ξ) hr_S0
  have hd_inner : ∀ β : Fin 2, ⟪sbsDistanceVec r_B0 r_S0 ξ θ₀, paramTangent δu_S θ₀ β⟫ =
      sbsDistance r_B0 r_S0 ξ θ₀ * ⟪sbsNormal r_B0 r_S0 ξ θ₀, paramTangent δu_S θ₀ β⟫ := fun β ↦ by
    conv_lhs => rw [← sbsDistance_smul_sbsNormal r_B0 r_S0 ξ θ₀, real_inner_smul_left]
  have hsum_tang : (∑ α : Fin 2, deriv θcp 0 α • paramTangent r_S0 θ₀ α) =
      (∑ α : Fin 2, ⟪δu_B ξ - δu_S θ₀, sbsShiftedContravariant r_B0 r_S0 ξ θ₀ α⟫ •
        paramTangent r_S0 θ₀ α) +
      sbsDistance r_B0 r_S0 ξ θ₀ •
        ∑ β : Fin 2, ⟪sbsNormal r_B0 r_S0 ξ θ₀, paramTangent δu_S θ₀ β⟫ •
          sbsShiftedContravariant r_B0 r_S0 ξ θ₀ β := by
    have hs10 : sbsInvShiftTensor r_B0 r_S0 ξ θ₀ 1 0 = sbsInvShiftTensor r_B0 r_S0 ξ θ₀ 0 1 :=
      hsym.apply 0 1
    ext k
    simp only [Fin.sum_univ_two, hθ_eq, hd_inner, sbsShiftedContravariant_def, hs10,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hsum_tang]
  ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hd]; ring

/-- **First variation of the beam unit tangent vector.** -/
theorem hasDerivAt_sbsBeamUnitTangent {r_B0 δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hr_B0 : DifferentiableAt ℝ r_B0 ξ) (hδu_B : DifferentiableAt ℝ δu_B ξ)
    (ha : deriv r_B0 ξ ≠ 0) :
    let t₀ : ℝ³ := ‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ
    HasDerivAt
      (fun ε : ℝ ↦ ‖deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ‖⁻¹ •
        deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ)
      ((1 / ‖deriv r_B0 ξ‖) • (deriv δu_B ξ - ⟪t₀, deriv δu_B ξ⟫ • t₀)) (0 : ℝ) := by
  intro t₀
  have hderiv_ray : ∀ ε : ℝ,
      deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ = deriv r_B0 ξ + ε • deriv δu_B ξ := fun ε ↦
    (hr_B0.hasDerivAt.add (hδu_B.hasDerivAt.const_smul ε)).deriv
  have hv : HasDerivAt (fun ε : ℝ ↦ deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ)
      (deriv δu_B ξ) (0 : ℝ) := by
    simp_rw [hderiv_ray]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (deriv δu_B ξ)).const_add (deriv r_B0 ξ)
  have hv0 : deriv (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s) ξ ≠ 0 := by simpa [hderiv_ray 0] using ha
  simpa [hderiv_ray 0, t₀] using hasDerivAt_normalize hv hv0

/-- Nonsingular reduced cosine derivative `\phi^R_{,\cos\alpha} = \phi_{,\cos\alpha} / \cos\alpha`
of the analytical disk–infinite-plate (`m = 6`) law `diskPlateLaw6 R_B d c h`. -/
def sbsDiskPlateReducedCosDeriv (R_B d c h : ℝ) : ℝ :=
  (π ^ 2 * R_B ^ 4 / 2) *
    (((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ (-(5 : ℝ) / 2) -
      ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ (-(5 : ℝ) / 2))

theorem sbsDiskPlateReducedCosDeriv_def (R_B d c h : ℝ) :
    sbsDiskPlateReducedCosDeriv R_B d c h = (π ^ 2 * R_B ^ 4 / 2) *
      (((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ (-(5 : ℝ) / 2) -
        ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ (-(5 : ℝ) / 2)) := rfl

@[simp, grind =]
theorem sbsDiskPlateReducedCosDeriv_apply (R_B d c h : ℝ) :
    sbsDiskPlateReducedCosDeriv R_B d c h = (π ^ 2 * R_B ^ 4 / 2) *
      (((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ (-(5 : ℝ) / 2) -
        ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ (-(5 : ℝ) / 2)) := rfl

private lemma hasDerivAt_diskHalfSpaceLaw6_cos (R_B d_HS c : ℝ)
    (hgap : R_B ^ 2 * c ^ 2 < d_HS ^ 2) :
    HasDerivAt (fun x : ℝ ↦ diskHalfSpaceLaw6 R_B d_HS x)
      (c * ((π ^ 2 * R_B ^ 4 / 2) * (d_HS ^ 2 - R_B ^ 2 * c ^ 2) ^ (-(5 : ℝ) / 2))) c := by
  have hpos : 0 < d_HS ^ 2 - R_B ^ 2 * c ^ 2 := sub_pos.mpr hgap
  have hcont : ContinuousAt (fun x : ℝ ↦ d_HS ^ 2 - R_B ^ 2 * x ^ 2) c := by fun_prop
  have hev_pos : ∀ᶠ x in 𝓝 c, 0 < d_HS ^ 2 - R_B ^ 2 * x ^ 2 :=
    hcont.eventually (Ioi_mem_nhds hpos)
  have hev_eq :
      (fun x : ℝ ↦ (π ^ 2 * R_B ^ 2 / 6) * (d_HS ^ 2 - R_B ^ 2 * x ^ 2) ^ (-(3 : ℝ) / 2)) =ᶠ[𝓝 c]
        fun x : ℝ ↦ diskHalfSpaceLaw6 R_B d_HS x := by
    filter_upwards [hev_pos] with x hx
    rw [diskHalfSpaceLaw6_def, show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hx.le]
    ring
  have hu : HasDerivAt (fun x : ℝ ↦ d_HS ^ 2 - R_B ^ 2 * x ^ 2) (-(R_B ^ 2 * (2 * c))) c :=
    ((hasDerivAt_const c (d_HS ^ 2)).fun_sub
      ((hasDerivAt_pow 2 c).const_mul (R_B ^ 2))).congr_deriv (by ring)
  have hrpow := (hu.rpow_const (p := -(3 : ℝ) / 2) (Or.inl hpos.ne')).const_mul
    (π ^ 2 * R_B ^ 2 / 6)
  refine (hrpow.congr_of_eventuallyEq hev_eq.symm).congr_deriv ?_
  rw [show (-(3 : ℝ) / 2) - 1 = -(5 : ℝ) / 2 by ring]; ring

/-- **Exact cosine derivative of `diskPlateLaw6` via the nonsingular reduced potential.**
Valid across the entire non-contact domain, including at `c = 0` (`\cos\alpha = 0`). -/
theorem hasDerivAt_diskPlateLaw6_cos (R_B d c h : ℝ)
    (hgap_minus : R_B ^ 2 * c ^ 2 < (d - h / 2) ^ 2)
    (hgap_plus : R_B ^ 2 * c ^ 2 < (d + h / 2) ^ 2) :
    HasDerivAt (fun x : ℝ ↦ diskPlateLaw6 R_B d x h)
      (c * sbsDiskPlateReducedCosDeriv R_B d c h) c := by
  have hm := hasDerivAt_diskHalfSpaceLaw6_cos R_B (d - h / 2) c hgap_minus
  have hp := hasDerivAt_diskHalfSpaceLaw6_cos R_B (d + h / 2) c hgap_plus
  have hev : (fun x : ℝ ↦ diskHalfSpaceLaw6 R_B (d - h / 2) x -
      diskHalfSpaceLaw6 R_B (d + h / 2) x) =ᶠ[𝓝 c] fun x : ℝ ↦ diskPlateLaw6 R_B d x h :=
    Eventually.of_forall fun x ↦ (diskPlateLaw6_def R_B d x h).symm
  refine ((hm.fun_sub hp).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [sbsDiskPlateReducedCosDeriv_def]; ring

/-- `sbsDiskPlateReducedCosDeriv` is `C^∞` in `c`, including at `c = 0` (`\cos\alpha \to 0`). -/
theorem contDiffAt_sbsDiskPlateReducedCosDeriv (R_B d c h : ℝ)
    (hgap_minus : R_B ^ 2 * c ^ 2 < (d - h / 2) ^ 2)
    (hgap_plus : R_B ^ 2 * c ^ 2 < (d + h / 2) ^ 2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ sbsDiskPlateReducedCosDeriv R_B d x h) c := by
  have hm_ne : (d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2 ≠ 0 := (sub_pos.mpr hgap_minus).ne'
  have hp_ne : (d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2 ≠ 0 := (sub_pos.mpr hgap_plus).ne'
  have hm_in : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (d - h / 2) ^ 2 - R_B ^ 2 * x ^ 2) c :=
    contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.pow 2))
  have hp_in : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (d + h / 2) ^ 2 - R_B ^ 2 * x ^ 2) c :=
    contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.pow 2))
  exact contDiffAt_const.mul ((hm_in.rpow_const_of_ne hm_ne).sub (hp_in.rpow_const_of_ne hp_ne))

/-- Nonsingular reduced mixed derivative `\phi^R_{,d\cos\alpha}` of `diskPlateLaw6`, smooth even at
`c = 0`. -/
def sbsDiskPlateReducedMixedDeriv (R_B d c h : ℝ) : ℝ :=
  -(5 * π ^ 2 * R_B ^ 4 / 2) *
    ((d - h / 2) * ((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ (-(7 : ℝ) / 2) -
      (d + h / 2) * ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ (-(7 : ℝ) / 2))

theorem sbsDiskPlateReducedMixedDeriv_def (R_B d c h : ℝ) :
    sbsDiskPlateReducedMixedDeriv R_B d c h = -(5 * π ^ 2 * R_B ^ 4 / 2) *
      ((d - h / 2) * ((d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ (-(7 : ℝ) / 2) -
        (d + h / 2) * ((d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) ^ (-(7 : ℝ) / 2)) := rfl

/-- Exact distance derivative of `sbsDiskPlateReducedCosDeriv` giving
`sbsDiskPlateReducedMixedDeriv`. -/
theorem hasDerivAt_sbsDiskPlateReducedCosDeriv_dist (R_B d c h : ℝ)
    (hgap_minus : R_B ^ 2 * c ^ 2 < (d - h / 2) ^ 2)
    (hgap_plus : R_B ^ 2 * c ^ 2 < (d + h / 2) ^ 2) :
    HasDerivAt (fun x : ℝ ↦ sbsDiskPlateReducedCosDeriv R_B x c h)
      (sbsDiskPlateReducedMixedDeriv R_B d c h) d := by
  have hm_pos : 0 < (d - h / 2) ^ 2 - R_B ^ 2 * c ^ 2 := sub_pos.mpr hgap_minus
  have hp_pos : 0 < (d + h / 2) ^ 2 - R_B ^ 2 * c ^ 2 := sub_pos.mpr hgap_plus
  have hum : HasDerivAt (fun x : ℝ ↦ (x - h / 2) ^ 2 - R_B ^ 2 * c ^ 2) (2 * (d - h / 2)) d := by
    simpa using (((hasDerivAt_id d).sub_const (h / 2)).pow 2).sub_const (R_B ^ 2 * c ^ 2)
  have hup : HasDerivAt (fun x : ℝ ↦ (x + h / 2) ^ 2 - R_B ^ 2 * c ^ 2) (2 * (d + h / 2)) d := by
    simpa using (((hasDerivAt_id d).add_const (h / 2)).pow 2).sub_const (R_B ^ 2 * c ^ 2)
  have hm := hum.rpow_const (p := -(5 : ℝ) / 2) (Or.inl hm_pos.ne')
  have hp := hup.rpow_const (p := -(5 : ℝ) / 2) (Or.inl hp_pos.ne')
  refine ((hm.fun_sub hp).const_mul (π ^ 2 * R_B ^ 4 / 2)).congr_deriv ?_
  rw [show (-(5 : ℝ) / 2) - 1 = -(7 : ℝ) / 2 by ring, sbsDiskPlateReducedMixedDeriv_def]
  ring

/-- SBS normal interaction force vector `\bm{f} = \phi_{,d} • \hat{\bm{n}}`. -/
def sbsForce (φ_d : ℝ) (n₀ : ℝ³) : ℝ³ := φ_d • n₀

theorem sbsForce_def (φ_d : ℝ) (n₀ : ℝ³) : sbsForce φ_d n₀ = φ_d • n₀ := rfl

@[simp, grind =]
theorem sbsForce_apply (φ_d : ℝ) (n₀ : ℝ³) : sbsForce φ_d n₀ = φ_d • n₀ := rfl

/-- Normalized kinematic beam-moment sensitivity vector
`\tilde{\bm{f}}_{\mathrm{CB}} = ‖deriv r_B ξ‖⁻¹ • (\hat{\bm{n}} - t_n • \bm{t})`. -/
def sbsTildeFCB (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ³ :=
  let t := ‖deriv r_B ξ‖⁻¹ • deriv r_B ξ
  let n₀ := sbsNormal r_B r_S ξ θ
  ‖deriv r_B ξ‖⁻¹ • (n₀ - ⟪t, n₀⟫ • t)

theorem sbsTildeFCB_def (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsTildeFCB r_B r_S ξ θ =
      ‖deriv r_B ξ‖⁻¹ • (sbsNormal r_B r_S ξ θ -
        ⟪‖deriv r_B ξ‖⁻¹ • deriv r_B ξ, sbsNormal r_B r_S ξ θ⟫ •
          (‖deriv r_B ξ‖⁻¹ • deriv r_B ξ)) := rfl

/-- Normalized kinematic angle-displacement sensitivity vector `\tilde{\bm{f}}_{\mathrm{C}}`. -/
def sbsTildeFC (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ³ :=
  let t := ‖deriv r_B ξ‖⁻¹ • deriv r_B ξ
  let n₀ := sbsNormal r_B r_S ξ θ
  (sbsDistance r_B r_S ξ θ)⁻¹ •
    (t - (∑ α : Fin 2, ⟪t, paramTangent r_S θ α⟫ • sbsShiftedContravariant r_B r_S ξ θ α) -
      ⟪t, n₀⟫ • n₀)

theorem sbsTildeFC_def (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsTildeFC r_B r_S ξ θ = (sbsDistance r_B r_S ξ θ)⁻¹ •
      ((‖deriv r_B ξ‖⁻¹ • deriv r_B ξ) -
        (∑ α : Fin 2, ⟪‖deriv r_B ξ‖⁻¹ • deriv r_B ξ, paramTangent r_S θ α⟫ •
          sbsShiftedContravariant r_B r_S ξ θ α) -
        ⟪‖deriv r_B ξ‖⁻¹ • deriv r_B ξ, sbsNormal r_B r_S ξ θ⟫ • sbsNormal r_B r_S ξ θ) := rfl

/-- Normalized kinematic shell-moment sensitivity vector
`\tilde{\bm{f}}_{\mathrm{CS}}^β = ⟪\bm{t}, \bar{\hat{\bm{g}}}^β⟫ • \hat{\bm{n}}`. -/
def sbsTildeFCS (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (β : Fin 2) : ℝ³ :=
  ⟪‖deriv r_B ξ‖⁻¹ • deriv r_B ξ, sbsShiftedContravariant r_B r_S ξ θ β⟫ • sbsNormal r_B r_S ξ θ

theorem sbsTildeFCS_def (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (β : Fin 2) :
    sbsTildeFCS r_B r_S ξ θ β =
      ⟪‖deriv r_B ξ‖⁻¹ • deriv r_B ξ, sbsShiftedContravariant r_B r_S ξ θ β⟫ •
        sbsNormal r_B r_S ξ θ := rfl

/-- Beam interaction moment vector `\bm{f}_{\mathrm{CB}} = w_c • \tilde{\bm{f}}_{\mathrm{CB}}`. -/
def sbsFCB (w_c : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ³ :=
  w_c • sbsTildeFCB r_B r_S ξ θ

theorem sbsFCB_def (w_c : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsFCB w_c r_B r_S ξ θ = w_c • sbsTildeFCB r_B r_S ξ θ := rfl

@[simp, grind =]
theorem sbsFCB_apply (w_c : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsFCB w_c r_B r_S ξ θ = w_c • sbsTildeFCB r_B r_S ξ θ := rfl

/-- Angle-induced interaction force vector
`\bm{f}_{\mathrm{C}} = w_c • \tilde{\bm{f}}_{\mathrm{C}}`. -/
def sbsFC (w_c : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ³ :=
  w_c • sbsTildeFC r_B r_S ξ θ

theorem sbsFC_def (w_c : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsFC w_c r_B r_S ξ θ = w_c • sbsTildeFC r_B r_S ξ θ := rfl

@[simp, grind =]
theorem sbsFC_apply (w_c : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsFC w_c r_B r_S ξ θ = w_c • sbsTildeFC r_B r_S ξ θ := rfl

/-- Shell interaction moment vector
`\bm{f}_{\mathrm{CS}}^β = w_c • \tilde{\bm{f}}_{\mathrm{CS}}^β`. -/
def sbsFCS (w_c : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (β : Fin 2) : ℝ³ :=
  w_c • sbsTildeFCS r_B r_S ξ θ β

theorem sbsFCS_def (w_c : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (β : Fin 2) :
    sbsFCS w_c r_B r_S ξ θ β = w_c • sbsTildeFCS r_B r_S ξ θ β := rfl

@[simp, grind =]
theorem sbsFCS_apply (w_c : ℝ) (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) (β : Fin 2) :
    sbsFCS w_c r_B r_S ξ θ β = w_c • sbsTildeFCS r_B r_S ξ θ β := rfl

/-- **First variation of the tangent-normal projection `t_n = ⟪t, n₀⟫`.** -/
theorem hasDerivAt_sbsTangentNormalProj
    {r_B0 δu_B : ℝ → ℝ³} {r_S0 δu_S : ℝ² → ℝ³} {ξ : ℝ} {θcp : ℝ → ℝ²} {θ₀ : ℝ²}
    (horth : ∀ᶠ ε in 𝓝 (0 : ℝ), IsClosestPointOrthogonal (fun s ↦ r_B0 s + ε • δu_B s)
      (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε))
    (hθ0 : θcp 0 = θ₀) (hr_B0 : DifferentiableAt ℝ r_B0 ξ) (hδu_B : DifferentiableAt ℝ δu_B ξ)
    (ha : deriv r_B0 ξ ≠ 0) (hr_S0 : ContDiffAt ℝ 2 r_S0 θ₀) (hδu_S : ContDiffAt ℝ 1 δu_S θ₀)
    (hθ : DifferentiableAt ℝ θcp (0 : ℝ))
    (hdet : IsUnit (sbsShiftTensor r_B0 r_S0 ξ θ₀).det)
    (hd : sbsDistance r_B0 r_S0 ξ θ₀ ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦
        ⟪‖deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ‖⁻¹ • deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ,
          sbsNormal (fun s ↦ r_B0 s + ε • δu_B s) (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε)⟫)
      (⟪sbsTildeFCB r_B0 r_S0 ξ θ₀, deriv δu_B ξ⟫ +
        ⟪sbsTildeFC r_B0 r_S0 ξ θ₀, δu_B ξ - δu_S θ₀⟫ -
        ∑ β : Fin 2, ⟪sbsTildeFCS r_B0 r_S0 ξ θ₀ β, paramTangent δu_S θ₀ β⟫) (0 : ℝ) := by
  have ht := hasDerivAt_sbsBeamUnitTangent hr_B0 hδu_B ha
  have hn := hasDerivAt_sbsNormal r_B0 δu_B ξ horth hθ0 hr_S0 hδu_S hθ hdet hd
  refine (ht.inner ℝ hn).congr_deriv ?_
  have ht0 : ‖deriv (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s) ξ‖⁻¹ •
      deriv (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s) ξ = ‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ := by simp
  have hn0 : sbsNormal (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s)
      (fun q ↦ r_S0 q + (0 : ℝ) • δu_S q) ξ (θcp 0) = sbsNormal r_B0 r_S0 ξ θ₀ := by simp [hθ0]
  rw [ht0, hn0, sbsTildeFCB_def, sbsTildeFC_def]
  simp_rw [sbsTildeFCS_def]
  generalize ‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ = t₀
  generalize sbsNormal r_B0 r_S0 ξ θ₀ = n₀
  generalize sbsDistance r_B0 r_S0 ξ θ₀ = d₀
  generalize δu_B ξ - δu_S θ₀ = Δu
  have hpart_t :
      ⟪(1 / ‖deriv r_B0 ξ‖) • (deriv δu_B ξ - ⟪t₀, deriv δu_B ξ⟫ • t₀), n₀⟫ =
        ⟪‖deriv r_B0 ξ‖⁻¹ • (n₀ - ⟪t₀, n₀⟫ • t₀), deriv δu_B ξ⟫ := by
    rw [real_inner_smul_left, real_inner_smul_left, inner_sub_left, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (deriv δu_B ξ) n₀, real_inner_comm (deriv δu_B ξ) t₀]
    ring
  have hpart_n :
      ⟪t₀, (1 / d₀) • (Δu -
          (∑ α : Fin 2, ⟪Δu, sbsShiftedContravariant r_B0 r_S0 ξ θ₀ α⟫ • paramTangent r_S0 θ₀ α) -
          ⟪n₀, Δu⟫ • n₀) -
        ∑ β : Fin 2, ⟪n₀, paramTangent δu_S θ₀ β⟫ •
          sbsShiftedContravariant r_B0 r_S0 ξ θ₀ β⟫ =
        ⟪d₀⁻¹ • (t₀ - (∑ α : Fin 2, ⟪t₀, paramTangent r_S0 θ₀ α⟫ •
            sbsShiftedContravariant r_B0 r_S0 ξ θ₀ α) -
          ⟪t₀, n₀⟫ • n₀), Δu⟫ -
          ∑ β : Fin 2, ⟪⟪t₀, sbsShiftedContravariant r_B0 r_S0 ξ θ₀ β⟫ • n₀,
            paramTangent δu_S θ₀ β⟫ := by
    rw [inner_sub_right, real_inner_smul_right, inner_sub_right, inner_sub_right, inner_sum,
      inner_sum]
    have hsum_eq : (∑ α : Fin 2, ⟪t₀, ⟪Δu, sbsShiftedContravariant r_B0 r_S0 ξ θ₀ α⟫ •
        paramTangent r_S0 θ₀ α⟫) = ∑ α : Fin 2, ⟪⟪t₀, paramTangent r_S0 θ₀ α⟫ •
        sbsShiftedContravariant r_B0 r_S0 ξ θ₀ α, Δu⟫ := Finset.sum_congr rfl fun α _ ↦ by
      rw [real_inner_smul_right, real_inner_smul_left,
        real_inner_comm (sbsShiftedContravariant r_B0 r_S0 ξ θ₀ α) Δu, mul_comm]
    rw [hsum_eq, real_inner_smul_right, real_inner_smul_left, inner_sub_left, inner_sub_left,
      sum_inner, real_inner_smul_left, real_inner_comm Δu n₀, one_div]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun β _ ↦ by
        rw [real_inner_smul_right, real_inner_smul_left, mul_comm]
  rw [hpart_n, hpart_t]; ring

/-- **Pointwise first variation of the full (FF) SBS potential `φ(d, cos α)`.** -/
theorem hasDerivAt_sbsPointwisePotential_FF
    {φ : ℝ × ℝ → ℝ} {φ_c_red : ℝ}
    {r_B0 δu_B : ℝ → ℝ³} {r_S0 δu_S : ℝ² → ℝ³} {ξ : ℝ} {θcp : ℝ → ℝ²} {θ₀ : ℝ²}
    (horth : ∀ᶠ ε in 𝓝 (0 : ℝ), IsClosestPointOrthogonal (fun s ↦ r_B0 s + ε • δu_B s)
      (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε))
    (hθ0 : θcp 0 = θ₀) (hr_B0 : DifferentiableAt ℝ r_B0 ξ) (hδu_B : DifferentiableAt ℝ δu_B ξ)
    (ha : deriv r_B0 ξ ≠ 0) (hr_S0 : ContDiffAt ℝ 2 r_S0 θ₀) (hδu_S : ContDiffAt ℝ 1 δu_S θ₀)
    (hθ : DifferentiableAt ℝ θcp (0 : ℝ))
    (hdet : IsUnit (sbsShiftTensor r_B0 r_S0 ξ θ₀).det)
    (hd : sbsDistance r_B0 r_S0 ξ θ₀ ≠ 0)
    (habs : |⟪‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ, sbsNormal r_B0 r_S0 ξ θ₀⟫| < 1)
    (hφ : DifferentiableAt ℝ φ (sbsDistance r_B0 r_S0 ξ θ₀,
      sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ θ₀)))
    (hφ_red : fderiv ℝ φ (sbsDistance r_B0 r_S0 ξ θ₀,
        sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ θ₀)) (0, 1) =
      φ_c_red * sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ θ₀)) :
    let d₀ := sbsDistance r_B0 r_S0 ξ θ₀
    let t₀ := ‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ
    let n₀ := sbsNormal r_B0 r_S0 ξ θ₀
    let c₀ := sbsCosAngle t₀ n₀
    let φ_d := fderiv ℝ φ (d₀, c₀) (1, 0)
    let w_c := -φ_c_red * ⟪t₀, n₀⟫
    HasDerivAt
      (fun ε : ℝ ↦
        φ (sbsDistance (fun s ↦ r_B0 s + ε • δu_B s) (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε),
          sbsCosAngle
            (‖deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ‖⁻¹ • deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ)
            (sbsNormal (fun s ↦ r_B0 s + ε • δu_B s) (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε))))
      (⟪sbsForce φ_d n₀ + sbsFC w_c r_B0 r_S0 ξ θ₀, δu_B ξ - δu_S θ₀⟫ +
        ⟪sbsFCB w_c r_B0 r_S0 ξ θ₀, deriv δu_B ξ⟫ -
        ∑ β : Fin 2, ⟪sbsFCS w_c r_B0 r_S0 ξ θ₀ β, paramTangent δu_S θ₀ β⟫) (0 : ℝ) := by
  intro d₀ t₀ n₀ c₀ φ_d w_c
  have horth0 : IsClosestPointOrthogonal r_B0 r_S0 ξ θ₀ := by simpa [hθ0] using horth.self_of_nhds
  have hd_deriv := hasDerivAt_sbsDistance r_B0 δu_B ξ (hr_S0.differentiableAt (by norm_num))
    (hδu_S.differentiableAt one_ne_zero).continuousAt hθ hθ0 hd horth0
  have ht_deriv := hasDerivAt_sbsBeamUnitTangent hr_B0 hδu_B ha
  have hn_deriv := hasDerivAt_sbsNormal r_B0 δu_B ξ horth hθ0 hr_S0 hδu_S hθ hdet hd
  have htn_deriv := hasDerivAt_sbsTangentNormalProj horth hθ0 hr_B0 hδu_B ha hr_S0 hδu_S hθ hdet hd
  have hc_raw := hasDerivAt_sbsCosAngle ht_deriv hn_deriv (by simpa [hθ0] using habs)
  have htn_eq := (ht_deriv.inner ℝ hn_deriv).unique htn_deriv
  have htn_lhs :
      ⟪sbsNormal (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s)
          (fun q ↦ r_S0 q + (0 : ℝ) • δu_S q) ξ (θcp 0),
        (1 / ‖deriv r_B0 ξ‖) •
          (deriv δu_B ξ - ⟪t₀, deriv δu_B ξ⟫ • t₀)⟫ +
      ⟪‖deriv (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s) ξ‖⁻¹ •
          deriv (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s) ξ,
        (1 / d₀) • ((δu_B ξ - δu_S θ₀) -
            (∑ α : Fin 2, ⟪δu_B ξ - δu_S θ₀, sbsShiftedContravariant r_B0 r_S0 ξ θ₀ α⟫ •
              paramTangent r_S0 θ₀ α) -
            ⟪n₀, δu_B ξ - δu_S θ₀⟫ • n₀) -
          ∑ β : Fin 2, ⟪n₀, paramTangent δu_S θ₀ β⟫ •
            sbsShiftedContravariant r_B0 r_S0 ξ θ₀ β⟫ =
      ⟪sbsTildeFCB r_B0 r_S0 ξ θ₀, deriv δu_B ξ⟫ +
        ⟪sbsTildeFC r_B0 r_S0 ξ θ₀, δu_B ξ - δu_S θ₀⟫ -
        ∑ β : Fin 2, ⟪sbsTildeFCS r_B0 r_S0 ξ θ₀ β, paramTangent δu_S θ₀ β⟫ := by
    rw [← htn_eq]
    dsimp only [t₀, n₀, d₀]
    rw [real_inner_comm (sbsNormal _ _ _ _), add_comm]
  have hc_deriv : HasDerivAt
      (fun ε : ℝ ↦ sbsCosAngle
        (‖deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ‖⁻¹ • deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ)
        (sbsNormal (fun s ↦ r_B0 s + ε • δu_B s) (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε)))
      (-(⟪t₀, n₀⟫ / c₀) *
        (⟪sbsTildeFCB r_B0 r_S0 ξ θ₀, deriv δu_B ξ⟫ +
          ⟪sbsTildeFC r_B0 r_S0 ξ θ₀, δu_B ξ - δu_S θ₀⟫ -
          ∑ β : Fin 2, ⟪sbsTildeFCS r_B0 r_S0 ξ θ₀ β, paramTangent δu_S θ₀ β⟫)) (0 : ℝ) := by
    refine hc_raw.congr_deriv ?_
    rw [htn_lhs]; simp [hθ0, t₀, n₀, c₀]
  have hp0 : (sbsDistance (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s)
      (fun q ↦ r_S0 q + (0 : ℝ) • δu_S q) ξ (θcp 0),
      sbsCosAngle
        (‖deriv (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s) ξ‖⁻¹ •
          deriv (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s) ξ)
        (sbsNormal (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s)
          (fun q ↦ r_S0 q + (0 : ℝ) • δu_S q) ξ (θcp 0))) = (d₀, c₀) := by
    simp [hθ0, d₀, t₀, n₀, c₀]
  refine (hφ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hd_deriv.prodMk hc_deriv) hp0.symm).congr_deriv ?_
  rw [fderiv_prod_apply]
  change φ_d * ⟪n₀, δu_B ξ - δu_S θ₀⟫ +
      fderiv ℝ φ (d₀, c₀) (0, 1) * (-(⟪t₀, n₀⟫ / c₀) * _) = _
  have hc_pos : 0 < c₀ := sbsCosAngle_pos_of_abs_lt_one habs
  have hwc_eq : fderiv ℝ φ (d₀, c₀) (0, 1) * -(⟪t₀, n₀⟫ / c₀) = w_c := by
    rw [hφ_red]; change (φ_c_red * c₀) * -(⟪t₀, n₀⟫ / c₀) = -φ_c_red * ⟪t₀, n₀⟫
    field_simp [hc_pos.ne']
  rw [← mul_assoc, hwc_eq]
  simp only [sbsForce_apply, sbsFC_apply, sbsFCB_apply, sbsFCS_apply, inner_add_left,
    real_inner_smul_left, mul_sub, Finset.mul_sum]
  ring

/-- **Pointwise first variation of even-in-`\cos\alpha` SBS potentials `ψ(d, cos² α)` without
angle restriction** (valid even at `\cos\alpha = 0`, where `|⟪t₀, n₀⟫| = 1`). -/
theorem hasDerivAt_sbsPointwisePotential_FF_cosSq
    {ψ : ℝ × ℝ → ℝ}
    {r_B0 δu_B : ℝ → ℝ³} {r_S0 δu_S : ℝ² → ℝ³} {ξ : ℝ} {θcp : ℝ → ℝ²} {θ₀ : ℝ²}
    (horth : ∀ᶠ ε in 𝓝 (0 : ℝ), IsClosestPointOrthogonal (fun s ↦ r_B0 s + ε • δu_B s)
      (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε))
    (hθ0 : θcp 0 = θ₀) (hr_B0 : DifferentiableAt ℝ r_B0 ξ) (hδu_B : DifferentiableAt ℝ δu_B ξ)
    (ha : deriv r_B0 ξ ≠ 0) (hr_S0 : ContDiffAt ℝ 2 r_S0 θ₀) (hδu_S : ContDiffAt ℝ 1 δu_S θ₀)
    (hθ : DifferentiableAt ℝ θcp (0 : ℝ))
    (hdet : IsUnit (sbsShiftTensor r_B0 r_S0 ξ θ₀).det)
    (hd : sbsDistance r_B0 r_S0 ξ θ₀ ≠ 0)
    (hψ : DifferentiableAt ℝ ψ (sbsDistance r_B0 r_S0 ξ θ₀,
      sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ θ₀) ^ 2)) :
    let d₀ := sbsDistance r_B0 r_S0 ξ θ₀
    let t₀ := ‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ
    let n₀ := sbsNormal r_B0 r_S0 ξ θ₀
    let c₀ := sbsCosAngle t₀ n₀
    let φ_d := fderiv ℝ ψ (d₀, c₀ ^ 2) (1, 0)
    let w_c := -(2 * fderiv ℝ ψ (d₀, c₀ ^ 2) (0, 1)) * ⟪t₀, n₀⟫
    HasDerivAt
      (fun ε : ℝ ↦
        ψ (sbsDistance (fun s ↦ r_B0 s + ε • δu_B s) (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε),
          sbsCosAngle
            (‖deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ‖⁻¹ • deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ)
            (sbsNormal (fun s ↦ r_B0 s + ε • δu_B s)
              (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε)) ^ 2))
      (⟪sbsForce φ_d n₀ + sbsFC w_c r_B0 r_S0 ξ θ₀, δu_B ξ - δu_S θ₀⟫ +
        ⟪sbsFCB w_c r_B0 r_S0 ξ θ₀, deriv δu_B ξ⟫ -
        ∑ β : Fin 2, ⟪sbsFCS w_c r_B0 r_S0 ξ θ₀ β, paramTangent δu_S θ₀ β⟫) (0 : ℝ) := by
  intro d₀ t₀ n₀ c₀ φ_d w_c
  have horth0 : IsClosestPointOrthogonal r_B0 r_S0 ξ θ₀ := by simpa [hθ0] using horth.self_of_nhds
  have hd_deriv := hasDerivAt_sbsDistance r_B0 δu_B ξ (hr_S0.differentiableAt (by norm_num))
    (hδu_S.differentiableAt one_ne_zero).continuousAt hθ hθ0 hd horth0
  have htn_deriv := hasDerivAt_sbsTangentNormalProj horth hθ0 hr_B0 hδu_B ha hr_S0 hδu_S hθ hdet hd
  have hev_a : ∀ᶠ ε in 𝓝 (0 : ℝ), deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ ≠ 0 := by
    have hfun : ∀ ε : ℝ, deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ = deriv r_B0 ξ + ε • deriv δu_B ξ :=
      fun ε ↦ (hr_B0.hasDerivAt.add (hδu_B.hasDerivAt.const_smul ε)).deriv
    have hcont : ContinuousAt (fun ε : ℝ ↦ deriv r_B0 ξ + ε • deriv δu_B ξ) (0 : ℝ) :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (deriv δu_B ξ)).const_add (deriv r_B0 ξ)).continuousAt
    exact (hcont.eventually_ne (by simpa using ha)).mono fun ε hε ↦ by rwa [hfun]
  have hev_d : ∀ᶠ ε in 𝓝 (0 : ℝ),
      sbsDistance (fun s ↦ r_B0 s + ε • δu_B s) (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε) ≠ 0 :=
    hd_deriv.continuousAt.eventually_ne (by simpa [hθ0] using hd)
  have hev_csq :
      (fun ε : ℝ ↦ 1 -
        ⟪‖deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ‖⁻¹ • deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ,
          sbsNormal (fun s ↦ r_B0 s + ε • δu_B s) (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε)⟫ ^ 2)
        =ᶠ[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ sbsCosAngle
        (‖deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ‖⁻¹ • deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ)
        (sbsNormal (fun s ↦ r_B0 s + ε • δu_B s)
          (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε)) ^ 2 := by
    filter_upwards [hev_a, hev_d] with ε hεa hεd
    rw [sbsCosAngle_def]
    symm; apply Real.sq_sqrt
    have ht_norm : ‖‖deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ‖⁻¹ •
        deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hεa)]
    have hcs := abs_real_inner_le_norm
      (‖deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ‖⁻¹ • deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ)
      (sbsNormal (fun s ↦ r_B0 s + ε • δu_B s) (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε))
    rw [ht_norm, norm_sbsNormal hεd, mul_one] at hcs
    have h1 := abs_le.mp hcs; nlinarith
  have hcsq_deriv : HasDerivAt
      (fun ε : ℝ ↦ sbsCosAngle
        (‖deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ‖⁻¹ • deriv (fun s ↦ r_B0 s + ε • δu_B s) ξ)
        (sbsNormal (fun s ↦ r_B0 s + ε • δu_B s)
          (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε)) ^ 2)
      (-2 * ⟪t₀, n₀⟫ *
        (⟪sbsTildeFCB r_B0 r_S0 ξ θ₀, deriv δu_B ξ⟫ +
          ⟪sbsTildeFC r_B0 r_S0 ξ θ₀, δu_B ξ - δu_S θ₀⟫ -
          ∑ β : Fin 2, ⟪sbsTildeFCS r_B0 r_S0 ξ θ₀ β, paramTangent δu_S θ₀ β⟫)) (0 : ℝ) := by
    refine (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
      (htn_deriv.pow 2)).congr_of_eventuallyEq hev_csq.symm).congr_deriv ?_
    simp only [zero_smul, add_zero, hθ0]
    change 0 - 2 * ⟪t₀, n₀⟫ ^ 1 * _ = _; ring
  have hp0 : (sbsDistance (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s)
      (fun q ↦ r_S0 q + (0 : ℝ) • δu_S q) ξ (θcp 0),
      sbsCosAngle
        (‖deriv (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s) ξ‖⁻¹ •
          deriv (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s) ξ)
        (sbsNormal (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s)
          (fun q ↦ r_S0 q + (0 : ℝ) • δu_S q) ξ (θcp 0)) ^ 2) = (d₀, c₀ ^ 2) := by
    simp [hθ0, d₀, t₀, n₀, c₀]
  refine (hψ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hd_deriv.prodMk hcsq_deriv) hp0.symm).congr_deriv ?_
  rw [fderiv_prod_apply]
  change φ_d * ⟪n₀, δu_B ξ - δu_S θ₀⟫ +
      fderiv ℝ ψ (d₀, c₀ ^ 2) (0, 1) * (-2 * ⟪t₀, n₀⟫ * _) = _
  dsimp only [φ_d, w_c]
  simp only [sbsForce_apply, sbsFC_apply, sbsFCB_apply, sbsFCS_apply, inner_add_left,
    real_inner_smul_left, ← Finset.mul_sum]
  ring

/-- Pointwise virtual work density for the full formulation (FF). -/
def sbsVirtualWorkIntegrand_FF (φ φ_c_red : ℝ × ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (r_S δu_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ :=
  let d := sbsDistance r_B r_S ξ θ
  let t := ‖deriv r_B ξ‖⁻¹ • deriv r_B ξ
  let n₀ := sbsNormal r_B r_S ξ θ
  let c := sbsCosAngle t n₀
  let φ_d := fderiv ℝ φ (d, c) (1, 0)
  let w_c := -φ_c_red (d, c) * ⟪t, n₀⟫
  ⟪sbsForce φ_d n₀ + sbsFC w_c r_B r_S ξ θ, δu_B ξ - δu_S θ⟫ +
    ⟪sbsFCB w_c r_B r_S ξ θ, deriv δu_B ξ⟫ -
    ∑ β : Fin 2, ⟪sbsFCS w_c r_B r_S ξ θ β, paramTangent δu_S θ β⟫

theorem sbsVirtualWorkIntegrand_FF_def (φ φ_c_red : ℝ × ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (r_S δu_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsVirtualWorkIntegrand_FF φ φ_c_red r_B δu_B r_S δu_S ξ θ =
      let d := sbsDistance r_B r_S ξ θ
      let t := ‖deriv r_B ξ‖⁻¹ • deriv r_B ξ
      let n₀ := sbsNormal r_B r_S ξ θ
      let c := sbsCosAngle t n₀
      let φ_d := fderiv ℝ φ (d, c) (1, 0)
      let w_c := -φ_c_red (d, c) * ⟪t, n₀⟫
      ⟪sbsForce φ_d n₀ + sbsFC w_c r_B r_S ξ θ, δu_B ξ - δu_S θ⟫ +
        ⟪sbsFCB w_c r_B r_S ξ θ, deriv δu_B ξ⟫ -
        ∑ β : Fin 2, ⟪sbsFCS w_c r_B r_S ξ θ β, paramTangent δu_S θ β⟫ := rfl

/-- Pointwise virtual work density for the first reduced formulation (RF1), omitting angle
variation (`w_c = 0`) while keeping `φ(d, cos α)` in the normal force. -/
def sbsVirtualWorkIntegrand_RF1 (φ : ℝ × ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (r_S δu_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ :=
  let d := sbsDistance r_B r_S ξ θ
  let t := ‖deriv r_B ξ‖⁻¹ • deriv r_B ξ
  let n₀ := sbsNormal r_B r_S ξ θ
  ⟪sbsForce (fderiv ℝ φ (d, sbsCosAngle t n₀) (1, 0)) n₀, δu_B ξ - δu_S θ⟫

theorem sbsVirtualWorkIntegrand_RF1_def (φ : ℝ × ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (r_S δu_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsVirtualWorkIntegrand_RF1 φ r_B δu_B r_S δu_S ξ θ =
      let d := sbsDistance r_B r_S ξ θ
      let t := ‖deriv r_B ξ‖⁻¹ • deriv r_B ξ
      let n₀ := sbsNormal r_B r_S ξ θ
      ⟪sbsForce (fderiv ℝ φ (d, sbsCosAngle t n₀) (1, 0)) n₀, δu_B ξ - δu_S θ⟫ := rfl

/-- Pointwise virtual work density for the second reduced formulation (RF2), adopting a
single-argument distance potential `φ_RF2(d)`. -/
def sbsVirtualWorkIntegrand_RF2 (φ_RF2 : ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (r_S δu_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) : ℝ :=
  ⟪sbsForce (deriv φ_RF2 (sbsDistance r_B r_S ξ θ)) (sbsNormal r_B r_S ξ θ), δu_B ξ - δu_S θ⟫

theorem sbsVirtualWorkIntegrand_RF2_def (φ_RF2 : ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (r_S δu_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²) :
    sbsVirtualWorkIntegrand_RF2 φ_RF2 r_B δu_B r_S δu_S ξ θ =
      ⟪sbsForce (deriv φ_RF2 (sbsDistance r_B r_S ξ θ)) (sbsNormal r_B r_S ξ θ),
        δu_B ξ - δu_S θ⟫ := rfl

/-- Integrated FF beam-shell virtual work along the reference beam domain `L_B ⊆ ℝ`. -/
def sbsVirtualWork_FF (L_B : Set ℝ) (R_B : ℝ → ℝ³) (φ φ_c_red : ℝ × ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (r_S δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) : ℝ :=
  ∫ ξ in L_B, sbsVirtualWorkIntegrand_FF φ φ_c_red r_B δu_B r_S δu_S ξ (θ_cp ξ) * ‖deriv R_B ξ‖

theorem sbsVirtualWork_FF_def (L_B : Set ℝ) (R_B : ℝ → ℝ³) (φ φ_c_red : ℝ × ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (r_S δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) :
    sbsVirtualWork_FF L_B R_B φ φ_c_red r_B δu_B r_S δu_S θ_cp =
      ∫ ξ in L_B,
        sbsVirtualWorkIntegrand_FF φ φ_c_red r_B δu_B r_S δu_S ξ (θ_cp ξ) * ‖deriv R_B ξ‖ := rfl

/-- Integrated RF1 beam-shell virtual work along `L_B`. -/
def sbsVirtualWork_RF1 (L_B : Set ℝ) (R_B : ℝ → ℝ³) (φ : ℝ × ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (r_S δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) : ℝ :=
  ∫ ξ in L_B, sbsVirtualWorkIntegrand_RF1 φ r_B δu_B r_S δu_S ξ (θ_cp ξ) * ‖deriv R_B ξ‖

theorem sbsVirtualWork_RF1_def (L_B : Set ℝ) (R_B : ℝ → ℝ³) (φ : ℝ × ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (r_S δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) :
    sbsVirtualWork_RF1 L_B R_B φ r_B δu_B r_S δu_S θ_cp =
      ∫ ξ in L_B,
        sbsVirtualWorkIntegrand_RF1 φ r_B δu_B r_S δu_S ξ (θ_cp ξ) * ‖deriv R_B ξ‖ := rfl

/-- Integrated RF2 beam-shell virtual work along `L_B`. -/
def sbsVirtualWork_RF2 (L_B : Set ℝ) (R_B : ℝ → ℝ³) (φ_RF2 : ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (r_S δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) : ℝ :=
  ∫ ξ in L_B, sbsVirtualWorkIntegrand_RF2 φ_RF2 r_B δu_B r_S δu_S ξ (θ_cp ξ) * ‖deriv R_B ξ‖

theorem sbsVirtualWork_RF2_def (L_B : Set ℝ) (R_B : ℝ → ℝ³) (φ_RF2 : ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (r_S δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) :
    sbsVirtualWork_RF2 L_B R_B φ_RF2 r_B δu_B r_S δu_S θ_cp =
      ∫ ξ in L_B,
        sbsVirtualWorkIntegrand_RF2 φ_RF2 r_B δu_B r_S δu_S ξ (θ_cp ξ) * ‖deriv R_B ξ‖ := rfl

/-- When `w_c = 0`, the FF integrand coincides identically with RF1. -/
theorem sbsVirtualWorkIntegrand_FF_eq_RF1_of_wc_zero
    (φ φ_c_red : ℝ × ℝ → ℝ) (r_B δu_B : ℝ → ℝ³) (r_S δu_S : ℝ² → ℝ³) (ξ : ℝ) (θ : ℝ²)
    (hw : -φ_c_red (sbsDistance r_B r_S ξ θ,
        sbsCosAngle (‖deriv r_B ξ‖⁻¹ • deriv r_B ξ) (sbsNormal r_B r_S ξ θ)) *
      ⟪‖deriv r_B ξ‖⁻¹ • deriv r_B ξ, sbsNormal r_B r_S ξ θ⟫ = 0) :
    sbsVirtualWorkIntegrand_FF φ φ_c_red r_B δu_B r_S δu_S ξ θ =
      sbsVirtualWorkIntegrand_RF1 φ r_B δu_B r_S δu_S ξ θ := by
  dsimp only [sbsVirtualWorkIntegrand_FF, sbsVirtualWorkIntegrand_RF1]
  rw [hw]; simp

/-- Under perpendicular beam-normal alignment (`⟪t, n₀⟫ = 0`, i.e. `\cos\alpha = 1`), the
integrated FF and RF1 virtual work functionals coincide. -/
theorem sbsVirtualWork_FF_eq_RF1_of_orthogonal
    {L_B : Set ℝ} (hL : MeasurableSet L_B) (R_B : ℝ → ℝ³) (φ φ_c_red : ℝ × ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (r_S δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²)
    (hperp : ∀ ξ ∈ L_B,
      ⟪‖deriv r_B ξ‖⁻¹ • deriv r_B ξ, sbsNormal r_B r_S ξ (θ_cp ξ)⟫ = 0) :
    sbsVirtualWork_FF L_B R_B φ φ_c_red r_B δu_B r_S δu_S θ_cp =
      sbsVirtualWork_RF1 L_B R_B φ r_B δu_B r_S δu_S θ_cp := by
  rw [sbsVirtualWork_FF_def, sbsVirtualWork_RF1_def]
  refine setIntegral_congr_fun hL fun ξ hξ ↦ ?_
  rw [sbsVirtualWorkIntegrand_FF_eq_RF1_of_wc_zero]
  rw [hperp ξ hξ, mul_zero]

/-- When `φ(d, c) = φ_RF2(d)` is independent of `c`, RF1 coincides with RF2. -/
theorem sbsVirtualWork_RF1_eq_RF2_of_const_cos
    {L_B : Set ℝ} (hL : MeasurableSet L_B) (R_B : ℝ → ℝ³) (φ_RF2 : ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (r_S δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²)
    (hφ : ∀ ξ ∈ L_B, DifferentiableAt ℝ φ_RF2 (sbsDistance r_B r_S ξ (θ_cp ξ))) :
    sbsVirtualWork_RF1 L_B R_B (fun p : ℝ × ℝ ↦ φ_RF2 p.1) r_B δu_B r_S δu_S θ_cp =
      sbsVirtualWork_RF2 L_B R_B φ_RF2 r_B δu_B r_S δu_S θ_cp := by
  rw [sbsVirtualWork_RF1_def, sbsVirtualWork_RF2_def]
  refine setIntegral_congr_fun hL fun ξ hξ ↦ ?_
  congr 1; dsimp only [sbsVirtualWorkIntegrand_RF1, sbsVirtualWorkIntegrand_RF2]
  have hcomp : HasDerivAt (fun d : ℝ ↦ (fun p : ℝ × ℝ ↦ φ_RF2 p.1)
      (d, sbsCosAngle (‖deriv r_B ξ‖⁻¹ • deriv r_B ξ) (sbsNormal r_B r_S ξ (θ_cp ξ))))
      (deriv φ_RF2 (sbsDistance r_B r_S ξ (θ_cp ξ))) (sbsDistance r_B r_S ξ (θ_cp ξ)) :=
    (hφ ξ hξ).hasDerivAt
  have hfd := (hφ ξ hξ).hasFDerivAt.comp
    (sbsDistance r_B r_S ξ (θ_cp ξ),
      sbsCosAngle (‖deriv r_B ξ‖⁻¹ • deriv r_B ξ) (sbsNormal r_B r_S ξ (θ_cp ξ)))
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hslice : HasDerivAt (fun d : ℝ ↦ (fun p : ℝ × ℝ ↦ φ_RF2 p.1)
      (d, sbsCosAngle (‖deriv r_B ξ‖⁻¹ • deriv r_B ξ) (sbsNormal r_B r_S ξ (θ_cp ξ))))
      (fderiv ℝ (fun p : ℝ × ℝ ↦ φ_RF2 p.1)
        (sbsDistance r_B r_S ξ (θ_cp ξ),
          sbsCosAngle (‖deriv r_B ξ‖⁻¹ • deriv r_B ξ) (sbsNormal r_B r_S ξ (θ_cp ξ))) (1, 0))
      (sbsDistance r_B r_S ξ (θ_cp ξ)) := by
    have hpair : HasDerivAt
        (fun d : ℝ ↦ (d, sbsCosAngle (‖deriv r_B ξ‖⁻¹ • deriv r_B ξ)
          (sbsNormal r_B r_S ξ (θ_cp ξ)))) ((1 : ℝ), (0 : ℝ))
        (sbsDistance r_B r_S ξ (θ_cp ξ)) :=
      (hasDerivAt_id (sbsDistance r_B r_S ξ (θ_cp ξ))).prodMk (hasDerivAt_const _ _)
    have hchain := hfd.comp_hasDerivAt (sbsDistance r_B r_S ξ (θ_cp ξ)) hpair
    rwa [← hfd.fderiv] at hchain
  rw [hslice.unique hcomp]

/-- Under perpendicular alignment (`⟪t, n₀⟫ = 0`, so `sbsCosAngle t n₀ = 1`), RF1 with `φ(d, c)`
coincides with RF2 adopting `d ↦ φ(d, 1)`. -/
theorem sbsVirtualWork_RF1_eq_RF2_of_orthogonal
    {L_B : Set ℝ} (hL : MeasurableSet L_B) (R_B : ℝ → ℝ³) (φ : ℝ × ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (r_S δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²)
    (hperp : ∀ ξ ∈ L_B,
      ⟪‖deriv r_B ξ‖⁻¹ • deriv r_B ξ, sbsNormal r_B r_S ξ (θ_cp ξ)⟫ = 0)
    (hφ : ∀ ξ ∈ L_B, DifferentiableAt ℝ φ (sbsDistance r_B r_S ξ (θ_cp ξ), 1)) :
    sbsVirtualWork_RF1 L_B R_B φ r_B δu_B r_S δu_S θ_cp =
      sbsVirtualWork_RF2 L_B R_B (fun d ↦ φ (d, 1)) r_B δu_B r_S δu_S θ_cp := by
  rw [sbsVirtualWork_RF1_def, sbsVirtualWork_RF2_def]
  refine setIntegral_congr_fun hL fun ξ hξ ↦ ?_
  congr 1; dsimp only [sbsVirtualWorkIntegrand_RF1, sbsVirtualWorkIntegrand_RF2]
  have hc1 : sbsCosAngle (‖deriv r_B ξ‖⁻¹ • deriv r_B ξ) (sbsNormal r_B r_S ξ (θ_cp ξ)) = 1 := by
    rw [sbsCosAngle_def, hperp ξ hξ]; norm_num
  rw [hc1]
  have hd_slice : HasDerivAt (fun d : ℝ ↦ φ (d, 1))
      (fderiv ℝ φ (sbsDistance r_B r_S ξ (θ_cp ξ), 1) (1, 0))
      (sbsDistance r_B r_S ξ (θ_cp ξ)) := by
    have hpair : HasDerivAt (fun d : ℝ ↦ (d, (1 : ℝ))) ((1 : ℝ), (0 : ℝ))
        (sbsDistance r_B r_S ξ (θ_cp ξ)) :=
      (hasDerivAt_id (sbsDistance r_B r_S ξ (θ_cp ξ))).prodMk
        (hasDerivAt_const (sbsDistance r_B r_S ξ (θ_cp ξ)) (1 : ℝ))
    exact (hφ ξ hξ).hasFDerivAt.comp_hasDerivAt (sbsDistance r_B r_S ξ (θ_cp ξ)) hpair
  rw [hd_slice.deriv]

end NormalIncrementAndVirtualWork

end Papers.arxiv_2602_24076
end
