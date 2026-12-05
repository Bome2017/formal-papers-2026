module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Xuan Li, Ying-Ying Yu, Ya-Shu Liu, Xin
   Li, Ye Ji, Chun-Gang Zhu, "Bijectivity analysis of rational T-spline surfaces via Bernstein
   representations", arXiv:2608.09838, https://arxiv.org/abs/2608.09838. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.NumericalAnalysis.Approximation.BezierSubdivision.Subdivision
public import Papers.arxiv_2608_09838.RegularityConditions
public import Papers.arxiv_2608_09838.TSplineExtraction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Subdivision Scaling, Asymptotic Sign Consistency, and Hierarchical Bijectivity Checking

Formalization of Sections 3.5–3.6 and Section 4.2 benchmarks of `arXiv:2608.09838v1`:
- **Homogeneous subdivision scaling (`Section 3.5`)**: box restriction scaling of `uField`,
  `vField`, `gramNumerator`, and dyadic specialization (`dyadicSubpatch`,
  `gramNumerator_dyadicSubpatch`).
- **Asymptotic sign consistency (`Section 3.5`)**: `subdivision_sign_consistency_ge_half`,
  `subdivision_sign_consistency`, and `exists_level_gramNumerator_pos_of_pos`.
- **Algorithm 1 & finite certification (`Sections 3.5–3.6`)**: `hasCornerNonneg`,
  `hasSufficientPos`, `subdividePatchBox`, `checkPatchWorklist`, `checkTSplinePatches`,
  `checkTSplinePatches_ne_invalid`, soundness (`checkTSplinePatches_valid_sound`), and finite
  certification (`checkTSplinePatches_terminates_valid_of_pos`, `finite_certification_tspline`).
- **Section 4.2 benchmarks & T-junction certification**: `table1CubicPatch`,
  `section4RationalPatch`, and `tJunctionPatches` (`tJunction_certified`).

## Main declarations

- `Papers.arxiv_2608_09838.RationalBezierPatch.uField_restrictBox`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.vField_restrictBox`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.patch_gramNumerator_restrictBox`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramNumerator_restrictBox_eq`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.dyadicSubpatch`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramNumerator_dyadicSubpatch`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.subdivision_sign_consistency_ge_half`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.isRegularAt_on_Icc_of_gramNumerator_pos`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.subdivision_sign_consistency`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.exists_level_gramNumerator_pos_of_pos`
- `Papers.arxiv_2608_09838.hasCornerNonneg`, `Papers.arxiv_2608_09838.hasSufficientPos`,
  `Papers.arxiv_2608_09838.subdividePatchBox`, `Papers.arxiv_2608_09838.subdivideSubpatchNode`,
  `Papers.arxiv_2608_09838.checkPatchWorklist`,
  `Papers.arxiv_2608_09838.checkTSplinePatches`,
  `Papers.arxiv_2608_09838.checkTSplinePatches_ne_invalid`,
  `Papers.arxiv_2608_09838.checkTSplinePatches_valid_sound`,
  `Papers.arxiv_2608_09838.checkTSplinePatches_terminates_valid_of_pos`,
  `Papers.arxiv_2608_09838.TSplineElement.toPositiveDegPatch`,
  `Papers.arxiv_2608_09838.RationalTSpline.extractedPosPatches`,
  `Papers.arxiv_2608_09838.finite_certification_tspline`
- `Papers.arxiv_2608_09838.table1CubicCtrl`, `Papers.arxiv_2608_09838.table1CubicPatch`,
  `Papers.arxiv_2608_09838.table1CubicPatch_eval`,
  `Papers.arxiv_2608_09838.table1CubicPatch_gramNumerator_ge_one`,
  `Papers.arxiv_2608_09838.table1CubicPatch_certifies`,
  `Papers.arxiv_2608_09838.section4RationalCtrl`,
  `Papers.arxiv_2608_09838.section4RationalWeight`,
  `Papers.arxiv_2608_09838.section4RationalPatch`,
  `Papers.arxiv_2608_09838.section4RationalPatch_weight_ge_one`,
  `Papers.arxiv_2608_09838.section4RationalPatch_denom_ge_one`,
  `Papers.arxiv_2608_09838.section4RationalPatch_contDiffAt`,
  `Papers.arxiv_2608_09838.section4RationalPatch_det_gramMatrix_eq`,
  `Papers.arxiv_2608_09838.tJunctionPatches`,
  `Papers.arxiv_2608_09838.tJunctionElem₀_gramNumerator_ge`,
  `Papers.arxiv_2608_09838.tJunctionElem₁_gramNumerator_ge`,
  `Papers.arxiv_2608_09838.tJunctionElem₂_gramNumerator_ge`,
  `Papers.arxiv_2608_09838.tJunction_certified`,
  `Papers.arxiv_2608_09838.tJunctionPatches_valid`

## Source correspondence

From `jssc-module.tex` (`arXiv:2608.09838v1`):
- Section 3.5.
- Section 3.6.
- Section 4.2 (, Eqs. (804)–(814)).

## Formalization Notes

- In `\ref{thm:subdivision_sign_consistency}` and `\ref{cor:finite_certification}`, positivity of
  `denom` and `Bezier.patch gramNumerator` on $[0, 1]^2$ already implies regularity on $[0, 1]^2$.
- In `\ref{alg:bijectivity_check}`, `hasCornerNonneg P.gramNumerator` holds unconditionally, so
  `checkTSplinePatches` never enters the `.invalid` branch
  (`Papers.arxiv_2608_09838.checkTSplinePatches_ne_invalid`).
- Table 1 uses 1-based indices $(1, 1)$–$(4, 4)$, formalized
  0-indexed on `Fin 4 × Fin 4` (`RationalBezierPatch 3 3 3`).
-/

@[expose] public section

namespace Papers.arxiv_2608_09838

open PaperLib
open scoped Matrix Topology

/-! ### 1. Homogeneous Subdivision Scaling Bridge (Section 3.5) -/

section SubdivisionScaling
namespace RationalBezierPatch

private lemma hasDerivAt_affine_reparam (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) * a + t * b) (b - a) x := by
  convert (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).mul_const a).add
    ((hasDerivAt_id' x).mul_const b) using 1; ring

private lemma patch_diffCtrlFst_restrictBox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} (C : Fin (p + 2) → Fin (q + 1) → E) (a b c d_end ξ η : ℝ) :
    Bezier.patch (Bezier.diffCtrlFst (Bezier.restrictBox C a b c d_end)) ξ η = (b - a) •
      Bezier.patch (Bezier.diffCtrlFst C) ((1 - ξ) * a + ξ * b) ((1 - η) * c + η * d_end) := by
  have hcomp := (Bezier.hasDerivAt_patch_fst C ((1 - ξ) * a + ξ * b)
    ((1 - η) * c + η * d_end)).scomp ξ (hasDerivAt_affine_reparam a b ξ)
  have hfun : (fun x ↦ Bezier.patch (Bezier.restrictBox C a b c d_end) x η) =
      fun x ↦ Bezier.patch C ((1 - x) * a + x * b) ((1 - η) * c + η * d_end) :=
    funext fun x ↦ Bezier.patch_restrictBox C a b c d_end x η
  have hleft := Bezier.hasDerivAt_patch_fst (Bezier.restrictBox C a b c d_end) ξ η
  rw [hfun] at hleft; exact hleft.unique hcomp

private lemma patch_diffCtrlSnd_restrictBox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} (C : Fin (p + 1) → Fin (q + 2) → E) (a b c d_end ξ η : ℝ) :
    Bezier.patch (Bezier.diffCtrlSnd (Bezier.restrictBox C a b c d_end)) ξ η = (d_end - c) •
      Bezier.patch (Bezier.diffCtrlSnd C) ((1 - ξ) * a + ξ * b) ((1 - η) * c + η * d_end) := by
  have hcomp := (Bezier.hasDerivAt_patch_snd C ((1 - ξ) * a + ξ * b)
    ((1 - η) * c + η * d_end)).scomp η (hasDerivAt_affine_reparam c d_end η)
  have hfun : (fun y ↦ Bezier.patch (Bezier.restrictBox C a b c d_end) ξ y) =
      fun y ↦ Bezier.patch C ((1 - ξ) * a + ξ * b) ((1 - y) * c + y * d_end) :=
    funext fun y ↦ Bezier.patch_restrictBox C a b c d_end ξ y
  have hleft := Bezier.hasDerivAt_patch_snd (Bezier.restrictBox C a b c d_end) ξ η
  rw [hfun] at hleft; exact hleft.unique hcomp

/-- Homogeneous first numerator tangent scaling under affine box restriction. -/
theorem uField_restrictBox {p q d : ℕ} (P : RationalBezierPatch (p + 1) (q + 1) d)
    (a b c d_end ξ η : ℝ) : (P.restrictBox a b c d_end).uField ξ η =
      (b - a) • P.uField ((1 - ξ) * a + ξ * b) ((1 - η) * c + η * d_end) := by
  rw [uField_apply, uField_apply, denom_apply, denom_apply, num_apply, num_apply,
    restrictBox_weight, restrictBox_homogCtrl, Bezier.patch_restrictBox,
    Bezier.patch_restrictBox, patch_diffCtrlFst_restrictBox, patch_diffCtrlFst_restrictBox]
  simp only [smul_eq_mul, smul_sub]
  rw [smul_comm (Bezier.patch P.weight _ _), ← mul_smul, ← mul_smul, mul_comm (b - a), mul_smul]

/-- Homogeneous second numerator tangent scaling under affine box restriction. -/
theorem vField_restrictBox {p q d : ℕ} (P : RationalBezierPatch (p + 1) (q + 1) d)
    (a b c d_end ξ η : ℝ) : (P.restrictBox a b c d_end).vField ξ η =
      (d_end - c) • P.vField ((1 - ξ) * a + ξ * b) ((1 - η) * c + η * d_end) := by
  rw [vField_apply, vField_apply, denom_apply, denom_apply, num_apply, num_apply,
    restrictBox_weight, restrictBox_homogCtrl, Bezier.patch_restrictBox,
    Bezier.patch_restrictBox, patch_diffCtrlSnd_restrictBox, patch_diffCtrlSnd_restrictBox]
  simp only [smul_eq_mul, smul_sub]
  rw [smul_comm (Bezier.patch P.weight _ _), ← mul_smul, ← mul_smul, mul_comm (d_end - c),
    mul_smul]

/-- Quartic scaling of the Gram determinant numerator patch under affine box restriction. -/
theorem patch_gramNumerator_restrictBox {p q d : ℕ}
    (P : RationalBezierPatch (p + 1) (q + 1) d) (a b c d_end ξ η : ℝ) :
    Bezier.patch (P.restrictBox a b c d_end).gramNumerator ξ η = ((b - a) ^ 2 * (d_end - c) ^ 2) *
      Bezier.patch P.gramNumerator ((1 - ξ) * a + ξ * b) ((1 - η) * c + η * d_end) := by
  rw [patch_gramNumerator_eq, patch_gramNumerator_eq, uField_restrictBox, vField_restrictBox]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring

/-- Control-net identity for the Gram determinant numerator under affine box restriction. -/
theorem gramNumerator_restrictBox_eq {p q d : ℕ}
    (P : RationalBezierPatch (p + 1) (q + 1) d) (a b c d_end : ℝ) :
    (P.restrictBox a b c d_end).gramNumerator =
      ((b - a) ^ 2 * (d_end - c) ^ 2) • Bezier.restrictBox P.gramNumerator a b c d_end := by
  refine Bezier.patch_eqOn_Icc_iff.mp fun ⟨ξ, η⟩ _ ↦ ?_
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
    patch_gramNumerator_restrictBox, Bezier.patch_smul, Bezier.patch_restrictBox, smul_eq_mul]

/-- Homogeneous dyadic subpatch at subdivision level $\ell$ and cell index $(\alpha_1, \alpha_2)$.
-/
noncomputable def dyadicSubpatch {p q d : ℕ} (P : RationalBezierPatch p q d)
    (ℓ α₁ α₂ : ℕ) : RationalBezierPatch p q d :=
  P.restrictBox (Bezier.dyadicLeft ℓ α₁) (Bezier.dyadicRight ℓ α₁)
    (Bezier.dyadicLeft ℓ α₂) (Bezier.dyadicRight ℓ α₂)

/-- Definitional unfolding of `RationalBezierPatch.dyadicSubpatch`. -/
theorem dyadicSubpatch_def {p q d : ℕ} (P : RationalBezierPatch p q d) (ℓ α₁ α₂ : ℕ) :
    P.dyadicSubpatch ℓ α₁ α₂ = P.restrictBox (Bezier.dyadicLeft ℓ α₁)
      (Bezier.dyadicRight ℓ α₁) (Bezier.dyadicLeft ℓ α₂) (Bezier.dyadicRight ℓ α₂) := rfl

@[simp, grind =]
theorem dyadicSubpatch_homogCtrl {p q d : ℕ} (P : RationalBezierPatch p q d) (ℓ α₁ α₂ : ℕ) :
    (P.dyadicSubpatch ℓ α₁ α₂).homogCtrl = Bezier.dyadicPatch P.homogCtrl ℓ α₁ α₂ := by
  rw [dyadicSubpatch_def, restrictBox_homogCtrl, Bezier.dyadicPatch_def]

@[simp, grind =]
theorem dyadicSubpatch_weight {p q d : ℕ} (P : RationalBezierPatch p q d) (ℓ α₁ α₂ : ℕ) :
    (P.dyadicSubpatch ℓ α₁ α₂).weight = Bezier.dyadicPatch P.weight ℓ α₁ α₂ := by
  rw [dyadicSubpatch_def, restrictBox_weight, Bezier.dyadicPatch_def]

/-- Reparametrization of `denom` on a dyadic subpatch. -/
theorem denom_dyadicSubpatch {p q d : ℕ} (P : RationalBezierPatch p q d)
    (ℓ α₁ α₂ : ℕ) (ξ η : ℝ) : (P.dyadicSubpatch ℓ α₁ α₂).denom ξ η =
      P.denom ((1 - ξ) * Bezier.dyadicLeft ℓ α₁ + ξ * Bezier.dyadicRight ℓ α₁)
        ((1 - η) * Bezier.dyadicLeft ℓ α₂ + η * Bezier.dyadicRight ℓ α₂) := by
  rw [dyadicSubpatch_def, denom_apply, restrictBox_weight, Bezier.patch_restrictBox, denom_apply]

/-- Reparametrization of `eval` on a dyadic subpatch. -/
theorem eval_dyadicSubpatch {p q d : ℕ} (P : RationalBezierPatch p q d)
    (ℓ α₁ α₂ : ℕ) (ξ η : ℝ) : (P.dyadicSubpatch ℓ α₁ α₂).eval ξ η =
      P.eval ((1 - ξ) * Bezier.dyadicLeft ℓ α₁ + ξ * Bezier.dyadicRight ℓ α₁)
        ((1 - η) * Bezier.dyadicLeft ℓ α₂ + η * Bezier.dyadicRight ℓ α₂) := by
  rw [dyadicSubpatch_def, eval_restrictBox]

/-- Base-level dyadic subpatch identity $P^{0,(0,0)} = P$. -/
theorem dyadicSubpatch_zero {p q d : ℕ} (P : RationalBezierPatch p q d) :
    P.dyadicSubpatch 0 0 0 = P := by
  ext r s i <;> [rw [dyadicSubpatch_homogCtrl, Bezier.dyadicPatch_zero];
    rw [dyadicSubpatch_weight, Bezier.dyadicPatch_zero]]

/-- Quadtree midpoint refinement compatibility for homogeneous rational dyadic subpatches. -/
theorem dyadicSubpatch_quadtree_step {p q d : ℕ} (P : RationalBezierPatch p q d)
    (ℓ α₁ α₂ : ℕ) (δ₁ δ₂ : Bool) :
    (P.dyadicSubpatch ℓ α₁ α₂).restrictBox (if δ₁ then 1 / 2 else 0) (if δ₁ then 1 else 1 / 2)
        (if δ₂ then 1 / 2 else 0) (if δ₂ then 1 else 1 / 2) =
      P.dyadicSubpatch (ℓ + 1) (2 * α₁ + if δ₁ then 1 else 0)
        (2 * α₂ + if δ₂ then 1 else 0) := by
  ext r s i <;> [rw [restrictBox_homogCtrl, dyadicSubpatch_homogCtrl, dyadicSubpatch_homogCtrl,
      Bezier.dyadicPatch_quadtree_step];
    rw [restrictBox_weight, dyadicSubpatch_weight, dyadicSubpatch_weight,
      Bezier.dyadicPatch_quadtree_step]]

private lemma zpow_neg_succ_eq (m : ℕ) :
    (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(m : ℤ)) * (1 / 2) := by
  have hexp : (-((m + 1 : ℕ) : ℤ)) = -(m : ℤ) + (-1 : ℤ) := by omega
  rw [hexp, zpow_add₀ (by norm_num)]; norm_num

private lemma two_pow_mul_zpow_neg_succ (m : ℕ) :
    ((2 ^ m : ℕ) : ℝ) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = 1 / 2 := by
  rw [zpow_neg_succ_eq, show ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℤ) by norm_cast,
    ← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul]

private lemma half_box_dyadicLeft (m β : ℕ) (δ : Bool) :
    (1 - Bezier.dyadicLeft m β) * (if δ then (1 : ℝ) / 2 else 0) +
        Bezier.dyadicLeft m β * (if δ then (1 : ℝ) else 1 / 2) =
      Bezier.dyadicLeft (m + 1) ((if δ then 2 ^ m else 0) + β) := by
  rw [Bezier.dyadicLeft_apply, Bezier.dyadicLeft_apply]; cases δ
  · change (1 - (β : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) * 0 + (β : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (1 / 2) =
      ((0 + β : ℕ) : ℝ) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))
    rw [zero_add, zpow_neg_succ_eq]; ring
  · change (1 - (β : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) * (1 / 2) +
      (β : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * 1 =
      ((2 ^ m + β : ℕ) : ℝ) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))
    rw [Nat.cast_add, add_mul, two_pow_mul_zpow_neg_succ, zpow_neg_succ_eq]; ring

private lemma half_box_dyadicRight (m β : ℕ) (δ : Bool) :
    (1 - Bezier.dyadicRight m β) * (if δ then (1 : ℝ) / 2 else 0) +
        Bezier.dyadicRight m β * (if δ then (1 : ℝ) else 1 / 2) =
      Bezier.dyadicRight (m + 1) ((if δ then 2 ^ m else 0) + β) := by
  rw [Bezier.dyadicRight_apply, Bezier.dyadicRight_apply]; cases δ
  · change (1 - ((β + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) * 0 +
      ((β + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * (1 / 2) =
      ((0 + β + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))
    rw [zero_add, zpow_neg_succ_eq]; ring
  · change (1 - ((β + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) * (1 / 2) +
      ((β + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) * 1 =
      ((2 ^ m + β + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))
    have hsplit : ((2 ^ m + β + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) =
        ((2 ^ m : ℕ) : ℝ) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) +
          ((β + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [hsplit, two_pow_mul_zpow_neg_succ, zpow_neg_succ_eq]; ring

/-- Composing an initial half-box restriction with a level-$m$ dyadic restriction yields a
level-$(m + 1)$ dyadic subpatch. -/
theorem restrictBox_half_dyadicSubpatch {p q d : ℕ} (P : RationalBezierPatch p q d)
    (m β₁ β₂ : ℕ) (δ₁ δ₂ : Bool) :
    (P.restrictBox (if δ₁ then 1 / 2 else 0) (if δ₁ then 1 else 1 / 2)
        (if δ₂ then 1 / 2 else 0) (if δ₂ then 1 else 1 / 2)).dyadicSubpatch m β₁ β₂ =
      P.dyadicSubpatch (m + 1) ((if δ₁ then 2 ^ m else 0) + β₁)
        ((if δ₂ then 2 ^ m else 0) + β₂) := by
  ext r s i <;> [rw [dyadicSubpatch_homogCtrl, dyadicSubpatch_homogCtrl, Bezier.dyadicPatch_def,
      Bezier.dyadicPatch_def, restrictBox_homogCtrl, Bezier.restrictBox_restrictBox,
      half_box_dyadicLeft, half_box_dyadicRight, half_box_dyadicLeft, half_box_dyadicRight];
    rw [dyadicSubpatch_weight, dyadicSubpatch_weight, Bezier.dyadicPatch_def,
      Bezier.dyadicPatch_def, restrictBox_weight, Bezier.restrictBox_restrictBox,
      half_box_dyadicLeft, half_box_dyadicRight, half_box_dyadicLeft, half_box_dyadicRight]]

/-- Dyadic homogeneous subdivision scaling identity for `gramNumerator`. -/
theorem gramNumerator_dyadicSubpatch {p q d : ℕ}
    (P : RationalBezierPatch (p + 1) (q + 1) d) (ℓ α₁ α₂ : ℕ) :
    (P.dyadicSubpatch ℓ α₁ α₂).gramNumerator =
      ((2 : ℝ) ^ (-(4 * (ℓ : ℤ)))) • Bezier.dyadicPatch P.gramNumerator ℓ α₁ α₂ := by
  rw [dyadicSubpatch_def, gramNumerator_restrictBox_eq, Bezier.dyadicRight_sub_dyadicLeft,
    Bezier.dyadicRight_sub_dyadicLeft, ← Bezier.dyadicPatch_def]
  have hpow : ∀ x : ℝ, x ^ 2 * x ^ 2 = x ^ (4 : ℕ) := fun x ↦ by ring
  rw [hpow, ← zpow_natCast, ← zpow_mul]; congr 2; omega

end RationalBezierPatch
end SubdivisionScaling

/-! ### 2. Asymptotic Sign Consistency Under Subdivision (Section 3.5) -/

section SignConsistency
namespace RationalBezierPatch

/-- Quantitative lower-bound propagation for `gramNumerator` under homogeneous dyadic subdivision.
-/
theorem subdivision_sign_consistency_ge_half {p q d : ℕ}
    (P : RationalBezierPatch (p + 1) (q + 1) d) {ρ : ℝ} (hρ : 0 < ρ)
    (hN : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
      ρ ≤ Bezier.patch P.gramNumerator ξ η) :
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ α₁ < 2 ^ ℓ, ∀ α₂ < 2 ^ ℓ, ∀ r s,
      ρ / 2 ≤ Bezier.dyadicPatch P.gramNumerator ℓ α₁ α₂ r s ∧
        0 < Bezier.dyadicPatch P.gramNumerator ℓ α₁ α₂ r s ∧
        0 < (P.dyadicSubpatch ℓ α₁ α₂).gramNumerator r s := by
  obtain ⟨ℓ₀, hℓ₀⟩ := Bezier.dyadicPatch_ge_half_of_pos P.gramNumerator hρ hN
  refine ⟨ℓ₀, fun ℓ hℓ α₁ hα₁ α₂ hα₂ r s ↦ ?_⟩
  have hhalf := hℓ₀ ℓ hℓ α₁ hα₁ α₂ hα₂ r s; have hpos := lt_of_lt_of_le (half_pos hρ) hhalf
  refine ⟨hhalf, hpos, ?_⟩
  rw [gramNumerator_dyadicSubpatch, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  exact mul_pos (zpow_pos (by norm_num) _) hpos

/-- Strict positivity of `P.denom` and `Bezier.patch P.gramNumerator` on $[0, 1]^2$ implies
regularity (`IsRegularAt P.evalVec`) throughout $[0, 1]^2$. -/
theorem isRegularAt_on_Icc_of_gramNumerator_pos {p q d : ℕ}
    (P : RationalBezierPatch (p + 1) (q + 1) d)
    (hW : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1, 0 < P.denom ξ η)
    (hN : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
      0 < Bezier.patch P.gramNumerator ξ η)
    {ξ η : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    IsRegularAt P.evalVec !₂[ξ, η] := by
  have hWpos := hW ξ hξ η hη
  have hdiff := (P.contDiffAt_evalVec hWpos.ne').differentiableAt (by simp)
  have hdet : 0 < (gramMatrix P.evalVec !₂[ξ, η]).det := by
    rw [det_gramMatrix_evalVec_eq_bernstein P hWpos.ne']
    exact mul_pos (div_pos one_pos (pow_pos hWpos 8)) (hN ξ hξ η hη)
  exact (isRegularAt_iff_det_gramMatrix_pos hdiff).mpr hdet

private lemma dyadic_affine_mem_Icc {ℓ α : ℕ} (hα : α < 2 ^ ℓ) {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - ξ) * Bezier.dyadicLeft ℓ α + ξ * Bezier.dyadicRight ℓ α ∈ Set.Icc (0 : ℝ) 1 := by
  have hsub := Bezier.dyadicInterval_subset_Icc hα; rw [Bezier.dyadicInterval_apply] at hsub
  have hle : Bezier.dyadicLeft ℓ α ≤ Bezier.dyadicRight ℓ α := by
    have hdiff := Bezier.dyadicRight_sub_dyadicLeft ℓ α
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := zpow_nonneg (by norm_num) _; linarith
  have ha := hsub ⟨le_rfl, hle⟩; have hb := hsub ⟨hle, le_rfl⟩
  have h1 : 0 ≤ 1 - ξ := sub_nonneg.mpr hξ.2
  exact ⟨by nlinarith [ha.1, hb.1, hξ.1], by nlinarith [ha.2, hb.2, hξ.1, h1]⟩

/-- Theorem `\ref{thm:subdivision_sign_consistency}`: under positive denominator and uniform
positivity of `Bezier.patch P.gramNumerator` on $[0, 1]^2$, `P.evalVec` is regular on $[0, 1]^2$
and from some level $\ell_0$ onward every dyadic subpatch has strictly positive Gram numerator
coefficients, positive denominator, and regular evaluation on $[0, 1]^2$. -/
theorem subdivision_sign_consistency {p q d : ℕ} (P : RationalBezierPatch (p + 1) (q + 1) d)
    (hW : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1, 0 < P.denom ξ η) {ρ : ℝ} (hρ : 0 < ρ)
    (hN : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
      ρ ≤ Bezier.patch P.gramNumerator ξ η) :
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1, IsRegularAt P.evalVec !₂[ξ, η]) ∧
      ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ α₁ < 2 ^ ℓ, ∀ α₂ < 2 ^ ℓ,
        (∀ r s, 0 < Bezier.dyadicPatch P.gramNumerator ℓ α₁ α₂ r s ∧
          0 < (P.dyadicSubpatch ℓ α₁ α₂).gramNumerator r s) ∧
        (∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
          0 < (P.dyadicSubpatch ℓ α₁ α₂).denom ξ η ∧
            IsRegularAt (P.dyadicSubpatch ℓ α₁ α₂).evalVec !₂[ξ, η]) := by
  have hN_pos : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
      0 < Bezier.patch P.gramNumerator ξ η :=
    fun ξ hξ η hη ↦ lt_of_lt_of_le hρ (hN ξ hξ η hη)
  refine ⟨fun ξ hξ η hη ↦ P.isRegularAt_on_Icc_of_gramNumerator_pos hW hN_pos hξ hη, ?_⟩
  obtain ⟨ℓ₀, hℓ₀⟩ := P.subdivision_sign_consistency_ge_half hρ hN
  refine ⟨ℓ₀, fun ℓ hℓ α₁ hα₁ α₂ hα₂ ↦ ⟨fun r s ↦
    ⟨(hℓ₀ ℓ hℓ α₁ hα₁ α₂ hα₂ r s).2.1, (hℓ₀ ℓ hℓ α₁ hα₁ α₂ hα₂ r s).2.2⟩, fun ξ hξ η hη ↦ ?_⟩⟩
  have hWsub : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < (P.dyadicSubpatch ℓ α₁ α₂).denom s t := fun s hs t ht ↦ by
    rw [denom_dyadicSubpatch]
    exact hW _ (dyadic_affine_mem_Icc hα₁ hs) _ (dyadic_affine_mem_Icc hα₂ ht)
  have hNsub : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < Bezier.patch (P.dyadicSubpatch ℓ α₁ α₂).gramNumerator s t := fun s hs t ht ↦ by
    rw [dyadicSubpatch_def, patch_gramNumerator_restrictBox,
      Bezier.dyadicRight_sub_dyadicLeft, Bezier.dyadicRight_sub_dyadicLeft]
    have hz : (0 : ℝ) < (2 : ℝ) ^ (-(ℓ : ℤ)) := zpow_pos (by norm_num) _
    exact mul_pos (mul_pos (sq_pos_of_pos hz) (sq_pos_of_pos hz))
      (hN_pos _ (dyadic_affine_mem_Icc hα₁ hs) _ (dyadic_affine_mem_Icc hα₂ ht))
  exact ⟨hWsub ξ hξ η hη,
    (P.dyadicSubpatch ℓ α₁ α₂).isRegularAt_on_Icc_of_gramNumerator_pos hWsub hNsub hξ hη⟩

/-- Compactness consequence: strict positivity `0 < Bezier.patch P.gramNumerator ξ η` on
$[0, 1]^2$ yields a level $\ell_0$ from which all dyadic subpatch Gram coefficients are positive.
-/
theorem exists_level_gramNumerator_pos_of_pos {p q d : ℕ}
    (P : RationalBezierPatch (p + 1) (q + 1) d)
    (hPos : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
      0 < Bezier.patch P.gramNumerator ξ η) :
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ α₁ < 2 ^ ℓ, ∀ α₂ < 2 ^ ℓ,
      ∀ r s, 0 < (P.dyadicSubpatch ℓ α₁ α₂).gramNumerator r s := by
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  obtain ⟨pt, hpt_mem, hpt_min⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (⟨(0, 0), Set.mk_mem_prod ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩⟩ : K.Nonempty)
    (Bezier.continuous_patch P.gramNumerator).continuousOn
  rcases Set.mem_prod.mp hpt_mem with ⟨hp1, hp2⟩
  obtain ⟨ℓ₀, hℓ₀⟩ := P.subdivision_sign_consistency_ge_half (hPos pt.1 hp1 pt.2 hp2)
    (fun ξ hξ η hη ↦ hpt_min (Set.mk_mem_prod hξ hη))
  exact ⟨ℓ₀, fun ℓ hℓ α₁ hα₁ α₂ hα₂ r s ↦ (hℓ₀ ℓ hℓ α₁ hα₁ α₂ hα₂ r s).2.2⟩

end RationalBezierPatch
end SignConsistency

/-! ### 3. Algorithm 1 and Finite Certification (Sections 3.5–3.6) -/

section AlgorithmOne

/-- Necessary corner sign-consistency predicate: all four corner coefficients are nonnegative
(repaired form of the Algorithm 1 corner check per `README.md#formalization-notes`). -/
def hasCornerNonneg {m n : ℕ} (D : Fin (m + 2) → Fin (n + 2) → ℝ) : Prop :=
  0 ≤ D 0 0 ∧ 0 ≤ D (Fin.last (m + 1)) 0 ∧
    0 ≤ D 0 (Fin.last (n + 1)) ∧ 0 ≤ D (Fin.last (m + 1)) (Fin.last (n + 1))

/-- Definitional unfolding of `Papers.arxiv_2608_09838.hasCornerNonneg`. -/
theorem hasCornerNonneg_def {m n : ℕ} (D : Fin (m + 2) → Fin (n + 2) → ℝ) :
    hasCornerNonneg D = (0 ≤ D 0 0 ∧ 0 ≤ D (Fin.last (m + 1)) 0 ∧
      0 ≤ D 0 (Fin.last (n + 1)) ∧ 0 ≤ D (Fin.last (m + 1)) (Fin.last (n + 1))) := rfl

@[simp, grind =]
theorem hasCornerNonneg_iff {m n : ℕ} (D : Fin (m + 2) → Fin (n + 2) → ℝ) :
    hasCornerNonneg D ↔ 0 ≤ D 0 0 ∧ 0 ≤ D (Fin.last (m + 1)) 0 ∧
      0 ≤ D 0 (Fin.last (n + 1)) ∧ 0 ≤ D (Fin.last (m + 1)) (Fin.last (n + 1)) := Iff.rfl

/-- Every rational Bézier patch satisfies `hasCornerNonneg P.gramNumerator` unconditionally. -/
theorem hasCornerNonneg_gramNumerator {p q d : ℕ}
    (P : RationalBezierPatch (p + 1) (q + 1) d) : hasCornerNonneg P.gramNumerator :=
  P.gramNumerator_corners_nonneg

/-- Sufficient positivity predicate: all entries are nonnegative and at least one is positive. -/
def hasSufficientPos {m n : ℕ} (D : Fin (m + 2) → Fin (n + 2) → ℝ) : Prop :=
  (∀ r s, 0 ≤ D r s) ∧ ∃ r s, 0 < D r s

/-- Definitional unfolding of `Papers.arxiv_2608_09838.hasSufficientPos`. -/
theorem hasSufficientPos_def {m n : ℕ} (D : Fin (m + 2) → Fin (n + 2) → ℝ) :
    hasSufficientPos D = ((∀ r s, 0 ≤ D r s) ∧ ∃ r s, 0 < D r s) := rfl

@[simp, grind =]
theorem hasSufficientPos_iff {m n : ℕ} (D : Fin (m + 2) → Fin (n + 2) → ℝ) :
    hasSufficientPos D ↔ (∀ r s, 0 ≤ D r s) ∧ ∃ r s, 0 < D r s := Iff.rfl

/-- Tensor-product midpoint subdivision of a `SubpatchBox` into its four child subpatches. -/
noncomputable def subdividePatchBox {p q d : ℕ} (b : SubpatchBox p q d) :
    List (SubpatchBox p q d) :=
  [ ⟨b.level + 1, 2 * b.colIdx, 2 * b.rowIdx, b.patch.restrictBox 0 (1 / 2) 0 (1 / 2)⟩,
    ⟨b.level + 1, 2 * b.colIdx + 1, 2 * b.rowIdx, b.patch.restrictBox (1 / 2) 1 0 (1 / 2)⟩,
    ⟨b.level + 1, 2 * b.colIdx, 2 * b.rowIdx + 1, b.patch.restrictBox 0 (1 / 2) (1 / 2) 1⟩,
    ⟨b.level + 1, 2 * b.colIdx + 1, 2 * b.rowIdx + 1, b.patch.restrictBox (1 / 2) 1 (1 / 2) 1⟩ ]

/-- Definitional unfolding of `Papers.arxiv_2608_09838.subdividePatchBox`. -/
theorem subdividePatchBox_def {p q d : ℕ} (b : SubpatchBox p q d) : subdividePatchBox b =
    [ ⟨b.level + 1, 2 * b.colIdx, 2 * b.rowIdx, b.patch.restrictBox 0 (1 / 2) 0 (1 / 2)⟩,
      ⟨b.level + 1, 2 * b.colIdx + 1, 2 * b.rowIdx, b.patch.restrictBox (1 / 2) 1 0 (1 / 2)⟩,
      ⟨b.level + 1, 2 * b.colIdx, 2 * b.rowIdx + 1, b.patch.restrictBox 0 (1 / 2) (1 / 2) 1⟩,
      ⟨b.level + 1, 2 * b.colIdx + 1, 2 * b.rowIdx + 1,
        b.patch.restrictBox (1 / 2) 1 (1 / 2) 1⟩ ] := rfl

/-- Sigma-packaged quadtree subdivision of a `SubpatchBox` node. -/
noncomputable def subdivideSubpatchNode {d : ℕ} (node : Σ p q : ℕ, SubpatchBox p q d) :
    List (Σ p q : ℕ, SubpatchBox p q d) :=
  (subdividePatchBox node.2.2).map fun b ↦ ⟨node.1, node.2.1, b⟩

/-- Definitional unfolding of `Papers.arxiv_2608_09838.subdivideSubpatchNode`. -/
theorem subdivideSubpatchNode_def {d : ℕ} (node : Σ p q : ℕ, SubpatchBox p q d) :
    subdivideSubpatchNode node = (subdividePatchBox node.2.2).map fun b ↦ ⟨node.1, node.2.1, b⟩ :=
  rfl

/-- Worklist execution loop of Algorithm 1 with depth `fuel`. -/
noncomputable def checkPatchWorklist {d : ℕ} (fuel : ℕ)
    (worklist : List (Σ p q : ℕ, SubpatchBox p q d)) : BijectivityStatus :=
  @ite _ (∃ node ∈ worklist, ¬ hasCornerNonneg node.2.2.patch.gramNumerator)
    (Classical.propDecidable _) .invalid
    (let unresolved := worklist.filter fun node ↦
       @decide (¬ hasSufficientPos node.2.2.patch.gramNumerator) (Classical.propDecidable _)
     if unresolved.isEmpty then .valid
     else match fuel with
       | 0 => .undetermined
       | fuel' + 1 => checkPatchWorklist fuel' (unresolved.flatMap subdivideSubpatchNode))

/-- Definitional evaluation of `Papers.arxiv_2608_09838.checkPatchWorklist`. -/
theorem checkPatchWorklist_apply {d : ℕ} (fuel : ℕ)
    (worklist : List (Σ p q : ℕ, SubpatchBox p q d)) : checkPatchWorklist fuel worklist =
      @ite _ (∃ node ∈ worklist, ¬ hasCornerNonneg node.2.2.patch.gramNumerator)
        (Classical.propDecidable _) .invalid
        (let unresolved := worklist.filter fun node ↦
           @decide (¬ hasSufficientPos node.2.2.patch.gramNumerator) (Classical.propDecidable _)
         if unresolved.isEmpty then .valid
         else match fuel with
           | 0 => .undetermined
           | fuel' + 1 => checkPatchWorklist fuel' (unresolved.flatMap subdivideSubpatchNode)) := by
  cases fuel <;> rfl

/-- Hierarchical bijectivity checker (Algorithm 1) initialized at level `0` up to depth `kMax`. -/
noncomputable def checkTSplinePatches {d : ℕ}
    (init : List (Σ p q : ℕ, RationalBezierPatch (p + 1) (q + 1) d)) (kMax : ℕ) :
    BijectivityStatus :=
  checkPatchWorklist kMax (init.map fun node ↦ ⟨node.1, node.2.1, ⟨0, 0, 0, node.2.2⟩⟩)

/-- Definitional unfolding of `Papers.arxiv_2608_09838.checkTSplinePatches`. -/
theorem checkTSplinePatches_def {d : ℕ}
    (init : List (Σ p q : ℕ, RationalBezierPatch (p + 1) (q + 1) d)) (kMax : ℕ) :
    checkTSplinePatches init kMax =
      checkPatchWorklist kMax (init.map fun node ↦ ⟨node.1, node.2.1, ⟨0, 0, 0, node.2.2⟩⟩) := rfl

private lemma checkPatchWorklist_ne_invalid {d : ℕ} :
    ∀ (fuel : ℕ) (worklist : List (Σ p q : ℕ, SubpatchBox p q d)),
      checkPatchWorklist fuel worklist ≠ .invalid
  | fuel, worklist => by
    rw [checkPatchWorklist_apply]
    have hno : ¬ ∃ node ∈ worklist, ¬ hasCornerNonneg node.2.2.patch.gramNumerator :=
      fun ⟨node, _, hbad⟩ ↦ hbad (hasCornerNonneg_gramNumerator node.2.2.patch)
    rw [ite_eq_right hno]
    dsimp only
    split_ifs
    · simp
    · cases fuel with
      | zero => simp
      | succ fuel' => exact checkPatchWorklist_ne_invalid fuel' _

/-- In exact real arithmetic, `checkTSplinePatches` never returns `.invalid` because every
rational Bézier patch satisfies `hasCornerNonneg P.gramNumerator` unconditionally. -/
theorem checkTSplinePatches_ne_invalid {d : ℕ}
    (init : List (Σ p q : ℕ, RationalBezierPatch (p + 1) (q + 1) d)) (kMax : ℕ) :
    checkTSplinePatches init kMax ≠ .invalid :=
  checkPatchWorklist_ne_invalid kMax _

private lemma dyadicInterval_quadtree_union (ℓ α : ℕ) :
    Bezier.dyadicInterval (ℓ + 1) (2 * α) ∪ Bezier.dyadicInterval (ℓ + 1) (2 * α + 1) =
      Bezier.dyadicInterval ℓ α := by
  ext x; simp only [Set.mem_union, Bezier.dyadicInterval_apply, Set.mem_Icc,
    Bezier.dyadicLeft_apply, Bezier.dyadicRight_apply]
  rw [RationalBezierPatch.zpow_neg_succ_eq]; push_cast
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  · by_cases hmid : x ≤ (2 * (α : ℝ) + 1) * ((2 : ℝ) ^ (-(ℓ : ℤ)) * (1 / 2))
    · exact Or.inl ⟨by linarith, hmid⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

private lemma dyadicCell_subdividePatchBox_union {p q d : ℕ} (b : SubpatchBox p q d) :
    (⋃ c ∈ subdividePatchBox b, Bezier.dyadicCell c.level c.colIdx c.rowIdx) =
      Bezier.dyadicCell b.level b.colIdx b.rowIdx := by
  rw [subdividePatchBox_def]; ext ⟨ξ, η⟩
  simp only [Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false,
    Bezier.dyadicCell_apply, Set.mem_prod]
  rw [← dyadicInterval_quadtree_union b.level b.colIdx,
    ← dyadicInterval_quadtree_union b.level b.rowIdx, Set.mem_union, Set.mem_union]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl | rfl | rfl | rfl, h1, h2⟩ <;>
      [exact ⟨Or.inl h1, Or.inl h2⟩; exact ⟨Or.inr h1, Or.inl h2⟩;
       exact ⟨Or.inl h1, Or.inr h2⟩; exact ⟨Or.inr h1, Or.inr h2⟩]
  · rintro ⟨h1 | h1, h2 | h2⟩ <;>
      [exact ⟨_, Or.inl rfl, h1, h2⟩; exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), h1, h2⟩;
       exact ⟨_, Or.inr (Or.inl rfl), h1, h2⟩; exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), h1, h2⟩]

private def IsDyadicSubpatchOf {p q d : ℕ} (P₀ : RationalBezierPatch (p + 1) (q + 1) d)
    (b : SubpatchBox p q d) : Prop :=
  b.colIdx < 2 ^ b.level ∧ b.rowIdx < 2 ^ b.level ∧
    b.patch = P₀.dyadicSubpatch b.level b.colIdx b.rowIdx

private lemma isDyadicSubpatchOf_subdivide {p q d : ℕ}
    {P₀ : RationalBezierPatch (p + 1) (q + 1) d} {b : SubpatchBox p q d}
    (hb : IsDyadicSubpatchOf P₀ b) {c : SubpatchBox p q d} (hc : c ∈ subdividePatchBox b) :
    IsDyadicSubpatchOf P₀ c := by
  rcases hb with ⟨hcol, hrow, hpatch⟩
  rw [subdividePatchBox_def] at hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    refine ⟨by simp [pow_succ]; omega, by simp [pow_succ]; omega, ?_⟩ <;> rw [hpatch]
  · exact P₀.dyadicSubpatch_quadtree_step b.level b.colIdx b.rowIdx false false
  · exact P₀.dyadicSubpatch_quadtree_step b.level b.colIdx b.rowIdx true false
  · exact P₀.dyadicSubpatch_quadtree_step b.level b.colIdx b.rowIdx false true
  · exact P₀.dyadicSubpatch_quadtree_step b.level b.colIdx b.rowIdx true true

private lemma decide_not_ne_true_iff (P : Prop) :
    @decide (¬ P) (Classical.propDecidable _) ≠ true ↔ P := by classical simp

private lemma decide_not_eq_true_of_not {P : Prop} (h : ¬ P) :
    @decide (¬ P) (Classical.propDecidable _) = true := by classical simpa using h

private lemma checkPatchWorklist_valid_cover {d : ℕ} :
    ∀ (fuel : ℕ) (worklist : List (Σ p q : ℕ, SubpatchBox p q d)),
      checkPatchWorklist fuel worklist = .valid →
      ∀ node ∈ worklist, ∀ (P₀ : RationalBezierPatch (node.1 + 1) (node.2.1 + 1) d),
        IsDyadicSubpatchOf P₀ node.2.2 →
        ∃ cover : List (SubpatchBox node.1 node.2.1 d),
          (∀ b ∈ cover, IsDyadicSubpatchOf P₀ b ∧ hasSufficientPos b.patch.gramNumerator) ∧
          (⋃ b ∈ cover, Bezier.dyadicCell b.level b.colIdx b.rowIdx) =
            Bezier.dyadicCell node.2.2.level node.2.2.colIdx node.2.2.rowIdx := by
  intro fuel; induction fuel with
  | zero =>
    intro worklist hvalid node hmem P₀ hsub; rw [checkPatchWorklist_apply] at hvalid
    by_cases hneg : ∃ n ∈ worklist, ¬ hasCornerNonneg n.2.2.patch.gramNumerator
    · rw [ite_eq_left hneg] at hvalid; cases hvalid
    · rw [ite_eq_right hneg] at hvalid; dsimp only at hvalid
      by_cases hemp : (worklist.filter fun n ↦
          @decide (¬ hasSufficientPos n.2.2.patch.gramNumerator)
            (Classical.propDecidable _)).isEmpty = true
      · rw [List.isEmpty_iff, List.filter_eq_nil_iff] at hemp
        refine ⟨[node.2.2], fun b hb ↦ ?_, by simp⟩; rw [List.mem_singleton] at hb; subst hb
        exact ⟨hsub, (decide_not_ne_true_iff _).mp (hemp node hmem)⟩
      · rw [ite_eq_right hemp] at hvalid; cases hvalid
  | succ fuel' ih =>
    intro worklist hvalid node hmem P₀ hsub; rw [checkPatchWorklist_apply] at hvalid
    by_cases hneg : ∃ n ∈ worklist, ¬ hasCornerNonneg n.2.2.patch.gramNumerator
    · rw [ite_eq_left hneg] at hvalid; cases hvalid
    · rw [ite_eq_right hneg] at hvalid; dsimp only at hvalid
      by_cases hemp : (worklist.filter fun n ↦
          @decide (¬ hasSufficientPos n.2.2.patch.gramNumerator)
            (Classical.propDecidable _)).isEmpty = true
      · rw [List.isEmpty_iff, List.filter_eq_nil_iff] at hemp
        refine ⟨[node.2.2], fun b hb ↦ ?_, by simp⟩; rw [List.mem_singleton] at hb; subst hb
        exact ⟨hsub, (decide_not_ne_true_iff _).mp (hemp node hmem)⟩
      · rw [ite_eq_right hemp] at hvalid
        by_cases hsuff : hasSufficientPos node.2.2.patch.gramNumerator
        · refine ⟨[node.2.2], fun b hb ↦ ?_, by simp⟩
          rw [List.mem_singleton] at hb; subst hb; exact ⟨hsub, hsuff⟩
        · have hmem_unres : node ∈ worklist.filter (fun n ↦
              @decide (¬ hasSufficientPos n.2.2.patch.gramNumerator)
                (Classical.propDecidable _)) :=
            List.mem_filter.mpr ⟨hmem, decide_not_eq_true_of_not hsuff⟩
          have hchild : ∀ c ∈ subdividePatchBox node.2.2,
              ∃ cover : List (SubpatchBox node.1 node.2.1 d),
                (∀ b ∈ cover, IsDyadicSubpatchOf P₀ b ∧ hasSufficientPos b.patch.gramNumerator) ∧
                (⋃ b ∈ cover, Bezier.dyadicCell b.level b.colIdx b.rowIdx) =
                  Bezier.dyadicCell c.level c.colIdx c.rowIdx := fun c hc ↦
            ih _ hvalid ⟨node.1, node.2.1, c⟩
              (List.mem_flatMap.mpr ⟨node, hmem_unres, by
                rw [subdivideSubpatchNode_def]; exact List.mem_map.mpr ⟨c, hc, rfl⟩⟩)
              P₀ (isDyadicSubpatchOf_subdivide hsub hc)
          choose f hf using hchild
          refine ⟨(subdividePatchBox node.2.2).attach.flatMap (fun x ↦ f x.1 x.2),
            fun b hb ↦ ?_, ?_⟩
          · rcases List.mem_flatMap.mp hb with ⟨x, _, hbx⟩; exact (hf x.1 x.2).1 b hbx
          · ext pt; simp only [Set.mem_iUnion, List.mem_flatMap, List.mem_attach, true_and,
              Subtype.exists, exists_prop]
            refine ⟨fun ⟨b, ⟨c, hc, hbc⟩, hpt⟩ ↦ ?_, fun hpt ↦ ?_⟩
            · rw [← dyadicCell_subdividePatchBox_union node.2.2]
              exact Set.mem_iUnion₂.mpr ⟨c, hc, (hf c hc).2 ▸ Set.mem_iUnion₂.mpr ⟨b, hbc, hpt⟩⟩
            · rw [← dyadicCell_subdividePatchBox_union node.2.2] at hpt
              rcases Set.mem_iUnion₂.mp hpt with ⟨c, hc, hmemc⟩; rw [← (hf c hc).2] at hmemc
              rcases Set.mem_iUnion₂.mp hmemc with ⟨b, hbc, hptb⟩; exact ⟨b, ⟨c, hc, hbc⟩, hptb⟩

private lemma dyadic_open_pullback {ℓ α : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (Bezier.dyadicLeft ℓ α) (Bezier.dyadicRight ℓ α)) :
    let t : ℝ := (x - Bezier.dyadicLeft ℓ α) * (2 : ℝ) ^ (ℓ : ℤ)
    t ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 - t) * Bezier.dyadicLeft ℓ α + t * Bezier.dyadicRight ℓ α = x := by
  intro t; have h2pos : (0 : ℝ) < (2 : ℝ) ^ (ℓ : ℤ) := zpow_pos (by norm_num) _
  have hdiff := Bezier.dyadicRight_sub_dyadicLeft ℓ α
  have hinv : (2 : ℝ) ^ (-(ℓ : ℤ)) * (2 : ℝ) ^ (ℓ : ℤ) = 1 := by
    rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
  refine ⟨⟨mul_pos (sub_pos.mpr hx.1) h2pos, ?_⟩, ?_⟩
  · calc t < (Bezier.dyadicRight ℓ α - Bezier.dyadicLeft ℓ α) * (2 : ℝ) ^ (ℓ : ℤ) :=
        mul_lt_mul_of_pos_right (sub_lt_sub_right hx.2 _) h2pos
      _ = 1 := by rw [hdiff, hinv]
  · have hlin : (1 - t) * Bezier.dyadicLeft ℓ α + t * Bezier.dyadicRight ℓ α =
        Bezier.dyadicLeft ℓ α + t * (Bezier.dyadicRight ℓ α - Bezier.dyadicLeft ℓ α) := by ring
    rw [hlin, hdiff]; dsimp only [t]
    rw [mul_assoc, mul_comm ((2 : ℝ) ^ (ℓ : ℤ)), hinv, mul_one]; ring

/-- Soundness of Algorithm 1: if `checkTSplinePatches init kMax`
returns `.valid` and every initial patch has positive denominator on $[0, 1]^2$, then every initial
patch is covered by finitely many dyadic cells satisfying `hasSufficientPos` whose union is
$[0, 1]^2$, and `P.evalVec` is regular (`IsRegularAt`) and locally injective on the open interior
of every cell in the cover. -/
theorem checkTSplinePatches_valid_sound {d : ℕ}
    (init : List (Σ p q : ℕ, RationalBezierPatch (p + 1) (q + 1) d)) (kMax : ℕ)
    (hvalid : checkTSplinePatches init kMax = .valid)
    (hW : ∀ node ∈ init, ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
      0 < node.2.2.denom ξ η) :
    ∀ node ∈ init, ∃ cover : List (SubpatchBox node.1 node.2.1 d),
      (∀ b ∈ cover, b.colIdx < 2 ^ b.level ∧ b.rowIdx < 2 ^ b.level ∧
        b.patch = node.2.2.dyadicSubpatch b.level b.colIdx b.rowIdx ∧
        hasSufficientPos b.patch.gramNumerator) ∧
      (⋃ b ∈ cover, Bezier.dyadicCell b.level b.colIdx b.rowIdx) =
        Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
      ∀ b ∈ cover,
        ∀ ξ ∈ Set.Ioo (Bezier.dyadicLeft b.level b.colIdx)
          (Bezier.dyadicRight b.level b.colIdx),
        ∀ η ∈ Set.Ioo (Bezier.dyadicLeft b.level b.rowIdx)
          (Bezier.dyadicRight b.level b.rowIdx),
          IsRegularAt node.2.2.evalVec !₂[ξ, η] ∧
            ∃ U ∈ 𝓝 !₂[ξ, η], IsOpen U ∧ Set.InjOn node.2.2.evalVec U := by
  intro node hnode; rw [checkTSplinePatches_def] at hvalid
  obtain ⟨cover, hcov_sub, hcov_union⟩ := checkPatchWorklist_valid_cover kMax _ hvalid _
    (List.mem_map.mpr ⟨node, hnode, rfl⟩) node.2.2
    ⟨by norm_num, by norm_num, node.2.2.dyadicSubpatch_zero.symm⟩
  refine ⟨cover, fun b hb ↦ ?_, by rwa [Bezier.dyadicCell_zero] at hcov_union,
    fun b hb ξ hξ η hη ↦ ?_⟩
  · rcases hcov_sub b hb with ⟨⟨hc, hr, hp⟩, hsuff⟩; exact ⟨hc, hr, hp, hsuff⟩
  · rcases hcov_sub b hb with ⟨⟨hc, hr, hp⟩, hsuff⟩
    have hmem_cell : (ξ, η) ∈ Bezier.dyadicCell b.level b.colIdx b.rowIdx := by
      rw [Bezier.dyadicCell_apply, Bezier.dyadicInterval_apply, Bezier.dyadicInterval_apply]
      exact Set.mk_mem_prod (Set.Ioo_subset_Icc_self hξ) (Set.Ioo_subset_Icc_self hη)
    have hIcc := Set.mem_prod.mp (Bezier.dyadicCell_subset_Icc hc hr hmem_cell)
    have hWpos := hW node hnode ξ hIcc.1 η hIcc.2
    obtain ⟨hs_mem, hs_eq⟩ := dyadic_open_pullback hξ
    obtain ⟨ht_mem, ht_eq⟩ := dyadic_open_pullback hη
    have hsub_pos := Bezier.patch_pos hsuff.1 hsuff.2 hs_mem ht_mem
    have hP_pos : 0 < Bezier.patch node.2.2.gramNumerator ξ η := by
      rw [hp, RationalBezierPatch.dyadicSubpatch_def,
        RationalBezierPatch.patch_gramNumerator_restrictBox, hs_eq, ht_eq,
        Bezier.dyadicRight_sub_dyadicLeft, Bezier.dyadicRight_sub_dyadicLeft] at hsub_pos
      exact pos_of_mul_pos_right hsub_pos (mul_pos (sq_pos_of_pos (zpow_pos (by norm_num) _))
        (sq_pos_of_pos (zpow_pos (by norm_num) _))).le
    have hc1 : ContDiffAt ℝ 1 node.2.2.evalVec !₂[ξ, η] :=
      (node.2.2.contDiffAt_evalVec hWpos.ne').of_le le_top
    have hdet : 0 < (gramMatrix node.2.2.evalVec !₂[ξ, η]).det := by
      rw [RationalBezierPatch.det_gramMatrix_evalVec_eq_bernstein node.2.2 hWpos.ne']
      exact mul_pos (div_pos one_pos (pow_pos hWpos 8)) hP_pos
    have hreg := (isRegularAt_iff_det_gramMatrix_pos (hc1.differentiableAt one_ne_zero)).mpr hdet
    exact ⟨hreg, locallyInjectiveAt_of_contDiffAt_isRegularAt hc1 hreg⟩

private def AllSubpatchesSufficientPos (m : ℕ) {p q d : ℕ}
    (P : RationalBezierPatch (p + 1) (q + 1) d) : Prop :=
  ∀ α₁ < 2 ^ m, ∀ α₂ < 2 ^ m, hasSufficientPos (P.dyadicSubpatch m α₁ α₂).gramNumerator

private lemma allSubpatchesSufficientPos_zero {p q d : ℕ}
    {P : RationalBezierPatch (p + 1) (q + 1) d} :
    AllSubpatchesSufficientPos 0 P ↔ hasSufficientPos P.gramNumerator := by
  refine ⟨fun h ↦ ?_, fun h α₁ hα₁ α₂ hα₂ ↦ ?_⟩
  · have h0 := h 0 (by norm_num) 0 (by norm_num)
    rwa [RationalBezierPatch.dyadicSubpatch_zero] at h0
  · obtain rfl : α₁ = 0 := by omega
    obtain rfl : α₂ = 0 := by omega
    rw [RationalBezierPatch.dyadicSubpatch_zero]; exact h

private lemma allSubpatchesSufficientPos_subdivide {m p q d : ℕ}
    {b : SubpatchBox p q d} (hb : AllSubpatchesSufficientPos (m + 1) b.patch)
    {c : SubpatchBox p q d} (hc : c ∈ subdividePatchBox b) :
    AllSubpatchesSufficientPos m c.patch := by
  intro β₁ hβ₁ β₂ hβ₂; rw [subdividePatchBox_def] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · have hstep := b.patch.restrictBox_half_dyadicSubpatch m β₁ β₂ false false
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hstep
    rw [hstep]; exact hb β₁ (by rw [pow_succ]; omega) β₂ (by rw [pow_succ]; omega)
  · have hstep := b.patch.restrictBox_half_dyadicSubpatch m β₁ β₂ true false
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hstep
    rw [hstep]; exact hb (2 ^ m + β₁) (by rw [pow_succ]; omega) β₂ (by rw [pow_succ]; omega)
  · have hstep := b.patch.restrictBox_half_dyadicSubpatch m β₁ β₂ false true
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hstep
    rw [hstep]; exact hb β₁ (by rw [pow_succ]; omega) (2 ^ m + β₂) (by rw [pow_succ]; omega)
  · have hstep := b.patch.restrictBox_half_dyadicSubpatch m β₁ β₂ true true
    simp only [↓reduceIte] at hstep; rw [hstep]
    exact hb (2 ^ m + β₁) (by rw [pow_succ]; omega) (2 ^ m + β₂) (by rw [pow_succ]; omega)

private lemma checkPatchWorklist_eq_valid_of_allSufficient {d : ℕ} :
    ∀ (m fuel : ℕ) (worklist : List (Σ p q : ℕ, SubpatchBox p q d)),
      m ≤ fuel → (∀ node ∈ worklist, AllSubpatchesSufficientPos m node.2.2.patch) →
      checkPatchWorklist fuel worklist = .valid := by
  intro m; induction m with
  | zero =>
    intro fuel worklist _ hwork; rw [checkPatchWorklist_apply]
    have hno : ¬ ∃ node ∈ worklist, ¬ hasCornerNonneg node.2.2.patch.gramNumerator :=
      fun ⟨node, _, hbad⟩ ↦ hbad (hasCornerNonneg_gramNumerator node.2.2.patch)
    have hemp : (worklist.filter fun node ↦
        @decide (¬ hasSufficientPos node.2.2.patch.gramNumerator)
          (Classical.propDecidable _)).isEmpty = true := by
      rw [List.isEmpty_iff, List.filter_eq_nil_iff]; intro node hmem
      exact (decide_not_ne_true_iff _).mpr (allSubpatchesSufficientPos_zero.mp (hwork node hmem))
    rw [ite_eq_right hno]; dsimp only; rw [ite_eq_left hemp]
  | succ m' ih =>
    intro fuel worklist hle hwork
    cases fuel with
    | zero => omega
    | succ fuel' =>
      rw [checkPatchWorklist_apply]
      have hno : ¬ ∃ node ∈ worklist, ¬ hasCornerNonneg node.2.2.patch.gramNumerator :=
        fun ⟨node, _, hbad⟩ ↦ hbad (hasCornerNonneg_gramNumerator node.2.2.patch)
      rw [ite_eq_right hno]; dsimp only
      by_cases hemp : (worklist.filter fun node ↦
          @decide (¬ hasSufficientPos node.2.2.patch.gramNumerator)
            (Classical.propDecidable _)).isEmpty = true
      · rw [ite_eq_left hemp]
      · rw [ite_eq_right hemp]
        refine ih fuel' _ (by omega) fun child hchild ↦ ?_
        rcases List.mem_flatMap.mp hchild with ⟨parent, hpar_mem, hpar_sub⟩
        rw [subdivideSubpatchNode_def] at hpar_sub
        rcases List.mem_map.mp hpar_sub with ⟨c, hc, hceq⟩; rw [← hceq]
        exact allSubpatchesSufficientPos_subdivide (hwork parent (List.mem_filter.mp hpar_mem).1) hc

private lemma exists_uniform_level_gramNumerator_pos {d : ℕ} :
    ∀ (init : List (Σ p q : ℕ, RationalBezierPatch (p + 1) (q + 1) d)),
      (∀ node ∈ init, ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
        0 < Bezier.patch node.2.2.gramNumerator ξ η) →
      ∃ ℓ₀ : ℕ, ∀ node ∈ init, ∀ ℓ ≥ ℓ₀, ∀ α₁ < 2 ^ ℓ, ∀ α₂ < 2 ^ ℓ,
        ∀ r s, 0 < (node.2.2.dyadicSubpatch ℓ α₁ α₂).gramNumerator r s
  | [], _ => ⟨0, fun _ hmem ↦ by simp at hmem⟩
  | hd :: tl, hpos => by
    obtain ⟨ℓ₁, hℓ₁⟩ := hd.2.2.exists_level_gramNumerator_pos_of_pos
      (hpos hd (List.mem_cons_self ..))
    obtain ⟨ℓ₂, hℓ₂⟩ := exists_uniform_level_gramNumerator_pos tl
      (fun node hmem ↦ hpos node (List.mem_cons_of_mem hd hmem))
    refine ⟨max ℓ₁ ℓ₂, fun node hmem ℓ hℓ α₁ hα₁ α₂ hα₂ r s ↦ ?_⟩
    rcases List.mem_cons.mp hmem with rfl | hmem_tl
    · exact hℓ₁ ℓ (le_trans (le_max_left _ _) hℓ) α₁ hα₁ α₂ hα₂ r s
    · exact hℓ₂ node hmem_tl ℓ (le_trans (le_max_right _ _) hℓ) α₁ hα₁ α₂ hα₂ r s

/-- Finite termination and certification completeness of Algorithm 1 for strictly positive Gram
numerator patches. -/
theorem checkTSplinePatches_terminates_valid_of_pos {d : ℕ}
    (init : List (Σ p q : ℕ, RationalBezierPatch (p + 1) (q + 1) d))
    (hPos : ∀ node ∈ init, ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
      0 < Bezier.patch node.2.2.gramNumerator ξ η) :
    ∃ ℓ₀ : ℕ,
      (∀ node ∈ init, ∀ ℓ ≥ ℓ₀, ∀ α₁ < 2 ^ ℓ, ∀ α₂ < 2 ^ ℓ,
        hasSufficientPos (node.2.2.dyadicSubpatch ℓ α₁ α₂).gramNumerator) ∧
      ∀ kMax ≥ ℓ₀, checkTSplinePatches init kMax = .valid := by
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_uniform_level_gramNumerator_pos init hPos
  have hsuff : ∀ node ∈ init, ∀ ℓ ≥ ℓ₀, ∀ α₁ < 2 ^ ℓ, ∀ α₂ < 2 ^ ℓ,
      hasSufficientPos (node.2.2.dyadicSubpatch ℓ α₁ α₂).gramNumerator :=
    fun node hnode ℓ hℓ α₁ hα₁ α₂ hα₂ ↦
      ⟨fun r s ↦ (hℓ₀ node hnode ℓ hℓ α₁ hα₁ α₂ hα₂ r s).le,
        ⟨0, 0, hℓ₀ node hnode ℓ hℓ α₁ hα₁ α₂ hα₂ 0 0⟩⟩
  refine ⟨ℓ₀, hsuff, fun kMax hkMax ↦ ?_⟩; rw [checkTSplinePatches_def]
  refine checkPatchWorklist_eq_valid_of_allSufficient ℓ₀ kMax _ hkMax fun b hb ↦ ?_
  rcases List.mem_map.mp hb with ⟨node, hnode, rfl⟩; exact hsuff node hnode ℓ₀ le_rfl

/-- Cast an extracted rational Bézier patch of positive bi-degree `(degU, degV)` into
`Σ p q : ℕ, RationalBezierPatch (p + 1) (q + 1) d`. -/
noncomputable def TSplineElement.toPositiveDegPatch {d : ℕ} (S : RationalTSpline d)
    (e : TSplineElement S.numBasis d) (hu : 1 ≤ e.degU) (hv : 1 ≤ e.degV) :
    Σ p q : ℕ, RationalBezierPatch (p + 1) (q + 1) d :=
  ⟨e.degU - 1, e.degV - 1,
    { homogCtrl := fun r s ↦ (e.extractedPatch S).homogCtrl (r.cast (by omega)) (s.cast (by omega))
      weight := fun r s ↦ (e.extractedPatch S).weight (r.cast (by omega)) (s.cast (by omega)) }⟩

private lemma patch_cast_fin_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {m m' n n' : ℕ} (hm : m' + 1 = m + 1) (hn : n' + 1 = n + 1)
    (C : Fin (m + 1) → Fin (n + 1) → E) (ξ η : ℝ) :
    Bezier.patch (fun (r : Fin (m' + 1)) (s : Fin (n' + 1)) ↦
      C (r.cast hm) (s.cast hn)) ξ η = Bezier.patch C ξ η := by
  obtain rfl : m' = m := by omega
  obtain rfl : n' = n := by omega
  rfl

/-- Weight denominator preservation under `TSplineElement.toPositiveDegPatch`. -/
theorem TSplineElement.toPositiveDegPatch_denom {d : ℕ} (S : RationalTSpline d)
    (e : TSplineElement S.numBasis d) (hu : 1 ≤ e.degU) (hv : 1 ≤ e.degV) (ξ η : ℝ) :
    (e.toPositiveDegPatch S hu hv).2.2.denom ξ η = (e.extractedPatch S).denom ξ η := by
  dsimp only [TSplineElement.toPositiveDegPatch]
  rw [RationalBezierPatch.denom_apply, RationalBezierPatch.denom_apply]
  exact patch_cast_fin_eq (by omega) (by omega) (e.extractedPatch S).weight ξ η

/-- Evaluation preservation under `TSplineElement.toPositiveDegPatch`. -/
theorem TSplineElement.toPositiveDegPatch_eval {d : ℕ} (S : RationalTSpline d)
    (e : TSplineElement S.numBasis d) (hu : 1 ≤ e.degU) (hv : 1 ≤ e.degV) (ξ η : ℝ) :
    (e.toPositiveDegPatch S hu hv).2.2.eval ξ η = (e.extractedPatch S).eval ξ η := by
  rw [RationalBezierPatch.eval_apply, RationalBezierPatch.eval_apply,
    TSplineElement.toPositiveDegPatch_denom, RationalBezierPatch.num_apply,
    RationalBezierPatch.num_apply]
  congr 1; dsimp only [TSplineElement.toPositiveDegPatch]
  exact patch_cast_fin_eq (by omega) (by omega) (e.extractedPatch S).homogCtrl ξ η

/-- Extracted positive-degree rational Bézier patch worklist for a finite element list. -/
noncomputable def RationalTSpline.extractedPosPatches {d : ℕ} (S : RationalTSpline d)
    (elems : List (TSplineElement S.numBasis d)) :
    List (Σ p q : ℕ, RationalBezierPatch (p + 1) (q + 1) d) :=
  elems.filterMap fun e ↦
    if h : 1 ≤ e.degU ∧ 1 ≤ e.degV then some (e.toPositiveDegPatch S h.1 h.2) else none

private lemma mem_extractedPosPatches_iff {d : ℕ} (S : RationalTSpline d)
    (elems : List (TSplineElement S.numBasis d))
    (node : Σ p q : ℕ, RationalBezierPatch (p + 1) (q + 1) d) :
    node ∈ S.extractedPosPatches elems ↔
      ∃ e ∈ elems, ∃ (hu : 1 ≤ e.degU) (hv : 1 ≤ e.degV),
        node = e.toPositiveDegPatch S hu hv := by
  rw [RationalTSpline.extractedPosPatches, List.mem_filterMap]; constructor
  · rintro ⟨e, he, hsome⟩; split_ifs at hsome with hdeg
    · injection hsome with hnode; exact ⟨e, he, hdeg.1, hdeg.2, hnode.symm⟩
  · rintro ⟨e, he, hu, hv, hnode⟩; subst hnode; exact ⟨e, he, by simp [hu, hv]⟩

private lemma element_interior_regular_of_pos {d : ℕ} (S : RationalTSpline d)
    (e : TSplineElement S.numBasis d) (he : e.IsExtractedFrom S)
    (hu : 1 ≤ e.degU) (hv : 1 ≤ e.degV)
    (hW : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1, 0 < (e.extractedPatch S).denom ξ η)
    (hPos : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
      0 < Bezier.patch (e.toPositiveDegPatch S hu hv).2.2.gramNumerator ξ η)
    {ξ η : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    IsRegularAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ S.eval (e.paramMap (z 0) (z 1))) !₂[ξ, η] ∧
      ∃ U ∈ 𝓝 !₂[ξ, η], IsOpen U ∧
        Set.InjOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ S.eval (e.paramMap (z 0) (z 1))) U := by
  let P := (e.toPositiveDegPatch S hu hv).2.2
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ S.eval (e.paramMap (z 0) (z 1))
  have hbox_open : IsOpen { z : EuclideanSpace ℝ (Fin 2) |
      z 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ z 1 ∈ Set.Ioo (0 : ℝ) 1 } :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous)
  have hev_eq : f =ᶠ[𝓝 !₂[ξ, η]] P.evalVec := by
    refine Filter.eventually_of_mem (hbox_open.mem_nhds ⟨hξ, hη⟩) fun z hz ↦ ?_; dsimp only [f]
    rw [RationalTSpline.eval_paramMap_eq_extractedPatch S e he
      (Set.Ioo_subset_Icc_self hz.1) (Set.Ioo_subset_Icc_self hz.2),
      RationalBezierPatch.evalVec_apply, TSplineElement.toPositiveDegPatch_eval]
  have hWpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < P.denom s t :=
    fun s hs t ht ↦ by rw [TSplineElement.toPositiveDegPatch_denom]; exact hW s hs t ht
  have hc1_f : ContDiffAt ℝ 1 f !₂[ξ, η] :=
    ((P.contDiffAt_evalVec (hWpos ξ (Set.Ioo_subset_Icc_self hξ)
      η (Set.Ioo_subset_Icc_self hη)).ne').of_le le_top).congr_of_eventuallyEq hev_eq
  have hreg_P := P.isRegularAt_on_Icc_of_gramNumerator_pos hWpos hPos
    (Set.Ioo_subset_Icc_self hξ) (Set.Ioo_subset_Icc_self hη)
  have hreg_f : IsRegularAt f !₂[ξ, η] := by
    refine (isRegularAt_iff_injective_fderiv (hc1_f.differentiableAt one_ne_zero)).mpr ?_
    rw [Filter.EventuallyEq.fderiv_eq hev_eq]
    exact (isRegularAt_iff_injective_fderiv hreg_P.1).mp hreg_P
  exact ⟨hreg_f, locallyInjectiveAt_of_contDiffAt_isRegularAt hc1_f hreg_f⟩

/-- Corollary `\ref{cor:finite_certification}`: if every extracted element of `S` has positive
bi-degree, positive denominator, and strictly positive `gramNumerator` patch on $[0, 1]^2$, then
`S.eval ∘ e.paramMap` is regular and locally injective on $(0, 1)^2$, every level-$\ell \ge \ell_0$
dyadic subpatch satisfies `hasSufficientPos`, and Algorithm 1 returns `.valid` for `kMax ≥ ℓ₀`. -/
theorem finite_certification_tspline {d : ℕ} (S : RationalTSpline d)
    (elems : List (TSplineElement S.numBasis d)) (hExt : ∀ e ∈ elems, e.IsExtractedFrom S)
    (hDeg : ∀ e ∈ elems, 1 ≤ e.degU ∧ 1 ≤ e.degV)
    (hW : ∀ e ∈ elems, ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
      0 < (e.extractedPatch S).denom ξ η)
    (hPos : ∀ (e : TSplineElement S.numBasis d) (he : e ∈ elems),
      ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
        0 < Bezier.patch
          (e.toPositiveDegPatch S (hDeg e he).1 (hDeg e he).2).2.2.gramNumerator ξ η) :
    (∀ (e : TSplineElement S.numBasis d), e ∈ elems →
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
        S.eval (e.paramMap ξ η) = (e.extractedPatch S).eval ξ η) ∧
      (∀ ξ ∈ Set.Ioo (0 : ℝ) 1, ∀ η ∈ Set.Ioo (0 : ℝ) 1,
        IsRegularAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ S.eval (e.paramMap (z 0) (z 1)))
          !₂[ξ, η] ∧
        ∃ U ∈ 𝓝 !₂[ξ, η], IsOpen U ∧
          Set.InjOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ S.eval (e.paramMap (z 0) (z 1))) U)) ∧
    ∃ ℓ₀ : ℕ,
      (∀ (e : TSplineElement S.numBasis d) (he : e ∈ elems),
        ∀ ℓ ≥ ℓ₀, ∀ α₁ < 2 ^ ℓ, ∀ α₂ < 2 ^ ℓ, hasSufficientPos
          (((e.toPositiveDegPatch S (hDeg e he).1 (hDeg e he).2).2.2.dyadicSubpatch
            ℓ α₁ α₂).gramNumerator)) ∧
      ∀ kMax ≥ ℓ₀, checkTSplinePatches (S.extractedPosPatches elems) kMax = .valid := by
  have hinit_pos : ∀ node ∈ S.extractedPosPatches elems,
      ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
        0 < Bezier.patch node.2.2.gramNumerator ξ η := by
    intro node hnode ξ hξ η hη
    rcases (mem_extractedPosPatches_iff S elems node).mp hnode with ⟨e, he, hu, hv, rfl⟩
    exact hPos e he ξ hξ η hη
  obtain ⟨ℓ₀, hℓ₀_suff, hℓ₀_valid⟩ :=
    checkTSplinePatches_terminates_valid_of_pos (S.extractedPosPatches elems) hinit_pos
  refine ⟨fun e he ↦ ⟨fun ξ hξ η hη ↦
      RationalTSpline.eval_paramMap_eq_extractedPatch S e (hExt e he) hξ hη,
    fun ξ hξ η hη ↦ element_interior_regular_of_pos S e (hExt e he) (hDeg e he).1 (hDeg e he).2
      (hW e he) (hPos e he) hξ hη⟩, ℓ₀, fun e he ↦ ?_, hℓ₀_valid⟩
  exact hℓ₀_suff _ ((mem_extractedPosPatches_iff S elems _).mpr
    ⟨e, he, (hDeg e he).1, (hDeg e he).2, rfl⟩)

end AlgorithmOne

/-! ### 4. Section 4.2 Benchmarks and End-to-End T-Junction Certification -/

section Benchmarks

/-- Control net of the bi-cubic ($4 \times 4$) polynomial Bézier patch from Table 1. -/
noncomputable def table1CubicCtrl (r s : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(r.val : ℝ) / 3, (s.val : ℝ) / 3,
    if (r.val = 1 ∨ r.val = 2) ∧ (s.val = 1 ∨ s.val = 2) then 1 else 0]

/-- Rational Bézier patch wrapper (`weight ≡ 1`) for the Table 1 bi-cubic polynomial patch. -/
noncomputable def table1CubicPatch : RationalBezierPatch 3 3 3 :=
  RationalBezierPatch.ofPolynomial table1CubicCtrl

/-- Definitional unfolding of `Papers.arxiv_2608_09838.table1CubicPatch`. -/
theorem table1CubicPatch_def :
    table1CubicPatch = RationalBezierPatch.ofPolynomial table1CubicCtrl := rfl

/-- Exact closed-form surface evaluation of the Table 1 bi-cubic polynomial patch. -/
theorem table1CubicPatch_eval (ξ η : ℝ) :
    table1CubicPatch.eval ξ η = !₂[ξ, η, 9 * ξ * (1 - ξ) * η * (1 - η)] := by
  rw [table1CubicPatch_def, RationalBezierPatch.eval_ofPolynomial, Bezier.patch_apply]
  ext i; fin_cases i <;>
    (simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, bernsteinPolynomial, Polynomial.eval_mul,
        Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
        Polynomial.eval_one, table1CubicCtrl]; norm_num; ring)

/-- Exact Gram determinant and numerator lower bound `≥ 1` everywhere on $\mathbb{R}^2$ for the
Table 1 bi-cubic polynomial patch. -/
theorem table1CubicPatch_gramNumerator_ge_one (ξ η : ℝ) :
    1 ≤ Bezier.patch table1CubicPatch.gramNumerator ξ η ∧
      1 ≤ (gramMatrix table1CubicPatch.evalVec !₂[ξ, η]).det := by
  let g₁ := 9 * (1 - 2 * ξ) * η * (1 - η); let g₂ := 9 * ξ * (1 - ξ) * (1 - 2 * η)
  have heval_eq : table1CubicPatch.evalVec = fun w : EuclideanSpace ℝ (Fin 2) ↦
      !₂[w 0, w 1, 9 * w 0 * (1 - w 0) * w 1 * (1 - w 1)] := by
    ext w i; rw [RationalBezierPatch.evalVec_apply, table1CubicPatch_eval]
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := !₂[ξ, η])
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := !₂[ξ, η])
  have hdu : HasDerivAt (fun x : ℝ ↦ 9 * x * (1 - x)) (9 * (1 - 2 * ξ)) ξ := by
    convert ((hasDerivAt_id' ξ).const_mul 9).fun_mul
      ((hasDerivAt_const ξ 1).fun_sub (hasDerivAt_id' ξ)) using 1; ring
  have hdv : HasDerivAt (fun y : ℝ ↦ y * (1 - y)) (1 - 2 * η) η := by
    convert (hasDerivAt_id' η).fun_mul
      ((hasDerivAt_const η 1).fun_sub (hasDerivAt_id' η)) using 1; ring
  have hg : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
      (9 * w 0 * (1 - w 0)) * (w 1 * (1 - w 1)))
      (g₁ • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        g₂ • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) !₂[ξ, η] := by
    refine ((hdu.comp_hasFDerivAt !₂[ξ, η] hp0).mul
      (hdv.comp_hasFDerivAt !₂[ξ, η] hp1)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [g₁, g₂, EuclideanSpace.proj]; ring
  let e₀ := EuclideanSpace.basisFun (Fin 3) ℝ 0; let e₁ := EuclideanSpace.basisFun (Fin 3) ℝ 1
  let e₂ := EuclideanSpace.basisFun (Fin 3) ℝ 2
  have hvec : table1CubicPatch.evalVec = fun w : EuclideanSpace ℝ (Fin 2) ↦
      w 0 • e₀ + w 1 • e₁ + ((9 * w 0 * (1 - w 0)) * (w 1 * (1 - w 1))) • e₂ := by
    rw [heval_eq]; ext w i
    fin_cases i <;> [simp [e₀, e₁, e₂, EuclideanSpace.basisFun_apply];
      simp [e₀, e₁, e₂, EuclideanSpace.basisFun_apply];
      (simp [e₀, e₁, e₂, EuclideanSpace.basisFun_apply]; ring)]
  have hfderiv : HasFDerivAt table1CubicPatch.evalVec
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight !₂[1, 0, g₁] +
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight !₂[0, 1, g₂]) !₂[ξ, η] := by
    rw [hvec]
    refine ((hp0.smul_const e₀).add (hp1.smul_const e₁)).add (hg.smul_const e₂)
      |>.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    ext i; fin_cases i <;> [simp [e₀, e₁, e₂, EuclideanSpace.basisFun_apply];
      simp [e₀, e₁, e₂, EuclideanSpace.basisFun_apply];
      (simp [e₀, e₁, e₂, EuclideanSpace.basisFun_apply]; ring)]
  have hdet_eq : (gramMatrix table1CubicPatch.evalVec !₂[ξ, η]).det = 1 + g₁ ^ 2 + g₂ ^ 2 := by
    rw [det_gramMatrix_eq_of_hasFDerivAt hfderiv]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hdet_ge : 1 ≤ (gramMatrix table1CubicPatch.evalVec !₂[ξ, η]).det := by
    rw [hdet_eq]; nlinarith [sq_nonneg g₁, sq_nonneg g₂]
  have hden1 : table1CubicPatch.denom ξ η = 1 := by
    rw [table1CubicPatch_def, RationalBezierPatch.denom_ofPolynomial]
  have hpatch_eq : Bezier.patch table1CubicPatch.gramNumerator ξ η =
      (gramMatrix table1CubicPatch.evalVec !₂[ξ, η]).det := by
    rw [RationalBezierPatch.det_gramMatrix_evalVec_eq_bernstein table1CubicPatch
        (by rw [hden1]; exact one_ne_zero), hden1, one_pow, div_one, one_mul]
  exact ⟨hpatch_eq ▸ hdet_ge, hdet_ge⟩

/-- Finite Algorithm 1 certification of the Table 1 bi-cubic polynomial patch. -/
theorem table1CubicPatch_certifies :
    ∃ kMax : ℕ, checkTSplinePatches [⟨2, 2, table1CubicPatch⟩] kMax = .valid := by
  obtain ⟨ℓ₀, _, hvalid⟩ := checkTSplinePatches_terminates_valid_of_pos [⟨2, 2, table1CubicPatch⟩]
    fun node hmem ξ _ η _ ↦ by
      simp only [List.mem_singleton] at hmem; subst hmem
      exact lt_of_lt_of_le zero_lt_one (table1CubicPatch_gramNumerator_ge_one ξ η).1
  exact ⟨ℓ₀, hvalid ℓ₀ le_rfl⟩

/-- Affine control points of the Section 4.2 elevated rational bi-cubic Bézier patch. -/
noncomputable def section4RationalCtrl (r s : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  let x : ℝ := (r.val : ℝ) / 3; let y : ℝ := (s.val : ℝ) / 3
  !₂[x, y, (1 / 2 : ℝ) * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * y) +
    (1 / 2 : ℝ) * x * y]

/-- Control weights of the Section 4.2 elevated rational bi-cubic Bézier patch. -/
noncomputable def section4RationalWeight (r s : Fin 4) : ℝ :=
  let x : ℝ := (r.val : ℝ) / 3; let y : ℝ := (s.val : ℝ) / 3
  1 + (3 / 10 : ℝ) * (x + (1 / 2 : ℝ) * y) + (1 / 5 : ℝ) * Real.sin (Real.pi * x * y)

/-- Section 4.2 elevated rational bi-cubic Bézier patch (Eqs. (804)–(814)). -/
noncomputable def section4RationalPatch : RationalBezierPatch 3 3 3 :=
  RationalBezierPatch.ofCtrlWeight section4RationalCtrl section4RationalWeight

/-- All weights of `section4RationalPatch` are at least `1` (hence strictly positive). -/
theorem section4RationalPatch_weight_ge_one (r s : Fin 4) :
    1 ≤ section4RationalPatch.weight r s ∧ 0 < section4RationalPatch.weight r s := by
  have hw : section4RationalPatch.weight r s = section4RationalWeight r s := rfl
  rw [hw, section4RationalWeight]
  have hr0 : (0 : ℝ) ≤ (r.val : ℝ) / 3 := by positivity
  have hr1 : (r.val : ℝ) / 3 ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ r.isLt) (by norm_num)
  have hs0 : (0 : ℝ) ≤ (s.val : ℝ) / 3 := by positivity
  have hs1 : (s.val : ℝ) / 3 ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ s.isLt) (by norm_num)
  have hargπ : Real.pi * ((r.val : ℝ) / 3) * ((s.val : ℝ) / 3) ≤ Real.pi := by
    calc Real.pi * ((r.val : ℝ) / 3) * ((s.val : ℝ) / 3) ≤ Real.pi * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr1 Real.pi_pos.le) hs1 hs0
            (mul_nonneg Real.pi_pos.le zero_le_one)
      _ = Real.pi := by ring
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg (mul_nonneg Real.pi_pos.le hr0) hs0) hargπ
  have hge : 1 ≤ 1 + (3 / 10 : ℝ) * ((r.val : ℝ) / 3 + (1 / 2 : ℝ) * ((s.val : ℝ) / 3)) +
      (1 / 5 : ℝ) * Real.sin (Real.pi * ((r.val : ℝ) / 3) * ((s.val : ℝ) / 3)) := by nlinarith
  exact ⟨hge, lt_of_lt_of_le zero_lt_one hge⟩

/-- The scalar weight denominator of `section4RationalPatch` is at least `1` on $[0, 1]^2$. -/
theorem section4RationalPatch_denom_ge_one {ξ η : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ section4RationalPatch.denom ξ η ∧ 0 < section4RationalPatch.denom ξ η := by
  have hge : 1 ≤ section4RationalPatch.denom ξ η := by
    rw [RationalBezierPatch.denom_apply, ← Bezier.bivariateBlossom_const_diag]
    have hmin : 1 ≤ Finset.univ.inf' Finset.univ_nonempty
        (Function.uncurry section4RationalPatch.weight) := by
      rw [Finset.le_inf'_iff]; intro ⟨r, s⟩ _; exact (section4RationalPatch_weight_ge_one r s).1
    exact le_trans hmin
      (Bezier.min_le_bivariateBlossom section4RationalPatch.weight (fun _ ↦ hξ) (fun _ ↦ hη))
  exact ⟨hge, lt_of_lt_of_le zero_lt_one hge⟩

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `section4RationalPatch.evalVec` throughout $[0, 1]^2$. -/
theorem section4RationalPatch_contDiffAt {ξ η : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ⊤ section4RationalPatch.evalVec !₂[ξ, η] :=
  section4RationalPatch.contDiffAt_evalVec (section4RationalPatch_denom_ge_one hξ hη).2.ne'

/-- Bernstein representation of the Gram determinant of `section4RationalPatch` on $[0, 1]^2$. -/
theorem section4RationalPatch_det_gramMatrix_eq {ξ η : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    (gramMatrix section4RationalPatch.evalVec !₂[ξ, η]).det =
      (1 / (section4RationalPatch.denom ξ η) ^ 8) *
        Bezier.patch section4RationalPatch.gramNumerator ξ η :=
  section4RationalPatch.det_gramMatrix_evalVec_eq_bernstein
    (section4RationalPatch_denom_ge_one hξ hη).2.ne'

private lemma patch_gramNumerator_ge_det2 {p q : ℕ}
    (P : RationalBezierPatch (p + 1) (q + 1) 3) (ξ η : ℝ) :
    (P.uField ξ η 0 * P.vField ξ η 1 - P.uField ξ η 1 * P.vField ξ η 0) ^ 2 ≤
      Bezier.patch P.gramNumerator ξ η := by
  rw [RationalBezierPatch.patch_gramNumerator_eq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  nlinarith [sq_nonneg (P.uField ξ η 0 * P.vField ξ η 2 - P.uField ξ η 2 * P.vField ξ η 0),
    sq_nonneg (P.uField ξ η 1 * P.vField ξ η 2 - P.uField ξ η 2 * P.vField ξ η 1)]

private lemma patch_fin2_fin2_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (C : Fin 2 → Fin 2 → E) (ξ η : ℝ) :
    Bezier.patch C ξ η = ((1 - ξ) * (1 - η)) • C 0 0 + ((1 - ξ) * η) • C 0 1 +
        (ξ * (1 - η)) • C 1 0 + (ξ * η) • C 1 1 := by
  rw [Bezier.patch_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
    bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  norm_num; module

private lemma patch_diffCtrlFst_fin2 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : Fin 2 → Fin 2 → E) (ξ η : ℝ) :
    Bezier.patch (Bezier.diffCtrlFst C) ξ η = (1 - η) • (C 1 0 - C 0 0) + η • (C 1 1 - C 0 1) := by
  rw [Bezier.patch_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
    Bezier.diffCtrlFst_apply, Fin.succ_zero_eq_one, Fin.castSucc_zero, bernsteinPolynomial,
    Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_one]; norm_num

private lemma patch_diffCtrlSnd_fin2 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : Fin 2 → Fin 2 → E) (ξ η : ℝ) :
    Bezier.patch (Bezier.diffCtrlSnd C) ξ η = (1 - ξ) • (C 0 1 - C 0 0) + ξ • (C 1 1 - C 1 0) := by
  rw [Bezier.patch_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
    Bezier.diffCtrlSnd_apply, Fin.succ_zero_eq_one, Fin.castSucc_zero, bernsteinPolynomial,
    Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_one]; norm_num

private noncomputable def bU (fw fc : Fin 2 → Fin 2 → ℝ) (ξ η : ℝ) : ℝ :=
  (((1 - ξ) * (1 - η)) * fw 0 0 + ((1 - ξ) * η) * fw 0 1 +
      (ξ * (1 - η)) * fw 1 0 + (ξ * η) * fw 1 1) *
    ((1 - η) * (fc 1 0 - fc 0 0) + η * (fc 1 1 - fc 0 1)) -
  ((1 - η) * (fw 1 0 - fw 0 0) + η * (fw 1 1 - fw 0 1)) *
    (((1 - ξ) * (1 - η)) * fc 0 0 + ((1 - ξ) * η) * fc 0 1 +
      (ξ * (1 - η)) * fc 1 0 + (ξ * η) * fc 1 1)

private noncomputable def bV (fw fc : Fin 2 → Fin 2 → ℝ) (ξ η : ℝ) : ℝ :=
  (((1 - ξ) * (1 - η)) * fw 0 0 + ((1 - ξ) * η) * fw 0 1 +
      (ξ * (1 - η)) * fw 1 0 + (ξ * η) * fw 1 1) *
    ((1 - ξ) * (fc 0 1 - fc 0 0) + ξ * (fc 1 1 - fc 1 0)) -
  ((1 - ξ) * (fw 0 1 - fw 0 0) + ξ * (fw 1 1 - fw 1 0)) *
    (((1 - ξ) * (1 - η)) * fc 0 0 + ((1 - ξ) * η) * fc 0 1 +
      (ξ * (1 - η)) * fc 1 0 + (ξ * η) * fc 1 1)

private lemma uField_fin2_eq_bU (P : RationalBezierPatch 1 1 3) (ξ η : ℝ) (i : Fin 3) :
    P.uField ξ η i = bU P.weight (fun r s ↦ P.homogCtrl r s i) ξ η := by
  rw [RationalBezierPatch.uField_apply, RationalBezierPatch.denom_apply,
    RationalBezierPatch.num_apply, patch_fin2_fin2_eq, patch_fin2_fin2_eq,
    patch_diffCtrlFst_fin2, patch_diffCtrlFst_fin2, bU]
  simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma vField_fin2_eq_bV (P : RationalBezierPatch 1 1 3) (ξ η : ℝ) (i : Fin 3) :
    P.vField ξ η i = bV P.weight (fun r s ↦ P.homogCtrl r s i) ξ η := by
  rw [RationalBezierPatch.vField_apply, RationalBezierPatch.denom_apply,
    RationalBezierPatch.num_apply, patch_fin2_fin2_eq, patch_fin2_fin2_eq,
    patch_diffCtrlSnd_fin2, patch_diffCtrlSnd_fin2, bV]
  simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma tJ0_ext (a : Fin 4) (r s : Fin 2) :
    tJunctionElem₀.extraction a (r, s) = match a.val, r.val, s.val with
      | 0, 0, 0 => 1 | 1, 0, 1 => 1 | 2, 1, 0 => 1 | 3, 1, 1 => 1 | _, _, _ => 0 := rfl
private lemma tJ1_ext (a : Fin 4) (r s : Fin 2) :
    tJunctionElem₁.extraction a (r, s) = match a.val, r.val, s.val with
      | 0, 0, 0 => 1 | 0, 0, 1 => 1 / 2 | 1, 0, 1 => 1 / 2
      | 2, 1, 0 => 1 | 3, 1, 1 => 1 | _, _, _ => 0 := rfl
private lemma tJ2_ext (a : Fin 4) (r s : Fin 2) :
    tJunctionElem₂.extraction a (r, s) = match a.val, r.val, s.val with
      | 0, 0, 0 => 1 / 2 | 1, 0, 0 => 1 / 2 | 1, 0, 1 => 1
      | 2, 1, 0 => 1 | 3, 1, 1 => 1 | _, _, _ => 0 := rfl

private lemma tJ_patch_det (S : RationalTSpline 3) {e : TSplineElement S.numBasis 3}
    (hlc : e.localCount = 4) (hU : e.degU = 1) (hV : e.degV = 1) {P : RationalBezierPatch 1 1 3}
    (hPw : ∀ r s : Fin 2, P.weight r s = (e.extractedPatch S).weight
      (r.cast (congrArg Nat.succ hU.symm)) (s.cast (congrArg Nat.succ hV.symm)))
    (hPc : ∀ r s : Fin 2, P.homogCtrl r s = (e.extractedPatch S).homogCtrl
      (r.cast (congrArg Nat.succ hU.symm)) (s.cast (congrArg Nat.succ hV.symm)))
    {idx : Fin 4 → Fin 7} {extF : Fin 4 → Fin 2 → Fin 2 → ℝ}
    (hidxw : ∀ a : Fin 4, S.weight (e.activeIdx (a.cast hlc.symm)) =
      (![1, 1, 1, 1, 1, 2, 1] : Fin 7 → ℝ) (idx a))
    (hidxc : ∀ a : Fin 4, S.ctrl (e.activeIdx (a.cast hlc.symm)) =
      (![!₂[0, 0, 0], !₂[0, 1, 0], !₂[1 / 2, 0, 0], !₂[1 / 2, 1, 1], !₂[1, 0, 0],
        !₂[1, 1 / 2, 1], !₂[1, 1, 0]] : Fin 7 → EuclideanSpace ℝ (Fin 3)) (idx a))
    (hext : ∀ (a : Fin 4) (r s : Fin 2), e.extraction (a.cast hlc.symm)
      (r.cast (congrArg Nat.succ hU.symm), s.cast (congrArg Nat.succ hV.symm)) = extF a r s)
    {fw fc0 fc1 : Fin 2 → Fin 2 → ℝ}
    (hw : ∀ r s : Fin 2, (∑ a : Fin 4,
      (![1, 1, 1, 1, 1, 2, 1] : Fin 7 → ℝ) (idx a) * extF a r s) = fw r s)
    (hc0 : ∀ r s : Fin 2, (∑ a : Fin 4,
      ((![1, 1, 1, 1, 1, 2, 1] : Fin 7 → ℝ) (idx a) * extF a r s) *
      ((![!₂[0, 0, 0], !₂[0, 1, 0], !₂[1 / 2, 0, 0], !₂[1 / 2, 1, 1], !₂[1, 0, 0],
        !₂[1, 1 / 2, 1], !₂[1, 1, 0]] : Fin 7 → EuclideanSpace ℝ (Fin 3)) (idx a) 0)) = fc0 r s)
    (hc1 : ∀ r s : Fin 2, (∑ a : Fin 4,
      ((![1, 1, 1, 1, 1, 2, 1] : Fin 7 → ℝ) (idx a) * extF a r s) *
      ((![!₂[0, 0, 0], !₂[0, 1, 0], !₂[1 / 2, 0, 0], !₂[1 / 2, 1, 1], !₂[1, 0, 0],
        !₂[1, 1 / 2, 1], !₂[1, 1, 0]] : Fin 7 → EuclideanSpace ℝ (Fin 3)) (idx a) 1)) = fc1 r s)
    (ξ η : ℝ) :
    P.uField ξ η 0 * P.vField ξ η 1 - P.uField ξ η 1 * P.vField ξ η 0 =
      bU fw fc0 ξ η * bV fw fc1 ξ η - bU fw fc1 ξ η * bV fw fc0 ξ η := by
  have hW : P.weight = fw := funext fun r ↦ funext fun s ↦ by
    rw [hPw r s, TSplineElement.extractedPatch_weight, TSplineElement.extractedWeight_apply,
      ← Equiv.sum_comp (finCongr hlc).symm]
    simp_rw [finCongr_symm_apply, hidxw, hext]; exact hw r s
  have hC0 : (fun r s ↦ P.homogCtrl r s 0) = fc0 := funext fun r ↦ funext fun s ↦ by
    rw [hPc r s, TSplineElement.extractedPatch_homogCtrl, TSplineElement.extractedHomogCtrl_apply,
      ← Equiv.sum_comp (finCongr hlc).symm]
    simp_rw [finCongr_symm_apply, hidxw, hidxc, hext]
    simpa [PiLp.smul_apply, smul_eq_mul] using hc0 r s
  have hC1 : (fun r s ↦ P.homogCtrl r s 1) = fc1 := funext fun r ↦ funext fun s ↦ by
    rw [hPc r s, TSplineElement.extractedPatch_homogCtrl, TSplineElement.extractedHomogCtrl_apply,
      ← Equiv.sum_comp (finCongr hlc).symm]
    simp_rw [finCongr_symm_apply, hidxw, hidxc, hext]
    simpa [PiLp.smul_apply, smul_eq_mul] using hc1 r s
  rw [uField_fin2_eq_bU, uField_fin2_eq_bU, vField_fin2_eq_bV, vField_fin2_eq_bV, hW, hC0, hC1]

/-- Extracted bi-degree `(1, 1)` rational Bézier patches for `tJunctionSurface`. -/
noncomputable def tJunctionPatches : List (Σ p q : ℕ, RationalBezierPatch (p + 1) (q + 1) 3) :=
  [ ⟨0, 0, tJunctionElem₀.extractedPatch tJunctionSurface⟩,
    ⟨0, 0, tJunctionElem₁.extractedPatch tJunctionSurface⟩,
    ⟨0, 0, tJunctionElem₂.extractedPatch tJunctionSurface⟩ ]

private lemma prod_ge_one_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 ≤ (1 + a) * (1 + b) := by have hab := mul_nonneg ha hb; linarith

private lemma unit_quad_bound {ξ η : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) 1) : ξ * (1 - ξ) * η * (1 - η) ≤ 1 / 16 := by
  have hx1 : ξ * (1 - ξ) ≤ 1 / 4 := by
    have hsq := sq_nonneg (ξ - 1 / 2)
    linarith [show (ξ - 1 / 2) ^ 2 = ξ ^ 2 - ξ + 1 / 4 by ring,
      show ξ * (1 - ξ) = ξ - ξ ^ 2 by ring]
  have hy0 : 0 ≤ η * (1 - η) := mul_nonneg hη.1 (sub_nonneg.mpr hη.2)
  have hy1 : η * (1 - η) ≤ 1 / 4 := by
    have hsq := sq_nonneg (η - 1 / 2)
    linarith [show (η - 1 / 2) ^ 2 = η ^ 2 - η + 1 / 4 by ring,
      show η * (1 - η) = η - η ^ 2 by ring]
  calc ξ * (1 - ξ) * η * (1 - η) = (ξ * (1 - ξ)) * (η * (1 - η)) := by ring
    _ ≤ (1 / 4) * (1 / 4) := mul_le_mul hx1 hy1 hy0 (by norm_num)
    _ = 1 / 16 := by norm_num

private lemma sq_ge_of_ge {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ^ 2 ≤ c) :
    a ^ 2 ≤ c := le_trans (sq_le_sq' (by linarith) hab) hbc

/-- Strict positivity and lower bound `≥ 1/4` for the Gram determinant numerator of element $e_0$
(`tJunctionElem₀`) everywhere on $\mathbb{R}^2$. -/
theorem tJunctionElem₀_gramNumerator_ge (ξ η : ℝ) :
    (1 / 4 : ℝ) ≤ Bezier.patch (tJunctionElem₀.extractedPatch tJunctionSurface).gramNumerator ξ η ∧
      0 < Bezier.patch (tJunctionElem₀.extractedPatch tJunctionSurface).gramNumerator ξ η := by
  let P₀ : RationalBezierPatch 1 1 3 := tJunctionElem₀.extractedPatch tJunctionSurface
  have hdet := tJ_patch_det tJunctionSurface (e := tJunctionElem₀) rfl rfl rfl (P := P₀)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (idx := ![0, 1, 2, 3])
    (fun _ ↦ rfl) (fun _ ↦ rfl) tJ0_ext
    (fw := ![![1, 1], ![1, 1]]) (fc0 := ![![0, 0], ![1 / 2, 1 / 2]]) (fc1 := ![![0, 1], ![0, 1]])
    (fun r s ↦ by rw [Fin.sum_univ_four]; fin_cases r <;> fin_cases s <;> norm_num)
    (fun r s ↦ by rw [Fin.sum_univ_four]; fin_cases r <;> fin_cases s <;> norm_num)
    (fun r s ↦ by rw [Fin.sum_univ_four]; fin_cases r <;> fin_cases s <;> norm_num) ξ η
  have hdet' : P₀.uField ξ η 0 * P₀.vField ξ η 1 - P₀.uField ξ η 1 * P₀.vField ξ η 0 = 1 / 2 := by
    rw [hdet]; dsimp only [bU, bV, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hge : (1 / 4 : ℝ) ≤ Bezier.patch P₀.gramNumerator ξ η := by
    have hsq := patch_gramNumerator_ge_det2 P₀ ξ η; rw [hdet'] at hsq; linarith
  exact ⟨hge, lt_of_lt_of_le (by norm_num) hge⟩

/-- Strict positivity and lower bound `≥ (15 / 64)^2` for the Gram determinant numerator of
element $e_1$ (`tJunctionElem₁`) on $[0, 1]^2$. -/
theorem tJunctionElem₁_gramNumerator_ge {ξ η : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    (15 / 64 : ℝ) ^ 2 ≤
        Bezier.patch (tJunctionElem₁.extractedPatch tJunctionSurface).gramNumerator ξ η ∧
      0 < Bezier.patch (tJunctionElem₁.extractedPatch tJunctionSurface).gramNumerator ξ η := by
  let P₁ : RationalBezierPatch 1 1 3 := tJunctionElem₁.extractedPatch tJunctionSurface
  have hdet := tJ_patch_det tJunctionSurface (e := tJunctionElem₁) rfl rfl rfl (P := P₁)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (idx := ![2, 3, 4, 5])
    (fun _ ↦ rfl) (fun _ ↦ rfl) tJ1_ext
    (fw := ![![1, 1], ![1, 2]]) (fc0 := ![![1 / 2, 1 / 2], ![1, 2]])
    (fc1 := ![![0, 1 / 2], ![0, 1]])
    (fun r s ↦ by rw [Fin.sum_univ_four]; fin_cases r <;> fin_cases s <;> norm_num)
    (fun r s ↦ by rw [Fin.sum_univ_four]; fin_cases r <;> fin_cases s <;> norm_num)
    (fun r s ↦ by rw [Fin.sum_univ_four]; fin_cases r <;> fin_cases s <;> norm_num) ξ η
  have hdet' : P₁.uField ξ η 0 * P₁.vField ξ η 1 - P₁.uField ξ η 1 * P₁.vField ξ η 0 =
      ((1 + η) * (1 + ξ) - ξ * (1 - ξ) * η * (1 - η)) / 4 := by
    rw [hdet]; dsimp only [bU, bV, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hlow : (15 / 64 : ℝ) ≤
      P₁.uField ξ η 0 * P₁.vField ξ η 1 - P₁.uField ξ η 1 * P₁.vField ξ η 0 := by
    rw [hdet']; linarith [prod_ge_one_of_nonneg hη.1 hξ.1, unit_quad_bound (ξ := ξ) hη]
  have hge := sq_ge_of_ge (by norm_num) hlow (patch_gramNumerator_ge_det2 P₁ ξ η)
  exact ⟨hge, lt_of_lt_of_le (by positivity) hge⟩

/-- Strict positivity and lower bound `≥ (15 / 64)^2` for the Gram determinant numerator of
element $e_2$ (`tJunctionElem₂`) on $[0, 1]^2$. -/
theorem tJunctionElem₂_gramNumerator_ge {ξ η : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    (15 / 64 : ℝ) ^ 2 ≤
        Bezier.patch (tJunctionElem₂.extractedPatch tJunctionSurface).gramNumerator ξ η ∧
      0 < Bezier.patch (tJunctionElem₂.extractedPatch tJunctionSurface).gramNumerator ξ η := by
  let P₂ : RationalBezierPatch 1 1 3 := tJunctionElem₂.extractedPatch tJunctionSurface
  have hdet := tJ_patch_det tJunctionSurface (e := tJunctionElem₂) rfl rfl rfl (P := P₂)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (idx := ![2, 3, 5, 6])
    (fun _ ↦ rfl) (fun _ ↦ rfl) tJ2_ext
    (fw := ![![1, 1], ![2, 1]]) (fc0 := ![![1 / 2, 1 / 2], ![2, 1]])
    (fc1 := ![![1 / 2, 1], ![1, 1]])
    (fun r s ↦ by rw [Fin.sum_univ_four]; fin_cases r <;> fin_cases s <;> norm_num)
    (fun r s ↦ by rw [Fin.sum_univ_four]; fin_cases r <;> fin_cases s <;> norm_num)
    (fun r s ↦ by rw [Fin.sum_univ_four]; fin_cases r <;> fin_cases s <;> norm_num) ξ η
  have hdet' : P₂.uField ξ η 0 * P₂.vField ξ η 1 - P₂.uField ξ η 1 * P₂.vField ξ η 0 =
      ((1 + (1 - η)) * (1 + ξ) - ξ * (1 - ξ) * η * (1 - η)) / 4 := by
    rw [hdet]; dsimp only [bU, bV, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hlow : (15 / 64 : ℝ) ≤
      P₂.uField ξ η 0 * P₂.vField ξ η 1 - P₂.uField ξ η 1 * P₂.vField ξ η 0 := by
    rw [hdet']
    linarith [prod_ge_one_of_nonneg (sub_nonneg.mpr hη.2) hξ.1, unit_quad_bound (ξ := ξ) hη]
  have hge := sq_ge_of_ge (by norm_num) hlow (patch_gramNumerator_ge_det2 P₂ ξ η)
  exact ⟨hge, lt_of_lt_of_le (by positivity) hge⟩

/-- End-to-end finite certification of the non-planar 3-element T-junction rational T-spline
surface `tJunctionSurface` via `finite_certification_tspline`. -/
theorem tJunction_certified :
    (∀ e ∈ ([tJunctionElem₀, tJunctionElem₁, tJunctionElem₂] : List (TSplineElement 7 3)),
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
        tJunctionSurface.eval (e.paramMap ξ η) = (e.extractedPatch tJunctionSurface).eval ξ η) ∧
      (∀ ξ ∈ Set.Ioo (0 : ℝ) 1, ∀ η ∈ Set.Ioo (0 : ℝ) 1,
        IsRegularAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
          tJunctionSurface.eval (e.paramMap (z 0) (z 1))) !₂[ξ, η] ∧
        ∃ U ∈ 𝓝 !₂[ξ, η], IsOpen U ∧
          Set.InjOn (fun z : EuclideanSpace ℝ (Fin 2) ↦
            tJunctionSurface.eval (e.paramMap (z 0) (z 1))) U)) ∧
    ∃ ℓ₀ : ℕ, ∀ kMax ≥ ℓ₀, checkTSplinePatches tJunctionPatches kMax = .valid := by
  have hExt : ∀ e ∈ ([tJunctionElem₀, tJunctionElem₁, tJunctionElem₂] :
      List (TSplineElement 7 3)), e.IsExtractedFrom tJunctionSurface := by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;>
      [exact isExtractedFrom_tJunctionElem₀;
       exact isExtractedFrom_tJunctionElem₁;
       exact isExtractedFrom_tJunctionElem₂]
  have hDeg : ∀ e ∈ ([tJunctionElem₀, tJunctionElem₁, tJunctionElem₂] :
      List (TSplineElement 7 3)), 1 ≤ e.degU ∧ 1 ≤ e.degV := by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hW : ∀ e ∈ ([tJunctionElem₀, tJunctionElem₁, tJunctionElem₂] :
      List (TSplineElement 7 3)),
      ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
        0 < (e.extractedPatch tJunctionSurface).denom ξ η := by
    intro e he ξ hξ η hη; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;>
      [exact (tJunction_denom_pos hξ hη).1;
       exact (tJunction_denom_pos hξ hη).2.1;
       exact (tJunction_denom_pos hξ hη).2.2]
  have hPos : ∀ (e : TSplineElement 7 3)
      (he : e ∈ ([tJunctionElem₀, tJunctionElem₁, tJunctionElem₂] :
        List (TSplineElement 7 3))),
      ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
        0 < Bezier.patch
          (e.toPositiveDegPatch tJunctionSurface (hDeg e he).1 (hDeg e he).2).2.2.gramNumerator
          ξ η := by
    intro e he ξ hξ η hη; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;>
      [exact (tJunctionElem₀_gramNumerator_ge ξ η).2;
       exact (tJunctionElem₁_gramNumerator_ge hξ hη).2;
       exact (tJunctionElem₂_gramNumerator_ge hξ hη).2]
  obtain ⟨hgeom, ℓ₀, _, hvalid⟩ := finite_certification_tspline tJunctionSurface
    [tJunctionElem₀, tJunctionElem₁, tJunctionElem₂] hExt hDeg hW hPos
  have heq : tJunctionSurface.extractedPosPatches
      [tJunctionElem₀, tJunctionElem₁, tJunctionElem₂] = tJunctionPatches := by
    rw [RationalTSpline.extractedPosPatches]; rfl
  refine ⟨hgeom, ℓ₀, fun kMax hkMax ↦ ?_⟩; rw [← heq]; exact hvalid kMax hkMax

/-- Algorithm 1 certifies `tJunctionPatches` as `.valid` at finite refinement depth. -/
theorem tJunctionPatches_valid :
    ∃ kMax : ℕ, checkTSplinePatches tJunctionPatches kMax = .valid := by
  obtain ⟨_, ℓ₀, hvalid⟩ := tJunction_certified; exact ⟨ℓ₀, hvalid ℓ₀ le_rfl⟩

end Benchmarks
end Papers.arxiv_2608_09838
end
