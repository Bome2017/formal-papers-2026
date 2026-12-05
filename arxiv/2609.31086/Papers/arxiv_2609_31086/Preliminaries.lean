module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit, Efe C.
   Balta, John Lygeros, "SPPID: Saddle-Point PID for Constrained Optimization", arXiv:2609.31086
   (v1), https://arxiv.org/abs/2609.31086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricEquivalence
public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Deriv

/-!
# Preliminaries for Saddle-Point PID Optimization Dynamics

Foundation module for Veronica Centorrino, Rawan Hoteit, Efe C. Balta, and John Lygeros,
*SPPID: Saddle-Point PID for Constrained Optimization* (`arXiv:2609.31086v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **ReLU & squared-ReLU**: `reluVec`, `reluVec_firmly_nonexpansive`, `reluVec_constraint_bound`,
  `reluVec_eq_self_iff_kkt`, `exists_diag_secant_reluVec`, `halfSqRelu`, `hasDerivAt_halfSqRelu`.
- **Jacobians, convexity, smoothness, secants**: `jacobianMatrix`,
  `jacobianMatrix_toEuclideanLin_eq_fderiv`, `jacobianMatrix_transpose_mulVec`,
  `IsStronglyConvex`, `IsLSmooth`, `exists_symm_secant_of_isStronglyConvex_of_isLSmooth`.

## Source correspondence

From `sections/preliminaries.tex` (§2)
and supporting identities in `sections/{eq_ineq_constraints,inequality_constraints}.tex`:
Definition 2.1 (`IsStronglyConvex`, `IsLSmooth`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_31086

open Filter Metric Set Topology
open scoped Matrix MatrixOrder NNReal RealInnerProductSpace

noncomputable section

/-! ### 1. ReLU Vector Operator and Squared-ReLU Calculus -/

section ReLU
variable {m : ℕ}

/-- Entrywise rectified linear unit on `EuclideanSpace ℝ (Fin m)`. -/
def reluVec (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ max (y i) 0)
theorem reluVec_def (y : EuclideanSpace ℝ (Fin m)) :
    reluVec y = WithLp.toLp 2 (fun i ↦ max (y i) 0) := rfl
@[simp, grind =] theorem reluVec_apply (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    reluVec y i = max (y i) 0 := rfl
theorem reluVec_nonneg (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) : 0 ≤ reluVec y i :=
  le_max_right _ _
theorem self_le_reluVec (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) : y i ≤ reluVec y i :=
  le_max_left _ _
@[simp, grind =] theorem reluVec_zero : reluVec (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  ext i; simp
@[simp, grind =] theorem reluVec_reluVec (y : EuclideanSpace ℝ (Fin m)) :
    reluVec (reluVec y) = reluVec y := by ext i; simp
theorem reluVec_eq_self_iff {y : EuclideanSpace ℝ (Fin m)} :
    reluVec y = y ↔ ∀ i, 0 ≤ y i := by simp [PiLp.ext_iff]
theorem reluVec_eq_zero_iff {y : EuclideanSpace ℝ (Fin m)} :
    reluVec y = 0 ↔ ∀ i, y i ≤ 0 := by simp [PiLp.ext_iff]

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]; linarith
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]; linarith
  · simp [max_eq_left ha, max_eq_left hb]

theorem norm_reluVec_sub_le (y z : EuclideanSpace ℝ (Fin m)) :
    ‖reluVec y - reluVec z‖ ≤ ‖y - z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (y - z))]
  refine Real.sqrt_le_sqrt ?_; rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa only [PiLp.sub_apply, reluVec_apply, Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_max_zero_sub_max_zero_le (y i) (z i)) 2

theorem lipschitzWith_one_reluVec :
    LipschitzWith 1 (reluVec : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :=
  LipschitzWith.of_dist_le_mul fun y z ↦ by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using norm_reluVec_sub_le y z
theorem continuous_reluVec :
    Continuous (reluVec : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :=
  lipschitzWith_one_reluVec.continuous

private lemma max_zero_firmly_nonexpansive_real (a b : ℝ) :
    (max a 0 - max b 0) ^ 2 ≤ (a - b) * (max a 0 - max b 0) := by
  have ha : (a - max a 0) * max b 0 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_max_left a 0)) (le_max_right b 0)
  have ha0 : (a - max a 0) * max a 0 = 0 := by
    rcases le_total a 0 with h | h <;> [simp [max_eq_right h]; simp [max_eq_left h]]
  have hb : (b - max b 0) * max a 0 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_max_left b 0)) (le_max_right a 0)
  have hb0 : (b - max b 0) * max b 0 = 0 := by
    rcases le_total b 0 with h | h <;> [simp [max_eq_right h]; simp [max_eq_left h]]
  nlinarith

theorem reluVec_firmly_nonexpansive (z y : EuclideanSpace ℝ (Fin m)) :
    ‖reluVec z - reluVec y‖ ^ 2 ≤ ⟪z - y, reluVec z - reluVec y⟫ := by
  rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]; refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [PiLp.sub_apply, reluVec_apply, Real.norm_eq_abs, sq_abs, RCLike.inner_apply,
    conj_trivial, mul_comm] using max_zero_firmly_nonexpansive_real (z i) (y i)

theorem reluVec_eq_self_iff_kkt {k : ℝ} (hk : 0 < k) (ξ g : EuclideanSpace ℝ (Fin m)) :
    reluVec (ξ + k • g) = ξ ↔ (∀ i, g i ≤ 0) ∧ (∀ i, 0 ≤ ξ i) ∧ (∀ i, ξ i * g i = 0) := by
  rw [PiLp.ext_iff]; refine ⟨fun h ↦ ?_, fun ⟨hg, hξ, hcomp⟩ i ↦ ?_⟩
  · have hc : ∀ i, g i ≤ 0 ∧ 0 ≤ ξ i ∧ ξ i * g i = 0 := fun i ↦ by
      have hi := h i
      simp only [reluVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
      have hξi : 0 ≤ ξ i := hi ▸ le_max_right _ _
      have hki : ξ i + k * g i ≤ ξ i := (le_max_left _ _).trans_eq hi
      refine ⟨nonpos_of_mul_nonpos_right (by linarith : k * g i ≤ 0) hk, hξi, ?_⟩
      rcases eq_or_lt_of_le hξi with h0 | hpos
      · simp [← h0]
      · have hnn : 0 ≤ ξ i + k * g i := by
          by_contra hlt; rw [max_eq_right (not_le.mp hlt).le] at hi; linarith
        rw [max_eq_left hnn] at hi
        rw [(mul_eq_zero.mp (by linarith : k * g i = 0)).resolve_left hk.ne', mul_zero]
    exact ⟨fun i ↦ (hc i).1, fun i ↦ (hc i).2.1, fun i ↦ (hc i).2.2⟩
  · simp only [reluVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_ne (ξ i) 0 with h0 | hne
    · rw [h0, zero_add, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hk.le (hg i))]
    · rw [(mul_eq_zero.mp (hcomp i)).resolve_left hne, mul_zero, add_zero, max_eq_left (hξ i)]

theorem reluVec_eq_self_iff_inner {k : ℝ} (hk : 0 < k) (ξ g : EuclideanSpace ℝ (Fin m)) :
    reluVec (ξ + k • g) = ξ ↔ (∀ i, g i ≤ 0) ∧ (∀ i, 0 ≤ ξ i) ∧ ⟪ξ, g⟫ = 0 := by
  rw [reluVec_eq_self_iff_kkt hk]
  refine ⟨fun ⟨hg, hξ, hc⟩ ↦ ⟨hg, hξ, ?_⟩, fun ⟨hg, hξ, hin⟩ ↦ ⟨hg, hξ, fun i ↦ ?_⟩⟩
  · rw [PiLp.inner_apply]; exact Finset.sum_eq_zero fun i _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; rw [mul_comm, hc i]
  · rw [PiLp.inner_apply] at hin
    have hnonpos : ∀ j ∈ Finset.univ, inner ℝ (ξ j) (g j) ≤ 0 := fun j _ ↦ by
      simpa only [RCLike.inner_apply, conj_trivial] using
        mul_nonpos_of_nonpos_of_nonneg (hg j) (hξ j)
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hin i (Finset.mem_univ i)

theorem reluVec_constraint_bound_general {k : ℝ} (hk : 0 < k)
    (ξ₁ ξ₂ g₁ g₂ : EuclideanSpace ℝ (Fin m)) :
    ⟪g₁ - g₂, reluVec (ξ₂ + k • g₂) - reluVec (ξ₁ + k • g₁)⟫ ≤
      -(k⁻¹) * ‖reluVec (ξ₁ + k • g₁) - reluVec (ξ₂ + k • g₂)‖ ^ 2 +
        k⁻¹ * ⟪ξ₁ - ξ₂, reluVec (ξ₁ + k • g₁) - reluVec (ξ₂ + k • g₂)⟫ := by
  let r₁ := reluVec (ξ₁ + k • g₁); let r₂ := reluVec (ξ₂ + k • g₂)
  have hfirm := reluVec_firmly_nonexpansive (ξ₁ + k • g₁) (ξ₂ + k • g₂)
  rw [show (ξ₁ + k • g₁) - (ξ₂ + k • g₂) = (ξ₁ - ξ₂) + k • (g₁ - g₂) by module,
    inner_add_left, real_inner_smul_left] at hfirm
  change ‖r₁ - r₂‖ ^ 2 ≤ ⟪ξ₁ - ξ₂, r₁ - r₂⟫ + k * ⟪g₁ - g₂, r₁ - r₂⟫ at hfirm
  have hmul : k * ⟪g₁ - g₂, r₂ - r₁⟫ ≤ -(‖r₁ - r₂‖ ^ 2) + ⟪ξ₁ - ξ₂, r₁ - r₂⟫ := by
    rw [show r₂ - r₁ = -(r₁ - r₂) by abel, inner_neg_right, mul_neg]; linarith
  have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hk.le)
  rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul] at hdiv; linarith

theorem reluVec_constraint_bound {k : ℝ} (hk : 0 < k) {ξ₁ ξ₂ g₁ g₂ : EuclideanSpace ℝ (Fin m)}
    (hfix : reluVec (ξ₂ + k • g₂) = ξ₂) : ⟪g₁ - g₂, ξ₂ - reluVec (ξ₁ + k • g₁)⟫ ≤
      -(k⁻¹) * ‖reluVec (ξ₁ + k • g₁) - ξ₂‖ ^ 2 +
        k⁻¹ * ⟪ξ₁ - ξ₂, reluVec (ξ₁ + k • g₁) - ξ₂⟫ := by
  simpa only [hfix] using reluVec_constraint_bound_general hk ξ₁ ξ₂ g₁ g₂

theorem reluVec_lyapunov_combine (k : ℝ) (ξ₁ ξ₂ r : EuclideanSpace ℝ (Fin m)) :
    -(k⁻¹) * ‖r - ξ₂‖ ^ 2 + k⁻¹ * ⟪ξ₁ - ξ₂, r - ξ₂⟫ - k⁻¹ * ⟪ξ₁ - ξ₂, ξ₁ - r⟫ =
      -(k⁻¹) * ‖r - ξ₁‖ ^ 2 := by
  have hsub : ⟪ξ₁ - ξ₂, r - ξ₂⟫ - ⟪ξ₁ - ξ₂, ξ₁ - r⟫ = ‖r - ξ₂‖ ^ 2 - ‖r - ξ₁‖ ^ 2 := by
    have h1 : ⟪ξ₁ - r, (r - ξ₂) - (ξ₁ - r)⟫ = ⟪ξ₁ - r, r - ξ₂⟫ - ⟪ξ₁ - r, ξ₁ - r⟫ :=
      inner_sub_right _ _ _
    have h2 : ⟪r - ξ₂, (r - ξ₂) - (ξ₁ - r)⟫ = ⟪r - ξ₂, r - ξ₂⟫ - ⟪r - ξ₂, ξ₁ - r⟫ :=
      inner_sub_right _ _ _
    rw [← inner_sub_right, show ξ₁ - ξ₂ = (ξ₁ - r) + (r - ξ₂) by abel, inner_add_left, h1, h2,
      real_inner_comm (ξ₁ - r) (r - ξ₂), real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, norm_sub_rev r ξ₁]; ring
  rw [show -(k⁻¹) * ‖r - ξ₂‖ ^ 2 + k⁻¹ * ⟪ξ₁ - ξ₂, r - ξ₂⟫ - k⁻¹ * ⟪ξ₁ - ξ₂, ξ₁ - r⟫ =
    -(k⁻¹) * ‖r - ξ₂‖ ^ 2 + k⁻¹ * (⟪ξ₁ - ξ₂, r - ξ₂⟫ - ⟪ξ₁ - ξ₂, ξ₁ - r⟫) by ring, hsub]; ring

theorem exists_diag_secant_reluVec (y z : EuclideanSpace ℝ (Fin m)) :
    ∃ d : Fin m → ℝ, (∀ i, d i ∈ Set.Icc (0 : ℝ) 1) ∧
      reluVec y - reluVec z = (Matrix.diagonal d).toEuclideanLin (y - z) := by
  let d : Fin m → ℝ := fun i ↦
    if y i = z i then 0 else (max (y i) 0 - max (z i) 0) / (y i - z i)
  refine ⟨d, fun i ↦ ?_, ?_⟩
  · dsimp only [d]; split_ifs with h
    · exact ⟨le_rfl, zero_le_one⟩
    · have hlip := abs_max_zero_sub_max_zero_le (y i) (z i)
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have hneg : y i - z i < 0 := sub_neg.mpr hlt
        have hnp : max (y i) 0 - max (z i) 0 ≤ 0 := sub_nonpos.mpr (max_le_max hlt.le le_rfl)
        rw [abs_of_nonpos hnp, abs_of_neg hneg] at hlip
        exact ⟨div_nonneg_of_nonpos hnp hneg.le, (div_le_one_of_neg hneg).mpr (by linarith)⟩
      · have hpos : 0 < y i - z i := sub_pos.mpr hgt
        have hnn : 0 ≤ max (y i) 0 - max (z i) 0 := sub_nonneg.mpr (max_le_max hgt.le le_rfl)
        rw [abs_of_nonneg hnn, abs_of_pos hpos] at hlip
        exact ⟨div_nonneg hnn hpos.le, (div_le_one hpos).mpr hlip⟩
  · ext i; simp only [PiLp.sub_apply, reluVec_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, d]
    split_ifs with h <;> [simp [h]; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h)]]

theorem diag_posSemidef_and_le_one_of_mem_Icc {d : Fin m → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    (Matrix.diagonal d).PosSemidef ∧ Matrix.diagonal d ≤ (1 : Matrix (Fin m) (Fin m) ℝ) := by
  refine ⟨Matrix.PosSemidef.diagonal fun i ↦ (hd i).1, ?_⟩
  rw [Matrix.le_iff, ← Matrix.diagonal_one,
    show Matrix.diagonal (fun _ : Fin m ↦ (1 : ℝ)) - Matrix.diagonal d =
      Matrix.diagonal (fun i ↦ 1 - d i) by ext i j; by_cases hij : i = j <;> simp [hij]]
  exact Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hd i).2

/-- Smooth squared-ReLU penalty function `(1 / 2) * (max s 0) ^ 2`. -/
def halfSqRelu (s : ℝ) : ℝ := (1 / 2 : ℝ) * (max s 0) ^ 2
theorem halfSqRelu_def (s : ℝ) : halfSqRelu s = (1 / 2 : ℝ) * (max s 0) ^ 2 := rfl
theorem halfSqRelu_nonneg (s : ℝ) : 0 ≤ halfSqRelu s := by rw [halfSqRelu_def]; positivity
theorem halfSqRelu_of_nonpos {s : ℝ} (hs : s ≤ 0) : halfSqRelu s = 0 := by
  simp [halfSqRelu_def, max_eq_right hs]
theorem halfSqRelu_of_nonneg {s : ℝ} (hs : 0 ≤ s) : halfSqRelu s = (1 / 2 : ℝ) * s ^ 2 := by
  simp [halfSqRelu_def, max_eq_left hs]

theorem hasDerivAt_halfSqRelu (s : ℝ) : HasDerivAt halfSqRelu (max s 0) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [max_eq_right hs.le]; exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hs) fun _ ht ↦ halfSqRelu_of_nonpos ht.le)
  · rw [max_self, hasDerivAt_iff_isLittleO]; refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * c)] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    rw [halfSqRelu_of_nonpos le_rfl, sub_zero, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (halfSqRelu_nonneg t), halfSqRelu_def]
    have hmax : (max t 0) ^ 2 ≤ |t| ^ 2 := by
      rcases le_total t 0 with h | h <;> [simp [max_eq_right h, sq_nonneg];
        simp [max_eq_left h, abs_of_nonneg h]]
    calc (1 / 2 : ℝ) * (max t 0) ^ 2 ≤ (1 / 2 : ℝ) * |t| ^ 2 := by gcongr
      _ = ((1 / 2 : ℝ) * |t|) * |t| := by ring
      _ ≤ c * |t| := by gcongr; linarith
  · rw [max_eq_left hs.le]
    exact (((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring)).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hs) fun _ ht ↦
        halfSqRelu_of_nonneg ht.le)

@[simp, grind =] theorem deriv_halfSqRelu (s : ℝ) : deriv halfSqRelu s = max s 0 :=
  (hasDerivAt_halfSqRelu s).deriv
theorem differentiable_halfSqRelu : Differentiable ℝ halfSqRelu :=
  fun s ↦ (hasDerivAt_halfSqRelu s).differentiableAt
theorem contDiff_halfSqRelu : ContDiff ℝ 1 halfSqRelu := by
  refine contDiff_one_iff_deriv.mpr ⟨differentiable_halfSqRelu, ?_⟩
  convert (continuous_id.max continuous_const : Continuous fun s : ℝ ↦ max s 0) using 1
  ext s; exact deriv_halfSqRelu s
theorem convexOn_halfSqRelu : ConvexOn ℝ Set.univ halfSqRelu :=
  Monotone.convexOn_univ_of_deriv differentiable_halfSqRelu (fun _ _ hxy ↦ by
    simpa only [deriv_halfSqRelu] using max_le_max hxy le_rfl : Monotone (deriv halfSqRelu))

end ReLU

/-! ### 2. Jacobians, Strong Convexity, L-Smoothness, and Symmetric Secants -/

section JacobiansAndConvexity

section Jacobians
variable {n m : ℕ}

/-- Jacobian matrix of `φ` at `x`, whose `j`-th row is `gradient (fun y ↦ φ y j) x`. -/
def jacobianMatrix (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j i ↦ (gradient (fun y ↦ φ y j) x) i
theorem jacobianMatrix_def (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix φ x = Matrix.of fun j i ↦ (gradient (fun y ↦ φ y j) x) i := rfl
@[simp, grind =] theorem jacobianMatrix_apply
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) (i : Fin n) :
    jacobianMatrix φ x j i = (gradient (fun y ↦ φ y j) x) i := rfl

theorem jacobianMatrix_eq_fderiv_single (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) (i : Fin n) :
    jacobianMatrix φ x j i = fderiv ℝ (fun y ↦ φ y j) x (EuclideanSpace.single i 1) := by
  rw [jacobianMatrix_apply, ← inner_gradient_left, real_inner_comm,
    EuclideanSpace.inner_single_left]; simp

theorem jacobianMatrix_toEuclideanLin_apply_eq_inner
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    ((jacobianMatrix φ x).toEuclideanLin v) j = ⟪gradient (fun y ↦ φ y j) x, v⟫ := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    jacobianMatrix_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

@[simp] theorem jacobianMatrix_toEuclideanLin_apply
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ x)
    (v : EuclideanSpace ℝ (Fin n)) : (jacobianMatrix φ x).toEuclideanLin v = fderiv ℝ φ x v := by
  ext j; rw [jacobianMatrix_toEuclideanLin_apply_eq_inner, inner_gradient_left]
  change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) j) ∘ φ) x v = _
  rw [((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hφ.hasFDerivAt).fderiv]; rfl

theorem jacobianMatrix_toEuclideanLin_eq_fderiv
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ x) :
    (jacobianMatrix φ x).toEuclideanLin =
      (fderiv ℝ φ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :=
  LinearMap.ext fun v ↦ jacobianMatrix_toEuclideanLin_apply hφ v

theorem jacobianMatrix_transpose_toEuclideanLin_eq_sum
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin m)) :
    (jacobianMatrix φ x)ᵀ.toEuclideanLin c = ∑ j : Fin m, c j • gradient (fun y ↦ φ y j) x := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

theorem inner_transpose_jacobianMatrix_toEuclideanLin
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪(jacobianMatrix φ x)ᵀ.toEuclideanLin c, v⟫ = ⟪c, (jacobianMatrix φ x).toEuclideanLin v⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

theorem jacobianMatrix_transpose_mulVec
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ x)
    (c : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪(jacobianMatrix φ x)ᵀ.toEuclideanLin c, v⟫ = ⟪c, (fderiv ℝ φ x) v⟫ := by
  rw [inner_transpose_jacobianMatrix_toEuclideanLin, jacobianMatrix_toEuclideanLin_apply hφ]

theorem jacobianMatrix_linear (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : jacobianMatrix (fun y ↦ A.toEuclideanLin y - b) x = A := by
  let L := A.toEuclideanLin.toContinuousLinearMap
  have hfd : HasFDerivAt (fun y ↦ A.toEuclideanLin y - b) L x := L.hasFDerivAt.sub_const b
  ext j i
  have hj := congrArg (fun u : EuclideanSpace ℝ (Fin m) ↦ u j)
    (jacobianMatrix_toEuclideanLin_apply hfd.differentiableAt (EuclideanSpace.single i 1))
  rw [hfd.fderiv] at hj
  simpa [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hj

theorem continuousAt_jacobianMatrix_of_contDiffAt
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 1 φ x) :
    ContinuousAt (jacobianMatrix φ) x := by
  change ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ fun j i ↦ jacobianMatrix φ y j i) x
  rw [continuousAt_pi]; intro j; rw [continuousAt_pi]; intro i
  have hcomp : ContDiffAt ℝ 1 (fun y ↦ φ y j) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt).comp x hφ
  simp_rw [jacobianMatrix_eq_fderiv_single]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.continuousAt.comp
    (hcomp.continuousAt_fderiv (by norm_num))

theorem continuous_jacobianMatrix_of_contDiff
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hφ : ContDiff ℝ 1 φ) :
    Continuous (jacobianMatrix φ) :=
  continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_jacobianMatrix_of_contDiffAt hφ.contDiffAt

theorem continuousOn_jacobianMatrix_of_contDiffOn
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsOpen X) (hφ : ContDiffOn ℝ 1 φ X) :
    ContinuousOn (jacobianMatrix φ) X := fun _ hx ↦
  (continuousAt_jacobianMatrix_of_contDiffAt (hφ.contDiffAt (hX.mem_nhds hx))).continuousWithinAt

end Jacobians

section ConvexityAndHessians
variable {n : ℕ}

theorem hessianMatrix_toEuclideanLin_apply {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (v : EuclideanSpace ℝ (Fin n)) :
    (Optimization.hessianMatrix f x).toEuclideanLin v = fderiv ℝ (gradient f) x v := by
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsym := Optimization.hessianMatrix_isSymm hf
  have hrow : ∀ i j : Fin n, Optimization.hessianMatrix f x i j =
      (fderiv ℝ (gradient f) x (EuclideanSpace.single j 1)) i := fun i j ↦ by
    rw [← hsym.apply i j, Optimization.hessianMatrix_eq_fderiv_gradient hf2 j i]
  have hsum : ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) = v := by
    ext k; simp [EuclideanSpace.single, Pi.single_apply]
  have hmap : fderiv ℝ (gradient f) x v =
      ∑ j : Fin n, v j • fderiv ℝ (gradient f) x (EuclideanSpace.single j (1 : ℝ)) := by
    conv_lhs => rw [← hsum]; simp only [map_sum, map_smul]
  ext i; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hrow]
  rw [hmap]; simp [WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, mul_comm]

/-- `ρ`-strong convexity of `f : EuclideanSpace ℝ (Fin n) → ℝ` (`0 < ρ`). -/
def IsStronglyConvex (ρ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < ρ ∧ StrongConvexOn Set.univ ρ f
theorem isStronglyConvex_def (ρ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStronglyConvex ρ f = (0 < ρ ∧ StrongConvexOn Set.univ ρ f) := rfl
@[simp, grind =] theorem isStronglyConvex_iff {ρ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStronglyConvex ρ f ↔ 0 < ρ ∧ StrongConvexOn Set.univ ρ f := Iff.rfl
theorem isStronglyConvex_iff_convex_sub {ρ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStronglyConvex ρ f ↔ 0 < ρ ∧ ConvexOn ℝ Set.univ (fun x ↦ f x - ρ / 2 * ‖x‖ ^ 2) := by
  rw [isStronglyConvex_iff, strongConvexOn_iff_convex]
theorem IsStronglyConvex.pos {ρ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : IsStronglyConvex ρ f) : 0 < ρ := hc.1
theorem IsStronglyConvex.strongConvexOn {ρ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : IsStronglyConvex ρ f) : StrongConvexOn Set.univ ρ f := hc.2
theorem IsStronglyConvex.convexOn {ρ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : IsStronglyConvex ρ f) : ConvexOn ℝ Set.univ f :=
  strongConvexOn_zero.mp (hc.2.mono hc.1.le)
theorem IsStronglyConvex.strictConvexOn {ρ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : IsStronglyConvex ρ f) : StrictConvexOn ℝ Set.univ f := hc.2.strictConvexOn hc.1
theorem IsStronglyConvex.monotone_gradient {ρ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : IsStronglyConvex ρ f) (hf : Differentiable ℝ f) (x y : EuclideanSpace ℝ (Fin n)) :
    ρ * ‖x - y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫ :=
  TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hc.2
    (fun z ↦ (hf z).hasGradientAt.hasFDerivAt) x y

/-- `L`-smoothness of `f : EuclideanSpace ℝ (Fin n) → ℝ` (`0 < L` and `L`-Lipschitz gradient). -/
def IsLSmooth (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < L ∧ TauCeti.HasLipschitzGrad L f (gradient f)
theorem isLSmooth_def (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLSmooth L f = (0 < L ∧ TauCeti.HasLipschitzGrad L f (gradient f)) := rfl
@[simp, grind =] theorem isLSmooth_iff {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsLSmooth L f ↔ 0 < L ∧ TauCeti.HasLipschitzGrad L f (gradient f) := Iff.rfl
theorem IsLSmooth.pos {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hs : IsLSmooth L f) : 0 < L :=
  hs.1
theorem IsLSmooth.hasLipschitzGrad {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hs : IsLSmooth L f) : TauCeti.HasLipschitzGrad L f (gradient f) := hs.2
theorem IsLSmooth.differentiable {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hs : IsLSmooth L f) : Differentiable ℝ f := fun x ↦ (hs.2.hasFDerivAt x).differentiableAt
theorem IsLSmooth.hasFDerivAt {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hs : IsLSmooth L f) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x := hs.2.hasFDerivAt x
theorem IsLSmooth.lipschitz_gradient {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hs : IsLSmooth L f) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := hs.2.lipschitz x y
theorem IsLSmooth.continuous_gradient {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hs : IsLSmooth L f) : Continuous (gradient f) := hs.2.continuous_grad
theorem IsLSmooth.contDiff_one {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hs : IsLSmooth L f) : ContDiff ℝ 1 f :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨fun x ↦ innerSL ℝ (gradient f x),
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp hs.continuous_gradient,
    hs.hasFDerivAt⟩
theorem IsStronglyConvex.le_of_isLSmooth [NeZero n] {ρ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : IsStronglyConvex ρ f) (hs : IsLSmooth L f) : ρ ≤ L :=
  hc.strongConvexOn.le_of_hasLipschitzGrad hs.hasLipschitzGrad

private lemma tendsto_slope_grad_line {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (gradient f (x + t • v) - gradient f x)) (𝓝[>] 0)
      (𝓝 ((Optimization.hessianMatrix f x).toEuclideanLin v)) := by
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfgrad : DifferentiableAt ℝ (gradient f) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.differentiableAt.comp x hf2
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hfd : HasFDerivAt (gradient f) (fderiv ℝ (gradient f) x) (x + (0 : ℝ) • v) := by
    simpa using hfgrad.hasFDerivAt
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp (hfd.comp_hasDerivAt 0 hline)).mono_left
    (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht)))
  rw [hessianMatrix_toEuclideanLin_apply hf v]
  simpa only [Function.comp_def, zero_smul, add_zero, zero_add] using hslope

private lemma tendsto_inner_slope_grad_line {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x u : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    Tendsto (fun t : ℝ ↦ ⟪u, t⁻¹ • (gradient f (x + t • u) - gradient f x)⟫) (𝓝[>] 0)
      (𝓝 ⟪u, (Optimization.hessianMatrix f x).toEuclideanLin u⟫) :=
  ((continuous_const.inner (𝕜 := ℝ) continuous_id :
    Continuous fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪u, w⟫)).continuousAt.tendsto.comp
    (tendsto_slope_grad_line hf)

theorem posSemidef_hessianMatrix_of_convexOn {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hconv : ConvexOn ℝ Set.univ f)
    (hf₁ : ∀ y, DifferentiableAt ℝ f y) (hf₂ : ContDiffAt ℝ 2 f x) :
    (Optimization.hessianMatrix f x).PosSemidef := by
  have hsc : StrongConvexOn Set.univ 0 f := strongConvexOn_zero.mpr hconv
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Optimization.hessianMatrix_isSymm hf₂), fun v ↦ ?_⟩
  rw [star_trivial]; set u := WithLp.toLp 2 v
  have heq : v ⬝ᵥ Optimization.hessianMatrix f x *ᵥ v =
      ⟪u, (Optimization.hessianMatrix f x).toEuclideanLin u⟫ := by
    change v ⬝ᵥ Optimization.hessianMatrix f x *ᵥ v =
      ⟪u, WithLp.toLp 2 (Optimization.hessianMatrix f x *ᵥ u.ofLp)⟫
    simp [u, PiLp.inner_apply, dotProduct, mul_comm]
  rw [heq]; refine ge_of_tendsto (tendsto_inner_slope_grad_line hf₂)
    (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  have hmono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hsc
    (fun z ↦ (hf₁ z).hasGradientAt.hasFDerivAt) (x + t • u) x
  rw [zero_mul, add_sub_cancel_left, real_inner_smul_right] at hmono
  rw [real_inner_smul_right, real_inner_comm]
  exact mul_nonneg (inv_nonneg.mpr ht.le) (nonneg_of_mul_nonneg_right hmono ht)

theorem smul_one_le_hessianMatrix_of_isStronglyConvex {ρ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hc : IsStronglyConvex ρ f)
    (hf₁ : ∀ y, DifferentiableAt ℝ f y) (hf₂ : ContDiffAt ℝ 2 f x) :
    ρ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Optimization.hessianMatrix f x := by
  rw [Matrix.le_iff_forall_inner_toEuclideanLin_le
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul ρ))
    (Matrix.isHermitian_iff_isSymm.mpr (Optimization.hessianMatrix_isSymm hf₂))]
  intro u; have h1 : (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin u = ρ • u := by
    ext i; simp [Matrix.toEuclideanLin]
  rw [h1, real_inner_smul_right, real_inner_self_eq_norm_sq]
  refine ge_of_tendsto (tendsto_inner_slope_grad_line hf₂)
    (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  have hmono := hc.monotone_gradient hf₁ (x + t • u) x
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
    real_inner_smul_right, real_inner_comm] at hmono
  have hdiv := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr ht.le)
  rw [show t⁻¹ * (ρ * (t ^ 2 * ‖u‖ ^ 2)) = t * (ρ * ‖u‖ ^ 2) by field_simp [ht.ne'],
    show t⁻¹ * (t * ⟪u, gradient f (x + t • u) - gradient f x⟫) =
      ⟪u, gradient f (x + t • u) - gradient f x⟫ by field_simp [ht.ne']] at hdiv
  have hdiv2 := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr ht.le)
  rwa [show t⁻¹ * (t * (ρ * ‖u‖ ^ 2)) = ρ * ‖u‖ ^ 2 by field_simp [ht.ne'],
    ← real_inner_smul_right] at hdiv2

theorem hessianMatrix_le_smul_one_of_isLSmooth {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hs : IsLSmooth L f) (hf₂ : ContDiffAt ℝ 2 f x) :
    Optimization.hessianMatrix f x ≤ L • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.le_iff_forall_inner_toEuclideanLin_le
    (Matrix.isHermitian_iff_isSymm.mpr (Optimization.hessianMatrix_isSymm hf₂))
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul L))]
  intro u; have h1 : (L • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin u = L • u := by
    ext i; simp [Matrix.toEuclideanLin]
  rw [h1, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm_lim := continuous_norm.continuousAt.tendsto.comp (tendsto_slope_grad_line (v := u) hf₂)
  have hnorm_le : ‖(Optimization.hessianMatrix f x).toEuclideanLin u‖ ≤ L * ‖u‖ := by
    refine le_of_tendsto hnorm_lim (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
    have hlip := hs.lipschitz_gradient (x + t • u) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hlip
    dsimp only [Function.comp_def]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    calc t⁻¹ * ‖gradient f (x + t • u) - gradient f x‖
      _ ≤ t⁻¹ * (L * (t * ‖u‖)) := mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr ht.le)
      _ = L * ‖u‖ := by field_simp [ht.ne']
  calc ⟪u, (Optimization.hessianMatrix f x).toEuclideanLin u⟫
    _ ≤ ‖u‖ * ‖(Optimization.hessianMatrix f x).toEuclideanLin u‖ := real_inner_le_norm _ _
    _ ≤ ‖u‖ * (L * ‖u‖) := mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg u)
    _ = L * ‖u‖ ^ 2 := by ring

private lemma exists_symm_secant_aux {e₁ e₂ u g : EuclideanSpace ℝ (Fin n)} {ρ L α β : ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ ^ 2 ≤ 1) (he₁₂ : ⟪e₁, e₂⟫ = 0) (hρL : ρ ≤ L)
    (hαβ : α ^ 2 + β ^ 2 ≤ ((L - ρ) / 2) ^ 2) (hu_e₁ : ⟪e₁, u⟫ = ‖u‖) (hu_e₂ : ⟪e₂, u⟫ = 0)
    (hg_eq : ((ρ + L) / 2) • u + (α * ‖u‖) • e₁ + (β * ‖u‖) • e₂ = g) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B.IsSymm ∧
      ρ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ B ∧ B ≤ L • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      B.toEuclideanLin u = g := by
  let c := (ρ + L) / 2; let r := (L - ρ) / 2
  have hr_nn : 0 ≤ r := div_nonneg (sub_nonneg.mpr hρL) zero_le_two
  let L_map : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun z ↦ c • z + (α * ⟪e₁, z⟫ + β * ⟪e₂, z⟫) • e₁ +
        (β * ⟪e₁, z⟫ - α * ⟪e₂, z⟫) • e₂
      map_add' := fun _ _ ↦ by simp only [inner_add_right, smul_add]; module
      map_smul' := fun _ _ ↦ by simp only [real_inner_smul_right, RingHom.id_apply]; module }
  let B := Matrix.toEuclideanLin.symm L_map
  have hBL : B.toEuclideanLin = L_map := Matrix.toEuclideanLin.apply_symm_apply L_map
  have hL_symm : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), ⟪y₁, L_map y₂⟫ = ⟪y₂, L_map y₁⟫ := fun y₁ y₂ ↦
    by simp only [L_map, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right, real_inner_smul_right]
       rw [real_inner_comm y₂ y₁, real_inner_comm e₁ y₁, real_inner_comm e₂ y₁,
         real_inner_comm e₁ y₂, real_inner_comm e₂ y₂]; ring
  have hB_symm : B.IsSymm := by
    have hsingle : ∀ p q : Fin n,
        B p q = ⟪EuclideanSpace.single p (1 : ℝ), L_map (EuclideanSpace.single q 1)⟫ :=
      fun p q ↦ by rw [← hBL]; simp [EuclideanSpace.inner_single_left, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply]
    ext j i; rw [Matrix.transpose_apply, hsingle i j, hsingle j i, hL_symm]
  have hB_herm : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB_symm
  have hBu : B.toEuclideanLin u = g := by
    rw [hBL]; dsimp only [L_map, LinearMap.coe_mk, AddHom.coe_mk]
    simpa only [hu_e₁, hu_e₂, mul_zero, add_zero, sub_zero] using hg_eq
  have hquad : ∀ z : EuclideanSpace ℝ (Fin n),
      ρ * ‖z‖ ^ 2 ≤ ⟪z, B.toEuclideanLin z⟫ ∧ ⟪z, B.toEuclideanLin z⟫ ≤ L * ‖z‖ ^ 2 := fun z ↦ by
    let a := ⟪e₁, z⟫; let b := ⟪e₂, z⟫
    have hbes : a ^ 2 + b ^ 2 ≤ ‖z‖ ^ 2 := by
      have hnn : 0 ≤ ‖z - a • e₁ - b • e₂‖ ^ 2 := sq_nonneg _
      have hexp : ‖z - a • e₁ - b • e₂‖ ^ 2 =
          ‖z‖ ^ 2 - a ^ 2 - 2 * b ^ 2 + b ^ 2 * ‖e₂‖ ^ 2 := by
        rw [norm_sub_sq_real (z - a • e₁) (b • e₂), norm_sub_sq_real z (a • e₁), inner_sub_left,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
          norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
          sq_abs, he₁, one_pow, mul_one, show ⟪z, e₁⟫ = a from real_inner_comm e₁ z,
          show ⟪z, e₂⟫ = b from real_inner_comm e₂ z, he₁₂]
        change ‖z‖ ^ 2 - 2 * (a * a) + a ^ 2 - 2 * (b * b - b * (a * 0)) + b ^ 2 * ‖e₂‖ ^ 2 = _
        ring
      rw [hexp] at hnn; nlinarith [sq_nonneg b]
    have hcs : (α * (a ^ 2 - b ^ 2) + β * (2 * a * b)) ^ 2 ≤ (r * ‖z‖ ^ 2) ^ 2 := by
      have h1 : (α * (a ^ 2 - b ^ 2) + β * (2 * a * b)) ^ 2 ≤
          (α ^ 2 + β ^ 2) * ((a ^ 2 - b ^ 2) ^ 2 + (2 * a * b) ^ 2) := by
        nlinarith [sq_nonneg (α * (2 * a * b) - β * (a ^ 2 - b ^ 2))]
      calc (α * (a ^ 2 - b ^ 2) + β * (2 * a * b)) ^ 2
        _ ≤ (α ^ 2 + β ^ 2) * (a ^ 2 + b ^ 2) ^ 2 := by
            rw [show (a ^ 2 + b ^ 2) ^ 2 = (a ^ 2 - b ^ 2) ^ 2 + (2 * a * b) ^ 2 by ring]; exact h1
        _ ≤ r ^ 2 * (‖z‖ ^ 2) ^ 2 := mul_le_mul hαβ
            (pow_le_pow_left₀ (by positivity) hbes 2) (by positivity) (sq_nonneg r)
        _ = (r * ‖z‖ ^ 2) ^ 2 := by ring
    have habs := abs_le.mp (abs_le.mpr (abs_le_of_sq_le_sq' hcs (mul_nonneg hr_nn (sq_nonneg _))))
    have hinner : ⟪z, B.toEuclideanLin z⟫ =
        c * ‖z‖ ^ 2 + (α * (a ^ 2 - b ^ 2) + β * (2 * a * b)) := by
      rw [hBL]; dsimp only [L_map, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq,
        show ⟪z, e₁⟫ = a from real_inner_comm e₁ z,
        show ⟪z, e₂⟫ = b from real_inner_comm e₂ z]; ring
    rw [hinner]; exact ⟨by dsimp only [c, r] at *; nlinarith, by dsimp only [c, r] at *; nlinarith⟩
  refine ⟨B, hB_symm, ?_, ?_, hBu⟩
  · rw [Matrix.le_iff_forall_inner_toEuclideanLin_le
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul ρ)) hB_herm]
    intro z; have hz1 : (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin z = ρ • z := by
      ext i; simp [Matrix.toEuclideanLin]
    rw [hz1, real_inner_smul_right, real_inner_self_eq_norm_sq]; exact (hquad z).1
  · rw [Matrix.le_iff_forall_inner_toEuclideanLin_le
      hB_herm (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul L))]
    intro z; have hz1 : (L • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin z = L • z := by
      ext i; simp [Matrix.toEuclideanLin]
    rw [hz1, real_inner_smul_right, real_inner_self_eq_norm_sq]; exact (hquad z).2

theorem exists_symm_secant_of_isStronglyConvex_of_isLSmooth {ρ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hc : IsStronglyConvex ρ f) (hs : IsLSmooth L f)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B.IsSymm ∧
      ρ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ B ∧ B ≤ L • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      B.toEuclideanLin (x - y) = gradient f x - gradient f y := by
  by_cases hxy : x = y
  · subst hxy; by_cases hn : n = 0
    · subst hn; refine ⟨0, Matrix.isSymm_zero, ?_, ?_, by simp⟩
      · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
        exact ⟨Matrix.isHermitian_zero.sub (Matrix.isHermitian_iff_isSymm.mpr
          (Matrix.isSymm_one.smul ρ)), fun v ↦ by simp [Subsingleton.elim v 0]⟩
      · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
        exact ⟨(Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul L)).sub
          Matrix.isHermitian_zero, fun v ↦ by simp [Subsingleton.elim v 0]⟩
    · have : NeZero n := ⟨hn⟩; have hρL : ρ ≤ L := hc.le_of_isLSmooth hs
      refine ⟨((ρ + L) / 2) • 1, Matrix.isSymm_one.smul _, ?_, ?_, by simp⟩
      · rw [Matrix.le_iff, ← sub_smul]; exact Matrix.PosSemidef.one.smul (by linarith)
      · rw [Matrix.le_iff, ← sub_smul]; exact Matrix.PosSemidef.one.smul (by linarith)
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨x, y, hxy⟩⟩
    have hρL : ρ ≤ L := hc.strongConvexOn.le_of_hasLipschitzGrad hs.hasLipschitzGrad
    let u := x - y; have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let g := gradient f x - gradient f y; let c := (ρ + L) / 2; let r := (L - ρ) / 2
    let w := g - c • u
    have hnes := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad hc.pos hs.pos
      hc.strongConvexOn hs.hasLipschitzGrad x y
    change ρ * L / (ρ + L) * ‖u‖ ^ 2 + 1 / (ρ + L) * ‖g‖ ^ 2 ≤ ⟪g, u⟫ at hnes
    have hρL_pos : 0 < ρ + L := add_pos hc.pos hs.pos
    have hnes_mul := mul_le_mul_of_nonneg_left hnes hρL_pos.le
    rw [show (ρ + L) * (ρ * L / (ρ + L) * ‖u‖ ^ 2 + 1 / (ρ + L) * ‖g‖ ^ 2) =
      ρ * L * ‖u‖ ^ 2 + ‖g‖ ^ 2 by field_simp [hρL_pos.ne']] at hnes_mul
    have hw_sq : ‖w‖ ^ 2 ≤ (r * ‖u‖) ^ 2 := by
      have hexp : ‖w‖ ^ 2 = ‖g‖ ^ 2 - 2 * c * ⟪g, u⟫ + c ^ 2 * ‖u‖ ^ 2 := by
        dsimp only [w]; rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg (by dsimp only [c]; positivity), mul_pow]; ring
      rw [hexp, mul_pow, show r ^ 2 = c ^ 2 - ρ * L by dsimp only [c, r]; ring]
      linarith [hnes_mul, show (ρ + L) * ⟪g, u⟫ = 2 * c * ⟪g, u⟫ by dsimp only [c]; ring]
    let e₁ := ‖u‖⁻¹ • u
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, norm_smul, inv_mul_cancel₀ hu_pos.ne']
    have he₁_sq : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
    let w_perp := w - ⟪w, e₁⟫ • e₁
    have hwe₁ : ⟪e₁, w_perp⟫ = 0 := by dsimp only [w_perp]; rw [inner_sub_right,
      real_inner_smul_right, he₁_sq, mul_one, real_inner_comm, sub_self]
    have hw_pyth : ‖w‖ ^ 2 = ⟪w, e₁⟫ ^ 2 + ‖w_perp‖ ^ 2 := by
      conv_lhs => rw [show w = ⟪w, e₁⟫ • e₁ + w_perp by dsimp only [w_perp]; abel]
      rw [norm_add_sq_real, real_inner_smul_left, hwe₁, mul_zero, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he₁_norm, one_pow, mul_one]
    let e₂ : EuclideanSpace ℝ (Fin n) := if w_perp = 0 then 0 else ‖w_perp‖⁻¹ • w_perp
    have he₁₂ : ⟪e₁, e₂⟫ = 0 := by
      dsimp only [e₂]; split_ifs with h0 <;> [simp; rw [real_inner_smul_right, hwe₁, mul_zero]]
    have he₂_norm_sq : ‖e₂‖ ^ 2 ≤ 1 := by
      dsimp only [e₂]; split_ifs with h0
      · norm_num
      · have hp : 0 < ‖w_perp‖ := norm_pos_iff.mpr h0
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne', one_pow]
    let α := ⟪w, e₁⟫ / ‖u‖; let β := ‖w_perp‖ / ‖u‖
    have hαβ : α ^ 2 + β ^ 2 ≤ r ^ 2 := by
      have hmul : (α ^ 2 + β ^ 2) * ‖u‖ ^ 2 ≤ r ^ 2 * ‖u‖ ^ 2 := by
        rw [show (α ^ 2 + β ^ 2) * ‖u‖ ^ 2 = ⟪w, e₁⟫ ^ 2 + ‖w_perp‖ ^ 2 by
          dsimp only [α, β]; field_simp [hu_pos.ne'], ← hw_pyth]; exact hw_sq.trans_eq (by ring)
      exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hu_pos)
    have hu_e₁ : ⟪e₁, u⟫ = ‖u‖ := by dsimp only [e₁]; rw [real_inner_smul_left,
      real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ hu_pos.ne', one_mul]
    have hu_e₂ : ⟪e₂, u⟫ = 0 := by
      conv_lhs => rw [show u = ‖u‖ • e₁ by
        dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]]
      rw [real_inner_smul_right, real_inner_comm, he₁₂, mul_zero]
    have hperp_eq : ‖w_perp‖ • e₂ = w_perp := by
      dsimp only [e₂]; split_ifs with h0
      · simp [h0]
      · rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr h0).ne', one_smul]
    have hg_eq : c • u + (α * ‖u‖) • e₁ + (β * ‖u‖) • e₂ = g := by
      rw [show α * ‖u‖ = ⟪w, e₁⟫ from div_mul_cancel₀ _ hu_pos.ne',
        show β * ‖u‖ = ‖w_perp‖ from div_mul_cancel₀ _ hu_pos.ne', hperp_eq]
      dsimp only [w, w_perp]; abel
    exact exists_symm_secant_aux he₁_norm he₂_norm_sq he₁₂ hρL hαβ hu_e₁ hu_e₂ hg_eq

end ConvexityAndHessians

end JacobiansAndConvexity

end
end Papers.arxiv_2609_31086
