module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Tang, Jun Dong, "Accelerated
   Convergence of a Second-Order Dynamical System and its Application to Splitting Algorithms
   for Comonotone Inclusions", arXiv:2609.02479, https://arxiv.org/abs/2609.02479. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_02479.Algorithm

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Problem Formulations: Split Feasibility and $\ell_1$-Regularized Least Squares

This module formalizes under standard Lean axioms the analytical problem formulations and
admissibility of the discrete parameter schedules from Section 5.2 (Experiments I–II, Examples 1–2)
of `arXiv:2609.02479`:

1. **Split Feasibility Problem (SFP, Experiment I)**: Hilbert-space reformulation of
   $x \in C,\; T x \in Q$ as the monotone inclusion $0 \in N_C(x) + T^*(I - P_Q)(T x)$,
   maximal $0$-comonotonicity of $N_C$, $\|T\|^{-2}$-cocoercivity of $T^*(I - P_Q)T$,
   zero-set equivalence, and admissibility of the Experiment I parameter schedule.
2. **$\ell_1$-Regularized Least Squares (LASSO & Image Deblurring, Experiment II)**: Fréchet
   gradient and $\|A_{\mathrm{lin}}^* A_{\mathrm{lin}}\|^{-1}$-cocoercivity of
   $A_{\mathrm{lin}}^*(A_{\mathrm{lin}} x - b)$, convexity and continuity of $\mu\|\cdot\|_1$,
   maximal $0$-comonotonicity of $\partial(\mu\|\cdot\|_1)$, closed-form coordinatewise soft
   thresholding resolvent $J_{\gamma\partial(\mu\|\cdot\|_1)}$, Fermat optimality equivalence,
   and admissibility of both the LASSO (Example 1) and image-deblurring (Example 2) parameter
   schedules.

## Main declarations

- `Papers.«arxiv-2609.02479».sfpOperatorB`, `isMaximalRhoComonotone_convexNormalCone`,
  `isCocoercive_sfpOperatorB`, `mem_sfp_iff_mem_zeroSet`,
  `isAdmissibleDIHFBSParams_sfp_of_gt_half`, `isAdmissibleDIHFBSParams_sfp_example`,
  `isAdmissibleDIHFBSParams_sfp_operator`
- `Papers.«arxiv-2609.02479».leastSquaresGrad`, `hasGradientAt_half_norm_sq_sub`,
  `isCocoercive_leastSquaresGrad`, `l1Regularizer`,
  `isMaximalRhoComonotone_subdifferential_l1Regularizer`, `scalarSoftThresh`,
  `resolvent_subdifferential_l1Regularizer_apply`, `mem_zeroSet_lasso_iff_isMinOn`,
  `isAdmissibleDIHFBSParams_lasso_example`, `isAdmissibleDIHFBSParams_deblurring_example`

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.02479`):
- Section 5.2, Experiment I (SFP, lines 1053–1063): `sfpOperatorB`,
  `isMaximalRhoComonotone_convexNormalCone`, `isCocoercive_sfpOperatorB`,
  `mem_sfp_iff_mem_zeroSet`, `isAdmissibleDIHFBSParams_sfp_of_gt_half`,
  `isAdmissibleDIHFBSParams_sfp_example`, `isAdmissibleDIHFBSParams_sfp_operator`.
- Section 5.2, Experiment II, Examples 1–2 (LASSO & Image Deblurring, lines 1072–1115):
  `leastSquaresGrad`, `hasGradientAt_half_norm_sq_sub`, `isCocoercive_leastSquaresGrad`,
  `l1Regularizer`, `isMaximalRhoComonotone_subdifferential_l1Regularizer`, `scalarSoftThresh`,
  `resolvent_subdifferential_l1Regularizer_apply`, `mem_zeroSet_lasso_iff_isMinOn`,
  `isAdmissibleDIHFBSParams_lasso_example`, `isAdmissibleDIHFBSParams_deblurring_example`.

-/

@[expose] public section

open Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2609_02479

/-! ### 1. Split Feasibility Problem (SFP) Formulation -/

section SplitFeasibility

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- The single-valued gradient operator $B(x) = T^*(I - P_Q)(T x)$ of the Split Feasibility
Problem penalty $\frac{1}{2}\| (I - P_Q)(T x) \|^2$. -/
noncomputable def sfpOperatorB (T : H₁ →L[ℝ] H₂) (Q : Set H₂) (x : H₁) : H₁ :=
  T.adjoint (T x - Metric.nearestPointProj Q (T x))

/-- Definitional unfolding of `sfpOperatorB`. -/
theorem sfpOperatorB_def (T : H₁ →L[ℝ] H₂) (Q : Set H₂) (x : H₁) :
    sfpOperatorB T Q x = T.adjoint (T x - Metric.nearestPointProj Q (T x)) := rfl

/-- Evaluation formula for `sfpOperatorB`. -/
@[simp, grind =] theorem sfpOperatorB_apply (T : H₁ →L[ℝ] H₂) (Q : Set H₂) (x : H₁) :
    sfpOperatorB T Q x = T.adjoint (T x - Metric.nearestPointProj Q (T x)) := rfl

/-- The convex normal cone $N_C$ of a nonempty closed convex set $C \subseteq H_1$ is maximally
$0$-comonotone (i.e., maximally monotone). -/
theorem isMaximalRhoComonotone_convexNormalCone {C : Set H₁}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    IsMaximalRhoComonotone 0 (VariationalAnalysis.convexNormalCone C) :=
  isMaximalRhoComonotone_zero_iff.mpr
    (MonotoneOperator.isMaximalMonotone_convexNormalCone hC_ne hC_closed hC_conv)

/-- **Cocoercivity of the SFP gradient operator**: for any nonempty closed convex set
$Q \subseteq H_2$ and bounded linear operator $T : H_1 \to_L H_2$ with $T \ne 0$, the operator
$B(x) = T^*(I - P_Q)(T x)$ is $\|T\|^{-2}$-cocoercive. -/
theorem isCocoercive_sfpOperatorB {Q : Set H₂}
    (hQ_ne : Q.Nonempty) (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q)
    {T : H₁ →L[ℝ] H₂} (hT : T ≠ 0) :
    IsCocoercive (‖T‖ ^ 2)⁻¹ (sfpOperatorB T Q) := by
  have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hP_firm : IsFirmlyNonexpansive (Metric.nearestPointProj Q) := by
    have heq : Metric.nearestPointProj Q =
        MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone Q) 1 := by
      funext y
      exact (MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj
        hQ_ne hQ_closed hQ_conv zero_lt_one y).symm
    rw [heq]
    exact (MonotoneOperator.isMaximalMonotone_convexNormalCone
      hQ_ne hQ_closed hQ_conv).isFirmlyNonexpansive_resolvent zero_lt_one
  have hIP_coco := isFirmlyNonexpansive_iff_isCocoercive_one.mp
    (isFirmlyNonexpansive_sub_id_iff.mpr hP_firm)
  rw [isCocoercive_iff] at hIP_coco ⊢
  intro x y
  simp only [sfpOperatorB_apply, ← map_sub]
  have h1 := hIP_coco (T x) (T y)
  simp only [one_mul] at h1
  have hinner : ⟪T.adjoint ((T x - Metric.nearestPointProj Q (T x)) -
        (T y - Metric.nearestPointProj Q (T y))), x - y⟫_ℝ =
      ⟪(T x - Metric.nearestPointProj Q (T x)) -
        (T y - Metric.nearestPointProj Q (T y)), T x - T y⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, map_sub]
  have hnorm_adj : ‖T.adjoint ((T x - Metric.nearestPointProj Q (T x)) -
        (T y - Metric.nearestPointProj Q (T y)))‖ ≤
      ‖T‖ * ‖(T x - Metric.nearestPointProj Q (T x)) -
        (T y - Metric.nearestPointProj Q (T y))‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  have hsq : ‖T.adjoint ((T x - Metric.nearestPointProj Q (T x)) -
        (T y - Metric.nearestPointProj Q (T y)))‖ ^ 2 ≤
      ‖T‖ ^ 2 * ‖(T x - Metric.nearestPointProj Q (T x)) -
        (T y - Metric.nearestPointProj Q (T y))‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm_adj 2
  rw [hinner, inv_mul_le_iff₀ (sq_pos_of_pos hT_pos)]
  exact hsq.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖T‖))

/-- **Zero-set equivalence for the Split Feasibility Problem**: when the solution set
$\{x \in C \mid T x \in Q\}$ is nonempty, a point $x \in H_1$ solves the SFP ($x \in C$ and
$T x \in Q$) if and only if $0 \in N_C(x) + T^*(I - P_Q)(T x)$. -/
theorem mem_sfp_iff_mem_zeroSet {C : Set H₁} {Q : Set H₂}
    (hQ_ne : Q.Nonempty) (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q)
    (T : H₁ →L[ℝ] H₂) (hfeas : ∃ x₀ ∈ C, T x₀ ∈ Q) (x : H₁) :
    (x ∈ C ∧ T x ∈ Q) ↔
      x ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (VariationalAnalysis.convexNormalCone C)
          (MonotoneOperator.ofFun (sfpOperatorB T Q))) := by
  have hunp : ∀ z : H₂, z ∈ Metric.unpSet Q := fun z ↦ by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hQ_ne hQ_closed hQ_conv]; trivial
  have hproj_eq_iff : ∀ z : H₂, Metric.nearestPointProj Q z = z ↔ z ∈ Q := fun z ↦
    ⟨fun h ↦ h ▸ Metric.nearestPointProj_mem_of_mem_unpSet (hunp z),
      fun hz ↦ (Metric.eq_nearestPointProj_of_mem_unpSet (hunp z) (by simp [hz])).symm⟩
  rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
  constructor
  · rintro ⟨hxC, hTxQ⟩
    have hB0 : sfpOperatorB T Q x = 0 := by
      rw [sfpOperatorB_apply, (hproj_eq_iff (T x)).mpr hTxQ, sub_self, map_zero]
    exact ⟨0, VariationalAnalysis.zero_mem_convexNormalCone hxC, 0, hB0.symm, add_zero 0⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    have hu_eq : u = -sfpOperatorB T Q x := by
      have hv_eq : v = sfpOperatorB T Q x := hv
      rw [hv_eq] at huv; exact eq_neg_of_add_eq_zero_left huv
    rw [hu_eq, VariationalAnalysis.mem_convexNormalCone_iff] at hu
    refine ⟨hu.1, ?_⟩
    obtain ⟨x₀, hx₀C, hTx₀Q⟩ := hfeas
    have hnorm2 : 0 ≤ ⟪sfpOperatorB T Q x, x₀ - x⟫_ℝ := by
      simpa only [inner_neg_left, neg_nonpos] using hu.2 x₀ hx₀C
    rw [sfpOperatorB_apply, ContinuousLinearMap.adjoint_inner_left, map_sub] at hnorm2
    have hnormal : ⟪T x - Metric.nearestPointProj Q (T x),
        T x₀ - Metric.nearestPointProj Q (T x)⟫_ℝ ≤ 0 :=
      (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
        hQ_ne hQ_closed hQ_conv (T x)).2 (T x₀) hTx₀Q
    have hdecomp : ⟪T x - Metric.nearestPointProj Q (T x), T x₀ - T x⟫_ℝ =
        ⟪T x - Metric.nearestPointProj Q (T x), T x₀ - Metric.nearestPointProj Q (T x)⟫_ℝ -
        ‖T x - Metric.nearestPointProj Q (T x)‖ ^ 2 := by
      rw [show T x₀ - T x = (T x₀ - Metric.nearestPointProj Q (T x)) -
            (T x - Metric.nearestPointProj Q (T x)) by abel,
        inner_sub_right, real_inner_self_eq_norm_sq]
    have hzero : T x - Metric.nearestPointProj Q (T x) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    exact (hproj_eq_iff (T x)).mp (sub_eq_zero.mp hzero).symm

end SplitFeasibility

section SplitFeasibilitySchedule

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Admissibility of the Split Feasibility Problem parameter schedule**: for $\rho = 0$ and
any cocoercivity constant $\nu > 1/2$, the discrete schedule
$\delta_0 = 1/10$, $\delta_n = \min(1/2,\, (1/10)/n^{3.93})$ ($n \ge 1$),
$\theta_0 = 42/100$, $\theta_n = (42/100)/n$ ($n \ge 1$),
$\phi_n = 9/10$, $\psi_n = 4/10$, and $\gamma_n = 1$ satisfies `IsAdmissibleDIHFBSParams 0 ν`. -/
theorem isAdmissibleDIHFBSParams_sfp_of_gt_half {ν : ℝ} (hν : 1 / 2 < ν) :
    IsAdmissibleDIHFBSParams 0 ν
      (fun n ↦ if n = 0 then 1 / 10 else min (1 / 2) ((1 / 10) / (n : ℝ) ^ (393 / 100 : ℝ)))
      (fun n ↦ if n = 0 then 42 / 100 else (42 / 100) / (n : ℝ))
      (fun _ ↦ 9 / 10)
      (fun _ ↦ 4 / 10)
      (fun _ ↦ 1) := by
  have hθ : ∀ n : ℕ,
      (if n = 0 then (42 / 100 : ℝ) else (42 / 100) / (n : ℝ)) ∈ Set.Icc 0 1 := fun n ↦ by
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte, Set.mem_Icc]
      norm_num
    · simp only [hn, ↓reduceIte, Set.mem_Icc]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
      exact ⟨by positivity, (div_le_self (by norm_num) hn1).trans (by norm_num)⟩
  refine ⟨fun n ↦ ?_, hθ, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun n ↦ gammaCombo_lt_one (hθ n) (by norm_num) (by norm_num), fun _ ↦ ?_⟩
  · by_cases hn : n = 0
    · simp only [hn, ↓reduceIte, Set.mem_Ioo]
      norm_num
    · simp only [hn, ↓reduceIte, Set.mem_Ioo]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ (393 / 100 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      exact ⟨lt_min (by norm_num) (div_pos (by norm_num) hrpow_pos),
        (min_le_left _ _).trans_lt (by norm_num)⟩
  · simp only [Set.mem_Ioo, mul_zero, max_self]
    exact ⟨zero_lt_one, by linarith⟩

/-- **Admissibility of the Split Feasibility Problem benchmark schedule ($\nu = 4$)**: when
$T(x) = \frac{1}{2} x$ so that $\nu = \|T\|^{-2} = 4$, the discrete parameter schedule
$\delta_0 = 1/10$, $\delta_n = \min(1/2,\, (1/10)/n^{3.93})$ ($n \ge 1$),
$\theta_0 = 42/100$, $\theta_n = (42/100)/n$ ($n \ge 1$),
$\phi_n = 9/10$, $\psi_n = 4/10$, and $\gamma_n = 1$ satisfies `IsAdmissibleDIHFBSParams 0 4`. -/
theorem isAdmissibleDIHFBSParams_sfp_example :
    IsAdmissibleDIHFBSParams 0 4
      (fun n ↦ if n = 0 then 1 / 10 else min (1 / 2) ((1 / 10) / (n : ℝ) ^ (393 / 100 : ℝ)))
      (fun n ↦ if n = 0 then 42 / 100 else (42 / 100) / (n : ℝ))
      (fun _ ↦ 9 / 10)
      (fun _ ↦ 4 / 10)
      (fun _ ↦ 1) :=
  isAdmissibleDIHFBSParams_sfp_of_gt_half (by norm_num)

/-- **Operator-norm form of the Split Feasibility Problem schedule admissibility**: for any
bounded linear operator $T : H_1 \to_L H_2$ with $\|T\| = 1/2$ (so $\|T\|^{-2} = 4$), the
discrete parameter schedule satisfies `IsAdmissibleDIHFBSParams 0 (‖T‖ ^ 2)⁻¹`. -/
theorem isAdmissibleDIHFBSParams_sfp_operator {T : H₁ →L[ℝ] H₂} (hT : ‖T‖ = 1 / 2) :
    IsAdmissibleDIHFBSParams 0 (‖T‖ ^ 2)⁻¹
      (fun n ↦ if n = 0 then 1 / 10 else min (1 / 2) ((1 / 10) / (n : ℝ) ^ (393 / 100 : ℝ)))
      (fun n ↦ if n = 0 then 42 / 100 else (42 / 100) / (n : ℝ))
      (fun _ ↦ 9 / 10)
      (fun _ ↦ 4 / 10)
      (fun _ ↦ 1) := by
  rw [hT, show ((1 / 2 : ℝ) ^ 2)⁻¹ = (4 : ℝ) by norm_num]
  exact isAdmissibleDIHFBSParams_sfp_example

end SplitFeasibilitySchedule

/-! ### 2. $\ell_1$-Regularized Least Squares (LASSO) Formulation -/

section LassoFormulation

variable {m n : ℕ}

/-- Smooth least-squares gradient $B(x) = A_{\mathrm{lin}}^*(A_{\mathrm{lin}} x - b)$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def leastSquaresGrad
    (ALin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ALin.adjoint (ALin x - b)

/-- Definitional unfolding of `leastSquaresGrad`. -/
theorem leastSquaresGrad_def
    (ALin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    leastSquaresGrad ALin b x = ALin.adjoint (ALin x - b) := rfl

/-- Evaluation formula for `leastSquaresGrad`. -/
@[simp, grind =] theorem leastSquaresGrad_apply
    (ALin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    leastSquaresGrad ALin b x = ALin.adjoint (ALin x - b) := rfl

/-- Fréchet gradient of the squared residual $\frac{1}{2}\|A_{\mathrm{lin}} x - b\|_2^2$. -/
theorem hasGradientAt_half_norm_sq_sub
    (ALin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ‖ALin z - b‖ ^ 2) (leastSquaresGrad ALin b x) x := by
  have haff : HasFDerivAt (fun z ↦ ALin z - b) ALin x := by
    simpa using ALin.hasFDerivAt.sub_const b
  have hsq : HasFDerivAt (fun z ↦ ‖ALin z - b‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ (ALin x - b)).comp ALin) x :=
    HasFDerivAt.norm_sq haff
  have hhalf := hsq.const_smul (1 / 2 : ℝ)
  have hgrad : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ‖ALin z - b‖ ^ 2)
      (innerSL ℝ (leastSquaresGrad ALin b x)) x := by
    convert hhalf using 1
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, leastSquaresGrad_apply, ContinuousLinearMap.adjoint_inner_left,
      nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hgrad using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

/-- **Cocoercivity of the least-squares gradient**: whenever
$A_{\mathrm{lin}}^* A_{\mathrm{lin}} \ne 0$, `leastSquaresGrad ALin b` is
$\|A_{\mathrm{lin}}^* A_{\mathrm{lin}}\|^{-1}$-cocoercive. -/
theorem isCocoercive_leastSquaresGrad
    {ALin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hALin : ALin.adjoint.comp ALin ≠ 0) (b : EuclideanSpace ℝ (Fin m)) :
    IsCocoercive ‖ALin.adjoint.comp ALin‖⁻¹ (leastSquaresGrad ALin b) := by
  have hnorm_eq : ‖ALin.adjoint.comp ALin‖ = ‖ALin‖ ^ 2 := by
    rw [ContinuousLinearMap.norm_adjoint_comp_self, sq]
  have hALin_ne : ALin ≠ 0 := fun h0 ↦ hALin (by rw [h0]; simp)
  have hALin_pos : 0 < ‖ALin‖ := norm_pos_iff.mpr hALin_ne
  rw [isCocoercive_iff]
  intro x y
  simp only [leastSquaresGrad_apply, sub_sub_sub_cancel_right, ← map_sub]
  have hinner : ⟪ALin.adjoint (ALin (x - y)), x - y⟫_ℝ = ‖ALin (x - y)‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  have hnorm : ‖ALin.adjoint (ALin (x - y))‖ ≤ ‖ALin‖ * ‖ALin (x - y)‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  have hsq : ‖ALin.adjoint (ALin (x - y))‖ ^ 2 ≤ ‖ALin‖ ^ 2 * ‖ALin (x - y)‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [hinner, hnorm_eq, inv_mul_le_iff₀ (sq_pos_of_pos hALin_pos)]
  exact hsq

/-- Scaled $\ell_1$ regularizer $\mu \|x\|_1 = \mu \sum_i |x_i|$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def l1Regularizer (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  μ * ∑ i : Fin n, |x i|

/-- Definitional unfolding of `l1Regularizer`. -/
theorem l1Regularizer_def (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l1Regularizer μ x = μ * ∑ i : Fin n, |x i| := rfl

/-- Evaluation formula for `l1Regularizer`. -/
@[simp, grind =] theorem l1Regularizer_apply (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l1Regularizer μ x = μ * ∑ i : Fin n, |x i| := rfl

/-- Convexity of `l1Regularizer μ` on `Set.univ` for $\mu \ge 0$. -/
theorem convexOn_l1Regularizer {μ : ℝ} (hμ : 0 ≤ μ) :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (l1Regularizer μ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [l1Regularizer_apply, smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply]
  have hsum : ∑ i : Fin n, |a * x i + b * y i| ≤
      a * (∑ i : Fin n, |x i|) + b * (∑ i : Fin n, |y i|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  linarith [mul_le_mul_of_nonneg_left hsum hμ]

/-- Continuity of `l1Regularizer μ` on `EuclideanSpace ℝ (Fin n)`. -/
@[continuity, fun_prop]
theorem continuous_l1Regularizer (μ : ℝ) :
    Continuous (l1Regularizer μ : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have hcoord : ∀ i : Fin n, Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ |x i| := fun i ↦
    continuous_abs.comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)))
  change Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ μ * ∑ i : Fin n, |x i|
  fun_prop

/-- **Maximal monotonicity ($0$-comonotonicity) of $\partial(\mu\|\cdot\|_1)$**: for $\mu \ge 0$,
the convex subdifferential of `fun z ↦ (l1Regularizer μ z : EReal)` is maximally $0$-comonotone. -/
theorem isMaximalRhoComonotone_subdifferential_l1Regularizer {μ : ℝ} (hμ : 0 ≤ μ) :
    IsMaximalRhoComonotone 0
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (l1Regularizer μ z : EReal))) := by
  rw [isMaximalRhoComonotone_zero_iff]
  refine MonotoneOperator.isMaximalMonotone_subdifferential
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩ ?_
    ((continuous_coe_real_ereal.comp (continuous_l1Regularizer μ)).lowerSemicontinuous)
  have h := (TauCeti.convexOn_iff_convex_epigraph_ite
    (Ω := (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) (u := l1Regularizer μ)).mp
    (convexOn_l1Regularizer hμ)
  simpa only [Set.mem_univ, ↓reduceIte] using h

/-- Scalar soft-thresholding function
$\mathrm{soft}_\theta(t) = \mathrm{sgn}(t)\max(|t| - \theta, 0)$. -/
noncomputable def scalarSoftThresh (θ t : ℝ) : ℝ :=
  if θ < t then t - θ else if t < -θ then t + θ else 0

/-- Characterization of the convex subdifferential of $u \mapsto \theta |u|$ on $\mathbb{R}$. -/
private lemma sub_scalarSoftThresh_mem {θ : ℝ} (hθ : 0 ≤ θ) (t u : ℝ) :
    θ * |scalarSoftThresh θ t| + (t - scalarSoftThresh θ t) * (u - scalarSoftThresh θ t) ≤
      θ * |u| := by
  dsimp only [scalarSoftThresh]
  split_ifs with h1 h2
  · rw [abs_of_pos (sub_pos.mpr h1), show t - (t - θ) = θ by ring]
    nlinarith [le_abs_self u]
  · rw [abs_of_neg (by linarith : t + θ < 0), show t - (t + θ) = -θ by ring]
    nlinarith [neg_le_abs u]
  · push Not at h1 h2
    simp only [abs_zero, mul_zero, sub_zero, zero_add]
    exact ((le_abs_self _).trans_eq (abs_mul t u)).trans
      (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨h2, h1⟩) (abs_nonneg u))

/-- **Exact soft-thresholding resolvent for $\partial(\mu \|\cdot\|_1)$**: for $\mu \ge 0$ and
$\gamma > 0$, the resolvent $J_{\gamma \partial(\mu\|\cdot\|_1)}(x)$ evaluates coordinatewise via
soft thresholding with threshold $\gamma \mu$. -/
theorem resolvent_subdifferential_l1Regularizer_apply {μ γ : ℝ} (hμ : 0 ≤ μ) (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    MonotoneOperator.resolvent
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (l1Regularizer μ z : EReal))) γ x i =
      scalarSoftThresh (γ * μ) (x i) := by
  let p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ scalarSoftThresh (γ * μ) (x j))
  have hp_mem : γ⁻¹ • (x - p) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (l1Regularizer μ z : EReal)) p := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    simp only [innerₗ_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      l1Regularizer_apply]
    have hcoord : ∀ j : Fin n,
        μ * |p j| + γ⁻¹ * (x j - p j) * (z j - p j) ≤ μ * |z j| := fun j ↦ by
      have h1 := sub_scalarSoftThresh_mem (mul_nonneg hγ.le hμ) (x j) (z j)
      have hpj : p j = scalarSoftThresh (γ * μ) (x j) := rfl
      rw [← hpj] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hγ.le)
      have hLHS : γ⁻¹ * (γ * μ * |p j| + (x j - p j) * (z j - p j)) =
          μ * |p j| + γ⁻¹ * (x j - p j) * (z j - p j) := by
        field_simp [hγ.ne']
      have hRHS : γ⁻¹ * (γ * μ * |z j|) = μ * |z j| := by field_simp [hγ.ne']
      linarith
    have hsum_eq : μ * ∑ j : Fin n, |p j| + ∑ j : Fin n, γ⁻¹ * (x j - p j) * (z j - p j) =
        ∑ j : Fin n, (μ * |p j| + γ⁻¹ * (x j - p j) * (z j - p j)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    calc μ * ∑ j : Fin n, |p j| + ∑ j : Fin n, γ⁻¹ * (x j - p j) * (z j - p j)
        = ∑ j : Fin n, (μ * |p j| + γ⁻¹ * (x j - p j) * (z j - p j)) := hsum_eq
      _ ≤ ∑ j : Fin n, μ * |z j| := Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = μ * ∑ j : Fin n, |z j| := (Finset.mul_sum _ _ _).symm
  have hmax : MonotoneOperator.IsMaximalMonotone
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (l1Regularizer μ z : EReal))) :=
    isMaximalRhoComonotone_zero_iff.mp (isMaximalRhoComonotone_subdifferential_l1Regularizer hμ)
  have hp_eq : p = MonotoneOperator.resolvent
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (l1Regularizer μ z : EReal))) γ x :=
    (hmax.eq_resolvent_iff_mem hγ).mpr hp_mem
  exact congrArg (fun q : EuclideanSpace ℝ (Fin n) ↦ q i) hp_eq.symm

/-- **Fermat optimality equivalence for $\ell_1$-regularized least squares (LASSO)**: for any
$\mu \ge 0$, $x$ minimizes $\frac{1}{2}\|A_{\mathrm{lin}} x - b\|_2^2 + \mu\|x\|_1$ globally on
`EuclideanSpace ℝ (Fin n)` iff $0 \in \partial(\mu\|\cdot\|_1)(x) +
A_{\mathrm{lin}}^*(A_{\mathrm{lin}} x - b)$. -/
theorem mem_zeroSet_lasso_iff_isMinOn
    (ALin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {μ : ℝ} (hμ : 0 ≤ μ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (l1Regularizer μ z : EReal)))
          (MonotoneOperator.ofFun (leastSquaresGrad ALin b))) ↔
      IsMinOn (fun z : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * ‖ALin z - b‖ ^ 2 + l1Regularizer μ z) Set.univ x := by
  rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    have hu_eq : u = -leastSquaresGrad ALin b x := by
      have hv_eq : v = leastSquaresGrad ALin b x := hv
      rw [hv_eq] at huv; exact eq_neg_of_add_eq_zero_left huv
    rw [hu_eq, TauCeti.mem_subdifferential_coe_iff] at hu
    rw [isMinOn_univ_iff]
    intro z
    have hsub := hu z
    rw [innerₗ_apply_apply, inner_neg_right] at hsub
    have hquad_sub : ‖ALin z - b‖ ^ 2 - ‖ALin x - b‖ ^ 2 =
        2 * ⟪z - x, leastSquaresGrad ALin b x⟫_ℝ + ‖ALin (z - x)‖ ^ 2 := by
      have hid : ALin z - b = (ALin x - b) + ALin (z - x) := by rw [map_sub]; abel
      rw [hid, norm_add_sq_real, leastSquaresGrad_apply, real_inner_comm,
        ContinuousLinearMap.adjoint_inner_right]
      ring
    nlinarith [sq_nonneg ‖ALin (z - x)‖]
  · intro hmin
    rw [isMinOn_univ_iff] at hmin
    refine ⟨-leastSquaresGrad ALin b x, ?_, leastSquaresGrad ALin b x, rfl, neg_add_cancel _⟩
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm (leastSquaresGrad ALin b x) (z - x)]
    have hconv_l1 := convexOn_l1Regularizer (n := n) hμ
    have ht_ineq : ∀ t : ℝ, 0 < t → t ≤ 1 →
        (1 / 2 : ℝ) * ‖ALin x - b‖ ^ 2 + l1Regularizer μ x ≤
          (1 / 2 : ℝ) * ‖ALin (x + t • (z - x)) - b‖ ^ 2 +
            ((1 - t) * l1Regularizer μ x + t * l1Regularizer μ z) := fun t ht0 ht1 ↦ by
      have hmin_t := hmin (x + t • (z - x))
      have hcomb : x + t • (z - x) = (1 - t) • x + t • z := by module
      have hl1_conv := hconv_l1.2 (Set.mem_univ x) (Set.mem_univ z)
        (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hl1_conv
      rw [← hcomb] at hl1_conv
      linarith
    have hquad_exp : ∀ t : ℝ,
        (1 / 2 : ℝ) * ‖ALin (x + t • (z - x)) - b‖ ^ 2 - (1 / 2 : ℝ) * ‖ALin x - b‖ ^ 2 =
          t * ⟪z - x, leastSquaresGrad ALin b x⟫_ℝ + (t ^ 2 / 2) * ‖ALin (z - x)‖ ^ 2 := fun t ↦ by
      have hid : ALin (x + t • (z - x)) - b = (ALin x - b) + t • ALin (z - x) := by
        rw [map_add, map_smul]; abel
      rw [hid, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, leastSquaresGrad_apply, real_inner_comm, ContinuousLinearMap.adjoint_inner_right]
      ring
    have hdiv_t : ∀ t : ℝ, 0 < t → t ≤ 1 →
        l1Regularizer μ x - ⟪z - x, leastSquaresGrad ALin b x⟫_ℝ - l1Regularizer μ z ≤
          (t / 2) * ‖ALin (z - x)‖ ^ 2 := fun t ht0 ht1 ↦ by
      have ht1' := ht_ineq t ht0 ht1
      have hq := hquad_exp t
      have hmul : 0 ≤ t * (⟪z - x, leastSquaresGrad ALin b x⟫_ℝ +
          (t / 2) * ‖ALin (z - x)‖ ^ 2 + l1Regularizer μ z - l1Regularizer μ x) := by
        linarith
      linarith [nonneg_of_mul_nonneg_right hmul ht0]
    by_contra hlt
    push Not at hlt
    rw [real_inner_comm] at hlt
    set δ : ℝ := l1Regularizer μ x - ⟪z - x, leastSquaresGrad ALin b x⟫_ℝ - l1Regularizer μ z
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    set t : ℝ := min 1 (δ / (‖ALin (z - x)‖ ^ 2 + 1))
    have ht0 : 0 < t := lt_min one_pos (div_pos hδ (by positivity))
    have htle : t * (‖ALin (z - x)‖ ^ 2 + 1) ≤ δ :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have h1 := hdiv_t t ht0 (min_le_left _ _)
    have h2 : t * ‖ALin (z - x)‖ ^ 2 ≤ δ := by nlinarith
    linarith

private lemma fistaCD_phi_mem_Ico (k : ℕ) :
    (if k = 0 then (0 : ℝ) else ((k : ℝ) - 1) / ((k : ℝ) + 2)) ∈ Set.Ico 0 1 := by
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte, Set.mem_Ico]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hk)
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    exact ⟨div_nonneg (by linarith) hk2.le, (div_lt_one hk2).mpr (by linarith)⟩

/-- **Admissibility of the LASSO signal-reconstruction parameter schedule**: for $\rho = 0$ and
$L = \|A_{\mathrm{lin}}^* A_{\mathrm{lin}}\| > 0$ ($\nu = L^{-1}$), the discrete schedule
$\delta_0 = 10^{-4}$, $\delta_k = 10^{-4}/k^{13}$ ($k \ge 1$),
$\theta_k = 995/1000$, $\phi_0 = 0$, $\phi_k = (k - 1)/(k + 2)$ ($k \ge 1$),
$\psi_k = 1/2$, and $\gamma_k = (35/100)/L$ satisfies `IsAdmissibleDIHFBSParams 0 L⁻¹`. -/
theorem isAdmissibleDIHFBSParams_lasso_example
    {ALin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hALin : ALin.adjoint.comp ALin ≠ 0) :
    IsAdmissibleDIHFBSParams 0 ‖ALin.adjoint.comp ALin‖⁻¹
      (fun k ↦ if k = 0 then (10 : ℝ)⁻¹ ^ 4 else (10 : ℝ)⁻¹ ^ 4 / (k : ℝ) ^ 13)
      (fun _ ↦ 995 / 1000)
      (fun k ↦ if k = 0 then 0 else ((k : ℝ) - 1) / ((k : ℝ) + 2))
      (fun _ ↦ 1 / 2)
      (fun _ ↦ (35 / 100) / ‖ALin.adjoint.comp ALin‖) := by
  have hL_pos : 0 < ‖ALin.adjoint.comp ALin‖ := norm_pos_iff.mpr hALin
  have hν_pos : 0 < ‖ALin.adjoint.comp ALin‖⁻¹ := inv_pos.mpr hL_pos
  refine ⟨fun k ↦ ?_, fun _ ↦ by norm_num, fun k ↦ (fistaCD_phi_mem_Ico k).1,
    fun _ ↦ by norm_num,
    fun k ↦ gammaCombo_lt_one (by norm_num) (fistaCD_phi_mem_Ico k).2 (by norm_num),
    fun _ ↦ ?_⟩
  · by_cases hk : k = 0
    · simp [hk]; norm_num
    · simp only [hk, ↓reduceIte, Set.mem_Ioo]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hk)
      have hpow : (1 : ℝ) ≤ (k : ℝ) ^ 13 := one_le_pow₀ hk1
      exact ⟨by positivity, (div_le_self (by norm_num) hpow).trans_lt (by norm_num)⟩
  · simp only [Set.mem_Ioo, mul_zero, max_self]
    rw [div_eq_mul_inv ((35 : ℝ) / 100)]
    exact ⟨by positivity, by linarith⟩

/-- **Admissibility of the image-deblurring parameter schedule**: for $\rho = 0$ and
$L = \|A_{\mathrm{lin}}^* A_{\mathrm{lin}}\| > 0$ ($\nu = L^{-1}$), the discrete schedule
$\delta_0 = 1/100$, $\delta_k = (1/100)/k^{5.2}$ ($k \ge 1$),
$\theta_k = 98/100$, $\phi_0 = 0$, $\phi_k = (k - 1)/(k + 2)$ ($k \ge 1$),
$\psi_k = 3/10$, and $\gamma_k = (5/100)/L$ satisfies `IsAdmissibleDIHFBSParams 0 L⁻¹`. -/
theorem isAdmissibleDIHFBSParams_deblurring_example
    {ALin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hALin : ALin.adjoint.comp ALin ≠ 0) :
    IsAdmissibleDIHFBSParams 0 ‖ALin.adjoint.comp ALin‖⁻¹
      (fun k ↦ if k = 0 then 1 / 100 else (1 / 100) / (k : ℝ) ^ (52 / 10 : ℝ))
      (fun _ ↦ 98 / 100)
      (fun k ↦ if k = 0 then 0 else ((k : ℝ) - 1) / ((k : ℝ) + 2))
      (fun _ ↦ 3 / 10)
      (fun _ ↦ (5 / 100) / ‖ALin.adjoint.comp ALin‖) := by
  have hL_pos : 0 < ‖ALin.adjoint.comp ALin‖ := norm_pos_iff.mpr hALin
  have hν_pos : 0 < ‖ALin.adjoint.comp ALin‖⁻¹ := inv_pos.mpr hL_pos
  refine ⟨fun k ↦ ?_, fun _ ↦ by norm_num, fun k ↦ (fistaCD_phi_mem_Ico k).1,
    fun _ ↦ by norm_num,
    fun k ↦ gammaCombo_lt_one (by norm_num) (fistaCD_phi_mem_Ico k).2 (by norm_num),
    fun _ ↦ ?_⟩
  · by_cases hk : k = 0
    · simp [hk]; norm_num
    · simp only [hk, ↓reduceIte, Set.mem_Ioo]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hk)
      have hrpow : (1 : ℝ) ≤ (k : ℝ) ^ (52 / 10 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
      exact ⟨div_pos (by norm_num) (lt_of_lt_of_le zero_lt_one hrpow),
        (div_le_self (by norm_num) hrpow).trans_lt (by norm_num)⟩
  · simp only [Set.mem_Ioo, mul_zero, max_self]
    rw [div_eq_mul_inv ((5 : ℝ) / 100)]
    exact ⟨by positivity, by linarith⟩

end LassoFormulation

end Papers.arxiv_2609_02479
