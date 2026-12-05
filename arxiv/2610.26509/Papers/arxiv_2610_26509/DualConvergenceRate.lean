module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Pivi, Jiachang Liu, Andrea Lodi,
   "First-Order Primal-Dual Repairs for Scalable Branch and Bound", arXiv:2610.26509,
   https://arxiv.org/abs/2610.26509. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26509.CondatVuSplitting
public import Papers.arxiv_2610_26509.PrimalRepair
public import Papers.arxiv_2610_26509.SafeLowerBounds

import PaperLib.Analysis.Convex.ConjugateSmoothness
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Convergence Rate Analysis of Safe Dual Lower Bounds (`arXiv:2610.26509`)

Formalization under standard Lean axioms of the one-step Bregman estimate (Lemma 3) and
residual-driven convergence-rate analysis (Theorem 1) for repaired and violation-penalized dual
lower bounds from Section 4.2 and Appendix C of
*First-Order Primal-Dual Repairs for Scalable Branch and Bound* by Francesco Pivi, Jiachang Liu,
and Andrea Lodi (`arXiv:2610.26509`).

## Main declarations

* **One-Step Bregman & Violation Estimates**: `lemma_one_step_bregman_part_a`,
  `lemma_one_step_bregman_part_b`, `lemma_one_step_bregman_part_c`,
  `lemma_one_step_bregman_bounds`.
* **Safe Dual Convergence Rate & Condat–Vũ Corollaries**: `convergence_rate_of_surrogate`,
  `theorem_convergence_rate_repair`, `theorem_convergence_rate_violation`,
  `theorem_convergence_rate`, `repairDualGap_nodeCondatVuIter_le`,
  `violationDualGap_nodeCondatVuIter_le`, `tendsto_algSafeLowerBoundRepair_of_condatVuIter`,
  `tendsto_algSafeLowerBoundViolation_of_condatVuIter`.
* **Joint Primal–Dual Witness**: `exists_nontrivial_joint_primal_dual_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2610_26509

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

/-! ### 4. One-Step Bregman and Dual-Violation Estimates -/

private lemma dualViolation_algDualTriple_eq_nodeMetricOp {m n p : ℕ}
    (gradf : PrimalSpace n → PrimalSpace n) (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    (σ τ : ℝ≥0) (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    dualViolation A m (algDualZeta gradf A z) (algDualU gradf A g C₀ C σ τ z)
        (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2 =
      (nodeMetricOp m p σ τ (nodeResidualVec gradf A g C₀ C σ τ z)).ofLp.1 := by
  rw [algDualU_def, nodeMetricOp_apply, nodeResidualVec_def]
  change ContinuousLinearMap.adjoint A (algDualZeta gradf A z) +
      ((σ : ℝ)⁻¹ • (z.ofLp.1 - (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.1) -
        ContinuousLinearMap.adjoint A (algDualZeta gradf A z) -
        ContinuousLinearMap.adjoint (stackedIdOp m p) z.ofLp.2) +
      ContinuousLinearMap.adjoint (stackedIdOp m p)
        (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2 = _
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, map_sub]; abel

/-- One-step dual equality violation estimate in terms of the `nodeMetricOp` residual norm. -/
theorem lemma_one_step_bregman_part_a {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) {σ τ : ℝ≥0} (hσ : 0 < σ) (hτ : 0 < τ)
    (hstep : 0 < nodeSchurConst m p σ τ)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    ‖dualViolation A m (algDualZeta gradf A z) (algDualU gradf A g C₀ C σ τ z)
        (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2‖ ≤
      (Real.sqrt (σ : ℝ))⁻¹ * nodeResidualNorm gradf A g C₀ C σ τ z := by
  let V := dualViolation A m (algDualZeta gradf A z) (algDualU gradf A g C₀ C σ τ z)
    (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2
  let M := nodeMetricOp m p σ τ; let r := nodeResidualVec gradf A g C₀ C σ τ z
  have hM := isMetricOperator_nodeMetricOp m p hσ hτ hstep
  have hV_eq := dualViolation_algDualTriple_eq_nodeMetricOp gradf A g C₀ C σ τ z
  let w : WithLp 2 (PrimalSpace p × DualConstraintSpace m p) := WithLp.toLp 2 (V, 0)
  have hinner_wr : ⟪w, M r⟫_ℝ = ‖V‖ ^ 2 := by
    rw [WithLp.prod_inner_apply]; simp only [w, inner_zero_left, add_zero]
    change ⟪V, (M r).ofLp.1⟫_ℝ = _; rw [← hV_eq, real_inner_self_eq_norm_sq]
  have hnorm_w : MonotoneOperator.metricNorm M w = (Real.sqrt (σ : ℝ))⁻¹ * ‖V‖ := by
    rw [MonotoneOperator.metricNorm_def]
    have hww : ⟪w, M w⟫_ℝ = (σ : ℝ)⁻¹ * ‖V‖ ^ 2 := by
      rw [WithLp.prod_inner_apply]
      simp only [w, M, nodeMetricOp_apply, map_zero, sub_zero, inner_zero_left, add_zero,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hww, Real.sqrt_mul (inv_nonneg.mpr (NNReal.coe_nonneg σ)), Real.sqrt_inv,
      Real.sqrt_sq (norm_nonneg V)]
  have hcs := MonotoneOperator.abs_inner_metric_le hM w r
  rw [hinner_wr, abs_of_nonneg (sq_nonneg ‖V‖), hnorm_w] at hcs
  change ‖V‖ ^ 2 ≤ ((Real.sqrt (σ : ℝ))⁻¹ * ‖V‖) * nodeResidualNorm gradf A g C₀ C σ τ z at hcs
  by_cases hV0 : ‖V‖ = 0
  · rw [hV0]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (nodeResidualNorm_nonneg ..)
  · exact le_of_mul_le_mul_right (by linarith [show ‖V‖ ^ 2 = ‖V‖ * ‖V‖ by ring])
      (lt_of_le_of_ne (norm_nonneg V) (Ne.symm hV0))

private lemma isNodeSaddlePoint_of_kkt {m n p : ℕ} {f : PrimalSpace n → ℝ}
    {gradf : PrimalSpace n → PrimalSpace n} (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    (hf_diff : ∀ y, HasFDerivAt f (innerSL ℝ (gradf y)) y)
    {βStar uStar : PrimalSpace p} {ζStar : PrimalSpace n} {νStar : DualConstraintSpace m p}
    (hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar))
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar)
    (hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar))
    (hV : dualViolation A m ζStar uStar νStar = 0) :
    IsNodeSaddlePoint gradf A g C₀ C βStar νStar := by
  have hζ : ζStar = gradf (A βStar) :=
    (InnerProductSpace.toDual ℝ (PrimalSpace n)).injective (hderiv.unique (hf_diff (A βStar)))
  have hV' : ContinuousLinearMap.adjoint A (gradf (A βStar)) + uStar +
      ContinuousLinearMap.adjoint (stackedIdOp m p) νStar = 0 := hζ ▸ hV
  have hu_eq : -(ContinuousLinearMap.adjoint A (gradf (A βStar)) +
      ContinuousLinearMap.adjoint (stackedIdOp m p) νStar) = uStar := by
    calc _ = uStar - (ContinuousLinearMap.adjoint A (gradf (A βStar)) + uStar +
        ContinuousLinearMap.adjoint (stackedIdOp m p) νStar) := by abel
      _ = uStar := by rw [hV', sub_zero]
  refine isNodeSaddlePoint_iff.mpr ⟨by simpa [hu_eq] using hu, ?_⟩
  have hsub := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
    (innerₗ (DualConstraintSpace m p)) hν
  rwa [show (innerₗ (DualConstraintSpace m p)).flip = innerₗ (DualConstraintSpace m p) from
    LinearMap.ext₂ fun x y ↦ real_inner_comm x y] at hsub

section OneStepBregman

variable {m n p : ℕ} {f : PrimalSpace n → ℝ} {gradf : PrimalSpace n → PrimalSpace n}
  (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
  (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p)) {L_f : ℝ} {σ τ : ℝ≥0}
  (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
  (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {qr : PrimalSpace p × ℝ | g qr.1 ≤ qr.2})
  (hg_lsc : LowerSemicontinuous g) (hne : (C₀ ∩ ⋂ i, C i).Nonempty)
  (hC₀_conv : Convex ℝ C₀) (hC_conv : ∀ i, Convex ℝ (C i))
  (hC₀_closed : IsClosed C₀) (hC_closed : ∀ i, IsClosed (C i))
  (hσ : 0 < σ) (hτ : 0 < τ)

include A g C₀ C hf_conv hf_smooth hg_prop hg_conv hg_lsc hne
  hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ

private lemma totalBregman_toReal_le_inner_add
    {βStar uStar : PrimalSpace p} {ζStar : PrimalSpace n} {νStar : DualConstraintSpace m p}
    (hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar))
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar)
    (hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar))
    (hV : dualViolation A m ζStar uStar νStar = 0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    let zStar := WithLp.toLp 2 (βStar, νStar)
    let zPlus := nodeCondatVuStep gradf A g C₀ C σ τ z
    let ζPlus := algDualZeta gradf A z
    let uPlus := algDualU gradf A g C₀ C σ τ z
    (totalBregman f A g C₀ C βStar ζStar uStar νStar ζPlus uPlus zPlus.ofLp.2).toReal ≤
      ⟪zPlus - zStar, nodeMetricOp m p σ τ (nodeResidualVec gradf A g C₀ C σ τ z)⟫_ℝ +
        (L_f * ‖A‖ ^ 2 / 2) * ‖z.ofLp.1 - zPlus.ofLp.1‖ ^ 2 := by
  intro zStar zPlus ζPlus uPlus
  let M := nodeMetricOp m p σ τ; let r := nodeResidualVec gradf A g C₀ C σ τ z
  obtain ⟨rf0, rg0, rh0, hrf0, hrg0, hrh0⟩ := kkt_conjugates_coe hf_conv A hg_prop hne hderiv hu hν
  obtain ⟨rf, rg, rh, hrf, hrg, hrh⟩ := algDualTriple_conjugates_coe A hf_conv hf_smooth.hasFDerivAt
    hg_prop hg_conv hg_lsc hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ z
  have htot_eq : (totalBregman f A g C₀ C βStar ζStar uStar νStar ζPlus uPlus zPlus.ofLp.2).toReal =
      (rf - rf0 - ⟪A βStar, ζPlus - ζStar⟫_ℝ) + (rg - rg0 - ⟪βStar, uPlus - uStar⟫_ℝ) +
        (rh - rh0 - ⟪stackedIdOp m p βStar, zPlus.ofLp.2 - νStar⟫_ℝ) := by
    rw [totalBregman_def, bregmanF_def, bregmanG_def, bregmanH_def, hrf, hrf0, hrg, hrg0, hrh, hrh0]
    simp_rw [← EReal.coe_sub, ← EReal.coe_add, EReal.toReal_coe]
  have hsub_gStar := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
    (innerₗ (PrimalSpace p)) (mem_subdifferential_nodeCondatVuStep_fst gradf A C₀ C τ
      hg_prop hg_conv hg_lsc hσ z)
  rw [show (innerₗ (PrimalSpace p)).flip = innerₗ (PrimalSpace p) from
    LinearMap.ext₂ fun x y ↦ real_inner_comm x y] at hsub_gStar
  have hg_ineq : rg + ⟪uStar - uPlus, zPlus.ofLp.1⟫_ℝ ≤ rg0 := by
    have h := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ (PrimalSpace p))
      hsub_gStar (by rw [hrg0]; exact EReal.coe_ne_top _)
    change (TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g uPlus).toReal + _ ≤
      (TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g uStar).toReal at h
    rwa [hrg, hrg0, EReal.toReal_coe, EReal.toReal_coe] at h
  have hu_diff : uPlus - uStar = (M r).ofLp.1 -
      ContinuousLinearMap.adjoint (stackedIdOp m p) (zPlus.ofLp.2 - νStar) -
      ContinuousLinearMap.adjoint A (ζPlus - ζStar) := by
    have hu_star : uStar = -ContinuousLinearMap.adjoint A ζStar -
        ContinuousLinearMap.adjoint (stackedIdOp m p) νStar := by
      ext i; have hi := congr_arg (fun v : PrimalSpace p ↦ v i) hV
      change (ContinuousLinearMap.adjoint A ζStar + uStar +
        ContinuousLinearMap.adjoint (stackedIdOp m p) νStar) i = (0 : PrimalSpace p) i at hi
      simp only [PiLp.add_apply, PiLp.zero_apply] at hi
      simp only [PiLp.sub_apply, PiLp.neg_apply]; linarith
    simp only [uPlus, algDualU_def, M, r, nodeResidualVec_def, hu_star, nodeMetricOp_apply]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, map_sub]; abel
  have hbg_le : rg - rg0 - ⟪βStar, uPlus - uStar⟫_ℝ ≤ ⟪zPlus.ofLp.1 - βStar, (M r).ofLp.1⟫_ℝ -
      ⟪stackedIdOp m p (zPlus.ofLp.1 - βStar), zPlus.ofLp.2 - νStar⟫_ℝ -
      ⟪A (zPlus.ofLp.1 - βStar), ζPlus - ζStar⟫_ℝ := by
    have hcomm : ⟪uStar - uPlus, zPlus.ofLp.1⟫_ℝ = -⟪zPlus.ofLp.1, uPlus - uStar⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
    calc rg - rg0 - ⟪βStar, uPlus - uStar⟫_ℝ
        ≤ ⟪zPlus.ofLp.1 - βStar, uPlus - uStar⟫_ℝ := by rw [inner_sub_left]; linarith
      _ = _ := by
        rw [hu_diff, inner_sub_right, inner_sub_right,
          ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  let wH := (τ : ℝ)⁻¹ • (z.ofLp.2 - zPlus.ofLp.2) +
    stackedIdOp m p ((2 : ℝ) • zPlus.ofLp.1 - z.ofLp.1)
  have hh_ineq : rh + ⟪νStar - zPlus.ofLp.2, wH⟫_ℝ ≤ rh0 := by
    have h := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
      (innerₗ (DualConstraintSpace m p)) (mem_subdifferential_nodeCondatVuStep_snd gradf A g σ
        hne hC₀_conv hC_conv hC₀_closed hC_closed hτ z) (by rw [hrh0]; exact EReal.coe_ne_top _)
    change (TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
        (nodeConstraintIndicator C₀ C) zPlus.ofLp.2).toReal + _ ≤
      (TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
        (nodeConstraintIndicator C₀ C) νStar).toReal at h
    rwa [hrh, hrh0, EReal.toReal_coe, EReal.toReal_coe] at h
  have hwH_eq :
      wH - stackedIdOp m p βStar = stackedIdOp m p (zPlus.ofLp.1 - βStar) + (M r).ofLp.2 := by
    simp only [wH, M, r, nodeResidualVec_def, nodeMetricOp_apply]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, map_sub, map_smul]; module
  have hbh_le : rh - rh0 - ⟪stackedIdOp m p βStar, zPlus.ofLp.2 - νStar⟫_ℝ ≤
      ⟪stackedIdOp m p (zPlus.ofLp.1 - βStar), zPlus.ofLp.2 - νStar⟫_ℝ +
        ⟪zPlus.ofLp.2 - νStar, (M r).ofLp.2⟫_ℝ := by
    have hcomm : ⟪νStar - zPlus.ofLp.2, wH⟫_ℝ = -⟪wH, zPlus.ofLp.2 - νStar⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
    calc rh - rh0 - ⟪stackedIdOp m p βStar, zPlus.ofLp.2 - νStar⟫_ℝ
        ≤ ⟪wH - stackedIdOp m p βStar, zPlus.ofLp.2 - νStar⟫_ℝ := by rw [inner_sub_left]; linarith
      _ = _ := by rw [hwH_eq, inner_add_left, real_inner_comm (M r).ofLp.2 (zPlus.ofLp.2 - νStar)]
  have hf_grad_plus := TauCeti.toReal_fenchelConjugate_coe_grad
    (g := gradf) hf_conv (hf_smooth.hasFDerivAt (A z.ofLp.1))
  have hf_grad_star := TauCeti.toReal_fenchelConjugate_coe_grad
    (g := fun _ ↦ ζStar) hf_conv hderiv
  change (TauCeti.fenchelConjugate (innerₗ (PrimalSpace n)) (fun y ↦ (f y : EReal)) ζPlus).toReal =
    _ at hf_grad_plus
  rw [hrf, EReal.toReal_coe] at hf_grad_plus; rw [hrf0, EReal.toReal_coe] at hf_grad_star
  have hf_conv_ineq := hf_conv.add_inner_le_of_hasFDerivAt (g := fun _ ↦ ζStar) hderiv
    (A zPlus.ofLp.1)
  have hf_desc_ineq := hf_smooth.apply_le_add_inner_add_div_norm_sq (A z.ofLp.1) (A zPlus.ofLp.1)
  have hA_norm_sq : (L_f / 2) * ‖A zPlus.ofLp.1 - A z.ofLp.1‖ ^ 2 ≤
      (L_f * ‖A‖ ^ 2 / 2) * ‖z.ofLp.1 - zPlus.ofLp.1‖ ^ 2 := by
    have hnormA : ‖A zPlus.ofLp.1 - A z.ofLp.1‖ ≤ ‖A‖ * ‖z.ofLp.1 - zPlus.ofLp.1‖ := by
      rw [norm_sub_rev, ← map_sub]; exact A.le_opNorm _
    have hsqA := pow_le_pow_left₀ (norm_nonneg _) hnormA 2; rw [mul_pow] at hsqA
    linarith [mul_le_mul_of_nonneg_left hsqA (div_nonneg hf_smooth.nonneg zero_le_two),
      show (L_f / 2) * (‖A‖ ^ 2 * ‖z.ofLp.1 - zPlus.ofLp.1‖ ^ 2) =
        (L_f * ‖A‖ ^ 2 / 2) * ‖z.ofLp.1 - zPlus.ofLp.1‖ ^ 2 by ring]
  have hbf_le : rf - rf0 - ⟪A βStar, ζPlus - ζStar⟫_ℝ ≤
      ⟪A (zPlus.ofLp.1 - βStar), ζPlus - ζStar⟫_ℝ +
        (L_f * ‖A‖ ^ 2 / 2) * ‖z.ofLp.1 - zPlus.ofLp.1‖ ^ 2 := by
    rw [hf_grad_plus, hf_grad_star]
    change ⟪A z.ofLp.1, gradf (A z.ofLp.1)⟫_ℝ - f (A z.ofLp.1) -
        (⟪A βStar, ζStar⟫_ℝ - f (A βStar)) - ⟪A βStar, gradf (A z.ofLp.1) - ζStar⟫_ℝ ≤
      ⟪A (zPlus.ofLp.1 - βStar), gradf (A z.ofLp.1) - ζStar⟫_ℝ +
        (L_f * ‖A‖ ^ 2 / 2) * ‖z.ofLp.1 - zPlus.ofLp.1‖ ^ 2
    have h1 : ⟪A z.ofLp.1, gradf (A z.ofLp.1)⟫_ℝ = ⟪gradf (A z.ofLp.1), A z.ofLp.1⟫_ℝ :=
      real_inner_comm _ _
    have h2 : ⟪A βStar, ζStar⟫_ℝ = ⟪ζStar, A βStar⟫_ℝ := real_inner_comm _ _
    have h3 : ⟪A βStar, gradf (A z.ofLp.1) - ζStar⟫_ℝ =
        ⟪gradf (A z.ofLp.1) - ζStar, A βStar⟫_ℝ := real_inner_comm _ _
    have h4 : ⟪A (zPlus.ofLp.1 - βStar), gradf (A z.ofLp.1) - ζStar⟫_ℝ =
        ⟪gradf (A z.ofLp.1) - ζStar, A (zPlus.ofLp.1 - βStar)⟫_ℝ := real_inner_comm _ _
    have h5 : ⟪ζStar, A zPlus.ofLp.1 - A βStar⟫_ℝ =
        ⟪ζStar, A zPlus.ofLp.1⟫_ℝ - ⟪ζStar, A βStar⟫_ℝ := inner_sub_right _ _ _
    have h6 : ⟪gradf (A z.ofLp.1), A zPlus.ofLp.1 - A z.ofLp.1⟫_ℝ =
        ⟪gradf (A z.ofLp.1), A zPlus.ofLp.1⟫_ℝ - ⟪gradf (A z.ofLp.1), A z.ofLp.1⟫_ℝ :=
      inner_sub_right _ _ _
    rw [h1, h2, h3, h4, map_sub, inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right]
    linarith
  have hinner_M : ⟪zPlus - zStar, M r⟫_ℝ =
      ⟪zPlus.ofLp.1 - βStar, (M r).ofLp.1⟫_ℝ + ⟪zPlus.ofLp.2 - νStar, (M r).ofLp.2⟫_ℝ :=
    WithLp.prod_inner_apply (zPlus - zStar) (M r)
  linarith

/-- One-step Bregman polarization estimate (valid for all `0 ≤ L_f`, without requiring
`L_f * ‖A‖ ^ 2 / 2 ≤ nodeSchurConst m p σ τ`). -/
theorem lemma_one_step_bregman_part_b (hstep : 0 < nodeSchurConst m p σ τ)
    {βStar uStar : PrimalSpace p} {ζStar : PrimalSpace n} {νStar : DualConstraintSpace m p}
    (hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar))
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar)
    (hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar))
    (hV : dualViolation A m ζStar uStar νStar = 0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    let zStar := WithLp.toLp 2 (βStar, νStar)
    let zPlus := nodeCondatVuStep gradf A g C₀ C σ τ z
    let ζPlus := algDualZeta gradf A z
    let uPlus := algDualU gradf A g C₀ C σ τ z
    (totalBregman f A g C₀ C βStar ζStar uStar νStar ζPlus uPlus zPlus.ofLp.2).toReal ≤
      (1 / 2 : ℝ) *
        (MonotoneOperator.metricNorm (nodeMetricOp m p σ τ) (z - zStar) ^ 2 -
          MonotoneOperator.metricNorm (nodeMetricOp m p σ τ) (zPlus - zStar) ^ 2 -
          nodeResidualNorm gradf A g C₀ C σ τ z ^ 2) +
      (L_f * ‖A‖ ^ 2 / 2) * ‖z.ofLp.1 - zPlus.ofLp.1‖ ^ 2 := by
  intro zStar zPlus ζPlus uPlus
  let M := nodeMetricOp m p σ τ; let r := nodeResidualVec gradf A g C₀ C σ τ z
  have hM := isMetricOperator_nodeMetricOp m p hσ hτ hstep
  have hbase := totalBregman_toReal_le_inner_add A g C₀ C hf_conv hf_smooth hg_prop hg_conv hg_lsc
    hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hderiv hu hν hV z
  dsimp only at hbase
  have hsum : r + (zPlus - zStar) = z - zStar := by simp only [r, nodeResidualVec_def]; abel
  have hpol := MonotoneOperator.metricNorm_add_sq hM r (zPlus - zStar)
  rw [hsum, hM.inner_comm (zPlus - zStar) r] at hpol
  have hr_norm_eq : MonotoneOperator.metricNorm M r = nodeResidualNorm gradf A g C₀ C σ τ z := rfl
  rw [hr_norm_eq] at hpol
  linarith

/-- Coarse linear-plus-quadratic one-step Bregman bound via nonexpansiveness of Condat–Vũ. -/
theorem lemma_one_step_bregman_part_c (hstep : 0 < nodeSchurConst m p σ τ)
    (hLs : L_f * ‖A‖ ^ 2 / 2 ≤ nodeSchurConst m p σ τ)
    {βStar uStar : PrimalSpace p} {ζStar : PrimalSpace n} {νStar : DualConstraintSpace m p}
    (hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar))
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar)
    (hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar))
    (hV : dualViolation A m ζStar uStar νStar = 0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p))
    {Rz : ℝ} (hRz : MonotoneOperator.metricNorm (nodeMetricOp m p σ τ)
      (z - WithLp.toLp 2 (βStar, νStar)) ≤ Rz) :
    let zPlus := nodeCondatVuStep gradf A g C₀ C σ τ z
    let ζPlus := algDualZeta gradf A z
    let uPlus := algDualU gradf A g C₀ C σ τ z
    (totalBregman f A g C₀ C βStar ζStar uStar νStar ζPlus uPlus zPlus.ofLp.2).toReal ≤
      Rz * nodeResidualNorm gradf A g C₀ C σ τ z +
        (L_f * ‖A‖ ^ 2 / (2 * nodeSchurConst m p σ τ)) *
          nodeResidualNorm gradf A g C₀ C σ τ z ^ 2 := by
  intro zPlus ζPlus uPlus
  let zStar := WithLp.toLp 2 (βStar, νStar)
  let M := nodeMetricOp m p σ τ; let r := nodeResidualVec gradf A g C₀ C σ τ z
  have hM := isMetricOperator_nodeMetricOp m p hσ hτ hstep
  have hbase := totalBregman_toReal_le_inner_add A g C₀ C hf_conv hf_smooth hg_prop hg_conv hg_lsc
    hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hderiv hu hν hV z
  dsimp only at hbase
  have hsaddle := isNodeSaddlePoint_of_kkt A g C₀ C hf_smooth.hasFDerivAt hderiv hu hν hV
  have hfix : Function.IsFixedPt (nodeCondatVuStep gradf A g C₀ C σ τ) zStar :=
    (isFixedPt_nodeCondatVuStep_iff gradf A hg_prop hg_conv hg_lsc hne
      hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ zStar).mpr hsaddle
  have hnonexp := isMetricNonexpansive_nodeCondatVuStep A g C₀ C hf_conv hf_smooth
    hg_prop hg_conv hg_lsc hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hstep hLs z zStar
  rw [hfix.eq] at hnonexp
  have hinner_le : ⟪zPlus - zStar, M r⟫_ℝ ≤ Rz * nodeResidualNorm gradf A g C₀ C σ τ z :=
    (le_abs_self _).trans ((MonotoneOperator.abs_inner_metric_le hM (zPlus - zStar) r).trans
      (mul_le_mul_of_nonneg_right (hnonexp.trans hRz) (MonotoneOperator.metricNorm_nonneg M r)))
  have hschur := nodeSchurConst_mul_norm_sq_le_metricNorm_sq m p hσ hτ hstep r
  have hr_eq : r.ofLp.1 = z.ofLp.1 - zPlus.ofLp.1 := rfl
  have hnorm_sq : ‖z.ofLp.1 - zPlus.ofLp.1‖ ^ 2 ≤
      nodeResidualNorm gradf A g C₀ C σ τ z ^ 2 / nodeSchurConst m p σ τ := by
    rw [← hr_eq, nodeResidualNorm_def]; exact (le_div_iff₀' hstep).mpr hschur
  have hquad_le : (L_f * ‖A‖ ^ 2 / 2) * ‖z.ofLp.1 - zPlus.ofLp.1‖ ^ 2 ≤
      (L_f * ‖A‖ ^ 2 / (2 * nodeSchurConst m p σ τ)) *
        nodeResidualNorm gradf A g C₀ C σ τ z ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hnorm_sq
      (div_nonneg (mul_nonneg hf_smooth.nonneg (sq_nonneg ‖A‖)) zero_le_two)
    linarith [show (L_f * ‖A‖ ^ 2 / 2) *
        (nodeResidualNorm gradf A g C₀ C σ τ z ^ 2 / nodeSchurConst m p σ τ) =
      (L_f * ‖A‖ ^ 2 / (2 * nodeSchurConst m p σ τ)) *
        nodeResidualNorm gradf A g C₀ C σ τ z ^ 2 by ring]
  linarith

/-- Combined one-step Bregman bounds: (a) dual-violation norm, (b) polarization descent, and
(c) linear-plus-quadratic surrogate bound. -/
theorem lemma_one_step_bregman_bounds (hstep : 0 < nodeSchurConst m p σ τ)
    (hLs : L_f * ‖A‖ ^ 2 / 2 ≤ nodeSchurConst m p σ τ)
    {βStar uStar : PrimalSpace p} {ζStar : PrimalSpace n} {νStar : DualConstraintSpace m p}
    (hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar))
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar)
    (hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar))
    (hV : dualViolation A m ζStar uStar νStar = 0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p))
    {Rz : ℝ} (hRz : MonotoneOperator.metricNorm (nodeMetricOp m p σ τ)
      (z - WithLp.toLp 2 (βStar, νStar)) ≤ Rz) :
    let zStar := WithLp.toLp 2 (βStar, νStar)
    let zPlus := nodeCondatVuStep gradf A g C₀ C σ τ z
    let ζPlus := algDualZeta gradf A z
    let uPlus := algDualU gradf A g C₀ C σ τ z
    ‖dualViolation A m ζPlus uPlus zPlus.ofLp.2‖ ≤
        (Real.sqrt (σ : ℝ))⁻¹ * nodeResidualNorm gradf A g C₀ C σ τ z ∧
      (totalBregman f A g C₀ C βStar ζStar uStar νStar ζPlus uPlus zPlus.ofLp.2).toReal ≤
        (1 / 2 : ℝ) *
          (MonotoneOperator.metricNorm (nodeMetricOp m p σ τ) (z - zStar) ^ 2 -
            MonotoneOperator.metricNorm (nodeMetricOp m p σ τ) (zPlus - zStar) ^ 2 -
            nodeResidualNorm gradf A g C₀ C σ τ z ^ 2) +
        (L_f * ‖A‖ ^ 2 / 2) * ‖z.ofLp.1 - zPlus.ofLp.1‖ ^ 2 ∧
      (totalBregman f A g C₀ C βStar ζStar uStar νStar ζPlus uPlus zPlus.ofLp.2).toReal ≤
        Rz * nodeResidualNorm gradf A g C₀ C σ τ z +
          (L_f * ‖A‖ ^ 2 / (2 * nodeSchurConst m p σ τ)) *
            nodeResidualNorm gradf A g C₀ C σ τ z ^ 2 :=
  ⟨lemma_one_step_bregman_part_a gradf A g C₀ C hσ hτ hstep z,
    lemma_one_step_bregman_part_b A g C₀ C hf_conv hf_smooth hg_prop hg_conv hg_lsc
      hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hstep hderiv hu hν hV z,
    lemma_one_step_bregman_part_c A g C₀ C hf_conv hf_smooth hg_prop hg_conv hg_lsc
      hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hstep hLs hderiv hu hν hV z hRz⟩

end OneStepBregman


/-! ### 5. Safe Dual Convergence Rates and Condat–Vũ Iteration Corollaries -/

private noncomputable def condatVuRateBound (schur L_f normA R₀ : ℝ) (t : ℕ) : ℝ :=
  Real.sqrt ((2 * schur) / ((2 * schur - L_f * normA ^ 2) * ((t : ℝ) + 1))) * R₀

private lemma tendsto_condatVuRateBound (schur L_f normA R₀ : ℝ) :
    Tendsto (condatVuRateBound schur L_f normA R₀) atTop (𝓝 0) := by
  unfold condatVuRateBound
  have hdiv : Tendsto (fun t : ℕ ↦
      (2 * schur) / ((2 * schur - L_f * normA ^ 2) * ((t : ℝ) + 1))) atTop (𝓝 0) := by
    simp_rw [div_mul_eq_div_div]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hdiv).mul_const R₀

private lemma iter_gap_le_of_rate {gap : EReal} {L_f schur rNorm rBound c₁ : ℝ}
    (hL_nn : 0 ≤ L_f) (hstep : 0 < schur) (hc₁ : 0 ≤ c₁) (hr_nn : 0 ≤ rNorm)
    (hres : rNorm ≤ rBound)
    (hrate : gap ≤ (((c₁ * rNorm + (L_f / (2 * schur)) * rNorm ^ 2 : ℝ) : EReal))) :
    gap ≤ (((c₁ * rBound + (L_f / (2 * schur)) * rBound ^ 2 : ℝ) : EReal)) :=
  hrate.trans (EReal.coe_le_coe_iff.2 (add_le_add (mul_le_mul_of_nonneg_left hres hc₁)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_nn hres 2)
      (div_nonneg hL_nn (mul_nonneg zero_le_two hstep.le)))))

private lemma tendsto_of_gap_between {α : ℕ → EReal} {dOpt : EReal} {b : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hdOpt : ∃ r₀ : ℝ, dOpt = r₀) (hnonneg : ∀ t : ℕ, (0 : EReal) ≤ dOpt - α t)
    (hle : ∀ t : ℕ, dOpt - α t ≤ ((c₁ * b t + c₂ * b t ^ 2 : ℝ) : EReal))
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto α atTop (𝓝 dOpt) := by
  obtain ⟨r₀, rfl⟩ := hdOpt
  let err : ℕ → ℝ := fun t ↦ c₁ * b t + c₂ * b t ^ 2
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa [err] using (tendsto_const_nhds.mul hb).add (tendsto_const_nhds.mul (hb.pow 2))
  have hbounds : ∀ t : ℕ, ((r₀ - err t : ℝ) : EReal) ≤ α t ∧ α t ≤ (r₀ : EReal) := fun t ↦ by
    have htop : α t ≠ ⊤ := fun h ↦ by
      have h0 := hnonneg t; rw [h, sub_eq_add_neg, EReal.neg_top, EReal.add_bot] at h0
      exact absurd h0 (by decide)
    have hbot : α t ≠ ⊥ := fun h ↦ by
      have h1 := hle t; rw [h, sub_eq_add_neg, EReal.neg_bot,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot r₀)] at h1
      exact (not_le.mpr (EReal.coe_lt_top (err t))) h1
    obtain ⟨a, ha⟩ := ereal_exists_coe htop hbot; have h0 := hnonneg t; have h1 := hle t
    rw [ha, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
    rw [ha, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h1
    rw [ha, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; exact ⟨by linarith, by linarith⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (EReal.tendsto_coe.mpr (by simpa using tendsto_const_nhds.sub herr))
    tendsto_const_nhds (fun t ↦ (hbounds t).1) (fun t ↦ (hbounds t).2)

section ConvergenceRates

variable {m n p : ℕ} {f : PrimalSpace n → ℝ} {gradf : PrimalSpace n → PrimalSpace n}
  (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
  (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p)) {L_f : ℝ} {σ τ : ℝ≥0}
  (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
  (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {qr : PrimalSpace p × ℝ | g qr.1 ≤ qr.2})
  (hg_lsc : LowerSemicontinuous g) (hne : (C₀ ∩ ⋂ i, C i).Nonempty)
  (hC₀_conv : Convex ℝ C₀) (hC_conv : ∀ i, Convex ℝ (C i))
  (hC₀_closed : IsClosed C₀) (hC_closed : ∀ i, IsClosed (C i))
  (hσ : 0 < σ) (hτ : 0 < τ)

include A g C₀ C hf_conv hf_smooth hg_prop hg_conv hg_lsc hne
  hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ

/-- Abstract one-step residual rate schema turning any violation-controlled surrogate bound into
a quadratic rate bound in `nodeResidualNorm`. -/
theorem convergence_rate_of_surrogate (hstep : 0 < nodeSchurConst m p σ τ)
    (hLs : L_f * ‖A‖ ^ 2 / 2 ≤ nodeSchurConst m p σ τ)
    {βStar uStar : PrimalSpace p} {ζStar : PrimalSpace n} {νStar : DualConstraintSpace m p}
    (hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar))
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar)
    (hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar))
    (hV : dualViolation A m ζStar uStar νStar = 0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p))
    {Rz : ℝ} (hRz : MonotoneOperator.metricNorm (nodeMetricOp m p σ τ)
      (z - WithLp.toLp 2 (βStar, νStar)) ≤ Rz)
    {cErr : ℝ} (hcErr : 0 ≤ cErr) {gap : EReal}
    (hsurr : gap ≤ totalBregman f A g C₀ C βStar ζStar uStar νStar (algDualZeta gradf A z)
        (algDualU gradf A g C₀ C σ τ z) (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2 +
      ((cErr * ‖dualViolation A m (algDualZeta gradf A z) (algDualU gradf A g C₀ C σ τ z)
        (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2‖ : ℝ) : EReal)) :
    let rNorm := nodeResidualNorm gradf A g C₀ C σ τ z
    gap ≤ (((Rz + cErr * (Real.sqrt (σ : ℝ))⁻¹) * rNorm +
      (L_f * ‖A‖ ^ 2 / (2 * nodeSchurConst m p σ τ)) * rNorm ^ 2 : ℝ) : EReal) := by
  intro rNorm
  have hpart_a := lemma_one_step_bregman_part_a gradf A g C₀ C hσ hτ hstep z
  have hpart_c := lemma_one_step_bregman_part_c A g C₀ C hf_conv hf_smooth hg_prop hg_conv hg_lsc
    hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hstep hLs hderiv hu hν hV z hRz
  dsimp only at hpart_c
  obtain ⟨htb_top, htb_bot⟩ := totalBregman_algDualTriple_ne_top A hf_conv hf_smooth.hasFDerivAt
    hg_prop hg_conv hg_lsc hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hderiv hu hν z
  obtain ⟨rtb, hrtb⟩ := ereal_exists_coe htb_top htb_bot
  rw [hrtb, EReal.toReal_coe] at hpart_c
  refine hsurr.trans ?_; rw [hrtb, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hviol := mul_le_mul_of_nonneg_left hpart_a hcErr; linarith

/-- Residual-driven dual optimality gap bound for `algSafeLowerBoundRepair`. -/
theorem theorem_convergence_rate_repair (hstep : 0 < nodeSchurConst m p σ τ)
    (hLs : L_f * ‖A‖ ^ 2 / 2 ≤ nodeSchurConst m p σ τ)
    {βStar uStar : PrimalSpace p} {ζStar : PrimalSpace n} {νStar : DualConstraintSpace m p}
    (hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar))
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar)
    (hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar))
    (hV : dualViolation A m ζStar uStar νStar = 0)
    (hg_dom : ∀ u : PrimalSpace p, TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u ≠ ⊤)
    {Lgs : ℝ} (hLgs_nn : 0 ≤ Lgs) (hLgs : ∀ u₁ u₂ : PrimalSpace p,
      |(TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u₁).toReal -
        (TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u₂).toReal| ≤ Lgs * ‖u₁ - u₂‖)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p))
    {Rz : ℝ} (hRz : MonotoneOperator.metricNorm (nodeMetricOp m p σ τ)
      (z - WithLp.toLp 2 (βStar, νStar)) ≤ Rz) :
    let rNorm := nodeResidualNorm gradf A g C₀ C σ τ z
    repairDualGap f A g C₀ C gradf σ τ z ≤
        (((Rz + (Lgs + ‖βStar‖) * (Real.sqrt (σ : ℝ))⁻¹) * rNorm +
          (L_f * ‖A‖ ^ 2 / (2 * nodeSchurConst m p σ τ)) * rNorm ^ 2 : ℝ) : EReal) ∧
      (0 : EReal) ≤ repairDualGap f A g C₀ C gradf σ τ z :=
  ⟨convergence_rate_of_surrogate A g C₀ C hf_conv hf_smooth hg_prop hg_conv hg_lsc
      hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hstep hLs hderiv hu hν hV z hRz
      (add_nonneg hLgs_nn (norm_nonneg βStar))
      (lemma_surrogate_lower_bounds_repair A hf_conv hf_smooth.hasFDerivAt hg_prop hg_conv hg_lsc
        hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hderiv hu hν hV hg_dom hLgs z).1,
    (lemma_lower_bounds_are_valid_repair hf_conv A hg_prop hne hderiv hu hν hV gradf σ τ z).2⟩

/-- Residual-driven dual optimality gap bound for `algSafeLowerBoundViolation`. -/
theorem theorem_convergence_rate_violation (hstep : 0 < nodeSchurConst m p σ τ)
    (hLs : L_f * ‖A‖ ^ 2 / 2 ≤ nodeSchurConst m p σ τ)
    {βStar uStar : PrimalSpace p} {ζStar : PrimalSpace n} {νStar : DualConstraintSpace m p}
    (hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar))
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar)
    (hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar))
    (hV : dualViolation A m ζStar uStar νStar = 0)
    {D : Set (PrimalSpace p)} (hD_ne : D.Nonempty) (hD_comp : IsCompact D)
    (hD_sub : {β | nodePrimalObj f A g C₀ C β ≠ ⊤} ⊆ D)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p))
    {Rz : ℝ} (hRz : MonotoneOperator.metricNorm (nodeMetricOp m p σ τ)
      (z - WithLp.toLp 2 (βStar, νStar)) ≤ Rz) :
    let rNorm := nodeResidualNorm gradf A g C₀ C σ τ z
    let Rβ := sSup ((fun β ↦ ‖β - βStar‖) '' D)
    violationDualGap f A g C₀ C gradf D σ τ z ≤
        (((Rz + Rβ * (Real.sqrt (σ : ℝ))⁻¹) * rNorm +
          (L_f * ‖A‖ ^ 2 / (2 * nodeSchurConst m p σ τ)) * rNorm ^ 2 : ℝ) : EReal) ∧
      (0 : EReal) ≤ violationDualGap f A g C₀ C gradf D σ τ z := by
  intro rNorm Rβ
  have hβStar_mem := kkt_betaStar_mem_domain hf_conv A hg_prop hne hderiv hu hν hV hD_sub
  have hRβ_nn : 0 ≤ Rβ := le_csSup
    (hD_comp.image (continuous_id.sub continuous_const).norm).bddAbove ⟨βStar, hβStar_mem, by simp⟩
  exact ⟨convergence_rate_of_surrogate A g C₀ C hf_conv hf_smooth hg_prop hg_conv hg_lsc
      hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hstep hLs hderiv hu hν hV z hRz hRβ_nn
      (lemma_surrogate_lower_bounds_violation A hf_conv hf_smooth.hasFDerivAt hg_prop hg_conv
        hg_lsc hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hderiv hu hν hV
        hD_ne hD_comp hD_sub z).1,
    (lemma_lower_bounds_are_valid_violation hf_conv A hg_prop hne hderiv hu hν hV
      hD_ne hD_sub gradf σ τ z).2⟩

/-- Residual-driven dual optimality gap bounds for both `algSafeLowerBoundRepair` and
`algSafeLowerBoundViolation`. -/
theorem theorem_convergence_rate (hstep : 0 < nodeSchurConst m p σ τ)
    (hLs : L_f * ‖A‖ ^ 2 / 2 ≤ nodeSchurConst m p σ τ)
    {βStar uStar : PrimalSpace p} {ζStar : PrimalSpace n} {νStar : DualConstraintSpace m p}
    (hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar))
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar)
    (hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar))
    (hV : dualViolation A m ζStar uStar νStar = 0)
    (hg_dom : ∀ u : PrimalSpace p, TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u ≠ ⊤)
    {Lgs : ℝ} (hLgs_nn : 0 ≤ Lgs) (hLgs : ∀ u₁ u₂ : PrimalSpace p,
      |(TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u₁).toReal -
        (TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u₂).toReal| ≤ Lgs * ‖u₁ - u₂‖)
    {D : Set (PrimalSpace p)} (hD_ne : D.Nonempty) (hD_comp : IsCompact D)
    (hD_sub : {β | nodePrimalObj f A g C₀ C β ≠ ⊤} ⊆ D)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p))
    {Rz : ℝ} (hRz : MonotoneOperator.metricNorm (nodeMetricOp m p σ τ)
      (z - WithLp.toLp 2 (βStar, νStar)) ≤ Rz) :
    let rNorm := nodeResidualNorm gradf A g C₀ C σ τ z
    let Rβ := sSup ((fun β ↦ ‖β - βStar‖) '' D)
    (repairDualGap f A g C₀ C gradf σ τ z ≤
        (((Rz + (Lgs + ‖βStar‖) * (Real.sqrt (σ : ℝ))⁻¹) * rNorm +
          (L_f * ‖A‖ ^ 2 / (2 * nodeSchurConst m p σ τ)) * rNorm ^ 2 : ℝ) : EReal) ∧
      (0 : EReal) ≤ repairDualGap f A g C₀ C gradf σ τ z) ∧
    (violationDualGap f A g C₀ C gradf D σ τ z ≤
        (((Rz + Rβ * (Real.sqrt (σ : ℝ))⁻¹) * rNorm +
          (L_f * ‖A‖ ^ 2 / (2 * nodeSchurConst m p σ τ)) * rNorm ^ 2 : ℝ) : EReal) ∧
      (0 : EReal) ≤ violationDualGap f A g C₀ C gradf D σ τ z) :=
  ⟨theorem_convergence_rate_repair A g C₀ C hf_conv hf_smooth hg_prop hg_conv hg_lsc
      hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hstep hLs hderiv hu hν hV
      hg_dom hLgs_nn hLgs z hRz,
    theorem_convergence_rate_violation A g C₀ C hf_conv hf_smooth hg_prop hg_conv hg_lsc
      hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hstep hLs hderiv hu hν hV
      hD_ne hD_comp hD_sub z hRz⟩

private lemma nodeCondatVuIter_dist_and_residual
    (hLs : L_f * ‖A‖ ^ 2 / 2 < nodeSchurConst m p σ τ)
    {βStar uStar : PrimalSpace p} {ζStar : PrimalSpace n} {νStar : DualConstraintSpace m p}
    (hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar))
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar)
    (hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar))
    (hV : dualViolation A m ζStar uStar νStar = 0)
    (z₀ : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) (t : ℕ) :
    let zStar := WithLp.toLp 2 (βStar, νStar)
    let R₀ := MonotoneOperator.metricNorm (nodeMetricOp m p σ τ) (z₀ - zStar)
    MonotoneOperator.metricNorm (nodeMetricOp m p σ τ)
        (nodeCondatVuIter gradf A g C₀ C σ τ z₀ t - zStar) ≤ R₀ ∧
      nodeResidualNorm gradf A g C₀ C σ τ (nodeCondatVuIter gradf A g C₀ C σ τ z₀ t) ≤
        condatVuRateBound (nodeSchurConst m p σ τ) L_f ‖A‖ R₀ t := by
  intro zStar R₀
  have hstep : 0 < nodeSchurConst m p σ τ :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg hf_smooth.nonneg (sq_nonneg _)) zero_le_two) hLs
  have hzStar : Function.IsFixedPt (nodeCondatVuStep gradf A g C₀ C σ τ) zStar :=
    (isFixedPt_nodeCondatVuStep_iff gradf A hg_prop hg_conv hg_lsc hne
      hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ zStar).mpr
    (isNodeSaddlePoint_of_kkt A g C₀ C hf_smooth.hasFDerivAt hderiv hu hν hV)
  refine ⟨?_, ?_⟩
  · induction t with
    | zero => simp [R₀, nodeCondatVuIter_zero]
    | succ k ih =>
      rw [nodeCondatVuIter_succ]
      have hne_step := isMetricNonexpansive_nodeCondatVuStep A g C₀ C hf_conv hf_smooth
        hg_prop hg_conv hg_lsc hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hstep hLs.le
        (nodeCondatVuIter gradf A g C₀ C σ τ z₀ k) zStar
      rw [hzStar.eq] at hne_step; exact hne_step.trans ih
  · rw [nodeResidualNorm_def, nodeResidualVec_def, ← nodeCondatVuIter_succ]
    exact metricNorm_sub_nodeCondatVuIter_le A g C₀ C hf_conv hf_smooth hg_prop hg_conv hg_lsc
      hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hLs z₀ hzStar t

/-- Explicit $O((t + 1)^{-1/2})$ dual-gap bound for `algSafeLowerBoundRepair` along
`nodeCondatVuIter`. -/
theorem repairDualGap_nodeCondatVuIter_le
    (hLs : L_f * ‖A‖ ^ 2 / 2 < nodeSchurConst m p σ τ)
    {βStar uStar : PrimalSpace p} {ζStar : PrimalSpace n} {νStar : DualConstraintSpace m p}
    (hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar))
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar)
    (hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar))
    (hV : dualViolation A m ζStar uStar νStar = 0)
    (hg_dom : ∀ u : PrimalSpace p, TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u ≠ ⊤)
    {Lgs : ℝ} (hLgs_nn : 0 ≤ Lgs) (hLgs : ∀ u₁ u₂ : PrimalSpace p,
      |(TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u₁).toReal -
        (TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u₂).toReal| ≤ Lgs * ‖u₁ - u₂‖)
    (z₀ : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) (t : ℕ) :
    let schur := nodeSchurConst m p σ τ
    let R₀ := MonotoneOperator.metricNorm (nodeMetricOp m p σ τ) (z₀ - WithLp.toLp 2 (βStar, νStar))
    let rBound := Real.sqrt ((2 * schur) / ((2 * schur - L_f * ‖A‖ ^ 2) * ((t : ℝ) + 1))) * R₀
    repairDualGap f A g C₀ C gradf σ τ (nodeCondatVuIter gradf A g C₀ C σ τ z₀ t) ≤
      (((R₀ + (Lgs + ‖βStar‖) * (Real.sqrt (σ : ℝ))⁻¹) * rBound +
        (L_f * ‖A‖ ^ 2 / (2 * schur)) * rBound ^ 2 : ℝ) : EReal) := by
  intro schur R₀ rBound
  have hstep : 0 < schur :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg hf_smooth.nonneg (sq_nonneg _)) zero_le_two) hLs
  obtain ⟨hdist, hres⟩ := nodeCondatVuIter_dist_and_residual A g C₀ C hf_conv hf_smooth
    hg_prop hg_conv hg_lsc hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hLs hderiv hu hν hV z₀ t
  have hrate := (theorem_convergence_rate_repair A g C₀ C hf_conv hf_smooth hg_prop hg_conv hg_lsc
    hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hstep hLs.le hderiv hu hν hV
    hg_dom hLgs_nn hLgs (nodeCondatVuIter gradf A g C₀ C σ τ z₀ t) hdist).1
  exact iter_gap_le_of_rate (mul_nonneg hf_smooth.nonneg (sq_nonneg _)) hstep
    (add_nonneg (MonotoneOperator.metricNorm_nonneg _ _)
      (mul_nonneg (add_nonneg hLgs_nn (norm_nonneg _)) (inv_nonneg.mpr (Real.sqrt_nonneg _))))
    (nodeResidualNorm_nonneg _ _ _ _ _ _ _ _) hres hrate

/-- Explicit $O((t + 1)^{-1/2})$ dual-gap bound for `algSafeLowerBoundViolation` along
`nodeCondatVuIter`. -/
theorem violationDualGap_nodeCondatVuIter_le
    (hLs : L_f * ‖A‖ ^ 2 / 2 < nodeSchurConst m p σ τ)
    {βStar uStar : PrimalSpace p} {ζStar : PrimalSpace n} {νStar : DualConstraintSpace m p}
    (hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar))
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar)
    (hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar))
    (hV : dualViolation A m ζStar uStar νStar = 0)
    {D : Set (PrimalSpace p)} (hD_ne : D.Nonempty) (hD_comp : IsCompact D)
    (hD_sub : {β | nodePrimalObj f A g C₀ C β ≠ ⊤} ⊆ D)
    (z₀ : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) (t : ℕ) :
    let schur := nodeSchurConst m p σ τ
    let R₀ := MonotoneOperator.metricNorm (nodeMetricOp m p σ τ) (z₀ - WithLp.toLp 2 (βStar, νStar))
    let Rβ := sSup ((fun β ↦ ‖β - βStar‖) '' D)
    let rBound := Real.sqrt ((2 * schur) / ((2 * schur - L_f * ‖A‖ ^ 2) * ((t : ℝ) + 1))) * R₀
    violationDualGap f A g C₀ C gradf D σ τ (nodeCondatVuIter gradf A g C₀ C σ τ z₀ t) ≤
      (((R₀ + Rβ * (Real.sqrt (σ : ℝ))⁻¹) * rBound +
        (L_f * ‖A‖ ^ 2 / (2 * schur)) * rBound ^ 2 : ℝ) : EReal) := by
  intro schur R₀ Rβ rBound
  have hstep : 0 < schur :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg hf_smooth.nonneg (sq_nonneg _)) zero_le_two) hLs
  obtain ⟨hdist, hres⟩ := nodeCondatVuIter_dist_and_residual A g C₀ C hf_conv hf_smooth
    hg_prop hg_conv hg_lsc hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hLs hderiv hu hν hV z₀ t
  have hrate := (theorem_convergence_rate_violation A g C₀ C hf_conv hf_smooth hg_prop hg_conv
    hg_lsc hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hstep hLs.le hderiv hu hν hV
    hD_ne hD_comp hD_sub (nodeCondatVuIter gradf A g C₀ C σ τ z₀ t) hdist).1
  have hβStar_mem := kkt_betaStar_mem_domain hf_conv A hg_prop hne hderiv hu hν hV hD_sub
  have hRβ_nn : 0 ≤ Rβ := le_csSup
    (hD_comp.image (continuous_id.sub continuous_const).norm).bddAbove ⟨βStar, hβStar_mem, by simp⟩
  exact iter_gap_le_of_rate (mul_nonneg hf_smooth.nonneg (sq_nonneg _)) hstep
    (add_nonneg (MonotoneOperator.metricNorm_nonneg _ _)
      (mul_nonneg hRβ_nn (inv_nonneg.mpr (Real.sqrt_nonneg _))))
    (nodeResidualNorm_nonneg _ _ _ _ _ _ _ _) hres hrate

/-- Asymptotic convergence `algSafeLowerBoundRepair (z t) → dualOptimalValue` along
`nodeCondatVuIter`. -/
theorem tendsto_algSafeLowerBoundRepair_of_condatVuIter
    (hLs : L_f * ‖A‖ ^ 2 / 2 < nodeSchurConst m p σ τ)
    {βStar uStar : PrimalSpace p} {ζStar : PrimalSpace n} {νStar : DualConstraintSpace m p}
    (hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar))
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar)
    (hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar))
    (hV : dualViolation A m ζStar uStar νStar = 0)
    (hg_dom : ∀ u : PrimalSpace p, TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u ≠ ⊤)
    {Lgs : ℝ} (hLgs_nn : 0 ≤ Lgs) (hLgs : ∀ u₁ u₂ : PrimalSpace p,
      |(TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u₁).toReal -
        (TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u₂).toReal| ≤ Lgs * ‖u₁ - u₂‖)
    (z₀ : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    Tendsto (fun t : ℕ ↦ algSafeLowerBoundRepair f A g C₀ C gradf σ τ
      (nodeCondatVuIter gradf A g C₀ C σ τ z₀ t)) atTop (𝓝 (dualOptimalValue f A g C₀ C)) :=
  tendsto_of_gap_between (dualOptimalValue_eq_coe hf_conv A hg_prop hne hderiv hu hν hV)
    (fun t ↦ (lemma_lower_bounds_are_valid_repair hf_conv A hg_prop hne hderiv hu hν hV
      gradf σ τ (nodeCondatVuIter gradf A g C₀ C σ τ z₀ t)).2)
    (fun t ↦ repairDualGap_nodeCondatVuIter_le A g C₀ C hf_conv hf_smooth hg_prop hg_conv hg_lsc
      hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hLs hderiv hu hν hV
      hg_dom hLgs_nn hLgs z₀ t)
    (tendsto_condatVuRateBound (nodeSchurConst m p σ τ) L_f ‖A‖
      (MonotoneOperator.metricNorm (nodeMetricOp m p σ τ) (z₀ - WithLp.toLp 2 (βStar, νStar))))

/-- Asymptotic convergence `algSafeLowerBoundViolation (z t) → dualOptimalValue` along
`nodeCondatVuIter`. -/
theorem tendsto_algSafeLowerBoundViolation_of_condatVuIter
    (hLs : L_f * ‖A‖ ^ 2 / 2 < nodeSchurConst m p σ τ)
    {βStar uStar : PrimalSpace p} {ζStar : PrimalSpace n} {νStar : DualConstraintSpace m p}
    (hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar))
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar)
    (hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar))
    (hV : dualViolation A m ζStar uStar νStar = 0)
    {D : Set (PrimalSpace p)} (hD_ne : D.Nonempty) (hD_comp : IsCompact D)
    (hD_sub : {β | nodePrimalObj f A g C₀ C β ≠ ⊤} ⊆ D)
    (z₀ : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    Tendsto (fun t : ℕ ↦ algSafeLowerBoundViolation f A g C₀ C gradf D σ τ
      (nodeCondatVuIter gradf A g C₀ C σ τ z₀ t)) atTop (𝓝 (dualOptimalValue f A g C₀ C)) :=
  tendsto_of_gap_between (dualOptimalValue_eq_coe hf_conv A hg_prop hne hderiv hu hν hV)
    (fun t ↦ (lemma_lower_bounds_are_valid_violation hf_conv A hg_prop hne hderiv hu hν hV
      hD_ne hD_sub gradf σ τ (nodeCondatVuIter gradf A g C₀ C σ τ z₀ t)).2)
    (fun t ↦ violationDualGap_nodeCondatVuIter_le A g C₀ C hf_conv hf_smooth hg_prop hg_conv hg_lsc
      hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hLs hderiv hu hν hV
      hD_ne hD_comp hD_sub z₀ t)
    (tendsto_condatVuRateBound (nodeSchurConst m p σ τ) L_f ‖A‖
      (MonotoneOperator.metricNorm (nodeMetricOp m p σ τ) (z₀ - WithLp.toLp 2 (βStar, νStar))))
end ConvergenceRates


/-! ### 6. Non-Degenerate Joint Primal–Dual Witness -/

private lemma fenchelConjugate_erealIndicator_closedBall_two (u : PrimalSpace 2) :
    TauCeti.fenchelConjugate (innerₗ (PrimalSpace 2))
        (TauCeti.erealIndicator (Metric.closedBall (0 : PrimalSpace 2) 2)) u =
      ((2 * ‖u‖ : ℝ) : EReal) := by
  change supportFun (Metric.closedBall (0 : PrimalSpace 2) 2) u = _
  refine le_antisymm (supportFun_le_iff.2 fun β hβ ↦ EReal.coe_le_coe_iff.2 ?_) ?_
  · have hβ_norm : ‖β‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hβ
    exact (real_inner_le_norm β u).trans (by
      simpa [mul_comm] using mul_le_mul_of_nonneg_right hβ_norm (norm_nonneg u))
  · by_cases hu : u = 0
    · subst hu; simpa using le_supportFun
        (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 2)) (v := (0 : PrimalSpace 2))
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let β : PrimalSpace 2 := (2 / ‖u‖) • u
      have hβ_mem : β ∈ Metric.closedBall (0 : PrimalSpace 2) 2 := by
        simp [β, Metric.mem_closedBall, dist_zero_right, norm_smul, div_mul_cancel₀ _ hu_pos.ne']
      have hinner : ⟪β, u⟫_ℝ = 2 * ‖u‖ := by
        rw [inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real,
          div_mul_eq_mul_div, mul_div_assoc, sq, mul_div_cancel_left₀ _ hu_pos.ne']
      simpa [hinner] using le_supportFun hβ_mem (v := u)

/-- Joint non-vacuity witness on `PrimalSpace 2` with `m = 1` linear constraint, `L_f = 1`,
`Lgs = 2`, nontrivial KKT tuple `(βStar, ζStar, uStar, νStar)`, and compact domain `D`. -/
theorem exists_nontrivial_joint_primal_dual_witness :
    ∃ (f : PrimalSpace 2 → ℝ) (gradf : PrimalSpace 2 → PrimalSpace 2)
      (A : PrimalSpace 2 →L[ℝ] PrimalSpace 2) (g : PrimalSpace 2 → EReal)
      (C₀ : Set (PrimalSpace 2)) (C : Fin 1 → Set (PrimalSpace 2)) (σ τ : ℝ≥0)
      (βStar uStar : PrimalSpace 2) (ζStar : PrimalSpace 2) (νStar : DualConstraintSpace 1 2)
      (D : Set (PrimalSpace 2)) (z₀ : WithLp 2 (PrimalSpace 2 × DualConstraintSpace 1 2)),
      ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad 1 f gradf ∧ TauCeti.IsProper g ∧
      Convex ℝ {qr : PrimalSpace 2 × ℝ | g qr.1 ≤ qr.2} ∧ LowerSemicontinuous g ∧
      (C₀ ∩ ⋂ i, C i).Nonempty ∧ Convex ℝ C₀ ∧ (∀ i, Convex ℝ (C i)) ∧
      IsClosed C₀ ∧ (∀ i, IsClosed (C i)) ∧ 0 < σ ∧ 0 < τ ∧
      1 * ‖A‖ ^ 2 / 2 < nodeSchurConst 1 2 σ τ ∧
      HasFDerivAt f (innerSL ℝ ζStar) (A βStar) ∧
      uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace 2)) g βStar ∧
      νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace 1 2))
        (nodeConstraintIndicator C₀ C) (stackedIdOp 1 2 βStar) ∧
      dualViolation A 1 ζStar uStar νStar = 0 ∧
      (∀ u : PrimalSpace 2, TauCeti.fenchelConjugate (innerₗ (PrimalSpace 2)) g u ≠ ⊤) ∧
      (∀ u₁ u₂ : PrimalSpace 2,
        |(TauCeti.fenchelConjugate (innerₗ (PrimalSpace 2)) g u₁).toReal -
          (TauCeti.fenchelConjugate (innerₗ (PrimalSpace 2)) g u₂).toReal| ≤ 2 * ‖u₁ - u₂‖) ∧
      D.Nonempty ∧ IsCompact D ∧ {β | nodePrimalObj f A g C₀ C β ≠ ⊤} ⊆ D ∧
      βStar ≠ 0 ∧ z₀ ≠ 0 ∧
      Tendsto (fun t : ℕ ↦ algSafeLowerBoundRepair f A g C₀ C gradf σ τ
        (nodeCondatVuIter gradf A g C₀ C σ τ z₀ t)) atTop (𝓝 (dualOptimalValue f A g C₀ C)) ∧
      Tendsto (fun t : ℕ ↦ algSafeLowerBoundViolation f A g C₀ C gradf D σ τ
        (nodeCondatVuIter gradf A g C₀ C σ τ z₀ t)) atTop
        (𝓝 (dualOptimalValue f A g C₀ C)) := by
  let f : PrimalSpace 2 → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let gradf : PrimalSpace 2 → PrimalSpace 2 := id
  let A : PrimalSpace 2 →L[ℝ] PrimalSpace 2 := ContinuousLinearMap.id ℝ (PrimalSpace 2)
  let D : Set (PrimalSpace 2) := Metric.closedBall (0 : PrimalSpace 2) 2
  let g : PrimalSpace 2 → EReal := TauCeti.erealIndicator D
  let C₀ : Set (PrimalSpace 2) := {β : PrimalSpace 2 | 1 ≤ β 0}
  let C : Fin 1 → Set (PrimalSpace 2) := fun _ ↦ {β : PrimalSpace 2 | 0 ≤ β 1}
  let σ : ℝ≥0 := ⟨1 / 4, by norm_num⟩; let τ : ℝ≥0 := ⟨1 / 4, by norm_num⟩
  let βStar : PrimalSpace 2 := WithLp.toLp 2 ![1, 0]
  let νStar : DualConstraintSpace 1 2 :=
    WithLp.toLp 2 (Fin.cases (WithLp.toLp 2 ![-1, 0]) (fun _ ↦ (0 : PrimalSpace 2)))
  let z₀ : WithLp 2 (PrimalSpace 2 × DualConstraintSpace 1 2) := WithLp.toLp 2 (0, νStar)
  have hf_conv : ConvexOn ℝ Set.univ f := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [f, smul_eq_mul]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (a • x) (b • y)).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])) 2
    have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      conv_lhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
      ring
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]⟩
  have hf_smooth : TauCeti.HasLipschitzGrad 1 f gradf := TauCeti.hasLipschitzGrad_half_norm_sq
  have hg_prop : TauCeti.IsProper g := TauCeti.isProper_iff.mpr ⟨TauCeti.erealIndicator_ne_bot D, 0,
    by change TauCeti.erealIndicator D 0 ≠ ⊤
       rw [TauCeti.erealIndicator_of_mem (Metric.mem_closedBall_self (by norm_num))]
       exact EReal.zero_ne_top⟩
  have hg_conv : Convex ℝ {qr : PrimalSpace 2 × ℝ | g qr.1 ≤ qr.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.mpr (convex_closedBall (0 : PrimalSpace 2) 2)
  have hg_lsc : LowerSemicontinuous g :=
    TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr Metric.isClosed_closedBall
  have hβStar_C₀ : βStar ∈ C₀ := by change (1 : ℝ) ≤ (WithLp.toLp 2 ![1, 0] : PrimalSpace 2) 0; simp
  have hβStar_C : ∀ i, βStar ∈ C i := fun _ ↦ by
    change (0 : ℝ) ≤ (WithLp.toLp 2 ![1, 0] : PrimalSpace 2) 1; simp
  have hne : (C₀ ∩ ⋂ i, C i).Nonempty := ⟨βStar, hβStar_C₀, Set.mem_iInter.mpr hβStar_C⟩
  have hC₀_conv : Convex ℝ C₀ := fun β₁ h₁ β₂ h₂ a b ha hb _ ↦ by
    change (1 : ℝ) ≤ β₁ 0 at h₁; change (1 : ℝ) ≤ β₂ 0 at h₂
    change (1 : ℝ) ≤ (a • β₁ + b • β₂) 0; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  have hC_conv : ∀ i, Convex ℝ (C i) := fun _ β₁ h₁ β₂ h₂ a b ha hb _ ↦ by
    change (0 : ℝ) ≤ β₁ 1 at h₁; change (0 : ℝ) ≤ β₂ 1 at h₂
    change (0 : ℝ) ≤ (a • β₁ + b • β₂) 1; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)
  have hC₀_closed : IsClosed C₀ :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have hC_closed : ∀ i, IsClosed (C i) := fun _ ↦
    isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have hσ : 0 < σ := by change (0 : ℝ) < 1 / 4; norm_num
  have hτ : 0 < τ := by change (0 : ℝ) < 1 / 4; norm_num
  have hLs : 1 * ‖A‖ ^ 2 / 2 < nodeSchurConst 1 2 σ τ := by
    rw [ContinuousLinearMap.norm_id, nodeSchurConst_eq_of_pos 1 2 (by decide)]
    change (1 : ℝ) * 1 ^ 2 / 2 < (1 / 4 : ℝ)⁻¹ - (1 / 4 : ℝ) * ((1 : ℕ) + 1 : ℝ); norm_num
  have hderiv : HasFDerivAt f (innerSL ℝ βStar) (A βStar) := hf_smooth.hasFDerivAt (A βStar)
  have hu : (0 : PrimalSpace 2) ∈ TauCeti.subdifferential (innerₗ (PrimalSpace 2)) g βStar := by
    have hβStar_D : βStar ∈ D := by
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [βStar]
    refine (TauCeti.zero_mem_subdifferential_iff_forall_le
      (innerₗ (PrimalSpace 2)) hg_prop βStar).mpr fun β ↦ ?_
    change TauCeti.erealIndicator D βStar ≤ TauCeti.erealIndicator D β
    rw [TauCeti.erealIndicator_of_mem hβStar_D]; exact TauCeti.erealIndicator_nonneg D β
  have hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace 1 2))
      (nodeConstraintIndicator C₀ C) (stackedIdOp 1 2 βStar) := by
    have h0_ind : nodeConstraintIndicator C₀ C (stackedIdOp 1 2 βStar) = 0 :=
      (nodeConstraintIndicator_eq_zero_iff C₀ C _).mpr fun i ↦ by
        cases i using Fin.cases with | zero => exact hβStar_C₀ | succ j => exact hβStar_C j
    refine (TauCeti.mem_subdifferential_iff (innerₗ (DualConstraintSpace 1 2))).mpr
      ⟨by rw [h0_ind]; exact EReal.zero_ne_bot, by rw [h0_ind]; exact EReal.zero_ne_top,
        fun q ↦ ?_⟩
    rw [h0_ind, zero_add, innerₗ_apply_apply]
    by_cases hq : ∀ i : Fin 2, q i ∈ nodeConstraintBlock C₀ C i
    · have hq0 : 1 ≤ q 0 0 := hq 0
      rw [(nodeConstraintIndicator_eq_zero_iff C₀ C q).mpr hq, ← EReal.coe_zero,
        EReal.coe_le_coe_iff, PiLp.inner_apply, Fin.sum_univ_two]
      have h0 : ⟪(q - stackedIdOp 1 2 βStar).ofLp 0, νStar.ofLp 0⟫_ℝ = 1 - q 0 0 := by
        rw [PiLp.sub_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [νStar, βStar]
      have h1 : ⟪(q - stackedIdOp 1 2 βStar).ofLp 1, νStar.ofLp 1⟫_ℝ = 0 := by
        change ⟪(q - stackedIdOp 1 2 βStar).ofLp 1, (0 : PrimalSpace 2)⟫_ℝ = 0; simp
      linarith
    · rw [not_forall] at hq; obtain ⟨i₀, hi₀⟩ := hq
      rw [nodeConstraintIndicator_eq_top_of_notMem C₀ C hi₀]; exact le_top
  have hV : dualViolation A 1 βStar 0 νStar = 0 := by
    have hA_adj : ContinuousLinearMap.adjoint A = ContinuousLinearMap.id ℝ (PrimalSpace 2) :=
      ContinuousLinearMap.adjoint_id
    ext j
    change (ContinuousLinearMap.adjoint A βStar + (0 : PrimalSpace 2) +
      ContinuousLinearMap.adjoint (stackedIdOp 1 2) νStar) j = (0 : PrimalSpace 2) j
    rw [hA_adj, ContinuousLinearMap.id_apply, adjoint_stackedIdOp_apply, Fin.sum_univ_two]
    fin_cases j <;> simp [νStar, βStar] <;> rfl
  have hg_dom : ∀ u, TauCeti.fenchelConjugate (innerₗ (PrimalSpace 2)) g u ≠ ⊤ := fun u ↦ by
    rw [fenchelConjugate_erealIndicator_closedBall_two]; exact EReal.coe_ne_top _
  have hLgs : ∀ u₁ u₂ : PrimalSpace 2,
      |(TauCeti.fenchelConjugate (innerₗ (PrimalSpace 2)) g u₁).toReal -
        (TauCeti.fenchelConjugate (innerₗ (PrimalSpace 2)) g u₂).toReal| ≤
        2 * ‖u₁ - u₂‖ := fun u₁ u₂ ↦ by
    rw [fenchelConjugate_erealIndicator_closedBall_two u₁,
      fenchelConjugate_erealIndicator_closedBall_two u₂, EReal.toReal_coe, EReal.toReal_coe,
      ← mul_sub, abs_mul, abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u₁ u₂) (by norm_num)
  have hD_ne : D.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  have hD_comp : IsCompact D := isCompact_closedBall (0 : PrimalSpace 2) 2
  have hD_sub : {β | nodePrimalObj f A g C₀ C β ≠ ⊤} ⊆ D := fun β hβ ↦ by
    by_contra hnot; have hg_top : g β = ⊤ := TauCeti.erealIndicator_of_notMem hnot
    exact hβ (by
      change ((f (A β) : ℝ) : EReal) + g β + nodeConstraintIndicator C₀ C (stackedIdOp 1 2 β) = ⊤
      rw [hg_top, EReal.coe_add_top,
        EReal.top_add_of_ne_bot (nodeConstraintIndicator_ne_bot C₀ C _)])
  have hβStar_ne : βStar ≠ 0 := fun h0 ↦ by
    have h0' := congr_arg (fun v : PrimalSpace 2 ↦ v 0) h0; simp [βStar] at h0'
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
    have h0' : (z₀.ofLp.2.ofLp 0).ofLp 0 =
        ((0 : WithLp 2 (PrimalSpace 2 × DualConstraintSpace 1 2)).ofLp.2.ofLp 0).ofLp 0 := by
      rw [h0]
    simp [z₀, νStar] at h0'
  exact ⟨f, gradf, A, g, C₀, C, σ, τ, βStar, 0, βStar, νStar, D, z₀,
    hf_conv, hf_smooth, hg_prop, hg_conv, hg_lsc, hne, hC₀_conv, hC_conv, hC₀_closed, hC_closed,
    hσ, hτ, hLs, hderiv, hu, hν, hV, hg_dom, hLgs, hD_ne, hD_comp, hD_sub, hβStar_ne, hz₀_ne,
    tendsto_algSafeLowerBoundRepair_of_condatVuIter A g C₀ C hf_conv hf_smooth hg_prop hg_conv
      hg_lsc hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hLs hderiv hu hν hV
      hg_dom (by norm_num) hLgs z₀,
    tendsto_algSafeLowerBoundViolation_of_condatVuIter A g C₀ C hf_conv hf_smooth hg_prop hg_conv
      hg_lsc hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ hLs hderiv hu hν hV
      hD_ne hD_comp hD_sub z₀⟩

end Papers.arxiv_2610_26509
