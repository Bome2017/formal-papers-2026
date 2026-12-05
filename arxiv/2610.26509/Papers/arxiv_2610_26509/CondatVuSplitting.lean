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

public import PaperLib.Optimization.FirstOrder.ProximalSplitting.CondatVu
public import Papers.arxiv_2610_26509.NodeRelaxation

import PaperLib.Analysis.Variational.MoreauDecomposition
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Condat–Vũ Primal–Dual Splitting for Node Relaxations (`arXiv:2610.26509`)

Specialization of three-operator Condat–Vũ primal–dual splitting to the composite branch-and-bound
node relaxation `f (A β) + g β + nodeConstraintIndicator C₀ C (stackedIdOp m p β)` from Section 3.2
and Appendix B of *First-Order Primal-Dual Repairs for Scalable
Branch and Bound* by Francesco Pivi, Jiachang Liu, and Andrea Lodi (`arXiv:2610.26509`).

## Main declarations

* **Metric Preconditioner & Schur Complement**: `nodeMetricOp`, `nodeMetricOp_def`,
  `nodeMetricOp_apply`, `nodeSchurConst`, `nodeSchurConst_def`, `nodeSchurConst_eq_of_pos`,
  `nodeSchurConst_pos_iff`, `isMetricOperator_nodeMetricOp`,
  `nodeSchurConst_mul_norm_sq_le_metricNorm_sq`.
* **Node Splitting Step, Moreau Identity & Iteration**: `nodeCondatVuStep`, `nodeCondatVuStep_def`,
  `nodeCondatVuStep_fst`, `nodeCondatVuStep_snd`, `nodeCondatVuStep_snd_moreau`,
  `nodeCondatVuIter`, `nodeCondatVuIter_def`, `nodeCondatVuIter_zero`, `nodeCondatVuIter_succ`.
* **Saddle-Point Characterization & KKT Bridge**: `IsNodeSaddlePoint`, `isNodeSaddlePoint_def`,
  `isNodeSaddlePoint_iff`, `mem_subdifferential_nodeCondatVuStep_fst`,
  `mem_subdifferential_nodeCondatVuStep_snd`, `isFixedPt_nodeCondatVuStep_iff`,
  `kkt_of_isNodeSaddlePoint`.
* **Step-Size Equivalence, Averagedness, Fejér Descent & Convergence**:
  `stepSizeCondition_iff_lt_nodeSchurConst`, `stepSizeCondition_of_pos_dim`,
  `isMetricNonexpansive_nodeCondatVuStep`, `isMetricAveraged_nodeCondatVuStep`,
  `fejer_descent_nodeCondatVuStep`, `sum_metricNorm_sub_nodeCondatVuIter_sq_le`,
  `antitone_metricNorm_sub_nodeCondatVuIter`, `metricNorm_sub_nodeCondatVuIter_le`,
  `tendsto_nodeCondatVuIter`, `tendsto_nodeCondatVuIter_of_pos_dim`,
  `exists_nontrivial_nodeCondatVu_convergent_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2610_26509

open Filter Set Topology PaperLib
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

/-! ### 1. Node Metric Preconditioner and Schur Complement -/

/-- The **Condat–Vũ metric preconditioner** on `WithLp 2 (PrimalSpace p × DualConstraintSpace m p)`
for the node relaxation: `M (β, ν) = (σ⁻¹ • β - K† ν, -K β + τ⁻¹ • ν)`. -/
noncomputable def nodeMetricOp (m p : ℕ) (σ τ : ℝ≥0) :
    WithLp 2 (PrimalSpace p × DualConstraintSpace m p) →L[ℝ]
      WithLp 2 (PrimalSpace p × DualConstraintSpace m p) :=
  Optimization.condatVuMetricOp (stackedIdOp m p) σ τ

/-- Definitional formula for `nodeMetricOp`. -/
theorem nodeMetricOp_def (m p : ℕ) (σ τ : ℝ≥0) :
    nodeMetricOp m p σ τ = Optimization.condatVuMetricOp (stackedIdOp m p) σ τ :=
  rfl

/-- Coordinatewise application formula for `nodeMetricOp`. -/
@[simp, grind =]
theorem nodeMetricOp_apply (m p : ℕ) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    nodeMetricOp m p σ τ z =
      WithLp.toLp 2
        ((σ : ℝ)⁻¹ • z.ofLp.1 - ContinuousLinearMap.adjoint (stackedIdOp m p) z.ofLp.2,
          -(stackedIdOp m p z.ofLp.1) + (τ : ℝ)⁻¹ • z.ofLp.2) :=
  Optimization.condatVuMetricOp_apply (stackedIdOp m p) σ τ z

/-- The **Schur complement constant** `s = σ⁻¹ - τ * ‖K‖ ^ 2` of `nodeMetricOp`. -/
noncomputable def nodeSchurConst (m p : ℕ) (σ τ : ℝ≥0) : ℝ :=
  (σ : ℝ)⁻¹ - (τ : ℝ) * ‖stackedIdOp m p‖ ^ 2

/-- Definitional formula for `nodeSchurConst`. -/
theorem nodeSchurConst_def (m p : ℕ) (σ τ : ℝ≥0) :
    nodeSchurConst m p σ τ = (σ : ℝ)⁻¹ - (τ : ℝ) * ‖stackedIdOp m p‖ ^ 2 :=
  rfl

/-- Closed-form Schur complement constant `s = σ⁻¹ - τ * (m + 1)` when `0 < p`. -/
theorem nodeSchurConst_eq_of_pos (m p : ℕ) (hp : 0 < p) (σ τ : ℝ≥0) :
    nodeSchurConst m p σ τ = (σ : ℝ)⁻¹ - (τ : ℝ) * (m + 1 : ℝ) := by
  rw [nodeSchurConst_def, opNorm_stackedIdOp_sq m p hp]

/-- Positivity of `nodeSchurConst m p σ τ` holds iff `σ * τ * ‖K‖ ^ 2 < 1`. -/
theorem nodeSchurConst_pos_iff (m p : ℕ) {σ : ℝ≥0} (hσ : 0 < σ) (τ : ℝ≥0) :
    0 < nodeSchurConst m p σ τ ↔ (σ : ℝ) * (τ : ℝ) * ‖stackedIdOp m p‖ ^ 2 < 1 := by
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  rw [nodeSchurConst_def, sub_pos, mul_assoc, ← one_div, lt_div_iff₀' hσ_pos]

/-- Spectral positive definiteness of `nodeMetricOp m p σ τ` whenever `0 < σ`, `0 < τ`, and
`0 < nodeSchurConst m p σ τ`. -/
theorem isMetricOperator_nodeMetricOp (m p : ℕ) {σ τ : ℝ≥0}
    (hσ : 0 < σ) (hτ : 0 < τ) (hstep : 0 < nodeSchurConst m p σ τ) :
    MonotoneOperator.IsMetricOperator (nodeMetricOp m p σ τ)
      ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖stackedIdOp m p‖) * min (σ : ℝ)⁻¹ (τ : ℝ)⁻¹)
      ((1 + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖stackedIdOp m p‖) * max (σ : ℝ)⁻¹ (τ : ℝ)⁻¹) :=
  Optimization.isMetricOperator_condatVuMetricOp hσ hτ hstep

/-- Schur-complement lower bound on the `nodeMetricOp`-norm squared:
`nodeSchurConst m p σ τ * ‖z.ofLp.1‖ ^ 2 ≤ metricNorm (nodeMetricOp m p σ τ) z ^ 2`. -/
theorem nodeSchurConst_mul_norm_sq_le_metricNorm_sq (m p : ℕ) {σ τ : ℝ≥0}
    (hσ : 0 < σ) (hτ : 0 < τ) (hstep : 0 < nodeSchurConst m p σ τ)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    nodeSchurConst m p σ τ * ‖z.ofLp.1‖ ^ 2 ≤
      MonotoneOperator.metricNorm (nodeMetricOp m p σ τ) z ^ 2 :=
  Optimization.schur_mul_norm_sq_le_metricNorm_sq hσ hτ hstep z

/-! ### 2. Node Condat–Vũ Step, Moreau Dual Identity, and Iteration -/

/-- **Condat–Vũ primal–dual splitting step** specialized to the node relaxation problem. -/
noncomputable def nodeCondatVuStep {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    WithLp 2 (PrimalSpace p × DualConstraintSpace m p) :=
  Optimization.condatVuStep (fun β ↦ ContinuousLinearMap.adjoint A (gradf (A β)))
    g (nodeConstraintIndicator C₀ C) (stackedIdOp m p) σ τ z

/-- Definitional formula for `nodeCondatVuStep`. -/
theorem nodeCondatVuStep_def {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    nodeCondatVuStep gradf A g C₀ C σ τ z =
      Optimization.condatVuStep (fun β ↦ ContinuousLinearMap.adjoint A (gradf (A β)))
        g (nodeConstraintIndicator C₀ C) (stackedIdOp m p) σ τ z :=
  rfl

/-- Primal coordinate update of `nodeCondatVuStep`. -/
theorem nodeCondatVuStep_fst {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.1 =
      TauCeti.proximalMap g σ
        (z.ofLp.1 - (σ : ℝ) • (ContinuousLinearMap.adjoint A (gradf (A z.ofLp.1)) +
          ContinuousLinearMap.adjoint (stackedIdOp m p) z.ofLp.2)) :=
  rfl

/-- Dual coordinate update of `nodeCondatVuStep` in terms of the updated primal iterate. -/
theorem nodeCondatVuStep_snd {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2 =
      TauCeti.proximalMap
        (TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
          (nodeConstraintIndicator C₀ C))
        τ
        (z.ofLp.2 + (τ : ℝ) • stackedIdOp m p
          ((2 : ℝ) • (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.1 - z.ofLp.1)) :=
  rfl

/-- **Moreau identity for the dual node update**: when `(C₀ ∩ ⋂ i, C i).Nonempty`, `C₀` and each
`C i` are closed convex sets, and `0 < τ`, the dual update equals
`v - τ • prox_{τ⁻¹ h}(τ⁻¹ • v)` where `v = ν + τ • K (2 • β⁺ - β)`. -/
theorem nodeCondatVuStep_snd_moreau {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    {C₀ : Set (PrimalSpace p)} {C : Fin m → Set (PrimalSpace p)}
    (hne : (C₀ ∩ ⋂ i, C i).Nonempty)
    (hC₀_conv : Convex ℝ C₀) (hC_conv : ∀ i, Convex ℝ (C i))
    (hC₀_closed : IsClosed C₀) (hC_closed : ∀ i, IsClosed (C i))
    (σ : ℝ≥0) {τ : ℝ≥0} (hτ : 0 < τ)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    let v := z.ofLp.2 + (τ : ℝ) • stackedIdOp m p
      ((2 : ℝ) • (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.1 - z.ofLp.1)
    (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2 =
      v - (τ : ℝ) • TauCeti.proximalMap (nodeConstraintIndicator C₀ C) τ⁻¹ ((τ : ℝ)⁻¹ • v) := by
  intro v
  have hh_prop : TauCeti.IsProper (nodeConstraintIndicator C₀ C) :=
    isProper_nodeConstraintIndicator hne
  have hh_conv : Convex ℝ
      {qr : DualConstraintSpace m p × ℝ | nodeConstraintIndicator C₀ C qr.1 ≤ qr.2} :=
    convex_epigraph_nodeConstraintIndicator hC₀_conv hC_conv
  have hh_lsc : LowerSemicontinuous (nodeConstraintIndicator C₀ C) :=
    lowerSemicontinuous_nodeConstraintIndicator hC₀_closed hC_closed
  have hτ_inv : 0 < τ⁻¹ := inv_pos.mpr hτ
  have hτ_ne : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hτ).ne'
  have hmoreau := TauCeti.eq_proximalMap_add_smul_proximalMap_fenchelConjugate
    hh_prop hh_conv hh_lsc hτ_inv ((τ : ℝ)⁻¹ • v)
  have hcoe_inv : ((τ⁻¹ : ℝ≥0) : ℝ) = (τ : ℝ)⁻¹ := NNReal.coe_inv τ
  rw [inv_inv, hcoe_inv, inv_inv, smul_inv_smul₀ hτ_ne] at hmoreau
  have hsmul := congrArg (fun w : DualConstraintSpace m p ↦ (τ : ℝ) • w) hmoreau
  simp only [smul_add, smul_inv_smul₀ hτ_ne] at hsmul
  rw [nodeCondatVuStep_snd]
  exact eq_sub_of_add_eq' hsmul.symm

/-- **Node Condat–Vũ iteration sequence** `z (t + 1) = nodeCondatVuStep gradf A g C₀ C σ τ (z t)`
initialized at `z₀`. -/
noncomputable def nodeCondatVuIter {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z₀ : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) (t : ℕ) :
    WithLp 2 (PrimalSpace p × DualConstraintSpace m p) :=
  Optimization.condatVuIter (fun β ↦ ContinuousLinearMap.adjoint A (gradf (A β)))
    g (nodeConstraintIndicator C₀ C) (stackedIdOp m p) σ τ z₀ t

/-- Definitional formula for `nodeCondatVuIter`. -/
theorem nodeCondatVuIter_def {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z₀ : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) (t : ℕ) :
    nodeCondatVuIter gradf A g C₀ C σ τ z₀ t =
      Optimization.condatVuIter (fun β ↦ ContinuousLinearMap.adjoint A (gradf (A β)))
        g (nodeConstraintIndicator C₀ C) (stackedIdOp m p) σ τ z₀ t :=
  rfl

/-- Initial iterate of `nodeCondatVuIter` at `t = 0`. -/
@[simp, grind =]
theorem nodeCondatVuIter_zero {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z₀ : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    nodeCondatVuIter gradf A g C₀ C σ τ z₀ 0 = z₀ :=
  rfl

/-- Successor recurrence of `nodeCondatVuIter`. -/
@[simp, grind =]
theorem nodeCondatVuIter_succ {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p)) (σ τ : ℝ≥0)
    (z₀ : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) (t : ℕ) :
    nodeCondatVuIter gradf A g C₀ C σ τ z₀ (t + 1) =
      nodeCondatVuStep gradf A g C₀ C σ τ (nodeCondatVuIter gradf A g C₀ C σ τ z₀ t) :=
  Optimization.condatVuIter_succ (fun β ↦ ContinuousLinearMap.adjoint A (gradf (A β)))
    g (nodeConstraintIndicator C₀ C) (stackedIdOp m p) σ τ z₀ t

/-! ### 3. Saddle-Point Characterization and KKT Strong-Duality Bridge -/

/-- **Primal–dual saddle-point predicate** for the node relaxation:
`-(A† (gradf (A β)) + K† ν) ∈ ∂g(β)` and `K β ∈ ∂h*(ν)`. -/
def IsNodeSaddlePoint {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    (β : PrimalSpace p) (ν : DualConstraintSpace m p) : Prop :=
  Optimization.IsCondatVuSaddle (fun x ↦ ContinuousLinearMap.adjoint A (gradf (A x)))
    g (nodeConstraintIndicator C₀ C) (stackedIdOp m p) β ν

/-- Definitional formula for `IsNodeSaddlePoint`. -/
theorem isNodeSaddlePoint_def {m n p : ℕ} (gradf : PrimalSpace n → PrimalSpace n)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    (β : PrimalSpace p) (ν : DualConstraintSpace m p) :
    IsNodeSaddlePoint gradf A g C₀ C β ν =
      Optimization.IsCondatVuSaddle (fun x ↦ ContinuousLinearMap.adjoint A (gradf (A x)))
        g (nodeConstraintIndicator C₀ C) (stackedIdOp m p) β ν :=
  rfl

/-- Subdifferential characterization of `IsNodeSaddlePoint`. -/
@[simp, grind =]
theorem isNodeSaddlePoint_iff {m n p : ℕ} {gradf : PrimalSpace n → PrimalSpace n}
    {A : PrimalSpace p →L[ℝ] PrimalSpace n} {g : PrimalSpace p → EReal}
    {C₀ : Set (PrimalSpace p)} {C : Fin m → Set (PrimalSpace p)}
    {β : PrimalSpace p} {ν : DualConstraintSpace m p} :
    IsNodeSaddlePoint gradf A g C₀ C β ν ↔
      -(ContinuousLinearMap.adjoint A (gradf (A β)) +
          ContinuousLinearMap.adjoint (stackedIdOp m p) ν) ∈
        TauCeti.subdifferential (innerₗ (PrimalSpace p)) g β ∧
        stackedIdOp m p β ∈
          TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
            (TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
              (nodeConstraintIndicator C₀ C)) ν :=
  Iff.rfl

/-- One-step primal subdifferential inclusion for `nodeCondatVuStep`. -/
theorem mem_subdifferential_nodeCondatVuStep_fst {m n p : ℕ}
    (gradf : PrimalSpace n → PrimalSpace n) (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    {g : PrimalSpace p → EReal} (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    {σ : ℝ≥0} (τ : ℝ≥0)
    (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {qr : PrimalSpace p × ℝ | g qr.1 ≤ qr.2})
    (hg_lsc : LowerSemicontinuous g) (hσ : 0 < σ)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    (σ : ℝ)⁻¹ • (z.ofLp.1 - (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.1) -
        ContinuousLinearMap.adjoint A (gradf (A z.ofLp.1)) -
        ContinuousLinearMap.adjoint (stackedIdOp m p) z.ofLp.2 ∈
      TauCeti.subdifferential (innerₗ (PrimalSpace p)) g
        (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.1 :=
  Optimization.mem_subdifferential_condatVuStep_fst
    (fun β ↦ ContinuousLinearMap.adjoint A (gradf (A β)))
    (nodeConstraintIndicator C₀ C) (stackedIdOp m p) τ hg_prop hg_conv hg_lsc hσ z

/-- One-step dual subdifferential inclusion for `nodeCondatVuStep`. -/
theorem mem_subdifferential_nodeCondatVuStep_snd {m n p : ℕ}
    (gradf : PrimalSpace n → PrimalSpace n) (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    (g : PrimalSpace p → EReal) {C₀ : Set (PrimalSpace p)} {C : Fin m → Set (PrimalSpace p)}
    (σ : ℝ≥0) {τ : ℝ≥0}
    (hne : (C₀ ∩ ⋂ i, C i).Nonempty)
    (hC₀_conv : Convex ℝ C₀) (hC_conv : ∀ i, Convex ℝ (C i))
    (hC₀_closed : IsClosed C₀) (hC_closed : ∀ i, IsClosed (C i))
    (hτ : 0 < τ) (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    (τ : ℝ)⁻¹ • (z.ofLp.2 - (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2) +
        stackedIdOp m p
          ((2 : ℝ) • (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.1 - z.ofLp.1) ∈
      TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
        (TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
          (nodeConstraintIndicator C₀ C))
        (nodeCondatVuStep gradf A g C₀ C σ τ z).ofLp.2 :=
  Optimization.mem_subdifferential_condatVuStep_snd
    (fun β ↦ ContinuousLinearMap.adjoint A (gradf (A β))) g (stackedIdOp m p) σ
    (isProper_nodeConstraintIndicator hne)
    (convex_epigraph_nodeConstraintIndicator hC₀_conv hC_conv)
    (lowerSemicontinuous_nodeConstraintIndicator hC₀_closed hC_closed) hτ z

/-- Fixed-point characterization of `nodeCondatVuStep` via `IsNodeSaddlePoint`. -/
theorem isFixedPt_nodeCondatVuStep_iff {m n p : ℕ}
    (gradf : PrimalSpace n → PrimalSpace n) (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    {g : PrimalSpace p → EReal} {C₀ : Set (PrimalSpace p)} {C : Fin m → Set (PrimalSpace p)}
    {σ τ : ℝ≥0}
    (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {qr : PrimalSpace p × ℝ | g qr.1 ≤ qr.2})
    (hg_lsc : LowerSemicontinuous g)
    (hne : (C₀ ∩ ⋂ i, C i).Nonempty)
    (hC₀_conv : Convex ℝ C₀) (hC_conv : ∀ i, Convex ℝ (C i))
    (hC₀_closed : IsClosed C₀) (hC_closed : ∀ i, IsClosed (C i))
    (hσ : 0 < σ) (hτ : 0 < τ)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    Function.IsFixedPt (nodeCondatVuStep gradf A g C₀ C σ τ) z ↔
      IsNodeSaddlePoint gradf A g C₀ C z.ofLp.1 z.ofLp.2 :=
  Optimization.isFixedPt_condatVuStep_iff
    (fun β ↦ ContinuousLinearMap.adjoint A (gradf (A β))) (stackedIdOp m p)
    hg_prop hg_conv hg_lsc
    (isProper_nodeConstraintIndicator hne)
    (convex_epigraph_nodeConstraintIndicator hC₀_conv hC_conv)
    (lowerSemicontinuous_nodeConstraintIndicator hC₀_closed hC_closed) hσ hτ z

/-- **KKT strong-duality bridge from saddle points**: any `IsNodeSaddlePoint` pair
`(βStar, νStar)` induces KKT multipliers `(ζStar, uStar, νStar)` with zero dual violation,
zero duality gap `d⋆ = p_N⋆`, and global node optimality of `βStar`. -/
theorem kkt_of_isNodeSaddlePoint {m n p : ℕ}
    {f : PrimalSpace n → ℝ} {gradf : PrimalSpace n → PrimalSpace n}
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : ∀ y : PrimalSpace n, HasFDerivAt f (innerSL ℝ (gradf y)) y)
    (hne : (C₀ ∩ ⋂ i, C i).Nonempty)
    (hC₀_conv : Convex ℝ C₀) (hC_conv : ∀ i, Convex ℝ (C i))
    (hC₀_closed : IsClosed C₀) (hC_closed : ∀ i, IsClosed (C i))
    {βStar : PrimalSpace p} {νStar : DualConstraintSpace m p}
    (hsaddle : IsNodeSaddlePoint gradf A g C₀ C βStar νStar) :
    let ζStar := gradf (A βStar)
    let uStar := repairedDualU A m ζStar νStar
    HasFDerivAt f (innerSL ℝ ζStar) (A βStar) ∧
      uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar ∧
      νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
        (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar) ∧
      dualViolation A m ζStar uStar νStar = 0 ∧
      nodePrimalObj f A g C₀ C βStar = dualObj f A g C₀ C ζStar uStar νStar ∧
      dualOptimalValue f A g C₀ C = nodeOptimalValue f A g C₀ C ∧
      IsMinOn (nodePrimalObj f A g C₀ C) Set.univ βStar := by
  intro ζStar uStar
  obtain ⟨hsub_g, hsub_hc⟩ := isNodeSaddlePoint_iff.mp hsaddle
  have hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar) := hf_diff (A βStar)
  have hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar := by
    have hu_eq : uStar = -(ContinuousLinearMap.adjoint A (gradf (A βStar)) +
        ContinuousLinearMap.adjoint (stackedIdOp m p) νStar) :=
      (neg_add (ContinuousLinearMap.adjoint A (gradf (A βStar)))
        (ContinuousLinearMap.adjoint (stackedIdOp m p) νStar)).symm
    rwa [hu_eq]
  have hh_prop : TauCeti.IsProper (nodeConstraintIndicator C₀ C) :=
    isProper_nodeConstraintIndicator hne
  have hh_conv : Convex ℝ
      {qr : DualConstraintSpace m p × ℝ | nodeConstraintIndicator C₀ C qr.1 ≤ qr.2} :=
    convex_epigraph_nodeConstraintIndicator hC₀_conv hC_conv
  have hh_lsc : LowerSemicontinuous (nodeConstraintIndicator C₀ C) :=
    lowerSemicontinuous_nodeConstraintIndicator hC₀_closed hC_closed
  have hflip : (innerₗ (DualConstraintSpace m p)).flip = innerₗ (DualConstraintSpace m p) := by
    ext x y
    exact real_inner_comm x y
  have hbiconj : TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p)).flip
      (TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
        (nodeConstraintIndicator C₀ C)) (stackedIdOp m p βStar) =
      nodeConstraintIndicator C₀ C (stackedIdOp m p βStar) := by
    rw [hflip]
    exact congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      hh_conv hh_lsc hh_prop.ne_bot) (stackedIdOp m p βStar)
  have hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar) :=
    (TauCeti.mem_subdifferential_fenchelConjugate_iff
      (innerₗ (DualConstraintSpace m p)) (f := nodeConstraintIndicator C₀ C)
      (y := νStar) (x := stackedIdOp m p βStar) hbiconj).mp
      (by rwa [hflip])
  have hV : dualViolation A m ζStar uStar νStar = 0 :=
    dualViolation_repairedDualU A m ζStar νStar
  obtain ⟨hobj, hgap, hmin, -⟩ :=
    kkt_strong_duality hf_conv A g C₀ C βStar ζStar uStar νStar hderiv hu hν hV
  exact ⟨hderiv, hu, hν, hV, hobj, hgap, hmin⟩

/-! ### 4. Step-Size Equivalence, Averagedness, Fejér Descent, and Convergence -/

private lemma hasLipschitzGrad_comp_continuousLinearMap {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {f : H₂ → ℝ} {gradf : H₂ → H₂} (A : H₁ →L[ℝ] H₂) {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f gradf) :
    ConvexOn ℝ Set.univ (fun x ↦ f (A x)) ∧
      TauCeti.HasLipschitzGrad (L * ‖A‖ ^ 2) (fun x ↦ f (A x))
        (fun x ↦ ContinuousLinearMap.adjoint A (gradf (A x))) := by
  obtain ⟨hL_nn, hderiv, hlip⟩ := hf_smooth
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simpa only [map_add, map_smul] using
        hf_conv.2 (Set.mem_univ (A x)) (Set.mem_univ (A y)) ha hb hab⟩,
    ⟨mul_nonneg hL_nn (sq_nonneg ‖A‖), fun x ↦ ?_, fun x y ↦ ?_⟩⟩
  · have hcomp_eq : (innerSL ℝ (gradf (A x))).comp A =
        innerSL ℝ (ContinuousLinearMap.adjoint A (gradf (A x))) := by
      ext v
      simp [ContinuousLinearMap.adjoint_inner_left]
    rw [← hcomp_eq]
    exact (hderiv (A x)).comp x A.hasFDerivAt
  · calc ‖ContinuousLinearMap.adjoint A (gradf (A x)) -
            ContinuousLinearMap.adjoint A (gradf (A y))‖
        = ‖ContinuousLinearMap.adjoint A (gradf (A x) - gradf (A y))‖ := by rw [map_sub]
      _ ≤ ‖ContinuousLinearMap.adjoint A‖ * ‖gradf (A x) - gradf (A y)‖ :=
        (ContinuousLinearMap.adjoint A).le_opNorm _
      _ = ‖A‖ * ‖gradf (A x) - gradf (A y)‖ := by simp
      _ ≤ ‖A‖ * (L * ‖A x - A y‖) :=
        mul_le_mul_of_nonneg_left (hlip (A x) (A y)) (norm_nonneg A)
      _ ≤ ‖A‖ * (L * (‖A‖ * ‖x - y‖)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ?_ hL_nn) (norm_nonneg A)
        rw [← map_sub]
        exact A.le_opNorm (x - y)
      _ = (L * ‖A‖ ^ 2) * ‖x - y‖ := by ring

/-- Equivalence between the primal–dual step-size inequality
`σ * τ * ‖K‖ ^ 2 + σ * (L_f * ‖A‖ ^ 2) / 2 < 1` and `(L_f * ‖A‖ ^ 2) / 2 < nodeSchurConst`. -/
theorem stepSizeCondition_iff_lt_nodeSchurConst (m n p : ℕ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (L_f : ℝ) {σ : ℝ≥0} (hσ : 0 < σ) (τ : ℝ≥0) :
    (σ : ℝ) * (τ : ℝ) * ‖stackedIdOp m p‖ ^ 2 + (σ : ℝ) * (L_f * ‖A‖ ^ 2) / 2 < 1 ↔
      (L_f * ‖A‖ ^ 2) / 2 < nodeSchurConst m p σ τ := by
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have hmul : (σ : ℝ) * (τ : ℝ) * ‖stackedIdOp m p‖ ^ 2 + (σ : ℝ) * (L_f * ‖A‖ ^ 2) / 2 =
      (σ : ℝ) * ((τ : ℝ) * ‖stackedIdOp m p‖ ^ 2 + (L_f * ‖A‖ ^ 2) / 2) := by
    ring
  have hdiv : (σ : ℝ) * ((τ : ℝ) * ‖stackedIdOp m p‖ ^ 2 + (L_f * ‖A‖ ^ 2) / 2) < 1 ↔
      (τ : ℝ) * ‖stackedIdOp m p‖ ^ 2 + (L_f * ‖A‖ ^ 2) / 2 < 1 / (σ : ℝ) :=
    (lt_div_iff₀' hσ_pos).symm
  rw [hmul, hdiv, one_div, nodeSchurConst_def, lt_sub_iff_add_lt']

/-- Closed-form step-size equivalence when `0 < p`, replacing `‖stackedIdOp m p‖ ^ 2` by
`(m + 1 : ℝ)`. -/
theorem stepSizeCondition_of_pos_dim (m n p : ℕ) (hp : 0 < p)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (L_f : ℝ) {σ : ℝ≥0} (hσ : 0 < σ) (τ : ℝ≥0) :
    (σ : ℝ) * (τ : ℝ) * (m + 1 : ℝ) + (σ : ℝ) * (L_f * ‖A‖ ^ 2) / 2 < 1 ↔
      (L_f * ‖A‖ ^ 2) / 2 < nodeSchurConst m p σ τ := by
  rw [← opNorm_stackedIdOp_sq m p hp]
  exact stepSizeCondition_iff_lt_nodeSchurConst m n p A L_f hσ τ

/-- **`nodeMetricOp`-nonexpansiveness of `nodeCondatVuStep`**: holds whenever `0 < σ`, `0 < τ`,
`0 < nodeSchurConst m p σ τ`, and `(L_f * ‖A‖ ^ 2) / 2 ≤ nodeSchurConst m p σ τ`. -/
theorem isMetricNonexpansive_nodeCondatVuStep {m n p : ℕ}
    {f : PrimalSpace n → ℝ} {gradf : PrimalSpace n → PrimalSpace n}
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    {L_f : ℝ} {σ τ : ℝ≥0}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {qr : PrimalSpace p × ℝ | g qr.1 ≤ qr.2})
    (hg_lsc : LowerSemicontinuous g)
    (hne : (C₀ ∩ ⋂ i, C i).Nonempty)
    (hC₀_conv : Convex ℝ C₀) (hC_conv : ∀ i, Convex ℝ (C i))
    (hC₀_closed : IsClosed C₀) (hC_closed : ∀ i, IsClosed (C i))
    (hσ : 0 < σ) (hτ : 0 < τ) (hstep : 0 < nodeSchurConst m p σ τ)
    (hLs : (L_f * ‖A‖ ^ 2) / 2 ≤ nodeSchurConst m p σ τ)
    (z₁ z₂ : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    MonotoneOperator.metricNorm (nodeMetricOp m p σ τ)
        (nodeCondatVuStep gradf A g C₀ C σ τ z₁ -
          nodeCondatVuStep gradf A g C₀ C σ τ z₂) ≤
      MonotoneOperator.metricNorm (nodeMetricOp m p σ τ) (z₁ - z₂) := by
  obtain ⟨hcomp_conv, hcomp_smooth⟩ :=
    hasLipschitzGrad_comp_continuousLinearMap A hf_conv hf_smooth
  rw [nodeMetricOp_def, nodeCondatVuStep_def, nodeCondatVuStep_def]
  exact Optimization.isMetricNonexpansive_condatVuStep (stackedIdOp m p) hcomp_conv hcomp_smooth
    hg_prop hg_conv hg_lsc
    (isProper_nodeConstraintIndicator hne)
    (convex_epigraph_nodeConstraintIndicator hC₀_conv hC_conv)
    (lowerSemicontinuous_nodeConstraintIndicator hC₀_closed hC_closed)
    hσ hτ hstep hLs z₁ z₂

/-- **Metric $\alpha$-averagedness of `nodeCondatVuStep`**: holds under the strict step-size
condition `(L_f * ‖A‖ ^ 2) / 2 < nodeSchurConst m p σ τ`. -/
theorem isMetricAveraged_nodeCondatVuStep {m n p : ℕ}
    {f : PrimalSpace n → ℝ} {gradf : PrimalSpace n → PrimalSpace n}
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    {L_f : ℝ} {σ τ : ℝ≥0}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {qr : PrimalSpace p × ℝ | g qr.1 ≤ qr.2})
    (hg_lsc : LowerSemicontinuous g)
    (hne : (C₀ ∩ ⋂ i, C i).Nonempty)
    (hC₀_conv : Convex ℝ C₀) (hC_conv : ∀ i, Convex ℝ (C i))
    (hC₀_closed : IsClosed C₀) (hC_closed : ∀ i, IsClosed (C i))
    (hσ : 0 < σ) (hτ : 0 < τ)
    (hLs : (L_f * ‖A‖ ^ 2) / 2 < nodeSchurConst m p σ τ) :
    MonotoneOperator.IsMetricAveraged (nodeMetricOp m p σ τ)
      (2 * nodeSchurConst m p σ τ / (4 * nodeSchurConst m p σ τ - L_f * ‖A‖ ^ 2))
      (nodeCondatVuStep gradf A g C₀ C σ τ) := by
  obtain ⟨hcomp_conv, hcomp_smooth⟩ :=
    hasLipschitzGrad_comp_continuousLinearMap A hf_conv hf_smooth
  have hstep_eq : nodeCondatVuStep gradf A g C₀ C σ τ =
      Optimization.condatVuStep (fun β ↦ ContinuousLinearMap.adjoint A (gradf (A β)))
        g (nodeConstraintIndicator C₀ C) (stackedIdOp m p) σ τ :=
    rfl
  rw [nodeMetricOp_def, nodeSchurConst_def, hstep_eq]
  exact Optimization.isMetricAveraged_condatVuStep (stackedIdOp m p) hcomp_conv hcomp_smooth
    hg_prop hg_conv hg_lsc
    (isProper_nodeConstraintIndicator hne)
    (convex_epigraph_nodeConstraintIndicator hC₀_conv hC_conv)
    (lowerSemicontinuous_nodeConstraintIndicator hC₀_closed hC_closed)
    hσ hτ hLs

/-- **One-step Fejér descent toward any fixed point** of `nodeCondatVuStep`. -/
theorem fejer_descent_nodeCondatVuStep {m n p : ℕ}
    {f : PrimalSpace n → ℝ} {gradf : PrimalSpace n → PrimalSpace n}
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    {L_f : ℝ} {σ τ : ℝ≥0}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {qr : PrimalSpace p × ℝ | g qr.1 ≤ qr.2})
    (hg_lsc : LowerSemicontinuous g)
    (hne : (C₀ ∩ ⋂ i, C i).Nonempty)
    (hC₀_conv : Convex ℝ C₀) (hC_conv : ∀ i, Convex ℝ (C i))
    (hC₀_closed : IsClosed C₀) (hC_closed : ∀ i, IsClosed (C i))
    (hσ : 0 < σ) (hτ : 0 < τ)
    (hLs : (L_f * ‖A‖ ^ 2) / 2 < nodeSchurConst m p σ τ)
    {zStar : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)}
    (hzStar : Function.IsFixedPt (nodeCondatVuStep gradf A g C₀ C σ τ) zStar)
    (z : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    MonotoneOperator.metricNorm (nodeMetricOp m p σ τ)
        (nodeCondatVuStep gradf A g C₀ C σ τ z - zStar) ^ 2 ≤
      MonotoneOperator.metricNorm (nodeMetricOp m p σ τ) (z - zStar) ^ 2 -
        ((2 * nodeSchurConst m p σ τ - L_f * ‖A‖ ^ 2) / (2 * nodeSchurConst m p σ τ)) *
          MonotoneOperator.metricNorm (nodeMetricOp m p σ τ)
            (z - nodeCondatVuStep gradf A g C₀ C σ τ z) ^ 2 := by
  obtain ⟨hcomp_conv, hcomp_smooth⟩ :=
    hasLipschitzGrad_comp_continuousLinearMap A hf_conv hf_smooth
  rw [nodeMetricOp_def, nodeSchurConst_def, nodeCondatVuStep_def]
  exact Optimization.fejer_descent_condatVuStep (stackedIdOp m p) hcomp_conv hcomp_smooth
    hg_prop hg_conv hg_lsc
    (isProper_nodeConstraintIndicator hne)
    (convex_epigraph_nodeConstraintIndicator hC₀_conv hC_conv)
    (lowerSemicontinuous_nodeConstraintIndicator hC₀_closed hC_closed)
    hσ hτ hLs hzStar z

/-- **Finite-horizon squared-residual bound** for `nodeCondatVuIter`. -/
theorem sum_metricNorm_sub_nodeCondatVuIter_sq_le {m n p : ℕ}
    {f : PrimalSpace n → ℝ} {gradf : PrimalSpace n → PrimalSpace n}
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    {L_f : ℝ} {σ τ : ℝ≥0}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {qr : PrimalSpace p × ℝ | g qr.1 ≤ qr.2})
    (hg_lsc : LowerSemicontinuous g)
    (hne : (C₀ ∩ ⋂ i, C i).Nonempty)
    (hC₀_conv : Convex ℝ C₀) (hC_conv : ∀ i, Convex ℝ (C i))
    (hC₀_closed : IsClosed C₀) (hC_closed : ∀ i, IsClosed (C i))
    (hσ : 0 < σ) (hτ : 0 < τ)
    (hLs : (L_f * ‖A‖ ^ 2) / 2 < nodeSchurConst m p σ τ)
    (z₀ : WithLp 2 (PrimalSpace p × DualConstraintSpace m p))
    {zStar : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)}
    (hzStar : Function.IsFixedPt (nodeCondatVuStep gradf A g C₀ C σ τ) zStar)
    (N : ℕ) :
    ∑ t ∈ Finset.range N,
        MonotoneOperator.metricNorm (nodeMetricOp m p σ τ)
          (nodeCondatVuIter gradf A g C₀ C σ τ z₀ (t + 1) -
            nodeCondatVuIter gradf A g C₀ C σ τ z₀ t) ^ 2 ≤
      (2 * nodeSchurConst m p σ τ / (2 * nodeSchurConst m p σ τ - L_f * ‖A‖ ^ 2)) *
        MonotoneOperator.metricNorm (nodeMetricOp m p σ τ) (z₀ - zStar) ^ 2 := by
  obtain ⟨hcomp_conv, hcomp_smooth⟩ :=
    hasLipschitzGrad_comp_continuousLinearMap A hf_conv hf_smooth
  simp only [nodeMetricOp_def, nodeSchurConst_def, nodeCondatVuIter_def]
  exact Optimization.sum_metricNorm_condatVuIter_sub_sq_le (stackedIdOp m p) hcomp_conv
    hcomp_smooth hg_prop hg_conv hg_lsc
    (isProper_nodeConstraintIndicator hne)
    (convex_epigraph_nodeConstraintIndicator hC₀_conv hC_conv)
    (lowerSemicontinuous_nodeConstraintIndicator hC₀_closed hC_closed)
    hσ hτ hLs z₀ hzStar N

/-- **Monotonicity of successive step residuals** `‖z (t + 1) - z (t + 2)‖_M`. -/
theorem antitone_metricNorm_sub_nodeCondatVuIter {m n p : ℕ}
    {f : PrimalSpace n → ℝ} {gradf : PrimalSpace n → PrimalSpace n}
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    {L_f : ℝ} {σ τ : ℝ≥0}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {qr : PrimalSpace p × ℝ | g qr.1 ≤ qr.2})
    (hg_lsc : LowerSemicontinuous g)
    (hne : (C₀ ∩ ⋂ i, C i).Nonempty)
    (hC₀_conv : Convex ℝ C₀) (hC_conv : ∀ i, Convex ℝ (C i))
    (hC₀_closed : IsClosed C₀) (hC_closed : ∀ i, IsClosed (C i))
    (hσ : 0 < σ) (hτ : 0 < τ) (hstep : 0 < nodeSchurConst m p σ τ)
    (hLs : (L_f * ‖A‖ ^ 2) / 2 ≤ nodeSchurConst m p σ τ)
    (z₀ : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) (t : ℕ) :
    MonotoneOperator.metricNorm (nodeMetricOp m p σ τ)
        (nodeCondatVuIter gradf A g C₀ C σ τ z₀ (t + 1) -
          nodeCondatVuIter gradf A g C₀ C σ τ z₀ (t + 2)) ≤
      MonotoneOperator.metricNorm (nodeMetricOp m p σ τ)
        (nodeCondatVuIter gradf A g C₀ C σ τ z₀ t -
          nodeCondatVuIter gradf A g C₀ C σ τ z₀ (t + 1)) := by
  obtain ⟨hcomp_conv, hcomp_smooth⟩ :=
    hasLipschitzGrad_comp_continuousLinearMap A hf_conv hf_smooth
  simp only [nodeMetricOp_def, nodeCondatVuIter_def]
  exact Optimization.antitone_metricNorm_condatVuIter_sub (stackedIdOp m p) hcomp_conv
    hcomp_smooth hg_prop hg_conv hg_lsc
    (isProper_nodeConstraintIndicator hne)
    (convex_epigraph_nodeConstraintIndicator hC₀_conv hC_conv)
    (lowerSemicontinuous_nodeConstraintIndicator hC₀_closed hC_closed)
    hσ hτ hstep hLs z₀ t

/-- **Pointwise $O((t + 1)^{-1/2})$ residual decay rate** for `nodeCondatVuIter`. -/
theorem metricNorm_sub_nodeCondatVuIter_le {m n p : ℕ}
    {f : PrimalSpace n → ℝ} {gradf : PrimalSpace n → PrimalSpace n}
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    {L_f : ℝ} {σ τ : ℝ≥0}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {qr : PrimalSpace p × ℝ | g qr.1 ≤ qr.2})
    (hg_lsc : LowerSemicontinuous g)
    (hne : (C₀ ∩ ⋂ i, C i).Nonempty)
    (hC₀_conv : Convex ℝ C₀) (hC_conv : ∀ i, Convex ℝ (C i))
    (hC₀_closed : IsClosed C₀) (hC_closed : ∀ i, IsClosed (C i))
    (hσ : 0 < σ) (hτ : 0 < τ)
    (hLs : (L_f * ‖A‖ ^ 2) / 2 < nodeSchurConst m p σ τ)
    (z₀ : WithLp 2 (PrimalSpace p × DualConstraintSpace m p))
    {zStar : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)}
    (hzStar : Function.IsFixedPt (nodeCondatVuStep gradf A g C₀ C σ τ) zStar)
    (t : ℕ) :
    MonotoneOperator.metricNorm (nodeMetricOp m p σ τ)
        (nodeCondatVuIter gradf A g C₀ C σ τ z₀ t -
          nodeCondatVuIter gradf A g C₀ C σ τ z₀ (t + 1)) ≤
      Real.sqrt ((2 * nodeSchurConst m p σ τ) /
        ((2 * nodeSchurConst m p σ τ - L_f * ‖A‖ ^ 2) * ((t : ℝ) + 1))) *
        MonotoneOperator.metricNorm (nodeMetricOp m p σ τ) (z₀ - zStar) := by
  obtain ⟨hcomp_conv, hcomp_smooth⟩ :=
    hasLipschitzGrad_comp_continuousLinearMap A hf_conv hf_smooth
  simp only [nodeMetricOp_def, nodeSchurConst_def, nodeCondatVuIter_def]
  exact Optimization.metricNorm_condatVuIter_sub_le (stackedIdOp m p) hcomp_conv hcomp_smooth
    hg_prop hg_conv hg_lsc
    (isProper_nodeConstraintIndicator hne)
    (convex_epigraph_nodeConstraintIndicator hC₀_conv hC_conv)
    (lowerSemicontinuous_nodeConstraintIndicator hC₀_closed hC_closed)
    hσ hτ hLs z₀ hzStar t

/-- **Global convergence and primal optimality of `nodeCondatVuIter`**: under the step-size
condition `σ * τ * ‖K‖ ^ 2 + σ * (L_f * ‖A‖ ^ 2) / 2 < 1` and existence of a saddle point,
the iterates converge to a saddle point `zBar` whose primal component attains
`nodeOptimalValue f A g C₀ C`. -/
theorem tendsto_nodeCondatVuIter {m n p : ℕ}
    {f : PrimalSpace n → ℝ} {gradf : PrimalSpace n → PrimalSpace n}
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    {L_f : ℝ} {σ τ : ℝ≥0}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {qr : PrimalSpace p × ℝ | g qr.1 ≤ qr.2})
    (hg_lsc : LowerSemicontinuous g)
    (hne : (C₀ ∩ ⋂ i, C i).Nonempty)
    (hC₀_conv : Convex ℝ C₀) (hC_conv : ∀ i, Convex ℝ (C i))
    (hC₀_closed : IsClosed C₀) (hC_closed : ∀ i, IsClosed (C i))
    (hσ : 0 < σ) (hτ : 0 < τ)
    (hstep : (σ : ℝ) * (τ : ℝ) * ‖stackedIdOp m p‖ ^ 2 + (σ : ℝ) * (L_f * ‖A‖ ^ 2) / 2 < 1)
    (hsaddle : ∃ βStar νStar, IsNodeSaddlePoint gradf A g C₀ C βStar νStar)
    (z₀ : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    ∃ zBar, IsNodeSaddlePoint gradf A g C₀ C zBar.ofLp.1 zBar.ofLp.2 ∧
      Tendsto (nodeCondatVuIter gradf A g C₀ C σ τ z₀) atTop (𝓝 zBar) ∧
      nodePrimalObj f A g C₀ C zBar.ofLp.1 = nodeOptimalValue f A g C₀ C := by
  have hLs : (L_f * ‖A‖ ^ 2) / 2 < nodeSchurConst m p σ τ :=
    (stepSizeCondition_iff_lt_nodeSchurConst m n p A L_f hσ τ).mp hstep
  obtain ⟨βStar, νStar, hS⟩ := hsaddle
  let zStar : WithLp 2 (PrimalSpace p × DualConstraintSpace m p) := WithLp.toLp 2 (βStar, νStar)
  have hzStar : Function.IsFixedPt (nodeCondatVuStep gradf A g C₀ C σ τ) zStar :=
    (isFixedPt_nodeCondatVuStep_iff gradf A hg_prop hg_conv hg_lsc
      hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ zStar).mpr hS
  obtain ⟨hcomp_conv, hcomp_smooth⟩ :=
    hasLipschitzGrad_comp_continuousLinearMap A hf_conv hf_smooth
  obtain ⟨zBar, hzBar_fix, hzBar_tendsto⟩ :=
    Optimization.tendsto_condatVuIter_of_finiteDimensional (stackedIdOp m p)
      hcomp_conv hcomp_smooth hg_prop hg_conv hg_lsc
      (isProper_nodeConstraintIndicator hne)
      (convex_epigraph_nodeConstraintIndicator hC₀_conv hC_conv)
      (lowerSemicontinuous_nodeConstraintIndicator hC₀_closed hC_closed)
      hσ hτ hLs ⟨zStar, hzStar⟩ z₀
  have hzBar_saddle : IsNodeSaddlePoint gradf A g C₀ C zBar.ofLp.1 zBar.ofLp.2 :=
    (isFixedPt_nodeCondatVuStep_iff gradf A hg_prop hg_conv hg_lsc
      hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ zBar).mp hzBar_fix
  obtain ⟨-, -, -, -, -, -, hmin⟩ :=
    kkt_of_isNodeSaddlePoint A g C₀ C hf_conv hf_smooth.hasFDerivAt
      hne hC₀_conv hC_conv hC₀_closed hC_closed hzBar_saddle
  have hval : nodePrimalObj f A g C₀ C zBar.ofLp.1 = nodeOptimalValue f A g C₀ C := by
    refine le_antisymm ?_ (sInf_le ⟨zBar.ofLp.1, rfl⟩)
    refine le_sInf ?_
    rintro _ ⟨β, rfl⟩
    exact hmin (Set.mem_univ β)
  exact ⟨zBar, hzBar_saddle, hzBar_tendsto, hval⟩

/-- **Global convergence under positive dimension** (`0 < p`): uses the explicit step-size
condition `σ * τ * (m + 1) + σ * (L_f * ‖A‖ ^ 2) / 2 < 1`. -/
theorem tendsto_nodeCondatVuIter_of_pos_dim {m n p : ℕ} (hp : 0 < p)
    {f : PrimalSpace n → ℝ} {gradf : PrimalSpace n → PrimalSpace n}
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    {L_f : ℝ} {σ τ : ℝ≥0}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {qr : PrimalSpace p × ℝ | g qr.1 ≤ qr.2})
    (hg_lsc : LowerSemicontinuous g)
    (hne : (C₀ ∩ ⋂ i, C i).Nonempty)
    (hC₀_conv : Convex ℝ C₀) (hC_conv : ∀ i, Convex ℝ (C i))
    (hC₀_closed : IsClosed C₀) (hC_closed : ∀ i, IsClosed (C i))
    (hσ : 0 < σ) (hτ : 0 < τ)
    (hstep : (σ : ℝ) * (τ : ℝ) * (m + 1 : ℝ) + (σ : ℝ) * (L_f * ‖A‖ ^ 2) / 2 < 1)
    (hsaddle : ∃ βStar νStar, IsNodeSaddlePoint gradf A g C₀ C βStar νStar)
    (z₀ : WithLp 2 (PrimalSpace p × DualConstraintSpace m p)) :
    ∃ zBar, IsNodeSaddlePoint gradf A g C₀ C zBar.ofLp.1 zBar.ofLp.2 ∧
      Tendsto (nodeCondatVuIter gradf A g C₀ C σ τ z₀) atTop (𝓝 zBar) ∧
      nodePrimalObj f A g C₀ C zBar.ofLp.1 = nodeOptimalValue f A g C₀ C :=
  tendsto_nodeCondatVuIter A g C₀ C hf_conv hf_smooth hg_prop hg_conv hg_lsc
    hne hC₀_conv hC_conv hC₀_closed hC_closed hσ hτ
    ((stepSizeCondition_iff_lt_nodeSchurConst m n p A L_f hσ τ).mpr
      ((stepSizeCondition_of_pos_dim m n p hp A L_f hσ τ).mp hstep))
    hsaddle z₀

/-- **Joint non-vacuity witness** on `PrimalSpace 1` with `m = 1` linear constraint and box
`[-1, 1]`, demonstrating simultaneous satisfaction of the step-size bound, saddle-point
existence, KKT strong duality, and iterate convergence from a nonzero starting point. -/
theorem exists_nontrivial_nodeCondatVu_convergent_witness :
    ∃ (f : PrimalSpace 1 → ℝ) (gradf : PrimalSpace 1 → PrimalSpace 1)
      (A : PrimalSpace 1 →L[ℝ] PrimalSpace 1) (g : PrimalSpace 1 → EReal)
      (C₀ : Set (PrimalSpace 1)) (C : Fin 1 → Set (PrimalSpace 1))
      (σ τ : ℝ≥0) (z₀ : WithLp 2 (PrimalSpace 1 × DualConstraintSpace 1 1)),
      ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad 1 f gradf ∧
      TauCeti.IsProper g ∧ Convex ℝ {qr : PrimalSpace 1 × ℝ | g qr.1 ≤ qr.2} ∧
      LowerSemicontinuous g ∧ (C₀ ∩ ⋂ i, C i).Nonempty ∧
      Convex ℝ C₀ ∧ (∀ i, Convex ℝ (C i)) ∧ IsClosed C₀ ∧ (∀ i, IsClosed (C i)) ∧
      0 < σ ∧ 0 < τ ∧
      (σ : ℝ) * (τ : ℝ) * ((1 : ℕ) + 1 : ℝ) + (σ : ℝ) * (1 * ‖A‖ ^ 2) / 2 < 1 ∧
      z₀ ≠ 0 ∧ IsNodeSaddlePoint gradf A g C₀ C 0 0 ∧
      ∃ zBar, IsNodeSaddlePoint gradf A g C₀ C zBar.ofLp.1 zBar.ofLp.2 ∧
        Tendsto (nodeCondatVuIter gradf A g C₀ C σ τ z₀) atTop (𝓝 zBar) ∧
        nodePrimalObj f A g C₀ C zBar.ofLp.1 = nodeOptimalValue f A g C₀ C := by
  let f : PrimalSpace 1 → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let gradf : PrimalSpace 1 → PrimalSpace 1 := id
  let A : PrimalSpace 1 →L[ℝ] PrimalSpace 1 := ContinuousLinearMap.id ℝ (PrimalSpace 1)
  let g : PrimalSpace 1 → EReal := 0
  let C₀ : Set (PrimalSpace 1) := nodeBox Set.univ (fun _ ↦ (-1 : EReal)) (fun _ ↦ (1 : EReal))
  let C : Fin 1 → Set (PrimalSpace 1) := fun _ ↦ {β : PrimalSpace 1 | 0 ≤ β 0}
  let σ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  let τ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : PrimalSpace 1)
  let z₀ : WithLp 2 (PrimalSpace 1 × DualConstraintSpace 1 1) := WithLp.toLp 2 (v, 0)
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
      (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq_tri := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      conv_lhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
      ring
    have hconv_sq : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
    linarith
  have hf_smooth : TauCeti.HasLipschitzGrad 1 f gradf := TauCeti.hasLipschitzGrad_half_norm_sq
  have hg_prop : TauCeti.IsProper g := TauCeti.isProper_coe (0 : PrimalSpace 1 → ℝ)
  have hg_conv : Convex ℝ {qr : PrimalSpace 1 × ℝ | g qr.1 ≤ qr.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb _
    change (0 : EReal) ≤ (p₁.2 : EReal) at hp₁
    change (0 : EReal) ≤ (p₂.2 : EReal) at hp₂
    change (0 : EReal) ≤ ((a • p₁ + b • p₂).2 : EReal)
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    exact add_nonneg (mul_nonneg ha hp₁) (mul_nonneg hb hp₂)
  have hg_lsc : LowerSemicontinuous g := continuous_const.lowerSemicontinuous
  have h0_C₀ : (0 : PrimalSpace 1) ∈ C₀ := fun _ _ ↦ by simp
  have h0_C : ∀ i, (0 : PrimalSpace 1) ∈ C i := fun _ ↦ by
    change (0 : ℝ) ≤ (0 : PrimalSpace 1) 0
    simp
  have hne : (C₀ ∩ ⋂ i, C i).Nonempty := ⟨0, h0_C₀, Set.mem_iInter.mpr h0_C⟩
  have hC₀_conv : Convex ℝ C₀ := convex_nodeBox Set.univ _ _
  have hC_conv : ∀ i, Convex ℝ (C i) := fun _ β₁ h₁ β₂ h₂ a b ha hb _ ↦ by
    change (0 : ℝ) ≤ β₁ 0 at h₁
    change (0 : ℝ) ≤ β₂ 0 at h₂
    change (0 : ℝ) ≤ (a • β₁ + b • β₂) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)
  have hC₀_closed : IsClosed C₀ := isClosed_nodeBox Set.univ _ _
  have hC_closed : ∀ i, IsClosed (C i) := fun _ ↦
    isClosed_le continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hσ : 0 < σ := by change (0 : ℝ) < 1 / 2; norm_num
  have hτ : 0 < τ := by change (0 : ℝ) < 1 / 2; norm_num
  have hA_norm : ‖A‖ = 1 := ContinuousLinearMap.norm_id
  have hstep :
      (σ : ℝ) * (τ : ℝ) * ((1 : ℕ) + 1 : ℝ) + (σ : ℝ) * (1 * ‖A‖ ^ 2) / 2 < 1 := by
    have hσ_coe : (σ : ℝ) = 1 / 2 := rfl
    rw [hA_norm, hσ_coe]
    norm_num
  have hz₀ : z₀ ≠ 0 := fun h0 ↦ hv (congrArg (fun q ↦ q.ofLp.1) h0)
  have hsaddle0 : IsNodeSaddlePoint gradf A g C₀ C 0 0 := by
    refine isNodeSaddlePoint_iff.mpr ⟨?_, ?_⟩
    · simp only [gradf, id_eq, map_zero, add_zero, neg_zero]
      exact (TauCeti.zero_mem_subdifferential_iff_forall_le
        (innerₗ (PrimalSpace 1)) hg_prop 0).mpr fun _ ↦ le_rfl
    · have hh_prop := isProper_nodeConstraintIndicator hne
      have hhc_prop := TauCeti.isProper_fenchelConjugate_innerₗ hh_prop
        (convex_epigraph_nodeConstraintIndicator hC₀_conv hC_conv)
        (lowerSemicontinuous_nodeConstraintIndicator hC₀_closed hC_closed)
      rw [map_zero]
      refine (TauCeti.zero_mem_subdifferential_iff_forall_le
        (innerₗ (DualConstraintSpace 1 1)) hhc_prop 0).mpr fun ν ↦ ?_
      have h0_le : TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace 1 1))
          (nodeConstraintIndicator C₀ C) 0 ≤ 0 := by
        refine TauCeti.fenchelConjugate_le _ fun q ↦ ?_
        have hnn := nodeConstraintIndicator_nonneg C₀ C q
        induction hq : nodeConstraintIndicator C₀ C q with
        | bot => exact absurd hq (nodeConstraintIndicator_ne_bot C₀ C q)
        | top => simp [innerₗ_apply_apply]
        | coe r =>
          rw [hq, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hnn
          simp only [innerₗ_apply_apply, inner_zero_right, ← EReal.coe_sub, ← EReal.coe_zero,
            EReal.coe_le_coe_iff]
          linarith
      have h0_ge : (0 : EReal) ≤ TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace 1 1))
          (nodeConstraintIndicator C₀ C) ν := by
        have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (DualConstraintSpace 1 1))
          (nodeConstraintIndicator C₀ C) 0 ν
        have h0_ind : nodeConstraintIndicator C₀ C 0 = 0 :=
          (nodeConstraintIndicator_eq_zero_iff C₀ C 0).mpr fun i ↦ by
            cases i using Fin.cases with
            | zero => exact h0_C₀
            | succ j => exact h0_C j
        simpa [h0_ind] using hsub
      exact h0_le.trans h0_ge
  have hconv := tendsto_nodeCondatVuIter_of_pos_dim Nat.zero_lt_one A g C₀ C
    hf_conv hf_smooth hg_prop hg_conv hg_lsc hne hC₀_conv hC_conv hC₀_closed hC_closed
    hσ hτ hstep ⟨0, 0, hsaddle0⟩ z₀
  exact ⟨f, gradf, A, g, C₀, C, σ, τ, z₀, hf_conv, hf_smooth, hg_prop, hg_conv, hg_lsc,
    hne, hC₀_conv, hC_conv, hC₀_closed, hC_closed, hσ, hτ, hstep, hz₀, hsaddle0, hconv⟩

end Papers.arxiv_2610_26509
