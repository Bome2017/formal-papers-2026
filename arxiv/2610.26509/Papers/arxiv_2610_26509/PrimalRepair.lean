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

public import Papers.arxiv_2610_26509.NodeRelaxation

import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Order.Basic
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Primal Feasibility Repair, Anchor Search, and Problem Formulations (`arXiv:2610.26509`)

Formalization under standard Lean axioms of primal segment repair, conservative repair
coefficients, vanishing-repair convergence, Phase-I anchor search, closed-form repair thresholds,
and structural problem equivalences from Section 4.4 and Appendices E, F, and G of
*First-Order Primal-Dual Repairs for Scalable Branch and Bound* by Francesco Pivi, Jiachang Liu,
and Andrea Lodi (`arXiv:2610.26509`).

## Main declarations

* **Full-Block Segment Repair**: `segmentThreshold`, `segmentThreshold_mem_Icc`,
  `primalSegmentRepair_segmentThreshold_mem`, `segmentThreshold_le_of_mem`,
  `primalSegmentRepair_mem_of_segmentThreshold_le`, `segmentThreshold_eq_zero_of_mem`,
  `fullBlockRepairCoeff`, `algComputeSafeUpperBound`, `proposition_full_block_segment`.
* **Strict-Slack, Conservative, and Zero-Constraint Repairs**: `anchorSlack`,
  `iterateViolation`, `conservativeRepairCoeff`, `segmentRepairCoeff`, `minAnchorSlack`,
  `maxIterateViolation`, `proposition_segment_repair`, `conservative_repair_bounds`,
  `identity_repair_of_zero_constraints`.
* **Vanishing Repair and Objective Convergence**: `proposition_vanishing_repair`,
  `conservative_repair_convergence`, `tendsto_maxIterateViolation_zero_of_continuous`.
* **Anchor Search and Retained Equalities**: `anchor_margin_eq_phase_one`,
  `segmentThreshold_eq_zero_of_nonpos`, `retained_affine_equalities`.
* **Closed-Form and Conservative Repair Coefficients**: `segmentThreshold_affine`,
  `segmentThreshold_coord_lower`, `segmentThreshold_coord_lower_zero_slack`,
  `segmentThreshold_coord_upper`, `segmentThreshold_coord_upper_zero_slack`,
  `ballRepairKappa_pos_of_lt`, `segmentThreshold_euclideanBall_of_lt`,
  `segmentThreshold_euclideanBall_of_le`, `convex_l1Ball`, `conservativeRepairCoeff_l1Ball_mem`,
  `convex_secondOrderCone`, `conservativeRepairCoeff_soc_mem`, `squflToPrimal`,
  `segmentThreshold_squfl_coverage`.
* **Problem Formulations and Structural Equivalences**: `squflObjective`,
  `squfl_covering_relaxation_eq`, `squfl_covering_active_of_pos`,
  `market_portfolio_return_active`, `perspective_eq_ridge_of_binary`,
  `squfl_zero_facilities_infeasible`, `squfl_single_facility_unique`.
-/

@[expose] public section

namespace Papers.arxiv_2610_26509

open scoped InnerProduct RealInnerProductSpace Topology
open Filter

/-! ### 1. Exact Segment Threshold and Full-Block Segment Repair -/

/-- Exact segment repair threshold `inf {γ ∈ [0, 1] : (1 - γ) • β + γ • aN ∈ C}`. -/
noncomputable def segmentThreshold {p : ℕ} (C : Set (PrimalSpace p))
    (β aN : PrimalSpace p) : ℝ :=
  sInf {γ ∈ Set.Icc (0 : ℝ) 1 | primalSegmentRepair β aN γ ∈ C}

private lemma primalSegmentRepair_eq {p : ℕ} (β aN : PrimalSpace p) (α : ℝ) :
    primalSegmentRepair β aN α = (1 - α) • β + α • aN :=
  rfl

@[simp]
private lemma primalSegmentRepair_zero {p : ℕ} (β aN : PrimalSpace p) :
    primalSegmentRepair β aN 0 = β := by
  change (1 - (0 : ℝ)) • β + (0 : ℝ) • aN = β
  simp

@[simp]
private lemma primalSegmentRepair_one {p : ℕ} (β aN : PrimalSpace p) :
    primalSegmentRepair β aN 1 = aN := by
  change (1 - (1 : ℝ)) • β + (1 : ℝ) • aN = aN
  simp

private lemma nodePrimalObj_eq {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    (β : PrimalSpace p) :
    nodePrimalObj f A g C₀ C β =
      (f (A β) : EReal) + g β + nodeConstraintIndicator C₀ C (stackedIdOp m p β) :=
  rfl

private lemma continuous_primalSegmentRepair {p : ℕ} (β aN : PrimalSpace p) :
    Continuous (fun γ : ℝ ↦ primalSegmentRepair β aN γ) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

private lemma primalSegmentRepair_convex_comb {p : ℕ} (β aN : PrimalSpace p)
    {γ₀ γ : ℝ} (hle : γ₀ ≤ γ) (hlt : γ < 1) :
    primalSegmentRepair β aN γ =
      ((1 - γ) / (1 - γ₀)) • primalSegmentRepair β aN γ₀ +
        (1 - (1 - γ) / (1 - γ₀)) • aN := by
  have hpos : 0 < 1 - γ₀ := sub_pos.2 (hle.trans_lt hlt)
  have hmul : ((1 - γ) / (1 - γ₀)) * (1 - γ₀) = 1 - γ := div_mul_cancel₀ _ hpos.ne'
  ext j
  simp only [primalSegmentRepair_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc (1 - γ) * β j + γ * aN j
      = (((1 - γ) / (1 - γ₀)) * (1 - γ₀)) * β j +
          (1 - ((1 - γ) / (1 - γ₀)) * (1 - γ₀)) * aN j := by rw [hmul]; ring
    _ = ((1 - γ) / (1 - γ₀)) * ((1 - γ₀) * β j + γ₀ * aN j) +
          (1 - (1 - γ) / (1 - γ₀)) * aN j := by ring

/-- When `aN ∈ C`, `segmentThreshold C β aN` lies in `[0, 1]`. -/
theorem segmentThreshold_mem_Icc {p : ℕ} {C : Set (PrimalSpace p)}
    (β : PrimalSpace p) {aN : PrimalSpace p} (haN : aN ∈ C) :
    segmentThreshold C β aN ∈ Set.Icc (0 : ℝ) 1 := by
  let S : Set ℝ := {γ ∈ Set.Icc (0 : ℝ) 1 | primalSegmentRepair β aN γ ∈ C}
  have h1 : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by simpa using haN⟩
  exact ⟨le_csInf ⟨1, h1⟩ fun _ h ↦ h.1.1, csInf_le ⟨0, fun _ h ↦ h.1.1⟩ h1⟩

/-- When `C` is closed and `aN ∈ C`, the segment point at `segmentThreshold C β aN` lies in `C`. -/
theorem primalSegmentRepair_segmentThreshold_mem {p : ℕ} {C : Set (PrimalSpace p)}
    (hC : IsClosed C) (β : PrimalSpace p) {aN : PrimalSpace p} (haN : aN ∈ C) :
    primalSegmentRepair β aN (segmentThreshold C β aN) ∈ C := by
  let S : Set ℝ := {γ ∈ Set.Icc (0 : ℝ) 1 | primalSegmentRepair β aN γ ∈ C}
  have h1 : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by simpa using haN⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (hC.preimage (continuous_primalSegmentRepair β aN))
  exact (hS_closed.csInf_mem ⟨1, h1⟩ ⟨0, fun _ h ↦ h.1.1⟩).2

/-- Any feasible parameter `γ ∈ [0, 1]` bounds `segmentThreshold C β aN` from above. -/
theorem segmentThreshold_le_of_mem {p : ℕ} {C : Set (PrimalSpace p)}
    {β aN : PrimalSpace p} {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hmem : primalSegmentRepair β aN γ ∈ C) :
    segmentThreshold C β aN ≤ γ :=
  csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨hγ, hmem⟩

/-- Convexity persistence: when `C` is closed and convex and `aN ∈ C`, every `γ` in
`[segmentThreshold C β aN, 1]` yields a point in `C`. -/
theorem primalSegmentRepair_mem_of_segmentThreshold_le {p : ℕ} {C : Set (PrimalSpace p)}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {β aN : PrimalSpace p} (haN : aN ∈ C)
    {γ : ℝ} (hγ0 : segmentThreshold C β aN ≤ γ) (hγ1 : γ ≤ 1) :
    primalSegmentRepair β aN γ ∈ C := by
  rcases eq_or_lt_of_le hγ1 with rfl | hlt
  · simpa using haN
  · have hmem0 : primalSegmentRepair β aN (segmentThreshold C β aN) ∈ C :=
      primalSegmentRepair_segmentThreshold_mem hC_closed β haN
    have hpos : 0 < 1 - segmentThreshold C β aN := sub_pos.2 (hγ0.trans_lt hlt)
    have ht0 : 0 ≤ (1 - γ) / (1 - segmentThreshold C β aN) :=
      div_nonneg (sub_nonneg.2 hγ1) hpos.le
    have ht1 : 0 ≤ 1 - (1 - γ) / (1 - segmentThreshold C β aN) := by
      rw [sub_nonneg, div_le_one hpos]
      linarith
    rw [primalSegmentRepair_convex_comb β aN hγ0 hlt]
    exact hC_conv hmem0 haN ht0 ht1 (add_sub_cancel _ _)

/-- Equivalence between membership in `C` on `[0, 1]` and exceeding `segmentThreshold C β aN`. -/
theorem primalSegmentRepair_mem_iff_segmentThreshold_le {p : ℕ} {C : Set (PrimalSpace p)}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {β aN : PrimalSpace p} (haN : aN ∈ C)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    primalSegmentRepair β aN γ ∈ C ↔ segmentThreshold C β aN ≤ γ :=
  ⟨segmentThreshold_le_of_mem hγ,
    fun hle ↦ primalSegmentRepair_mem_of_segmentThreshold_le hC_closed hC_conv haN hle hγ.2⟩

/-- When `β ∈ C`, the exact segment threshold is `0`. -/
theorem segmentThreshold_eq_zero_of_mem {p : ℕ} {C : Set (PrimalSpace p)}
    {β : PrimalSpace p} (hβ : β ∈ C) (aN : PrimalSpace p) :
    segmentThreshold C β aN = 0 := by
  let S : Set ℝ := {γ ∈ Set.Icc (0 : ℝ) 1 | primalSegmentRepair β aN γ ∈ C}
  have h0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa using hβ⟩
  exact le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ h0) (le_csInf ⟨0, h0⟩ fun _ h ↦ h.1.1)

/-- Full-block repair coefficient `max_{0 ≤ l ≤ m} segmentThreshold (C_l) β aN`. -/
noncomputable def fullBlockRepairCoeff {m p : ℕ} (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (β aN : PrimalSpace p) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun l : Fin (m + 1) ↦ segmentThreshold (nodeConstraintBlock C₀ C l) β aN)

/-- Safe primal upper bound `f(A β_rep) + g(β_rep)` produced by full-block segment repair. -/
noncomputable def algComputeSafeUpperBound {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    (β aN : PrimalSpace p) : EReal :=
  (f (A (primalSegmentRepair β aN (fullBlockRepairCoeff C₀ C β aN))) : EReal) +
    g (primalSegmentRepair β aN (fullBlockRepairCoeff C₀ C β aN))

/-- Minimality of `fullBlockRepairCoeff`: any `γ ∈ [0, 1]` yielding a node-feasible segment point
satisfies `fullBlockRepairCoeff C₀ C β aN ≤ γ`. -/
theorem fullBlockRepairCoeff_le_of_nodeFeasible {m p : ℕ}
    {C₀ : Set (PrimalSpace p)} {C : Fin m → Set (PrimalSpace p)}
    {β aN : PrimalSpace p} {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hfeas : nodeFeasible C₀ C (primalSegmentRepair β aN γ)) :
    fullBlockRepairCoeff C₀ C β aN ≤ γ := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ segmentThreshold_le_of_mem hγ ?_
  cases l using Fin.cases with
  | zero => exact hfeas.1
  | succ i => exact hfeas.2 i

/-- Full-block segment repair yields a node-feasible point and a finite safe upper bound on
`nodeOptimalValue`. -/
theorem proposition_full_block_segment {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) {g : PrimalSpace p → EReal}
    (hg_proper : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : PrimalSpace p × ℝ | g q.1 ≤ q.2})
    {C₀ : Set (PrimalSpace p)} (hC₀_closed : IsClosed C₀) (hC₀_conv : Convex ℝ C₀)
    {C : Fin m → Set (PrimalSpace p)} (hC : ∀ i, IsClosed (C i) ∧ Convex ℝ (C i))
    {β aN : PrimalSpace p} (haN : nodeFeasible C₀ C aN)
    (hgβ : g β ≠ ⊤) (hgaN : g aN ≠ ⊤) :
    fullBlockRepairCoeff C₀ C β aN ∈ Set.Icc (0 : ℝ) 1 ∧
      nodeFeasible C₀ C (primalSegmentRepair β aN (fullBlockRepairCoeff C₀ C β aN)) ∧
      nodePrimalObj f A g C₀ C (primalSegmentRepair β aN (fullBlockRepairCoeff C₀ C β aN)) =
        algComputeSafeUpperBound f A g C₀ C β aN ∧
      nodeOptimalValue f A g C₀ C ≤ algComputeSafeUpperBound f A g C₀ C β aN ∧
      algComputeSafeUpperBound f A g C₀ C β aN ≠ ⊤ ∧
      algComputeSafeUpperBound f A g C₀ C β aN ≠ ⊥ := by
  let γ : ℝ := fullBlockRepairCoeff C₀ C β aN
  have haN_block : ∀ l : Fin (m + 1), aN ∈ nodeConstraintBlock C₀ C l := fun l ↦ by
    cases l using Fin.cases with
    | zero => exact haN.1
    | succ i => exact haN.2 i
  have hγ_mem : γ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨?_, Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦
      (segmentThreshold_mem_Icc β (haN_block l)).2⟩
    exact le_trans (segmentThreshold_mem_Icc β (haN_block 0)).1
      (Finset.le_sup' (fun l : Fin (m + 1) ↦ segmentThreshold (nodeConstraintBlock C₀ C l) β aN)
        (Finset.mem_univ (0 : Fin (m + 1))))
  have hfeas : nodeFeasible C₀ C (primalSegmentRepair β aN γ) := by
    refine ⟨?_, fun i ↦ ?_⟩
    · exact primalSegmentRepair_mem_of_segmentThreshold_le hC₀_closed hC₀_conv haN.1
        (Finset.le_sup' (fun l : Fin (m + 1) ↦ segmentThreshold (nodeConstraintBlock C₀ C l) β aN)
          (Finset.mem_univ (0 : Fin (m + 1))))
        hγ_mem.2
    · exact primalSegmentRepair_mem_of_segmentThreshold_le (hC i).1 (hC i).2 (haN.2 i)
        (Finset.le_sup' (fun l : Fin (m + 1) ↦ segmentThreshold (nodeConstraintBlock C₀ C l) β aN)
          (Finset.mem_univ i.succ))
        hγ_mem.2
  have hind : nodeConstraintIndicator C₀ C (stackedIdOp m p (primalSegmentRepair β aN γ)) = 0 :=
    (nodeConstraintIndicator_stackedIdOp_eq_zero_iff C₀ C _).2 hfeas
  have hobj_eq : nodePrimalObj f A g C₀ C (primalSegmentRepair β aN γ) =
      algComputeSafeUpperBound f A g C₀ C β aN := by
    rw [nodePrimalObj_eq, hind, add_zero]
    rfl
  obtain ⟨hle, htop, hbot⟩ := safeUpperBound_ge_nodeOptimalValue f A hg_conv hg_proper.ne_bot
    C₀ C hgβ hgaN hγ_mem.1 hγ_mem.2 hfeas
  exact ⟨hγ_mem, hfeas, hobj_eq, hle, htop, hbot⟩

/-! ### 2. Strict-Slack Segment Repair, Conservative Coefficients, and Zero-Constraint Repair -/

/-- Anchor slack `s = -h(aN)` for an inequality constraint `h(x) ≤ 0`. -/
noncomputable def anchorSlack {p : ℕ} (h : PrimalSpace p → EReal) (aN : PrimalSpace p) : ℝ :=
  -(h aN).toReal

/-- Positive iterate violation `v = max (h(β), 0)`. -/
noncomputable def iterateViolation {p : ℕ} (h : PrimalSpace p → EReal)
    (β : PrimalSpace p) : ℝ :=
  max (h β).toReal 0

/-- Conservative segment repair coefficient `v / (v + s)`. -/
noncomputable def conservativeRepairCoeff {p : ℕ} (h : PrimalSpace p → EReal)
    (β aN : PrimalSpace p) : ℝ :=
  iterateViolation h β / (iterateViolation h β + anchorSlack h aN)

/-- Exact segment repair coefficient across `m > 0` inequality constraints. -/
noncomputable def segmentRepairCoeff {m p : ℕ} (h : Fin m → PrimalSpace p → EReal)
    (β aN : PrimalSpace p) [NeZero m] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ segmentThreshold {x | h i x ≤ 0} β aN)

/-- Minimum anchor slack `min_i (-h_i(aN))` across `m > 0` inequality constraints. -/
noncomputable def minAnchorSlack {m p : ℕ} (h : Fin m → PrimalSpace p → EReal)
    (aN : PrimalSpace p) [NeZero m] : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ anchorSlack (h i) aN)

/-- Maximum iterate violation `max_i max(h_i(β), 0)` across `m > 0` inequality constraints. -/
noncomputable def maxIterateViolation {m p : ℕ} (h : Fin m → PrimalSpace p → EReal)
    (β : PrimalSpace p) [NeZero m] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ iterateViolation (h i) β)

private lemma convex_sublevel_zero_of_epigraph {p : ℕ} {φ : PrimalSpace p → EReal}
    (hconv : Convex ℝ {q : PrimalSpace p × ℝ | φ q.1 ≤ q.2}) :
    Convex ℝ {x : PrimalSpace p | φ x ≤ 0} := by
  intro x hx y hy a b ha hb hab
  have hmem := hconv (x := (x, (0 : ℝ))) (y := (y, (0 : ℝ)))
    (by simpa using hx) (by simpa using hy) ha hb hab
  simpa using hmem

private lemma anchorSlack_pos_of_lt {p : ℕ} {φ : PrimalSpace p → EReal}
    {aN : PrimalSpace p} (haN_bot : φ aN ≠ ⊥) (haN_neg : φ aN < 0) :
    0 < anchorSlack φ aN := by
  have haN_top : φ aN ≠ ⊤ := ne_top_of_lt haN_neg
  have hreal : (φ aN).toReal < 0 := by
    rw [← EReal.coe_toReal haN_top haN_bot] at haN_neg
    exact EReal.coe_lt_coe_iff.1 haN_neg
  dsimp [anchorSlack]
  linarith

private lemma single_constraint_conservative_bound {p : ℕ} {φ : PrimalSpace p → EReal}
    (hconv : Convex ℝ {q : PrimalSpace p × ℝ | φ q.1 ≤ q.2})
    {β aN : PrimalSpace p} (hβ_top : φ β ≠ ⊤) (haN_bot : φ aN ≠ ⊥) (haN_neg : φ aN < 0) :
    0 ≤ segmentThreshold {x | φ x ≤ 0} β aN ∧
      segmentThreshold {x | φ x ≤ 0} β aN ≤ conservativeRepairCoeff φ β aN ∧
      conservativeRepairCoeff φ β aN < 1 := by
  have haN_mem : aN ∈ {x : PrimalSpace p | φ x ≤ 0} := le_of_lt haN_neg
  have h0 : 0 ≤ segmentThreshold {x | φ x ≤ 0} β aN :=
    (segmentThreshold_mem_Icc β haN_mem).1
  have hs_pos : 0 < anchorSlack φ aN := anchorSlack_pos_of_lt haN_bot haN_neg
  have hv_nonneg : 0 ≤ iterateViolation φ β := le_max_right _ _
  have hdenom_pos : 0 < iterateViolation φ β + anchorSlack φ aN := by linarith
  let γHat : ℝ := conservativeRepairCoeff φ β aN
  have hγHat_nonneg : 0 ≤ γHat := div_nonneg hv_nonneg hdenom_pos.le
  have hγHat_lt : γHat < 1 := (div_lt_one hdenom_pos).2 (by linarith)
  have haN_top : φ aN ≠ ⊤ := ne_top_of_lt haN_neg
  have hcomb : φ (primalSegmentRepair β aN γHat) ≤
      (((1 - γHat) * (φ β).toReal + γHat * (φ aN).toReal : ℝ) : EReal) :=
    TauCeti.le_coe_of_convex_epigraph hconv hβ_top haN_top
      (sub_nonneg.2 hγHat_lt.le) hγHat_nonneg (sub_add_cancel 1 γHat)
  have hle_real : (1 - γHat) * (φ β).toReal + γHat * (φ aN).toReal ≤ 0 := by
    have hβ_le : (φ β).toReal ≤ iterateViolation φ β := le_max_left _ _
    have haN_eq : (φ aN).toReal = -anchorSlack φ aN := by simp [anchorSlack]
    have h1 : (1 - γHat) * (φ β).toReal ≤ (1 - γHat) * iterateViolation φ β :=
      mul_le_mul_of_nonneg_left hβ_le (sub_nonneg.2 hγHat_lt.le)
    have hmul : γHat * (iterateViolation φ β + anchorSlack φ aN) = iterateViolation φ β :=
      div_mul_cancel₀ _ hdenom_pos.ne'
    rw [haN_eq]
    linarith
  have hmem_γHat : primalSegmentRepair β aN γHat ∈ {x : PrimalSpace p | φ x ≤ 0} :=
    hcomb.trans (EReal.coe_le_coe_iff.2 hle_real)
  have hle_γHat : segmentThreshold {x | φ x ≤ 0} β aN ≤ γHat :=
    segmentThreshold_le_of_mem ⟨hγHat_nonneg, hγHat_lt.le⟩ hmem_γHat
  exact ⟨h0, hle_γHat, hγHat_lt⟩

private lemma ratio_mono_violation_slack {v ε s η : ℝ}
    (hv0 : 0 ≤ v) (hvε : v ≤ ε) (hη0 : 0 < η) (hηs : η ≤ s) :
    v / (v + s) ≤ ε / (ε + η) := by
  have hs0 : 0 < s := lt_of_lt_of_le hη0 hηs
  have hε0 : 0 ≤ ε := le_trans hv0 hvε
  have hvs : 0 < v + s := by linarith
  have hvη : 0 < v + η := by linarith
  have hεη : 0 < ε + η := by linarith
  have h1 : v / (v + s) ≤ v / (v + η) :=
    div_le_div_of_nonneg_left hv0 hvη (by linarith)
  have h2 : v / (v + η) ≤ ε / (ε + η) := by
    rw [div_le_div_iff₀ hvη hεη]
    nlinarith
  exact le_trans h1 h2

private lemma primalSegmentRepair_sub_self {p : ℕ} (β aN : PrimalSpace p) (γ : ℝ) :
    primalSegmentRepair β aN γ - β = γ • (aN - β) := by
  ext j
  simp only [primalSegmentRepair_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma minAnchorSlack_pos {m p : ℕ} [NeZero m] {h : Fin m → PrimalSpace p → EReal}
    {aN : PrimalSpace p} (haN : ∀ i : Fin m, h i aN ≠ ⊥ ∧ h i aN < 0) :
    0 < minAnchorSlack h aN := by
  rw [minAnchorSlack, Finset.lt_inf'_iff]
  exact fun i _ ↦ anchorSlack_pos_of_lt (haN i).1 (haN i).2

/-- Segment repair under strict anchor slack: exact threshold equality, minimality, componentwise
and global conservative bounds, displacement estimate, and finite safe upper bound. -/
theorem proposition_segment_repair {m n p : ℕ} [NeZero m]
    (f : PrimalSpace n → ℝ) (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    {g : PrimalSpace p → EReal} (hg_proper : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : PrimalSpace p × ℝ | g q.1 ≤ q.2})
    {C₀ : Set (PrimalSpace p)} (hC₀_closed : IsClosed C₀) (hC₀_conv : Convex ℝ C₀)
    (h : Fin m → PrimalSpace p → EReal) {β aN : PrimalSpace p}
    (hh : ∀ i : Fin m, Convex ℝ {q : PrimalSpace p × ℝ | h i q.1 ≤ q.2} ∧
      LowerSemicontinuous (h i) ∧ h i β ≠ ⊤ ∧ h i β ≠ ⊥ ∧ h i aN ≠ ⊥ ∧ h i aN < 0)
    (hβ₀ : β ∈ C₀) (haN₀ : aN ∈ C₀) (hgβ : g β ≠ ⊤) (hgaN : g aN ≠ ⊤) :
    fullBlockRepairCoeff C₀ (fun i ↦ {x | h i x ≤ 0}) β aN = segmentRepairCoeff h β aN ∧
      (∀ i, h i (primalSegmentRepair β aN (segmentRepairCoeff h β aN)) ≤ 0) ∧
      (∀ γ ∈ Set.Icc (0 : ℝ) 1,
        (∀ i, h i (primalSegmentRepair β aN γ) ≤ 0) → segmentRepairCoeff h β aN ≤ γ) ∧
      (∀ i, 0 ≤ segmentThreshold {x | h i x ≤ 0} β aN ∧
        segmentThreshold {x | h i x ≤ 0} β aN ≤ conservativeRepairCoeff (h i) β aN ∧
        conservativeRepairCoeff (h i) β aN < 1) ∧
      segmentRepairCoeff h β aN ≤
        maxIterateViolation h β / (maxIterateViolation h β + minAnchorSlack h aN) ∧
      ‖primalSegmentRepair β aN (segmentRepairCoeff h β aN) - β‖ ≤
        (maxIterateViolation h β / (maxIterateViolation h β + minAnchorSlack h aN)) *
          ‖aN - β‖ ∧
      nodeOptimalValue f A g C₀ (fun i ↦ {x | h i x ≤ 0}) ≤
        algComputeSafeUpperBound f A g C₀ (fun i ↦ {x | h i x ≤ 0}) β aN ∧
      algComputeSafeUpperBound f A g C₀ (fun i ↦ {x | h i x ≤ 0}) β aN ≠ ⊤ ∧
      algComputeSafeUpperBound f A g C₀ (fun i ↦ {x | h i x ≤ 0}) β aN ≠ ⊥ := by
  let C : Fin m → Set (PrimalSpace p) := fun i ↦ {x | h i x ≤ 0}
  have hC : ∀ i : Fin m, IsClosed (C i) ∧ Convex ℝ (C i) := fun i ↦
    ⟨(hh i).2.1.isClosed_preimage 0, convex_sublevel_zero_of_epigraph (hh i).1⟩
  have haN : nodeFeasible C₀ C aN := ⟨haN₀, fun i ↦ le_of_lt (hh i).2.2.2.2.2⟩
  have hcomp : ∀ i : Fin m, 0 ≤ segmentThreshold (C i) β aN ∧
      segmentThreshold (C i) β aN ≤ conservativeRepairCoeff (h i) β aN ∧
      conservativeRepairCoeff (h i) β aN < 1 := fun i ↦
    single_constraint_conservative_bound (hh i).1 (hh i).2.2.1 (hh i).2.2.2.2.1
      (hh i).2.2.2.2.2
  have hfull_eq : fullBlockRepairCoeff C₀ C β aN = segmentRepairCoeff h β aN := by
    refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ Finset.le_sup'
      (fun l : Fin (m + 1) ↦ segmentThreshold (nodeConstraintBlock C₀ C l) β aN)
      (Finset.mem_univ i.succ))
    refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
    cases l using Fin.cases with
    | zero =>
      rw [nodeConstraintBlock_zero, segmentThreshold_eq_zero_of_mem hβ₀ aN]
      obtain ⟨i₀, _⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (Fin m)).Nonempty)
      exact (hcomp i₀).1.trans (Finset.le_sup' (fun i ↦ segmentThreshold (C i) β aN)
        (Finset.mem_univ i₀))
    | succ i => exact Finset.le_sup' (fun j ↦ segmentThreshold (C j) β aN) (Finset.mem_univ i)
  have hγ_mem : segmentRepairCoeff h β aN ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨i₀, _⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (Fin m)).Nonempty)
    exact ⟨(hcomp i₀).1.trans (Finset.le_sup' (fun i ↦ segmentThreshold (C i) β aN)
      (Finset.mem_univ i₀)),
      Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (hcomp i).2.1.trans (hcomp i).2.2.le⟩
  have hfeas_ineq : ∀ i, h i (primalSegmentRepair β aN (segmentRepairCoeff h β aN)) ≤ 0 := fun i ↦
    primalSegmentRepair_mem_of_segmentThreshold_le (hC i).1 (hC i).2 (haN.2 i)
      (Finset.le_sup' (fun j ↦ segmentThreshold (C j) β aN) (Finset.mem_univ i)) hγ_mem.2
  have hmin : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
      (∀ i, h i (primalSegmentRepair β aN γ) ≤ 0) → segmentRepairCoeff h β aN ≤ γ :=
    fun γ hγ hsat ↦ Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      segmentThreshold_le_of_mem hγ (hsat i)
  have hη_pos : 0 < minAnchorSlack h aN :=
    minAnchorSlack_pos fun i ↦ ⟨(hh i).2.2.2.2.1, (hh i).2.2.2.2.2⟩
  have hγ_bound : segmentRepairCoeff h β aN ≤
      maxIterateViolation h β / (maxIterateViolation h β + minAnchorSlack h aN) :=
    Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (hcomp i).2.1.trans <|
      ratio_mono_violation_slack (le_max_right _ _)
        (Finset.le_sup' (fun j ↦ iterateViolation (h j) β) (Finset.mem_univ i)) hη_pos
        (Finset.inf'_le (fun j ↦ anchorSlack (h j) aN) (Finset.mem_univ i))
  have hdisp : ‖primalSegmentRepair β aN (segmentRepairCoeff h β aN) - β‖ ≤
      (maxIterateViolation h β / (maxIterateViolation h β + minAnchorSlack h aN)) * ‖aN - β‖ := by
    rw [primalSegmentRepair_sub_self, norm_smul, Real.norm_of_nonneg hγ_mem.1]
    exact mul_le_mul_of_nonneg_right hγ_bound (norm_nonneg _)
  obtain ⟨_, _, _, hle, htop, hbot⟩ :=
    proposition_full_block_segment f A hg_proper hg_conv hC₀_closed hC₀_conv hC haN hgβ hgaN
  exact ⟨hfull_eq, hfeas_ineq, hmin, hcomp, hγ_bound, hdisp, hle, htop, hbot⟩

/-- Conservative repair using any `γTilde : Fin m → ℝ` sandwiched between exact thresholds and
conservative bounds preserves feasibility, finite objective upper bound, and the displacement
bound. -/
theorem conservative_repair_bounds {m n p : ℕ} [NeZero m]
    (f : PrimalSpace n → ℝ) (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    {g : PrimalSpace p → EReal} (hg_proper : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : PrimalSpace p × ℝ | g q.1 ≤ q.2})
    {C₀ : Set (PrimalSpace p)} (hC₀_conv : Convex ℝ C₀)
    (h : Fin m → PrimalSpace p → EReal) {β aN : PrimalSpace p}
    (hh : ∀ i : Fin m, Convex ℝ {q : PrimalSpace p × ℝ | h i q.1 ≤ q.2} ∧
      LowerSemicontinuous (h i) ∧ h i β ≠ ⊤ ∧ h i β ≠ ⊥ ∧ h i aN ≠ ⊥ ∧ h i aN < 0)
    (hβ₀ : β ∈ C₀) (haN₀ : aN ∈ C₀) (hgβ : g β ≠ ⊤) (hgaN : g aN ≠ ⊤)
    (γTilde : Fin m → ℝ)
    (hγTilde : ∀ i, segmentThreshold {x | h i x ≤ 0} β aN ≤ γTilde i ∧
      γTilde i ≤ conservativeRepairCoeff (h i) β aN) :
    let γMax : ℝ := Finset.univ.sup' Finset.univ_nonempty γTilde
    let βRep : PrimalSpace p := primalSegmentRepair β aN γMax
    γMax ∈ Set.Icc (0 : ℝ) 1 ∧
      segmentRepairCoeff h β aN ≤ γMax ∧
      γMax ≤ maxIterateViolation h β / (maxIterateViolation h β + minAnchorSlack h aN) ∧
      nodeFeasible C₀ (fun i ↦ {x | h i x ≤ 0}) βRep ∧
      ‖βRep - β‖ ≤
        (maxIterateViolation h β / (maxIterateViolation h β + minAnchorSlack h aN)) *
          ‖aN - β‖ ∧
      nodeOptimalValue f A g C₀ (fun i ↦ {x | h i x ≤ 0}) ≤ (f (A βRep) : EReal) + g βRep ∧
      (f (A βRep) : EReal) + g βRep ≠ ⊤ ∧
      (f (A βRep) : EReal) + g βRep ≠ ⊥ := by
  intro γMax βRep
  let C : Fin m → Set (PrimalSpace p) := fun i ↦ {x | h i x ≤ 0}
  have hcomp : ∀ i : Fin m, 0 ≤ segmentThreshold (C i) β aN ∧
      segmentThreshold (C i) β aN ≤ conservativeRepairCoeff (h i) β aN ∧
      conservativeRepairCoeff (h i) β aN < 1 := fun i ↦
    single_constraint_conservative_bound (hh i).1 (hh i).2.2.1 (hh i).2.2.2.2.1
      (hh i).2.2.2.2.2
  have hγMax_mem : γMax ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨i₀, _⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (Fin m)).Nonempty)
    exact ⟨(hcomp i₀).1.trans ((hγTilde i₀).1.trans (Finset.le_sup' γTilde (Finset.mem_univ i₀))),
      Finset.sup'_le Finset.univ_nonempty γTilde fun i _ ↦ (hγTilde i).2.trans (hcomp i).2.2.le⟩
  have hseg_le : segmentRepairCoeff h β aN ≤ γMax :=
    Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      (hγTilde i).1.trans (Finset.le_sup' γTilde (Finset.mem_univ i))
  have hη_pos : 0 < minAnchorSlack h aN :=
    minAnchorSlack_pos fun i ↦ ⟨(hh i).2.2.2.2.1, (hh i).2.2.2.2.2⟩
  have hγMax_bound : γMax ≤
      maxIterateViolation h β / (maxIterateViolation h β + minAnchorSlack h aN) :=
    Finset.sup'_le Finset.univ_nonempty γTilde fun i _ ↦ (hγTilde i).2.trans <|
      ratio_mono_violation_slack (le_max_right _ _)
        (Finset.le_sup' (fun j ↦ iterateViolation (h j) β) (Finset.mem_univ i)) hη_pos
        (Finset.inf'_le (fun j ↦ anchorSlack (h j) aN) (Finset.mem_univ i))
  have hfeas : nodeFeasible C₀ C βRep :=
    ⟨hC₀_conv hβ₀ haN₀ (sub_nonneg.2 hγMax_mem.2) hγMax_mem.1 (sub_add_cancel 1 γMax), fun i ↦
      primalSegmentRepair_mem_of_segmentThreshold_le ((hh i).2.1.isClosed_preimage 0)
        (convex_sublevel_zero_of_epigraph (hh i).1) (le_of_lt (hh i).2.2.2.2.2)
        ((hγTilde i).1.trans (Finset.le_sup' γTilde (Finset.mem_univ i))) hγMax_mem.2⟩
  have hdisp : ‖βRep - β‖ ≤
      (maxIterateViolation h β / (maxIterateViolation h β + minAnchorSlack h aN)) * ‖aN - β‖ := by
    change ‖primalSegmentRepair β aN γMax - β‖ ≤ _
    rw [primalSegmentRepair_sub_self, norm_smul, Real.norm_of_nonneg hγMax_mem.1]
    exact mul_le_mul_of_nonneg_right hγMax_bound (norm_nonneg _)
  obtain ⟨hle, htop, hbot⟩ := safeUpperBound_ge_nodeOptimalValue f A hg_conv hg_proper.ne_bot
    C₀ C hgβ hgaN hγMax_mem.1 hγMax_mem.2 hfeas
  exact ⟨hγMax_mem, hseg_le, hγMax_bound, hfeas, hdisp, hle, htop, hbot⟩

/-- Zero-constraint case (`m = 0`): when `β ∈ C₀`, `fullBlockRepairCoeff` is `0` and the segment
repair returns `β` unchanged. -/
theorem identity_repair_of_zero_constraints {p : ℕ} {C₀ : Set (PrimalSpace p)}
    (C : Fin 0 → Set (PrimalSpace p)) {β : PrimalSpace p} (hβ : β ∈ C₀)
    (aN : PrimalSpace p) :
    fullBlockRepairCoeff C₀ C β aN = 0 ∧ primalSegmentRepair β aN 0 = β := by
  refine ⟨?_, by simp⟩
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
    obtain rfl := Fin.eq_zero l
    rw [nodeConstraintBlock_zero, segmentThreshold_eq_zero_of_mem hβ aN]
  · have h0 : segmentThreshold (nodeConstraintBlock C₀ C 0) β aN = 0 := by
      rw [nodeConstraintBlock_zero, segmentThreshold_eq_zero_of_mem hβ aN]
    rw [← h0]
    exact Finset.le_sup' (fun l : Fin 1 ↦ segmentThreshold (nodeConstraintBlock C₀ C l) β aN)
      (Finset.mem_univ (0 : Fin 1))

/-! ### 3. Vanishing Repair and Objective Convergence -/

private lemma tendsto_conservative_ratio_zero {m p : ℕ} [NeZero m]
    {h : Fin m → PrimalSpace p → EReal} {aN : PrimalSpace p}
    (hη_pos : 0 < minAnchorSlack h aN) {β : ℕ → PrimalSpace p}
    (hviol : Tendsto (fun t ↦ maxIterateViolation h (β t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦
      maxIterateViolation h (β t) / (maxIterateViolation h (β t) + minAnchorSlack h aN))
      atTop (𝓝 0) := by
  have hden : Tendsto (fun t ↦ maxIterateViolation h (β t) + minAnchorSlack h aN)
      atTop (𝓝 (0 + minAnchorSlack h aN)) :=
    hviol.add tendsto_const_nhds
  have hdiv := hviol.div hden (by linarith)
  rwa [zero_div] at hdiv

private lemma tendsto_nodePrimalObj_of_feasible_tendsto {m n p : ℕ}
    (f : PrimalSpace n → ℝ) (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    (βRep : ℕ → PrimalSpace p) {βBar : PrimalSpace p}
    (hfeas : ∀ t : ℕ, nodeFeasible C₀ C (βRep t))
    (htop : ∀ t : ℕ, (f (A (βRep t)) : EReal) + g (βRep t) ≠ ⊤)
    (hrep : Tendsto βRep atTop (𝓝 βBar))
    (hfeasBar : nodeFeasible C₀ C βBar)
    (hoptBar : nodePrimalObj f A g C₀ C βBar = nodeOptimalValue f A g C₀ C)
    (hcont : ContinuousWithinAt (fun x ↦ (f (A x) : EReal) + g x)
      {x | nodePrimalObj f A g C₀ C x ≠ ⊤} βBar) :
    Tendsto (fun t ↦ (f (A (βRep t)) : EReal) + g (βRep t))
      atTop (𝓝 (nodeOptimalValue f A g C₀ C)) := by
  let D : Set (PrimalSpace p) := {x | nodePrimalObj f A g C₀ C x ≠ ⊤}
  have hmemD : ∀ t : ℕ, βRep t ∈ D := fun t ↦ by
    have hind_t : nodeConstraintIndicator C₀ C (stackedIdOp m p (βRep t)) = 0 :=
      (nodeConstraintIndicator_stackedIdOp_eq_zero_iff C₀ C _).2 (hfeas t)
    have hobj_t : nodePrimalObj f A g C₀ C (βRep t) = (f (A (βRep t)) : EReal) + g (βRep t) := by
      rw [nodePrimalObj_eq, hind_t, add_zero]
    change nodePrimalObj f A g C₀ C (βRep t) ≠ ⊤
    rw [hobj_t]
    exact htop t
  have hwithin : Tendsto βRep atTop (𝓝[D] βBar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrep (Eventually.of_forall hmemD)
  have hval := hcont.tendsto.comp hwithin
  have hindBar : nodeConstraintIndicator C₀ C (stackedIdOp m p βBar) = 0 :=
    (nodeConstraintIndicator_stackedIdOp_eq_zero_iff C₀ C βBar).2 hfeasBar
  have hobjBar : (f (A βBar) : EReal) + g βBar = nodeOptimalValue f A g C₀ C := by
    rw [← hoptBar, nodePrimalObj_eq, hindBar, add_zero]
  rwa [hobjBar] at hval

/-- Vanishing repair and objective convergence for exact segment repair along a convergent
sequence of iterates with vanishing constraint violation. -/
theorem proposition_vanishing_repair {m n p : ℕ} [NeZero m]
    (f : PrimalSpace n → ℝ) (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    {g : PrimalSpace p → EReal} (hg_proper : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : PrimalSpace p × ℝ | g q.1 ≤ q.2})
    {C₀ : Set (PrimalSpace p)} (hC₀_closed : IsClosed C₀) (hC₀_conv : Convex ℝ C₀)
    (h : Fin m → PrimalSpace p → EReal) {aN βBar : PrimalSpace p}
    (hh_prop : ∀ i : Fin m, Convex ℝ {q : PrimalSpace p × ℝ | h i q.1 ≤ q.2} ∧
      LowerSemicontinuous (h i) ∧ h i aN ≠ ⊥ ∧ h i aN < 0)
    (β : ℕ → PrimalSpace p)
    (hh_fin : ∀ t : ℕ, ∀ i : Fin m, h i (β t) ≠ ⊤ ∧ h i (β t) ≠ ⊥)
    (hβ₀ : ∀ t : ℕ, β t ∈ C₀) (haN₀ : aN ∈ C₀)
    (hgβ : ∀ t : ℕ, g (β t) ≠ ⊤) (hgaN : g aN ≠ ⊤)
    (hlim : Tendsto β atTop (𝓝 βBar))
    (hviol : Tendsto (fun t ↦ maxIterateViolation h (β t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ segmentRepairCoeff h (β t) aN) atTop (𝓝 0) ∧
      Tendsto
        (fun t ↦ primalSegmentRepair (β t) aN (segmentRepairCoeff h (β t) aN) - β t)
        atTop (𝓝 0) ∧
      Tendsto
        (fun t ↦ primalSegmentRepair (β t) aN (segmentRepairCoeff h (β t) aN))
        atTop (𝓝 βBar) ∧
      (nodeFeasible C₀ (fun i ↦ {x | h i x ≤ 0}) βBar →
        nodePrimalObj f A g C₀ (fun i ↦ {x | h i x ≤ 0}) βBar =
          nodeOptimalValue f A g C₀ (fun i ↦ {x | h i x ≤ 0}) →
        ContinuousWithinAt (fun x ↦ (f (A x) : EReal) + g x)
          {x | nodePrimalObj f A g C₀ (fun i ↦ {x | h i x ≤ 0}) x ≠ ⊤} βBar →
        Tendsto
          (fun t ↦ algComputeSafeUpperBound f A g C₀ (fun i ↦ {x | h i x ≤ 0}) (β t) aN)
          atTop (𝓝 (nodeOptimalValue f A g C₀ (fun i ↦ {x | h i x ≤ 0})))) := by
  let C : Fin m → Set (PrimalSpace p) := fun i ↦ {x | h i x ≤ 0}
  have hseg : ∀ t : ℕ,
      fullBlockRepairCoeff C₀ C (β t) aN = segmentRepairCoeff h (β t) aN ∧
      (∀ i, h i (primalSegmentRepair (β t) aN (segmentRepairCoeff h (β t) aN)) ≤ 0) ∧
      (∀ γ ∈ Set.Icc (0 : ℝ) 1,
        (∀ i, h i (primalSegmentRepair (β t) aN γ) ≤ 0) →
        segmentRepairCoeff h (β t) aN ≤ γ) ∧
      (∀ i, 0 ≤ segmentThreshold (C i) (β t) aN ∧
        segmentThreshold (C i) (β t) aN ≤ conservativeRepairCoeff (h i) (β t) aN ∧
        conservativeRepairCoeff (h i) (β t) aN < 1) ∧
      segmentRepairCoeff h (β t) aN ≤
        maxIterateViolation h (β t) / (maxIterateViolation h (β t) + minAnchorSlack h aN) ∧
      ‖primalSegmentRepair (β t) aN (segmentRepairCoeff h (β t) aN) - β t‖ ≤
        (maxIterateViolation h (β t) / (maxIterateViolation h (β t) + minAnchorSlack h aN)) *
          ‖aN - β t‖ ∧
      nodeOptimalValue f A g C₀ C ≤ algComputeSafeUpperBound f A g C₀ C (β t) aN ∧
      algComputeSafeUpperBound f A g C₀ C (β t) aN ≠ ⊤ ∧
      algComputeSafeUpperBound f A g C₀ C (β t) aN ≠ ⊥ := fun t ↦
    proposition_segment_repair f A hg_proper hg_conv hC₀_closed hC₀_conv h
      (fun i ↦ ⟨(hh_prop i).1, (hh_prop i).2.1, (hh_fin t i).1, (hh_fin t i).2,
        (hh_prop i).2.2.1, (hh_prop i).2.2.2⟩)
      (hβ₀ t) haN₀ (hgβ t) hgaN
  have hη_pos : 0 < minAnchorSlack h aN := by
    rw [minAnchorSlack, Finset.lt_inf'_iff]
    exact fun i _ ↦ anchorSlack_pos_of_lt (hh_prop i).2.2.1 (hh_prop i).2.2.2
  have hγ_tendsto : Tendsto (fun t ↦ segmentRepairCoeff h (β t) aN) atTop (𝓝 0) := by
    obtain ⟨i₀, _⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (Fin m)).Nonempty)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_conservative_ratio_zero hη_pos hviol)
      (fun t ↦ ((hseg t).2.2.2.1 i₀).1.trans
        (Finset.le_sup' (fun i ↦ segmentThreshold (C i) (β t) aN) (Finset.mem_univ i₀)))
      (fun t ↦ (hseg t).2.2.2.2.1)
  have hdiff_tendsto : Tendsto
      (fun t ↦ primalSegmentRepair (β t) aN (segmentRepairCoeff h (β t) aN) - β t)
      atTop (𝓝 0) := by
    have hsmul : Tendsto (fun t ↦ segmentRepairCoeff h (β t) aN • (aN - β t))
        atTop (𝓝 ((0 : ℝ) • (aN - βBar))) :=
      hγ_tendsto.smul (tendsto_const_nhds.sub hlim)
    simpa [primalSegmentRepair_sub_self] using hsmul
  have hrep_tendsto : Tendsto
      (fun t ↦ primalSegmentRepair (β t) aN (segmentRepairCoeff h (β t) aN))
      atTop (𝓝 βBar) := by
    simpa using hdiff_tendsto.add hlim
  refine ⟨hγ_tendsto, hdiff_tendsto, hrep_tendsto, fun hfeasBar hoptBar hcont ↦ ?_⟩
  have hfeas_t : ∀ t : ℕ, nodeFeasible C₀ C
      (primalSegmentRepair (β t) aN (segmentRepairCoeff h (β t) aN)) := fun t ↦ by
    refine ⟨?_, (hseg t).2.1⟩
    have h0 := ((hseg t).2.2.2.1 ⟨0, NeZero.pos m⟩).1.trans
      (Finset.le_sup' (fun i ↦ segmentThreshold (C i) (β t) aN)
        (Finset.mem_univ ⟨0, NeZero.pos m⟩))
    have h1 : segmentRepairCoeff h (β t) aN ≤ 1 :=
      Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
        ((hseg t).2.2.2.1 i).2.1.trans ((hseg t).2.2.2.1 i).2.2.le
    exact hC₀_conv (hβ₀ t) haN₀ (sub_nonneg.2 h1) h0 (sub_add_cancel 1 _)
  have htop_t : ∀ t : ℕ,
      (f (A (primalSegmentRepair (β t) aN (segmentRepairCoeff h (β t) aN))) : EReal) +
        g (primalSegmentRepair (β t) aN (segmentRepairCoeff h (β t) aN)) ≠ ⊤ := fun t ↦ by
    have h := (hseg t).2.2.2.2.2.2.2.1
    change (f (A (primalSegmentRepair (β t) aN (fullBlockRepairCoeff C₀ C (β t) aN))) : EReal) +
      g (primalSegmentRepair (β t) aN (fullBlockRepairCoeff C₀ C (β t) aN)) ≠ ⊤ at h
    rwa [(hseg t).1] at h
  have hval := tendsto_nodePrimalObj_of_feasible_tendsto f A g C₀ C _ hfeas_t htop_t
    hrep_tendsto hfeasBar hoptBar hcont
  have heq_ub : (fun t ↦ algComputeSafeUpperBound f A g C₀ C (β t) aN) =
      (fun t ↦ (f (A (primalSegmentRepair (β t) aN (segmentRepairCoeff h (β t) aN))) : EReal) +
        g (primalSegmentRepair (β t) aN (segmentRepairCoeff h (β t) aN))) := by
    ext t
    change (f (A (primalSegmentRepair (β t) aN (fullBlockRepairCoeff C₀ C (β t) aN))) : EReal) +
      g (primalSegmentRepair (β t) aN (fullBlockRepairCoeff C₀ C (β t) aN)) = _
    rw [(hseg t).1]
  rwa [heq_ub]

/-- Vanishing repair and objective convergence for conservative segment repair. -/
theorem conservative_repair_convergence {m n p : ℕ} [NeZero m]
    (f : PrimalSpace n → ℝ) (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    {g : PrimalSpace p → EReal} (hg_proper : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : PrimalSpace p × ℝ | g q.1 ≤ q.2})
    {C₀ : Set (PrimalSpace p)} (hC₀_conv : Convex ℝ C₀)
    (h : Fin m → PrimalSpace p → EReal) {aN βBar : PrimalSpace p}
    (hh_prop : ∀ i : Fin m, Convex ℝ {q : PrimalSpace p × ℝ | h i q.1 ≤ q.2} ∧
      LowerSemicontinuous (h i) ∧ h i aN ≠ ⊥ ∧ h i aN < 0)
    (β : ℕ → PrimalSpace p)
    (hh_fin : ∀ t : ℕ, ∀ i : Fin m, h i (β t) ≠ ⊤ ∧ h i (β t) ≠ ⊥)
    (hβ₀ : ∀ t : ℕ, β t ∈ C₀) (haN₀ : aN ∈ C₀)
    (hgβ : ∀ t : ℕ, g (β t) ≠ ⊤) (hgaN : g aN ≠ ⊤)
    (γTilde : ℕ → Fin m → ℝ)
    (hγTilde : ∀ t : ℕ, ∀ i : Fin m,
      segmentThreshold {x | h i x ≤ 0} (β t) aN ≤ γTilde t i ∧
      γTilde t i ≤ conservativeRepairCoeff (h i) (β t) aN)
    (hlim : Tendsto β atTop (𝓝 βBar))
    (hviol : Tendsto (fun t ↦ maxIterateViolation h (β t)) atTop (𝓝 0)) :
    let γMax : ℕ → ℝ := fun t ↦ Finset.univ.sup' Finset.univ_nonempty (γTilde t)
    let βRep : ℕ → PrimalSpace p := fun t ↦ primalSegmentRepair (β t) aN (γMax t)
    Tendsto γMax atTop (𝓝 0) ∧
      Tendsto (fun t ↦ βRep t - β t) atTop (𝓝 0) ∧
      Tendsto βRep atTop (𝓝 βBar) ∧
      (nodeFeasible C₀ (fun i ↦ {x | h i x ≤ 0}) βBar →
        nodePrimalObj f A g C₀ (fun i ↦ {x | h i x ≤ 0}) βBar =
          nodeOptimalValue f A g C₀ (fun i ↦ {x | h i x ≤ 0}) →
        ContinuousWithinAt (fun x ↦ (f (A x) : EReal) + g x)
          {x | nodePrimalObj f A g C₀ (fun i ↦ {x | h i x ≤ 0}) x ≠ ⊤} βBar →
        Tendsto (fun t ↦ (f (A (βRep t)) : EReal) + g (βRep t))
          atTop (𝓝 (nodeOptimalValue f A g C₀ (fun i ↦ {x | h i x ≤ 0})))) := by
  intro γMax βRep
  let C : Fin m → Set (PrimalSpace p) := fun i ↦ {x | h i x ≤ 0}
  have hcons : ∀ t : ℕ,
      γMax t ∈ Set.Icc (0 : ℝ) 1 ∧
      segmentRepairCoeff h (β t) aN ≤ γMax t ∧
      γMax t ≤ maxIterateViolation h (β t) / (maxIterateViolation h (β t) + minAnchorSlack h aN) ∧
      nodeFeasible C₀ C (βRep t) ∧
      ‖βRep t - β t‖ ≤
        (maxIterateViolation h (β t) / (maxIterateViolation h (β t) + minAnchorSlack h aN)) *
          ‖aN - β t‖ ∧
      nodeOptimalValue f A g C₀ C ≤ (f (A (βRep t)) : EReal) + g (βRep t) ∧
      (f (A (βRep t)) : EReal) + g (βRep t) ≠ ⊤ ∧
      (f (A (βRep t)) : EReal) + g (βRep t) ≠ ⊥ := fun t ↦
    conservative_repair_bounds f A hg_proper hg_conv hC₀_conv h
      (fun i ↦ ⟨(hh_prop i).1, (hh_prop i).2.1, (hh_fin t i).1, (hh_fin t i).2,
        (hh_prop i).2.2.1, (hh_prop i).2.2.2⟩)
      (hβ₀ t) haN₀ (hgβ t) hgaN (γTilde t) (hγTilde t)
  have hη_pos : 0 < minAnchorSlack h aN := by
    rw [minAnchorSlack, Finset.lt_inf'_iff]
    exact fun i _ ↦ anchorSlack_pos_of_lt (hh_prop i).2.2.1 (hh_prop i).2.2.2
  have hγ_tendsto : Tendsto γMax atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_conservative_ratio_zero hη_pos hviol)
      (fun t ↦ (hcons t).1.1) (fun t ↦ (hcons t).2.2.1)
  have hdiff_tendsto : Tendsto (fun t ↦ βRep t - β t) atTop (𝓝 0) := by
    have hsmul : Tendsto (fun t ↦ γMax t • (aN - β t)) atTop (𝓝 ((0 : ℝ) • (aN - βBar))) :=
      hγ_tendsto.smul (tendsto_const_nhds.sub hlim)
    simpa [βRep, primalSegmentRepair_sub_self] using hsmul
  have hrep_tendsto : Tendsto βRep atTop (𝓝 βBar) := by
    simpa using hdiff_tendsto.add hlim
  exact ⟨hγ_tendsto, hdiff_tendsto, hrep_tendsto, fun hfeasBar hoptBar hcont ↦
    tendsto_nodePrimalObj_of_feasible_tendsto f A g C₀ C βRep
      (fun t ↦ (hcons t).2.2.2.1) (fun t ↦ (hcons t).2.2.2.2.2.2.1)
      hrep_tendsto hfeasBar hoptBar hcont⟩

private lemma tendsto_iterateViolation_zero_of_continuous {p : ℕ}
    {hi : PrimalSpace p → EReal} {β : ℕ → PrimalSpace p} {βBar : PrimalSpace p}
    (hcont : ContinuousAt hi βBar) (hle : hi βBar ≤ 0)
    (hβ : Tendsto β atTop (𝓝 βBar)) :
    Tendsto (fun t ↦ iterateViolation hi (β t)) atTop (𝓝 0) := by
  have hcomp : Tendsto (fun t ↦ hi (β t)) atTop (𝓝 (hi βBar)) := hcont.tendsto.comp hβ
  rcases eq_or_ne (hi βBar) ⊥ with hbot | hne_bot
  · have hev : ∀ᶠ t in atTop, hi (β t) < (0 : EReal) :=
      hcomp.eventually (by rw [hbot]; exact eventually_lt_nhds (EReal.bot_lt_coe 0))
    refine tendsto_nhds_of_eventually_eq (hev.mono fun t ht ↦ ?_)
    have hnonpos : (hi (β t)).toReal ≤ 0 := EReal.toReal_nonpos ht.le
    simp [iterateViolation, max_eq_right hnonpos]
  · have hne_top : hi βBar ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0) hle
    have hreal : Tendsto (fun t ↦ (hi (β t)).toReal) atTop (𝓝 (hi βBar).toReal) :=
      (EReal.tendsto_toReal hne_top hne_bot).comp hcomp
    have hbar_nonpos : (hi βBar).toReal ≤ 0 := EReal.toReal_nonpos hle
    have hmax : Tendsto (fun t ↦ max (hi (β t)).toReal 0) atTop (𝓝 (max (hi βBar).toReal 0)) :=
      hreal.max tendsto_const_nhds
    simpa [iterateViolation, max_eq_right hbar_nonpos] using hmax

/-- When every constraint function `h_i` is continuous at the limit `βBar` and `h_i(βBar) ≤ 0`,
the maximum iterate violation converges to `0`. -/
theorem tendsto_maxIterateViolation_zero_of_continuous {m p : ℕ} [NeZero m]
    {h : Fin m → PrimalSpace p → EReal} {β : ℕ → PrimalSpace p} {βBar : PrimalSpace p}
    (hh : ∀ i, ContinuousAt (h i) βBar ∧ h i βBar ≤ 0)
    (hβ : Tendsto β atTop (𝓝 βBar)) :
    Tendsto (fun t ↦ maxIterateViolation h (β t)) atTop (𝓝 0) := by
  have hsingle : ∀ i : Fin m, Tendsto (fun t ↦ iterateViolation (h i) (β t)) atTop (𝓝 0) :=
    fun i ↦ tendsto_iterateViolation_zero_of_continuous (hh i).1 (hh i).2 hβ
  have hsup : ∀ s : Finset (Fin m), (hs : s.Nonempty) →
      Tendsto (fun t ↦ s.sup' hs (fun i ↦ iterateViolation (h i) (β t))) atTop (𝓝 0) := by
    intro s
    induction s using Finset.induction with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hs_ne
      · simpa using hsingle a
      · simp_rw [Finset.sup'_insert hs_ne]
        simpa using (hsingle a).max (ih hs_ne)
  exact hsup Finset.univ Finset.univ_nonempty

/-! ### 4. Phase-I Anchor Search, Satisfied-Constraint Omission, and Retained Equalities -/

/-- Equivalence between the maximum anchor slack `sup_{v ∈ S} min_i (-h_i(v))` and the Phase-I
margin formulation `sup {ρ : ∃ v ∈ S, ∀ i, h_i(v) + ρ ≤ 0}`, together with strict feasibility for
any positive-margin pair. -/
theorem anchor_margin_eq_phase_one {m p : ℕ} (S : Set (PrimalSpace p))
    (h : Fin m → PrimalSpace p → EReal)
    (hfin : ∀ v ∈ S, ∀ i : Fin m, h i v ≠ ⊥ ∧ h i v ≠ ⊤) :
    sSup {r : ℝ | ∃ v ∈ S, ∀ i : Fin m, r ≤ -(h i v).toReal} =
      sSup {ρ : ℝ | ∃ v ∈ S, ∀ i : Fin m, h i v + (ρ : EReal) ≤ 0} ∧
    ∀ v ∈ S, ∀ ρ : ℝ, 0 < ρ → (∀ i : Fin m, h i v + (ρ : EReal) ≤ 0) →
      ∀ i : Fin m, h i v ≤ ((-ρ : ℝ) : EReal) ∧ ((-ρ : ℝ) : EReal) < 0 := by
  have hset : {r : ℝ | ∃ v ∈ S, ∀ i : Fin m, r ≤ -(h i v).toReal} =
      {ρ : ℝ | ∃ v ∈ S, ∀ i : Fin m, h i v + (ρ : EReal) ≤ 0} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun v ↦ and_congr_right fun hv ↦ forall_congr' fun i ↦ ?_
    have hv_eq : h i v = ((h i v).toReal : EReal) :=
      (EReal.coe_toReal (hfin v hv i).2 (hfin v hv i).1).symm
    have hiff : ((h i v).toReal : EReal) + (r : EReal) ≤ 0 ↔ r ≤ -(h i v).toReal := by
      rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩
    have hiff' := hiff.symm
    rwa [← hv_eq] at hiff'
  refine ⟨congrArg sSup hset, fun v hv ρ hρ hle i ↦ ?_⟩
  have hreal : (h i v).toReal + ρ ≤ 0 := by
    have hi := hle i
    rwa [← EReal.coe_toReal (hfin v hv i).2 (hfin v hv i).1, ← EReal.coe_add,
      ← EReal.coe_zero, EReal.coe_le_coe_iff] at hi
  refine ⟨?_, EReal.coe_lt_coe_iff.2 (by linarith)⟩
  rw [← EReal.coe_toReal (hfin v hv i).2 (hfin v hv i).1, EReal.coe_le_coe_iff]
  linarith

/-- Any inequality satisfied at both endpoints (`h_i(β) ≤ 0` and `h_i(aN) ≤ 0`, including zero
anchor slack) has exact threshold `0` and remains satisfied along the entire segment `[0, 1]`. -/
theorem segmentThreshold_eq_zero_of_nonpos {p : ℕ} {hi : PrimalSpace p → EReal}
    (hclosed : IsClosed {x | hi x ≤ 0}) (hconv : Convex ℝ {x | hi x ≤ 0})
    {β aN : PrimalSpace p} (hβ : hi β ≤ 0) (haN : hi aN ≤ 0) :
    segmentThreshold {x | hi x ≤ 0} β aN = 0 ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) 1, hi (primalSegmentRepair β aN γ) ≤ 0 := by
  have h0 : segmentThreshold {x | hi x ≤ 0} β aN = 0 := segmentThreshold_eq_zero_of_mem hβ aN
  exact ⟨h0, fun γ hγ ↦
    primalSegmentRepair_mem_of_segmentThreshold_le hclosed hconv haN (h0 ▸ hγ.1) hγ.2⟩

/-- Any linear equality `E x = bEq` satisfied by both `β` and `aN` holds along the entire segment
`primalSegmentRepair β aN γ`. -/
theorem retained_affine_equalities {p q : ℕ} (E : PrimalSpace p →L[ℝ] PrimalSpace q)
    {β aN : PrimalSpace p} {bEq : PrimalSpace q}
    (hβ : E β = bEq) (haN : E aN = bEq) (γ : ℝ) :
    E (primalSegmentRepair β aN γ) = bEq := by
  rw [primalSegmentRepair_eq, map_add, map_smul, map_smul, hβ, haN, ← add_smul,
    sub_add_cancel, one_smul]

/-! ### 5. Closed-Form and Conservative Repair Coefficients -/

/-- Exact segment repair threshold for an affine inequality `⟪c, x⟫ - b ≤ 0` with strict anchor
slack `0 < b - ⟪c, aN⟫`. -/
theorem segmentThreshold_affine {p : ℕ} (c : PrimalSpace p) (b : ℝ)
    {β aN : PrimalSpace p} (haN : 0 < b - ⟪c, aN⟫) :
    segmentThreshold {x | ⟪c, x⟫ - b ≤ 0} β aN =
      max (⟪c, β⟫ - b) 0 / (max (⟪c, β⟫ - b) 0 + (b - ⟪c, aN⟫)) := by
  let C : Set (PrimalSpace p) := {x | ⟪c, x⟫ - b ≤ 0}
  let s : ℝ := b - ⟪c, aN⟫
  let v : ℝ := max (⟪c, β⟫ - b) 0
  have hval : ∀ γ : ℝ, ⟪c, primalSegmentRepair β aN γ⟫ - b =
      (1 - γ) * (⟪c, β⟫ - b) - γ * s := by
    intro γ
    rw [primalSegmentRepair_eq, inner_add_right, inner_smul_right, inner_smul_right]
    dsimp [s]
    ring
  by_cases hβ : ⟪c, β⟫ - b ≤ 0
  · have hmem : β ∈ C := hβ
    rw [segmentThreshold_eq_zero_of_mem hmem aN]
    have hv0 : v = 0 := max_eq_right hβ
    change 0 = v / (v + s)
    rw [hv0, zero_div]
  · have hpos : 0 < ⟪c, β⟫ - b := lt_of_not_ge hβ
    have hv : v = ⟪c, β⟫ - b := max_eq_left hpos.le
    have hden : 0 < v + s := by linarith
    let γ₀ : ℝ := v / (v + s)
    have hγ₀_nonneg : 0 ≤ γ₀ := div_nonneg (by linarith) hden.le
    have hγ₀_le : γ₀ ≤ 1 := (div_le_one hden).2 (by linarith)
    have hiff : ∀ γ : ℝ, primalSegmentRepair β aN γ ∈ C ↔ γ₀ ≤ γ := by
      intro γ
      change ⟪c, primalSegmentRepair β aN γ⟫ - b ≤ 0 ↔ γ₀ ≤ γ
      rw [hval γ, ← hv]
      have hmul : γ₀ * (v + s) = v := div_mul_cancel₀ _ hden.ne'
      constructor
      · intro hle
        exact le_of_mul_le_mul_right (by linarith) hden
      · intro hle
        have h1 : γ₀ * (v + s) ≤ γ * (v + s) := mul_le_mul_of_nonneg_right hle hden.le
        linarith
    have haN_mem : aN ∈ C := by
      change ⟪c, aN⟫ - b ≤ 0
      linarith
    have hle_sInf : segmentThreshold C β aN ≤ γ₀ :=
      segmentThreshold_le_of_mem ⟨hγ₀_nonneg, hγ₀_le⟩ ((hiff γ₀).2 le_rfl)
    have hsInf_le : γ₀ ≤ segmentThreshold C β aN := by
      refine le_csInf ⟨1, ⟨⟨zero_le_one, le_rfl⟩, by simpa using haN_mem⟩⟩ ?_
      rintro γ ⟨_, hmemγ⟩
      exact (hiff γ).1 hmemγ
    exact le_antisymm hle_sInf hsInf_le

/-- Exact segment repair threshold for a coordinate lower bound `L - x_j ≤ 0` under strict anchor
slack `0 < aN_j - L`. -/
theorem segmentThreshold_coord_lower {p : ℕ} (j : Fin p) (L : ℝ)
    {β aN : PrimalSpace p} (haN : 0 < aN j - L) :
    segmentThreshold {x : PrimalSpace p | L - x j ≤ 0} β aN =
      max (L - β j) 0 / (max (L - β j) 0 + (aN j - L)) := by
  let c : PrimalSpace p := -EuclideanSpace.single j (1 : ℝ)
  have hc : ∀ x : PrimalSpace p, ⟪c, x⟫ - (-L) = L - x j := by
    intro x
    simp [c, inner_neg_left, EuclideanSpace.inner_single_left]
    ring
  have hset : {x : PrimalSpace p | L - x j ≤ 0} =
      {x : PrimalSpace p | ⟪c, x⟫ - (-L) ≤ 0} :=
    Set.ext fun x ↦ by simp only [Set.mem_ofPred_eq, hc x]
  rw [hset]
  have haN_eq : -L - ⟪c, aN⟫ = aN j - L := by
    have h1 := hc aN
    linarith
  have haN' : 0 < -L - ⟪c, aN⟫ := by rwa [haN_eq]
  have haff := segmentThreshold_affine c (-L) (β := β) haN'
  rw [hc β, haN_eq] at haff
  exact haff

/-- Zero-slack coordinate lower bound: when `aN_j = L` and `β_j < L`, the exact repair threshold
equals `1`. -/
theorem segmentThreshold_coord_lower_zero_slack {p : ℕ} (j : Fin p) (L : ℝ)
    {β aN : PrimalSpace p} (haN : aN j = L) (hβ : β j < L) :
    segmentThreshold {x : PrimalSpace p | L - x j ≤ 0} β aN = 1 := by
  let C : Set (PrimalSpace p) := {x | L - x j ≤ 0}
  have haN_mem : aN ∈ C := by simp [C, haN]
  refine le_antisymm (segmentThreshold_mem_Icc β haN_mem).2 ?_
  refine le_csInf ⟨1, ⟨⟨zero_le_one, le_rfl⟩, by simpa [C] using haN_mem⟩⟩ ?_
  rintro γ ⟨_, hmem⟩
  change L - (primalSegmentRepair β aN γ) j ≤ 0 at hmem
  simp only [primalSegmentRepair_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, haN] at hmem
  have hfac : L - ((1 - γ) * β j + γ * L) = (1 - γ) * (L - β j) := by ring
  rw [hfac] at hmem
  linarith [nonpos_of_mul_nonpos_left hmem (sub_pos.2 hβ)]

/-- Exact segment repair threshold for a coordinate upper bound `x_j - U ≤ 0` under strict anchor
slack `0 < U - aN_j`. -/
theorem segmentThreshold_coord_upper {p : ℕ} (j : Fin p) (U : ℝ)
    {β aN : PrimalSpace p} (haN : 0 < U - aN j) :
    segmentThreshold {x : PrimalSpace p | x j - U ≤ 0} β aN =
      max (β j - U) 0 / (max (β j - U) 0 + (U - aN j)) := by
  let c : PrimalSpace p := EuclideanSpace.single j (1 : ℝ)
  have hc : ∀ x : PrimalSpace p, ⟪c, x⟫ - U = x j - U := fun x ↦ by
    simp [c, EuclideanSpace.inner_single_left]
  have hset : {x : PrimalSpace p | x j - U ≤ 0} = {x : PrimalSpace p | ⟪c, x⟫ - U ≤ 0} :=
    Set.ext fun x ↦ by simp only [Set.mem_ofPred_eq, hc x]
  rw [hset]
  have haN_eq : U - ⟪c, aN⟫ = U - aN j := by linarith [hc aN]
  have haN' : 0 < U - ⟪c, aN⟫ := by rwa [haN_eq]
  have haff := segmentThreshold_affine c U (β := β) haN'
  rw [hc β, haN_eq] at haff
  exact haff

/-- Zero-slack coordinate upper bound: when `aN_j = U` and `U < β_j`, the exact repair threshold
equals `1`. -/
theorem segmentThreshold_coord_upper_zero_slack {p : ℕ} (j : Fin p) (U : ℝ)
    {β aN : PrimalSpace p} (haN : aN j = U) (hβ : U < β j) :
    segmentThreshold {x : PrimalSpace p | x j - U ≤ 0} β aN = 1 := by
  let C : Set (PrimalSpace p) := {x | x j - U ≤ 0}
  have haN_mem : aN ∈ C := by simp [C, haN]
  refine le_antisymm (segmentThreshold_mem_Icc β haN_mem).2 ?_
  refine le_csInf ⟨1, ⟨⟨zero_le_one, le_rfl⟩, by simpa [C] using haN_mem⟩⟩ ?_
  rintro γ ⟨_, hmem⟩
  change (primalSegmentRepair β aN γ) j - U ≤ 0 at hmem
  simp only [primalSegmentRepair_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, haN] at hmem
  have hfac : ((1 - γ) * β j + γ * U) - U = (1 - γ) * (β j - U) := by ring
  rw [hfac] at hmem
  linarith [nonpos_of_mul_nonpos_left hmem (sub_pos.2 hβ)]

private lemma ball_repair_quadratic {p : ℕ} (c : PrimalSpace p) (R : ℝ)
    (β aN : PrimalSpace p) (γ : ℝ) :
    ‖primalSegmentRepair β aN γ - c‖ ^ 2 - R ^ 2 =
      ‖β - aN‖ ^ 2 * (1 - γ) ^ 2 + 2 * ⟪aN - c, β - aN⟫ * (1 - γ) -
        (R ^ 2 - ‖aN - c‖ ^ 2) := by
  have hdiff : primalSegmentRepair β aN γ - c = (aN - c) + (1 - γ) • (β - aN) := by
    ext j
    simp only [primalSegmentRepair_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hdiff, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Positivity of the quadratic denominator `κ = ‖β - aN‖^2` and discriminant `ω^2 + κ s` for a
violated Euclidean ball constraint. -/
theorem ballRepairKappa_pos_of_lt {p : ℕ} (c : PrimalSpace p) (R : ℝ)
    {β aN : PrimalSpace p} (hs : 0 < R ^ 2 - ‖aN - c‖ ^ 2)
    (hβ : R ^ 2 < ‖β - c‖ ^ 2) :
    let e : PrimalSpace p := aN - c
    let Δβ : PrimalSpace p := β - aN
    let κ : ℝ := ‖Δβ‖ ^ 2
    let ω : ℝ := ⟪e, Δβ⟫
    let s : ℝ := R ^ 2 - ‖e‖ ^ 2
    0 < κ ∧ 0 < ω ^ 2 + κ * s := by
  intro e Δβ κ ω s
  have hne : Δβ ≠ 0 := fun hzero ↦ by
    have hEq : β = aN := sub_eq_zero.1 hzero
    rw [hEq] at hβ
    linarith
  have hκ : 0 < κ := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hne)
  exact ⟨hκ, by linarith [sq_nonneg ω, mul_pos hκ hs]⟩

/-- Closed-form segment repair threshold for a violated Euclidean ball constraint
`‖x - c‖^2 ≤ R^2` when `R^2 < ‖β - c‖^2` and `0 < R^2 - ‖aN - c‖^2`. -/
theorem segmentThreshold_euclideanBall_of_lt {p : ℕ} (c : PrimalSpace p) (R : ℝ)
    {β aN : PrimalSpace p} (hs : 0 < R ^ 2 - ‖aN - c‖ ^ 2)
    (hβ : R ^ 2 < ‖β - c‖ ^ 2) :
    let e : PrimalSpace p := aN - c
    let Δβ : PrimalSpace p := β - aN
    let κ : ℝ := ‖Δβ‖ ^ 2
    let ω : ℝ := ⟪e, Δβ⟫
    let s : ℝ := R ^ 2 - ‖e‖ ^ 2
    segmentThreshold {x | ‖x - c‖ ^ 2 ≤ R ^ 2} β aN =
      1 - (Real.sqrt (ω ^ 2 + κ * s) - ω) / κ := by
  intro e Δβ κ ω s
  obtain ⟨hκ, hdisc⟩ := ballRepairKappa_pos_of_lt c R hs hβ
  let D : ℝ := Real.sqrt (ω ^ 2 + κ * s)
  have hD_pos : 0 < D := Real.sqrt_pos.2 hdisc
  have hD_sq : D ^ 2 = ω ^ 2 + κ * s := Real.sq_sqrt hdisc.le
  have habs_ω : |ω| < D := by
    rw [← sq_lt_sq₀ (abs_nonneg ω) hD_pos.le, sq_abs, hD_sq]
    linarith [mul_pos hκ hs]
  have hD_pos_sum : 0 < ω + D := by linarith [(abs_lt.1 habs_ω).1]
  let α₀ : ℝ := (D - ω) / κ
  let γ₀ : ℝ := 1 - α₀
  have hquad_at_one : 0 < κ * 1 ^ 2 + 2 * ω * 1 - s := by
    have h0 := ball_repair_quadratic c R β aN 0
    simp only [primalSegmentRepair_zero, sub_zero] at h0
    dsimp [κ, ω, s]
    linarith
  have hfac : ∀ α : ℝ,
      κ * (κ * α ^ 2 + 2 * ω * α - s) = (κ * α + ω - D) * (κ * α + ω + D) := fun α ↦ by
    calc κ * (κ * α ^ 2 + 2 * ω * α - s)
        = (κ * α + ω) ^ 2 - (ω ^ 2 + κ * s) := by ring
      _ = (κ * α + ω) ^ 2 - D ^ 2 := by rw [← hD_sq]
      _ = (κ * α + ω - D) * (κ * α + ω + D) := by ring
  have hα₀_lt_one : α₀ < 1 := by
    have hpos1 : 0 < (κ * 1 + ω - D) * (κ * 1 + ω + D) := by
      rw [← hfac 1]
      exact mul_pos hκ hquad_at_one
    have hdiff1 : 0 < κ * 1 + ω - D := pos_of_mul_pos_left hpos1 (by linarith)
    rw [div_lt_one hκ]
    linarith
  have hγ₀_mem : γ₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith [div_pos (sub_pos.2 (abs_lt.1 habs_ω).2) hκ]⟩
  let C : Set (PrimalSpace p) := {x | ‖x - c‖ ^ 2 ≤ R ^ 2}
  have hiff : ∀ γ ∈ Set.Icc (0 : ℝ) 1, primalSegmentRepair β aN γ ∈ C ↔ γ₀ ≤ γ := by
    intro γ hγ
    change ‖primalSegmentRepair β aN γ - c‖ ^ 2 ≤ R ^ 2 ↔ γ₀ ≤ γ
    have hq := ball_repair_quadratic c R β aN γ
    have hsum : 0 < κ * (1 - γ) + ω + D := by
      linarith [mul_nonneg hκ.le (sub_nonneg.2 hγ.2)]
    have hmul_α₀ : κ * α₀ = D - ω := mul_div_cancel₀ _ hκ.ne'
    constructor
    · intro hle
      have hle0 : (κ * (1 - γ) + ω - D) * (κ * (1 - γ) + ω + D) ≤ 0 := by
        rw [← hfac (1 - γ)]
        exact mul_nonpos_of_nonneg_of_nonpos hκ.le (by linarith)
      have hdiff_le : κ * (1 - γ) + ω - D ≤ 0 := nonpos_of_mul_nonpos_left hle0 hsum
      have h2 : 1 - γ ≤ α₀ := le_of_mul_le_mul_left (by linarith) hκ
      linarith
    · intro hle
      have h1 : κ * (1 - γ) ≤ κ * α₀ := mul_le_mul_of_nonneg_left (by linarith) hκ.le
      have hprod_le : κ * (κ * (1 - γ) ^ 2 + 2 * ω * (1 - γ) - s) ≤ 0 := by
        rw [hfac (1 - γ)]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hsum.le
      have hq_le : κ * (1 - γ) ^ 2 + 2 * ω * (1 - γ) - s ≤ 0 := by nlinarith
      linarith
  have haN_mem : aN ∈ C := by change ‖aN - c‖ ^ 2 ≤ R ^ 2; linarith
  refine le_antisymm (segmentThreshold_le_of_mem hγ₀_mem ((hiff γ₀ hγ₀_mem).2 le_rfl)) ?_
  refine le_csInf ⟨1, ⟨⟨zero_le_one, le_rfl⟩, by simpa [C] using haN_mem⟩⟩ ?_
  rintro γ ⟨hγ, hmemγ⟩
  exact (hiff γ hγ).1 hmemγ

/-- When `β` already satisfies `‖β - c‖^2 ≤ R^2`, the Euclidean ball repair threshold is `0`. -/
theorem segmentThreshold_euclideanBall_of_le {p : ℕ} (c : PrimalSpace p) (R : ℝ)
    {β : PrimalSpace p} (hβ : ‖β - c‖ ^ 2 ≤ R ^ 2) (aN : PrimalSpace p) :
    segmentThreshold {x | ‖x - c‖ ^ 2 ≤ R ^ 2} β aN = 0 :=
  segmentThreshold_eq_zero_of_mem hβ aN

private lemma l1_dist_convex_comb {p : ℕ} (c : PrimalSpace p) (x y : PrimalSpace p)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (∑ j : Fin p, |(a • x + b • y) j - c j|) ≤
      a * (∑ j : Fin p, |x j - c j|) + b * (∑ j : Fin p, |y j - c j|) := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hpt : ∀ j : Fin p, |(a * x j + b * y j) - c j| ≤ a * |x j - c j| + b * |y j - c j| := by
    intro j
    have hid : (a * x j + b * y j) - c j = a * (x j - c j) + b * (y j - c j) := by
      calc (a * x j + b * y j) - c j
          = a * x j + b * y j - (a + b) * c j := by rw [hab, one_mul]
        _ = a * (x j - c j) + b * (y j - c j) := by ring
    rw [hid]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  calc ∑ j : Fin p, |(a * x j + b * y j) - c j|
      ≤ ∑ j : Fin p, (a * |x j - c j| + b * |y j - c j|) := Finset.sum_le_sum fun j _ ↦ hpt j
    _ = a * (∑ j : Fin p, |x j - c j|) + b * (∑ j : Fin p, |y j - c j|) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Convexity of the shifted `ℓ¹` ball `{x | ∑ j, |x_j - c_j| ≤ R}` in `PrimalSpace p`. -/
theorem convex_l1Ball {p : ℕ} (c : PrimalSpace p) (R : ℝ) :
    Convex ℝ {x : PrimalSpace p | (∑ j : Fin p, |x j - c j|) ≤ R} := by
  intro x hx y hy a b ha hb hab
  refine (l1_dist_convex_comb c x y ha hb hab).trans ?_
  calc a * (∑ j : Fin p, |x j - c j|) + b * (∑ j : Fin p, |y j - c j|)
      ≤ a * R + b * R :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = R := by rw [← add_mul, hab, one_mul]

private lemma conservativeRepairCoeff_coe_mem {p : ℕ} {φ : PrimalSpace p → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) {β aN : PrimalSpace p} (haN : φ aN < 0) :
    let hφ : PrimalSpace p → EReal := fun x ↦ (φ x : EReal)
    let γHat : ℝ := conservativeRepairCoeff hφ β aN
    γHat ∈ Set.Icc (0 : ℝ) 1 ∧
      segmentThreshold {x | φ x ≤ 0} β aN ≤ γHat ∧
      φ (primalSegmentRepair β aN γHat) ≤ 0 := by
  intro hφ γHat
  have hepi : Convex ℝ {q : PrimalSpace p × ℝ | hφ q.1 ≤ q.2} := by
    simpa [hφ] using convexOn_iff_convex_epigraph.1 hconv
  have hbound := single_constraint_conservative_bound hepi (EReal.coe_ne_top (φ β))
    (EReal.coe_ne_bot (φ aN)) (EReal.coe_lt_coe_iff.2 haN)
  have hγHat_mem : γHat ∈ Set.Icc (0 : ℝ) 1 := ⟨(hbound.1).trans hbound.2.1, hbound.2.2.le⟩
  have hset : {x : PrimalSpace p | hφ x ≤ 0} = {x : PrimalSpace p | φ x ≤ 0} := by
    ext x; simp [hφ]
  have hle_thresh : segmentThreshold {x | φ x ≤ 0} β aN ≤ γHat := by
    rw [← hset]
    exact hbound.2.1
  have hs_pos : 0 < anchorSlack hφ aN :=
    anchorSlack_pos_of_lt (EReal.coe_ne_bot (φ aN)) (EReal.coe_lt_coe_iff.2 haN)
  have hdenom_pos : 0 < iterateViolation hφ β + anchorSlack hφ aN :=
    add_pos_of_nonneg_of_pos (le_max_right _ _) hs_pos
  have hφ_comb : φ (primalSegmentRepair β aN γHat) ≤ (1 - γHat) * φ β + γHat * φ aN := by
    rw [primalSegmentRepair_eq]
    simpa [smul_eq_mul] using hconv.2 (Set.mem_univ β) (Set.mem_univ aN)
      (sub_nonneg.2 hγHat_mem.2) hγHat_mem.1 (sub_add_cancel 1 γHat)
  have hle0 : (1 - γHat) * φ β + γHat * φ aN ≤ 0 := by
    have hβ_le : φ β ≤ iterateViolation hφ β := by simp [hφ, iterateViolation]
    have haN_eq : φ aN = -anchorSlack hφ aN := by simp [hφ, anchorSlack]
    have h1 : (1 - γHat) * φ β ≤ (1 - γHat) * iterateViolation hφ β :=
      mul_le_mul_of_nonneg_left hβ_le (sub_nonneg.2 hγHat_mem.2)
    have hmul : γHat * (iterateViolation hφ β + anchorSlack hφ aN) = iterateViolation hφ β :=
      div_mul_cancel₀ _ hdenom_pos.ne'
    rw [haN_eq]
    linarith
  exact ⟨hγHat_mem, hle_thresh, hφ_comb.trans hle0⟩

/-- Conservative repair for the `ℓ¹` ball `{x | ∑ j, |x_j - c_j| ≤ R}` restores feasibility
whenever `∑ j, |aN_j - c_j| < R`. -/
theorem conservativeRepairCoeff_l1Ball_mem {p : ℕ} (c : PrimalSpace p) (R : ℝ)
    {β aN : PrimalSpace p} (haN : (∑ j : Fin p, |aN j - c j|) < R) :
    let hL1 : PrimalSpace p → EReal := fun x ↦ (((∑ j : Fin p, |x j - c j|) - R : ℝ) : EReal)
    let γHat : ℝ := conservativeRepairCoeff hL1 β aN
    γHat ∈ Set.Icc (0 : ℝ) 1 ∧
      segmentThreshold {x : PrimalSpace p | (∑ j : Fin p, |x j - c j|) ≤ R} β aN ≤ γHat ∧
      (∑ j : Fin p, |(primalSegmentRepair β aN γHat) j - c j|) ≤ R := by
  intro hL1 γHat
  let φ : PrimalSpace p → ℝ := fun x ↦ (∑ j : Fin p, |x j - c j|) - R
  have hconv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h1 := l1_dist_convex_comb c x y ha hb hab
    simp only [φ, smul_eq_mul]
    calc (∑ j : Fin p, |(a • x + b • y) j - c j|) - R
        ≤ a * (∑ j : Fin p, |x j - c j|) + b * (∑ j : Fin p, |y j - c j|) - (a + b) * R := by
          rw [hab, one_mul]; linarith
      _ = a * ((∑ j : Fin p, |x j - c j|) - R) + b * ((∑ j : Fin p, |y j - c j|) - R) := by ring
  have hset : {x : PrimalSpace p | φ x ≤ 0} =
      {x : PrimalSpace p | (∑ j : Fin p, |x j - c j|) ≤ R} := by ext x; simp [φ]
  obtain ⟨hmem, hle, hφ_le⟩ := conservativeRepairCoeff_coe_mem hconv (β := β) (sub_neg.2 haN)
  refine ⟨hmem, ?_, sub_nonpos.1 hφ_le⟩
  rwa [← hset]

private lemma soc_convex_comb {k p : ℕ} (M : PrimalSpace p →L[ℝ] PrimalSpace k)
    (d : PrimalSpace k) (q : PrimalSpace p) (r : ℝ) (x y : PrimalSpace p)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖M (a • x + b • y) + d‖ - (⟪q, a • x + b • y⟫ + r) ≤
      a * (‖M x + d‖ - (⟪q, x⟫ + r)) + b * (‖M y + d‖ - (⟪q, y⟫ + r)) := by
  have haff : M (a • x + b • y) + d = a • (M x + d) + b • (M y + d) := by
    rw [map_add, map_smul, map_smul]
    calc a • M x + b • M y + d
        = a • M x + b • M y + (a + b) • d := by rw [hab, one_smul]
      _ = a • (M x + d) + b • (M y + d) := by rw [add_smul, smul_add, smul_add]; abel
  have hnorm : ‖M (a • x + b • y) + d‖ ≤ a * ‖M x + d‖ + b * ‖M y + d‖ := by
    rw [haff]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hrhs : ⟪q, a • x + b • y⟫ + r = a * (⟪q, x⟫ + r) + b * (⟪q, y⟫ + r) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * ⟪q, x⟫ + b * ⟪q, y⟫ + r
        = a * ⟪q, x⟫ + b * ⟪q, y⟫ + (a + b) * r := by rw [hab, one_mul]
      _ = a * (⟪q, x⟫ + r) + b * (⟪q, y⟫ + r) := by ring
  linarith

/-- Convexity of the second-order cone constraint `{x | ‖M x + d‖ ≤ ⟪q, x⟫ + r}`. -/
theorem convex_secondOrderCone {k p : ℕ} (M : PrimalSpace p →L[ℝ] PrimalSpace k)
    (d : PrimalSpace k) (q : PrimalSpace p) (r : ℝ) :
    Convex ℝ {x : PrimalSpace p | ‖M x + d‖ ≤ ⟪q, x⟫ + r} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hcomb := soc_convex_comb M d q r x y ha hb hab
  have h1 : a * (‖M x + d‖ - (⟪q, x⟫ + r)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (by linarith)
  have h2 : b * (‖M y + d‖ - (⟪q, y⟫ + r)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (by linarith)
  linarith

/-- Conservative repair for the second-order cone `{x | ‖M x + d‖ ≤ ⟪q, x⟫ + r}` restores
feasibility whenever `‖M aN + d‖ < ⟪q, aN⟫ + r`. -/
theorem conservativeRepairCoeff_soc_mem {k p : ℕ} (M : PrimalSpace p →L[ℝ] PrimalSpace k)
    (d : PrimalSpace k) (q : PrimalSpace p) (r : ℝ)
    {β aN : PrimalSpace p} (haN : ‖M aN + d‖ < ⟪q, aN⟫ + r) :
    let hSoc : PrimalSpace p → EReal := fun x ↦ ((‖M x + d‖ - (⟪q, x⟫ + r) : ℝ) : EReal)
    let γHat : ℝ := conservativeRepairCoeff hSoc β aN
    γHat ∈ Set.Icc (0 : ℝ) 1 ∧
      segmentThreshold {x : PrimalSpace p | ‖M x + d‖ ≤ ⟪q, x⟫ + r} β aN ≤ γHat ∧
      ‖M (primalSegmentRepair β aN γHat) + d‖ ≤ ⟪q, primalSegmentRepair β aN γHat⟫ + r := by
  intro hSoc γHat
  let φ : PrimalSpace p → ℝ := fun x ↦ ‖M x + d‖ - (⟪q, x⟫ + r)
  have hconv : ConvexOn ℝ Set.univ φ :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ soc_convex_comb M d q r x y ha hb hab⟩
  have hset : {x : PrimalSpace p | φ x ≤ 0} =
      {x : PrimalSpace p | ‖M x + d‖ ≤ ⟪q, x⟫ + r} := by ext x; simp [φ]
  obtain ⟨hmem, hle, hφ_le⟩ := conservativeRepairCoeff_coe_mem hconv (β := β) (sub_neg.2 haN)
  refine ⟨hmem, ?_, sub_nonpos.1 hφ_le⟩
  rwa [← hset]

/-- Linear isometry equivalence vectorizing `EuclideanSpace ℝ (Fin m × Fin n)` into
`PrimalSpace (m * n)` via `finProdFinEquiv`. -/
noncomputable def squflToPrimal (m n : ℕ) :
    EuclideanSpace ℝ (Fin m × Fin n) ≃ₗᵢ[ℝ] PrimalSpace (m * n) where
  toFun x := WithLp.toLp 2 (fun k : Fin (m * n) ↦ x (finProdFinEquiv.symm k))
  invFun y := WithLp.toLp 2 (fun ij : Fin m × Fin n ↦ y (finProdFinEquiv ij))
  left_inv x := by
    ext ij
    change x (finProdFinEquiv.symm (finProdFinEquiv ij)) = x ij
    rw [Equiv.symm_apply_apply]
  right_inv y := by
    ext k
    change y (finProdFinEquiv (finProdFinEquiv.symm k)) = y k
    rw [Equiv.apply_symm_apply]
  map_add' x y := by ext k; rfl
  map_smul' r x := by ext k; rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k ↦ ?_
    simp

@[simp]
theorem squflToPrimal_apply (m n : ℕ) (x : EuclideanSpace ℝ (Fin m × Fin n))
    (l : Fin m) (j : Fin n) :
    squflToPrimal m n x (finProdFinEquiv (l, j)) = x (l, j) := by
  dsimp [squflToPrimal]
  rw [Equiv.symm_apply_apply]

@[simp]
theorem squflToPrimal_symm_apply (m n : ℕ) (y : PrimalSpace (m * n))
    (l : Fin m) (j : Fin n) :
    (squflToPrimal m n).symm y (l, j) = y (finProdFinEquiv (l, j)) :=
  rfl

/-- Exact segment repair threshold for the SQUFL customer-covering inequality
`1 ≤ ∑ l, x (l, j)` vectorized into `PrimalSpace (m * n)`. -/
theorem segmentThreshold_squfl_coverage {m n : ℕ} (j : Fin n)
    {β aN : EuclideanSpace ℝ (Fin m × Fin n)}
    (haN : 0 < (∑ l : Fin m, aN (l, j)) - 1) :
    let C : Set (PrimalSpace (m * n)) :=
      (squflToPrimal m n) '' {x : EuclideanSpace ℝ (Fin m × Fin n) | 1 ≤ ∑ l : Fin m, x (l, j)}
    segmentThreshold C (squflToPrimal m n β) (squflToPrimal m n aN) =
      max (1 - ∑ l : Fin m, β (l, j)) 0 /
        (max (1 - ∑ l : Fin m, β (l, j)) 0 + ((∑ l : Fin m, aN (l, j)) - 1)) := by
  intro C
  let c : PrimalSpace (m * n) :=
    WithLp.toLp 2 (fun k : Fin (m * n) ↦ if (finProdFinEquiv.symm k).2 = j then (-1 : ℝ) else 0)
  have hc_val : ∀ l : Fin m, ∀ j' : Fin n,
      c (finProdFinEquiv (l, j')) = if j' = j then (-1 : ℝ) else 0 := fun l j' ↦ by
    dsimp [c]
    rw [Equiv.symm_apply_apply]
  have hc : ∀ y : PrimalSpace (m * n),
      ⟪c, y⟫ - (-1) = 1 - ∑ l : Fin m, y (finProdFinEquiv (l, j)) := by
    intro y
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hsum1 : (∑ k : Fin (m * n), y k * c k) =
        ∑ ij : Fin m × Fin n, y (finProdFinEquiv ij) * c (finProdFinEquiv ij) :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k ↦ by dsimp; rw [Equiv.apply_symm_apply]
    rw [hsum1, Fintype.sum_prod_type]
    have hsum2 : (∑ l : Fin m, ∑ j' : Fin n,
        y (finProdFinEquiv (l, j')) * c (finProdFinEquiv (l, j'))) =
        -∑ l : Fin m, y (finProdFinEquiv (l, j)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [hc_val l]
    rw [hsum2]
    ring
  have hC_eq : C = {y : PrimalSpace (m * n) | ⟪c, y⟫ - (-1) ≤ 0} := by
    ext y
    simp only [Set.mem_ofPred_eq, hc y]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [Set.mem_ofPred_eq] at hx
      have hsum_eq : (∑ l : Fin m, (squflToPrimal m n x) (finProdFinEquiv (l, j))) =
          ∑ l : Fin m, x (l, j) :=
        Finset.sum_congr rfl fun l _ ↦ squflToPrimal_apply m n x l j
      linarith
    · intro hy
      refine ⟨(squflToPrimal m n).symm y, ?_, (squflToPrimal m n).apply_symm_apply y⟩
      simp only [Set.mem_ofPred_eq, squflToPrimal_symm_apply]
      linarith
  rw [hC_eq]
  have hβ_eq : ⟪c, squflToPrimal m n β⟫ - (-1) = 1 - ∑ l : Fin m, β (l, j) := by
    rw [hc (squflToPrimal m n β)]
    simp
  have haN_eq : -1 - ⟪c, squflToPrimal m n aN⟫ = (∑ l : Fin m, aN (l, j)) - 1 := by
    have h1 := hc (squflToPrimal m n aN)
    simp only [squflToPrimal_apply] at h1
    linarith
  have haN' : 0 < -1 - ⟪c, squflToPrimal m n aN⟫ := by rwa [haN_eq]
  have haff := segmentThreshold_affine c (-1) (β := squflToPrimal m n β) haN'
  rw [hβ_eq, haN_eq] at haff
  exact haff

/-! ### 6. Problem Formulations and Structural Equivalences -/

/-- Objective of the separable quadratic uncapacitated facility location (SQUFL) node relaxation. -/
def squflObjective {m n : ℕ} (c : Fin m → ℝ) (q : Fin m → Fin n → ℝ)
    (β : Fin m → Fin n → ℝ) (z : Fin m → ℝ) : ℝ :=
  ∑ l : Fin m, c l * z l + ∑ l : Fin m, ∑ j : Fin n, q l j * β l j ^ 2

private lemma squfl_normalize_alloc {m n : ℕ} {q : Fin m → Fin n → ℝ}
    (hq : ∀ l j, 0 ≤ q l j) {β : Fin m → Fin n → ℝ} {z : Fin m → ℝ}
    (hbounds : ∀ l j, 0 ≤ β l j ∧ β l j ≤ z l) (hcov : ∀ j : Fin n, 1 ≤ ∑ l : Fin m, β l j) :
    let β' : Fin m → Fin n → ℝ := fun l j ↦ β l j / (∑ l' : Fin m, β l' j)
    (∀ l j, 0 ≤ β' l j ∧ β' l j ≤ z l) ∧
      (∀ j : Fin n, ∑ l : Fin m, β' l j = 1) ∧
      (∀ l j, q l j * β' l j ^ 2 ≤ q l j * β l j ^ 2) := by
  intro β'
  have hS_pos : ∀ j : Fin n, 0 < ∑ l' : Fin m, β l' j := fun j ↦ by linarith [hcov j]
  have hbounds' : ∀ l j, 0 ≤ β' l j ∧ β' l j ≤ z l := fun l j ↦
    ⟨div_nonneg (hbounds l j).1 (hS_pos j).le,
      (div_le_self (hbounds l j).1 (hcov j)).trans (hbounds l j).2⟩
  have heq' : ∀ j : Fin n, ∑ l : Fin m, β' l j = 1 := fun j ↦ by
    dsimp [β']
    rw [← Finset.sum_div, div_self (hS_pos j).ne']
  have hterm : ∀ l j, q l j * β' l j ^ 2 ≤ q l j * β l j ^ 2 := fun l j ↦ by
    have hsq : β' l j ^ 2 ≤ β l j ^ 2 :=
      sq_le_sq' (by linarith [(hbounds' l j).1, (hbounds l j).1])
        (div_le_self (hbounds l j).1 (hcov j))
    exact mul_le_mul_of_nonneg_left hsq (hq l j)
  exact ⟨hbounds', heq', hterm⟩

/-- Replacing SQUFL assignment equalities `∑_l β_{l j} = 1` by covering inequalities
`1 ≤ ∑_l β_{l j}` preserves the optimal relaxation value when `0 ≤ q_{l j}`. -/
theorem squfl_covering_relaxation_eq {m n : ℕ} (c : Fin m → ℝ)
    {q : Fin m → Fin n → ℝ} (hq : ∀ l j, 0 ≤ q l j) (Z : Set (Fin m → ℝ)) :
    sInf ((fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ (squflObjective c q p.1 p.2 : EReal)) ''
        {p | p.2 ∈ Z ∧ (∀ l j, 0 ≤ p.1 l j ∧ p.1 l j ≤ p.2 l) ∧ (∀ j, ∑ l, p.1 l j = 1)}) =
      sInf ((fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ (squflObjective c q p.1 p.2 : EReal)) ''
        {p | p.2 ∈ Z ∧ (∀ l j, 0 ≤ p.1 l j ∧ p.1 l j ≤ p.2 l) ∧
          (∀ j, 1 ≤ ∑ l, p.1 l j)}) := by
  refine le_antisymm ?_ (le_sInf ?_)
  · refine le_sInf ?_
    rintro _ ⟨⟨β, z⟩, hmem, rfl⟩
    simp only [Set.mem_ofPred_eq] at hmem
    obtain ⟨hz, hbounds, hcov⟩ := hmem
    let β' : Fin m → Fin n → ℝ := fun l j ↦ β l j / (∑ l' : Fin m, β l' j)
    obtain ⟨hbounds', heq', hterm⟩ := squfl_normalize_alloc hq hbounds hcov
    have hle_obj : squflObjective c q β' z ≤ squflObjective c q β z :=
      add_le_add le_rfl (Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦ hterm l j)
    have hmem' : (β', z) ∈
        {p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) |
          p.2 ∈ Z ∧ (∀ l j, 0 ≤ p.1 l j ∧ p.1 l j ≤ p.2 l) ∧ (∀ j, ∑ l, p.1 l j = 1)} :=
      ⟨hz, hbounds', heq'⟩
    exact le_trans (sInf_le (a := (squflObjective c q β' z : EReal)) ⟨(β', z), hmem', rfl⟩)
      (EReal.coe_le_coe_iff.2 hle_obj)
  · rintro _ ⟨⟨β, z⟩, hmem, rfl⟩
    simp only [Set.mem_ofPred_eq] at hmem
    obtain ⟨hz, hbounds, heq⟩ := hmem
    have hmem' : (β, z) ∈
        {p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) |
          p.2 ∈ Z ∧ (∀ l j, 0 ≤ p.1 l j ∧ p.1 l j ≤ p.2 l) ∧ (∀ j, 1 ≤ ∑ l, p.1 l j)} :=
      ⟨hz, hbounds, fun j ↦ le_of_eq (heq j).symm⟩
    exact sInf_le (a := (squflObjective c q β z : EReal)) ⟨(β, z), hmem', rfl⟩

/-- When `0 < q_{l j}` for all `(l, j)`, every optimal solution of the SQUFL covering relaxation
satisfies all covering inequalities with equality `∑_l β_{l j} = 1`. -/
theorem squfl_covering_active_of_pos {m n : ℕ} (c : Fin m → ℝ)
    {q : Fin m → Fin n → ℝ} (hq : ∀ l j, 0 < q l j) (Z : Set (Fin m → ℝ))
    {β : Fin m → Fin n → ℝ} {z : Fin m → ℝ}
    (hfeas : z ∈ Z ∧ (∀ l j, 0 ≤ β l j ∧ β l j ≤ z l) ∧ (∀ j, 1 ≤ ∑ l, β l j))
    (hmin : IsMinOn
      (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ squflObjective c q p.1 p.2)
      {p | p.2 ∈ Z ∧ (∀ l j, 0 ≤ p.1 l j ∧ p.1 l j ≤ p.2 l) ∧ (∀ j, 1 ≤ ∑ l, p.1 l j)}
      (β, z)) :
    ∀ j : Fin n, ∑ l : Fin m, β l j = 1 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨j₀, hj₀⟩ := hnot
  have hlt1 : 1 < ∑ l : Fin m, β l j₀ := lt_of_le_of_ne (hfeas.2.2 j₀) hj₀.symm
  have hex_l₀ : ∃ l₀ : Fin m, 0 < β l₀ j₀ := by
    by_contra hall
    push Not at hall
    have hle0 : ∑ l : Fin m, β l j₀ ≤ 0 := Finset.sum_nonpos fun l _ ↦ hall l
    linarith
  obtain ⟨l₀, hl₀⟩ := hex_l₀
  let β' : Fin m → Fin n → ℝ := fun l j ↦ β l j / (∑ l' : Fin m, β l' j)
  obtain ⟨hbounds', heq', hterm_le⟩ :=
    squfl_normalize_alloc (fun l j ↦ (hq l j).le) hfeas.2.1 hfeas.2.2
  have hfeas' : (β', z) ∈
      {p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) |
        p.2 ∈ Z ∧ (∀ l j, 0 ≤ p.1 l j ∧ p.1 l j ≤ p.2 l) ∧ (∀ j, 1 ≤ ∑ l, p.1 l j)} :=
    ⟨hfeas.1, hbounds', fun j ↦ le_of_eq (heq' j).symm⟩
  have hterm_lt : q l₀ j₀ * β' l₀ j₀ ^ 2 < q l₀ j₀ * β l₀ j₀ ^ 2 := by
    have hS_pos : 0 < ∑ l' : Fin m, β l' j₀ := by linarith
    have hβ'_lt : β' l₀ j₀ < β l₀ j₀ := (div_lt_iff₀ hS_pos).2 (by nlinarith)
    have hsq_lt : β' l₀ j₀ ^ 2 < β l₀ j₀ ^ 2 :=
      sq_lt_sq' (by linarith [(hbounds' l₀ j₀).1]) hβ'_lt
    exact mul_lt_mul_of_pos_left hsq_lt (hq l₀ j₀)
  have hsum_j₀_lt : (∑ j : Fin n, q l₀ j * β' l₀ j ^ 2) <
      ∑ j : Fin n, q l₀ j * β l₀ j ^ 2 :=
    Finset.sum_lt_sum (fun j _ ↦ hterm_le l₀ j) ⟨j₀, Finset.mem_univ j₀, hterm_lt⟩
  have hsum_lt : (∑ l : Fin m, ∑ j : Fin n, q l j * β' l j ^ 2) <
      ∑ l : Fin m, ∑ j : Fin n, q l j * β l j ^ 2 :=
    Finset.sum_lt_sum
      (fun l _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le l j)
      ⟨l₀, Finset.mem_univ l₀, hsum_j₀_lt⟩
  have hobj_lt : squflObjective c q β' z < squflObjective c q β z :=
    add_lt_add_right hsum_lt (∑ l : Fin m, c l * z l)
  have hmin_le : squflObjective c q β z ≤ squflObjective c q β' z := hmin hfeas'
  linarith

/-- In the return-constrained market portfolio model with `0 < σPort`, `SigmaOp` symmetric PSD,
`0 < γPort`, and `0 < t`, every optimal feasible portfolio attains the return floor `⟪μ, β⟫ = t`
with equality. -/
theorem market_portfolio_return_active {p : ℕ}
    {σPort γPort t : ℝ} (hσ : 0 < σPort) (hγ : 0 < γPort) (ht : 0 < t)
    (SigmaOp : PrimalSpace p →L[ℝ] PrimalSpace p) (hSigma : SigmaOp.IsPositive)
    (μ : PrimalSpace p) {β : PrimalSpace p}
    (hfeas : (∀ j, 0 ≤ β j) ∧ (∑ j, β j ≤ 1) ∧ t ≤ ⟪μ, β⟫)
    (hmin : IsMinOn
      (fun x : PrimalSpace p ↦ (σPort / 2) * ⟪x, SigmaOp x⟫ + (1 / (2 * γPort)) * ‖x‖ ^ 2)
      {x : PrimalSpace p | (∀ j, 0 ≤ x j) ∧ (∑ j, x j ≤ 1) ∧ t ≤ ⟪μ, x⟫} β) :
    ⟪μ, β⟫ = t := by
  by_contra hne
  have hlt : t < ⟪μ, β⟫ := lt_of_le_of_ne hfeas.2.2 (Ne.symm hne)
  have hret_pos : 0 < ⟪μ, β⟫ := lt_trans ht hlt
  let α : ℝ := t / ⟪μ, β⟫
  have hα_pos : 0 < α := div_pos ht hret_pos
  have hα_lt : α < 1 := (div_lt_one hret_pos).2 hlt
  let β' : PrimalSpace p := α • β
  have hfeas' : (∀ j, 0 ≤ β' j) ∧ (∑ j, β' j ≤ 1) ∧ t ≤ ⟪μ, β'⟫ := by
    refine ⟨fun j ↦ mul_nonneg hα_pos.le (hfeas.1 j), ?_, ?_⟩
    · simp only [β', PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      nlinarith [hfeas.2.1]
    · rw [inner_smul_right, div_mul_cancel₀ _ hret_pos.ne']
  have hβ_ne : β ≠ 0 := fun hzero ↦ by
    rw [hzero, inner_zero_right] at hret_pos
    exact lt_irrefl 0 hret_pos
  have hobj_pos : 0 < (σPort / 2) * ⟪β, SigmaOp β⟫ + (1 / (2 * γPort)) * ‖β‖ ^ 2 := by
    have h1 : 0 ≤ (σPort / 2) * ⟪β, SigmaOp β⟫ :=
      mul_nonneg (by positivity) (hSigma.inner_nonneg_right β)
    have h2 : 0 < (1 / (2 * γPort)) * ‖β‖ ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hβ_ne))
    linarith
  have hobj_scale :
      (σPort / 2) * ⟪β', SigmaOp β'⟫ + (1 / (2 * γPort)) * ‖β'‖ ^ 2 =
        α ^ 2 * ((σPort / 2) * ⟪β, SigmaOp β⟫ + (1 / (2 * γPort)) * ‖β‖ ^ 2) := by
    simp only [β', map_smul, inner_smul_left, inner_smul_right, norm_smul,
      Real.norm_of_nonneg hα_pos.le, conj_trivial]
    ring
  have hα_sq_lt : α ^ 2 < 1 := by nlinarith
  have hobj_lt :
      (σPort / 2) * ⟪β', SigmaOp β'⟫ + (1 / (2 * γPort)) * ‖β'‖ ^ 2 <
        (σPort / 2) * ⟪β, SigmaOp β⟫ + (1 / (2 * γPort)) * ‖β‖ ^ 2 := by
    rw [hobj_scale]; nlinarith
  exact not_le_of_gt hobj_lt (hmin hfeas')

/-- At binary selectors `z ∈ {0, 1}^p` with `|β_j| ≤ M z_j`, the closed perspective penalty
`∑_j (β_j^2 / z_j)` (with `0^2 / 0 = 0`) agrees with the ordinary ridge penalty `‖β‖^2`. -/
theorem perspective_eq_ridge_of_binary {p : ℕ} (z : Fin p → ℝ)
    (hz : ∀ j, z j = 0 ∨ z j = 1) (β : PrimalSpace p) (M : ℝ)
    (hbound : ∀ j, |β j| ≤ M * z j) :
    (∑ j : Fin p, if z j = 0 then (0 : ℝ) else β j ^ 2 / z j) = ‖β‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  rcases hz j with hj0 | hj1
  · have hbj0 : β j = 0 :=
      abs_eq_zero.1 (le_antisymm (by simpa [hj0] using hbound j) (abs_nonneg _))
    simp [hj0, hbj0]
  · simp [hj1]

/-- SQUFL zero-facility leaf infeasibility: when `0 < n` and all facility selectors satisfy
`z_l = 0`, no allocation `β` can satisfy both `0 ≤ β_{l j} ≤ z_l` and `1 ≤ ∑_l β_{l j}`. -/
theorem squfl_zero_facilities_infeasible {m n : ℕ} (hn : 0 < n) (z : Fin m → ℝ)
    (hz : ∀ l : Fin m, z l = 0) :
    ¬ ∃ β : Fin m → Fin n → ℝ,
      (∀ l j, 0 ≤ β l j ∧ β l j ≤ z l) ∧ ∀ j, 1 ≤ ∑ l, β l j := by
  rintro ⟨β, hbounds, hcov⟩
  let j₀ : Fin n := ⟨0, hn⟩
  have hsum : ∑ l : Fin m, β l j₀ = 0 := Finset.sum_eq_zero fun l _ ↦
    le_antisymm ((hbounds l j₀).2.trans_eq (hz l)) (hbounds l j₀).1
  linarith [hcov j₀]

/-- SQUFL single-facility leaf uniqueness: when `m = 1`, `z 0 = 1`, `0 ≤ β 0 j ≤ z 0`, and
`1 ≤ ∑_l β l j`, every customer is allocated completely (`β 0 j = 1`). -/
theorem squfl_single_facility_unique {n : ℕ} (z : Fin 1 → ℝ) (hz : z 0 = 1)
    (β : Fin 1 → Fin n → ℝ) (hbounds : ∀ j : Fin n, 0 ≤ β 0 j ∧ β 0 j ≤ z 0)
    (hcov : ∀ j : Fin n, 1 ≤ ∑ l : Fin 1, β l j) :
    ∀ j : Fin n, β 0 j = 1 := fun j ↦
  le_antisymm (hz ▸ (hbounds j).2) ((Fin.sum_univ_one (fun l ↦ β l j)) ▸ hcov j)

end Papers.arxiv_2610_26509
