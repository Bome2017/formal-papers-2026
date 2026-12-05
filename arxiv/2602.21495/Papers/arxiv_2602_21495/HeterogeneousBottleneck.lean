module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Xuan Di, Adam N.
   Elmachtoub, "Simple vs. Optimal Congestion Pricing", arXiv:2602.21495 (v3),
   https://arxiv.org/abs/2602.21495. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Heterogeneous Bottleneck Pricing and Benchmarks

This module formalizes Appendix D.7 (`apdx:heterogeneous-static-v-dynamic`) of Jalota, Di, and
Elmachtoub, *Simple vs. Optimal Congestion Pricing*, `arXiv:2602.21495v3`
(`arxiv_oct2026.tex:2697-2785`).

## Main declarations
- `Papers.arxiv_2602_21495.HeterogeneousBottleneck`: discrete finite-group, finite-slot
  bottleneck model with group demands `q_g`, values of time `α_g`, schedule delay costs `d_{gs}`,
  free-flow car costs `z_{C,g}`, transit costs `z_{T,g}`, bottleneck service rate `μ`, and slot
  length `δ`.
- `Papers.arxiv_2602_21495.IsFeasibleAllocation`, `Papers.arxiv_2602_21495.equilibriumLPObj`,
  `Papers.arxiv_2602_21495.IsEquilibriumLP`, `Papers.arxiv_2602_21495.IsKKTEquilibrium`:
  discrete equilibrium LP (`eq:heterogeneous-equilibrium-lp`) and its KKT / dual waiting-time
  characterization (`exists_equilibriumLP_and_kkt`, `isEquilibriumLP_iff_exists_kkt`,
  `wardrop_car_le_car`, `wardrop_car_le_transit`, `wardrop_transit_le_car`,
  `toll_add_wait_le_wtp_of_pos`, `toll_le_wtp_of_pos`).
- `Papers.arxiv_2602_21495.MILPRevenueFeasible`,
  `Papers.arxiv_2602_21495.dynamicRevUpperBound`,
  `Papers.arxiv_2602_21495.dynamicRevUpperBound_attained`,
  `Papers.arxiv_2602_21495.dynamic_revenue_le_upperBound`: MILP willingness-to-pay dynamic
  revenue benchmark `\overline{R}_d` and proof that `R_d ≤ \overline{R}_d` (and
  `R_s / R_d ≥ R_s / \overline{R}_d`).
- `Papers.arxiv_2602_21495.heteroSystemCost`,
  `Papers.arxiv_2602_21495.heteroFirstBestCost`,
  `Papers.arxiv_2602_21495.firstBestSystemCost`,
  `Papers.arxiv_2602_21495.firstBestSystemCost_attained`,
  `Papers.arxiv_2602_21495.firstBestSystemCost_le_equilibrium_systemCost`: first-best system
  cost benchmark `SC^{FB}` and proof that `SC^{FB} ≤ SC_d` (and `SC_s / SC_d ≤ SC_s / SC^{FB}`).
- `Papers.arxiv_2602_21495.bayAreaFourTypeInstance`,
  `Papers.arxiv_2602_21495.bayAreaFourType_nonvacuity_witness`: concrete 4-type SF–Oakland Bay
  Bridge witness (`h_V = h_S = 0.20`, `η = 3`) verifying `Fintype.card G = 4`, nonempty slots,
  positive parameters, positive car flow equilibrium, `R_d ≤ \overline{R}_d`, and `SC^{FB} ≤ SC_d`.

## Source correspondence
Formalizes Appendix D.7 (`apdx:heterogeneous-static-v-dynamic`,
`eq:heterogeneous-equilibrium-lp`, and the Bay Area 4-type parameter specification) of
`arXiv:2602.21495v3`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2602_21495

open LinearProgramming
open scoped Matrix

/-! ### Discrete Heterogeneous Bottleneck Parameters -/

/-- Discrete bottleneck model with heterogeneous user groups `G` and crossing time slots `S`
(`apdx:heterogeneous-static-v-dynamic`). Each group `g : G` has demand `q_g ≥ 0`, value of time
`α_g > 0`, schedule delay costs `d_{gs} ≥ 0`, free-flow car cost `z_{C,g}`, and transit cost
`z_{T,g}`; each slot `s : S` has capacity `μ δ > 0`. -/
@[ext]
structure HeterogeneousBottleneck (G S : Type*) where
  /-- Group demand mass `q_g`. -/
  demand : G → ℝ
  /-- Value of time `α_g` for group `g`. -/
  vot : G → ℝ
  /-- Schedule delay cost `d_{gs}` for group `g` crossing in slot `s`. -/
  schedDelay : G → S → ℝ
  /-- Free-flow car generalized cost `z_{C,g}` for group `g`. -/
  carCost : G → ℝ
  /-- Fixed public transit generalized cost `z_{T,g}` for group `g`. -/
  transitCost : G → ℝ
  /-- Bottleneck service rate `μ`. -/
  serviceRate : ℝ
  /-- Slot duration `δ`. -/
  slotLength : ℝ
  /-- Group demands are nonnegative. -/
  hDemand_nonneg : ∀ g, 0 ≤ demand g
  /-- Values of time are positive. -/
  hVot_pos : ∀ g, 0 < vot g
  /-- Schedule delay costs are nonnegative. -/
  hSchedDelay_nonneg : ∀ g s, 0 ≤ schedDelay g s
  /-- Service rate is positive. -/
  hServiceRate_pos : 0 < serviceRate
  /-- Slot duration is positive. -/
  hSlotLength_pos : 0 < slotLength

namespace HeterogeneousBottleneck

variable {G S : Type*}

/-- Per-slot bottleneck capacity `μ δ`. -/
def slotCapacity (H : HeterogeneousBottleneck G S) : ℝ :=
  H.serviceRate * H.slotLength

lemma slotCapacity_def (H : HeterogeneousBottleneck G S) :
    H.slotCapacity = H.serviceRate * H.slotLength := by rfl

lemma slotCapacity_pos (H : HeterogeneousBottleneck G S) : 0 < H.slotCapacity :=
  mul_pos H.hServiceRate_pos H.hSlotLength_pos

/-- Free-flow transit-minus-car cost differential `Δ_g = z_{T,g} - z_{C,g}`. -/
def costDiff (H : HeterogeneousBottleneck G S) (g : G) : ℝ :=
  H.transitCost g - H.carCost g

lemma costDiff_def (H : HeterogeneousBottleneck G S) (g : G) :
    H.costDiff g = H.transitCost g - H.carCost g := by rfl

/-- Willingness to pay `v_{gs} = Δ_g - d_{gs}` for group `g` to drive in slot `s`. -/
def wtp (H : HeterogeneousBottleneck G S) (g : G) (s : S) : ℝ :=
  H.costDiff g - H.schedDelay g s

lemma wtp_def (H : HeterogeneousBottleneck G S) (g : G) (s : S) :
    H.wtp g s = H.costDiff g - H.schedDelay g s := by rfl

end HeterogeneousBottleneck

/-! ### Equilibrium LP, Dual Wait Times, and KKT / Wardrop Conditions -/

section EquilibriumLP

variable {G S : Type*} [Fintype G] [Fintype S]

/-- Primal feasibility for `eq:heterogeneous-equilibrium-lp`: nonnegative car/transit flows
`(x, y)` satisfying group demand conservation `∑_s x_{gs} + y_g = q_g` and slot capacity bounds
`∑_g x_{gs} ≤ μ δ`. -/
def IsFeasibleAllocation (H : HeterogeneousBottleneck G S)
    (x : G → S → ℝ) (y : G → ℝ) : Prop :=
  (∀ g s, 0 ≤ x g s) ∧
  (∀ g, 0 ≤ y g) ∧
  (∀ g, ∑ s : S, x g s + y g = H.demand g) ∧
  (∀ s, ∑ g : G, x g s ≤ H.slotCapacity)

lemma isFeasibleAllocation_def (H : HeterogeneousBottleneck G S)
    (x : G → S → ℝ) (y : G → ℝ) :
    IsFeasibleAllocation H x y =
      ((∀ g s, 0 ≤ x g s) ∧
       (∀ g, 0 ≤ y g) ∧
       (∀ g, ∑ s : S, x g s + y g = H.demand g) ∧
       (∀ s, ∑ g : G, x g s ≤ H.slotCapacity)) := by rfl

@[simp, grind =]
lemma isFeasibleAllocation_iff (H : HeterogeneousBottleneck G S)
    (x : G → S → ℝ) (y : G → ℝ) :
    IsFeasibleAllocation H x y ↔
      (∀ g s, 0 ≤ x g s) ∧
      (∀ g, 0 ≤ y g) ∧
      (∀ g, ∑ s : S, x g s + y g = H.demand g) ∧
      (∀ s, ∑ g : G, x g s ≤ H.slotCapacity) := .rfl

/-- Normalized equilibrium LP objective
`∑_{g,s} ((d_{gs} + p_s) / α_g) x_{gs} + ∑_g (Δ_g / α_g) y_g`
(`eq:heterogeneous-equilibrium-lp`). -/
noncomputable def equilibriumLPObj (H : HeterogeneousBottleneck G S)
    (p : S → ℝ) (x : G → S → ℝ) (y : G → ℝ) : ℝ :=
  ∑ g : G, ∑ s : S, ((H.schedDelay g s + p s) / H.vot g) * x g s +
    ∑ g : G, (H.costDiff g / H.vot g) * y g

lemma equilibriumLPObj_def (H : HeterogeneousBottleneck G S)
    (p : S → ℝ) (x : G → S → ℝ) (y : G → ℝ) :
    equilibriumLPObj H p x y =
      ∑ g : G, ∑ s : S, ((H.schedDelay g s + p s) / H.vot g) * x g s +
        ∑ g : G, (H.costDiff g / H.vot g) * y g := by rfl

/-- Primal optimality in the discrete heterogeneous equilibrium LP
(`eq:heterogeneous-equilibrium-lp`) under toll vector `p`. -/
def IsEquilibriumLP (H : HeterogeneousBottleneck G S)
    (p : S → ℝ) (x : G → S → ℝ) (y : G → ℝ) : Prop :=
  IsFeasibleAllocation H x y ∧
    ∀ x' y', IsFeasibleAllocation H x' y' →
      equilibriumLPObj H p x y ≤ equilibriumLPObj H p x' y'

lemma isEquilibriumLP_def (H : HeterogeneousBottleneck G S)
    (p : S → ℝ) (x : G → S → ℝ) (y : G → ℝ) :
    IsEquilibriumLP H p x y =
      (IsFeasibleAllocation H x y ∧
        ∀ x' y', IsFeasibleAllocation H x' y' →
          equilibriumLPObj H p x y ≤ equilibriumLPObj H p x' y') := by rfl

@[simp, grind =]
lemma isEquilibriumLP_iff (H : HeterogeneousBottleneck G S)
    (p : S → ℝ) (x : G → S → ℝ) (y : G → ℝ) :
    IsEquilibriumLP H p x y ↔
      IsFeasibleAllocation H x y ∧
        ∀ x' y', IsFeasibleAllocation H x' y' →
          equilibriumLPObj H p x y ≤ equilibriumLPObj H p x' y' := .rfl

/-- KKT optimality conditions for `eq:heterogeneous-equilibrium-lp` with normalized group
multipliers `u_g` and slot waiting times `w_s ≥ 0`. -/
def IsKKTEquilibrium (H : HeterogeneousBottleneck G S)
    (p : S → ℝ) (x : G → S → ℝ) (y : G → ℝ) (u : G → ℝ) (w : S → ℝ) : Prop :=
  IsFeasibleAllocation H x y ∧
  (∀ s, 0 ≤ w s) ∧
  (∀ g s, H.vot g * u g ≤ H.schedDelay g s + p s + H.vot g * w s) ∧
  (∀ g, H.vot g * u g ≤ H.costDiff g) ∧
  (∀ g s, 0 < x g s → H.vot g * u g = H.schedDelay g s + p s + H.vot g * w s) ∧
  (∀ g, 0 < y g → H.vot g * u g = H.costDiff g) ∧
  (∀ s, w s * (H.slotCapacity - ∑ g : G, x g s) = 0)

lemma isKKTEquilibrium_def (H : HeterogeneousBottleneck G S)
    (p : S → ℝ) (x : G → S → ℝ) (y : G → ℝ) (u : G → ℝ) (w : S → ℝ) :
    IsKKTEquilibrium H p x y u w =
      (IsFeasibleAllocation H x y ∧
       (∀ s, 0 ≤ w s) ∧
       (∀ g s, H.vot g * u g ≤ H.schedDelay g s + p s + H.vot g * w s) ∧
       (∀ g, H.vot g * u g ≤ H.costDiff g) ∧
       (∀ g s, 0 < x g s → H.vot g * u g = H.schedDelay g s + p s + H.vot g * w s) ∧
       (∀ g, 0 < y g → H.vot g * u g = H.costDiff g) ∧
       (∀ s, w s * (H.slotCapacity - ∑ g : G, x g s) = 0)) := by rfl

@[simp, grind =]
lemma isKKTEquilibrium_iff (H : HeterogeneousBottleneck G S)
    (p : S → ℝ) (x : G → S → ℝ) (y : G → ℝ) (u : G → ℝ) (w : S → ℝ) :
    IsKKTEquilibrium H p x y u w ↔
      IsFeasibleAllocation H x y ∧
      (∀ s, 0 ≤ w s) ∧
      (∀ g s, H.vot g * u g ≤ H.schedDelay g s + p s + H.vot g * w s) ∧
      (∀ g, H.vot g * u g ≤ H.costDiff g) ∧
      (∀ g s, 0 < x g s → H.vot g * u g = H.schedDelay g s + p s + H.vot g * w s) ∧
      (∀ g, 0 < y g → H.vot g * u g = H.costDiff g) ∧
      (∀ s, w s * (H.slotCapacity - ∑ g : G, x g s) = 0) := .rfl

/-- Total toll revenue `R = ∑_{g,s} p_s x_{gs}`. -/
noncomputable def tollRevenue (p : S → ℝ) (x : G → S → ℝ) : ℝ :=
  ∑ g : G, ∑ s : S, p s * x g s

lemma tollRevenue_def (p : S → ℝ) (x : G → S → ℝ) :
    tollRevenue p x = ∑ g : G, ∑ s : S, p s * x g s := by rfl

lemma tollRevenue_eq_sum_slots (p : S → ℝ) (x : G → S → ℝ) :
    tollRevenue p x = ∑ s : S, p s * ∑ g : G, x g s := by
  rw [tollRevenue_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]

/-! ### Standard-Form LP Reduction Helpers -/

private def hetLPMatrix [DecidableEq G] [DecidableEq S] :
    Matrix (G ⊕ S) ((G × S) ⊕ G ⊕ S) ℝ :=
  Matrix.of fun r col ↦
    match r, col with
    | .inl g, .inl (g', _) => if g = g' then 1 else 0
    | .inl g, .inr (.inl g') => if g = g' then 1 else 0
    | .inl _, .inr (.inr _) => 0
    | .inr s, .inl (_, s') => if s = s' then 1 else 0
    | .inr _, .inr (.inl _) => 0
    | .inr s, .inr (.inr s') => if s = s' then 1 else 0

private def hetLPRhs (H : HeterogeneousBottleneck G S) : G ⊕ S → ℝ :=
  Sum.elim H.demand (fun _ ↦ H.slotCapacity)

private noncomputable def hetLPCost (H : HeterogeneousBottleneck G S) (p : S → ℝ) :
    (G × S) ⊕ G ⊕ S → ℝ :=
  Sum.elim (fun gs ↦ (H.schedDelay gs.1 gs.2 + p gs.2) / H.vot gs.1)
    (Sum.elim (fun g ↦ H.costDiff g / H.vot g) (fun _ ↦ 0))

private def hetPackVec (x : G → S → ℝ) (y : G → ℝ) (sl : S → ℝ) :
    (G × S) ⊕ G ⊕ S → ℝ :=
  Sum.elim (fun gs ↦ x gs.1 gs.2) (Sum.elim y sl)

private lemma hetLPMatrix_mulVec_inl [DecidableEq G] [DecidableEq S]
    (z : (G × S) ⊕ G ⊕ S → ℝ) (g : G) :
    (hetLPMatrix (G := G) (S := S) *ᵥ z) (.inl g) =
      (∑ s : S, z (.inl (g, s))) + z (.inr (.inl g)) := by
  simp only [Matrix.mulVec, dotProduct, hetLPMatrix, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero, add_zero]
  simp [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]

private lemma hetLPMatrix_mulVec_inr [DecidableEq G] [DecidableEq S]
    (z : (G × S) ⊕ G ⊕ S → ℝ) (s : S) :
    (hetLPMatrix (G := G) (S := S) *ᵥ z) (.inr s) =
      (∑ g : G, z (.inl (g, s))) + z (.inr (.inr s)) := by
  simp only [Matrix.mulVec, dotProduct, hetLPMatrix, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  simp [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]

private lemma hetLPMatrix_transpose_mulVec_car [DecidableEq G] [DecidableEq S]
    (y : G ⊕ S → ℝ) (g : G) (s : S) :
    ((hetLPMatrix (G := G) (S := S))ᵀ *ᵥ y) (.inl (g, s)) = y (.inl g) + y (.inr s) := by
  simp [Matrix.mulVec, dotProduct, hetLPMatrix, Matrix.transpose_apply, Fintype.sum_sum_type,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]

private lemma hetLPMatrix_transpose_mulVec_transit [DecidableEq G] [DecidableEq S]
    (y : G ⊕ S → ℝ) (g : G) :
    ((hetLPMatrix (G := G) (S := S))ᵀ *ᵥ y) (.inr (.inl g)) = y (.inl g) := by
  simp [Matrix.mulVec, dotProduct, hetLPMatrix, Matrix.transpose_apply, Fintype.sum_sum_type,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]

private lemma hetLPMatrix_transpose_mulVec_slack [DecidableEq G] [DecidableEq S]
    (y : G ⊕ S → ℝ) (s : S) :
    ((hetLPMatrix (G := G) (S := S))ᵀ *ᵥ y) (.inr (.inr s)) = y (.inr s) := by
  simp [Matrix.mulVec, dotProduct, hetLPMatrix, Matrix.transpose_apply, Fintype.sum_sum_type,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]

private lemma hetLPCost_dotProduct (H : HeterogeneousBottleneck G S) (p : S → ℝ)
    (z : (G × S) ⊕ G ⊕ S → ℝ) :
    hetLPCost H p ⬝ᵥ z =
      equilibriumLPObj H p (fun g s ↦ z (.inl (g, s))) (fun g ↦ z (.inr (.inl g))) := by
  simp [hetLPCost, equilibriumLPObj_def, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]

private lemma isPrimalFeasible_hetLP_iff [DecidableEq G] [DecidableEq S]
    (H : HeterogeneousBottleneck G S) (z : (G × S) ⊕ G ⊕ S → ℝ) :
    IsPrimalFeasible (hetLPMatrix (G := G) (S := S)) (hetLPRhs H) z ↔
      IsFeasibleAllocation H (fun g s ↦ z (.inl (g, s))) (fun g ↦ z (.inr (.inl g))) ∧
        ∀ s : S, z (.inr (.inr s)) = H.slotCapacity - ∑ g : G, z (.inl (g, s)) := by
  constructor
  · rintro ⟨hAx, hz0⟩
    have hMass : ∀ g : G, ∑ s : S, z (.inl (g, s)) + z (.inr (.inl g)) = H.demand g := fun g ↦ by
      have hg := congrFun hAx (.inl g)
      rwa [hetLPMatrix_mulVec_inl] at hg
    have hSl : ∀ s : S, z (.inr (.inr s)) = H.slotCapacity - ∑ g : G, z (.inl (g, s)) := fun s ↦ by
      have hs := congrFun hAx (.inr s)
      rw [hetLPMatrix_mulVec_inr] at hs
      simp only [hetLPRhs, Sum.elim_inr] at hs
      linarith
    have hCap : ∀ s : S, ∑ g : G, z (.inl (g, s)) ≤ H.slotCapacity := fun s ↦ by
      have hs0 := hz0 (.inr (.inr s))
      linarith [hSl s]
    exact ⟨⟨fun g s ↦ hz0 (.inl (g, s)), fun g ↦ hz0 (.inr (.inl g)), hMass, hCap⟩, hSl⟩
  · rintro ⟨⟨hx0, hy0, hMass, hCap⟩, hSl⟩
    refine ⟨funext fun r ↦ ?_, fun j ↦ ?_⟩
    · rcases r with g | s
      · rw [hetLPMatrix_mulVec_inl]; exact hMass g
      · rw [hetLPMatrix_mulVec_inr, hSl s]; simp only [hetLPRhs, Sum.elim_inr]; ring
    · rcases j with ⟨g, s⟩ | g | s
      · exact hx0 g s
      · exact hy0 g
      · rw [hSl s]; exact sub_nonneg.mpr (hCap s)

private lemma isPrimalOptimal_hetLP_iff [DecidableEq G] [DecidableEq S]
    (H : HeterogeneousBottleneck G S) (p : S → ℝ) (x : G → S → ℝ) (y : G → ℝ) :
    IsPrimalOptimal (hetLPMatrix (G := G) (S := S)) (hetLPRhs H) (hetLPCost H p)
        (hetPackVec x y (fun s ↦ H.slotCapacity - ∑ g : G, x g s)) ↔
      IsEquilibriumLP H p x y := by
  constructor
  · rintro ⟨hzF, hzOpt⟩
    obtain ⟨hAlloc, _⟩ := (isPrimalFeasible_hetLP_iff H _).mp hzF
    refine ⟨hAlloc, fun x' y' hAlloc' ↦ ?_⟩
    have hzF' : IsPrimalFeasible (hetLPMatrix (G := G) (S := S)) (hetLPRhs H)
        (hetPackVec x' y' (fun s ↦ H.slotCapacity - ∑ g : G, x' g s)) :=
      (isPrimalFeasible_hetLP_iff H _).mpr ⟨hAlloc', fun _ ↦ rfl⟩
    have hle := hzOpt _ hzF'
    simpa [hetLPCost_dotProduct, hetPackVec] using hle
  · rintro ⟨hAlloc, hOpt⟩
    have hzF : IsPrimalFeasible (hetLPMatrix (G := G) (S := S)) (hetLPRhs H)
        (hetPackVec x y (fun s ↦ H.slotCapacity - ∑ g : G, x g s)) :=
      (isPrimalFeasible_hetLP_iff H _).mpr ⟨hAlloc, fun _ ↦ rfl⟩
    refine ⟨hzF, fun z' hzF' ↦ ?_⟩
    obtain ⟨hAlloc', _⟩ := (isPrimalFeasible_hetLP_iff H z').mp hzF'
    have hle := hOpt _ _ hAlloc'
    simpa [hetLPCost_dotProduct, hetPackVec] using hle

private lemma isDualFeasible_hetLP_iff [DecidableEq G] [DecidableEq S]
    (H : HeterogeneousBottleneck G S) (p : S → ℝ) (u : G → ℝ) (w : S → ℝ) :
    IsDualFeasible (hetLPMatrix (G := G) (S := S)) (hetLPCost H p)
        (Sum.elim u (fun s ↦ -w s)) ↔
      (∀ s, 0 ≤ w s) ∧
      (∀ g s, H.vot g * u g ≤ H.schedDelay g s + p s + H.vot g * w s) ∧
      (∀ g, H.vot g * u g ≤ H.costDiff g) := by
  rw [isDualFeasible_iff]
  constructor
  · intro h
    refine ⟨fun s ↦ ?_, fun g s ↦ ?_, fun g ↦ ?_⟩
    · have hs := h (.inr (.inr s))
      rw [hetLPMatrix_transpose_mulVec_slack] at hs
      simpa [hetLPCost] using hs
    · have hgs := h (.inl (g, s))
      rw [hetLPMatrix_transpose_mulVec_car] at hgs
      simp only [hetLPCost, Sum.elim_inl, Sum.elim_inr] at hgs
      have hle := (le_div_iff₀ (H.hVot_pos g)).mp (by linarith : u g - w s ≤ _)
      linarith
    · have hg := h (.inr (.inl g))
      rw [hetLPMatrix_transpose_mulVec_transit] at hg
      simp only [hetLPCost, Sum.elim_inr, Sum.elim_inl] at hg
      have hle := (le_div_iff₀ (H.hVot_pos g)).mp hg
      linarith
  · rintro ⟨hw, hcar, htr⟩ j
    rcases j with ⟨g, s⟩ | g | s
    · rw [hetLPMatrix_transpose_mulVec_car]
      simp only [hetLPCost, Sum.elim_inl, Sum.elim_inr]
      exact (le_div_iff₀ (H.hVot_pos g)).mpr (by linarith [hcar g s])
    · rw [hetLPMatrix_transpose_mulVec_transit]
      simp only [hetLPCost, Sum.elim_inr, Sum.elim_inl]
      exact (le_div_iff₀ (H.hVot_pos g)).mpr (by linarith [htr g])
    · rw [hetLPMatrix_transpose_mulVec_slack]
      simp only [hetLPCost, Sum.elim_inr]
      exact neg_nonpos.mpr (hw s)

private lemma hetLP_allTransit_feasible [DecidableEq G] [DecidableEq S]
    (H : HeterogeneousBottleneck G S) :
    IsPrimalFeasible (hetLPMatrix (G := G) (S := S)) (hetLPRhs H)
      (hetPackVec (fun _ _ ↦ 0) H.demand (fun _ ↦ H.slotCapacity)) := by
  refine (isPrimalFeasible_hetLP_iff H _).mpr ⟨⟨fun _ _ ↦ le_rfl, H.hDemand_nonneg, ?_, ?_⟩, ?_⟩
  · intro g; simp [hetPackVec]
  · intro s; simp [hetPackVec, H.slotCapacity_pos.le]
  · intro s; simp [hetPackVec]

private noncomputable def minWithBase (b : ℝ) (f : S → ℝ) : ℝ :=
  if h : (Finset.univ : Finset S).Nonempty then min b (Finset.univ.inf' h f) else b

private lemma minWithBase_le_base (b : ℝ) (f : S → ℝ) : minWithBase b f ≤ b := by
  unfold minWithBase
  split_ifs with h
  · exact min_le_left _ _
  · exact le_rfl

private lemma minWithBase_le_mem (b : ℝ) (f : S → ℝ) (s : S) : minWithBase b f ≤ f s := by
  have h : (Finset.univ : Finset S).Nonempty := ⟨s, Finset.mem_univ s⟩
  unfold minWithBase
  split_ifs
  exact (min_le_right _ _).trans (Finset.inf'_le f (Finset.mem_univ s))

private lemma hetLP_dual_feasible_exists [DecidableEq G] [DecidableEq S]
    (H : HeterogeneousBottleneck G S) (p : S → ℝ) :
    ∃ dual : G ⊕ S → ℝ, IsDualFeasible (hetLPMatrix (G := G) (S := S)) (hetLPCost H p) dual := by
  let u : G → ℝ := fun g ↦
    minWithBase (H.costDiff g / H.vot g) (fun s ↦ (H.schedDelay g s + p s) / H.vot g)
  refine ⟨Sum.elim u (fun _ ↦ -(0 : ℝ)), (isDualFeasible_hetLP_iff H p u (fun _ ↦ 0)).mpr
    ⟨fun _ ↦ le_rfl, fun g s ↦ ?_, fun g ↦ ?_⟩⟩
  · have hle : u g ≤ (H.schedDelay g s + p s) / H.vot g := minWithBase_le_mem _ _ s
    have hmul := (le_div_iff₀ (H.hVot_pos g)).mp hle
    rw [mul_zero, add_zero]; linarith
  · have hle : u g ≤ H.costDiff g / H.vot g := minWithBase_le_base _ _
    have hmul := (le_div_iff₀ (H.hVot_pos g)).mp hle
    linarith

/-- Equivalence between primal optimality in `eq:heterogeneous-equilibrium-lp` and existence of
KKT multipliers `(u, w)` with nonnegative slot wait times `w ≥ 0`. -/
theorem isEquilibriumLP_iff_exists_kkt (H : HeterogeneousBottleneck G S)
    (p : S → ℝ) (x : G → S → ℝ) (y : G → ℝ) :
    IsEquilibriumLP H p x y ↔ ∃ u w, IsKKTEquilibrium H p x y u w := by
  classical
  let z := hetPackVec x y (fun s ↦ H.slotCapacity - ∑ g : G, x g s)
  rw [← isPrimalOptimal_hetLP_iff H p x y]
  constructor
  · intro hzOpt
    obtain ⟨dual, hDual, hEq⟩ := exists_isDualFeasible_of_isPrimalOptimal hzOpt
    let u : G → ℝ := fun g ↦ dual (.inl g)
    let w : S → ℝ := fun s ↦ -dual (.inr s)
    have hdual_eq : Sum.elim u (fun s ↦ -w s) = dual := by
      ext r; rcases r with g | s <;> simp [u, w]
    rw [← hdual_eq] at hDual hEq
    obtain ⟨hw, hcar, htr⟩ := (isDualFeasible_hetLP_iff H p u w).mp hDual
    have hcs := (complementary_slackness_iff hzOpt.isPrimalFeasible hDual).mp hEq.symm
    obtain ⟨hAlloc, _⟩ := (isPrimalFeasible_hetLP_iff H z).mp hzOpt.isPrimalFeasible
    refine ⟨u, w, hAlloc, hw, hcar, htr, fun g s hxpos ↦ ?_, fun g hypos ↦ ?_, fun s ↦ ?_⟩
    · have h := hcs (.inl (g, s))
      rw [dualSlack_apply, hetLPMatrix_transpose_mulVec_car] at h
      simp only [hetLPCost, Sum.elim_inl, Sum.elim_inr, hetPackVec] at h
      rcases mul_eq_zero.mp h with hslack | hx0
      · have hle := hcar g s
        have hsum : (H.schedDelay g s + p s) / H.vot g - (u g + -w s) = 0 := hslack
        have hvot := (H.hVot_pos g).ne'
        have heq : (H.schedDelay g s + p s + H.vot g * w s - H.vot g * u g) / H.vot g = 0 := by
          convert hsum using 1; field_simp; ring
        have hnum := (div_eq_zero_iff.mp heq).resolve_right hvot
        linarith
      · linarith
    · have h := hcs (.inr (.inl g))
      rw [dualSlack_apply, hetLPMatrix_transpose_mulVec_transit] at h
      simp only [hetLPCost, Sum.elim_inr, Sum.elim_inl, hetPackVec] at h
      rcases mul_eq_zero.mp h with hslack | hy0
      · have hvot := (H.hVot_pos g).ne'
        have heq : (H.costDiff g - H.vot g * u g) / H.vot g = 0 := by
          convert hslack using 1; field_simp
        have hnum := (div_eq_zero_iff.mp heq).resolve_right hvot
        linarith
      · linarith
    · have h := hcs (.inr (.inr s))
      rw [dualSlack_apply, hetLPMatrix_transpose_mulVec_slack] at h
      simp only [hetLPCost, Sum.elim_inr, hetPackVec] at h
      linarith
  · rintro ⟨u, w, hAlloc, hw, hcar, htr, hcs_x, hcs_y, hcs_w⟩
    have hzF : IsPrimalFeasible (hetLPMatrix (G := G) (S := S)) (hetLPRhs H) z :=
      (isPrimalFeasible_hetLP_iff H z).mpr ⟨hAlloc, fun _ ↦ rfl⟩
    have hDual : IsDualFeasible (hetLPMatrix (G := G) (S := S)) (hetLPCost H p)
        (Sum.elim u (fun s ↦ -w s)) :=
      (isDualFeasible_hetLP_iff H p u w).mpr ⟨hw, hcar, htr⟩
    refine isPrimalOptimal_of_complementary_slackness hzF hDual fun j ↦ ?_
    rcases j with ⟨g, s⟩ | g | s
    · rw [dualSlack_apply, hetLPMatrix_transpose_mulVec_car]
      simp only [hetLPCost, Sum.elim_inl, Sum.elim_inr, hetPackVec]
      rcases (hAlloc.1 g s).eq_or_lt with hx0 | hxpos
      · rw [← hx0, mul_zero]
      · have heq := hcs_x g s hxpos
        have hvot := (H.hVot_pos g).ne'
        have hsl : (H.schedDelay g s + p s) / H.vot g - (u g + -w s) = 0 := by
          field_simp; linarith
        rw [hsl, zero_mul]
    · rw [dualSlack_apply, hetLPMatrix_transpose_mulVec_transit]
      simp only [hetLPCost, Sum.elim_inr, Sum.elim_inl, hetPackVec]
      rcases (hAlloc.2.1 g).eq_or_lt with hy0 | hypos
      · rw [← hy0, mul_zero]
      · have heq := hcs_y g hypos
        have hvot := (H.hVot_pos g).ne'
        have hsl : H.costDiff g / H.vot g - u g = 0 := by
          field_simp; linarith
        rw [hsl, zero_mul]
    · rw [dualSlack_apply, hetLPMatrix_transpose_mulVec_slack]
      simp only [hetLPCost, Sum.elim_inr, hetPackVec]
      have hw0 := hcs_w s
      nlinarith

/-- Any KKT tuple `(x, y, u, w)` gives a primal-optimal equilibrium LP allocation `(x, y)`. -/
theorem isEquilibriumLP_of_isKKTEquilibrium {H : HeterogeneousBottleneck G S}
    {p : S → ℝ} {x : G → S → ℝ} {y : G → ℝ} {u : G → ℝ} {w : S → ℝ}
    (hkkt : IsKKTEquilibrium H p x y u w) : IsEquilibriumLP H p x y :=
  (isEquilibriumLP_iff_exists_kkt H p x y).mpr ⟨u, w, hkkt⟩

/-- Unconditional existence of an equilibrium LP solution `(x, y)` and dual wait times `w ≥ 0`
for any toll vector `p`. -/
theorem exists_equilibriumLP_and_kkt (H : HeterogeneousBottleneck G S) (p : S → ℝ) :
    ∃ x y u w, IsEquilibriumLP H p x y ∧ IsKKTEquilibrium H p x y u w := by
  classical
  obtain ⟨z, _, hzOpt, _, _⟩ := exists_isPrimalOptimal_and_isDualOptimal_of_feasible
    ⟨_, hetLP_allTransit_feasible H⟩ (hetLP_dual_feasible_exists H p)
  obtain ⟨hAlloc, hSl⟩ := (isPrimalFeasible_hetLP_iff H z).mp hzOpt.isPrimalFeasible
  let x : G → S → ℝ := fun g s ↦ z (.inl (g, s))
  let y : G → ℝ := fun g ↦ z (.inr (.inl g))
  have hz_eq : hetPackVec x y (fun s ↦ H.slotCapacity - ∑ g : G, x g s) = z := by
    ext j
    rcases j with ⟨g, s⟩ | g | s
    · rfl
    · rfl
    · exact (hSl s).symm
  have hxEq : IsEquilibriumLP H p x y :=
    (isPrimalOptimal_hetLP_iff H p x y).mp (hz_eq.symm ▸ hzOpt)
  obtain ⟨u, w, hkkt⟩ := (isEquilibriumLP_iff_exists_kkt H p x y).mp hxEq
  exact ⟨x, y, u, w, hxEq, hkkt⟩

/-- Wardrop car optimality: any used car slot `x_{gs} > 0` minimizes `d_{gs'} + p_{s'} + α_g w_{s'}`
over all slots `s'`. -/
theorem wardrop_car_le_car {H : HeterogeneousBottleneck G S}
    {p : S → ℝ} {x : G → S → ℝ} {y : G → ℝ} {u : G → ℝ} {w : S → ℝ}
    (hkkt : IsKKTEquilibrium H p x y u w) {g : G} {s : S} (hx : 0 < x g s) (s' : S) :
    H.schedDelay g s + p s + H.vot g * w s ≤ H.schedDelay g s' + p s' + H.vot g * w s' := by
  have heq := hkkt.2.2.2.2.1 g s hx
  have hle := hkkt.2.2.1 g s'
  linarith

/-- Wardrop car-vs-transit condition: any used car slot `x_{gs} > 0` satisfies
`z_{C,g} + d_{gs} + p_s + α_g w_s ≤ z_{T,g}`, equivalently `p_s + α_g w_s ≤ v_{gs}`. -/
theorem wardrop_car_le_transit {H : HeterogeneousBottleneck G S}
    {p : S → ℝ} {x : G → S → ℝ} {y : G → ℝ} {u : G → ℝ} {w : S → ℝ}
    (hkkt : IsKKTEquilibrium H p x y u w) {g : G} {s : S} (hx : 0 < x g s) :
    H.carCost g + H.schedDelay g s + p s + H.vot g * w s ≤ H.transitCost g := by
  have heq := hkkt.2.2.2.2.1 g s hx
  have hle := hkkt.2.2.2.1 g
  rw [HeterogeneousBottleneck.costDiff_def] at hle
  linarith

/-- Wardrop transit-vs-car condition: whenever group `g` uses transit (`y_g > 0`),
`z_{T,g} ≤ z_{C,g} + d_{gs} + p_s + α_g w_s` for every slot `s`. -/
theorem wardrop_transit_le_car {H : HeterogeneousBottleneck G S}
    {p : S → ℝ} {x : G → S → ℝ} {y : G → ℝ} {u : G → ℝ} {w : S → ℝ}
    (hkkt : IsKKTEquilibrium H p x y u w) {g : G} (hy : 0 < y g) (s : S) :
    H.transitCost g ≤ H.carCost g + H.schedDelay g s + p s + H.vot g * w s := by
  have heq := hkkt.2.2.2.2.2.1 g hy
  have hle := hkkt.2.2.1 g s
  rw [HeterogeneousBottleneck.costDiff_def] at heq
  linarith

/-- Willingness-to-pay wait inequality (`apdx:heterogeneous-static-v-dynamic`):
`p_s + α_g w_s ≤ v_{gs} = Δ_g - d_{gs}` whenever `x_{gs} > 0`. -/
theorem toll_add_wait_le_wtp_of_pos {H : HeterogeneousBottleneck G S}
    {p : S → ℝ} {x : G → S → ℝ} {y : G → ℝ} {u : G → ℝ} {w : S → ℝ}
    (hkkt : IsKKTEquilibrium H p x y u w) {g : G} {s : S} (hx : 0 < x g s) :
    p s + H.vot g * w s ≤ H.wtp g s := by
  have hle := wardrop_car_le_transit hkkt hx
  rw [HeterogeneousBottleneck.wtp_def, HeterogeneousBottleneck.costDiff_def]
  linarith

/-- Since equilibrium wait times satisfy `w_s ≥ 0`, every used car slot satisfies
`p_s ≤ v_{gs}` (`apdx:heterogeneous-static-v-dynamic`). -/
theorem toll_le_wtp_of_pos {H : HeterogeneousBottleneck G S}
    {p : S → ℝ} {x : G → S → ℝ} {y : G → ℝ} (heq : IsEquilibriumLP H p x y)
    {g : G} {s : S} (hx : 0 < x g s) :
    p s ≤ H.wtp g s := by
  obtain ⟨u, w, hkkt⟩ := (isEquilibriumLP_iff_exists_kkt H p x y).mp heq
  have h1 := toll_add_wait_le_wtp_of_pos hkkt hx
  have hw : 0 ≤ H.vot g * w s := mul_nonneg (H.hVot_pos g).le (hkkt.2.1 s)
  linarith

end EquilibriumLP

/-! ### Dynamic Revenue MILP Benchmark `\overline{R}_d` and Upper Bound `R_d ≤ \overline{R}_d` -/

section DynamicRevenueBound

variable {G S : Type*} [Fintype G] [Fintype S]

/-- Feasible solution `(z, x, y)` to the MILP upper bound problem for dynamic toll revenue
(`apdx:heterogeneous-static-v-dynamic`): each slot `s` selects at most one positive
willingness-to-pay level `v_{g_0 s}` (`z_{g_0 s} ∈ {0, 1}`, `∑_g z_{gs} ≤ 1`), and any group `g`
assigned positive flow `x_{gs} > 0` has `v_{g_0 s} ≤ v_{gs}`. -/
structure MILPRevenueFeasible (H : HeterogeneousBottleneck G S) where
  /-- Binary toll-level selector `z_{gs} ∈ {0, 1}`. -/
  z : G → S → ℝ
  /-- Assigned car flow `x_{gs} ≥ 0`. -/
  x : G → S → ℝ
  /-- Assigned transit flow `y_g ≥ 0`. -/
  y : G → ℝ
  /-- Integrality constraint `z_{gs} ∈ {0, 1}`. -/
  hz_bin : ∀ g s, z g s = 0 ∨ z g s = 1
  /-- Selected willingness-to-pay levels are strictly positive. -/
  hz_pos : ∀ g s, z g s = 1 → 0 < H.wtp g s
  /-- At most one toll level is chosen per slot `s`. -/
  hz_slot : ∀ s, ∑ g : G, z g s ≤ 1
  /-- Nonnegative car flows. -/
  hx_nonneg : ∀ g s, 0 ≤ x g s
  /-- Nonnegative transit flows. -/
  hy_nonneg : ∀ g, 0 ≤ y g
  /-- Group demand conservation `∑_s x_{gs} + y_g = q_g`. -/
  hMass : ∀ g, ∑ s : S, x g s + y g = H.demand g
  /-- Slot capacity constraint `∑_g x_{gs} ≤ μ δ`. -/
  hCap : ∀ s, ∑ g : G, x g s ≤ H.slotCapacity
  /-- Any served user group in slot `s` is willing to pay the selected slot toll. -/
  hWTP : ∀ g s, 0 < x g s → ∃ g₀ : G, z g₀ s = 1 ∧ H.wtp g₀ s ≤ H.wtp g s

/-- Slot toll induced by binary selector `z`: `∑_{g₀} z_{g₀ s} v_{g₀ s}`. -/
noncomputable def milpSlotToll (H : HeterogeneousBottleneck G S) (z : G → S → ℝ) (s : S) : ℝ :=
  ∑ g₀ : G, z g₀ s * H.wtp g₀ s

omit [Fintype S] in
lemma milpSlotToll_def (H : HeterogeneousBottleneck G S) (z : G → S → ℝ) (s : S) :
    milpSlotToll H z s = ∑ g₀ : G, z g₀ s * H.wtp g₀ s := by rfl

/-- Total MILP revenue `∑_s (∑_{g₀} z_{g₀ s} v_{g₀ s}) ∑_g x_{gs}`. -/
noncomputable def milpRevenue (H : HeterogeneousBottleneck G S)
    (z : G → S → ℝ) (x : G → S → ℝ) : ℝ :=
  ∑ s : S, milpSlotToll H z s * ∑ g : G, x g s

lemma milpRevenue_def (H : HeterogeneousBottleneck G S) (z : G → S → ℝ) (x : G → S → ℝ) :
    milpRevenue H z x = ∑ s : S, milpSlotToll H z s * ∑ g : G, x g s := by rfl

private lemma milpSlotToll_nonneg (H : HeterogeneousBottleneck G S)
    (F : MILPRevenueFeasible H) (s : S) : 0 ≤ milpSlotToll H F.z s := by
  rw [milpSlotToll_def]
  refine Finset.sum_nonneg fun g₀ _ ↦ ?_
  rcases F.hz_bin g₀ s with h0 | h1
  · rw [h0, zero_mul]
  · rw [h1, one_mul]; exact (F.hz_pos g₀ s h1).le

private lemma milpRevenue_le_bound (H : HeterogeneousBottleneck G S)
    (F : MILPRevenueFeasible H) :
    milpRevenue H F.z F.x ≤ H.slotCapacity * ∑ s : S, ∑ g₀ : G, max 0 (H.wtp g₀ s) := by
  rw [milpRevenue_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hslot_le : milpSlotToll H F.z s ≤ ∑ g₀ : G, max 0 (H.wtp g₀ s) := by
    rw [milpSlotToll_def]
    refine Finset.sum_le_sum fun g₀ _ ↦ ?_
    rcases F.hz_bin g₀ s with h0 | h1
    · rw [h0, zero_mul]; exact le_max_left _ _
    · rw [h1, one_mul]; exact le_max_right _ _
  have hflow_nn : 0 ≤ ∑ g : G, F.x g s := Finset.sum_nonneg fun g _ ↦ F.hx_nonneg g s
  have htoll_nn : 0 ≤ ∑ g₀ : G, max 0 (H.wtp g₀ s) :=
    Finset.sum_nonneg fun g₀ _ ↦ le_max_left _ _
  calc
    milpSlotToll H F.z s * ∑ g : G, F.x g s
      ≤ (∑ g₀ : G, max 0 (H.wtp g₀ s)) * ∑ g : G, F.x g s :=
        mul_le_mul_of_nonneg_right hslot_le hflow_nn
    _ ≤ (∑ g₀ : G, max 0 (H.wtp g₀ s)) * H.slotCapacity :=
        mul_le_mul_of_nonneg_left (F.hCap s) htoll_nn
    _ = H.slotCapacity * ∑ g₀ : G, max 0 (H.wtp g₀ s) := mul_comm _ _

private def zeroMILPFeasible (H : HeterogeneousBottleneck G S) : MILPRevenueFeasible H where
  z := fun _ _ ↦ 0
  x := fun _ _ ↦ 0
  y := H.demand
  hz_bin := fun _ _ ↦ Or.inl rfl
  hz_pos := fun _ _ h ↦ by norm_num at h
  hz_slot := fun _ ↦ by norm_num
  hx_nonneg := fun _ _ ↦ le_rfl
  hy_nonneg := H.hDemand_nonneg
  hMass := fun _ ↦ by simp
  hCap := fun _ ↦ by simp [H.slotCapacity_pos.le]
  hWTP := fun _ _ h ↦ absurd h (lt_irrefl 0)

/-- Optimal MILP upper bound `\overline{R}_d` on dynamic toll revenue
(`apdx:heterogeneous-static-v-dynamic`). -/
noncomputable def dynamicRevUpperBound (H : HeterogeneousBottleneck G S) : ℝ :=
  sSup { r : ℝ | ∃ F : MILPRevenueFeasible H, r = milpRevenue H F.z F.x }

lemma dynamicRevUpperBound_def (H : HeterogeneousBottleneck G S) :
    dynamicRevUpperBound H =
      sSup { r : ℝ | ∃ F : MILPRevenueFeasible H, r = milpRevenue H F.z F.x } := by rfl

lemma milpRevenue_le_dynamicRevUpperBound (H : HeterogeneousBottleneck G S)
    (F : MILPRevenueFeasible H) :
    milpRevenue H F.z F.x ≤ dynamicRevUpperBound H := by
  rw [dynamicRevUpperBound_def]
  refine le_csSup ?_ ⟨F, rfl⟩
  exact ⟨H.slotCapacity * ∑ s : S, ∑ g₀ : G, max 0 (H.wtp g₀ s),
    by rintro _ ⟨F', rfl⟩; exact milpRevenue_le_bound H F'⟩

lemma dynamicRevUpperBound_nonneg (H : HeterogeneousBottleneck G S) :
    0 ≤ dynamicRevUpperBound H := by
  have h0 : milpRevenue H (zeroMILPFeasible H).z (zeroMILPFeasible H).x = 0 := by
    simp [milpRevenue_def, zeroMILPFeasible]
  linarith [milpRevenue_le_dynamicRevUpperBound H (zeroMILPFeasible H)]

/-! ### Attainment of `\overline{R}_d` via Finite Slot-Choice Decomposition and LP Strong Duality -/

private def IsValidSlotChoice (H : HeterogeneousBottleneck G S) (c : S → Option G) : Prop :=
  ∀ s g₀, c s = some g₀ → 0 < H.wtp g₀ s

private def choiceZ [DecidableEq G] (c : S → Option G) (g : G) (s : S) : ℝ :=
  if c s = some g then 1 else 0

private def choiceCanUse (H : HeterogeneousBottleneck G S) (c : S → Option G)
    (g : G) (s : S) : Prop :=
  ∃ g₀ : G, c s = some g₀ ∧ H.wtp g₀ s ≤ H.wtp g s

private noncomputable def choiceSlotToll (H : HeterogeneousBottleneck G S)
    (c : S → Option G) (s : S) : ℝ :=
  match c s with
  | none => 0
  | some g₀ => H.wtp g₀ s

omit [Fintype S] in
private lemma choiceSlotToll_eq [DecidableEq G]
    (H : HeterogeneousBottleneck G S) (c : S → Option G) (s : S) :
    milpSlotToll H (choiceZ c) s = choiceSlotToll H c s := by
  rw [milpSlotToll_def]
  cases hc : c s with
  | none => simp [choiceZ, hc, choiceSlotToll]
  | some g₀ =>
      simp only [choiceZ, hc, choiceSlotToll, Option.some.injEq]
      rw [Finset.sum_eq_single g₀]
      · simp
      · intro g _ hne; simp [hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ g₀) hmem

private noncomputable def choiceLPCost (H : HeterogeneousBottleneck G S) (c : S → Option G) :
    (G × S) ⊕ G ⊕ S → ℝ := by
  classical
  exact Sum.elim (fun gs ↦ if choiceCanUse H c gs.1 gs.2 then -choiceSlotToll H c gs.2 else 1)
    (fun _ ↦ 0)

omit [Fintype G] [Fintype S] in
private lemma choiceLPCost_inl_of_can (H : HeterogeneousBottleneck G S) (c : S → Option G)
    (g : G) (s : S) (h : choiceCanUse H c g s) :
    choiceLPCost H c (.inl (g, s)) = -choiceSlotToll H c s := by
  classical
  unfold choiceLPCost; simp [h]

omit [Fintype G] [Fintype S] in
private lemma choiceLPCost_inl_of_not_can (H : HeterogeneousBottleneck G S) (c : S → Option G)
    (g : G) (s : S) (h : ¬choiceCanUse H c g s) :
    choiceLPCost H c (.inl (g, s)) = 1 := by
  classical
  unfold choiceLPCost; simp [h]

omit [Fintype G] [Fintype S] in
private lemma choiceLPCost_inr (H : HeterogeneousBottleneck G S) (c : S → Option G)
    (r : G ⊕ S) :
    choiceLPCost H c (.inr r) = 0 := by
  classical
  unfold choiceLPCost; simp

private lemma exists_choiceLP_optimal (H : HeterogeneousBottleneck G S)
    (c : S → Option G) (hc : IsValidSlotChoice H c) :
    ∃ F : MILPRevenueFeasible H,
      (∀ s, milpSlotToll H F.z s = choiceSlotToll H c s) ∧
      (∀ F' : MILPRevenueFeasible H,
        (∀ g s, 0 < F'.x g s → choiceCanUse H c g s) →
        (∀ s, milpSlotToll H F'.z s ≤ choiceSlotToll H c s) →
        milpRevenue H F'.z F'.x ≤ milpRevenue H F.z F.x) := by
  classical
  let A := hetLPMatrix (G := G) (S := S)
  let rhs := hetLPRhs H
  let cost := choiceLPCost H c
  have hslot_nn : ∀ s : S, 0 ≤ choiceSlotToll H c s := fun s ↦ by
    cases hcs : c s with
    | none => simp [choiceSlotToll, hcs]
    | some g₀ => simp [choiceSlotToll, hcs, (hc s g₀ hcs).le]
  let dual₀ : G ⊕ S → ℝ := Sum.elim (fun _ ↦ 0) (fun s ↦ -choiceSlotToll H c s)
  have hdual₀ : IsDualFeasible A cost dual₀ := fun j ↦ by
    rcases j with ⟨g, s⟩ | g | s
    · rw [hetLPMatrix_transpose_mulVec_car]
      simp only [dual₀, Sum.elim_inl, Sum.elim_inr, zero_add, cost]
      by_cases hcan : choiceCanUse H c g s
      · rw [choiceLPCost_inl_of_can H c g s hcan]
      · rw [choiceLPCost_inl_of_not_can H c g s hcan]; linarith [hslot_nn s]
    · rw [hetLPMatrix_transpose_mulVec_transit]
      simp [dual₀, cost, choiceLPCost_inr]
    · rw [hetLPMatrix_transpose_mulVec_slack]
      simp [dual₀, cost, choiceLPCost_inr, hslot_nn s]
  obtain ⟨zOpt, _, hzOpt, _, _⟩ := exists_isPrimalOptimal_and_isDualOptimal_of_feasible
    ⟨_, hetLP_allTransit_feasible H⟩ ⟨dual₀, hdual₀⟩
  obtain ⟨hAlloc, _⟩ := (isPrimalFeasible_hetLP_iff H zOpt).mp hzOpt.isPrimalFeasible
  let xOpt : G → S → ℝ := fun g s ↦ zOpt (.inl (g, s))
  let yOpt : G → ℝ := fun g ↦ zOpt (.inr (.inl g))
  have hx_can : ∀ g s, 0 < xOpt g s → choiceCanUse H c g s := fun g s hxpos ↦ by
    by_contra hnot
    let xAlt : G → S → ℝ := fun g' s' ↦ if g' = g ∧ s' = s then 0 else xOpt g' s'
    let yAlt : G → ℝ := fun g' ↦ if g' = g then yOpt g' + xOpt g s else yOpt g'
    let slAlt : S → ℝ := fun s' ↦ H.slotCapacity - ∑ g' : G, xAlt g' s'
    let zAlt := hetPackVec xAlt yAlt slAlt
    have hAllocAlt : IsFeasibleAllocation H xAlt yAlt := by
      refine ⟨fun g' s' ↦ ?_, fun g' ↦ ?_, fun g' ↦ ?_, fun s' ↦ ?_⟩
      · dsimp only [xAlt]; split_ifs
        · exact le_rfl
        · exact hAlloc.1 g' s'
      · dsimp only [yAlt]; split_ifs
        · exact add_nonneg (hAlloc.2.1 g') (hAlloc.1 g s)
        · exact hAlloc.2.1 g'
      · by_cases hg : g' = g
        · subst hg
          have hsum : ∑ s' : S, xAlt g' s' = (∑ s' : S, xOpt g' s') - xOpt g' s := by
            rw [← Finset.add_sum_erase Finset.univ (fun s' ↦ xAlt g' s') (Finset.mem_univ s),
              ← Finset.add_sum_erase Finset.univ (fun s' ↦ xOpt g' s') (Finset.mem_univ s)]
            have h0 : xAlt g' s = 0 := by simp [xAlt]
            have heq : ∑ s' ∈ Finset.univ.erase s, xAlt g' s' =
                ∑ s' ∈ Finset.univ.erase s, xOpt g' s' := by
              refine Finset.sum_congr rfl fun s' hs' ↦ ?_
              have hne : s' ≠ s := (Finset.mem_erase.mp hs').1
              simp [xAlt, hne]
            rw [h0, zero_add, heq]; ring
          have hy_eq : yAlt g' = yOpt g' + xOpt g' s := by simp [yAlt]
          rw [hsum, hy_eq]; linarith [hAlloc.2.2.1 g']
        · have hsum : ∑ s' : S, xAlt g' s' = ∑ s' : S, xOpt g' s' :=
            Finset.sum_congr rfl fun s' _ ↦ by simp [xAlt, hg]
          have hy_eq : yAlt g' = yOpt g' := by simp [yAlt, hg]
          rw [hsum, hy_eq]; exact hAlloc.2.2.1 g'
      · have hle : ∑ g' : G, xAlt g' s' ≤ ∑ g' : G, xOpt g' s' :=
          Finset.sum_le_sum fun g' _ ↦ by
            dsimp only [xAlt]; split_ifs
            · exact hAlloc.1 g' s'
            · exact le_rfl
        exact hle.trans (hAlloc.2.2.2 s')
    have hzAlt : IsPrimalFeasible A rhs zAlt :=
      (isPrimalFeasible_hetLP_iff H zAlt).mpr ⟨hAllocAlt, fun _ ↦ rfl⟩
    have hle := hzOpt.le_dotProduct hzAlt
    have hdiff : cost ⬝ᵥ zOpt - cost ⬝ᵥ zAlt = xOpt g s := by
      simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        choiceLPCost_inr, zero_mul, Finset.sum_const_zero, add_zero, cost]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ g),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ g)]
      have hrow_eq : ∑ g' ∈ Finset.univ.erase g,
            ∑ s' : S, choiceLPCost H c (.inl (g', s')) * zOpt (.inl (g', s')) =
          ∑ g' ∈ Finset.univ.erase g,
            ∑ s' : S, choiceLPCost H c (.inl (g', s')) * zAlt (.inl (g', s')) := by
        refine Finset.sum_congr rfl fun g' hg' ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
        have hne : g' ≠ g := (Finset.mem_erase.mp hg').1
        simp [zAlt, hetPackVec, xAlt, hne, xOpt]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
      have hcol_eq : ∑ s' ∈ Finset.univ.erase s,
            choiceLPCost H c (.inl (g, s')) * zOpt (.inl (g, s')) =
          ∑ s' ∈ Finset.univ.erase s,
            choiceLPCost H c (.inl (g, s')) * zAlt (.inl (g, s')) := by
        refine Finset.sum_congr rfl fun s' hs' ↦ ?_
        have hne : s' ≠ s := (Finset.mem_erase.mp hs').1
        simp [zAlt, hetPackVec, xAlt, hne, xOpt]
      have hz0 : zAlt (.inl (g, s)) = 0 := by simp [zAlt, hetPackVec, xAlt]
      rw [hrow_eq, hcol_eq, hz0, choiceLPCost_inl_of_not_can H c g s hnot, mul_zero, one_mul]
      simp only [xOpt]
      ring
    linarith
  let F : MILPRevenueFeasible H := {
    z := choiceZ c, x := xOpt, y := yOpt
    hz_bin := fun g s ↦ by dsimp only [choiceZ]; split_ifs <;> simp
    hz_pos := fun g s h ↦ by
      dsimp only [choiceZ] at h
      split_ifs at h with hcs
      · exact hc s g hcs
      · norm_num at h
    hz_slot := fun s ↦ by
      cases hcs : c s with
      | none => simp [choiceZ, hcs]
      | some g₀ =>
          simp only [choiceZ, hcs, Option.some.injEq]
          rw [Finset.sum_eq_single g₀]
          · simp
          · intro g _ hne; simp [hne.symm]
          · intro hmem; exact absurd (Finset.mem_univ g₀) hmem
    hx_nonneg := hAlloc.1
    hy_nonneg := hAlloc.2.1
    hMass := hAlloc.2.2.1
    hCap := hAlloc.2.2.2
    hWTP := fun g s hxpos ↦ by
      rcases hx_can g s hxpos with ⟨g₀, hcs, hle⟩
      exact ⟨g₀, by simp [choiceZ, hcs], hle⟩ }
  have hobj : cost ⬝ᵥ zOpt = -milpRevenue H F.z F.x := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      choiceLPCost_inr, zero_mul, Finset.sum_const_zero, add_zero, cost]
    rw [Finset.sum_comm, milpRevenue_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show F.z = choiceZ c from rfl, choiceSlotToll_eq H c s, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hcan : choiceCanUse H c g s
    · rw [choiceLPCost_inl_of_can H c g s hcan]
      change -choiceSlotToll H c s * xOpt g s = -(choiceSlotToll H c s * xOpt g s); ring
    · rw [choiceLPCost_inl_of_not_can H c g s hcan]
      have hx0 : xOpt g s = 0 := le_antisymm (not_lt.mp fun hpos ↦ hcan (hx_can g s hpos))
        (hAlloc.1 g s)
      change 1 * xOpt g s = -(choiceSlotToll H c s * xOpt g s)
      rw [hx0]; ring
  refine ⟨F, fun s ↦ choiceSlotToll_eq H c s, fun F' hcan' htoll' ↦ ?_⟩
  let z' := hetPackVec F'.x F'.y (fun s ↦ H.slotCapacity - ∑ g : G, F'.x g s)
  have hz' : IsPrimalFeasible A rhs z' :=
    (isPrimalFeasible_hetLP_iff H z').mpr ⟨⟨F'.hx_nonneg, F'.hy_nonneg, F'.hMass, F'.hCap⟩,
      fun _ ↦ rfl⟩
  have hobj' : cost ⬝ᵥ z' = -∑ s : S, choiceSlotToll H c s * ∑ g : G, F'.x g s := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      z', hetPackVec, Sum.elim_inl, choiceLPCost_inr, zero_mul, Finset.sum_const_zero,
      add_zero, cost]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hcan : choiceCanUse H c g s
    · rw [choiceLPCost_inl_of_can H c g s hcan]; ring
    · rw [choiceLPCost_inl_of_not_can H c g s hcan]
      have hx0 : F'.x g s = 0 := le_antisymm (not_lt.mp fun hpos ↦ hcan (hcan' g s hpos))
        (F'.hx_nonneg g s)
      rw [hx0, mul_zero, mul_zero, neg_zero]
  have hle_opt := hzOpt.le_dotProduct hz'
  rw [hobj, hobj'] at hle_opt
  have hrev_le : milpRevenue H F'.z F'.x ≤ ∑ s : S, choiceSlotToll H c s * ∑ g : G, F'.x g s := by
    rw [milpRevenue_def]
    refine Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_right (htoll' s) (Finset.sum_nonneg fun g _ ↦ F'.hx_nonneg g s)
  linarith

/-- Attainment of the MILP dynamic revenue upper bound `\overline{R}_d`. -/
theorem dynamicRevUpperBound_attained (H : HeterogeneousBottleneck G S) :
    ∃ F : MILPRevenueFeasible H, milpRevenue H F.z F.x = dynamicRevUpperBound H := by
  classical
  let validChoices : Finset (S → Option G) := Finset.univ.filter (fun c ↦ IsValidSlotChoice H c)
  have hne : validChoices.Nonempty := ⟨fun _ ↦ none,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ h ↦ by cases h⟩⟩
  have hex : ∀ c ∈ validChoices, ∃ F : MILPRevenueFeasible H,
      (∀ s, milpSlotToll H F.z s = choiceSlotToll H c s) ∧
      (∀ F' : MILPRevenueFeasible H,
        (∀ g s, 0 < F'.x g s → choiceCanUse H c g s) →
        (∀ s, milpSlotToll H F'.z s ≤ choiceSlotToll H c s) →
        milpRevenue H F'.z F'.x ≤ milpRevenue H F.z F.x) :=
    fun c hc ↦ exists_choiceLP_optimal H c (Finset.mem_filter.mp hc).2
  choose F_of hF_toll hF_opt using hex
  let val : (S → Option G) → ℝ := fun c ↦
    if hc : c ∈ validChoices then milpRevenue H (F_of c hc).z (F_of c hc).x else 0
  obtain ⟨cMax, hcMax_mem, hcMax⟩ := validChoices.exists_max_image val hne
  refine ⟨F_of cMax hcMax_mem, le_antisymm (milpRevenue_le_dynamicRevUpperBound H _) ?_⟩
  rw [dynamicRevUpperBound_def]
  refine csSup_le ⟨_, ⟨zeroMILPFeasible H, rfl⟩⟩ ?_
  rintro r ⟨F', rfl⟩
  let c' : S → Option G := fun s ↦
    if h : ∃ g₀ : G, F'.z g₀ s = 1 then some h.choose else none
  have hc'_mem : c' ∈ validChoices := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s g₀ hcs ↦ ?_⟩
    dsimp only [c'] at hcs
    split_ifs at hcs with h
    · have heq : h.choose = g₀ := Option.some.inj hcs
      rw [← heq]; exact F'.hz_pos h.choose s h.choose_spec
  have hunique : ∀ s g₁ g₂, F'.z g₁ s = 1 → F'.z g₂ s = 1 → g₁ = g₂ := by
    intro s g₁ g₂ h1 h2
    by_contra hne_g
    have hz_nn : ∀ g : G, 0 ≤ F'.z g s := fun g ↦ by
      rcases F'.hz_bin g s with h0 | h1' <;> linarith
    have hsum : (∑ g : G, F'.z g s) ≥ F'.z g₁ s + F'.z g₂ s := by
      have hsub : ({g₁, g₂} : Finset G) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ ↦ hz_nn g
      rw [Finset.sum_pair hne_g] at hle; exact hle
    linarith [F'.hz_slot s]
  have hcan : ∀ g s, 0 < F'.x g s → choiceCanUse H c' g s := fun g s hxpos ↦ by
    obtain ⟨g₀, hg₀, hwtp⟩ := F'.hWTP g s hxpos
    refine ⟨g₀, ?_, hwtp⟩
    dsimp only [c']; split_ifs with hex_g
    · congr 1; exact hunique s _ _ hex_g.choose_spec hg₀
    · exact absurd ⟨g₀, hg₀⟩ hex_g
  have htoll : ∀ s, milpSlotToll H F'.z s ≤ choiceSlotToll H c' s := fun s ↦ by
    by_cases hex_g : ∃ g₁ : G, F'.z g₁ s = 1
    · have hg₁_spec := hex_g.choose_spec
      set g₁ := hex_g.choose
      have hcs : c' s = some g₁ := by
        dsimp only [c']; split_ifs
        rfl
      have hsum : milpSlotToll H F'.z s = H.wtp g₁ s := by
        rw [milpSlotToll_def, Finset.sum_eq_single g₁]
        · rw [hg₁_spec, one_mul]
        · intro g _ hne_g
          rcases F'.hz_bin g s with h0 | h1'
          · rw [h0, zero_mul]
          · exact absurd (hunique s g g₁ h1' hg₁_spec) hne_g
        · intro hmem; exact absurd (Finset.mem_univ g₁) hmem
      rw [hsum, choiceSlotToll, hcs]
    · have hsum : milpSlotToll H F'.z s = 0 := by
        rw [milpSlotToll_def]
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        rcases F'.hz_bin g s with h0 | h1
        · rw [h0, zero_mul]
        · exact absurd ⟨g, h1⟩ hex_g
      have hcs : c' s = none := by
        dsimp only [c']; split_ifs
        rfl
      rw [hsum, choiceSlotToll, hcs]
  have h1 := hF_opt c' hc'_mem F' hcan htoll
  have h2 := hcMax c' hc'_mem
  dsimp only [val] at h2
  split_ifs at h2
  exact h1.trans h2

/-- Any feasible allocation `(x, y)` paired with a toll vector `p` satisfying willingness-to-pay
`p_s ≤ v_{gs}` whenever `x_{gs} > 0` has toll revenue bounded by `\overline{R}_d`. -/
theorem wtpAdmissible_revenue_le_upperBound {H : HeterogeneousBottleneck G S}
    {p : S → ℝ} {x : G → S → ℝ} {y : G → ℝ}
    (hAlloc : IsFeasibleAllocation H x y)
    (hWTP : ∀ g s, 0 < x g s → p s ≤ H.wtp g s) :
    tollRevenue p x ≤ dynamicRevUpperBound H := by
  classical
  let A : S → Finset G := fun s ↦ Finset.univ.filter (fun g ↦ 0 < x g s)
  let slotMinWTP : S → ℝ := fun s ↦
    if h : (A s).Nonempty then
      H.wtp ((Finset.exists_min_image (A s) (fun g ↦ H.wtp g s) h).choose) s
    else 0
  let keep : S → Prop := fun s ↦ (A s).Nonempty ∧ 0 < slotMinWTP s
  let z' : G → S → ℝ := fun g s ↦
    if h : keep s then
      if (Finset.exists_min_image (A s) (fun g' ↦ H.wtp g' s) h.1).choose = g then 1 else 0
    else 0
  let x' : G → S → ℝ := fun g s ↦ if keep s then x g s else 0
  let y' : G → ℝ := fun g ↦ H.demand g - ∑ s : S, x' g s
  let F : MILPRevenueFeasible H := {
    z := z', x := x', y := y'
    hz_bin := fun g s ↦ by dsimp only [z']; split_ifs <;> simp
    hz_pos := fun g s h ↦ by
      dsimp only [z'] at h
      split_ifs at h with hk heq
      · rw [← heq]
        have hpos := hk.2
        dsimp only [slotMinWTP] at hpos
        split_ifs at hpos
        · exact hpos
        · exact absurd hpos (lt_irrefl 0)
      · norm_num at h
      · norm_num at h
    hz_slot := fun s ↦ by
      dsimp only [z']
      split_ifs with hk
      · let g₀ := (Finset.exists_min_image (A s) (fun g' ↦ H.wtp g' s) hk.1).choose
        rw [Finset.sum_eq_single g₀]
        · simp [g₀]
        · intro g _ hne
          rw [ite_eq_right_iff]
          intro heq
          exact absurd heq.symm hne
        · intro hmem; exact absurd (Finset.mem_univ g₀) hmem
      · simp
    hx_nonneg := fun g s ↦ by
      dsimp only [x']; split_ifs
      · exact hAlloc.1 g s
      · exact le_rfl
    hy_nonneg := fun g ↦ by
      dsimp only [y']
      have hle : ∑ s : S, x' g s ≤ ∑ s : S, x g s :=
        Finset.sum_le_sum fun s _ ↦ by
          dsimp only [x']; split_ifs
          · exact le_rfl
          · exact hAlloc.1 g s
      linarith [hAlloc.2.2.1 g, hAlloc.2.1 g]
    hMass := fun g ↦ by dsimp only [y']; ring
    hCap := fun s ↦ by
      calc ∑ g : G, x' g s ≤ ∑ g : G, x g s :=
            Finset.sum_le_sum fun g _ ↦ by
              dsimp only [x']; split_ifs
              · exact le_rfl
              · exact hAlloc.1 g s
        _ ≤ H.slotCapacity := hAlloc.2.2.2 s
    hWTP := fun g s hxpos ↦ by
      dsimp only [x'] at hxpos
      split_ifs at hxpos with hk
      · let g₀ := (Finset.exists_min_image (A s) (fun g' ↦ H.wtp g' s) hk.1).choose
        have hg₀ := (Finset.exists_min_image (A s) (fun g' ↦ H.wtp g' s) hk.1).choose_spec
        refine ⟨g₀, ?_, hg₀.2 g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxpos⟩)⟩
        dsimp only [z']
        split_ifs with heq
        · rfl
        · exact absurd rfl heq
      · exact absurd hxpos (lt_irrefl 0) }
  have hrev_le : tollRevenue p x ≤ milpRevenue H z' x' := by
    rw [tollRevenue_eq_sum_slots, milpRevenue_def]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    by_cases hk : keep s
    · let g₀ := (Finset.exists_min_image (A s) (fun g' ↦ H.wtp g' s) hk.1).choose
      have hg₀_mem := (Finset.exists_min_image (A s) (fun g' ↦ H.wtp g' s) hk.1).choose_spec.1
      have hg₀_pos : 0 < x g₀ s := (Finset.mem_filter.mp hg₀_mem).2
      have hp_le : p s ≤ H.wtp g₀ s := hWTP g₀ s hg₀_pos
      have htoll : milpSlotToll H z' s = H.wtp g₀ s := by
        rw [milpSlotToll_def, Finset.sum_eq_single g₀]
        · simp [z', hk, g₀]
        · intro g _ hne
          dsimp only [z']; split_ifs with heq
          · exact absurd heq.symm hne
          · exact zero_mul _
        · intro hmem; exact absurd (Finset.mem_univ g₀) hmem
      have hx_eq : ∑ g : G, x' g s = ∑ g : G, x g s := by
        refine Finset.sum_congr rfl fun g _ ↦ by simp [x', hk]
      rw [htoll, hx_eq]
      exact mul_le_mul_of_nonneg_right hp_le (Finset.sum_nonneg fun g _ ↦ hAlloc.1 g s)
    · have hx'_zero : ∑ g : G, x' g s = 0 := by
        refine Finset.sum_eq_zero fun g _ ↦ by simp [x', hk]
      rw [hx'_zero, mul_zero]
      by_cases hne : (A s).Nonempty
      · have hmin_nonpos : slotMinWTP s ≤ 0 := by
          by_contra hpos
          exact hk ⟨hne, not_le.mp hpos⟩
        let g₀ := (Finset.exists_min_image (A s) (fun g' ↦ H.wtp g' s) hne).choose
        have hg₀_mem := (Finset.exists_min_image (A s) (fun g' ↦ H.wtp g' s) hne).choose_spec.1
        have hp_le : p s ≤ slotMinWTP s := by
          dsimp only [slotMinWTP]; split_ifs
          exact hWTP g₀ s (Finset.mem_filter.mp hg₀_mem).2
        exact mul_nonpos_of_nonpos_of_nonneg (hp_le.trans hmin_nonpos)
          (Finset.sum_nonneg fun g _ ↦ hAlloc.1 g s)
      · have hx_zero : ∑ g : G, x g s = 0 := by
          refine Finset.sum_eq_zero fun g _ ↦ ?_
          exact le_antisymm (not_lt.mp fun hp ↦ hne ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hp⟩⟩)
            (hAlloc.1 g s)
        rw [hx_zero, mul_zero]
  exact hrev_le.trans (milpRevenue_le_dynamicRevUpperBound H F)

/-- **Dynamic revenue upper bound (`apdx:heterogeneous-static-v-dynamic`)**: for any dynamic toll
vector `p : S → ℝ` and equilibrium allocation `(x, y)` solving `eq:heterogeneous-equilibrium-lp`,
revenue satisfies `R_d ≤ \overline{R}_d`. -/
theorem dynamic_revenue_le_upperBound {H : HeterogeneousBottleneck G S}
    {p : S → ℝ} {x : G → S → ℝ} {y : G → ℝ} (heq : IsEquilibriumLP H p x y) :
    tollRevenue p x ≤ dynamicRevUpperBound H :=
  wtpAdmissible_revenue_le_upperBound heq.1 fun _ _ hx ↦ toll_le_wtp_of_pos heq hx

/-- **Static-to-dynamic revenue ratio lower bound (`apdx:heterogeneous-static-v-dynamic`)**:
`R_s / \overline{R}_d ≤ R_s / R_d`. -/
theorem static_rev_ratio_ge_upperBound_ratio {H : HeterogeneousBottleneck G S}
    {p_s p_d : S → ℝ} {x_s x_d : G → S → ℝ} {y_d : G → ℝ}
    (heq_d : IsEquilibriumLP H p_d x_d y_d)
    (hRs_nn : 0 ≤ tollRevenue p_s x_s) (hRd_pos : 0 < tollRevenue p_d x_d) :
    tollRevenue p_s x_s / dynamicRevUpperBound H ≤ tollRevenue p_s x_s / tollRevenue p_d x_d :=
  div_le_div_of_nonneg_left hRs_nn hRd_pos (dynamic_revenue_le_upperBound heq_d)

end DynamicRevenueBound

/-! ### First-Best System Cost Benchmark `SC^{FB}` and Lower Bound `SC^{FB} ≤ SC_d` -/

section FirstBestSystemCost

variable {G S : Type*} [Fintype G] [Fintype S]

/-- Total system cost of allocation `(x, y)` and slot waiting times `w`:
`SC(x, y, w) = ∑_{g,s} (z_{C,g} + α_g w_s + d_{gs}) x_{gs} + ∑_g z_{T,g} y_g`. -/
noncomputable def heteroSystemCost (H : HeterogeneousBottleneck G S)
    (x : G → S → ℝ) (y : G → ℝ) (w : S → ℝ) : ℝ :=
  ∑ g : G, ∑ s : S, (H.carCost g + H.vot g * w s + H.schedDelay g s) * x g s +
    ∑ g : G, H.transitCost g * y g

lemma heteroSystemCost_def (H : HeterogeneousBottleneck G S)
    (x : G → S → ℝ) (y : G → ℝ) (w : S → ℝ) :
    heteroSystemCost H x y w =
      ∑ g : G, ∑ s : S, (H.carCost g + H.vot g * w s + H.schedDelay g s) * x g s +
        ∑ g : G, H.transitCost g * y g := by rfl

/-- First-best (zero-wait) system cost objective
`∑_{g,s} (z_{C,g} + d_{gs}) x_{gs} + ∑_g z_{T,g} y_g`. -/
noncomputable def heteroFirstBestCost (H : HeterogeneousBottleneck G S)
    (x : G → S → ℝ) (y : G → ℝ) : ℝ :=
  ∑ g : G, ∑ s : S, (H.carCost g + H.schedDelay g s) * x g s +
    ∑ g : G, H.transitCost g * y g

lemma heteroFirstBestCost_def (H : HeterogeneousBottleneck G S)
    (x : G → S → ℝ) (y : G → ℝ) :
    heteroFirstBestCost H x y =
      ∑ g : G, ∑ s : S, (H.carCost g + H.schedDelay g s) * x g s +
        ∑ g : G, H.transitCost g * y g := by rfl

lemma heteroFirstBestCost_eq_systemCost_zero (H : HeterogeneousBottleneck G S)
    (x : G → S → ℝ) (y : G → ℝ) :
    heteroFirstBestCost H x y = heteroSystemCost H x y 0 := by
  simp [heteroFirstBestCost_def, heteroSystemCost_def]

private noncomputable def hetFBCost (H : HeterogeneousBottleneck G S) :
    (G × S) ⊕ G ⊕ S → ℝ :=
  Sum.elim (fun gs ↦ H.carCost gs.1 + H.schedDelay gs.1 gs.2) (Sum.elim H.transitCost (fun _ ↦ 0))

private lemma hetFBCost_dotProduct (H : HeterogeneousBottleneck G S)
    (z : (G × S) ⊕ G ⊕ S → ℝ) :
    hetFBCost H ⬝ᵥ z =
      heteroFirstBestCost H (fun g s ↦ z (.inl (g, s))) (fun g ↦ z (.inr (.inl g))) := by
  simp [hetFBCost, heteroFirstBestCost_def, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type]

/-- First-best minimum system cost `SC^{FB}` (`apdx:heterogeneous-static-v-dynamic`): infimum of
free-flow car, transit, and schedule-delay costs over all feasible allocations `(x, y)`. -/
noncomputable def firstBestSystemCost (H : HeterogeneousBottleneck G S) : ℝ :=
  sInf { c : ℝ | ∃ x y, IsFeasibleAllocation H x y ∧ c = heteroFirstBestCost H x y }

lemma firstBestSystemCost_def (H : HeterogeneousBottleneck G S) :
    firstBestSystemCost H =
      sInf { c : ℝ | ∃ x y, IsFeasibleAllocation H x y ∧ c = heteroFirstBestCost H x y } := by rfl

/-- Attainment of the first-best minimum system cost `SC^{FB}` via LP strong duality. -/
theorem firstBestSystemCost_attained (H : HeterogeneousBottleneck G S) :
    ∃ x y, IsFeasibleAllocation H x y ∧ heteroFirstBestCost H x y = firstBestSystemCost H := by
  classical
  have hP : ∃ z, IsPrimalFeasible (hetLPMatrix (G := G) (S := S)) (hetLPRhs H) z :=
    ⟨_, hetLP_allTransit_feasible H⟩
  let u : G → ℝ := fun g ↦
    minWithBase (H.transitCost g) (fun s ↦ H.carCost g + H.schedDelay g s)
  have hD : ∃ dual, IsDualFeasible (hetLPMatrix (G := G) (S := S)) (hetFBCost H) dual := by
    refine ⟨Sum.elim u (fun _ ↦ (0 : ℝ)), isDualFeasible_iff.mpr fun j ↦ ?_⟩
    rcases j with ⟨g, s⟩ | g | s
    · rw [hetLPMatrix_transpose_mulVec_car]
      simp only [hetFBCost, Sum.elim_inl, Sum.elim_inr, add_zero]
      exact minWithBase_le_mem _ _ s
    · rw [hetLPMatrix_transpose_mulVec_transit]
      simp only [hetFBCost, Sum.elim_inr, Sum.elim_inl]
      exact minWithBase_le_base _ _
    · rw [hetLPMatrix_transpose_mulVec_slack]
      simp [hetFBCost]
  obtain ⟨zOpt, _, hzOpt, _, _⟩ := exists_isPrimalOptimal_and_isDualOptimal_of_feasible hP hD
  obtain ⟨hAlloc, _⟩ := (isPrimalFeasible_hetLP_iff H zOpt).mp hzOpt.isPrimalFeasible
  let xOpt : G → S → ℝ := fun g s ↦ zOpt (.inl (g, s))
  let yOpt : G → ℝ := fun g ↦ zOpt (.inr (.inl g))
  have hmin : ∀ x' y', IsFeasibleAllocation H x' y' →
      heteroFirstBestCost H xOpt yOpt ≤ heteroFirstBestCost H x' y' := by
    intro x' y' hAlloc'
    have hz' : IsPrimalFeasible (hetLPMatrix (G := G) (S := S)) (hetLPRhs H)
        (hetPackVec x' y' (fun s ↦ H.slotCapacity - ∑ g : G, x' g s)) :=
      (isPrimalFeasible_hetLP_iff H _).mpr ⟨hAlloc', fun _ ↦ rfl⟩
    have hle := hzOpt.le_dotProduct hz'
    simpa [hetFBCost_dotProduct, hetPackVec] using hle
  refine ⟨xOpt, yOpt, hAlloc, le_antisymm ?_ ?_⟩
  · rw [firstBestSystemCost_def]
    refine le_csInf ⟨_, ⟨xOpt, yOpt, hAlloc, rfl⟩⟩ ?_
    rintro _ ⟨x', y', hAlloc', rfl⟩
    exact hmin x' y' hAlloc'
  · rw [firstBestSystemCost_def]
    refine csInf_le ⟨heteroFirstBestCost H xOpt yOpt, ?_⟩ ⟨xOpt, yOpt, hAlloc, rfl⟩
    rintro _ ⟨x', y', hAlloc', rfl⟩
    exact hmin x' y' hAlloc'

private lemma firstBestSystemCost_bddBelow (H : HeterogeneousBottleneck G S) :
    BddBelow { c : ℝ | ∃ x y, IsFeasibleAllocation H x y ∧ c = heteroFirstBestCost H x y } := by
  classical
  let u : G → ℝ := fun g ↦
    minWithBase (H.transitCost g) (fun s ↦ H.carCost g + H.schedDelay g s)
  refine ⟨∑ g : G, H.demand g * u g, ?_⟩
  rintro _ ⟨x, y, hAlloc, rfl⟩
  rw [heteroFirstBestCost_def]
  have h1 : ∑ g : G, H.demand g * u g =
      (∑ g : G, ∑ s : S, u g * x g s) + ∑ g : G, u g * y g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← Finset.mul_sum, ← hAlloc.2.2.1 g]; ring
  rw [h1]
  refine add_le_add (Finset.sum_le_sum fun g _ ↦ Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_right (minWithBase_le_mem _ _ s) (hAlloc.1 g s))
    (Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right (minWithBase_le_base _ _)
      (hAlloc.2.1 g))

/-- Every feasible allocation has first-best cost at least `SC^{FB}`. -/
theorem firstBestSystemCost_le_of_feasible {H : HeterogeneousBottleneck G S}
    {x : G → S → ℝ} {y : G → ℝ} (hAlloc : IsFeasibleAllocation H x y) :
    firstBestSystemCost H ≤ heteroFirstBestCost H x y := by
  rw [firstBestSystemCost_def]
  exact csInf_le (firstBestSystemCost_bddBelow H) ⟨x, y, hAlloc, rfl⟩

/-- For any feasible allocation `(x, y)` and nonnegative waiting times `w ≥ 0`, system cost is at
least `SC^{FB}`. -/
theorem firstBestSystemCost_le_systemCost {H : HeterogeneousBottleneck G S}
    {x : G → S → ℝ} {y : G → ℝ} {w : S → ℝ}
    (hAlloc : IsFeasibleAllocation H x y) (hw : ∀ s, 0 ≤ w s) :
    firstBestSystemCost H ≤ heteroSystemCost H x y w := by
  have hfb : heteroFirstBestCost H x y ≤ heteroSystemCost H x y w := by
    rw [heteroFirstBestCost_def, heteroSystemCost_def]
    refine add_le_add (Finset.sum_le_sum fun g _ ↦ Finset.sum_le_sum fun s _ ↦ ?_) le_rfl
    have hnn : 0 ≤ H.vot g * w s := mul_nonneg (H.hVot_pos g).le (hw s)
    exact mul_le_mul_of_nonneg_right (by linarith) (hAlloc.1 g s)
  exact (firstBestSystemCost_le_of_feasible hAlloc).trans hfb

/-- **First-best system cost lower bound (`apdx:heterogeneous-static-v-dynamic`)**: for any
dynamic toll equilibrium `(x, y, u, w)` solving `eq:heterogeneous-equilibrium-lp`,
`SC^{FB} ≤ SC_d`. -/
theorem firstBestSystemCost_le_equilibrium_systemCost {H : HeterogeneousBottleneck G S}
    {p : S → ℝ} {x : G → S → ℝ} {y : G → ℝ} {u : G → ℝ} {w : S → ℝ}
    (hkkt : IsKKTEquilibrium H p x y u w) :
    firstBestSystemCost H ≤ heteroSystemCost H x y w :=
  firstBestSystemCost_le_systemCost hkkt.1 hkkt.2.1

/-- For any LP equilibrium `(x, y)` under toll vector `p`, there exist equilibrium KKT wait times
`w ≥ 0` satisfying `SC^{FB} ≤ SC(x, y, w)`. -/
theorem exists_wait_firstBestSystemCost_le_systemCost {H : HeterogeneousBottleneck G S}
    {p : S → ℝ} {x : G → S → ℝ} {y : G → ℝ} (heq : IsEquilibriumLP H p x y) :
    ∃ u w, IsKKTEquilibrium H p x y u w ∧ firstBestSystemCost H ≤ heteroSystemCost H x y w := by
  obtain ⟨u, w, hkkt⟩ := (isEquilibriumLP_iff_exists_kkt H p x y).mp heq
  exact ⟨u, w, hkkt, firstBestSystemCost_le_equilibrium_systemCost hkkt⟩

/-- **Static-to-dynamic system cost ratio upper bound (`apdx:heterogeneous-static-v-dynamic`)**:
`SC_s / SC_d ≤ SC_s / SC^{FB}` for any equilibrium `(x_d, y_d, w_d)` solving
`eq:heterogeneous-equilibrium-lp`. -/
theorem static_sc_ratio_le_firstBest_ratio {H : HeterogeneousBottleneck G S}
    {p_d : S → ℝ} {x_s x_d : G → S → ℝ} {y_s y_d u_d : G → ℝ} {w_s w_d : S → ℝ}
    (hkkt_d : IsKKTEquilibrium H p_d x_d y_d u_d w_d)
    (hSCs_nn : 0 ≤ heteroSystemCost H x_s y_s w_s) (hFB_pos : 0 < firstBestSystemCost H) :
    heteroSystemCost H x_s y_s w_s / heteroSystemCost H x_d y_d w_d ≤
      heteroSystemCost H x_s y_s w_s / firstBestSystemCost H :=
  div_le_div_of_nonneg_left hSCs_nn hFB_pos (firstBestSystemCost_le_equilibrium_systemCost hkkt_d)

end FirstBestSystemCost

/-! ### Four-Type SF–Oakland Bay Area Non-Vacuity Witness -/

section BayAreaFourTypeWitness

private noncomputable def bayAreaVot (g : Fin 4) : ℝ :=
  if g.1 < 2 then (4 / 5) * 22 else (6 / 5) * 22

private noncomputable def bayAreaLateRate (g : Fin 4) : ℝ :=
  if g.1 % 2 = 0 then (4 / 5) * (24 / 10 * 22) else (6 / 5) * (24 / 10 * 22)

/-- Calibrated four-type SF–Oakland Bay Bridge discrete bottleneck instance
(`apdx:heterogeneous-static-v-dynamic`, Table `tab:heterogeneous-bottleneck`, `h_V = h_S = 0.20`,
discomfort multiplier `η = 3`, 15-minute slot length `δ = 1 / 4` hr, bottleneck service rate
`μ = 9600` veh/hr, four equal-demand preference types summing to `Λ = 70000`). -/
noncomputable def bayAreaFourTypeInstance : HeterogeneousBottleneck (Fin 4) (Fin 2) where
  demand := fun _ ↦ 17500
  vot := bayAreaVot
  schedDelay := fun g s ↦ if s = 0 then 0 else bayAreaLateRate g * (1 / 4)
  carCost := fun g ↦ 30 + bayAreaVot g * (21 / 60)
  transitCost := fun g ↦ 614 / 100 + bayAreaVot g * 3 * (62 / 60)
  serviceRate := 9600
  slotLength := 1 / 4
  hDemand_nonneg := fun _ ↦ by norm_num
  hVot_pos := fun g ↦ by fin_cases g <;> simp [bayAreaVot]
  hSchedDelay_nonneg := fun g s ↦ by fin_cases g <;> fin_cases s <;> simp [bayAreaLateRate]
  hServiceRate_pos := by norm_num
  hSlotLength_pos := by norm_num

/-- **Unconditional joint-hypothesis witness (`apdx:heterogeneous-static-v-dynamic`)**:
on the four-type Bay Area instance (`h_V = h_S = 0.20`, `η = 3`, `δ = 1 / 4`), `Fintype.card G = 4`,
`S` is nonempty, all economic parameters are strictly positive, a uniform `$20` toll admits an
explicit KKT / LP equilibrium `(x, y, u, w)` with strictly positive car flows `x 3 0 > 0` and
`x 2 1 > 0`, and both bounds `R_d ≤ \overline{R}_d` and `SC^{FB} ≤ SC_d` hold. -/
theorem bayAreaFourType_nonvacuity_witness :
    ∃ (p : Fin 2 → ℝ) (x : Fin 4 → Fin 2 → ℝ) (y : Fin 4 → ℝ) (u : Fin 4 → ℝ) (w : Fin 2 → ℝ),
      Fintype.card (Fin 4) = 4 ∧
      Nonempty (Fin 2) ∧
      (∀ g, 0 < bayAreaFourTypeInstance.demand g) ∧
      (∀ g, 0 < bayAreaFourTypeInstance.vot g) ∧
      (∀ g, 0 < bayAreaFourTypeInstance.carCost g) ∧
      (∀ g, bayAreaFourTypeInstance.carCost g < bayAreaFourTypeInstance.transitCost g) ∧
      0 < bayAreaFourTypeInstance.slotCapacity ∧
      IsEquilibriumLP bayAreaFourTypeInstance p x y ∧
      IsKKTEquilibrium bayAreaFourTypeInstance p x y u w ∧
      0 < x 3 0 ∧
      0 < x 2 1 ∧
      0 < tollRevenue p x ∧
      tollRevenue p x ≤ dynamicRevUpperBound bayAreaFourTypeInstance ∧
      0 < firstBestSystemCost bayAreaFourTypeInstance ∧
      firstBestSystemCost bayAreaFourTypeInstance ≤
        heteroSystemCost bayAreaFourTypeInstance x y w := by
  let H := bayAreaFourTypeInstance
  let p : Fin 2 → ℝ := fun _ ↦ 20
  let x : Fin 4 → Fin 2 → ℝ := fun g s ↦
    if g = 3 ∧ s = 0 then 2400 else if g = 2 ∧ s = 1 then 2400 else 0
  let y : Fin 4 → ℝ := fun g ↦ if g = 2 ∨ g = 3 then 15100 else 17500
  let u : Fin 4 → ℝ := fun g ↦
    if g.1 < 2 then (2454 / 100) / (88 / 5) else (4874 / 100) / (132 / 5)
  let w : Fin 2 → ℝ := fun s ↦ if s = 0 then (2874 / 100) / (132 / 5) else (1818 / 100) / (132 / 5)
  have hkkt : IsKKTEquilibrium H p x y u w := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g s; fin_cases g <;> fin_cases s <;> norm_num [x]
    · intro g; fin_cases g <;> norm_num [y]
    · intro g; fin_cases g <;> simp [H, bayAreaFourTypeInstance, x, y] <;> norm_num
    · intro s; fin_cases s <;>
        simp [H, bayAreaFourTypeInstance, HeterogeneousBottleneck.slotCapacity, x] <;> norm_num
    · intro s; fin_cases s <;> norm_num [w]
    · intro g s
      fin_cases g <;> fin_cases s <;>
        simp [H, bayAreaFourTypeInstance, bayAreaVot, bayAreaLateRate, p, u, w] <;> norm_num
    · intro g
      fin_cases g <;>
        simp [H, bayAreaFourTypeInstance, HeterogeneousBottleneck.costDiff, bayAreaVot, u] <;>
        norm_num
    · intro g s hxpos
      fin_cases g <;> fin_cases s <;>
        simp [H, bayAreaFourTypeInstance, bayAreaVot, bayAreaLateRate, p, u, w, x] at hxpos ⊢ <;>
        norm_num
    · intro g hypos
      fin_cases g <;>
        simp [H, bayAreaFourTypeInstance, HeterogeneousBottleneck.costDiff, bayAreaVot, u] <;>
        norm_num
    · intro s
      fin_cases s <;>
        simp [H, bayAreaFourTypeInstance, HeterogeneousBottleneck.slotCapacity, x, w] <;>
        norm_num
  have heq : IsEquilibriumLP H p x y := isEquilibriumLP_of_isKKTEquilibrium hkkt
  have hFB_pos : 0 < firstBestSystemCost H := by
    obtain ⟨xFB, yFB, hFB, hEqFB⟩ := firstBestSystemCost_attained H
    rw [← hEqFB, heteroFirstBestCost_def]
    have h1 : 0 ≤ ∑ g : Fin 4, ∑ s : Fin 2, (H.carCost g + H.schedDelay g s) * xFB g s := by
      refine Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun s _ ↦ mul_nonneg ?_ (hFB.1 g s)
      have hc : 0 < H.carCost g := by
        fin_cases g <;> simp [H, bayAreaFourTypeInstance, bayAreaVot] <;> norm_num
      exact add_nonneg hc.le (H.hSchedDelay_nonneg g s)
    have htot : ∑ g : Fin 4, (∑ s : Fin 2, xFB g s + yFB g) = 70000 := by
      simp_rw [hFB.2.2.1]; norm_num [H, bayAreaFourTypeInstance]
    have hcap : ∑ g : Fin 4, ∑ s : Fin 2, xFB g s ≤ 4800 := by
      rw [Finset.sum_comm, Fin.sum_univ_two]
      have hle : ∑ s : Fin 2, ∑ g : Fin 4, xFB g s ≤ ∑ _s : Fin 2, H.slotCapacity :=
        Finset.sum_le_sum fun s _ ↦ hFB.2.2.2 s
      norm_num [H, bayAreaFourTypeInstance, HeterogeneousBottleneck.slotCapacity] at hle
      exact hle
    have hy_pos : 0 < ∑ g : Fin 4, yFB g := by
      rw [Finset.sum_add_distrib] at htot; linarith
    have hy_min : 0 < ∑ g : Fin 4, H.transitCost g * yFB g := by
      have hpos : ∀ g : Fin 4, 60 ≤ H.transitCost g := fun g ↦ by
        fin_cases g <;> simp [H, bayAreaFourTypeInstance, bayAreaVot] <;> norm_num
      have hsum : 60 * ∑ g : Fin 4, yFB g ≤ ∑ g : Fin 4, H.transitCost g * yFB g := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right (hpos g) (hFB.2.1 g)
      linarith
    linarith
  refine ⟨p, x, y, u, w, by simp, ⟨0⟩, ?_, ?_, ?_, ?_, ?_, heq, hkkt, ?_, ?_, ?_, ?_, hFB_pos, ?_⟩
  · intro g; fin_cases g <;> simp [bayAreaFourTypeInstance]
  · intro g; fin_cases g <;> simp [bayAreaFourTypeInstance, bayAreaVot]
  · intro g; fin_cases g <;> simp [bayAreaFourTypeInstance, bayAreaVot] <;> norm_num
  · intro g; fin_cases g <;> simp [bayAreaFourTypeInstance, bayAreaVot] <;> norm_num
  · simp [bayAreaFourTypeInstance, HeterogeneousBottleneck.slotCapacity]
  · simp [x]
  · simp [x]
  · simp [tollRevenue_def, Fin.sum_univ_four, Fin.sum_univ_two, p, x]
  · exact dynamic_revenue_le_upperBound heq
  · exact firstBestSystemCost_le_equilibrium_systemCost hkkt

end BayAreaFourTypeWitness

end Papers.arxiv_2602_21495

end
