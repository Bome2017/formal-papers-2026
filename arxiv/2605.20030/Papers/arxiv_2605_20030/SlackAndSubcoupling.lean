module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Salil Parth Tripathi, Bertrand Chapron,
Fabrice Collard, Nicolas Courty, and Ronan Fablet, "Take It or Leave It: Intent-Controlled
Partial Optimal Transport", arXiv:2605.20030 (v1), https://arxiv.org/abs/2605.20030.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import TauCeti.Data.Matrix.EntropicTransport

/-!
# Balanced Kantorovich OT, IC-POT Slack Formulation, and Generalized Lagrangian Sub-Couplings

This module formalizes Section 2 (discrete balanced Kantorovich optimal transport,
`\eqref{eq:balanced-kantorovich}`), Section 3.1 (the IC-POT slack formulation
`\eqref{eq:apot-slack}`, Proposition 1 `\label{prop:subcoupling-form}`, and Proposition 2
`\label{prop:constant-rebate-specialization}`), and Appendix C.1–C.2 of `arXiv:2605.20030v1`,
stated on the canonical `TauCeti`
balanced transport polytope `Matrix.transportPolytope`.

## Main declarations

- **Balanced Kantorovich Optimal Transport** (Section 2, `\eqref{eq:balanced-kantorovich}`):
  - `Papers.arxiv_2605_20030.kantorovichObj`,
    `Papers.arxiv_2605_20030.IsBalancedKantorovichOptimal`,
    `Papers.arxiv_2605_20030.balancedKantorovichOptValue`.
- **IC-POT Slack Formulation** (Section 3.1, `\eqref{eq:apot-slack}`):
  - `Papers.arxiv_2605_20030.IsICPOTSlackFeasible`,
    `Papers.arxiv_2605_20030.icpotSlackObj`,
    `Papers.arxiv_2605_20030.IsICPOTSlackOptimal`,
    `Papers.arxiv_2605_20030.icpotSlackOptValue`.
- **Proposition 1: Generalized Lagrangian Partial-Transport Form**
  (`\label{prop:subcoupling-form}`, Appendix C.1):
  - `Papers.arxiv_2605_20030.IsSubCouplingMatrix`,
    `Papers.arxiv_2605_20030.subCouplingPolytope`,
    `Papers.arxiv_2605_20030.sourceSlack`,
    `Papers.arxiv_2605_20030.targetSlack`,
    `Papers.arxiv_2605_20030.isICPOTSlackFeasible_iff_isSubCouplingMatrix`,
    `Papers.arxiv_2605_20030.icpotReducedObj`,
    `Papers.arxiv_2605_20030.IsICPOTReducedOptimal`,
    `Papers.arxiv_2605_20030.icpotReducedOptValue`,
    `Papers.arxiv_2605_20030.icpotSlackObj_eq_add_icpotReducedObj`,
    `Papers.arxiv_2605_20030.isICPOTSlackOptimal_iff_isICPOTReducedOptimal`,
    `Papers.arxiv_2605_20030.isICPOTReducedOptimal_iff_isICPOTSlackOptimal`,
    `Papers.arxiv_2605_20030.exists_isICPOTReducedOptimal`,
    `Papers.arxiv_2605_20030.exists_isICPOTSlackOptimal`,
    `Papers.arxiv_2605_20030.icpotSlackOptValue_eq_add_icpotReducedOptValue`.
- **Proposition 2: Constant-Rebate Specialization**
  (`\label{prop:constant-rebate-specialization}`, Appendix C.2):
  - `Papers.arxiv_2605_20030.constantRebateObj`,
    `Papers.arxiv_2605_20030.icpotReducedObj_const`,
    `Papers.arxiv_2605_20030.icpotReducedObj_eq_constantRebateObj_of_forall_eq`,
    `Papers.arxiv_2605_20030.isICPOTReducedOptimal_const_iff`,
    `Papers.arxiv_2605_20030.isICPOTReducedOptimal_of_forall_eq_iff`.

## Source correspondence

- `main.tex` (`arXiv:2605.20030v1`):
  - Section 2 (`\label{sec:background}`, lines 75–83): `\eqref{eq:balanced-kantorovich}`.
  - Section 3.1 (lines 102–150) and Appendix C.1–C.2 (`\label{app:formulation-proofs}`,
    lines 552–601): `\eqref{eq:apot-slack}`, Proposition 1,
    Proposition 2.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2605_20030

section BalancedAndSlack

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Balanced Kantorovich Optimal Transport -/

/-- The discrete Kantorovich transport objective `⟨C, P⟩ = ∑ i, ∑ j, C i j * P i j` pairing a cost
matrix `C` with a transport plan `P` (`\eqref{eq:balanced-kantorovich}`). -/
def kantorovichObj (C P : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j, C i j * P i j

theorem kantorovichObj_def (C P : Matrix ι κ ℝ) :
    kantorovichObj C P = ∑ i, ∑ j, C i j * P i j := by rfl

@[simp, grind =]
theorem kantorovichObj_zero_right (C : Matrix ι κ ℝ) : kantorovichObj C 0 = 0 := by
  simp [kantorovichObj_def]

@[simp, grind =]
theorem kantorovichObj_zero_left (P : Matrix ι κ ℝ) : kantorovichObj 0 P = 0 := by
  simp [kantorovichObj_def]

/-- The discrete Kantorovich objective `P ↦ kantorovichObj C P` is continuous. -/
theorem continuous_kantorovichObj (C : Matrix ι κ ℝ) : Continuous (kantorovichObj C) := by
  have hfun : kantorovichObj C = fun P : Matrix ι κ ℝ ↦ ∑ i, ∑ j, C i j * P i j := by rfl
  rw [hfun]
  fun_prop

/-- The canonical balanced Kantorovich coupling polytope `Matrix.transportPolytope μ ν` is
compact. -/
theorem isCompact_transportPolytope (μ : ι → ℝ) (ν : κ → ℝ) :
    IsCompact (Matrix.transportPolytope μ ν) := by
  have hEq : Matrix.transportPolytope μ ν =
      {P : Matrix ι κ ℝ | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P μ ν} := by
    ext P
    exact Matrix.mem_transportPolytope
  rw [hEq]
  exact Matrix.isCompact_setOf_nonneg_hasMarginals μ ν

/-- The canonical balanced Kantorovich coupling polytope `Matrix.transportPolytope μ ν` is
convex. -/
theorem convex_transportPolytope (μ : ι → ℝ) (ν : κ → ℝ) :
    Convex ℝ (Matrix.transportPolytope μ ν) := by
  have hEq : Matrix.transportPolytope μ ν =
      {P : Matrix ι κ ℝ | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P μ ν} := by
    ext P
    exact Matrix.mem_transportPolytope
  rw [hEq]
  exact Matrix.convex_setOf_nonneg_hasMarginals μ ν

/-- A matrix `P` is optimal for the balanced Kantorovich transport problem
`\eqref{eq:balanced-kantorovich}` with cost matrix `C` and marginals `μ, ν` if
`P ∈ Matrix.transportPolytope μ ν` and `P` minimizes `kantorovichObj C` among all balanced
couplings. -/
def IsBalancedKantorovichOptimal (C : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (P : Matrix ι κ ℝ) : Prop :=
  P ∈ Matrix.transportPolytope μ ν ∧
    ∀ P' ∈ Matrix.transportPolytope μ ν, kantorovichObj C P ≤ kantorovichObj C P'

theorem isBalancedKantorovichOptimal_def (C : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (P : Matrix ι κ ℝ) :
    IsBalancedKantorovichOptimal C μ ν P =
      (P ∈ Matrix.transportPolytope μ ν ∧
        ∀ P' ∈ Matrix.transportPolytope μ ν, kantorovichObj C P ≤ kantorovichObj C P') := by rfl

@[simp, grind =]
theorem isBalancedKantorovichOptimal_iff (C : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (P : Matrix ι κ ℝ) :
    IsBalancedKantorovichOptimal C μ ν P ↔
      P ∈ Matrix.transportPolytope μ ν ∧
        ∀ P' ∈ Matrix.transportPolytope μ ν, kantorovichObj C P ≤ kantorovichObj C P' := Iff.rfl

/-- The optimal value of the balanced Kantorovich transport problem with cost matrix `C` and
marginals `μ, ν`, defined as the infimum of `kantorovichObj C` over `Matrix.transportPolytope μ ν`.
-/
noncomputable def balancedKantorovichOptValue (C : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) : ℝ :=
  sInf (kantorovichObj C '' Matrix.transportPolytope μ ν)

theorem balancedKantorovichOptValue_def (C : Matrix ι κ ℝ) (μ : ι → ℝ) (ν : κ → ℝ) :
    balancedKantorovichOptValue C μ ν =
      sInf (kantorovichObj C '' Matrix.transportPolytope μ ν) := by rfl

/-- At any optimal coupling `P` for the balanced Kantorovich problem, the objective value equals
`balancedKantorovichOptValue C μ ν`. -/
theorem IsBalancedKantorovichOptimal.kantorovichObj_eq_optValue {C : Matrix ι κ ℝ}
    {μ : ι → ℝ} {ν : κ → ℝ} {P : Matrix ι κ ℝ}
    (h : IsBalancedKantorovichOptimal C μ ν P) :
    kantorovichObj C P = balancedKantorovichOptValue C μ ν := by
  symm
  rw [balancedKantorovichOptValue_def]
  rw [isBalancedKantorovichOptimal_iff] at h
  refine IsLeast.csInf_eq ⟨⟨P, h.1, rfl⟩, ?_⟩
  rintro _ ⟨P', hP', rfl⟩
  exact h.2 P' hP'

/-! ### IC-POT Slack Formulation -/

/-- A triplet `(P, u, v)` consisting of a transport plan `P : Matrix ι κ ℝ`, a source unmatched
mass vector `u : ι → ℝ`, and a target unmatched mass vector `v : κ → ℝ` is feasible for the IC-POT
slack problem `\eqref{eq:apot-slack}` with marginals `μ` and `ν` if `P 1 + u = μ`, `Pᵀ 1 + v = ν`,
and `P, u, v ≥ 0`. -/
def IsICPOTSlackFeasible (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) (u : ι → ℝ)
    (v : κ → ℝ) : Prop :=
  (∀ i, (∑ j, P i j) + u i = μ i) ∧
    (∀ j, (∑ i, P i j) + v j = ν j) ∧
    (∀ i j, 0 ≤ P i j) ∧
    (∀ i, 0 ≤ u i) ∧
    (∀ j, 0 ≤ v j)

theorem isICPOTSlackFeasible_def (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) (u : ι → ℝ)
    (v : κ → ℝ) :
    IsICPOTSlackFeasible μ ν P u v =
      ((∀ i, (∑ j, P i j) + u i = μ i) ∧
        (∀ j, (∑ i, P i j) + v j = ν j) ∧
        (∀ i j, 0 ≤ P i j) ∧
        (∀ i, 0 ≤ u i) ∧
        (∀ j, 0 ≤ v j)) := by rfl

@[simp, grind =]
theorem isICPOTSlackFeasible_iff (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) (u : ι → ℝ)
    (v : κ → ℝ) :
    IsICPOTSlackFeasible μ ν P u v ↔
      (∀ i, (∑ j, P i j) + u i = μ i) ∧
        (∀ j, (∑ i, P i j) + v j = ν j) ∧
        (∀ i j, 0 ≤ P i j) ∧
        (∀ i, 0 ≤ u i) ∧
        (∀ j, 0 ≤ v j) := Iff.rfl

/-- Source marginal decomposition `(∑ j, P i j) + u i = μ i` for a slack-feasible triplet. -/
theorem IsICPOTSlackFeasible.row_eq {μ : ι → ℝ} {ν : κ → ℝ} {P : Matrix ι κ ℝ} {u : ι → ℝ}
    {v : κ → ℝ} (h : IsICPOTSlackFeasible μ ν P u v) (i : ι) : (∑ j, P i j) + u i = μ i :=
  ((isICPOTSlackFeasible_iff _ _ _ _ _).mp h).1 i

/-- Target marginal decomposition `(∑ i, P i j) + v j = ν j` for a slack-feasible triplet. -/
theorem IsICPOTSlackFeasible.col_eq {μ : ι → ℝ} {ν : κ → ℝ} {P : Matrix ι κ ℝ} {u : ι → ℝ}
    {v : κ → ℝ} (h : IsICPOTSlackFeasible μ ν P u v) (j : κ) : (∑ i, P i j) + v j = ν j :=
  ((isICPOTSlackFeasible_iff _ _ _ _ _).mp h).2.1 j

/-- Nonnegativity of transport plan entries `0 ≤ P i j` for a slack-feasible triplet. -/
theorem IsICPOTSlackFeasible.plan_nonneg {μ : ι → ℝ} {ν : κ → ℝ} {P : Matrix ι κ ℝ} {u : ι → ℝ}
    {v : κ → ℝ} (h : IsICPOTSlackFeasible μ ν P u v) (i : ι) (j : κ) : 0 ≤ P i j :=
  ((isICPOTSlackFeasible_iff _ _ _ _ _).mp h).2.2.1 i j

/-- Nonnegativity of source unmatched masses `0 ≤ u i` for a slack-feasible triplet. -/
theorem IsICPOTSlackFeasible.sourceSlack_nonneg {μ : ι → ℝ} {ν : κ → ℝ} {P : Matrix ι κ ℝ}
    {u : ι → ℝ} {v : κ → ℝ} (h : IsICPOTSlackFeasible μ ν P u v) (i : ι) : 0 ≤ u i :=
  ((isICPOTSlackFeasible_iff _ _ _ _ _).mp h).2.2.2.1 i

/-- Nonnegativity of target unmatched masses `0 ≤ v j` for a slack-feasible triplet. -/
theorem IsICPOTSlackFeasible.targetSlack_nonneg {μ : ι → ℝ} {ν : κ → ℝ} {P : Matrix ι κ ℝ}
    {u : ι → ℝ} {v : κ → ℝ} (h : IsICPOTSlackFeasible μ ν P u v) (j : κ) : 0 ≤ v j :=
  ((isICPOTSlackFeasible_iff _ _ _ _ _).mp h).2.2.2.2 j

/-- Nonnegativity of the source marginal `0 ≤ μ i` when a slack-feasible triplet exists. -/
theorem IsICPOTSlackFeasible.source_nonneg {μ : ι → ℝ} {ν : κ → ℝ} {P : Matrix ι κ ℝ}
    {u : ι → ℝ} {v : κ → ℝ} (h : IsICPOTSlackFeasible μ ν P u v) (i : ι) : 0 ≤ μ i := by
  rw [← h.row_eq i]
  exact add_nonneg (Finset.sum_nonneg fun j _ ↦ h.plan_nonneg i j) (h.sourceSlack_nonneg i)

/-- Nonnegativity of the target marginal `0 ≤ ν j` when a slack-feasible triplet exists. -/
theorem IsICPOTSlackFeasible.target_nonneg {μ : ι → ℝ} {ν : κ → ℝ} {P : Matrix ι κ ℝ}
    {u : ι → ℝ} {v : κ → ℝ} (h : IsICPOTSlackFeasible μ ν P u v) (j : κ) : 0 ≤ ν j := by
  rw [← h.col_eq j]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ h.plan_nonneg i j) (h.targetSlack_nonneg j)

/-- Every entry `P i j` of a slack-feasible transport plan is bounded above by `μ i`. -/
theorem IsICPOTSlackFeasible.entry_le_source {μ : ι → ℝ} {ν : κ → ℝ} {P : Matrix ι κ ℝ}
    {u : ι → ℝ} {v : κ → ℝ} (h : IsICPOTSlackFeasible μ ν P u v) (i : ι) (j : κ) :
    P i j ≤ μ i := by
  have hsum : P i j ≤ ∑ j', P i j' :=
    Finset.single_le_sum (fun j' _ ↦ h.plan_nonneg i j') (Finset.mem_univ j)
  linarith [h.row_eq i, h.sourceSlack_nonneg i]

/-- Every entry `P i j` of a slack-feasible transport plan is bounded above by `ν j`. -/
theorem IsICPOTSlackFeasible.entry_le_target {μ : ι → ℝ} {ν : κ → ℝ} {P : Matrix ι κ ℝ}
    {u : ι → ℝ} {v : κ → ℝ} (h : IsICPOTSlackFeasible μ ν P u v) (i : ι) (j : κ) :
    P i j ≤ ν j := by
  have hsum : P i j ≤ ∑ i', P i' j :=
    Finset.single_le_sum (fun i' _ ↦ h.plan_nonneg i' j) (Finset.mem_univ i)
  linarith [h.col_eq j, h.targetSlack_nonneg j]

/-- The zero transport plan with full unmatched slacks `(0, μ, ν)` is slack-feasible if and only if
both marginals `μ` and `ν` are pointwise nonnegative. -/
theorem isICPOTSlackFeasible_zero (μ : ι → ℝ) (ν : κ → ℝ) :
    IsICPOTSlackFeasible μ ν 0 μ ν ↔ (∀ i, 0 ≤ μ i) ∧ (∀ j, 0 ≤ ν j) := by
  simp [isICPOTSlackFeasible_iff]

/-- The IC-POT slack objective `⟨C, P⟩ + ⟨c_s, u⟩ + ⟨c_t, v⟩` (`\eqref{eq:apot-slack}`), pricing
pairwise transport via `C` and unmatched source and target mass via `c_s` and `c_t`. -/
def icpotSlackObj (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) : ℝ :=
  (∑ i, ∑ j, C i j * P i j) + (∑ i, c_s i * u i) + (∑ j, c_t j * v j)

theorem icpotSlackObj_def (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    icpotSlackObj C c_s c_t P u v =
      (∑ i, ∑ j, C i j * P i j) + (∑ i, c_s i * u i) + (∑ j, c_t j * v j) := by rfl

@[simp, grind =]
theorem icpotSlackObj_zero (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (u : ι → ℝ) (v : κ → ℝ) :
    icpotSlackObj C c_s c_t 0 u v = (∑ i, c_s i * u i) + (∑ j, c_t j * v j) := by
  simp [icpotSlackObj_def]

/-- Continuity of the uncurried IC-POT slack objective on `Matrix ι κ ℝ × (ι → ℝ) × (κ → ℝ)`. -/
theorem continuous_icpotSlackObj (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) :
    Continuous (fun q : Matrix ι κ ℝ × (ι → ℝ) × (κ → ℝ) ↦
      icpotSlackObj C c_s c_t q.1 q.2.1 q.2.2) := by
  have hfun : (fun q : Matrix ι κ ℝ × (ι → ℝ) × (κ → ℝ) ↦
      icpotSlackObj C c_s c_t q.1 q.2.1 q.2.2) =
      fun q ↦ (∑ i, ∑ j, C i j * q.1 i j) + (∑ i, c_s i * q.2.1 i) +
        (∑ j, c_t j * q.2.2 j) := by rfl
  rw [hfun]
  fun_prop

/-- A triplet `(P, u, v)` is primal optimal for the IC-POT slack formulation if it is
slack-feasible and achieves the minimum of `icpotSlackObj C c_s c_t` among all slack-feasible
triplets. -/
def IsICPOTSlackOptimal (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) : Prop :=
  IsICPOTSlackFeasible μ ν P u v ∧
    ∀ P' u' v', IsICPOTSlackFeasible μ ν P' u' v' →
      icpotSlackObj C c_s c_t P u v ≤ icpotSlackObj C c_s c_t P' u' v'

theorem isICPOTSlackOptimal_def (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    IsICPOTSlackOptimal C c_s c_t μ ν P u v =
      (IsICPOTSlackFeasible μ ν P u v ∧
        ∀ P' u' v', IsICPOTSlackFeasible μ ν P' u' v' →
          icpotSlackObj C c_s c_t P u v ≤ icpotSlackObj C c_s c_t P' u' v') := by rfl

@[simp, grind =]
theorem isICPOTSlackOptimal_iff (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    IsICPOTSlackOptimal C c_s c_t μ ν P u v ↔
      IsICPOTSlackFeasible μ ν P u v ∧
        ∀ P' u' v', IsICPOTSlackFeasible μ ν P' u' v' →
          icpotSlackObj C c_s c_t P u v ≤ icpotSlackObj C c_s c_t P' u' v' := Iff.rfl

/-- The optimal value of the IC-POT slack problem, defined as the infimum of
`icpotSlackObj C c_s c_t` over all slack-feasible triplets `(P, u, v)`. -/
noncomputable def icpotSlackOptValue (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) : ℝ :=
  sInf ((fun q : Matrix ι κ ℝ × (ι → ℝ) × (κ → ℝ) ↦
    icpotSlackObj C c_s c_t q.1 q.2.1 q.2.2) ''
      {q | IsICPOTSlackFeasible μ ν q.1 q.2.1 q.2.2})

theorem icpotSlackOptValue_def (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) :
    icpotSlackOptValue C c_s c_t μ ν =
      sInf ((fun q : Matrix ι κ ℝ × (ι → ℝ) × (κ → ℝ) ↦
        icpotSlackObj C c_s c_t q.1 q.2.1 q.2.2) ''
          {q | IsICPOTSlackFeasible μ ν q.1 q.2.1 q.2.2}) := by rfl

/-- At any optimal triplet `(P, u, v)` for the IC-POT slack formulation, the objective value equals
`icpotSlackOptValue C c_s c_t μ ν`. -/
theorem IsICPOTSlackOptimal.icpotSlackObj_eq_optValue {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ}
    {c_t ν : κ → ℝ} {P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (h : IsICPOTSlackOptimal C c_s c_t μ ν P u v) :
    icpotSlackObj C c_s c_t P u v = icpotSlackOptValue C c_s c_t μ ν := by
  symm
  rw [icpotSlackOptValue_def]
  rw [isICPOTSlackOptimal_iff] at h
  refine IsLeast.csInf_eq ⟨⟨(P, u, v), h.1, rfl⟩, ?_⟩
  rintro _ ⟨⟨P', u', v'⟩, hfeas, rfl⟩
  exact h.2 P' u' v' hfeas

/-! ### Generalized Lagrangian Sub-Coupling Formulation (Proposition 1) -/

/-- A matrix `P : Matrix ι κ ℝ` lies in the sub-coupling polytope `Γ_≤(μ, ν)` if all its entries
are nonnegative, its row sums are bounded by `μ`, and its column sums are bounded by `ν`
(Proposition 1). -/
def IsSubCouplingMatrix (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j ≤ μ i) ∧ (∀ j, ∑ i, P i j ≤ ν j)

theorem isSubCouplingMatrix_def (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) :
    IsSubCouplingMatrix μ ν P =
      ((∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j ≤ μ i) ∧ (∀ j, ∑ i, P i j ≤ ν j)) := by rfl

@[simp, grind =]
theorem isSubCouplingMatrix_iff (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) :
    IsSubCouplingMatrix μ ν P ↔
      (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j ≤ μ i) ∧ (∀ j, ∑ i, P i j ≤ ν j) := Iff.rfl

/-- The zero matrix is a sub-coupling of `μ` and `ν` if and only if `μ` and `ν` are nonnegative. -/
theorem isSubCouplingMatrix_zero_iff (μ : ι → ℝ) (ν : κ → ℝ) :
    IsSubCouplingMatrix μ ν 0 ↔ (∀ i, 0 ≤ μ i) ∧ (∀ j, 0 ≤ ν j) := by
  simp [isSubCouplingMatrix_iff]

/-- The sub-coupling polytope `Γ_≤(μ, ν) = {P | IsSubCouplingMatrix μ ν P}`. -/
def subCouplingPolytope (μ : ι → ℝ) (ν : κ → ℝ) : Set (Matrix ι κ ℝ) :=
  {P | IsSubCouplingMatrix μ ν P}

theorem subCouplingPolytope_def (μ : ι → ℝ) (ν : κ → ℝ) :
    subCouplingPolytope μ ν = {P | IsSubCouplingMatrix μ ν P} := by rfl

@[simp, grind =]
theorem mem_subCouplingPolytope_iff (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) :
    P ∈ subCouplingPolytope μ ν ↔ IsSubCouplingMatrix μ ν P := Iff.rfl

/-- The sub-coupling polytope `{P : Matrix ι κ ℝ | IsSubCouplingMatrix μ ν P}` is compact. -/
theorem isCompact_setOf_isSubCouplingMatrix (μ : ι → ℝ) (ν : κ → ℝ) :
    IsCompact {P : Matrix ι κ ℝ | IsSubCouplingMatrix μ ν P} := by
  have hnonneg : IsClosed {P : Matrix ι κ ℝ | ∀ i j, 0 ≤ P i j} := by
    have key : {P : Matrix ι κ ℝ | ∀ i j, 0 ≤ P i j} =
        ⋂ i : ι, ⋂ j : κ, {P : Matrix ι κ ℝ | 0 ≤ P i j} := by
      ext P
      simp only [Set.mem_iInter, Set.mem_ofPred]
    rw [key]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (by fun_prop)
  have hrows : IsClosed {P : Matrix ι κ ℝ | ∀ i : ι, (∑ j, P i j) ≤ μ i} := by
    have key : {P : Matrix ι κ ℝ | ∀ i : ι, (∑ j, P i j) ≤ μ i} =
        ⋂ i : ι, {P : Matrix ι κ ℝ | (∑ j, P i j) ≤ μ i} := by
      ext P
      simp only [Set.mem_iInter, Set.mem_ofPred]
    rw [key]
    exact isClosed_iInter fun i ↦
      isClosed_le (f := fun P : Matrix ι κ ℝ ↦ ∑ j, P i j) (g := fun _ ↦ μ i)
        (by fun_prop) continuous_const
  have hcols : IsClosed {P : Matrix ι κ ℝ | ∀ j : κ, (∑ i, P i j) ≤ ν j} := by
    have key : {P : Matrix ι κ ℝ | ∀ j : κ, (∑ i, P i j) ≤ ν j} =
        ⋂ j : κ, {P : Matrix ι κ ℝ | (∑ i, P i j) ≤ ν j} := by
      ext P
      simp only [Set.mem_iInter, Set.mem_ofPred]
    rw [key]
    exact isClosed_iInter fun j ↦
      isClosed_le (f := fun P : Matrix ι κ ℝ ↦ ∑ i, P i j) (g := fun _ ↦ ν j)
        (by fun_prop) continuous_const
  have hclosed : IsClosed {P : Matrix ι κ ℝ | IsSubCouplingMatrix μ ν P} := by
    have hEq : {P : Matrix ι κ ℝ | IsSubCouplingMatrix μ ν P} =
        {P : Matrix ι κ ℝ | ∀ i j, 0 ≤ P i j} ∩
          ({P : Matrix ι κ ℝ | ∀ i, ∑ j, P i j ≤ μ i} ∩
            {P : Matrix ι κ ℝ | ∀ j, ∑ i, P i j ≤ ν j}) := by
      ext P
      simp only [Set.mem_ofPred, Set.mem_inter_iff, isSubCouplingMatrix_iff]
    rw [hEq]
    exact hnonneg.inter (hrows.inter hcols)
  have hbox : IsCompact {P : Matrix ι κ ℝ | ∀ i j, P i j ∈ Set.Icc 0 (μ i)} :=
    isCompact_pi_infinite fun i ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc
  refine IsCompact.of_isClosed_subset hbox hclosed fun P hP i j ↦ ?_
  rw [Set.mem_ofPred, isSubCouplingMatrix_iff] at hP
  exact ⟨hP.1 i j,
    (Finset.single_le_sum (fun j' _ ↦ hP.1 i j') (Finset.mem_univ j)).trans (hP.2.1 i)⟩

/-- The sub-coupling polytope `{P : Matrix ι κ ℝ | IsSubCouplingMatrix μ ν P}` is convex. -/
theorem convex_setOf_isSubCouplingMatrix (μ : ι → ℝ) (ν : κ → ℝ) :
    Convex ℝ {P : Matrix ι κ ℝ | IsSubCouplingMatrix μ ν P} := by
  intro P hP Q hQ a b ha hb hab
  rw [Set.mem_ofPred, isSubCouplingMatrix_iff] at hP hQ ⊢
  obtain ⟨hP0, hPr, hPc⟩ := hP
  obtain ⟨hQ0, hQr, hQc⟩ := hQ
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hP0 i j)) (mul_nonneg hb (hQ0 i j))
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc a * (∑ j, P i j) + b * (∑ j, Q i j)
        ≤ a * μ i + b * μ i :=
          add_le_add (mul_le_mul_of_nonneg_left (hPr i) ha) (mul_le_mul_of_nonneg_left (hQr i) hb)
      _ = (a + b) * μ i := by ring
      _ = μ i := by rw [hab, one_mul]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc a * (∑ i, P i j) + b * (∑ i, Q i j)
        ≤ a * ν j + b * ν j :=
          add_le_add (mul_le_mul_of_nonneg_left (hPc j) ha) (mul_le_mul_of_nonneg_left (hQc j) hb)
      _ = (a + b) * ν j := by ring
      _ = ν j := by rw [hab, one_mul]

end BalancedAndSlack

section SourceSlack

variable {ι κ : Type*} [Fintype κ]

/-- The unmatched source slack vector `u = μ - P 1` associated to a transport plan `P`. -/
def sourceSlack (μ : ι → ℝ) (P : Matrix ι κ ℝ) (i : ι) : ℝ :=
  μ i - ∑ j, P i j

theorem sourceSlack_def (μ : ι → ℝ) (P : Matrix ι κ ℝ) :
    sourceSlack μ P = fun i ↦ μ i - ∑ j, P i j := by rfl

@[simp, grind =]
theorem sourceSlack_apply (μ : ι → ℝ) (P : Matrix ι κ ℝ) (i : ι) :
    sourceSlack μ P i = μ i - ∑ j, P i j := by rfl

end SourceSlack

section TargetSlack

variable {ι κ : Type*} [Fintype ι]

/-- The unmatched target slack vector `v = ν - Pᵀ 1` associated to a transport plan `P`. -/
def targetSlack (ν : κ → ℝ) (P : Matrix ι κ ℝ) (j : κ) : ℝ :=
  ν j - ∑ i, P i j

theorem targetSlack_def (ν : κ → ℝ) (P : Matrix ι κ ℝ) :
    targetSlack ν P = fun j ↦ ν j - ∑ i, P i j := by rfl

@[simp, grind =]
theorem targetSlack_apply (ν : κ → ℝ) (P : Matrix ι κ ℝ) (j : κ) :
    targetSlack ν P j = ν j - ∑ i, P i j := by rfl

end TargetSlack

section ReducedAndConstantRebate

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Proposition 1 (Feasible-Set Bijection)**: a triplet
`(P, u, v)` is feasible for the IC-POT slack problem if and only if `P` belongs to the sub-coupling
polytope `Γ_≤(μ, ν)` and `u = sourceSlack μ P`, `v = targetSlack ν P`. -/
theorem isICPOTSlackFeasible_iff_isSubCouplingMatrix (μ : ι → ℝ) (ν : κ → ℝ)
    (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    IsICPOTSlackFeasible μ ν P u v ↔
      IsSubCouplingMatrix μ ν P ∧ u = sourceSlack μ P ∧ v = targetSlack ν P := by
  rw [isICPOTSlackFeasible_iff, isSubCouplingMatrix_iff]
  constructor
  · rintro ⟨hrow, hcol, hP0, hu0, hv0⟩
    refine ⟨⟨hP0, fun i ↦ ?_, fun j ↦ ?_⟩, funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · linarith [hrow i, hu0 i]
    · linarith [hcol j, hv0 j]
    · simp only [sourceSlack_apply]
      linarith [hrow i]
    · simp only [targetSlack_apply]
      linarith [hcol j]
  · rintro ⟨⟨hP0, hPr, hPc⟩, rfl, rfl⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, hP0, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp [sourceSlack_apply]
    · simp [targetSlack_apply]
    · simp only [sourceSlack_apply, sub_nonneg]
      exact hPr i
    · simp only [targetSlack_apply, sub_nonneg]
      exact hPc j

/-- The reduced Lagrangian partial-transport objective
`∑ i, ∑ j, (C i j - c_s i - c_t j) * P i j` with separable pointwise rebates `c_s i + c_t j`
(Proposition 1). -/
def icpotReducedObj (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) (P : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j, (C i j - c_s i - c_t j) * P i j

theorem icpotReducedObj_def (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (P : Matrix ι κ ℝ) :
    icpotReducedObj C c_s c_t P = ∑ i, ∑ j, (C i j - c_s i - c_t j) * P i j := by rfl

@[simp, grind =]
theorem icpotReducedObj_zero (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) :
    icpotReducedObj C c_s c_t 0 = 0 := by
  simp [icpotReducedObj_def]

/-- Continuity of the reduced Lagrangian partial-transport objective `icpotReducedObj C c_s c_t`. -/
theorem continuous_icpotReducedObj (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ) :
    Continuous (icpotReducedObj C c_s c_t) := by
  have hfun : icpotReducedObj C c_s c_t =
      fun P : Matrix ι κ ℝ ↦ ∑ i, ∑ j, (C i j - c_s i - c_t j) * P i j := by rfl
  rw [hfun]
  fun_prop

/-- A sub-coupling matrix `P` is optimal for the reduced Lagrangian partial-transport problem if
`P ∈ Γ_≤(μ, ν)` and `P` minimizes `icpotReducedObj C c_s c_t` over `Γ_≤(μ, ν)`. -/
def IsICPOTReducedOptimal (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) : Prop :=
  IsSubCouplingMatrix μ ν P ∧
    ∀ P', IsSubCouplingMatrix μ ν P' →
      icpotReducedObj C c_s c_t P ≤ icpotReducedObj C c_s c_t P'

theorem isICPOTReducedOptimal_def (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) :
    IsICPOTReducedOptimal C c_s c_t μ ν P =
      (IsSubCouplingMatrix μ ν P ∧
        ∀ P', IsSubCouplingMatrix μ ν P' →
          icpotReducedObj C c_s c_t P ≤ icpotReducedObj C c_s c_t P') := by rfl

@[simp, grind =]
theorem isICPOTReducedOptimal_iff (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) :
    IsICPOTReducedOptimal C c_s c_t μ ν P ↔
      IsSubCouplingMatrix μ ν P ∧
        ∀ P', IsSubCouplingMatrix μ ν P' →
          icpotReducedObj C c_s c_t P ≤ icpotReducedObj C c_s c_t P' := Iff.rfl

/-- The optimal value of the reduced Lagrangian partial-transport problem over
`subCouplingPolytope μ ν`. -/
noncomputable def icpotReducedOptValue (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) : ℝ :=
  sInf (icpotReducedObj C c_s c_t '' subCouplingPolytope μ ν)

theorem icpotReducedOptValue_def (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) :
    icpotReducedOptValue C c_s c_t μ ν =
      sInf (icpotReducedObj C c_s c_t '' subCouplingPolytope μ ν) := by rfl

/-- At any optimal sub-coupling `P` for the reduced Lagrangian formulation, the reduced objective
equals `icpotReducedOptValue C c_s c_t μ ν`. -/
theorem IsICPOTReducedOptimal.icpotReducedObj_eq_optValue {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ}
    {c_t ν : κ → ℝ} {P : Matrix ι κ ℝ}
    (h : IsICPOTReducedOptimal C c_s c_t μ ν P) :
    icpotReducedObj C c_s c_t P = icpotReducedOptValue C c_s c_t μ ν := by
  symm
  rw [icpotReducedOptValue_def]
  rw [isICPOTReducedOptimal_iff] at h
  refine IsLeast.csInf_eq ⟨⟨P, (mem_subCouplingPolytope_iff μ ν P).mpr h.1, rfl⟩, ?_⟩
  rintro _ ⟨P', hP', rfl⟩
  exact h.2 P' ((mem_subCouplingPolytope_iff μ ν P').mp hP')

/-- **Proposition 1 (Objective Decomposition)**: for any
slack-feasible triplet `(P, u, v)`, the IC-POT slack objective equals the constant
`⟨c_s, μ⟩ + ⟨c_t, ν⟩` plus `icpotReducedObj C c_s c_t P` (Appendix C.1, lines 572–584). -/
theorem icpotSlackObj_eq_add_icpotReducedObj {μ : ι → ℝ} {ν : κ → ℝ} {P : Matrix ι κ ℝ}
    {u : ι → ℝ} {v : κ → ℝ} (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    (h : IsICPOTSlackFeasible μ ν P u v) :
    icpotSlackObj C c_s c_t P u v =
      (∑ i, c_s i * μ i) + (∑ j, c_t j * ν j) + icpotReducedObj C c_s c_t P := by
  obtain ⟨_, rfl, rfl⟩ := (isICPOTSlackFeasible_iff_isSubCouplingMatrix μ ν P u v).mp h
  simp only [icpotSlackObj_def, icpotReducedObj_def, sourceSlack_apply, targetSlack_apply,
    mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, sub_mul]
  have hcol_comm : (∑ j, ∑ i, c_t j * P i j) = ∑ i, ∑ j, c_t j * P i j := Finset.sum_comm
  linarith [hcol_comm]

/-- **Proposition 1 (Optimality Equivalence)**: a triplet
`(P, u, v)` is optimal for the IC-POT slack problem if and only if `(P, u, v)` is slack-feasible
and `P` is optimal for the reduced Lagrangian sub-coupling problem. -/
theorem isICPOTSlackOptimal_iff_isICPOTReducedOptimal (C : Matrix ι κ ℝ) (c_s : ι → ℝ)
    (c_t : κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    IsICPOTSlackOptimal C c_s c_t μ ν P u v ↔
      IsICPOTSlackFeasible μ ν P u v ∧ IsICPOTReducedOptimal C c_s c_t μ ν P := by
  rw [isICPOTSlackOptimal_iff, isICPOTReducedOptimal_iff]
  constructor
  · rintro ⟨hfeas, hmin⟩
    have hsub : IsSubCouplingMatrix μ ν P :=
      ((isICPOTSlackFeasible_iff_isSubCouplingMatrix μ ν P u v).mp hfeas).1
    refine ⟨hfeas, hsub, fun P' hP' ↦ ?_⟩
    have hfeas' : IsICPOTSlackFeasible μ ν P' (sourceSlack μ P') (targetSlack ν P') :=
      (isICPOTSlackFeasible_iff_isSubCouplingMatrix μ ν P' _ _).mpr ⟨hP', rfl, rfl⟩
    have hle := hmin P' (sourceSlack μ P') (targetSlack ν P') hfeas'
    rw [icpotSlackObj_eq_add_icpotReducedObj C c_s c_t hfeas,
      icpotSlackObj_eq_add_icpotReducedObj C c_s c_t hfeas'] at hle
    linarith
  · rintro ⟨hfeas, _, hmin⟩
    refine ⟨hfeas, fun P' u' v' hfeas' ↦ ?_⟩
    have hP' : IsSubCouplingMatrix μ ν P' :=
      ((isICPOTSlackFeasible_iff_isSubCouplingMatrix μ ν P' u' v').mp hfeas').1
    rw [icpotSlackObj_eq_add_icpotReducedObj C c_s c_t hfeas,
      icpotSlackObj_eq_add_icpotReducedObj C c_s c_t hfeas']
    linarith [hmin P' hP']

/-- A transport plan `P` is optimal for the reduced Lagrangian sub-coupling problem if and only if
`(P, sourceSlack μ P, targetSlack ν P)` is optimal for the IC-POT slack problem. -/
theorem isICPOTReducedOptimal_iff_isICPOTSlackOptimal (C : Matrix ι κ ℝ) (c_s : ι → ℝ)
    (c_t : κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (P : Matrix ι κ ℝ) :
    IsICPOTReducedOptimal C c_s c_t μ ν P ↔
      IsICPOTSlackOptimal C c_s c_t μ ν P (sourceSlack μ P) (targetSlack ν P) := by
  rw [isICPOTSlackOptimal_iff_isICPOTReducedOptimal,
    isICPOTSlackFeasible_iff_isSubCouplingMatrix]
  exact ⟨fun h ↦ ⟨⟨((isICPOTReducedOptimal_iff _ _ _ _ _ _).mp h).1, rfl, rfl⟩, h⟩,
    fun h ↦ h.2⟩

/-- For nonnegative marginals `μ` and `ν`, the reduced Lagrangian sub-coupling problem attains a
minimum on `Γ_≤(μ, ν)`. -/
theorem exists_isICPOTReducedOptimal (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) :
    ∃ P, IsICPOTReducedOptimal C c_s c_t μ ν P := by
  have hne : ({P : Matrix ι κ ℝ | IsSubCouplingMatrix μ ν P}).Nonempty :=
    ⟨0, (isSubCouplingMatrix_zero_iff μ ν).mpr ⟨hμ, hν⟩⟩
  obtain ⟨P, hP, hmin⟩ :=
    (isCompact_setOf_isSubCouplingMatrix μ ν).exists_isMinOn hne
      (continuous_icpotReducedObj C c_s c_t).continuousOn
  exact ⟨P, (isICPOTReducedOptimal_iff C c_s c_t μ ν P).mpr
    ⟨hP, fun P' hP' ↦ isMinOn_iff.mp hmin P' hP'⟩⟩

/-- For nonnegative marginals `μ` and `ν`, the IC-POT slack problem attains a minimum at a
slack-feasible triplet `(P, u, v)`. -/
theorem exists_isICPOTSlackOptimal (C : Matrix ι κ ℝ) (c_s : ι → ℝ) (c_t : κ → ℝ)
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) :
    ∃ P u v, IsICPOTSlackOptimal C c_s c_t μ ν P u v := by
  obtain ⟨P, hP⟩ := exists_isICPOTReducedOptimal C c_s c_t hμ hν
  exact ⟨P, sourceSlack μ P, targetSlack ν P,
    (isICPOTReducedOptimal_iff_isICPOTSlackOptimal C c_s c_t μ ν P).mp hP⟩

/-- For nonnegative marginals `μ` and `ν`, a real number `z` is a lower bound for
`icpotSlackOptValue C c_s c_t μ ν` if and only if `z ≤ icpotSlackObj C c_s c_t P u v` for all
slack-feasible triplets `(P, u, v)`. -/
theorem le_icpotSlackOptValue_iff {C : Matrix ι κ ℝ} {c_s μ : ι → ℝ} {c_t ν : κ → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (z : ℝ) :
    z ≤ icpotSlackOptValue C c_s c_t μ ν ↔
      ∀ P u v, IsICPOTSlackFeasible μ ν P u v → z ≤ icpotSlackObj C c_s c_t P u v := by
  obtain ⟨P, u, v, hopt⟩ := exists_isICPOTSlackOptimal C c_s c_t hμ hν
  rw [← hopt.icpotSlackObj_eq_optValue]
  rw [isICPOTSlackOptimal_iff] at hopt
  exact ⟨fun hz P' u' v' hfeas' ↦ hz.trans (hopt.2 P' u' v' hfeas'),
    fun h ↦ h P u v hopt.1⟩

/-- **Proposition 1 (Optimal Value Identity)**: for nonnegative
marginals `μ` and `ν`, the optimal value of the IC-POT slack formulation equals the constant
`(∑ i, c_s i * μ i) + (∑ j, c_t j * ν j)` plus the optimal value of the reduced Lagrangian
sub-coupling formulation. -/
theorem icpotSlackOptValue_eq_add_icpotReducedOptValue (C : Matrix ι κ ℝ) (c_s : ι → ℝ)
    (c_t : κ → ℝ) {μ : ι → ℝ} {ν : κ → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) :
    icpotSlackOptValue C c_s c_t μ ν =
      (∑ i, c_s i * μ i) + (∑ j, c_t j * ν j) + icpotReducedOptValue C c_s c_t μ ν := by
  obtain ⟨P, hP⟩ := exists_isICPOTReducedOptimal C c_s c_t hμ hν
  have hslack : IsICPOTSlackOptimal C c_s c_t μ ν P (sourceSlack μ P) (targetSlack ν P) :=
    (isICPOTReducedOptimal_iff_isICPOTSlackOptimal C c_s c_t μ ν P).mp hP
  rw [← hslack.icpotSlackObj_eq_optValue, ← hP.icpotReducedObj_eq_optValue]
  exact icpotSlackObj_eq_add_icpotReducedObj C c_s c_t
    ((isICPOTSlackOptimal_iff _ _ _ _ _ _ _ _).mp hslack).1

/-! ### Constant-Rebate Specialization (Proposition 2) -/

/-- The classical constant-rebate Lagrangian partial-transport objective
`⟨C, P⟩ - λ ∑ i, ∑ j, P i j`, rewarding each unit of transported mass by the uniform scalar `λ`
(Proposition 2, Appendix C.2). -/
def constantRebateObj (C : Matrix ι κ ℝ) (lam : ℝ) (P : Matrix ι κ ℝ) : ℝ :=
  (∑ i, ∑ j, C i j * P i j) - lam * (∑ i, ∑ j, P i j)

theorem constantRebateObj_def (C : Matrix ι κ ℝ) (lam : ℝ) (P : Matrix ι κ ℝ) :
    constantRebateObj C lam P = (∑ i, ∑ j, C i j * P i j) - lam * (∑ i, ∑ j, P i j) := by rfl

@[simp, grind =]
theorem constantRebateObj_zero (C : Matrix ι κ ℝ) (lam : ℝ) :
    constantRebateObj C lam 0 = 0 := by
  simp [constantRebateObj_def]

/-- **Proposition 2**: when the unmatched costs are
constant (`c_s i = α` and `c_t j = β`), the reduced IC-POT objective coincides with the
constant-rebate objective with uniform rebate `λ = α + β`. -/
theorem icpotReducedObj_const (C : Matrix ι κ ℝ) (α β : ℝ) (P : Matrix ι κ ℝ) :
    icpotReducedObj C (fun _ ↦ α) (fun _ ↦ β) P = constantRebateObj C (α + β) P := by
  simp only [icpotReducedObj_def, constantRebateObj_def, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- If `c_s i = α` for all `i` and `c_t j = β` for all `j`, then `icpotReducedObj C c_s c_t P`
reduces to `constantRebateObj C (α + β) P`. -/
theorem icpotReducedObj_eq_constantRebateObj_of_forall_eq (C : Matrix ι κ ℝ)
    {c_s : ι → ℝ} {c_t : κ → ℝ} {α β : ℝ} (hs : ∀ i, c_s i = α) (ht : ∀ j, c_t j = β)
    (P : Matrix ι κ ℝ) :
    icpotReducedObj C c_s c_t P = constantRebateObj C (α + β) P := by
  have hcs : c_s = fun _ ↦ α := funext hs
  have hct : c_t = fun _ ↦ β := funext ht
  rw [hcs, hct, icpotReducedObj_const]

/-- Optimality in the reduced IC-POT problem with constant unmatched costs `α` and `β` is
equivalent to minimizing `constantRebateObj C (α + β)` over the sub-coupling polytope
`Γ_≤(μ, ν)`. -/
theorem isICPOTReducedOptimal_const_iff (C : Matrix ι κ ℝ) (α β : ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (P : Matrix ι κ ℝ) :
    IsICPOTReducedOptimal C (fun _ ↦ α) (fun _ ↦ β) μ ν P ↔
      IsSubCouplingMatrix μ ν P ∧
        ∀ P', IsSubCouplingMatrix μ ν P' →
          constantRebateObj C (α + β) P ≤ constantRebateObj C (α + β) P' := by
  simp only [isICPOTReducedOptimal_iff, icpotReducedObj_const]

/-- **Proposition 2 (Pointwise Hypothesis Form)**:
if `c_s i = α` for all `i` and `c_t j = β` for all `j`, then optimality in the reduced IC-POT
problem is equivalent to minimizing `constantRebateObj C (α + β)` over `Γ_≤(μ, ν)`. -/
theorem isICPOTReducedOptimal_of_forall_eq_iff (C : Matrix ι κ ℝ) {c_s : ι → ℝ} {c_t : κ → ℝ}
    {α β : ℝ} (hs : ∀ i, c_s i = α) (ht : ∀ j, c_t j = β) (μ : ι → ℝ) (ν : κ → ℝ)
    (P : Matrix ι κ ℝ) :
    IsICPOTReducedOptimal C c_s c_t μ ν P ↔
      IsSubCouplingMatrix μ ν P ∧
        ∀ P', IsSubCouplingMatrix μ ν P' →
          constantRebateObj C (α + β) P ≤ constantRebateObj C (α + β) P' := by
  have hcs : c_s = fun _ ↦ α := funext hs
  have hct : c_t = fun _ ↦ β := funext ht
  rw [hcs, hct, isICPOTReducedOptimal_const_iff]

end ReducedAndConstantRebate

end Papers.arxiv_2605_20030
