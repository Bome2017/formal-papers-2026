module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Salazar, Abraham Duarte, Mauricio G.
   C. Resende, J. Manuel Colmenar, "Metaheuristic algorithms for the induced P-median problem
   with upgrades", arXiv:2602.16170v1, https://arxiv.org/abs/2602.16170v1, DOI:
   https://doi.org/10.1016/j.knosys.2026.115579. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.FractionalKnapsack
public import Papers.arxiv_2602_16170.Instance

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Induced *p*-Median Problem with Upgrades: Edge-Upgrading Subproblem and Solution Evaluation

This module formalizes Section 4.1 (`\label{sub:upgradingsubproblem}`, Eqs. (2)–(5),
Algorithms 1 and 2) of Sergio Salazar, Abraham Duarte, Mauricio G. C. Resende, and
J. Manuel Colmenar, *Metaheuristic algorithms for the induced $p$-median problem with upgrades*
(`IpMU.tex`, arXiv:2602.16170v1):

1. **Unique tie-broken median assignment and literal Algorithm 2 discrepancy**:
   deterministic median assignment `serveMedian` selecting a `C1`-closest median in `S` with
   `C2`-minimal tie-breaking, together with `literalAlgEvalAssign` modeling literal Step 5 of
   Algorithm 2 and `exists_fin3_algEvaluate_tie_violates_sum_one` showing that `C1`-ties
   violate Eq. (1.2).
2. **Customer sets, edge weights, and subordinated LP equivalence**:
   customer sets `servedClients` (`N(a)`, Eq. (3)), edge upgrade weights `edgeUpgradeWeight`
   (`\widetilde{\omega}(a)`, Eq. (4)), base service cost `baseServCost`, constraint count
   `subproblemConstraintCount` (`2|A| + 1`), subproblem objective equivalence
   `sum_upgradeSaving_eq_subproblemObj`, and exact reformulation identity
   `ipmuSolObjective_serveMedian_eq_sub` connecting Eqs. (2) and (5).
3. **Algorithm 1 (`relaxEdges`) and Algorithm 2 (`evalMedians`)**:
   canonical greedy budget allocation `relaxEdges` via `Optimization.greedyBudgetAlloc` along
   `Optimization.knapsackSortedList`, feasibility `relaxEdges_feasible`, exact greedy optimality
   `relaxEdges_optimal`, `BoxMinCost` duality `sum_mul_relaxEdges_eq_neg_boxMinCost`,
   solution evaluation `evalMedians` (`\mathcal{F}(S)`), subordinated optimality
   `evalMedians_le_serveMedian`, `evalMedians_eq_add_boxMinCost`, and nonnegativity
   `evalMedians_nonneg`.
4. **MINLP vs. two-phase reduction under `C1`-ties**:
   dominance `evalMedians_le_ipmuObjective_of_unique_c1` when every client has a unique
   `C1`-minimizer in `S`, dominance `evalMedians_le_ipmuObjective_of_budget_zero` when `B = 0`, and
   strict separation witness `exists_fin3_minlp_lt_evalMedians_of_c1_tie` when `B > 0` and `C1`
   ties.

## Main declarations

- `Papers.arxiv_2602_16170.exists_serveMedian`, `Papers.arxiv_2602_16170.serveMedian`,
  `Papers.arxiv_2602_16170.serveMedian_mem`, `Papers.arxiv_2602_16170.serveMedian_time_le`,
  `Papers.arxiv_2602_16170.serveMedian_cost_le`,
  `Papers.arxiv_2602_16170.serveMedian_eq_of_unique_time_min`,
  `Papers.arxiv_2602_16170.literalAlgEvalAssign`,
  `Papers.arxiv_2602_16170.exists_fin3_algEvaluate_tie_violates_sum_one`.
- `Papers.arxiv_2602_16170.servedClients`, `Papers.arxiv_2602_16170.edgeUpgradeWeight`,
  `Papers.arxiv_2602_16170.baseServCost`,
  `Papers.arxiv_2602_16170.sum_upgradeSaving_eq_subproblemObj`,
  `Papers.arxiv_2602_16170.ipmuSolObjective_serveMedian_eq_sub`,
  `Papers.arxiv_2602_16170.subproblemConstraintCount`.
- `Papers.arxiv_2602_16170.relaxEdges`, `Papers.arxiv_2602_16170.relaxEdges_nonneg`,
  `Papers.arxiv_2602_16170.relaxEdges_le_cap`, `Papers.arxiv_2602_16170.relaxEdges_sum_le`,
  `Papers.arxiv_2602_16170.relaxEdges_sum_eq_min`,
  `Papers.arxiv_2602_16170.relaxEdges_feasible`,
  `Papers.arxiv_2602_16170.relaxEdges_optimal`,
  `Papers.arxiv_2602_16170.sum_mul_relaxEdges_eq_neg_boxMinCost`.
- `Papers.arxiv_2602_16170.evalMedians`,
  `Papers.arxiv_2602_16170.evalMedians_eq_sub_relaxEdges`,
  `Papers.arxiv_2602_16170.evalMedians_le_serveMedian`,
  `Papers.arxiv_2602_16170.evalMedians_eq_add_boxMinCost`,
  `Papers.arxiv_2602_16170.evalMedians_nonneg`.
- `Papers.arxiv_2602_16170.evalMedians_le_ipmuObjective_of_unique_c1`,
  `Papers.arxiv_2602_16170.evalMedians_le_ipmuObjective_of_budget_zero`,
  `Papers.arxiv_2602_16170.exists_fin3_minlp_lt_evalMedians_of_c1_tie`.

## Source correspondence

- `IpMU.tex` (`\label{sec:problem}`, line 291;
  `\label{sub:upgradingsubproblem}`, lines 373–469):
  - Tie-broken median assignment (lines 291, 403): `serveMedian` and its specification lemmas.
  - Customer sets `N(a)` (Eq. (3), line 399), weights `\widetilde{\omega}(a)` (Eq. (4),
    line 408), subordinated LP equivalence (Eqs. (2) and (5), lines 382–422), and constraint
    count `2|A| + 1` (line 392): `servedClients`, `edgeUpgradeWeight`, `baseServCost`,
    `sum_upgradeSaving_eq_subproblemObj`, `ipmuSolObjective_serveMedian_eq_sub`,
    `subproblemConstraintCount`.
  - Algorithm 1 (`\mathtt{relaxEdges}`, lines 428–443): `relaxEdges`, `relaxEdges_feasible`,
    `relaxEdges_optimal`, `sum_mul_relaxEdges_eq_neg_boxMinCost`.
  - Algorithm 2 (`\mathcal{F}(S)`, lines 450–466): `evalMedians`, `evalMedians_le_serveMedian`,
    `evalMedians_eq_add_boxMinCost`, `evalMedians_nonneg`.
  - Two-phase vs. MINLP comparison (lines 291, 317–329, 468):
    `evalMedians_le_ipmuObjective_of_unique_c1`, `evalMedians_le_ipmuObjective_of_budget_zero`,
    `exists_fin3_minlp_lt_evalMedians_of_c1_tie`.

## Formalization notes

- **Algorithm 2 tie-breaking (`IpMU.tex:458`)**: Step 5 of Algorithm 2 sets `x_{ij} \leftarrow 1`
  for all `i` with `C^1_{i,j} \le C^1_{i,k}` for all `k \in S` without resolving ties. When two
  distinct medians in `S` achieve the same minimum `C^1` value at client `i`, this assigns `i` to
  multiple medians, violating Eq. (1.2) (`\sum_j x_{ij} = 1`) and bypassing the `C^2` tie-breaker
  of lines 291 and 403 (`exists_fin3_algEvaluate_tie_violates_sum_one`). `serveMedian` implements
  the deterministic `C^2` tie-breaker.
- **Two-phase decoupling under `C^1`-ties (`IpMU.tex:291, 317–329, 468`)**: Line 468 claims that
  fixing the edge-upgrading subproblem reduces IpMU to searching over median subsets `S`. When
  `B > 0` and medians in `S` tie in `C^1` at a client `i`, Eq. (1.4) of the MINLP allows assigning
  `i` to a median with larger pre-upgrade cost `C^2` whose path has larger upgrade capacity,
  strictly undercutting `evalMedians` (`exists_fin3_minlp_lt_evalMedians_of_c1_tie`). Two-phase
  evaluation lower-bounds every repaired MILP feasible solution whenever every client has a unique
  `C^1`-minimizer in `S` (`evalMedians_le_ipmuObjective_of_unique_c1`) or when `B = 0`
  (`evalMedians_le_ipmuObjective_of_budget_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2602_16170

open PaperLib

/-! ### Unique tie-broken median assignment and literal Algorithm 2 discrepancy -/

section MedianAssignment

/-- Existence of a median `j ∈ S` minimizing `C1 i j` and, among all `C1`-minimizers in `S`,
minimizing `C2 i j`. -/
theorem exists_serveMedian {V : Type*} (C1 C2 : V → V → ℝ) {S : Finset V} (hS : S.Nonempty)
    (i : V) :
    ∃ j ∈ S, (∀ s ∈ S, C1 i j ≤ C1 i s) ∧
      (∀ s ∈ S, C1 i s = C1 i j → C2 i j ≤ C2 i s) := by
  classical
  obtain ⟨j₀, hj₀, hj₀_min⟩ := Finset.exists_min_image S (C1 i) hS
  let cands : Finset V := S.filter fun j ↦ C1 i j = C1 i j₀
  have hcands : cands.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, rfl⟩⟩
  obtain ⟨j, hj_cands, hj_min⟩ := Finset.exists_min_image cands (C2 i) hcands
  obtain ⟨hjS, hj_time⟩ := Finset.mem_filter.mp hj_cands
  refine ⟨j, hjS, fun s hs ↦ ?_, fun s hs hseq ↦ ?_⟩
  · rw [hj_time]
    exact hj₀_min s hs
  · exact hj_min s (Finset.mem_filter.mpr ⟨hs, hseq.trans hj_time⟩)

/-- Deterministic tie-broken median assignment: when `S` is nonempty, selects a median `j ∈ S`
minimizing traversal time `C1 i j` and breaking `C1`-ties by minimizing secondary cost `C2 i j`;
when `S = ∅`, returns `i`. -/
noncomputable def serveMedian {V : Type*} (C1 C2 : V → V → ℝ) (S : Finset V) (i : V) : V :=
  if hS : S.Nonempty then Classical.choose (exists_serveMedian C1 C2 hS i) else i

/-- Definitional unfolding of `Papers.arxiv_2602_16170.serveMedian`. -/
lemma serveMedian_def {V : Type*} (C1 C2 : V → V → ℝ) (S : Finset V) (i : V) :
    serveMedian C1 C2 S i =
      if hS : S.Nonempty then Classical.choose (exists_serveMedian C1 C2 hS i) else i := rfl

/-- On the empty median set, `serveMedian` defaults to `i`. -/
@[simp, grind =]
theorem serveMedian_empty {V : Type*} (C1 C2 : V → V → ℝ) (i : V) :
    serveMedian C1 C2 ∅ i = i := by
  simp [serveMedian_def]

/-- Unfolding `serveMedian` on a nonempty median set `S`. -/
theorem serveMedian_of_nonempty {V : Type*} (C1 C2 : V → V → ℝ) {S : Finset V}
    (hS : S.Nonempty) (i : V) :
    serveMedian C1 C2 S i = Classical.choose (exists_serveMedian C1 C2 hS i) := by
  simp [serveMedian_def, hS]

/-- Whenever `S` is nonempty, `serveMedian C1 C2 S i` belongs to `S`. -/
theorem serveMedian_mem {V : Type*} {C1 C2 : V → V → ℝ} {S : Finset V} (hS : S.Nonempty)
    (i : V) : serveMedian C1 C2 S i ∈ S := by
  rw [serveMedian_of_nonempty C1 C2 hS i]
  exact (Classical.choose_spec (exists_serveMedian C1 C2 hS i)).1

/-- On a singleton median set `{j}`, `serveMedian` returns `j`. -/
@[simp, grind =]
theorem serveMedian_singleton {V : Type*} (C1 C2 : V → V → ℝ) (j i : V) :
    serveMedian C1 C2 {j} i = j :=
  Finset.mem_singleton.mp (serveMedian_mem (Finset.singleton_nonempty j) i)

/-- `serveMedian C1 C2 S i` minimizes `C1 i s` over all `s ∈ S`. -/
theorem serveMedian_time_le {V : Type*} {C1 C2 : V → V → ℝ} {S : Finset V} (hS : S.Nonempty)
    (i : V) {s : V} (hs : s ∈ S) : C1 i (serveMedian C1 C2 S i) ≤ C1 i s := by
  rw [serveMedian_of_nonempty C1 C2 hS i]
  exact (Classical.choose_spec (exists_serveMedian C1 C2 hS i)).2.1 s hs

/-- Among all medians `s ∈ S` attaining the minimum `C1` value at client `i`,
`serveMedian C1 C2 S i` minimizes `C2 i s`. -/
theorem serveMedian_cost_le {V : Type*} {C1 C2 : V → V → ℝ} {S : Finset V} (hS : S.Nonempty)
    (i : V) {s : V} (hs : s ∈ S) (hseq : C1 i s = C1 i (serveMedian C1 C2 S i)) :
    C2 i (serveMedian C1 C2 S i) ≤ C2 i s := by
  rw [serveMedian_of_nonempty C1 C2 hS i] at hseq ⊢
  exact (Classical.choose_spec (exists_serveMedian C1 C2 hS i)).2.2 s hs hseq

/-- If `j ∈ S` is the unique lexicographic minimizer of `(C1 i, C2 i)` in `S`, then
`serveMedian C1 C2 S i = j`. -/
theorem serveMedian_eq_of_unique_lex_min {V : Type*} (C1 C2 : V → V → ℝ) {S : Finset V}
    {i j : V} (hj : j ∈ S)
    (huniq : ∀ s ∈ S, s ≠ j → C1 i j < C1 i s ∨ (C1 i s = C1 i j ∧ C2 i j < C2 i s)) :
    serveMedian C1 C2 S i = j := by
  have hS : S.Nonempty := ⟨j, hj⟩
  by_contra hne
  have hm := serveMedian_mem (C1 := C1) (C2 := C2) hS i
  have htime := serveMedian_time_le (C1 := C1) (C2 := C2) hS i hj
  rcases huniq (serveMedian C1 C2 S i) hm hne with hlt | ⟨hteq, hclt⟩
  · exact absurd hlt (not_lt.mpr htime)
  · have hcost := serveMedian_cost_le (C1 := C1) (C2 := C2) hS i hj hteq.symm
    exact absurd hclt (not_lt.mpr hcost)

/-- If `j ∈ S` is the unique `C1`-minimizer at client `i` in `S`, then
`serveMedian C1 C2 S i = j`. -/
theorem serveMedian_eq_of_unique_time_min {V : Type*} (C1 C2 : V → V → ℝ) {S : Finset V}
    {i j : V} (hj : j ∈ S) (huniq : ∀ s ∈ S, s ≠ j → C1 i j < C1 i s) :
    serveMedian C1 C2 S i = j :=
  serveMedian_eq_of_unique_lex_min C1 C2 hj fun s hs hne ↦ Or.inl (huniq s hs hne)

/-- Literal assignment matrix produced by Step 5 of Algorithm 2: sets entry `(i, j)` to `1`
whenever `j ∈ S` and `C1 i j ≤ C1 i k` for every `k ∈ S`, without breaking `C1`-ties. -/
noncomputable def literalAlgEvalAssign {V : Type*} (C1 : V → V → ℝ) (S : Finset V)
    (i j : V) : ℝ := by
  classical exact if j ∈ S ∧ ∀ k ∈ S, C1 i j ≤ C1 i k then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2602_16170.literalAlgEvalAssign`. -/
lemma literalAlgEvalAssign_def {V : Type*} (C1 : V → V → ℝ) (S : Finset V) (i j : V) :
    literalAlgEvalAssign C1 S i j =
      (by classical exact if j ∈ S ∧ ∀ k ∈ S, C1 i j ≤ C1 i k then 1 else 0) := rfl

/-- Characterization of when `literalAlgEvalAssign C1 S i j` equals `1`. -/
@[simp, grind =]
theorem literalAlgEvalAssign_eq_one_iff {V : Type*} {C1 : V → V → ℝ} {S : Finset V} {i j : V} :
    literalAlgEvalAssign C1 S i j = 1 ↔ j ∈ S ∧ ∀ k ∈ S, C1 i j ≤ C1 i k := by
  classical
  rw [literalAlgEvalAssign_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ by norm_num at h0, fun h' ↦ absurd h' h⟩

/-- Characterization of when `literalAlgEvalAssign C1 S i j` equals `0`. -/
@[simp, grind =]
theorem literalAlgEvalAssign_eq_zero_iff {V : Type*} {C1 : V → V → ℝ} {S : Finset V} {i j : V} :
    literalAlgEvalAssign C1 S i j = 0 ↔ ¬ (j ∈ S ∧ ∀ k ∈ S, C1 i j ≤ C1 i k) := by
  classical
  rw [literalAlgEvalAssign_def]
  split_ifs with h
  · exact ⟨fun h0 ↦ by norm_num at h0, fun h' ↦ absurd h h'⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

end MedianAssignment

/-! ### Customer sets, edge upgrade weights, and subordinated LP equivalence -/

section SubordinatedModel

/-- The customer set `N(a)` (Eq. (3)) of all clients `i : V` whose tie-broken shortest-time
path from `serveMedian C1 C2 S i` traverses directed arc `a`. -/
noncomputable def servedClients {V : Type*} [Fintype V] [Quiver V]
    (C1 C2 : V → V → ℝ) (FP : V → V → Finset (Arc V)) (S : Finset V) (a : Arc V) :
    Finset V := by
  classical exact Finset.univ.filter fun i ↦ a ∈ FP i (serveMedian C1 C2 S i)

/-- Definitional unfolding of `Papers.arxiv_2602_16170.servedClients`. -/
lemma servedClients_def {V : Type*} [Fintype V] [Quiver V]
    (C1 C2 : V → V → ℝ) (FP : V → V → Finset (Arc V)) (S : Finset V) (a : Arc V) :
    servedClients C1 C2 FP S a =
      (by classical exact Finset.univ.filter fun i ↦ a ∈ FP i (serveMedian C1 C2 S i)) := rfl

/-- Membership characterization for `Papers.arxiv_2602_16170.servedClients`. -/
@[simp, grind =]
theorem mem_servedClients_iff {V : Type*} [Fintype V] [Quiver V]
    {C1 C2 : V → V → ℝ} {FP : V → V → Finset (Arc V)} {S : Finset V} {a : Arc V} {i : V} :
    i ∈ servedClients C1 C2 FP S a ↔ a ∈ FP i (serveMedian C1 C2 S i) := by
  classical rw [servedClients_def]; simp

/-- Total client demand `\widetilde{\omega}(a)` (Eq. (4)) traversing arc `a` under the
tie-broken assignment `serveMedian C1 C2 S`. -/
noncomputable def edgeUpgradeWeight {V : Type*} [Fintype V] [Quiver V] (ω : V → ℝ)
    (C1 C2 : V → V → ℝ) (FP : V → V → Finset (Arc V)) (S : Finset V) (a : Arc V) : ℝ :=
  ∑ i ∈ servedClients C1 C2 FP S a, ω i

/-- Definitional unfolding of `Papers.arxiv_2602_16170.edgeUpgradeWeight`. -/
lemma edgeUpgradeWeight_def {V : Type*} [Fintype V] [Quiver V] (ω : V → ℝ)
    (C1 C2 : V → V → ℝ) (FP : V → V → Finset (Arc V)) (S : Finset V) (a : Arc V) :
    edgeUpgradeWeight ω C1 C2 FP S a = ∑ i ∈ servedClients C1 C2 FP S a, ω i := rfl

/-- Nonnegativity of `edgeUpgradeWeight` whenever all client demands `ω i` are nonnegative. -/
theorem edgeUpgradeWeight_nonneg {V : Type*} [Fintype V] [Quiver V] {ω : V → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (C1 C2 : V → V → ℝ) (FP : V → V → Finset (Arc V))
    (S : Finset V) (a : Arc V) : 0 ≤ edgeUpgradeWeight ω C1 C2 FP S a :=
  Finset.sum_nonneg fun i _ ↦ hω i

/-- Total un-upgraded demand-weighted transport cost under `serveMedian C1 C2 S`. -/
noncomputable def baseServCost {V : Type*} [Fintype V] (ω : V → ℝ) (C1 C2 : V → V → ℝ)
    (S : Finset V) : ℝ :=
  ∑ i : V, ω i * C2 i (serveMedian C1 C2 S i)

/-- Definitional unfolding of `Papers.arxiv_2602_16170.baseServCost`. -/
lemma baseServCost_def {V : Type*} [Fintype V] (ω : V → ℝ) (C1 C2 : V → V → ℝ)
    (S : Finset V) :
    baseServCost ω C1 C2 S = ∑ i : V, ω i * C2 i (serveMedian C1 C2 S i) := rfl

/-- **Subproblem objective reformulation (Eqs. (2) and (5))**: the client-indexed upgrade saving
objective `∑ i, ∑ a ∈ FP i (serveMedian C1 C2 S i), ω i * b a` of Eq. (2) equals the arc-indexed
objective `∑ a, edgeUpgradeWeight ω C1 C2 FP S a * b a` of Eq. (5). -/
theorem sum_upgradeSaving_eq_subproblemObj {V : Type*} [Fintype V] [Quiver V]
    [∀ a b : V, Fintype (a ⟶ b)] (ω : V → ℝ) (C1 C2 : V → V → ℝ)
    (FP : V → V → Finset (Arc V)) (S : Finset V) (b : Arc V → ℝ) :
    (∑ i : V, ∑ a ∈ FP i (serveMedian C1 C2 S i), ω i * b a) =
      ∑ a : Arc V, edgeUpgradeWeight ω C1 C2 FP S a * b a := by
  classical
  calc (∑ i : V, ∑ a ∈ FP i (serveMedian C1 C2 S i), ω i * b a)
      = ∑ i : V, ∑ a : Arc V, if a ∈ FP i (serveMedian C1 C2 S i) then ω i * b a else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        symm
        rw [Finset.sum_ite_mem Finset.univ (FP i (serveMedian C1 C2 S i)), Finset.univ_inter]
    _ = ∑ a : Arc V, ∑ i : V, if a ∈ FP i (serveMedian C1 C2 S i) then ω i * b a else 0 :=
        Finset.sum_comm
    _ = ∑ a : Arc V, ∑ i ∈ servedClients C1 C2 FP S a, ω i * b a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [← mem_servedClients_iff]
        rw [Finset.sum_ite_mem Finset.univ (servedClients C1 C2 FP S a), Finset.univ_inter]
    _ = ∑ a : Arc V, edgeUpgradeWeight ω C1 C2 FP S a * b a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [edgeUpgradeWeight_def, Finset.sum_mul]

/-- **Subordinated reformulation identity (Eqs. (2) and (5))**: evaluating `ipmuSolObjective` at
`serveMedian C1 C2 S` and upgrade vector `b` equals the constant `baseServCost` minus the linear
upgrade saving `∑ a, edgeUpgradeWeight ω C1 C2 FP S a * b a`. -/
theorem ipmuSolObjective_serveMedian_eq_sub {V : Type*} [Fintype V] [Quiver V]
    [∀ a b : V, Fintype (a ⟶ b)] (ω : V → ℝ) (C1 C2 : V → V → ℝ)
    (FP : V → V → Finset (Arc V)) (S : Finset V) (b : Arc V → ℝ) :
    ipmuSolObjective ω C2 FP (serveMedian C1 C2 S) b =
      baseServCost ω C1 C2 S - ∑ a : Arc V, edgeUpgradeWeight ω C1 C2 FP S a * b a := by
  rw [← sum_upgradeSaving_eq_subproblemObj ω C1 C2 FP S b,
    ipmuSolObjective_def, baseServCost_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_sub, Finset.mul_sum]

/-- Number of scalar constraints `2|A| + 1` in the subordinated edge-upgrading LP
(Eqs. (2.1)–(2.3) and (5.1)–(5.3)). -/
def subproblemConstraintCount (V : Type*) [Fintype V] [Quiver V]
    [∀ a b : V, Fintype (a ⟶ b)] : ℕ :=
  2 * Fintype.card (Arc V) + 1

/-- Definitional unfolding of `Papers.arxiv_2602_16170.subproblemConstraintCount`. -/
lemma subproblemConstraintCount_def (V : Type*) [Fintype V] [Quiver V]
    [∀ a b : V, Fintype (a ⟶ b)] :
    subproblemConstraintCount V = 2 * Fintype.card (Arc V) + 1 := rfl

end SubordinatedModel

/-! ### Algorithm 1 (`relaxEdges`) and Algorithm 2 (`evalMedians`) -/

section Algorithms

section RelaxEdges

/-- **Algorithm 1 (`\mathtt{relaxEdges}`)**: greedy budget allocation along the arc list sorted in
nonincreasing order of edge upgrade weights `wTilde`, assigning `min B' (u a)` at each step. -/
noncomputable def relaxEdges (V : Type*) [Fintype V] [Quiver V] [∀ a b : V, Fintype (a ⟶ b)]
    (B : ℝ) (u : Arc V → ℝ) (wTilde : Arc V → ℝ) : Arc V → ℝ :=
  Optimization.greedyBudgetAlloc (fun _ ↦ 1) u B
    (Optimization.knapsackSortedList Finset.univ wTilde (fun _ ↦ 1))

variable {V : Type*} [Fintype V] [Quiver V] [∀ a b : V, Fintype (a ⟶ b)]

/-- Definitional unfolding of `Papers.arxiv_2602_16170.relaxEdges`. -/
lemma relaxEdges_def (B : ℝ) (u : Arc V → ℝ) (wTilde : Arc V → ℝ) :
    relaxEdges V B u wTilde =
      Optimization.greedyBudgetAlloc (fun _ ↦ 1) u B
        (Optimization.knapsackSortedList Finset.univ wTilde (fun _ ↦ 1)) := rfl

/-- Nonnegativity of `relaxEdges` under nonnegative capacities `u` and budget `B`. -/
theorem relaxEdges_nonneg {B : ℝ} {u : Arc V → ℝ} (hu : ∀ a, 0 ≤ u a) (hB : 0 ≤ B)
    (wTilde : Arc V → ℝ) (a : Arc V) : 0 ≤ relaxEdges V B u wTilde a := by
  rw [relaxEdges_def]
  exact Optimization.greedyBudgetAlloc_nonneg (fun _ _ ↦ zero_le_one) (fun x _ ↦ hu x) hB a

/-- Capacity upper bound `relaxEdges V B u wTilde a ≤ u a` for every arc `a`. -/
theorem relaxEdges_le_cap (B : ℝ) (u wTilde : Arc V → ℝ) (a : Arc V) :
    relaxEdges V B u wTilde a ≤ u a := by
  rw [relaxEdges_def]
  exact Optimization.greedyBudgetAlloc_le_cap
    (Optimization.mem_knapsackSortedList.mpr (Finset.mem_univ a))

/-- Exact total upgrade consumed by `relaxEdges`: equals `min B (∑ a, u a)`. -/
theorem relaxEdges_sum_eq_min {B : ℝ} {u : Arc V → ℝ} (hu : ∀ a, 0 ≤ u a) (hB : 0 ≤ B)
    (wTilde : Arc V → ℝ) :
    ∑ a : Arc V, relaxEdges V B u wTilde a = min B (∑ a : Arc V, u a) := by
  rw [relaxEdges_def]
  simpa only [one_mul] using Optimization.greedyBudgetAlloc_sum_eq_min
    (Optimization.knapsackSortedList_nodup Finset.univ wTilde (fun _ ↦ 1))
    (fun _ ↦ Optimization.mem_knapsackSortedList)
    (fun _ _ ↦ zero_lt_one) (fun a _ ↦ hu a) hB

/-- Budget feasibility of `relaxEdges`: `∑ a, relaxEdges V B u wTilde a ≤ B`. -/
theorem relaxEdges_sum_le {B : ℝ} {u : Arc V → ℝ} (hu : ∀ a, 0 ≤ u a) (hB : 0 ≤ B)
    (wTilde : Arc V → ℝ) : ∑ a : Arc V, relaxEdges V B u wTilde a ≤ B :=
  (relaxEdges_sum_eq_min hu hB wTilde).le.trans (min_le_left _ _)

/-- Bounded fractional knapsack feasibility of `relaxEdges` for Eqs. (5.1)–(5.3). -/
theorem relaxEdges_feasible {B : ℝ} {u : Arc V → ℝ} (hu : ∀ a, 0 ≤ u a) (hB : 0 ≤ B)
    (wTilde : Arc V → ℝ) :
    Optimization.IsFracKnapsackFeasible Finset.univ (fun _ ↦ 1) u B (relaxEdges V B u wTilde) := by
  rw [relaxEdges_def]
  exact Optimization.greedyBudgetAlloc_unit_feasible
    (Optimization.knapsackSortedList_nodup Finset.univ wTilde (fun _ ↦ 1))
    (fun _ ↦ Optimization.mem_knapsackSortedList) (fun a _ ↦ hu a) hB

/-- **Exact greedy optimality of `relaxEdges`**: whenever `wTilde ≥ 0`, `u ≥ 0`, and `B ≥ 0`,
`relaxEdges V B u wTilde` maximizes `∑ a, wTilde a * b' a` over all vectors `b'` satisfying
Eqs. (5.1)–(5.3). -/
theorem relaxEdges_optimal {B : ℝ} {u wTilde b' : Arc V → ℝ}
    (hw : ∀ a, 0 ≤ wTilde a) (hu : ∀ a, 0 ≤ u a) (hB : 0 ≤ B)
    (hb'_box : ∀ a, 0 ≤ b' a ∧ b' a ≤ u a) (hb'_sum : ∑ a : Arc V, b' a ≤ B) :
    ∑ a : Arc V, wTilde a * b' a ≤ ∑ a : Arc V, wTilde a * relaxEdges V B u wTilde a := by
  have hsort : (Optimization.knapsackSortedList Finset.univ wTilde (fun _ ↦ 1)).Pairwise
      (fun a b ↦ wTilde b ≤ wTilde a) := by
    simpa only [div_one] using Optimization.pairwise_knapsackSortedList Finset.univ wTilde
      (fun _ ↦ 1)
  have hfeas : Optimization.IsFracKnapsackFeasible Finset.univ (fun _ ↦ 1) u B b' :=
    (Optimization.isFracKnapsackFeasible_unit_iff Finset.univ u B b').mpr
      ⟨fun a _ ↦ hb'_box a, hb'_sum⟩
  rw [relaxEdges_def]
  exact Optimization.sum_mul_le_greedyBudgetAlloc
    (Optimization.knapsackSortedList_nodup Finset.univ wTilde (fun _ ↦ 1))
    (fun _ ↦ Optimization.mem_knapsackSortedList)
    (fun a _ ↦ hw a) (fun a _ ↦ hu a) hB hsort hfeas

/-- Duality identity connecting `relaxEdges` to `- boxMinCost`. -/
theorem sum_mul_relaxEdges_eq_neg_boxMinCost {B : ℝ} {u wTilde : Arc V → ℝ}
    (hw : ∀ a, 0 ≤ wTilde a) (hu : ∀ a, 0 ≤ u a) (hB : 0 ≤ B) :
    ∑ a : Arc V, wTilde a * relaxEdges V B u wTilde a =
      - Optimization.boxMinCost Finset.univ (fun a ↦ -wTilde a) u
        (min B (∑ a : Arc V, u a)) := by
  have hsort : (Optimization.knapsackSortedList Finset.univ wTilde (fun _ ↦ 1)).Pairwise
      (fun a b ↦ wTilde b ≤ wTilde a) := by
    simpa only [div_one] using Optimization.pairwise_knapsackSortedList Finset.univ wTilde
      (fun _ ↦ 1)
  rw [relaxEdges_def]
  exact Optimization.sum_mul_greedyBudgetAlloc_eq_neg_boxMinCost
    (Optimization.knapsackSortedList_nodup Finset.univ wTilde (fun _ ↦ 1))
    (fun _ ↦ Optimization.mem_knapsackSortedList)
    (fun a _ ↦ hw a) (fun a _ ↦ hu a) hB hsort

end RelaxEdges

section EvalMedians

variable {V : Type*} [Fintype V] [Quiver V] [∀ a b : V, Fintype (a ⟶ b)]

/-- **Algorithm 2 (`\mathcal{F}(S)`)**: evaluates a candidate median set `S` by assigning each
client via tie-broken `serveMedian C1 C2 S` and solving the edge-upgrading subproblem via
`relaxEdges` (returning `0` on the empty set `S = ∅`). -/
noncomputable def evalMedians (ω : V → ℝ) (B : ℝ) (u : Arc V → ℝ) (C1 C2 : V → V → ℝ)
    (FP : V → V → Finset (Arc V)) (S : Finset V) : ℝ :=
  if S.Nonempty then
    ipmuSolObjective ω C2 FP (serveMedian C1 C2 S)
      (relaxEdges V B u (edgeUpgradeWeight ω C1 C2 FP S))
  else 0

/-- Definitional unfolding of `Papers.arxiv_2602_16170.evalMedians`. -/
lemma evalMedians_def (ω : V → ℝ) (B : ℝ) (u : Arc V → ℝ) (C1 C2 : V → V → ℝ)
    (FP : V → V → Finset (Arc V)) (S : Finset V) :
    evalMedians ω B u C1 C2 FP S =
      if S.Nonempty then
        ipmuSolObjective ω C2 FP (serveMedian C1 C2 S)
          (relaxEdges V B u (edgeUpgradeWeight ω C1 C2 FP S))
      else 0 := rfl

/-- Evaluating the empty median set returns `0`. -/
@[simp, grind =]
theorem evalMedians_empty (ω : V → ℝ) (B : ℝ) (u : Arc V → ℝ) (C1 C2 : V → V → ℝ)
    (FP : V → V → Finset (Arc V)) : evalMedians ω B u C1 C2 FP ∅ = 0 := by
  simp [evalMedians_def]

/-- Evaluating a nonempty median set `S` unfolds to `ipmuSolObjective` at `serveMedian` and
`relaxEdges`. -/
@[simp]
theorem evalMedians_of_nonempty (ω : V → ℝ) (B : ℝ) (u : Arc V → ℝ) (C1 C2 : V → V → ℝ)
    (FP : V → V → Finset (Arc V)) {S : Finset V} (hS : S.Nonempty) :
    evalMedians ω B u C1 C2 FP S =
      ipmuSolObjective ω C2 FP (serveMedian C1 C2 S)
        (relaxEdges V B u (edgeUpgradeWeight ω C1 C2 FP S)) := by
  simp [evalMedians_def, hS]

/-- Subordinated difference formula for `evalMedians` on a nonempty median set `S`. -/
theorem evalMedians_eq_sub_relaxEdges (ω : V → ℝ) (B : ℝ) (u : Arc V → ℝ) (C1 C2 : V → V → ℝ)
    (FP : V → V → Finset (Arc V)) {S : Finset V} (hS : S.Nonempty) :
    evalMedians ω B u C1 C2 FP S =
      baseServCost ω C1 C2 S -
        ∑ a : Arc V, edgeUpgradeWeight ω C1 C2 FP S a *
          relaxEdges V B u (edgeUpgradeWeight ω C1 C2 FP S) a := by
  rw [evalMedians_of_nonempty ω B u C1 C2 FP hS, ipmuSolObjective_serveMedian_eq_sub]

/-- **Subordinated Optimality Theorem**: holds for any nonempty median set `S` (covering both
partial solutions `1 ≤ |S| < p` and complete solutions `|S| = p`, `IpMU.tex:378`) and any
budget-feasible upgrade vector `b`, showing that `evalMedians ω B u C1 C2 FP S` lower-bounds
`ipmuSolObjective ω C2 FP (serveMedian C1 C2 S) b`. -/
theorem evalMedians_le_serveMedian {ω : V → ℝ} {B : ℝ} {u : Arc V → ℝ} {C1 C2 : V → V → ℝ}
    {FP : V → V → Finset (Arc V)} {S : Finset V} {b : Arc V → ℝ}
    (hS : S.Nonempty) (hω : ∀ i, 0 ≤ ω i) (hu : ∀ a, 0 ≤ u a) (hB : 0 ≤ B)
    (hb_box : ∀ a, 0 ≤ b a ∧ b a ≤ u a) (hb_sum : ∑ a : Arc V, b a ≤ B) :
    evalMedians ω B u C1 C2 FP S ≤ ipmuSolObjective ω C2 FP (serveMedian C1 C2 S) b := by
  rw [evalMedians_eq_sub_relaxEdges ω B u C1 C2 FP hS, ipmuSolObjective_serveMedian_eq_sub]
  exact sub_le_sub_left
    (relaxEdges_optimal (edgeUpgradeWeight_nonneg hω C1 C2 FP S) hu hB hb_box hb_sum) _

/-- **`BoxMinCost` duality formula for `evalMedians`**: expresses `evalMedians` as
`baseServCost` plus the convex piecewise-linear minimum box-constrained cost over negated weights
`- edgeUpgradeWeight`. -/
theorem evalMedians_eq_add_boxMinCost {ω : V → ℝ} {B : ℝ} {u : Arc V → ℝ}
    (C1 C2 : V → V → ℝ) (FP : V → V → Finset (Arc V)) {S : Finset V}
    (hS : S.Nonempty) (hω : ∀ i, 0 ≤ ω i) (hu : ∀ a, 0 ≤ u a) (hB : 0 ≤ B) :
    evalMedians ω B u C1 C2 FP S =
      baseServCost ω C1 C2 S +
        Optimization.boxMinCost Finset.univ (fun a ↦ -edgeUpgradeWeight ω C1 C2 FP S a) u
          (min B (∑ a : Arc V, u a)) := by
  rw [evalMedians_eq_sub_relaxEdges ω B u C1 C2 FP hS,
    sum_mul_relaxEdges_eq_neg_boxMinCost (edgeUpgradeWeight_nonneg hω C1 C2 FP S) hu hB,
    sub_neg_eq_add]

/-- Nonnegativity of `evalMedians` whenever demands are nonnegative, path costs `C2 i j` sum
arc costs `c2` along `FP i j`, and upgrade capacities satisfy `u a ≤ c2 a`. -/
theorem evalMedians_nonneg {ω : V → ℝ} {B : ℝ} {u c2 : Arc V → ℝ} {C1 C2 : V → V → ℝ}
    {FP : V → V → Finset (Arc V)} {S : Finset V}
    (hω : ∀ i, 0 ≤ ω i) (huc2 : ∀ a, u a ≤ c2 a)
    (hC2 : ∀ i j, C2 i j = ∑ a ∈ FP i j, c2 a) :
    0 ≤ evalMedians ω B u C1 C2 FP S := by
  by_cases hS : S.Nonempty
  · rw [evalMedians_of_nonempty ω B u C1 C2 FP hS, ipmuSolObjective_def]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω i) (sub_nonneg.mpr ?_)
    rw [hC2 i (serveMedian C1 C2 S i)]
    exact Finset.sum_le_sum fun a _ ↦
      (relaxEdges_le_cap B u (edgeUpgradeWeight ω C1 C2 FP S) a).trans (huc2 a)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, evalMedians_empty]

end EvalMedians

end Algorithms

/-! ### MINLP vs. two-phase reduction under `C1`-ties -/

section MinlpComparison

variable {V : Type*} [Fintype V] [Quiver V] [∀ a b : V, Fintype (a ⟶ b)]

/-- When every client `i` has a unique `C1`-minimizer in `milpMedians y`, two-phase evaluation
`evalMedians` lower-bounds the MILP objective `ipmuObjective` of `(y, x, b)`. -/
theorem evalMedians_le_ipmuObjective_of_unique_c1 {p : ℕ} {B : ℝ} {u : Arc V → ℝ}
    {C1 C2 : V → V → ℝ} {FP : V → V → Finset (Arc V)} {ω : V → ℝ}
    {y : V → ℝ} {x : V → V → ℝ} {b : Arc V → ℝ}
    (h : IsIpMUMilpFeasible p B u C1 y x b) (hS : (milpMedians y).Nonempty)
    (hω : ∀ i, 0 ≤ ω i)
    (huniq : ∀ i, ∀ j₁ ∈ milpMedians y, ∀ j₂ ∈ milpMedians y,
      (∀ s ∈ milpMedians y, C1 i j₁ ≤ C1 i s) →
      (∀ s ∈ milpMedians y, C1 i j₂ ≤ C1 i s) → j₁ = j₂) :
    evalMedians ω B u C1 C2 FP (milpMedians y) ≤ ipmuObjective ω C2 FP x b := by
  have hsol := h.toSol
  have hassign : serveMedian C1 C2 (milpMedians y) = h.solAssign := by
    ext i
    exact huniq i _ (serveMedian_mem hS i) (h.solAssign i) (hsol.2.1 i)
      (fun _ hs ↦ serveMedian_time_le hS i hs) (fun _ hs ↦ hsol.2.2.1 i _ hs)
  have hu : ∀ a, 0 ≤ u a := fun a ↦ (hsol.2.2.2.1 a).1.trans (hsol.2.2.2.1 a).2
  have hB : 0 ≤ B :=
    (Finset.sum_nonneg fun a _ ↦ (hsol.2.2.2.1 a).1).trans hsol.2.2.2.2
  rw [h.ipmuObjective_eq_solObjective ω C2 FP, ← hassign]
  exact evalMedians_le_serveMedian hS hω hu hB hsol.2.2.2.1 hsol.2.2.2.2

/-- At zero budget (`B = 0`), two-phase evaluation `evalMedians` lower-bounds the MILP objective
`ipmuObjective` of any repaired MILP feasible solution `(y, x, b)` even in the presence of
`C1`-ties. -/
theorem evalMedians_le_ipmuObjective_of_budget_zero {p : ℕ} {u : Arc V → ℝ}
    {C1 C2 : V → V → ℝ} {FP : V → V → Finset (Arc V)} {ω : V → ℝ}
    {y : V → ℝ} {x : V → V → ℝ} {b : Arc V → ℝ}
    (h : IsIpMUMilpFeasible p 0 u C1 y x b) (hS : (milpMedians y).Nonempty)
    (hω : ∀ i, 0 ≤ ω i) :
    evalMedians ω 0 u C1 C2 FP (milpMedians y) ≤ ipmuObjective ω C2 FP x b := by
  have hsol := h.toSol
  have hu : ∀ a, 0 ≤ u a := fun a ↦ (hsol.2.2.2.1 a).1.trans (hsol.2.2.2.1 a).2
  have hb0 : ∀ a, b a = 0 := by
    have hsum0 := le_antisymm hsol.2.2.2.2
      (Finset.sum_nonneg fun a _ ↦ (hsol.2.2.2.1 a).1)
    exact fun a ↦ (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      (hsol.2.2.2.1 x).1).mp hsum0 a (Finset.mem_univ a)
  have hr0 : ∀ a, relaxEdges V 0 u (edgeUpgradeWeight ω C1 C2 FP (milpMedians y)) a = 0 := by
    have hr_sum : ∑ a : Arc V,
        relaxEdges V 0 u (edgeUpgradeWeight ω C1 C2 FP (milpMedians y)) a = 0 := by
      rw [relaxEdges_sum_eq_min hu le_rfl]
      exact min_eq_left (Finset.sum_nonneg fun a _ ↦ hu a)
    exact fun a ↦ (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      relaxEdges_nonneg hu le_rfl _ x).mp hr_sum a (Finset.mem_univ a)
  rw [evalMedians_of_nonempty ω 0 u C1 C2 FP hS, h.ipmuObjective_eq_solObjective ω C2 FP,
    ipmuSolObjective_def, ipmuSolObjective_def]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hω i)
  have hsum_r : ∑ a ∈ FP i (serveMedian C1 C2 (milpMedians y) i),
      relaxEdges V 0 u (edgeUpgradeWeight ω C1 C2 FP (milpMedians y)) a = 0 :=
    Finset.sum_eq_zero fun a _ ↦ hr0 a
  have hsum_b : ∑ a ∈ FP i (h.solAssign i), b a = 0 :=
    Finset.sum_eq_zero fun a _ ↦ hb0 a
  rw [hsum_r, hsum_b, sub_zero, sub_zero]
  have htime_eq : C1 i (h.solAssign i) = C1 i (serveMedian C1 C2 (milpMedians y) i) :=
    le_antisymm (hsol.2.2.1 i _ (serveMedian_mem hS i))
      (serveMedian_time_le hS i (hsol.2.1 i))
  exact serveMedian_cost_le hS i (hsol.2.1 i) htime_eq

end MinlpComparison

/-! ### Concrete `Fin 3` tie-breaking discrepancy and MINLP separation witnesses -/

section Witnesses

/-- Complete loopless directed graph on `Fin 3` with a single arc `u ⟶ v` for each `u ≠ v`. -/
@[instance_reducible] def finThreeCompleteQuiver : Quiver (Fin 3) where
  Hom u v := PLift (u ≠ v)

/-- Definitional unfolding of `Papers.arxiv_2602_16170.finThreeCompleteQuiver`. -/
lemma finThreeCompleteQuiver_def :
    finThreeCompleteQuiver = ⟨fun u v : Fin 3 ↦ PLift (u ≠ v)⟩ := rfl

attribute [local instance] finThreeCompleteQuiver

/-- Finite arrow-type instance for `finThreeCompleteQuiver` on `Fin 3`. -/
local instance instFintypeFinThreeCompleteHom (a b : Fin 3) : Fintype (a ⟶ b) :=
  inferInstanceAs (Fintype (PLift (a ≠ b)))

private theorem finThreeCompleteStronglyConnected : IsStronglyConnected (Fin 3) := fun j i ↦ by
  by_cases h : j = i
  · subst h; exact ⟨Quiver.Path.nil⟩
  · exact ⟨Quiver.Hom.toPath (⟨h⟩ : j ⟶ i)⟩

private lemma addWeight_arcWeight_const_one {u v : Fin 3} {c1 : Arc (Fin 3) → ℝ}
    (hc1 : ∀ a, c1 a = 1) (p : Quiver.Path u v) :
    p.addWeight (arcWeight c1) = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons p' e ih => simp [ih, hc1 ⟨_, _, e⟩]

private lemma finThreeComplete_fastestPath_ne {c1 c2 : Arc (Fin 3) → ℝ}
    (hc1_one : ∀ a, c1 a = 1) (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected (Fin 3))
    {i j : Fin 3} (hne : j ≠ i) :
    fastestPath c1 c2 hc1 hsc i j = Quiver.Hom.toPath (⟨hne⟩ : j ⟶ i) := by
  let p := fastestPath c1 c2 hc1 hsc i j
  have hle : p.addWeight (arcWeight c1) ≤
      (Quiver.Hom.toPath (⟨hne⟩ : j ⟶ i)).addWeight (arcWeight c1) :=
    fastestPath_time_le hc1 hsc (Quiver.Hom.toPath (⟨hne⟩ : j ⟶ i))
  rw [addWeight_arcWeight_const_one hc1_one p,
    addWeight_arcWeight_const_one hc1_one (Quiver.Hom.toPath (⟨hne⟩ : j ⟶ i)),
    Quiver.Path.length_toPath] at hle
  have hlen_le : p.length ≤ 1 := by exact_mod_cast hle
  have hlen_ne : p.length ≠ 0 := fun hp0 ↦ hne (Quiver.Path.eq_of_length_zero p hp0)
  have hp1 : p.length = 1 := by omega
  obtain ⟨c, f, q, hq0, hp_eq⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ p hp1
  obtain rfl : c = i := Quiver.Path.eq_of_length_zero q hq0
  obtain rfl : q = Quiver.Path.nil := Quiver.Path.eq_nil_of_length_zero q hq0
  obtain rfl : f = ⟨hne⟩ := by cases f; rfl
  simpa [p, Quiver.Path.comp_nil] using hp_eq

private lemma finThreeComplete_fastestTime_ne {c1 c2 : Arc (Fin 3) → ℝ}
    (hc1_one : ∀ a, c1 a = 1) (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected (Fin 3))
    {i j : Fin 3} (hne : i ≠ j) :
    fastestTime c1 c2 hc1 hsc i j = 1 := by
  rw [fastestTime_def, finThreeComplete_fastestPath_ne hc1_one hc1 hsc hne.symm,
    addWeight_arcWeight_const_one hc1_one]
  simp

private lemma finThreeComplete_fastestCost_ne {c1 c2 : Arc (Fin 3) → ℝ}
    (hc1_one : ∀ a, c1 a = 1) (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected (Fin 3))
    {i j : Fin 3} (hne : i ≠ j) :
    fastestCost c1 c2 hc1 hsc i j = c2 ⟨j, i, ⟨hne.symm⟩⟩ := by
  rw [fastestCost_def, finThreeComplete_fastestPath_ne hc1_one hc1 hsc hne.symm]
  simp [Quiver.Hom.toPath]

private lemma finThreeComplete_fastestArcs_ne {c1 c2 : Arc (Fin 3) → ℝ}
    (hc1_one : ∀ a, c1 a = 1) (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected (Fin 3))
    {i j : Fin 3} (hne : i ≠ j) :
    fastestArcs c1 c2 hc1 hsc i j = {⟨j, i, ⟨hne.symm⟩⟩} := by
  rw [fastestArcs_def, finThreeComplete_fastestPath_ne hc1_one hc1 hsc hne.symm]
  simp [Quiver.Hom.toPath, pathArcFinset_def]

private lemma sum_arc_finThree (f : Arc (Fin 3) → ℝ) :
    ∑ a : Arc (Fin 3), f a =
      f ⟨0, 1, ⟨by decide⟩⟩ + f ⟨0, 2, ⟨by decide⟩⟩ +
      f ⟨1, 0, ⟨by decide⟩⟩ + f ⟨1, 2, ⟨by decide⟩⟩ +
      f ⟨2, 0, ⟨by decide⟩⟩ + f ⟨2, 1, ⟨by decide⟩⟩ := by
  have hinner : ∀ s t : Fin 3, (∑ e : s ⟶ t, f ⟨s, t, e⟩) =
      if h : s ≠ t then f ⟨s, t, ⟨h⟩⟩ else 0 := fun s t ↦ by
    split_ifs with h
    · exact Fintype.sum_eq_single (⟨h⟩ : s ⟶ t)
        fun e he ↦ absurd (by cases e; rfl) he
    · exact Finset.sum_eq_zero fun e _ ↦ absurd e.down h
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma, hinner]
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three]
  simp [add_assoc]

/-- **Literal Algorithm 2 discrepancy on `Fin 3`**: on the strongly connected complete loopless
quiver on `Fin 3` with `c1 = 1`, `c2 = 1`, `ω = 1`, and `u = c2`, the median set `S = {0, 1}`
ties in `C1` at client `2` (`C1 2 0 = C1 2 1 = 1`), so `literalAlgEvalAssign` assigns `1` to both
`0` and `1`, giving `∑ j, literalAlgEvalAssign C1 S 2 j = 2 ≠ 1` in violation of Eq. (1.2). -/
theorem exists_fin3_algEvaluate_tie_violates_sum_one :
    ∃ (c1 c2 u : Arc (Fin 3) → ℝ) (ω : Fin 3 → ℝ)
      (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected (Fin 3)),
      let C1 := fastestTime c1 c2 hc1 hsc
      let S : Finset (Fin 3) := {0, 1}
      (∀ a, 0 < c1 a) ∧ (∀ a, 0 < c2 a) ∧ (∀ i, ω i = 1) ∧ (∀ a, u a = c2 a) ∧
      C1 2 0 = C1 2 1 ∧
      ∑ j : Fin 3, literalAlgEvalAssign C1 S 2 j = 2 ∧
      ∑ j : Fin 3, literalAlgEvalAssign C1 S 2 j ≠ 1 := by
  let c1 : Arc (Fin 3) → ℝ := fun _ ↦ 1
  let c2 : Arc (Fin 3) → ℝ := fun _ ↦ 1
  let u : Arc (Fin 3) → ℝ := c2
  let ω : Fin 3 → ℝ := fun _ ↦ 1
  have hc1 : ∀ a, 0 ≤ c1 a := fun _ ↦ zero_le_one
  let hsc : IsStronglyConnected (Fin 3) := finThreeCompleteStronglyConnected
  let C1 := fastestTime c1 c2 hc1 hsc
  let S : Finset (Fin 3) := {0, 1}
  have h20 : C1 2 0 = 1 := finThreeComplete_fastestTime_ne (fun _ ↦ rfl) hc1 hsc (by decide)
  have h21 : C1 2 1 = 1 := finThreeComplete_fastestTime_ne (fun _ ↦ rfl) hc1 hsc (by decide)
  have ha0 : literalAlgEvalAssign C1 S 2 0 = 1 := by
    rw [literalAlgEvalAssign_eq_one_iff]
    refine ⟨by simp [S], fun k hk ↦ ?_⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact le_rfl
    · rw [h20, h21]
  have ha1 : literalAlgEvalAssign C1 S 2 1 = 1 := by
    rw [literalAlgEvalAssign_eq_one_iff]
    refine ⟨by simp [S], fun k hk ↦ ?_⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · rw [h20, h21]
    · exact le_rfl
  have ha2 : literalAlgEvalAssign C1 S 2 2 = 0 := by
    rw [literalAlgEvalAssign_eq_zero_iff]
    intro ⟨hmem, _⟩
    simp [S] at hmem
  have hsum : ∑ j : Fin 3, literalAlgEvalAssign C1 S 2 j = 2 := by
    rw [Fin.sum_univ_three, ha0, ha1, ha2]
    norm_num
  refine ⟨c1, c2, u, ω, hc1, hsc, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    fun _ ↦ rfl, fun _ ↦ rfl, h20.trans h21.symm, hsum, ?_⟩
  rw [hsum]
  norm_num

private lemma evalMedians_finThree_single_arc {ω : Fin 3 → ℝ} {u : Arc (Fin 3) → ℝ}
    {C1 C2 : Fin 3 → Fin 3 → ℝ} {FP : Fin 3 → Fin 3 → Finset (Arc (Fin 3))}
    {S : Finset (Fin 3)} {k m : Fin 3} {a₀ : Arc (Fin 3)} {cap cost : ℝ}
    (hS : S.Nonempty) (hω_one : ∀ i, ω i = 1) (hu : ∀ a, 0 ≤ u a)
    (hserv_med : ∀ i, i ≠ k → serveMedian C1 C2 S i = i)
    (hserv_k : serveMedian C1 C2 S k = m)
    (hFP_self : ∀ i, FP i i = ∅) (hC2_self : ∀ i, C2 i i = 0)
    (hFP_k : FP k m = {a₀}) (hC2_k : C2 k m = cost)
    (hcap_ge : cap ≤ u a₀) (hcap_B : cap ≤ 2) (hcap_nonneg : 0 ≤ cap)
    (hmax : ∀ b' : Arc (Fin 3) → ℝ, (∀ a, 0 ≤ b' a ∧ b' a ≤ u a) →
      (∑ a, b' a ≤ 2) → b' a₀ ≤ cap) :
    evalMedians ω 2 u C1 C2 FP S = cost - cap := by
  classical
  have hw_eq : ∀ a : Arc (Fin 3), edgeUpgradeWeight ω C1 C2 FP S a = if a = a₀ then 1 else 0 := by
    intro a
    rw [edgeUpgradeWeight_def]
    have hfilt : servedClients C1 C2 FP S a = if a = a₀ then {k} else ∅ := by
      ext i
      rw [mem_servedClients_iff]
      by_cases hik : i = k
      · subst hik
        rw [hserv_k, hFP_k, Finset.mem_singleton]
        split_ifs with ha
        · simp [ha]
        · simp [ha]
      · rw [hserv_med i hik, hFP_self i]
        split_ifs with ha
        · simp [hik]
        · simp
    rw [hfilt]
    split_ifs <;> simp [hω_one]
  have hbase : baseServCost ω C1 C2 S = cost := by
    rw [baseServCost_def]
    have hsum : ∀ i : Fin 3, ω i * C2 i (serveMedian C1 C2 S i) =
        if i = k then cost else 0 := fun i ↦ by
      by_cases hik : i = k
      · subst hik; rw [hserv_k, hC2_k, hω_one i, one_mul]; simp
      · rw [hserv_med i hik, hC2_self i, mul_zero]; simp [hik]
    rw [Finset.sum_congr rfl fun i _ ↦ hsum i]
    simp
  have hopt_val : ∑ a : Arc (Fin 3), edgeUpgradeWeight ω C1 C2 FP S a *
      relaxEdges (Fin 3) 2 u (edgeUpgradeWeight ω C1 C2 FP S) a = cap := by
    have hfeas_r := relaxEdges_feasible (V := Fin 3) (B := 2) hu (by norm_num)
      (edgeUpgradeWeight ω C1 C2 FP S)
    have hle : ∑ a : Arc (Fin 3), edgeUpgradeWeight ω C1 C2 FP S a *
        relaxEdges (Fin 3) 2 u (edgeUpgradeWeight ω C1 C2 FP S) a ≤ cap := by
      have hterm : ∑ a : Arc (Fin 3), edgeUpgradeWeight ω C1 C2 FP S a *
          relaxEdges (Fin 3) 2 u (edgeUpgradeWeight ω C1 C2 FP S) a =
          relaxEdges (Fin 3) 2 u (edgeUpgradeWeight ω C1 C2 FP S) a₀ := by
        simp [hw_eq]
      rw [hterm]
      exact hmax _ (fun a ↦ ⟨hfeas_r.nonneg (Finset.mem_univ a),
        hfeas_r.le_cap (Finset.mem_univ a)⟩) (by simpa using hfeas_r.budget_le)
    let b' : Arc (Fin 3) → ℝ := fun a ↦ if a = a₀ then cap else 0
    have hb'_box : ∀ a, 0 ≤ b' a ∧ b' a ≤ u a := fun a ↦ by
      by_cases ha : a = a₀
      · subst ha; simp [b', hcap_nonneg, hcap_ge]
      · simp [b', ha, hu a]
    have hb'_sum : ∑ a : Arc (Fin 3), b' a ≤ 2 := by
      simpa [b'] using hcap_B
    have hω_nonneg : ∀ i : Fin 3, 0 ≤ ω i := fun i ↦ by rw [hω_one i]; exact zero_le_one
    have hge := relaxEdges_optimal (V := Fin 3) (B := 2)
      (edgeUpgradeWeight_nonneg hω_nonneg C1 C2 FP S)
      hu (by norm_num) hb'_box hb'_sum
    have hb'_val : ∑ a : Arc (Fin 3), edgeUpgradeWeight ω C1 C2 FP S a * b' a = cap := by
      simp [hw_eq, b']
    exact le_antisymm hle (hb'_val ▸ hge)
  rw [evalMedians_eq_sub_relaxEdges ω 2 u C1 C2 FP hS, hbase, hopt_val]

/-- **MINLP vs. two-phase separation under `C1`-ties**: on the strongly connected `Fin 3`
complete loopless quiver with `c1 = 1`, `ω = 1`, `p = 2`, `B = 2`, `c2(0 → 2) = 7/2`,
`u(0 → 2) = 1/2`, `c2(1 → 2) = 4 = u(1 → 2)`, and `c2 = u = 5` on all remaining arcs:
- all positivity and capacity conditions hold (`c1 > 0`, `c2 > 0`, `ω > 0`, `0 < u ≤ c2`);
- `S = {0, 1}` ties in `C1` at client `2` (`C1 2 0 = C1 2 1`);
- `IsIpMUMilpFeasible 2 2 u C1 y x b` attains objective `2` (by assigning client `2` to median
  `1` and upgrading `1 → 2` by `2`);
- `evalMedians` evaluates `{0, 1}` at `3` (selecting `0` by pre-upgrade `C2`, whose arc admits
  upgrade `1/2`), and in fact `2 < evalMedians ω 2 u C1 C2 FP S` for every 2-element subset
  `S : Finset (Fin 3)`. -/
theorem exists_fin3_minlp_lt_evalMedians_of_c1_tie :
    ∃ (c1 c2 u : Arc (Fin 3) → ℝ) (ω : Fin 3 → ℝ)
      (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected (Fin 3)),
      let C1 := fastestTime c1 c2 hc1 hsc
      let C2 := fastestCost c1 c2 hc1 hsc
      let FP := fastestArcs c1 c2 hc1 hsc
      (∀ a, 0 < c1 a) ∧ (∀ a, 0 < c2 a) ∧ (∀ i, 0 < ω i) ∧
      (∀ a, 0 < u a ∧ u a ≤ c2 a) ∧
      C1 2 0 = C1 2 1 ∧
      (∃ y x b, IsIpMUMilpFeasible 2 2 u C1 y x b ∧ ipmuObjective ω C2 FP x b = 2) ∧
      evalMedians ω 2 u C1 C2 FP ({0, 1} : Finset (Fin 3)) = 3 ∧
      (∀ S : Finset (Fin 3), S.card = 2 →
        (2 : ℝ) < evalMedians ω 2 u C1 C2 FP S) := by
  let c1 : Arc (Fin 3) → ℝ := fun _ ↦ 1
  let c2 : Arc (Fin 3) → ℝ := fun a ↦
    if a.1 = 0 ∧ a.2.1 = 2 then 7 / 2 else if a.1 = 1 ∧ a.2.1 = 2 then 4 else 5
  let u : Arc (Fin 3) → ℝ := fun a ↦
    if a.1 = 0 ∧ a.2.1 = 2 then 1 / 2 else if a.1 = 1 ∧ a.2.1 = 2 then 4 else 5
  let ω : Fin 3 → ℝ := fun _ ↦ 1
  have hc1 : ∀ a, 0 ≤ c1 a := fun _ ↦ zero_le_one
  let hsc : IsStronglyConnected (Fin 3) := finThreeCompleteStronglyConnected
  let C1 := fastestTime c1 c2 hc1 hsc
  let C2 := fastestCost c1 c2 hc1 hsc
  let FP := fastestArcs c1 c2 hc1 hsc
  have hc2_pos : ∀ a, 0 < c2 a := fun a ↦ by
    dsimp [c2]; split_ifs <;> norm_num
  have hu_spec : ∀ a, 0 < u a ∧ u a ≤ c2 a := fun a ↦ by
    dsimp [u, c2]; split_ifs <;> norm_num
  have hu_nonneg : ∀ a, 0 ≤ u a := fun a ↦ (hu_spec a).1.le
  have hC1_self : ∀ i : Fin 3, C1 i i = 0 := fastestTime_self hc1 hsc
  have hC1_ne : ∀ {i j : Fin 3}, i ≠ j → C1 i j = 1 :=
    fun hij ↦ finThreeComplete_fastestTime_ne (fun _ ↦ rfl) hc1 hsc hij
  have hC2_ne : ∀ {i j : Fin 3} (hij : i ≠ j), C2 i j = c2 ⟨j, i, ⟨hij.symm⟩⟩ :=
    fun hij ↦ finThreeComplete_fastestCost_ne (fun _ ↦ rfl) hc1 hsc hij
  have hFP_ne : ∀ {i j : Fin 3} (hij : i ≠ j), FP i j = {⟨j, i, ⟨hij.symm⟩⟩} :=
    fun hij ↦ finThreeComplete_fastestArcs_ne (fun _ ↦ rfl) hc1 hsc hij
  have h20 : C1 2 0 = 1 := hC1_ne (by decide)
  have h21 : C1 2 1 = 1 := hC1_ne (by decide)
  have hmilp : ∃ y x b, IsIpMUMilpFeasible 2 2 u C1 y x b ∧ ipmuObjective ω C2 FP x b = 2 := by
    let y : Fin 3 → ℝ := ![1, 1, 0]
    let x : Fin 3 → Fin 3 → ℝ := fun i j ↦
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then 1 else 0
    let b : Arc (Fin 3) → ℝ := fun a ↦ if a.1 = 1 ∧ a.2.1 = 2 then 2 else 0
    refine ⟨y, x, b, ⟨fun i j ↦ ?_, fun i ↦ ?_, ?_, fun i j ↦ ?_, ?_, fun a ↦ ?_,
        fun a ↦ ?_, fun i j ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [x, y]
    · fin_cases i <;> rw [Fin.sum_univ_three] <;> norm_num [x]
    · rw [Fin.sum_univ_three]; norm_num [y]
    · have h01 := hC1_ne (by decide : (0 : Fin 3) ≠ 1)
      have h02 := hC1_ne (by decide : (0 : Fin 3) ≠ 2)
      have h10 := hC1_ne (by decide : (1 : Fin 3) ≠ 0)
      have h12 := hC1_ne (by decide : (1 : Fin 3) ≠ 2)
      fin_cases i <;> fin_cases j <;>
        simp [C1, fastestTime_self, h01, h02, h10, h12, h20, h21, y, x] <;> norm_num
    · rw [sum_arc_finThree b]; norm_num [b]
    · dsimp [b, u]; split_ifs with h12 h02 <;> first | omega | norm_num
    · dsimp [b]; split_ifs <;> norm_num
    · dsimp [x]; split_ifs <;> simp
    · fin_cases j <;> simp [y]
    · have hc2_21 : C2 2 1 = 4 := by
        rw [hC2_ne (by decide : (2 : Fin 3) ≠ 1)]; norm_num [c2]
      have hfp_21 : FP 2 1 = {⟨1, 2, ⟨by decide⟩⟩} :=
        hFP_ne (by decide : (2 : Fin 3) ≠ 1)
      have hc2_00 : C2 0 0 = 0 := fastestCost_self hc1 hsc 0
      have hc2_11 : C2 1 1 = 0 := fastestCost_self hc1 hsc 1
      have hfp_00 : FP 0 0 = ∅ := fastestArcs_self hc1 hsc 0
      have hfp_11 : FP 1 1 = ∅ := fastestArcs_self hc1 hsc 1
      rw [ipmuObjective_def, Fin.sum_univ_three]
      simp [ω, x, hc2_00, hc2_11, hfp_00, hfp_11, hc2_21, hfp_21, b]
      norm_num
  have hS01 : evalMedians ω 2 u C1 C2 FP ({0, 1} : Finset (Fin 3)) = 3 := by
    let a₀ : Arc (Fin 3) := ⟨0, 2, ⟨by decide⟩⟩
    have hserv_med : ∀ i : Fin 3, i ≠ 2 → serveMedian C1 C2 ({0, 1} : Finset (Fin 3)) i = i :=
      fun i hik ↦ serveMedian_eq_of_unique_time_min C1 C2 (by fin_cases i <;> simp_all)
        fun s _ hsi ↦ by rw [hC1_self i, hC1_ne hsi.symm]; exact zero_lt_one
    have hserv_2 : serveMedian C1 C2 ({0, 1} : Finset (Fin 3)) 2 = 0 := by
      refine serveMedian_eq_of_unique_lex_min C1 C2 (by simp) fun s hs hs0 ↦ ?_
      have hs1 : s = 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        exact hs.resolve_left hs0
      subst hs1
      refine Or.inr ⟨h21.trans h20.symm, ?_⟩
      rw [hC2_ne (by decide : (2 : Fin 3) ≠ 0), hC2_ne (by decide : (2 : Fin 3) ≠ 1)]
      norm_num [c2]
    have hcap_ge : (1 / 2 : ℝ) ≤ u a₀ := by norm_num [u, a₀]
    have hmax : ∀ b' : Arc (Fin 3) → ℝ, (∀ a, 0 ≤ b' a ∧ b' a ≤ u a) →
        (∑ a, b' a ≤ 2) → b' a₀ ≤ 1 / 2 := fun b' hb' _ ↦
      (hb' a₀).2.trans hcap_ge
    have hval := evalMedians_finThree_single_arc (ω := ω) (u := u) (C1 := C1) (C2 := C2)
      (FP := FP) (k := 2) (m := 0) (a₀ := a₀) (cap := 1 / 2) (cost := 7 / 2)
      (by simp) (fun _ ↦ rfl) hu_nonneg hserv_med hserv_2
      (fastestArcs_self hc1 hsc) (fastestCost_self hc1 hsc)
      (hFP_ne (by decide)) (by rw [hC2_ne (by decide)]; norm_num [c2])
      hcap_ge (by norm_num) (by norm_num) hmax
    linarith
  have hS_all : ∀ S : Finset (Fin 3), S.card = 2 →
      (2 : ℝ) < evalMedians ω 2 u C1 C2 FP S := fun S hcard ↦ by
    have hex_miss : ∃ k : Fin 3, k ∉ S := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ ⊆ S := fun k _ ↦ hall k
      have hge := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin, hcard] at hge
      omega
    obtain ⟨k, hk⟩ := hex_miss
    have hSk : S = Finset.univ.erase k := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨Finset.subset_univ S, hk⟩)
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin, hcard]
    subst hSk
    by_cases hk2 : k = 2
    · subst hk2
      have hS_eq : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
      rw [hS_eq, hS01]
      norm_num
    · have hS_ne : (Finset.univ.erase k).Nonempty :=
        ⟨2, Finset.mem_erase.mpr ⟨Ne.symm hk2, Finset.mem_univ 2⟩⟩
      have hserv_med : ∀ i : Fin 3, i ≠ k →
          serveMedian C1 C2 (Finset.univ.erase k) i = i := fun i hik ↦
        serveMedian_eq_of_unique_time_min C1 C2 (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)
          fun s _ hsi ↦ by rw [hC1_self i, hC1_ne hsi.symm]; exact zero_lt_one
      let m := serveMedian C1 C2 (Finset.univ.erase k) k
      have hm_mem : m ∈ Finset.univ.erase k := serveMedian_mem hS_ne k
      have hmk : m ≠ k := (Finset.mem_erase.mp hm_mem).1
      let a₀ : Arc (Fin 3) := ⟨m, k, ⟨hmk⟩⟩
      have hu_a₀ : (2 : ℝ) ≤ u a₀ := by
        dsimp [u, a₀]
        rw [ite_eq_right fun h ↦ hk2 h.2, ite_eq_right fun h ↦ hk2 h.2]
        norm_num
      have hC2_km : C2 k m = 5 := by
        rw [hC2_ne hmk.symm]
        dsimp [c2]
        rw [ite_eq_right fun h ↦ hk2 h.2, ite_eq_right fun h ↦ hk2 h.2]
      have hmax : ∀ b' : Arc (Fin 3) → ℝ, (∀ a, 0 ≤ b' a ∧ b' a ≤ u a) →
          (∑ a, b' a ≤ 2) → b' a₀ ≤ 2 := fun b' hb' hsum ↦
        (Finset.single_le_sum (fun a _ ↦ (hb' a).1) (Finset.mem_univ a₀)).trans hsum
      have hval := evalMedians_finThree_single_arc (ω := ω) (u := u) (C1 := C1) (C2 := C2)
        (FP := FP) (k := k) (m := m) (a₀ := a₀) (cap := 2) (cost := 5)
        hS_ne (fun _ ↦ rfl) hu_nonneg hserv_med rfl
        (fastestArcs_self hc1 hsc) (fastestCost_self hc1 hsc)
        (hFP_ne hmk.symm) hC2_km hu_a₀ le_rfl (by norm_num) hmax
      linarith
  refine ⟨c1, c2, u, ω, hc1, hsc, fun _ ↦ zero_lt_one, hc2_pos, fun _ ↦ zero_lt_one,
    hu_spec, h20.trans h21.symm, hmilp, hS01, hS_all⟩

end Witnesses

end Papers.arxiv_2602_16170
