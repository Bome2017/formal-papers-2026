module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Como, Stephane Durand, Fabio
   Fagnani, "Intervention problems in the Linear Threshold Model: a general formulation and new
   results", arXiv:2609.17146v1, https://arxiv.org/abs/2609.17146. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import Papers.arxiv_2609_17146.Model

/-!
# General Bounds, Greedy Permutations, and Acyclic Solutions for the LCIS Problem

This module formalizes general lower and upper bounds on the optimal intervention cost of the
unit-linear Least Cost Influence Problem (LCIS) over finite weighted directed graphs, together with
sink-component greedy activation permutations, coincidence of the bounds on unweighted networks
with low degree-scaled thresholds, and zero-cost optimal cascades on directed acyclic graphs.

## Main declarations

- **Aggregate energy bounds and extreme-regime tightness**:
  `lcisPermCost_nonneg`, `lcisOptimalCost_nonneg`,
  `max_sub_sum_activatedWeight_le_lcisPermCost`,
  `max_sub_maxActivatedWeight_le_lcisOptimalCost`,
  `lcisPermCost_le_sum_mul_outWeight`,
  `lcisOptimalCost_le_sum_mul_outWeight`,
  `activatedWeight_eq_zero_of_offDiag_zero`,
  `lcisOptimalCost_eq_sum_of_offDiag_zero`,
  `lcisOptimalCost_eq_of_forall_eq_one`,
  `lcisOptimalCost_one_eq`, `lcisOptimalCost_one_eq_max`.
- **Sink strongly connected components and tie-breaking-invariant cost bounds**:
  `sinkSCCFinset`, `sinkCount`,
  `sinkCount_le_card`, `sinkCount_pos`,
  `sinkMinCost`, `posWeightFinset`, `minPosWeight`,
  `minPosWeight_pos_of_exists_pos`, `minPosWeight_le_of_pos`,
  `IsSinkMinimizerSet`, `exists_isSinkMinimizerSet`,
  `lcisCostMax`, `lcisCostMin`,
  `lcisCostMax_eq_of_isSinkMinimizerSet`,
  `lcisCostMin_eq_of_isSinkMinimizerSet`.
- **Greedy activation permutations, sink minimization, and `pathGraph 3` counterexample**:
  `IsGreedyPerm`, `IsGreedyPerm.isSink_toSCC_of_lt`,
  `IsGreedyPerm.toSCC_injOn_lt`,
  `IsGreedyPerm.existsUnique_lt_sinkCount`,
  `IsGreedyPerm.activatedWeight_eq_zero_of_lt`,
  `IsGreedyPerm.minPosWeight_le_activatedWeight_of_le`,
  `IsGreedyPerm.one_le_activatedWeight_of_le_of_isUnweightedMatrix`,
  `exists_isGreedyPerm`, `IsSinkMinimizingGreedyPerm`,
  `exists_isSinkMinimizingGreedyPerm`,
  `lcisPermCost_le_lcisCostMax_of_isSinkMinimizingGreedyPerm`,
  `exists_pathGraph_three_greedy_gt_lcisCostMax_and_not_optimal`.
- **Improved sink-refined LCIS bounds**:
  `lcisCostMin_le_lcisOptimalCost`,
  `lcisOptimalCost_le_lcisCostMax`,
  `lcisCostMin_le_lcisOptimalCost_le_lcisCostMax`.
- **Unweighted low-threshold coincidence and optimal greedy characterization**:
  `card_sub_sinkCount_le_maxActivatedWeight_of_isUnweightedMatrix`,
  `lcisCostMin_eq_sinkMinCost_of_isUnweightedMatrix`,
  `lcisCostMax_eq_sinkMinCost_of_isUnweightedMatrix`,
  `lcisOptimalCost_eq_sinkMinCost_of_isUnweightedMatrix`,
  `lcisCostMin_eq_lcisCostMax_eq_lcisOptimalCost_eq_sinkMinCost`,
  `lcisPermCost_eq_sum_of_isGreedyPerm_of_isUnweightedMatrix`,
  `mem_lcisOptimalPerms_of_isSinkMinimizingGreedyPerm`,
  `mem_lcisOptimalPerms_iff_isSinkMinimizingGreedyPerm_of_isGreedyPerm`.
- **Directed acyclic graphs**:
  `finset_toSCC_eq_singleton_of_isAcyclic`,
  `outWeight_eq_zero_of_isSink_toSCC_of_isAcyclic`,
  `sinkMinCost_eq_zero_of_isAcyclic`,
  `exists_perm_adj_imp_lt_of_isAcyclic`,
  `activatedWeight_eq_outWeight_of_adj_imp_lt`,
  `lcisPermCost_eq_zero_of_adj_imp_lt`,
  `mem_lcisOptimalPerms_of_adj_imp_lt`,
  `lcisOptimalCost_eq_zero_of_isAcyclic`.

## Source correspondence

- `Mitter-arxiv.tex`:
  - Section 4, aggregate energy bounds and tightness (lines 379–387):
    `max_sub_sum_activatedWeight_le_lcisPermCost`,
    `max_sub_maxActivatedWeight_le_lcisOptimalCost`,
    `lcisPermCost_le_sum_mul_outWeight`,
    `lcisOptimalCost_le_sum_mul_outWeight`,
    `activatedWeight_eq_zero_of_offDiag_zero`,
    `lcisOptimalCost_eq_sum_of_offDiag_zero`,
    `lcisOptimalCost_eq_of_forall_eq_one`,
    `lcisOptimalCost_one_eq`, `lcisOptimalCost_one_eq_max`.
  - Section 4, sink component decomposition and indices `q_𝒢`, `ρ`, `C^{max}`, `C^{min}`
    (lines 388–395, Eqs. `(4.4)`–`(4.6)`):
    `sinkSCCFinset`, `sinkCount`, `sinkMinCost`,
    `posWeightFinset`, `minPosWeight`,
    `IsSinkMinimizerSet`, `exists_isSinkMinimizerSet`,
    `lcisCostMax`, `lcisCostMin`,
    `lcisCostMax_eq_of_isSinkMinimizerSet`,
    `lcisCostMin_eq_of_isSinkMinimizerSet`.
  - Section 4, Definition 4.1 and Proposition 4.2 (lines 396–420):
    `IsGreedyPerm`, `exists_isGreedyPerm`,
    `IsSinkMinimizingGreedyPerm`,
    `exists_isSinkMinimizingGreedyPerm`,
    `lcisPermCost_le_lcisCostMax_of_isSinkMinimizingGreedyPerm`,
    `exists_pathGraph_three_greedy_gt_lcisCostMax_and_not_optimal`.
  - Section 4, Corollary 4.3 (lines 422–450):
    `lcisCostMin_le_lcisOptimalCost`,
    `lcisOptimalCost_le_lcisCostMax`,
    `lcisCostMin_le_lcisOptimalCost_le_lcisCostMax`.
  - Section 4, Proposition 4.4 (lines 453–464):
    `card_sub_sinkCount_le_maxActivatedWeight_of_isUnweightedMatrix`,
    `lcisCostMin_eq_lcisCostMax_eq_lcisOptimalCost_eq_sinkMinCost`,
    `lcisPermCost_eq_sum_of_isGreedyPerm_of_isUnweightedMatrix`,
    `mem_lcisOptimalPerms_of_isSinkMinimizingGreedyPerm`,
    `mem_lcisOptimalPerms_iff_isSinkMinimizingGreedyPerm_of_isGreedyPerm`.
  - Section 4, Example 4.5 (lines 466–468):
    `finset_toSCC_eq_singleton_of_isAcyclic`,
    `outWeight_eq_zero_of_isSink_toSCC_of_isAcyclic`,
    `sinkMinCost_eq_zero_of_isAcyclic`,
    `exists_perm_adj_imp_lt_of_isAcyclic`,
    `activatedWeight_eq_outWeight_of_adj_imp_lt`,
    `lcisPermCost_eq_zero_of_adj_imp_lt`,
    `mem_lcisOptimalPerms_of_adj_imp_lt`,
    `lcisOptimalCost_eq_zero_of_isAcyclic`.

## Formalization Notes

- **Statement discrepancies in Proposition 4.2(2) and Proposition 4.4 ("Moreover" clause)**:
  Definition 4.1 (Eq. `(4.6)`, lines 396–398) imposes `\sigma_t \in \bigcup_{s < t}
  N^-_{\sigma_s}` only after the first `q_{\mathcal{G}}` steps, leaving the initial
  `q_{\mathcal{G}}` sink-component representatives unconstrained within their sink components (as
  in line 407). However, the proof of Proposition 4.2(2) on line 410 identifies the sum over
  `t \le q` with `\rho = \sum_{k=1}^q \min_{i \in \mathcal{S}_k} \theta_i w_i`, and the "Moreover"
  clause of Proposition 4.4 (Eq. `(4.7)`, line 455) similarly asserts that *any*
  `\mathcal{G}`-greedy permutation achieves cost `\rho` and is optimal. Both conclusions require
  the initial `q_{\mathcal{G}}` entries to minimize `\theta_i w_i` within each sink component
  (matching `w_1 \theta_1 = \min_i \{w_i \theta_i\}` in Section 5.1, line 567). On
  `SimpleGraph.pathGraph 3` with `\theta_i = 1 / 2` (`\theta_i \in (0, 1]` and `\theta_i w_i \le 1`
  for all `i`), `\sigma = (0\ 1)` starting at the middle vertex of degree `2` is
  `\mathcal{G}`-greedy yet gives
  `C(\sigma) = 1 > 1 / 2 = C^{\max}(\mathcal{G}, \theta) = C^*(\mathcal{G}, \theta)`
  (`exists_pathGraph_three_greedy_gt_lcisCostMax_and_not_optimal`). Introducing
  `IsSinkMinimizingGreedyPerm` repairs Proposition 4.2(2), yields Corollary 4.3
  for all `0 \le \theta`, and characterizes optimal greedy permutations in Proposition 4.4 via an
  exact equivalence
  (`mem_lcisOptimalPerms_iff_isSinkMinimizingGreedyPerm_of_isGreedyPerm`).
- **Formalization notes on `C^{\max}`, `C^{\min}`, and Example 4.5**:
  In Eq. `(4.6)`, `lcisCostMax` and
  `lcisCostMin` are defined without arbitrary choice and proved invariant across
  every minimizer set `vStar` satisfying `IsSinkMinimizerSet`. In Example 4.5
  (lines 466–468), `\rho = 0` holds for arbitrary real `\theta`, whereas concluding
  `(\theta_{k_t} w_{k_t} - w_{k_t})^+ = 0` from `w_{k_t}(\sigma) = w_{k_t}` uses the model's upper
  threshold bound `\theta_i \le 1` from Section 2 (line 231), made explicit in
  `lcisOptimalCost_eq_zero_of_isAcyclic`.
-/

public section

namespace Papers.arxiv_2609_17146

/-! ### Aggregate energy bounds and tightness in extreme regimes -/

section SimpleEnergyBounds
variable {n : ℕ}

private lemma outWeight_nonneg {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsNonnegWeightMatrix)
    (i : Fin n) : 0 ≤ W.outWeight i := by
  rw [Matrix.outWeight_def]; exact Finset.sum_nonneg fun j _ ↦ hW.apply_nonneg i j

/-- The unit-linear LCIS cost `lcisPermCost W θ σ` is nonnegative for any `W`, `θ`, and `σ`. -/
theorem lcisPermCost_nonneg (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : 0 ≤ lcisPermCost W θ σ := by
  rw [lcisPermCost_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _

/-- On a nonnegative weight matrix, `lcisOptimalCost W θ` is nonnegative for any `θ`. -/
theorem lcisOptimalCost_nonneg {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsNonnegWeightMatrix)
    (θ : Fin n → ℝ) : 0 ≤ lcisOptimalCost W θ :=
  (le_lcisOptimalCost_iff_forall_lcisPermCost hW θ).mpr (lcisPermCost_nonneg W θ)

/-- Subadditivity lower bound on `lcisPermCost`: the positive part of the aggregate energy deficit
`(∑ i, θ i * W.outWeight i) - ∑ i, activatedWeight W σ i` never exceeds `lcisPermCost W θ σ`. -/
theorem max_sub_sum_activatedWeight_le_lcisPermCost (W : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    max 0 ((∑ i, θ i * W.outWeight i) - ∑ i, activatedWeight W σ i) ≤ lcisPermCost W θ σ := by
  refine max_le (lcisPermCost_nonneg W θ σ) ?_
  rw [← Finset.sum_sub_distrib, lcisPermCost_eq_sum]
  exact Finset.sum_le_sum fun _ _ ↦ le_max_right 0 _

/-- Aggregate lower bound on `lcisOptimalCost` in terms of `maxActivatedWeight W`. -/
theorem max_sub_maxActivatedWeight_le_lcisOptimalCost {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ : Fin n → ℝ) :
    max 0 ((∑ i, θ i * W.outWeight i) - maxActivatedWeight W) ≤ lcisOptimalCost W θ := by
  rw [le_lcisOptimalCost_iff_forall_lcisPermCost hW θ]; intro σ
  have hle : (∑ i, θ i * W.outWeight i) - maxActivatedWeight W ≤
      (∑ i, θ i * W.outWeight i) - ∑ i, activatedWeight W σ i :=
    sub_le_sub_left (sum_activatedWeight_le_maxActivatedWeight W σ) _
  exact (max_le_max_left 0 hle).trans (max_sub_sum_activatedWeight_le_lcisPermCost W θ σ)

/-- For a nonnegative weight matrix and `0 ≤ θ`, the LCIS cost of any permutation is at most the
full external activation energy `∑ i, θ i * W.outWeight i`. -/
theorem lcisPermCost_le_sum_mul_outWeight {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) {θ : Fin n → ℝ} (hθ : 0 ≤ θ) (σ : Equiv.Perm (Fin n)) :
    lcisPermCost W θ σ ≤ ∑ i, θ i * W.outWeight i := by
  rw [lcisPermCost_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ max_le (mul_nonneg (hθ i) (outWeight_nonneg hW i)) ?_
  linarith [activatedWeight_nonneg hW σ i]

/-- For a nonnegative weight matrix and `0 ≤ θ`, the optimal LCIS cost is at most
`∑ i, θ i * W.outWeight i`. -/
theorem lcisOptimalCost_le_sum_mul_outWeight {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) {θ : Fin n → ℝ} (hθ : 0 ≤ θ) :
    lcisOptimalCost W θ ≤ ∑ i, θ i * W.outWeight i :=
  (lcisOptimalCost_le_lcisPermCost hW θ 1).trans (lcisPermCost_le_sum_mul_outWeight hW hθ 1)

/-- When all off-diagonal entries of `W` vanish, no agent receives endogenous activation weight
from strictly preceding agents under any permutation `σ`. -/
theorem activatedWeight_eq_zero_of_offDiag_zero {W : Matrix (Fin n) (Fin n) ℝ}
    (hiso : ∀ i j, i ≠ j → W i j = 0) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    activatedWeight W σ i = 0 := by
  rw [activatedWeight_eq_sum_filter_lt]
  refine Finset.sum_eq_zero fun j hj ↦ hiso i j fun hij ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact (ne_of_lt hj) (hij ▸ rfl)

/-- Tightness of the upper energy bound on isolated agents: if `W` is nonnegative, `0 ≤ θ`, and
all off-diagonal weights vanish, then `lcisOptimalCost W θ = ∑ i, θ i * W.outWeight i`. -/
theorem lcisOptimalCost_eq_sum_of_offDiag_zero {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) {θ : Fin n → ℝ} (hθ : 0 ≤ θ)
    (hiso : ∀ i j, i ≠ j → W i j = 0) :
    lcisOptimalCost W θ = ∑ i, θ i * W.outWeight i := by
  refine le_antisymm (lcisOptimalCost_le_sum_mul_outWeight hW hθ) ?_
  rw [le_lcisOptimalCost_iff_forall_lcisPermCost hW θ]; intro σ; rw [lcisPermCost_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [activatedWeight_eq_zero_of_offDiag_zero hiso σ i, sub_zero]
  exact le_max_right 0 _

/-- Tightness of the lower energy bound when `θ i = 1` for every agent `i`. -/
theorem lcisOptimalCost_eq_of_forall_eq_one {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) {θ : Fin n → ℝ} (hθ : ∀ i, θ i = 1) :
    lcisOptimalCost W θ = (∑ i, W.outWeight i) - maxActivatedWeight W := by
  have hsum_eq : ∑ i, θ i * W.outWeight i = ∑ i, W.outWeight i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hθ i, one_mul]
  have hperm : ∀ σ : Equiv.Perm (Fin n),
      lcisPermCost W θ σ = (∑ i, W.outWeight i) - ∑ i, activatedWeight W σ i := fun σ ↦ by
    rw [lcisPermCost_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hθ i, one_mul, max_eq_right (sub_nonneg.mpr (activatedWeight_le_outWeight hW σ i))]
  refine le_antisymm ?_ ?_
  · obtain ⟨σ, hσ⟩ := exists_sum_activatedWeight_eq_maxActivatedWeight W
    calc lcisOptimalCost W θ ≤ lcisPermCost W θ σ := lcisOptimalCost_le_lcisPermCost hW θ σ
      _ = (∑ i, W.outWeight i) - maxActivatedWeight W := by rw [hperm σ, hσ]
  · calc (∑ i, W.outWeight i) - maxActivatedWeight W
        ≤ max 0 ((∑ i, θ i * W.outWeight i) - maxActivatedWeight W) := by
          rw [hsum_eq]; exact le_max_right 0 _
      _ ≤ lcisOptimalCost W θ := max_sub_maxActivatedWeight_le_lcisOptimalCost hW θ

/-- At unit thresholds `θ = 1`, `lcisOptimalCost W 1` equals
`(∑ i, W.outWeight i) - maxActivatedWeight W`. -/
theorem lcisOptimalCost_one_eq {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsNonnegWeightMatrix) :
    lcisOptimalCost W 1 = (∑ i, W.outWeight i) - maxActivatedWeight W :=
  lcisOptimalCost_eq_of_forall_eq_one hW (fun _ ↦ rfl)

/-- At unit thresholds `θ = 1`, `lcisOptimalCost W 1` attains the positive-part lower bound
`max 0 ((∑ i, W.outWeight i) - maxActivatedWeight W)`. -/
theorem lcisOptimalCost_one_eq_max {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsNonnegWeightMatrix) :
    lcisOptimalCost W 1 = max 0 ((∑ i, W.outWeight i) - maxActivatedWeight W) := by
  have h1 := lcisOptimalCost_one_eq hW
  rw [h1, max_eq_right (h1 ▸ lcisOptimalCost_nonneg hW 1)]

end SimpleEnergyBounds

/-! ### Sink strongly connected components, minimum positive weight, and `C^{max}` / `C^{min}` -/

section SinkComponentsAndIndices
variable {n : ℕ}

/-- The finite set of sink strongly connected components of `W.supportDigraph`. -/
@[expose]
noncomputable def sinkSCCFinset (W : Matrix (Fin n) (Fin n) ℝ) : Finset (W.supportDigraph).SCC :=
  (Set.toFinite {C : (W.supportDigraph).SCC | C.IsSink}).toFinset

/-- Definitional unfolding of `sinkSCCFinset`. -/
theorem sinkSCCFinset_def (W : Matrix (Fin n) (Fin n) ℝ) :
    sinkSCCFinset W = (Set.toFinite {C : (W.supportDigraph).SCC | C.IsSink}).toFinset := rfl

/-- Membership characterization for `sinkSCCFinset W`. -/
@[simp, grind =]
theorem mem_sinkSCCFinset_iff {W : Matrix (Fin n) (Fin n) ℝ} {C : (W.supportDigraph).SCC} :
    C ∈ sinkSCCFinset W ↔ C.IsSink := by simp [sinkSCCFinset]

/-- On a nonempty vertex set (`0 < n`), `W.supportDigraph` has at least one sink SCC. -/
theorem sinkSCCFinset_nonempty (hn : 0 < n) (W : Matrix (Fin n) (Fin n) ℝ) :
    (sinkSCCFinset W).Nonempty := by
  obtain ⟨S, hS, -⟩ := W.supportDigraph.exists_isSink_le (W.supportDigraph.toSCC ⟨0, hn⟩)
  exact ⟨S, mem_sinkSCCFinset_iff.mpr hS⟩

/-- The number `q_𝒢` of sink strongly connected components of `W.supportDigraph`. -/
@[expose] noncomputable def sinkCount (W : Matrix (Fin n) (Fin n) ℝ) : ℕ := (sinkSCCFinset W).card

/-- Definitional unfolding of `sinkCount`. -/
theorem sinkCount_def (W : Matrix (Fin n) (Fin n) ℝ) : sinkCount W = (sinkSCCFinset W).card := rfl

/-- The number of sink strongly connected components of `W.supportDigraph` never exceeds `n`. -/
theorem sinkCount_le_card (W : Matrix (Fin n) (Fin n) ℝ) : sinkCount W ≤ n := by
  calc sinkCount W = ∑ _ ∈ sinkSCCFinset W, 1 := by simp [sinkCount_def]
    _ ≤ ∑ C ∈ sinkSCCFinset W, C.finset.card := Finset.sum_le_sum fun C _ ↦ C.card_finset_pos
    _ = ((sinkSCCFinset W).biUnion Digraph.SCC.finset).card := by
        rw [Finset.card_biUnion]; exact fun _ _ _ _ hne ↦ Digraph.SCC.disjoint_finset_of_ne hne
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := Finset.card_fin n

/-- On a nonempty network (`0 < n`), `sinkCount W` is strictly positive. -/
theorem sinkCount_pos (hn : 0 < n) (W : Matrix (Fin n) (Fin n) ℝ) : 0 < sinkCount W :=
  (sinkSCCFinset_nonempty hn W).card_pos

/-- Aggregate minimum sink-activation cost `ρ = ∑_{C ∈ sinkSCCFinset W} min_{i ∈ C} (θ_i w_i)`. -/
@[expose] noncomputable def sinkMinCost (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) : ℝ :=
  ∑ C ∈ sinkSCCFinset W, C.finset.inf' C.finset_nonempty (fun i ↦ θ i * W.outWeight i)

/-- Definitional unfolding of `sinkMinCost`. -/
theorem sinkMinCost_def (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    sinkMinCost W θ =
      ∑ C ∈ sinkSCCFinset W, C.finset.inf' C.finset_nonempty (fun i ↦ θ i * W.outWeight i) := rfl

/-- When `W` is nonnegative and `0 ≤ θ`, `sinkMinCost W θ` is nonnegative. -/
theorem sinkMinCost_nonneg {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsNonnegWeightMatrix)
    {θ : Fin n → ℝ} (hθ : 0 ≤ θ) : 0 ≤ sinkMinCost W θ := by
  rw [sinkMinCost_def]
  refine Finset.sum_nonneg fun C _ ↦ ?_
  rw [Finset.le_inf'_iff]; exact fun i _ ↦ mul_nonneg (hθ i) (outWeight_nonneg hW i)

/-- The finite set of ordered pairs `(i, j) : Fin n × Fin n` with strictly positive weight
`0 < W i j`. -/
@[expose]
noncomputable def posWeightFinset (W : Matrix (Fin n) (Fin n) ℝ) : Finset (Fin n × Fin n) :=
  (Set.toFinite {p : Fin n × Fin n | 0 < W p.1 p.2}).toFinset

/-- Definitional unfolding of `posWeightFinset`. -/
theorem posWeightFinset_def (W : Matrix (Fin n) (Fin n) ℝ) :
    posWeightFinset W = (Set.toFinite {p : Fin n × Fin n | 0 < W p.1 p.2}).toFinset := rfl

/-- Membership characterization for `posWeightFinset W`. -/
@[simp, grind =]
theorem mem_posWeightFinset_iff {W : Matrix (Fin n) (Fin n) ℝ} {p : Fin n × Fin n} :
    p ∈ posWeightFinset W ↔ 0 < W p.1 p.2 := by simp [posWeightFinset]

/-- The minimum strictly positive entry `w` of `W`, defaulting to `0` when `W` has no positive
entries. -/
@[expose] noncomputable def minPosWeight (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : (posWeightFinset W).Nonempty then (posWeightFinset W).inf' h (fun p ↦ W p.1 p.2) else 0

/-- Definitional unfolding of `minPosWeight`. -/
theorem minPosWeight_def (W : Matrix (Fin n) (Fin n) ℝ) :
    minPosWeight W =
      if h : (posWeightFinset W).Nonempty then
        (posWeightFinset W).inf' h (fun p ↦ W p.1 p.2) else 0 := rfl

/-- `minPosWeight W` is always nonnegative. -/
theorem minPosWeight_nonneg (W : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ minPosWeight W := by
  rw [minPosWeight_def]; split_ifs with h
  · rw [Finset.le_inf'_iff]; exact fun p hp ↦ (mem_posWeightFinset_iff.mp hp).le
  · exact le_rfl

/-- Whenever `W` has at least one strictly positive entry, `0 < minPosWeight W`. -/
theorem minPosWeight_pos_of_exists_pos {W : Matrix (Fin n) (Fin n) ℝ} (h : ∃ i j, 0 < W i j) :
    0 < minPosWeight W := by
  obtain ⟨i, j, hij⟩ := h
  rw [minPosWeight_def]; split_ifs with hne
  · rw [Finset.lt_inf'_iff]; exact fun p hp ↦ mem_posWeightFinset_iff.mp hp
  · exact (hne ⟨(i, j), (mem_posWeightFinset_iff (p := (i, j))).mpr hij⟩).elim

/-- Every strictly positive entry `0 < W i j` is bounded below by `minPosWeight W`. -/
theorem minPosWeight_le_of_pos {W : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n} (h : 0 < W i j) :
    minPosWeight W ≤ W i j := by
  have hmem : (i, j) ∈ posWeightFinset W := (mem_posWeightFinset_iff (p := (i, j))).mpr h
  rw [minPosWeight_def]; split_ifs with hne
  · exact Finset.inf'_le (fun p : Fin n × Fin n ↦ W p.1 p.2) hmem
  · exact (hne ⟨(i, j), hmem⟩).elim

/-- On an unweighted matrix with at least one positive entry, `minPosWeight W = 1`. -/
theorem minPosWeight_eq_one_of_isUnweightedMatrix {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUnweightedMatrix W) (h : ∃ i j, 0 < W i j) : minPosWeight W = 1 := by
  obtain ⟨i, j, hij⟩ := h
  have hmem : (i, j) ∈ posWeightFinset W := (mem_posWeightFinset_iff (p := (i, j))).mpr hij
  rw [minPosWeight_def]; split_ifs with hne
  · refine le_antisymm ?_ ?_
    · have hij1 : W i j = 1 := by
        rcases (isUnweightedMatrix_iff.mp hW) i j with h0 | h1
        · linarith
        · exact h1
      exact hij1 ▸ Finset.inf'_le (fun p : Fin n × Fin n ↦ W p.1 p.2) hmem
    · rw [Finset.le_inf'_iff]; intro p hp
      have hp_pos : 0 < W p.1 p.2 := mem_posWeightFinset_iff.mp hp
      rcases (isUnweightedMatrix_iff.mp hW) p.1 p.2 with h0 | h1 <;> linarith
  · exact (hne ⟨(i, j), hmem⟩).elim

/-- Predicate characterizing a set `vStar` of sink-component minimizers `𝒱* = {i*_1, …, i*_q}`:
every element of `vStar` lies in a sink SCC of `W.supportDigraph`, each sink SCC contains a unique
representative in `vStar`, and each representative minimizes `θ i * W.outWeight i` over its SCC. -/
@[expose]
def IsSinkMinimizerSet (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (vStar : Finset (Fin n)) : Prop :=
  (∀ i ∈ vStar, (W.supportDigraph.toSCC i).IsSink) ∧
  (∀ C ∈ sinkSCCFinset W, ∃! i, i ∈ vStar ∧ W.supportDigraph.toSCC i = C) ∧
  (∀ i ∈ vStar, ∀ j ∈ (W.supportDigraph.toSCC i).finset,
    θ i * W.outWeight i ≤ θ j * W.outWeight j)

/-- Definitional unfolding of `IsSinkMinimizerSet`. -/
theorem isSinkMinimizerSet_def (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (vStar : Finset (Fin n)) :
    IsSinkMinimizerSet W θ vStar ↔
      (∀ i ∈ vStar, (W.supportDigraph.toSCC i).IsSink) ∧
      (∀ C ∈ sinkSCCFinset W, ∃! i, i ∈ vStar ∧ W.supportDigraph.toSCC i = C) ∧
      (∀ i ∈ vStar, ∀ j ∈ (W.supportDigraph.toSCC i).finset,
        θ i * W.outWeight i ≤ θ j * W.outWeight j) := Iff.rfl

/-- Logical characterization of `IsSinkMinimizerSet`. -/
@[grind =]
theorem isSinkMinimizerSet_iff {W : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    {vStar : Finset (Fin n)} :
    IsSinkMinimizerSet W θ vStar ↔
      (∀ i ∈ vStar, (W.supportDigraph.toSCC i).IsSink) ∧
      (∀ C ∈ sinkSCCFinset W, ∃! i, i ∈ vStar ∧ W.supportDigraph.toSCC i = C) ∧
      (∀ i ∈ vStar, ∀ j ∈ (W.supportDigraph.toSCC i).finset,
        θ i * W.outWeight i ≤ θ j * W.outWeight j) := Iff.rfl

/-- A sink-minimizer set `vStar` satisfying `IsSinkMinimizerSet W θ vStar` always exists. -/
theorem exists_isSinkMinimizerSet (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    ∃ vStar : Finset (Fin n), IsSinkMinimizerSet W θ vStar := by
  classical
  let pick : (W.supportDigraph).SCC → Fin n := fun C ↦
    Classical.choose (C.finset.exists_min_image (fun i ↦ θ i * W.outWeight i) C.finset_nonempty)
  have hpick : ∀ C : (W.supportDigraph).SCC, pick C ∈ C.finset ∧
      ∀ j ∈ C.finset, θ (pick C) * W.outWeight (pick C) ≤ θ j * W.outWeight j :=
    fun C ↦ Classical.choose_spec
      (C.finset.exists_min_image (fun i ↦ θ i * W.outWeight i) C.finset_nonempty)
  have htoSCC : ∀ C : (W.supportDigraph).SCC, W.supportDigraph.toSCC (pick C) = C :=
    fun C ↦ Digraph.SCC.mem_finset.mp (hpick C).1
  refine ⟨(sinkSCCFinset W).image pick, ?_, ?_, ?_⟩
  · intro i hi; obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hi
    rw [htoSCC C]; exact mem_sinkSCCFinset_iff.mp hC
  · intro C hC
    refine ⟨pick C, ⟨Finset.mem_image_of_mem pick hC, htoSCC C⟩, ?_⟩
    rintro i ⟨hi, rfl⟩; obtain ⟨C', -, rfl⟩ := Finset.mem_image.mp hi; rw [htoSCC C']
  · intro i hi j hj; obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hi
    rw [htoSCC C] at hj; exact (hpick C).2 j hj

/-- Every sink-minimizer set `vStar` has cardinality equal to `sinkCount W`. -/
theorem IsSinkMinimizerSet.card_eq_sinkCount {W : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    {vStar : Finset (Fin n)} (hv : IsSinkMinimizerSet W θ vStar) :
    vStar.card = sinkCount W := by
  rw [sinkCount_def]
  refine Finset.card_bij (fun i _ ↦ W.supportDigraph.toSCC i)
    (fun i hi ↦ mem_sinkSCCFinset_iff.mpr (hv.1 i hi)) ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ heq
    obtain ⟨k, -, hk_uniq⟩ := hv.2.1 _ (mem_sinkSCCFinset_iff.mpr (hv.1 i₁ hi₁))
    exact (hk_uniq i₁ ⟨hi₁, rfl⟩).trans (hk_uniq i₂ ⟨hi₂, heq.symm⟩).symm
  · intro C hC; obtain ⟨i, ⟨hi, hCi⟩, -⟩ := hv.2.1 C hC; exact ⟨i, hi, hCi⟩

private lemma IsSinkMinimizerSet.sum_comp_eq {W : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    {vStar : Finset (Fin n)} (hv : IsSinkMinimizerSet W θ vStar) (g : ℝ → ℝ) :
    ∑ i ∈ vStar, g (θ i * W.outWeight i) =
      ∑ C ∈ sinkSCCFinset W,
        g (C.finset.inf' C.finset_nonempty (fun j ↦ θ j * W.outWeight j)) := by
  refine Finset.sum_bij (fun i _ ↦ W.supportDigraph.toSCC i)
    (fun i hi ↦ mem_sinkSCCFinset_iff.mpr (hv.1 i hi)) ?_ ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ heq
    obtain ⟨k, -, hk_uniq⟩ := hv.2.1 _ (mem_sinkSCCFinset_iff.mpr (hv.1 i₁ hi₁))
    exact (hk_uniq i₁ ⟨hi₁, rfl⟩).trans (hk_uniq i₂ ⟨hi₂, heq.symm⟩).symm
  · intro C hC; obtain ⟨i, ⟨hi, hCi⟩, -⟩ := hv.2.1 C hC; exact ⟨i, hi, hCi⟩
  · intro i hi; congr 1
    refine le_antisymm ?_
      (Finset.inf'_le (fun j ↦ θ j * W.outWeight j) (Digraph.SCC.mem_finset.mpr rfl))
    rw [Finset.le_inf'_iff]; exact hv.2.2 i hi

/-- Choice-free upper LCIS cost bound `C^{max}(𝒢, θ)` refined by sink strongly connected
components and the minimum positive weight `minPosWeight W`. -/
@[expose]
noncomputable def lcisCostMax (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) : ℝ :=
  sinkMinCost W θ +
    ((∑ i, max 0 (θ i * W.outWeight i - minPosWeight W)) -
      ∑ C ∈ sinkSCCFinset W,
        max 0 (C.finset.inf' C.finset_nonempty (fun i ↦ θ i * W.outWeight i) - minPosWeight W))

/-- Definitional unfolding of `lcisCostMax`. -/
theorem lcisCostMax_def (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    lcisCostMax W θ =
      sinkMinCost W θ +
        ((∑ i, max 0 (θ i * W.outWeight i - minPosWeight W)) -
          ∑ C ∈ sinkSCCFinset W,
            max 0 (C.finset.inf' C.finset_nonempty (fun i ↦ θ i * W.outWeight i) -
              minPosWeight W)) := rfl

/-- Choice-free lower LCIS cost bound `C^{min}(𝒢, θ)` refined by sink strongly connected
components and `maxActivatedWeight W`. -/
@[expose]
noncomputable def lcisCostMin (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) : ℝ :=
  sinkMinCost W θ + max 0 (((∑ i, θ i * W.outWeight i) - sinkMinCost W θ) - maxActivatedWeight W)

/-- Definitional unfolding of `lcisCostMin`. -/
theorem lcisCostMin_def (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    lcisCostMin W θ =
      sinkMinCost W θ +
        max 0 (((∑ i, θ i * W.outWeight i) - sinkMinCost W θ) - maxActivatedWeight W) := rfl

/-- Tie-breaking invariance of `lcisCostMax`: for every sink-minimizer set `vStar` satisfying
`IsSinkMinimizerSet W θ vStar`, `lcisCostMax W θ` equals
`sinkMinCost W θ + ∑ i ∈ Finset.univ \ vStar, max 0 (θ i * W.outWeight i - minPosWeight W)`. -/
theorem lcisCostMax_eq_of_isSinkMinimizerSet {W : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    {vStar : Finset (Fin n)} (hv : IsSinkMinimizerSet W θ vStar) :
    lcisCostMax W θ =
      sinkMinCost W θ +
        ∑ i ∈ Finset.univ \ vStar, max 0 (θ i * W.outWeight i - minPosWeight W) := by
  rw [lcisCostMax_def, ← hv.sum_comp_eq (fun x ↦ max 0 (x - minPosWeight W)),
    ← Finset.sum_sdiff (Finset.subset_univ vStar)]
  ring

/-- Tie-breaking invariance of `lcisCostMin`: for every sink-minimizer set `vStar` satisfying
`IsSinkMinimizerSet W θ vStar`, `lcisCostMin W θ` equals
`sinkMinCost W θ + max 0 ((∑ i ∈ Finset.univ \ vStar, θ i * W.outWeight i) - maxActivatedWeight W)`.
-/
theorem lcisCostMin_eq_of_isSinkMinimizerSet {W : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    {vStar : Finset (Fin n)} (hv : IsSinkMinimizerSet W θ vStar) :
    lcisCostMin W θ =
      sinkMinCost W θ +
        max 0 ((∑ i ∈ Finset.univ \ vStar, θ i * W.outWeight i) - maxActivatedWeight W) := by
  have hsum : ∑ i ∈ vStar, θ i * W.outWeight i = sinkMinCost W θ := by
    simpa [sinkMinCost_def] using hv.sum_comp_eq id
  have hsdiff : (∑ i, θ i * W.outWeight i) - sinkMinCost W θ =
      ∑ i ∈ Finset.univ \ vStar, θ i * W.outWeight i := by
    rw [← hsum, ← Finset.sum_sdiff (Finset.subset_univ vStar)]; ring
  rw [lcisCostMin_def, hsdiff]

end SinkComponentsAndIndices

/-! ### Greedy permutations, sink-minimizing greedy bounds, and `pathGraph 3` counterexample -/

section GreedyPermutations
variable {n : ℕ}

/-- An activation permutation `σ` is greedy for `W` if every agent after the first `sinkCount W`
positions has a positive-weight outgoing arc in `W.supportDigraph` to some strictly earlier agent
in `σ`. -/
@[expose]
def IsGreedyPerm (W : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ t : Fin n, sinkCount W ≤ (t : ℕ) → ∃ s : Fin n, s < t ∧ (W.supportDigraph).Adj (σ t) (σ s)

/-- Definitional unfolding of `IsGreedyPerm`. -/
theorem isGreedyPerm_def (W : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    IsGreedyPerm W σ ↔
      ∀ t : Fin n, sinkCount W ≤ (t : ℕ) →
        ∃ s : Fin n, s < t ∧ (W.supportDigraph).Adj (σ t) (σ s) := Iff.rfl

/-- Logical characterization of `IsGreedyPerm`. -/
@[grind =]
theorem isGreedyPerm_iff {W : Matrix (Fin n) (Fin n) ℝ} {σ : Equiv.Perm (Fin n)} :
    IsGreedyPerm W σ ↔
      ∀ t : Fin n, sinkCount W ≤ (t : ℕ) →
        ∃ s : Fin n, s < t ∧ (W.supportDigraph).Adj (σ t) (σ s) := Iff.rfl

private lemma card_filter_lt_sinkCount (W : Matrix (Fin n) (Fin n) ℝ) :
    (Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < sinkCount W)).card = sinkCount W := by
  have heq : Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < sinkCount W) =
      Finset.univ.map (Fin.castLEEmb (sinkCount_le_card W)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun ht ↦ ⟨⟨t.1, ht⟩, by ext; rfl⟩, fun ⟨s, hs⟩ ↦ hs ▸ s.isLt⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma IsGreedyPerm.exists_lt_sinkCount_of_isSink {W : Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n)} (hg : IsGreedyPerm W σ) {C : (W.supportDigraph).SCC}
    (hC : C.IsSink) :
    ∃ t : Fin n, (t : ℕ) < sinkCount W ∧ W.supportDigraph.toSCC (σ t) = C := by
  obtain ⟨v, hv⟩ := C.finset_nonempty
  let S : Finset (Fin n) := Finset.univ.filter (fun t : Fin n ↦ σ t ∈ C.finset)
  have hSne : S.Nonempty := ⟨σ.symm v, by simp [S, hv]⟩
  let t₀ : Fin n := S.min' hSne
  have ht₀_mem : σ t₀ ∈ C.finset := by simpa [S] using S.min'_mem hSne
  refine ⟨t₀, ?_, Digraph.SCC.mem_finset.mp ht₀_mem⟩
  by_contra hge
  obtain ⟨s, hst, hadj⟩ := hg t₀ (Nat.le_of_not_lt hge)
  have hs_car : σ s ∈ C.carrier := hC.mem_carrier_of_adj (Digraph.SCC.mem_finset.mp ht₀_mem) hadj
  have hs_S : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, Digraph.SCC.mem_finset.mpr hs_car⟩
  exact not_le_of_gt hst (S.min'_le s hs_S)

private lemma IsGreedyPerm.sink_bijection {W : Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n)} (hg : IsGreedyPerm W σ) :
    (∀ t : Fin n, (t : ℕ) < sinkCount W → (W.supportDigraph.toSCC (σ t)).IsSink) ∧
      (∀ s t : Fin n, (s : ℕ) < sinkCount W → (t : ℕ) < sinkCount W →
        W.supportDigraph.toSCC (σ s) = W.supportDigraph.toSCC (σ t) → s = t) := by
  classical
  let I₀ : Finset (Fin n) := Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < sinkCount W)
  have himg : I₀.image (fun t ↦ W.supportDigraph.toSCC (σ t)) = sinkSCCFinset W := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro C hC
      obtain ⟨t, ht, rfl⟩ := hg.exists_lt_sinkCount_of_isSink (mem_sinkSCCFinset_iff.mp hC)
      exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩, rfl⟩
    · calc (I₀.image (fun t ↦ W.supportDigraph.toSCC (σ t))).card ≤ I₀.card := Finset.card_image_le
        _ = sinkCount W := card_filter_lt_sinkCount W
        _ = (sinkSCCFinset W).card := rfl
  have hcard : (I₀.image (fun r ↦ W.supportDigraph.toSCC (σ r))).card = I₀.card := by
    rw [himg, ← sinkCount_def, card_filter_lt_sinkCount W]
  refine ⟨fun t ht ↦ ?_, fun s t hs ht heq ↦ ?_⟩
  · have hmem : W.supportDigraph.toSCC (σ t) ∈ sinkSCCFinset W := by
      rw [← himg]
      exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩, rfl⟩
    exact mem_sinkSCCFinset_iff.mp hmem
  · exact Finset.card_image_iff.mp hcard
      (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩) heq

/-- Under a greedy permutation `σ`, every position `t` with `(t : ℕ) < sinkCount W` lands in a
sink strongly connected component of `W.supportDigraph`. -/
theorem IsGreedyPerm.isSink_toSCC_of_lt {W : Matrix (Fin n) (Fin n) ℝ} {σ : Equiv.Perm (Fin n)}
    (hg : IsGreedyPerm W σ) {t : Fin n} (ht : (t : ℕ) < sinkCount W) :
    (W.supportDigraph.toSCC (σ t)).IsSink :=
  hg.sink_bijection.1 t ht

/-- Under a greedy permutation `σ`, distinct positions strictly below `sinkCount W` belong to
distinct sink strongly connected components. -/
theorem IsGreedyPerm.toSCC_injOn_lt {W : Matrix (Fin n) (Fin n) ℝ} {σ : Equiv.Perm (Fin n)}
    (hg : IsGreedyPerm W σ) {s t : Fin n} (hs : (s : ℕ) < sinkCount W) (ht : (t : ℕ) < sinkCount W)
    (heq : W.supportDigraph.toSCC (σ s) = W.supportDigraph.toSCC (σ t)) : s = t :=
  hg.sink_bijection.2 s t hs ht heq

/-- Every sink strongly connected component contains `σ t` for a unique index `t : Fin n`
satisfying `(t : ℕ) < sinkCount W`. -/
theorem IsGreedyPerm.existsUnique_lt_sinkCount {W : Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n)} (hg : IsGreedyPerm W σ) {C : (W.supportDigraph).SCC}
    (hC : C ∈ sinkSCCFinset W) :
    ∃! t : Fin n, (t : ℕ) < sinkCount W ∧ W.supportDigraph.toSCC (σ t) = C := by
  obtain ⟨t, ht, htC⟩ := hg.exists_lt_sinkCount_of_isSink (mem_sinkSCCFinset_iff.mp hC)
  exact ⟨t, ⟨ht, htC⟩, fun s ⟨hs, hsC⟩ ↦ hg.toSCC_injOn_lt hs ht (hsC.trans htC.symm)⟩

/-- On a nonnegative weight matrix, every greedy permutation `σ` has zero endogenous activated
weight `activatedWeight W σ (σ t) = 0` at each of its first `sinkCount W` positions. -/
theorem IsGreedyPerm.activatedWeight_eq_zero_of_lt {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) {σ : Equiv.Perm (Fin n)} (hg : IsGreedyPerm W σ) {t : Fin n}
    (ht : (t : ℕ) < sinkCount W) : activatedWeight W σ (σ t) = 0 := by
  rw [activatedWeight_apply_perm]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have hs_lt : (s : ℕ) < sinkCount W := lt_trans (Fin.lt_def.mp hs) ht
  have hnot_pos : ¬ 0 < W (σ t) (σ s) := fun hpos ↦
    (ne_of_lt hs) <| hg.toSCC_injOn_lt hs_lt ht <|
      (hg.isSink_toSCC_of_lt ht).mem_carrier_of_adj rfl ((Matrix.supportDigraph_adj W _ _).mpr hpos)
  exact le_antisymm (le_of_not_gt hnot_pos) (hW.apply_nonneg (σ t) (σ s))

/-- On a nonnegative weight matrix, every greedy permutation `σ` supplies at least `minPosWeight W`
of endogenous activation weight at every position `t` with `sinkCount W ≤ (t : ℕ)`. -/
theorem IsGreedyPerm.minPosWeight_le_activatedWeight_of_le {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) {σ : Equiv.Perm (Fin n)} (hg : IsGreedyPerm W σ) {t : Fin n}
    (ht : sinkCount W ≤ (t : ℕ)) : minPosWeight W ≤ activatedWeight W σ (σ t) := by
  obtain ⟨s, hst, hadj⟩ := hg t ht
  rw [activatedWeight_apply_perm]
  exact (minPosWeight_le_of_pos ((Matrix.supportDigraph_adj W _ _).mp hadj)).trans
    (Finset.single_le_sum (fun r _ ↦ hW.apply_nonneg (σ t) (σ r)) (by simp [hst]))

/-- On an unweighted matrix, every greedy permutation `σ` supplies at least `1` unit of endogenous
activation weight at every position `t` with `sinkCount W ≤ (t : ℕ)`. -/
theorem IsGreedyPerm.one_le_activatedWeight_of_le_of_isUnweightedMatrix
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUnweightedMatrix W) {σ : Equiv.Perm (Fin n)}
    (hg : IsGreedyPerm W σ) {t : Fin n} (ht : sinkCount W ≤ (t : ℕ)) :
    1 ≤ activatedWeight W σ (σ t) := by
  obtain ⟨s, hst, hadj⟩ := hg t ht
  have hpos : 0 < W (σ t) (σ s) := (Matrix.supportDigraph_adj W _ _).mp hadj
  have h1 : W (σ t) (σ s) = 1 := by
    rcases (isUnweightedMatrix_iff.mp hW) (σ t) (σ s) with h0 | h1
    · linarith
    · exact h1
  rw [activatedWeight_apply_perm, ← h1]
  exact Finset.single_le_sum (fun r _ ↦ hW.isNonnegWeightMatrix.apply_nonneg (σ t) (σ r))
    (by simp [hst])

/-- A greedy permutation `σ` is sink-minimizing for `(W, θ)` if each of its initial `sinkCount W`
agents minimizes `θ j * W.outWeight j` across its sink strongly connected component. -/
@[expose]
def IsSinkMinimizingGreedyPerm (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  IsGreedyPerm W σ ∧
    ∀ t : Fin n, (t : ℕ) < sinkCount W →
      ∀ j ∈ (W.supportDigraph.toSCC (σ t)).finset,
        θ (σ t) * W.outWeight (σ t) ≤ θ j * W.outWeight j

/-- Definitional unfolding of `IsSinkMinimizingGreedyPerm`. -/
theorem isSinkMinimizingGreedyPerm_def (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    IsSinkMinimizingGreedyPerm W θ σ ↔
      IsGreedyPerm W σ ∧
        ∀ t : Fin n, (t : ℕ) < sinkCount W →
          ∀ j ∈ (W.supportDigraph.toSCC (σ t)).finset,
            θ (σ t) * W.outWeight (σ t) ≤ θ j * W.outWeight j := Iff.rfl

/-- Logical characterization of `IsSinkMinimizingGreedyPerm`. -/
@[grind =]
theorem isSinkMinimizingGreedyPerm_iff {W : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    {σ : Equiv.Perm (Fin n)} :
    IsSinkMinimizingGreedyPerm W θ σ ↔
      IsGreedyPerm W σ ∧
        ∀ t : Fin n, (t : ℕ) < sinkCount W →
          ∀ j ∈ (W.supportDigraph.toSCC (σ t)).finset,
            θ (σ t) * W.outWeight (σ t) ≤ θ j * W.outWeight j := Iff.rfl

/-- Every sink-minimizing greedy permutation is greedy. -/
theorem IsSinkMinimizingGreedyPerm.isGreedyPerm {W : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    {σ : Equiv.Perm (Fin n)} (hσ : IsSinkMinimizingGreedyPerm W θ σ) : IsGreedyPerm W σ := hσ.1

/-- The image of `{t : Fin n | (t : ℕ) < sinkCount W}` under a sink-minimizing greedy permutation
`σ` forms a sink-minimizer set `IsSinkMinimizerSet W θ`. -/
theorem IsSinkMinimizingGreedyPerm.isSinkMinimizerSet_image {W : Matrix (Fin n) (Fin n) ℝ}
    {θ : Fin n → ℝ} {σ : Equiv.Perm (Fin n)} (hσ : IsSinkMinimizingGreedyPerm W θ σ) :
    IsSinkMinimizerSet W θ
      ((Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < sinkCount W)).image σ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
    exact hσ.1.isSink_toSCC_of_lt (Finset.mem_filter.mp ht).2
  · intro C hC
    obtain ⟨t, ⟨ht, htC⟩, ht_uniq⟩ := hσ.1.existsUnique_lt_sinkCount hC
    refine ⟨σ t, ⟨Finset.mem_image.mpr ⟨t, by simp [ht], rfl⟩, htC⟩, ?_⟩
    rintro i ⟨hi, hiC⟩; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi
    exact congrArg σ (ht_uniq s ⟨(Finset.mem_filter.mp hs).2, hiC⟩)
  · intro i hi j hj; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
    exact hσ.2 t (Finset.mem_filter.mp ht).2 j hj

private lemma exists_adj_mem_of_inter_sinkSCC {W : Matrix (Fin n) (Fin n) ℝ} {A : Finset (Fin n)}
    (hsink : ∀ C ∈ sinkSCCFinset W, ∃ a ∈ A, W.supportDigraph.toSCC a = C) (hcard : A.card < n) :
    ∃ u : Fin n, u ∉ A ∧ ∃ a ∈ A, (W.supportDigraph).Adj u a := by
  have hdiff : (Finset.univ \ A).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hle : n ≤ A.card := by simpa [Finset.card_fin] using Finset.card_le_card hemp
    omega
  obtain ⟨x, hx⟩ := hdiff
  obtain ⟨S, hS, hle⟩ := W.supportDigraph.exists_isSink_le (W.supportDigraph.toSCC x)
  obtain ⟨a₀, ha₀A, ha₀S⟩ := hsink S (mem_sinkSCCFinset_iff.mpr hS)
  have hstep : ∀ {y : Fin n}, Relation.ReflTransGen (W.supportDigraph).Adj y a₀ → y ∉ A →
      ∃ u : Fin n, u ∉ A ∧ ∃ a ∈ A, (W.supportDigraph).Adj u a := by
    intro y hya₀
    refine Relation.ReflTransGen.head_induction_on hya₀ (fun hyA ↦ (hyA ha₀A).elim) ?_
    intro b c hbc _ ih hbA
    by_cases hcA : c ∈ A
    · exact ⟨b, hbA, c, hcA, hbc⟩
    · exact ih hcA
  exact hstep (Digraph.toSCC_le_iff.mp (ha₀S.symm ▸ hle)) (Finset.mem_sdiff.mp hx).2

/-- For every weight matrix `W` and threshold vector `θ`, there exists a sink-minimizing greedy
activation permutation `σ`. -/
theorem exists_isSinkMinimizingGreedyPerm (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), IsSinkMinimizingGreedyPerm W θ σ := by
  obtain ⟨vStar, hv⟩ := exists_isSinkMinimizerSet W θ
  let q : ℕ := sinkCount W
  have hq_le : q ≤ n := sinkCount_le_card W
  let L₀ : List (Fin n) := vStar.toList
  have hL₀_nodup : L₀.Nodup := Finset.nodup_toList vStar
  have hL₀_len : L₀.length = q := by rw [Finset.length_toList, hv.card_eq_sinkCount]
  have hbuild : ∀ m : ℕ, q + m ≤ n →
      ∃ L : List (Fin n), L.Nodup ∧ L.length = q + m ∧ L₀ <+: L ∧
        ∀ (t : ℕ) (ht : t < L.length), q ≤ t →
          ∃ (s : ℕ) (hs : s < t),
            (W.supportDigraph).Adj (L[t]'ht) (L[s]'(lt_trans hs ht)) := by
    intro m; induction m with
    | zero =>
      exact fun _ ↦ ⟨L₀, hL₀_nodup, by omega, List.prefix_refl L₀, fun _ _ _ ↦ by omega⟩
    | succ m ih =>
      intro hqm
      obtain ⟨L, hnodup, hlen, hpref, hgreed⟩ := ih (by omega)
      let A : Finset (Fin n) := L.toFinset
      have hA_card : A.card < n := by rw [List.toFinset_card_of_nodup hnodup]; omega
      have hvA : vStar ⊆ A := fun x hx ↦
        List.mem_toFinset.mpr (hpref.subset ((Finset.mem_toList (s := vStar)).mpr hx))
      have hsinkA : ∀ C ∈ sinkSCCFinset W, ∃ a ∈ A, W.supportDigraph.toSCC a = C := fun C hC ↦ by
        obtain ⟨i, ⟨hi, hiC⟩, -⟩ := hv.2.1 C hC; exact ⟨i, hvA hi, hiC⟩
      obtain ⟨u, huA, a, haA, hadj⟩ := exists_adj_mem_of_inter_sinkSCC hsinkA hA_card
      have huL : u ∉ L := fun hu ↦ huA (List.mem_toFinset.mpr hu)
      obtain ⟨s, hs_lt, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp haA)
      have hpref' : L₀ <+: L ++ [u] := by
        obtain ⟨K, rfl⟩ := hpref; exact ⟨K ++ [u], (List.append_assoc L₀ K [u]).symm⟩
      refine ⟨L ++ [u], ?_, by simp [hlen, Nat.add_assoc], hpref', ?_⟩
      · rw [List.nodup_append]
        exact ⟨hnodup, List.nodup_singleton u, fun _ _ _ _ _ ↦ huL (by simp_all)⟩
      · intro t ht hqt
        have ht_le : t ≤ L.length := by rw [List.length_append, List.length_singleton] at ht; omega
        rcases eq_or_lt_of_le ht_le with rfl | ht_lt
        · exact ⟨s, hs_lt, by simpa [List.getElem_append_right (le_rfl : L.length ≤ L.length),
            List.getElem_append_left hs_lt] using hadj⟩
        · obtain ⟨s', hs'_lt, hadj'⟩ := hgreed t ht_lt hqt
          exact ⟨s', hs'_lt, by simpa [List.getElem_append_left ht_lt,
            List.getElem_append_left (lt_trans hs'_lt ht_lt)] using hadj'⟩
  obtain ⟨L, hnodup, hlen, hpref, hgreed⟩ := hbuild (n - q) (by omega)
  let f : Fin n → Fin n := fun t ↦ L[t.1]'(by omega)
  have hfinj : Function.Injective f := fun t₁ t₂ heq ↦ Fin.ext <|
    (hnodup.getElem_inj_iff (i := t₁.1) (j := t₂.1) (hi := by omega) (hj := by omega)).mp heq
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hσ_apply : ∀ t : Fin n, σ t = L[t.1]'(by omega) := fun _ ↦ rfl
  refine ⟨σ, fun t ht ↦ ?_, fun t ht j hj ↦ ?_⟩
  · obtain ⟨s, hs_lt, hadj⟩ := hgreed t.1 (by omega) ht
    exact ⟨⟨s, lt_trans hs_lt t.isLt⟩, Fin.lt_def.mpr hs_lt, by simpa [hσ_apply] using hadj⟩
  · obtain ⟨K, rfl⟩ := hpref
    have ht_L₀ : t.1 < L₀.length := hL₀_len ▸ ht
    have hmem : σ t ∈ vStar := by
      rw [hσ_apply, List.getElem_append_left ht_L₀]
      exact (Finset.mem_toList (s := vStar)).mp (List.getElem_mem ht_L₀)
    exact hv.2.2 (σ t) hmem j hj

/-- For every weight matrix `W`, there exists a greedy activation permutation `σ`. -/
theorem exists_isGreedyPerm (W : Matrix (Fin n) (Fin n) ℝ) :
    ∃ σ : Equiv.Perm (Fin n), IsGreedyPerm W σ :=
  let ⟨σ, hσ⟩ := exists_isSinkMinimizingGreedyPerm W 0; ⟨σ, hσ.1⟩

/-- Upper cost bound for sink-minimizing greedy permutations: when `W` has nonnegative weights and
`0 ≤ θ`, every sink-minimizing greedy permutation `σ` satisfies
`lcisPermCost W θ σ ≤ lcisCostMax W θ`. -/
theorem lcisPermCost_le_lcisCostMax_of_isSinkMinimizingGreedyPerm {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) {θ : Fin n → ℝ} (hθ : 0 ≤ θ) {σ : Equiv.Perm (Fin n)}
    (hσ : IsSinkMinimizingGreedyPerm W θ σ) : lcisPermCost W θ σ ≤ lcisCostMax W θ := by
  let I₀ : Finset (Fin n) := Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < sinkCount W)
  let vStar : Finset (Fin n) := I₀.image σ
  have hv : IsSinkMinimizerSet W θ vStar := hσ.isSinkMinimizerSet_image
  rw [lcisCostMax_eq_of_isSinkMinimizerSet hv, lcisPermCost_eq_sum,
    ← Equiv.sum_comp σ (fun i ↦ max 0 (θ i * W.outWeight i - activatedWeight W σ i)),
    ← Finset.sum_sdiff (Finset.subset_univ I₀)]
  have hfirst : ∑ t ∈ I₀, max 0 (θ (σ t) * W.outWeight (σ t) - activatedWeight W σ (σ t)) =
      sinkMinCost W θ := by
    have h1 : ∑ t ∈ I₀, max 0 (θ (σ t) * W.outWeight (σ t) - activatedWeight W σ (σ t)) =
        ∑ t ∈ I₀, θ (σ t) * W.outWeight (σ t) :=
      Finset.sum_congr rfl fun t ht ↦ by
        rw [hσ.1.activatedWeight_eq_zero_of_lt hW (Finset.mem_filter.mp ht).2, sub_zero]
        exact max_eq_right (mul_nonneg (hθ (σ t)) (outWeight_nonneg hW (σ t)))
    have hv_sum : ∑ i ∈ vStar, θ i * W.outWeight i = ∑ t ∈ I₀, θ (σ t) * W.outWeight (σ t) :=
      Finset.sum_image (f := fun i ↦ θ i * W.outWeight i) (fun _ _ _ _ h ↦ σ.injective h)
    rw [h1, ← hv_sum]; simpa [sinkMinCost_def] using hv.sum_comp_eq id
  have hrest : ∑ t ∈ Finset.univ \ I₀,
        max 0 (θ (σ t) * W.outWeight (σ t) - activatedWeight W σ (σ t)) ≤
      ∑ i ∈ Finset.univ \ vStar, max 0 (θ i * W.outWeight i - minPosWeight W) := by
    have himg : (Finset.univ \ I₀).image σ = Finset.univ \ vStar := by
      ext i; refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, vStar, Finset.mem_image,
          not_exists, not_and] at ht ⊢
        exact fun s hs hst ↦ ht (σ.injective hst ▸ hs)
      · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, vStar, Finset.mem_image,
          not_exists, not_and] at hi
        refine Finset.mem_image.mpr ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact fun hs ↦ hi (σ.symm i) hs (σ.apply_symm_apply i)
    rw [← himg, Finset.sum_image (f := fun i ↦ max 0 (θ i * W.outWeight i - minPosWeight W))
      (fun _ _ _ _ h ↦ σ.injective h)]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, I₀, Finset.mem_filter, not_lt] at ht
    exact max_le_max_left 0 (sub_le_sub_left (hσ.1.minPosWeight_le_activatedWeight_of_le hW ht) _)
  linarith

end GreedyPermutations

/-! ### Sink-refined lower and upper bounds on `lcisOptimalCost` -/

section BasicBounds
variable {n : ℕ}

private noncomputable def firstSCCIndex (W : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (C : (W.supportDigraph).SCC) : Fin n :=
  let S : Finset (Fin n) := Finset.univ.filter (fun t : Fin n ↦ σ t ∈ C.finset)
  S.min' (let ⟨v, hv⟩ := C.finset_nonempty; ⟨σ.symm v, by simp [S, hv]⟩)

private lemma mem_finset_firstSCCIndex (W : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (C : (W.supportDigraph).SCC) :
    σ (firstSCCIndex W σ C) ∈ C.finset := by
  have hmem := Finset.min'_mem (Finset.univ.filter (fun t : Fin n ↦ σ t ∈ C.finset))
    (let ⟨v, hv⟩ := C.finset_nonempty; ⟨σ.symm v, by simp [hv]⟩)
  simpa [firstSCCIndex] using hmem

private lemma toSCC_firstSCCIndex (W : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (C : (W.supportDigraph).SCC) :
    W.supportDigraph.toSCC (σ (firstSCCIndex W σ C)) = C :=
  Digraph.SCC.mem_finset.mp (mem_finset_firstSCCIndex W σ C)

private lemma firstSCCIndex_injective (W : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    Function.Injective (firstSCCIndex W σ) := fun C₁ C₂ heq ↦ by
  rw [← toSCC_firstSCCIndex W σ C₁, ← toSCC_firstSCCIndex W σ C₂, heq]

private lemma activatedWeight_firstSCCIndex_eq_zero {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (σ : Equiv.Perm (Fin n)) {C : (W.supportDigraph).SCC}
    (hC : C.IsSink) : activatedWeight W σ (σ (firstSCCIndex W σ C)) = 0 := by
  rw [activatedWeight_apply_perm]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have hs_not : σ s ∉ C.finset := fun hsC ↦
    not_lt_of_ge (Finset.min'_le (Finset.univ.filter (fun t : Fin n ↦ σ t ∈ C.finset)) s
      (by simp [hsC])) hs
  have hnot_pos : ¬ 0 < W (σ (firstSCCIndex W σ C)) (σ s) := fun hpos ↦
    hs_not <| Digraph.SCC.mem_finset.mpr <|
      hC.mem_carrier_of_adj (toSCC_firstSCCIndex W σ C) ((Matrix.supportDigraph_adj W _ _).mpr hpos)
  exact le_antisymm (le_of_not_gt hnot_pos) (hW.apply_nonneg _ _)

/-- Sink-refined lower bound on the optimal LCIS cost: for a nonnegative weight matrix `W` and
`0 ≤ θ`, `lcisCostMin W θ ≤ lcisOptimalCost W θ`. -/
theorem lcisCostMin_le_lcisOptimalCost {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) {θ : Fin n → ℝ} (hθ : 0 ≤ θ) :
    lcisCostMin W θ ≤ lcisOptimalCost W θ := by
  classical
  rw [le_lcisOptimalCost_iff_forall_lcisPermCost hW θ]; intro σ
  let T : Finset (Fin n) := (sinkSCCFinset W).image (firstSCCIndex W σ)
  rw [lcisPermCost_eq_sum,
    ← Equiv.sum_comp σ (fun i ↦ max 0 (θ i * W.outWeight i - activatedWeight W σ i)),
    ← Finset.sum_sdiff (Finset.subset_univ T)]
  have hT_eq : ∑ t ∈ T, max 0 (θ (σ t) * W.outWeight (σ t) - activatedWeight W σ (σ t)) =
      ∑ t ∈ T, θ (σ t) * W.outWeight (σ t) :=
    Finset.sum_congr rfl fun t ht ↦ by
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp ht
      rw [activatedWeight_firstSCCIndex_eq_zero hW σ (mem_sinkSCCFinset_iff.mp hC), sub_zero]
      exact max_eq_right (mul_nonneg (hθ _) (outWeight_nonneg hW _))
  rw [hT_eq]
  have hρ_le : sinkMinCost W θ ≤ ∑ t ∈ T, θ (σ t) * W.outWeight (σ t) := by
    rw [sinkMinCost_def, Finset.sum_image (fun _ _ _ _ h ↦ firstSCCIndex_injective W σ h)]
    exact Finset.sum_le_sum fun C _ ↦
      Finset.inf'_le (fun i ↦ θ i * W.outWeight i) (mem_finset_firstSCCIndex W σ C)
  have hrest_nonneg : 0 ≤ ∑ t ∈ Finset.univ \ T,
      max 0 (θ (σ t) * W.outWeight (σ t) - activatedWeight W σ (σ t)) :=
    Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  have hrest_sub : (∑ t ∈ Finset.univ \ T, θ (σ t) * W.outWeight (σ t)) -
        ∑ t ∈ Finset.univ \ T, activatedWeight W σ (σ t) ≤
      ∑ t ∈ Finset.univ \ T, max 0 (θ (σ t) * W.outWeight (σ t) - activatedWeight W σ (σ t)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun _ _ ↦ le_max_right 0 _
  have htot_θ : (∑ t ∈ Finset.univ \ T, θ (σ t) * W.outWeight (σ t)) +
      ∑ t ∈ T, θ (σ t) * W.outWeight (σ t) = ∑ i, θ i * W.outWeight i := by
    rw [Finset.sum_sdiff (Finset.subset_univ T)]
    exact Equiv.sum_comp σ (fun i ↦ θ i * W.outWeight i)
  have hact_le : ∑ t ∈ Finset.univ \ T, activatedWeight W σ (σ t) ≤ maxActivatedWeight W := by
    calc ∑ t ∈ Finset.univ \ T, activatedWeight W σ (σ t)
        ≤ ∑ t : Fin n, activatedWeight W σ (σ t) :=
          Finset.sum_le_univ_sum_of_nonneg fun t ↦ activatedWeight_nonneg hW σ (σ t)
      _ = ∑ i : Fin n, activatedWeight W σ i := Equiv.sum_comp σ (activatedWeight W σ)
      _ ≤ maxActivatedWeight W := sum_activatedWeight_le_maxActivatedWeight W σ
  rw [lcisCostMin_def, add_max]; refine max_le ?_ ?_ <;> linarith

/-- Sink-refined upper bound on the optimal LCIS cost: for a nonnegative weight matrix `W` and
`0 ≤ θ`, `lcisOptimalCost W θ ≤ lcisCostMax W θ`. -/
theorem lcisOptimalCost_le_lcisCostMax {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) {θ : Fin n → ℝ} (hθ : 0 ≤ θ) :
    lcisOptimalCost W θ ≤ lcisCostMax W θ := by
  obtain ⟨σ, hσ⟩ := exists_isSinkMinimizingGreedyPerm W θ
  exact (lcisOptimalCost_le_lcisPermCost hW θ σ).trans
    (lcisPermCost_le_lcisCostMax_of_isSinkMinimizingGreedyPerm hW hθ hσ)

/-- Two-sided sink-refined LCIS cost bounds: for a nonnegative weight matrix `W` and `0 ≤ θ`,
`lcisCostMin W θ ≤ lcisOptimalCost W θ ≤ lcisCostMax W θ`. -/
theorem lcisCostMin_le_lcisOptimalCost_le_lcisCostMax {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) {θ : Fin n → ℝ} (hθ : 0 ≤ θ) :
    lcisCostMin W θ ≤ lcisOptimalCost W θ ∧ lcisOptimalCost W θ ≤ lcisCostMax W θ :=
  ⟨lcisCostMin_le_lcisOptimalCost hW hθ, lcisOptimalCost_le_lcisCostMax hW hθ⟩

end BasicBounds

/-! ### Coincidence of bounds and optimal greedy characterization on unweighted graphs -/

section UnweightedLowThreshold
variable {n : ℕ}

/-- On any unweighted matrix `W` of order `n`, `maxActivatedWeight W` is at least
`n - sinkCount W`. -/
theorem card_sub_sinkCount_le_maxActivatedWeight_of_isUnweightedMatrix
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUnweightedMatrix W) :
    (n : ℝ) - (sinkCount W : ℝ) ≤ maxActivatedWeight W := by
  obtain ⟨σ, hg⟩ := exists_isGreedyPerm W
  let I₀ : Finset (Fin n) := Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < sinkCount W)
  have hcard : ((Finset.univ \ I₀).card : ℝ) = (n : ℝ) - (sinkCount W : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, card_filter_lt_sinkCount W,
      Nat.cast_sub (sinkCount_le_card W)]
  calc (n : ℝ) - (sinkCount W : ℝ) = ∑ _ ∈ Finset.univ \ I₀, (1 : ℝ) := by simp [← hcard]
    _ ≤ ∑ t ∈ Finset.univ \ I₀, activatedWeight W σ (σ t) := Finset.sum_le_sum fun t ht ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, I₀, Finset.mem_filter,
          not_lt] at ht
        exact hg.one_le_activatedWeight_of_le_of_isUnweightedMatrix hW ht
    _ ≤ ∑ t : Fin n, activatedWeight W σ (σ t) := Finset.sum_le_univ_sum_of_nonneg fun t ↦
          activatedWeight_nonneg hW.isNonnegWeightMatrix σ (σ t)
    _ = ∑ i : Fin n, activatedWeight W σ i := Equiv.sum_comp σ (activatedWeight W σ)
    _ ≤ maxActivatedWeight W := sum_activatedWeight_le_maxActivatedWeight W σ

/-- On an unweighted matrix `W` with `θ i * W.outWeight i ≤ 1` for every `i`,
`lcisCostMin W θ = sinkMinCost W θ`. -/
theorem lcisCostMin_eq_sinkMinCost_of_isUnweightedMatrix {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUnweightedMatrix W) {θ : Fin n → ℝ} (hdeg : ∀ i, θ i * W.outWeight i ≤ 1) :
    lcisCostMin W θ = sinkMinCost W θ := by
  obtain ⟨vStar, hv⟩ := exists_isSinkMinimizerSet W θ
  rw [lcisCostMin_eq_of_isSinkMinimizerSet hv]
  have hcard : ((Finset.univ \ vStar).card : ℝ) = (n : ℝ) - (sinkCount W : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hv.card_eq_sinkCount,
      Nat.cast_sub (sinkCount_le_card W)]
  have hsum_le : ∑ i ∈ Finset.univ \ vStar, θ i * W.outWeight i ≤ (n : ℝ) - (sinkCount W : ℝ) :=
    (Finset.sum_le_sum fun i _ ↦ hdeg i).trans_eq (by simp [← hcard])
  have hw_le := card_sub_sinkCount_le_maxActivatedWeight_of_isUnweightedMatrix hW
  rw [max_eq_left (by linarith), add_zero]

/-- On an unweighted matrix `W` with `θ i * W.outWeight i ≤ 1` for every `i`,
`lcisCostMax W θ = sinkMinCost W θ`. -/
theorem lcisCostMax_eq_sinkMinCost_of_isUnweightedMatrix {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUnweightedMatrix W) {θ : Fin n → ℝ} (hdeg : ∀ i, θ i * W.outWeight i ≤ 1) :
    lcisCostMax W θ = sinkMinCost W θ := by
  have hterm_zero : ∀ i : Fin n, max 0 (θ i * W.outWeight i - minPosWeight W) = 0 := fun i ↦ by
    by_cases hex : ∃ a b : Fin n, 0 < W a b
    · rw [minPosWeight_eq_one_of_isUnweightedMatrix hW hex]
      exact max_eq_left (by linarith [hdeg i])
    · push Not at hex
      have hw0 : W.outWeight i = 0 := by
        rw [Matrix.outWeight_def]
        exact Finset.sum_eq_zero fun j _ ↦
          le_antisymm (hex i j) (hW.isNonnegWeightMatrix.apply_nonneg i j)
      have hmin0 : minPosWeight W = 0 := by
        rw [minPosWeight_def]; split_ifs with hne
        · obtain ⟨p, hp⟩ := hne
          exact (not_lt_of_ge (hex p.1 p.2) (mem_posWeightFinset_iff.mp hp)).elim
        · rfl
      simp [hw0, hmin0]
  obtain ⟨vStar, hv⟩ := exists_isSinkMinimizerSet W θ
  rw [lcisCostMax_eq_of_isSinkMinimizerSet hv]; simp [hterm_zero]

/-- On an unweighted matrix `W` with `0 ≤ θ` and `θ i * W.outWeight i ≤ 1` for every `i`, the
optimal LCIS cost equals `sinkMinCost W θ`. -/
theorem lcisOptimalCost_eq_sinkMinCost_of_isUnweightedMatrix {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUnweightedMatrix W) {θ : Fin n → ℝ} (hθ : 0 ≤ θ)
    (hdeg : ∀ i, θ i * W.outWeight i ≤ 1) : lcisOptimalCost W θ = sinkMinCost W θ :=
  le_antisymm
    ((lcisOptimalCost_le_lcisCostMax hW.isNonnegWeightMatrix hθ).trans_eq
      (lcisCostMax_eq_sinkMinCost_of_isUnweightedMatrix hW hdeg))
    ((lcisCostMin_eq_sinkMinCost_of_isUnweightedMatrix hW hdeg).symm.trans_le
      (lcisCostMin_le_lcisOptimalCost hW.isNonnegWeightMatrix hθ))

/-- Coincidence of `lcisCostMin`, `lcisCostMax`, `lcisOptimalCost`, and `sinkMinCost` on any
unweighted matrix `W` satisfying `0 ≤ θ` and `∀ i, θ i * W.outWeight i ≤ 1`. -/
theorem lcisCostMin_eq_lcisCostMax_eq_lcisOptimalCost_eq_sinkMinCost
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUnweightedMatrix W) {θ : Fin n → ℝ} (hθ : 0 ≤ θ)
    (hdeg : ∀ i, θ i * W.outWeight i ≤ 1) :
    lcisCostMin W θ = sinkMinCost W θ ∧ lcisCostMax W θ = sinkMinCost W θ ∧
      lcisOptimalCost W θ = sinkMinCost W θ :=
  ⟨lcisCostMin_eq_sinkMinCost_of_isUnweightedMatrix hW hdeg,
    lcisCostMax_eq_sinkMinCost_of_isUnweightedMatrix hW hdeg,
    lcisOptimalCost_eq_sinkMinCost_of_isUnweightedMatrix hW hθ hdeg⟩

/-- On an unweighted matrix `W` with `0 ≤ θ` and `∀ i, θ i * W.outWeight i ≤ 1`, the LCIS cost of
any greedy permutation `σ` equals the sum of `θ (σ t) * W.outWeight (σ t)` over its initial
`sinkCount W` positions. -/
theorem lcisPermCost_eq_sum_of_isGreedyPerm_of_isUnweightedMatrix {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUnweightedMatrix W) {θ : Fin n → ℝ} (hθ : 0 ≤ θ)
    (hdeg : ∀ i, θ i * W.outWeight i ≤ 1) {σ : Equiv.Perm (Fin n)} (hg : IsGreedyPerm W σ) :
    lcisPermCost W θ σ =
      ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < sinkCount W),
        θ (σ t) * W.outWeight (σ t) := by
  let I₀ : Finset (Fin n) := Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < sinkCount W)
  rw [lcisPermCost_eq_sum,
    ← Equiv.sum_comp σ (fun i ↦ max 0 (θ i * W.outWeight i - activatedWeight W σ i)),
    ← Finset.sum_sdiff (Finset.subset_univ I₀)]
  have hrest : ∑ t ∈ Finset.univ \ I₀,
      max 0 (θ (σ t) * W.outWeight (σ t) - activatedWeight W σ (σ t)) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, I₀, Finset.mem_filter, not_lt] at ht
      exact max_eq_left
        (by linarith [hdeg (σ t), hg.one_le_activatedWeight_of_le_of_isUnweightedMatrix hW ht])
  have hfirst : ∑ t ∈ I₀, max 0 (θ (σ t) * W.outWeight (σ t) - activatedWeight W σ (σ t)) =
      ∑ t ∈ I₀, θ (σ t) * W.outWeight (σ t) :=
    Finset.sum_congr rfl fun t ht ↦ by
      rw [hg.activatedWeight_eq_zero_of_lt hW.isNonnegWeightMatrix (Finset.mem_filter.mp ht).2,
        sub_zero]
      exact max_eq_right (mul_nonneg (hθ (σ t)) (outWeight_nonneg hW.isNonnegWeightMatrix (σ t)))
  rw [hrest, hfirst, zero_add]

/-- On an unweighted matrix `W` with `0 ≤ θ` and `∀ i, θ i * W.outWeight i ≤ 1`, every
sink-minimizing greedy permutation is optimal for the LCIS problem. -/
theorem mem_lcisOptimalPerms_of_isSinkMinimizingGreedyPerm {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUnweightedMatrix W) {θ : Fin n → ℝ} (hθ : 0 ≤ θ)
    (hdeg : ∀ i, θ i * W.outWeight i ≤ 1) {σ : Equiv.Perm (Fin n)}
    (hσ : IsSinkMinimizingGreedyPerm W θ σ) : σ ∈ lcisOptimalPerms W θ := by
  rw [mem_lcisOptimalPerms_iff_lcisPermCost_eq hW.isNonnegWeightMatrix θ σ]
  refine le_antisymm ?_ (lcisOptimalCost_le_lcisPermCost hW.isNonnegWeightMatrix θ σ)
  calc lcisPermCost W θ σ ≤ lcisCostMax W θ :=
        lcisPermCost_le_lcisCostMax_of_isSinkMinimizingGreedyPerm hW.isNonnegWeightMatrix hθ hσ
    _ = sinkMinCost W θ := lcisCostMax_eq_sinkMinCost_of_isUnweightedMatrix hW hdeg
    _ = lcisOptimalCost W θ :=
        (lcisOptimalCost_eq_sinkMinCost_of_isUnweightedMatrix hW hθ hdeg).symm

/-- Sharp optimality characterization for greedy permutations on unweighted low-threshold graphs:
under `IsUnweightedMatrix W`, `0 ≤ θ`, `∀ i, θ i * W.outWeight i ≤ 1`, and `IsGreedyPerm W σ`,
`σ` belongs to `lcisOptimalPerms W θ` if and only if `IsSinkMinimizingGreedyPerm W θ σ`. -/
theorem mem_lcisOptimalPerms_iff_isSinkMinimizingGreedyPerm_of_isGreedyPerm
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUnweightedMatrix W) {θ : Fin n → ℝ} (hθ : 0 ≤ θ)
    (hdeg : ∀ i, θ i * W.outWeight i ≤ 1) {σ : Equiv.Perm (Fin n)} (hg : IsGreedyPerm W σ) :
    σ ∈ lcisOptimalPerms W θ ↔ IsSinkMinimizingGreedyPerm W θ σ := by
  refine ⟨fun hopt ↦ ⟨hg, ?_⟩, mem_lcisOptimalPerms_of_isSinkMinimizingGreedyPerm hW hθ hdeg⟩
  let I₀ : Finset (Fin n) := Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < sinkCount W)
  have hcost_eq : ∑ t ∈ I₀, θ (σ t) * W.outWeight (σ t) = sinkMinCost W θ := by
    rw [← lcisPermCost_eq_sum_of_isGreedyPerm_of_isUnweightedMatrix hW hθ hdeg hg,
      (mem_lcisOptimalPerms_iff_lcisPermCost_eq hW.isNonnegWeightMatrix θ σ).mp hopt,
      lcisOptimalCost_eq_sinkMinCost_of_isUnweightedMatrix hW hθ hdeg]
  have hρ_bij : sinkMinCost W θ = ∑ t ∈ I₀,
      (W.supportDigraph.toSCC (σ t)).finset.inf'
        (W.supportDigraph.toSCC (σ t)).finset_nonempty (fun j ↦ θ j * W.outWeight j) := by
    rw [sinkMinCost_def]
    refine (Finset.sum_bij (fun t _ ↦ W.supportDigraph.toSCC (σ t)) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · exact fun t ht ↦ mem_sinkSCCFinset_iff.mpr (hg.isSink_toSCC_of_lt (Finset.mem_filter.mp ht).2)
    · exact fun _ h₁ _ h₂ ↦
        hg.toSCC_injOn_lt (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
    · intro C hC; obtain ⟨t, ⟨ht, htC⟩, -⟩ := hg.existsUnique_lt_sinkCount hC
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩, htC⟩
  have hdiff_zero : ∑ t ∈ I₀, (θ (σ t) * W.outWeight (σ t) -
      (W.supportDigraph.toSCC (σ t)).finset.inf'
        (W.supportDigraph.toSCC (σ t)).finset_nonempty (fun j ↦ θ j * W.outWeight j)) = 0 := by
    rw [Finset.sum_sub_distrib, hcost_eq, hρ_bij, sub_self]
  have hterm_nonneg : ∀ t ∈ I₀, 0 ≤ θ (σ t) * W.outWeight (σ t) -
      (W.supportDigraph.toSCC (σ t)).finset.inf'
        (W.supportDigraph.toSCC (σ t)).finset_nonempty (fun j ↦ θ j * W.outWeight j) := fun _ _ ↦
    sub_nonneg.mpr (Finset.inf'_le (fun j ↦ θ j * W.outWeight j) (Digraph.SCC.mem_finset.mpr rfl))
  have hall_eq := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hdiff_zero
  intro t ht j hj
  have hzero := hall_eq t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
  have hinf := Finset.inf'_le (s := (W.supportDigraph.toSCC (σ t)).finset)
    (fun k ↦ θ k * W.outWeight k) hj
  linarith

/-- Concrete counterexample on `SimpleGraph.pathGraph 3` showing that a greedy permutation need
not satisfy `lcisPermCost W θ σ ≤ lcisCostMax W θ` or belong to `lcisOptimalPerms W θ` when its
initial sink representative does not minimize `θ i * W.outWeight i`. -/
theorem exists_pathGraph_three_greedy_gt_lcisCostMax_and_not_optimal :
    ∃ (θ : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)),
      IsUnweightedMatrix ((SimpleGraph.pathGraph 3).adjMatrix ℝ) ∧
      ((SimpleGraph.pathGraph 3).adjMatrix ℝ).IsSymm ∧
      (∀ i, (SimpleGraph.pathGraph 3).adjMatrix ℝ i i = 0) ∧
      (SimpleGraph.pathGraph 3).Connected ∧
      (∀ i, θ i ∈ Set.Ioc 0 1) ∧
      (∀ i, θ i * ((SimpleGraph.pathGraph 3).adjMatrix ℝ).outWeight i ≤ 1) ∧
      IsGreedyPerm ((SimpleGraph.pathGraph 3).adjMatrix ℝ) σ ∧
      lcisPermCost ((SimpleGraph.pathGraph 3).adjMatrix ℝ) θ σ = 1 ∧
      lcisCostMax ((SimpleGraph.pathGraph 3).adjMatrix ℝ) θ = 1 / 2 ∧
      lcisOptimalCost ((SimpleGraph.pathGraph 3).adjMatrix ℝ) θ = 1 / 2 ∧
      lcisCostMax ((SimpleGraph.pathGraph 3).adjMatrix ℝ) θ <
        lcisPermCost ((SimpleGraph.pathGraph 3).adjMatrix ℝ) θ σ ∧
      σ ∉ lcisOptimalPerms ((SimpleGraph.pathGraph 3).adjMatrix ℝ) θ := by
  let G := SimpleGraph.pathGraph 3
  let W : Matrix (Fin 3) (Fin 3) ℝ := G.adjMatrix ℝ
  let θ : Fin 3 → ℝ := fun _ ↦ 1 / 2
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hW : IsUnweightedMatrix W := isUnweightedMatrix_adjMatrix G
  have hθ0 : 0 ≤ θ := fun _ ↦ by norm_num [θ]
  have hadj01 : G.Adj 0 1 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  have hadj12 : G.Adj 1 2 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  have hnadj02 : ¬ G.Adj 0 2 := by rw [SimpleGraph.pathGraph_adj]; decide
  have hw0 : W.outWeight 0 = 1 := by
    rw [Matrix.outWeight_def, Fin.sum_univ_three]
    simp [W, SimpleGraph.adjMatrix_apply, hadj01, hnadj02]
  have hw1 : W.outWeight 1 = 2 := by
    rw [Matrix.outWeight_def, Fin.sum_univ_three]
    norm_num [W, SimpleGraph.adjMatrix_apply, hadj01.symm, hadj12]
  have hw2 : W.outWeight 2 = 1 := by
    rw [Matrix.outWeight_def, Fin.sum_univ_three]
    have hnadj20 : ¬ G.Adj 2 0 := fun h ↦ hnadj02 h.symm
    simp [W, SimpleGraph.adjMatrix_apply, hnadj20, hadj12.symm]
  have hdeg : ∀ i : Fin 3, θ i * W.outWeight i ≤ 1 := fun i ↦ by
    fin_cases i <;> norm_num [θ, hw0, hw1, hw2]
  have hd01 : (W.supportDigraph).Adj 0 1 := by
    rw [Matrix.supportDigraph_adj]; simp [W, SimpleGraph.adjMatrix_apply, hadj01]
  have hd10 : (W.supportDigraph).Adj 1 0 := by
    rw [Matrix.supportDigraph_adj]; simp [W, SimpleGraph.adjMatrix_apply, hadj01.symm]
  have hd12 : (W.supportDigraph).Adj 1 2 := by
    rw [Matrix.supportDigraph_adj]; simp [W, SimpleGraph.adjMatrix_apply, hadj12]
  have hd21 : (W.supportDigraph).Adj 2 1 := by
    rw [Matrix.supportDigraph_adj]; simp [W, SimpleGraph.adjMatrix_apply, hadj12.symm]
  have hsymmW : W.IsSymm := G.isSymm_adjMatrix
  have hsymmD : (W.supportDigraph).IsSymmetric := by
    rw [Digraph.isSymmetric_iff]; intro u v huv
    rw [Matrix.supportDigraph_adj] at huv ⊢; rwa [hsymmW.apply u v]
  have htoSCC : ∀ i : Fin 3, W.supportDigraph.toSCC i = W.supportDigraph.toSCC 0 := fun i ↦ by
    rw [Digraph.toSCC_eq_iff]; fin_cases i
    exacts [⟨.refl, .refl⟩, ⟨.single hd10, .single hd01⟩,
      ⟨(Relation.ReflTransGen.single hd21).tail hd10,
        (Relation.ReflTransGen.single hd01).tail hd12⟩]
  have hsinkFinset : sinkSCCFinset W = {W.supportDigraph.toSCC 0} := by
    ext C; rw [mem_sinkSCCFinset_iff, Finset.mem_singleton]
    refine ⟨fun _ ↦ ?_, fun hC ↦ hC ▸ Digraph.isSink_of_isSymmetric hsymmD _⟩
    obtain ⟨i, rfl⟩ := W.supportDigraph.toSCC_surjective C; exact htoSCC i
  have hq : sinkCount W = 1 := by rw [sinkCount_def, hsinkFinset, Finset.card_singleton]
  have hfin0 : (W.supportDigraph.toSCC 0).finset = Finset.univ := by ext i; simp [htoSCC i]
  have hρ : sinkMinCost W θ = 1 / 2 := by
    rw [sinkMinCost_def, hsinkFinset, Finset.sum_singleton]
    refine le_antisymm ?_ ?_
    · have h0mem : (0 : Fin 3) ∈ (W.supportDigraph.toSCC 0).finset := by rw [hfin0]; simp
      exact (Finset.inf'_le _ h0mem).trans_eq (by norm_num [θ, hw0])
    · rw [Finset.le_inf'_iff]; intro i _; fin_cases i <;> norm_num [θ, hw0, hw1, hw2]
  have hσ0 : σ 0 = 1 := Equiv.swap_apply_left 0 1
  have hσ1 : σ 1 = 0 := Equiv.swap_apply_right 0 1
  have hσ2 : σ 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hg : IsGreedyPerm W σ := fun t ht ↦ by
    rw [hq] at ht; fin_cases t
    · simp at ht
    · refine ⟨0, by decide, ?_⟩
      change (W.supportDigraph).Adj (σ 1) (σ 0); rw [hσ1, hσ0]; exact hd01
    · refine ⟨0, by decide, ?_⟩
      change (W.supportDigraph).Adj (σ 2) (σ 0); rw [hσ2, hσ0]; exact hd21
  have hcostσ : lcisPermCost W θ σ = 1 := by
    rw [lcisPermCost_eq_sum_of_isGreedyPerm_of_isUnweightedMatrix hW hθ0 hdeg hg, hq]
    have hfilt : Finset.univ.filter (fun t : Fin 3 ↦ (t : ℕ) < 1) = {0} := by decide
    rw [hfilt, Finset.sum_singleton, hσ0, hw1]; norm_num [θ]
  have hmax : lcisCostMax W θ = 1 / 2 :=
    (lcisCostMax_eq_sinkMinCost_of_isUnweightedMatrix hW hdeg).trans hρ
  have hopt : lcisOptimalCost W θ = 1 / 2 :=
    (lcisOptimalCost_eq_sinkMinCost_of_isUnweightedMatrix hW hθ0 hdeg).trans hρ
  refine ⟨θ, σ, hW, hsymmW, fun _ ↦ by simp, SimpleGraph.connected_pathGraph_add_one 2,
    fun _ ↦ by norm_num [θ], hdeg, hg, hcostσ, hmax, hopt, by linarith, ?_⟩
  rw [mem_lcisOptimalPerms_iff_lcisPermCost_eq hW.isNonnegWeightMatrix θ σ]; linarith

end UnweightedLowThreshold

/-! ### Directed acyclic graphs and zero-cost reverse topological permutations -/

section DirectedAcyclicGraphs
variable {n : ℕ}

/-- When `W.supportDigraph` is acyclic, every strongly connected component has singleton vertex
set `{v}`. -/
theorem finset_toSCC_eq_singleton_of_isAcyclic {W : Matrix (Fin n) (Fin n) ℝ}
    (hdag : (W.supportDigraph).IsAcyclic) (v : Fin n) :
    (W.supportDigraph.toSCC v).finset = {v} := by
  ext u
  rw [Digraph.SCC.mem_finset, Finset.mem_singleton, Digraph.toSCC_eq_iff]
  exact ⟨fun ⟨huv, hvu⟩ ↦ hdag.eq_of_reflTransGen huv hvu, fun huv ↦ huv ▸ ⟨.refl, .refl⟩⟩

/-- On a nonnegative weight matrix whose support digraph is acyclic, every vertex in a sink
strongly connected component has weighted out-degree `0`. -/
theorem outWeight_eq_zero_of_isSink_toSCC_of_isAcyclic {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (hdag : (W.supportDigraph).IsAcyclic) {v : Fin n}
    (hsink : (W.supportDigraph.toSCC v).IsSink) : W.outWeight v = 0 := by
  rw [Matrix.outWeight_def]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have hnot_pos : ¬ 0 < W v w := fun hpos ↦ by
    have hadj : (W.supportDigraph).Adj v w := (Matrix.supportDigraph_adj W v w).mpr hpos
    have hw_mem : w ∈ (W.supportDigraph.toSCC v).finset :=
      Digraph.SCC.mem_finset.mpr (hsink.mem_carrier_of_adj rfl hadj)
    rw [finset_toSCC_eq_singleton_of_isAcyclic hdag v, Finset.mem_singleton] at hw_mem
    exact hdag.isLoopless.not_adj_self v (hw_mem ▸ hadj)
  exact le_antisymm (le_of_not_gt hnot_pos) (hW.apply_nonneg v w)

/-- On a nonnegative weight matrix whose support digraph is acyclic, `sinkMinCost W θ = 0` for
every threshold vector `θ`. -/
theorem sinkMinCost_eq_zero_of_isAcyclic {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (hdag : (W.supportDigraph).IsAcyclic) (θ : Fin n → ℝ) :
    sinkMinCost W θ = 0 := by
  rw [sinkMinCost_def]
  refine Finset.sum_eq_zero fun C hC ↦ ?_
  obtain ⟨v, rfl⟩ := W.supportDigraph.toSCC_surjective C
  have hw0 := outWeight_eq_zero_of_isSink_toSCC_of_isAcyclic hW hdag (mem_sinkSCCFinset_iff.mp hC)
  have hsing := finset_toSCC_eq_singleton_of_isAcyclic hdag v
  refine le_antisymm ?_ ?_
  · exact (Finset.inf'_le (fun i ↦ θ i * W.outWeight i) (Digraph.SCC.mem_finset.mpr rfl)).trans_eq
      (by rw [hw0, mul_zero])
  · rw [Finset.le_inf'_iff]; intro i hi
    rw [hsing, Finset.mem_singleton] at hi; simp [hi, hw0]

/-- Every finite directed acyclic support digraph admits a reverse topological permutation `σ`
such that `0 < W (σ i) (σ j)` implies `j < i`. -/
theorem exists_perm_adj_imp_lt_of_isAcyclic {W : Matrix (Fin n) (Fin n) ℝ}
    (hdag : (W.supportDigraph).IsAcyclic) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, 0 < W (σ i) (σ j) → j < i := by
  obtain ⟨e, he⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hdag.reverse
  let τ : Equiv.Perm (Fin n) := e.trans (finCongr (Fintype.card_fin n))
  refine ⟨τ.symm, fun i j hpos ↦ ?_⟩
  have hadj : (W.supportDigraph).reverse.Adj (τ.symm j) (τ.symm i) :=
    (Digraph.reverse_adj _ _ _).mpr ((Matrix.supportDigraph_adj W _ _).mpr hpos)
  have hlt : e (τ.symm j) < e (τ.symm i) := he hadj
  have hj : (e (τ.symm j) : ℕ) = (j : ℕ) := by simp [τ]
  have hi : (e (τ.symm i) : ℕ) = (i : ℕ) := by simp [τ]
  exact Fin.lt_def.mpr (hj ▸ hi ▸ Fin.lt_def.mp hlt)

/-- On a nonnegative weight matrix, any reverse topological permutation `σ` satisfying
`∀ i j, 0 < W (σ i) (σ j) → j < i` delivers the full weighted out-degree
`activatedWeight W σ i = W.outWeight i` to every agent `i` upon its turn. -/
theorem activatedWeight_eq_outWeight_of_adj_imp_lt {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i j : Fin n, 0 < W (σ i) (σ j) → j < i) (i : Fin n) :
    activatedWeight W σ i = W.outWeight i := by
  rw [activatedWeight_eq_sum_filter_lt, Matrix.outWeight_def]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  by_contra hne
  have hpos : 0 < W (σ (σ.symm i)) (σ (σ.symm k)) := by
    simpa using lt_of_le_of_ne (hW.apply_nonneg i k) (Ne.symm hne)
  exact hk (hσ (σ.symm i) (σ.symm k) hpos)

/-- For a nonnegative weight matrix with `∀ i, θ i ≤ 1`, every reverse topological permutation `σ`
achieves zero LCIS intervention cost. -/
theorem lcisPermCost_eq_zero_of_adj_imp_lt {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) {θ : Fin n → ℝ} (hθ1 : ∀ i, θ i ≤ 1)
    {σ : Equiv.Perm (Fin n)} (hσ : ∀ i j : Fin n, 0 < W (σ i) (σ j) → j < i) :
    lcisPermCost W θ σ = 0 := by
  rw [lcisPermCost_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [activatedWeight_eq_outWeight_of_adj_imp_lt hW hσ i]
  exact max_eq_left (sub_nonpos.mpr (by nlinarith [hθ1 i, outWeight_nonneg hW i]))

/-- For a nonnegative weight matrix with `∀ i, θ i ≤ 1`, every reverse topological permutation `σ`
is an optimal LCIS activation permutation. -/
theorem mem_lcisOptimalPerms_of_adj_imp_lt {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) {θ : Fin n → ℝ} (hθ1 : ∀ i, θ i ≤ 1)
    {σ : Equiv.Perm (Fin n)} (hσ : ∀ i j : Fin n, 0 < W (σ i) (σ j) → j < i) :
    σ ∈ lcisOptimalPerms W θ := by
  rw [mem_lcisOptimalPerms_iff, lcisPermCost_eq_zero_of_adj_imp_lt hW hθ1 hσ]
  exact lcisPermCost_nonneg W θ

/-- When `W` is a nonnegative weight matrix whose support digraph is acyclic and `∀ i, θ i ≤ 1`,
the optimal LCIS intervention cost vanishes: `lcisOptimalCost W θ = 0`. -/
theorem lcisOptimalCost_eq_zero_of_isAcyclic {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (hdag : (W.supportDigraph).IsAcyclic) {θ : Fin n → ℝ}
    (hθ1 : ∀ i, θ i ≤ 1) : lcisOptimalCost W θ = 0 := by
  obtain ⟨σ, hσ⟩ := exists_perm_adj_imp_lt_of_isAcyclic hdag
  rw [← (mem_lcisOptimalPerms_iff_lcisPermCost_eq hW θ σ).mp
    (mem_lcisOptimalPerms_of_adj_imp_lt hW hθ1 hσ)]
  exact lcisPermCost_eq_zero_of_adj_imp_lt hW hθ1 hσ

end DirectedAcyclicGraphs

end Papers.arxiv_2609_17146
