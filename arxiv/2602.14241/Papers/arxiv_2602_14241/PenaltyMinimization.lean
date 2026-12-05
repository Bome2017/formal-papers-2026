module

/- Source paper attribution (adapted work):
Title: On the maximum sigma-irregularity of trees with given order and maximum degree
Authors: Milan Bašić
Source: arXiv:2602.14241 (v1), https://arxiv.org/abs/2602.14241
Copyright: Copyright (c) 2026 Milan Bašić
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import Papers.arxiv_2602_14241.Formulation
public import Papers.arxiv_2602_14241.SlackBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Penalty Function and Minimization for `n ≡ 0 [MOD Δ]`

Formalization of the tree penalty function $P(T)$, the small-degree edge lower bound away from
$(\Delta, \Delta)$ (`\label{lem:block-without-Delta}`), and the minimum penalty theorem and
uniqueness/parameter analysis for $\Delta \mid n$ (`\label{thm:Pmin-n0modDelta}`) from Section 4
of Milan Bašić, *On the maximum $\sigma$-irregularity of trees with given order and maximum
degree* (`main.tex`, `arXiv:2602.14241v1`).

## Main declarations

- **Penalty function and edge-sum bridge**: `sigmaDualSlack_comm`, `treePenalty`,
  `treePenalty_def`, `Iso.treePenalty_eq`, `treePenalty_nonneg`,
  `sigmaIndex_eq_dual_sub_treePenalty`, `treePenalty_pos_of_not_modEq_one`,
  `treePenalty_eq_edgeDegreeSum`, `sum_edgeFinset_subset_le_treePenalty`,
  `mul_edgeDegreePairCount_sigmaDualSlack_le_treePenalty`, `mul_le_treePenalty_of_forall_adj`.
- **Small-degree block without `(\Delta, \Delta)`**: `smallDegreeEdgeCount`,
  `smallDegreeEdgeCount_def`, `smallDegreeEdgeCount_mul_sigmaDualSlack_three_delta_le_treePenalty`,
  `lem_block_without_Delta`, `not_forall_gt_half_degreeCount_eq_zero`, and the concrete 8-vertex
  equality witness `blockWithoutDeltaWitness` (`isTree_blockWithoutDeltaWitness`,
  `blockWithoutDeltaWitness_props`).
- **Minimum penalty and unique parameters for `\Delta \mid n`**:
  `treePenalty_ge_sigmaDualSlack_self`, `dvd_card_of_edgeDegreePairCount_support`,
  `treePenalty_eq_sigmaDualSlack_self_iff`, `degreeCount_max_of_treePenalty_eq`,
  `degreeCount_two_of_treePenalty_eq`, `degreeCount_one_of_treePenalty_eq`,
  `degreeCount_eq_zero_of_treePenalty_eq`, `edgeDegreePairCount_one_max_of_treePenalty_eq`,
  `edgeDegreePairCount_two_max_of_treePenalty_eq`, `edgeDegreePairCount_max_max_of_treePenalty_eq`,
  `edgeDegreePairCount_one_max_pos_of_treePenalty_eq`,
  `edgeDegreePairCount_two_max_pos_iff_of_treePenalty_eq`.
- **`n = 2\Delta` double-star counterexample and `\sigma`-index bound**:
  `maxDegree_doubleStar_diag`, `doubleStar_treePenalty_eq_sigmaDualSlack_self`,
  `exists_treePenalty_eq_and_edgeDegreePairCount_two_max_eq_zero`,
  `sigmaIndex_le_dual_sub_slack_of_dvd`, `sigmaIndex_eq_dual_sub_slack_iff_of_dvd`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2602.14241v1`), Section 4
(lines 767–780 and 1086–1394):
- `\label{def:P(T)}` (lines 768–777): `treePenalty`, `treePenalty_nonneg`,
  `sigmaIndex_eq_dual_sub_treePenalty`.
- `\label{lem:block-without-Delta}` (lines 1092–1148): `smallDegreeEdgeCount`,
  `lem_block_without_Delta`, `not_forall_gt_half_degreeCount_eq_zero`, and the 8-vertex witness
  `blockWithoutDeltaWitness`.
- `\label{thm:Pmin-n0modDelta}` (lines 1240–1394): `treePenalty_ge_sigmaDualSlack_self`,
  `treePenalty_eq_sigmaDualSlack_self_iff`, `degreeCount_*_of_treePenalty_eq`,
  `edgeDegreePairCount_*_of_treePenalty_eq`,
  `exists_treePenalty_eq_and_edgeDegreePairCount_two_max_eq_zero`,
  `sigmaIndex_le_dual_sub_slack_of_dvd`, `sigmaIndex_eq_dual_sub_slack_iff_of_dvd`.

## Source notes and errata

- In `\label{lem:block-without-Delta}` (line 1104), the compiled source writes "$n_{i'} = 0$ for all
  $i' > t$" alongside "$T$ has maximum degree $\Delta$", whereas the proof explicitly uses
  intermediate degrees $t < i' < \Delta$ (since $n_\Delta \ge 1$ whenever $T$ has maximum degree
  $\Delta \ge 4$, as shown in `not_forall_gt_half_degreeCount_eq_zero`). Formalizing
  `lem_block_without_Delta` with `(Δ + 3) / 2 < i' → i' < Δ → T.degreeCount i' = 0` strictly
  generalizes the printed hypothesis while preserving the intended content.
- In `\label{thm:Pmin-n0modDelta}` (lines 1248–1254), the equality characterization asserts
  $m_{2,\Delta} > 0$. However, for every $\Delta \ge 4$ at $n = 2\Delta$, the balanced double star
  `doubleStar (Δ - 1) (Δ - 1)` is a tree of order $2\Delta$ and maximum degree $\Delta$ achieving
  $P(T) = F(\Delta, \Delta)$ with $m_{2,\Delta} = 0$
  (`doubleStar_treePenalty_eq_sigmaDualSlack_self`,
  `exists_treePenalty_eq_and_edgeDegreePairCount_two_max_eq_zero`). The repaired equivalence omits
  the strict requirement $m_{2,\Delta} > 0$ (`treePenalty_eq_sigmaDualSlack_self_iff`), and we
  prove `0 < T.edgeDegreePairCount 2 Δ ↔ 3 * Δ ≤ Fintype.card V`
  (`edgeDegreePairCount_two_max_pos_iff_of_treePenalty_eq`), while all six closed-form parameter
  identities hold unconditionally for $\Delta \mid n$.
-/

@[expose] public section

namespace Papers.arxiv_2602_14241

open SimpleGraph
open scoped Finset

/-! ### 1. Penalty Function `treePenalty` and Edge-Sum Bridge -/

section PenaltyBasics

/-- Symmetry of the dual slack `sigmaDualSlack Δ i j = sigmaDualSlack Δ j i`. -/
theorem sigmaDualSlack_comm (Δ i j : ℕ) :
    sigmaDualSlack Δ i j = sigmaDualSlack Δ j i := by
  rw [sigmaDualSlack_def, sigmaDualSlack_def]
  ring

/-- Dual-slack penalty function
$P(T) = \sum_{1 \le i \le j \le \Delta} F(i, j)\, m_{i, j}(T)$ associated with a finite simple
graph `T` and maximum-degree parameter `Δ`. -/
noncomputable def treePenalty (Δ : ℕ) {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] : ℝ :=
  ∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ,
    sigmaDualSlack Δ i j * (T.edgeDegreePairCount i j : ℝ)

/-- Definitional unfolding of `treePenalty`. -/
theorem treePenalty_def (Δ : ℕ) {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] :
    treePenalty Δ T =
      ∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ,
        sigmaDualSlack Δ i j * (T.edgeDegreePairCount i j : ℝ) := rfl

/-- Graph isomorphisms preserve `treePenalty`. -/
theorem Iso.treePenalty_eq {V W : Type*} [Fintype V] [Fintype W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (e : T₁ ≃g T₂) (Δ : ℕ) :
    treePenalty Δ T₁ = treePenalty Δ T₂ := by
  simp only [treePenalty_def, e.edgeDegreePairCount_eq]

/-- Nonnegativity of `treePenalty Δ T` whenever `4 ≤ Δ`. -/
theorem treePenalty_nonneg {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {Δ : ℕ} (hΔ : 4 ≤ Δ) : 0 ≤ treePenalty Δ T := by
  rw [treePenalty_def]
  refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
  have hi' := Finset.mem_Icc.mp hi
  have hj' := Finset.mem_Icc.mp hj
  exact mul_nonneg (sigmaDualSlack_nonneg hΔ hi'.1 hj'.1 hj'.2) (Nat.cast_nonneg _)

/-- Dual-penalty decomposition of `T.sigmaIndex` in terms of `treePenalty Δ T` for any nontrivial
finite tree `T` with `T.maxDegree ≤ Δ`. -/
theorem sigmaIndex_eq_dual_sub_treePenalty {V : Type*} [Fintype V] [Nontrivial V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Δ : ℕ} (hT : T.IsTree) (hB : T.maxDegree ≤ Δ) :
    T.sigmaIndex =
      (Fintype.card V : ℝ) * sigmaDualLambda Δ +
        ((Fintype.card V : ℝ) - 1) * sigmaDualMu Δ - treePenalty Δ T :=
  sigmaIndex_eq_dual_sub_penalty_of_isTree hT hB

/-- Strict positivity of `treePenalty Δ T` whenever `|V| ≢ 1 [MOD Δ]` (`4 ≤ Δ`) for any nontrivial
finite tree `T` with `T.maxDegree ≤ Δ`. -/
theorem treePenalty_pos_of_not_modEq_one {V : Type*} [Fintype V] [Nontrivial V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree)
    (hB : T.maxDegree ≤ Δ) (hnot : ¬ (Fintype.card V ≡ 1 [MOD Δ])) :
    0 < treePenalty Δ T := by
  have hlt := sigmaIndex_lt_dual_of_not_modEq_one hΔ hT hB hnot
  rw [sigmaIndex_eq_dual_sub_treePenalty hT hB] at hlt
  linarith

/-- Grouped-edge identity equating `treePenalty Δ T` with `T.edgeDegreeSum` weighted by
`sigmaDualSlack Δ` whenever `T.maxDegree ≤ Δ`. -/
theorem treePenalty_eq_edgeDegreeSum {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ : ℕ} (hB : T.maxDegree ≤ Δ) :
    treePenalty Δ T = T.edgeDegreeSum (sigmaDualSlack Δ) (sigmaDualSlack_comm Δ) := by
  rw [treePenalty_def, T.edgeDegreeSum_eq_sum_edgeDegreePairCount hB (sigmaDualSlack Δ)
    (sigmaDualSlack_comm Δ)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma adj_sigmaDualSlack_nonneg {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hB : T.maxDegree ≤ Δ) {u v : V}
    (huv : T.Adj u v) : 0 ≤ sigmaDualSlack Δ (T.degree u) (T.degree v) := by
  have hu1 : 1 ≤ T.degree u := (T.degree_pos_iff_exists_adj u).mpr ⟨v, huv⟩
  have hv1 : 1 ≤ T.degree v := (T.degree_pos_iff_exists_adj v).mpr ⟨u, huv.symm⟩
  have huΔ : T.degree u ≤ Δ := (T.degree_le_maxDegree u).trans hB
  have hvΔ : T.degree v ≤ Δ := (T.degree_le_maxDegree v).trans hB
  rcases le_total (T.degree u) (T.degree v) with huv_d | hvu_d
  · exact sigmaDualSlack_nonneg hΔ hu1 huv_d hvΔ
  · rw [sigmaDualSlack_comm]
    exact sigmaDualSlack_nonneg hΔ hv1 hvu_d huΔ

/-- Sum of `sigmaDualSlack Δ` over any edge subset `S ⊆ T.edgeFinset` is bounded above by
`treePenalty Δ T`. -/
theorem sum_edgeFinset_subset_le_treePenalty {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hB : T.maxDegree ≤ Δ)
    (S : Finset (Sym2 V)) (hS : S ⊆ T.edgeFinset) :
    (∑ e ∈ S, Sym2.lift ⟨fun u v ↦ sigmaDualSlack Δ (T.degree u) (T.degree v),
      fun _ _ ↦ sigmaDualSlack_comm Δ _ _⟩ e) ≤ treePenalty Δ T := by
  rw [treePenalty_eq_edgeDegreeSum hB, edgeDegreeSum_def, edgeWeightSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg hS fun e he _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => exact adj_sigmaDualSlack_nonneg hΔ hB (T.mem_edgeFinset.mp he)

/-- Single-pair lower bound: for `4 ≤ Δ` and `1 ≤ i ≤ j ≤ Δ`, the `(i, j)` penalty contribution
never exceeds `treePenalty Δ T`. -/
theorem mul_edgeDegreePairCount_sigmaDualSlack_le_treePenalty {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Δ i j : ℕ} (hΔ : 4 ≤ Δ) (hi1 : 1 ≤ i)
    (hij : i ≤ j) (hjΔ : j ≤ Δ) :
    (T.edgeDegreePairCount i j : ℝ) * sigmaDualSlack Δ i j ≤ treePenalty Δ T := by
  have hi_mem : i ∈ Finset.Icc 1 Δ := Finset.mem_Icc.mpr ⟨hi1, hij.trans hjΔ⟩
  have hj_mem : j ∈ Finset.Icc i Δ := Finset.mem_Icc.mpr ⟨hij, hjΔ⟩
  have hinner_nn : ∀ i' ∈ Finset.Icc 1 Δ,
      0 ≤ ∑ j' ∈ Finset.Icc i' Δ,
        sigmaDualSlack Δ i' j' * (T.edgeDegreePairCount i' j' : ℝ) := by
    intro i' hi'
    refine Finset.sum_nonneg fun j' hj' ↦ ?_
    have hi'' := Finset.mem_Icc.mp hi'
    have hj'' := Finset.mem_Icc.mp hj'
    exact mul_nonneg (sigmaDualSlack_nonneg hΔ hi''.1 hj''.1 hj''.2) (Nat.cast_nonneg _)
  have hj_nn : ∀ j' ∈ Finset.Icc i Δ,
      0 ≤ sigmaDualSlack Δ i j' * (T.edgeDegreePairCount i j' : ℝ) := by
    intro j' hj'
    have hj'' := Finset.mem_Icc.mp hj'
    exact mul_nonneg (sigmaDualSlack_nonneg hΔ hi1 hj''.1 hj''.2) (Nat.cast_nonneg _)
  have h1 :
      sigmaDualSlack Δ i j * (T.edgeDegreePairCount i j : ℝ) ≤
        ∑ j' ∈ Finset.Icc i Δ, sigmaDualSlack Δ i j' * (T.edgeDegreePairCount i j' : ℝ) :=
    Finset.single_le_sum hj_nn hj_mem
  have h2 :
      (∑ j' ∈ Finset.Icc i Δ, sigmaDualSlack Δ i j' * (T.edgeDegreePairCount i j' : ℝ)) ≤
        treePenalty Δ T := by
    rw [treePenalty_def]
    exact Finset.single_le_sum hinner_nn hi_mem
  linarith

/-- Vertex-neighborhood penalty bound: if every edge incident to `v` has dual slack at least `c`,
then `T.degree v * c ≤ treePenalty Δ T`. -/
theorem mul_le_treePenalty_of_forall_adj {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hB : T.maxDegree ≤ Δ) (v : V) {c : ℝ}
    (hc : ∀ w, T.Adj v w → c ≤ sigmaDualSlack Δ (T.degree v) (T.degree w)) :
    (T.degree v : ℝ) * c ≤ treePenalty Δ T := by
  classical
  let S : Finset (Sym2 V) := (T.neighborFinset v).image fun w ↦ s(v, w)
  have hinj : Set.InjOn (fun w : V ↦ s(v, w)) (T.neighborFinset v : Set V) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [Finset.mem_coe, mem_neighborFinset] at hw₁ hw₂
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (T.ne_of_adj hw₂)
  have hcard : S.card = T.degree v := by
    rw [Finset.card_image_of_injOn hinj, card_neighborFinset_eq_degree]
  have hS_sub : S ⊆ T.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
    exact T.mem_edgeFinset.mpr ((T.mem_neighborFinset v w).mp hw)
  have hle_sum :
      (T.degree v : ℝ) * c ≤
        ∑ e ∈ S, Sym2.lift ⟨fun a b ↦ sigmaDualSlack Δ (T.degree a) (T.degree b),
          fun _ _ ↦ sigmaDualSlack_comm Δ _ _⟩ e := by
    have hconst : (T.degree v : ℝ) * c = ∑ _e ∈ S, c := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_le_sum fun e he ↦ ?_
    rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
    exact hc w ((T.mem_neighborFinset v w).mp hw)
  exact hle_sum.trans (sum_edgeFinset_subset_le_treePenalty hΔ hB S hS_sub)

end PenaltyBasics

/-! ### 2. Small-Degree Edge Block Without `(Δ, Δ)` Edges -/

section BlockWithoutDelta

/-- Total number of edges $E_{\le t}$ having both endpoint degrees in
`{1, ..., (Δ + 3) / 2}`. -/
def smallDegreeEdgeCount (Δ : ℕ) {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] : ℕ :=
  ∑ p ∈ Finset.Icc 1 ((Δ + 3) / 2),
    ∑ q ∈ Finset.Icc p ((Δ + 3) / 2), T.edgeDegreePairCount p q

/-- Definitional unfolding of `smallDegreeEdgeCount`. -/
theorem smallDegreeEdgeCount_def (Δ : ℕ) {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] :
    smallDegreeEdgeCount Δ T =
      ∑ p ∈ Finset.Icc 1 ((Δ + 3) / 2),
        ∑ q ∈ Finset.Icc p ((Δ + 3) / 2), T.edgeDegreePairCount p q := rfl

/-- Small-degree penalty contribution lower bound:
`smallDegreeEdgeCount Δ T * F(3, Δ) ≤ treePenalty Δ T`. -/
theorem smallDegreeEdgeCount_mul_sigmaDualSlack_three_delta_le_treePenalty {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) :
    (smallDegreeEdgeCount Δ T : ℝ) * sigmaDualSlack Δ 3 Δ ≤ treePenalty Δ T := by
  let t : ℕ := (Δ + 3) / 2
  have htΔ : t ≤ Δ := by omega
  have h1 :
      (smallDegreeEdgeCount Δ T : ℝ) * sigmaDualSlack Δ 3 Δ ≤
        ∑ p ∈ Finset.Icc 1 t, ∑ q ∈ Finset.Icc p t,
          sigmaDualSlack Δ p q * (T.edgeDegreePairCount p q : ℝ) := by
    rw [smallDegreeEdgeCount_def, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hp' := Finset.mem_Icc.mp hp
    have hq' := Finset.mem_Icc.mp hq
    have hslack := sigmaDualSlack_three_delta_le_of_le_half_plus_three hΔ hp'.1 hq'.1 hq'.2
    calc
      (T.edgeDegreePairCount p q : ℝ) * sigmaDualSlack Δ 3 Δ
          ≤ (T.edgeDegreePairCount p q : ℝ) * sigmaDualSlack Δ p q :=
            mul_le_mul_of_nonneg_left hslack (Nat.cast_nonneg _)
      _ = sigmaDualSlack Δ p q * (T.edgeDegreePairCount p q : ℝ) := mul_comm _ _
  have h2 :
      (∑ p ∈ Finset.Icc 1 t, ∑ q ∈ Finset.Icc p t,
          sigmaDualSlack Δ p q * (T.edgeDegreePairCount p q : ℝ)) ≤
        ∑ p ∈ Finset.Icc 1 Δ, ∑ q ∈ Finset.Icc p t,
          sigmaDualSlack Δ p q * (T.edgeDegreePairCount p q : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right htΔ) fun p _ _ ↦ ?_
    refine Finset.sum_nonneg fun q hq ↦ ?_
    have hq' := Finset.mem_Icc.mp hq
    have h1q : 1 ≤ p := (Finset.mem_Icc.mp ‹p ∈ Finset.Icc 1 Δ›).1
    exact mul_nonneg (sigmaDualSlack_nonneg hΔ h1q hq'.1 (hq'.2.trans htΔ)) (Nat.cast_nonneg _)
  have h3 :
      (∑ p ∈ Finset.Icc 1 Δ, ∑ q ∈ Finset.Icc p t,
          sigmaDualSlack Δ p q * (T.edgeDegreePairCount p q : ℝ)) ≤
        treePenalty Δ T := by
    rw [treePenalty_def]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right htΔ) fun q hq _ ↦ ?_
    have hp' := Finset.mem_Icc.mp hp
    have hq' := Finset.mem_Icc.mp hq
    exact mul_nonneg (sigmaDualSlack_nonneg hΔ hp'.1 hq'.1 hq'.2) (Nat.cast_nonneg _)
  exact h1.trans (h2.trans h3)

private lemma edgeDegreePairCount_eq_zero_of_degreeCount_right_eq_zero {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {i j : ℕ} (hj : T.degreeCount j = 0) :
    T.edgeDegreePairCount i j = 0 := by
  rw [edgeDegreePairCount_eq_zero_iff]
  intro u v _ ⟨_, hv⟩
  have hnot : j ∉ T.degreeSet := (T.degreeCount_eq_zero_iff_notMem_degreeSet j).mp hj
  exact hnot ((T.mem_degreeSet_iff j).mpr ⟨v, hv⟩)

/-- Literal intermediate-degree hypothesis typo check: no nonempty graph with `4 ≤ Δ` and
`T.maxDegree = Δ` can satisfy `∀ i', (Δ + 3) / 2 < i' → T.degreeCount i' = 0`. -/
theorem not_forall_gt_half_degreeCount_eq_zero {V : Type*} [Fintype V] [Nonempty V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hmax : T.maxDegree = Δ) :
    ¬ (∀ i', (Δ + 3) / 2 < i' → T.degreeCount i' = 0) := by
  intro hall
  have hpos := degreeCount_pos_of_maxDegree_eq hmax
  have hzero := hall Δ (by omega)
  omega

/-- Lower bound on the small-degree edge block in the absence of `(Δ, Δ)` edges and intermediate
degrees `((Δ + 3) / 2, Δ)` (`\label{lem:block-without-Delta}`): for `4 ≤ Δ`, a tree `T` of
order `n` divisible by `Δ` and `T.maxDegree = Δ` with `n_{i'} = 0` for `(Δ + 3)/2 < i' < Δ` and
`m_{Δ, Δ} = 0` satisfies `Δ - 1 ≤ smallDegreeEdgeCount Δ T`. -/
theorem lem_block_without_Delta {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree) (hmax : T.maxDegree = Δ)
    (hdvd : Δ ∣ Fintype.card V) (hmid : ∀ i', (Δ + 3) / 2 < i' → i' < Δ → T.degreeCount i' = 0)
    (hmΔ : T.edgeDegreePairCount Δ Δ = 0) :
    Δ - 1 ≤ smallDegreeEdgeCount Δ T := by
  let t : ℕ := (Δ + 3) / 2
  have htΔ : t < Δ := by omega
  have h1t : 1 ≤ t := by omega
  let x : ℕ := ∑ k ∈ Finset.Ico 1 Δ, T.edgeDegreePairCount k Δ
  have hx : x = Δ * T.degreeCount Δ := by
    have hrow := tree_sum_Ico_edgeDegreePairCount_max_eq_mul_degreeCount
      (T := T) (by omega : 1 ≤ Δ) hmax.le
    rw [hmΔ, mul_zero, add_zero] at hrow
    exact hrow
  have hpart_full :
      ∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ, T.edgeDegreePairCount i j =
        Fintype.card V - 1 := by
    have hedge : #T.edgeFinset + 1 = Fintype.card V := hT.card_edgeFinset
    rw [T.sum_edgeDegreePairCount_eq_card_edgeFinset hmax.le]
    omega
  have hsplit_col :
      (∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ, T.edgeDegreePairCount i j) =
        (∑ i ∈ Finset.Icc 1 Δ, T.edgeDegreePairCount i Δ) +
          ∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Ico i Δ, T.edgeDegreePairCount i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiΔ : i ≤ Δ := (Finset.mem_Icc.mp hi).2
    have hIcc : Finset.Icc i Δ = insert Δ (Finset.Ico i Δ) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
  have hcol_delta : ∑ i ∈ Finset.Icc 1 Δ, T.edgeDegreePairCount i Δ = x := by
    have hIcc : Finset.Icc 1 Δ = insert Δ (Finset.Ico 1 Δ) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hIcc, Finset.sum_insert (by simp), hmΔ, zero_add]
  have hinner_zero : ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Ico i Δ, t < j →
      T.edgeDegreePairCount i j = 0 := by
    intro i _ j hj htj
    have hjΔ : j < Δ := (Finset.mem_Ico.mp hj).2
    exact edgeDegreePairCount_eq_zero_of_degreeCount_right_eq_zero (hmid j htj hjΔ)
  have hcol_lt :
      (∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Ico i Δ, T.edgeDegreePairCount i j) =
        smallDegreeEdgeCount Δ T := by
    have hIcc_split : Finset.Icc 1 Δ = Finset.Icc 1 t ∪ Finset.Ioc t Δ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hdisj_i : Disjoint (Finset.Icc 1 t) (Finset.Ioc t Δ) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
        have h1 := (Finset.mem_Icc.mp hi1).2
        have h2 := (Finset.mem_Ioc.mp hi2).1
        omega
    rw [hIcc_split, Finset.sum_union hdisj_i]
    have htail_i : ∑ i ∈ Finset.Ioc t Δ, ∑ j ∈ Finset.Ico i Δ, T.edgeDegreePairCount i j = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      have hti : t < i := (Finset.mem_Ioc.mp hi).1
      have hij : i ≤ j := (Finset.mem_Ico.mp hj).1
      exact hinner_zero i (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Ioc.mp hi).2⟩)
        j hj (lt_of_lt_of_le hti hij)
    rw [htail_i, add_zero, smallDegreeEdgeCount_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hit : i ≤ t := (Finset.mem_Icc.mp hi).2
    have hIco_split : Finset.Ico i Δ = Finset.Icc i t ∪ Finset.Ioo t Δ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_Ioo]
      omega
    have hdisj_j : Disjoint (Finset.Icc i t) (Finset.Ioo t Δ) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        have h1 := (Finset.mem_Icc.mp hj1).2
        have h2 := (Finset.mem_Ioo.mp hj2).1
        omega
    rw [hIco_split, Finset.sum_union hdisj_j]
    have htail_j : ∑ j ∈ Finset.Ioo t Δ, T.edgeDegreePairCount i j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have htj : t < j := (Finset.mem_Ioo.mp hj).1
      have hjΔ : j < Δ := (Finset.mem_Ioo.mp hj).2
      exact edgeDegreePairCount_eq_zero_of_degreeCount_right_eq_zero (hmid j htj hjΔ)
    rw [htail_j, add_zero]
  have hcard_eq : Fintype.card V - 1 = Δ * T.degreeCount Δ + smallDegreeEdgeCount Δ T := by
    rw [← hpart_full, hsplit_col, hcol_delta, hcol_lt, hx]
  have hne : Nonempty V := hT.connected.nonempty
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨q, hq⟩ := hdvd
  have hmul_eq : Δ * q = Δ * T.degreeCount Δ + (smallDegreeEdgeCount Δ T + 1) := by
    omega
  have hsub_eq : Δ * (q - T.degreeCount Δ) = smallDegreeEdgeCount Δ T + 1 := by
    have hlt_q : T.degreeCount Δ < q := by
      by_contra hge
      have hmul_le : Δ * q ≤ Δ * T.degreeCount Δ := Nat.mul_le_mul_left Δ (by omega)
      omega
    rw [Nat.mul_sub_left_distrib, hmul_eq]
    omega
  have hq_pos : 1 ≤ q - T.degreeCount Δ := by
    by_contra h0
    have hzero : q - T.degreeCount Δ = 0 := by omega
    rw [hzero, mul_zero] at hsub_eq
    omega
  have hΔ_le : Δ ≤ smallDegreeEdgeCount Δ T + 1 := by
    calc Δ = Δ * 1 := (Nat.mul_one Δ).symm
      _ ≤ Δ * (q - T.degreeCount Δ) := Nat.mul_le_mul_left Δ hq_pos
      _ = smallDegreeEdgeCount Δ T + 1 := hsub_eq
  omega

/-- Concrete 8-vertex tree (`Δ = 4`, `n = 8`, `m_{4,4} = 0`, `E_{\le 3} = 3 = Δ - 1`) realizing
equality in `lem_block_without_Delta`: vertex `0` (degree `4`) is adjacent to `1` (degree `3`)
and leaves `2, 3, 4`; `1` is adjacent to `5` (degree `2`) and leaf `6`; `5` is adjacent to
leaf `7`. -/
def blockWithoutDeltaWitness : SimpleGraph (Fin 8) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨
      s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 5) ∨ s(u, v) = s(1, 6) ∨
      s(u, v) = s(5, 7)
  symm := ⟨fun {u v} h ↦ by
    simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨by decide⟩

instance instDecidableRelBlockWithoutDeltaWitnessAdj :
    DecidableRel blockWithoutDeltaWitness.Adj := fun u v ↦
  inferInstanceAs <| Decidable
    (s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(0, 3) ∨
      s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 5) ∨ s(u, v) = s(1, 6) ∨
      s(u, v) = s(5, 7))

/-- `blockWithoutDeltaWitness` is a tree. -/
theorem isTree_blockWithoutDeltaWitness : blockWithoutDeltaWitness.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have r : ∀ a b : Fin 8, blockWithoutDeltaWitness.Adj a b →
        blockWithoutDeltaWitness.Reachable a b := fun _ _ h ↦ h.reachable
    have h0 : ∀ w : Fin 8, blockWithoutDeltaWitness.Reachable 0 w
      | 0 => .refl 0
      | 1 => r 0 1 (by decide)
      | 2 => r 0 2 (by decide)
      | 3 => r 0 3 (by decide)
      | 4 => r 0 4 (by decide)
      | 5 => (r 0 1 (by decide)).trans (r 1 5 (by decide))
      | 6 => (r 0 1 (by decide)).trans (r 1 6 (by decide))
      | 7 => ((r 0 1 (by decide)).trans (r 1 5 (by decide))).trans (r 5 7 (by decide))
    exact (h0 u).symm.trans (h0 v)
  · have hedge : blockWithoutDeltaWitness.edgeFinset.card = 7 := by decide
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hedge]
    rfl

/-- `blockWithoutDeltaWitness` has `maxDegree = 4`, `m_{4, 4} = 0`, and
`smallDegreeEdgeCount 4 blockWithoutDeltaWitness = 3`. -/
theorem blockWithoutDeltaWitness_props :
    blockWithoutDeltaWitness.maxDegree = 4 ∧
      (4 ∣ Fintype.card (Fin 8)) ∧
      (∀ i', (4 + 3) / 2 < i' → i' < 4 → blockWithoutDeltaWitness.degreeCount i' = 0) ∧
      blockWithoutDeltaWitness.edgeDegreePairCount 4 4 = 0 ∧
      smallDegreeEdgeCount 4 blockWithoutDeltaWitness = 3 := by
  refine ⟨by decide, by decide, fun i' h1 h2 ↦ by omega, by decide, ?_⟩
  rw [smallDegreeEdgeCount_def]
  decide

end BlockWithoutDelta

/-! ### 3. Minimum Penalty and Parameter Formulas for `n ≡ 0 [MOD Δ]` -/

section PenaltyMinimization

/-- Lower bound on the penalty function when `Δ ∣ |V|` (`\label{thm:Pmin-n0modDelta}`): for
`4 ≤ Δ`, every finite tree `T` of order divisible by `Δ` with `T.maxDegree = Δ` satisfies
`F(Δ, Δ) ≤ treePenalty Δ T`. -/
theorem treePenalty_ge_sigmaDualSlack_self {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree) (hmax : T.maxDegree = Δ)
    (hdvd : Δ ∣ Fintype.card V) :
    sigmaDualSlack Δ Δ Δ ≤ treePenalty Δ T := by
  by_contra! hlt
  have hne : Nonempty V := hT.connected.nonempty
  have hnt : Nontrivial V := nontrivial_of_isTree_of_one_le_maxDegree hT (by omega)
  have hmΔ : T.edgeDegreePairCount Δ Δ = 0 := by
    by_contra hne0
    have hm1 : (1 : ℝ) ≤ (T.edgeDegreePairCount Δ Δ : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne0)
    have hpos_slack : 0 ≤ sigmaDualSlack Δ Δ Δ :=
      sigmaDualSlack_nonneg hΔ (by omega) le_rfl le_rfl
    have hmul :
        sigmaDualSlack Δ Δ Δ ≤ (T.edgeDegreePairCount Δ Δ : ℝ) * sigmaDualSlack Δ Δ Δ := by
      simpa using mul_le_mul_of_nonneg_right hm1 hpos_slack
    have hpen := mul_edgeDegreePairCount_sigmaDualSlack_le_treePenalty
      (T := T) (i := Δ) (j := Δ) hΔ (by omega) le_rfl le_rfl
    linarith
  have hmid : ∀ i', (Δ + 3) / 2 < i' → i' < Δ → T.degreeCount i' = 0 := by
    intro i' hti hiΔ
    by_contra hne0
    have hmem : i' ∈ T.degreeSet := (T.degreeCount_pos_iff_mem_degreeSet i').mp
      (Nat.pos_of_ne_zero hne0)
    obtain ⟨v, hv⟩ := (T.mem_degreeSet_iff i').mp hmem
    have hadj : ∀ w, T.Adj v w →
        sigmaDualSlack Δ i' 2 ≤ sigmaDualSlack Δ (T.degree v) (T.degree w) := by
      intro w hvw
      rw [hv]
      have hw1 : 1 ≤ T.degree w := (T.degree_pos_iff_exists_adj w).mpr ⟨v, hvw.symm⟩
      have hwΔ : T.degree w ≤ Δ := (T.degree_le_maxDegree w).trans hmax.le
      exact sigmaDualSlack_two_le_of_half_plus_four_le hΔ (by omega) (by omega) hw1 hwΔ
    have hpen := mul_le_treePenalty_of_forall_adj hΔ hmax.le v hadj
    rw [hv] at hpen
    have hdom := sigmaDualSlack_self_lt_mul_two (i := i') hΔ (by omega) (by omega)
    linarith
  have hsmall := lem_block_without_Delta hΔ hT hmax hdvd hmid hmΔ
  have h3d_nn : 0 ≤ sigmaDualSlack Δ 3 Δ :=
    sigmaDualSlack_nonneg hΔ (by omega) (by omega) le_rfl
  have hpred : ((Δ - 1 : ℕ) : ℝ) * sigmaDualSlack Δ 3 Δ ≤
      (smallDegreeEdgeCount Δ T : ℝ) * sigmaDualSlack Δ 3 Δ := by
    have hcast : ((Δ - 1 : ℕ) : ℝ) ≤ (smallDegreeEdgeCount Δ T : ℝ) := by
      exact_mod_cast hsmall
    exact mul_le_mul_of_nonneg_right hcast h3d_nn
  have hpen := smallDegreeEdgeCount_mul_sigmaDualSlack_three_delta_le_treePenalty (T := T) hΔ
  have hdom := sigmaDualSlack_self_lt_pred_mul_delta hΔ le_rfl (by omega : 3 ≤ (Δ + 3) / 2)
  linarith

private lemma sum_Ico_edgeDegreePairCount_max_of_support {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ)
    (hsupp : ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc i Δ,
      ¬ (i = 1 ∧ j = Δ) → ¬ (i = 2 ∧ j = Δ) → ¬ (i = Δ ∧ j = Δ) →
        T.edgeDegreePairCount i j = 0) :
    (∑ j ∈ Finset.Ico 1 Δ, T.edgeDegreePairCount j Δ) =
      T.edgeDegreePairCount 1 Δ + T.edgeDegreePairCount 2 Δ := by
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Ico 1 Δ := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_subset hsub, Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)]
  intro j hj hnj
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnj
  have hj_mem := Finset.mem_Ico.mp hj
  exact hsupp j (Finset.mem_Icc.mpr ⟨hj_mem.1, hj_mem.2.le⟩) Δ
    (Finset.mem_Icc.mpr ⟨hj_mem.2.le, le_rfl⟩)
    (fun h ↦ hnj.1 h.1) (fun h ↦ hnj.2 h.1) (fun h ↦ hj_mem.2.ne h.1)

/-- Any finite tree `T` with `T.maxDegree = Δ` (`4 ≤ Δ`) whose edges are supported on degree pairs
`{(1, Δ), (2, Δ), (Δ, Δ)}` with `m_{Δ, Δ} = 1` automatically satisfies `Δ ∣ |V|` and
`Δ * T.degreeCount Δ = |V|`. -/
theorem dvd_card_of_edgeDegreePairCount_support {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree) (hmax : T.maxDegree = Δ)
    (hmΔ : T.edgeDegreePairCount Δ Δ = 1)
    (hsupp : ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc i Δ,
      ¬ (i = 1 ∧ j = Δ) → ¬ (i = 2 ∧ j = Δ) → ¬ (i = Δ ∧ j = Δ) →
        T.edgeDegreePairCount i j = 0) :
    Δ * T.degreeCount Δ = Fintype.card V ∧ Δ ∣ Fintype.card V := by
  have hsum_top := sum_Ico_edgeDegreePairCount_max_of_support hΔ hsupp
  have hrow := tree_sum_Ico_edgeDegreePairCount_max_eq_mul_degreeCount
    (T := T) (by omega : 1 ≤ Δ) hmax.le
  rw [hsum_top, hmΔ] at hrow
  have hsum_edge :
      (∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ, T.edgeDegreePairCount i j) =
        T.edgeDegreePairCount 1 Δ + T.edgeDegreePairCount 2 Δ + 1 := by
    have hsub : ({1, 2, Δ} : Finset ℕ) ⊆ Finset.Icc 1 Δ := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hout : ∀ i ∈ Finset.Icc 1 Δ, i ∉ ({1, 2, Δ} : Finset ℕ) →
        ∑ j ∈ Finset.Icc i Δ, T.edgeDegreePairCount i j = 0 := by
      intro i hi hni
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      exact hsupp i hi j hj (fun h ↦ hni.1 h.1) (fun h ↦ hni.2.1 h.1) (fun h ↦ hni.2.2 h.1)
    rw [← Finset.sum_subset hsub hout]
    have h12 : (1 : ℕ) ∉ ({2, Δ} : Finset ℕ) := by simp; omega
    have h2Δ : (2 : ℕ) ∉ ({Δ} : Finset ℕ) := by simp; omega
    rw [Finset.sum_insert h12, Finset.sum_insert h2Δ, Finset.sum_singleton]
    have hs1 : ∑ j ∈ Finset.Icc 1 Δ, T.edgeDegreePairCount 1 j = T.edgeDegreePairCount 1 Δ := by
      refine Finset.sum_eq_single_of_mem Δ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) ?_
      intro j hj hne
      exact hsupp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) j hj
        (fun h ↦ hne h.2) (fun h ↦ by omega) (fun h ↦ by omega)
    have hs2 : ∑ j ∈ Finset.Icc 2 Δ, T.edgeDegreePairCount 2 j = T.edgeDegreePairCount 2 Δ := by
      refine Finset.sum_eq_single_of_mem Δ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) ?_
      intro j hj hne
      exact hsupp 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) j hj
        (fun h ↦ by omega) (fun h ↦ hne h.2) (fun h ↦ by omega)
    have hsΔ : ∑ j ∈ Finset.Icc Δ Δ, T.edgeDegreePairCount Δ j = 1 := by
      simp [hmΔ]
    rw [hs1, hs2, hsΔ, add_assoc]
  have hedge := T.sum_edgeDegreePairCount_eq_card_edgeFinset hmax.le
  have htree_card : #T.edgeFinset + 1 = Fintype.card V := hT.card_edgeFinset
  rw [hsum_edge] at hedge
  have hmul_card : Δ * T.degreeCount Δ = Fintype.card V := by omega
  exact ⟨hmul_card, ⟨T.degreeCount Δ, hmul_card.symm⟩⟩

/-- Repaired equality characterization for `treePenalty Δ T = F(Δ, Δ)` (without the false
`m_{2, Δ} > 0` requirement at `n = 2Δ`): for `4 ≤ Δ`, `T.IsTree`, `T.maxDegree = Δ`, and
`Δ ∣ |V|`, `treePenalty Δ T = F(Δ, Δ)` holds if and only if `m_{Δ, Δ}(T) = 1` and all degree
pairs other than `(1, Δ)`, `(2, Δ)`, and `(Δ, Δ)` vanish. -/
theorem treePenalty_eq_sigmaDualSlack_self_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree) (hmax : T.maxDegree = Δ)
    (hdvd : Δ ∣ Fintype.card V) :
    treePenalty Δ T = sigmaDualSlack Δ Δ Δ ↔
      T.edgeDegreePairCount Δ Δ = 1 ∧
        ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc i Δ,
          ¬ (i = 1 ∧ j = Δ) → ¬ (i = 2 ∧ j = Δ) → ¬ (i = Δ ∧ j = Δ) →
            T.edgeDegreePairCount i j = 0 := by
  have hpos_self : 0 < sigmaDualSlack Δ Δ Δ :=
    sigmaDualSlack_pos hΔ (by omega) le_rfl le_rfl (by omega) (by omega)
  constructor
  · intro heq
    have hmΔ_pos : T.edgeDegreePairCount Δ Δ ≠ 0 := by
      intro hm0
      have hne : Nonempty V := hT.connected.nonempty
      have hnt : Nontrivial V := nontrivial_of_isTree_of_one_le_maxDegree hT (by omega)
      have hmid : ∀ i', (Δ + 3) / 2 < i' → i' < Δ → T.degreeCount i' = 0 := by
        intro i' hti hiΔ
        by_contra hne0
        have hmem : i' ∈ T.degreeSet := (T.degreeCount_pos_iff_mem_degreeSet i').mp
          (Nat.pos_of_ne_zero hne0)
        obtain ⟨v, hv⟩ := (T.mem_degreeSet_iff i').mp hmem
        have hadj : ∀ w, T.Adj v w →
            sigmaDualSlack Δ i' 2 ≤ sigmaDualSlack Δ (T.degree v) (T.degree w) := by
          intro w hvw
          rw [hv]
          have hw1 : 1 ≤ T.degree w := (T.degree_pos_iff_exists_adj w).mpr ⟨v, hvw.symm⟩
          have hwΔ : T.degree w ≤ Δ := (T.degree_le_maxDegree w).trans hmax.le
          exact sigmaDualSlack_two_le_of_half_plus_four_le hΔ (by omega) (by omega) hw1 hwΔ
        have hpen := mul_le_treePenalty_of_forall_adj hΔ hmax.le v hadj
        rw [hv] at hpen
        have hdom := sigmaDualSlack_self_lt_mul_two (i := i') hΔ (by omega) (by omega)
        linarith
      have hsmall := lem_block_without_Delta hΔ hT hmax hdvd hmid hm0
      have h3d_nn : 0 ≤ sigmaDualSlack Δ 3 Δ :=
        sigmaDualSlack_nonneg hΔ (by omega) (by omega) le_rfl
      have hpred : ((Δ - 1 : ℕ) : ℝ) * sigmaDualSlack Δ 3 Δ ≤
          (smallDegreeEdgeCount Δ T : ℝ) * sigmaDualSlack Δ 3 Δ := by
        have hcast : ((Δ - 1 : ℕ) : ℝ) ≤ (smallDegreeEdgeCount Δ T : ℝ) := by
          exact_mod_cast hsmall
        exact mul_le_mul_of_nonneg_right hcast h3d_nn
      have hpen := smallDegreeEdgeCount_mul_sigmaDualSlack_three_delta_le_treePenalty (T := T) hΔ
      have hdom := sigmaDualSlack_self_lt_pred_mul_delta hΔ le_rfl (by omega : 3 ≤ (Δ + 3) / 2)
      linarith
    have hmΔ_le : T.edgeDegreePairCount Δ Δ ≤ 1 := by
      by_contra hgt
      have hm2 : (2 : ℝ) ≤ (T.edgeDegreePairCount Δ Δ : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ T.edgeDegreePairCount Δ Δ)
      have hmul : 2 * sigmaDualSlack Δ Δ Δ ≤
          (T.edgeDegreePairCount Δ Δ : ℝ) * sigmaDualSlack Δ Δ Δ :=
        mul_le_mul_of_nonneg_right hm2 hpos_self.le
      have hpen := mul_edgeDegreePairCount_sigmaDualSlack_le_treePenalty
        (T := T) (i := Δ) (j := Δ) hΔ (by omega) le_rfl le_rfl
      linarith
    have hmΔ : T.edgeDegreePairCount Δ Δ = 1 := by
      have : 1 ≤ T.edgeDegreePairCount Δ Δ := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hmΔ_pos)
      omega
    refine ⟨hmΔ, fun i hi j hj h1 h2 hΔΔ ↦ ?_⟩
    let f : ℕ → ℕ → ℝ := fun a b ↦
      if a = Δ ∧ b = Δ then 0 else sigmaDualSlack Δ a b * (T.edgeDegreePairCount a b : ℝ)
    have hsplit : treePenalty Δ T =
        sigmaDualSlack Δ Δ Δ * (T.edgeDegreePairCount Δ Δ : ℝ) +
          ∑ a ∈ Finset.Icc 1 Δ, ∑ b ∈ Finset.Icc a Δ, f a b := by
      rw [treePenalty_def]
      have h1Δ : Δ ∈ Finset.Icc 1 Δ := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hadd :
          (∑ a ∈ Finset.Icc 1 Δ, ∑ b ∈ Finset.Icc a Δ,
              sigmaDualSlack Δ a b * (T.edgeDegreePairCount a b : ℝ)) =
            ∑ a ∈ Finset.Icc 1 Δ, ∑ b ∈ Finset.Icc a Δ,
              ((if a = Δ ∧ b = Δ then sigmaDualSlack Δ Δ Δ * (T.edgeDegreePairCount Δ Δ : ℝ)
                else 0) + f a b) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        dsimp [f]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩
          ring
        · ring
      rw [hadd]
      simp_rw [Finset.sum_add_distrib]
      have hsingle :
          (∑ a ∈ Finset.Icc 1 Δ, ∑ b ∈ Finset.Icc a Δ,
              if a = Δ ∧ b = Δ then sigmaDualSlack Δ Δ Δ * (T.edgeDegreePairCount Δ Δ : ℝ)
              else 0) =
            sigmaDualSlack Δ Δ Δ * (T.edgeDegreePairCount Δ Δ : ℝ) := by
        rw [Finset.sum_eq_single_of_mem Δ h1Δ]
        · rw [Finset.sum_eq_single_of_mem Δ (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)]
          · simp
          · intro b _ hne
            simp [hne]
        · intro a _ hne
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [hne]
      rw [hsingle]
    have hf_nn : ∀ a ∈ Finset.Icc 1 Δ, ∀ b ∈ Finset.Icc a Δ, 0 ≤ f a b := by
      intro a ha b hb
      dsimp [f]
      split_ifs
      · exact le_rfl
      · have ha' := Finset.mem_Icc.mp ha
        have hb' := Finset.mem_Icc.mp hb
        exact mul_nonneg (sigmaDualSlack_nonneg hΔ ha'.1 hb'.1 hb'.2) (Nat.cast_nonneg _)
    have hsum_zero : ∑ a ∈ Finset.Icc 1 Δ, ∑ b ∈ Finset.Icc a Δ, f a b = 0 := by
      rw [heq, hmΔ, Nat.cast_one, mul_one] at hsplit
      linarith
    have houter : ∀ a ∈ Finset.Icc 1 Δ, ∑ b ∈ Finset.Icc a Δ, f a b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a ha ↦ Finset.sum_nonneg (hf_nn a ha)).mp hsum_zero
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (hf_nn i hi)).mp (houter i hi) j hj
    simp only [f, hΔΔ, ↓reduceIte] at hterm
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    have hslack_pos : 0 < sigmaDualSlack Δ i j :=
      sigmaDualSlack_pos hΔ hi'.1 hj'.1 hj'.2 h1 h2
    exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hslack_pos.ne')
  · rintro ⟨hmΔ, hsupp⟩
    rw [treePenalty_def]
    have hsub : ({1, 2, Δ} : Finset ℕ) ⊆ Finset.Icc 1 Δ := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hout : ∀ i ∈ Finset.Icc 1 Δ, i ∉ ({1, 2, Δ} : Finset ℕ) →
        ∑ j ∈ Finset.Icc i Δ, sigmaDualSlack Δ i j * (T.edgeDegreePairCount i j : ℝ) = 0 := by
      intro i hi hni
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hsupp i hi j hj (fun h ↦ hni.1 h.1) (fun h ↦ hni.2.1 h.1) (fun h ↦ hni.2.2 h.1),
        Nat.cast_zero, mul_zero]
    rw [← Finset.sum_subset hsub hout]
    have h12 : (1 : ℕ) ∉ ({2, Δ} : Finset ℕ) := by simp; omega
    have h2Δ : (2 : ℕ) ∉ ({Δ} : Finset ℕ) := by simp; omega
    rw [Finset.sum_insert h12, Finset.sum_insert h2Δ, Finset.sum_singleton]
    have hs1 :
        ∑ j ∈ Finset.Icc 1 Δ, sigmaDualSlack Δ 1 j * (T.edgeDegreePairCount 1 j : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      by_cases hjΔ : j = Δ
      · subst hjΔ
        rw [sigmaDualSlack_one_delta (by omega), zero_mul]
      · rw [hsupp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) j hj
          (fun h ↦ hjΔ h.2) (fun h ↦ by omega) (fun h ↦ by omega), Nat.cast_zero, mul_zero]
    have hs2 :
        ∑ j ∈ Finset.Icc 2 Δ, sigmaDualSlack Δ 2 j * (T.edgeDegreePairCount 2 j : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      by_cases hjΔ : j = Δ
      · subst hjΔ
        rw [sigmaDualSlack_two_delta (by omega), zero_mul]
      · rw [hsupp 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) j hj
          (fun h ↦ by omega) (fun h ↦ hjΔ h.2) (fun h ↦ by omega), Nat.cast_zero, mul_zero]
    have hsΔ :
        ∑ j ∈ Finset.Icc Δ Δ, sigmaDualSlack Δ Δ j * (T.edgeDegreePairCount Δ j : ℝ) =
          sigmaDualSlack Δ Δ Δ := by
      simp [hmΔ]
    rw [hs1, hs2, hsΔ, zero_add, zero_add]

section EqualityParameters

private lemma treePenalty_eq_support {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree) (hmax : T.maxDegree = Δ)
    (hdvd : Δ ∣ Fintype.card V) (heq : treePenalty Δ T = sigmaDualSlack Δ Δ Δ) :
    T.edgeDegreePairCount Δ Δ = 1 ∧
      ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc i Δ,
        ¬ (i = 1 ∧ j = Δ) → ¬ (i = 2 ∧ j = Δ) → ¬ (i = Δ ∧ j = Δ) →
          T.edgeDegreePairCount i j = 0 :=
  (treePenalty_eq_sigmaDualSlack_self_iff hΔ hT hmax hdvd).mp heq

/-- In the equality case `treePenalty Δ T = F(Δ, Δ)`, all intermediate degrees `3 ≤ i < Δ` vanish.
-/
theorem degreeCount_eq_zero_of_treePenalty_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree) (hmax : T.maxDegree = Δ)
    (hdvd : Δ ∣ Fintype.card V) (heq : treePenalty Δ T = sigmaDualSlack Δ Δ Δ) {i : ℕ}
    (hi3 : 3 ≤ i) (hiΔ : i < Δ) : T.degreeCount i = 0 := by
  have ⟨_, hsupp⟩ := treePenalty_eq_support hΔ hT hmax hdvd heq
  have hrow := tree_edgeDegreePairCount_split_eq_mul_degreeCount (T := T) hmax.le
    (by omega : 1 ≤ i) hiΔ.le
  have h1 : ∑ j ∈ Finset.Ico 1 i, T.edgeDegreePairCount j i = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' := Finset.mem_Ico.mp hj
    exact hsupp j (Finset.mem_Icc.mpr ⟨hj'.1, (hj'.2.trans hiΔ).le⟩) i
      (Finset.mem_Icc.mpr ⟨hj'.2.le, hiΔ.le⟩)
      (fun h ↦ hiΔ.ne h.2) (fun h ↦ hiΔ.ne h.2) (fun h ↦ hiΔ.ne h.2)
  have h2 : T.edgeDegreePairCount i i = 0 :=
    hsupp i (Finset.mem_Icc.mpr ⟨by omega, hiΔ.le⟩) i (Finset.mem_Icc.mpr ⟨le_rfl, hiΔ.le⟩)
      (fun h ↦ by omega) (fun h ↦ by omega) (fun h ↦ hiΔ.ne h.1)
  have h3 : ∑ j ∈ Finset.Ioc i Δ, T.edgeDegreePairCount i j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' := Finset.mem_Ioc.mp hj
    exact hsupp i (Finset.mem_Icc.mpr ⟨by omega, hiΔ.le⟩) j
      (Finset.mem_Icc.mpr ⟨hj'.1.le, hj'.2⟩)
      (fun h ↦ by omega) (fun h ↦ by omega) (fun h ↦ hiΔ.ne h.1)
  rw [h1, h2, h3, mul_zero, add_zero, add_zero] at hrow
  exact (Nat.mul_eq_zero.mp hrow.symm).resolve_left (by omega)

/-- In the equality case `treePenalty Δ T = F(Δ, Δ)`, `m_{Δ, Δ}(T) = 1`. -/
theorem edgeDegreePairCount_max_max_of_treePenalty_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree) (hmax : T.maxDegree = Δ)
    (hdvd : Δ ∣ Fintype.card V) (heq : treePenalty Δ T = sigmaDualSlack Δ Δ Δ) :
    T.edgeDegreePairCount Δ Δ = 1 :=
  (treePenalty_eq_support hΔ hT hmax hdvd heq).1

/-- In the equality case `treePenalty Δ T = F(Δ, Δ)`, `n_Δ(T) = |V| / Δ`. -/
theorem degreeCount_max_of_treePenalty_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree) (hmax : T.maxDegree = Δ)
    (hdvd : Δ ∣ Fintype.card V) (heq : treePenalty Δ T = sigmaDualSlack Δ Δ Δ) :
    T.degreeCount Δ = Fintype.card V / Δ := by
  have ⟨hmΔ, hsupp⟩ := treePenalty_eq_support hΔ hT hmax hdvd heq
  have ⟨hmul, _⟩ := dvd_card_of_edgeDegreePairCount_support hΔ hT hmax hmΔ hsupp
  rw [← hmul, Nat.mul_div_right _ (by omega : 0 < Δ)]

/-- In the equality case `treePenalty Δ T = F(Δ, Δ)`, `m_{1, Δ}(T) = n_1(T)`. -/
theorem edgeDegreePairCount_one_max_of_treePenalty_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree) (hmax : T.maxDegree = Δ)
    (hdvd : Δ ∣ Fintype.card V) (heq : treePenalty Δ T = sigmaDualSlack Δ Δ Δ) :
    T.edgeDegreePairCount 1 Δ = T.degreeCount 1 := by
  have ⟨_, hsupp⟩ := treePenalty_eq_support hΔ hT hmax hdvd heq
  have htwo := card_mod_delta_ge_two_of_dvd hT hmax hdvd
  have hrow := tree_sum_Ioc_edgeDegreePairCount_one_eq_degreeCount
    (T := T) hT (by omega) (by omega : 1 ≤ Δ) hmax.le
  rw [← hrow, eq_comm]
  refine Finset.sum_eq_single_of_mem Δ (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩) ?_
  intro j hj hne
  have hj' := Finset.mem_Ioc.mp hj
  exact hsupp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) j
    (Finset.mem_Icc.mpr ⟨hj'.1.le, hj'.2⟩) (fun h ↦ hne h.2) (fun h ↦ by omega) (fun h ↦ by omega)

/-- In the equality case `treePenalty Δ T = F(Δ, Δ)`, `m_{2, Δ}(T) = 2 * n_2(T)`. -/
theorem edgeDegreePairCount_two_max_of_treePenalty_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree) (hmax : T.maxDegree = Δ)
    (hdvd : Δ ∣ Fintype.card V) (heq : treePenalty Δ T = sigmaDualSlack Δ Δ Δ) :
    T.edgeDegreePairCount 2 Δ = 2 * T.degreeCount 2 := by
  have ⟨_, hsupp⟩ := treePenalty_eq_support hΔ hT hmax hdvd heq
  have hrow := tree_edgeDegreePairCount_split_eq_mul_degreeCount (T := T) hmax.le
    (by omega : 1 ≤ 2) (by omega : 2 ≤ Δ)
  have h12 : T.edgeDegreePairCount 1 2 = 0 :=
    hsupp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun h ↦ by omega) (fun h ↦ by omega) (fun h ↦ by omega)
  have h22 : T.edgeDegreePairCount 2 2 = 0 :=
    hsupp 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      (fun h ↦ by omega) (fun h ↦ by omega) (fun h ↦ by omega)
  have hIco : Finset.Ico 1 2 = {1} := by decide
  have hIoc :
      ∑ j ∈ Finset.Ioc 2 Δ, T.edgeDegreePairCount 2 j = T.edgeDegreePairCount 2 Δ := by
    refine Finset.sum_eq_single_of_mem Δ (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩) ?_
    intro j hj hne
    have hj' := Finset.mem_Ioc.mp hj
    exact hsupp 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) j
      (Finset.mem_Icc.mpr ⟨hj'.1.le, hj'.2⟩) (fun h ↦ by omega) (fun h ↦ hne h.2) (fun h ↦ by omega)
  rw [hIco, Finset.sum_singleton, h12, h22, hIoc, mul_zero, zero_add, zero_add] at hrow
  exact hrow

/-- In the equality case `treePenalty Δ T = F(Δ, Δ)`, `n_2(T) = |V| / Δ - 2`. -/
theorem degreeCount_two_of_treePenalty_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree) (hmax : T.maxDegree = Δ)
    (hdvd : Δ ∣ Fintype.card V) (heq : treePenalty Δ T = sigmaDualSlack Δ Δ Δ) :
    T.degreeCount 2 = Fintype.card V / Δ - 2 := by
  have hne : Nonempty V := hT.connected.nonempty
  have hnt : Nontrivial V := nontrivial_of_isTree_of_one_le_maxDegree hT (by omega)
  have hn_part : T.degreeCount 1 + T.degreeCount 2 + T.degreeCount Δ = Fintype.card V := by
    have hfull := tree_sum_degreeCount_eq_card hT hmax.le
    have hsub : ({1, 2, Δ} : Finset ℕ) ⊆ Finset.Icc 1 Δ := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hout : ∀ i ∈ Finset.Icc 1 Δ, i ∉ ({1, 2, Δ} : Finset ℕ) → T.degreeCount i = 0 := by
      intro i hi hni
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
      have hi' := Finset.mem_Icc.mp hi
      exact degreeCount_eq_zero_of_treePenalty_eq hΔ hT hmax hdvd heq
        (by omega) (lt_of_le_of_ne hi'.2 hni.2.2)
    rw [← Finset.sum_subset hsub hout] at hfull
    have h12 : (1 : ℕ) ∉ ({2, Δ} : Finset ℕ) := by simp; omega
    have h2Δ : (2 : ℕ) ∉ ({Δ} : Finset ℕ) := by simp; omega
    rw [Finset.sum_insert h12, Finset.sum_insert h2Δ, Finset.sum_singleton] at hfull
    omega
  have hedge_sum :
      T.edgeDegreePairCount 1 Δ + T.edgeDegreePairCount 2 Δ + 1 = Fintype.card V - 1 := by
    have ⟨hmΔ, hsupp⟩ := treePenalty_eq_support hΔ hT hmax hdvd heq
    have hrow := tree_sum_Ico_edgeDegreePairCount_max_eq_mul_degreeCount
      (T := T) (by omega : 1 ≤ Δ) hmax.le
    have hnΔ := degreeCount_max_of_treePenalty_eq hΔ hT hmax hdvd heq
    have hmul : Δ * (Fintype.card V / Δ) = Fintype.card V := Nat.mul_div_cancel' hdvd
    have hsum_top := sum_Ico_edgeDegreePairCount_max_of_support hΔ hsupp
    rw [hsum_top, hmΔ, hnΔ, hmul] at hrow
    omega
  have hm1 := edgeDegreePairCount_one_max_of_treePenalty_eq hΔ hT hmax hdvd heq
  have hm2 := edgeDegreePairCount_two_max_of_treePenalty_eq hΔ hT hmax hdvd heq
  have hnΔ := degreeCount_max_of_treePenalty_eq hΔ hT hmax hdvd heq
  omega

/-- In the equality case `treePenalty Δ T = F(Δ, Δ)`,
`n_1(T) = (Δ - 2) * (|V| / Δ) + 2`. -/
theorem degreeCount_one_of_treePenalty_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree) (hmax : T.maxDegree = Δ)
    (hdvd : Δ ∣ Fintype.card V) (heq : treePenalty Δ T = sigmaDualSlack Δ Δ Δ) :
    T.degreeCount 1 = (Δ - 2) * (Fintype.card V / Δ) + 2 := by
  have hm1 := edgeDegreePairCount_one_max_of_treePenalty_eq hΔ hT hmax hdvd heq
  have hm2 := edgeDegreePairCount_two_max_of_treePenalty_eq hΔ hT hmax hdvd heq
  have hn2 := degreeCount_two_of_treePenalty_eq hΔ hT hmax hdvd heq
  have htwo := card_mod_delta_ge_two_of_dvd hT hmax hdvd
  have hmul : Δ * (Fintype.card V / Δ) = Fintype.card V := Nat.mul_div_cancel' hdvd
  have hq2 : 2 ≤ Fintype.card V / Δ := by
    calc 2 = (2 * Δ) / Δ := by rw [Nat.mul_div_left _ (by omega)]
      _ ≤ Fintype.card V / Δ := Nat.div_le_div_right htwo
  have ⟨hmΔ, hsupp⟩ := treePenalty_eq_support hΔ hT hmax hdvd heq
  have hrow := tree_sum_Ico_edgeDegreePairCount_max_eq_mul_degreeCount
    (T := T) (by omega : 1 ≤ Δ) hmax.le
  have hnΔ := degreeCount_max_of_treePenalty_eq hΔ hT hmax hdvd heq
  have hsum_top := sum_Ico_edgeDegreePairCount_max_of_support hΔ hsupp
  rw [hsum_top, hmΔ, hm1, hm2, hn2, hnΔ, hmul] at hrow
  have hΔ2 : (Δ - 2) * (Fintype.card V / Δ) + 2 * (Fintype.card V / Δ) =
      Δ * (Fintype.card V / Δ) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ Δ)]
  omega

/-- In the equality case `treePenalty Δ T = F(Δ, Δ)`, `0 < m_{1, Δ}(T)`. -/
theorem edgeDegreePairCount_one_max_pos_of_treePenalty_eq {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree)
    (hmax : T.maxDegree = Δ) (hdvd : Δ ∣ Fintype.card V)
    (heq : treePenalty Δ T = sigmaDualSlack Δ Δ Δ) :
    0 < T.edgeDegreePairCount 1 Δ := by
  rw [edgeDegreePairCount_one_max_of_treePenalty_eq hΔ hT hmax hdvd heq,
    degreeCount_one_of_treePenalty_eq hΔ hT hmax hdvd heq]
  omega

/-- Exact criterion for `0 < m_{2, Δ}(T)` in the equality case `treePenalty Δ T = F(Δ, Δ)`:
strict positivity holds if and only if `3 * Δ ≤ |V|` (failing at `n = 2 * Δ`). -/
theorem edgeDegreePairCount_two_max_pos_iff_of_treePenalty_eq {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree)
    (hmax : T.maxDegree = Δ) (hdvd : Δ ∣ Fintype.card V)
    (heq : treePenalty Δ T = sigmaDualSlack Δ Δ Δ) :
    0 < T.edgeDegreePairCount 2 Δ ↔ 3 * Δ ≤ Fintype.card V := by
  rw [edgeDegreePairCount_two_max_of_treePenalty_eq hΔ hT hmax hdvd heq,
    degreeCount_two_of_treePenalty_eq hΔ hT hmax hdvd heq]
  have hmul : Δ * (Fintype.card V / Δ) = Fintype.card V := Nat.mul_div_cancel' hdvd
  constructor
  · intro hpos
    have h3 : 3 ≤ Fintype.card V / Δ := by omega
    calc 3 * Δ = Δ * 3 := Nat.mul_comm 3 Δ
      _ ≤ Δ * (Fintype.card V / Δ) := Nat.mul_le_mul_left Δ h3
      _ = Fintype.card V := hmul
  · intro hle
    have h3 : 3 ≤ Fintype.card V / Δ := by
      calc 3 = (3 * Δ) / Δ := by rw [Nat.mul_div_left _ (by omega)]
        _ ≤ Fintype.card V / Δ := Nat.div_le_div_right hle
    omega

end EqualityParameters

end PenaltyMinimization

/-! ### 4. Double-Star Counterexample at `n = 2Δ` and `σ`-Bound for `Δ ∣ |V|` -/

section DoubleStarAndSigmaBound

/-- Maximum degree of `doubleStar a b` equals `max a b + 1`. -/
theorem maxDegree_doubleStar_diag (a b : ℕ) : (doubleStar a b).maxDegree = max a b + 1 := by
  refine le_antisymm ((doubleStar a b).maxDegree_le_of_forall_degree_le _ fun v ↦ ?_) ?_
  · rcases v with (_ | i) | (_ | j)
    · rw [degree_doubleStar_inl_none]
      omega
    · rw [degree_doubleStar_inl_some]
      omega
    · rw [degree_doubleStar_inr_none]
      omega
    · rw [degree_doubleStar_inr_some]
      omega
  · rcases le_total a b with hab | hba
    · have := (doubleStar a b).degree_le_maxDegree (.inr none)
      rw [degree_doubleStar_inr_none] at this
      omega
    · have := (doubleStar a b).degree_le_maxDegree (.inl none)
      rw [degree_doubleStar_inl_none] at this
      omega

/-- For every `Δ ≥ 4`, the balanced double star `doubleStar (Δ - 1) (Δ - 1)` has order `2 * Δ`,
maximum degree `Δ`, penalty `F(Δ, Δ)`, and `m_{2, Δ} = 0`. -/
theorem doubleStar_treePenalty_eq_sigmaDualSlack_self {Δ : ℕ} (hΔ : 4 ≤ Δ) :
    (doubleStar (Δ - 1) (Δ - 1)).IsTree ∧
      (doubleStar (Δ - 1) (Δ - 1)).maxDegree = Δ ∧
      Fintype.card (Option (Fin (Δ - 1)) ⊕ Option (Fin (Δ - 1))) = 2 * Δ ∧
      Δ ∣ Fintype.card (Option (Fin (Δ - 1)) ⊕ Option (Fin (Δ - 1))) ∧
      treePenalty Δ (doubleStar (Δ - 1) (Δ - 1)) = sigmaDualSlack Δ Δ Δ ∧
      (doubleStar (Δ - 1) (Δ - 1)).edgeDegreePairCount 2 Δ = 0 := by
  let D := doubleStar (Δ - 1) (Δ - 1)
  have hT : D.IsTree := isTree_doubleStar (Δ - 1) (Δ - 1)
  have hmax : D.maxDegree = Δ := by
    rw [maxDegree_doubleStar_diag, max_self]
    omega
  have hcard : Fintype.card (Option (Fin (Δ - 1)) ⊕ Option (Fin (Δ - 1))) = 2 * Δ := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega
  have hdvd : Δ ∣ Fintype.card (Option (Fin (Δ - 1)) ⊕ Option (Fin (Δ - 1))) := by
    rw [hcard]
    exact ⟨2, (Nat.mul_comm Δ 2).symm⟩
  have hdeg_inl_none : D.degree (.inl none) = Δ := by
    rw [degree_doubleStar_inl_none]
    omega
  have hdeg_inr_none : D.degree (.inr none) = Δ := by
    rw [degree_doubleStar_inr_none]
    omega
  have hdeg_cases : ∀ u v, D.Adj u v →
      (D.degree u = 1 ∧ D.degree v = Δ) ∨
        (D.degree u = Δ ∧ D.degree v = 1) ∨
        (D.degree u = Δ ∧ D.degree v = Δ) := by
    intro u v huv
    rcases u with (_ | i) | (_ | j) <;> rcases v with (_ | i') | (_ | j')
    · simp [D] at huv
    · exact Or.inr (Or.inl ⟨hdeg_inl_none, degree_doubleStar_inl_some _ _ i'⟩)
    · exact Or.inr (Or.inr ⟨hdeg_inl_none, hdeg_inr_none⟩)
    · simp [D] at huv
    · exact Or.inl ⟨degree_doubleStar_inl_some _ _ i, hdeg_inl_none⟩
    · simp [D] at huv
    · simp [D] at huv
    · simp [D] at huv
    · exact Or.inr (Or.inr ⟨hdeg_inr_none, hdeg_inl_none⟩)
    · simp [D] at huv
    · simp [D] at huv
    · exact Or.inr (Or.inl ⟨hdeg_inr_none, degree_doubleStar_inr_some _ _ j'⟩)
    · simp [D] at huv
    · simp [D] at huv
    · exact Or.inl ⟨degree_doubleStar_inr_some _ _ j, hdeg_inr_none⟩
    · simp [D] at huv
  have hsupp : ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc i Δ,
      ¬ (i = 1 ∧ j = Δ) → ¬ (i = 2 ∧ j = Δ) → ¬ (i = Δ ∧ j = Δ) →
        D.edgeDegreePairCount i j = 0 := by
    intro i hi j hj h1 _ hΔΔ
    have hij : i ≤ j := (Finset.mem_Icc.mp hj).1
    rw [D.edgeDegreePairCount_eq_zero_iff]
    rintro u v huv ⟨hu, hv⟩
    rcases hdeg_cases u v huv with ⟨hdu, hdv⟩ | ⟨hdu, hdv⟩ | ⟨hdu, hdv⟩
    · exact h1 ⟨hu ▸ hdu, hv ▸ hdv⟩
    · omega
    · exact hΔΔ ⟨hu ▸ hdu, hv ▸ hdv⟩
  have hm2 : D.edgeDegreePairCount 2 Δ = 0 := by
    rw [D.edgeDegreePairCount_eq_zero_iff]
    rintro u v huv ⟨hu, hv⟩
    rcases hdeg_cases u v huv with ⟨hdu, _⟩ | ⟨hdu, _⟩ | ⟨hdu, _⟩ <;> omega
  have hmΔ : D.edgeDegreePairCount Δ Δ = 1 := by
    rw [edgeDegreePairCount_def]
    have hfilt :
        (D.edgeFinset.filter fun e ↦ Sym2.map (fun v ↦ D.degree v) e = s(Δ, Δ)) =
          {s(.inl none, .inr none)} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hmap⟩
        induction e using Sym2.ind with
        | _ u v =>
          have huv := D.mem_edgeFinset.mp he
          have hs : s(D.degree u, D.degree v) = s(Δ, Δ) := hmap
          have hduv : D.degree u = Δ ∧ D.degree v = Δ := by
            rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨h1, h2⟩
          dsimp only [D] at hduv
          rcases u with (_ | i) | (_ | j) <;> rcases v with (_ | i') | (_ | j')
          · simp [D] at huv
          · have := degree_doubleStar_inl_some (Δ - 1) (Δ - 1) i'; omega
          · rfl
          · simp [D] at huv
          · have := degree_doubleStar_inl_some (Δ - 1) (Δ - 1) i; omega
          · have := degree_doubleStar_inl_some (Δ - 1) (Δ - 1) i; omega
          · have := degree_doubleStar_inl_some (Δ - 1) (Δ - 1) i; omega
          · have := degree_doubleStar_inl_some (Δ - 1) (Δ - 1) i; omega
          · exact Sym2.eq_swap
          · simp [D] at huv
          · simp [D] at huv
          · have := degree_doubleStar_inr_some (Δ - 1) (Δ - 1) j'; omega
          · simp [D] at huv
          · have := degree_doubleStar_inr_some (Δ - 1) (Δ - 1) j; omega
          · have := degree_doubleStar_inr_some (Δ - 1) (Δ - 1) j; omega
          · have := degree_doubleStar_inr_some (Δ - 1) (Δ - 1) j; omega
      · rintro rfl
        refine ⟨D.mem_edgeFinset.mpr (by simp [D]), ?_⟩
        change s(D.degree (.inl none), D.degree (.inr none)) = s(Δ, Δ)
        rw [hdeg_inl_none, hdeg_inr_none]
    rw [hfilt, Finset.card_singleton]
  have hpen : treePenalty Δ D = sigmaDualSlack Δ Δ Δ :=
    (treePenalty_eq_sigmaDualSlack_self_iff hΔ hT hmax hdvd).mpr ⟨hmΔ, hsupp⟩
  exact ⟨hT, hmax, hcard, hdvd, hpen, hm2⟩

/-- Explicit counterexample for all `Δ ≥ 4` refuting the necessity of `m_{2, Δ} > 0` in the
equality case of `\label{thm:Pmin-n0modDelta}` at `n = 2 * Δ`. -/
theorem exists_treePenalty_eq_and_edgeDegreePairCount_two_max_eq_zero {Δ : ℕ} (hΔ : 4 ≤ Δ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : SimpleGraph V)
        (_ : DecidableRel T.Adj),
      T.IsTree ∧ T.maxDegree = Δ ∧ Fintype.card V = 2 * Δ ∧ Δ ∣ Fintype.card V ∧
        treePenalty Δ T = sigmaDualSlack Δ Δ Δ ∧ T.edgeDegreePairCount 2 Δ = 0 :=
  ⟨Option (Fin (Δ - 1)) ⊕ Option (Fin (Δ - 1)), inferInstance, inferInstance,
    doubleStar (Δ - 1) (Δ - 1), inferInstance, doubleStar_treePenalty_eq_sigmaDualSlack_self hΔ⟩

/-- Sharp `σ`-irregularity upper bound for finite trees of order `n` divisible by `Δ` with
`T.maxDegree = Δ` (`4 ≤ Δ`): `σ(T) ≤ |V| λ + (|V| - 1) μ - F(Δ, Δ)`. -/
theorem sigmaIndex_le_dual_sub_slack_of_dvd {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree) (hmax : T.maxDegree = Δ)
    (hdvd : Δ ∣ Fintype.card V) :
    T.sigmaIndex ≤
      (Fintype.card V : ℝ) * sigmaDualLambda Δ +
        ((Fintype.card V : ℝ) - 1) * sigmaDualMu Δ - sigmaDualSlack Δ Δ Δ := by
  have hnt : Nontrivial V := nontrivial_of_isTree_of_one_le_maxDegree hT (by omega)
  rw [sigmaIndex_eq_dual_sub_treePenalty hT hmax.le]
  linarith [treePenalty_ge_sigmaDualSlack_self hΔ hT hmax hdvd]

/-- Equality characterization for `sigmaIndex_le_dual_sub_slack_of_dvd`: for `4 ≤ Δ`, `T.IsTree`,
`T.maxDegree = Δ`, and `Δ ∣ |V|`, `σ(T)` attains `|V| λ + (|V| - 1) μ - F(Δ, Δ)` if and only if
`m_{Δ, Δ}(T) = 1` and all degree pairs outside `{(1, Δ), (2, Δ), (Δ, Δ)}` vanish. -/
theorem sigmaIndex_eq_dual_sub_slack_iff_of_dvd {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree) (hmax : T.maxDegree = Δ)
    (hdvd : Δ ∣ Fintype.card V) :
    T.sigmaIndex =
        (Fintype.card V : ℝ) * sigmaDualLambda Δ +
          ((Fintype.card V : ℝ) - 1) * sigmaDualMu Δ - sigmaDualSlack Δ Δ Δ ↔
      T.edgeDegreePairCount Δ Δ = 1 ∧
        ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc i Δ,
          ¬ (i = 1 ∧ j = Δ) → ¬ (i = 2 ∧ j = Δ) → ¬ (i = Δ ∧ j = Δ) →
            T.edgeDegreePairCount i j = 0 := by
  have hnt : Nontrivial V := nontrivial_of_isTree_of_one_le_maxDegree hT (by omega)
  rw [sigmaIndex_eq_dual_sub_treePenalty hT hmax.le,
    ← treePenalty_eq_sigmaDualSlack_self_iff hΔ hT hmax hdvd]
  constructor <;> intro h <;> linarith

end DoubleStarAndSigmaBound

end Papers.arxiv_2602_14241
