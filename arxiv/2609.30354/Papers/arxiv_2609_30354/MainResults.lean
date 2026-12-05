module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sogol Jahanbekam, "Spanning Trees with Many
   Leaves in Graphs of Minimum Degree at Least 7", arXiv:2609.30354 (v1),
   https://arxiv.org/abs/2609.30354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30354.Computable
public import Papers.arxiv_2609_30354.ConnectedDomination

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exterior Ratio Bound `z_i ≤ c_i y_i`, Main Recursion Theorem, and Degree-7 / Table Bounds

This module formalizes Lemma 6 (`\label{lem:z}`), the general recursion of Theorem 7
(`\label{thm:main}`) for every valid execution order and attachment map (and every `3 ≤ δ`,
covering Remark 10), the explicit degree-7 specialization of Corollary 8 (`\label{cor:seven}`) and
Theorem 1 (`\label{thm:7}`) with polynomial-time guarantee (Remark 11), the exact rational
evaluations and table checks for `7 ≤ δ ≤ 25` of Corollary 9 (`\label{cor:table}`), Remark 10
(`δ = 8` and `3 ≤ δ ≤ 6`), and concrete non-vacuity witnesses (`K_8` and the non-complete
7-regular prism graph `K_7 □ K_2`) for Sogol Jahanbekam, *Spanning Trees with Many Leaves in
Graphs of Minimum Degree at Least 7* (`arXiv:2609.30354v1`).

## Main declarations

- **Lemma 6 (`\label{lem:z}`)**:
  `Papers.«arxiv-2609.30354».cCoeff`,
  `Papers.«arxiv-2609.30354».zyEdgeCountSubgraph`,
  `Papers.«arxiv-2609.30354».ValidStageRun.lem_z_double_count`,
  `Papers.«arxiv-2609.30354».ValidStageRun.lem_z`,
  `Papers.«arxiv-2609.30354».lem_z_double_count`,
  `Papers.«arxiv-2609.30354».lem_z`.
- **Theorem 7 (`\label{thm:main}`)**:
  `Papers.«arxiv-2609.30354».eta`,
  `Papers.«arxiv-2609.30354».eta_zero`,
  `Papers.«arxiv-2609.30354».eta_of_one_le`,
  `Papers.«arxiv-2609.30354».ValidStageRun.eq_rec`,
  `Papers.«arxiv-2609.30354».ValidStageRun.eta_mul_card_le_yCount`,
  `Papers.«arxiv-2609.30354».thm_main_of_validRun`,
  `Papers.«arxiv-2609.30354».thm_main_computable`,
  `Papers.«arxiv-2609.30354».thm_main_algorithm`,
  `Papers.«arxiv-2609.30354».thm_main_maxLeafGuarantee`,
  `Papers.«arxiv-2609.30354».thm_main_connectedDominationBound`.
- **Corollary 8 (`\label{cor:seven}`) and Theorem 1 (`\label{thm:7}`)**:
  `Papers.«arxiv-2609.30354».cor_seven`,
  `Papers.«arxiv-2609.30354».thm_seven_computable`,
  `Papers.«arxiv-2609.30354».thm_seven_algorithm`,
  `Papers.«arxiv-2609.30354».thm_seven_maxLeafGuarantee`.
- **Corollary 9 (`\label{cor:table}`), Remark 10 (`δ = 8` and `3 ≤ δ ≤ 6`), and witnesses**:
  `Papers.«arxiv-2609.30354».remark_eight_exact`,
  `Papers.«arxiv-2609.30354».remark_small_delta`,
  `Papers.«arxiv-2609.30354».tableApprox`,
  `Papers.«arxiv-2609.30354».linialConjectureCoeff`,
  `Papers.«arxiv-2609.30354».linialTableApprox`,
  `Papers.«arxiv-2609.30354».cor_table_improves_simarova`,
  `Papers.«arxiv-2609.30354».abstract_bounds_eight_nine_ten`,
  `Papers.«arxiv-2609.30354».witness_completeGraph_fin_eight`,
  `Papers.«arxiv-2609.30354».witness_prism_k7_noncomplete`.

## Source correspondence

- `jahanbekam-delta7-general.tex`, Lemma 6 (`\label{lem:z}`,
  lines 144–157): `cCoeff`, `zyEdgeCountSubgraph`, `ValidStageRun.lem_z_double_count`,
  `ValidStageRun.lem_z`, `lem_z_double_count`, `lem_z`.
- `jahanbekam-delta7-general.tex`, Theorem 7 (`\label{thm:main}`,
  lines 161–199): `eta`, `ValidStageRun.eq_rec`, `ValidStageRun.eta_mul_card_le_yCount`,
  `thm_main_of_validRun`, `thm_main_computable`, `thm_main_algorithm`,
  `thm_main_maxLeafGuarantee`, `thm_main_connectedDominationBound`.
- `jahanbekam-delta7-general.tex`, Corollary 8 (`\label{cor:seven}`,
  lines 201–207) and Theorem 1 (`\label{thm:7}`, lines 39–44): `cor_seven`,
  `thm_seven_computable`, `thm_seven_algorithm`, `thm_seven_maxLeafGuarantee`.
- `jahanbekam-delta7-general.tex`, Corollary 9 (`\label{cor:table}`,
  lines 209–239), Abstract (line 23), and Remark 10 (lines 241–243): `remark_eight_exact`,
  `remark_small_delta`, `tableApprox`, `linialConjectureCoeff`, `linialTableApprox`,
  `cor_table_improves_simarova`, `abstract_bounds_eight_nine_ten`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_30354

open SimpleGraph

/-! ### 1. Double-Counting Edges Between `Z_i` and `Y_i` (Lemma 6, `lem:z`) -/

section LemmaZ

variable {V : Type*} [Fintype V]

/-- The ratio parameter `c_i = β_i / (δ - a_δ + i + 1)` from Lemma 6 (`\label{lem:z}`). -/
def cCoeff (δ i : ℕ) : ℚ :=
  (beta δ i : ℚ) / ((δ : ℚ) - aDelta δ + i + 1)

theorem cCoeff_def (δ i : ℕ) :
    cCoeff δ i = (beta δ i : ℚ) / ((δ : ℚ) - aDelta δ + i + 1) := by
  rfl

/-- The number `e(Z(T), Y(T))` of edges of `G` between `Z(T)` and `Y(T)` for a subgraph `T`. -/
noncomputable def zyEdgeCountSubgraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : G.Subgraph) : ℕ := by
  classical
  exact ∑ w ∈ extVerts T, (G.neighborFinset w ∩ treeLeaves T).card

theorem zyEdgeCountSubgraph_eq_sum_treeLeaves (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : G.Subgraph) :
    zyEdgeCountSubgraph G T = ∑ l ∈ treeLeaves T, (nzNeighbors T l).card := by
  classical
  have hL : ∀ w ∈ extVerts T,
      (G.neighborFinset w ∩ treeLeaves T).card =
        ∑ l ∈ treeLeaves T, if G.Adj w l then 1 else 0 := by
    intro w _
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext l
    rw [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter, and_comm]
  have hR : ∀ l ∈ treeLeaves T,
      (nzNeighbors T l).card =
        ∑ w ∈ extVerts T, if G.Adj w l then 1 else 0 := by
    intro l _
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext w
    rw [mem_nzNeighbors_iff, Finset.mem_filter, mem_extVerts_iff, G.adj_comm, and_comm]
  dsimp [zyEdgeCountSubgraph]
  rw [Finset.sum_congr rfl hL, Finset.sum_comm, Finset.sum_congr rfl hR]

/-- Double-counting inequality from the proof of Lemma 6 (`\label{lem:z}`, line 154) for any valid
execution `run` and any `3 ≤ δ`, `0 ≤ i ≤ I_δ`:
`(δ - a_δ + i + 1) z_i ≤ e(Z_i, Y_i) ≤ β_i y_i`. -/
theorem ValidStageRun.lem_z_double_count {G : SimpleGraph V} [DecidableRel G.Adj] {δ i : ℕ}
    (run : ValidStageRun G δ) (hconn : G.Connected) (hδ : 3 ≤ δ) (hi : i ≤ iMax δ)
    (hmindeg : δ ≤ G.minDegree) :
    (δ - aDelta δ + i + 1) * zCount (run.tree i) ≤ zyEdgeCountSubgraph G (run.tree i) ∧
      zyEdgeCountSubgraph G (run.tree i) ≤ beta δ i * yCount (run.tree i) := by
  classical
  constructor
  · have hsum : ∑ _w ∈ extVerts (run.tree i), (δ - aDelta δ + i + 1) ≤
        zyEdgeCountSubgraph G (run.tree i) :=
      Finset.sum_le_sum fun w hw ↦ run.lem_struct_b_leaves hconn hδ hi hmindeg hw
    simpa [Finset.sum_const, smul_eq_mul, Nat.mul_comm, zCount_def] using hsum
  · rw [zyEdgeCountSubgraph_eq_sum_treeLeaves]
    have hsum : ∑ l ∈ treeLeaves (run.tree i), (nzNeighbors (run.tree i) l).card ≤
        ∑ _l ∈ treeLeaves (run.tree i), beta δ i :=
      Finset.sum_le_sum fun l hl ↦ run.lem_struct_a hi hl
    simpa [Finset.sum_const, smul_eq_mul, Nat.mul_comm, yCount_def] using hsum

/-- Lemma 6 (`\label{lem:z}`) for any valid execution `run` and any `3 ≤ δ`, `0 ≤ i ≤ I_δ`:
`z_i ≤ c_i y_i`. -/
theorem ValidStageRun.lem_z {G : SimpleGraph V} [DecidableRel G.Adj] {δ i : ℕ}
    (run : ValidStageRun G δ) (hconn : G.Connected) (hδ : 3 ≤ δ) (hi : i ≤ iMax δ)
    (hmindeg : δ ≤ G.minDegree) :
    (zCount (run.tree i) : ℚ) ≤ cCoeff δ i * yCount (run.tree i) := by
  obtain ⟨h1, h2⟩ := run.lem_z_double_count hconn hδ hi hmindeg
  have hnat : (δ - aDelta δ + i + 1) * zCount (run.tree i) ≤
      beta δ i * yCount (run.tree i) := h1.trans h2
  have had_le : aDelta δ ≤ δ - 1 := aDelta_le_sub_one hδ
  have hq : (((δ - aDelta δ + i + 1) * zCount (run.tree i) : ℕ) : ℚ) ≤
      ((beta δ i * yCount (run.tree i) : ℕ) : ℚ) := by exact_mod_cast hnat
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one,
    Nat.cast_mul] at hq
  have hden_pos : (0 : ℚ) < (δ : ℚ) - aDelta δ + i + 1 := by
    have : (aDelta δ : ℚ) ≤ ((δ - 1 : ℕ) : ℚ) := by exact_mod_cast had_le
    rw [Nat.cast_sub (by omega), Nat.cast_one] at this
    linarith
  rw [cCoeff_def, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  linarith

variable [Nonempty V]

/-- The number `e(Z_i, Y_i)` of edges of `G` between `Z_i` and `Y_i` for the canonical schedule. -/
noncomputable def zyEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (δ i : ℕ) : ℕ :=
  zyEdgeCountSubgraph G (stageTree G δ i)

theorem zyEdgeCount_eq_sum_treeLeaves (G : SimpleGraph V) [DecidableRel G.Adj] (δ i : ℕ) :
    zyEdgeCount G δ i =
      ∑ l ∈ treeLeaves (stageTree G δ i), (nzNeighbors (stageTree G δ i) l).card :=
  zyEdgeCountSubgraph_eq_sum_treeLeaves G (stageTree G δ i)

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Double-counting inequality of Lemma 6 (`\label{lem:z}`) for the canonical schedule. -/
theorem lem_z_double_count (hconn : G.Connected) {δ i : ℕ} (hδ : 3 ≤ δ)
    (hi : i ≤ iMax δ) (hmindeg : δ ≤ G.minDegree) :
    (δ - aDelta δ + i + 1) * zCount (stageTree G δ i) ≤ zyEdgeCount G δ i ∧
      zyEdgeCount G δ i ≤ beta δ i * yCount (stageTree G δ i) := by
  simpa [zyEdgeCount, canonicalStageRun_tree] using
    (canonicalStageRun G hδ hmindeg).lem_z_double_count hconn hδ hi hmindeg

/-- Lemma 6 (`\label{lem:z}`) for the canonical schedule (`3 ≤ δ`, `0 ≤ i ≤ I_δ`):
`z_i ≤ c_i y_i`. -/
theorem lem_z (hconn : G.Connected) {δ i : ℕ} (hδ : 3 ≤ δ)
    (hi : i ≤ iMax δ) (hmindeg : δ ≤ G.minDegree) :
    (zCount (stageTree G δ i) : ℚ) ≤ cCoeff δ i * yCount (stageTree G δ i) := by
  simpa [canonicalStageRun_tree] using
    (canonicalStageRun G hδ hmindeg).lem_z hconn hδ hi hmindeg

end LemmaZ

/-! ### 2. The General Recursion and Proof of Theorem 7 (`thm:main`) -/

section TheoremMain

/-- The recursive sequence `η_0, η_1, ..., η_{I_δ}` from Theorem 7 (`\label{thm:main}`). -/
def eta (δ : ℕ) : ℕ → ℚ
  | 0 => 1 / (1 + 3 / ((δ : ℚ) - 2) + cCoeff δ 0)
  | i + 1 =>
    (1 + (kappa δ 1 - 3 / ((δ : ℚ) - 2)) * eta δ 0 +
      (Finset.Ico 1 (i + 1)).attach.sum fun ⟨j, hj⟩ ↦
        have : j < i + 1 := (Finset.mem_Ico.mp hj).2
        (kappa δ (j + 1) - kappa δ j) * eta δ j) /
    (1 + cCoeff δ (i + 1) + kappa δ (i + 1))

/-- Base equation `η_0 = 1 / (1 + 3 / (δ - 2) + c_0)` of Theorem 7 (`\label{thm:main}`). -/
theorem eta_zero (δ : ℕ) :
    eta δ 0 = 1 / (1 + 3 / ((δ : ℚ) - 2) + cCoeff δ 0) := by
  rw [eta]

/-- Step equation for `η_{i+1}` of Theorem 7 (`\label{thm:main}`). -/
theorem eta_succ (δ i : ℕ) :
    eta δ (i + 1) =
      (1 + (kappa δ 1 - 3 / ((δ : ℚ) - 2)) * eta δ 0 +
        ∑ j ∈ Finset.Ico 1 (i + 1), (kappa δ (j + 1) - kappa δ j) * eta δ j) /
      (1 + cCoeff δ (i + 1) + kappa δ (i + 1)) := by
  conv_lhs => rw [eta]
  congr 2
  exact Finset.sum_attach (Finset.Ico 1 (i + 1))
    (fun j ↦ (kappa δ (j + 1) - kappa δ j) * eta δ j)

/-- Step equation for `η_i` (`1 ≤ i`) matching equation (166) of Theorem 7 (`\label{thm:main}`). -/
theorem eta_of_one_le {δ i : ℕ} (hi : 1 ≤ i) :
    eta δ i =
      (1 + (kappa δ 1 - 3 / ((δ : ℚ) - 2)) * eta δ 0 +
        ∑ j ∈ Finset.Ico 1 i, (kappa δ (j + 1) - kappa δ j) * eta δ j) /
      (1 + cCoeff δ i + kappa δ i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact eta_succ δ m

/-- The numerator `1 + (κ_1 - 3/(δ - 2)) η_0 + ∑_{j=1}^{i-1} (κ_{j+1} - κ_j) η_j` of `η_i`. -/
def etaNum (δ i : ℕ) : ℚ :=
  1 + (kappa δ 1 - 3 / ((δ : ℚ) - 2)) * eta δ 0 +
    ∑ j ∈ Finset.Ico 1 i, (kappa δ (j + 1) - kappa δ j) * eta δ j

theorem etaNum_one (δ : ℕ) :
    etaNum δ 1 = 1 + (kappa δ 1 - 3 / ((δ : ℚ) - 2)) * eta δ 0 := by
  simp [etaNum]

theorem eta_eq_etaNum_div {δ i : ℕ} (hi : 1 ≤ i) :
    eta δ i = etaNum δ i / (1 + cCoeff δ i + kappa δ i) := by
  rw [eta_of_one_le hi, etaNum]

theorem etaNum_succ {δ i : ℕ} (hi : 1 ≤ i) :
    etaNum δ (i + 1) = etaNum δ i + (kappa δ (i + 1) - kappa δ i) * eta δ i := by
  rw [etaNum, etaNum, Finset.sum_Ico_succ_top hi]
  ring

theorem cCoeff_nonneg {δ i : ℕ} (hδ : 3 ≤ δ) : 0 ≤ cCoeff δ i := by
  have had_le : aDelta δ ≤ δ - 1 := aDelta_le_sub_one hδ
  have hden : (0 : ℚ) ≤ (δ : ℚ) - aDelta δ + i + 1 := by
    have : (aDelta δ : ℚ) ≤ ((δ - 1 : ℕ) : ℚ) := by exact_mod_cast had_le
    rw [Nat.cast_sub (by omega), Nat.cast_one] at this
    linarith
  exact div_nonneg (Nat.cast_nonneg _) hden

theorem kappa_pos {δ i : ℕ} (hδ : 3 ≤ δ) (hi : i ≤ iMax δ) : 0 < kappa δ i := by
  have had_pos : 1 ≤ aDelta δ - i - 1 := one_le_aDelta_sub_sub_one hδ hi
  have hden : (0 : ℚ) < (aDelta δ : ℚ) - i - 1 := by
    have : (1 : ℚ) ≤ ((aDelta δ - i - 1 : ℕ) : ℚ) := by exact_mod_cast had_pos
    have hi_le_ad : i + 1 ≤ aDelta δ := by omega
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at this
    linarith
  exact div_pos zero_lt_two hden

/-- For `j + 1 ≤ I_δ` (with `3 ≤ δ`), `κ_j ≤ κ_{j+1}` (`κ_{j+1} - κ_j ≥ 0`). -/
theorem kappa_le_kappa_succ {δ j : ℕ} (hδ : 3 ≤ δ) (hj : j + 1 ≤ iMax δ) :
    kappa δ j ≤ kappa δ (j + 1) := by
  have had_pos : 1 ≤ aDelta δ - (j + 1) - 1 := one_le_aDelta_sub_sub_one hδ hj
  have hj_le_ad : j + 2 ≤ aDelta δ := by omega
  have hden1 : (0 : ℚ) < (aDelta δ : ℚ) - (j + 1 : ℕ) - 1 := by
    have : (1 : ℚ) ≤ ((aDelta δ - (j + 1) - 1 : ℕ) : ℚ) := by exact_mod_cast had_pos
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at this
    linarith
  have hden2 : (aDelta δ : ℚ) - (j + 1 : ℕ) - 1 ≤ (aDelta δ : ℚ) - j - 1 := by
    push_cast
    linarith
  rw [kappa_def, kappa_def]
  exact div_le_div_of_nonneg_left (by norm_num) hden1 hden2

/-- Equation (196) in the proof of Theorem 7 (`\label{thm:main}`):
for `4 ≤ δ`, `3 / (δ - 2) < 6 / (2δ - 5) ≤ 2 / (a_δ - 2) = κ_1`. -/
theorem three_div_sub_two_lt_kappa_one {δ : ℕ} (hδ : 4 ≤ δ) :
    3 / ((δ : ℚ) - 2) < 6 / (2 * (δ : ℚ) - 5) ∧
      6 / (2 * (δ : ℚ) - 5) ≤ kappa δ 1 := by
  have hδq : (4 : ℚ) ≤ (δ : ℚ) := by exact_mod_cast hδ
  have hden1 : (0 : ℚ) < (δ : ℚ) - 2 := by linarith
  have hden2 : (0 : ℚ) < 2 * (δ : ℚ) - 5 := by linarith
  constructor
  · rw [div_lt_div_iff₀ hden1 hden2]
    linarith
  · have had_bound : 3 * (aDelta δ - 2) ≤ 2 * δ - 5 := by
      rw [aDelta_eq_div (by omega)]
      omega
    have had_ge : 1 ≤ aDelta δ - 2 := by
      rw [aDelta_eq_div (by omega)]
      omega
    have hq_bound : (3 : ℚ) * ((aDelta δ : ℚ) - 2) ≤ 2 * (δ : ℚ) - 5 := by
      have hcast : ((3 * (aDelta δ - 2) : ℕ) : ℚ) ≤ ((2 * δ - 5 : ℕ) : ℚ) := by
        exact_mod_cast had_bound
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_ofNat,
        Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hcast
      exact hcast
    have hden3 : (0 : ℚ) < (aDelta δ : ℚ) - 2 := by
      have hcast : (1 : ℚ) ≤ ((aDelta δ - 2 : ℕ) : ℚ) := by exact_mod_cast had_ge
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at hcast
      linarith
    rw [kappa_def, Nat.cast_one, show (aDelta δ : ℚ) - 1 - 1 = (aDelta δ : ℚ) - 2 by ring,
      div_le_div_iff₀ hden2 hden3]
    linarith

/-- Summation-by-parts identity from lines 183–185 of the proof of Theorem 7 (`\label{thm:main}`):
`∑_{j=1}^i κ_j (y_j - y_{j-1}) = -κ_1 y_0 + ∑_{j=1}^{i-1} (κ_j - κ_{j+1}) y_j + κ_i y_i`. -/
theorem sum_kappa_mul_sub_eq (δ : ℕ) (y : ℕ → ℚ) {i : ℕ} (hi : 1 ≤ i) :
    (∑ j ∈ Finset.Ico 1 (i + 1), kappa δ j * (y j - y (j - 1))) =
      -kappa δ 1 * y 0 +
        (∑ j ∈ Finset.Ico 1 i, (kappa δ j - kappa δ (j + 1)) * y j) +
        kappa δ i * y i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  induction m with
  | zero =>
    simp only [zero_add, Finset.Ico_self, Finset.sum_empty, Nat.reduceAdd]
    rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty]
    ring
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hm2 : 1 ≤ m + 1 + 1 := by omega
    rw [Finset.sum_Ico_succ_top hm2, ih hm1, Finset.sum_Ico_succ_top hm1]
    have hsub : m + 1 + 1 - 1 = m + 1 := rfl
    rw [hsub]
    ring

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Equation (192) (`\label{eq:rec}`) in the proof of Theorem 7 (`\label{thm:main}`) for any valid
execution `run` and any `3 ≤ δ`, `1 ≤ i ≤ I_δ`:
`(1 + c_i + κ_i) y_i ≥ n + (κ_1 - 3 / (δ - 2)) y_0 + ∑_{j=1}^{i-1} (κ_{j+1} - κ_j) y_j`. -/
theorem ValidStageRun.eq_rec {δ : ℕ} (run : ValidStageRun G δ) (hconn : G.Connected) {i : ℕ}
    (hδ : 3 ≤ δ) (hi1 : 1 ≤ i) (hi : i ≤ iMax δ) (hmindeg : δ ≤ G.minDegree) :
    (Fintype.card V : ℚ) +
        (kappa δ 1 - 3 / ((δ : ℚ) - 2)) * yCount (run.tree 0) +
        (∑ j ∈ Finset.Ico 1 i,
          (kappa δ (j + 1) - kappa δ j) * yCount (run.tree j)) ≤
      (1 + cCoeff δ i + kappa δ i) * yCount (run.tree i) := by
  let x : ℕ → ℚ := fun j ↦ xCount (run.tree j)
  let y : ℕ → ℚ := fun j ↦ yCount (run.tree j)
  have htel : (∑ j ∈ Finset.Ico 1 (i + 1), (x j - x (j - 1))) = x i - x 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi1
    induction m with
    | zero =>
      rw [zero_add, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hm2 : 1 ≤ m + 1 + 1 := by omega
      rw [Finset.sum_Ico_succ_top hm2, ih hm1 (by omega)]
      have hsub : m + 1 + 1 - 1 = m + 1 := rfl
      rw [hsub]
      ring
  have hsum_le :
      (∑ j ∈ Finset.Ico 1 (i + 1), (x j - x (j - 1))) ≤
        ∑ j ∈ Finset.Ico 1 (i + 1), kappa δ j * (y j - y (j - 1)) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hji⟩
    exact run.lem_ratio_step hδ hj1 (by omega) hmindeg
  rw [htel, sum_kappa_mul_sub_eq δ y hi1] at hsum_le
  have hx0 : x 0 ≤ (3 / ((δ : ℚ) - 2)) * y 0 := run.lem_ratio_zero hδ hmindeg
  have hzi : (zCount (run.tree i) : ℚ) ≤ cCoeff δ i * y i := run.lem_z hconn hδ hi hmindeg
  have hpart : x i + y i + zCount (run.tree i) = (Fintype.card V : ℚ) := by
    dsimp [x, y]
    exact_mod_cast xCount_add_yCount_add_zCount (run.tree i)
  have hneg_sum :
      (∑ j ∈ Finset.Ico 1 i, (kappa δ j - kappa δ (j + 1)) * y j) =
        -(∑ j ∈ Finset.Ico 1 i, (kappa δ (j + 1) - kappa δ j) * y j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hneg_sum] at hsum_le
  linarith

/-- Base case `i = 0` of the induction in Theorem 7 (`\label{thm:main}`): `y_0 ≥ η_0 n` for any
valid execution `run` and any `3 ≤ δ`. -/
theorem ValidStageRun.eta_zero_mul_card_le_yCount {δ : ℕ} (run : ValidStageRun G δ)
    (hconn : G.Connected) (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) :
    eta δ 0 * Fintype.card V ≤ yCount (run.tree 0) := by
  have hx0 := run.lem_ratio_zero hδ hmindeg
  have hz0 := run.lem_z hconn hδ (Nat.zero_le _) hmindeg
  have hpart : (xCount (run.tree 0) : ℚ) + yCount (run.tree 0) +
      zCount (run.tree 0) = Fintype.card V := by
    exact_mod_cast xCount_add_yCount_add_zCount (run.tree 0)
  have hc0 : 0 ≤ cCoeff δ 0 := cCoeff_nonneg hδ
  have hδ2 : (0 : ℚ) < (δ : ℚ) - 2 := by
    have : (3 : ℚ) ≤ (δ : ℚ) := by exact_mod_cast hδ
    linarith
  have h3_pos : (0 : ℚ) < 3 / ((δ : ℚ) - 2) := div_pos (by norm_num) hδ2
  have hden_pos : (0 : ℚ) < 1 + 3 / ((δ : ℚ) - 2) + cCoeff δ 0 := by linarith
  rw [eta_zero, one_div_mul_eq_div, div_le_iff₀ hden_pos]
  linarith

/-- Inductive bound of Theorem 7 (`\label{thm:main}`, line 173) for any valid execution `run` and
any `3 ≤ δ`, `0 ≤ i ≤ I_δ`: `y_i ≥ η_i n`. -/
theorem ValidStageRun.eta_mul_card_le_yCount {δ : ℕ} (run : ValidStageRun G δ)
    (hconn : G.Connected) {i : ℕ} (hδ : 3 ≤ δ) (hi : i ≤ iMax δ) (hmindeg : δ ≤ G.minDegree) :
    eta δ i * Fintype.card V ≤ yCount (run.tree i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · exact run.eta_zero_mul_card_le_yCount hconn hδ hmindeg
    · have hrec := run.eq_rec hconn hδ hi_pos hi hmindeg
      have hδ4 : 4 ≤ δ := by
        have hI := iMax_eq_div hδ
        omega
      have hk1_pos : 0 ≤ kappa δ 1 - 3 / ((δ : ℚ) - 2) := by
        obtain ⟨h1, h2⟩ := three_div_sub_two_lt_kappa_one hδ4
        linarith
      have hy0 : eta δ 0 * Fintype.card V ≤ yCount (run.tree 0) :=
        ih 0 hi_pos (Nat.zero_le _)
      have hterm0 :
          (kappa δ 1 - 3 / ((δ : ℚ) - 2)) * (eta δ 0 * Fintype.card V) ≤
            (kappa δ 1 - 3 / ((δ : ℚ) - 2)) * yCount (run.tree 0) :=
        mul_le_mul_of_nonneg_left hy0 hk1_pos
      have hsum_ge :
          (∑ j ∈ Finset.Ico 1 i,
            (kappa δ (j + 1) - kappa δ j) * (eta δ j * Fintype.card V)) ≤
          ∑ j ∈ Finset.Ico 1 i,
            (kappa δ (j + 1) - kappa δ j) * yCount (run.tree j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rcases Finset.mem_Ico.mp hj with ⟨_, hji⟩
        have hkj : 0 ≤ kappa δ (j + 1) - kappa δ j :=
          sub_nonneg.mpr (kappa_le_kappa_succ hδ (by omega))
        exact mul_le_mul_of_nonneg_left (ih j hji (by omega)) hkj
      have hsum_factor :
          (∑ j ∈ Finset.Ico 1 i,
            (kappa δ (j + 1) - kappa δ j) * (eta δ j * Fintype.card V)) =
          (∑ j ∈ Finset.Ico 1 i, (kappa δ (j + 1) - kappa δ j) * eta δ j) *
            Fintype.card V := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_factor] at hsum_ge
      have hci : 0 ≤ cCoeff δ i := cCoeff_nonneg hδ
      have hki : 0 < kappa δ i := kappa_pos hδ hi
      have hden_pos : 0 < 1 + cCoeff δ i + kappa δ i := by linarith
      rw [eta_of_one_le hi_pos, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
      linarith

/-- Theorem 7 (`\label{thm:main}`, arbitrary-order form, valid for every `3 ≤ δ`): for every valid
execution `run` of Section 2 (any maximum-degree root and any stage extension order) and every
valid final leaf-attachment map `π`, the resulting spanning tree has at least `η_{I_δ} n`
leaves. -/
theorem thm_main_of_validRun {δ : ℕ} (run : ValidStageRun G δ) (hconn : G.Connected)
    (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) (π : V → V)
    (hπ : IsValidAttachMap G (run.tree (iMax δ)) π)
    [DecidableRel (finalSpanningTree (run.isSubtree hδ le_rfl hmindeg) hπ).toSimpleGraph.Adj] :
    eta δ (iMax δ) * Fintype.card V ≤
      ((finalSpanningTree (run.isSubtree hδ le_rfl hmindeg) hπ).toSimpleGraph.leaves.card : ℚ) :=
  (run.eta_mul_card_le_yCount hconn hδ le_rfl hmindeg).trans
    (by exact_mod_cast lem_final_of_validRun run hδ hmindeg hπ)

/-- Theorem 7 (`\label{thm:main}`, computable polynomial-time algorithm for every `3 ≤ δ`):
no extra `Nonempty` or classical `DecidableRel` hypotheses are needed. -/
theorem thm_main_computable_of_three_le [LinearOrder V] (hconn : G.Connected) {δ : ℕ}
    (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) :
    eta δ (iMax δ) * Fintype.card V ≤
      ((computableSpanningTree G hconn δ hδ hmindeg).toSimpleGraph.leaves.card : ℚ) := by
  let : Nonempty V := hconn.nonempty
  have hy := (computableStageRun G hδ hmindeg).eta_mul_card_le_yCount hconn hδ le_rfl hmindeg
  have hfin := computableSpanningTree_card_leaves_ge G hconn hδ hmindeg
  exact hy.trans (by exact_mod_cast hfin)

/-- Theorem 7 (`\label{thm:main}`, computable polynomial-time algorithmic bound for `7 ≤ δ`). -/
theorem thm_main_computable [LinearOrder V] (hconn : G.Connected) {δ : ℕ}
    (hδ : 7 ≤ δ) (hmindeg : δ ≤ G.minDegree) :
    eta δ (iMax δ) * Fintype.card V ≤
      ((computableSpanningTree G hconn δ (by omega) hmindeg).toSimpleGraph.leaves.card : ℚ) :=
  thm_main_computable_of_three_le hconn (by omega) hmindeg

/-- Equation (192) (`\label{eq:rec}`) instantiated on the canonical schedule. -/
theorem eq_rec_stageTree [Nonempty V] (hconn : G.Connected) {δ i : ℕ} (hδ : 3 ≤ δ)
    (hi1 : 1 ≤ i) (hi : i ≤ iMax δ) (hmindeg : δ ≤ G.minDegree) :
    (Fintype.card V : ℚ) +
        (kappa δ 1 - 3 / ((δ : ℚ) - 2)) * yCount (stageTree G δ 0) +
        (∑ j ∈ Finset.Ico 1 i,
          (kappa δ (j + 1) - kappa δ j) * yCount (stageTree G δ j)) ≤
      (1 + cCoeff δ i + kappa δ i) * yCount (stageTree G δ i) := by
  simpa [canonicalStageRun_tree] using
    (canonicalStageRun G hδ hmindeg).eq_rec hconn hδ hi1 hi hmindeg

/-- Base case `i = 0` instantiated on the canonical schedule. -/
theorem eta_zero_mul_card_le_yCount_stageTree [Nonempty V] (hconn : G.Connected) {δ : ℕ}
    (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) :
    eta δ 0 * Fintype.card V ≤ yCount (stageTree G δ 0) := by
  simpa [canonicalStageRun_tree] using
    (canonicalStageRun G hδ hmindeg).eta_zero_mul_card_le_yCount hconn hδ hmindeg

/-- Inductive bound `y_i ≥ η_i n` instantiated on the canonical schedule. -/
theorem eta_mul_card_le_yCount_stageTree [Nonempty V] (hconn : G.Connected) {δ i : ℕ}
    (hδ : 3 ≤ δ) (hi : i ≤ iMax δ) (hmindeg : δ ≤ G.minDegree) :
    eta δ i * Fintype.card V ≤ yCount (stageTree G δ i) := by
  simpa [canonicalStageRun_tree] using
    (canonicalStageRun G hδ hmindeg).eta_mul_card_le_yCount hconn hδ hi hmindeg

/-- Theorem 7 (`\label{thm:main}`, canonical-schedule bound): for `δ ≥ 7` and any connected
`n`-vertex simple graph `G` with minimum degree at least `δ`, the algorithm produces a spanning
tree of `G` with at least `η_{I_δ} n` leaves. -/
theorem thm_main_algorithm [Nonempty V] (hconn : G.Connected) {δ : ℕ} (hδ : 7 ≤ δ)
    (hmindeg : δ ≤ G.minDegree)
    [DecidableRel (algorithmOutput G hconn δ (by omega) hmindeg).toSimpleGraph.Adj] :
    eta δ (iMax δ) * Fintype.card V ≤
      ((algorithmOutput G hconn δ (by omega) hmindeg).toSimpleGraph.leaves.card : ℚ) := by
  have hδ3 : 3 ≤ δ := by omega
  have hy := eta_mul_card_le_yCount_stageTree hconn hδ3 le_rfl hmindeg
  have hfin := lem_final hconn hδ3 hmindeg
  exact hy.trans (by exact_mod_cast hfin)

theorem eta_le_one {δ : ℕ} (hδ : 3 ≤ δ) : eta δ (iMax δ) ≤ 1 := by
  let G₀ : SimpleGraph (Fin (δ + 1)) := ⊤
  have hconn : G₀.Connected := connected_top
  have hmindeg : δ ≤ G₀.minDegree := by
    obtain ⟨v, hv⟩ := G₀.exists_minimal_degree_vertex
    rw [hv, ← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl,
      Finset.card_singleton, Fintype.card_fin]
    omega
  have h1 := thm_main_computable_of_three_le (G := G₀) hconn hδ hmindeg
  have h2 : ((computableSpanningTree G₀ hconn δ hδ hmindeg).toSimpleGraph.leaves.card : ℚ) ≤
      (Fintype.card (Fin (δ + 1)) : ℚ) := by
    exact_mod_cast Finset.card_le_univ _
  have h3 : eta δ (iMax δ) * (Fintype.card (Fin (δ + 1)) : ℚ) ≤
      1 * (Fintype.card (Fin (δ + 1)) : ℚ) := by
    linarith
  have hpos : (0 : ℚ) < (Fintype.card (Fin (δ + 1)) : ℚ) := by
    rw [Fintype.card_fin]
    positivity
  exact le_of_mul_le_mul_right h3 hpos

private theorem card_leaves_eq_of_dec {α : Type*} [Fintype α] (H : SimpleGraph α)
    (d₁ d₂ : DecidableRel H.Adj) :
    (@SimpleGraph.leaves α H _ d₁).card = (@SimpleGraph.leaves α H _ d₂).card := by
  have heq : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst heq
  rfl

/-- General extremal guarantee bound for every `3 ≤ δ` and every `n : ℕ`:
`l(n, δ) ≥ η_{I_δ} n`. -/
theorem thm_main_maxLeafGuarantee_of_three_le (n : ℕ) {δ : ℕ} (hδ : 3 ≤ δ) :
    eta δ (iMax δ) * n ≤ (maxLeafGuarantee n δ : ℚ) := by
  let m : ℕ := ⌈eta δ (iMax δ) * n⌉₊
  have hm_ge : eta δ (iMax δ) * n ≤ (m : ℚ) := Nat.le_ceil _
  have hm_le_n : m ≤ n := by
    rw [Nat.ceil_le]
    have hle1 : eta δ (iMax δ) ≤ 1 := eta_le_one hδ
    nlinarith
  have hm_le_l : m ≤ maxLeafGuarantee n δ := by
    refine le_maxLeafGuarantee_of_forall hm_le_n fun G _ hconn hmindeg ↦ ?_
    let T := computableSpanningTree G hconn δ hδ hmindeg
    have hT := thm_main_computable_of_three_le hconn hδ hmindeg
    rw [Fintype.card_fin] at hT
    refine ⟨T, ?_⟩
    have hm_le : m ≤ (@SimpleGraph.leaves (Fin n) T.toSimpleGraph _ _).card := Nat.ceil_le.mpr hT
    rwa [card_leaves_eq_of_dec T.toSimpleGraph _ _] at hm_le
  exact hm_ge.trans (by exact_mod_cast hm_le_l)

/-- Theorem 7 (`\label{thm:main}`, guarantee bound): for `δ ≥ 7` and every `n : ℕ`,
`l(n, δ) ≥ η_{I_δ} n`. -/
theorem thm_main_maxLeafGuarantee (n : ℕ) {δ : ℕ} (hδ : 7 ≤ δ) :
    eta δ (iMax δ) * n ≤ (maxLeafGuarantee n δ : ℚ) :=
  thm_main_maxLeafGuarantee_of_three_le n (by omega)

/-- Connected-domination corollary combining Section 1 (line 31) with Theorem 7
(`\label{thm:main}`): for `δ ≥ 7` and `δ < n`, every connected `n`-vertex graph with minimum
degree at least `δ` has connected domination number `γ_c(G) ≤ n - l(n, δ) ≤ (1 - η_{I_δ}) n`. -/
theorem thm_main_connectedDominationBound (n : ℕ) {δ : ℕ} (hδ : 7 ≤ δ) (hn : δ < n) :
    (connectedDominationBound n δ : ℚ) ≤ (1 - eta δ (iMax δ)) * n ∧
      (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → δ ≤ G.minDegree →
        (G.connectedDominationNumber.toNat : ℚ) ≤ (1 - eta δ (iMax δ)) * n) := by
  have hmain := thm_main_maxLeafGuarantee n hδ
  have hle_n : maxLeafGuarantee n δ ≤ n := maxLeafGuarantee_le_card n δ
  have hbound : (connectedDominationBound n δ : ℚ) ≤ (1 - eta δ (iMax δ)) * n := by
    rw [connectedDominationBound_def, Nat.cast_sub hle_n]
    linarith
  refine ⟨hbound, fun G _ hconn hmindeg ↦ ?_⟩
  have hhas : HasSpanningTreeWithLeaves G (maxLeafGuarantee n δ) := by
    simpa [Fintype.card_fin] using hasSpanningTreeWithLeaves_maxLeafGuarantee hconn hmindeg
  have hdom := (hasSpanningTreeWithLeaves_iff_connectedDominationNumber_le hconn
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; exact hle_n)).mp hhas
  rw [Fintype.card_fin] at hdom
  have hnat : G.connectedDominationNumber.toNat ≤ connectedDominationBound n δ := by
    rw [connectedDominationBound_def]
    exact ENat.toNat_le_of_le_natCast hdom
  exact (by exact_mod_cast hnat : (G.connectedDominationNumber.toNat : ℚ) ≤
    (connectedDominationBound n δ : ℚ)).trans hbound

end TheoremMain

/-! ### 3. Corollary 8 (`cor:seven`) and Theorem 1 (`thm:7`) for Minimum Degree `δ = 7` -/

section DegreeSeven

theorem aDelta_seven : aDelta 7 = 5 := by
  rw [aDelta_eq_div (by decide)]

theorem iMax_seven : iMax 7 = 3 := by
  rw [iMax_eq_div (by decide)]

theorem beta_seven :
    beta 7 0 = 2 ∧ beta 7 1 = 2 ∧ beta 7 2 = 1 ∧ beta 7 3 = 1 := by
  have hI : iMax 7 = 3 := iMax_seven
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [beta_eq_div (by decide) (by omega)]

theorem cCoeff_seven :
    cCoeff 7 0 = 2 / 3 ∧ cCoeff 7 1 = 1 / 2 ∧ cCoeff 7 2 = 1 / 5 ∧ cCoeff 7 3 = 1 / 6 := by
  rcases beta_seven with ⟨hb0, hb1, hb2, hb3⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [cCoeff_def, aDelta_seven]; simp only [hb0, hb1, hb2, hb3]; norm_num)

theorem kappa_seven :
    kappa 7 1 = 2 / 3 ∧ kappa 7 2 = 1 ∧ kappa 7 3 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [kappa_def, aDelta_seven]; norm_num)

theorem eta_seven_zero : eta 7 0 = 15 / 34 := by
  rw [eta_zero, cCoeff_seven.1]
  norm_num

theorem eta_seven_one : eta 7 1 = 105 / 221 := by
  rw [eta_eq_etaNum_div (by decide), etaNum_one, eta_seven_zero,
    cCoeff_seven.2.1, kappa_seven.1]
  norm_num

theorem eta_seven_two : eta 7 2 = 2625 / 4862 := by
  have hnum2 : etaNum 7 2 = 525 / 442 := by
    rw [etaNum_succ (by decide), etaNum_one, eta_seven_zero, eta_seven_one,
      kappa_seven.1, kappa_seven.2.1]
    norm_num
  rw [eta_eq_etaNum_div (by decide), hnum2, cCoeff_seven.2.2.1, kappa_seven.2.1]
  norm_num

theorem eta_seven_three : eta 7 3 = 25200 / 46189 := by
  have hnum2 : etaNum 7 2 = 525 / 442 := by
    rw [etaNum_succ (by decide), etaNum_one, eta_seven_zero, eta_seven_one,
      kappa_seven.1, kappa_seven.2.1]
    norm_num
  have hnum3 : etaNum 7 3 = 4200 / 2431 := by
    rw [etaNum_succ (by decide), hnum2, eta_seven_two, kappa_seven.2.1, kappa_seven.2.2]
    norm_num
  rw [eta_eq_etaNum_div (by decide), hnum3, cCoeff_seven.2.2.2, kappa_seven.2.2]
  norm_num

/-- Corollary 8 (`\label{cor:seven}`): exact values of `a_7`, `I_7`, `(β_0, β_1, β_2, β_3)`,
`(c_0, c_1, c_2, c_3)`, and `(η_0, η_1, η_2, η_3)` for `δ = 7`, with
`η_3 = 25200 / 46189 > 0.5455`. -/
theorem cor_seven :
    aDelta 7 = 5 ∧
      iMax 7 = 3 ∧
      (beta 7 0, beta 7 1, beta 7 2, beta 7 3) = (2, 2, 1, 1) ∧
      (cCoeff 7 0, cCoeff 7 1, cCoeff 7 2, cCoeff 7 3) = (2 / 3, 1 / 2, 1 / 5, 1 / 6) ∧
      eta 7 0 = 15 / 34 ∧
      eta 7 1 = 105 / 221 ∧
      eta 7 2 = 2625 / 4862 ∧
      eta 7 3 = 25200 / 46189 ∧
      (5455 : ℚ) / 10000 < eta 7 (iMax 7) := by
  rcases beta_seven with ⟨hb0, hb1, hb2, hb3⟩
  rcases cCoeff_seven with ⟨hc0, hc1, hc2, hc3⟩
  refine ⟨aDelta_seven, iMax_seven, by simp [hb0, hb1, hb2, hb3],
    by simp [hc0, hc1, hc2, hc3], eta_seven_zero, eta_seven_one, eta_seven_two,
    eta_seven_three, ?_⟩
  rw [iMax_seven, eta_seven_three]
  norm_num

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Theorem 1 (`\label{thm:7}`, computable polynomial-time algorithmic bound): for any connected
`n`-vertex simple graph `G` with minimum degree at least `7`, the computable algorithm finds a
spanning tree of `G` with at least `(25200 / 46189) n > 0.5455 n` leaves in polynomial time
(with explicit operation bound from Remark 11). -/
theorem thm_seven_computable [LinearOrder V] (hconn : G.Connected) (hmindeg : 7 ≤ G.minDegree) :
    let : Nonempty V := hconn.nonempty
    ((25200 : ℚ) / 46189) * Fintype.card V ≤
      ((computableSpanningTree G hconn 7 (by decide) hmindeg).toSimpleGraph.leaves.card : ℚ) ∧
    ((5455 : ℚ) / 10000) * Fintype.card V <
      ((25200 : ℚ) / 46189) * Fintype.card V ∧
    computableTotalCost G 7 ≤
      (2 * Fintype.card V) * (Fintype.card V ^ 3 + Fintype.card V ^ 2 + Fintype.card V) +
        Fintype.card V ^ 2 + Fintype.card V := by
  let : Nonempty V := hconn.nonempty
  have hmain := thm_main_computable hconn (by decide : 7 ≤ 7) hmindeg
  rw [iMax_seven, eta_seven_three] at hmain
  have hpos : (0 : ℚ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hpoly := (remark_polytime G hconn (by decide : 3 ≤ 7) hmindeg).2.2.2
  exact ⟨hmain, by nlinarith, hpoly⟩

/-- Theorem 1 (`\label{thm:7}`, canonical-schedule algorithmic bound). -/
theorem thm_seven_algorithm [Nonempty V] (hconn : G.Connected) (hmindeg : 7 ≤ G.minDegree)
    [DecidableRel (algorithmOutput G hconn 7 (by decide) hmindeg).toSimpleGraph.Adj] :
    ((25200 : ℚ) / 46189) * Fintype.card V ≤
      ((algorithmOutput G hconn 7 (by decide) hmindeg).toSimpleGraph.leaves.card : ℚ) ∧
    ((5455 : ℚ) / 10000) * Fintype.card V <
      ((25200 : ℚ) / 46189) * Fintype.card V := by
  have hmain := thm_main_algorithm hconn (by decide : 7 ≤ 7) hmindeg
  rw [iMax_seven, eta_seven_three] at hmain
  have hpos : (0 : ℚ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨hmain, ?_⟩
  nlinarith

/-- Theorem 1 (`\label{thm:7}`, guarantee bound): `l(n, 7) ≥ (25200 / 46189) n > 0.5455 n`
(for `n ≥ 1`). -/
theorem thm_seven_maxLeafGuarantee (n : ℕ) :
    ((25200 : ℚ) / 46189) * n ≤ (maxLeafGuarantee n 7 : ℚ) ∧
      (1 ≤ n → ((5455 : ℚ) / 10000) * n < ((25200 : ℚ) / 46189) * n) := by
  have hmain := thm_main_maxLeafGuarantee n (by decide : 7 ≤ 7)
  rw [iMax_seven, eta_seven_three] at hmain
  refine ⟨hmain, fun hn ↦ ?_⟩
  have hn_pos : (0 : ℚ) < n := by exact_mod_cast hn
  nlinarith

end DegreeSeven

/-! ### 4. Corollary 9 (`cor:table`), Remark 10, Abstract Bounds, and Non-Vacuity Witnesses -/

section TableAndWitness

/-- Fast computable evaluator for `η_{I_δ}(δ)` using `ℕ` division formulas for `a_δ`, `I_δ`, and
`β_i`. -/
def fastEtaStep (δ a : ℕ) (eta0 : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, eta0)
  | 1 =>
    let k1 : ℚ := 2 / ((a : ℚ) - 1 - 1)
    let c1 : ℚ := (((2 * δ + 1 - 3 * 1) / 6 : ℕ) : ℚ) / ((δ : ℚ) - a + 1 + 1)
    let num1 : ℚ := 1 + (k1 - 3 / ((δ : ℚ) - 2)) * eta0
    (num1, num1 / (1 + c1 + k1))
  | i + 2 =>
    let prev := fastEtaStep δ a eta0 (i + 1)
    let ki : ℚ := 2 / ((a : ℚ) - (i + 1 : ℕ) - 1)
    let ki1 : ℚ := 2 / ((a : ℚ) - (i + 2 : ℕ) - 1)
    let ci1 : ℚ :=
      (((2 * δ + 1 - 3 * (i + 2)) / 6 : ℕ) : ℚ) / ((δ : ℚ) - a + (i + 2 : ℕ) + 1)
    let num_next : ℚ := prev.1 + (ki1 - ki) * prev.2
    (num_next, num_next / (1 + ci1 + ki1))

/-- Fast rational evaluator for `η_i(δ)` on `3 ≤ δ` and `i ≤ I_δ`. -/
def fastEta (δ i : ℕ) : ℚ :=
  let a := (2 * δ + 1) / 3
  let c0 : ℚ := (((2 * δ + 1) / 6 : ℕ) : ℚ) / ((δ : ℚ) - a + 1)
  let eta0 : ℚ := 1 / (1 + 3 / ((δ : ℚ) - 2) + c0)
  (fastEtaStep δ a eta0 i).2

private theorem fastEtaStep_succ_eq {δ : ℕ} (hδ : 3 ≤ δ) :
    ∀ (i : ℕ), i + 1 ≤ iMax δ →
      fastEtaStep δ ((2 * δ + 1) / 3) (eta δ 0) (i + 1) =
        (etaNum δ (i + 1), eta δ (i + 1))
  | 0, hi => by
    have had := aDelta_eq_div (by omega : 1 ≤ δ)
    have hb1 := beta_eq_div hδ hi
    change _ = (etaNum δ 1, eta δ 1)
    rw [fastEtaStep, eta_eq_etaNum_div le_rfl, etaNum_one, kappa_def, cCoeff_def, had, hb1,
      Nat.cast_one]
  | i + 1, hi => by
    have ih := fastEtaStep_succ_eq hδ i (Nat.le_of_succ_le hi)
    have had := aDelta_eq_div (by omega : 1 ≤ δ)
    have hbi := beta_eq_div hδ hi
    rw [fastEtaStep, ih, eta_eq_etaNum_div (by omega : 1 ≤ i + 2),
      etaNum_succ (by omega : 1 ≤ i + 1), kappa_def, kappa_def, cCoeff_def, had, hbi]

theorem eta_eq_fastEta {δ i : ℕ} (hδ : 3 ≤ δ) (hi : i ≤ iMax δ) :
    eta δ i = fastEta δ i := by
  have had := aDelta_eq_div (by omega : 1 ≤ δ)
  have hb0 := beta_eq_div hδ (Nat.zero_le _)
  have heta0 : eta δ 0 =
      1 / (1 + 3 / ((δ : ℚ) - 2) +
        (((2 * δ + 1) / 6 : ℕ) : ℚ) / ((δ : ℚ) - ((2 * δ + 1) / 3 : ℕ) + 1)) := by
    rw [eta_zero, cCoeff_def, had, hb0]
    simp
  cases i with
  | zero =>
    rw [fastEta, ← heta0, fastEtaStep]
  | succ i =>
    have hstep := congrArg Prod.snd (fastEtaStep_succ_eq hδ i hi)
    rw [fastEta, ← heta0, hstep]

/-- Remark 10 (line 242): for `δ = 8` the exact value of `η_{I_8}` is `399 / 682`. -/
theorem remark_eight_exact : eta 8 (iMax 8) = 399 / 682 := by
  rw [eta_eq_fastEta (by decide) le_rfl, iMax_eq_div (by decide)]
  norm_num [fastEta, fastEtaStep]

/-- Remark 10 (lines 242–243): the recursion is valid for `3 ≤ δ ≤ 6` (`l(n, δ) ≥ η_{I_δ} n`),
where it yields `2/9 < 1/4` (`δ = 3`), `7/20 < 2/5` (`δ = 4`), `40/91 < 1/2` (`δ = 5`), and
`130/261 < 11/21` (`δ = 6`), strictly below the known bounds of Kleitman–West, Griggs–Wu, and
Simarova. -/
theorem remark_small_delta :
    (∀ δ, 3 ≤ δ → δ ≤ 6 → ∀ n : ℕ, eta δ (iMax δ) * n ≤ (maxLeafGuarantee n δ : ℚ)) ∧
      (eta 3 (iMax 3) = 2 / 9 ∧ eta 3 (iMax 3) < 1 / 4) ∧
      (eta 4 (iMax 4) = 7 / 20 ∧ eta 4 (iMax 4) < 2 / 5) ∧
      (eta 5 (iMax 5) = 40 / 91 ∧ eta 5 (iMax 5) < 1 / 2) ∧
      (eta 6 (iMax 6) = 130 / 261 ∧ eta 6 (iMax 6) < 11 / 21) := by
  have h3 : eta 3 (iMax 3) = 2 / 9 := by
    rw [eta_eq_fastEta (by decide) le_rfl, iMax_eq_div (by decide)]
    norm_num [fastEta, fastEtaStep]
  have h4 : eta 4 (iMax 4) = 7 / 20 := by
    rw [eta_eq_fastEta (by decide) le_rfl, iMax_eq_div (by decide)]
    norm_num [fastEta, fastEtaStep]
  have h5 : eta 5 (iMax 5) = 40 / 91 := by
    rw [eta_eq_fastEta (by decide) le_rfl, iMax_eq_div (by decide)]
    norm_num [fastEta, fastEtaStep]
  have h6 : eta 6 (iMax 6) = 130 / 261 := by
    rw [eta_eq_fastEta (by decide) le_rfl, iMax_eq_div (by decide)]
    norm_num [fastEta, fastEtaStep]
  refine ⟨fun δ h3δ _ n ↦ thm_main_maxLeafGuarantee_of_three_le n h3δ,
    ⟨h3, by rw [h3]; norm_num⟩, ⟨h4, by rw [h4]; norm_num⟩,
    ⟨h5, by rw [h5]; norm_num⟩, ⟨h6, by rw [h6]; norm_num⟩⟩

/-- The 4-decimal-place lower-bound values tabulated in column 2 of Corollary 9
(`\label{cor:table}`, lines 213–239) for `7 ≤ δ ≤ 25`. -/
def tableApprox : ℕ → ℚ
  | 7 => 0.5456 | 8 => 0.5850 | 9 => 0.6151 | 10 => 0.6413 | 11 => 0.6644
  | 12 => 0.6833 | 13 => 0.7003 | 14 => 0.7158 | 15 => 0.7289 | 16 => 0.7410
  | 17 => 0.7522 | 18 => 0.7620 | 19 => 0.7711 | 20 => 0.7795 | 21 => 0.7871
  | 22 => 0.7943 | 23 => 0.8010 | 24 => 0.8071 | 25 => 0.8128 | _ => 0

/-- Linial's conjectured asymptotic coefficient `(δ - 2) / (δ + 1)`. -/
def linialConjectureCoeff (δ : ℕ) : ℚ :=
  ((δ : ℚ) - 2) / ((δ : ℚ) + 1)

/-- The 4-decimal-place values of Linial's conjectured coefficient tabulated in column 3 of
Corollary 9 (`\label{cor:table}`, lines 213–239) for `7 ≤ δ ≤ 25`. -/
def linialTableApprox : ℕ → ℚ
  | 7 => 0.6250 | 8 => 0.6667 | 9 => 0.7000 | 10 => 0.7273 | 11 => 0.7500
  | 12 => 0.7692 | 13 => 0.7857 | 14 => 0.8000 | 15 => 0.8125 | 16 => 0.8235
  | 17 => 0.8333 | 18 => 0.8421 | 19 => 0.8500 | 20 => 0.8571 | 21 => 0.8636
  | 22 => 0.8696 | 23 => 0.8750 | 24 => 0.8800 | 25 => 0.8846 | _ => 0

/-- Corollary 9 (`\label{cor:table}`): for every `7 ≤ δ ≤ 25`, the exact rational value
`η_{I_δ}(δ)` rounds to the 4-decimal table entry `tableApprox δ` (within `0.5 × 10^{-4}`),
Linial's coefficient `(δ - 2) / (δ + 1)` rounds to `linialTableApprox δ`, and `η_{I_δ}(δ)`
strictly improves Simarova's inherited `δ = 6` bound `11 / 21`, yielding
`l(n, δ) ≥ η_{I_δ}(δ) n ≥ (11 / 21) n`. -/
theorem cor_table_improves_simarova {δ : ℕ} (h7 : 7 ≤ δ) (h25 : δ ≤ 25) :
    (11 : ℚ) / 21 < eta δ (iMax δ) ∧
      |eta δ (iMax δ) - tableApprox δ| ≤ 1 / 20000 ∧
      |linialConjectureCoeff δ - linialTableApprox δ| ≤ 1 / 20000 ∧
      ∀ n : ℕ, ((11 : ℚ) / 21) * n ≤ (maxLeafGuarantee n δ : ℚ) := by
  have h123 : (11 : ℚ) / 21 < eta δ (iMax δ) ∧
      |eta δ (iMax δ) - tableApprox δ| ≤ 1 / 20000 ∧
      |linialConjectureCoeff δ - linialTableApprox δ| ≤ 1 / 20000 := by
    rw [eta_eq_fastEta (by omega) le_rfl, iMax_eq_div (by omega)]
    interval_cases δ <;>
      norm_num [fastEta, fastEtaStep, tableApprox, linialConjectureCoeff, linialTableApprox]
  refine ⟨h123.1, h123.2.1, h123.2.2, fun n ↦ ?_⟩
  have hmain := thm_main_maxLeafGuarantee n h7
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have hle : ((11 : ℚ) / 21) * n ≤ eta δ (iMax δ) * n :=
    mul_le_mul_of_nonneg_right h123.1.le hn
  exact hle.trans hmain

/-- Abstract (line 23): for `δ = 8, 9, 10`, the bounds strictly exceed `0.5850 n`, `0.6151 n`, and
`0.6413 n`. -/
theorem abstract_bounds_eight_nine_ten :
    (5850 : ℚ) / 10000 < eta 8 (iMax 8) ∧
      (6151 : ℚ) / 10000 < eta 9 (iMax 9) ∧
      (6413 : ℚ) / 10000 < eta 10 (iMax 10) := by
  rw [eta_eq_fastEta (by decide) le_rfl, iMax_eq_div (by decide),
    eta_eq_fastEta (by decide) le_rfl, iMax_eq_div (by decide),
    eta_eq_fastEta (by decide) le_rfl, iMax_eq_div (by decide)]
  norm_num [fastEta, fastEtaStep]

/-- Concrete intended-domain non-vacuity witness 1: the complete graph `K_8` on `Fin 8` is a
connected `8`-vertex simple graph of minimum degree `7`, and the computable algorithm produces a
spanning tree of `K_8` with at least `5` leaves. -/
theorem witness_completeGraph_fin_eight :
    (⊤ : SimpleGraph (Fin 8)).Connected ∧
      (⊤ : SimpleGraph (Fin 8)).minDegree = 7 ∧
      HasSpanningTreeWithLeaves (⊤ : SimpleGraph (Fin 8)) 5 ∧
      ((25200 : ℚ) / 46189) * 8 ≤ (maxLeafGuarantee 8 7 : ℚ) := by
  have hconn : (⊤ : SimpleGraph (Fin 8)).Connected := connected_top
  have hmindeg : (⊤ : SimpleGraph (Fin 8)).minDegree = 7 := by
    apply le_antisymm
    · have hle := (⊤ : SimpleGraph (Fin 8)).minDegree_le_degree 0
      rw [← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl,
        Finset.card_singleton, Fintype.card_fin] at hle
      omega
    · obtain ⟨v, hv⟩ := (⊤ : SimpleGraph (Fin 8)).exists_minimal_degree_vertex
      rw [hv, ← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl,
        Finset.card_singleton, Fintype.card_fin]
  have h7 : 7 ≤ (⊤ : SimpleGraph (Fin 8)).minDegree := by omega
  let T₈ := computableSpanningTree (⊤ : SimpleGraph (Fin 8)) hconn 7 (by decide) h7
  have halg := (thm_seven_computable hconn h7).1
  rw [Fintype.card_fin] at halg
  have hleaves : 5 ≤ T₈.toSimpleGraph.leaves.card := by
    have hlt : (4 : ℚ) < (T₈.toSimpleGraph.leaves.card : ℚ) := by linarith
    have hlt_nat : 4 < T₈.toSimpleGraph.leaves.card := by exact_mod_cast hlt
    omega
  have hhas : HasSpanningTreeWithLeaves (⊤ : SimpleGraph (Fin 8)) 5 :=
    ⟨T₈, by rwa [card_leaves_eq_of_dec T₈.toSimpleGraph _ _] at hleaves⟩
  exact ⟨hconn, hmindeg, hhas, (thm_seven_maxLeafGuarantee 8).1⟩

/-- The 7-regular connected prism graph `K_7 □ K_2` on `Fin 14` (14 vertices, non-complete):
two copies of `K_7` (`{0, …, 6}` and `{7, …, 13}`) joined by the matching `i ↔ i + 7`. -/
def prismK7 : SimpleGraph (Fin 14) where
  Adj u v := (u.val / 7 = v.val / 7 ∧ u ≠ v) ∨ (u.val / 7 ≠ v.val / 7 ∧ u.val % 7 = v.val % 7)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 rfl
    · exact h1 rfl⟩

theorem prismK7_adj_iff (u v : Fin 14) :
    prismK7.Adj u v ↔
      (u.val / 7 = v.val / 7 ∧ u ≠ v) ∨ (u.val / 7 ≠ v.val / 7 ∧ u.val % 7 = v.val % 7) := by
  rfl

instance instDecidableRelPrismK7Adj : DecidableRel prismK7.Adj := fun u v ↦
  decidable_of_iff
    ((u.val / 7 = v.val / 7 ∧ u ≠ v) ∨ (u.val / 7 ≠ v.val / 7 ∧ u.val % 7 = v.val % 7))
    (prismK7_adj_iff u v).symm

/-- Concrete intended-domain non-vacuity witness 2: the non-complete 7-regular 14-vertex prism
graph `K_7 □ K_2` is connected, has minimum degree `7`, has `6 > 0` exterior vertices outside its
initial star (so the multi-stage expansion is non-trivial), and admits a spanning tree with at
least `8` leaves (and `γ_c(K_7 □ K_2) ≤ 6`) produced by the computable polynomial-time
algorithm. -/
theorem witness_prism_k7_noncomplete :
    prismK7 ≠ ⊤ ∧
      prismK7.Connected ∧
      prismK7.minDegree = 7 ∧
      zCount (initialStar prismK7 0) = 6 ∧
      HasSpanningTreeWithLeaves prismK7 8 ∧
      prismK7.connectedDominationNumber.toNat ≤ 6 := by
  have hne_top : prismK7 ≠ ⊤ := by
    intro h
    have hadj : prismK7.Adj 0 8 := by rw [h]; decide
    rw [prismK7_adj_iff] at hadj
    revert hadj
    decide
  have hconn : prismK7.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases h1 : u.val / 7 = v.val / 7
    · by_cases h2 : u = v
      · subst h2; exact Reachable.refl u
      · exact Adj.reachable ((prismK7_adj_iff u v).mpr (Or.inl ⟨h1, h2⟩))
    · by_cases h2 : u.val % 7 = v.val % 7
      · exact Adj.reachable ((prismK7_adj_iff u v).mpr (Or.inr ⟨h1, h2⟩))
      · let mid : Fin 14 := ⟨(v.val / 7) * 7 + u.val % 7, by omega⟩
        have hstep1 : prismK7.Adj u mid := by
          rw [prismK7_adj_iff]
          exact Or.inr ⟨by dsimp [mid]; omega, by dsimp [mid]; omega⟩
        have hstep2 : prismK7.Adj mid v := by
          rw [prismK7_adj_iff]
          exact Or.inl ⟨by dsimp [mid]; omega, by
            intro heq
            have hval := congrArg Fin.val heq
            dsimp [mid] at hval
            omega⟩
        exact (Adj.reachable hstep1).trans (Adj.reachable hstep2)
  have hdeg : ∀ v : Fin 14, prismK7.degree v = 7 := by
    intro v
    fin_cases v <;> decide
  have hmindeg : prismK7.minDegree = 7 := by
    obtain ⟨v, hv⟩ := prismK7.exists_minimal_degree_vertex
    rw [hv, hdeg v]
  have hz : zCount (initialStar prismK7 0) = 6 := by
    have hcard := card_vertFinset_initialStar prismK7 0
    rw [hdeg 0] at hcard
    have hsum := xCount_add_yCount_add_zCount (initialStar prismK7 0)
    have hxy := xCount_add_yCount (initialStar prismK7 0)
    have htot : Fintype.card (Fin 14) = 14 := Fintype.card_fin 14
    omega
  have h7 : 7 ≤ prismK7.minDegree := by omega
  let T := computableSpanningTree prismK7 hconn 7 (by decide) h7
  have halg := (thm_seven_computable hconn h7).1
  rw [Fintype.card_fin] at halg
  have hleaves : 8 ≤ T.toSimpleGraph.leaves.card := by
    have hlt : (7 : ℚ) < (T.toSimpleGraph.leaves.card : ℚ) := by linarith
    have hlt_nat : 7 < T.toSimpleGraph.leaves.card := by exact_mod_cast hlt
    omega
  have hhas : HasSpanningTreeWithLeaves prismK7 8 :=
    ⟨T, by rwa [card_leaves_eq_of_dec T.toSimpleGraph _ _] at hleaves⟩
  have hdom : prismK7.connectedDominationNumber.toNat ≤ 6 := by
    have hiff := (hasSpanningTreeWithLeaves_iff_connectedDominationNumber_le hconn
      (by rw [Fintype.card_fin]; decide) (by rw [Fintype.card_fin]; decide)).mp hhas
    rw [Fintype.card_fin] at hiff
    exact ENat.toNat_le_of_le_natCast hiff
  exact ⟨hne_top, hconn, hmindeg, hz, hhas, hdom⟩

end TableAndWitness

end Papers.arxiv_2609_30354
