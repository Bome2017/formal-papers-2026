module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András London, "Edge partitions into
   induced-$2K_2$-free bipartite graphs", arXiv:2603.00593 (v1),
   https://arxiv.org/abs/2603.00593v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00593.PathCycle
public import Papers.arxiv_2603_00593.Ladder

/-!
# Compiled-Source Discrepancies and Repaired Statements

Formalizes counterexamples and sharp repaired statements for two compiled-source discrepancies in
András London, *Edge partitions into induced-$2K_2$-free bipartite graphs* (`arXiv:2603.00593v1`),
strictly inside `namespace Papers.arxiv_2603_00593` and under standard Lean axioms.

## Main declarations

- **Note 1 (`lem:path-max3` and `thm:cycle`, `C_4` boundary case)**:
  - `erratum_cycleGraph_four_counterexample`: exhibits `cycleGraph 4` (`C_4 ≃g K_{2,2}`) as a
    bipartite chain (Ferrers) graph with `4` edges (`¬ (4 ≤ 3)`) and `fp(C_4) = 1 ≠ ⌈4 / 3⌉`.
  - `erratum_lem_path_max3_unrestricted_false`, `erratum_thm_cycle_unrestricted_false`: explicit
    refutations of the unrestricted `n ≥ 4` cycle formulations.
  - `erratum_path_cycle_max3_repaired`, `erratum_thm_cycle_repaired`,
    `erratum_thm_cycle_pointwise`: sharp repaired versions separating `n = 4` (`4` edges,
    `fp(C_4) = 1`) from `n ≠ 4` / `5 ≤ n` (`≤ 3` edges, `fp(C_n) = ⌈n / 3⌉`), while preserving
    `pathGraph n` for all `n`, `ν_ind(C_n) = ⌊n / 3⌋` for `4 ≤ n`, and the even-cycle disjunction
    for `2 ≤ t`.
- **Note 2 (proof of `cor:fp-ladder-lb`, neighborhood-poset width of `L_n`)**:
  - `erratum_ladder_dilworth_width_counterexample`: witnesses that the neighborhood-poset width of
    `ladderGraph n` is `1 ≠ 2` (`n = 2`), `2 ≠ 3` (`n = 3`), `2 ≠ 4` (`n = 4`), and strictly less
    than `n` on both color classes for every `n ≥ 2`.
  - `erratum_ladder_dilworth_width_claim_false`, `erratum_ladder_dilworth_width_exact`: refutation
    of the equality `width = n` on both bipartition sides together with the exact width formula
    `if n = 3 then 2 else max 1 (n - 2)` and upper bound `≤ n`.
  - `erratum_cor_fp_ladder_lb_repaired`, `erratum_cor_fp_ladder_lb_ceil_repaired`: repaired
    corollary recording both the preserved inequality `⌈n / 2⌉ ≤ fp(L_n) ≤ n` (via `width ≤ n`
    and `thm:upper`) and Remark 13's (Section 5.3) exact value `fp(L_n) = ⌈n / 2⌉` for all `n ≥ 1`.

## Source correspondence

- `2K2free_LA_ars_revised_v2__1_.tex` (`arXiv:2603.00593v1`):
  Section 5 (`lem:path-max3`, lines 217--225), Section 5.2 (`thm:cycle`, lines 251--273), and
  Section 5.3 (`cor:fp-ladder-lb` and Remark 13, lines 317--331).

## Formalization notes

1. In `arXiv:2603.00593v1`, `lem:path-max3` (line 219) states that any Ferrers subgraph of a path
   or cycle contains at most `3` edges (assuming every component of a subgraph of a cycle is a
   path, line 223), and `thm:cycle` (line 253) states `fp(C_n) = ⌈n/3⌉` for all `n ≥ 4`. At
   `n = 4`, the full cycle `C_4 ≃g K_{2,2}` is itself a Ferrers graph with `4` edges, giving
   `fp(C_4) = 1` instead of `⌈4/3⌉ = 2`. Excluding `n = 4` in `lem:path-max3` and restricting the
   ceiling formula in `thm:cycle` to `n ≥ 5` (with `fp(C_4) = 1`) repairs both statements; the
   formulas for `P_n`, `ν_ind(C_n)` (`n ≥ 4`), and even cycles `C_{2t}` (`t ≥ 2`) hold as stated.
2. In `arXiv:2603.00593v1`, the proof of `cor:fp-ladder-lb` (lines 325--326) states that the
   Dilworth width of the neighborhood poset of `L_n` equals `n`. For `n ≥ 2`, the width on both
   bipartition classes is strictly smaller than `n` (`1` for `n = 2`, `2` for `n = 3`, and
   `n - 2` for `n ≥ 4`). Replacing `width = n` with the cardinality bound `width ≤ n` preserves the
   stated inequality `⌈n/2⌉ ≤ fp(L_n) ≤ n` via `thm:upper`, and `fp(L_n) = ⌈n/2⌉` holds for all
   `n ≥ 1`.
-/

@[expose] public section

namespace Papers.arxiv_2603_00593

open SimpleGraph

/-! ### 1. Note 1: `lem:path-max3` and `thm:cycle` at `n = 4` -/

section CycleFourErratum

private lemma ceil_four_div_three : Nat.ceil ((4 : ℝ) / 3) = 2 := by
  rw [Nat.ceil_eq_iff (by decide : (2 : ℕ) ≠ 0)]
  norm_num

private lemma ceilDiv_four_three : 4 ⌈/⌉ 3 = 2 := by
  rw [Nat.ceilDiv_eq_add_pred_div]

private lemma ncard_edgeSet_cycleGraph_four : (cycleGraph 4).edgeSet.ncard = 4 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_cycleGraph (by decide)]

/-- Counterexample at `C_4`: `cycleGraph 4` (`C_4 ≃g K_{2,2}`) satisfies the standing graph
hypotheses (finite, simple, bipartite, `n = 4 ≥ 4`) and is itself a chain (Ferrers) graph with `4`
edges, so `¬ ((cycleGraph 4).edgeFinset.card ≤ 3)` and `ferrersPartitionNum (cycleGraph 4) = 1`,
which differs from `(4 + 2) / 3 = Nat.ceil ((4 : ℝ) / 3) = 4 ⌈/⌉ 3 = 2`. -/
theorem erratum_cycleGraph_four_counterexample :
    (cycleGraph 4).IsBipartite ∧
      (cycleGraph 4).IsChainGraph ∧
      (cycleGraph 4).edgeFinset.card = 4 ∧
      ¬ ((cycleGraph 4).edgeFinset.card ≤ 3) ∧
      ferrersPartitionNum (cycleGraph 4) = 1 ∧
      ferrersPartitionNum (cycleGraph 4) ≠ (4 + 2) / 3 ∧
      ferrersPartitionNum (cycleGraph 4) ≠ Nat.ceil ((4 : ℝ) / 3) ∧
      ferrersPartitionNum (cycleGraph 4) ≠ 4 ⌈/⌉ 3 := by
  have hbip : (cycleGraph 4).IsBipartite :=
    (ferrersPartitionNum_even_cycleGraph (t := 2) le_rfl).1
  have hcard : (cycleGraph 4).edgeFinset.card = 4 :=
    card_edgeFinset_cycleGraph (by decide)
  have hfp : ferrersPartitionNum (cycleGraph 4) = 1 :=
    ferrersPartitionNum_cycleGraph_four
  refine ⟨hbip, isChainGraph_cycleGraph_four, hcard, ?_, hfp, ?_, ?_, ?_⟩
  · omega
  · rw [hfp]; decide
  · rw [hfp, ceil_four_div_three]; decide
  · rw [hfp, ceilDiv_four_three]; decide

/-- Refutation of the unrestricted cycle Ferrers-subgraph edge bound: not every Ferrers spanning
subgraph of a cycle `cycleGraph n` has at most `3` edges (in either `edgeSet.ncard` or
`edgeFinset.card` form), as witnessed by `cycleGraph 4 ≤ cycleGraph 4`. -/
theorem erratum_lem_path_max3_unrestricted_false :
    (¬ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
        H ≤ cycleGraph n → H.IsChainGraph → H.edgeSet.ncard ≤ 3) ∧
    (¬ ∀ (n : ℕ), (cycleGraph n).IsChainGraph → (cycleGraph n).edgeFinset.card ≤ 3) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle := h 4 (cycleGraph 4) le_rfl isChainGraph_cycleGraph_four
    rw [ncard_edgeSet_cycleGraph_four] at hle
    omega
  · exact erratum_cycleGraph_four_counterexample.2.2.2.1 (h 4 isChainGraph_cycleGraph_four)

/-- Refutation of the unrestricted `n ≥ 4` ceiling formula for `ferrersPartitionNum (cycleGraph n)`
across natural division `(n + 2) / 3`, real ceiling `Nat.ceil ((n : ℝ) / 3)`, and natural ceiling
division `n ⌈/⌉ 3`. -/
theorem erratum_thm_cycle_unrestricted_false :
    (¬ ∀ n : ℕ, 4 ≤ n → ferrersPartitionNum (cycleGraph n) = (n + 2) / 3) ∧
    (¬ ∀ n : ℕ, 4 ≤ n → ferrersPartitionNum (cycleGraph n) = Nat.ceil ((n : ℝ) / 3)) ∧
    (¬ ∀ n : ℕ, 4 ≤ n → ferrersPartitionNum (cycleGraph n) = n ⌈/⌉ 3) := by
  have h := erratum_cycleGraph_four_counterexample
  exact ⟨fun h1 ↦ h.2.2.2.2.2.1 (h1 4 le_rfl),
    fun h2 ↦ h.2.2.2.2.2.2.1 (h2 4 le_rfl),
    fun h3 ↦ h.2.2.2.2.2.2.2 (h3 4 le_rfl)⟩

/-- Repaired path/cycle edge bound: every Ferrers (chain) spanning subgraph of `pathGraph n`
(for all `n : ℕ`) or of `cycleGraph n` (for `n ≠ 4`) has at most `3` edges, while at `n = 4` the
full cycle `cycleGraph 4` is itself a Ferrers graph with `4` edges. -/
theorem erratum_path_cycle_max3_repaired :
    (∀ (n : ℕ) {H : SimpleGraph (Fin n)},
        H ≤ pathGraph n → H.IsChainGraph → H.edgeSet.ncard ≤ 3) ∧
    (∀ (n : ℕ), n ≠ 4 → ∀ {H : SimpleGraph (Fin n)},
        H ≤ cycleGraph n → H.IsChainGraph → H.edgeSet.ncard ≤ 3) ∧
    ((cycleGraph 4).IsChainGraph ∧ (cycleGraph 4).edgeSet.ncard = 4) :=
  ⟨fun _ _ hle hH ↦ card_edgeSet_le_three_of_le_pathGraph hle hH,
    fun _ hn _ hle hH ↦ card_edgeSet_le_three_of_le_cycleGraph hn hle hH,
    ⟨isChainGraph_cycleGraph_four, ncard_edgeSet_cycleGraph_four⟩⟩

/-- Complete sharp classification for cycles `cycleGraph n` (`4 ≤ n`): `fp(C_4) = 1`;
`fp(C_n) = (n + 2) / 3 = Nat.ceil ((n : ℝ) / 3) = n ⌈/⌉ 3` for `5 ≤ n`;
`ν_ind(C_n) = n / 3 = Nat.floor ((n : ℝ) / 3)` for `4 ≤ n`; and every even cycle
`cycleGraph (2 * t)` (`2 ≤ t`) is bipartite with
`fp(C_{2t}) ∈ {ν_ind(C_{2t}), ν_ind(C_{2t}) + 1}`. -/
theorem erratum_thm_cycle_repaired :
    ferrersPartitionNum (cycleGraph 4) = 1 ∧
      (∀ {n : ℕ}, 5 ≤ n →
        ferrersPartitionNum (cycleGraph n) = (n + 2) / 3 ∧
        ferrersPartitionNum (cycleGraph n) = Nat.ceil ((n : ℝ) / 3) ∧
        ferrersPartitionNum (cycleGraph n) = n ⌈/⌉ 3) ∧
      (∀ {n : ℕ}, 4 ≤ n →
        (cycleGraph n).inducedMatchingNumber = n / 3 ∧
        (cycleGraph n).inducedMatchingNumber = Nat.floor ((n : ℝ) / 3)) ∧
      (∀ {t : ℕ}, 2 ≤ t →
        (cycleGraph (2 * t)).IsBipartite ∧
        (ferrersPartitionNum (cycleGraph (2 * t)) = (cycleGraph (2 * t)).inducedMatchingNumber ∨
         ferrersPartitionNum (cycleGraph (2 * t)) =
           (cycleGraph (2 * t)).inducedMatchingNumber + 1)) :=
  ⟨ferrersPartitionNum_cycleGraph_four,
    fun hn ↦ ⟨ferrersPartitionNum_cycleGraph hn,
      ferrersPartitionNum_cycleGraph_eq_ceil hn,
      ferrersPartitionNum_cycleGraph_eq_ceilDiv hn⟩,
    fun hn ↦ ⟨inducedMatchingNumber_cycleGraph hn, inducedMatchingNumber_cycleGraph_eq_floor hn⟩,
    fun ht ↦ ferrersPartitionNum_even_cycleGraph ht⟩

/-- Unified pointwise formula for cycles `cycleGraph n` (`4 ≤ n`):
`fp(C_n) = if n = 4 then 1 else ⌈n / 3⌉` and `ν_ind(C_n) = ⌊n / 3⌋`. -/
theorem erratum_thm_cycle_pointwise {n : ℕ} (hn : 4 ≤ n) :
    ferrersPartitionNum (cycleGraph n) = (if n = 4 then 1 else (n + 2) / 3) ∧
      ferrersPartitionNum (cycleGraph n) = (if n = 4 then 1 else Nat.ceil ((n : ℝ) / 3)) ∧
      ferrersPartitionNum (cycleGraph n) = (if n = 4 then 1 else n ⌈/⌉ 3) ∧
      (cycleGraph n).inducedMatchingNumber = n / 3 ∧
      (cycleGraph n).inducedMatchingNumber = Nat.floor ((n : ℝ) / 3) := by
  by_cases h4 : n = 4
  · subst h4
    exact ⟨by simp [ferrersPartitionNum_cycleGraph_four],
      by simp [ferrersPartitionNum_cycleGraph_four],
      by simp [ferrersPartitionNum_cycleGraph_four],
      inducedMatchingNumber_cycleGraph le_rfl,
      inducedMatchingNumber_cycleGraph_eq_floor le_rfl⟩
  · have h5 : 5 ≤ n := by omega
    simp only [h4, ↓reduceIte]
    exact ⟨ferrersPartitionNum_cycleGraph h5,
      ferrersPartitionNum_cycleGraph_eq_ceil h5,
      ferrersPartitionNum_cycleGraph_eq_ceilDiv h5,
      inducedMatchingNumber_cycleGraph hn,
      inducedMatchingNumber_cycleGraph_eq_floor hn⟩

end CycleFourErratum

/-! ### 2. Note 2: Neighborhood-Poset Width in the Proof of `cor:fp-ladder-lb` -/

section LadderWidthErratum

/-- Counterexample for the neighborhood-poset Dilworth width of ladders: on the canonical
bipartite ladder `ladderGraph n`, the width on `ladderLeft n` is `1 ≠ 2` for `n = 2`,
`2 ≠ 3` for `n = 3`, `2 ≠ 4` for `n = 4`, and strictly less than `n` on both bipartition classes
`ladderLeft n` and `ladderRight n` for every `n ≥ 2`. -/
theorem erratum_ladder_dilworth_width_counterexample :
    (neighborhoodWidth (ladderGraph 2) (ladderLeft 2) = 1 ∧
      neighborhoodWidth (ladderGraph 2) (ladderLeft 2) ≠ 2) ∧
    (neighborhoodWidth (ladderGraph 3) (ladderLeft 3) = 2 ∧
      neighborhoodWidth (ladderGraph 3) (ladderLeft 3) ≠ 3) ∧
    (neighborhoodWidth (ladderGraph 4) (ladderLeft 4) = 2 ∧
      neighborhoodWidth (ladderGraph 4) (ladderLeft 4) ≠ 4) ∧
    (∀ n : ℕ, 2 ≤ n →
      neighborhoodWidth (ladderGraph n) (ladderLeft n) < n ∧
      neighborhoodWidth (ladderGraph n) (ladderRight n) < n) := by
  have hw2 : neighborhoodWidth (ladderGraph 2) (ladderLeft 2) = 1 :=
    neighborhoodWidth_ladderLeft_two
  have hw3 : neighborhoodWidth (ladderGraph 3) (ladderLeft 3) = 2 :=
    neighborhoodWidth_ladderLeft_three
  have hw4 : neighborhoodWidth (ladderGraph 4) (ladderLeft 4) = 2 :=
    neighborhoodWidth_ladderLeft_of_four_le le_rfl
  exact ⟨⟨hw2, by omega⟩, ⟨hw3, by omega⟩, ⟨hw4, by omega⟩,
    fun n hn ↦ ⟨neighborhoodWidth_ladderLeft_lt hn, neighborhoodWidth_ladderRight_lt hn⟩⟩

/-- Negation of the equality claim `width = n` for all `n ≥ 1` on both bipartition classes
`ladderLeft n` and `ladderRight n` of `ladderGraph n`. -/
theorem erratum_ladder_dilworth_width_claim_false :
    (¬ ∀ n : ℕ, 1 ≤ n → neighborhoodWidth (ladderGraph n) (ladderLeft n) = n) ∧
    (¬ ∀ n : ℕ, 1 ≤ n → neighborhoodWidth (ladderGraph n) (ladderRight n) = n) := by
  have h2 := erratum_ladder_dilworth_width_counterexample.2.2.2 2 le_rfl
  exact ⟨fun hL ↦ by have := hL 2 (by decide); omega,
    fun hR ↦ by have := hR 2 (by decide); omega⟩

/-- Standing bipartition properties and exact neighborhood-poset width of `ladderGraph n`
(`1 ≤ n`): both color classes have cardinality `n`, both widths equal
`if n = 3 then 2 else max 1 (n - 2)`, and both satisfy the upper bound `≤ n` needed for the
Dilworth upper bound. -/
theorem erratum_ladder_dilworth_width_exact {n : ℕ} (hn : 1 ≤ n) :
    (ladderGraph n).IsBipartiteWith (ladderLeft n) (ladderRight n) ∧
      ladderLeft n ∪ ladderRight n = Set.univ ∧
      (ladderLeft n).ncard = n ∧
      (ladderRight n).ncard = n ∧
      neighborhoodWidth (ladderGraph n) (ladderLeft n) = (if n = 3 then 2 else max 1 (n - 2)) ∧
      neighborhoodWidth (ladderGraph n) (ladderRight n) = (if n = 3 then 2 else max 1 (n - 2)) ∧
      neighborhoodWidth (ladderGraph n) (ladderLeft n) ≤ n ∧
      neighborhoodWidth (ladderGraph n) (ladderRight n) ≤ n :=
  ⟨isBipartiteWith_ladderGraph n,
    ladderLeft_union_ladderRight n,
    ladderLeft_ncard n,
    ladderRight_ncard n,
    neighborhoodWidth_ladderLeft hn,
    neighborhoodWidth_ladderRight hn,
    neighborhoodWidth_ladderLeft_le n,
    neighborhoodWidth_ladderRight_le n⟩

/-- Repaired bounds and exact formula for ladder graphs: for every `n ≥ 1`, the inequality
`(n + 1) / 2 ≤ fp(L_n) ≤ n` holds via the Dilworth upper bound and
`neighborhoodWidth (ladderGraph n) (ladderLeft n) ≤ n`, and the exact value
`fp(L_n) = (n + 1) / 2` (equivalently `⌈(n : ℝ) / 2⌉₊` and `n ⌈/⌉ 2`) holds for all `n ≥ 1`. -/
theorem erratum_cor_fp_ladder_lb_repaired {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1) / 2 ≤ ferrersPartitionNum (ladderGraph n) ∧
      ferrersPartitionNum (ladderGraph n) ≤ neighborhoodWidth (ladderGraph n) (ladderLeft n) ∧
      neighborhoodWidth (ladderGraph n) (ladderLeft n) ≤ n ∧
      ferrersPartitionNum (ladderGraph n) ≤ n) ∧
    (ferrersPartitionNum (ladderGraph n) = (n + 1) / 2 ∧
      ferrersPartitionNum (ladderGraph n) = ⌈(n : ℝ) / 2⌉₊ ∧
      ferrersPartitionNum (ladderGraph n) = n ⌈/⌉ 2) :=
  ⟨⟨(ferrersPartitionNum_ladderGraph_bounds hn).1,
      ferrersPartitionNum_le_neighborhoodWidth
        (isBipartiteWith_ladderGraph n) (ladderLeft_union_ladderRight n)
        (ladderLeft_nonempty hn),
      neighborhoodWidth_ladderLeft_le n,
      (ferrersPartitionNum_ladderGraph_bounds hn).2⟩,
    ⟨ferrersPartitionNum_ladderGraph hn,
      ferrersPartitionNum_ladderGraph_ceil hn,
      ferrersPartitionNum_ladderGraph_ceilDiv hn⟩⟩

/-- Real-ceiling and natural ceiling-division forms of the ladder bounds for all `n ≥ 1`. -/
theorem erratum_cor_fp_ladder_lb_ceil_repaired {n : ℕ} (hn : 1 ≤ n) :
    (⌈(n : ℝ) / 2⌉₊ ≤ ferrersPartitionNum (ladderGraph n) ∧
      ferrersPartitionNum (ladderGraph n) ≤ n) ∧
    (n ⌈/⌉ 2 ≤ ferrersPartitionNum (ladderGraph n) ∧
      ferrersPartitionNum (ladderGraph n) ≤ n) :=
  ⟨ferrersPartitionNum_ladderGraph_bounds_ceil hn,
    ferrersPartitionNum_ladderGraph_bounds_ceilDiv hn⟩

end LadderWidthErratum

end Papers.arxiv_2603_00593
