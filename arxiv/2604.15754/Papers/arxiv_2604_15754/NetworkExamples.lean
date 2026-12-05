module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Suguira, Kam-Fung Cheung, Michael
   G. H. Bell, Hitomi Nakanishi, Fumitaka Kurauchi, Supun Perera, Yogi Vidyattama, "Urban
   transit network design using spanning tree: A case study of Canberra transit network",
   arXiv:2604.15754, https://arxiv.org/abs/2604.15754. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
public import Papers.arxiv_2604_15754.ModelFormulation
public import Papers.arxiv_2604_15754.SwapObjective
public import Papers.arxiv_2604_15754.TabuAndGreedy
public import Papers.arxiv_2604_15754.TreeSwap

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cayley's Formula, Detour Ratios, and Joint Non-Vacuity on `Fin 4` (`arXiv:2604.15754`)

Completes the mathematical formalization of Suguira et al. (`arXiv:2604.15754`) with:

1. **Cayley's formula (`spt_tabu_search.tex` line 157)**:
   `card_spanningTree_top_eq_cayley` proves via Kirchhoff's Matrix-Tree Theorem
   (`SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree` and
   `Matrix.det_diagonal_sub_vecMulVec`) that for any finite vertex set `V` of size
   `n = Fintype.card V ≥ 2`, the complete network `(⊤ : SimpleGraph V)` has exactly
   `n ^ (n - 2)` spanning trees, and bounds the spanning-tree count of every graph
   `G : SimpleGraph V` by `n ^ (n - 2)` (`card_spanningTree_le_cayley`).
2. **Detour-ratio cumulative distribution (`spt_tabu_search.tex` lines 600–623, 643–651)**:
   defines the path-to-direct distance ratio `detourRatio`, cumulative demand volume
   `cumDemandByDetour`, and cumulative OD-pair count `cumOdPairsByDetour`, proving `1 ≤ detourRatio`
   under metric link distances, monotonicity in the threshold `θ`, and monotonicity in the network
   `H ≤ G` (including along `greedyAddChain`).
3. **End-to-end `Fin 4` transit network instantiation**:
   constructs a metric 4-station network (`K₄`) with distinct spanning trees for MST (path tree
   `0—1—2—3`, total link distance `6`, `passengerKmObj = 100`) and MPKST (trunk-and-branch tree
   `0—1—2` with `0—3`, total link distance `7`, `passengerKmObj = 82`), executes a concrete Link
   Swapping with Tabu Search iteration turning MST into MPKST (`100 → 82`, overriding a tabu entry
   via the aspiration criterion), and verifies that one greedy link addition strictly reduces
   passenger-kilometers further (`82 → ≤ 70`) toward `tdLowerBound = 62`.

## Main declarations

- `Papers.arxiv_2604_15754.card_spanningTree_top_eq_cayley`,
  `Papers.arxiv_2604_15754.card_spanningTree_le_cayley`
- `Papers.arxiv_2604_15754.detourRatio`, `Papers.arxiv_2604_15754.one_le_detourRatio`,
  `Papers.arxiv_2604_15754.cumDemandByDetour`, `Papers.arxiv_2604_15754.cumOdPairsByDetour`,
  `Papers.arxiv_2604_15754.cumDemandByDetour_mono_threshold`,
  `Papers.arxiv_2604_15754.cumDemandByDetour_mono_graph`,
  `Papers.arxiv_2604_15754.cumDemandByDetour_greedyAddChain_monotone`
- `Papers.arxiv_2604_15754.fin4Dist`, `Papers.arxiv_2604_15754.fin4Demand`,
  `Papers.arxiv_2604_15754.fin4PathSpanningTree`, `Papers.arxiv_2604_15754.fin4StarGraph`,
  `Papers.arxiv_2604_15754.fin4StarSpanningTree`,
  `Papers.arxiv_2604_15754.fin4_star_strictly_beats_path_and_tabu_greedy_witness`

## Source correspondence

- `spt_tabu_search.tex` lines 156–159 (Cayley's formula `n^{n-2}`), lines 600–623 (detour ratio
  `c_{(ij)} / t_{(ij)}` cumulative demand and OD-pair distributions), lines 418–465 & 632–651
  (end-to-end Tabu Search + greedy link-addition workflow).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15754

open SimpleGraph

/-! ### Section 1: Cayley's Spanning-Tree Enumeration (`spt_tabu_search.tex` line 157) -/

section CayleyFormula

private theorem card_spanningTree_top_fin_eq_cayley {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (⊤ : SimpleGraph (Fin n)).SpanningTree = n ^ (n - 2) := by
  classical
  have h0 : 0 < n := by omega
  let r : Fin n := ⟨0, h0⟩
  have hadj := SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree (R := ℤ)
    (⊤ : SimpleGraph (Fin n)) (w := fun _ _ ↦ (1 : ℤ)) (fun _ _ ↦ rfl) r r
  have hsum_card : (∑ F : (⊤ : SimpleGraph (Fin n)).SpanningTree,
      ∏ e ∈ F.toSimpleGraph.edgeFinsetClassical,
        sym2Weight (fun _ _ : Fin n ↦ (1 : ℤ)) e) =
      (Fintype.card (⊤ : SimpleGraph (Fin n)).SpanningTree : ℤ) := by
    have h1 : ∀ e : Sym2 (Fin n), sym2Weight (fun _ _ : Fin n ↦ (1 : ℤ)) e = 1 := fun e ↦ by
      induction e using Sym2.ind with | _ a b => rfl
    simp [h1]
  rw [hsum_card] at hadj
  have hminor := SimpleGraph.det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate
    (weightedLapMatrix (⊤ : SimpleGraph (Fin n)) (fun _ _ : Fin n ↦ (1 : ℤ))) r r
  have hsign : (-1 : ℤ) ^ (ordRank r + ordRank r) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [hsign, one_mul] at hminor
  set k := n - 2
  have hn_eq : n = k + 2 := by omega
  have hm_eq : Fintype.card (Fin n) - 1 = k + 1 := by simp; omega
  let M := (weightedLapMatrix (⊤ : SimpleGraph (Fin n)) (fun _ _ : Fin n ↦ (1 : ℤ))).submatrix
    (eraseOrderEmb r) (eraseOrderEmb r)
  have hM_eq : M = Matrix.diagonal (fun _ : Fin (Fintype.card (Fin n) - 1) ↦ (n : ℤ)) -
      Matrix.vecMulVec (fun _ : Fin (Fintype.card (Fin n) - 1) ↦ (1 : ℤ))
        (fun _ : Fin (Fintype.card (Fin n) - 1) ↦ (1 : ℤ)) := by
    ext i j
    simp only [M, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.vecMulVec_apply, mul_one]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, weightedLapMatrix_apply_same, top_adj]
      have hcard_ne : (Finset.univ.filter (· ≠ eraseOrderEmb r i)).card = k + 1 := by
        rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]
        omega
      have hsum_top : (∑ x : Fin n, if x ≠ eraseOrderEmb r i then (1 : ℤ) else 0) =
          ((Finset.univ.filter (· ≠ eraseOrderEmb r i)).card : ℤ) := by
        rw [← Finset.sum_filter]
        simp
      rw [hsum_top, hcard_ne, hn_eq]
      push_cast
      ring
    · have hne_emb : eraseOrderEmb r i ≠ eraseOrderEmb r j :=
        (eraseOrderEmb r).injective.ne hij
      simp only [hij, ↓reduceIte, zero_sub,
        weightedLapMatrix_apply_of_adj _ _ ((top_adj _ _).mpr hne_emb)]
  have hdet : M.det = (n ^ k : ℕ) := by
    rw [hM_eq, Matrix.det_diagonal_sub_vecMulVec]
    have hprod_all : (∏ _i : Fin (Fintype.card (Fin n) - 1), (n : ℤ)) = (n : ℤ) ^ (k + 1) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hm_eq]
    have hsum_erase : (∑ i : Fin (Fintype.card (Fin n) - 1), (1 : ℤ) * 1 *
        ∏ _j ∈ Finset.univ.erase i, (n : ℤ)) =
        ((k + 1 : ℕ) : ℤ) * (n : ℤ) ^ k := by
      have hterm : ∀ i : Fin (Fintype.card (Fin n) - 1),
          (1 : ℤ) * 1 * (∏ _j ∈ Finset.univ.erase i, (n : ℤ)) = (n : ℤ) ^ k := fun i ↦ by
        rw [one_mul, one_mul, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have hsub : Fintype.card (Fin n) - 1 - 1 = k := by simp; omega
        rw [hsub]
      rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, hm_eq, nsmul_eq_mul]
    rw [hprod_all, hsum_erase, pow_succ, hn_eq]
    push_cast
    ring
  have heq_int : (Fintype.card (⊤ : SimpleGraph (Fin n)).SpanningTree : ℤ) =
      ((n ^ k : ℕ) : ℤ) := by
    rw [← hadj, ← hminor, hdet]
  exact Int.ofNat.inj heq_int

/-- **Cayley's Formula (`spt_tabu_search.tex` line 157)**: on any finite vertex type `V` with
`2 ≤ Fintype.card V`, the number of spanning trees of the complete graph `(⊤ : SimpleGraph V)` is
`(Fintype.card V) ^ (Fintype.card V - 2)`. -/
theorem card_spanningTree_top_eq_cayley {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) :
    Fintype.card (⊤ : SimpleGraph V).SpanningTree =
      (Fintype.card V) ^ (Fintype.card V - 2) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hiso_tree : ∀ {H : SimpleGraph V}, H.IsTree ↔ (e.simpleGraph H).IsTree := fun {H} ↦ by
    let iso : H ≃g e.simpleGraph H :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          simp [Equiv.simpleGraph_apply] }
    exact ⟨fun h ↦ iso.isTree_iff.mp h, fun h ↦ iso.isTree_iff.mpr h⟩
  let eqv : (⊤ : SimpleGraph V).SpanningTree ≃
      (⊤ : SimpleGraph (Fin (Fintype.card V))).SpanningTree :=
    { toFun := fun T ↦
        { toSimpleGraph := e.simpleGraph T.toSimpleGraph
          le := le_top
          isTree := hiso_tree.mp T.isTree }
      invFun := fun T ↦
        { toSimpleGraph := e.simpleGraph.symm T.toSimpleGraph
          le := le_top
          isTree := by
            have h := T.isTree
            rw [← e.simpleGraph.apply_symm_apply T.toSimpleGraph] at h
            exact hiso_tree.mpr h }
      left_inv := fun T ↦ by
        cases T; simp
      right_inv := fun T ↦ by
        cases T; simp }
  rw [Fintype.card_congr eqv]
  exact card_spanningTree_top_fin_eq_cayley hcard

/-- Every simple graph `G` on `V` (`2 ≤ Fintype.card V`) has at most
`(Fintype.card V) ^ (Fintype.card V - 2)` spanning trees. -/
theorem card_spanningTree_le_cayley {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) :
    Fintype.card G.SpanningTree ≤ (Fintype.card V) ^ (Fintype.card V - 2) := by
  classical
  rw [← card_spanningTree_top_eq_cayley hcard]
  refine Fintype.card_le_of_injective
    (fun T : G.SpanningTree ↦
      ({ toSimpleGraph := T.toSimpleGraph, le := le_top, isTree := T.isTree } :
        (⊤ : SimpleGraph V).SpanningTree)) ?_
  intro T₁ T₂ h
  cases T₁; cases T₂
  simpa using congrArg SpanningTree.toSimpleGraph h

end CayleyFormula

/-! ### Section 2: Detour-Ratio Cumulative Distributions (`spt_tabu_search.tex` lines 600–623,
643–651) -/

section DetourDistribution

variable {V : Type*}

/-- Ratio `c_{(ij)} / t_{(ij)}` of network shortest-path travel distance to direct link distance
between station pair `(i, j)` (`spt_tabu_search.tex` line 600). -/
@[expose] noncomputable def detourRatio (G : SimpleGraph V) (t : V → V → ℝ) (i j : V) : ℝ :=
  G.weightedDist t i j / t i j

/-- Definitional formula for `detourRatio`. -/
theorem detourRatio_def (G : SimpleGraph V) (t : V → V → ℝ) (i j : V) :
    detourRatio G t i j = G.weightedDist t i j / t i j := rfl

/-- When `G` is connected, `t` satisfies `t x x ≤ 0` and the triangle inequality, and `0 < t i j`,
the detour ratio satisfies `1 ≤ detourRatio G t i j`. -/
theorem one_le_detourRatio {G : SimpleGraph V} (hG : G.Connected) {t : V → V → ℝ}
    (hdiag : ∀ x : V, t x x ≤ 0) (htri : ∀ x y z : V, t x z ≤ t x y + t y z)
    {i j : V} (ht_pos : 0 < t i j) :
    1 ≤ detourRatio G t i j := by
  rw [detourRatio_def, one_le_div ht_pos]
  exact le_weightedDist_of_triangle hG hdiag htri i j

/-- Adding edges cannot increase `detourRatio` for pairs with `0 < t i j`. -/
theorem detourRatio_le_of_le {H G : SimpleGraph V} (hHG : H ≤ G) (hH : H.Connected)
    {t : V → V → ℝ} (ht : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ t x y)
    {i j : V} (ht_pos : 0 < t i j) :
    detourRatio G t i j ≤ detourRatio H t i j := by
  rw [detourRatio_def, detourRatio_def]
  exact div_le_div_of_nonneg_right (weightedDist_le_of_le hHG hH ht i j) ht_pos.le

/-- Cumulative passenger demand over off-diagonal OD pairs `(i, j)` (`i ≠ j`) whose detour ratio
`c_{(ij)} / t_{(ij)}` is at most `θ` (`fig:cumulative_frequency_demand`,
`fig:greedy_algorithm_cumulative_frequency`). -/
@[expose] noncomputable def cumDemandByDetour [Fintype V] (G : SimpleGraph V)
    (t d : V → V → ℝ) (θ : ℝ) : ℝ := by
  classical
  exact ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2 ∧ detourRatio G t p.1 p.2 ≤ θ),
    d p.1 p.2

/-- Cumulative count of off-diagonal OD pairs `(i, j)` (`i ≠ j`) whose detour ratio
`c_{(ij)} / t_{(ij)}` is at most `θ` (`fig:number_of_od_pairs`). -/
@[expose] noncomputable def cumOdPairsByDetour [Fintype V] (G : SimpleGraph V)
    (t : V → V → ℝ) (θ : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2 ∧ detourRatio G t p.1 p.2 ≤ θ)).card

/-- `cumDemandByDetour` is monotone nondecreasing in the threshold `θ` when `0 ≤ d`. -/
theorem cumDemandByDetour_mono_threshold [Fintype V] (G : SimpleGraph V)
    {t d : V → V → ℝ} (hd : ∀ i j : V, 0 ≤ d i j) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    cumDemandByDetour G t d θ₁ ≤ cumDemandByDetour G t d θ₂ := by
  classical
  simp only [cumDemandByDetour]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ ↦ hd p.1 p.2)
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact ⟨hp.1, hp.2.trans hθ⟩

/-- `cumOdPairsByDetour` is monotone nondecreasing in the threshold `θ`. -/
theorem cumOdPairsByDetour_mono_threshold [Fintype V] (G : SimpleGraph V)
    (t : V → V → ℝ) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    cumOdPairsByDetour G t θ₁ ≤ cumOdPairsByDetour G t θ₂ := by
  classical
  simp only [cumOdPairsByDetour]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact ⟨hp.1, hp.2.trans hθ⟩

/-- Adding links to a connected network `H ≤ G` never decreases `cumDemandByDetour` at any
threshold `θ` (assuming `0 < t i j` for `i ≠ j` and `0 ≤ d i j`). -/
theorem cumDemandByDetour_mono_graph [Fintype V] {H G : SimpleGraph V} (hHG : H ≤ G)
    (hH : H.Connected) {t d : V → V → ℝ} (ht_pos : ∀ ⦃i j : V⦄, i ≠ j → 0 < t i j)
    (hd : ∀ i j : V, 0 ≤ d i j) (θ : ℝ) :
    cumDemandByDetour H t d θ ≤ cumDemandByDetour G t d θ := by
  classical
  have ht_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ t x y :=
    fun _ _ hxy ↦ (ht_pos hxy.ne).le
  simp only [cumDemandByDetour]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ ↦ hd p.1 p.2)
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact ⟨hp.1, (detourRatio_le_of_le hHG hH ht_nonneg (ht_pos hp.1)).trans hp.2⟩

/-- Along the Section 4 greedy link-addition chain `greedyAddChain G t d T₀`, cumulative demand
within any detour ratio threshold `θ` increases monotonically in the number of added links `α`
(`fig:greedy_algorithm_cumulative_frequency`). -/
theorem cumDemandByDetour_greedyAddChain_monotone [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {t d : V → V → ℝ} (ht_pos : ∀ ⦃i j : V⦄, i ≠ j → 0 < t i j)
    (hd : ∀ i j : V, 0 ≤ d i j) (T₀ : G.SpanningTree) (θ : ℝ) :
    Monotone (fun α ↦ cumDemandByDetour (greedyAddChain G t d T₀ α) t d θ) := by
  intro α₁ α₂ hα
  exact cumDemandByDetour_mono_graph
    (greedyAddChain_mono G t d T₀ hα)
    (greedyAddChain_connected G t d T₀ α₁)
    ht_pos hd θ

end DetourDistribution

/-! ### Section 3: Concrete `Fin 4` Transit Network Instantiation (MST vs. Trunk-and-Branch MPKST,
Tabu Swap, and Greedy Link Addition) -/

section Fin4Benchmark

/-- Symmetric metric link-distance matrix on 4 stations (`0` = central hub, `1, 2, 3` = suburbs):
- Peripheral path `0—1—2—3` uses `0—1` (`2`), `1—2` (`2`), `2—3` (`2`) (total MST length `6`).
- Direct hub link `0—3` has length `3` (total swapped-tree length `7`).
- Direct chord `1—3` has length `4`. -/
@[expose] def fin4Dist (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if s(i, j) = s(0, 3) then 3
  else if s(i, j) = s(1, 3) then 4
  else 2

/-- Symmetric OD passenger demand matrix on `Fin 4`: heavy hub-bound demand (`5` between `0` and
`3`, `2` between `0` and `1`/`2`) and unit suburban cross-demand (`1` between `1, 2, 3`). -/
@[expose] def fin4Demand (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if s(i, j) = s(0, 3) then 5
  else if s(i, j) = s(0, 1) ∨ s(i, j) = s(0, 2) then 2
  else 1

/-- `fin4Dist` is symmetric, zero on the diagonal, strictly positive off the diagonal, and obeys
the triangle inequality. -/
theorem fin4Dist_metric_props :
    (∀ x : Fin 4, fin4Dist x x = 0) ∧
      (∀ x y : Fin 4, fin4Dist x y = fin4Dist y x) ∧
      (∀ x y : Fin 4, x ≠ y → 0 < fin4Dist x y) ∧
      (∀ x y z : Fin 4, fin4Dist x z ≤ fin4Dist x y + fin4Dist y z) := by
  refine ⟨fun x ↦ by simp [fin4Dist], fun x y ↦ ?_, fun x y hxy ↦ ?_, fun x y z ↦ ?_⟩
  · fin_cases x <;> fin_cases y <;> norm_num [fin4Dist]
  · fin_cases x <;> fin_cases y <;> simp_all [fin4Dist]
  · fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [fin4Dist]

/-- `fin4Demand` is nonnegative everywhere. -/
theorem fin4Demand_nonneg (i j : Fin 4) : 0 ≤ fin4Demand i j := by
  fin_cases i <;> fin_cases j <;> norm_num [fin4Demand]

/-- Bundled MST path spanning tree `0—1—2—3` inside `(⊤ : SimpleGraph (Fin 4))`. -/
@[expose] def fin4PathSpanningTree : (⊤ : SimpleGraph (Fin 4)).SpanningTree where
  toSimpleGraph := pathGraph 4
  le := le_top
  isTree := isTree_pathGraph.mpr (by decide)

/-- Swapped spanning tree on `Fin 4` obtained from `pathGraph 4` by deleting peripheral link
`2—3` and adding direct hub link `0—3`. -/
@[expose] def fin4StarGraph : SimpleGraph (Fin 4) :=
  swapEdgeGraph (pathGraph 4) 2 3 0 3

/-- `fin4StarGraph` is a spanning tree of `(⊤ : SimpleGraph (Fin 4))`. -/
theorem isTree_fin4StarGraph : fin4StarGraph.IsTree := by
  have hT : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
  have hadj : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
  have hb₁ : (0 : Fin 4) ∈ (pathGraph 4).bridgeReachSet 2 3 := by
    have h21 : ((pathGraph 4).deleteEdges {s(2, 3)}).Adj 2 1 :=
      deleteEdges_adj.mpr ⟨by simp [pathGraph_adj], by decide⟩
    have h10 : ((pathGraph 4).deleteEdges {s(2, 3)}).Adj 1 0 :=
      deleteEdges_adj.mpr ⟨by simp [pathGraph_adj], by decide⟩
    exact mem_bridgeReachSet.mpr (h21.reachable.trans h10.reachable)
  have hb₂ : (3 : Fin 4) ∈ (pathGraph 4).bridgeReachSet 3 2 :=
    (pathGraph 4).self_mem_bridgeReachSet 3 2
  exact isTree_swapEdgeGraph hT hadj hb₁ hb₂

/-- Bundled swapped spanning tree on `(⊤ : SimpleGraph (Fin 4))`. -/
@[expose] def fin4StarSpanningTree : (⊤ : SimpleGraph (Fin 4)).SpanningTree where
  toSimpleGraph := fin4StarGraph
  le := le_top
  isTree := isTree_fin4StarGraph

private lemma pathGraph4_weightedDist_eq :
    ∀ i j : Fin 4, (pathGraph 4).weightedDist fin4Dist i j =
      2 * (dist (i : ℕ) (j : ℕ) : ℝ) := by
  have hT : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
  have ht : ∀ ⦃x y : Fin 4⦄, (pathGraph 4).Adj x y → 0 ≤ fin4Dist x y :=
    fun x y hxy ↦ (fin4Dist_metric_props.2.2.1 x y hxy.ne).le
  have h01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
  have h23 : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
  have hw01 : (pathGraph 4).weightedDist fin4Dist 0 1 = 2 := by
    have hp : (Walk.cons h01 Walk.nil : (pathGraph 4).Walk 0 1).IsPath := by
      rw [Walk.isPath_def]; simp
    rw [hT.weightedDist_eq_weight_uniquePath ht, ← hT.uniquePath_eq_of_isPath hp]
    norm_num [fin4Dist]
  have hw12 : (pathGraph 4).weightedDist fin4Dist 1 2 = 2 := by
    have hp : (Walk.cons h12 Walk.nil : (pathGraph 4).Walk 1 2).IsPath := by
      rw [Walk.isPath_def]; simp
    rw [hT.weightedDist_eq_weight_uniquePath ht, ← hT.uniquePath_eq_of_isPath hp]
    norm_num [fin4Dist]
  have hw23 : (pathGraph 4).weightedDist fin4Dist 2 3 = 2 := by
    have hp : (Walk.cons h23 Walk.nil : (pathGraph 4).Walk 2 3).IsPath := by
      rw [Walk.isPath_def]; simp
    rw [hT.weightedDist_eq_weight_uniquePath ht, ← hT.uniquePath_eq_of_isPath hp]
    norm_num [fin4Dist]
  have hw02 : (pathGraph 4).weightedDist fin4Dist 0 2 = 4 := by
    have hp : (Walk.cons h01 (Walk.cons h12 Walk.nil) : (pathGraph 4).Walk 0 2).IsPath := by
      rw [Walk.isPath_def]; simp
    rw [hT.weightedDist_eq_weight_uniquePath ht, ← hT.uniquePath_eq_of_isPath hp]
    norm_num [fin4Dist]
  have hw13 : (pathGraph 4).weightedDist fin4Dist 1 3 = 4 := by
    have hp : (Walk.cons h12 (Walk.cons h23 Walk.nil) : (pathGraph 4).Walk 1 3).IsPath := by
      rw [Walk.isPath_def]; simp
    rw [hT.weightedDist_eq_weight_uniquePath ht, ← hT.uniquePath_eq_of_isPath hp]
    norm_num [fin4Dist]
  have hw03 : (pathGraph 4).weightedDist fin4Dist 0 3 = 6 := by
    have hp : (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil)) :
        (pathGraph 4).Walk 0 3).IsPath := by
      rw [Walk.isPath_def]; simp
    rw [hT.weightedDist_eq_weight_uniquePath ht, ← hT.uniquePath_eq_of_isPath hp]
    norm_num [fin4Dist]
  have hsymm := fin4Dist_metric_props.2.1
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [weightedDist_self ht, hw01, hw12, hw23, hw02, hw13, hw03,
      weightedDist_symm hsymm 1 0, weightedDist_symm hsymm 2 0, weightedDist_symm hsymm 3 0,
      weightedDist_symm hsymm 2 1, weightedDist_symm hsymm 3 1, weightedDist_symm hsymm 3 2,
      Nat.dist_eq] <;> norm_num

private lemma fin4StarGraph_passengerKmObj_eq :
    passengerKmObj fin4StarGraph fin4Dist fin4Demand = 82 := by
  have hT : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
  have hadj : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
  have hb₁ : (0 : Fin 4) ∈ (pathGraph 4).bridgeReachSet 2 3 := by
    have h21 : ((pathGraph 4).deleteEdges {s(2, 3)}).Adj 2 1 :=
      deleteEdges_adj.mpr ⟨by simp [pathGraph_adj], by decide⟩
    have h10 : ((pathGraph 4).deleteEdges {s(2, 3)}).Adj 1 0 :=
      deleteEdges_adj.mpr ⟨by simp [pathGraph_adj], by decide⟩
    exact mem_bridgeReachSet.mpr (h21.reachable.trans h10.reachable)
  have hb₁' : (1 : Fin 4) ∈ (pathGraph 4).bridgeReachSet 2 3 := by
    have h21 : ((pathGraph 4).deleteEdges {s(2, 3)}).Adj 2 1 :=
      deleteEdges_adj.mpr ⟨by simp [pathGraph_adj], by decide⟩
    exact mem_bridgeReachSet.mpr h21.reachable
  have hb₂ : (3 : Fin 4) ∈ (pathGraph 4).bridgeReachSet 3 2 :=
    (pathGraph 4).self_mem_bridgeReachSet 3 2
  have hbr := hT.isBridge_of_adj hadj
  have hset₁ : (pathGraph 4).bridgeReachSet 2 3 = ({0, 1, 2} : Finset (Fin 4)) := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      fin_cases x
      · left; rfl
      · right; left; rfl
      · right; right; rfl
      · exact absurd hx hbr.notMem_bridgeReachSet
    · rintro (rfl | rfl | rfl)
      · exact hb₁
      · exact hb₁'
      · exact (pathGraph 4).self_mem_bridgeReachSet 2 3
  have hset₂ : (pathGraph 4).bridgeReachSet 3 2 = ({3} : Finset (Fin 4)) := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_singleton]
    constructor
    · intro hx
      fin_cases x
      · exact absurd hx (Set.disjoint_left.mp hbr.disjoint_bridgeReachSet hb₁)
      · exact absurd hx (Set.disjoint_left.mp hbr.disjoint_bridgeReachSet hb₁')
      · exact absurd hx hbr.notMem_bridgeReachSet_swap
      · rfl
    · rintro rfl; exact hb₂
  have hS₁ : (Set.toFinite ((pathGraph 4).bridgeReachSet 2 3)).toFinset = {0, 1, 2} := by
    apply Finset.coe_injective; simp [hset₁]
  have hS₂ : (Set.toFinite ((pathGraph 4).bridgeReachSet 3 2)).toFinset = {3} := by
    apply Finset.coe_injective; simp [hset₂]
  have ht : ∀ ⦃x y : Fin 4⦄, (pathGraph 4).Adj x y → 0 ≤ fin4Dist x y :=
    fun x y hxy ↦ (fin4Dist_metric_props.2.2.1 x y hxy.ne).le
  rw [fin4StarGraph,
    passengerKmObj_swapEdgeGraph_eq hT hadj hb₁ hb₂ ht fin4Dist_metric_props.2.1
      (by norm_num [fin4Dist] : (0 : ℝ) ≤ fin4Dist 0 3),
    hS₁, hS₂, intraComponentPassengerKm_apply, intraComponentPassengerKm_apply,
    interCutPassengerKm_apply]
  have he0 : ({0, 1, 2} : Finset (Fin 4)).erase 0 = {1, 2} := by decide
  have he1 : ({0, 1, 2} : Finset (Fin 4)).erase 1 = {0, 2} := by decide
  have he2 : ({0, 1, 2} : Finset (Fin 4)).erase 2 = {0, 1} := by decide
  have h012 : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  simp only [Finset.sum_insert h012, Finset.sum_pair h12, Finset.sum_singleton,
    he0, he1, he2, Finset.sum_pair h02, Finset.sum_pair h01, Finset.erase_singleton,
    Finset.sum_empty, pathGraph4_weightedDist_eq, Nat.dist_eq, fin4Demand, fin4Dist]
  norm_num

/-- **Joint end-to-end `Fin 4` network theorem**:
1. `(⊤ : SimpleGraph (Fin 4))` has `4 ^ 2 = 16` spanning trees (Cayley's formula).
2. `tdLowerBound fin4Dist fin4Demand = 62`.
3. The MST path tree `fin4PathSpanningTree` (`0—1—2—3`, total link length `6`) has
   `passengerKmObj = 100`, whereas swapping edge `2—3` for hub link `0—3` produces
   `fin4StarSpanningTree` (total link length `7`) with strictly smaller `passengerKmObj = 82`
   (`82 < 100`), accepted by `tabuStep` even when `(s(2, 3), s(0, 3))` is in the tabu list
   (aspiration criterion).
4. Applying one greedy link-addition step `greedyAddChain ... 1` further strictly reduces
   `passengerKmObj` to `≤ 70 < 82` while remaining bounded below by `tdLowerBound = 62`. -/
theorem fin4_star_strictly_beats_path_and_tabu_greedy_witness :
    Fintype.card (⊤ : SimpleGraph (Fin 4)).SpanningTree = 16 ∧
      tdLowerBound fin4Dist fin4Demand = 62 ∧
      passengerKmObj fin4PathSpanningTree.toSimpleGraph fin4Dist fin4Demand = 100 ∧
      passengerKmObj fin4StarSpanningTree.toSimpleGraph fin4Dist fin4Demand = 82 ∧
      (let c : SwapStep (⊤ : SimpleGraph (Fin 4)) :=
          { delLink := s(2, 3), addLink := s(0, 3), nextTree := fin4StarSpanningTree }
        let s₀ : TabuIterate (⊤ : SimpleGraph (Fin 4)) :=
          { (initTabuIterate fin4PathSpanningTree fin4Dist fin4Demand) with
            tabuList := [(s(2, 3), s(0, 3))] }
        (tabuStep fin4Dist fin4Demand 2 [c] s₀).bestObj = 82) ∧
      passengerKmObj (greedyAddChain (⊤ : SimpleGraph (Fin 4)) fin4Dist fin4Demand
          fin4StarSpanningTree 1) fin4Dist fin4Demand ≤ 70 ∧
      tdLowerBound fin4Dist fin4Demand ≤
        passengerKmObj (greedyAddChain (⊤ : SimpleGraph (Fin 4)) fin4Dist fin4Demand
          fin4StarSpanningTree 1) fin4Dist fin4Demand := by
  have hcayley : Fintype.card (⊤ : SimpleGraph (Fin 4)).SpanningTree = 16 := by
    simpa using card_spanningTree_top_eq_cayley (V := Fin 4) (by decide)
  have htd : tdLowerBound fin4Dist fin4Demand = 62 := by
    rw [tdLowerBound_apply]
    simp only [Fin.sum_univ_four, fin4Dist, fin4Demand]
    norm_num
  have hpath : passengerKmObj fin4PathSpanningTree.toSimpleGraph fin4Dist fin4Demand = 100 := by
    rw [passengerKmObj_apply]
    simp only [fin4PathSpanningTree, pathGraph4_weightedDist_eq, Fin.sum_univ_four, Nat.dist_eq,
      fin4Demand]
    norm_num
  have hstar : passengerKmObj fin4StarSpanningTree.toSimpleGraph fin4Dist fin4Demand = 82 :=
    fin4StarGraph_passengerKmObj_eq
  refine ⟨hcayley, htd, hpath, hstar, ?_, ?_, ?_⟩
  · dsimp only
    let c : SwapStep (⊤ : SimpleGraph (Fin 4)) :=
      { delLink := s(2, 3), addLink := s(0, 3), nextTree := fin4StarSpanningTree }
    let s₀ : TabuIterate (⊤ : SimpleGraph (Fin 4)) :=
      { (initTabuIterate fin4PathSpanningTree fin4Dist fin4Demand) with
        tabuList := [(s(2, 3), s(0, 3))] }
    have hs₀_best : s₀.bestObj = 100 := hpath
    have hc_obj : passengerKmObj c.nextTree.toSimpleGraph fin4Dist fin4Demand = 82 := hstar
    have himp' : passengerKmObj c.nextTree.toSimpleGraph fin4Dist fin4Demand < s₀.bestObj := by
      rw [hc_obj, hs₀_best]; norm_num
    exact (tabuStep_aspiration_singleton fin4Dist fin4Demand 2 c himp').trans hc_obj
  · have ht_nonneg : ∀ ⦃x y : Fin 4⦄, (⊤ : SimpleGraph (Fin 4)).Adj x y → 0 ≤ fin4Dist x y :=
      fun x y hxy ↦ (fin4Dist_metric_props.2.2.1 x y hxy.ne).le
    have h23_mem : s((2 : Fin 4), 3) ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset := by simp
    have hopt23 := greedyAddChain_one_step_optimal ht_nonneg fin4Demand_nonneg
      fin4StarSpanningTree 0 h23_mem
    let H23 := addEdgeGraph fin4StarSpanningTree.toSimpleGraph s(2, 3)
    have hH23_le : passengerKmObj H23 fin4Dist fin4Demand ≤ 70 := by
      have htH : ∀ ⦃x y : Fin 4⦄, H23.Adj x y → 0 ≤ fin4Dist x y :=
        fun x y hxy ↦ (fin4Dist_metric_props.2.2.1 x y hxy.ne).le
      have h01 : H23.Adj 0 1 := le_addEdgeGraph _ _
        ((swapEdgeGraph_adj _ _ _ _ _ 0 1).mpr (Or.inl ⟨by simp [pathGraph_adj], by decide⟩))
      have h12 : H23.Adj 1 2 := le_addEdgeGraph _ _
        ((swapEdgeGraph_adj _ _ _ _ _ 1 2).mpr (Or.inl ⟨by simp [pathGraph_adj], by decide⟩))
      have h03 : H23.Adj 0 3 := le_addEdgeGraph _ _
        ((swapEdgeGraph_adj _ _ _ _ _ 0 3).mpr (Or.inr ⟨by decide, by decide⟩))
      have h23 : H23.Adj 2 3 := by
        change (addEdgeGraph fin4StarSpanningTree.toSimpleGraph s(2, 3)).Adj 2 3
        rw [addEdgeGraph_def, sup_adj]
        exact Or.inr (by simp [fromEdgeSet_adj])
      have hH23_conn : H23.Connected :=
        isTree_fin4StarGraph.connected.mono (le_addEdgeGraph _ _)
      have hw01 : H23.weightedDist fin4Dist 0 1 ≤ 2 :=
        (weightedDist_adj_le htH h01).trans_eq (by norm_num [fin4Dist])
      have hw12 : H23.weightedDist fin4Dist 1 2 ≤ 2 :=
        (weightedDist_adj_le htH h12).trans_eq (by norm_num [fin4Dist])
      have hw03 : H23.weightedDist fin4Dist 0 3 ≤ 3 :=
        (weightedDist_adj_le htH h03).trans_eq (by norm_num [fin4Dist])
      have hw23 : H23.weightedDist fin4Dist 2 3 ≤ 2 :=
        (weightedDist_adj_le htH h23).trans_eq (by norm_num [fin4Dist])
      have hw02 : H23.weightedDist fin4Dist 0 2 ≤ 4 := by
        calc H23.weightedDist fin4Dist 0 2
          _ ≤ H23.weightedDist fin4Dist 0 1 + H23.weightedDist fin4Dist 1 2 :=
              weightedDist_triangle hH23_conn htH 0 1 2
          _ ≤ 2 + 2 := add_le_add hw01 hw12
          _ = 4 := by norm_num
      have hw13 : H23.weightedDist fin4Dist 1 3 ≤ 4 := by
        calc H23.weightedDist fin4Dist 1 3
          _ ≤ H23.weightedDist fin4Dist 1 2 + H23.weightedDist fin4Dist 2 3 :=
              weightedDist_triangle hH23_conn htH 1 2 3
          _ ≤ 2 + 2 := add_le_add hw12 hw23
          _ = 4 := by norm_num
      have hsymm := fin4Dist_metric_props.2.1
      rw [passengerKmObj_apply]
      simp only [Fin.sum_univ_four, fin4Demand, weightedDist_self htH,
        weightedDist_symm hsymm 1 0, weightedDist_symm hsymm 2 0, weightedDist_symm hsymm 3 0,
        weightedDist_symm hsymm 2 1, weightedDist_symm hsymm 3 1, weightedDist_symm hsymm 3 2]
      norm_num
      linarith
    exact hopt23.trans hH23_le
  · have ht_nonneg : ∀ ⦃x y : Fin 4⦄, (⊤ : SimpleGraph (Fin 4)).Adj x y → 0 ≤ fin4Dist x y :=
      fun x y hxy ↦ (fin4Dist_metric_props.2.2.1 x y hxy.ne).le
    exact (tdLowerBound_le_passengerKmObj_greedyAddChain ht_nonneg fin4Demand_nonneg
      fin4StarSpanningTree 1).2
      (fun x ↦ (fin4Dist_metric_props.1 x).le) fin4Dist_metric_props.2.2.2

end Fin4Benchmark

end Papers.arxiv_2604_15754
