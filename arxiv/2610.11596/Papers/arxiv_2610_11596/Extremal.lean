module

/- Source paper attribution (adapted work):
   Adapted from: Oleksiy Dovgoshey and Olga Rovenska, "On the Graph Corresponding
   to Center of Distances of Metric Space", arXiv:2610.11596 (v1),
   https://arxiv.org/abs/2610.11596. Copyright (c) 2026 Oleksiy Dovgoshey and
   Olga Rovenska, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2610_11596.Bicentral

import Papers.arxiv_2610_11596.Examples

/-!
# Extremal Size Bounds, Minimal Central Graphs, and Ultrametric Star Characterization

This module formalizes under standard Lean axioms the sharp lower bound on the number of edges
of a finite nonempty central graph, its bicentral sharpness realization, the structural
classification of central graphs attaining the minimum edge bound (together with a counterexample
and sharp correction for the odd-order branch), and the edge-size lower bound and star-graph
characterization for finite ultrametric spaces.

## Main declarations

- **Minimum size of finite nonempty central graphs and bicentral sharpness**:
  `Papers.arxiv_2610_11596.ceil_half_nat_eq`,
  `Papers.arxiv_2610_11596.ceil_half_card_le_ncard_edgeSet_centralGraph`,
  `Papers.arxiv_2610_11596.ceil_half_le_ncard_edgeSet_centralGraph`,
  `Papers.arxiv_2610_11596.ceil_half_card_le_card_edgeFinset_centralGraph`,
  `Papers.arxiv_2610_11596.exists_isBicentral_card_and_ncard_edgeSet_eq_ceil_half`,
  `Papers.arxiv_2610_11596.exists_metricSpace_card_and_ncard_edgeSet_eq_ceil_half`,
  `Papers.arxiv_2610_11596.ceil_half_card_le_ncard_edgeSet_of_isBicentral`.
- **Classification of minimal nonempty central graphs and odd-order discrepancy repair**:
  `Papers.arxiv_2610_11596.ncard_edgeSet_centralGraph_eq_iff_iso_copiesGraph_pathGraph_two`,
  `Papers.arxiv_2610_11596.isEmpty_centralGraph_iso_pathGraph_three_sum_copiesGraph_self`,
  `Papers.arxiv_2610_11596.CollinearThreeSpace`,
  `Papers.arxiv_2610_11596.collinearThreeSpaceEquiv`,
  `Papers.arxiv_2610_11596.collinearThreeSpaceToReal`,
  `Papers.arxiv_2610_11596.collinearThreeSpaceIsometryEquiv`,
  `Papers.arxiv_2610_11596.card_collinearThreeSpace`,
  `Papers.arxiv_2610_11596.not_iso_pathGraph_three_sum_copiesGraph_one_threePointReal`,
  `Papers.arxiv_2610_11596.not_iso_pathGraph_three_sum_copiesGraph_one_collinearThreeSpace`,
  `Papers.arxiv_2610_11596.ncard_edgeSet_centralGraph_eq_iff_iso_pathGraph_three_sum_copiesGraph`.
- **Finite ultrametric size lower bound and star characterization**:
  `Papers.arxiv_2610_11596.card_sub_one_le_ncard_edgeSet_centralGraph_ultrametric`,
  `Papers.arxiv_2610_11596.ncard_edgeSet_centralGraph_eq_card_sub_one_iff_isStar`,
  `Papers.arxiv_2610_11596.ultrametric_centralGraph_size_ge_and_eq_iff_isStar`.
- **Concrete intended-domain witnesses (`n = 4, 5`)**:
  `Papers.arxiv_2610_11596.boundedMetricSpace`,
  `Papers.arxiv_2610_11596.starUltrametricFin4Dist`,
  `Papers.arxiv_2610_11596.starUltrametricFin4Dist_def`,
  `Papers.arxiv_2610_11596.StarUltrametricFin4`,
  `Papers.arxiv_2610_11596.starUltrametricFin4Equiv`,
  `Papers.arxiv_2610_11596.starUltrametricFin4_dist_def`,
  `Papers.arxiv_2610_11596.card_starUltrametricFin4`,
  `Papers.arxiv_2610_11596.centerOfDistances_starUltrametricFin4`,
  `Papers.arxiv_2610_11596.isBicentral_starUltrametricFin4`,
  `Papers.arxiv_2610_11596.centralGraph_starUltrametricFin4_eq_starGraph`,
  `Papers.arxiv_2610_11596.isStar_centralGraph_starUltrametricFin4`,
  `Papers.arxiv_2610_11596.ncard_edgeSet_centralGraph_starUltrametricFin4`,
  `Papers.arxiv_2610_11596.extremalEvenFin4Dist`,
  `Papers.arxiv_2610_11596.extremalEvenFin4Dist_def`,
  `Papers.arxiv_2610_11596.ExtremalEvenFin4`,
  `Papers.arxiv_2610_11596.extremalEvenFin4Equiv`,
  `Papers.arxiv_2610_11596.extremalEvenFin4_dist_def`,
  `Papers.arxiv_2610_11596.card_extremalEvenFin4`,
  `Papers.arxiv_2610_11596.centerOfDistances_extremalEvenFin4`,
  `Papers.arxiv_2610_11596.isBicentral_extremalEvenFin4`,
  `Papers.arxiv_2610_11596.ncard_edgeSet_centralGraph_extremalEvenFin4`,
  `Papers.arxiv_2610_11596.centralGraph_extremalEvenFin4_iso`,
  `Papers.arxiv_2610_11596.extremalOddFin5Dist`,
  `Papers.arxiv_2610_11596.extremalOddFin5Dist_def`,
  `Papers.arxiv_2610_11596.ExtremalOddFin5`,
  `Papers.arxiv_2610_11596.extremalOddFin5Equiv`,
  `Papers.arxiv_2610_11596.extremalOddFin5_dist_def`,
  `Papers.arxiv_2610_11596.card_extremalOddFin5`,
  `Papers.arxiv_2610_11596.centerOfDistances_extremalOddFin5`,
  `Papers.arxiv_2610_11596.isBicentral_extremalOddFin5`,
  `Papers.arxiv_2610_11596.ncard_edgeSet_centralGraph_extremalOddFin5`,
  `Papers.arxiv_2610_11596.centralGraph_extremalOddFin5_iso`,
  `Papers.arxiv_2610_11596.not_iso_printed_odd_branch_extremalOddFin5`.

## Source correspondence

Corresponds to Oleksiy Dovgoshey and Olga Rovenska, *"On the Graph Corresponding to Center of
Distances of Metric Space"*, `arXiv:2610.11596v1`:
- Section 3, Theorem 3.10:
  `Papers.arxiv_2610_11596.ceil_half_card_le_ncard_edgeSet_centralGraph`,
  `Papers.arxiv_2610_11596.ceil_half_le_ncard_edgeSet_centralGraph`,
  `Papers.arxiv_2610_11596.ceil_half_card_le_card_edgeFinset_centralGraph`,
  `Papers.arxiv_2610_11596.exists_metricSpace_card_and_ncard_edgeSet_eq_ceil_half`.
- Section 3, Corollary 3.11:
  `Papers.arxiv_2610_11596.ceil_half_card_le_ncard_edgeSet_of_isBicentral`,
  `Papers.arxiv_2610_11596.exists_isBicentral_card_and_ncard_edgeSet_eq_ceil_half`.
- Section 3, Theorem 3.12:
  `Papers.arxiv_2610_11596.ncard_edgeSet_centralGraph_eq_iff_iso_copiesGraph_pathGraph_two`
  (even branch),
  `Papers.arxiv_2610_11596.isEmpty_centralGraph_iso_pathGraph_three_sum_copiesGraph_self` and
  `Papers.arxiv_2610_11596.not_iso_pathGraph_three_sum_copiesGraph_one_threePointReal`
  (odd-branch statement discrepancy counterexamples),
  `Papers.arxiv_2610_11596.ncard_edgeSet_centralGraph_eq_iff_iso_pathGraph_three_sum_copiesGraph`
  (sharp odd-branch characterization).
- Section 3, Theorem 3.13:
  `Papers.arxiv_2610_11596.card_sub_one_le_ncard_edgeSet_centralGraph_ultrametric`,
  `Papers.arxiv_2610_11596.ncard_edgeSet_centralGraph_eq_card_sub_one_iff_isStar`,
  `Papers.arxiv_2610_11596.ultrametric_centralGraph_size_ge_and_eq_iff_isStar`.

## Formalization Notes

In `arXiv:2610.11596v1`, Section 3, Theorem 3.12, the odd-order branch
`n = 2k + 1` states that `|E(CG_X)| = k + 1` holds if and only if `CG_X` is isomorphic to the
disjoint union of `P_3` and `k P_2`. However, `P_3 ∪ k P_2` has `3 + 2k = 2k + 3` vertices
rather than `2k + 1`, so no graph on `2k + 1` vertices can be isomorphic to `P_3 ∪ k P_2`
(witnessed concretely at `k = 1`, `n = 3` by `{0, 1, 2} ⊆ ℝ` and `CollinearThreeSpace`, and
universally by `isEmpty_centralGraph_iso_pathGraph_three_sum_copiesGraph_self`). The proof of
Theorem 3.10 establishes the intended graph `P_3 ∪ (k - 1) P_2` on
`3 + 2(k - 1) = 2k + 1` vertices (with `k ≥ 1` since `n ≥ 2`), formalized sharply in
`Papers.arxiv_2610_11596.ncard_edgeSet_centralGraph_eq_iff_iso_pathGraph_three_sum_copiesGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2610_11596

universe u

/-! ### 1. Minimum Size of Finite Nonempty Central Graphs and Bicentral Sharpness -/

section LowerBoundAndRealization

/-- For every natural number `n`, `⌈(n : ℝ) / 2⌉₊ = (n + 1) / 2`. -/
lemma ceil_half_nat_eq (n : ℕ) : ⌈(n : ℝ) / 2⌉₊ = (n + 1) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.ceil_eq_iff (by omega)]
    have hltNat : 2 * ((n + 1) / 2 - 1) < n := by omega
    have hleNat : n ≤ 2 * ((n + 1) / 2) := by omega
    have hltReal : ((2 * ((n + 1) / 2 - 1) : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hltNat
    have hleReal : (n : ℝ) ≤ ((2 * ((n + 1) / 2) : ℕ) : ℝ) := Nat.cast_le.mpr hleNat
    push_cast at hltReal hleReal
    constructor <;> linarith

private lemma ncard_edgeSet_pathGraph_two : (SimpleGraph.pathGraph 2).edgeSet.ncard = 1 := by
  have he : (SimpleGraph.pathGraph 2).edgeSet = {s((0 : Fin 2), 1)} := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    fin_cases u <;> fin_cases v <;> simp [SimpleGraph.pathGraph_adj]
  rw [he, Set.ncard_singleton]

private lemma ncard_edgeSet_pathGraph_three : (SimpleGraph.pathGraph 3).edgeSet.ncard = 2 := by
  have he : (SimpleGraph.pathGraph 3).edgeSet = {s((0 : Fin 3), 1), s(1, 2)} := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    fin_cases u <;> fin_cases v <;> simp [SimpleGraph.pathGraph_adj]
  rw [he, Set.ncard_pair (by decide)]

private lemma one_le_ncard_neighborSet_pathGraph_two (c : Fin 2) :
    1 ≤ ((SimpleGraph.pathGraph 2).neighborSet c).ncard := by
  refine (Set.ncard_pos (Set.toFinite _)).mpr ?_
  fin_cases c
  · exact ⟨1, (SimpleGraph.mem_neighborSet _ _ _).mpr (by simp [SimpleGraph.pathGraph_adj])⟩
  · exact ⟨0, (SimpleGraph.mem_neighborSet _ _ _).mpr (by simp [SimpleGraph.pathGraph_adj])⟩

/-- In a finite metric space of order `n ≥ 2` with a nonempty central graph, the number of edges
of the central graph is at least `⌈n / 2⌉`. -/
theorem ceil_half_card_le_ncard_edgeSet_centralGraph (X : Type u) [MetricSpace X] [Fintype X]
    (hX : 2 ≤ Fintype.card X) (hne : centralGraph X ≠ ⊥) :
    ⌈(Fintype.card X : ℝ) / 2⌉₊ ≤ (centralGraph X).edgeSet.ncard := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hsum := two_mul_ncard_edgeSet_eq_sum_ncard_neighborSet (centralGraph X)
  have hdeg : ∀ v : X, 1 ≤ ((centralGraph X).neighborSet v).ncard :=
    one_le_ncard_neighborSet_centralGraph_of_ne_bot X hne
  have hle : ∑ _ : X, (1 : ℕ) ≤ ∑ v : X, ((centralGraph X).neighborSet v).ncard :=
    Finset.sum_le_sum fun v _ ↦ hdeg v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hle
  rw [ceil_half_nat_eq]
  omega

/-- Explicit-order form of the edge lower bound `⌈n / 2⌉ ≤ (centralGraph X).edgeSet.ncard` for
finite metric spaces of order `n ≥ 2` with nonempty central graph. -/
theorem ceil_half_le_ncard_edgeSet_centralGraph (X : Type u) [MetricSpace X] [Fintype X]
    {n : ℕ} (hn : 2 ≤ n) (hcard : Fintype.card X = n) (hne : centralGraph X ≠ ⊥) :
    ⌈(n : ℝ) / 2⌉₊ ≤ (centralGraph X).edgeSet.ncard := by
  subst hcard
  exact ceil_half_card_le_ncard_edgeSet_centralGraph X hn hne

/-- `edgeFinset.card` specialization of the central-graph edge lower bound for finite metric
spaces with a finite central-graph edge set. -/
theorem ceil_half_card_le_card_edgeFinset_centralGraph (X : Type u) [MetricSpace X] [Fintype X]
    [Fintype (centralGraph X).edgeSet] (hX : 2 ≤ Fintype.card X) (hne : centralGraph X ≠ ⊥) :
    ⌈(Fintype.card X : ℝ) / 2⌉₊ ≤ (centralGraph X).edgeFinset.card := by
  rw [← ncard_edgeSet_eq_card_edgeFinset]
  exact ceil_half_card_le_ncard_edgeSet_centralGraph X hX hne

/-- For every integer `n ≥ 2` and every universe `u`, there exists a bicentral metric space `Y`
of cardinality `n` whose central graph has exactly `⌈n / 2⌉` edges. -/
theorem exists_isBicentral_card_and_ncard_edgeSet_eq_ceil_half {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Y : Type u) (m : MetricSpace Y) (f : Fintype Y),
      @Fintype.card Y f = n ∧ @IsBicentral Y m ∧
      (@centralGraph Y m.toPseudoMetricSpace).edgeSet.ncard = ⌈(n : ℝ) / 2⌉₊ := by
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · subst hk
    let G := copiesGraph k (SimpleGraph.pathGraph 2)
    let Y := ULift.{u} (Fin k × Fin 2)
    let iso : G.comap Equiv.ulift ≃g G := SimpleGraph.Iso.comap Equiv.ulift G
    have hcardY : Fintype.card Y = 2 * k := by
      simp only [Y, Fintype.card_ulift, Fintype.card_prod, Fintype.card_fin]
      ring
    have hdeg : ∀ v : Y, 1 ≤ ((G.comap Equiv.ulift).neighborSet v).ncard := fun v ↦ by
      rw [ncard_neighborSet_congr iso v, ncard_neighborSet_copiesGraph]
      exact one_le_ncard_neighborSet_pathGraph_two (iso v).2
    obtain ⟨m, _, hcent, hbi⟩ :=
      exists_metricSpace_eq_diametricalGraph_eq_centralGraph_of_one_le_ncard_neighborSet
        (X := Y) (by omega) hdeg
    refine ⟨Y, m, inferInstance, hcardY, hbi, ?_⟩
    rw [← hcent, ncard_edgeSet_congr iso, ncard_edgeSet_copiesGraph, ncard_edgeSet_pathGraph_two,
      mul_one, ceil_half_nat_eq]
    omega
  · subst hk
    have hk1 : 1 ≤ k := by omega
    let G := SimpleGraph.pathGraph 3 ⊕g copiesGraph (k - 1) (SimpleGraph.pathGraph 2)
    let Y := ULift.{u} (Fin 3 ⊕ (Fin (k - 1) × Fin 2))
    let iso : G.comap Equiv.ulift ≃g G := SimpleGraph.Iso.comap Equiv.ulift G
    have hcardY : Fintype.card Y = 2 * k + 1 := by
      simp only [Y, Fintype.card_ulift, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      omega
    have hdeg : ∀ v : Y, 1 ≤ ((G.comap Equiv.ulift).neighborSet v).ncard := fun v ↦ by
      rw [ncard_neighborSet_congr iso v]
      refine (Set.ncard_pos (Set.toFinite _)).mpr ?_
      rcases iso v with a | ⟨i, c⟩
      · fin_cases a
        · exact ⟨.inl 1, (SimpleGraph.mem_neighborSet _ _ _).mpr
            (SimpleGraph.sum_adj_inl.mpr (by simp [SimpleGraph.pathGraph_adj]))⟩
        · exact ⟨.inl 0, (SimpleGraph.mem_neighborSet _ _ _).mpr
            (SimpleGraph.sum_adj_inl.mpr (by simp [SimpleGraph.pathGraph_adj]))⟩
        · exact ⟨.inl 1, (SimpleGraph.mem_neighborSet _ _ _).mpr
            (SimpleGraph.sum_adj_inl.mpr (by simp [SimpleGraph.pathGraph_adj]))⟩
      · fin_cases c
        · exact ⟨.inr (i, 1), (SimpleGraph.mem_neighborSet _ _ _).mpr
            (SimpleGraph.sum_adj_inr.mpr (copiesGraph_adj.mpr ⟨rfl,
              by simp [SimpleGraph.pathGraph_adj]⟩))⟩
        · exact ⟨.inr (i, 0), (SimpleGraph.mem_neighborSet _ _ _).mpr
            (SimpleGraph.sum_adj_inr.mpr (copiesGraph_adj.mpr ⟨rfl,
              by simp [SimpleGraph.pathGraph_adj]⟩))⟩
    obtain ⟨m, _, hcent, hbi⟩ :=
      exists_metricSpace_eq_diametricalGraph_eq_centralGraph_of_one_le_ncard_neighborSet
        (X := Y) (by omega) hdeg
    refine ⟨Y, m, inferInstance, hcardY, hbi, ?_⟩
    rw [← hcent, ncard_edgeSet_congr iso, ncard_edgeSet_sum, ncard_edgeSet_pathGraph_three,
      ncard_edgeSet_copiesGraph, ncard_edgeSet_pathGraph_two, ceil_half_nat_eq]
    omega

/-- For every integer `n ≥ 2` and every universe `u`, there exists a metric space `Y` of
cardinality `n` with a nonempty central graph having exactly `⌈n / 2⌉` edges. -/
theorem exists_metricSpace_card_and_ncard_edgeSet_eq_ceil_half {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Y : Type u) (m : MetricSpace Y) (f : Fintype Y),
      @Fintype.card Y f = n ∧ @centralGraph Y m.toPseudoMetricSpace ≠ ⊥ ∧
      (@centralGraph Y m.toPseudoMetricSpace).edgeSet.ncard = ⌈(n : ℝ) / 2⌉₊ := by
  obtain ⟨Y, m, f, hcard, hbi, hed⟩ :=
    exists_isBicentral_card_and_ncard_edgeSet_eq_ceil_half.{u} hn
  exact ⟨Y, m, f, hcard, @centralGraph_ne_bot_of_isBicentral Y m hbi, hed⟩

/-- Every bicentral finite metric space of order `n ≥ 2` has at least `⌈n / 2⌉` central-graph
edges. -/
theorem ceil_half_card_le_ncard_edgeSet_of_isBicentral (X : Type u) [MetricSpace X] [Fintype X]
    (hX : 2 ≤ Fintype.card X) (hbi : IsBicentral X) :
    ⌈(Fintype.card X : ℝ) / 2⌉₊ ≤ (centralGraph X).edgeSet.ncard :=
  ceil_half_card_le_ncard_edgeSet_centralGraph X hX (centralGraph_ne_bot_of_isBicentral hbi)

end LowerBoundAndRealization

/-! ### 2. Classification of Extremal Central Graphs and Odd-Order Discrepancy -/

section ExtremalClassification

private lemma forall_eq_one_of_one_le_sum_eq_card {V : Type*} [Fintype V] (f : V → ℕ)
    (hle : ∀ v : V, 1 ≤ f v) (hsum : ∑ v : V, f v = Fintype.card V) : ∀ v : V, f v = 1 := by
  classical
  intro v
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)
  have hrest : ∑ w ∈ Finset.univ.erase v, 1 ≤ ∑ w ∈ Finset.univ.erase v, f w :=
    Finset.sum_le_sum fun w _ ↦ hle w
  have hcard : ∑ _ ∈ Finset.univ.erase v, (1 : ℕ) = Fintype.card V - 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ]
  have hv := hle v
  omega

private lemma exists_unique_two_of_one_le_sum_eq_card_add_one {V : Type*} [Fintype V]
    (f : V → ℕ) (hle : ∀ v : V, 1 ≤ f v) (hsum : ∑ v : V, f v = Fintype.card V + 1) :
    ∃ w : V, f w = 2 ∧ ∀ v : V, v ≠ w → f v = 1 := by
  classical
  have hex : ∃ w : V, f w ≠ 1 := by
    by_contra hnone
    push Not at hnone
    have hconst : ∑ v : V, f v = ∑ _ : V, (1 : ℕ) := Finset.sum_congr rfl fun v _ ↦ hnone v
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hconst
    omega
  obtain ⟨w, hwne⟩ := hex
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ w)
  have hrest : ∑ v ∈ Finset.univ.erase w, 1 ≤ ∑ v ∈ Finset.univ.erase w, f v :=
    Finset.sum_le_sum fun v _ ↦ hle v
  have hcard : ∑ _ ∈ Finset.univ.erase w, (1 : ℕ) = Fintype.card V - 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ w),
      Finset.card_univ]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
  have hw_le : f w ≤ 2 := by
    have := hle w
    omega
  have hw2 : f w = 2 := by
    have := hle w
    omega
  have hsum_rest : ∑ v ∈ Finset.univ.erase w, f v = Fintype.card V - 1 := by omega
  refine ⟨w, hw2, fun v hvw ↦ ?_⟩
  have hv_mem : v ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ v⟩
  have h2 := Finset.add_sum_erase (Finset.univ.erase w) f hv_mem
  have hrest2 : ∑ u ∈ (Finset.univ.erase w).erase v, 1 ≤
      ∑ u ∈ (Finset.univ.erase w).erase v, f u :=
    Finset.sum_le_sum fun u _ ↦ hle u
  have hcard2 : ∑ _ ∈ (Finset.univ.erase w).erase v, (1 : ℕ) = Fintype.card V - 2 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hv_mem,
      Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
    omega
  have h2le : 2 ≤ Fintype.card V := by
    have hmem2 : ({w, v} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    rwa [Finset.card_pair hvw.symm] at hmem2
  have hv := hle v
  omega

private lemma one_regular_iso_copiesGraph_pathGraph_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hcard : Fintype.card V = 2 * k)
    (hreg : ∀ v : V, (G.neighborSet v).ncard = 1) :
    Nonempty (G ≃g copiesGraph k (SimpleGraph.pathGraph 2)) := by
  classical
  let mate : V → V := fun v ↦ Classical.choose (Set.ncard_eq_one.mp (hreg v))
  have hmate_set : ∀ v : V, G.neighborSet v = {mate v} := fun v ↦
    Classical.choose_spec (Set.ncard_eq_one.mp (hreg v))
  have hadj_iff : ∀ v w : V, G.Adj v w ↔ w = mate v := fun v w ↦ by
    rw [← SimpleGraph.mem_neighborSet, hmate_set v, Set.mem_singleton_iff]
  have hadj_mate : ∀ v : V, G.Adj v (mate v) := fun v ↦ (hadj_iff v (mate v)).mpr rfl
  have hmate_ne : ∀ v : V, mate v ≠ v := fun v ↦ (G.ne_of_adj (hadj_mate v)).symm
  have hmate_inv : ∀ v : V, mate (mate v) = v := fun v ↦
    ((hadj_iff (mate v) v).mp (hadj_mate v).symm).symm
  have hsum := two_mul_ncard_edgeSet_eq_sum_ncard_neighborSet G
  simp_rw [hreg, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_one] at hsum
  have hecard : Fintype.card G.edgeSet = k := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    omega
  let ei : Fin k ≃ G.edgeSet := (Fintype.equivFinOfCardEq hecard).symm
  have hex : ∀ i : Fin k, ∃ u : V, (ei i).1 = s(u, mate u) := fun i ↦ by
    have hmem : (ei i).1 ∈ G.edgeSet := (ei i).2
    obtain ⟨u, v, huv⟩ : ∃ u v : V, (ei i).1 = s(u, v) :=
      Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) (ei i).1
    rw [huv, SimpleGraph.mem_edgeSet] at hmem
    exact ⟨u, by rw [huv, (hadj_iff u v).mp hmem]⟩
  let a : Fin k → V := fun i ↦ Classical.choose (hex i)
  have ha : ∀ i : Fin k, (ei i).1 = s(a i, mate (a i)) := fun i ↦ Classical.choose_spec (hex i)
  let φ : Fin k × Fin 2 → V := fun p ↦ if p.2 = 0 then a p.1 else mate (a p.1)
  have hφ0 : ∀ i : Fin k, φ (i, 0) = a i := fun _ ↦ rfl
  have hφ1 : ∀ i : Fin k, φ (i, 1) = mate (a i) := fun _ ↦ rfl
  have hsym : ∀ i : Fin k, ∀ c : Fin 2, s(φ (i, c), mate (φ (i, c))) = (ei i).1 := by
    intro i c
    fin_cases c
    · change s(φ (i, 0), mate (φ (i, 0))) = (ei i).1
      rw [hφ0]
      exact (ha i).symm
    · change s(φ (i, 1), mate (φ (i, 1))) = (ei i).1
      rw [hφ1, hmate_inv, Sym2.eq_swap]
      exact (ha i).symm
  have hφ_inj : Function.Injective φ := by
    rintro ⟨i, c⟩ ⟨j, d⟩ hcd
    have hpair : (ei i).1 = (ei j).1 := by
      rw [← hsym i c, ← hsym j d, hcd]
    have hij : i = j := ei.injective (Subtype.ext hpair)
    subst hij
    fin_cases c <;> fin_cases d
    · rfl
    · exfalso
      change φ (i, 0) = φ (i, 1) at hcd
      rw [hφ0, hφ1] at hcd
      exact hmate_ne (a i) hcd.symm
    · exfalso
      change φ (i, 1) = φ (i, 0) at hcd
      rw [hφ0, hφ1] at hcd
      exact hmate_ne (a i) hcd
    · rfl
  have hcardProd : Fintype.card (Fin k × Fin 2) = Fintype.card V := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hcard]
    ring
  let eV : Fin k × Fin 2 ≃ V :=
    Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcardProd⟩)
  refine ⟨RelIso.symm
    { toEquiv := eV
      map_rel_iff' := by
        rintro ⟨i, c⟩ ⟨j, d⟩
        change G.Adj (φ (i, c)) (φ (j, d)) ↔
          (copiesGraph k (SimpleGraph.pathGraph 2)).Adj (i, c) (j, d)
        constructor
        · intro hadj
          have hdm : φ (j, d) = mate (φ (i, c)) := (hadj_iff _ _).mp hadj
          have hpair : (ei i).1 = (ei j).1 := by
            rw [← hsym i c, ← hsym j d, hdm, hmate_inv, Sym2.eq_swap]
          have hij : i = j := ei.injective (Subtype.ext hpair)
          subst hij
          have hne : c ≠ d := fun heq ↦ by
            subst heq
            exact G.irrefl hadj
          refine copiesGraph_adj.mpr ⟨rfl, ?_⟩
          fin_cases c <;> fin_cases d
          · exact False.elim (hne rfl)
          · simp [SimpleGraph.pathGraph_adj]
          · simp [SimpleGraph.pathGraph_adj]
          · exact False.elim (hne rfl)
        · intro hadj
          obtain ⟨hij, hpath⟩ := copiesGraph_adj.mp hadj
          dsimp only at hij
          subst hij
          fin_cases c <;> fin_cases d
          · simp at hpath
          · change G.Adj (φ (i, 0)) (φ (i, 1))
            rw [hφ0, hφ1]
            exact hadj_mate (a i)
          · change G.Adj (φ (i, 1)) (φ (i, 0))
            rw [hφ0, hφ1]
            exact (hadj_mate (a i)).symm
          · simp at hpath }⟩

private lemma centralGraph_ne_bot_of_ncard_edgeSet_pos {X : Type*} [MetricSpace X]
    (h : 0 < (centralGraph X).edgeSet.ncard) : centralGraph X ≠ ⊥ := by
  intro hbot
  have he : (centralGraph X).edgeSet = ∅ := by rw [hbot, SimpleGraph.edgeSet_bot]
  rw [he, Set.ncard_empty] at h
  exact lt_irrefl 0 h

/-- For a finite metric space of even order `n = 2 * k ≥ 2`, the central graph has `k` edges if
and only if it is isomorphic to the disjoint union of `k` copies of `P₂`. -/
theorem ncard_edgeSet_centralGraph_eq_iff_iso_copiesGraph_pathGraph_two (X : Type u)
    [MetricSpace X] [Fintype X] {k : ℕ} (hn : 2 ≤ Fintype.card X)
    (heven : Fintype.card X = 2 * k) :
    (centralGraph X).edgeSet.ncard = k ↔
      Nonempty (centralGraph X ≃g copiesGraph k (SimpleGraph.pathGraph 2)) := by
  constructor
  · intro hed
    have hk : 1 ≤ k := by omega
    have hne : centralGraph X ≠ ⊥ :=
      centralGraph_ne_bot_of_ncard_edgeSet_pos (by omega)
    have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    have hle : ∀ v : X, 1 ≤ ((centralGraph X).neighborSet v).ncard :=
      one_le_ncard_neighborSet_centralGraph_of_ne_bot X hne
    have hsum := two_mul_ncard_edgeSet_eq_sum_ncard_neighborSet (centralGraph X)
    have hsum' : ∑ v : X, ((centralGraph X).neighborSet v).ncard = Fintype.card X := by omega
    exact one_regular_iso_copiesGraph_pathGraph_two (centralGraph X) k heven
      (forall_eq_one_of_one_le_sum_eq_card _ hle hsum')
  · rintro ⟨e⟩
    rw [ncard_edgeSet_congr e, ncard_edgeSet_copiesGraph, ncard_edgeSet_pathGraph_two, mul_one]

/-- Universal obstruction for the printed odd-order branch: no metric space of cardinality
`2 * k + 1` can have a central graph isomorphic to `P₃ ⊕g k P₂`, since the latter has `2 * k + 3`
vertices. -/
theorem isEmpty_centralGraph_iso_pathGraph_three_sum_copiesGraph_self (X : Type u)
    [MetricSpace X] [Fintype X] {k : ℕ} (hodd : Fintype.card X = 2 * k + 1) :
    ¬ Nonempty
      (centralGraph X ≃g SimpleGraph.pathGraph 3 ⊕g copiesGraph k (SimpleGraph.pathGraph 2)) := by
  rintro ⟨e⟩
  have hcard := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcard
  omega

/-- Concrete three-point metric space on `Fin 3` with Euclidean distance `|(i : ℝ) - (j : ℝ)|`,
isometric to `{0, 1, 2} ⊆ ℝ`. -/
@[ext]
structure CollinearThreeSpace where
  /-- Underlying point in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

/-- Canonical bijection between `CollinearThreeSpace` and `Fin 3`. -/
def collinearThreeSpaceEquiv : CollinearThreeSpace ≃ Fin 3 where
  toFun := CollinearThreeSpace.val
  invFun := CollinearThreeSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `collinearThreeSpaceEquiv`. -/
@[simp]
lemma collinearThreeSpaceEquiv_apply (x : CollinearThreeSpace) :
    collinearThreeSpaceEquiv x = x.val := rfl

/-- Evaluation of `collinearThreeSpaceEquiv.symm`. -/
@[simp]
lemma collinearThreeSpaceEquiv_symm_apply (i : Fin 3) :
    collinearThreeSpaceEquiv.symm i = ⟨i⟩ := rfl

/-- `Fintype` instance on `CollinearThreeSpace`. -/
instance instFintypeCollinearThreeSpace : Fintype CollinearThreeSpace :=
  Fintype.ofEquiv (Fin 3) collinearThreeSpaceEquiv.symm

/-- `Nonempty` instance on `CollinearThreeSpace`. -/
instance instNonemptyCollinearThreeSpace : Nonempty CollinearThreeSpace := ⟨⟨0⟩⟩

/-- Canonical embedding of `CollinearThreeSpace` into `ℝ`. -/
def collinearThreeSpaceToReal (x : CollinearThreeSpace) : ℝ :=
  (x.val : ℕ)

/-- Injectivity of `collinearThreeSpaceToReal`. -/
lemma collinearThreeSpaceToReal_injective :
    Function.Injective collinearThreeSpaceToReal := by
  intro x y h
  apply CollinearThreeSpace.ext
  apply Fin.ext
  exact Nat.cast_injective h

/-- Metric space structure on `CollinearThreeSpace` induced from `ℝ`. -/
@[instance_reducible]
instance instMetricSpaceCollinearThreeSpace : MetricSpace CollinearThreeSpace :=
  MetricSpace.induced collinearThreeSpaceToReal collinearThreeSpaceToReal_injective inferInstance

/-- Isometric bijection between `CollinearThreeSpace` and `{0, 1, 2} ⊆ ℝ`. -/
noncomputable def collinearThreeSpaceIsometryEquiv :
    CollinearThreeSpace ≃ᵢ ({0, 1, 2} : Set ℝ) where
  toFun x := ⟨collinearThreeSpaceToReal x, by
    rcases x with ⟨i⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl <;> simp [collinearThreeSpaceToReal]⟩
  invFun y := by
    classical
    exact if y.1 = 0 then ⟨0⟩ else if y.1 = 1 then ⟨1⟩ else ⟨2⟩
  left_inv x := by
    classical
    rcases x with ⟨i⟩
    fin_cases i <;> simp [collinearThreeSpaceToReal]
  right_inv y := by
    classical
    rcases y with ⟨r, hr⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · simp [collinearThreeSpaceToReal]
    · simp [collinearThreeSpaceToReal]
    · norm_num [collinearThreeSpaceToReal]
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

/-- `CollinearThreeSpace` has cardinality `3`. -/
theorem card_collinearThreeSpace : Fintype.card CollinearThreeSpace = 3 := by
  rw [Fintype.card_congr collinearThreeSpaceEquiv, Fintype.card_fin]

/-- Counterexample on `{0, 1, 2} ⊆ ℝ` (`n = 3 = 2 * 1 + 1`) to the literal odd-order statement
claiming `CG_X ≃g P₃ ⊕g 1 P₂`: the central graph of `{0, 1, 2}` has `1 + 1 = 2` edges, yet
cannot be isomorphic to `P₃ ⊕g 1 P₂`. -/
theorem not_iso_pathGraph_three_sum_copiesGraph_one_threePointReal :
    Nat.card ({0, 1, 2} : Set ℝ) = 2 * 1 + 1 ∧
      2 ≤ Nat.card ({0, 1, 2} : Set ℝ) ∧
      (centralGraph ({0, 1, 2} : Set ℝ)).edgeSet.ncard = 1 + 1 ∧
      ¬ Nonempty (centralGraph ({0, 1, 2} : Set ℝ) ≃g
        SimpleGraph.pathGraph 3 ⊕g copiesGraph 1 (SimpleGraph.pathGraph 2)) := by
  have hcard : Nat.card ({0, 1, 2} : Set ℝ) = 3 := card_threePointReal
  obtain ⟨e⟩ := centralGraph_threePointReal_iso_pathGraph
  have hed : (centralGraph ({0, 1, 2} : Set ℝ)).edgeSet.ncard = 2 := by
    rw [ncard_edgeSet_congr e, ncard_edgeSet_pathGraph_three]
  refine ⟨by omega, by omega, by omega, ?_⟩
  rintro ⟨f⟩
  have hcong := Nat.card_congr f.toEquiv
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hcong
  omega

/-- Concrete `Fintype` counterexample on `CollinearThreeSpace` (`n = 3 = 2 * 1 + 1`) to the
literal odd-order statement claiming `CG_X ≃g P₃ ⊕g 1 P₂`. -/
theorem not_iso_pathGraph_three_sum_copiesGraph_one_collinearThreeSpace :
    Fintype.card CollinearThreeSpace = 2 * 1 + 1 ∧
      2 ≤ Fintype.card CollinearThreeSpace ∧
      (centralGraph CollinearThreeSpace).edgeSet.ncard = 1 + 1 ∧
      ¬ Nonempty (centralGraph CollinearThreeSpace ≃g
        SimpleGraph.pathGraph 3 ⊕g copiesGraph 1 (SimpleGraph.pathGraph 2)) := by
  have hcard : Fintype.card CollinearThreeSpace = 3 := card_collinearThreeSpace
  obtain ⟨e⟩ := centralGraph_threePointReal_iso_pathGraph
  let eIso := (centralGraphIsoOfIsometryEquiv collinearThreeSpaceIsometryEquiv).trans e
  have hed : (centralGraph CollinearThreeSpace).edgeSet.ncard = 2 := by
    rw [ncard_edgeSet_congr eIso, ncard_edgeSet_pathGraph_three]
  exact ⟨by omega, by omega, by omega,
    isEmpty_centralGraph_iso_pathGraph_three_sum_copiesGraph_self
      CollinearThreeSpace hcard⟩

/-- Sharp characterization for the odd-order branch: for any finite metric space `X` of odd
cardinality `2 * k + 1 ≥ 2`, `(centralGraph X).edgeSet.ncard = k + 1` if and only if
`centralGraph X` is isomorphic to `P₃ ⊕g (k - 1) P₂`. -/
theorem ncard_edgeSet_centralGraph_eq_iff_iso_pathGraph_three_sum_copiesGraph (X : Type u)
    [MetricSpace X] [Fintype X] {k : ℕ} (hn : 2 ≤ Fintype.card X)
    (hodd : Fintype.card X = 2 * k + 1) :
    (centralGraph X).edgeSet.ncard = k + 1 ↔
      Nonempty (centralGraph X ≃g
        SimpleGraph.pathGraph 3 ⊕g copiesGraph (k - 1) (SimpleGraph.pathGraph 2)) := by
  have hk1 : 1 ≤ k := by omega
  constructor
  · intro hed
    classical
    let G := centralGraph X
    have hne : G ≠ ⊥ := centralGraph_ne_bot_of_ncard_edgeSet_pos (by omega)
    have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    have hle : ∀ v : X, 1 ≤ (G.neighborSet v).ncard :=
      one_le_ncard_neighborSet_centralGraph_of_ne_bot X hne
    have hsum := two_mul_ncard_edgeSet_eq_sum_ncard_neighborSet G
    have hsum' : ∑ v : X, (G.neighborSet v).ncard = Fintype.card X + 1 := by
      change 2 * (centralGraph X).edgeSet.ncard = ∑ v : X, (G.neighborSet v).ncard at hsum
      omega
    obtain ⟨w, hw2, hother⟩ :=
      exists_unique_two_of_one_le_sum_eq_card_add_one _ hle hsum'
    obtain ⟨u₁, u₂, hu12, hNw⟩ := Set.ncard_eq_two.mp hw2
    have hu1_adj : G.Adj w u₁ := (SimpleGraph.mem_neighborSet G w u₁).mp (hNw ▸ Set.mem_insert u₁ _)
    have hu2_adj : G.Adj w u₂ :=
      (SimpleGraph.mem_neighborSet G w u₂).mp (hNw ▸ Set.mem_insert_of_mem u₁ rfl)
    have hu1w : u₁ ≠ w := (G.ne_of_adj hu1_adj).symm
    have hu2w : u₂ ≠ w := (G.ne_of_adj hu2_adj).symm
    have hNu1_card : (G.neighborSet u₁).ncard = 1 := hother u₁ hu1w
    have hNu2_card : (G.neighborSet u₂).ncard = 1 := hother u₂ hu2w
    have hNu1 : G.neighborSet u₁ = {w} := by
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hNu1_card
      have hw_mem : w ∈ G.neighborSet u₁ := (SimpleGraph.mem_neighborSet G u₁ w).mpr hu1_adj.symm
      rw [hz, Set.mem_singleton_iff] at hw_mem
      subst hw_mem
      exact hz
    have hNu2 : G.neighborSet u₂ = {w} := by
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hNu2_card
      have hw_mem : w ∈ G.neighborSet u₂ := (SimpleGraph.mem_neighborSet G u₂ w).mpr hu2_adj.symm
      rw [hz, Set.mem_singleton_iff] at hw_mem
      subst hw_mem
      exact hz
    have hnot_u1u2 : ¬ G.Adj u₁ u₂ := by
      intro hadj
      have hu2_mem : u₂ ∈ G.neighborSet u₁ := (SimpleGraph.mem_neighborSet G u₁ u₂).mpr hadj
      rw [hNu1, Set.mem_singleton_iff] at hu2_mem
      exact hu2w hu2_mem
    let S : Set X := {x : X | x ≠ u₁ ∧ x ≠ w ∧ x ≠ u₂}
    have hS_no_edge : ∀ x ∈ S, ¬ G.Adj x u₁ ∧ ¬ G.Adj x w ∧ ¬ G.Adj x u₂ := by
      rintro x ⟨hx1, hxw, hx2⟩
      refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_, fun hadj ↦ ?_⟩
      · have hx_mem : x ∈ G.neighborSet u₁ := (SimpleGraph.mem_neighborSet G u₁ x).mpr hadj.symm
        rw [hNu1, Set.mem_singleton_iff] at hx_mem
        exact hxw hx_mem
      · have hx_mem : x ∈ G.neighborSet w := (SimpleGraph.mem_neighborSet G w x).mpr hadj.symm
        rw [hNw, Set.mem_insert_iff, Set.mem_singleton_iff] at hx_mem
        rcases hx_mem with rfl | rfl
        · exact hx1 rfl
        · exact hx2 rfl
      · have hx_mem : x ∈ G.neighborSet u₂ := (SimpleGraph.mem_neighborSet G u₂ x).mpr hadj.symm
        rw [hNu2, Set.mem_singleton_iff] at hx_mem
        exact hxw hx_mem
    have hSc : Sᶜ = ({u₁, w, u₂} : Set X) := by
      ext x
      simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_not,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hSc_card : Sᶜ.ncard = 3 := by
      rw [hSc]
      have hw_not : w ∉ ({u₂} : Set X) := fun h ↦ hu2w h.symm
      have hu1_not : u₁ ∉ ({w, u₂} : Set X) := fun h ↦ by
        rcases h with rfl | rfl
        · exact hu1w rfl
        · exact hu12 rfl
      rw [Set.ncard_insert_of_notMem hu1_not, Set.ncard_insert_of_notMem hw_not,
        Set.ncard_singleton]
    have hS_card : Fintype.card S = 2 * (k - 1) := by
      have hsum_compl := Set.ncard_add_ncard_compl S
      rw [hSc_card, Nat.card_eq_fintype_card, hodd] at hsum_compl
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      omega
    let H : SimpleGraph S := G.induce S
    have hH_reg : ∀ x : S, (H.neighborSet x).ncard = 1 := fun x ↦ by
      have himg : Subtype.val '' H.neighborSet x = G.neighborSet x.1 := by
        ext y
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet,
          Subtype.exists, exists_and_right, exists_eq_right]
        constructor
        · rintro ⟨_, hadj⟩
          exact hadj
        · intro hadj
          have hyS : y ∈ S := by
            refine ⟨fun hy1 ↦ ?_, fun hyw ↦ ?_, fun hy2 ↦ ?_⟩
            · subst hy1; exact (hS_no_edge x.1 x.2).1 hadj
            · subst hyw; exact (hS_no_edge x.1 x.2).2.1 hadj
            · subst hy2; exact (hS_no_edge x.1 x.2).2.2 hadj
          exact ⟨hyS, hadj⟩
      rw [← Set.ncard_image_of_injective (H.neighborSet x) Subtype.val_injective, himg]
      exact hother x.1 x.2.2.1
    obtain ⟨eH⟩ := one_regular_iso_copiesGraph_pathGraph_two H (k - 1) hS_card hH_reg
    let ψ : Fin 3 ⊕ S → X
      | .inl 0 => u₁
      | .inl 1 => w
      | .inl 2 => u₂
      | .inr x => x.1
    let ψInv : X → Fin 3 ⊕ S := fun x ↦
      if hx1 : x = u₁ then .inl 0
      else if hxw : x = w then .inl 1
      else if hx2 : x = u₂ then .inl 2
      else .inr ⟨x, hx1, hxw, hx2⟩
    have hleft : Function.LeftInverse ψInv ψ := by
      rintro (i | ⟨x, hx1, hxw, hx2⟩)
      · fin_cases i
        · simp [ψ, ψInv]
        · simp [ψ, ψInv, hu1w.symm]
        · simp [ψ, ψInv, hu12.symm, hu2w]
      · simp [ψ, ψInv, hx1, hxw, hx2]
    have hright : Function.RightInverse ψInv ψ := fun x ↦ by
      dsimp only [ψInv]
      split_ifs <;> simp_all [ψ]
    have hnot_u2u1 : ¬ G.Adj u₂ u₁ := fun h ↦ hnot_u1u2 h.symm
    let eAll : SimpleGraph.pathGraph 3 ⊕g H ≃g G :=
      { toEquiv := ⟨ψ, ψInv, hleft, hright⟩
        map_rel_iff' := by
          rintro (i | x) (j | y)
          · fin_cases i <;> fin_cases j <;>
              simp [ψ, SimpleGraph.pathGraph_adj, hu1_adj, hu1_adj.symm,
                hu2_adj, hu2_adj.symm, hnot_u1u2, hnot_u2u1]
          · constructor
            · intro hadj
              exfalso
              fin_cases i
              · exact (hS_no_edge y.1 y.2).1 hadj.symm
              · exact (hS_no_edge y.1 y.2).2.1 hadj.symm
              · exact (hS_no_edge y.1 y.2).2.2 hadj.symm
            · intro hadj
              simp at hadj
          · constructor
            · intro hadj
              exfalso
              fin_cases j
              · exact (hS_no_edge x.1 x.2).1 hadj
              · exact (hS_no_edge x.1 x.2).2.1 hadj
              · exact (hS_no_edge x.1 x.2).2.2 hadj
            · intro hadj
              simp at hadj
          · exact Iff.rfl }
    exact ⟨eAll.symm.trans (SimpleGraph.Iso.sumCongr (SimpleGraph.Iso.refl) eH)⟩
  · rintro ⟨e⟩
    rw [ncard_edgeSet_congr e, ncard_edgeSet_sum, ncard_edgeSet_pathGraph_three,
      ncard_edgeSet_copiesGraph, ncard_edgeSet_pathGraph_two]
    omega

end ExtremalClassification

/-! ### 3. Finite Ultrametric Size Lower Bound and Star Characterization -/

section UltrametricStar

/-- In every nonempty finite ultrametric space `X`, the central graph has at least
`Fintype.card X - 1` edges. -/
theorem card_sub_one_le_ncard_edgeSet_centralGraph_ultrametric (X : Type u) [MetricSpace X]
    [IsUltrametricDist X] [Fintype X] [Nonempty X] :
    Fintype.card X - 1 ≤ (centralGraph X).edgeSet.ncard := by
  by_cases hcard : Fintype.card X ≤ 1
  · have : Fintype.card X = 1 := by have := Fintype.card_pos (α := X); omega
    omega
  · have htwo : 2 ≤ Fintype.card X := by omega
    have hle : diametricalGraph X ≤ centralGraph X :=
      diametricalGraph_le_centralGraph_of_two_le_card X htwo
    have hconn : (diametricalGraph X).Connected :=
      connected_diametricalGraph_of_two_le_card X htwo
    obtain ⟨T, hTD, hTtree⟩ := exists_spanning_tree_of_connected hconn
    have hTC : T ≤ centralGraph X := hTD.trans hle
    have hTcard := hTtree.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card] at hTcard
    have hsub : T.edgeSet.ncard ≤ (centralGraph X).edgeSet.ncard :=
      Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hTC) (Set.toFinite _)
    omega

/-- In a nonempty finite ultrametric space `X`, `(centralGraph X).edgeSet.ncard =
Fintype.card X - 1` if and only if `centralGraph X` is a star graph. -/
theorem ncard_edgeSet_centralGraph_eq_card_sub_one_iff_isStar (X : Type u) [MetricSpace X]
    [IsUltrametricDist X] [Fintype X] [Nonempty X] :
    (centralGraph X).edgeSet.ncard = Fintype.card X - 1 ↔ (centralGraph X).IsStar := by
  constructor
  · intro hed
    by_cases hcard : Fintype.card X ≤ 1
    · have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp hcard
      obtain ⟨c⟩ := ‹Nonempty X›
      rw [isStar_iff_exists_eq_starGraph]
      refine ⟨c, ?_⟩
      ext u v
      simp [Subsingleton.elim u v]
    · have htwo : 2 ≤ Fintype.card X := by omega
      have hnt : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hle : diametricalGraph X ≤ centralGraph X :=
        diametricalGraph_le_centralGraph_of_two_le_card X htwo
      have hconnD : (diametricalGraph X).Connected :=
        connected_diametricalGraph_of_two_le_card X htwo
      obtain ⟨T, hTD, hTtree⟩ := exists_spanning_tree_of_connected hconnD
      have hTcard := hTtree.ncard_edgeSet_add_one
      rw [Nat.card_eq_fintype_card] at hTcard
      have hD_ge : Fintype.card X - 1 ≤ (diametricalGraph X).edgeSet.ncard := by
        have hsub : T.edgeSet.ncard ≤ (diametricalGraph X).edgeSet.ncard :=
          Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hTD) (Set.toFinite _)
        omega
      have hDC_edges : (diametricalGraph X).edgeSet = (centralGraph X).edgeSet :=
        Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono hle) (by omega) (Set.toFinite _)
      have hDC : diametricalGraph X = centralGraph X := SimpleGraph.edgeSet_inj.mp hDC_edges
      have hD_deg_ge : ∀ v : X, 1 ≤ ((diametricalGraph X).neighborSet v).ncard := fun v ↦ by
        refine (Set.ncard_pos (Set.toFinite _)).mpr ?_
        rw [SimpleGraph.neighborSet_nonempty]
        exact hconnD.preconnected.not_isIsolated v
      have hsumD := two_mul_ncard_edgeSet_eq_sum_ncard_neighborSet (diametricalGraph X)
      have hsum_lt : ∑ v : X, ((diametricalGraph X).neighborSet v).ncard < 2 * Fintype.card X := by
        rw [← hsumD, hDC, hed]
        omega
      have hex_lt : ∃ x₁ : X, ((diametricalGraph X).neighborSet x₁).ncard < 2 := by
        by_contra hnone
        push Not at hnone
        have h2 : ∑ _ : X, (2 : ℕ) ≤ ∑ v : X, ((diametricalGraph X).neighborSet v).ncard :=
          Finset.sum_le_sum fun v _ ↦ hnone v
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
        omega
      obtain ⟨x₁, hx1_lt⟩ := hex_lt
      have hx1_deg : ((diametricalGraph X).neighborSet x₁).ncard = 1 := by
        have := hD_deg_ge x₁
        omega
      obtain ⟨k, hk⟩ := exists_isCompleteKPartite_diametricalGraph_of_two_le_card X htwo
      obtain ⟨hk2, P, _, hPdisj, hPuniv, hPadj⟩ := isCompleteKPartite_iff.mp hk
      have hx1_univ : x₁ ∈ ⋃ i, P i := by rw [hPuniv]; trivial
      obtain ⟨i₁, hx1_mem⟩ := Set.mem_iUnion.mp hx1_univ
      have hNx1 : (diametricalGraph X).neighborSet x₁ = (P i₁)ᶜ := by
        ext y
        rw [SimpleGraph.mem_neighborSet, hPadj, Set.mem_compl_iff]
        constructor
        · rintro ⟨i, j, hij, hxi, hyj⟩ hyi1
          have hii1 : i = i₁ := by
            by_contra hne
            exact Set.disjoint_left.mp (hPdisj hne) hxi hx1_mem
          have hji1 : j = i₁ := by
            by_contra hne
            exact Set.disjoint_left.mp (hPdisj hne) hyj hyi1
          exact hij (hii1.trans hji1.symm)
        · intro hynot
          have hy_univ : y ∈ ⋃ j, P j := by rw [hPuniv]; trivial
          obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy_univ
          have hji1 : j ≠ i₁ := fun heq ↦ hynot (heq ▸ hyj)
          exact ⟨i₁, j, hji1.symm, hx1_mem, hyj⟩
      have hPic_card : ((P i₁)ᶜ).ncard = 1 := by rw [← hNx1, hx1_deg]
      obtain ⟨c, hc_eq⟩ := Set.ncard_eq_one.mp hPic_card
      have hPi1 : P i₁ = ({c} : Set X)ᶜ := by
        rw [← compl_compl (P i₁), hc_eq]
      have hc_univ : c ∈ ⋃ i, P i := by rw [hPuniv]; trivial
      obtain ⟨ic, hcmem⟩ := Set.mem_iUnion.mp hc_univ
      have hic : ic ≠ i₁ := fun heq ↦ by
        rw [heq, hPi1, Set.mem_compl_iff, Set.mem_singleton_iff] at hcmem
        exact hcmem rfl
      rw [← hDC, isStar_iff_exists_center_all_adj_no_noncenter_adj]
      refine ⟨c, fun v hv ↦ ?_, fun u w hu hw hadj ↦ ?_⟩
      · have hv_mem : v ∈ P i₁ := by
          rw [hPi1, Set.mem_compl_iff, Set.mem_singleton_iff]
          exact hv
        exact (hPadj c v).mpr ⟨ic, i₁, hic, hcmem, hv_mem⟩
      · have hu_mem : u ∈ P i₁ := by
          rw [hPi1, Set.mem_compl_iff, Set.mem_singleton_iff]
          exact hu
        have hw_mem : w ∈ P i₁ := by
          rw [hPi1, Set.mem_compl_iff, Set.mem_singleton_iff]
          exact hw
        obtain ⟨i, j, hij, hui, hwj⟩ := (hPadj u w).mp hadj
        have hii1 : i = i₁ := by
          by_contra hne
          exact Set.disjoint_left.mp (hPdisj hne) hui hu_mem
        have hji1 : j = i₁ := by
          by_contra hne
          exact Set.disjoint_left.mp (hPdisj hne) hwj hw_mem
        exact hij (hii1.trans hji1.symm)
  · exact ncard_edgeSet_of_isStar

/-- Combined characterization for finite ultrametric spaces: `Fintype.card X - 1 ≤
(centralGraph X).edgeSet.ncard`, with equality if and only if `centralGraph X` is a star graph. -/
theorem ultrametric_centralGraph_size_ge_and_eq_iff_isStar (X : Type u) [MetricSpace X]
    [IsUltrametricDist X] [Fintype X] [Nonempty X] :
    Fintype.card X - 1 ≤ (centralGraph X).edgeSet.ncard ∧
      ((centralGraph X).edgeSet.ncard = Fintype.card X - 1 ↔ (centralGraph X).IsStar) :=
  ⟨card_sub_one_le_ncard_edgeSet_centralGraph_ultrametric X,
    ncard_edgeSet_centralGraph_eq_card_sub_one_iff_isStar X⟩

end UltrametricStar

/-! ### 4. Concrete Intended-Domain Witnesses (`n = 4, 5`) -/

section ConcreteWitnesses

/-- Constructs a discrete `MetricSpace` from a symmetric zero-diagonal function `d` taking values
in `[1, 2]` off the diagonal. -/
@[instance_reducible]
noncomputable def boundedMetricSpace {V : Type*} (d : V → V → ℝ)
    (hself : ∀ x, d x x = 0) (hcomm : ∀ x y, d x y = d y x)
    (hbounds : ∀ x y, x ≠ y → 1 ≤ d x y ∧ d x y ≤ 2) : MetricSpace V :=
  @MetricSpace.ofDistTopology V ⊥ d hself hcomm
    (fun x y z ↦ by
      have hnonneg : ∀ a b, 0 ≤ d a b := fun a b ↦ by
        by_cases hab : a = b
        · subst hab; rw [hself]
        · linarith [(hbounds a b hab).1]
      by_cases hxz : x = z
      · subst hxz; rw [hself]; linarith [hnonneg x y, hnonneg y x]
      · by_cases hxy : x = y
        · subst hxy; rw [hself, zero_add]
        · by_cases hyz : y = z
          · subst hyz; rw [hself, add_zero]
          · linarith [(hbounds x z hxz).2, (hbounds x y hxy).1, (hbounds y z hyz).1])
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ by
      by_cases hxy : x = y
      · rwa [← hxy]
      · linarith [(hbounds x y hxy).1]⟩, fun _ ↦ trivial⟩)
    (fun x y h ↦ by
      by_contra hne
      linarith [(hbounds x y hne).1])

/-- Pairwise distance matrix for `StarUltrametricFin4`. -/
def starUltrametricFin4Dist (i j : Fin 4) : ℝ :=
  if i = j then 0 else if i = 0 ∨ j = 0 then 2 else 1

/-- Definitional expansion of `starUltrametricFin4Dist`. -/
lemma starUltrametricFin4Dist_def (i j : Fin 4) :
    starUltrametricFin4Dist i j =
      if i = j then 0 else if i = 0 ∨ j = 0 then 2 else 1 := rfl

/-- Self-distance vanishes for `starUltrametricFin4Dist`. -/
lemma starUltrametricFin4Dist_self (i : Fin 4) : starUltrametricFin4Dist i i = 0 :=
  ite_eq_left rfl

/-- Symmetry of `starUltrametricFin4Dist`. -/
lemma starUltrametricFin4Dist_comm (i j : Fin 4) :
    starUltrametricFin4Dist i j = starUltrametricFin4Dist j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [starUltrametricFin4Dist, ite_eq_right hij, ite_eq_right (Ne.symm hij), or_comm]

/-- Off-diagonal values of `starUltrametricFin4Dist` lie in `[1, 2]`. -/
lemma starUltrametricFin4Dist_bounds {i j : Fin 4} (hij : i ≠ j) :
    1 ≤ starUltrametricFin4Dist i j ∧ starUltrametricFin4Dist i j ≤ 2 := by
  simp only [starUltrametricFin4Dist, ite_eq_right hij]
  split_ifs <;> norm_num

/-- Four-point ultrametric space with vertex `0` at distance `2` from `{1, 2, 3}` and pairwise
distance `1` among `{1, 2, 3}`. -/
@[ext]
structure StarUltrametricFin4 where
  /-- Underlying point in `Fin 4`. -/
  val : Fin 4
  deriving DecidableEq

/-- Canonical bijection between `StarUltrametricFin4` and `Fin 4`. -/
def starUltrametricFin4Equiv : StarUltrametricFin4 ≃ Fin 4 where
  toFun := StarUltrametricFin4.val
  invFun := StarUltrametricFin4.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `starUltrametricFin4Equiv`. -/
@[simp]
lemma starUltrametricFin4Equiv_apply (x : StarUltrametricFin4) :
    starUltrametricFin4Equiv x = x.val := rfl

/-- Evaluation of `starUltrametricFin4Equiv.symm`. -/
@[simp]
lemma starUltrametricFin4Equiv_symm_apply (i : Fin 4) :
    starUltrametricFin4Equiv.symm i = ⟨i⟩ := rfl

/-- `Fintype` instance on `StarUltrametricFin4`. -/
instance instFintypeStarUltrametricFin4 : Fintype StarUltrametricFin4 :=
  Fintype.ofEquiv (Fin 4) starUltrametricFin4Equiv.symm

/-- `Nonempty` instance on `StarUltrametricFin4`. -/
instance instNonemptyStarUltrametricFin4 : Nonempty StarUltrametricFin4 := ⟨⟨0⟩⟩

/-- Metric space structure on `StarUltrametricFin4`. -/
@[instance_reducible]
noncomputable instance instMetricSpaceStarUltrametricFin4 : MetricSpace StarUltrametricFin4 :=
  boundedMetricSpace
    (fun x y ↦ starUltrametricFin4Dist x.val y.val)
    (fun x ↦ starUltrametricFin4Dist_self x.val)
    (fun x y ↦ starUltrametricFin4Dist_comm x.val y.val)
    (fun _ _ h ↦ starUltrametricFin4Dist_bounds (fun heq ↦ h (StarUltrametricFin4.ext heq)))

/-- Distance formula on `StarUltrametricFin4`. -/
lemma starUltrametricFin4_dist_def (x y : StarUltrametricFin4) :
    dist x y = starUltrametricFin4Dist x.val y.val := rfl

/-- `StarUltrametricFin4` satisfies the ultrametric inequality. -/
instance instIsUltrametricDistStarUltrametricFin4 : IsUltrametricDist StarUltrametricFin4 where
  dist_triangle_max x y z := by
    change starUltrametricFin4Dist x.val z.val ≤
      max (starUltrametricFin4Dist x.val y.val) (starUltrametricFin4Dist y.val z.val)
    by_cases hxz : x.val = z.val
    · rw [hxz, starUltrametricFin4Dist_self]
      by_cases hxy : z.val = y.val
      · rw [hxy, starUltrametricFin4Dist_self]; exact le_max_left _ _
      · exact le_max_of_le_left (by linarith [(starUltrametricFin4Dist_bounds hxy).1])
    · by_cases hxz0 : x.val = 0 ∨ z.val = 0
      · have hval : starUltrametricFin4Dist x.val z.val = 2 := by
          simp only [starUltrametricFin4Dist, ite_eq_right hxz, ite_eq_left hxz0]
        rw [hval]
        rcases hxz0 with hx0 | hz0
        · by_cases hy0 : y.val = 0
          · have hyz : y.val ≠ z.val := fun heq ↦ hxz (hx0.trans (hy0.symm.trans heq))
            have h2 : starUltrametricFin4Dist y.val z.val = 2 := by
              simp only [starUltrametricFin4Dist, ite_eq_right hyz, ite_eq_left (Or.inl hy0)]
            exact le_max_of_le_right h2.ge
          · have hxy : x.val ≠ y.val := fun heq ↦ hy0 (hx0 ▸ heq.symm)
            have h2 : starUltrametricFin4Dist x.val y.val = 2 := by
              simp only [starUltrametricFin4Dist, ite_eq_right hxy, ite_eq_left (Or.inl hx0)]
            exact le_max_of_le_left h2.ge
        · by_cases hy0 : y.val = 0
          · have hxy : x.val ≠ y.val := fun heq ↦ hxz (heq.trans (hy0.trans hz0.symm))
            have h2 : starUltrametricFin4Dist x.val y.val = 2 := by
              simp only [starUltrametricFin4Dist, ite_eq_right hxy, ite_eq_left (Or.inr hy0)]
            exact le_max_of_le_left h2.ge
          · have hyz : y.val ≠ z.val := fun heq ↦ hy0 (heq.trans hz0)
            have h2 : starUltrametricFin4Dist y.val z.val = 2 := by
              simp only [starUltrametricFin4Dist, ite_eq_right hyz, ite_eq_left (Or.inr hz0)]
            exact le_max_of_le_right h2.ge
      · have hval : starUltrametricFin4Dist x.val z.val = 1 := by
          simp only [starUltrametricFin4Dist, ite_eq_right hxz, ite_eq_right hxz0]
        rw [hval]
        by_cases hxy : x.val = y.val
        · have hyz : y.val ≠ z.val := fun heq ↦ hxz (hxy.trans heq)
          exact le_max_of_le_right (starUltrametricFin4Dist_bounds hyz).1
        · exact le_max_of_le_left (starUltrametricFin4Dist_bounds hxy).1

/-- `StarUltrametricFin4` has cardinality `4`. -/
theorem card_starUltrametricFin4 : Fintype.card StarUltrametricFin4 = 4 := by
  rw [Fintype.card_congr starUltrametricFin4Equiv, Fintype.card_fin]

/-- The center of distances of `StarUltrametricFin4` is `{0, 2}`. -/
theorem centerOfDistances_starUltrametricFin4 :
    centerOfDistances StarUltrametricFin4 = {0, 2} := by
  ext t
  rw [mem_centerOfDistances_iff]
  constructor
  · rintro ⟨_, hall⟩
    obtain ⟨y, hy⟩ := hall ⟨0⟩
    rw [starUltrametricFin4_dist_def, starUltrametricFin4Dist_def] at hy
    by_cases hy0 : y.val = 0
    · simp only [hy0, ↓reduceIte] at hy
      simp [← hy]
    · simp only [hy0, or_true, ↓reduceIte] at hy
      simp [← hy]
  · intro ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht2
    · exact mem_centerOfDistances_iff.mp (zero_mem_centerOfDistances StarUltrametricFin4)
    · rw [Set.mem_singleton_iff] at ht2
      subst ht2
      refine ⟨by norm_num, fun p ↦ ?_⟩
      by_cases hp0 : p.val = 0
      · exact ⟨⟨1⟩, by simp [starUltrametricFin4_dist_def, starUltrametricFin4Dist_def, hp0]⟩
      · exact ⟨⟨0⟩, by
          simp [starUltrametricFin4_dist_def, starUltrametricFin4Dist_def, hp0, Ne.symm hp0]⟩

/-- `StarUltrametricFin4` is bicentral. -/
theorem isBicentral_starUltrametricFin4 : IsBicentral StarUltrametricFin4 := by
  rw [isBicentral_iff_ncard_eq_two, centerOfDistances_starUltrametricFin4]
  exact Set.ncard_pair (by norm_num)

/-- The central graph of `StarUltrametricFin4` equals the star graph centered at `⟨0⟩`. -/
theorem centralGraph_starUltrametricFin4_eq_starGraph :
    centralGraph StarUltrametricFin4 = SimpleGraph.starGraph ⟨0⟩ := by
  ext x y
  rw [centralGraph_adj, centerOfDistances_starUltrametricFin4, starUltrametricFin4_dist_def,
    starUltrametricFin4Dist_def, SimpleGraph.starGraph_adj]
  constructor
  · rintro ⟨hne, hmem⟩
    have hval : x.val ≠ y.val := fun h ↦ hne (StarUltrametricFin4.ext h)
    rw [ite_eq_right hval] at hmem
    split_ifs at hmem with h0
    · refine ⟨hne, ?_⟩
      rcases h0 with hx0 | hy0
      · exact Or.inl (StarUltrametricFin4.ext hx0)
      · exact Or.inr (StarUltrametricFin4.ext hy0)
    · simp at hmem
  · rintro ⟨hne, hx0 | hy0⟩
    · refine ⟨hne, ?_⟩
      have hval : x.val ≠ y.val := fun h ↦ hne (StarUltrametricFin4.ext h)
      have hx0' : x.val = 0 := congrArg StarUltrametricFin4.val hx0
      rw [ite_eq_right hval, ite_eq_left (Or.inl hx0')]
      simp
    · refine ⟨hne, ?_⟩
      have hval : x.val ≠ y.val := fun h ↦ hne (StarUltrametricFin4.ext h)
      have hy0' : y.val = 0 := congrArg StarUltrametricFin4.val hy0
      rw [ite_eq_right hval, ite_eq_left (Or.inr hy0')]
      simp

/-- `centralGraph StarUltrametricFin4` is a star graph. -/
theorem isStar_centralGraph_starUltrametricFin4 :
    (centralGraph StarUltrametricFin4).IsStar :=
  isStar_iff_exists_eq_starGraph.mpr ⟨⟨0⟩, centralGraph_starUltrametricFin4_eq_starGraph⟩

/-- `centralGraph StarUltrametricFin4` attains equality `4 - 1 = 3` in the ultrametric size
bound. -/
theorem ncard_edgeSet_centralGraph_starUltrametricFin4 :
    (centralGraph StarUltrametricFin4).edgeSet.ncard = 3 := by
  rw [ncard_edgeSet_of_isStar isStar_centralGraph_starUltrametricFin4,
    card_starUltrametricFin4]

/-- Pairwise distance matrix for `ExtremalEvenFin4`. -/
noncomputable def extremalEvenFin4Dist (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 2
  else if i = 0 ∨ j = 0 then 1
  else 3 / 2

/-- Definitional expansion of `extremalEvenFin4Dist`. -/
lemma extremalEvenFin4Dist_def (i j : Fin 4) :
    extremalEvenFin4Dist i j =
      if i = j then 0
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 2
      else if i = 0 ∨ j = 0 then 1
      else 3 / 2 := rfl

/-- Self-distance vanishes for `extremalEvenFin4Dist`. -/
lemma extremalEvenFin4Dist_self (i : Fin 4) : extremalEvenFin4Dist i i = 0 :=
  ite_eq_left rfl

/-- Symmetry of `extremalEvenFin4Dist`. -/
lemma extremalEvenFin4Dist_comm (i j : Fin 4) :
    extremalEvenFin4Dist i j = extremalEvenFin4Dist j i := by
  fin_cases i <;> fin_cases j <;> norm_num [extremalEvenFin4Dist]

/-- Off-diagonal values of `extremalEvenFin4Dist` lie in `[1, 2]`. -/
lemma extremalEvenFin4Dist_bounds {i j : Fin 4} (hij : i ≠ j) :
    1 ≤ extremalEvenFin4Dist i j ∧ extremalEvenFin4Dist i j ≤ 2 := by
  fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [extremalEvenFin4Dist]

/-- Four-point bicentral metric space witnessing the even branch (`n = 4, k = 2`) with central
graph isomorphic to `2 P₂`. -/
@[ext]
structure ExtremalEvenFin4 where
  /-- Underlying point in `Fin 4`. -/
  val : Fin 4
  deriving DecidableEq

/-- Canonical bijection between `ExtremalEvenFin4` and `Fin 4`. -/
def extremalEvenFin4Equiv : ExtremalEvenFin4 ≃ Fin 4 where
  toFun := ExtremalEvenFin4.val
  invFun := ExtremalEvenFin4.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `extremalEvenFin4Equiv`. -/
@[simp]
lemma extremalEvenFin4Equiv_apply (x : ExtremalEvenFin4) :
    extremalEvenFin4Equiv x = x.val := rfl

/-- Evaluation of `extremalEvenFin4Equiv.symm`. -/
@[simp]
lemma extremalEvenFin4Equiv_symm_apply (i : Fin 4) :
    extremalEvenFin4Equiv.symm i = ⟨i⟩ := rfl

/-- `Fintype` instance on `ExtremalEvenFin4`. -/
instance instFintypeExtremalEvenFin4 : Fintype ExtremalEvenFin4 :=
  Fintype.ofEquiv (Fin 4) extremalEvenFin4Equiv.symm

/-- `Nonempty` instance on `ExtremalEvenFin4`. -/
instance instNonemptyExtremalEvenFin4 : Nonempty ExtremalEvenFin4 := ⟨⟨0⟩⟩

/-- Metric space structure on `ExtremalEvenFin4`. -/
@[instance_reducible]
noncomputable instance instMetricSpaceExtremalEvenFin4 : MetricSpace ExtremalEvenFin4 :=
  boundedMetricSpace
    (fun x y ↦ extremalEvenFin4Dist x.val y.val)
    (fun x ↦ extremalEvenFin4Dist_self x.val)
    (fun x y ↦ extremalEvenFin4Dist_comm x.val y.val)
    (fun _ _ h ↦ extremalEvenFin4Dist_bounds (fun heq ↦ h (ExtremalEvenFin4.ext heq)))

/-- Distance formula on `ExtremalEvenFin4`. -/
lemma extremalEvenFin4_dist_def (x y : ExtremalEvenFin4) :
    dist x y = extremalEvenFin4Dist x.val y.val := rfl

/-- `ExtremalEvenFin4` has cardinality `4`. -/
theorem card_extremalEvenFin4 : Fintype.card ExtremalEvenFin4 = 4 := by
  rw [Fintype.card_congr extremalEvenFin4Equiv, Fintype.card_fin]

/-- The center of distances of `ExtremalEvenFin4` is `{0, 2}`. -/
theorem centerOfDistances_extremalEvenFin4 :
    centerOfDistances ExtremalEvenFin4 = {0, 2} := by
  ext t
  rw [mem_centerOfDistances_iff]
  constructor
  · rintro ⟨_, hall⟩
    obtain ⟨⟨y0⟩, hy0⟩ := hall ⟨0⟩
    obtain ⟨⟨y1⟩, hy1⟩ := hall ⟨1⟩
    rw [extremalEvenFin4_dist_def] at hy0 hy1
    fin_cases y0 <;> fin_cases y1 <;> norm_num [extremalEvenFin4Dist] at hy0 hy1 <;>
      first | (rw [← hy0]; norm_num; done) | linarith
  · intro ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht2
    · exact mem_centerOfDistances_iff.mp (zero_mem_centerOfDistances ExtremalEvenFin4)
    · rw [Set.mem_singleton_iff] at ht2
      subst ht2
      refine ⟨by norm_num, fun ⟨p⟩ ↦ ?_⟩
      fin_cases p
      · exact ⟨⟨1⟩, by norm_num [extremalEvenFin4_dist_def, extremalEvenFin4Dist]⟩
      · exact ⟨⟨0⟩, by norm_num [extremalEvenFin4_dist_def, extremalEvenFin4Dist]⟩
      · exact ⟨⟨3⟩, by norm_num [extremalEvenFin4_dist_def, extremalEvenFin4Dist]⟩
      · exact ⟨⟨2⟩, by norm_num [extremalEvenFin4_dist_def, extremalEvenFin4Dist]⟩

/-- `ExtremalEvenFin4` is bicentral. -/
theorem isBicentral_extremalEvenFin4 : IsBicentral ExtremalEvenFin4 := by
  rw [isBicentral_iff_ncard_eq_two, centerOfDistances_extremalEvenFin4]
  exact Set.ncard_pair (by norm_num)

/-- `centralGraph ExtremalEvenFin4` has exactly `2` edges. -/
theorem ncard_edgeSet_centralGraph_extremalEvenFin4 :
    (centralGraph ExtremalEvenFin4).edgeSet.ncard = 2 := by
  have hadj : (centralGraph ExtremalEvenFin4).edgeSet = {s(⟨0⟩, ⟨1⟩), s(⟨2⟩, ⟨3⟩)} := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    rcases x with ⟨i⟩
    rcases y with ⟨j⟩
    rw [SimpleGraph.mem_edgeSet, centralGraph_adj, centerOfDistances_extremalEvenFin4,
      extremalEvenFin4_dist_def]
    fin_cases i <;> fin_cases j <;> norm_num [extremalEvenFin4Dist, ExtremalEvenFin4.ext_iff]
  rw [hadj, Set.ncard_pair (by decide)]

/-- `centralGraph ExtremalEvenFin4` is isomorphic to `2 P₂`. -/
theorem centralGraph_extremalEvenFin4_iso :
    Nonempty (centralGraph ExtremalEvenFin4 ≃g copiesGraph 2 (SimpleGraph.pathGraph 2)) :=
  (ncard_edgeSet_centralGraph_eq_iff_iso_copiesGraph_pathGraph_two ExtremalEvenFin4
    (by rw [card_extremalEvenFin4]; decide) card_extremalEvenFin4).mp
    ncard_edgeSet_centralGraph_extremalEvenFin4

/-- Pairwise distance matrix for `ExtremalOddFin5`. -/
noncomputable def extremalOddFin5Dist (i j : Fin 5) : ℝ :=
  if i = j then 0
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 2
  else if i = 3 ∨ j = 3 then 5 / 4
  else if i = 4 ∨ j = 4 then 3 / 2
  else 1

/-- Definitional expansion of `extremalOddFin5Dist`. -/
lemma extremalOddFin5Dist_def (i j : Fin 5) :
    extremalOddFin5Dist i j =
      if i = j then 0
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
          (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 2
      else if i = 3 ∨ j = 3 then 5 / 4
      else if i = 4 ∨ j = 4 then 3 / 2
      else 1 := rfl

/-- Self-distance vanishes for `extremalOddFin5Dist`. -/
lemma extremalOddFin5Dist_self (i : Fin 5) : extremalOddFin5Dist i i = 0 :=
  ite_eq_left rfl

/-- Symmetry of `extremalOddFin5Dist`. -/
lemma extremalOddFin5Dist_comm (i j : Fin 5) :
    extremalOddFin5Dist i j = extremalOddFin5Dist j i := by
  fin_cases i <;> fin_cases j <;> norm_num [extremalOddFin5Dist]

/-- Off-diagonal values of `extremalOddFin5Dist` lie in `[1, 2]`. -/
lemma extremalOddFin5Dist_bounds {i j : Fin 5} (hij : i ≠ j) :
    1 ≤ extremalOddFin5Dist i j ∧ extremalOddFin5Dist i j ≤ 2 := by
  fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [extremalOddFin5Dist]

/-- Five-point bicentral metric space witnessing the sharp odd branch (`n = 5, k = 2`) with
central graph isomorphic to `P₃ ⊕g 1 P₂`. -/
@[ext]
structure ExtremalOddFin5 where
  /-- Underlying point in `Fin 5`. -/
  val : Fin 5
  deriving DecidableEq

/-- Canonical bijection between `ExtremalOddFin5` and `Fin 5`. -/
def extremalOddFin5Equiv : ExtremalOddFin5 ≃ Fin 5 where
  toFun := ExtremalOddFin5.val
  invFun := ExtremalOddFin5.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `extremalOddFin5Equiv`. -/
@[simp]
lemma extremalOddFin5Equiv_apply (x : ExtremalOddFin5) :
    extremalOddFin5Equiv x = x.val := rfl

/-- Evaluation of `extremalOddFin5Equiv.symm`. -/
@[simp]
lemma extremalOddFin5Equiv_symm_apply (i : Fin 5) :
    extremalOddFin5Equiv.symm i = ⟨i⟩ := rfl

/-- `Fintype` instance on `ExtremalOddFin5`. -/
instance instFintypeExtremalOddFin5 : Fintype ExtremalOddFin5 :=
  Fintype.ofEquiv (Fin 5) extremalOddFin5Equiv.symm

/-- `Nonempty` instance on `ExtremalOddFin5`. -/
instance instNonemptyExtremalOddFin5 : Nonempty ExtremalOddFin5 := ⟨⟨0⟩⟩

/-- Metric space structure on `ExtremalOddFin5`. -/
@[instance_reducible]
noncomputable instance instMetricSpaceExtremalOddFin5 : MetricSpace ExtremalOddFin5 :=
  boundedMetricSpace
    (fun x y ↦ extremalOddFin5Dist x.val y.val)
    (fun x ↦ extremalOddFin5Dist_self x.val)
    (fun x y ↦ extremalOddFin5Dist_comm x.val y.val)
    (fun _ _ h ↦ extremalOddFin5Dist_bounds (fun heq ↦ h (ExtremalOddFin5.ext heq)))

/-- Distance formula on `ExtremalOddFin5`. -/
lemma extremalOddFin5_dist_def (x y : ExtremalOddFin5) :
    dist x y = extremalOddFin5Dist x.val y.val := rfl

/-- `ExtremalOddFin5` has cardinality `5`. -/
theorem card_extremalOddFin5 : Fintype.card ExtremalOddFin5 = 5 := by
  rw [Fintype.card_congr extremalOddFin5Equiv, Fintype.card_fin]

/-- The center of distances of `ExtremalOddFin5` is `{0, 2}`. -/
theorem centerOfDistances_extremalOddFin5 :
    centerOfDistances ExtremalOddFin5 = {0, 2} := by
  ext t
  rw [mem_centerOfDistances_iff]
  constructor
  · rintro ⟨_, hall⟩
    obtain ⟨⟨y3⟩, hy3⟩ := hall ⟨3⟩
    obtain ⟨⟨y4⟩, hy4⟩ := hall ⟨4⟩
    rw [extremalOddFin5_dist_def] at hy3 hy4
    fin_cases y3 <;> fin_cases y4 <;> norm_num [extremalOddFin5Dist] at hy3 hy4 <;>
      first | (rw [← hy3]; norm_num; done) | linarith
  · intro ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht2
    · exact mem_centerOfDistances_iff.mp (zero_mem_centerOfDistances ExtremalOddFin5)
    · rw [Set.mem_singleton_iff] at ht2
      subst ht2
      refine ⟨by norm_num, fun ⟨p⟩ ↦ ?_⟩
      fin_cases p
      · exact ⟨⟨1⟩, by norm_num [extremalOddFin5_dist_def, extremalOddFin5Dist]⟩
      · exact ⟨⟨0⟩, by norm_num [extremalOddFin5_dist_def, extremalOddFin5Dist]⟩
      · exact ⟨⟨1⟩, by norm_num [extremalOddFin5_dist_def, extremalOddFin5Dist]⟩
      · exact ⟨⟨4⟩, by norm_num [extremalOddFin5_dist_def, extremalOddFin5Dist]⟩
      · exact ⟨⟨3⟩, by norm_num [extremalOddFin5_dist_def, extremalOddFin5Dist]⟩

/-- `ExtremalOddFin5` is bicentral. -/
theorem isBicentral_extremalOddFin5 : IsBicentral ExtremalOddFin5 := by
  rw [isBicentral_iff_ncard_eq_two, centerOfDistances_extremalOddFin5]
  exact Set.ncard_pair (by norm_num)

/-- `centralGraph ExtremalOddFin5` has exactly `3` edges. -/
theorem ncard_edgeSet_centralGraph_extremalOddFin5 :
    (centralGraph ExtremalOddFin5).edgeSet.ncard = 3 := by
  have hadj : (centralGraph ExtremalOddFin5).edgeSet =
      {s(⟨0⟩, ⟨1⟩), s(⟨1⟩, ⟨2⟩), s(⟨3⟩, ⟨4⟩)} := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    rcases x with ⟨i⟩
    rcases y with ⟨j⟩
    rw [SimpleGraph.mem_edgeSet, centralGraph_adj, centerOfDistances_extremalOddFin5,
      extremalOddFin5_dist_def]
    fin_cases i <;> fin_cases j <;> norm_num [extremalOddFin5Dist, ExtremalOddFin5.ext_iff]
  have h01 : s((⟨0⟩ : ExtremalOddFin5), ⟨1⟩) ∉ ({s(⟨1⟩, ⟨2⟩), s(⟨3⟩, ⟨4⟩)} :
      Set (Sym2 ExtremalOddFin5)) := by decide
  have h12 : s((⟨1⟩ : ExtremalOddFin5), ⟨2⟩) ≠ s(⟨3⟩, ⟨4⟩) := by decide
  rw [hadj, Set.ncard_insert_of_notMem h01, Set.ncard_pair h12]

/-- `centralGraph ExtremalOddFin5` is isomorphic to `P₃ ⊕g 1 P₂`. -/
theorem centralGraph_extremalOddFin5_iso :
    Nonempty (centralGraph ExtremalOddFin5 ≃g
      SimpleGraph.pathGraph 3 ⊕g copiesGraph 1 (SimpleGraph.pathGraph 2)) :=
  (ncard_edgeSet_centralGraph_eq_iff_iso_pathGraph_three_sum_copiesGraph ExtremalOddFin5
    (k := 2) (by rw [card_extremalOddFin5]; decide) card_extremalOddFin5).mp
    ncard_edgeSet_centralGraph_extremalOddFin5

/-- `centralGraph ExtremalOddFin5` is not isomorphic to the printed `P₃ ⊕g 2 P₂` (which has `7`
vertices). -/
theorem not_iso_printed_odd_branch_extremalOddFin5 :
    ¬ Nonempty (centralGraph ExtremalOddFin5 ≃g
      SimpleGraph.pathGraph 3 ⊕g copiesGraph 2 (SimpleGraph.pathGraph 2)) :=
  isEmpty_centralGraph_iso_pathGraph_three_sum_copiesGraph_self ExtremalOddFin5
    card_extremalOddFin5

end ConcreteWitnesses

end Papers.arxiv_2610_11596
