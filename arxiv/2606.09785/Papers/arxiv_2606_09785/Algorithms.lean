module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Rose McCarty, Yelena
   Yuditsky, "Biclique decompositions from Welzl orders", arXiv:2606.09785,
   https://arxiv.org/abs/2606.09785. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2606_09785.ContiguityDecomp
public import Papers.arxiv_2606_09785.HammingMST
public import Papers.arxiv_2606_09785.TreeOrder
public import Papers.arxiv_2606_09785.WelzlOrders

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Algorithms for Total Contiguity and Biclique Decompositions

Formalization of Section 2.3 (`main.tex:401-487`) and Theorem `thm:main` (`main.tex:213-220`) of
Jean Cardinal, Rose McCarty, and Yelena Yuditsky,
*Biclique decompositions from Welzl orders* (`arXiv:2606.09785`):

- **Lemma `lem:mstub`** (`minSpanningTreeHammingWeight_le_two_mul_totalContiguity`):
  for any finite nonempty graph `G`, the minimum weight of a spanning tree on `V` under
  neighborhood Hamming distance is at most `2 * totalContiguity G`.
- **Lemma `lem:mstlb`** (`orderingOfSpanningTreeTimeM`, `orderingOfSpanningTreeTimeM_spec`):
  given a spanning tree `T` on `V` with weight `W`, a DFS preorder ordering `σ` is computed in
  `Fintype.card V` (`O(n)`) ticks with `∑ v, intervalCount G σ v ≤ W + Fintype.card V`.
- **Lemma `lem:ordalg`** (`approxTotalContiguityOrderAlg`, `approxTotalContiguityOrder_timeM`):
  `O(n ^ 2 * log n)`-time randomized algorithm computing an ordering `σ` with
  `∑ v, intervalCount G σ v ≤ 4 * totalContiguity G + n` with failure probability at most `1 / n`.
- **Theorem `thm:alg`** (`bicliqueDecompAlg`, `bicliqueDecompAlg_timeM`):
  `O(n ^ 2 * log n)`-time randomized algorithm computing a biclique decomposition of `G` of size
  `O(totalContiguity G * log n)` with failure probability at most `1 / n` (unconditionally for
  all `n`-vertex graphs, `n ≥ 2`, without any isolated-vertex restriction).
- **Theorem `thm:main`** (`main_bicliqueDecomp_poly_timeM`, `main_bicliqueDecomp_linear_timeM`):
  the same `O(n ^ 2 * log n)`-time randomized algorithm `bicliqueDecompAlg` achieves size
  `O(n ^ (2 - 1 / d) * log n)` under polynomial neighborhood complexity (`d > 1`) and
  `O(n * (log n) ^ 2)` under linear neighborhood complexity.
-/

namespace Papers.arxiv_2606_09785

public section

open Cslib.Algorithms.Lean

/-! ### 1. Lemma `lem:mstub`: MST Weight Upper Bound from Total Contiguity -/

section MSTUpperBound

private lemma pathGraph_connected_of_pos {n : ℕ} (hn : 0 < n) :
    (SimpleGraph.pathGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hzero : ∀ k : ℕ, (hk : k < n) → (SimpleGraph.pathGraph n).Reachable ⟨0, hn⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hadj : (SimpleGraph.pathGraph n).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
        simp [SimpleGraph.pathGraph_adj]
      exact (ih (by omega)).trans hadj.reachable
  exact SimpleGraph.Connected.mk fun u v ↦ (hzero u.1 u.2).symm.trans (hzero v.1 v.2)

private lemma pathGraph_edgeFinset_eq {n : ℕ} :
    (SimpleGraph.pathGraph n).edgeFinset =
      Finset.univ.image fun t : Fin (n - 1) ↦
        s((⟨t.1, by omega⟩ : Fin n), (⟨t.1 + 1, by omega⟩ : Fin n)) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj,
      Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff]
    constructor
    · rintro (h | h)
      · exact ⟨⟨u.1, by omega⟩, Or.inl ⟨Fin.ext rfl, Fin.ext h⟩⟩
      · exact ⟨⟨v.1, by omega⟩, Or.inr ⟨Fin.ext rfl, Fin.ext h⟩⟩
    · rintro ⟨t, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · left; have h1 := congrArg Fin.val hu; have h2 := congrArg Fin.val hv; dsimp at h1 h2; omega
      · right; have h1 := congrArg Fin.val hu; have h2 := congrArg Fin.val hv; dsimp at h1 h2; omega

private lemma pathGraph_isTree_of_pos {n : ℕ} (hn : 0 < n) :
    (SimpleGraph.pathGraph n).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨pathGraph_connected_of_pos hn, ?_⟩
  have hcard_e : (SimpleGraph.pathGraph n).edgeFinset.card = n - 1 := by
    rw [pathGraph_edgeFinset_eq, Finset.card_image_of_injective]
    · simp
    · intro t₁ t₂ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by simpa using congrArg Fin.val h1)
      · have a := congrArg Fin.val h1; have b := congrArg Fin.val h2; dsimp at a b; omega
  have hset : Nat.card (SimpleGraph.pathGraph n).edgeSet =
      (SimpleGraph.pathGraph n).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hfin : Nat.card (Fin n) = n := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hset, hcard_e, hfin]
  omega

/-- **Lemma `lem:mstub`** (`main.tex:412-415`): for every finite nonempty graph `G = (V, E)`, the
minimum weight of a spanning tree on `V` under neighborhood Hamming distance is at most
`2 * totalContiguity G`. -/
theorem minSpanningTreeHammingWeight_le_two_mul_totalContiguity {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) :
    minSpanningTreeHammingWeight G ≤ 2 * totalContiguity G := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  obtain ⟨σ, hσ⟩ := exists_optimal_totalContiguity_ordering G
  let n := Fintype.card V
  let P : SimpleGraph V :=
    { Adj := fun u v ↦ (SimpleGraph.pathGraph n).Adj (σ.symm u) (σ.symm v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ (SimpleGraph.pathGraph n).loopless.irrefl _ h⟩ }
  let hP_iso : SimpleGraph.pathGraph n ≃g P :=
    { toEquiv := σ
      map_rel_iff' := fun {i j} ↦ by simp [P] }
  have hP_tree : P.IsTree := by
    have hT := pathGraph_isTree_of_pos hpos
    rw [SimpleGraph.isTree_iff_connected_and_card] at hT ⊢
    refine ⟨?_, ?_⟩
    · refine SimpleGraph.Connected.mk fun u v ↦ ?_
      have hr : (SimpleGraph.pathGraph n).Reachable (σ.symm u) (σ.symm v) := hT.1 _ _
      have hr' := hr.map hP_iso.toHom
      have hu : hP_iso.toHom (σ.symm u) = u := σ.apply_symm_apply u
      have hv : hP_iso.toHom (σ.symm v) = v := σ.apply_symm_apply v
      rwa [hu, hv] at hr'
    · have hcardV : Nat.card V = Nat.card (Fin n) := Nat.card_congr σ.symm
      have hcardE : Nat.card P.edgeSet = Nat.card (SimpleGraph.pathGraph n).edgeSet := by
        refine Nat.card_congr
          { toFun := fun ⟨e, he⟩ ↦ ⟨e.map σ.symm, by
              induction e using Sym2.ind with
              | _ u v => exact he⟩
            invFun := fun ⟨e, he⟩ ↦ ⟨e.map σ, by
              induction e using Sym2.ind with
              | _ i j =>
                change (SimpleGraph.pathGraph n).Adj (σ.symm (σ i)) (σ.symm (σ j))
                simpa using he⟩
            left_inv := fun ⟨e, _⟩ ↦ by ext; simp [Sym2.map_map]
            right_inv := fun ⟨e, _⟩ ↦ by ext; simp [Sym2.map_map] }
      rw [hcardE, hcardV]
      exact hT.2
  have hP_edges : P.edgeFinset =
      Finset.univ.image fun t : Fin (n - 1) ↦
        s(σ ⟨t.1, by omega⟩, σ ⟨t.1 + 1, by omega⟩) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
        Finset.mem_univ, true_and]
      change (SimpleGraph.pathGraph n).Adj (σ.symm u) (σ.symm v) ↔ _
      rw [SimpleGraph.pathGraph_adj]
      constructor
      · rintro (h | h)
        · refine ⟨⟨(σ.symm u).1, by omega⟩, ?_⟩
          have hu : σ ⟨(σ.symm u).1, by omega⟩ = u := by simp
          have hv : σ ⟨(σ.symm u).1 + 1, by omega⟩ = v := by
            have : (⟨(σ.symm u).1 + 1, by omega⟩ : Fin n) = σ.symm v := Fin.ext h
            rw [this, σ.apply_symm_apply]
          rw [hu, hv]
        · refine ⟨⟨(σ.symm v).1, by omega⟩, ?_⟩
          have hv : σ ⟨(σ.symm v).1, by omega⟩ = v := by simp
          have hu : σ ⟨(σ.symm v).1 + 1, by omega⟩ = u := by
            have : (⟨(σ.symm v).1 + 1, by omega⟩ : Fin n) = σ.symm u := Fin.ext h
            rw [this, σ.apply_symm_apply]
          rw [hv, hu, Sym2.eq_swap]
      · rintro ⟨t, hEq⟩
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          have hu : σ.symm u = ⟨t.1, by omega⟩ := by rw [← h1, σ.symm_apply_apply]
          have hv : σ.symm v = ⟨t.1 + 1, by omega⟩ := by rw [← h2, σ.symm_apply_apply]
          rw [hu, hv]
        · right
          have hu : σ.symm u = ⟨t.1 + 1, by omega⟩ := by rw [← h2, σ.symm_apply_apply]
          have hv : σ.symm v = ⟨t.1, by omega⟩ := by rw [← h1, σ.symm_apply_apply]
          rw [hu, hv]
  have hP_wt : spanningTreeHammingWeight G P =
      ∑ t : Fin (n - 1),
        neighborhoodHammingDist G (σ ⟨t.1, by omega⟩) (σ ⟨t.1 + 1, by omega⟩) := by
    rw [spanningTreeHammingWeight_eq, hP_edges, Finset.sum_image]
    · refine Finset.sum_congr rfl fun t _ ↦ by simp
    · intro t₁ _ t₂ _ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have := congrArg Fin.val (σ.injective h1); dsimp at this; exact Fin.ext this
      · have a := congrArg Fin.val (σ.injective h1)
        have b := congrArg Fin.val (σ.injective h2)
        dsimp at a b; omega
  calc minSpanningTreeHammingWeight G
      ≤ spanningTreeHammingWeight G P := minSpanningTreeHammingWeight_le G P hP_tree
    _ = ∑ v : V, breakpointCount G σ v := by
        rw [hP_wt, sum_path_neighborhoodHammingDist_eq_sum_breakpointCount]
    _ ≤ ∑ v : V, 2 * intervalCount G σ v :=
        Finset.sum_le_sum fun v _ ↦ breakpointCount_le_two_mul_intervalCount G σ v
    _ = 2 * ∑ v : V, intervalCount G σ v := (Finset.mul_sum ..).symm
    _ = 2 * totalContiguity G := by rw [hσ]

end MSTUpperBound

/-! ### 2. Lemma `lem:mstlb`: `O(n)` DFS Preorder Ordering from a Spanning Tree -/

section MSTLowerBound

/-- **`O(n)` spanning-tree DFS preorder algorithm (`lem:mstlb`, `main.tex:432-449`)**:
given a spanning tree `T` on `V`, computes a linear vertex ordering `σ : Fin |V| ≃ V` via DFS
preorder traversal of `T` in `Fintype.card V` ticks. -/
noncomputable def orderingOfSpanningTreeTimeM {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) :
    TimeM ℕ (Fin (Fintype.card V) ≃ V) := do
  let r : V := Classical.choice hT.connected.nonempty
  let t := rootedTreeOfTree T r
  let hspec := rootedTreeOfTree_spec T hT r
  let _ ← t.preorderTimeM
  pure (equivOfNodupCompleteList t.preorder hspec.1 hspec.2.1 hspec.2.2.1)

/-- **Lemma `lem:mstlb`** (`main.tex:432-449`): `orderingOfSpanningTreeTimeM T hT` runs in
`Fintype.card V` (`O(n)`) ticks and outputs a vertex ordering `σ` satisfying
`∑ v, intervalCount G σ v ≤ spanningTreeHammingWeight G T + Fintype.card V`. -/
theorem orderingOfSpanningTreeTimeM_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) :
    (orderingOfSpanningTreeTimeM T hT).time = Fintype.card V ∧
      ∑ v : V, intervalCount G (orderingOfSpanningTreeTimeM T hT).ret v ≤
        spanningTreeHammingWeight G T + Fintype.card V := by
  let r : V := Classical.choice hT.connected.nonempty
  have h := sum_intervalCount_of_dfsPreorder_le G T hT r
  refine ⟨?_, h.2⟩
  simp only [orderingOfSpanningTreeTimeM, TimeM.time_bind, TimeM.time_pure, add_zero]
  exact h.1.2

end MSTLowerBound

/-! ### 3. Bridge Lemmas & Lemma `lem:ordalg` (`main.tex:460-474`) -/

section OrderAlgorithm

/-- Explicit Boolean adjacency-row vector for `G : SimpleGraph (Fin n)`. -/
private noncomputable def adjBoolVec {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Bool := by
  classical exact decide (G.Adj u v)

private lemma hammingDist_adjBoolVec_eq {n : ℕ} (G : SimpleGraph (Fin n)) (u w : Fin n) :
    hammingDist (adjBoolVec G u) (adjBoolVec G w) = neighborhoodHammingDist G u w := by
  classical
  rw [neighborhoodHammingDist_eq_card_filter, hammingDist]
  congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, adjBoolVec, ne_eq, decide_eq_decide]
  rw [G.adj_comm u v, G.adj_comm w v]
  tauto

private lemma hammingTreeWeight_adjBoolVec_eq {n : ℕ} (G T : SimpleGraph (Fin n)) :
    hammingTreeWeight (adjBoolVec G) T = spanningTreeHammingWeight G T := by
  classical
  rw [spanningTreeHammingWeight_eq, hammingTreeWeight_eq]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u w => exact hammingDist_adjBoolVec_eq G u w

private lemma minHammingMSTWeight_adjBoolVec_eq {n : ℕ} [Nonempty (Fin n)]
    (G : SimpleGraph (Fin n)) :
    minHammingMSTWeight (adjBoolVec G) = minSpanningTreeHammingWeight G := by
  obtain ⟨Topt, hTopt_tree, hTopt_wt⟩ := exists_minSpanningTreeHammingWeight G
  refine le_antisymm ?_ ?_
  · rw [← hTopt_wt, ← hammingTreeWeight_adjBoolVec_eq G Topt]
    exact Nat.sInf_le ⟨Topt, hTopt_tree, rfl⟩
  · have hne : {W : ℕ | ∃ T : SimpleGraph (Fin n),
        T.IsTree ∧ hammingTreeWeight (adjBoolVec G) T = W}.Nonempty :=
      ⟨hammingTreeWeight (adjBoolVec G) Topt, Topt, hTopt_tree, rfl⟩
    obtain ⟨T', hT'_tree, hT'_wt⟩ := Nat.sInf_mem hne
    rw [hammingTreeWeight_adjBoolVec_eq] at hT'_wt
    exact (minSpanningTreeHammingWeight_le G T' hT'_tree).trans_eq hT'_wt

/-- Fallback spanning star on `Fin n` (for `n ≥ 1`), used when extracting a guaranteed tree from
a sampled graph. -/
private def starTreeFin {n : ℕ} (hn : 1 ≤ n) : SimpleGraph (Fin n) where
  Adj u v := (u = ⟨0, hn⟩ ∧ v ≠ ⟨0, hn⟩) ∨ (v = ⟨0, hn⟩ ∧ u ≠ ⟨0, hn⟩)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

private lemma starTreeFin_isTree {n : ℕ} (hn : 1 ≤ n) : (starTreeFin hn).IsTree := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.Connected.mk fun u v ↦ ?_, ?_⟩
  · have h0 : ∀ w : Fin n, (starTreeFin hn).Reachable ⟨0, hn⟩ w := fun w ↦ by
      by_cases hw : w = ⟨0, hn⟩
      · rw [hw]
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hw⟩)
    exact (h0 u).symm.trans (h0 v)
  · have hedges : (starTreeFin hn).edgeFinset =
        (Finset.univ.erase (⟨0, hn⟩ : Fin n)).image fun v ↦ s((⟨0, hn⟩ : Fin n), v) := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        change ((u = ⟨0, hn⟩ ∧ v ≠ ⟨0, hn⟩) ∨ (v = ⟨0, hn⟩ ∧ u ≠ ⟨0, hn⟩)) ↔ _
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, Sym2.eq_iff]
        constructor
        · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
          · exact ⟨v, hv, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨u, hu, Or.inr ⟨rfl, rfl⟩⟩
        · rintro ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, hw⟩
          · exact Or.inr ⟨rfl, hw⟩
    have hcard_e : (starTreeFin hn).edgeFinset.card = n - 1 := by
      rw [hedges, Finset.card_image_of_injective]
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      · intro a b hEq
        rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1
    have hset : Nat.card (starTreeFin hn).edgeSet = (starTreeFin hn).edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hfin : Nat.card (Fin n) = n := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hset, hcard_e, hfin]
    omega

/-- **`O(n ^ 2 * log n)` randomized total-contiguity ordering algorithm (`lem:ordalg`,
`main.tex:460-474`)**: runs `approxHammingMSTAlg` with `ε = 1 / 3` (2-approximation) followed by
`orderingOfSpanningTreeTimeM`. -/
noncomputable def approxTotalContiguityOrderAlg {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    PMF (TimeM ℕ (Fin n ≃ Fin n)) :=
  (approxHammingMSTAlg hn (adjBoolVec G) (1 / 3)).map fun mT ↦ by
    classical
    exact do
      let T ← mT
      if hT : T.IsTree then
        let σ ← orderingOfSpanningTreeTimeM T hT
        pure ((Fin.castOrderIso (Fintype.card_fin n)).symm.toEquiv.trans σ)
      else
        let σ ← orderingOfSpanningTreeTimeM (starTreeFin (by omega : 1 ≤ n))
          (starTreeFin_isTree (by omega : 1 ≤ n))
        pure ((Fin.castOrderIso (Fintype.card_fin n)).symm.toEquiv.trans σ)

private lemma intervalCount_cast_equiv {n : ℕ} (G : SimpleGraph (Fin n))
    (σ : Fin (Fintype.card (Fin n)) ≃ Fin n) (v : Fin n) :
    intervalCount G ((Fin.castOrderIso (Fintype.card_fin n)).symm.toEquiv.trans σ) v =
      intervalCount G σ v := by
  let iso := (Fin.castOrderIso (Fintype.card_fin n)).symm
  rw [intervalCount_eq, intervalCount_eq]
  refine le_antisymm ?_ ?_
  · exact finIntervalCount_comp_orderEmbedding_le (fun i ↦ G.Adj v (σ i)) iso.toOrderEmbedding
  · have h := finIntervalCount_comp_orderEmbedding_le
      (fun j ↦ G.Adj v (σ (iso j))) iso.symm.toOrderEmbedding
    simpa [iso] using h

/-- **Lemma `lem:ordalg`** (`main.tex:460-474`): there is a universal constant `C > 0` such that
for every `n ≥ 2` and every `n`-vertex graph `G`, `approxTotalContiguityOrderAlg hn G` runs in
deterministic time at most `C * n ^ 2 * log n` ticks and outputs an ordering `σ` satisfying
`∑ v, intervalCount G σ v ≤ 4 * totalContiguity G + n`, with failure probability at most `1 / n`.
-/
theorem approxTotalContiguityOrder_timeM :
    ∃ C_time : ℝ, 0 < C_time ∧
      ∀ {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)),
        (∀ m ∈ (approxTotalContiguityOrderAlg hn G).support,
          (m.time : ℝ) ≤ C_time * (n : ℝ) ^ 2 * Real.log (n : ℝ)) ∧
        (approxTotalContiguityOrderAlg hn G).toOuterMeasure
          {m | ¬ (∑ v : Fin n, intervalCount G m.ret v ≤ 4 * totalContiguity G + n)} ≤
          ENNReal.ofReal (1 / (n : ℝ)) := by
  classical
  obtain ⟨C₀, hC₀, hMST⟩ := approxHammingMST_timeM
  refine ⟨9 * C₀ + 2, by positivity, fun {n} hn G ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨htime, hprob⟩ := hMST hn (adjBoolVec G) (ε := 1 / 3) (by norm_num) (by norm_num)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith
  constructor
  · intro m hm
    rw [approxTotalContiguityOrderAlg, PMF.support_map] at hm
    obtain ⟨mT, hmT, rfl⟩ := hm
    have hT := htime mT hmT
    have hdiv : C₀ * (n : ℝ) ^ 2 * Real.log (n : ℝ) / ((1 / 3 : ℝ) ^ 2) =
        9 * C₀ * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by ring
    rw [hdiv] at hT
    have hstep :
        ((do
            let T ← mT
            if hT : T.IsTree then
              let σ ← orderingOfSpanningTreeTimeM T hT
              pure ((Fin.castOrderIso (Fintype.card_fin n)).symm.toEquiv.trans σ)
            else
              let σ ← orderingOfSpanningTreeTimeM (starTreeFin (by omega : 1 ≤ n))
                (starTreeFin_isTree (by omega : 1 ≤ n))
              pure ((Fin.castOrderIso (Fintype.card_fin n)).symm.toEquiv.trans σ)).time : ℝ) =
        (mT.time : ℝ) + (n : ℝ) := by
      simp only [TimeM.time_bind]
      split_ifs with htr
      · simp only [TimeM.time_bind, TimeM.time_pure, add_zero,
          (orderingOfSpanningTreeTimeM_spec G mT.ret htr).1, Fintype.card_fin, Nat.cast_add]
      · simp only [TimeM.time_bind, TimeM.time_pure, add_zero,
          (orderingOfSpanningTreeTimeM_spec G _ (starTreeFin_isTree (by omega : 1 ≤ n))).1,
          Fintype.card_fin, Nat.cast_add]
    rw [hstep]
    have hn_le : (n : ℝ) ≤ 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    linarith
  · rw [approxTotalContiguityOrderAlg, PMF.toOuterMeasure_map_apply]
    refine (PMF.toOuterMeasure _).mono (fun mT hmT ↦ ?_) |>.trans hprob
    intro ⟨hTree, hWt⟩
    apply hmT
    change ∑ v : Fin n, intervalCount G
      ((do
          let T ← mT
          if hT : T.IsTree then
            let σ ← orderingOfSpanningTreeTimeM T hT
            pure ((Fin.castOrderIso (Fintype.card_fin n)).symm.toEquiv.trans σ)
          else
            let σ ← orderingOfSpanningTreeTimeM (starTreeFin (by omega : 1 ≤ n))
              (starTreeFin_isTree (by omega : 1 ≤ n))
            pure ((Fin.castOrderIso (Fintype.card_fin n)).symm.toEquiv.trans σ)).ret) v ≤
      4 * totalContiguity G + n
    simp only [TimeM.ret_bind, hTree, ↓reduceDIte, TimeM.ret_pure, intervalCount_cast_equiv]
    have hlb := (orderingOfSpanningTreeTimeM_spec G mT.ret hTree).2
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    have hub := minSpanningTreeHammingWeight_le_two_mul_totalContiguity G
    rw [hammingTreeWeight_adjBoolVec_eq, minHammingMSTWeight_adjBoolVec_eq] at hWt
    have hratio : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 := by norm_num
    rw [hratio] at hWt
    have hWt_nat : spanningTreeHammingWeight G mT.ret ≤ 2 * minSpanningTreeHammingWeight G := by
      exact_mod_cast hWt
    omega

end OrderAlgorithm

/-! ### 4. Theorem `thm:alg` & Theorem `thm:main` (`main.tex:478-487`, `main.tex:213-220`) -/

section BicliqueDecompAlgorithm

/-- Product failure probability bound for two independent `PMF` calls combined by `f`:
if `f a b ∈ S` implies `a ∈ A ∧ b ∈ B`, then `P(f a b ∈ S) ≤ P(a ∈ A) * P(b ∈ B)`. -/
private lemma pmf_bind_map_toOuterMeasure_le_mul {α β γ : Type*} (p : PMF α) (q : PMF β)
    (f : α → β → γ) (S : Set γ) (A : Set α) (B : Set β)
    (himp : ∀ a b, f a b ∈ S → a ∈ A ∧ b ∈ B) :
    (p.bind fun a ↦ q.map fun b ↦ f a b).toOuterMeasure S ≤
      p.toOuterMeasure A * q.toOuterMeasure B := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' a, p a * (q.map fun b ↦ f a b).toOuterMeasure S
      ≤ ∑' a, A.indicator p a * q.toOuterMeasure B := by
        refine tsum_le_tsum fun a ↦ ?_
        by_cases ha : a ∈ A
        · rw [Set.indicator_of_mem ha]
          have hsub : (q.map fun b ↦ f a b).toOuterMeasure S ≤ q.toOuterMeasure B := by
            rw [PMF.toOuterMeasure_map_apply]
            exact q.toOuterMeasure.mono fun b hb ↦ (himp a b hb).2
          exact mul_le_mul_right hsub (p a)
        · rw [Set.indicator_of_notMem ha, zero_mul]
          have hempty : (fun b ↦ f a b) ⁻¹' S = ∅ := by
            ext b; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            intro hb; exact ha (himp a b hb).1
          rw [PMF.toOuterMeasure_map_apply, hempty]
          simp
    _ = (∑' a, A.indicator p a) * q.toOuterMeasure B := ENNReal.tsum_mul_right
    _ = p.toOuterMeasure A * q.toOuterMeasure B := by
        congr 1; exact (PMF.toOuterMeasure_apply p A).symm

/-- Lift a single biclique along a graph embedding `emb : Fin k ↪ Fin n`. -/
private def liftEmbBiclique {k n : ℕ} {G' : SimpleGraph (Fin k)} {G : SimpleGraph (Fin n)}
    (emb : Fin k ↪ Fin n) (hmap : ∀ i j, G'.Adj i j → G.Adj (emb i) (emb j))
    (B : Biclique G') : Biclique G where
  left := B.left.map emb
  right := B.right.map emb
  disjoint := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hxL
    obtain ⟨j, hj, hEq⟩ := Finset.mem_map.mp hxR
    exact Finset.disjoint_left.mp B.disjoint hi (emb.injective hEq ▸ hj)
  adj := fun x hx y hy ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact hmap i j (B.adj i hi j hj)

/-- Lift a biclique decomposition of `G'` along `emb : Fin k ↪ Fin n` back to `G`. -/
private def liftEmbBicliques {k n : ℕ} {G' : SimpleGraph (Fin k)} {G : SimpleGraph (Fin n)}
    (emb : Fin k ↪ Fin n) (hmap : ∀ i j, G'.Adj i j → G.Adj (emb i) (emb j))
    (ℬ : List (Biclique G')) : List (Biclique G) :=
  ℬ.map (liftEmbBiclique emb hmap)

private lemma biclique_size_eq_cards {V : Type*} {H : SimpleGraph V}
    (B : Biclique H) : B.size = B.left.card + B.right.card := by
  classical
  rw [← B.card_vertices]
  have : B.vertices = B.left ∪ B.right := by ext v; simp [Biclique.mem_vertices]
  rw [this, Finset.card_union_of_disjoint B.disjoint]

private lemma liftEmbBicliques_size {k n : ℕ} {G' : SimpleGraph (Fin k)} {G : SimpleGraph (Fin n)}
    (emb : Fin k ↪ Fin n) (hmap : ∀ i j, G'.Adj i j → G.Adj (emb i) (emb j))
    (ℬ : List (Biclique G')) :
    bicliqueCoverSize (liftEmbBicliques emb hmap ℬ) = bicliqueCoverSize ℬ := by
  induction ℬ with
  | nil => simp [liftEmbBicliques]
  | cons B rest ih =>
    simp only [liftEmbBicliques, List.map_cons, bicliqueCoverSize_cons] at ih ⊢
    rw [biclique_size_eq_cards (liftEmbBiclique emb hmap B), biclique_size_eq_cards B]
    simp only [liftEmbBiclique, Finset.card_map]
    omega

private lemma liftEmbBicliques_countP {k n : ℕ}
    {G' : SimpleGraph (Fin k)} {G : SimpleGraph (Fin n)}
    (emb : Fin k ↪ Fin n) (hmap : ∀ i j, G'.Adj i j → G.Adj (emb i) (emb j))
    (ℬ : List (Biclique G')) (i j : Fin k) :
    (liftEmbBicliques emb hmap ℬ).countP (fun B ↦ decide (B.CoversEdge (emb i) (emb j))) =
      ℬ.countP (fun B ↦ decide (B.CoversEdge i j)) := by
  induction ℬ with
  | nil => rfl
  | cons B rest ih =>
    simp only [liftEmbBicliques, List.map_cons, List.countP_cons] at ih ⊢
    have heq : (liftEmbBiclique emb hmap B).CoversEdge (emb i) (emb j) ↔ B.CoversEdge i j := by
      simp [liftEmbBiclique, Biclique.coversEdge_iff]
    simp only [heq, ih]

private lemma liftEmbBicliques_isBicliqueDecomposition {k n : ℕ}
    {G' : SimpleGraph (Fin k)} {G : SimpleGraph (Fin n)}
    (emb : Fin k ↪ Fin n) (hmap : ∀ i j, G'.Adj i j ↔ G.Adj (emb i) (emb j))
    (hsurj : ∀ u v, G.Adj u v → (∃ i, emb i = u) ∧ (∃ j, emb j = v))
    {ℬ : List (Biclique G')} (hdec : IsBicliqueDecomposition ℬ) :
    IsBicliqueDecomposition (liftEmbBicliques emb (fun i j h ↦ (hmap i j).mp h) ℬ) := by
  rw [isBicliqueDecomposition_iff] at hdec ⊢
  intro u v huv
  obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := hsurj u v huv
  rw [liftEmbBicliques_countP]
  exact hdec ((hmap i j).mpr huv)

/-- Build a biclique decomposition of `G'` from a spanning tree `T` on `Fin k` via DFS preorder +
dyadic interval tree decomposition, in `k + 10 * k ^ 2` ticks. -/
private noncomputable def decompFromTreeTimeM {k : ℕ} (G' T : SimpleGraph (Fin k))
    [DecidableRel G'.Adj] [DecidableRel T.Adj] (hT : T.IsTree) : TimeM ℕ (List (Biclique G')) := do
  let σ ← orderingOfSpanningTreeTimeM T hT
  let σ' : Fin k ≃ Fin k := (Fin.castOrderIso (Fintype.card_fin k)).symm.toEquiv.trans σ
  buildBicliqueDecompTimeM G' σ'

private lemma decompFromTreeTimeM_spec {k : ℕ} (G' T : SimpleGraph (Fin k))
    [DecidableRel G'.Adj] [DecidableRel T.Adj] (hT : T.IsTree) :
    (decompFromTreeTimeM G' T hT).time ≤ k + 10 * k * k ∧
      IsBicliqueDecomposition (decompFromTreeTimeM G' T hT).ret ∧
      bicliqueCoverSize (decompFromTreeTimeM G' T hT).ret ≤
        3 * (spanningTreeHammingWeight G' T + k) * Nat.clog 2 k := by
  have hord := orderingOfSpanningTreeTimeM_spec G' T hT
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  set σ := (orderingOfSpanningTreeTimeM T hT).ret
  set σ' : Fin k ≃ Fin k := (Fin.castOrderIso (Fintype.card_fin k)).symm.toEquiv.trans σ
  refine ⟨?_, ?_, ?_⟩
  · simp only [decompFromTreeTimeM, TimeM.time_bind]
    have h1 : (orderingOfSpanningTreeTimeM T hT).time = k := hord.1.trans hcard
    have h2 : (buildBicliqueDecompTimeM G' σ').time ≤ 10 * k * k :=
      buildBicliqueDecompTimeM_time_le G' σ'
    change (orderingOfSpanningTreeTimeM T hT).time + (buildBicliqueDecompTimeM G' σ').time ≤ _
    omega
  · simp only [decompFromTreeTimeM, TimeM.ret_bind, buildBicliqueDecompTimeM_ret]
    exact bicliqueDecompOfOrdering_isBicliqueDecomposition G' σ'
  · simp only [decompFromTreeTimeM, TimeM.ret_bind, buildBicliqueDecompTimeM_ret]
    have hsz := bicliqueDecompOfOrdering_size_le G' σ'
    have hsum_eq : ∑ v : Fin k, intervalCount G' σ' v = ∑ v : Fin k, intervalCount G' σ v :=
      Finset.sum_congr rfl fun v _ ↦ intervalCount_cast_equiv G' σ v
    rw [hsum_eq] at hsz
    have hsum_le : ∑ v : Fin k, intervalCount G' σ v ≤ spanningTreeHammingWeight G' T + k := by
      have := hord.2; omega
    exact hsz.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hsum_le))

/-- Canonical Finset of non-isolated vertices of `G : SimpleGraph (Fin n)`. -/
private noncomputable def nonIsoFinset {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun u ↦ ∃ v : Fin n, G.Adj u v

/-- Canonical order-embedding of `Fin (nonIsoFinset G).card` into `Fin n`. -/
private noncomputable def nonIsoEmb {n : ℕ} (G : SimpleGraph (Fin n)) :
    Fin (nonIsoFinset G).card ↪ Fin n :=
  ⟨fun i ↦ ((nonIsoFinset G).orderIsoOfFin rfl i).1,
   fun _ _ h ↦ ((nonIsoFinset G).orderIsoOfFin rfl).injective (Subtype.ext h)⟩

/-- Induced subgraph of `G` on its non-isolated vertices, indexed by `Fin (nonIsoFinset G).card`. -/
private noncomputable def nonIsoSubgraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    SimpleGraph (Fin (nonIsoFinset G).card) where
  Adj i j := G.Adj (nonIsoEmb G i) (nonIsoEmb G j)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩

/-- Lift a biclique decomposition of `nonIsoSubgraph G` back to `G`. -/
private noncomputable def liftNonIsoBicliques {n : ℕ} (G : SimpleGraph (Fin n))
    (ℬ : List (Biclique (nonIsoSubgraph G))) : List (Biclique G) :=
  liftEmbBicliques (nonIsoEmb G) (fun _ _ h ↦ h) ℬ

private lemma liftNonIsoBicliques_size {n : ℕ} (G : SimpleGraph (Fin n))
    (ℬ : List (Biclique (nonIsoSubgraph G))) :
    bicliqueCoverSize (liftNonIsoBicliques G ℬ) = bicliqueCoverSize ℬ :=
  liftEmbBicliques_size (nonIsoEmb G) (fun _ _ h ↦ h) ℬ

/-- **`O(n ^ 2 * log n)` randomized biclique-decomposition algorithm (`thm:alg`,
`main.tex:478-487`, and `thm:main`, `main.tex:213-220`)**:
1. Scans `G` in `n ^ 2` ticks to restrict to the `k` non-isolated vertices `nonIsoSubgraph G`.
2. If `k < 2`, returns `[]` deterministically (`G` is edgeless).
3. If `2 ≤ k` and `k ^ 3 ≤ n ^ 2`, computes the exact Hamming MST on `nonIsoSubgraph G` via
   `primMSTTimeM` in `O(k ^ 3) = O(n ^ 2)` ticks, runs DFS preorder + dyadic interval
   decomposition, and lifts.
4. If `2 ≤ k` and `n ^ 2 < k ^ 3`, runs two independent `1 / 3`-approximate Hamming MST calls via
   `approxHammingMSTAlg`, picks the tree of smaller exact Hamming weight (failure probability
   `≤ (1 / k) ^ 2 ≤ 1 / n`), runs DFS preorder + dyadic interval decomposition, and lifts. -/
noncomputable def bicliqueDecompAlg {n : ℕ} (G : SimpleGraph (Fin n)) :
    PMF (TimeM ℕ (List (Biclique G))) := by
  classical
  let k := (nonIsoFinset G).card
  let G' := nonIsoSubgraph G
  exact if hk2 : k < 2 then
    PMF.pure (do TimeM.tick (n * n); pure [])
  else if hk3 : k ^ 3 ≤ n ^ 2 then
    let mPrim := primMSTTimeM (by omega : 1 ≤ k)
      (fun u v ↦ (neighborhoodHammingDist G' u v : ℝ))
    let hT : mPrim.ret.IsTree := (primMSTTimeM_spec (by omega : 1 ≤ k)
      (fun u v ↦ (neighborhoodHammingDist G' u v : ℝ))
      (fun u v ↦ by rw [neighborhoodHammingDist_comm])).1
    PMF.pure (do
      TimeM.tick (n * n + k ^ 3 + mPrim.time)
      let ℬ' ← decompFromTreeTimeM G' mPrim.ret hT
      pure (liftNonIsoBicliques G ℬ'))
  else
    let base := approxHammingMSTAlg (by omega : 2 ≤ k) (adjBoolVec G') (1 / 3)
    base.bind fun m₁ ↦ base.map fun m₂ ↦ do
      TimeM.tick (n * n)
      let T₁ ← m₁
      let T₂ ← m₂
      TimeM.tick (2 * k * k)
      let Tbest : {T : SimpleGraph (Fin k) // T.IsTree} :=
        if h₁ : T₁.IsTree then
          if h₂ : T₂.IsTree then
            if spanningTreeHammingWeight G' T₁ ≤ spanningTreeHammingWeight G' T₂ then
              ⟨T₁, h₁⟩
            else
              ⟨T₂, h₂⟩
          else ⟨T₁, h₁⟩
        else if h₂ : T₂.IsTree then ⟨T₂, h₂⟩
        else ⟨starTreeFin (by omega : 1 ≤ k), starTreeFin_isTree (by omega : 1 ≤ k)⟩
      let ℬ' ← decompFromTreeTimeM G' Tbest.1 Tbest.2
      pure (liftNonIsoBicliques G ℬ')

/-- **Theorem `thm:alg`** (`main.tex:478-487`): there exist universal constants `C_time, C_size > 0`
such that for every `n ≥ 2` and every `n`-vertex graph `G`, `bicliqueDecompAlg G`:
1. always runs in deterministic time at most `C_time * n ^ 2 * log n` ticks, and
2. outputs a biclique decomposition `ℬ` of `G` with
   `bicliqueCoverSize ℬ ≤ C_size * totalContiguity G * log n`,
   with failure probability at most `1 / n`. -/
theorem bicliqueDecompAlg_timeM :
    ∃ C_time C_size : ℝ, 0 < C_time ∧ 0 < C_size ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ (G : SimpleGraph (Fin n)),
        (∀ m ∈ (bicliqueDecompAlg G).support,
          (m.time : ℝ) ≤ C_time * (n : ℝ) ^ 2 * Real.log (n : ℝ)) ∧
        (bicliqueDecompAlg G).toOuterMeasure
          {m | ¬ (IsBicliqueDecomposition m.ret ∧
            (bicliqueCoverSize m.ret : ℝ) ≤
              C_size * (totalContiguity G : ℝ) * Real.log (n : ℝ))} ≤
          ENNReal.ofReal (1 / (n : ℝ)) := by
  classical
  obtain ⟨C₀, hC₀, hMST⟩ := approxHammingMST_timeM
  refine ⟨18 * C₀ + 32, 60, by positivity, by norm_num, fun {n} hn G ↦ ?_⟩
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set nonIso := nonIsoFinset G
  set k := nonIso.card
  set emb := nonIsoEmb G
  set G' := nonIsoSubgraph G
  have hk_le_n : k ≤ n := by
    have := Finset.card_le_univ nonIso
    simpa [k] using this
  have hmem_nonIso : ∀ u : Fin n, u ∈ nonIso ↔ ∃ v : Fin n, G.Adj u v := fun u ↦ by
    simp [nonIso, nonIsoFinset]
  have hsurj : ∀ u v, G.Adj u v → (∃ i, emb i = u) ∧ (∃ j, emb j = v) := fun u v huv ↦ by
    have hu : u ∈ nonIso := (hmem_nonIso u).mpr ⟨v, huv⟩
    have hv : v ∈ nonIso := (hmem_nonIso v).mpr ⟨u, huv.symm⟩
    refine ⟨⟨(nonIso.orderIsoOfFin rfl).symm ⟨u, hu⟩, ?_⟩,
      ⟨(nonIso.orderIsoOfFin rfl).symm ⟨v, hv⟩, ?_⟩⟩
    · change (nonIso.orderIsoOfFin rfl ((nonIso.orderIsoOfFin rfl).symm ⟨u, hu⟩)).1 = u; simp
    · change (nonIso.orderIsoOfFin rfl ((nonIso.orderIsoOfFin rfl).symm ⟨v, hv⟩)).1 = v; simp
  have hG'_noiso : ∀ i : Fin k, ∃ j : Fin k, G'.Adj i j := fun i ↦ by
    have hi : emb i ∈ nonIso := (nonIso.orderIsoOfFin rfl i).2
    obtain ⟨v, hv⟩ := (hmem_nonIso (emb i)).mp hi
    obtain ⟨_, ⟨j, rfl⟩⟩ := hsurj (emb i) v hv
    exact ⟨j, hv⟩
  have hG'_iso : G' ≃g G.induce (nonIso : Set (Fin n)) :=
    { toEquiv := (nonIso.orderIsoOfFin rfl).toEquiv
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have htG'_le : totalContiguity G' ≤ totalContiguity G :=
    (totalContiguity_iso hG'_iso).trans_le (totalContiguity_induce_le G (nonIso : Set (Fin n)))
  have hk_le_tG' : k ≤ totalContiguity G' := by
    simpa using card_le_totalContiguity_of_no_isolated G' hG'_noiso
  unfold bicliqueDecompAlg
  dsimp only
  split_ifs with hk2 hk3
  · -- Case 1: `k < 2`, so `G` has no edges.
    have hk2' : k < 2 := hk2
    constructor
    · intro m hm
      rw [PMF.support_pure, Set.mem_singleton_iff] at hm
      subst hm
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, Nat.cast_mul]
      have hsq : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 := by ring
      rw [hsq]
      have hcoeff : (1 : ℝ) ≤ (18 * C₀ + 32) * Real.log (n : ℝ) := by nlinarith
      nlinarith [sq_nonneg (n : ℝ)]
    · rw [PMF.toOuterMeasure_pure_apply]
      have hgood : IsBicliqueDecomposition ([] : List (Biclique G)) ∧
          (bicliqueCoverSize ([] : List (Biclique G)) : ℝ) ≤
            60 * (totalContiguity G : ℝ) * Real.log (n : ℝ) := by
        refine ⟨(isBicliqueDecomposition_iff _).mpr fun u v huv ↦ ?_, by
          simp only [bicliqueCoverSize_nil, Nat.cast_zero]; positivity⟩
        have hu : u ∈ nonIso := (hmem_nonIso u).mpr ⟨v, huv⟩
        have hv : v ∈ nonIso := (hmem_nonIso v).mpr ⟨u, huv.symm⟩
        have h2 : 2 ≤ k := Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv.ne⟩
        omega
      have hnot : (do TimeM.tick (n * n); pure ([] : List (Biclique G))) ∉
          {m : TimeM ℕ (List (Biclique G)) | ¬ (IsBicliqueDecomposition m.ret ∧
            (bicliqueCoverSize m.ret : ℝ) ≤ 60 * (totalContiguity G : ℝ) * Real.log (n : ℝ))} := by
        simpa using hgood
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      exact zero_le
  · -- Case 2: `2 ≤ k` and `k ^ 3 ≤ n ^ 2` (exact Prim MST).
    have hk2' : ¬ k < 2 := hk2
    have hk3' : k ^ 3 ≤ n ^ 2 := hk3
    have hk_ge1 : 1 ≤ k := by omega
    have : Nonempty (Fin k) := ⟨⟨0, hk_ge1⟩⟩
    set mPrim := primMSTTimeM hk_ge1 (fun u v ↦ (neighborhoodHammingDist G' u v : ℝ))
    have hspec_prim := primMSTTimeM_spec hk_ge1
      (fun u v ↦ (neighborhoodHammingDist G' u v : ℝ))
      (fun u v ↦ by rw [neighborhoodHammingDist_comm])
    have hTprim_wt : spanningTreeHammingWeight G' mPrim.ret ≤ 2 * totalContiguity G' := by
      obtain ⟨Topt, hTopt_tree, hTopt_wt⟩ := exists_minSpanningTreeHammingWeight G'
      have hle_R := hspec_prim.2 Topt hTopt_tree
      have hgr : ∀ T : SimpleGraph (Fin k),
          graphRealWeight (fun u v ↦ (neighborhoodHammingDist G' u v : ℝ))
            (fun u v ↦ by rw [neighborhoodHammingDist_comm]) T =
            (spanningTreeHammingWeight G' T : ℝ) := fun T ↦ by
        rw [spanningTreeHammingWeight_eq, graphRealWeight_eq, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ u v => simp
      rw [hgr mPrim.ret, hgr Topt] at hle_R
      have hle_nat : spanningTreeHammingWeight G' mPrim.ret ≤
          spanningTreeHammingWeight G' Topt := by exact_mod_cast hle_R
      rw [hTopt_wt] at hle_nat
      exact hle_nat.trans (minSpanningTreeHammingWeight_le_two_mul_totalContiguity G')
    have hdec_spec := decompFromTreeTimeM_spec G' mPrim.ret hspec_prim.1
    constructor
    · intro m hm
      rw [PMF.support_pure, Set.mem_singleton_iff] at hm
      subst hm
      have hpt : mPrim.time ≤ 2 * k ^ 2 := primMSTTimeM_time_le hk_ge1 _
      have htot_nat :
          (do
              TimeM.tick (n * n + k ^ 3 + mPrim.time)
              let ℬ' ← decompFromTreeTimeM G' mPrim.ret hspec_prim.1
              pure (liftNonIsoBicliques G ℬ')).time ≤ 15 * n ^ 2 := by
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        have hk2_le : k * k ≤ n ^ 2 := by
          have : k * k ≤ n * n := Nat.mul_le_mul hk_le_n hk_le_n
          nlinarith
        have hk_le_sq : k ≤ n ^ 2 := by nlinarith
        have hdt := hdec_spec.1
        nlinarith
      have htotR : ((do
              TimeM.tick (n * n + k ^ 3 + mPrim.time)
              let ℬ' ← decompFromTreeTimeM G' mPrim.ret hspec_prim.1
              pure (liftNonIsoBicliques G ℬ')).time : ℝ) ≤ 15 * (n : ℝ) ^ 2 := by
        exact_mod_cast htot_nat
      have hcoeff : (15 : ℝ) ≤ (18 * C₀ + 32) * Real.log (n : ℝ) := by nlinarith
      nlinarith [sq_nonneg (n : ℝ)]
    · rw [PMF.toOuterMeasure_pure_apply]
      have hgood :
          IsBicliqueDecomposition (liftNonIsoBicliques G
            (decompFromTreeTimeM G' mPrim.ret hspec_prim.1).ret) ∧
          (bicliqueCoverSize (liftNonIsoBicliques G
            (decompFromTreeTimeM G' mPrim.ret hspec_prim.1).ret) : ℝ) ≤
            60 * (totalContiguity G : ℝ) * Real.log (n : ℝ) := by
        refine ⟨liftEmbBicliques_isBicliqueDecomposition emb (fun _ _ ↦ Iff.rfl) hsurj
          hdec_spec.2.1, ?_⟩
        rw [liftNonIsoBicliques_size]
        have hsz_nat : bicliqueCoverSize (decompFromTreeTimeM G' mPrim.ret hspec_prim.1).ret ≤
            9 * totalContiguity G * Nat.clog 2 n := by
          calc bicliqueCoverSize (decompFromTreeTimeM G' mPrim.ret hspec_prim.1).ret
              ≤ 3 * (spanningTreeHammingWeight G' mPrim.ret + k) * Nat.clog 2 k := hdec_spec.2.2
            _ ≤ 3 * (3 * totalContiguity G) * Nat.clog 2 n :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) (Nat.clog_mono_right 2 hk_le_n)
            _ = 9 * totalContiguity G * Nat.clog 2 n := by ring
        have hszR : (bicliqueCoverSize (decompFromTreeTimeM G' mPrim.ret hspec_prim.1).ret : ℝ) ≤
            9 * (totalContiguity G : ℝ) * (Nat.clog 2 n : ℝ) := by exact_mod_cast hsz_nat
        have hcl := nat_clog_two_le_four_mul_log hn
        have ht0 : (0 : ℝ) ≤ (totalContiguity G : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hnot :
          (do
              TimeM.tick (n * n + k ^ 3 + mPrim.time)
              let ℬ' ← decompFromTreeTimeM G' mPrim.ret hspec_prim.1
              pure (liftNonIsoBicliques G ℬ')) ∉
          {m : TimeM ℕ (List (Biclique G)) | ¬ (IsBicliqueDecomposition m.ret ∧
            (bicliqueCoverSize m.ret : ℝ) ≤ 60 * (totalContiguity G : ℝ) * Real.log (n : ℝ))} := by
        simpa using hgood
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      exact zero_le
  · -- Case 3: `2 ≤ k` and `n ^ 2 < k ^ 3` (two independent approximate Hamming MST calls).
    have hk2' : ¬ k < 2 := hk2
    have hk3' : ¬ k ^ 3 ≤ n ^ 2 := hk3
    have hk_ge2 : 2 ≤ k := by omega
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    obtain ⟨htime_k, hprob_k⟩ :=
      hMST hk_ge2 (adjBoolVec G') (ε := 1 / 3) (by norm_num) (by norm_num)
    let base := approxHammingMSTAlg hk_ge2 (adjBoolVec G') (1 / 3)
    have hlog_k_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hk_le_n)
    have hk_le_nR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le_n
    have hlog_k_pos : 0 ≤ Real.log (k : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    constructor
    · intro m hm
      rw [PMF.mem_support_bind_iff] at hm
      obtain ⟨m₁, hm₁, hm'⟩ := hm
      rw [PMF.mem_support_map_iff] at hm'
      obtain ⟨m₂, hm₂, rfl⟩ := hm'
      have ht1 := htime_k m₁ hm₁
      have ht2 := htime_k m₂ hm₂
      have hdiv : C₀ * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ((1 / 3 : ℝ) ^ 2) =
          9 * C₀ * (k : ℝ) ^ 2 * Real.log (k : ℝ) := by ring
      rw [hdiv] at ht1 ht2
      have hk2log : (k : ℝ) ^ 2 * Real.log (k : ℝ) ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
        have hsq : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul hsq hlog_k_le hlog_k_pos (by positivity)
      set Tbest : {T : SimpleGraph (Fin k) // T.IsTree} :=
        if h₁ : m₁.ret.IsTree then
          if h₂ : m₂.ret.IsTree then
            if spanningTreeHammingWeight G' m₁.ret ≤ spanningTreeHammingWeight G' m₂.ret then
              ⟨m₁.ret, h₁⟩
            else
              ⟨m₂.ret, h₂⟩
          else ⟨m₁.ret, h₁⟩
        else if h₂ : m₂.ret.IsTree then ⟨m₂.ret, h₂⟩
        else ⟨starTreeFin (by omega : 1 ≤ k), starTreeFin_isTree (by omega : 1 ≤ k)⟩
      have hdt := (decompFromTreeTimeM_spec G' Tbest.1 Tbest.2).1
      have htot_eq :
          ((do
              TimeM.tick (n * n)
              let T₁ ← m₁
              let T₂ ← m₂
              TimeM.tick (2 * k * k)
              let Tbest' : {T : SimpleGraph (Fin k) // T.IsTree} :=
                if h₁ : T₁.IsTree then
                  if h₂ : T₂.IsTree then
                    if spanningTreeHammingWeight G' T₁ ≤ spanningTreeHammingWeight G' T₂ then
                      ⟨T₁, h₁⟩
                    else
                      ⟨T₂, h₂⟩
                  else ⟨T₁, h₁⟩
                else if h₂ : T₂.IsTree then ⟨T₂, h₂⟩
                else ⟨starTreeFin (by omega : 1 ≤ k), starTreeFin_isTree (by omega : 1 ≤ k)⟩
              let ℬ' ← decompFromTreeTimeM G' Tbest'.1 Tbest'.2
              pure (liftNonIsoBicliques G ℬ')).time : ℝ) ≤
          (m₁.time : ℝ) + (m₂.time : ℝ) + 14 * (n : ℝ) ^ 2 := by
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        have hbound_nat : n * n + (m₁.time + (m₂.time +
            (2 * k * k + (decompFromTreeTimeM G' Tbest.1 Tbest.2).time))) ≤
            m₁.time + m₂.time + 14 * n ^ 2 := by
          have hk2_le : k * k ≤ n ^ 2 := by
            have : k * k ≤ n * n := Nat.mul_le_mul hk_le_n hk_le_n
            nlinarith
          have hk_le_sq : k ≤ n ^ 2 := by nlinarith
          nlinarith
        exact_mod_cast hbound_nat
      have h14 : (14 : ℝ) * (n : ℝ) ^ 2 ≤ 32 * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
        nlinarith [sq_nonneg (n : ℝ)]
      nlinarith
    · let BadSingle : Set (TimeM ℕ (SimpleGraph (Fin k))) :=
        {m | ¬ (m.ret.IsTree ∧
          (hammingTreeWeight (adjBoolVec G') m.ret : ℝ) ≤
            ((1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ))) *
              (minHammingMSTWeight (adjBoolVec G') : ℝ))}
      have hpair := pmf_bind_map_toOuterMeasure_le_mul base base
        (fun m₁ m₂ ↦ (do
          TimeM.tick (n * n)
          let T₁ ← m₁
          let T₂ ← m₂
          TimeM.tick (2 * k * k)
          let Tbest : {T : SimpleGraph (Fin k) // T.IsTree} :=
            if h₁ : T₁.IsTree then
              if h₂ : T₂.IsTree then
                if spanningTreeHammingWeight G' T₁ ≤ spanningTreeHammingWeight G' T₂ then
                  ⟨T₁, h₁⟩
                else
                  ⟨T₂, h₂⟩
              else ⟨T₁, h₁⟩
            else if h₂ : T₂.IsTree then ⟨T₂, h₂⟩
            else ⟨starTreeFin (by omega : 1 ≤ k), starTreeFin_isTree (by omega : 1 ≤ k)⟩
          let ℬ' ← decompFromTreeTimeM G' Tbest.1 Tbest.2
          pure (liftNonIsoBicliques G ℬ')))
        {m | ¬ (IsBicliqueDecomposition m.ret ∧
          (bicliqueCoverSize m.ret : ℝ) ≤
            60 * (totalContiguity G : ℝ) * Real.log (n : ℝ))}
        BadSingle BadSingle ?_
      · have hprob_prod :
            base.toOuterMeasure BadSingle * base.toOuterMeasure BadSingle ≤
              ENNReal.ofReal (1 / (n : ℝ)) := by
          calc base.toOuterMeasure BadSingle * base.toOuterMeasure BadSingle
              ≤ ENNReal.ofReal (1 / (k : ℝ)) * ENNReal.ofReal (1 / (k : ℝ)) :=
                mul_le_mul' hprob_k hprob_k
            _ = ENNReal.ofReal ((1 / (k : ℝ)) * (1 / (k : ℝ))) :=
                (ENNReal.ofReal_mul (by positivity)).symm
            _ ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
                apply ENNReal.ofReal_le_ofReal
                have hk_sq_ge : n ≤ k * k := by
                  have hlt : n ^ 2 < k ^ 3 := by omega
                  have h6 : n ^ 3 < (k * k) ^ 3 := by
                    have h1 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
                    have h2 : n ^ 4 = (n ^ 2) ^ 2 := by ring
                    have h3 : (n ^ 2) ^ 2 < (k ^ 3) ^ 2 :=
                      Nat.pow_lt_pow_left hlt (by norm_num)
                    have h4 : (k ^ 3) ^ 2 = (k * k) ^ 3 := by ring
                    omega
                  by_contra hlt2
                  push Not at hlt2
                  have : (k * k) ^ 3 < n ^ 3 := Nat.pow_lt_pow_left hlt2 (by norm_num)
                  omega
                have hk_sqR : (n : ℝ) ≤ (k : ℝ) * (k : ℝ) := by exact_mod_cast hk_sq_ge
                rw [one_div_mul_one_div, one_div_le_one_div (by positivity) hn_pos]
                exact hk_sqR
        exact hpair.trans hprob_prod
      · intro m₁ m₂ hbad
        have hok_of_tree : ∀ (T : SimpleGraph (Fin k)) (hT : T.IsTree),
            spanningTreeHammingWeight G' T ≤ 2 * minSpanningTreeHammingWeight G' →
            IsBicliqueDecomposition (liftNonIsoBicliques G
              (decompFromTreeTimeM G' T hT).ret) ∧
            (bicliqueCoverSize (liftNonIsoBicliques G
              (decompFromTreeTimeM G' T hT).ret) : ℝ) ≤
              60 * (totalContiguity G : ℝ) * Real.log (n : ℝ) := by
          intro T hT hwt
          have hds := decompFromTreeTimeM_spec G' T hT
          refine ⟨liftEmbBicliques_isBicliqueDecomposition emb (fun _ _ ↦ Iff.rfl) hsurj hds.2.1,
            ?_⟩
          rw [liftNonIsoBicliques_size]
          have hub := minSpanningTreeHammingWeight_le_two_mul_totalContiguity G'
          have hsz_nat : bicliqueCoverSize (decompFromTreeTimeM G' T hT).ret ≤
              15 * totalContiguity G * Nat.clog 2 n := by
            calc bicliqueCoverSize (decompFromTreeTimeM G' T hT).ret
                ≤ 3 * (spanningTreeHammingWeight G' T + k) * Nat.clog 2 k := hds.2.2
              _ ≤ 3 * (5 * totalContiguity G) * Nat.clog 2 n :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) (Nat.clog_mono_right 2 hk_le_n)
              _ = 15 * totalContiguity G * Nat.clog 2 n := by ring
          have hszR : (bicliqueCoverSize (decompFromTreeTimeM G' T hT).ret : ℝ) ≤
              15 * (totalContiguity G : ℝ) * (Nat.clog 2 n : ℝ) := by exact_mod_cast hsz_nat
          have hcl := nat_clog_two_le_four_mul_log hn
          have ht0 : (0 : ℝ) ≤ (totalContiguity G : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hratio : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 := by norm_num
        have hgood_extract : ∀ m : TimeM ℕ (SimpleGraph (Fin k)),
            (m.ret.IsTree ∧
              (hammingTreeWeight (adjBoolVec G') m.ret : ℝ) ≤
                ((1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ))) *
                  (minHammingMSTWeight (adjBoolVec G') : ℝ)) →
            m.ret.IsTree ∧
              spanningTreeHammingWeight G' m.ret ≤ 2 * minSpanningTreeHammingWeight G' := by
          intro m hm
          rw [hratio, hammingTreeWeight_adjBoolVec_eq, minHammingMSTWeight_adjBoolVec_eq] at hm
          exact ⟨hm.1, by exact_mod_cast hm.2⟩
        constructor
        · intro h1_ok
          obtain ⟨hT1, hW1⟩ := hgood_extract m₁ h1_ok
          apply hbad
          simp only [TimeM.ret_bind, TimeM.ret_pure, hT1, ↓reduceDIte]
          split_ifs with hT2 hle
          · exact hok_of_tree m₁.ret hT1 hW1
          · exact hok_of_tree m₂.ret hT2 (by omega)
          · exact hok_of_tree m₁.ret hT1 hW1
        · intro h2_ok
          obtain ⟨hT2, hW2⟩ := hgood_extract m₂ h2_ok
          apply hbad
          simp only [TimeM.ret_bind, TimeM.ret_pure, hT2, ↓reduceDIte]
          split_ifs with hT1 hle
          · exact hok_of_tree m₁.ret hT1 (hle.trans hW2)
          · exact hok_of_tree m₂.ret hT2 hW2
          · exact hok_of_tree m₂.ret hT2 hW2

/-- **Theorem `thm:main` (polynomial neighborhood complexity)** (`main.tex:213-217`):
for any `c > 0` and `d > 1`, the `O(n ^ 2 * log n)`-time randomized algorithm `bicliqueDecompAlg`
computes, for every `n`-vertex graph `G` (`n ≥ 2`) with `η_G(m) ≤ c * m ^ d`, a biclique
decomposition of size `O(n ^ (2 - 1 / d) * log n)` with failure probability at most `1 / n`. -/
theorem main_bicliqueDecomp_poly_timeM {c d : ℝ} (hc : 0 < c) (hd : 1 < d) :
    ∃ C_time C_size : ℝ, 0 < C_time ∧ 0 < C_size ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ (G : SimpleGraph (Fin n)),
        HasPolyNeighborhoodComplexity G c d →
        (∀ m ∈ (bicliqueDecompAlg G).support,
          (m.time : ℝ) ≤ C_time * (n : ℝ) ^ 2 * Real.log (n : ℝ)) ∧
        (bicliqueDecompAlg G).toOuterMeasure
          {m | ¬ (IsBicliqueDecomposition m.ret ∧
            (bicliqueCoverSize m.ret : ℝ) ≤
              C_size * (n : ℝ) ^ (2 - 1 / d) * Real.log (n : ℝ))} ≤
          ENNReal.ofReal (1 / (n : ℝ)) := by
  obtain ⟨C_time, C_alg, hCt, hCa, halg⟩ := bicliqueDecompAlg_timeM
  obtain ⟨c', hc', hcont⟩ := contiguity_le_of_polyNeighborhoodComplexity hc hd
  refine ⟨C_time, C_alg * c', hCt, by positivity, fun {n} hn G hpoly ↦ ?_⟩
  obtain ⟨htime, hprob⟩ := halg hn G
  refine ⟨htime, (PMF.toOuterMeasure _).mono (fun m hm ↦ ?_) |>.trans hprob⟩
  intro ⟨hdec, hsize⟩
  apply hm
  refine ⟨hdec, hsize.trans ?_⟩
  have hℓ := hcont G (by simpa using (by omega : 1 ≤ n)) hpoly
  rw [Fintype.card_fin] at hℓ
  have ht_le : (totalContiguity G : ℝ) ≤ (n : ℝ) * (contiguity G : ℝ) := by
    have := totalContiguity_le_card_mul_contiguity G
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hpow : (n : ℝ) * (n : ℝ) ^ (1 - 1 / d) = (n : ℝ) ^ (2 - 1 / d) := by
    calc (n : ℝ) * (n : ℝ) ^ (1 - 1 / d)
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 - 1 / d) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 + (1 - 1 / d)) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ (2 - 1 / d) := by ring_nf
  have ht_bd : (totalContiguity G : ℝ) ≤ c' * (n : ℝ) ^ (2 - 1 / d) := by
    calc (totalContiguity G : ℝ)
        ≤ (n : ℝ) * (contiguity G : ℝ) := ht_le
      _ ≤ (n : ℝ) * (c' * (n : ℝ) ^ (1 - 1 / d)) := mul_le_mul_of_nonneg_left hℓ hn_pos.le
      _ = c' * ((n : ℝ) * (n : ℝ) ^ (1 - 1 / d)) := by ring
      _ = c' * (n : ℝ) ^ (2 - 1 / d) := by rw [hpow]
  calc C_alg * (totalContiguity G : ℝ) * Real.log (n : ℝ)
      ≤ C_alg * (c' * (n : ℝ) ^ (2 - 1 / d)) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_bd hCa.le) hlog_nn
    _ = C_alg * c' * (n : ℝ) ^ (2 - 1 / d) * Real.log (n : ℝ) := by ring

/-- **Theorem `thm:main` (linear neighborhood complexity)** (`main.tex:213-218`):
for any `c > 0`, the `O(n ^ 2 * log n)`-time randomized algorithm `bicliqueDecompAlg` computes,
for every `n`-vertex graph `G` (`n ≥ 2`) with `η_G(m) ≤ c * m`, a biclique decomposition of size
`O(n * (log n) ^ 2)` with failure probability at most `1 / n`. -/
theorem main_bicliqueDecomp_linear_timeM {c : ℝ} (hc : 0 < c) :
    ∃ C_time C_size : ℝ, 0 < C_time ∧ 0 < C_size ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ (G : SimpleGraph (Fin n)),
        HasLinearNeighborhoodComplexity G c →
        (∀ m ∈ (bicliqueDecompAlg G).support,
          (m.time : ℝ) ≤ C_time * (n : ℝ) ^ 2 * Real.log (n : ℝ)) ∧
        (bicliqueDecompAlg G).toOuterMeasure
          {m | ¬ (IsBicliqueDecomposition m.ret ∧
            (bicliqueCoverSize m.ret : ℝ) ≤
              C_size * (n : ℝ) * (Real.log (n : ℝ)) ^ 2)} ≤
          ENNReal.ofReal (1 / (n : ℝ)) := by
  obtain ⟨C_time, C_alg, hCt, hCa, halg⟩ := bicliqueDecompAlg_timeM
  obtain ⟨c', hc', hcont⟩ := contiguity_le_of_linearNeighborhoodComplexity hc
  refine ⟨C_time, C_alg * c', hCt, by positivity, fun {n} hn G hlin ↦ ?_⟩
  obtain ⟨htime, hprob⟩ := halg hn G
  refine ⟨htime, (PMF.toOuterMeasure _).mono (fun m hm ↦ ?_) |>.trans hprob⟩
  intro ⟨hdec, hsize⟩
  apply hm
  refine ⟨hdec, hsize.trans ?_⟩
  have hℓ := hcont G (by simpa using hn) hlin
  rw [Fintype.card_fin] at hℓ
  have ht_le : (totalContiguity G : ℝ) ≤ (n : ℝ) * (contiguity G : ℝ) := by
    have := totalContiguity_le_card_mul_contiguity G
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have ht_bd : (totalContiguity G : ℝ) ≤ c' * (n : ℝ) * Real.log (n : ℝ) := by
    calc (totalContiguity G : ℝ)
        ≤ (n : ℝ) * (contiguity G : ℝ) := ht_le
      _ ≤ (n : ℝ) * (c' * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hℓ hn_pos.le
      _ = c' * (n : ℝ) * Real.log (n : ℝ) := by ring
  calc C_alg * (totalContiguity G : ℝ) * Real.log (n : ℝ)
      ≤ C_alg * (c' * (n : ℝ) * Real.log (n : ℝ)) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_bd hCa.le) hlog_nn
    _ = C_alg * c' * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring

end BicliqueDecompAlgorithm

end

end Papers.arxiv_2606_09785
