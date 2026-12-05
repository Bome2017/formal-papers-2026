module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
   Wang, Zhifei Yan, "Colour diversity in spanning structures under Dirac-type conditions",
   arXiv:2602.23801 (v1), https://arxiv.org/abs/2602.23801v1. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2602_23801.ColoringDefs
public import Papers.arxiv_2602_23801.ForestDefs
public import Papers.arxiv_2602_23801.PathForestTheorem

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2602_23801.PathForestReach

/-!
# Induced Path-Forests, Reservoir Connectors, and Cycle Merging

Structural splicing lemmas for Section 2.2 of `arXiv:2602.23801v1` (*Colour diversity in spanning
structures under Dirac-type conditions* by Xinbu Cheng, Xinqi Huang, Hong Liu, Bin Wang, and
Zhifei Yan), combining induced colorful path-forests outside an absorbed/reservoir vertex set `S`,
greedy reservoir connector selection, chain splicing of absorbed paths with path-forest components,
and Hamiltonian cycle closure.

## Main declarations

- **Induced path-forest extraction**:
  `Papers.arxiv_2602_23801.exists_induced_pathForest`.
- **Reservoir connector selection**:
  `Papers.arxiv_2602_23801.exists_reservoir_connectors`.
- **Chain endpoint indexing and splicing**: `Papers.arxiv_2602_23801.chainLeftPt`,
  `Papers.arxiv_2602_23801.chainRightPt`,
  `Papers.arxiv_2602_23801.chain_absorbed_and_paths`.
- **Hamiltonian cycle closure**:
  `Papers.arxiv_2602_23801.isHamiltonianCycle_cons_of_isPath_cover`.

## Source correspondence

- Section 2.2 (Proof of `\label{thm:main}`): induced path-forest extraction on `G[V \ (V(A) ∪ R)]`,
  greedy choice of distinct connectors `z_i ∈ N(y_i) ∩ N(x_{i+1}) ∩ R`, merging `A_U` with
  `P_1, …, P_T`, and closing the Hamilton cycle.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_23801

open SimpleGraph

/-! ### 1. Induced Subgraphs and Colorful Path-Forest Extraction -/

section InducedPathForest

private lemma induce_compl_card_and_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [Fintype ↑Sᶜ]
    [DecidableRel (G.induce Sᶜ).Adj] :
    S.ncard + Fintype.card ↑Sᶜ = Fintype.card V ∧
      ∀ v : ↑Sᶜ, G.degree v.1 ≤ (G.induce Sᶜ).degree v + S.ncard := by
  refine ⟨?_, fun v ↦ ?_⟩
  · have hsum := Set.ncard_add_ncard_compl S
    rwa [← Nat.card_coe_set_eq Sᶜ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hsum
  · rw [← G.ncard_neighborSet v.1, ← (G.induce Sᶜ).ncard_neighborSet v]
    have hSub : G.neighborSet v.1 ⊆
        (Subtype.val '' (G.induce Sᶜ).neighborSet v) ∪ S := fun u hu ↦ by
      by_cases huS : u ∈ S
      · exact .inr huS
      · exact .inl ⟨⟨u, huS⟩, hu, rfl⟩
    calc (G.neighborSet v.1).ncard
      _ ≤ ((Subtype.val '' (G.induce Sᶜ).neighborSet v) ∪ S).ncard :=
          Set.ncard_le_ncard hSub (Set.toFinite _)
      _ ≤ (Subtype.val '' (G.induce Sᶜ).neighborSet v).ncard + S.ncard :=
          Set.ncard_union_le _ _
      _ = ((G.induce Sᶜ).neighborSet v).ncard + S.ncard := by
          rw [Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma colorCount_pullback_le_walk {V α : Type*} (G : SimpleGraph V) (S : Set V)
    (χ : G.EdgeLabeling α) {T : ℕ} (P : PathForest (G.induce Sᶜ) T)
    {u₀ : V} (p : G.Walk u₀ u₀)
    (hEdges : ∀ (i : Fin T) (e : Sym2 V),
      e ∈ ((P.path i).map (Embedding.induce Sᶜ).toHom).edges → e ∈ p.edges) :
    subgraphColorCount P.toSubgraph (χ.pullback (Embedding.induce Sᶜ).toHom) ≤
      walkColorCount p χ := by
  let φ : G.induce Sᶜ →g G := (Embedding.induce Sᶜ).toHom
  have hSub : subgraphColorSet P.toSubgraph (χ.pullback φ) ⊆ walkColorSet p χ := by
    intro col hcol
    obtain ⟨e', he', rfl⟩ := mem_subgraphColorSet_iff.mp hcol
    obtain ⟨i, hi⟩ := P.mem_edgeSet_toSubgraph.mp he'
    rw [EdgeLabeling.pullback_apply, mem_walkColorSet_iff_mem_edges]
    refine ⟨φ.mapEdgeSet e', hEdges i _ ?_, rfl⟩
    rw [Walk.edges_map]
    exact List.mem_map_of_mem hi
  rw [subgraphColorCount_def, walkColorCount_def]
  exact Set.ncard_le_ncard hSub (finite_walkColorSet p χ)

/-- Extracting pairwise vertex-disjoint induced simple paths outside a reserved vertex set `S` in
a Dirac graph, preserving at least `c * |V| - (2 * D_rem + 4) * √|V|` distinct colors in any
closed walk containing all edges of those paths. -/
theorem exists_induced_pathForest {V α : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c ε D_rem : ℝ}
    (hc_eq : c = 1 / 2 + 2 * ε) (hc1 : c ≤ 1) (hε : 0 < ε)
    (hn20 : 20 ≤ Fintype.card V)
    (hdeg : ∀ v : V, c * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ))
    (χ : G.EdgeLabeling α) (hχ : G.IsProperEdgeColoring χ)
    (S : Set V)
    (hS_D : (S.ncard : ℝ) ≤ D_rem * Real.sqrt (Fintype.card V : ℝ))
    (hD_eps : D_rem * Real.sqrt (Fintype.card V : ℝ) ≤ (ε / 2) * (Fintype.card V : ℝ)) :
    ∃ (T : ℕ) (x y : Fin T → V) (Q : ∀ j : Fin T, G.Walk (x j) (y j)),
      1 ≤ T ∧
      (T : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) ∧
      (∀ j : Fin T, (Q j).IsPath) ∧
      (∀ (j : Fin T) (v : V), v ∈ (Q j).support → v ∈ Sᶜ) ∧
      (Pairwise fun i j ↦ Disjoint {v | v ∈ (Q i).support} {v | v ∈ (Q j).support}) ∧
      (∀ v ∈ Sᶜ, ∃ j : Fin T, v ∈ (Q j).support) ∧
      ∀ {u₀ : V} (p : G.Walk u₀ u₀),
        (∀ (j : Fin T) (e : Sym2 V), e ∈ (Q j).edges → e ∈ p.edges) →
        c * (Fintype.card V : ℝ) - (2 * D_rem + 4) * Real.sqrt (Fintype.card V : ℝ) ≤
          (walkColorCount p χ : ℝ) := by
  classical
  let n := Fintype.card V
  have hS_eps : (S.ncard : ℝ) ≤ (ε / 2) * (n : ℝ) := hS_D.trans hD_eps
  have hS_half : (S.ncard : ℝ) ≤ (n : ℝ) / 2 := by
    have : (ε / 2) * (n : ℝ) ≤ (n : ℝ) / 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  obtain ⟨hCardCompl, hDegInd⟩ := induce_compl_card_and_degree G S
  let G' := G.induce Sᶜ
  let emb : G' ↪g G := Embedding.induce Sᶜ
  let χ' : G'.EdgeLabeling α := χ.pullback emb.toHom
  have hχ' : G'.IsProperEdgeColoring χ' := hχ.pullback_of_injective emb.toHom emb.injective
  let n' := Fintype.card ↑Sᶜ
  have hn'_add : (S.ncard : ℝ) + (n' : ℝ) = (n : ℝ) := by exact_mod_cast hCardCompl
  have hn'_ge_half : (n : ℝ) / 2 ≤ (n' : ℝ) := by linarith
  have hn'5 : 5 ≤ n' := by
    have hn20R : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20
    exact_mod_cast (by linarith : (5 : ℝ) ≤ (n' : ℝ))
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by positivity
  let c' : ℝ := c - (S.ncard : ℝ) / (n' : ℝ)
  have hc'1 : 1 / 2 < c' := by
    have hdiv_le : (S.ncard : ℝ) / (n' : ℝ) ≤ ε := by
      rw [div_le_iff₀ hn'_pos]; nlinarith
    dsimp [c']; linarith
  have hc'2 : c' ≤ 1 := by
    have hdiv_nn : 0 ≤ (S.ncard : ℝ) / (n' : ℝ) := by positivity
    dsimp [c']; linarith
  have hdeg' : ∀ v : ↑Sᶜ, c' * (n' : ℝ) ≤ (G'.degree v : ℝ) := fun v ↦ by
    have hvG : c * (n : ℝ) ≤ (G.degree v.1 : ℝ) := hdeg v.1
    have hvInd : (G.degree v.1 : ℝ) ≤ (G'.degree v : ℝ) + (S.ncard : ℝ) := by
      exact_mod_cast hDegInd v
    have hc'n' : c' * (n' : ℝ) = c * (n' : ℝ) - (S.ncard : ℝ) := by
      dsimp [c']; rw [sub_mul, div_mul_cancel₀ _ hn'_pos.ne']
    nlinarith [Nat.cast_nonneg (α := ℝ) S.ncard]
  obtain ⟨T, P, hT1, hT_sqrt, hP_col⟩ :=
    exists_pathForest_sqrt_colorCount_ge G' hn'5 hc'1 hc'2 hdeg' χ' hχ'
  have hsqrt_le : Real.sqrt (n' : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) S.ncard])
  have hCol_ge : c * (n : ℝ) - (2 * D_rem + 4) * Real.sqrt (n : ℝ) ≤
      (subgraphColorCount P.toSubgraph χ' : ℝ) := by
    have hc'n' : c' * (n' : ℝ) = c * (n : ℝ) - (c + 1) * (S.ncard : ℝ) := by
      dsimp [c']
      rw [sub_mul, div_mul_cancel₀ _ hn'_pos.ne',
        show (n' : ℝ) = (n : ℝ) - (S.ncard : ℝ) by linarith]
      ring
    have hS_mul : (c + 1) * (S.ncard : ℝ) ≤ 2 * D_rem * Real.sqrt (n : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) S.ncard]
    change c' * (n' : ℝ) - 4 * Real.sqrt (n' : ℝ) ≤
      (subgraphColorCount P.toSubgraph χ' : ℝ) at hP_col
    linarith
  refine ⟨T, fun j ↦ emb.toHom (P.startPt j), fun j ↦ emb.toHom (P.endPt j),
    fun j ↦ (P.path j).map emb.toHom, hT1, hT_sqrt.trans hsqrt_le,
    fun j ↦ (P.isPath j).map emb.injective, ?_, ?_, ?_, fun p hp ↦ ?_⟩
  · intro j v hv
    dsimp only at hv
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨u, _, rfl⟩ := hv
    exact u.2
  · intro i j hij
    rw [Set.disjoint_left]
    intro v hvi hvj
    dsimp only [Set.mem_ofPred_eq] at hvi hvj
    rw [Walk.support_map, List.mem_map] at hvi hvj
    obtain ⟨ui, hui, rfl⟩ := hvi
    obtain ⟨uj, huj, heq⟩ := hvj
    obtain rfl : uj = ui := emb.injective heq
    exact Set.disjoint_left.mp (P.disjoint_support hij) hui huj
  · intro v hv
    obtain ⟨j, hj⟩ := P.cover ⟨v, hv⟩
    refine ⟨j, ?_⟩
    dsimp only
    rw [Walk.support_map, List.mem_map]
    exact ⟨⟨v, hv⟩, hj, rfl⟩
  · have hNat := colorCount_pullback_le_walk G S χ P p hp
    have hReal : (subgraphColorCount P.toSubgraph χ' : ℝ) ≤ (walkColorCount p χ : ℝ) := by
      exact_mod_cast hNat
    exact hCol_ge.trans hReal

end InducedPathForest

/-! ### 2. Reservoir Connectors, Chain Splicing, and Cycle Closure -/

section CycleMerging

/-- Greedily selects `M` pairwise distinct reservoir connectors `z : Fin M → V` in `R` bridging
each pair `(leftPt k, rightPt k)` whenever every vertex pair has at least `M` common neighbors in
`R`. -/
theorem exists_reservoir_connectors {V : Type*} (G : SimpleGraph V)
    (R : Set V) {M : ℕ} (leftPt rightPt : Fin M → V)
    (hCN : ∀ u w : V, (M : ℝ) ≤ ((G.neighborSet u ∩ G.neighborSet w ∩ R).ncard : ℝ)) :
    ∃ z : Fin M → V,
      Function.Injective z ∧
      (∀ k : Fin M, z k ∈ R) ∧
      ∀ k : Fin M, G.Adj (leftPt k) (z k) ∧ G.Adj (z k) (rightPt k) := by
  suffices hrec : ∀ q : ℕ, (hq : q ≤ M) →
      ∃ z : Fin q → V, Function.Injective z ∧ (∀ k : Fin q, z k ∈ R) ∧
        ∀ k : Fin q, G.Adj (leftPt ⟨k.val, by omega⟩) (z k) ∧
          G.Adj (z k) (rightPt ⟨k.val, by omega⟩) from
    hrec M le_rfl
  intro q hq
  induction q with
  | zero => exact ⟨Fin.elim0, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
  | succ q ih =>
    obtain ⟨z, hz_inj, hzR, hz_adj⟩ := ih (Nat.le_of_succ_le hq)
    let CN : Set V := G.neighborSet (leftPt ⟨q, hq⟩) ∩ G.neighborSet (rightPt ⟨q, hq⟩) ∩ R
    let Used : Set V := Set.range z
    have hUsed_le : Used.ncard ≤ q := by
      rw [Set.ncard_range_of_injective hz_inj, Nat.card_fin]
    have hCN_gt : Used.ncard < CN.ncard := by
      have hM_le : M ≤ CN.ncard := by
        exact_mod_cast hCN (leftPt ⟨q, hq⟩) (rightPt ⟨q, hq⟩)
      omega
    have hDiff_ne : (CN \ Used).Nonempty := by
      by_contra hEmp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hEmp
      exact absurd (Set.ncard_le_ncard hEmp (Set.finite_range z)) (not_le_of_gt hCN_gt)
    obtain ⟨w, ⟨⟨hwL, hwR⟩, hwMemR⟩, hwNotUsed⟩ := hDiff_ne
    refine ⟨Fin.snoc z w, ?_,
      Fin.lastCases (by simpa using hwMemR) fun k ↦ by simpa using hzR k,
      Fin.lastCases (by simpa using ⟨hwL, hwR.symm⟩) fun k ↦ by simpa using hz_adj k⟩
    intro a b hab
    rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc] at hab
      exact congrArg Fin.castSucc (hz_inj hab)
    · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
      exact absurd ⟨i, hab⟩ hwNotUsed
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd ⟨j, hab.symm⟩ hwNotUsed
    · rfl

/-- Left endpoint to be bridged by connector `z_k` (`b₀` for `k = 0`, and `y_{k-1}` for
`k ≥ 1`). -/
def chainLeftPt {V : Type*} {T : ℕ} (b₀ : V) (y : Fin T → V) (k : Fin (T + 1)) : V :=
  if hk : k.val = 0 then b₀ else y ⟨k.val - 1, by omega⟩

lemma chainLeftPt_def {V : Type*} {T : ℕ} (b₀ : V) (y : Fin T → V) (k : Fin (T + 1)) :
    chainLeftPt b₀ y k = if hk : k.val = 0 then b₀ else y ⟨k.val - 1, by omega⟩ := (rfl)

theorem chainLeftPt_of_eq_zero {V : Type*} {T : ℕ} (b₀ : V) (y : Fin T → V) {k : Fin (T + 1)}
    (hk : k.val = 0) : chainLeftPt b₀ y k = b₀ := by
  rw [chainLeftPt_def]; simp [hk]

theorem chainLeftPt_of_ne_zero {V : Type*} {T : ℕ} (b₀ : V) (y : Fin T → V) {k : Fin (T + 1)}
    (hk : k.val ≠ 0) : chainLeftPt b₀ y k = y ⟨k.val - 1, by omega⟩ := by
  rw [chainLeftPt_def]; simp [hk]

/-- Right endpoint to be bridged by connector `z_k` (`x_k` for `k < T`, and `a₀` for
`k = T`). -/
def chainRightPt {V : Type*} {T : ℕ} (a₀ : V) (x : Fin T → V) (k : Fin (T + 1)) : V :=
  if hk : k.val < T then x ⟨k.val, hk⟩ else a₀

lemma chainRightPt_def {V : Type*} {T : ℕ} (a₀ : V) (x : Fin T → V) (k : Fin (T + 1)) :
    chainRightPt a₀ x k = if hk : k.val < T then x ⟨k.val, hk⟩ else a₀ := (rfl)

theorem chainRightPt_of_lt {V : Type*} {T : ℕ} (a₀ : V) (x : Fin T → V) {k : Fin (T + 1)}
    (hk : k.val < T) : chainRightPt a₀ x k = x ⟨k.val, hk⟩ := by
  rw [chainRightPt_def]; simp [hk]

theorem chainRightPt_of_not_lt {V : Type*} {T : ℕ} (a₀ : V) (x : Fin T → V) {k : Fin (T + 1)}
    (hk : ¬ k.val < T) : chainRightPt a₀ x k = a₀ := by
  rw [chainRightPt_def]; simp [hk]

/-- Concatenates the absorbed path `A_U` with the pairwise disjoint paths `Q j` (`j : Fin T`) via
the injective reservoir connectors `z : Fin (T + 1) → V` into a single simple path `H` from `a₀`
to `z T` containing every edge of every `Q j`. -/
theorem chain_absorbed_and_paths {V : Type*} {G : SimpleGraph V}
    {a₀ b₀ : V} (A_U : G.Walk a₀ b₀) (hAU_path : A_U.IsPath)
    {T : ℕ} (x y : Fin T → V) (Q : ∀ j : Fin T, G.Walk (x j) (y j))
    (hQ_path : ∀ j : Fin T, (Q j).IsPath)
    (hQ_disj : Pairwise fun i j ↦ Disjoint {v | v ∈ (Q i).support} {v | v ∈ (Q j).support})
    (z : Fin (T + 1) → V) (hz_inj : Function.Injective z)
    (hz_adj : ∀ k : Fin (T + 1),
      G.Adj (chainLeftPt b₀ y k) (z k) ∧ G.Adj (z k) (chainRightPt a₀ x k))
    (hAU_Q : ∀ j : Fin T, Disjoint {v | v ∈ A_U.support} {v | v ∈ (Q j).support})
    (hAU_z : ∀ k : Fin (T + 1), z k ∉ A_U.support)
    (hQ_z : ∀ (j : Fin T) (k : Fin (T + 1)), z k ∉ (Q j).support) :
    ∃ H : G.Walk a₀ (z ⟨T, Nat.lt_succ_self T⟩),
      H.IsPath ∧
      {v : V | v ∈ H.support} =
        {v | v ∈ A_U.support} ∪ (⋃ j : Fin T, {v | v ∈ (Q j).support}) ∪ Set.range z ∧
      ∀ (j : Fin T) (e : Sym2 V), e ∈ (Q j).edges → e ∈ H.edges := by
  suffices hrec : ∀ (k : ℕ) (hk : k < T + 1),
      ∃ Wk : G.Walk a₀ (z ⟨k, hk⟩),
        Wk.IsPath ∧
        (∀ v : V, v ∈ Wk.support ↔
          v ∈ A_U.support ∨
          (∃ j : Fin T, j.val < k ∧ v ∈ (Q j).support) ∨
          (∃ r : Fin (T + 1), r.val ≤ k ∧ v = z r)) ∧
        ∀ (j : Fin T), j.val < k → ∀ e ∈ (Q j).edges, e ∈ Wk.edges by
    obtain ⟨H, hHP, hHS, hHE⟩ := hrec T (Nat.lt_succ_self T)
    refine ⟨H, hHP, ?_, fun j e he ↦ hHE j j.isLt e he⟩
    ext v
    simp only [Set.mem_ofPred_eq, hHS, Set.mem_union, Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro (hvA | ⟨j, _, hvQ⟩ | ⟨r, _, rfl⟩)
      · exact .inl (.inl hvA)
      · exact .inl (.inr ⟨j, hvQ⟩)
      · exact .inr ⟨r, rfl⟩
    · rintro ((hvA | ⟨j, hvQ⟩) | ⟨r, rfl⟩)
      · exact .inl hvA
      · exact .inr (.inl ⟨j, j.isLt, hvQ⟩)
      · exact .inr (.inr ⟨r, Nat.le_of_lt_succ r.isLt, rfl⟩)
  intro k hk
  induction k with
  | zero =>
    have h0 : G.Adj b₀ (z ⟨0, hk⟩) := by
      have h := (hz_adj ⟨0, hk⟩).1
      rwa [chainLeftPt_of_eq_zero _ _ rfl] at h
    refine ⟨A_U.concat h0, hAU_path.concat (hAU_z ⟨0, hk⟩) h0, fun v ↦ ?_,
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    constructor
    · rintro (hvA | rfl)
      · exact .inl hvA
      · exact .inr (.inr ⟨⟨0, hk⟩, le_rfl, rfl⟩)
    · rintro (hvA | ⟨_, hj0, -⟩ | ⟨r, hr0, rfl⟩)
      · exact .inl hvA
      · exact absurd hj0 (Nat.not_lt_zero _)
      · have hrEq : r = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hr0)
        exact .inr (congrArg z hrEq)
  | succ k ih =>
    have hk_prev : k < T + 1 := Nat.lt_of_succ_lt hk
    have hkT : k < T := Nat.lt_succ_iff.mp hk
    obtain ⟨Wk, hWk_path, hWk_supp, hWk_edges⟩ := ih hk_prev
    let jk : Fin T := ⟨k, hkT⟩
    have h1 : G.Adj (z ⟨k, hk_prev⟩) (x jk) := by
      have h := (hz_adj ⟨k, hk_prev⟩).2
      rwa [chainRightPt_of_lt _ _ hkT] at h
    have h2 : G.Adj (y jk) (z ⟨k + 1, hk⟩) := by
      have h := (hz_adj ⟨k + 1, hk⟩).1
      rwa [chainLeftPt_of_ne_zero _ _ (Nat.succ_ne_zero k)] at h
    let step : G.Walk (z ⟨k, hk_prev⟩) (z ⟨k + 1, hk⟩) := Walk.cons h1 ((Q jk).concat h2)
    have hTail : step.support.tail = (Q jk).support ++ [z ⟨k + 1, hk⟩] := by
      simp [step]
    refine ⟨Wk.append step, (Walk.isPath_def _).mpr ?_, fun v ↦ ?_, fun j hj e he ↦ ?_⟩
    · rw [Walk.support_append, hTail, List.nodup_append]
      have hStep_nodup : ((Q jk).support ++ [z ⟨k + 1, hk⟩]).Nodup :=
        List.nodup_append.mpr ⟨(hQ_path jk).support_nodup, List.nodup_singleton _,
          fun v hvQ w hvZ hvw ↦ by
            rw [List.mem_singleton] at hvZ; subst hvZ hvw; exact hQ_z jk ⟨k + 1, hk⟩ hvQ⟩
      refine ⟨hWk_path.support_nodup, hStep_nodup, fun v hvW w hwS hvw ↦ ?_⟩
      subst hvw
      rw [hWk_supp] at hvW
      rw [List.mem_append, List.mem_singleton] at hwS
      rcases hwS with hvQjk | rfl
      · rcases hvW with hvA | ⟨j, hjk, hvQj⟩ | ⟨r, _, rfl⟩
        · exact Set.disjoint_left.mp (hAU_Q jk) hvA hvQjk
        · have hjne : j ≠ jk := fun hEq ↦ by have : j.val = k := congrArg Fin.val hEq; omega
          exact Set.disjoint_left.mp (hQ_disj hjne) hvQj hvQjk
        · exact hQ_z jk r hvQjk
      · rcases hvW with hvA | ⟨j, _, hvQj⟩ | ⟨r, hrk, hEqZ⟩
        · exact hAU_z ⟨k + 1, hk⟩ hvA
        · exact hQ_z j ⟨k + 1, hk⟩ hvQj
        · have : k + 1 = r.val := congrArg Fin.val (hz_inj hEqZ)
          omega
    · rw [Walk.support_append, hTail, List.mem_append, List.mem_append, List.mem_singleton,
        hWk_supp]
      constructor
      · rintro ((hvA | ⟨j, hjk, hvQ⟩ | ⟨r, hrk, rfl⟩) | hvQjk | rfl)
        · exact .inl hvA
        · exact .inr (.inl ⟨j, Nat.lt_succ_of_lt hjk, hvQ⟩)
        · exact .inr (.inr ⟨r, Nat.le_succ_of_le hrk, rfl⟩)
        · exact .inr (.inl ⟨jk, Nat.lt_succ_self k, hvQjk⟩)
        · exact .inr (.inr ⟨⟨k + 1, hk⟩, le_rfl, rfl⟩)
      · rintro (hvA | ⟨j, hjlt, hvQ⟩ | ⟨r, hrle, rfl⟩)
        · exact .inl (.inl hvA)
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjlt) with hjk | hjeq
          · exact .inl (.inr (.inl ⟨j, hjk, hvQ⟩))
          · have hjEq : j = jk := Fin.ext hjeq
            exact .inr (.inl (hjEq ▸ hvQ))
        · rcases Nat.lt_or_eq_of_le hrle with hrlt | hreq
          · exact .inl (.inr (.inr ⟨r, Nat.lt_succ_iff.mp hrlt, rfl⟩))
          · have hrEq : r = ⟨k + 1, hk⟩ := Fin.ext hreq
            exact .inr (.inr (congrArg z hrEq))
    · rw [Walk.edges_append, List.mem_append]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | hjeq
      · exact .inl (hWk_edges j hjk e he)
      · have hjEq : j = jk := Fin.ext hjeq
        subst hjEq
        refine .inr ?_
        simp only [step, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append,
          List.mem_cons, List.mem_append]
        exact .inr (.inl he)

/-- Closes any spanning simple path `H : G.Walk u v` (`3 ≤ Fintype.card V`) into a Hamiltonian
cycle via a closing edge `G.Adj v u`. -/
theorem isHamiltonianCycle_cons_of_isPath_cover {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hn : 3 ≤ Fintype.card V) {u v : V} (H : G.Walk u v)
    (hHP : H.IsPath) (hcov : ∀ x : V, x ∈ H.support) (hadj : G.Adj v u) :
    (Walk.cons hadj H).IsHamiltonianCycle := by
  have hHam : H.IsHamiltonian := hHP.isHamiltonian_of_mem hcov
  have hLen : H.length = Fintype.card V - 1 := hHam.length_eq
  have hnotMem : s(v, u) ∉ H.edges := fun he ↦ by
    obtain ⟨k, hk, heq⟩ := (walk_mem_edges_iff_exists_getVert H).mp he
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 := hHP.getVert_injOn (le_rfl : H.length ≤ H.length) hk.le
        (H.getVert_length.trans h1)
      have e2 := hHP.getVert_injOn (Nat.zero_le H.length) hk (H.getVert_zero.trans h2); omega
    · have e1 := hHP.getVert_injOn (le_rfl : H.length ≤ H.length) hk
        (H.getVert_length.trans h1)
      have e2 := hHP.getVert_injOn (Nat.zero_le H.length) hk.le (H.getVert_zero.trans h2); omega
  have hCyc : (Walk.cons hadj H).IsCycle := (Walk.cons_isCycle_iff H hadj).mpr ⟨hHP, hnotMem⟩
  have hCLen : (Walk.cons hadj H).length = Fintype.card V := by
    rw [Walk.length_cons, hLen]; omega
  exact Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hCyc, hCLen⟩

end CycleMerging

end Papers.arxiv_2602_23801
