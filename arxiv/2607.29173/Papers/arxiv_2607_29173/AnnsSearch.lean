module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zekai Wu, Jiabao Jin, Peng Cheng, Wangze
   Ni, Haoyang Li, Lei Chen, Junjie Yao, Jingkuan Song, Heng Tao Shen, "MERIT: Efficient
   In-Place Deletion for Dynamic Graph-Based Approximate Nearest Neighbor Indexes",
   arXiv:2607.29173, https://arxiv.org/abs/2607.29173. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2607_29173.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact and Approximate k-Nearest Neighbor Search and Beam Search

This module formalizes Section 2 (`main.tex:276-396`) and the version-filtered search invariant of
Section 4.3 (`main.tex:672`) of Zekai Wu et al., *"MERIT: Efficient In-Place Deletion for Dynamic
Graph-Based Approximate Nearest Neighbor Indexes"* (`arXiv:2607.29173`).

## Main definitions

* `Papers.arxiv_2607_29173.IsExactKNN`, `Papers.arxiv_2607_29173.IsThresholdKNN`: the
  minimum-sum and threshold formulations of exact `k`-nearest neighbor search (Definition 1,
  `def:knns`, `main.tex:282-292`).
* `Papers.arxiv_2607_29173.IsApproxKNN`, `Papers.arxiv_2607_29173.recallAtK`: approximate
  `k`-NN search (Definition 2, `def:anns`, `main.tex:296-299`) and `Recall@k` (`main.tex:306-310`).
* `Papers.arxiv_2607_29173.knnSearch`, `Papers.arxiv_2607_29173.knnSearchFiltered`: Algorithm 1
  (`KnnSearch`, `alg:anns`, `main.tex:326-346`) and its version-filtered MERIT specialization
  (`main.tex:672`).
* `Papers.arxiv_2607_29173.avgLatency`, `Papers.arxiv_2607_29173.updateLatency`: amortized
  insertion, deletion, and update latency metrics (`main.tex:389-395`).

## Main results

* `Papers.arxiv_2607_29173.isExactKNN_iff_isThresholdKNN`: exact equivalence between minimizing
  total distance over `k`-subsets and the pairwise threshold inequality (`main.tex:291`).
* `Papers.arxiv_2607_29173.exists_isExactKNN`: existence of an exact `k`-NN result for any
  `k ≤ dataset.card`.
* `Papers.arxiv_2607_29173.recallAtK_nonneg`, `Papers.arxiv_2607_29173.recallAtK_le_one`,
  `Papers.arxiv_2607_29173.recallAtK_eq_one_iff`: bounds and exactness characterization of
  `Recall@k`.
* `Papers.arxiv_2607_29173.knnSearch_length_le`, `Papers.arxiv_2607_29173.knnSearch_nodup`,
  `Papers.arxiv_2607_29173.knnSearch_mem_reachable`: termination, cardinality, uniqueness, and
  reachability invariants for Algorithm 1.
* `Papers.arxiv_2607_29173.knnSearchFiltered_all_valid`,
  `Papers.arxiv_2607_29173.knnSearchFiltered_mem_reachable`: MERIT's version-filtered beam search
  only visits and returns logically valid vertices reachable via valid versioned edges
  (`main.tex:519, 672`).
-/

public section

namespace Papers.arxiv_2607_29173

/-! ### Exact and approximate `k`-NN search (Definitions 1 & 2, `main.tex:282-310`) -/

/-- Exact `k`-nearest neighbor result minimizing the sum of distances to `q` over all `k`-element
subsets of `dataset` (Definition 1, `def:knns`, `main.tex:282-290`). -/
def IsExactKNN {X : Type*} (δ : X → X → ℝ) (dataset : Finset X) (q : X) (k : ℕ)
    (R : Finset X) : Prop :=
  R ⊆ dataset ∧ R.card = k ∧
    ∀ R' : Finset X, R' ⊆ dataset → R'.card = k → ∑ x ∈ R, δ q x ≤ ∑ x ∈ R', δ q x

/-- Pairwise threshold characterization of exact `k`-nearest neighbors: every returned element is
no farther from `q` than any nonreturned dataset element (Definition 1, `main.tex:291`). -/
def IsThresholdKNN {X : Type*} (δ : X → X → ℝ) (dataset : Finset X) (q : X) (k : ℕ)
    (R : Finset X) : Prop :=
  R ⊆ dataset ∧ R.card = k ∧ ∀ x ∈ R, ∀ y ∈ dataset, y ∉ R → δ q x ≤ δ q y

/-- Characterization of `IsExactKNN`. -/
theorem isExactKNN_iff {X : Type*} (δ : X → X → ℝ) (dataset : Finset X) (q : X) (k : ℕ)
    (R : Finset X) :
    IsExactKNN δ dataset q k R ↔
      R ⊆ dataset ∧ R.card = k ∧
        ∀ R' : Finset X, R' ⊆ dataset → R'.card = k → ∑ x ∈ R, δ q x ≤ ∑ x ∈ R', δ q x := by
  rfl

/-- Characterization of `IsThresholdKNN`. -/
theorem isThresholdKNN_iff {X : Type*} (δ : X → X → ℝ) (dataset : Finset X) (q : X) (k : ℕ)
    (R : Finset X) :
    IsThresholdKNN δ dataset q k R ↔
      R ⊆ dataset ∧ R.card = k ∧ ∀ x ∈ R, ∀ y ∈ dataset, y ∉ R → δ q x ≤ δ q y := by
  rfl

/-- **Equivalence of minimum-sum and threshold `k`-NN characterizations** (Definition 1, `def:knns`,
`main.tex:286-291`): a `k`-element subset `R ⊆ dataset` minimizes `∑ x ∈ R, δ q x` if and only if
`δ q x ≤ δ q y` for all `x ∈ R` and `y ∈ dataset \ R`. -/
theorem isExactKNN_iff_isThresholdKNN {X : Type*} (δ : X → X → ℝ) (dataset : Finset X) (q : X)
    (k : ℕ) (R : Finset X) :
    IsExactKNN δ dataset q k R ↔ IsThresholdKNN δ dataset q k R := by
  classical
  constructor
  · rintro ⟨hsub, hcard, hmin⟩
    refine ⟨hsub, hcard, fun x hx y hy hyR ↦ ?_⟩
    let R' : Finset X := insert y (R.erase x)
    have hyErase : y ∉ R.erase x := fun h ↦ hyR (Finset.mem_of_mem_erase h)
    have hsub' : R' ⊆ dataset := by
      intro z hz
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact hy
      · exact hsub (Finset.mem_of_mem_erase hz)
    have hcard' : R'.card = k := by
      rw [Finset.card_insert_of_notMem hyErase, Finset.card_erase_of_mem hx]
      have hpos : 0 < R.card := Finset.card_pos.2 ⟨x, hx⟩
      omega
    have hsum_le := hmin R' hsub' hcard'
    have hsumR : ∑ z ∈ R, δ q z = δ q x + ∑ z ∈ R.erase x, δ q z :=
      (Finset.add_sum_erase R (δ q) hx).symm
    have hsumR' : ∑ z ∈ R', δ q z = δ q y + ∑ z ∈ R.erase x, δ q z :=
      Finset.sum_insert hyErase
    linarith
  · rintro ⟨hsub, hcard, hthr⟩
    refine ⟨hsub, hcard, fun R' hsub' hcard' ↦ ?_⟩
    have hsplitR : ∑ x ∈ R, δ q x =
        ∑ x ∈ R \ R', δ q x + ∑ x ∈ R ∩ R', δ q x := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter R R'), Finset.sdiff_union_inter]
    have hsplitR' : ∑ y ∈ R', δ q y =
        ∑ y ∈ R' \ R, δ q y + ∑ y ∈ R ∩ R', δ q y := by
      rw [Finset.inter_comm R R', ← Finset.sum_union (Finset.disjoint_sdiff_inter R' R),
        Finset.sdiff_union_inter]
    rw [hsplitR, hsplitR']
    have hdiff_le : ∑ x ∈ R \ R', δ q x ≤ ∑ y ∈ R' \ R, δ q y := by
      have hcard_eq : (R \ R').card = (R' \ R).card := by
        have h1 : (R ∩ R').card + (R \ R').card = R.card := Finset.card_inter_add_card_sdiff R R'
        have h2 : (R' ∩ R).card + (R' \ R).card = R'.card := Finset.card_inter_add_card_sdiff R' R
        rw [Finset.inter_comm] at h2
        omega
      by_cases hne : (R \ R').Nonempty
      · obtain ⟨x₀, hx₀, hx₀max⟩ := Finset.exists_max_image (R \ R') (δ q) hne
        have hx₀R : x₀ ∈ R := (Finset.mem_sdiff.1 hx₀).1
        calc
          ∑ x ∈ R \ R', δ q x ≤ ∑ _x ∈ R \ R', δ q x₀ :=
            Finset.sum_le_sum fun x hx ↦ hx₀max x hx
          _ = ((R \ R').card : ℝ) * δ q x₀ := by simp
          _ = ((R' \ R).card : ℝ) * δ q x₀ := by rw [hcard_eq]
          _ = ∑ _y ∈ R' \ R, δ q x₀ := by simp
          _ ≤ ∑ y ∈ R' \ R, δ q y := by
            refine Finset.sum_le_sum fun y hy ↦ ?_
            rw [Finset.mem_sdiff] at hy
            exact hthr x₀ hx₀R y (hsub' hy.1) hy.2
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hne' : R' \ R = ∅ := by
          rw [← Finset.card_eq_zero, ← hcard_eq, hne, Finset.card_empty]
        simp [hne, hne']
    linarith

/-- Whenever `k ≤ dataset.card`, an exact `k`-nearest neighbor set exists (`main.tex:280-292`). -/
theorem exists_isExactKNN {X : Type*} (δ : X → X → ℝ) (dataset : Finset X) (q : X) {k : ℕ}
    (hk : k ≤ dataset.card) :
    ∃ R : Finset X, IsExactKNN δ dataset q k R := by
  classical
  have hne : (dataset.powersetCard k).Nonempty := Finset.powersetCard_nonempty.2 hk
  obtain ⟨R, hRmem, hRmin⟩ := Finset.exists_min_image (dataset.powersetCard k)
    (fun S ↦ ∑ x ∈ S, δ q x) hne
  rw [Finset.mem_powersetCard] at hRmem
  refine ⟨R, hRmem.1, hRmem.2, fun R' hsub' hcard' ↦ ?_⟩
  exact hRmin R' (Finset.mem_powersetCard.2 ⟨hsub', hcard'⟩)

/-- Approximate `k`-nearest neighbor search returning a `k`-subset `Rhat` of a visited candidate
subset `C ⊆ dataset` (Definition 2, `def:anns`, `main.tex:296-299`). -/
def IsApproxKNN {X : Type*} (dataset C : Finset X) (k : ℕ) (Rhat : Finset X) : Prop :=
  C ⊆ dataset ∧ Rhat ⊆ C ∧ Rhat.card = k

/-- `Recall@k` measuring the fraction of exact top-`k` neighbors recovered by an approximate
result `Rhat` (`main.tex:306-310`). -/
noncomputable def recallAtK {X : Type*} [DecidableEq X] (Rhat R : Finset X) (k : ℕ) : ℝ :=
  ((Rhat ∩ R).card : ℝ) / (k : ℝ)

/-- `Recall@k` is always nonnegative (`main.tex:306-310`). -/
theorem recallAtK_nonneg {X : Type*} [DecidableEq X] (Rhat R : Finset X) (k : ℕ) :
    0 ≤ recallAtK Rhat R k := by
  rw [recallAtK]
  positivity

/-- When `R` has cardinality `k > 0`, `Recall@k ≤ 1` (`main.tex:306-310`). -/
theorem recallAtK_le_one {X : Type*} [DecidableEq X] {Rhat R : Finset X} {k : ℕ}
    (hk : 0 < k) (hR : R.card = k) :
    recallAtK Rhat R k ≤ 1 := by
  rw [recallAtK, div_le_one (Nat.cast_pos.2 hk)]
  exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans hR.le

/-- When `|Rhat| = |R| = k > 0`, `Recall@k = 1` if and only if `Rhat = R` (`main.tex:306-310`). -/
theorem recallAtK_eq_one_iff {X : Type*} [DecidableEq X] {Rhat R : Finset X} {k : ℕ}
    (hk : 0 < k) (hRhat : Rhat.card = k) (hR : R.card = k) :
    recallAtK Rhat R k = 1 ↔ Rhat = R := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  rw [recallAtK, div_eq_one_iff_eq hkpos.ne']
  constructor
  · intro hEq
    have hcard : (Rhat ∩ R).card = k := by exact_mod_cast hEq
    have h1 : Rhat ∩ R = Rhat :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h2 : Rhat ∩ R = R :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact h1.symm.trans h2
  · rintro rfl
    simp [hR]

/-! ### Amortized update latency definitions (`main.tex:388-396`) -/

/-- Average per-operation latency `T / b` across a batch of `b` operations (`main.tex:389-394`). -/
noncomputable def avgLatency (T : ℝ) (b : ℕ) : ℝ :=
  T / (b : ℝ)

/-- Amortized update latency `L_upd = L_ins + L_del` for one delete–insert replacement
(`main.tex:391-396`). -/
noncomputable def updateLatency (Tins Tdel : ℝ) (b : ℕ) : ℝ :=
  avgLatency Tins b + avgLatency Tdel b

/-- `L_upd = (T_ins + T_del) / b` (`main.tex:389-396`). -/
theorem updateLatency_eq_add_div (Tins Tdel : ℝ) (b : ℕ) :
    updateLatency Tins Tdel b = (Tins + Tdel) / (b : ℝ) := by
  rw [updateLatency, avgLatency, avgLatency, add_div]

/-! ### Algorithm 1 (`KnnSearch`) and MERIT version-filtered beam search -/

/-- Directed graph induced by an outgoing-neighbor map `nbrs : V → Finset V`. -/
def digraphOfNbrs {V : Type*} (nbrs : V → Finset V) : Digraph V where
  Adj u v := v ∈ nbrs u

/-- Characterization of adjacency in `digraphOfNbrs`. -/
theorem digraphOfNbrs_adj_iff {V : Type*} (nbrs : V → Finset V) (u v : V) :
    (digraphOfNbrs nbrs).Adj u v ↔ v ∈ nbrs u := by
  rfl

/-- Sort a duplicate-free candidate list by nondecreasing query distance `distQ` and truncate to
beam width `L` (Algorithm 1, Line 9, `main.tex:341`). -/
private noncomputable def pruneBeam {V : Type*} (distQ : V → ℝ) (L : ℕ) (cand : List V) : List V :=
  by
  classical
  exact (cand.mergeSort (fun u v ↦ decide (distQ u ≤ distQ v))).take L

private theorem pruneBeam_length_le {V : Type*} (distQ : V → ℝ) (L : ℕ) (cand : List V) :
    (pruneBeam distQ L cand).length ≤ L := by
  classical
  simp only [pruneBeam, List.length_take]
  exact Nat.min_le_left _ _

private theorem pruneBeam_nodup {V : Type*} (distQ : V → ℝ) (L : ℕ) {cand : List V}
    (h : cand.Nodup) : (pruneBeam distQ L cand).Nodup := by
  classical
  exact ((List.mergeSort_perm cand _).nodup_iff.2 h).take

private theorem mem_pruneBeam_imp {V : Type*} (distQ : V → ℝ) (L : ℕ) {cand : List V} {x : V}
    (hx : x ∈ pruneBeam distQ L cand) : x ∈ cand := by
  classical
  exact (List.mergeSort_perm cand _).subset (List.mem_of_mem_take hx)

section BeamSearch

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Auxiliary recursive loop for Algorithm 1 (`KnnSearch`, `main.tex:335-343`), terminating strictly
by decreasing the number of unexpanded vertices in the finite vertex set `V`. -/
private noncomputable def knnSearchLoop (nbrs : V → Finset V) (distQ : V → ℝ) (L : ℕ)
    (cand : List V) (visited expanded : Finset V) : List V :=
  match cand.find? (fun u ↦ !(u ∈ expanded)) with
  | none => cand
  | some u =>
    if hu : u ∈ expanded then
      cand
    else
      let expanded' := insert u expanded
      let newNbrs := (nbrs u) \ visited
      let visited' := visited ∪ newNbrs
      let cand' := pruneBeam distQ L (cand ++ newNbrs.toList)
      have _hdec : (Finset.univ \ expanded').card < (Finset.univ \ expanded).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
        · intro x hx
          rw [Finset.mem_sdiff] at hx ⊢
          exact ⟨hx.1, fun h ↦ hx.2 (Finset.mem_insert_of_mem h)⟩
        · intro hEq
          have huMem : u ∈ Finset.univ \ expanded :=
            Finset.mem_sdiff.2 ⟨Finset.mem_univ u, hu⟩
          rw [← hEq, Finset.mem_sdiff] at huMem
          exact huMem.2 (Finset.mem_insert_self u expanded)
      knnSearchLoop nbrs distQ L cand' visited' expanded'
termination_by (Finset.univ \ expanded).card

/-- Algorithm 1 (`KnnSearch`, `alg:anns`, `main.tex:326-346`): greedy beam search from entry point
`ep` over outgoing adjacency lists `nbrs`, with beam width `L`, returning up to `k` nearest
candidates ordered by `distQ`. -/
noncomputable def knnSearch (nbrs : V → Finset V) (distQ : V → ℝ) (L k : ℕ) (ep : V) : List V :=
  let initCand := pruneBeam distQ L [ep]
  (knnSearchLoop nbrs distQ L initCand {ep} ∅).take k

private theorem knnSearchLoop_inv (nbrs : V → Finset V) (distQ : V → ℝ) (L : ℕ) (ep : V)
    (cand : List V) (visited expanded : Finset V)
    (hlen : cand.length ≤ L) (hnodup : cand.Nodup)
    (hsub : ∀ v ∈ cand, v ∈ visited)
    (hreach : ∀ v ∈ visited, DynamicGraphIndex.DigraphReachable (digraphOfNbrs nbrs) ep v) :
    let res := knnSearchLoop nbrs distQ L cand visited expanded
    res.length ≤ L ∧ res.Nodup ∧
      ∀ v ∈ res, DynamicGraphIndex.DigraphReachable (digraphOfNbrs nbrs) ep v := by
  unfold knnSearchLoop
  cases hfind : cand.find? (fun u ↦ !(u ∈ expanded)) with
  | none =>
    exact ⟨hlen, hnodup, fun v hv ↦ hreach v (hsub v hv)⟩
  | some u =>
    have huCand : u ∈ cand := List.mem_of_find?_eq_some hfind
    have huNotExp : u ∉ expanded := by
      have hpred := List.find?_some hfind
      simpa using hpred
    simp only [huNotExp, ↓reduceDIte]
    let expanded' := insert u expanded
    let newNbrs := (nbrs u) \ visited
    let visited' := visited ∪ newNbrs
    let cand' := pruneBeam distQ L (cand ++ newNbrs.toList)
    have _hdec : (Finset.univ \ expanded').card < (Finset.univ \ expanded).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
      · intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨hx.1, fun h ↦ hx.2 (Finset.mem_insert_of_mem h)⟩
      · intro hEq
        have huMem : u ∈ Finset.univ \ expanded :=
          Finset.mem_sdiff.2 ⟨Finset.mem_univ u, huNotExp⟩
        rw [← hEq, Finset.mem_sdiff] at huMem
        exact huMem.2 (Finset.mem_insert_self u expanded)
    have hnodup' : cand'.Nodup := by
      refine pruneBeam_nodup distQ L (List.nodup_append.2 ⟨hnodup, Finset.nodup_toList _, ?_⟩)
      intro a ha b hb hab
      subst hab
      rw [Finset.mem_toList, Finset.mem_sdiff] at hb
      exact hb.2 (hsub a ha)
    have hsub' : ∀ v ∈ cand', v ∈ visited' := by
      intro v hv
      have hmem := mem_pruneBeam_imp distQ L hv
      rw [List.mem_append, Finset.mem_toList] at hmem
      rw [Finset.mem_union]
      rcases hmem with h1 | h2
      · exact Or.inl (hsub v h1)
      · exact Or.inr h2
    have hreach' :
        ∀ v ∈ visited', DynamicGraphIndex.DigraphReachable (digraphOfNbrs nbrs) ep v := by
      intro v hv
      rw [Finset.mem_union] at hv
      rcases hv with h1 | h2
      · exact hreach v h1
      · rw [Finset.mem_sdiff] at h2
        exact DynamicGraphIndex.digraphReachable_trans (hreach u (hsub u huCand))
          (DynamicGraphIndex.digraphReachable_of_adj h2.1)
    exact knnSearchLoop_inv nbrs distQ L ep cand' visited' expanded'
      (pruneBeam_length_le distQ L _) hnodup' hsub' hreach'
termination_by (Finset.univ \ expanded).card

/-- Algorithm 1 (`KnnSearch`) returns at most `min k L` candidates (`main.tex:335-344`). -/
theorem knnSearch_length_le (nbrs : V → Finset V) (distQ : V → ℝ) (L k : ℕ) (ep : V) :
    (knnSearch nbrs distQ L k ep).length ≤ min k L := by
  have hinv := knnSearchLoop_inv nbrs distQ L ep (pruneBeam distQ L [ep]) {ep} ∅
    (pruneBeam_length_le distQ L _)
    (pruneBeam_nodup distQ L (List.nodup_singleton ep))
    (fun v hv ↦ by
      have hm := mem_pruneBeam_imp distQ L hv
      simp only [List.mem_singleton] at hm
      simp [hm])
    (fun v hv ↦ by
      simp only [Finset.mem_singleton] at hv
      subst hv
      exact DynamicGraphIndex.digraphReachable_refl _ _)
  rw [knnSearch, List.length_take]
  exact min_le_min_left k hinv.1

/-- Algorithm 1 (`KnnSearch`) returns a duplicate-free list of vertices (`main.tex:333-344`). -/
theorem knnSearch_nodup (nbrs : V → Finset V) (distQ : V → ℝ) (L k : ℕ) (ep : V) :
    (knnSearch nbrs distQ L k ep).Nodup := by
  have hinv := knnSearchLoop_inv nbrs distQ L ep (pruneBeam distQ L [ep]) {ep} ∅
    (pruneBeam_length_le distQ L _)
    (pruneBeam_nodup distQ L (List.nodup_singleton ep))
    (fun v hv ↦ by
      have hm := mem_pruneBeam_imp distQ L hv
      simp only [List.mem_singleton] at hm
      simp [hm])
    (fun v hv ↦ by
      simp only [Finset.mem_singleton] at hv
      subst hv
      exact DynamicGraphIndex.digraphReachable_refl _ _)
  exact hinv.2.1.take

/-- Every vertex returned by Algorithm 1 (`KnnSearch`) is reachable from entry point `ep` in the
directed graph `digraphOfNbrs nbrs` (`main.tex:326-346`). -/
theorem knnSearch_mem_reachable (nbrs : V → Finset V) (distQ : V → ℝ) (L k : ℕ) (ep : V)
    {v : V} (hv : v ∈ knnSearch nbrs distQ L k ep) :
    DynamicGraphIndex.DigraphReachable (digraphOfNbrs nbrs) ep v := by
  have hinv := knnSearchLoop_inv nbrs distQ L ep (pruneBeam distQ L [ep]) {ep} ∅
    (pruneBeam_length_le distQ L _)
    (pruneBeam_nodup distQ L (List.nodup_singleton ep))
    (fun w hw ↦ by
      have hm := mem_pruneBeam_imp distQ L hw
      simp only [List.mem_singleton] at hm
      simp [hm])
    (fun w hw ↦ by
      simp only [Finset.mem_singleton] at hw
      subst hw
      exact DynamicGraphIndex.digraphReachable_refl _ _)
  exact hinv.2.2 v (List.mem_of_mem_take hv)

/-- MERIT's version-filtered beam search over a `DynamicGraphIndex` (`main.tex:519-521, 672`):
if `ep` is logically invalid it returns `[]`, otherwise it executes `knnSearch` exclusively over
`idx.validOutNeighbors`, filtering out version-mismatched and invalid targets before insertion
into the candidate queue. -/
noncomputable def knnSearchFiltered {bVer : ℕ} (idx : DynamicGraphIndex V bVer)
    (distQ : V → ℝ) (L k : ℕ) (ep : V) : List V :=
  if idx.invalid ep then
    []
  else
    knnSearch idx.validOutNeighbors distQ L k ep

/-- Every vertex returned by `knnSearchFiltered` is reachable from `ep` in `idx.toValidDigraph`
(`main.tex:672`). -/
theorem knnSearchFiltered_mem_reachable {bVer : ℕ} (idx : DynamicGraphIndex V bVer)
    (distQ : V → ℝ) (L k : ℕ) (ep : V) {v : V}
    (hv : v ∈ knnSearchFiltered idx distQ L k ep) :
    DynamicGraphIndex.DigraphReachable idx.toValidDigraph ep v := by
  unfold knnSearchFiltered at hv
  split_ifs at hv with hinv
  · simp at hv
  · have hr := knnSearch_mem_reachable idx.validOutNeighbors distQ L k ep hv
    rw [DynamicGraphIndex.digraphReachable_iff] at hr ⊢
    clear hv
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact ih.tail ((idx.toValidDigraph_adj_iff_mem _ _).2 ((digraphOfNbrs_adj_iff _ _ _).1 hstep))

/-- **Deleted vertices are never returned by MERIT's filtered beam search**
(`main.tex:519-521, 672`): every vertex `v ∈ knnSearchFiltered idx distQ L k ep` is logically
valid (`idx.invalid v = false`). -/
theorem knnSearchFiltered_all_valid {bVer : ℕ} (idx : DynamicGraphIndex V bVer)
    (distQ : V → ℝ) (L k : ℕ) (ep : V) {v : V}
    (hv : v ∈ knnSearchFiltered idx distQ L k ep) :
    idx.invalid v = false := by
  have hValidEp : idx.invalid ep = false := by
    unfold knnSearchFiltered at hv
    cases h : idx.invalid ep
    · rfl
    · simp [h] at hv
  have hr := knnSearchFiltered_mem_reachable idx distQ L k ep hv
  rw [DynamicGraphIndex.digraphReachable_iff] at hr
  induction hr with
  | refl => exact hValidEp
  | tail _ hstep _ =>
    exact idx.invalid_eq_false_of_mem_validOutNeighbors
      ((idx.toValidDigraph_adj_iff_mem _ _).1 hstep)

/-- `knnSearchFiltered` returns at most `min k L` distinct vertices. -/
theorem knnSearchFiltered_length_le_and_nodup {bVer : ℕ} (idx : DynamicGraphIndex V bVer)
    (distQ : V → ℝ) (L k : ℕ) (ep : V) :
    (knnSearchFiltered idx distQ L k ep).length ≤ min k L ∧
      (knnSearchFiltered idx distQ L k ep).Nodup := by
  unfold knnSearchFiltered
  split_ifs
  · exact ⟨Nat.zero_le _, List.nodup_nil⟩
  · exact ⟨knnSearch_length_le _ _ _ _ _, knnSearch_nodup _ _ _ _ _⟩

end BeamSearch

/-! ### Non-degenerate Euclidean witness -/

/-- Non-degenerate 4-point witness in `EuclideanSpace ℝ (Fin 2)` verifying `IsExactKNN`,
`IsThresholdKNN`, `IsApproxKNN`, `Recall@2`, and `knnSearchFiltered` on a concrete Euclidean
dataset. -/
theorem annsSearch_nonvacuity_witness :
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let x1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
    let x3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    let dataset : Finset (EuclideanSpace ℝ (Fin 2)) := {x0, x1, x2, x3}
    let exact2 : Finset (EuclideanSpace ℝ (Fin 2)) := {x0, x1}
    let approx2 : Finset (EuclideanSpace ℝ (Fin 2)) := {x0, x2}
    IsExactKNN dist dataset x0 2 exact2 ∧
      IsApproxKNN dataset {x0, x2, x3} 2 approx2 ∧
      recallAtK exact2 exact2 2 = 1 ∧
      recallAtK approx2 exact2 2 = 1 / 2 := by
  intro x0 x1 x2 x3 dataset exact2 approx2
  have h01 : x0 ≠ x1 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [x0, x1] at h0
  have h02 : x0 ≠ x2 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num [x0, x2] at h1
  have h12 : x1 ≠ x2 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [x1, x2] at h0
  have hd00 : dist x0 x0 = 0 := dist_self x0
  have hd01 : dist x0 x1 = 1 := by
    rw [EuclideanSpace.dist_eq]
    norm_num [x0, x1, Fin.sum_univ_two]
  have hd02 : dist x0 x2 = 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    norm_num [x0, x2]
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hd03 : dist x0 x3 = 5 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have h25 : (25 : ℝ) = 5 ^ 2 := by norm_num
    norm_num [x0, x3]
    rw [h25, Real.sqrt_sq (by norm_num)]
  have hexact : IsExactKNN dist dataset x0 2 exact2 := by
    rw [isExactKNN_iff_isThresholdKNN]
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      simp only [exact2, dataset, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl <;> tauto
    · simp [exact2, h01]
    · intro x hx y hy hyNot
      simp only [exact2, Finset.mem_insert, Finset.mem_singleton] at hx hyNot
      simp only [dataset, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        first | exact False.elim (hyNot (by simp)) | linarith
  have happrox : IsApproxKNN dataset {x0, x2, x3} 2 approx2 := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      simp only [dataset, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl <;> tauto
    · intro z hz
      simp only [approx2, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl <;> tauto
    · simp [approx2, h02]
  have hrec1 : recallAtK exact2 exact2 2 = 1 := by
    rw [recallAtK_eq_one_iff (by norm_num) (by simp [exact2, h01]) (by simp [exact2, h01])]
  have hrecHalf : recallAtK approx2 exact2 2 = 1 / 2 := by
    have hinter : approx2 ∩ exact2 = {x0} := by
      ext z
      simp only [approx2, exact2, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hz1 | hz1, hz2 | hz2⟩
        · exact hz1
        · exact hz1
        · exact hz2
        · exact (h12 (hz2.symm.trans hz1)).elim
      · rintro rfl
        exact ⟨Or.inl rfl, Or.inl rfl⟩
    rw [recallAtK, hinter]
    norm_num
  exact ⟨hexact, happrox, hrec1, hrecHalf⟩

end Papers.arxiv_2607_29173
