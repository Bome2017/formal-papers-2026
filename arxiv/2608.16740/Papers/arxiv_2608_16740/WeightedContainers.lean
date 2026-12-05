module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunqiu Fang, Rongxing Xu, "Codegree
   Thresholds for $\lambda$-Choosability of Graphs", arXiv:2608.16740 (v1),
   https://arxiv.org/abs/2608.16740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2608_16740.WeightedGraphs

import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Weighted Graph Containers and Prefix Measure Estimates

This module develops under standard Lean axioms the nonincreasing weighted-degree vertex
orderings, the online two-mode weighted graph container algorithm, and the prefix degree-measure
estimates used to establish upper bounds on codegree thresholds for equal-part
$\lambda$-choosability:

- **Weighted-degree orderings and initial segments**: existence of a nonincreasing weighted-degree
  bijection `v : Fin (Fintype.card V) ≃ V` (`exists_nonincreasing_weightedDeg_equiv`) and initial
  segments $V_j$ (`initialSegment`).
- **Online weighted container lemma**: prune-mode fingerprints (`pruneFingerprint`) and build-mode
  containers (`buildContainer`) satisfying cover `(C1)`, induced edge-weight bound `(C2)`,
  fingerprint measure bound `(C3)`, and online prefix invariance
  $C(T) \cap V_j = C(T \cap V_j) \cap V_j$ (`online_weighted_container`,
  `exists_online_weighted_container`, `online_weighted_container_cliqueAuxGraph`,
  `exists_online_weighted_container_cliqueAuxGraph`).
- **Prefix-dense sets & simultaneous initial-segment selection**: prefix-dense vertex sets
  $D_\alpha(S)$ (`prefixDenseSet`), the multiset prefix measure bound
  $\mu_w(D_\alpha(S)) \le \mu_w(S) / \alpha$ (`setMeasure_prefixDenseSet_le`), and simultaneous
  prefix selection (`exists_initialSegment_large_and_small`).

## Main declarations

- `Papers.arxiv_2608_16740.exists_nonincreasing_weightedDeg_equiv`,
  `Papers.arxiv_2608_16740.initialSegment`, `Papers.arxiv_2608_16740.pruneState`,
  `Papers.arxiv_2608_16740.buildState`, `Papers.arxiv_2608_16740.pruneFingerprint`,
  `Papers.arxiv_2608_16740.buildContainer`,
  `Papers.arxiv_2608_16740.subset_buildContainer_pruneFingerprint`,
  `Papers.arxiv_2608_16740.weightedEdgeSum_buildContainer_le`,
  `Papers.arxiv_2608_16740.setMeasure_pruneFingerprint_le`,
  `Papers.arxiv_2608_16740.buildContainer_inter_initialSegment`,
  `Papers.arxiv_2608_16740.online_weighted_container`,
  `Papers.arxiv_2608_16740.exists_online_weighted_container`,
  `Papers.arxiv_2608_16740.online_weighted_container_cliqueAuxGraph`,
  `Papers.arxiv_2608_16740.exists_online_weighted_container_cliqueAuxGraph`.
- `Papers.arxiv_2608_16740.prefixDenseSet`,
  `Papers.arxiv_2608_16740.setMeasure_prefixDenseSet_le`,
  `Papers.arxiv_2608_16740.exists_initialSegment_large_and_small`.

## Source correspondence

- `20260818.tex`:
  - Section 4.2, Lemmas `\label{lem:online-container}` (lines 1269–1438), `\label{lem:prefix}`
    (lines 1440–1491), and `\label{lem:initial-segment}` (lines 1498–1548).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16740

open Finset Function

private theorem sum_div_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i / c) = (∑ i ∈ s, f i) / c := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]

/-! ### Nonincreasing weighted-degree vertex orderings and initial segments -/

/-- Every edge-weighted finite simple graph `(H, w)` admits an ordering
`v : Fin (Fintype.card V) ≃ V` of its vertices in nonincreasing order of weighted degree. -/
theorem exists_nonincreasing_weightedDeg_equiv {V : Type*} [Fintype V]
    (H : SimpleGraph V) (w : Sym2 V → ℝ) :
    ∃ v : Fin (Fintype.card V) ≃ V,
      Antitone (fun i : Fin (Fintype.card V) ↦ weightedDeg H w (v i)) := by
  classical
  let r : V → V → Prop := fun x y ↦ weightedDeg H w y ≤ weightedDeg H w x
  have htot : Std.Total r := ⟨fun x y ↦ le_total _ _⟩
  have htrans : IsTrans V r := ⟨fun _ _ _ hxy hyz ↦ hyz.trans hxy⟩
  let l := (Finset.univ : Finset V).toList.insertionSort r
  have hperm : List.Perm l (Finset.univ : Finset V).toList := List.perm_insertionSort r _
  have hlen : l.length = Fintype.card V := hperm.length_eq.trans (Finset.length_toList _)
  have hnodup : l.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hsort : l.Pairwise r := List.pairwise_insertionSort r _
  let f : Fin (Fintype.card V) → V := fun i ↦ l[i.val]'(i.isLt.trans_eq hlen.symm)
  have hinj : Function.Injective f := fun i j hij ↦ Fin.ext <|
    (hnodup.getElem_inj_iff (hi := i.isLt.trans_eq hlen.symm)
      (hj := j.isLt.trans_eq hlen.symm)).mp hij
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, Fintype.card_fin _⟩), fun i j hij ↦ ?_⟩
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hsort i.val j.val
      (i.isLt.trans_eq hlen.symm) (j.isLt.trans_eq hlen.symm) hlt

/-- Initial segment $V_j = \{v_0, \ldots, v_{j - 1}\}$ along `v : Fin n ≃ V`. -/
def initialSegment {V : Type*} {n : ℕ} (v : Fin n ≃ V) (j : ℕ) : Finset V :=
  (Finset.univ.filter (fun i : Fin n ↦ i.val < j)).map v.toEmbedding

theorem initialSegment_def {V : Type*} {n : ℕ} (v : Fin n ≃ V) (j : ℕ) :
    initialSegment v j = (Finset.univ.filter (fun i : Fin n ↦ i.val < j)).map v.toEmbedding := by
  unfold initialSegment; rfl

@[simp, grind =]
theorem mem_initialSegment {V : Type*} {n : ℕ} {v : Fin n ≃ V} {j : ℕ} {x : V} :
    x ∈ initialSegment v j ↔ (v.symm x).val < j := by
  simp only [initialSegment, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp]
theorem initialSegment_zero {V : Type*} {n : ℕ} (v : Fin n ≃ V) : initialSegment v 0 = ∅ := by
  ext x; simp

theorem card_initialSegment_eq_min {V : Type*} {n : ℕ} (v : Fin n ≃ V) (j : ℕ) :
    (initialSegment v j).card = min n j := by
  rw [initialSegment, Finset.card_map, Fin.card_filter_val_lt]

@[simp]
theorem card_initialSegment {V : Type*} {n : ℕ} (v : Fin n ≃ V) {j : ℕ} (hj : j ≤ n) :
    (initialSegment v j).card = j := by rw [card_initialSegment_eq_min, min_eq_right hj]

theorem initialSegment_mono {V : Type*} {n : ℕ} (v : Fin n ≃ V) : Monotone (initialSegment v) :=
  fun _ _ hj _ hx ↦ mem_initialSegment.mpr (lt_of_lt_of_le (mem_initialSegment.mp hx) hj)

theorem initialSegment_eq_univ_of_le {V : Type*} [Fintype V] {n : ℕ} (v : Fin n ≃ V) {j : ℕ}
    (hj : n ≤ j) : initialSegment v j = Finset.univ := by
  ext x; simp [(v.symm x).isLt.trans_le hj]

@[simp]
theorem initialSegment_self {V : Type*} [Fintype V] {n : ℕ} (v : Fin n ≃ V) :
    initialSegment v n = Finset.univ := initialSegment_eq_univ_of_le v le_rfl

theorem initialSegment_card_eq_univ {V : Type*} [Fintype V] (v : Fin (Fintype.card V) ≃ V) :
    initialSegment v (Fintype.card V) = Finset.univ := initialSegment_self v

/-! ### Online weighted container algorithm (prune mode and build mode) -/

private noncomputable def forwardNeighbors {V : Type*} {n : ℕ} (H : SimpleGraph V)
    (v : Fin n ≃ V) (Γ : Finset V) (i : Fin n) : Finset V := by
  classical
  exact (Finset.univ.filter (fun j : Fin n ↦
    i < j ∧ H.Adj (v i) (v j) ∧ v j ∉ Γ)).map v.toEmbedding

private theorem mem_forwardNeighbors {V : Type*} {n : ℕ} {H : SimpleGraph V} {v : Fin n ≃ V}
    {Γ : Finset V} {i : Fin n} {x : V} :
    x ∈ forwardNeighbors H v Γ i ↔ i < v.symm x ∧ H.Adj (v i) x ∧ x ∉ Γ := by
  classical
  simp only [forwardNeighbors, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.apply_symm_apply]

private def IsActiveVertex {V : Type*} [Fintype V] {n : ℕ} (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (v : Fin n ≃ V) (ζ : ℝ) (Γ : Finset V) (i : Fin n) : Prop :=
  ζ * weightedDeg H w (v i) ≤ ∑ u ∈ forwardNeighbors H v Γ i, w s(v i, u)

/-- Step-`m` state `(T_m, Γ_m)` of prune mode on input `I`. -/
noncomputable def pruneState {V : Type*} [Fintype V] {n : ℕ} (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) (I : Finset V) : ℕ → Finset V × Finset V
  | 0 => (∅, ∅)
  | m + 1 => by
      classical
      let st := pruneState H w v ζ I m
      exact if hm : m < n then
        let i : Fin n := ⟨m, hm⟩
        if v i ∈ I ∧ IsActiveVertex H w v ζ st.2 i then
          (insert (v i) st.1, st.2 ∪ forwardNeighbors H v st.2 i)
        else st
      else st

/-- Step-`m` state `(A_m, Γ'_m)` of build mode on input `T`. -/
noncomputable def buildState {V : Type*} [Fintype V] {n : ℕ} (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) (T : Finset V) : ℕ → Finset V × Finset V
  | 0 => (Finset.univ, ∅)
  | m + 1 => by
      classical
      let st := buildState H w v ζ T m
      exact if hm : m < n then
        let i : Fin n := ⟨m, hm⟩
        (if IsActiveVertex H w v ζ st.2 i then st.1.erase (v i) else st.1,
         if v i ∈ T then st.2 ∪ forwardNeighbors H v st.2 i else st.2)
      else st

/-- Fingerprint $T(I) \subseteq I$ produced by prune mode of the online weighted container
algorithm on `(H, w)` along ordering `v` with threshold `ζ`. -/
noncomputable def pruneFingerprint {V : Type*} [Fintype V] {n : ℕ} (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) (I : Finset V) : Finset V :=
  (pruneState H w v ζ I n).1

theorem pruneFingerprint_def {V : Type*} [Fintype V] {n : ℕ} (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) (I : Finset V) :
    pruneFingerprint H w v ζ I = (pruneState H w v ζ I n).1 := by
  unfold pruneFingerprint; rfl

/-- Container $C(T) = (A \cup T) \setminus \Gamma$ produced by build mode of the online weighted
container algorithm on `(H, w)` along ordering `v` with threshold `ζ`. -/
noncomputable def buildContainer {V : Type*} [Fintype V] {n : ℕ} (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) (T : Finset V) : Finset V := by
  classical
  exact ((buildState H w v ζ T n).1 ∪ T) \ (buildState H w v ζ T n).2

theorem buildContainer_def {V : Type*} [Fintype V] {n : ℕ} (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) (T : Finset V) :
    buildContainer H w v ζ T =
      by classical exact ((buildState H w v ζ T n).1 ∪ T) \ (buildState H w v ζ T n).2 := by
  unfold buildContainer; rfl

private theorem pruneState_snd_mono {V : Type*} [Fintype V] {n : ℕ} (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) (I : Finset V) :
    Monotone (fun m ↦ (pruneState H w v ζ I m).2) := by
  classical
  refine monotone_nat_of_le_succ fun m ↦ ?_
  simp only [pruneState]; split_ifs <;> simp

private theorem pruneState_fst_subset {V : Type*} [Fintype V] {n : ℕ} (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) (I : Finset V) :
    ∀ m, (pruneState H w v ζ I m).1 ⊆ I ∧ (pruneState H w v ζ I m).1 ⊆ initialSegment v m
  | 0 => ⟨Finset.empty_subset _, Finset.empty_subset _⟩
  | m + 1 => by
      classical
      obtain ⟨hI, hinit⟩ := pruneState_fst_subset H w v ζ I m
      have hseg := hinit.trans (initialSegment_mono v (Nat.le_succ m))
      simp only [pruneState]
      split_ifs with hm hcond
      · refine ⟨Finset.insert_subset hcond.1 hI, Finset.insert_subset ?_ hseg⟩
        rw [mem_initialSegment, Equiv.symm_apply_apply]; exact Nat.lt_succ_self m
      · exact ⟨hI, hseg⟩
      · exact ⟨hI, hseg⟩

/-- Prune mode always outputs a subset of the input set `I`. -/
theorem pruneFingerprint_subset {V : Type*} [Fintype V] {n : ℕ} (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) (I : Finset V) :
    pruneFingerprint H w v ζ I ⊆ I :=
  (pruneState_fst_subset H w v ζ I n).1

private theorem mem_pruneState_fst_iff {V : Type*} [Fintype V] {n : ℕ} (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) (I : Finset V) {i : Fin n} :
    ∀ {m : ℕ}, i.val < m →
      (v i ∈ (pruneState H w v ζ I m).1 ↔
        v i ∈ I ∧ IsActiveVertex H w v ζ (pruneState H w v ζ I i.val).2 i)
  | 0, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, hi => by
      classical
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · have ih := mem_pruneState_fst_iff H w v ζ I hlt
        simp only [pruneState]
        split_ifs with hm
        · have hne : v i ≠ v ⟨m, hm⟩ := fun h ↦ hlt.ne (congrArg Fin.val (v.injective h))
          rw [Finset.mem_insert, or_iff_right hne, ih]
        · exact ih
        · exact ih
      · have hnot : v i ∉ (pruneState H w v ζ I i.val).1 := fun hmem ↦ by
          have hseg := (pruneState_fst_subset H w v ζ I i.val).2 hmem
          rw [mem_initialSegment, Equiv.symm_apply_apply] at hseg; exact lt_irrefl _ hseg
        simp only [pruneState, i.isLt, ↓reduceDIte]
        split_ifs with hcond <;> simp [hnot, hcond]

private theorem mem_pruneFingerprint_iff {V : Type*} [Fintype V] {n : ℕ} (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) (I : Finset V) (i : Fin n) :
    v i ∈ pruneFingerprint H w v ζ I ↔
      v i ∈ I ∧ IsActiveVertex H w v ζ (pruneState H w v ζ I i.val).2 i :=
  mem_pruneState_fst_iff H w v ζ I i.isLt

private theorem exists_adj_of_mem_pruneState_snd {V : Type*} [Fintype V] {n : ℕ}
    (H : SimpleGraph V) (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) (I : Finset V) :
    ∀ {m : ℕ} {y : V}, y ∈ (pruneState H w v ζ I m).2 →
      ∃ i : Fin n, v i ∈ I ∧ i < v.symm y ∧ H.Adj (v i) y
  | 0, _, hy => absurd hy (Finset.notMem_empty _)
  | m + 1, y, hy => by
      classical
      simp only [pruneState] at hy
      split_ifs at hy with hm hcond
      · rcases Finset.mem_union.mp hy with hy_prev | hy_F
        · exact exists_adj_of_mem_pruneState_snd H w v ζ I hy_prev
        · rw [mem_forwardNeighbors] at hy_F; exact ⟨⟨m, hm⟩, hcond.1, hy_F.1, hy_F.2.1⟩
      · exact exists_adj_of_mem_pruneState_snd H w v ζ I hy
      · exact exists_adj_of_mem_pruneState_snd H w v ζ I hy

private theorem buildState_snd_pruneFingerprint_eq {V : Type*} [Fintype V] {n : ℕ}
    (H : SimpleGraph V) (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) (I : Finset V) :
    ∀ m ≤ n,
      (buildState H w v ζ (pruneFingerprint H w v ζ I) m).2 = (pruneState H w v ζ I m).2
  | 0, _ => rfl
  | m + 1, hm_le => by
      classical
      have hm : m < n := Nat.lt_of_succ_le hm_le
      have ih := buildState_snd_pruneFingerprint_eq H w v ζ I m hm.le
      have hmem := mem_pruneFingerprint_iff H w v ζ I ⟨m, hm⟩
      simp only [buildState, pruneState, hm, ↓reduceDIte, ih, hmem]
      by_cases hcond : v ⟨m, hm⟩ ∈ I ∧
          IsActiveVertex H w v ζ (pruneState H w v ζ I m).2 ⟨m, hm⟩ <;> simp [hcond]

private theorem buildState_snd_mono {V : Type*} [Fintype V] {n : ℕ} (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) (T : Finset V) :
    Monotone (fun m ↦ (buildState H w v ζ T m).2) := by
  classical
  refine monotone_nat_of_le_succ fun m ↦ ?_
  by_cases hmn : m < n
  · simp only [buildState, hmn, ↓reduceDIte]; split_ifs <;> simp
  · simp [buildState, hmn]

private theorem mem_buildState_fst_of_le {V : Type*} [Fintype V] {n : ℕ} (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) (T : Finset V) {i : Fin n} :
    ∀ {m : ℕ}, m ≤ i.val → v i ∈ (buildState H w v ζ T m).1
  | 0, _ => Finset.mem_univ _
  | m + 1, hm => by
      classical
      have hlt : m < i.val := Nat.lt_of_succ_le hm
      have ih := mem_buildState_fst_of_le H w v ζ T hlt.le
      have hmn : m < n := hlt.trans i.isLt
      have hne : v i ≠ v ⟨m, hmn⟩ := fun h ↦ hlt.ne.symm (congrArg Fin.val (v.injective h))
      simp only [buildState, hmn, ↓reduceDIte]
      split_ifs <;> simp [hne, ih]

private theorem mem_buildState_fst_iff {V : Type*} [Fintype V] {n : ℕ} (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) (T : Finset V) {i : Fin n} :
    ∀ {m : ℕ}, i.val < m →
      (v i ∈ (buildState H w v ζ T m).1 ↔
        ¬ IsActiveVertex H w v ζ (buildState H w v ζ T i.val).2 i)
  | 0, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, hi => by
      classical
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · have ih := mem_buildState_fst_iff H w v ζ T hlt
        by_cases hmn : m < n
        · have hne : v i ≠ v ⟨m, hmn⟩ := fun h ↦ hlt.ne (congrArg Fin.val (v.injective h))
          simp only [buildState, hmn, ↓reduceDIte]
          split_ifs <;> simp [hne, ih]
        · simp [buildState, hmn, ih]
      · have hprev := mem_buildState_fst_of_le H w v ζ T (i := i) le_rfl
        simp only [buildState, i.isLt, ↓reduceDIte]
        split_ifs with hact <;> simp [hprev, hact]

private theorem mem_buildState_snd_of_mem_of_lt_of_adj {V : Type*} [Fintype V] {n : ℕ}
    (H : SimpleGraph V) (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) {T : Finset V}
    {i j : Fin n} (hiT : v i ∈ T) (hij : i < j) (hadj : H.Adj (v i) (v j)) :
    v j ∈ (buildState H w v ζ T n).2 := by
  classical
  refine buildState_snd_mono H w v ζ T (Nat.succ_le_of_lt i.isLt) ?_
  simp only [buildState, i.isLt, ↓reduceDIte, Fin.eta, hiT, ↓reduceIte, Finset.mem_union]
  by_cases hjΓ : v j ∈ (buildState H w v ζ T i.val).2
  · exact Or.inl hjΓ
  · exact Or.inr (mem_forwardNeighbors.mpr ⟨by simpa using hij, hadj, hjΓ⟩)

/-- Cover property `(C1)`: for every independent set `I` of `H`,
`I ⊆ buildContainer H w v ζ (pruneFingerprint H w v ζ I)`. -/
theorem subset_buildContainer_pruneFingerprint {V : Type*} [Fintype V] {n : ℕ}
    {H : SimpleGraph V} (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) {I : Finset V}
    (hI : H.IsIndepSet (I : Set V)) :
    I ⊆ buildContainer H w v ζ (pruneFingerprint H w v ζ I) := by
  classical
  let T := pruneFingerprint H w v ζ I
  intro x hxI
  let i : Fin n := v.symm x
  have hvi : v i = x := v.apply_symm_apply x
  rw [← hvi] at hxI ⊢
  have hnot_Γ : v i ∉ (buildState H w v ζ T n).2 := by
    rw [buildState_snd_pruneFingerprint_eq H w v ζ I n le_rfl]
    intro hmem
    obtain ⟨j, hjI, hji, hadj⟩ := exists_adj_of_mem_pruneState_snd H w v ζ I hmem
    rw [Equiv.symm_apply_apply] at hji
    exact hI hjI hxI (fun h ↦ hji.ne (v.injective h)) hadj
  rw [buildContainer_def, Finset.mem_sdiff, Finset.mem_union]
  refine ⟨?_, hnot_Γ⟩
  by_cases hiT : v i ∈ T
  · exact Or.inr hiT
  · refine Or.inl ((mem_buildState_fst_iff H w v ζ T i.isLt).mpr ?_)
    rw [buildState_snd_pruneFingerprint_eq H w v ζ I i.val i.isLt.le]
    exact fun hact ↦ hiT ((mem_pruneFingerprint_iff H w v ζ I i).mpr ⟨hxI, hact⟩)

/-- Container edge-weight bound `(C2)`: when edge weights of `H` are nonnegative and `0 ≤ ζ`,
`weightedEdgeSum H w (buildContainer H w v ζ T) ≤ 2 * ζ * totalEdgeWeight H w`. -/
theorem weightedEdgeSum_buildContainer_le {V : Type*} [Fintype V] {n : ℕ}
    {H : SimpleGraph V} {w : Sym2 V → ℝ} (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (v : Fin n ≃ V)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (T : Finset V) :
    weightedEdgeSum H w (buildContainer H w v ζ T) ≤ 2 * ζ * totalEdgeWeight H w := by
  classical
  let C := buildContainer H w v ζ T
  let A := (buildState H w v ζ T n).1
  rw [weightedEdgeSum_eq_sum_lt H w v C]
  have hrow : ∀ i : Fin n, v i ∈ C →
      (∑ j : Fin n with i < j ∧ v j ∈ C ∧ H.Adj (v i) (v j), w s(v i, v j)) ≤
        if v i ∈ A then ζ * weightedDeg H w (v i) else 0 := by
    intro i hiC
    let J := Finset.univ.filter (fun j : Fin n ↦ i < j ∧ v j ∈ C ∧ H.Adj (v i) (v j))
    change (∑ j ∈ J, w s(v i, v j)) ≤ if v i ∈ A then ζ * weightedDeg H w (v i) else 0
    by_cases hJ : J.Nonempty
    · obtain ⟨j₀, hj₀⟩ := hJ
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀
      have hj₀C : v j₀ ∈ (A ∪ T) \ (buildState H w v ζ T n).2 := by
        simpa [C, A, buildContainer_def] using hj₀.2.1
      have hiC' : v i ∈ (A ∪ T) \ (buildState H w v ζ T n).2 := by
        simpa [C, A, buildContainer_def] using hiC
      have hvi_not_T : v i ∉ T := fun hiT ↦
        (Finset.mem_sdiff.mp hj₀C).2
          (mem_buildState_snd_of_mem_of_lt_of_adj H w v ζ hiT hj₀.1 hj₀.2.2)
      have hvi_A : v i ∈ A := (Finset.mem_union.mp (Finset.mem_sdiff.mp hiC').1).resolve_right
        hvi_not_T
      simp only [hvi_A, ↓reduceIte]
      have hinact : ¬ IsActiveVertex H w v ζ (buildState H w v ζ T i.val).2 i :=
        (mem_buildState_fst_iff H w v ζ T i.isLt).mp hvi_A
      simp only [IsActiveVertex, not_le] at hinact
      have hmap_sub : J.map v.toEmbedding ⊆
          forwardNeighbors H v (buildState H w v ζ T i.val).2 i := by
        intro x hx
        obtain ⟨j, hjJ, rfl⟩ := Finset.mem_map.mp hx
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hjJ
        have hjC : v j ∈ (A ∪ T) \ (buildState H w v ζ T n).2 := by
          simpa [C, A, buildContainer_def] using hjJ.2.1
        exact mem_forwardNeighbors.mpr ⟨by simpa using hjJ.1, hjJ.2.2,
          fun h ↦ (Finset.mem_sdiff.mp hjC).2 (buildState_snd_mono H w v ζ T i.isLt.le h)⟩
      calc
        (∑ j ∈ J, w s(v i, v j)) = ∑ x ∈ J.map v.toEmbedding, w s(v i, x) :=
          (Finset.sum_map J v.toEmbedding (fun x ↦ w s(v i, x))).symm
        _ ≤ ∑ x ∈ forwardNeighbors H v (buildState H w v ζ T i.val).2 i, w s(v i, x) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun x hx _ ↦
            hw s(v i, x) (mem_forwardNeighbors.mp hx).2.1
        _ ≤ ζ * weightedDeg H w (v i) := hinact.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hJ, Finset.sum_empty]
      split_ifs
      · exact mul_nonneg hζ (weightedDeg_nonneg hw (v i))
      · exact le_rfl
  calc
    (∑ i : Fin n with v i ∈ C,
        ∑ j : Fin n with i < j ∧ v j ∈ C ∧ H.Adj (v i) (v j), w s(v i, v j))
      ≤ ∑ i : Fin n with v i ∈ C, if v i ∈ A then ζ * weightedDeg H w (v i) else 0 :=
        Finset.sum_le_sum fun i hi ↦ hrow i (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i : Fin n, ζ * weightedDeg H w (v i) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hnn := mul_nonneg hζ (weightedDeg_nonneg hw (v i))
        split_ifs <;> linarith
    _ = ζ * ∑ u : V, weightedDeg H w u := by
        rw [← Finset.mul_sum]; congr 1; exact Equiv.sum_comp v (weightedDeg H w)
    _ = 2 * ζ * totalEdgeWeight H w := by rw [sum_weightedDeg_eq_two_mul_totalEdgeWeight]; ring

/-- Fingerprint measure bound `(C3)`: under `0 < totalEdgeWeight H w`, nonnegative edge weights,
`1 < d`, and `(d - 1) w(u u') ≤ d_{(H, w)}(u')` on edges, `setMeasure H w (pruneFingerprint ... I) ≤
1 / (ζ * (d - 1))` for every `0 < ζ`. -/
theorem setMeasure_pruneFingerprint_le {V : Type*} [Fintype V] {n : ℕ}
    {H : SimpleGraph V} {w : Sym2 V → ℝ} {d : ℝ}
    (he : 0 < totalEdgeWeight H w) (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (hd : 1 < d)
    (hdeg : ∀ u u', H.Adj u u' → (d - 1) * w s(u, u') ≤ weightedDeg H w u')
    (v : Fin n ≃ V) {ζ : ℝ} (hζ : 0 < ζ) (I : Finset V) :
    setMeasure H w (pruneFingerprint H w v ζ I) ≤ 1 / (ζ * (d - 1)) := by
  classical
  let T := pruneFingerprint H w v ζ I
  let IT := Finset.univ.filter (fun i : Fin n ↦ v i ∈ T)
  let F : Fin n → Finset V := fun i ↦ forwardNeighbors H v (pruneState H w v ζ I i.val).2 i
  have hdisj : (IT : Set (Fin n)).PairwiseDisjoint F := by
    intro i hi j hj hij
    change Disjoint (F i) (F j)
    wlog hlt : i < j generalizing i j
    · exact (this hj hi hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
    have hi_cond := (mem_pruneFingerprint_iff H w v ζ I i).mp (mem_filter.mp (mem_coe.mp hi)).2
    have hstep : F i ⊆ (pruneState H w v ζ I (i.val + 1)).2 := by
      simp only [pruneState, i.isLt, ↓reduceDIte, Fin.eta, hi_cond, and_self, ↓reduceIte]
      exact Finset.subset_union_right
    have hF_sub := hstep.trans (pruneState_snd_mono H w v ζ I (Nat.succ_le_of_lt hlt))
    exact Finset.disjoint_left.mpr fun _ hxFi hxFj ↦
      (mem_forwardNeighbors.mp hxFj).2.2 (hF_sub hxFi)
  have hd_sub_pos : 0 < d - 1 := by linarith
  have hterm_bound : ∀ i ∈ IT,
      ζ * (d - 1) * weightedDeg H w (v i) ≤ ∑ u ∈ F i, weightedDeg H w u := by
    intro i hi
    have hact := ((mem_pruneFingerprint_iff H w v ζ I i).mp (mem_filter.mp hi).2).2
    calc
      ζ * (d - 1) * weightedDeg H w (v i) = (d - 1) * (ζ * weightedDeg H w (v i)) := by ring
      _ ≤ (d - 1) * ∑ u ∈ F i, w s(v i, u) := mul_le_mul_of_nonneg_left hact hd_sub_pos.le
      _ = ∑ u ∈ F i, (d - 1) * w s(v i, u) := Finset.mul_sum _ _ _
      _ ≤ ∑ u ∈ F i, weightedDeg H w u :=
          Finset.sum_le_sum fun u hu ↦ hdeg (v i) u (mem_forwardNeighbors.mp hu).2.1
  have hsum_T : (∑ u ∈ T, weightedDeg H w u) = ∑ i ∈ IT, weightedDeg H w (v i) := by
    have hmap : IT.map v.toEmbedding = T := by ext x; simp [IT]
    rw [← hmap, Finset.sum_map]; rfl
  have htotal_ineq : ζ * (d - 1) * (∑ u ∈ T, weightedDeg H w u) ≤ 2 * totalEdgeWeight H w := by
    calc
      ζ * (d - 1) * (∑ u ∈ T, weightedDeg H w u)
        = ∑ i ∈ IT, ζ * (d - 1) * weightedDeg H w (v i) := by rw [hsum_T, Finset.mul_sum]
      _ ≤ ∑ i ∈ IT, ∑ u ∈ F i, weightedDeg H w u := Finset.sum_le_sum hterm_bound
      _ = ∑ u ∈ IT.biUnion F, weightedDeg H w u := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ u : V, weightedDeg H w u :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ ↦ weightedDeg_nonneg hw u
      _ = 2 * totalEdgeWeight H w := sum_weightedDeg_eq_two_mul_totalEdgeWeight H w
  rw [setMeasure_eq_div, div_le_div_iff₀ (by positivity) (mul_pos hζ hd_sub_pos)]
  linarith

private theorem buildState_eq_of_inter_initialSegment {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (H : SimpleGraph V) (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) (T : Finset V) (j : ℕ) :
    ∀ {m : ℕ}, m ≤ j →
      buildState H w v ζ T m = buildState H w v ζ (T ∩ initialSegment v j) m
  | 0, _ => rfl
  | m + 1, hm => by
      have hlt : m < j := Nat.lt_of_succ_le hm
      have ih := buildState_eq_of_inter_initialSegment H w v ζ T j hlt.le
      rw [buildState, buildState, ih]
      by_cases hmn : m < n
      · simp [hmn, hlt]
      · simp [hmn]

private theorem buildState_inter_initialSegment_eq_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (H : SimpleGraph V) (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) (S : Finset V) (j : ℕ) :
    ∀ {m : ℕ}, j ≤ m →
      (buildState H w v ζ S m).1 ∩ initialSegment v j =
        (buildState H w v ζ S j).1 ∩ initialSegment v j ∧
      (buildState H w v ζ S m).2 ∩ initialSegment v j =
        (buildState H w v ζ S j).2 ∩ initialSegment v j
  | 0, hm => by obtain rfl := Nat.eq_zero_of_le_zero hm; simp
  | m + 1, hm => by
      rcases Nat.of_le_succ hm with hjm | rfl
      · obtain ⟨ih1, ih2⟩ := buildState_inter_initialSegment_eq_of_le H w v ζ S j hjm
        by_cases hmn : m < n
        · have hnot_seg : ∀ (h : m < n), v ⟨m, h⟩ ∉ initialSegment v j := fun h ↦ by
            rw [mem_initialSegment, Equiv.symm_apply_apply]; simp; omega
          simp only [buildState, hmn, ↓reduceDIte]
          refine ⟨?_, ?_⟩
          · split_ifs
            · rw [← ih1]; ext x; simp only [mem_inter, mem_erase]
              exact ⟨fun ⟨⟨_, hx1⟩, hx2⟩ ↦ ⟨hx1, hx2⟩,
                fun ⟨hx1, hx2⟩ ↦ ⟨⟨fun h ↦ hnot_seg _ (h ▸ hx2), hx1⟩, hx2⟩⟩
            · exact ih1
          · split_ifs
            · rw [← ih2]; ext x; simp only [mem_inter, mem_union]
              refine ⟨fun ⟨hx1, hx2⟩ ↦ ⟨?_, hx2⟩, fun ⟨hx1, hx2⟩ ↦ ⟨Or.inl hx1, hx2⟩⟩
              rcases hx1 with hprev | hF
              · exact hprev
              · have h1 := (mem_forwardNeighbors.mp hF).1
                have h2 := mem_initialSegment.mp hx2
                change m < (v.symm x).val at h1
                omega
            · exact ih2
        · simp [buildState, hmn, ih1, ih2]
      · simp

/-- Online prefix invariance of `buildContainer`: for every `T ⊆ V` and every prefix length `j`,
$C(T) \cap V_j = C(T \cap V_j) \cap V_j$. -/
theorem buildContainer_inter_initialSegment {V : Type*} [Fintype V] {n : ℕ}
    (H : SimpleGraph V) (w : Sym2 V → ℝ) (v : Fin n ≃ V) (ζ : ℝ) (T : Finset V) (j : ℕ) :
    (by
      classical
      exact buildContainer H w v ζ T ∩ initialSegment v j =
        buildContainer H w v ζ (T ∩ initialSegment v j) ∩ initialSegment v j) := by
  classical
  rcases le_or_gt j n with hjn | hnj
  · let T' := T ∩ initialSegment v j
    have heq_j := buildState_eq_of_inter_initialSegment H w v ζ T j le_rfl
    obtain ⟨hA_T, hΓ_T⟩ := buildState_inter_initialSegment_eq_of_le H w v ζ T j hjn
    obtain ⟨hA_T', hΓ_T'⟩ := buildState_inter_initialSegment_eq_of_le H w v ζ T' j hjn
    have hA : (buildState H w v ζ T n).1 ∩ initialSegment v j =
        (buildState H w v ζ T' n).1 ∩ initialSegment v j := by rw [hA_T, heq_j, ← hA_T']
    have hΓ : (buildState H w v ζ T n).2 ∩ initialSegment v j =
        (buildState H w v ζ T' n).2 ∩ initialSegment v j := by rw [hΓ_T, heq_j, ← hΓ_T']
    have hsdiff_inter : ∀ X Y Z W : Finset V,
        ((X ∪ Y) \ Z) ∩ W = ((X ∩ W) ∪ (Y ∩ W)) \ (Z ∩ W) := by
      intro X Y Z W; ext x; simp only [mem_inter, mem_sdiff, mem_union]; tauto
    have hT' : T' ∩ initialSegment v j = T ∩ initialSegment v j := by simp [T']
    rw [buildContainer_def, buildContainer_def, hsdiff_inter, hsdiff_inter, hA, hΓ, hT']
  · simp [initialSegment_eq_univ_of_le v hnj.le]

/-- General online weighted container theorem for `(H, w)`. -/
theorem online_weighted_container {V : Type*} [Fintype V] {n : ℕ}
    {H : SimpleGraph V} {w : Sym2 V → ℝ} {d : ℝ}
    (he : 0 < totalEdgeWeight H w) (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (hd : 1 < d)
    (hdeg : ∀ u u', H.Adj u u' → (d - 1) * w s(u, u') ≤ weightedDeg H w u')
    (v : Fin n ≃ V) {ζ : ℝ} (hζ : 0 < ζ) :
    (∀ I : Finset V, H.IsIndepSet (I : Set V) →
      let T := pruneFingerprint H w v ζ I
      T ⊆ I ∧ I ⊆ buildContainer H w v ζ T ∧
      weightedEdgeSum H w (buildContainer H w v ζ T) ≤ 2 * ζ * totalEdgeWeight H w ∧
      setMeasure H w T ≤ 1 / (ζ * (d - 1))) ∧
    (∀ (T : Finset V) (j : ℕ),
      by
        classical
        exact buildContainer H w v ζ T ∩ initialSegment v j =
          buildContainer H w v ζ (T ∩ initialSegment v j) ∩ initialSegment v j) :=
  ⟨fun I hI ↦
    ⟨pruneFingerprint_subset H w v ζ I,
     subset_buildContainer_pruneFingerprint w v ζ hI,
     weightedEdgeSum_buildContainer_le hw v hζ.le _,
     setMeasure_pruneFingerprint_le he hw hd hdeg v hζ I⟩,
   fun T j ↦ buildContainer_inter_initialSegment H w v ζ T j⟩

/-- Existential form of the general online weighted container theorem. -/
theorem exists_online_weighted_container {V : Type*} [Fintype V] {n : ℕ}
    {H : SimpleGraph V} {w : Sym2 V → ℝ} {d : ℝ}
    (he : 0 < totalEdgeWeight H w) (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (hd : 1 < d)
    (hdeg : ∀ u u', H.Adj u u' → (d - 1) * w s(u, u') ≤ weightedDeg H w u')
    (v : Fin n ≃ V) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ C : Finset V → Finset V,
      (∀ I : Finset V, H.IsIndepSet (I : Set V) →
        ∃ T ⊆ I, I ⊆ C T ∧
          weightedEdgeSum H w (C T) ≤ 2 * ζ * totalEdgeWeight H w ∧
          setMeasure H w T ≤ 1 / (ζ * (d - 1))) ∧
      (∀ (T : Finset V) (j : ℕ),
        by
          classical
          exact C T ∩ initialSegment v j = C (T ∩ initialSegment v j) ∩ initialSegment v j) := by
  obtain ⟨hmain, hpref⟩ := online_weighted_container he hw hd hdeg v hζ
  exact ⟨buildContainer H w v ζ,
    fun I hI ↦ ⟨pruneFingerprint H w v ζ I, (hmain I hI).1, (hmain I hI).2⟩, hpref⟩

/-- Online weighted container theorem specialized to `(cliqueAuxGraph G q, cliqueEdgeWeight G q)`
when $q \ge 1$ and $\delta_q(G) \ge d > 1$. -/
theorem online_weighted_container_cliqueAuxGraph {V : Type*} [Fintype V] {n : ℕ}
    {G : SimpleGraph V} {q d : ℕ} (hq : 1 ≤ q) (hd_le : d ≤ minCodegree G q) (hd : 1 < d)
    (v : Fin n ≃ V) {ζ : ℝ} (hζ : 0 < ζ) :
    (∀ I : Finset V, G.IsIndepSet (I : Set V) →
      let T := pruneFingerprint (cliqueAuxGraph G q) (cliqueEdgeWeight G q) v ζ I
      let C := buildContainer (cliqueAuxGraph G q) (cliqueEdgeWeight G q) v ζ
      T ⊆ I ∧ I ⊆ C T ∧
      weightedEdgeSum (cliqueAuxGraph G q) (cliqueEdgeWeight G q) (C T) ≤
        2 * ζ * totalEdgeWeight (cliqueAuxGraph G q) (cliqueEdgeWeight G q) ∧
      setMeasure (cliqueAuxGraph G q) (cliqueEdgeWeight G q) T ≤ 1 / (ζ * ((d : ℝ) - 1))) ∧
    (∀ (T : Finset V) (j : ℕ),
      by
        classical
        exact buildContainer (cliqueAuxGraph G q) (cliqueEdgeWeight G q) v ζ T ∩
            initialSegment v j =
          buildContainer (cliqueAuxGraph G q) (cliqueEdgeWeight G q) v ζ
            (T ∩ initialSegment v j) ∩ initialSegment v j) := by
  have hd_real : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨hmain, hpref⟩ := online_weighted_container
    (totalEdgeWeight_cliqueAuxGraph_pos hq hd_le hd)
    (fun e _ ↦ cliqueEdgeWeight_nonneg G q e) hd_real
    (fun _ _ hadj ↦ weightedDeg_cliqueAuxGraph_ge_sub_one_mul hd_le hadj) v hζ
  exact ⟨fun I hI ↦ hmain I (isIndepSet_cliqueAuxGraph_of_isIndepSet hI), hpref⟩

/-- Existential form of `online_weighted_container_cliqueAuxGraph`. -/
theorem exists_online_weighted_container_cliqueAuxGraph {V : Type*} [Fintype V] {n : ℕ}
    {G : SimpleGraph V} {q d : ℕ} (hq : 1 ≤ q) (hd_le : d ≤ minCodegree G q) (hd : 1 < d)
    (v : Fin n ≃ V) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ C : Finset V → Finset V,
      (∀ I : Finset V, G.IsIndepSet (I : Set V) →
        ∃ T ⊆ I, I ⊆ C T ∧
          weightedEdgeSum (cliqueAuxGraph G q) (cliqueEdgeWeight G q) (C T) ≤
            2 * ζ * totalEdgeWeight (cliqueAuxGraph G q) (cliqueEdgeWeight G q) ∧
          setMeasure (cliqueAuxGraph G q) (cliqueEdgeWeight G q) T ≤ 1 / (ζ * ((d : ℝ) - 1))) ∧
      (∀ (T : Finset V) (j : ℕ),
        by
          classical
          exact C T ∩ initialSegment v j = C (T ∩ initialSegment v j) ∩ initialSegment v j) := by
  obtain ⟨hmain, hpref⟩ := online_weighted_container_cliqueAuxGraph hq hd_le hd v hζ
  exact ⟨buildContainer (cliqueAuxGraph G q) (cliqueEdgeWeight G q) v ζ,
    fun I hI ↦ ⟨pruneFingerprint (cliqueAuxGraph G q) (cliqueEdgeWeight G q) v ζ I,
      (hmain I hI).1, (hmain I hI).2⟩, hpref⟩

/-! ### Prefix-dense sets and local measure estimates -/

/-- The prefix-dense vertex set $D_\alpha(S) = \{v_j \in V : |S \cap V_j| \ge \alpha j\}$ (using
1-based prefix lengths `idx.val + 1`). -/
noncomputable def prefixDenseSet {V : Type*} {n : ℕ} (v : Fin n ≃ V) (α : ℝ)
    (S : Multiset V) : Finset V := by
  classical
  exact (Finset.univ.filter (fun idx : Fin n ↦
    α * (idx.val + 1 : ℝ) ≤
      ((S.filter (· ∈ initialSegment v (idx.val + 1))).card : ℝ))).map v.toEmbedding

theorem prefixDenseSet_def {V : Type*} {n : ℕ} (v : Fin n ≃ V) (α : ℝ) (S : Multiset V) :
    prefixDenseSet v α S =
      by
        classical
        exact (Finset.univ.filter (fun idx : Fin n ↦
          α * (idx.val + 1 : ℝ) ≤
            ((S.filter (· ∈ initialSegment v (idx.val + 1))).card : ℝ))).map
          v.toEmbedding := by
  unfold prefixDenseSet; rfl

@[simp, grind =]
theorem mem_prefixDenseSet {V : Type*} {n : ℕ} {v : Fin n ≃ V} {α : ℝ} {S : Multiset V}
    {x : V} :
    x ∈ prefixDenseSet v α S ↔
      α * (((v.symm x).val : ℝ) + 1) ≤
        (((by classical exact
            (S.filter (· ∈ initialSegment v ((v.symm x).val + 1))).card : ℕ) : ℝ)) := by
  classical
  simp only [prefixDenseSet, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem sum_range_ite_sub_succ (μ : ℕ → ℝ) :
    ∀ {m i : ℕ}, i ≤ m →
      (∑ j ∈ Finset.range m, if i ≤ j then μ j - μ (j + 1) else 0) = μ i - μ m
  | 0, i, hi => by obtain rfl := Nat.eq_zero_of_le_zero hi; simp
  | m + 1, i, hi => by
      rcases Nat.of_le_succ hi with hle | rfl
      · rw [Finset.sum_range_succ, sum_range_ite_sub_succ μ hle]; simp [hle]
      · have hzero : ∀ j ∈ Finset.range (m + 1),
            (if m + 1 ≤ j then μ j - μ (j + 1) else 0) = 0 := by
          intro j hj
          have hlt : ¬ (m + 1 ≤ j) := not_le_of_gt (Finset.mem_range.mp hj)
          simp [hlt]
        rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, sub_self]

private theorem multiset_card_filter_mono {α : Type*} {p q : α → Prop} [DecidablePred p]
    [DecidablePred q] (hpq : ∀ a, p a → q a) :
    ∀ s : Multiset α, (s.filter p).card ≤ (s.filter q).card := by
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      simp only [Multiset.filter_cons]
      by_cases hp : p a
      · simp [hp, hpq a hp, ih]
      · by_cases hq : q a
        · simp [hp, hq]; omega
        · simp [hp, hq, ih]

private theorem multisetMeasure_eq_sum_prefix_diff {V : Type*} [Fintype V] {n : ℕ}
    (H : SimpleGraph V) (w : Sym2 V → ℝ) (v : Fin n ≃ V) (M : Multiset V) :
    multisetMeasure H w M =
      ∑ j ∈ Finset.range n,
        ((if hj : j < n then vertexMeasure H w (v ⟨j, hj⟩) else 0) -
          (if hj1 : j + 1 < n then vertexMeasure H w (v ⟨j + 1, hj1⟩) else 0)) *
          (((by classical exact (M.filter (· ∈ initialSegment v (j + 1))).card : ℕ) : ℝ)) := by
  classical
  let μ : ℕ → ℝ := fun k ↦ if hk : k < n then vertexMeasure H w (v ⟨k, hk⟩) else 0
  change multisetMeasure H w M =
    ∑ j ∈ Finset.range n, (μ j - μ (j + 1)) *
      ((M.filter (· ∈ initialSegment v (j + 1))).card : ℝ)
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M' ih =>
      have hcons : multisetMeasure H w (x ::ₘ M') =
          vertexMeasure H w x + multisetMeasure H w M' := by
        rw [← Multiset.singleton_add, multisetMeasure_add, multisetMeasure_singleton]
      have hcard : ∀ j : ℕ,
          (((x ::ₘ M').filter (· ∈ initialSegment v (j + 1))).card : ℝ) =
            (if x ∈ initialSegment v (j + 1) then (1 : ℝ) else 0) +
              ((M'.filter (· ∈ initialSegment v (j + 1))).card : ℝ) := by
        intro j; rw [Multiset.filter_cons]; split_ifs <;> simp [Nat.add_comm]
      simp_rw [hcons, hcard, mul_add, Finset.sum_add_distrib, ← ih]
      suffices hsingle :
          (∑ j ∈ Finset.range n,
              (μ j - μ (j + 1)) * (if x ∈ initialSegment v (j + 1) then (1 : ℝ) else 0)) =
            vertexMeasure H w x by linarith
      let i : Fin n := v.symm x
      have hterm : ∀ j ∈ Finset.range n,
          (μ j - μ (j + 1)) * (if x ∈ initialSegment v (j + 1) then (1 : ℝ) else 0) =
            if i.val ≤ j then μ j - μ (j + 1) else 0 := by
        intro j _
        have hiff : x ∈ initialSegment v (j + 1) ↔ i.val ≤ j := by
          rw [mem_initialSegment]; change i.val < j + 1 ↔ i.val ≤ j; omega
        by_cases hij : i.val ≤ j
        · simp [hij, hiff.mpr hij]
        · simp [hij, mt hiff.mp hij]
      rw [Finset.sum_congr rfl hterm, sum_range_ite_sub_succ μ i.isLt.le]
      simp only [μ, i.isLt, ↓reduceDIte, lt_irrefl, Fin.eta, sub_zero]
      exact congrArg (vertexMeasure H w) (v.apply_symm_apply x)

/-- Prefix measure bound: when `0 < totalEdgeWeight H w`, edge weights are nonnegative, `v` orders
vertices in nonincreasing weighted degree, and `0 < α`, every multiset `S : Multiset V` satisfies
$\mu_w(D_\alpha(S)) \le \mu_w(S) / \alpha$. -/
theorem setMeasure_prefixDenseSet_le {V : Type*} [Fintype V] {n : ℕ}
    {H : SimpleGraph V} {w : Sym2 V → ℝ}
    (he : 0 < totalEdgeWeight H w) (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e)
    {v : Fin n ≃ V} (hv : Antitone (fun i ↦ weightedDeg H w (v i)))
    {α : ℝ} (hα : 0 < α) (S : Multiset V) :
    setMeasure H w (prefixDenseSet v α S) ≤ multisetMeasure H w S / α := by
  classical
  let μ : ℕ → ℝ := fun k ↦ if hk : k < n then vertexMeasure H w (v ⟨k, hk⟩) else 0
  have hμ_diff_nonneg : ∀ j ∈ Finset.range n, 0 ≤ μ j - μ (j + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj; simp only [μ, hj, ↓reduceDIte]
    split_ifs with hj1
    · rw [vertexMeasure_def, vertexMeasure_def]
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right
        (hv (Fin.mk_le_mk.mpr (Nat.le_succ j))) (by positivity : 0 ≤ 2 * totalEdgeWeight H w))
    · exact sub_nonneg.mpr (vertexMeasure_nonneg hw _)
  have hcount : ∀ j ∈ Finset.range n,
      (((prefixDenseSet v α S).val.filter (· ∈ initialSegment v (j + 1))).card : ℝ) ≤
        ((S.filter (· ∈ initialSegment v (j + 1))).card : ℝ) / α := by
    intro j _
    let A : Finset V := (prefixDenseSet v α S).filter (· ∈ initialSegment v (j + 1))
    change (A.card : ℝ) ≤ _
    by_cases hA : A.Nonempty
    · let IA : Finset (Fin n) := Finset.univ.filter (fun i ↦ v i ∈ A)
      have hIA_map : IA.map v.toEmbedding = A := by ext x; simp [IA]
      have hIA_ne : IA.Nonempty := Finset.map_nonempty.mp (hIA_map.symm ▸ hA)
      let i_max : Fin n := IA.max' hIA_ne
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.max'_mem IA hIA_ne)).2 with
        ⟨hvi_D, hvi_seg⟩
      have hIA_sub : IA ⊆ Finset.univ.filter (fun i : Fin n ↦ i.val < i_max.val + 1) :=
        fun i hi ↦ Finset.mem_filter.mpr ⟨mem_univ i, Nat.lt_succ_of_le (Finset.le_max' IA i hi)⟩
      have hA_le_imax : (A.card : ℝ) ≤ (i_max.val : ℝ) + 1 := by
        have hnat : A.card ≤ i_max.val + 1 := by
          rw [← hIA_map, Finset.card_map]
          exact (Finset.card_le_card hIA_sub).trans
            (Fin.card_filter_val_lt.trans_le (min_le_right _ _))
        exact_mod_cast hnat
      have hd_imax : α * ((i_max.val : ℝ) + 1) ≤
          ((S.filter (· ∈ initialSegment v (i_max.val + 1))).card : ℝ) := by
        simpa using mem_prefixDenseSet.mp hvi_D
      have hseg_sub : initialSegment v (i_max.val + 1) ⊆ initialSegment v (j + 1) :=
        initialSegment_mono v (Nat.succ_le_of_lt (by simpa using mem_initialSegment.mp hvi_seg))
      have hS_mono : ((S.filter (· ∈ initialSegment v (i_max.val + 1))).card : ℝ) ≤
          ((S.filter (· ∈ initialSegment v (j + 1))).card : ℝ) := by
        exact_mod_cast multiset_card_filter_mono (fun _ hx ↦ hseg_sub hx) S
      rw [le_div_iff₀ hα]
      calc
        (A.card : ℝ) * α = α * (A.card : ℝ) := mul_comm _ _
        _ ≤ α * ((i_max.val : ℝ) + 1) := mul_le_mul_of_nonneg_left hA_le_imax hα.le
        _ ≤ ((S.filter (· ∈ initialSegment v (j + 1))).card : ℝ) := hd_imax.trans hS_mono
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty, Nat.cast_zero]; positivity
  rw [← multisetMeasure_coe_finset,
    multisetMeasure_eq_sum_prefix_diff H w v (prefixDenseSet v α S).val,
    multisetMeasure_eq_sum_prefix_diff H w v S, ← sum_div_eq]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  exact (mul_le_mul_of_nonneg_left (hcount j hj) (hμ_diff_nonneg j hj)).trans_eq
    (mul_div_assoc _ _ _).symm

private theorem multisetMeasure_sum_finset {V ι : Type*} [Fintype V] (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (I : Finset ι) (T : ι → Finset V) :
    multisetMeasure H w (∑ j ∈ I, (T j).val) = ∑ j ∈ I, setMeasure H w (T j) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, multisetMeasure_add,
        multisetMeasure_coe_finset, ih]

private theorem card_filter_sum_finset_eq_sum_card_inter {V ι : Type*} [DecidableEq V]
    (I : Finset ι) (T : ι → Finset V) (U : Finset V) :
    ((∑ j ∈ I, (T j).val).filter (· ∈ U)).card = ∑ j ∈ I, (T j ∩ U).card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I' ha ih =>
      have hsingle : ((T a).val.filter (· ∈ U)).card = (T a ∩ U).card :=
        congrArg Finset.card (by ext x; simp : (T a).filter (· ∈ U) = T a ∩ U)
      rw [Finset.sum_insert ha, Multiset.filter_add, Multiset.card_add, hsingle, ih,
        Finset.sum_insert ha]

/-- Simultaneous prefix selection: given `(H, w)` with `0 < totalEdgeWeight H w`, nonnegative edge
weights, nonincreasing weighted-degree ordering `v : Fin n ≃ V`, vertex measure bound
`μ_w(v_i) ≤ 1 / r`, a set `R` with `setMeasure H w R ≥ β`, and `s ≥ 1` sets `T j` with
`setMeasure H w (T j) ≤ τ`, if `κ = ⌊β r / (4 (2 - β))⌋₊ ≥ 1`, there exists `h` with `κ < h ≤ n`
such that `|R ∩ V_h| ≥ β h / 2` and `∑ j, |T_j ∩ V_h| < (4 s τ (2 - β) / β) h`. -/
theorem exists_initialSegment_large_and_small {V : Type*} [Fintype V] {n : ℕ}
    {H : SimpleGraph V} {w : Sym2 V → ℝ} {v : Fin n ≃ V}
    {s : ℕ} {r τ β : ℝ} {R : Finset V} {T : Fin s → Finset V}
    (he : 0 < totalEdgeWeight H w) (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e)
    (hv : Antitone (fun i ↦ weightedDeg H w (v i)))
    (hs : 1 ≤ s) (hr : 0 < r) (hτ : 0 < τ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hμ_le : ∀ i : Fin n, vertexMeasure H w (v i) ≤ 1 / r)
    (hR : β ≤ setMeasure H w R)
    (hT : ∀ j : Fin s, setMeasure H w (T j) ≤ τ)
    (hκ : 1 ≤ Nat.floor (β * r / (4 * (2 - β)))) :
    ∃ h : ℕ,
      Nat.floor (β * r / (4 * (2 - β))) < h ∧
      h ≤ n ∧
      β * (h : ℝ) / 2 ≤ (((by classical exact (R ∩ initialSegment v h).card : ℕ) : ℝ)) ∧
      (∑ j : Fin s, (((by classical exact (T j ∩ initialSegment v h).card : ℕ) : ℝ))) <
        4 * (s : ℝ) * τ * (2 - β) / β * (h : ℝ) := by
  classical
  let κ : ℕ := Nat.floor (β * r / (4 * (2 - β)))
  have h2_sub_pos : 0 < 2 - β := by linarith
  have h1_sub_half_pos : 0 < 1 - β / 2 := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  let α₂ : ℝ := 4 * (s : ℝ) * τ * (2 - β) / β
  have hα₂_pos : 0 < α₂ := by positivity
  let Z₁ : Finset V :=
    (Finset.univ.filter (fun i : Fin n ↦
      ((R ∩ initialSegment v (i.val + 1)).card : ℝ) < β * ((i.val : ℝ) + 1) / 2)).map v.toEmbedding
  have hZ₁_sub : Z₁ ⊆ prefixDenseSet v (1 - β / 2) (Finset.univ \ R).val := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [mem_prefixDenseSet, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    have hfilt_card :
        (((Finset.univ \ R).val.filter (· ∈ initialSegment v (i.val + 1))).card : ℝ) =
          (((Finset.univ \ R) ∩ initialSegment v (i.val + 1)).card : ℝ) :=
      congrArg Nat.cast (congrArg Finset.card (by ext y; simp :
        (Finset.univ \ R).filter (· ∈ initialSegment v (i.val + 1)) = _))
    have hpart :
        (R ∩ initialSegment v (i.val + 1)) ∪ ((Finset.univ \ R) ∩ initialSegment v (i.val + 1)) =
          initialSegment v (i.val + 1) := by
      ext y; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    have hdisj : Disjoint (R ∩ initialSegment v (i.val + 1))
        ((Finset.univ \ R) ∩ initialSegment v (i.val + 1)) :=
      Finset.disjoint_left.mpr fun _ hy1 hy2 ↦
        (mem_sdiff.mp (mem_inter.mp hy2).1).2 (mem_inter.mp hy1).1
    have hcard_sum : ((R ∩ initialSegment v (i.val + 1)).card : ℝ) +
        (((Finset.univ \ R) ∩ initialSegment v (i.val + 1)).card : ℝ) = (i.val : ℝ) + 1 := by
      have hnat := (Finset.card_union_of_disjoint hdisj).symm
      rw [hpart, card_initialSegment v (Nat.succ_le_of_lt i.isLt)] at hnat
      exact_mod_cast hnat
    rw [hfilt_card]; linarith
  have hZ₁_meas : setMeasure H w Z₁ ≤ 1 - β / (2 - β) := by
    calc
      setMeasure H w Z₁
        ≤ setMeasure H w (prefixDenseSet v (1 - β / 2) (Finset.univ \ R).val) :=
          setMeasure_mono hw hZ₁_sub
      _ ≤ multisetMeasure H w (Finset.univ \ R).val / (1 - β / 2) :=
          setMeasure_prefixDenseSet_le he hw hv h1_sub_half_pos _
      _ = (1 - setMeasure H w R) / (1 - β / 2) := by
          rw [multisetMeasure_coe_finset, setMeasure_sdiff he R]
      _ ≤ (1 - β) / (1 - β / 2) := div_le_div_of_nonneg_right (by linarith) h1_sub_half_pos.le
      _ = 1 - β / (2 - β) := by field_simp; ring
  let M_T : Multiset V := ∑ j : Fin s, (T j).val
  let Z₂ : Finset V := prefixDenseSet v α₂ M_T
  have hMT_meas : multisetMeasure H w M_T ≤ (s : ℝ) * τ := by
    rw [multisetMeasure_sum_finset]
    exact (Finset.sum_le_sum fun j _ ↦ hT j).trans_eq (by simp)
  have hZ₂_meas : setMeasure H w Z₂ ≤ β / (4 * (2 - β)) := by
    calc
      setMeasure H w Z₂ ≤ multisetMeasure H w M_T / α₂ :=
        setMeasure_prefixDenseSet_le he hw hv hα₂_pos M_T
      _ ≤ ((s : ℝ) * τ) / α₂ := div_le_div_of_nonneg_right hMT_meas hα₂_pos.le
      _ = β / (4 * (2 - β)) := by simp only [α₂]; field_simp
  have hκ_le : (κ : ℝ) ≤ β * r / (4 * (2 - β)) :=
    Nat.floor_le (zero_le_one.trans ((Nat.one_le_floor_iff _).mp hκ))
  have hVκ_meas : setMeasure H w (initialSegment v κ) ≤ β / (4 * (2 - β)) := by
    rw [setMeasure_def]
    have hcard_le : ((initialSegment v κ).card : ℝ) ≤ (κ : ℝ) := by
      rw [card_initialSegment_eq_min]; exact_mod_cast min_le_right n κ
    calc
      ∑ x ∈ initialSegment v κ, vertexMeasure H w x
        ≤ ∑ _ ∈ initialSegment v κ, (1 / r) :=
          Finset.sum_le_sum fun x _ ↦ by simpa using hμ_le (v.symm x)
      _ = ((initialSegment v κ).card : ℝ) * (1 / r) := by simp
      _ ≤ (κ : ℝ) * (1 / r) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ (β * r / (4 * (2 - β))) * (1 / r) := mul_le_mul_of_nonneg_right hκ_le (by positivity)
      _ = β / (4 * (2 - β)) := by field_simp
  let bad : Finset V := Z₁ ∪ Z₂ ∪ initialSegment v κ
  have hbad_lt_one : setMeasure H w bad < 1 := by
    have hunion1 := setMeasure_union_le hw (Z₁ ∪ Z₂) (initialSegment v κ)
    have hunion2 := setMeasure_union_le hw Z₁ Z₂
    have hpos_term : 0 < β / (2 * (2 - β)) := by positivity
    calc
      setMeasure H w bad
        ≤ setMeasure H w Z₁ + setMeasure H w Z₂ + setMeasure H w (initialSegment v κ) := by linarith
      _ ≤ (1 - β / (2 - β)) + β / (4 * (2 - β)) + β / (4 * (2 - β)) := by linarith
      _ = 1 - β / (2 * (2 - β)) := by field_simp; ring
      _ < 1 := by linarith
  have hbad_ne_univ : bad ≠ Finset.univ := fun heq ↦ by
    simp [heq, setMeasure_univ he] at hbad_lt_one
  obtain ⟨x, -, hx_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ bad, hbad_ne_univ⟩))
  let i : Fin n := v.symm x
  have hvi : v i = x := v.apply_symm_apply x
  rw [← hvi] at hx_not_bad
  simp only [bad, Finset.mem_union, not_or] at hx_not_bad
  rcases hx_not_bad with ⟨⟨hnot_Z₁, hnot_Z₂⟩, hnot_Vκ⟩
  refine ⟨i.val + 1, ?_, Nat.succ_le_of_lt i.isLt, ?_, ?_⟩
  · rw [mem_initialSegment, Equiv.symm_apply_apply, not_lt] at hnot_Vκ
    exact Nat.lt_succ_of_le hnot_Vκ
  · have hnot_filt : ¬ (((R ∩ initialSegment v (i.val + 1)).card : ℝ) <
        β * ((i.val : ℝ) + 1) / 2) := fun hlt ↦
      hnot_Z₁ (Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨mem_univ i, hlt⟩, rfl⟩)
    push Not at hnot_filt
    simpa [Nat.cast_add, Nat.cast_one] using hnot_filt
  · rw [mem_prefixDenseSet, Equiv.symm_apply_apply, not_le] at hnot_Z₂
    have hcard_MT : ((M_T.filter (· ∈ initialSegment v (i.val + 1))).card : ℝ) =
        ∑ j : Fin s, ((T j ∩ initialSegment v (i.val + 1)).card : ℝ) := by
      exact_mod_cast card_filter_sum_finset_eq_sum_card_inter Finset.univ T
        (initialSegment v (i.val + 1))
    rw [hcard_MT] at hnot_Z₂
    simpa [α₂, Nat.cast_add, Nat.cast_one] using hnot_Z₂

end Papers.arxiv_2608_16740
