module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Using
   Ray-shooting Queries for Sublinear Algorithms for Dominating Sets in RDV Graphs",
   arXiv:2601.04626, https://arxiv.org/abs/2601.04626. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2601_04626.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# Booth–Johnson Greedy Algorithm for Minimum Dominating Sets in RDV Graphs

This module formalizes the Booth–Johnson greedy algorithm (`main.tex:467-482`, [BoothJ82]) for
computing a minimum dominating set in an RDV graph along any bottom-up enumeration $z_1, \dots,
z_n$, together with its complete optimality proof under standard Lean axioms, and the Section 5
(`main.tex:880-886`) perfect-elimination and maximum-independent-set results.

## Main definitions

- `maxClosedNeighborIdx`: for vertex index `i`, the maximum index `q` with `order q ∈ N[order i]`.
- `BoothJohnsonState`, `boothJohnsonStep`, `boothJohnsonPrefix`, `boothJohnsonDomSet`:
  the iterative greedy algorithm maintaining dominating set `D`, dominated set `dom`, and the
  2-packing witness set `packing` of triggering undominated vertices.
- `greedyIndepSet`: the Section 5 greedy independent set algorithm along a bottom-up order.

## Main results

- `disjoint_closedNeighborSet_of_not_mem_maxClosedNeighbor`: if `r < j` and `z_j ∉ N[z_{q_r}]`,
  then $N[z_r] \cap N[z_j] = \emptyset$.
- `boothJohnsonDomSet_isMinDominatingSet`: the Booth–Johnson greedy algorithm along any bottom-up
  enumeration of an RDV graph computes a minimum dominating set.
- `isBottomUpOrder_isPerfectElimination` and `greedyIndepSet_isMaximum`: Section 5 remarks
  (`main.tex:884`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_04626

universe u v

/-! ### 1. Maximum Closed-Neighbor Index and 2-Packing Lemma -/

section GreedySpec

variable {V : Type u} {W : Type v} {G : SimpleGraph V}

/-- The finite set of indices `q : Fin n` with `order q ∈ N[order i]`. -/
noncomputable def closedNeighborIdxFinset (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V)
    (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun q => order q ∈ closedNeighborSet G (order i))

/-- Membership characterization for `closedNeighborIdxFinset`. -/
theorem mem_closedNeighborIdxFinset_iff {n : ℕ} (order : Fin n ≃ V) {i q : Fin n} :
    q ∈ closedNeighborIdxFinset G order i ↔ order q ∈ closedNeighborSet G (order i) := by
  classical
  simp [closedNeighborIdxFinset]

/-- `i` always belongs to `closedNeighborIdxFinset G order i`. -/
theorem self_mem_closedNeighborIdxFinset {n : ℕ} (order : Fin n ≃ V) (i : Fin n) :
    i ∈ closedNeighborIdxFinset G order i :=
  (mem_closedNeighborIdxFinset_iff order).mpr (self_mem_closedNeighborSet G _)

/-- `closedNeighborIdxFinset G order i` is always nonempty. -/
theorem closedNeighborIdxFinset_nonempty {n : ℕ} (order : Fin n ≃ V) (i : Fin n) :
    (closedNeighborIdxFinset G order i).Nonempty :=
  ⟨i, self_mem_closedNeighborIdxFinset order i⟩

/-- **Operation A target**: the vertex index $q = \max \{j \mid z_j \in N[z_i]\}$
(`main.tex:474-475, 489`). -/
noncomputable def maxClosedNeighborIdx (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V)
    (i : Fin n) : Fin n :=
  (closedNeighborIdxFinset G order i).max' (closedNeighborIdxFinset_nonempty order i)

/-- `maxClosedNeighborIdx` belongs to the closed neighborhood of `order i`. -/
theorem maxClosedNeighborIdx_mem (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V) (i : Fin n) :
    order (maxClosedNeighborIdx G order i) ∈ closedNeighborSet G (order i) :=
  (mem_closedNeighborIdxFinset_iff order).mp (Finset.max'_mem _ _)

/-- `maxClosedNeighborIdx` maximizes the index among all vertices in $N[z_i]$. -/
theorem le_maxClosedNeighborIdx (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V) {i j : Fin n}
    (hj : order j ∈ closedNeighborSet G (order i)) :
    j ≤ maxClosedNeighborIdx G order i :=
  Finset.le_max' _ j ((mem_closedNeighborIdxFinset_iff order).mpr hj)

/-- In particular, `i ≤ maxClosedNeighborIdx G order i` (`main.tex:513`). -/
theorem self_le_maxClosedNeighborIdx (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V) (i : Fin n) :
    i ≤ maxClosedNeighborIdx G order i :=
  le_maxClosedNeighborIdx G order (self_mem_closedNeighborSet G _)

/-- Characterization of `maxClosedNeighborIdx`: it is the unique index `q` in $N[z_i]$ that is
$\ge$ every element of $N[z_i]$. -/
theorem eq_maxClosedNeighborIdx_iff {n : ℕ} (order : Fin n ≃ V) {i q : Fin n} :
    q = maxClosedNeighborIdx G order i ↔
      order q ∈ closedNeighborSet G (order i) ∧
        ∀ j : Fin n, order j ∈ closedNeighborSet G (order i) → j ≤ q := by
  constructor
  · rintro rfl
    exact ⟨maxClosedNeighborIdx_mem G order i, fun j hj => le_maxClosedNeighborIdx G order hj⟩
  · rintro ⟨hq, hmax⟩
    exact le_antisymm (le_maxClosedNeighborIdx G order hq)
      (hmax _ (maxClosedNeighborIdx_mem G order i))

/-- **Key 2-Packing Lemma for RDV Graphs**: in any bottom-up enumeration of an RDV graph, if
`r < j` and `z_j ∉ N[z_{q_r}]` (where `q_r = maxClosedNeighborIdx G order r`), then the closed
neighborhoods $N[z_r]$ and $N[z_j]$ are disjoint. -/
theorem disjoint_closedNeighborSet_of_not_mem_maxClosedNeighbor (R : RDVRep G W) {n : ℕ}
    {order : Fin n ≃ V} (hord : R.IsBottomUpOrder order) {r j : Fin n} (hrj : r < j)
    (hnotdom : order j ∉ closedNeighborSet G (order (maxClosedNeighborIdx G order r))) :
    Disjoint (closedNeighborSet G (order r)) (closedNeighborSet G (order j)) := by
  have hord' := R.isBottomUpOrder_iff.mp hord
  let q := maxClosedNeighborIdx G order r
  have hrq : r ≤ q := self_le_maxClosedNeighborIdx G order r
  have hq_mem : order q ∈ closedNeighborSet G (order r) := maxClosedNeighborIdx_mem G order r
  have htr_in_q : R.top (order r) ∈ R.path (order q) :=
    R.top_mem_path_of_mem_closedNeighborSet (hord' r q hrq) hq_mem
  rw [Set.disjoint_left]
  intro z hzr hzj
  let w := order.symm z
  have hzw : order w = z := order.apply_symm_apply z
  rw [← hzw] at hzr hzj
  have hwq : w ≤ q := le_maxClosedNeighborIdx G order hzr
  have hdqw : R.depth (R.top (order q)) ≤ R.depth (R.top (order w)) := hord' w q hwq
  have hdj_r : R.depth (R.top (order j)) ≤ R.depth (R.top (order r)) := hord' r j hrj.le
  apply hnotdom
  rw [R.mem_closedNeighborSet_iff_path_inter]
  rcases le_or_gt r w with hrw | hwr
  · -- Case 1: `r ≤ w ≤ q`.
    have htr_in_w : R.top (order r) ∈ R.path (order w) :=
      R.top_mem_path_of_mem_closedNeighborSet (hord' r w hrw) hzr
    obtain ⟨u, huj, huw⟩ := R.mem_closedNeighborSet_iff_path_inter.mp hzj
    obtain ⟨huw1, huw2⟩ := R.mem_path_iff.mp huw
    obtain ⟨_, huj2⟩ := R.mem_path_iff.mp huj
    obtain ⟨_, htr_w2⟩ := R.mem_path_iff.mp htr_in_w
    obtain ⟨_, htr_q2⟩ := R.mem_path_iff.mp htr_in_q
    rcases isTreeAncestor_total_of_common_desc R.isTree R.root huw2 htr_w2 with hu_tr | htr_u
    · -- Subcase 1a: `u` is an ancestor of `t(z_r)`, hence lies on `T(z_q)`.
      refine ⟨u, ?_, huj⟩
      have hu_bq : IsTreeAncestor R.isTree R.root u (R.bot (order q)) :=
        isTreeAncestor_trans R.isTree R.root hu_tr htr_q2
      have hdu : treeDepth R.isTree R.root (R.top (order q)) ≤ treeDepth R.isTree R.root u := by
        rw [← R.depth_eq]
        exact hdqw.trans (by
          rw [R.depth_eq]
          exact treeDepth_le_of_isTreeAncestor R.isTree R.root huw1)
      rw [R.path_eq]
      exact (mem_treeDownwardPath_iff_depth R.isTree R.root
        (R.top_isAncestor_bot (order q))).mpr ⟨hu_bq, hdu⟩
    · -- Subcase 1b: `t(z_r)` is an ancestor of `u`, hence lies on `T(z_j)`.
      refine ⟨R.top (order r), htr_in_q, ?_⟩
      have htr_bj : IsTreeAncestor R.isTree R.root (R.top (order r)) (R.bot (order j)) :=
        isTreeAncestor_trans R.isTree R.root htr_u huj2
      rw [R.path_eq]
      exact (mem_treeDownwardPath_iff_depth R.isTree R.root
        (R.top_isAncestor_bot (order j))).mpr ⟨htr_bj, by simpa only [R.depth_eq] using hdj_r⟩
  · -- Case 2: `w < r < j`.
    have htw_in_r : R.top (order w) ∈ R.path (order r) :=
      R.top_mem_path_of_mem_closedNeighborSet (hord' w r hwr.le)
        (mem_closedNeighborSet_comm.mp hzr)
    have htw_in_j : R.top (order w) ∈ R.path (order j) :=
      R.top_mem_path_of_mem_closedNeighborSet (hord' w j (hwr.trans hrj).le)
        (mem_closedNeighborSet_comm.mp hzj)
    have hrj_adj : order j ∈ closedNeighborSet G (order r) :=
      R.mem_closedNeighborSet_iff_path_inter.mpr ⟨R.top (order w), htw_in_r, htw_in_j⟩
    have htr_in_j : R.top (order r) ∈ R.path (order j) :=
      R.top_mem_path_of_mem_closedNeighborSet hdj_r hrj_adj
    exact ⟨R.top (order r), htr_in_q, htr_in_j⟩

/-! ### 2. Booth–Johnson Greedy Algorithm & Optimality (`main.tex:467-482`) -/

/-- State of the Booth–Johnson greedy algorithm after processing a prefix of vertices:
the chosen dominating set `domSet`, the set of dominated vertex indices `dominated`, and the
2-packing certificate `packing` of triggering undominated indices. -/
@[ext]
structure BoothJohnsonState (n : ℕ) where
  /-- Indices added to the dominating set $D$. -/
  domSet : Finset (Fin n)
  /-- Indices currently marked "dominated". -/
  dominated : Finset (Fin n)
  /-- Triggering undominated indices $i_1 < \dots < i_k$ (forming a 2-packing). -/
  packing : Finset (Fin n)

/-- Initial empty state of the Booth–Johnson algorithm. -/
def BoothJohnsonState.empty (n : ℕ) : BoothJohnsonState n :=
  ⟨∅, ∅, ∅⟩

/-- Single iteration of the Booth–Johnson greedy algorithm at vertex index `i`
(`main.tex:474-476`). -/
noncomputable def boothJohnsonStep (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V)
    (st : BoothJohnsonState n) (i : Fin n) : BoothJohnsonState n := by
  classical
  exact if i ∈ st.dominated then st
  else
    let q := maxClosedNeighborIdx G order i
    ⟨insert q st.domSet, st.dominated ∪ closedNeighborIdxFinset G order q, insert i st.packing⟩

/-- State after running the first `k` iterations (`0 ≤ k ≤ n`) of the Booth–Johnson algorithm. -/
noncomputable def boothJohnsonPrefix (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V) :
    (k : ℕ) → k ≤ n → BoothJohnsonState n
  | 0, _ => BoothJohnsonState.empty n
  | k + 1, hk =>
    boothJohnsonStep G order (boothJohnsonPrefix G order k (Nat.le_of_succ_le hk)) ⟨k, hk⟩

/-- The dominating set of vertices produced by the Booth–Johnson greedy algorithm. -/
noncomputable def boothJohnsonDomSet (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V) :
    Finset V := by
  classical
  exact (boothJohnsonPrefix G order n le_rfl).domSet.image order

/-- Initial state characterization for `boothJohnsonPrefix`. -/
theorem boothJohnsonPrefix_zero (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V) :
    boothJohnsonPrefix G order 0 (Nat.zero_le n) = ⟨∅, ∅, ∅⟩ := by rfl

/-- Step characterization for `boothJohnsonPrefix`. -/
theorem boothJohnsonPrefix_succ (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V)
    (k : ℕ) (hk : k + 1 ≤ n) :
    boothJohnsonPrefix G order (k + 1) hk =
      boothJohnsonStep G order (boothJohnsonPrefix G order k (Nat.le_of_succ_le hk)) ⟨k, hk⟩ := by
  rfl

/-- Unfolding characterization for `boothJohnsonStep` when `i` is already dominated. -/
theorem boothJohnsonStep_of_mem (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V)
    (st : BoothJohnsonState n) {i : Fin n} (hi : i ∈ st.dominated) :
    boothJohnsonStep G order st i = st := by
  classical
  simp [boothJohnsonStep, hi]

/-- Unfolding characterization for `boothJohnsonStep` when `i` is undominated. -/
theorem boothJohnsonStep_of_notMem (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V)
    (st : BoothJohnsonState n) {i : Fin n} (hi : i ∉ st.dominated) :
    boothJohnsonStep G order st i =
      ⟨insert (maxClosedNeighborIdx G order i) st.domSet,
        st.dominated ∪ closedNeighborIdxFinset G order (maxClosedNeighborIdx G order i),
        insert i st.packing⟩ := by
  classical
  simp [boothJohnsonStep, hi]

/-- Characterization of `boothJohnsonDomSet` for any `DecidableEq V` instance. -/
theorem boothJohnsonDomSet_eq [DecidableEq V] (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V) :
    boothJohnsonDomSet G order = (boothJohnsonPrefix G order n le_rfl).domSet.image order := by
  classical
  unfold boothJohnsonDomSet
  convert rfl

/-- Loop invariant of the Booth–Johnson greedy algorithm after `k` iterations. -/
def BoothJohnsonInv (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V) (k : ℕ)
    (st : BoothJohnsonState n) : Prop :=
  (∀ j : Fin n, j ∈ st.dominated ↔ ∃ q ∈ st.domSet, order j ∈ closedNeighborSet G (order q)) ∧
  (∀ j : Fin n, j.val < k → j ∈ st.dominated) ∧
  (∀ r ∈ st.packing, r.val < k) ∧
  (st.domSet = st.packing.image (maxClosedNeighborIdx G order)) ∧
  (Set.InjOn (maxClosedNeighborIdx G order) (st.packing : Set (Fin n))) ∧
  (∀ r ∈ st.packing, ∀ s ∈ st.packing, r ≠ s →
    Disjoint (closedNeighborSet G (order r)) (closedNeighborSet G (order s)))

/-- Under `BoothJohnsonInv`, a vertex index belongs to `st.dominated` iff it is dominated by
`st.domSet`. -/
theorem BoothJohnsonInv.dominated_iff {n : ℕ} {order : Fin n ≃ V} {k : ℕ}
    {st : BoothJohnsonState n} (h : BoothJohnsonInv G order k st) (j : Fin n) :
    j ∈ st.dominated ↔ ∃ q ∈ st.domSet, order j ∈ closedNeighborSet G (order q) :=
  h.1 j

/-- Under `BoothJohnsonInv`, every index `< k` belongs to `st.dominated`. -/
theorem BoothJohnsonInv.lt_mem_dominated {n : ℕ} {order : Fin n ≃ V} {k : ℕ}
    {st : BoothJohnsonState n} (h : BoothJohnsonInv G order k st) {j : Fin n} (hj : j.val < k) :
    j ∈ st.dominated :=
  h.2.1 j hj

/-- The Booth–Johnson loop invariant holds at every step `k ≤ n` for any RDV graph in bottom-up
order. -/
theorem boothJohnsonInv_prefix (R : RDVRep G W) {n : ℕ} {order : Fin n ≃ V}
    (hord : R.IsBottomUpOrder order) :
    ∀ (k : ℕ) (hk : k ≤ n), BoothJohnsonInv G order k (boothJohnsonPrefix G order k hk) := by
  classical
  intro k hk
  induction k with
  | zero =>
    simp [BoothJohnsonInv, boothJohnsonPrefix, BoothJohnsonState.empty]
  | succ k ih =>
    set st := boothJohnsonPrefix G order k (Nat.le_of_succ_le hk)
    obtain ⟨hdom_iff, hcov, hpack_lt, hdom_eq, hinj, hpack_disj⟩ := ih (Nat.le_of_succ_le hk)
    let i : Fin n := ⟨k, hk⟩
    change BoothJohnsonInv G order (k + 1) (boothJohnsonStep G order st i)
    simp only [boothJohnsonStep]
    split_ifs with hidom
    · refine ⟨hdom_iff, ?_, ?_, hdom_eq, hinj, hpack_disj⟩
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hcov j hlt
        · exact (Fin.ext heq : j = i) ▸ hidom
      · intro r hr
        exact (hpack_lt r hr).trans (Nat.lt_succ_self k)
    · let q := maxClosedNeighborIdx G order i
      have hnot_pack_dom : ∀ r ∈ st.packing,
          order i ∉ closedNeighborSet G (order (maxClosedNeighborIdx G order r)) := by
        intro r hr hmem
        apply hidom
        rw [hdom_iff]
        refine ⟨maxClosedNeighborIdx G order r, ?_, hmem⟩
        rw [hdom_eq]
        exact Finset.mem_image_of_mem _ hr
      have hi_not_pack : i ∉ st.packing := fun hi => by
        have := hpack_lt i hi
        simp [i] at this
      have hdisj_i : ∀ r ∈ st.packing,
          Disjoint (closedNeighborSet G (order r)) (closedNeighborSet G (order i)) := by
        intro r hr
        have hri : r < i := Fin.mk_lt_mk.mpr (hpack_lt r hr)
        exact disjoint_closedNeighborSet_of_not_mem_maxClosedNeighbor R hord hri
          (hnot_pack_dom r hr)
      have hq_not_mem : q ∉ st.domSet := by
        intro hq
        rw [hdom_eq, Finset.mem_image] at hq
        obtain ⟨r, hr, hrq⟩ := hq
        have hmem_i : order i ∈ closedNeighborSet G (order q) :=
          mem_closedNeighborSet_comm.mp (maxClosedNeighborIdx_mem G order i)
        exact hnot_pack_dom r hr (hrq.symm ▸ hmem_i)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        simp only [Finset.mem_union, mem_closedNeighborIdxFinset_iff, Finset.mem_insert]
        rw [hdom_iff]
        constructor
        · rintro (⟨d, hd, hjd⟩ | hq_j)
          · exact ⟨d, Or.inr hd, hjd⟩
          · exact ⟨q, Or.inl rfl, hq_j⟩
        · rintro ⟨d, rfl | hd, hjd⟩
          · exact Or.inr hjd
          · exact Or.inl ⟨d, hd, hjd⟩
      · intro j hj
        simp only [Finset.mem_union, mem_closedNeighborIdxFinset_iff]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact Or.inl (hcov j hlt)
        · have hji : j = i := Fin.ext heq
          rw [hji]
          exact Or.inr (mem_closedNeighborSet_comm.mp (maxClosedNeighborIdx_mem G order i))
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact Nat.lt_succ_self k
        · exact (hpack_lt r hr').trans (Nat.lt_succ_self k)
      · rw [Finset.image_insert, hdom_eq]
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · rfl
        · exfalso
          apply hq_not_mem
          rw [hdom_eq]
          dsimp only [q]
          rw [hab]
          exact Finset.mem_image_of_mem _ hb'
        · exfalso
          apply hq_not_mem
          rw [hdom_eq]
          dsimp only [q]
          rw [← hab]
          exact Finset.mem_image_of_mem _ ha'
        · exact hinj ha' hb' hab
      · intro r hr s hs hrs
        rcases Finset.mem_insert.mp hr with rfl | hr' <;>
          rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact (hrs rfl).elim
        · exact (hdisj_i s hs').symm
        · exact hdisj_i r hr'
        · exact hpack_disj r hr' s hs' hrs

/-- **Booth–Johnson Optimality Theorem (`main.tex:478-480`, [BoothJ82])**:
The Booth–Johnson greedy algorithm run on any RDV graph `G` with any bottom-up enumeration `order`
computes a **minimum dominating set** of `G`. -/
theorem boothJohnsonDomSet_isMinDominatingSet (R : RDVRep G W) {n : ℕ} {order : Fin n ≃ V}
    (hord : R.IsBottomUpOrder order) :
    IsMinDominatingSet G (boothJohnsonDomSet G order) := by
  classical
  set st := boothJohnsonPrefix G order n le_rfl
  obtain ⟨hdom_iff, hcov, _, hdom_eq, hinj, hpack_disj⟩ := boothJohnsonInv_prefix R hord n le_rfl
  have hdom : G.IsDominatingSet ((boothJohnsonDomSet G order : Finset V) : Set V) := by
    rw [isDominatingSet_iff_closedNeighborSet]
    intro v
    let j := order.symm v
    have hj_dom : j ∈ st.dominated := hcov j j.isLt
    obtain ⟨q, hq, hqv⟩ := (hdom_iff j).mp hj_dom
    refine ⟨order q, ?_, ?_⟩
    · simp only [Finset.mem_coe, boothJohnsonDomSet]
      exact Finset.mem_image_of_mem order hq
    · rw [order.apply_symm_apply v] at hqv
      exact mem_closedNeighborSet_comm.mp hqv
  let P : Finset V := st.packing.image order
  have hpack : ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
      Disjoint (closedNeighborSet G u) (closedNeighborSet G v) := by
    intro u hu v hv huv
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
    exact hpack_disj r hr s hs (fun h => huv (congrArg order h))
  have hcard : (boothJohnsonDomSet G order).card = P.card := by
    rw [boothJohnsonDomSet, Finset.card_image_of_injective _ order.injective,
      Finset.card_image_of_injective _ order.injective, hdom_eq,
      Finset.card_image_of_injOn hinj]
  exact isMinDominatingSet_of_packing hdom hpack hcard

/-! ### 3. Section 5 Remarks: Perfect Elimination Order and Maximum Independent Set -/

/-- **Section 5 remark (`main.tex:884`)**: every bottom-up enumeration of an RDV graph is a
perfect elimination order (for any $i < j$, $i < k$, $j \neq k$, if $z_i$ is adjacent to both
$z_j$ and $z_k$, then $z_j$ and $z_k$ are adjacent). -/
theorem isBottomUpOrder_isPerfectElimination (R : RDVRep G W) {n : ℕ} {order : Fin n ≃ V}
    (hord : R.IsBottomUpOrder order) {i j k : Fin n} (hij : i < j) (hik : i < k) (hjk : j ≠ k)
    (hadj1 : G.Adj (order i) (order j)) (hadj2 : G.Adj (order i) (order k)) :
    G.Adj (order j) (order k) := by
  have hord' := R.isBottomUpOrder_iff.mp hord
  have h1 : R.top (order i) ∈ R.path (order j) :=
    R.top_mem_path_of_mem_closedNeighborSet (hord' i j hij.le)
      (mem_closedNeighborSet_iff.mpr (Or.inr hadj1))
  have h2 : R.top (order i) ∈ R.path (order k) :=
    R.top_mem_path_of_mem_closedNeighborSet (hord' i k hik.le)
      (mem_closedNeighborSet_iff.mpr (Or.inr hadj2))
  rw [R.path_eq] at h1 h2
  exact (R.adj_iff (order j) (order k)).mpr
    ⟨fun h => hjk (order.injective h), R.top (order i), h1, h2⟩

/-- State of the greedy independent-set algorithm (`main.tex:884-885`): chosen independent set
`indepSet` and covered vertices `covered`. -/
@[ext]
structure GreedyIndepState (n : ℕ) where
  /-- Indices added to the independent set $I$. -/
  indepSet : Finset (Fin n)
  /-- Indices currently marked "covered". -/
  covered : Finset (Fin n)

/-- Single iteration of the greedy independent-set algorithm at index `i`. -/
noncomputable def greedyIndepStep (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V)
    (st : GreedyIndepState n) (i : Fin n) : GreedyIndepState n := by
  classical
  exact if i ∈ st.covered then st
  else ⟨insert i st.indepSet, st.covered ∪ closedNeighborIdxFinset G order i⟩

/-- Prefix state after `k ≤ n` iterations of the greedy independent-set algorithm. -/
noncomputable def greedyIndepPrefix (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V) :
    (k : ℕ) → k ≤ n → GreedyIndepState n
  | 0, _ => ⟨∅, ∅⟩
  | k + 1, hk =>
    greedyIndepStep G order (greedyIndepPrefix G order k (Nat.le_of_succ_le hk)) ⟨k, hk⟩

/-- The independent set returned by the Section 5 greedy algorithm. -/
noncomputable def greedyIndepSet (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V) : Finset V := by
  classical
  exact (greedyIndepPrefix G order n le_rfl).indepSet.image order

/-- Initial state characterization for `greedyIndepPrefix`. -/
theorem greedyIndepPrefix_zero (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V) :
    greedyIndepPrefix G order 0 (Nat.zero_le n) = ⟨∅, ∅⟩ := by rfl

/-- Step characterization for `greedyIndepPrefix`. -/
theorem greedyIndepPrefix_succ (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V)
    (k : ℕ) (hk : k + 1 ≤ n) :
    greedyIndepPrefix G order (k + 1) hk =
      greedyIndepStep G order (greedyIndepPrefix G order k (Nat.le_of_succ_le hk)) ⟨k, hk⟩ := by
  rfl

/-- Unfolding characterization for `greedyIndepStep` when `i` is already covered. -/
theorem greedyIndepStep_of_mem (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V)
    (st : GreedyIndepState n) {i : Fin n} (hi : i ∈ st.covered) :
    greedyIndepStep G order st i = st := by
  classical
  simp [greedyIndepStep, hi]

/-- Unfolding characterization for `greedyIndepStep` when `i` is not covered. -/
theorem greedyIndepStep_of_notMem (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V)
    (st : GreedyIndepState n) {i : Fin n} (hi : i ∉ st.covered) :
    greedyIndepStep G order st i =
      ⟨insert i st.indepSet, st.covered ∪ closedNeighborIdxFinset G order i⟩ := by
  classical
  simp [greedyIndepStep, hi]

/-- Characterization of `greedyIndepSet` for any `DecidableEq V` instance. -/
theorem greedyIndepSet_eq [DecidableEq V] (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V) :
    greedyIndepSet G order = (greedyIndepPrefix G order n le_rfl).indepSet.image order := by
  classical
  unfold greedyIndepSet
  convert rfl

/-- **Section 5 Maximum Independent Set Theorem (`main.tex:884`)**:
The greedy independent-set algorithm along any bottom-up enumeration of an RDV graph produces a
maximum independent set of `G`. -/
theorem greedyIndepSet_isMaximum (R : RDVRep G W) {n : ℕ} {order : Fin n ≃ V}
    (hord : R.IsBottomUpOrder order) :
    G.IsIndepSet (greedyIndepSet G order : Set V) ∧
      ∀ I' : Finset V, G.IsIndepSet (I' : Set V) → I'.card ≤ (greedyIndepSet G order).card := by
  classical
  have hinv : ∀ (k : ℕ) (hk : k ≤ n),
      let st := greedyIndepPrefix G order k hk
      (∀ a ∈ st.indepSet, ∀ b ∈ st.indepSet, ¬ G.Adj (order a) (order b)) ∧
      (∀ j : Fin n, j ∈ st.covered ↔ ∃ r ∈ st.indepSet, order j ∈ closedNeighborSet G (order r)) ∧
      (∀ j : Fin n, j.val < k →
        ∃ r ∈ st.indepSet, r ≤ j ∧ order j ∈ closedNeighborSet G (order r)) ∧
      (∀ r ∈ st.indepSet, r.val < k) := by
    intro k hk
    induction k with
    | zero => simp [greedyIndepPrefix]
    | succ k ih =>
      set st := greedyIndepPrefix G order k (Nat.le_of_succ_le hk)
      obtain ⟨hind, hcov_iff, hcov_le, hlt_k⟩ := ih (Nat.le_of_succ_le hk)
      let i : Fin n := ⟨k, hk⟩
      dsimp only [greedyIndepPrefix, greedyIndepStep]
      split_ifs with hicov
      · refine ⟨hind, hcov_iff, ?_, fun r hr => (hlt_k r hr).trans (Nat.lt_succ_self k)⟩
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hcov_le j hlt
        · have hji : j = i := Fin.ext heq
          obtain ⟨r, hr, hri⟩ := (hcov_iff i).mp hicov
          exact ⟨r, hr, hji ▸ Fin.mk_le_mk.mpr (hlt_k r hr).le, hji ▸ hri⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro a ha b hb hadj
          rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact G.loopless.irrefl _ hadj
          · exact hicov ((hcov_iff i).mpr
              ⟨b, hb', mem_closedNeighborSet_iff.mpr (Or.inr hadj.symm)⟩)
          · exact hicov ((hcov_iff i).mpr ⟨a, ha', mem_closedNeighborSet_iff.mpr (Or.inr hadj)⟩)
          · exact hind a ha' b hb' hadj
        · intro j
          simp only [Finset.mem_union, mem_closedNeighborIdxFinset_iff, Finset.mem_insert]
          rw [hcov_iff]
          constructor
          · rintro (⟨r, hr, h⟩ | hi)
            · exact ⟨r, Or.inr hr, h⟩
            · exact ⟨i, Or.inl rfl, hi⟩
          · rintro ⟨r, rfl | hr, h⟩
            · exact Or.inr h
            · exact Or.inl ⟨r, hr, h⟩
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · obtain ⟨r, hr, hrj, hmem⟩ := hcov_le j hlt
            exact ⟨r, Finset.mem_insert_of_mem hr, hrj, hmem⟩
          · have hji : j = i := Fin.ext heq
            exact ⟨i, Finset.mem_insert_self i _, hji ▸ le_rfl,
              hji ▸ self_mem_closedNeighborSet G _⟩
        · intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact Nat.lt_succ_self k
          · exact (hlt_k r hr').trans (Nat.lt_succ_self k)
  set st := greedyIndepPrefix G order n le_rfl
  obtain ⟨hind, _, hcov_le, _⟩ := hinv n le_rfl
  refine ⟨?_, fun I' hI' => ?_⟩
  · intro u hu v hv _ hadj
    simp only [Finset.mem_coe, greedyIndepSet, Finset.mem_image] at hu hv
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hv
    exact hind a ha b hb hadj
  · have hchoose : ∀ v : V, ∃ r ∈ st.indepSet,
        r ≤ order.symm v ∧ v ∈ closedNeighborSet G (order r) := by
      intro v
      obtain ⟨r, hr, hrle, hmem⟩ := hcov_le (order.symm v) (order.symm v).isLt
      rw [order.apply_symm_apply v] at hmem
      exact ⟨r, hr, hrle, hmem⟩
    choose f hf_mem hf_le hf_nb using hchoose
    have hinj : Set.InjOn f (I' : Set V) := by
      intro u hu v hv heq
      by_contra hne
      let r := f u
      have hru1 : r ≤ order.symm u := hf_le u
      have hru2 : u ∈ closedNeighborSet G (order r) := hf_nb u
      have hrv1 : r ≤ order.symm v := by dsimp only [r]; rw [heq]; exact hf_le v
      have hrv2 : v ∈ closedNeighborSet G (order r) := by dsimp only [r]; rw [heq]; exact hf_nb v
      have hnotadj : ¬ G.Adj u v := hI' (Finset.mem_coe.mp hu) (Finset.mem_coe.mp hv) hne
      rcases mem_closedNeighborSet_iff.mp hru2 with hur | hadju
      · rcases mem_closedNeighborSet_iff.mp hrv2 with hvr | hadjv
        · exact hne (hur.trans hvr.symm)
        · exact hnotadj (hur ▸ hadjv)
      · rcases mem_closedNeighborSet_iff.mp hrv2 with hvr | hadjv
        · exact hnotadj (hvr ▸ hadju.symm)
        · have hlt_u : r < order.symm u := lt_of_le_of_ne hru1 fun h =>
            G.loopless.irrefl _ (by rw [h, order.apply_symm_apply] at hadju; exact hadju)
          have hlt_v : r < order.symm v := lt_of_le_of_ne hrv1 fun h =>
            G.loopless.irrefl _ (by rw [h, order.apply_symm_apply] at hadjv; exact hadjv)
          have hne_idx : order.symm u ≠ order.symm v := fun h => hne (order.symm.injective h)
          have hadj_uv := isBottomUpOrder_isPerfectElimination R hord hlt_u hlt_v hne_idx
            (by rwa [order.apply_symm_apply]) (by rwa [order.apply_symm_apply])
          rw [order.apply_symm_apply, order.apply_symm_apply] at hadj_uv
          exact hnotadj hadj_uv
    have hle : I'.card ≤ st.indepSet.card :=
      Finset.card_le_card_of_injOn f (fun u _ => hf_mem u) hinj
    rwa [greedyIndepSet, Finset.card_image_of_injective _ order.injective]

end GreedySpec

end Papers.arxiv_2601_04626
