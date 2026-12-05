module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debanjan Dutta, Anish Chakrabarty, Swagatam
   Das, "Chain-of-Thought Shows the Path to a Tree: Realizing Branching Complexity",
   arXiv:2608.11716, https://arxiv.org/abs/2608.11716. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11716.TreesAndPaths
public import Papers.arxiv_2608_11716.DfsDyn
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith

/-!
# Rooted Tree Strahler Number and DFS Dynamic Invariant

This module defines the rooted Strahler number `treeStrahler T r` of a finite tree
`(T : SimpleGraph (Fin n), hT : T.IsTree, r : Fin n)` by converting `(T, r)` into its canonical
`OrderedTree` (ordering children by `Fin n`), and proves the exact DFS dynamic Strahler invariant
(`obs:dynamicstrdfs`) required by Theorem `thm:cottreestrahler` (`main.tex:454-473, 938-1060`).

## Main definitions

* `treeChildren`: ordered list of children of `u` in `(T, r)`.
* `treeToOrderedTree`, `treeStrahler`, `treeNodeStrahler`: canonical ordered tree and Strahler
  number of `(T, r)`.
* `dfsLastVisit`: rightmost step `k ≤ t` with `(dfsRun G r k).cur = some v`.
* `dfsStrahlerFold`, `dfsStrahlerAt`: step-by-step `(M_t, c_t)` dynamic matching
  `thm:cottreestrahler`.

## Main results

* `tree_adj_dist_cases`, `tree_unique_parent`: rooted tree parent/child structure.
* `dfsTreeStrahlerInv_run`, `dfsStrahlerAt_correct`: proves `(dfsStrahlerAt T r (2 * n - 1)).1 =
  treeStrahler T r` and bounds `(dfsStrahlerAt T r t).2 ≤ 1`, `(dfsStrahlerAt T r t).1 ≤ n`.
-/

public section

namespace Papers.arxiv_2608_11716

/-! ### Section 1: Rooted Finite Trees and Canonical `OrderedTree` -/

/-- In a tree, the unique simple path between `a` and `b` has length equal to `T.dist a b`. -/
theorem tree_path_length_eq_dist {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {a b : Fin n} (p : T.Walk a b) (hp : p.IsPath) : p.length = T.dist a b := by
  obtain ⟨w, hw⟩ := hT.connected.exists_walk_length_eq_dist a b
  have hlen_le : w.bypass.length ≤ T.dist a b := by
    rw [← hw]; exact SimpleGraph.Walk.length_bypass_le_length w
  have huniq : p = w.bypass := (hT.existsUnique_path a b).unique hp w.bypass_isPath
  rw [huniq]
  exact le_antisymm hlen_le (T.dist_le w.bypass)

/-- In an `n`-vertex tree, every distance is strictly less than `n`. -/
theorem tree_dist_lt {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (a b : Fin n) :
    T.dist a b < n := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path a b
  have hlen : p.length = T.dist a b := tree_path_length_eq_dist hT p hp
  have hnodup : p.support.Nodup := hp.support_nodup
  have hcard : p.support.length ≤ n := by
    have h := hnodup.length_le_card
    simpa [Fintype.card_fin] using h
  have hsupp : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  omega

/-- Every vertex on the unique path from `r` to `u` has distance `≤ T.dist r u` from `r`. -/
private theorem tree_dist_le_of_mem_path {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {r u x : Fin n} (p : T.Walk r u) (hp : p.IsPath) (hx : x ∈ p.support) :
    T.dist r x ≤ T.dist r u := by
  have h1 : T.dist r x ≤ (p.takeUntil x hx).length := T.dist_le _
  have h2 : (p.takeUntil x hx).length ≤ p.length :=
    SimpleGraph.Walk.length_takeUntil_le_length p hx
  rw [tree_path_length_eq_dist hT p hp] at h2
  exact le_trans h1 h2

/-- Every adjacent pair `{u, v}` in a rooted tree `(T, r)` differs in depth by exactly `1`. -/
theorem tree_adj_dist_cases {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r u v : Fin n)
    (hadj : T.Adj u v) :
    T.dist r v = T.dist r u + 1 ∨ T.dist r u = T.dist r v + 1 := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path r u
  obtain ⟨q, hq, _⟩ := hT.existsUnique_path r v
  by_cases hv : v ∈ p.support
  · right
    have hq_path : (p.takeUntil v hv).IsPath := hp.takeUntil hv
    have hq_eq : p.takeUntil v hv = q := (hT.existsUnique_path r v).unique hq_path hq
    have hu_not : u ∉ q.support := by
      intro hu
      rw [← hq_eq] at hu
      have hne : u ≠ v := T.ne_of_adj hadj
      have hsplit := SimpleGraph.Walk.take_spec p hv
      have hdrop_ne : ¬ (p.dropUntil v hv).Nil := fun hnil ↦
        hne (SimpleGraph.Walk.Nil.eq hnil).symm
      have hdrop_len : 1 ≤ (p.dropUntil v hv).length := by
        cases h : p.dropUntil v hv with
        | nil => rw [h] at hdrop_ne; exact (hdrop_ne SimpleGraph.Walk.Nil.nil).elim
        | cons _ _ => simp
      have htake_lt : (p.takeUntil v hv).length < p.length := by
        have hlen := congrArg SimpleGraph.Walk.length hsplit
        rw [SimpleGraph.Walk.length_append] at hlen
        omega
      have hu_le : T.dist r u ≤ (p.takeUntil v hv).length := by
        have h' : T.dist r u ≤ ((p.takeUntil v hv).takeUntil u hu).length := T.dist_le _
        exact le_trans h' (SimpleGraph.Walk.length_takeUntil_le_length _ hu)
      rw [tree_path_length_eq_dist hT p hp] at htake_lt
      omega
    have hcat_path : (q.concat hadj.symm).IsPath := hq.concat hu_not hadj.symm
    have hp_len := tree_path_length_eq_dist hT (q.concat hadj.symm) hcat_path
    rw [SimpleGraph.Walk.length_concat, tree_path_length_eq_dist hT q hq] at hp_len
    exact hp_len.symm
  · left
    have hcat_path : (p.concat hadj).IsPath := hp.concat hv hadj
    have hq_len := tree_path_length_eq_dist hT (p.concat hadj) hcat_path
    rw [SimpleGraph.Walk.length_concat, tree_path_length_eq_dist hT p hp] at hq_len
    exact hq_len.symm

/-- Every non-root vertex `u ≠ r` in a rooted tree `(T, r)` has a unique parent `p` with
`T.Adj p u` and `T.dist r u = T.dist r p + 1`. -/
theorem tree_unique_parent {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r u : Fin n)
    (hu : u ≠ r) :
    ∃! p : Fin n, T.Adj p u ∧ T.dist r u = T.dist r p + 1 := by
  obtain ⟨w, hw⟩ := hT.connected.exists_walk_length_eq_dist r u
  have hne : ¬ w.Nil := fun hnil ↦ hu (SimpleGraph.Walk.Nil.eq hnil).symm
  refine ⟨w.penultimate, ⟨w.adj_penultimate hne, ?_⟩, ?_⟩
  · have h1 : T.dist r w.penultimate ≤ w.dropLast.length := T.dist_le w.dropLast
    have h2 : w.dropLast.length + 1 = w.length := SimpleGraph.Walk.length_dropLast_add_one hne
    have h3 : T.dist r u ≤ T.dist r w.penultimate + 1 := by
      obtain ⟨w0, hw0⟩ := hT.connected.exists_walk_length_eq_dist r w.penultimate
      exact (T.dist_le (w0.concat (w.adj_penultimate hne))).trans (by simp [hw0])
    omega
  · intro p ⟨hadj, hdist⟩
    obtain ⟨q1, hq1, _⟩ := hT.existsUnique_path r p
    obtain ⟨q2, hq2, _⟩ := hT.existsUnique_path r w.penultimate
    have hu1 : u ∉ q1.support := fun hmem ↦ by
      have := tree_dist_le_of_mem_path hT q1 hq1 hmem; omega
    have hu2 : u ∉ q2.support := fun hmem ↦ by
      have h1 : T.dist r w.penultimate ≤ w.dropLast.length := T.dist_le w.dropLast
      have h2 : w.dropLast.length + 1 = w.length := SimpleGraph.Walk.length_dropLast_add_one hne
      have := tree_dist_le_of_mem_path hT q2 hq2 hmem; omega
    have hp1 : (q1.concat hadj).IsPath := hq1.concat hu1 hadj
    have hp2 : (q2.concat (w.adj_penultimate hne)).IsPath :=
      hq2.concat hu2 (w.adj_penultimate hne)
    have hwalk : q1.concat hadj = q2.concat (w.adj_penultimate hne) :=
      (hT.existsUnique_path r u).unique hp1 hp2
    have hpen := congrArg SimpleGraph.Walk.penultimate hwalk
    simpa [SimpleGraph.Walk.penultimate_concat] using hpen

/-- Ordered list of children of `u` in `(T, r)`, sorted in ascending `Fin n` order. -/
noncomputable def treeChildren {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (r u : Fin n) : List (Fin n) := by
  classical
  exact (List.finRange n).filter fun v ↦ decide (T.Adj u v ∧ T.dist r v = T.dist r u + 1)

theorem mem_treeChildren_iff {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (r u v : Fin n) :
    v ∈ treeChildren T r u ↔ T.Adj u v ∧ T.dist r v = T.dist r u + 1 := by
  classical
  unfold treeChildren
  simp

theorem treeChildren_pairwise_lt {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (r u : Fin n) :
    (treeChildren T r u).Pairwise (· < ·) := by
  classical
  unfold treeChildren
  have hfin : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt
    simp [Fin.lt_def, hlt]
  exact hfin.filter _

/-- Recursive fuel-bounded conversion of a rooted tree `(T, r)` at node `u` to an `OrderedTree`. -/
noncomputable def treeToOrderedTreeFuel {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (r : Fin n) : ℕ → Fin n → OrderedTree
  | 0, _ => .node []
  | fuel + 1, u => .node ((treeChildren T r u).map (treeToOrderedTreeFuel T r fuel))

theorem treeToOrderedTreeFuel_eq_of_le {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T.IsTree) (r : Fin n) :
    ∀ (k : ℕ) (u : Fin n), n - T.dist r u ≤ k →
      ∀ fuel : ℕ, n - T.dist r u ≤ fuel →
        treeToOrderedTreeFuel T r fuel u = treeToOrderedTreeFuel T r (n - T.dist r u) u := by
  intro k
  induction k with
  | zero =>
      intro u hu
      have := tree_dist_lt hT r u
      omega
  | succ k ih =>
      intro u hu fuel hfuel
      have hdu : T.dist r u < n := tree_dist_lt hT r u
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hsub : n - T.dist r u = (n - T.dist r u - 1) + 1 := by omega
      conv_rhs => rw [hsub]
      simp only [treeToOrderedTreeFuel]
      congr 1
      apply List.map_congr_left
      intro c hc
      rw [mem_treeChildren_iff] at hc
      have hdc : T.dist r c < n := tree_dist_lt hT r c
      have h1 := ih c (by omega) f (by omega)
      have h2 := ih c (by omega) (n - T.dist r u - 1) (by omega)
      rw [h1, h2]

/-- Canonical `OrderedTree` associated to a rooted tree `(T, r)` on `Fin n`. -/
noncomputable def treeToOrderedTree {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (r : Fin n) : OrderedTree :=
  treeToOrderedTreeFuel T r n r

/-- Subtree Strahler number `str(u)` of vertex `u` in rooted tree `(T, r)`. -/
noncomputable def treeNodeStrahler {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (r u : Fin n) : ℕ :=
  (treeToOrderedTreeFuel T r (n - T.dist r u) u).strahler

/-- Strahler number `str(G_T)` of a finite rooted tree `(T, r)` (`main.tex:444-451`). -/
noncomputable def treeStrahler {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (r : Fin n) : ℕ :=
  (treeToOrderedTree T r).strahler

theorem treeNodeStrahler_root {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (r : Fin n) :
    treeNodeStrahler T r r = treeStrahler T r := by
  unfold treeNodeStrahler treeStrahler treeToOrderedTree
  simp [SimpleGraph.dist_self]

theorem treeNodeStrahler_eq_fold {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T.IsTree) (r u : Fin n) :
    treeNodeStrahler T r u =
      (strahlerFold ((treeChildren T r u).map (treeNodeStrahler T r))).1 := by
  rw [strahlerFold_fst_eq_listStrahler]
  unfold treeNodeStrahler
  have hdu : T.dist r u < n := tree_dist_lt hT r u
  have hsub : n - T.dist r u = (n - T.dist r u - 1) + 1 := by omega
  conv_lhs => rw [hsub]
  simp only [treeToOrderedTreeFuel, OrderedTree.strahler_node, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  rw [mem_treeChildren_iff] at hc
  dsimp only [Function.comp_apply]
  have heq := treeToOrderedTreeFuel_eq_of_le hT r (n - T.dist r c) c le_rfl
    (n - T.dist r u - 1) (by omega)
  rw [heq]

private theorem strahlerFold_fst_le_succ {xs : List ℕ} {m : ℕ} (h : ∀ x ∈ xs, x ≤ m) :
    (strahlerFold xs).1 ≤ m + 1 := by
  have haux : ∀ (l : List ℕ) (acc : ℕ × ℕ),
      (acc.1 ≤ m ∨ (acc.1 = m + 1 ∧ acc.2 = 0)) →
      (∀ x ∈ l, x ≤ m) →
      let res := l.foldl strahlerStep acc
      res.1 ≤ m ∨ (res.1 = m + 1 ∧ res.2 = 0) := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons s rest ih =>
        intro acc hacc hall
        simp only [List.foldl_cons]
        apply ih
        · have hs : s ≤ m := hall s (by simp)
          rw [strahlerStep_eq]
          by_cases hlt : s < acc.1
          · simpa [hlt] using hacc
          · by_cases heq : s = acc.1
            · subst heq
              simp only [lt_irrefl, ↓reduceIte]
              rcases hacc with hle | ⟨heq1, hc0⟩
              · by_cases hc : 1 ≤ acc.2
                · simp only [hc, ↓reduceIte, show acc.2 ≠ 0 by omega]
                  by_cases hltm : acc.1 < m
                  · left; omega
                  · right; exact ⟨by omega, trivial⟩
                · left; simp [hc]; omega
              · omega
            · left; simp [hlt, heq, hs]
        · intro x hx; exact hall x (List.mem_cons_of_mem _ hx)
  rw [strahlerFold_eq]
  rcases haux xs (0, 0) (Or.inl (Nat.zero_le m)) h with hle | ⟨heq, _⟩ <;> omega

theorem treeNodeStrahler_le_sub_dist {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T.IsTree) (r u : Fin n) :
    treeNodeStrahler T r u ≤ n - 1 - T.dist r u := by
  suffices ∀ k (v : Fin n), n - 1 - T.dist r v ≤ k → treeNodeStrahler T r v ≤ k from
    this (n - 1 - T.dist r u) u le_rfl
  intro k
  induction k with
  | zero =>
      intro v hv
      have hdv : T.dist r v < n := tree_dist_lt hT r v
      have hch_nil : treeChildren T r v = [] := by
        cases hc : treeChildren T r v with
        | nil => rfl
        | cons c _ =>
            have hmem : c ∈ treeChildren T r v := by rw [hc]; simp
            have hcp := (mem_treeChildren_iff T r v c).mp hmem
            have hdc : T.dist r c < n := tree_dist_lt hT r c
            omega
      rw [treeNodeStrahler_eq_fold hT r v, hch_nil, List.map_nil, strahlerFold_eq]; rfl
  | succ k ih =>
      intro v hv
      have hdv : T.dist r v < n := tree_dist_lt hT r v
      rw [treeNodeStrahler_eq_fold hT r v]
      apply strahlerFold_fst_le_succ
      intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      have hcp := (mem_treeChildren_iff T r v c).mp hc
      exact ih c (by omega)

theorem treeNodeStrahler_le {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T.IsTree) (r u : Fin n) :
    treeNodeStrahler T r u ≤ n :=
  (treeNodeStrahler_le_sub_dist hT r u).trans (by omega)

/-! ### Section 2: DFS Dynamic Strahler Trajectory (`obs:dynamicstrdfs`) -/

/-- Rightmost step `k ≤ t` at which `(dfsRun G r k).cur = some v` (matching Head B's timestamp
selection in `thm:cottreestrahler`, `main.tex:962-970`). -/
def dfsLastVisit {n : ℕ} (G : SimpleDigraph n) (r : Fin n) (t : ℕ) (v : Fin n) : ℕ :=
  ((List.range (t + 1)).filter fun k ↦ decide ((dfsRun G r k).cur = some v)).getLastD 0

theorem dfsLastVisit_le {n : ℕ} (G : SimpleDigraph n) (r : Fin n) (t : ℕ) (v : Fin n) :
    dfsLastVisit G r t v ≤ t := by
  unfold dfsLastVisit
  set L := (List.range (t + 1)).filter fun k ↦ decide ((dfsRun G r k).cur = some v)
  cases hL : L with
  | nil => simp
  | cons a rest =>
      have hne : L ≠ [] := by rw [hL]; simp
      have hmem : L.getLast hne ∈ L := List.getLast_mem hne
      have hget : L.getLastD 0 = L.getLast hne := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]; rfl
      rw [← hL, hget]
      have hlt : L.getLast hne < t + 1 := List.mem_range.mp (List.mem_filter.mp hmem).1
      omega

theorem dfsLastVisit_spec {n : ℕ} (G : SimpleDigraph n) (r : Fin n) (t : ℕ) (v : Fin n)
    (hex : ∃ k ≤ t, (dfsRun G r k).cur = some v) :
    let kstar := dfsLastVisit G r t v
    kstar ≤ t ∧
    (dfsRun G r kstar).cur = some v ∧
    ∀ k ≤ t, (dfsRun G r k).cur = some v → k ≤ kstar := by
  set L := (List.range (t + 1)).filter fun k ↦ decide ((dfsRun G r k).cur = some v)
  obtain ⟨k0, hk0_le, hk0_cur⟩ := hex
  have hk0_mem : k0 ∈ L := by
    simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hk0_cur⟩
  have hne : L ≠ [] := List.ne_nil_of_mem hk0_mem
  have hlast_eq : dfsLastVisit G r t v = L.getLast hne := by
    unfold dfsLastVisit
    change L.getLastD 0 = L.getLast hne
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]; rfl
  have hmem_last : L.getLast hne ∈ L := List.getLast_mem hne
  have hlast_lt : L.getLast hne < t + 1 ∧ (dfsRun G r (L.getLast hne)).cur = some v := by
    simpa only [L, List.mem_filter, List.mem_range, decide_eq_true_eq] using hmem_last
  refine ⟨by rw [hlast_eq]; omega, by rw [hlast_eq]; exact hlast_lt.2, fun k hk hcur ↦ ?_⟩
  rw [hlast_eq]
  have hk_mem : k ∈ L := by
    simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hcur⟩
  have hsorted : L.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  rw [List.mem_iff_getElem] at hk_mem
  obtain ⟨i, hi, rfl⟩ := hk_mem
  have hlast_get : L.getLast hne = L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
      Nat.one_pos) := List.getLast_eq_getElem hne
  rw [hlast_get]
  by_cases heq : i = L.length - 1
  · subst heq; exact le_rfl
  · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp hsorted i (L.length - 1) hi
      (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) (by omega))

theorem dfsLastVisit_of_cur_eq {n : ℕ} (G : SimpleDigraph n) (r : Fin n) (t : ℕ) (v : Fin n)
    (hcur : (dfsRun G r t).cur = some v) :
    dfsLastVisit G r t v = t := by
  have h := dfsLastVisit_spec G r t v ⟨t, le_rfl, hcur⟩
  exact le_antisymm h.1 (h.2.2 t le_rfl hcur)

theorem dfsLastVisit_succ_of_ne {n : ℕ} (G : SimpleDigraph n) (r : Fin n) (t : ℕ) (v : Fin n)
    (hne : (dfsRun G r (t + 1)).cur ≠ some v) :
    dfsLastVisit G r (t + 1) v = dfsLastVisit G r t v := by
  unfold dfsLastVisit
  rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  simp [hne]

/-- One-step `(M, c)` fold used by Layers 2–4 of `thm:cottreestrahler`: folds child accumulator
`acc_child` into parent accumulator `acc_par`. -/
def dfsStrahlerFold (acc_par acc_child : ℕ × ℕ) : ℕ × ℕ :=
  let s := acc_child.1 + if 2 ≤ acc_child.2 then 1 else 0
  strahlerStep acc_par s

theorem dfsStrahlerFold_eq (acc_par acc_child : ℕ × ℕ) :
    dfsStrahlerFold acc_par acc_child =
      strahlerStep acc_par (acc_child.1 + if 2 ≤ acc_child.2 then 1 else 0) := by
  rfl

/-- Step-by-step `(M_t, c_t)` dynamic during DFS on `T` from root `r` (`main.tex:946-1059`). -/
def dfsStrahlerAt {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (r : Fin n) :
    ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 =>
      let G := SimpleDigraph.ofSimpleGraph T
      let st := dfsRun G r t
      match st.cur with
      | none => (0, 0)
      | some u =>
          match nextUnvisitedNeighbor G st.vis u with
          | some _ => (0, 0)
          | none =>
              let acc_u := dfsStrahlerAt T r t
              let acc_p := match st.par u with
                | none => (0, 0)
                | some p => dfsStrahlerAt T r (dfsLastVisit G r t p)
              dfsStrahlerFold acc_p acc_u
termination_by t => t
decreasing_by
  · exact Nat.lt_succ_self t
  · have := dfsLastVisit_le (SimpleDigraph.ofSimpleGraph T) r t p; omega

theorem dfsStrahlerAt_zero {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (r : Fin n) :
    dfsStrahlerAt T r 0 = (0, 0) := by
  rw [dfsStrahlerAt]

theorem dfsStrahlerAt_succ_traverse {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (r : Fin n) {t : ℕ} {u j : Fin n}
    (hcur : (dfsRun (SimpleDigraph.ofSimpleGraph T) r t).cur = some u)
    (hnext : nextUnvisitedNeighbor (SimpleDigraph.ofSimpleGraph T)
      (dfsRun (SimpleDigraph.ofSimpleGraph T) r t).vis u = some j) :
    dfsStrahlerAt T r (t + 1) = (0, 0) := by
  rw [dfsStrahlerAt]; simp [hcur, hnext]

theorem dfsStrahlerAt_succ_backtrack {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (r : Fin n) {t : ℕ} {u : Fin n}
    (hcur : (dfsRun (SimpleDigraph.ofSimpleGraph T) r t).cur = some u)
    (hnext : nextUnvisitedNeighbor (SimpleDigraph.ofSimpleGraph T)
      (dfsRun (SimpleDigraph.ofSimpleGraph T) r t).vis u = none) :
    dfsStrahlerAt T r (t + 1) =
      dfsStrahlerFold
        (match (dfsRun (SimpleDigraph.ofSimpleGraph T) r t).par u with
          | none => (0, 0)
          | some p => dfsStrahlerAt T r (dfsLastVisit (SimpleDigraph.ofSimpleGraph T) r t p))
        (dfsStrahlerAt T r t) := by
  rw [dfsStrahlerAt]; simp [hcur, hnext]; rfl

private theorem isChain_par_update_loc {n : ℕ} {par : Fin n → Option (Fin n)} {j p : Fin n}
    {stk : List (Fin n)} (hj : j ∉ stk) (hch : stk.IsChain (fun a b ↦ par a = some b)) :
    stk.IsChain (fun a b ↦ Function.update par j (some p) a = some b) := by
  induction stk with
  | nil => simp
  | cons a rest ih =>
      cases rest with
      | nil => simp
      | cons b rest' =>
          have hne : a ≠ j := fun h ↦ hj (h ▸ List.mem_cons_self)
          have hj' : j ∉ b :: rest' := fun h ↦ hj (List.mem_cons_of_mem a h)
          obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
          exact List.isChain_cons_cons.mpr ⟨by simp [Function.update_of_ne hne, hab], ih hj' hrest⟩

private theorem dfsStackInv_traverse {n : ℕ} (G : SimpleDigraph n) (s : Fin n) {st : DfsState n}
    {u j : Fin n} {rest : List (Fin n)} {closed : Finset (Fin n)}
    (hinv : DfsStackInv G s st (u :: rest) closed)
    (hnext : nextUnvisitedNeighbor G st.vis u = some j)
    (hreach : ∀ x : Fin n, G.Reachable s x) :
    DfsStackInv G s (dfsStep G st) (j :: u :: rest) closed := by
  have hcur : st.cur = some u := hinv.head_eq.symm
  rw [dfsStep_of_traverse G hcur hnext]
  obtain ⟨hadj_uj, hj_not_vis, _⟩ := (nextUnvisitedNeighbor_eq_some_iff G st.vis u j).mp hnext
  have hj_not_stk : j ∉ u :: rest := fun hm ↦ by
    have := (hinv.vis_iff j).mpr (Or.inl hm); rw [hj_not_vis] at this; simp at this
  have hj_not_cl : j ∉ closed := fun hm ↦ by
    have := (hinv.vis_iff j).mpr (Or.inr hm); rw [hj_not_vis] at this; simp at this
  have hu_vis : st.vis u = true := (hinv.vis_iff u).mpr (Or.inl (by simp))
  have hj_ne_s : j ≠ s := fun h ↦ by subst h; rw [hinv.src_vis] at hj_not_vis; simp at hj_not_vis
  refine ⟨rfl, List.nodup_cons.mpr ⟨hj_not_stk, hinv.stk_nodup⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, Or.inr (Or.inr rfl)⟩
  · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
    · exact hj_not_cl
    · exact hinv.disjoint x hx'
  · intro x; dsimp only
    by_cases hxj : x = j
    · subst hxj; simp
    · rw [Function.update_of_ne hxj, hinv.vis_iff x]; simp [hxj]
  · simp [Function.update_of_ne hj_ne_s.symm, hinv.src_vis]
  · simp [Function.update_of_ne hj_ne_s.symm, hinv.src_par]
  · intro _; simpa using hinv.stk_last (by simp)
  · exact List.isChain_cons_cons.mpr ⟨by simp, isChain_par_update_loc hj_not_stk hinv.stk_par⟩
  · intro x p hxp; dsimp only at hxp ⊢
    by_cases hxj : x = j
    · subst hxj
      simp only [Function.update_self, Option.some.injEq] at hxp
      subst hxp
      refine ⟨hadj_uj, ?_⟩
      by_cases hux : u = x
      · subst hux; simp
      · rw [Function.update_of_ne hux]; exact hu_vis
    · rw [Function.update_of_ne hxj] at hxp
      obtain ⟨he, hpv⟩ := hinv.par_edge x p hxp
      refine ⟨he, ?_⟩
      by_cases hpj : p = j
      · subst hpj; simp
      · rw [Function.update_of_ne hpj]; exact hpv
  · intro x hx v hv; dsimp only
    have hv_old := hinv.closed_done x hx v hv
    by_cases hvj : v = j
    · subst hvj; simp
    · rw [Function.update_of_ne hvj]; exact hv_old
  · intro x _; exact hreach x

private theorem dfsStackInv_backtrack {n : ℕ} (G : SimpleDigraph n) (s : Fin n) {st : DfsState n}
    {u : Fin n} {rest : List (Fin n)} {closed : Finset (Fin n)}
    (hinv : DfsStackInv G s st (u :: rest) closed)
    (hnext : nextUnvisitedNeighbor G st.vis u = none) :
    DfsStackInv G s (dfsStep G st) rest (insert u closed) := by
  have hcur : st.cur = some u := hinv.head_eq.symm
  rw [dfsStep_of_backtrack G hcur hnext]
  have hno_unvis := (nextUnvisitedNeighbor_eq_none_iff G st.vis u).mp hnext
  have hpar_u : st.par u = rest.head? := by
    cases rest with
    | nil =>
        have hlast := hinv.stk_last (by simp)
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast; exact hinv.src_par
    | cons b rest' => exact (List.isChain_cons_cons.mp hinv.stk_par).1
  refine ⟨hpar_u.symm, (List.nodup_cons.mp hinv.stk_nodup).2, ?_, ?_, hinv.src_vis, hinv.src_par,
    ?_, ?_, hinv.par_edge, ?_, hinv.vis_reach, Or.inr (Or.inl rfl)⟩
  · intro x hx hmem
    rw [Finset.mem_insert] at hmem
    rcases hmem with rfl | hcl
    · exact (List.nodup_cons.mp hinv.stk_nodup).1 hx
    · exact hinv.disjoint x (List.mem_cons_of_mem _ hx) hcl
  · intro x; rw [hinv.vis_iff x, List.mem_cons, Finset.mem_insert]; tauto
  · intro hrest_ne
    have := hinv.stk_last (by simp)
    cases rest with
    | nil => exact (hrest_ne rfl).elim
    | cons b rest' => simpa using this
  · cases rest with
    | nil => simp
    | cons b rest' => exact (List.isChain_cons_cons.mp hinv.stk_par).2
  · intro x hx v hv
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hcl
    · exact hno_unvis v hv
    · exact hinv.closed_done x hcl v hv

/-- Joint DFS-Strahler invariant on a rooted tree `(T, r)` for `0 ≤ t ≤ 2 * n - 1`. -/
structure DfsTreeStrahlerInv {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (r : Fin n) (t : ℕ) (stk : List (Fin n)) (closed : Finset (Fin n)) : Prop where
  /-- Standard DFS stack invariant. -/
  dfsInv : DfsStackInv (SimpleDigraph.ofSimpleGraph T) r
    (dfsRun (SimpleDigraph.ofSimpleGraph T) r t) stk closed
  /-- Exact step-count identity when `stk ≠ []` (`t < 2n - 1`). -/
  step_count : stk ≠ [] → 2 * closed.card + stk.length = t + 1
  /-- If `stk = []`, then `t = 2n - 1` and `closed = Finset.univ`. -/
  done_iff : stk = [] → t = 2 * n - 1 ∧ closed = Finset.univ
  /-- Every DFS parent edge goes down the rooted tree `(T, r)`. -/
  par_tree : ∀ u p : Fin n,
    (dfsRun (SimpleDigraph.ofSimpleGraph T) r t).par u = some p →
      T.Adj p u ∧ T.dist r u = T.dist r p + 1
  /-- Visited set is ancestor-closed in `(T, r)`. -/
  vis_ancestor_closed : ∀ u v : Fin n,
    (dfsRun (SimpleDigraph.ofSimpleGraph T) r t).vis v = true →
    T.Adj u v → T.dist r v = T.dist r u + 1 →
    (dfsRun (SimpleDigraph.ofSimpleGraph T) r t).vis u = true
  /-- Stack children ordering invariant. -/
  stk_children_order : ∀ i : ℕ, (hi : i < stk.length) →
    let x := stk[i]
    (i = 0 →
      (∀ c ∈ treeChildren T r x,
        ((dfsRun (SimpleDigraph.ofSimpleGraph T) r t).vis c = true ↔ c ∈ closed)) ∧
      (∀ c₁ ∈ treeChildren T r x, ∀ c₂ ∈ treeChildren T r x, c₁ < c₂ →
        (dfsRun (SimpleDigraph.ofSimpleGraph T) r t).vis c₂ = true →
        (dfsRun (SimpleDigraph.ofSimpleGraph T) r t).vis c₁ = true)) ∧
    (∀ (h0 : 0 < i),
      let y := stk[i - 1]'(by omega)
      y ∈ treeChildren T r x ∧
      (∀ c ∈ treeChildren T r x, c < y → c ∈ closed) ∧
      (∀ c ∈ treeChildren T r x, y < c →
        (dfsRun (SimpleDigraph.ofSimpleGraph T) r t).vis c = false))
  /-- For every vertex `x ∈ stk`, `dfsStrahlerAt` at its most recent visit `dfsLastVisit` equals
  `strahlerFold` over its currently closed children. -/
  stk_acc : ∀ x ∈ stk,
    dfsStrahlerAt T r (dfsLastVisit (SimpleDigraph.ofSimpleGraph T) r t x) =
      strahlerFold (((treeChildren T r x).filter fun c ↦ decide (c ∈ closed)).map
        (treeNodeStrahler T r))
  /-- At every step `k ≤ t`, `(dfsStrahlerAt T r k).2 ≤ 1` and `(dfsStrahlerAt T r k).1 ≤ n`. -/
  acc_bounds : ∀ k ≤ t, (dfsStrahlerAt T r k).2 ≤ 1 ∧ (dfsStrahlerAt T r k).1 ≤ n
  /-- When `stk = []` (`t = 2n - 1`), `(dfsStrahlerAt T r t).1 = treeStrahler T r`. -/
  final_strahler : stk = [] → (dfsStrahlerAt T r t).1 = treeStrahler T r

private theorem filter_insert_append_singleton {α : Type*} [DecidableEq α] [LinearOrder α]
    {L : List α} (hsorted : L.Pairwise (· < ·)) {S : Finset α} {y : α} (hyL : y ∈ L)
    (hyS : y ∉ S) (hgt : ∀ c ∈ L, y < c → c ∉ S) :
    L.filter (fun c ↦ decide (c ∈ insert y S)) = L.filter (fun c ↦ decide (c ∈ S)) ++ [y] := by
  induction L with
  | nil => simp at hyL
  | cons a rest ih =>
      have hpw := List.pairwise_cons.mp hsorted
      simp only [List.mem_cons] at hyL
      rcases hyL with hy_eq | hyr
      · subst a
        have hrest_none_S : rest.filter (fun c ↦ decide (c ∈ S)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro c hc
          simp only [decide_eq_true_eq]
          exact hgt c (List.mem_cons_of_mem _ hc) (hpw.1 c hc)
        have hrest_none_ins : rest.filter (fun c ↦ decide (c ∈ insert y S)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro c hc
          simp only [decide_eq_true_eq, Finset.mem_insert, not_or]
          exact ⟨(hpw.1 c hc).ne', hgt c (List.mem_cons_of_mem _ hc) (hpw.1 c hc)⟩
        rw [List.filter_cons, List.filter_cons, hrest_none_ins, hrest_none_S]
        simp [hyS]
      · have hay : a ≠ y := fun h ↦ by subst h; exact (hpw.1 a hyr).ne rfl
        have hmem_iff : (a ∈ insert y S) ↔ (a ∈ S) := by simp [hay]
        have ih' := ih hpw.2 hyr (fun c hc hlt ↦ hgt c (List.mem_cons_of_mem _ hc) hlt)
        rw [List.filter_cons, List.filter_cons, ih']
        by_cases haS : a ∈ S
        · have haI : a ∈ insert y S := hmem_iff.mpr haS
          simp [haS, haI]
        · have haI : a ∉ insert y S := fun h ↦ haS (hmem_iff.mp h)
          simp [haS, haI]

private theorem strahlerFold_append_singleton (xs : List ℕ) (s : ℕ) :
    strahlerFold (xs ++ [s]) = strahlerStep (strahlerFold xs) s := by
  rw [strahlerFold_eq, strahlerFold_eq, List.foldl_append]; rfl

/-- Main DFS-Strahler correctness theorem on finite rooted trees `(T, hT, r)` (`obs:dynamicstrdfs`,
`main.tex:454-473, 944-1060`). -/
theorem dfsTreeStrahlerInv_run {n : ℕ} (hn : 0 < n) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hT : T.IsTree) (r : Fin n) :
    ∀ t ≤ 2 * n - 1, ∃ (stk : List (Fin n)) (closed : Finset (Fin n)),
      DfsTreeStrahlerInv T r t stk closed := by
  set G := SimpleDigraph.ofSimpleGraph T
  have hreach_all : ∀ x : Fin n, G.Reachable r x := fun x ↦
    (G.mem_reachableFinset r x).mp
      (by
        rw [SimpleDigraph.reachableFinset_ofSimpleGraph_connected T hT.connected r]
        exact Finset.mem_univ x)
  intro t
  induction t with
  | zero =>
      intro _
      have hinit_inv : DfsStackInv G r (dfsRun G r 0) [r] ∅ := by
        rw [dfsRun_zero]; exact dfsInit_stackInv G r
      refine ⟨[r], ∅, ⟨hinit_inv, fun _ ↦ by simp, fun h ↦ by simp at h, ?_, ?_, ?_, ?_,
        ?_, fun h ↦ by simp at h⟩⟩
      · intro u p hup; simp [dfsRun_zero, dfsInit_eq] at hup
      · intro u v hv _ hdist
        simp only [dfsRun_zero, dfsInit_eq, decide_eq_true_eq] at hv
        subst hv; simp [SimpleGraph.dist_self] at hdist
      · intro i hi
        simp only [List.length_singleton] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        refine ⟨fun _ ↦ ⟨fun c hc ↦ ?_, fun c₁ _ c₂ hc₂ _ hv₂ ↦ ?_⟩, fun h0 ↦ by omega⟩
        · rw [mem_treeChildren_iff] at hc
          have hcr : c ≠ r := fun h ↦ by subst h; simp [SimpleGraph.dist_self] at hc
          simp [dfsRun_zero, dfsInit_eq, hcr]
        · rw [mem_treeChildren_iff] at hc₂
          have hcr : c₂ ≠ r := fun h ↦ by subst h; simp [SimpleGraph.dist_self] at hc₂
          simp [dfsRun_zero, dfsInit_eq, hcr] at hv₂
      · intro x hx
        simp only [List.mem_singleton] at hx; subst x
        have hlast : dfsLastVisit G r 0 r = 0 :=
          dfsLastVisit_of_cur_eq G r 0 r (by rw [dfsRun_zero, dfsInit_eq])
        rw [hlast, dfsStrahlerAt_zero]
        have hemp : ((treeChildren T r r).filter fun c ↦ decide (c ∈ (∅ : Finset (Fin n)))) =
            [] := by simp
        rw [hemp, List.map_nil, strahlerFold_eq]; rfl
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0; simp [dfsStrahlerAt_zero]
  | succ t ih =>
      intro ht
      obtain ⟨stk, closed, hinv⟩ := ih (by omega)
      set st := dfsRun G r t
      have hstk_ne : stk ≠ [] := by
        intro hnil
        have hd := (hinv.done_iff hnil).1
        omega
      cases hstk_eq : stk with
      | nil => exact (hstk_ne hstk_eq).elim
      | cons u rest =>
          subst hstk_eq
          have hcur : st.cur = some u := hinv.dfsInv.head_eq.symm
          have htop_ord := (hinv.stk_children_order 0 (by simp)).1 rfl
          have htop_vis_iff := htop_ord.1
          have htop_vis_mono := htop_ord.2
          have hu_vis : st.vis u = true := (hinv.dfsInv.vis_iff u).mpr (Or.inl (by simp))
          have hnbr_cases : ∀ v : Fin n, G.adj u v = true →
              v ∈ treeChildren T r u ∨ (st.par u = some v ∧ st.vis v = true) := by
            intro v hv
            have hadjT : T.Adj u v := by simpa [G, SimpleDigraph.ofSimpleGraph_adj] using hv
            rcases tree_adj_dist_cases hT r u v hadjT with hchild | hpar
            · left; exact (mem_treeChildren_iff T r u v).mpr ⟨hadjT, hchild⟩
            · right
              have hu_ne_r : u ≠ r := fun h ↦ by
                subst h; simp [SimpleGraph.dist_self] at hpar
              have hpar_some : ∃ p, st.par u = some p := by
                cases hrest : rest with
                | nil =>
                    have hlast := hinv.dfsInv.stk_last (by simp)
                    simp only [hrest, List.getLast?_singleton, Option.some.injEq] at hlast
                    exact (hu_ne_r hlast).elim
                | cons p rest' =>
                    rw [hrest] at hinv
                    exact ⟨p, (List.isChain_cons_cons.mp hinv.dfsInv.stk_par).1⟩
              obtain ⟨p, hp⟩ := hpar_some
              have hp_tree := hinv.par_tree u p hp
              have huniq := tree_unique_parent hT r u hu_ne_r
              have hvp : v = p := huniq.unique ⟨hadjT.symm, hpar⟩ hp_tree
              subst hvp
              exact ⟨hp, (hinv.dfsInv.par_edge u v hp).2⟩
          cases hnext : nextUnvisitedNeighbor G st.vis u with
          | some j =>
              obtain ⟨hadj_uj, hj_unvis, hj_min⟩ :=
                (nextUnvisitedNeighbor_eq_some_iff G st.vis u j).mp hnext
              have hj_child : j ∈ treeChildren T r u := by
                rcases hnbr_cases j hadj_uj with hc | ⟨_, hvis⟩
                · exact hc
                · rw [hvis] at hj_unvis; simp at hj_unvis
              have hj_child_props := (mem_treeChildren_iff T r u j).mp hj_child
              have hj_ne_r : j ≠ r := fun h ↦ by
                subst h; simp [SimpleGraph.dist_self] at hj_child_props
              have hstep_trav := dfsStep_of_traverse G hcur hnext
              have hcur' : (dfsRun G r (t + 1)).cur = some j := by
                rw [dfsRun_succ, hstep_trav]
              have hvis' : (dfsRun G r (t + 1)).vis = Function.update st.vis j true := by
                rw [dfsRun_succ, hstep_trav]
              have hpar' : (dfsRun G r (t + 1)).par = Function.update st.par j (some u) := by
                rw [dfsRun_succ, hstep_trav]
              have hj_not_stk : j ∉ u :: rest := fun hm ↦ by
                have := (hinv.dfsInv.vis_iff j).mpr (Or.inl hm); rw [hj_unvis] at this; simp at this
              have hdfs' : DfsStackInv G r (dfsRun G r (t + 1)) (j :: u :: rest) closed := by
                rw [dfsRun_succ]; exact dfsStackInv_traverse G r hinv.dfsInv hnext hreach_all
              refine ⟨j :: u :: rest, closed, ⟨hdfs', ?_, fun h ↦ by simp at h, ?_, ?_, ?_, ?_, ?_,
                fun h ↦ by simp at h⟩⟩
              · intro _; have hc := hinv.step_count (by simp); simp at hc ⊢; omega
              · intro x p hxp
                rw [hpar'] at hxp
                by_cases hxj : x = j
                · subst hxj
                  simp only [Function.update_self, Option.some.injEq] at hxp
                  subst hxp; exact hj_child_props
                · rw [Function.update_of_ne hxj] at hxp
                  exact hinv.par_tree x p hxp
              · intro a b hb hadj hdist
                rw [hvis'] at hb ⊢
                by_cases hbj : b = j
                · subst hbj
                  have hap : a = u :=
                    (tree_unique_parent hT r b hj_ne_r).unique ⟨hadj, hdist⟩ hj_child_props
                  subst hap
                  by_cases hau : a = b
                  · subst hau; simp
                  · rw [Function.update_of_ne hau]; exact hu_vis
                · rw [Function.update_of_ne hbj] at hb
                  have ha_old := hinv.vis_ancestor_closed a b hb hadj hdist
                  by_cases haj : a = j
                  · subst haj; simp
                  · rw [Function.update_of_ne haj]; exact ha_old
              · intro i hi
                cases i with
                | zero =>
                    refine ⟨fun _ ↦ ⟨fun c hc ↦ ?_, fun c₁ _ c₂ hc₂ _ hv₂ ↦ ?_⟩, fun h0 ↦ by omega⟩
                    · have hcp := (mem_treeChildren_iff T r j c).mp hc
                      have hcj : c ≠ j := fun h ↦ by subst h; omega
                      have hc_unvis : st.vis c = false := by
                        by_contra h
                        have hct : st.vis c = true := Bool.eq_true_of_not_eq_false h
                        have hjt := hinv.vis_ancestor_closed j c hct hcp.1 hcp.2
                        rw [hj_unvis] at hjt; simp at hjt
                      have hc_not_cl : c ∉ closed := fun hm ↦ by
                        have := (hinv.dfsInv.vis_iff c).mpr (Or.inr hm)
                        rw [hc_unvis] at this; simp at this
                      rw [hvis', Function.update_of_ne hcj, hc_unvis]
                      simp [hc_not_cl]
                    · have hcp := (mem_treeChildren_iff T r j c₂).mp hc₂
                      have hcj : c₂ ≠ j := fun h ↦ by subst h; omega
                      rw [hvis', Function.update_of_ne hcj] at hv₂
                      have hjt := hinv.vis_ancestor_closed j c₂ hv₂ hcp.1 hcp.2
                      rw [hj_unvis] at hjt; simp at hjt
                | succ i' =>
                    refine ⟨fun h0 ↦ by omega, fun _ ↦ ?_⟩
                    cases i' with
                    | zero =>
                        refine ⟨hj_child, fun c hc hlt ↦ ?_, fun c hc hgt ↦ ?_⟩
                        · have hcp := (mem_treeChildren_iff T r u c).mp hc
                          have hadj_uc : G.adj u c = true := by
                            simp [G, SimpleDigraph.ofSimpleGraph_adj, hcp.1]
                          have hc_vis : st.vis c = true := by
                            by_contra hc_nv
                            exact hj_min c hlt ⟨hadj_uc, Bool.eq_false_iff.mpr hc_nv⟩
                          exact (htop_vis_iff c hc).mp hc_vis
                        · have hcj : c ≠ j := hgt.ne'
                          have hc_unvis : st.vis c = false := by
                            by_contra h
                            have hct : st.vis c = true := Bool.eq_true_of_not_eq_false h
                            have hjt := htop_vis_mono j hj_child c hc hgt hct
                            rw [hj_unvis] at hjt; simp at hjt
                          rw [hvis', Function.update_of_ne hcj, hc_unvis]
                    | succ i'' =>
                        have hi_old : i'' + 1 < (u :: rest).length := by
                          simp only [List.length_cons] at hi ⊢; omega
                        have hold := (hinv.stk_children_order (i'' + 1) hi_old).2 (by omega)
                        refine ⟨hold.1, hold.2.1, fun c hc hgt ↦ ?_⟩
                        have hc_unvis := hold.2.2 c hc hgt
                        have hcj : c ≠ j := by
                          intro heq; subst heq
                          have hcp := (mem_treeChildren_iff T r _ c).mp hc
                          have hx_eq_u : (u :: rest)[i'' + 1] = u :=
                            (tree_unique_parent hT r c hj_ne_r).unique hcp hj_child_props
                          have hnd := List.nodup_iff_injective_getElem.mp hinv.dfsInv.stk_nodup
                          have h0lt : 0 < (u :: rest).length := by simp
                          have heq_idx : (⟨i'' + 1, hi_old⟩ : Fin (u :: rest).length) =
                              ⟨0, h0lt⟩ :=
                            hnd (by simpa using hx_eq_u)
                          have : i'' + 1 = 0 := congrArg Fin.val heq_idx
                          omega
                        rw [hvis', Function.update_of_ne hcj, hc_unvis]
              · intro x hx
                rcases List.mem_cons.mp hx with hx_eq | hx_old
                · subst x
                  rw [dfsLastVisit_of_cur_eq G r (t + 1) j hcur',
                    dfsStrahlerAt_succ_traverse T r hcur hnext]
                  have hemp : ((treeChildren T r j).filter fun c ↦ decide (c ∈ closed)) = [] := by
                    rw [List.filter_eq_nil_iff]
                    intro c hc
                    simp only [decide_eq_true_eq]
                    intro hcl
                    have hcv : st.vis c = true := (hinv.dfsInv.vis_iff c).mpr (Or.inr hcl)
                    have hcp := (mem_treeChildren_iff T r j c).mp hc
                    have hjt := hinv.vis_ancestor_closed j c hcv hcp.1 hcp.2
                    rw [hj_unvis] at hjt; simp at hjt
                  rw [hemp, List.map_nil, strahlerFold_eq]; rfl
                · have hxj : x ≠ j := fun h ↦ hj_not_stk (h ▸ hx_old)
                  have hcur_ne : (dfsRun G r (t + 1)).cur ≠ some x := by
                    rw [hcur']; simp [hxj.symm]
                  rw [dfsLastVisit_succ_of_ne G r t x hcur_ne]
                  exact hinv.stk_acc x hx_old
              · intro k hk
                rcases eq_or_lt_of_le hk with rfl | hlt
                · rw [dfsStrahlerAt_succ_traverse T r hcur hnext]; simp
                · exact hinv.acc_bounds k (Nat.lt_succ_iff.mp hlt)
          | none =>
              -- BACKTRACK step from `u`
              have hno_unvis := (nextUnvisitedNeighbor_eq_none_iff G st.vis u).mp hnext
              have hstep_back := dfsStep_of_backtrack G hcur hnext
              have hvis' : (dfsRun G r (t + 1)).vis = st.vis := by
                rw [dfsRun_succ, hstep_back]
              have hpar' : (dfsRun G r (t + 1)).par = st.par := by
                rw [dfsRun_succ, hstep_back]
              have hdfs' : DfsStackInv G r (dfsRun G r (t + 1)) rest (insert u closed) := by
                rw [dfsRun_succ]; exact dfsStackInv_backtrack G r hinv.dfsInv hnext
              -- All children of `u` are already in `closed`
              have hu_all_cl : ((treeChildren T r u).filter fun c ↦ decide (c ∈ closed)) =
                  treeChildren T r u := by
                rw [List.filter_eq_self]
                intro c hc
                simp only [decide_eq_true_eq]
                have hcp := (mem_treeChildren_iff T r u c).mp hc
                have hcv : st.vis c = true :=
                  hno_unvis c (by simp [G, SimpleDigraph.ofSimpleGraph_adj, hcp.1])
                exact (htop_vis_iff c hc).mp hcv
              have hu_acc : dfsStrahlerAt T r t =
                  strahlerFold ((treeChildren T r u).map (treeNodeStrahler T r)) := by
                have hacc := hinv.stk_acc u (by simp)
                rw [dfsLastVisit_of_cur_eq G r t u hcur, hu_all_cl] at hacc
                exact hacc
              have hu_str_fst : (dfsStrahlerAt T r t).1 = treeNodeStrahler T r u := by
                rw [hu_acc, ← treeNodeStrahler_eq_fold hT r u]
              have hu_str_snd : (dfsStrahlerAt T r t).2 ≤ 1 := by
                rw [hu_acc]; exact strahlerFold_snd_le_one _
              have hu_fold_eq : ∀ acc_p : ℕ × ℕ,
                  dfsStrahlerFold acc_p (dfsStrahlerAt T r t) =
                    strahlerStep acc_p (treeNodeStrahler T r u) := fun acc_p ↦ by
                rw [dfsStrahlerFold_eq, hu_str_fst, ite_eq_right (by omega), add_zero]
              cases hrest_eq : rest with
              | nil =>
                  subst hrest_eq
                  have hur : u = r := by
                    have hlast := hinv.dfsInv.stk_last (by simp)
                    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
                    exact hlast
                  subst u
                  have hpar_r : st.par r = none := hinv.dfsInv.src_par
                  have hcl_univ : insert r closed = Finset.univ := by
                    ext v
                    simp only [Finset.mem_univ, iff_true]
                    have hwalk_vis : ∀ {a b : Fin n} (_ : T.Walk a b),
                        (dfsRun G r (t + 1)).vis a = true →
                          (dfsRun G r (t + 1)).vis b = true := by
                      intro a b w
                      induction w with
                      | nil => exact id
                      | @cons x y z hadj _ ihw =>
                          intro hx
                          have hx_cl : x ∈ insert r closed := by simpa using (hdfs'.vis_iff x).mp hx
                          have hy : (dfsRun G r (t + 1)).vis y = true :=
                            hdfs'.closed_done x hx_cl y
                              (by simp [G, SimpleDigraph.ofSimpleGraph_adj, hadj])
                          exact ihw hy
                    obtain ⟨w⟩ := hT.connected r v
                    have hv_vis := hwalk_vis w hdfs'.src_vis
                    simpa using (hdfs'.vis_iff v).mp hv_vis
                  have hr_not_cl : r ∉ closed := hinv.dfsInv.disjoint r (by simp)
                  have ht_eq : t + 1 = 2 * n - 1 := by
                    have hsc := hinv.step_count (by simp)
                    have hcard : (insert r closed).card = n := by
                      rw [hcl_univ, Finset.card_univ, Fintype.card_fin]
                    rw [Finset.card_insert_of_notMem hr_not_cl] at hcard
                    simp only [List.length_singleton] at hsc
                    omega
                  have hnext_acc : dfsStrahlerAt T r (t + 1) =
                      strahlerStep (0, 0) (treeStrahler T r) := by
                    rw [dfsStrahlerAt_succ_backtrack T r hcur hnext, hpar_r, hu_fold_eq,
                      treeNodeStrahler_root]
                  have hfst : (dfsStrahlerAt T r (t + 1)).1 = treeStrahler T r := by
                    rw [hnext_acc, strahlerStep_eq]; dsimp only
                    by_cases h0 : treeStrahler T r = 0
                    · simp [h0]
                    · simp [h0]
                  have hsnd : (dfsStrahlerAt T r (t + 1)).2 ≤ 1 := by
                    rw [hnext_acc, strahlerStep_eq]; dsimp only
                    split_ifs <;> simp
                  refine ⟨[], insert r closed, ⟨hdfs', fun h ↦ (h rfl).elim,
                    fun _ ↦ ⟨ht_eq, hcl_univ⟩, ?_, ?_, ?_, ?_, ?_, fun _ ↦ hfst⟩⟩
                  · intro x p hxp; rw [hpar'] at hxp; exact hinv.par_tree x p hxp
                  · intro a b hb; rw [hvis'] at hb ⊢; exact hinv.vis_ancestor_closed a b hb
                  · intro i hi; simp at hi
                  · intro x hx; simp at hx
                  · intro k hk
                    rcases eq_or_lt_of_le hk with rfl | hlt
                    · refine ⟨hsnd, ?_⟩
                      rw [hfst, ← treeNodeStrahler_root]
                      exact treeNodeStrahler_le hT r r
                    · exact hinv.acc_bounds k (Nat.lt_succ_iff.mp hlt)
              | cons p rest' =>
                  subst hrest_eq
                  have hpar_u : st.par u = some p :=
                    (List.isChain_cons_cons.mp hinv.dfsInv.stk_par).1
                  have hcur' : (dfsRun G r (t + 1)).cur = some p := by
                    rw [dfsRun_succ, hstep_back, hpar_u]
                  have hp_ord := (hinv.stk_children_order 1 (by simp)).2 (by omega)
                  have hu_child_p : u ∈ treeChildren T r p := hp_ord.1
                  have hu_lt_cl : ∀ c ∈ treeChildren T r p, c < u → c ∈ closed := hp_ord.2.1
                  have hu_gt_unvis : ∀ c ∈ treeChildren T r p, u < c → st.vis c = false :=
                    hp_ord.2.2
                  have hu_not_cl : u ∉ closed := hinv.dfsInv.disjoint u (by simp)
                  have hp_filter :
                      (treeChildren T r p).filter (fun c ↦ decide (c ∈ insert u closed)) =
                      (treeChildren T r p).filter (fun c ↦ decide (c ∈ closed)) ++ [u] :=
                    filter_insert_append_singleton (treeChildren_pairwise_lt T r p) hu_child_p
                      hu_not_cl (fun c hc hgt hcl ↦ by
                        have hv := (hinv.dfsInv.vis_iff c).mpr (Or.inr hcl)
                        rw [hu_gt_unvis c hc hgt] at hv; simp at hv)
                  have hp_acc_next : dfsStrahlerAt T r (t + 1) =
                      strahlerFold (((treeChildren T r p).filter
                        fun c ↦ decide (c ∈ insert u closed)).map (treeNodeStrahler T r)) := by
                    rw [dfsStrahlerAt_succ_backtrack T r hcur hnext, hpar_u, hu_fold_eq]
                    dsimp only
                    rw [hinv.stk_acc p (by simp), hp_filter, List.map_append, List.map_singleton,
                      strahlerFold_append_singleton]
                  have hu_ne_r : u ≠ r := fun h ↦ by
                    subst h; rw [hinv.dfsInv.src_par] at hpar_u; simp at hpar_u
                  have hu_child_props := (mem_treeChildren_iff T r p u).mp hu_child_p
                  refine ⟨p :: rest', insert u closed, ⟨hdfs', ?_, fun h ↦ by simp at h, ?_, ?_, ?_,
                    ?_, ?_, fun h ↦ by simp at h⟩⟩
                  · intro _
                    have hsc := hinv.step_count (by simp)
                    rw [Finset.card_insert_of_notMem hu_not_cl]
                    simp only [List.length_cons] at hsc ⊢; omega
                  · intro x q hxq; rw [hpar'] at hxq; exact hinv.par_tree x q hxq
                  · intro a b hb; rw [hvis'] at hb ⊢; exact hinv.vis_ancestor_closed a b hb
                  · intro i hi
                    cases i with
                    | zero =>
                        refine ⟨fun _ ↦ ⟨fun c hc ↦ ?_, fun c₁ hc₁ c₂ hc₂ hlt hv₂ ↦ ?_⟩,
                          fun h0 ↦ by omega⟩
                        · rw [hvis']
                          rcases lt_trichotomy c u with hclt | rfl | hcgt
                          · have hcl : c ∈ closed := hu_lt_cl c hc hclt
                            have hv : st.vis c = true := (hinv.dfsInv.vis_iff c).mpr (Or.inr hcl)
                            simp [hv, hcl]
                          · simp [hu_vis]
                          · have hunv := hu_gt_unvis c hc hcgt
                            have hnot_cl : c ∉ closed := fun hcl ↦ by
                              have hv := (hinv.dfsInv.vis_iff c).mpr (Or.inr hcl)
                              rw [hunv] at hv; simp at hv
                            simp [hunv, hcgt.ne', hnot_cl]
                        · rw [hvis'] at hv₂ ⊢
                          have hc2_le : c₂ ≤ u := by
                            by_contra hgt
                            push Not at hgt
                            rw [hu_gt_unvis c₂ hc₂ hgt] at hv₂; simp at hv₂
                          have hc1_lt : c₁ < u := lt_of_lt_of_le hlt hc2_le
                          exact (hinv.dfsInv.vis_iff c₁).mpr (Or.inr (hu_lt_cl c₁ hc₁ hc1_lt))
                    | succ i' =>
                        refine ⟨fun h0 ↦ by omega, fun _ ↦ ?_⟩
                        have hi_old : i' + 2 < (u :: p :: rest').length := by
                          simp only [List.length_cons] at hi ⊢; omega
                        have hold := (hinv.stk_children_order (i' + 2) hi_old).2 (by omega)
                        refine ⟨hold.1, fun c hc hlt ↦ Finset.mem_insert_of_mem (hold.2.1 c hc hlt),
                          fun c hc hgt ↦ by rw [hvis']; exact hold.2.2 c hc hgt⟩
                  · intro x hx
                    rcases List.mem_cons.mp hx with hx_eq | hx_rest
                    · subst x
                      rw [dfsLastVisit_of_cur_eq G r (t + 1) p hcur']
                      exact hp_acc_next
                    · have hxp : x ≠ p := fun h ↦ by
                        subst h
                        exact (List.nodup_cons.mp (List.nodup_cons.mp hinv.dfsInv.stk_nodup).2).1
                          hx_rest
                      have hcur_ne : (dfsRun G r (t + 1)).cur ≠ some x := by
                        rw [hcur']; simp [hxp.symm]
                      rw [dfsLastVisit_succ_of_ne G r t x hcur_ne,
                        hinv.stk_acc x (by simp [hx_rest])]
                      have hu_not_ch : u ∉ treeChildren T r x := by
                        intro hmem
                        have hxp' := (mem_treeChildren_iff T r x u).mp hmem
                        have heq := (tree_unique_parent hT r u hu_ne_r).unique hxp' hu_child_props
                        exact hxp heq
                      congr 2
                      apply List.filter_congr
                      intro c hc
                      have hcu : c ≠ u := fun h ↦ hu_not_ch (h ▸ hc)
                      simp [hcu]
                  · intro k hk
                    rcases eq_or_lt_of_le hk with rfl | hlt
                    · rw [hp_acc_next]
                      refine ⟨strahlerFold_snd_le_one _, ?_⟩
                      have hle : (strahlerFold (((treeChildren T r p).filter
                          fun c ↦ decide (c ∈ insert u closed)).map (treeNodeStrahler T r))).1 ≤
                          (n - 1) + 1 := by
                        apply strahlerFold_fst_le_succ
                        intro x hx
                        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
                        exact (treeNodeStrahler_le_sub_dist hT r c).trans (Nat.sub_le _ _)
                      omega
                    · exact hinv.acc_bounds k (Nat.lt_succ_iff.mp hlt)

/-- Final summary theorem for DFS-Strahler dynamics on rooted trees `(T, hT, r)` (`n ≥ 1`):
1. For all `t < 2n - 1`, `(dfsRun G r t).cur ≠ none`.
2. At `t = 2n - 1`, `(dfsRun G r (2n - 1)).cur = none` and
   `(dfsStrahlerAt T r (2n - 1)).1 = treeStrahler T r`.
3. For all `t ≤ 2n - 1`, `(dfsStrahlerAt T r t).2 ≤ 1` and `(dfsStrahlerAt T r t).1 ≤ n`. -/
theorem dfsStrahlerAt_correct {n : ℕ} (hn : 0 < n) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hT : T.IsTree) (r : Fin n) :
    (∀ t < 2 * n - 1, (dfsRun (SimpleDigraph.ofSimpleGraph T) r t).cur ≠ none) ∧
    (dfsRun (SimpleDigraph.ofSimpleGraph T) r (2 * n - 1)).cur = none ∧
    (dfsStrahlerAt T r (2 * n - 1)).1 = treeStrahler T r ∧
    (∀ t ≤ 2 * n - 1, (dfsStrahlerAt T r t).2 ≤ 1 ∧ (dfsStrahlerAt T r t).1 ≤ n) := by
  obtain ⟨stk_end, closed_end, hinv_end⟩ := dfsTreeStrahlerInv_run hn T hT r (2 * n - 1) le_rfl
  have hstk_nil : stk_end = [] := by
    by_contra hne
    have hsc := hinv_end.step_count hne
    have hcl_le : closed_end.card + stk_end.length ≤ n := by
      have hsub : closed_end ∪ stk_end.toFinset ⊆ Finset.univ := Finset.subset_univ _
      have hdisj : Disjoint closed_end stk_end.toFinset := by
        rw [Finset.disjoint_left]
        intro x hx hxs
        exact hinv_end.dfsInv.disjoint x (List.mem_toFinset.mp hxs) hx
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin,
        List.toFinset_card_of_nodup hinv_end.dfsInv.stk_nodup] at hcard
      exact hcard
    have hlen_pos : 1 ≤ stk_end.length := List.length_pos_of_ne_nil hne
    omega
  refine ⟨fun t ht ↦ ?_, ?_, hinv_end.final_strahler hstk_nil, hinv_end.acc_bounds⟩
  · obtain ⟨stk, _, hinv⟩ := dfsTreeStrahlerInv_run hn T hT r t (by omega)
    have hne : stk ≠ [] := fun hnil ↦ by
      have := (hinv.done_iff hnil).1; omega
    cases stk with
    | nil => exact (hne rfl).elim
    | cons u rest =>
        rw [← hinv.dfsInv.head_eq]; simp
  · rw [← hinv_end.dfsInv.head_eq, hstk_nil]; rfl

end Papers.arxiv_2608_11716
