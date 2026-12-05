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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2606_09785.IntervalTree

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Biclique Decompositions from Bounded Contiguity and Total Contiguity

Formalization of Section 2.1 (`main.tex:273-372`) of
Jean Cardinal, Rose McCarty, and Yelena Yuditsky,
*Biclique decompositions from Welzl orders* (`arXiv:2606.09785`):

- **Constructive dyadic biclique decomposition** (`bicliqueDecompOfOrdering`) and its `O(n²)`
  implementation in `Cslib.Algorithms.Lean.TimeM` (`buildBicliqueDecompTimeM`, `main.tex:483`).
- **Lemma `lem:bipbc_from_cont`** (`main.tex:341-344`):
  - `bicliqueDecomp_of_contiguity`: `≤ 2n` bicliques, every vertex in at most
    `(2 * contiguity G + 1) * ⌈log₂ n⌉` bicliques (repaired sharp dyadic-tree bound; see
    `dyadic_interval_decomp_counterexample_sixteen` in `IntervalTree.lean`).
  - `bicliqueDecomp_of_contiguity_le_one`: literal `(contiguity G + 1) * ⌈log₂ n⌉` bound when
    `contiguity G ≤ 1`.
- **Theorem `thm:bc_from_avg_cont`** (`main.tex:364-367`):
  - `exists_bicliqueDecomp_of_totalContiguity` and `exists_bicliqueDecomp_of_totalContiguity_log`:
    every `n`-vertex graph with total contiguity `t` has a biclique decomposition of size at most
    `3 * t * ⌈log₂ n⌉` (`O(t log n)`).
-/

public section

namespace Papers.arxiv_2606_09785

open Finset Cslib.Algorithms.Lean

section BicliqueDecompFromOrdering

variable {V : Type*}

/-- Left-neighborhood predicate in `ℕ` for vertex `σ j` under ordering `σ : Fin n ≃ V`:
true iff `i < j` and `σ j` is adjacent to `σ i` (`main.tex:350`). -/
def leftNbhdBool (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V)
    (j : Fin n) (i : ℕ) : Bool :=
  if h : i < n then decide (i < j.1 ∧ G.Adj (σ j) (σ ⟨i, h⟩)) else false

/-- The left-neighborhood of `v = σ j` has at most `intervalCount G σ v` intervals
(`main.tex:351`). -/
theorem finIntervalCount_leftNbhd_le (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : Fin n ≃ V) (j : Fin n) :
    finIntervalCount (fun i : Fin n ↦ decide (i.1 < j.1 ∧ G.Adj (σ j) (σ i)) = true) ≤
      intervalCount G σ (σ j) := by
  rw [intervalCount_eq]
  obtain ⟨I, hI_int, _, hI_eq⟩ :=
    exists_isIntervalInFin_of_finIntervalCount (fun i : Fin n ↦ G.Adj (σ j) (σ i))
  refine finIntervalCount_le_of_iUnion_isIntervalInFin
    (I := fun r ↦ I r ∩ {i : Fin n | i.1 < j.1}) (fun r ↦ ?_) ?_
  · rw [isIntervalInFin_iff]
    intro a b c ha hc hab hbc
    exact ⟨(isIntervalInFin_iff _).mp (hI_int r) ha.1 hc.1 hab hbc, lt_of_le_of_lt hbc hc.2⟩
  · ext i
    have hmem : G.Adj (σ j) (σ i) ↔ i ∈ ⋃ r, I r := by
      simpa using (Set.ext_iff.mp hI_eq i)
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq, Set.mem_iUnion, Set.mem_inter_iff]
    rw [hmem, Set.mem_iUnion]
    tauto

/-- Single dyadic biclique `(L(ab), R(ab))` associated to a proper interval `ab = (lo, hi)` of
`t = IntervalTree.build 0 n` (`main.tex:352`). -/
def dyadicBiclique [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hn : 0 < n) (σ : Fin n ≃ V) (ab : ℕ × ℕ) : Biclique G where
  left := Finset.univ.filter fun u : V ↦ ab.1 ≤ (σ.symm u).1 ∧ (σ.symm u).1 < ab.2
  right := Finset.univ.filter fun v : V ↦
    ab ∈ (IntervalTree.build 0 n).maximalNodes (leftNbhdBool G σ (σ.symm v))
  disjoint := by
    rw [Finset.disjoint_left]
    intro v hvL hvR
    have hL := (Finset.mem_filter.mp hvL).2
    have hR := (Finset.mem_filter.mp hvR).2
    have hsub := IntervalTree.maximalNodes_all_true (IntervalTree.build_wellFormed hn) _ hR
    rw [IntervalTree.build_lo, IntervalTree.build_hi hn] at hsub
    have htrue := hsub.2.2.2 (σ.symm v).1 hL.1 hL.2
    have hlt_n : (σ.symm v).1 < n := (σ.symm v).2
    simp only [leftNbhdBool, hlt_n, ↓reduceDIte, decide_eq_true_eq] at htrue
    exact lt_irrefl _ htrue.1
  adj := by
    intro u huL v hvR
    have hL := (Finset.mem_filter.mp huL).2
    have hR := (Finset.mem_filter.mp hvR).2
    have hsub := IntervalTree.maximalNodes_all_true (IntervalTree.build_wellFormed hn) _ hR
    rw [IntervalTree.build_lo, IntervalTree.build_hi hn] at hsub
    have htrue := hsub.2.2.2 (σ.symm u).1 hL.1 hL.2
    have hlt_n : (σ.symm u).1 < n := (σ.symm u).2
    simp only [leftNbhdBool, hlt_n, ↓reduceDIte, decide_eq_true_eq] at htrue
    have hu_eq : σ ⟨(σ.symm u).1, hlt_n⟩ = u := by simp
    have hv_eq : σ (σ.symm v) = v := σ.apply_symm_apply v
    rw [hu_eq, hv_eq] at htrue
    exact htrue.2.symm

/-- Non-empty dyadic biclique decomposition produced from a linear ordering `σ : Fin n ≃ V` by
keeping only proper tree nodes with nonempty right side (`main.tex:352`, `main.tex:483`). -/
def bicliqueDecompOfOrdering [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (σ : Fin n ≃ V) : List (Biclique G) :=
  if hn : 0 < n then
    (IntervalTree.build 0 n).properIntervals.filterMap fun ab ↦
      let B := dyadicBiclique G hn σ ab
      if B.right.Nonempty then some B else none
  else
    []

/-- Generic list-map helper in `TimeM ℕ`. -/
def mapTimeM {α β : Type*} (f : α → TimeM ℕ β) : List α → TimeM ℕ (List β)
  | [] => pure []
  | x :: xs => do
      let y ← f x
      let ys ← mapTimeM f xs
      return y :: ys

@[simp]
theorem mapTimeM_ret {α β : Type*} (f : α → TimeM ℕ β) (l : List α) :
    (mapTimeM f l).ret = l.map (fun x ↦ (f x).ret) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [mapTimeM, ih]

@[simp]
theorem mapTimeM_time {α β : Type*} (f : α → TimeM ℕ β) (l : List α) :
    (mapTimeM f l).time = (l.map (fun x ↦ (f x).time)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [mapTimeM, ih]

/-- `O(n²)`-time algorithm in `TimeM ℕ` constructing `bicliqueDecompOfOrdering G σ` via bottom-up
`0/1/?` labeling and top-down maximal-node collection on each vertex's left neighborhood
(`main.tex:480-487`). -/
def buildBicliqueDecompTimeM [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (σ : Fin n ≃ V) : TimeM ℕ (List (Biclique G)) :=
  if 0 < n then do
    let t := IntervalTree.build 0 n
    let perVertex := mapTimeM
      (fun j : Fin n ↦ t.maximalNodesTimeM (leftNbhdBool G σ j))
      (List.finRange n)
    TimeM.tick (t.nodeCount + perVertex.time + t.nodeCount + (perVertex.ret.map List.length).sum)
    return bicliqueDecompOfOrdering G σ
  else
    pure []

/-- `buildBicliqueDecompTimeM` returns `bicliqueDecompOfOrdering G σ`. -/
theorem buildBicliqueDecompTimeM_ret [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) :
    (buildBicliqueDecompTimeM G σ).ret = bicliqueDecompOfOrdering G σ := by
  unfold buildBicliqueDecompTimeM
  split_ifs with hn
  · simp
  · simp [bicliqueDecompOfOrdering, hn]

private lemma list_sum_map_le_const {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ)
    (hf : ∀ a ∈ l, f a ≤ c) : (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha := hf a (List.mem_cons_self ..)
    have hrest := ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- `buildBicliqueDecompTimeM` runs in at most `10 * n * n` ticks (`O(n²)`, `main.tex:483`). -/
theorem buildBicliqueDecompTimeM_time_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) :
    (buildBicliqueDecompTimeM G σ).time ≤ 10 * n * n := by
  unfold buildBicliqueDecompTimeM
  split_ifs with hn
  · let t := IntervalTree.build 0 n
    have ht : t.WellFormed := IntervalTree.build_wellFormed hn
    have hnc : t.nodeCount = 2 * n - 1 := by
      have := IntervalTree.nodeCount_eq ht
      rwa [IntervalTree.build_lo, IntervalTree.build_hi hn, Nat.sub_zero] at this
    have hsum_time :
        ((List.finRange n).map fun j ↦ (t.maximalNodesTimeM (leftNbhdBool G σ j)).time).sum ≤
          n * (2 * t.nodeCount) := by
      have h := list_sum_map_le_const (List.finRange n)
        (fun j ↦ (t.maximalNodesTimeM (leftNbhdBool G σ j)).time) (2 * t.nodeCount)
        (fun j _ ↦ IntervalTree.maximalNodesTimeM_time_le t _)
      simpa using h
    have hsum_len :
        (((List.finRange n).map fun j ↦ (t.maximalNodesTimeM (leftNbhdBool G σ j)).ret).map
            List.length).sum ≤ n * t.nodeCount := by
      have hlen_le : ∀ j : Fin n, (t.maximalNodes (leftNbhdBool G σ j)).length ≤ t.nodeCount := by
        intro j
        have hsub : (t.maximalNodes (leftNbhdBool G σ j)).toFinset ⊆ t.allIntervals.toFinset := by
          intro ab hab
          rw [List.mem_toFinset] at hab ⊢
          exact IntervalTree.maximalNodes_subset_allIntervals ht _ ab hab
        calc (t.maximalNodes (leftNbhdBool G σ j)).length
            = (t.maximalNodes (leftNbhdBool G σ j)).toFinset.card :=
              (List.toFinset_card_of_nodup (IntervalTree.maximalNodes_nodup ht _)).symm
          _ ≤ t.allIntervals.toFinset.card := Finset.card_le_card hsub
          _ ≤ t.allIntervals.length := List.toFinset_card_le _
          _ = t.nodeCount := IntervalTree.allIntervals_length t
      rw [List.map_map]
      have h := list_sum_map_le_const (List.finRange n)
        (List.length ∘ fun j ↦ (t.maximalNodesTimeM (leftNbhdBool G σ j)).ret) t.nodeCount
        (fun j _ ↦ by simpa [Function.comp_apply] using hlen_le j)
      simpa using h
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, mapTimeM_time, mapTimeM_ret]
    have hnc_le : t.nodeCount ≤ 2 * n := by omega
    have h1 : 2 * t.nodeCount ≤ 4 * n * n := by nlinarith
    have h2 : n * (2 * t.nodeCount) ≤ 4 * n * n := by nlinarith
    have h3 : n * t.nodeCount ≤ 2 * n * n := by nlinarith
    linarith
  · simp

/-- `bicliqueDecompOfOrdering G σ` contains at most `2 * n` bicliques (`main.tex:354`). -/
theorem bicliqueDecompOfOrdering_length_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) :
    (bicliqueDecompOfOrdering G σ).length ≤ 2 * n := by
  unfold bicliqueDecompOfOrdering
  split_ifs with hn
  · have hfilt : ((IntervalTree.build 0 n).properIntervals.filterMap fun ab ↦
        let B := dyadicBiclique G hn σ ab
        if B.right.Nonempty then some B else none).length ≤
        (IntervalTree.build 0 n).properIntervals.length := List.length_filterMap_le _ _
    have hprop := IntervalTree.properIntervals_length_lt (IntervalTree.build 0 n)
    have hnc := IntervalTree.nodeCount_eq (IntervalTree.build_wellFormed hn)
    rw [IntervalTree.build_lo, IntervalTree.build_hi hn, Nat.sub_zero] at hnc
    omega
  · simp

private lemma countP_filterMap_some_if {α β : Type*} (l : List α) (f : α → β) (q : α → Prop)
    [DecidablePred q] (p : β → Bool) (hzero : ∀ a ∈ l, ¬ q a → p (f a) = false) :
    (l.filterMap fun a ↦ if q a then some (f a) else none).countP p =
      l.countP (fun a ↦ p (f a)) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ih' := ih fun x hx ↦ hzero x (List.mem_cons_of_mem a hx)
    by_cases hq : q a
    · simp only [List.filterMap_cons, hq, ↓reduceIte, List.countP_cons, ih']
    · have hp : p (f a) = false := hzero a (List.mem_cons_self ..) hq
      simp only [List.filterMap_cons, hq, ↓reduceIte, List.countP_cons, hp, Bool.false_eq_true,
        Nat.add_zero]
      exact ih'

private lemma countP_filterMap_some_if_le {α β : Type*} (l : List α) (f : α → β) (q : α → Prop)
    [DecidablePred q] (p : β → Bool) (r : α → Bool) (hpr : ∀ a ∈ l, p (f a) = true → r a = true) :
    (l.filterMap fun a ↦ if q a then some (f a) else none).countP p ≤ l.countP r := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ih' := ih fun x hx ↦ hpr x (List.mem_cons_of_mem a hx)
    simp only [List.filterMap_cons, List.countP_cons]
    by_cases hq : q a
    · simp only [hq, ↓reduceIte, List.countP_cons]
      by_cases hp : p (f a) = true
      · have hr : r a = true := hpr a (List.mem_cons_self ..) hp
        simp [hp, hr]; omega
      · simp [hp]; omega
    · simp only [hq, ↓reduceIte]
      omega

/-- `bicliqueDecompOfOrdering G σ` is a valid biclique decomposition of `G` (`main.tex:352`). -/
theorem bicliqueDecompOfOrdering_isBicliqueDecomposition [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) :
    IsBicliqueDecomposition (bicliqueDecompOfOrdering G σ) := by
  rw [isBicliqueDecomposition_iff]
  intro u v huv
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (σ.symm u).2
  unfold bicliqueDecompOfOrdering
  simp only [hn, ↓reduceDIte]
  let t := IntervalTree.build 0 n
  have ht : t.WellFormed := IntervalTree.build_wellFormed hn
  rw [countP_filterMap_some_if t.properIntervals (dyadicBiclique G hn σ)
    (fun ab ↦ (dyadicBiclique G hn σ ab).right.Nonempty)
    (fun B ↦ decide (B.CoversEdge u v))
    (fun ab _ hne ↦ by
      rw [decide_eq_false_iff_not, Biclique.coversEdge_iff]
      rintro (⟨_, hv⟩ | ⟨_, hu⟩)
      · exact hne ⟨v, hv⟩
      · exact hne ⟨u, hu⟩)]
  wlog hlt : (σ.symm u).1 < (σ.symm v).1 generalizing u v
  · have hne : (σ.symm u).1 ≠ (σ.symm v).1 := fun hEq ↦
      G.ne_of_adj huv (σ.symm.injective (Fin.ext hEq))
    have hgt : (σ.symm v).1 < (σ.symm u).1 := by omega
    have hsym := this huv.symm hgt
    convert hsym using 2
    ext ab
    simp [Biclique.coversEdge_iff, or_comm]
  let pV := leftNbhdBool G σ (σ.symm v)
  have hcov_iff : ∀ ab : ℕ × ℕ,
      (dyadicBiclique G hn σ ab).CoversEdge u v ↔
        ab ∈ t.maximalNodes pV ∧ ab.1 ≤ (σ.symm u).1 ∧ (σ.symm u).1 < ab.2 := by
    intro ab
    simp only [Biclique.coversEdge_iff, dyadicBiclique, Finset.mem_filter, Finset.mem_univ,
      true_and, pV, t]
    constructor
    · rintro (⟨⟨h1, h2⟩, hR⟩ | ⟨⟨h1, h2⟩, hR⟩)
      · exact ⟨hR, h1, h2⟩
      · have hsub := IntervalTree.maximalNodes_all_true ht _ hR
        rw [IntervalTree.build_lo, IntervalTree.build_hi hn] at hsub
        have htrue := hsub.2.2.2 (σ.symm v).1 h1 h2
        have hv_lt : (σ.symm v).1 < n := (σ.symm v).2
        simp only [leftNbhdBool, hv_lt, ↓reduceDIte, decide_eq_true_eq] at htrue
        omega
    · rintro ⟨hR, h1, h2⟩
      exact Or.inl ⟨⟨h1, h2⟩, hR⟩
  have hsub_prop : ∀ ab ∈ t.maximalNodes pV, ab ∈ t.properIntervals := by
    refine IntervalTree.maximalNodes_subset_properIntervals ht pV (j := (σ.symm v).1)
      (by rw [IntervalTree.build_lo]; exact Nat.zero_le _)
      (by rw [IntervalTree.build_hi hn]; exact (σ.symm v).2) ?_
    simp [pV, leftNbhdBool, (σ.symm v).2]
  have hcount_eq :
      t.properIntervals.countP (fun ab ↦ decide ((dyadicBiclique G hn σ ab).CoversEdge u v)) =
        (t.maximalNodes pV).countP
          (fun ab ↦ decide (ab.1 ≤ (σ.symm u).1 ∧ (σ.symm u).1 < ab.2)) := by
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    have hnd1 : (t.properIntervals.filter fun ab ↦
        decide ((dyadicBiclique G hn σ ab).CoversEdge u v)).Nodup :=
      (IntervalTree.properIntervals_nodup ht).filter _
    have hnd2 : ((t.maximalNodes pV).filter fun ab ↦
        decide (ab.1 ≤ (σ.symm u).1 ∧ (σ.symm u).1 < ab.2)).Nodup :=
      (IntervalTree.maximalNodes_nodup ht pV).filter _
    rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
    congr 1
    ext ab
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hcov_iff]
    exact ⟨fun ⟨_, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨hsub_prop ab h1, h1, h2, h3⟩⟩
  rw [hcount_eq, IntervalTree.countP_mem_maximalNodes ht pV
    (by rw [IntervalTree.build_lo]; exact Nat.zero_le _)
    (by rw [IntervalTree.build_hi hn]; exact (σ.symm u).2)]
  have hpVu : pV (σ.symm u).1 = true := by
    have hu_lt : (σ.symm u).1 < n := (σ.symm u).2
    simp only [pV, leftNbhdBool, hu_lt, ↓reduceDIte, decide_eq_true_eq]
    refine ⟨hlt, ?_⟩
    have hu_eq : σ ⟨(σ.symm u).1, hu_lt⟩ = u := by simp
    rw [σ.apply_symm_apply, hu_eq]
    exact huv.symm
  simp [hpVu]

/-- Per-vertex biclique count in `bicliqueDecompOfOrdering G σ`:
- `0` if `v` is isolated,
- at most `2 * intervalCount G σ v * Nat.clog 2 n` if `v` has no neighbor strictly to its right,
- at most `(2 * intervalCount G σ v + 1) * Nat.clog 2 n` in general. -/
theorem bicliqueDecompOfOrdering_vertexCount_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) (v : V) :
    bicliqueVertexCount (bicliqueDecompOfOrdering G σ) v ≤
      (if ∃ w : V, (σ.symm v).1 < (σ.symm w).1 ∧ G.Adj v w then Nat.clog 2 n else 0) +
        2 * intervalCount G σ v * Nat.clog 2 n := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (σ.symm v).2
  rw [bicliqueVertexCount_eq]
  unfold bicliqueDecompOfOrdering
  simp only [hn, ↓reduceDIte]
  let t := IntervalTree.build 0 n
  have ht : t.WellFormed := IntervalTree.build_wellFormed hn
  have hth : t.height ≤ Nat.clog 2 n := by simpa [t] using IntervalTree.build_height_le hn
  let Blist := t.properIntervals.filterMap fun ab ↦
    let B := dyadicBiclique G hn σ ab
    if B.right.Nonempty then some B else none
  have hsplit : Blist.countP (fun B ↦ decide (v ∈ B.left ∨ v ∈ B.right)) ≤
      Blist.countP (fun B ↦ decide (v ∈ B.left)) + Blist.countP (fun B ↦ decide (v ∈ B.right)) := by
    induction Blist with
    | nil => simp
    | cons B rest ih =>
      simp only [List.countP_cons]
      by_cases hL : v ∈ B.left <;> by_cases hR : v ∈ B.right <;>
        simp only [hL, hR, or_true, or_false, decide_true, decide_false, ↓reduceIte,
          Bool.false_eq_true] <;> omega
  have hleft : Blist.countP (fun B ↦ decide (v ∈ B.left)) ≤
      if ∃ w : V, (σ.symm v).1 < (σ.symm w).1 ∧ G.Adj v w then Nat.clog 2 n else 0 := by
    split_ifs with hright_nb
    · have hle : Blist.countP (fun B ↦ decide (v ∈ B.left)) ≤
          t.properIntervals.countP
            (fun ab ↦ decide (ab.1 ≤ (σ.symm v).1 ∧ (σ.symm v).1 < ab.2)) :=
        countP_filterMap_some_if_le t.properIntervals (dyadicBiclique G hn σ)
          (fun ab ↦ (dyadicBiclique G hn σ ab).right.Nonempty)
          (fun B ↦ decide (v ∈ B.left))
          (fun ab ↦ decide (ab.1 ≤ (σ.symm v).1 ∧ (σ.symm v).1 < ab.2))
          (fun ab _ hvL ↦ by simpa [dyadicBiclique] using hvL)
      exact hle.trans ((IntervalTree.countP_mem_properIntervals_le ht (σ.symm v).1).trans hth)
    · have hzero : Blist.countP (fun B ↦ decide (v ∈ B.left)) = 0 := by
        rw [List.countP_eq_zero]
        intro B hB hvL
        have hvL' := of_decide_eq_true hvL
        simp only [Blist, List.mem_filterMap] at hB
        obtain ⟨ab, _, hEq⟩ := hB
        split_ifs at hEq with hne
        · simp only [Option.some.injEq] at hEq
          subst hEq
          obtain ⟨w, hwR⟩ := hne
          have hadj : G.Adj v w := (dyadicBiclique G hn σ ab).adj v hvL' w hwR
          have hL := (Finset.mem_filter.mp hvL').2
          have hR := (Finset.mem_filter.mp hwR).2
          have hsub := IntervalTree.maximalNodes_all_true ht _ hR
          rw [IntervalTree.build_lo, IntervalTree.build_hi hn] at hsub
          have htrue := hsub.2.2.2 (σ.symm v).1 hL.1 hL.2
          have hv_lt : (σ.symm v).1 < n := (σ.symm v).2
          simp only [leftNbhdBool, hv_lt, ↓reduceDIte, decide_eq_true_eq] at htrue
          exact hright_nb ⟨w, htrue.1, hadj⟩
      omega
  have hright : Blist.countP (fun B ↦ decide (v ∈ B.right)) ≤
      2 * intervalCount G σ v * Nat.clog 2 n := by
    rw [countP_filterMap_some_if t.properIntervals (dyadicBiclique G hn σ)
      (fun ab ↦ (dyadicBiclique G hn σ ab).right.Nonempty)
      (fun B ↦ decide (v ∈ B.right))
      (fun ab _ hne ↦ by
        rw [decide_eq_false_iff_not]
        intro hv; exact hne ⟨v, hv⟩)]
    let pV := leftNbhdBool G σ (σ.symm v)
    have hcount_eq :
        t.properIntervals.countP (fun ab ↦ decide (v ∈ (dyadicBiclique G hn σ ab).right)) =
          (t.maximalNodes pV).length := by
      have hsub_prop : ∀ ab ∈ t.maximalNodes pV, ab ∈ t.properIntervals := by
        refine IntervalTree.maximalNodes_subset_properIntervals ht pV (j := (σ.symm v).1)
          (by rw [IntervalTree.build_lo]; exact Nat.zero_le _)
          (by rw [IntervalTree.build_hi hn]; exact (σ.symm v).2) ?_
        simp [pV, leftNbhdBool, (σ.symm v).2]
      rw [List.countP_eq_length_filter]
      have hnd1 : (t.properIntervals.filter fun ab ↦
          decide (v ∈ (dyadicBiclique G hn σ ab).right)).Nodup :=
        (IntervalTree.properIntervals_nodup ht).filter _
      rw [← List.toFinset_card_of_nodup hnd1,
        ← List.toFinset_card_of_nodup (IntervalTree.maximalNodes_nodup ht pV)]
      congr 1
      ext ab
      simp only [List.mem_toFinset, List.mem_filter, dyadicBiclique, Finset.mem_filter,
        Finset.mem_univ, true_and, decide_eq_true_eq, pV, t]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub_prop ab h, h⟩⟩
    rw [hcount_eq]
    let pFin : Fin n → Bool := fun i ↦ decide (i.1 < (σ.symm v).1 ∧ G.Adj (σ (σ.symm v)) (σ i))
    have hpV_eq : pV = fun i ↦ if h : i < n then pFin ⟨i, h⟩ else false := by
      funext i
      by_cases hi_lt : i < n
      · simp only [pV, leftNbhdBool, pFin, hi_lt, ↓reduceDIte]
      · simp [pV, leftNbhdBool, hi_lt]
    rw [hpV_eq]
    have hfalse : ∃ j : Fin n, pFin j = false := ⟨σ.symm v, by simp [pFin]⟩
    have hlen := IntervalTree.maximalNodes_fin_length_le hn pFin hfalse
    have hint : finIntervalCount (fun i : Fin n ↦ pFin i = true) ≤ intervalCount G σ v := by
      have h := finIntervalCount_leftNbhd_le G σ (σ.symm v)
      simpa only [pFin, σ.apply_symm_apply] using h
    exact hlen.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hint))
  exact hsplit.trans (Nat.add_le_add hleft hright)

/-- Repaired sharp version of Lemma `lem:bipbc_from_cont` (`main.tex:341-344`):
every `n`-vertex graph `G` with contiguity `ℓ` admits a biclique decomposition with at most
`2 * n` bicliques such that every vertex belongs to at most `(2 * ℓ + 1) * ⌈log₂ n⌉` bicliques
(see `dyadic_interval_decomp_counterexample_sixteen` and `README.md` `## Formalization Notes`
for the factor-of-2 correction to `main.tex:348`). -/
theorem bicliqueDecomp_of_contiguity [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ ℬ : List (Biclique G),
      IsBicliqueDecomposition ℬ ∧
      ℬ.length ≤ 2 * Fintype.card V ∧
      ∀ v : V, bicliqueVertexCount ℬ v ≤ (2 * contiguity G + 1) * Nat.clog 2 (Fintype.card V) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_optimal_contiguity_ordering G
  refine ⟨bicliqueDecompOfOrdering G σ,
    bicliqueDecompOfOrdering_isBicliqueDecomposition G σ,
    bicliqueDecompOfOrdering_length_le G σ, fun v ↦ ?_⟩
  have hv := bicliqueDecompOfOrdering_vertexCount_le G σ v
  have h1 : (if ∃ w : V, (σ.symm v).1 < (σ.symm w).1 ∧ G.Adj v w
      then Nat.clog 2 (Fintype.card V) else 0) ≤ Nat.clog 2 (Fintype.card V) := by
    split_ifs <;> omega
  have h2 : 2 * intervalCount G σ v * Nat.clog 2 (Fintype.card V) ≤
      2 * contiguity G * Nat.clog 2 (Fintype.card V) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (hσ v))
  calc bicliqueVertexCount (bicliqueDecompOfOrdering G σ) v
      ≤ Nat.clog 2 (Fintype.card V) + 2 * contiguity G * Nat.clog 2 (Fintype.card V) := by omega
    _ = (2 * contiguity G + 1) * Nat.clog 2 (Fintype.card V) := by ring

/-- When `contiguity G ≤ 1`, the literal `(contiguity G + 1) * ⌈log₂ n⌉` bound of
Lemma `lem:bipbc_from_cont` (`main.tex:343`) holds verbatim because each vertex's neighborhood
lies entirely to its left or entirely to its right in the optimal ordering. -/
theorem bicliqueDecomp_of_contiguity_le_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h1 : contiguity G ≤ 1) :
    ∃ ℬ : List (Biclique G),
      IsBicliqueDecomposition ℬ ∧
      ℬ.length ≤ 2 * Fintype.card V ∧
      ∀ v : V, bicliqueVertexCount ℬ v ≤ (contiguity G + 1) * Nat.clog 2 (Fintype.card V) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_optimal_contiguity_ordering G
  refine ⟨bicliqueDecompOfOrdering G σ,
    bicliqueDecompOfOrdering_isBicliqueDecomposition G σ,
    bicliqueDecompOfOrdering_length_le G σ, fun v ↦ ?_⟩
  have hv := bicliqueDecompOfOrdering_vertexCount_le G σ v
  by_cases hright : ∃ w : V, (σ.symm v).1 < (σ.symm w).1 ∧ G.Adj v w
  · obtain ⟨w, hvw_lt, hvw⟩ := hright
    have hno_left : ∀ u : V, (σ.symm u).1 < (σ.symm v).1 → ¬ G.Adj v u := by
      intro u huv_lt huv
      have hcnt : finIntervalCount (fun i : Fin (Fintype.card V) ↦ G.Adj v (σ i)) ≤ 1 := by
        rw [← intervalCount_eq]; exact (hσ v).trans h1
      obtain ⟨I, hI_int, _, hI_eq⟩ := exists_isIntervalInFin_of_finIntervalCount
        (fun i : Fin (Fintype.card V) ↦ G.Adj v (σ i))
      have hu_mem : σ.symm u ∈ ⋃ r, I r := by rw [← hI_eq]; simpa using huv
      have hw_mem : σ.symm w ∈ ⋃ r, I r := by rw [← hI_eq]; simpa using hvw
      obtain ⟨r₁, hr₁⟩ := Set.mem_iUnion.mp hu_mem
      obtain ⟨r₂, hr₂⟩ := Set.mem_iUnion.mp hw_mem
      have hr_eq : r₁ = r₂ := Fin.ext (by have := r₁.2; have := r₂.2; omega)
      subst hr_eq
      have hv_in : σ.symm v ∈ I r₁ :=
        (isIntervalInFin_iff _).mp (hI_int r₁) hr₁ hr₂
          (Fin.le_iff_val_le_val.mpr huv_lt.le) (Fin.le_iff_val_le_val.mpr hvw_lt.le)
      have hv_adj : G.Adj v (σ (σ.symm v)) := by
        have : σ.symm v ∈ {i | G.Adj v (σ i)} := by
          rw [hI_eq]; exact Set.mem_iUnion.mpr ⟨r₁, hv_in⟩
        exact this
      rw [σ.apply_symm_apply] at hv_adj
      exact G.loopless.irrefl v hv_adj
    have hn : 0 < Fintype.card V := Nat.lt_of_le_of_lt (Nat.zero_le _) (σ.symm v).2
    have hleft_only : bicliqueVertexCount (bicliqueDecompOfOrdering G σ) v ≤
        Nat.clog 2 (Fintype.card V) := by
      rw [bicliqueVertexCount_eq]
      unfold bicliqueDecompOfOrdering
      simp only [hn, ↓reduceDIte]
      let t := IntervalTree.build 0 (Fintype.card V)
      have ht : t.WellFormed := IntervalTree.build_wellFormed hn
      have hth : t.height ≤ Nat.clog 2 (Fintype.card V) := by
        simpa [t] using IntervalTree.build_height_le hn
      have hR0 : ∀ ab : ℕ × ℕ, v ∉ (dyadicBiclique G hn σ ab).right := by
        intro ab hvR
        have hR := (Finset.mem_filter.mp hvR).2
        have hsub := IntervalTree.maximalNodes_all_true ht _ hR
        rw [IntervalTree.build_lo, IntervalTree.build_hi hn] at hsub
        have htrue := hsub.2.2.2 ab.1 le_rfl hsub.2.1
        have hab_lt : ab.1 < Fintype.card V := lt_of_lt_of_le hsub.2.1 hsub.2.2.1
        simp only [leftNbhdBool, hab_lt, ↓reduceDIte, decide_eq_true_eq] at htrue
        rw [σ.apply_symm_apply] at htrue
        exact hno_left (σ ⟨ab.1, hab_lt⟩) (by simpa using htrue.1) htrue.2
      have hle := countP_filterMap_some_if_le t.properIntervals (dyadicBiclique G hn σ)
        (fun ab ↦ (dyadicBiclique G hn σ ab).right.Nonempty)
        (fun B ↦ decide (v ∈ B.left ∨ v ∈ B.right))
        (fun ab ↦ decide (ab.1 ≤ (σ.symm v).1 ∧ (σ.symm v).1 < ab.2))
        (fun ab _ hvLR ↦ by
          have hv' := (of_decide_eq_true hvLR).resolve_right (hR0 ab)
          simpa [dyadicBiclique] using hv')
      exact hle.trans ((IntervalTree.countP_mem_properIntervals_le ht (σ.symm v).1).trans hth)
    calc bicliqueVertexCount (bicliqueDecompOfOrdering G σ) v
        ≤ Nat.clog 2 (Fintype.card V) := hleft_only
      _ ≤ (contiguity G + 1) * Nat.clog 2 (Fintype.card V) := by nlinarith
  · simp only [hright, ↓reduceIte, Nat.zero_add] at hv
    have h2 : 2 * intervalCount G σ v ≤ contiguity G + 1 := by
      have := hσ v; omega
    exact hv.trans (Nat.mul_le_mul_right _ h2)

/-- Exact total-size bound of `bicliqueDecompOfOrdering G σ` in terms of `∑ v, intervalCount G σ v`
(`main.tex:370`, `main.tex:483`). -/
theorem bicliqueDecompOfOrdering_size_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) :
    bicliqueCoverSize (bicliqueDecompOfOrdering G σ) ≤
      3 * (∑ v : V, intervalCount G σ v) * Nat.clog 2 n := by
  classical
  rw [bicliqueCoverSize_eq_sum_vertexCount]
  calc ∑ v : V, bicliqueVertexCount (bicliqueDecompOfOrdering G σ) v
      ≤ ∑ v : V, 3 * intervalCount G σ v * Nat.clog 2 n := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hv := bicliqueDecompOfOrdering_vertexCount_le G σ v
        by_cases hright : ∃ w : V, (σ.symm v).1 < (σ.symm w).1 ∧ G.Adj v w
        · simp only [hright, ↓reduceIte] at hv
          obtain ⟨w, _, hvw⟩ := hright
          have hpos : 1 ≤ intervalCount G σ v := one_le_intervalCount_of_adj G σ hvw
          have hmul : 1 * Nat.clog 2 n ≤ intervalCount G σ v * Nat.clog 2 n :=
            Nat.mul_le_mul_right _ hpos
          linarith
        · simp only [hright, ↓reduceIte, Nat.zero_add] at hv
          have hmul : 2 * intervalCount G σ v ≤ 3 * intervalCount G σ v := by omega
          exact hv.trans (Nat.mul_le_mul_right _ hmul)
    _ = 3 * (∑ v : V, intervalCount G σ v) * Nat.clog 2 n := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

/-- **Theorem `thm:bc_from_avg_cont`** (`main.tex:364-367`, exact `Nat.clog 2` form):
every `n`-vertex graph `G` with total contiguity `t = totalContiguity G` has a biclique
decomposition of size at most `3 * t * ⌈log₂ n⌉`. -/
theorem exists_bicliqueDecomp_of_totalContiguity [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ ℬ : List (Biclique G),
      IsBicliqueDecomposition ℬ ∧
      bicliqueCoverSize ℬ ≤ 3 * totalContiguity G * Nat.clog 2 (Fintype.card V) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_optimal_totalContiguity_ordering G
  refine ⟨bicliqueDecompOfOrdering G σ,
    bicliqueDecompOfOrdering_isBicliqueDecomposition G σ, ?_⟩
  simpa [hσ] using bicliqueDecompOfOrdering_size_le G σ

/-- Helper inequality: for `n ≥ 2`, `(Nat.clog 2 n : ℝ) ≤ 4 * Real.log n`. -/
theorem nat_clog_two_le_four_mul_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 4 * Real.log (n : ℝ) := by
  have h1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by omega) (by omega)
  have hpow : 2 ^ (Nat.clog 2 n - 1) < n := by
    by_contra hge
    push Not at hge
    have hle : Nat.clog 2 n ≤ Nat.clog 2 n - 1 :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr hge
    omega
  have hpowR : (2 : ℝ) ^ (Nat.clog 2 n - 1) < (n : ℝ) := by exact_mod_cast hpow
  have hlog_lt : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (n : ℝ) := by
    have := Real.log_lt_log (by positivity) hpowR
    rwa [Real.log_pow] at this
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hc_cast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub h1]; simp
  rw [hc_cast] at hlog_lt
  have hge1 : (1 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by exact_mod_cast h1
  have hlogn : (1 / 2 : ℝ) < Real.log (n : ℝ) := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact lt_of_lt_of_le hlog2 (Real.log_le_log (by positivity) h2n)
  nlinarith

/-- **Theorem `thm:bc_from_avg_cont`** (`main.tex:364-367`, asymptotic real-logarithm form):
there exists a universal constant `C > 0` (`C = 12`) such that every `n`-vertex graph `G`
(`n ≥ 2`) with total contiguity `t` has a biclique decomposition of size at most
`C * t * log n`. -/
theorem exists_bicliqueDecomp_of_totalContiguity_log :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      2 ≤ Fintype.card V →
      ∃ ℬ : List (Biclique G),
        IsBicliqueDecomposition ℬ ∧
        (bicliqueCoverSize ℬ : ℝ) ≤
          C * (totalContiguity G : ℝ) * Real.log (Fintype.card V : ℝ) := by
  refine ⟨12, by norm_num, fun {V} _ _ G hn ↦ ?_⟩
  obtain ⟨ℬ, hdecomp, hsize⟩ := exists_bicliqueDecomp_of_totalContiguity G
  refine ⟨ℬ, hdecomp, ?_⟩
  have hsizeR : (bicliqueCoverSize ℬ : ℝ) ≤
      3 * (totalContiguity G : ℝ) * (Nat.clog 2 (Fintype.card V) : ℝ) := by
    exact_mod_cast hsize
  have hlog := nat_clog_two_le_four_mul_log hn
  have ht0 : (0 : ℝ) ≤ (totalContiguity G : ℝ) := Nat.cast_nonneg _
  nlinarith

end BicliqueDecompFromOrdering

end Papers.arxiv_2606_09785
