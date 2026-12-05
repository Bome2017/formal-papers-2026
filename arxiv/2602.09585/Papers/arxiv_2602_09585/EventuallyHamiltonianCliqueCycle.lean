module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Sanghi, Anubhav Dhar, Sudeshna Kolay,
   "On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs",
   arXiv:2602.09585 (v1), https://arxiv.org/abs/2602.09585v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09585.Defs
public import Papers.arxiv_2602_09585.Preliminaries
public import Papers.arxiv_2602_09585.EventuallyHamiltonianTools

import PaperLib.Combinatorics.SimpleGraph.Eulerian

/-!
# Extended Clique-Cycle Lemma for Iterated Line Graphs

This module builds cycle walks from cyclic lists, merges edge-disjoint cycles into Eulerian
subgraphs, defines `IsLoopBridgePair`, and proves the extended clique-cycle criterion
`isHamiltonian_iterLineGraph_two_of_clique_cycle` (`L^2(H)` is Hamiltonian when the branch-vertex
subgraph `H[B]` is connected and every component of `H[Bᶜ]` has size `≤ 1` or is a loop-bridge
pair) for `arXiv:2602.09585v1`, under standard Lean axioms.

## Main declarations

- **Cyclic walks & Eulerian cycle unions**: `walkOfChain`, `walkOfChain_isCycle`,
  `cycleOfCyclicList`, `exists_edgeSet_eq_union_walk_of_cycles`.
- **Extended clique-cycle lemma**: `IsLoopBridgePair`,
  `isHamiltonian_iterLineGraph_two_of_clique_cycle`.
-/

public section

namespace Papers.arxiv_2602_09585

open SimpleGraph

universe u

/-! ### 1. Cyclic Walks and Edge-Disjoint Cycle Unions -/

private lemma isHamiltonian_congr_inst {W : Type u} {d₁ d₂ : DecidableEq W}
    {f₁ f₂ : Fintype W} {H : SimpleGraph W} :
    @SimpleGraph.IsHamiltonian W d₁ f₁ H ↔ @SimpleGraph.IsHamiltonian W d₂ f₂ H := by
  cases Subsingleton.elim d₁ d₂
  cases Subsingleton.elim f₁ f₂
  rfl

/-- Build a walk of length `m` from a sequence `f : ℕ → X` with consecutive adjacencies. -/
def walkOfChain {X : Type u} {G : SimpleGraph X} :
    (m : ℕ) → (f : ℕ → X) → (∀ i < m, G.Adj (f i) (f (i + 1))) → G.Walk (f 0) (f m)
  | 0, _, _ => .nil
  | m + 1, f, hadj =>
    .cons (hadj 0 (Nat.zero_lt_succ m))
      (walkOfChain m (fun i ↦ f (i + 1)) (fun i hi ↦ hadj (i + 1) (Nat.succ_lt_succ hi)))

/-- The length of `walkOfChain m f hadj` is `m`. -/
theorem walkOfChain_length {X : Type u} {G : SimpleGraph X} :
    ∀ (m : ℕ) (f : ℕ → X) (hadj : ∀ i < m, G.Adj (f i) (f (i + 1))),
      (walkOfChain m f hadj).length = m
  | 0, _, _ => rfl
  | m + 1, f, _hadj => congrArg Nat.succ (walkOfChain_length m (fun i ↦ f (i + 1)) _)

/-- Vertex at index `i ≤ m` along `walkOfChain m f hadj`. -/
theorem walkOfChain_getVert {X : Type u} {G : SimpleGraph X} :
    ∀ (m : ℕ) (f : ℕ → X) (hadj : ∀ i < m, G.Adj (f i) (f (i + 1)))
      (i : ℕ), i ≤ m → (walkOfChain m f hadj).getVert i = f i
  | 0, _, _, 0, _ => rfl
  | _ + 1, _, _, 0, _ => rfl
  | m + 1, f, hadj, i + 1, hi =>
    walkOfChain_getVert m (fun j ↦ f (j + 1)) (fun j hj ↦ hadj (j + 1) (Nat.succ_lt_succ hj)) i
      (Nat.le_of_succ_le_succ hi)

/-- Edge list of `walkOfChain m f hadj`. -/
theorem walkOfChain_edges {X : Type u} {G : SimpleGraph X} :
    ∀ (m : ℕ) (f : ℕ → X) (hadj : ∀ i < m, G.Adj (f i) (f (i + 1))),
      (walkOfChain m f hadj).edges = List.ofFn fun i : Fin m ↦ s(f i.1, f (i.1 + 1))
  | 0, _, _ => rfl
  | m + 1, f, hadj => by
    simp only [walkOfChain, Walk.edges_cons, List.ofFn_succ, Fin.val_zero, zero_add,
      Fin.val_succ]
    congr 1
    exact walkOfChain_edges m (fun i ↦ f (i + 1)) _

/-- Vertex support list of `walkOfChain m f hadj`. -/
theorem walkOfChain_support {X : Type u} {G : SimpleGraph X} :
    ∀ (m : ℕ) (f : ℕ → X) (hadj : ∀ i < m, G.Adj (f i) (f (i + 1))),
      (walkOfChain m f hadj).support = List.ofFn fun i : Fin (m + 1) ↦ f i.1
  | 0, _, _ => rfl
  | m + 1, f, hadj => by
    rw [walkOfChain, Walk.support_cons, walkOfChain_support]
    symm
    rw [List.ofFn_succ]
    simp only [Fin.val_zero, Fin.val_succ]

/-- A closed `walkOfChain` of length `m ≥ 3` with pairwise distinct vertices on `Fin m` is a
simple cycle. -/
theorem walkOfChain_isCycle {X : Type u} {G : SimpleGraph X} {m : ℕ} (hm : 3 ≤ m)
    (f : ℕ → X) (hadj : ∀ i < m, G.Adj (f i) (f (i + 1))) (hloop : f m = f 0)
    (hinj : ∀ ⦃i j⦄, i < m → j < m → f i = f j → i = j) :
    ((walkOfChain m f hadj).copy rfl hloop).IsCycle := by
  have hc_ne : (walkOfChain m f hadj).copy rfl hloop ≠ .nil := by
    intro h
    have := congrArg Walk.length h
    simp only [Walk.length_copy, walkOfChain_length, Walk.length_nil] at this
    omega
  have htrail : (walkOfChain m f hadj).IsTrail := by
    refine ⟨?_⟩
    rw [walkOfChain_edges, List.nodup_ofFn]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    ext
    dsimp only at hij
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hinj hi hj h1
    · have hj1 : j + 1 ≤ m := hj
      have hi1 : i + 1 ≤ m := hi
      rcases lt_or_eq_of_le hj1 with hj_lt | hj_eq
      · have hij1 : i = j + 1 := hinj hi hj_lt h1
        rcases lt_or_eq_of_le hi1 with hi_lt | hi_eq
        · have hj2 : i + 1 = j := hinj hi_lt hj h2
          omega
        · rw [hi_eq, hloop] at h2
          have : 0 = j := hinj (by omega) hj h2
          omega
      · rw [hj_eq, hloop] at h1
        have : i = 0 := hinj hi (by omega) h1
        rcases lt_or_eq_of_le hi1 with hi_lt | hi_eq
        · have : i + 1 = j := hinj hi_lt hj h2
          omega
        · omega
  have hnodup_tail : (walkOfChain m f hadj).support.tail.Nodup := by
    rw [walkOfChain_support, List.ofFn_succ, List.tail_cons, List.nodup_ofFn]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only [Fin.val_succ] at hij
    refine Fin.ext ?_
    dsimp only
    rcases lt_or_eq_of_le (by omega : i + 1 ≤ m) with hi_lt | hi_eq <;>
    rcases lt_or_eq_of_le (by omega : j + 1 ≤ m) with hj_lt | hj_eq
    · have := hinj hi_lt hj_lt hij; omega
    · rw [hj_eq, hloop] at hij
      have := hinj hi_lt (by omega) hij; omega
    · rw [hi_eq, hloop] at hij
      have := hinj (by omega) hj_lt hij; omega
    · omega
  rw [Walk.isCycle_def]
  exact ⟨(Walk.isTrail_copy _ _ _).mpr htrail, hc_ne, by simpa using hnodup_tail⟩

/-- Convert a cyclic vertex list of length `≥ 3` without duplicates into a simple cycle walk
with matching support and edge set. -/
theorem cycleOfCyclicList {X : Type u} {G : SimpleGraph X} (L : List X)
    (h3 : 3 ≤ L.length) (hnodup : L.Nodup)
    (hchain : ∀ k : ℕ, (hk : k + 1 < L.length) → G.Adj L[k] L[k + 1])
    (hwrap : G.Adj L[L.length - 1] L[0]) :
    ∃ (u₀ : X) (c : G.Walk u₀ u₀),
      c.IsCycle ∧ (∀ x : X, x ∈ c.support ↔ x ∈ L) ∧
      ∀ e : Sym2 X, e ∈ c.edgeSet →
        (∃ k : ℕ, ∃ hk : k + 1 < L.length, e = s(L[k], L[k + 1])) ∨
        e = s(L[L.length - 1], L[0]) := by
  let f : ℕ → X := fun i ↦ if hi : i < L.length then L[i] else L[0]
  have hf_lt : ∀ i (hi : i < L.length), f i = L[i] := fun i hi ↦ by simp [f, hi]
  have hf_len : f L.length = f 0 := by simp [f, hf_lt 0 (by omega)]
  have hadj : ∀ i < L.length, G.Adj (f i) (f (i + 1)) := fun i hi ↦ by
    rw [hf_lt i hi]
    by_cases hi1 : i + 1 < L.length
    · rw [hf_lt (i + 1) hi1]
      exact hchain i hi1
    · have heq : i = L.length - 1 := by omega
      have hsucc : f (i + 1) = L[0] := by simp [f, hi1]
      rw [hsucc]
      simp only [heq]
      exact hwrap
  have hinj : ∀ ⦃i j⦄, i < L.length → j < L.length → f i = f j → i = j := fun i j hi hj heq ↦ by
    rw [hf_lt i hi, hf_lt j hj] at heq
    have h := (List.nodup_iff_injective_get.mp hnodup) heq
    exact congrArg Fin.val h
  let c := (walkOfChain L.length f hadj).copy rfl hf_len
  refine ⟨f 0, c, walkOfChain_isCycle h3 f hadj hf_len hinj, fun x ↦ ?_, fun e he ↦ ?_⟩
  · simp only [c, Walk.support_copy, walkOfChain_support, List.mem_ofFn]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi_lt | hi_eq
      · rw [hf_lt i hi_lt]; exact List.getElem_mem _
      · simp only [hi_eq, hf_len, hf_lt 0 (by omega)]; exact List.getElem_mem _
    · intro hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨⟨i, by omega⟩, hf_lt i hi⟩
  · simp only [c, Walk.edgeSet_copy, Walk.mem_edgeSet, walkOfChain_edges, List.mem_ofFn] at he
    obtain ⟨⟨i, hi⟩, rfl⟩ := he
    dsimp only
    rw [hf_lt i hi]
    by_cases hi1 : i + 1 < L.length
    · left; refine ⟨i, hi1, ?_⟩; rw [hf_lt (i + 1) hi1]
    · right
      have heq : i = L.length - 1 := by omega
      have hsucc : f (i + 1) = L[0] := by simp [f, hi1]
      rw [hsucc]
      simp only [heq]

/-- Union of pairwise edge-disjoint cycles forms an all-even-degree subgraph `G' ≤ G` preserving
cycle reachability and non-isolation on cycle supports. -/
theorem exists_edgeSet_eq_union_walk_of_cycles {X : Type*} [Fintype X]
    {G : SimpleGraph X} (k : ℕ) (u : Fin k → X) (c : ∀ i : Fin k, G.Walk (u i) (u i))
    (hcyc : ∀ i, (c i).IsCycle)
    (hdisj : Pairwise fun i j ↦ Disjoint (c i).edgeSet (c j).edgeSet) :
    ∃ G' : SimpleGraph X, G' ≤ G ∧ G'.edgeSet = (⋃ i, (c i).edgeSet) ∧
      (∀ v : X, by classical exact Even (G'.degree v)) ∧
      (∀ e : Sym2 X, e ∈ G'.edgeSet → ∃ i : Fin k, e ∈ (c i).edgeSet) ∧
      (∀ (i : Fin k) (x : X), x ∈ (c i).support → ¬ G'.IsIsolated x) ∧
      (∀ (i : Fin k) {x y : X},
        x ∈ (c i).support → y ∈ (c i).support → G'.Reachable x y) := by
  classical
  let E : Set (Sym2 X) := ⋃ i, (c i).edgeSet
  let G' : SimpleGraph X := SimpleGraph.fromEdgeSet E
  have hle : G' ≤ G := fun x y hxy ↦ by
    have hmem : s(x, y) ∈ E := by rw [SimpleGraph.fromEdgeSet_adj] at hxy; exact hxy.1
    rw [Set.mem_iUnion] at hmem
    obtain ⟨i, hi⟩ := hmem
    exact G.mem_edgeSet.mp ((c i).edgeSet_subset_edgeSet hi)
  have hE_eq : G'.edgeSet = E := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    refine sdiff_eq_left.mpr (Set.disjoint_left.mpr fun e he he_diag ↦ ?_)
    rw [Set.mem_iUnion] at he
    obtain ⟨i, hi⟩ := he
    exact G.not_isDiag_of_mem_edgeSet ((c i).edgeSet_subset_edgeSet hi) he_diag
  have hle_i : ∀ i : Fin k, ∀ e ∈ (c i).edges, e ∈ G'.edgeSet := fun i e he ↦ by
    rw [hE_eq, Set.mem_iUnion]
    exact ⟨i, Walk.mem_edgeSet.mpr he⟩
  let c' : ∀ i : Fin k, G'.Walk (u i) (u i) := fun i ↦ (c i).transfer G' (hle_i i)
  have hcyc' : ∀ i, (c' i).IsCycle := fun i ↦ (Walk.isCycle_transfer (hle_i i)).mpr (hcyc i)
  have hdisj' : Pairwise fun i j ↦ Disjoint (c' i).edgeSet (c' j).edgeSet := by
    intro i j hij
    simpa [c'] using hdisj hij
  have hunion' : (⋃ i, (c' i).edgeSet) = G'.edgeSet := by
    rw [hE_eq]
    ext e
    simp [c', E, Walk.mem_edgeSet]
  have hdecomp : G'.HasCycleDecomposition := ⟨k, u, c', hcyc', hdisj', hunion'⟩
  refine ⟨G', hle, hE_eq, fun v ↦ ?_, fun e he ↦ ?_, fun i x hx ↦ ?_, fun i {x y} hx hy ↦ ?_⟩
  · convert hdecomp.even_degree v
  · rw [hE_eq, Set.mem_iUnion] at he
    exact he
  · have hni : ¬ (c' i).Nil := (hcyc' i).not_nil
    have hx' : x ∈ (c' i).support := by simpa [c'] using hx
    obtain ⟨y, -, hy⟩ := adj_of_mem_walk_support (c' i) hni hx'
    exact fun hiso ↦ hiso y hy
  · have hx' : x ∈ (c' i).support := by simpa [c'] using hx
    have hy' : y ∈ (c' i).support := by simpa [c'] using hy
    exact (c' i).reachable_of_mem_support hx' hy'

/-! ### 2. Extended Clique-Cycle Lemma -/

/-- A component `K` of `H.induce Vle2` is a **loop-bridge pair** if `K` is a path of `r ≥ 2`
vertices whose two endpoints are both adjacent to the same vertex `b ∉ Vle2`. -/
def IsLoopBridgePair {W : Type u} (H : SimpleGraph W)
    (Vle2 : Set W) (K : (H.induce Vle2).ConnectedComponent) : Prop :=
  ∃ (r : ℕ) (hr : 2 ≤ r) (w : Fin r → W) (b : W),
    b ∉ Vle2 ∧ Function.Injective w ∧
    (∀ j : Fin r, w j ∈ Vle2) ∧
    (K.supp = {x : ↥Vle2 | ∃ j : Fin r, x.1 = w j}) ∧
    (∀ i : ℕ, (hi : i + 1 < r) →
      H.Adj (w ⟨i, Nat.lt_of_succ_lt hi⟩) (w ⟨i + 1, hi⟩)) ∧
    H.Adj b (w ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hr⟩) ∧
    H.Adj b (w ⟨r - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hr) Nat.zero_lt_one⟩)

/-- Definitional expansion of `IsLoopBridgePair`. -/
theorem isLoopBridgePair_def {W : Type u} (H : SimpleGraph W)
    (Vle2 : Set W) (K : (H.induce Vle2).ConnectedComponent) :
    IsLoopBridgePair H Vle2 K =
      (∃ (r : ℕ) (hr : 2 ≤ r) (w : Fin r → W) (b : W),
        b ∉ Vle2 ∧ Function.Injective w ∧
        (∀ j : Fin r, w j ∈ Vle2) ∧
        (K.supp = {x : ↥Vle2 | ∃ j : Fin r, x.1 = w j}) ∧
        (∀ i : ℕ, (hi : i + 1 < r) →
          H.Adj (w ⟨i, Nat.lt_of_succ_lt hi⟩) (w ⟨i + 1, hi⟩)) ∧
        H.Adj b (w ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hr⟩) ∧
        H.Adj b
          (w ⟨r - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hr) Nat.zero_lt_one⟩)) := by
  rw [IsLoopBridgePair]

/-- Logical characterization of `IsLoopBridgePair`. -/
@[simp, grind =]
theorem isLoopBridgePair_iff {W : Type u} (H : SimpleGraph W)
    (Vle2 : Set W) (K : (H.induce Vle2).ConnectedComponent) :
    IsLoopBridgePair H Vle2 K ↔
      ∃ (r : ℕ) (hr : 2 ≤ r) (w : Fin r → W) (b : W),
        b ∉ Vle2 ∧ Function.Injective w ∧
        (∀ j : Fin r, w j ∈ Vle2) ∧
        (K.supp = {x : ↥Vle2 | ∃ j : Fin r, x.1 = w j}) ∧
        (∀ i : ℕ, (hi : i + 1 < r) →
          H.Adj (w ⟨i, Nat.lt_of_succ_lt hi⟩) (w ⟨i + 1, hi⟩)) ∧
        H.Adj b (w ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hr⟩) ∧
        H.Adj b
          (w ⟨r - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hr) Nat.zero_lt_one⟩) := by
  rw [isLoopBridgePair_def]

/-- **Extended clique-cycle lemma**: if `B = {v | 3 ≤ H.degree v}` has size `≥ 2`, `H[B]` is
connected, and every component of `H[Bᶜ]` has size `≤ 1` or is a loop-bridge pair, then
`L^2(H)` is Hamiltonian. -/
theorem isHamiltonian_iterLineGraph_two_of_clique_cycle {W : Type u} [Fintype W]
    [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hconn : H.Connected)
    (B : Set W) (hB : B = {v : W | 3 ≤ H.degree v})
    (hB_card : 2 ≤ B.ncard)
    (hB_conn : (H.induce B).Connected)
    (hcomp : ∀ K : (H.induce Bᶜ).ConnectedComponent,
      K.supp.ncard ≤ 1 ∨ IsLoopBridgePair H Bᶜ K) :
    (iterLineGraph H 2).IsHamiltonian := by
  classical
  have hB_def : ∀ v : W, v ∈ B ↔ 3 ≤ H.degree v := fun v ↦ by rw [hB]; rfl
  have hBc_def : ∀ v : W, v ∈ Bᶜ ↔ H.degree v ≤ 2 := fun v ↦ by
    change v ∉ B ↔ H.degree v ≤ 2
    rw [hB_def]
    omega
  let LB : Type u := {K : (H.induce Bᶜ).ConnectedComponent // 2 ≤ K.supp.ncard}
  have hLB_lb : ∀ K : LB, IsLoopBridgePair H Bᶜ K.1 := fun K ↦ by
    rcases hcomp K.1 with hle1 | hlb
    · have := K.2; omega
    · exact hlb
  have hLB_ex := fun K : LB ↦ (isLoopBridgePair_iff _ _ _).mp (hLB_lb K)
  let lbR : LB → ℕ := fun K ↦ (hLB_ex K).choose
  have hlbR : ∀ K : LB, 2 ≤ lbR K := fun K ↦ (hLB_ex K).choose_spec.choose
  let lbW : ∀ K : LB, Fin (lbR K) → W := fun K ↦ (hLB_ex K).choose_spec.choose_spec.choose
  let lbB : LB → W := fun K ↦ (hLB_ex K).choose_spec.choose_spec.choose_spec.choose
  have hlb_spec : ∀ K : LB,
      2 ≤ lbR K ∧ lbB K ∈ B ∧ Function.Injective (lbW K) ∧
      (∀ j : Fin (lbR K), lbW K j ∈ Bᶜ) ∧
      (K.1.supp = {x : ↥(Bᶜ) | ∃ j : Fin (lbR K), x.1 = lbW K j}) ∧
      (∀ i : ℕ, (hi : i + 1 < lbR K) →
        H.Adj (lbW K ⟨i, Nat.lt_of_succ_lt hi⟩) (lbW K ⟨i + 1, hi⟩)) ∧
      H.Adj (lbB K) (lbW K ⟨0, by have := hlbR K; omega⟩) ∧
      H.Adj (lbB K) (lbW K ⟨lbR K - 1, by have := hlbR K; omega⟩) := fun K ↦ by
    have h := (hLB_ex K).choose_spec.choose_spec.choose_spec.choose_spec
    exact ⟨hlbR K, not_not.mp h.1, h.2⟩
  have hlb_disj : ∀ {K₁ K₂ : LB}, K₁ ≠ K₂ →
      ∀ (j₁ : Fin (lbR K₁)) (j₂ : Fin (lbR K₂)), lbW K₁ j₁ ≠ lbW K₂ j₂ := by
    intro K₁ K₂ hne j₁ j₂ heq
    have hw₁ := (hlb_spec K₁).2.2.2.1 j₁
    have hsupp₁ := (hlb_spec K₁).2.2.2.2.1
    have hm₁ : (⟨lbW K₁ j₁, hw₁⟩ : ↥(Bᶜ)) ∈ K₁.1.supp := by
      rw [hsupp₁]; exact ⟨j₁, rfl⟩
    have hsupp₂ := (hlb_spec K₂).2.2.2.2.1
    have hm₂ : (⟨lbW K₁ j₁, hw₁⟩ : ↥(Bᶜ)) ∈ K₂.1.supp := by
      rw [hsupp₂]; exact ⟨j₂, heq⟩
    have hKeq := ((ConnectedComponent.mem_supp_iff _ _).mp hm₁).symm.trans
      ((ConnectedComponent.mem_supp_iff _ _).mp hm₂)
    exact hne (Subtype.ext hKeq)
  let startEdge : LB → H.edgeSet := fun K ↦
    ⟨s(lbB K, lbW K ⟨0, by have := (hlb_spec K).1; omega⟩), (hlb_spec K).2.2.2.2.2.2.1⟩
  let endEdge : LB → H.edgeSet := fun K ↦
    ⟨s(lbB K, lbW K ⟨lbR K - 1, by have := (hlb_spec K).1; omega⟩),
      (hlb_spec K).2.2.2.2.2.2.2⟩
  let midEdge : ∀ K : LB, Fin (lbR K - 1) → H.edgeSet := fun K i ↦
    ⟨s(lbW K ⟨i.1, by have := (hlb_spec K).1; omega⟩,
        lbW K ⟨i.1 + 1, by have := (hlb_spec K).1; omega⟩),
      (hlb_spec K).2.2.2.2.2.1 i.1 (by have := (hlb_spec K).1; omega)⟩
  let pathList : LB → List H.edgeSet := fun K ↦
    startEdge K :: (List.ofFn (midEdge K) ++ [endEdge K])
  have hpath_nodup : ∀ K : LB, (pathList K).Nodup := fun K ↦ by
    have hr := (hlb_spec K).1
    have hinj := (hlb_spec K).2.2.1
    have hse_ne : startEdge K ≠ endEdge K := fun heq ↦ by
      have h := Sym2.eq_iff.mp (congrArg Subtype.val heq)
      rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
      · have hv := congrArg Fin.val (hinj h2); dsimp at hv; omega
      · exact (hlb_spec K).2.2.2.1 ⟨0, by omega⟩ (h2 ▸ (hlb_spec K).2.1)
    have hmid_ne_B : ∀ (i : Fin (lbR K - 1)) (b : W), b ∈ B →
        ∀ (w : W) (hadj : s(b, w) ∈ H.edgeSet),
          midEdge K i ≠ ⟨s(b, w), hadj⟩ := fun i b hb w _ heq ↦ by
      have hmem : b ∈ (midEdge K i).1 := by
        rw [congrArg Subtype.val heq]; exact Sym2.mem_mk_left b w
      rcases Sym2.mem_iff.mp hmem with h1 | h1 <;>
        exact (hlb_spec K).2.2.2.1 _ (h1 ▸ hb)
    have hmid_nodup : (List.ofFn (midEdge K)).Nodup := by
      rw [List.nodup_ofFn]
      intro i j hij
      refine Fin.ext ?_
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hij) with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hv := congrArg Fin.val (hinj h1)
        exact hv
      · have h1v := congrArg Fin.val (hinj h1)
        have h2v := congrArg Fin.val (hinj h2)
        dsimp at h1v h2v
        omega
    dsimp only [pathList]
    rw [List.nodup_cons]
    refine ⟨?_, List.nodup_append.mpr ⟨hmid_nodup, List.nodup_singleton _, ?_⟩⟩
    · simp only [List.mem_append, List.mem_ofFn, List.mem_singleton, not_or]
      exact ⟨fun ⟨i, hi⟩ ↦ hmid_ne_B i _ (hlb_spec K).2.1 _ _ hi, hse_ne⟩
    · intro x hx y hy
      rw [List.mem_ofFn] at hx
      rw [List.mem_singleton] at hy
      obtain ⟨i, rfl⟩ := hx
      subst hy
      exact hmid_ne_B i _ (hlb_spec K).2.1 _ _
  have hpath_mem_supp : ∀ (K : LB) (e : H.edgeSet), e ∈ pathList K →
      ∃ j : Fin (lbR K), lbW K j ∈ (e : Sym2 W) := fun K e he ↦ by
    simp only [pathList, List.mem_cons, List.mem_append, List.mem_ofFn,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | ⟨i, rfl⟩ | rfl
    · exact ⟨⟨0, by have := (hlb_spec K).1; omega⟩, Sym2.mem_mk_right _ _⟩
    · exact ⟨⟨i.1, by have := (hlb_spec K).1; omega⟩, Sym2.mem_mk_left _ _⟩
    · exact ⟨⟨lbR K - 1, by have := (hlb_spec K).1; omega⟩, Sym2.mem_mk_right _ _⟩
  have hpath_all_Bc_or_B : ∀ (K : LB) (e : H.edgeSet) (w : W), e ∈ pathList K →
      w ∈ (e : Sym2 W) → w = lbB K ∨ ∃ j : Fin (lbR K), w = lbW K j := by
    intro K e w he hw
    simp only [pathList, List.mem_cons, List.mem_append, List.mem_ofFn,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | ⟨i, rfl⟩ | rfl
    · rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact .inl rfl
      · exact .inr ⟨_, rfl⟩
    · rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact .inr ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
    · rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact .inl rfl
      · exact .inr ⟨_, rfl⟩
  have hpath_disj : ∀ {K₁ K₂ : LB}, K₁ ≠ K₂ → List.Disjoint (pathList K₁) (pathList K₂) := by
    intro K₁ K₂ hne e he₁ he₂
    obtain ⟨j₁, hj₁⟩ := hpath_mem_supp K₁ e he₁
    rcases hpath_all_Bc_or_B K₂ e (lbW K₁ j₁) he₂ hj₁ with heqB | ⟨j₂, heqW⟩
    · exact (hlb_spec K₁).2.2.2.1 j₁ (heqB ▸ (hlb_spec K₂).2.1)
    · exact hlb_disj hne j₁ j₂ heqW
  have hpath_chain : ∀ K : LB, (pathList K).IsChain H.lineGraph.Adj := fun K ↦ by
    have hr := (hlb_spec K).1
    have hinj := (hlb_spec K).2.2.1
    let m := List.ofFn (midEdge K)
    have hm_len : m.length = lbR K - 1 := List.length_ofFn
    have hm_chain : m.IsChain H.lineGraph.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [m, List.getElem_ofFn, lineGraph_adj_iff_exists]
      refine ⟨fun heq ↦ ?_, lbW K ⟨i + 1, by omega⟩,
        Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have hv := congrArg Fin.val (hinj h1); dsimp at hv; omega)
    have hm_ne : m ≠ [] := by
      intro h; have := congrArg List.length h; rw [hm_len, List.length_nil] at this; omega
    have h0 : H.lineGraph.Adj (startEdge K) (m.head hm_ne) := by
      have hh : m.head hm_ne = midEdge K ⟨0, by omega⟩ := by
        rw [List.head_eq_getElem_zero]; simp [m]
      rw [hh, lineGraph_adj_iff_exists]
      refine ⟨fun heq ↦ ?_, lbW K ⟨0, by omega⟩,
        Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
      have hmem : lbB K ∈ (midEdge K ⟨0, by omega⟩).1 := by
        rw [← congrArg Subtype.val heq]; exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp hmem with h1 | h1 <;>
        exact (hlb_spec K).2.2.2.1 _ (h1 ▸ (hlb_spec K).2.1)
    have hlast : H.lineGraph.Adj (m.getLast hm_ne) (endEdge K) := by
      have hl : m.getLast hm_ne = midEdge K ⟨lbR K - 2, by omega⟩ := by
        rw [List.getLast_eq_getElem]
        have hidx : lbR K - 1 - 1 = lbR K - 2 := by omega
        simp [m, hm_len, hidx]
      rw [hl, lineGraph_adj_iff_exists]
      refine ⟨fun heq ↦ ?_, lbW K ⟨lbR K - 1, by omega⟩, ?_, Sym2.mem_mk_right _ _⟩
      · have hmem : lbB K ∈ (midEdge K ⟨lbR K - 2, by omega⟩).1 := by
          rw [congrArg Subtype.val heq]; exact Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hmem with h1 | h1 <;>
          exact (hlb_spec K).2.2.2.1 _ (h1 ▸ (hlb_spec K).2.1)
      · have hfin : (⟨(lbR K - 2) + 1, by omega⟩ : Fin (lbR K)) = ⟨lbR K - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        exact hfin ▸ Sym2.mem_mk_right (lbW K ⟨lbR K - 2, by omega⟩)
          (lbW K ⟨(lbR K - 2) + 1, by omega⟩)
    dsimp only [pathList]
    refine List.isChain_cons.mpr ⟨fun z hz ↦ ?_, ?_⟩
    · change z ∈ (m ++ [endEdge K]).head? at hz
      rw [List.head?_append_of_ne_nil _ hm_ne, List.head?_eq_some_head hm_ne,
        Option.mem_some_iff] at hz
      subst hz
      exact h0
    · rw [List.isChain_append]
      refine ⟨hm_chain, List.isChain_singleton _, fun a ha z hz ↦ ?_⟩
      rw [List.getLast?_eq_some_getLast hm_ne, Option.mem_some_iff] at ha
      simp only [List.head?_cons, Option.mem_some_iff] at hz
      subst ha hz
      exact hlast
  have hmid_only_K : ∀ (K : LB) (i : Fin (lbR K - 1)) (b : W), b ∈ B →
      midEdge K i ∉ H.incidentEdgeSet b := by
    intro K i b hb hm
    rcases Sym2.mem_iff.mp hm with h | h <;> exact (hlb_spec K).2.2.2.1 _ (h ▸ hb)
  let _instLB : Fintype LB := Fintype.ofFinite LB
  let _instB : Fintype B := Fintype.ofFinite B
  have hB_card_ft : 2 ≤ Fintype.card B := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hB_card
  have hB_inc : ∀ b : B,
      ∃ (u₀ : H.edgeSet) (c : H.lineGraph.Walk u₀ u₀),
        c.IsCycle ∧
        (∀ e : H.edgeSet, e ∈ H.incidentEdgeSet b.1 → e ∈ c.support) ∧
        (∀ e : H.edgeSet, e ∈ c.support → e ∈ H.incidentEdgeSet b.1 ∨
          ∃ K : LB, lbB K = b.1 ∧ ∃ i : Fin (lbR K - 1), e = midEdge K i) ∧
        (∀ K : LB, lbB K = b.1 → ∀ i : Fin (lbR K - 1), midEdge K i ∈ c.support) := by
    intro ⟨b, hb⟩
    let Kb : List LB := (Finset.univ.filter fun K : LB ↦ lbB K = b).toList
    have hKb_nodup : Kb.Nodup := Finset.nodup_toList _
    have hKb_mem : ∀ K : LB, K ∈ Kb ↔ lbB K = b := fun K ↦ by simp [Kb]
    let used : Finset H.edgeSet := (Kb.flatMap fun K ↦ [startEdge K, endEdge K]).toFinset
    let rem : List H.edgeSet := (H.incidentEdgeSetFinset b \ used).toList
    have hrem_nodup : rem.Nodup := Finset.nodup_toList _
    have hrem_mem : ∀ e : H.edgeSet, e ∈ rem ↔ e ∈ H.incidentEdgeSet b ∧ e ∉ used := fun e ↦ by
      simp [rem]
    have hrem_ne : rem ≠ [] := by
      have : Nonempty B := ⟨⟨b, hb⟩⟩
      have hntB : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨⟨b', hb'⟩, hne'⟩ := exists_ne (⟨b, hb⟩ : B)
      have hne : b ≠ b' := fun h ↦ hne' (Subtype.ext h.symm)
      obtain ⟨p⟩ := hB_conn ⟨b, hb⟩ ⟨b', hb'⟩
      cases p with
      | nil => exact (hne rfl).elim
      | @cons _ b₁ _ hbb₁ _ =>
        have hadj : H.Adj b b₁.1 := hbb₁
        let e : H.edgeSet := ⟨s(b, b₁.1), hadj⟩
        have he_inc : e ∈ H.incidentEdgeSetFinset b := by simp [e]
        have he_nused : e ∉ used := by
          intro hu
          simp only [used, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
            List.not_mem_nil, or_false] at hu
          obtain ⟨K, -, heq | heq⟩ := hu
          · have hmem : lbW K ⟨0, by have := (hlb_spec K).1; omega⟩ ∈ e.1 := by
              rw [heq]; exact Sym2.mem_mk_right _ _
            rcases Sym2.mem_iff.mp hmem with h1 | h1
            exacts [(hlb_spec K).2.2.2.1 _ (h1 ▸ hb), (hlb_spec K).2.2.2.1 _ (h1 ▸ b₁.2)]
          · have hmem : lbW K ⟨lbR K - 1, by have := (hlb_spec K).1; omega⟩ ∈ e.1 := by
              rw [heq]; exact Sym2.mem_mk_right _ _
            rcases Sym2.mem_iff.mp hmem with h1 | h1
            exacts [(hlb_spec K).2.2.2.1 _ (h1 ▸ hb), (hlb_spec K).2.2.2.1 _ (h1 ▸ b₁.2)]
        intro hem
        have : e ∈ rem := Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨he_inc, he_nused⟩)
        rw [hem] at this; simp at this
    let L : List H.edgeSet := Kb.flatMap pathList ++ rem
    have hKb_flat_nodup : (Kb.flatMap pathList).Nodup :=
      List.nodup_flatMap.mpr ⟨fun K _ ↦ hpath_nodup K, hKb_nodup.imp fun hij ↦ hpath_disj hij⟩
    have hL_disj : List.Disjoint (Kb.flatMap pathList) rem := by
      intro e he₁ he₂
      rw [List.mem_flatMap] at he₁
      obtain ⟨K, hK, heK⟩ := he₁
      obtain ⟨he_inc, he_nused⟩ := (hrem_mem e).mp he₂
      simp only [pathList, List.mem_cons, List.mem_append, List.mem_ofFn,
        List.not_mem_nil, or_false] at heK
      rcases heK with rfl | ⟨i, rfl⟩ | rfl
      · exact he_nused (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨K, hK, by simp⟩))
      · exact hmid_only_K K i b hb he_inc
      · exact he_nused (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨K, hK, by simp⟩))
    have hL_nodup : L.Nodup :=
      List.nodup_append.mpr ⟨hKb_flat_nodup, hrem_nodup, fun _ ha _ hb heq ↦ hL_disj ha (heq ▸ hb)⟩
    have hL_cov : ∀ e : H.edgeSet, e ∈ H.incidentEdgeSet b → e ∈ L := fun e he ↦ by
      by_cases hu : e ∈ used
      · simp only [used, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
          List.not_mem_nil, or_false] at hu
        obtain ⟨K, hK, rfl | rfl⟩ := hu
        · exact List.mem_append_left rem
            (List.mem_flatMap.mpr ⟨K, hK, by simp [pathList]⟩)
        · exact List.mem_append_left rem
            (List.mem_flatMap.mpr ⟨K, hK, by simp [pathList]⟩)
      · exact List.mem_append_right _ ((hrem_mem e).mpr ⟨he, hu⟩)
    have hL_len : 3 ≤ L.length := by
      have hsub : H.incidentEdgeSetFinset b ⊆ L.toFinset := fun e he ↦
        List.mem_toFinset.mpr (hL_cov e (by simpa using he))
      have hcard := Finset.card_le_card hsub
      rw [H.card_incidentEdgeSetFinset_eq_degree b] at hcard
      have hb3 : 3 ≤ H.degree b := (hB_def b).mp hb
      have hlen := List.toFinset_card_le L
      omega
    have hL_cls : ∀ e ∈ L, e ∈ H.incidentEdgeSet b ∨
        ∃ K : LB, lbB K = b ∧ ∃ i : Fin (lbR K - 1), e = midEdge K i := fun e he ↦ by
      rcases List.mem_append.mp he with he₁ | he₂
      · obtain ⟨K, hK, heK⟩ := List.mem_flatMap.mp he₁
        have hKb_eq := (hKb_mem K).mp hK
        simp only [pathList, List.mem_cons, List.mem_append, List.mem_ofFn,
          List.not_mem_nil, or_false] at heK
        rcases heK with rfl | ⟨i, rfl⟩ | rfl
        · left; change b ∈ (startEdge K).1; rw [← hKb_eq]; exact Sym2.mem_mk_left _ _
        · exact .inr ⟨K, hKb_eq, i, rfl⟩
        · left; change b ∈ (endEdge K).1; rw [← hKb_eq]; exact Sym2.mem_mk_left _ _
      · exact .inl ((hrem_mem e).mp he₂).1
    have hL_mid : ∀ K : LB, lbB K = b → ∀ i : Fin (lbR K - 1), midEdge K i ∈ L :=
      fun K hK i ↦ List.mem_append_left rem
        (List.mem_flatMap.mpr ⟨K, (hKb_mem K).mpr hK, by simp [pathList]⟩)
    have hrem_chain : rem.IsChain H.lineGraph.Adj := by
      rw [List.isChain_iff_getElem]
      intro k hk
      have hne : rem[k] ≠ rem[k + 1] := fun heq ↦ by
        have := (List.nodup_iff_injective_get.mp hrem_nodup) heq
        have hv := congrArg Fin.val this; dsimp at hv; omega
      exact lineGraph_adj_iff_exists.mpr ⟨hne, b,
        ((hrem_mem _).mp (List.getElem_mem _)).1, ((hrem_mem _).mp (List.getElem_mem _)).1⟩
    have hbuild : ∀ (ks : List LB), (∀ K ∈ ks, lbB K = b) →
        (ks.flatMap pathList ++ rem).Nodup →
        (ks.flatMap pathList ++ rem).IsChain H.lineGraph.Adj ∧
        ∀ (hne : ks.flatMap pathList ++ rem ≠ []),
          (ks.flatMap pathList ++ rem).head hne ∈ H.incidentEdgeSet b := by
      intro ks hks hnd
      induction ks with
      | nil =>
        refine ⟨by simpa using hrem_chain, fun hne ↦ ?_⟩
        simpa using ((hrem_mem _).mp (List.head_mem (by simpa using hne))).1
      | cons K rest ih =>
        have hK_eq : lbB K = b := hks K List.mem_cons_self
        have hnd' : (rest.flatMap pathList ++ rem).Nodup :=
          (List.nodup_append.mp (by simpa [List.flatMap_cons, List.append_assoc] using hnd)).2.1
        obtain ⟨ih_ch, ih_hd⟩ := ih (fun K' hK' ↦ hks K' (List.mem_cons_of_mem _ hK')) hnd'
        let tail := rest.flatMap pathList ++ rem
        have htail_ne : tail ≠ [] := fun h ↦ by
          have : rem = [] := List.append_eq_nil_iff.mp h |>.2
          exact hrem_ne this
        have hpK_ne : pathList K ≠ [] := List.cons_ne_nil _ _
        have hch_app : (pathList K ++ tail).IsChain H.lineGraph.Adj := by
          rw [List.isChain_append]
          refine ⟨hpath_chain K, ih_ch, fun a ha z hz ↦ ?_⟩
          rw [List.getLast?_eq_some_getLast hpK_ne, Option.mem_some_iff] at ha
          rw [List.head?_eq_some_head htail_ne, Option.mem_some_iff] at hz
          subst ha hz
          have ha_eq : (pathList K).getLast hpK_ne = endEdge K := by
            simp [pathList, List.getLast_cons]
          have ha_inc : (pathList K).getLast hpK_ne ∈ H.incidentEdgeSet b := by
            rw [ha_eq]; change b ∈ (endEdge K).1; rw [← hK_eq]; exact Sym2.mem_mk_left _ _
          have hz_inc : tail.head htail_ne ∈ H.incidentEdgeSet b := ih_hd htail_ne
          have hne_az : (pathList K).getLast hpK_ne ≠ tail.head htail_ne := fun heq ↦ by
            have h1 := List.nodup_append.mp
              (by simpa [List.flatMap_cons, List.append_assoc] using hnd)
            exact h1.2.2 _ (List.getLast_mem hpK_ne) _ (List.head_mem htail_ne) heq
          exact lineGraph_adj_iff_exists.mpr ⟨hne_az, b, ha_inc, hz_inc⟩
        refine ⟨by simpa [List.flatMap_cons, List.append_assoc] using hch_app, fun hne ↦ ?_⟩
        simp only [List.flatMap_cons, List.append_assoc, List.cons_append, pathList,
          List.head_cons]
        change b ∈ (startEdge K).1; rw [← hK_eq]; exact Sym2.mem_mk_left _ _
    obtain ⟨hL_chain, hL_hd⟩ := hbuild Kb (fun K hK ↦ (hKb_mem K).mp hK) hL_nodup
    have hL_ne : L ≠ [] := fun h ↦ by rw [h] at hL_len; simp at hL_len
    have hL_last_inc : L[L.length - 1]'(by omega) ∈ H.incidentEdgeSet b := by
      have hlast : L[L.length - 1]'(by omega) = L.getLast hL_ne :=
        (List.getLast_eq_getElem hL_ne).symm
      rw [hlast]
      have hl2 : L.getLast hL_ne = rem.getLast hrem_ne :=
        List.getLast_append_of_ne_nil _ hrem_ne
      rw [hl2]
      exact ((hrem_mem _).mp (List.getLast_mem hrem_ne)).1
    have hL_0_inc : L[0]'(by omega) ∈ H.incidentEdgeSet b := by
      rw [← List.head_eq_getElem_zero hL_ne]
      exact hL_hd hL_ne
    have hL_wrap_ne : L[L.length - 1]'(by omega) ≠ L[0]'(by omega) := fun heq ↦ by
      have := (List.nodup_iff_injective_get.mp hL_nodup) heq
      have hv := congrArg Fin.val this; dsimp at hv; omega
    obtain ⟨u₀, c, hc_cyc, hc_supp, -⟩ := cycleOfCyclicList L hL_len hL_nodup
      (fun k hk ↦ List.IsChain.getElem hL_chain k hk)
      (lineGraph_adj_iff_exists.mpr ⟨hL_wrap_ne, b, hL_last_inc, hL_0_inc⟩)
    exact ⟨u₀, c, hc_cyc, fun e he ↦ (hc_supp e).mpr (hL_cov e he),
      fun e he ↦ hL_cls e ((hc_supp e).mp he), fun K hK i ↦ (hc_supp _).mpr (hL_mid K hK i)⟩
  let u_of : B → H.edgeSet := fun b ↦ (hB_inc b).choose
  let c_of : ∀ b : B, H.lineGraph.Walk (u_of b) (u_of b) :=
    fun b ↦ (hB_inc b).choose_spec.choose
  have hc_of : ∀ b : B,
      (c_of b).IsCycle ∧
      (∀ e : H.edgeSet, e ∈ H.incidentEdgeSet b.1 → e ∈ (c_of b).support) ∧
      (∀ e : H.edgeSet, e ∈ (c_of b).support → e ∈ H.incidentEdgeSet b.1 ∨
        ∃ K : LB, lbB K = b.1 ∧ ∃ i : Fin (lbR K - 1), e = midEdge K i) ∧
      (∀ K : LB, lbB K = b.1 → ∀ i : Fin (lbR K - 1), midEdge K i ∈ (c_of b).support) :=
    fun b ↦ (hB_inc b).choose_spec.choose_spec
  have hdisj_of : Pairwise fun b₁ b₂ : B ↦ Disjoint (c_of b₁).edgeSet (c_of b₂).edgeSet := by
    intro b₁ b₂ hne
    rw [Set.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with | _ x y =>
      have hne_xy : x ≠ y :=
        (H.lineGraph.mem_edgeSet.mp ((c_of b₁).edgeSet_subset_edgeSet he₁)).ne
      have hx₁ : x ∈ (c_of b₁).support :=
        Walk.fst_mem_support_of_mem_edges _ (Walk.mem_edgeSet.mp he₁)
      have hy₁ : y ∈ (c_of b₁).support :=
        Walk.snd_mem_support_of_mem_edges _ (Walk.mem_edgeSet.mp he₁)
      have hx₂ : x ∈ (c_of b₂).support :=
        Walk.fst_mem_support_of_mem_edges _ (Walk.mem_edgeSet.mp he₂)
      have hy₂ : y ∈ (c_of b₂).support :=
        Walk.snd_mem_support_of_mem_edges _ (Walk.mem_edgeSet.mp he₂)
      have h_no_mid : ∀ z : H.edgeSet, z ∈ (c_of b₁).support → z ∈ (c_of b₂).support →
          z ∈ H.incidentEdgeSet b₁.1 ∧ z ∈ H.incidentEdgeSet b₂.1 := by
        intro z hz₁ hz₂
        rcases (hc_of b₁).2.2.1 z hz₁ with hz₁_inc | ⟨K₁, hK₁, i₁, hzeq₁⟩ <;>
        rcases (hc_of b₂).2.2.1 z hz₂ with hz₂_inc | ⟨K₂, hK₂, i₂, hzeq₂⟩
        · exact ⟨hz₁_inc, hz₂_inc⟩
        · exact (hmid_only_K K₂ i₂ b₁.1 b₁.2 (hzeq₂ ▸ hz₁_inc)).elim
        · exact (hmid_only_K K₁ i₁ b₂.1 b₂.2 (hzeq₁ ▸ hz₂_inc)).elim
        · have hmem1 : midEdge K₁ i₁ ∈ pathList K₁ := by simp [pathList]
          have hmem2 : midEdge K₁ i₁ ∈ pathList K₂ := hzeq₁ ▸ hzeq₂ ▸ by simp [pathList]
          have hK_eq : K₁ = K₂ := by by_contra hK; exact hpath_disj hK hmem1 hmem2
          exact (hne (Subtype.ext (hK₁.symm.trans (hK_eq ▸ hK₂)))).elim
      have hx_inc := h_no_mid x hx₁ hx₂
      have hy_inc := h_no_mid y hy₁ hy₂
      have hsub := H.subsingleton_inter_incidentEdgeSet (Subtype.coe_ne_coe.mpr hne)
      exact hne_xy (hsub hx_inc hy_inc)
  let eqvB : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  let uFin : Fin (Fintype.card B) → H.edgeSet := fun i ↦ u_of (eqvB.symm i)
  let cFin : ∀ i : Fin (Fintype.card B), H.lineGraph.Walk (uFin i) (uFin i) :=
    fun i ↦ c_of (eqvB.symm i)
  obtain ⟨G', hG'_le, _, hG'_even, _, hG'_niso, hG'_reach⟩ :=
    exists_edgeSet_eq_union_walk_of_cycles
      (Fintype.card B) uFin cFin (fun i ↦ (hc_of (eqvB.symm i)).1)
      (fun i j hij ↦ hdisj_of (eqvB.symm.injective.ne hij))
  have hcov_all : ∀ e : H.edgeSet, ∃ b : B, e ∈ (c_of b).support := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
      by_cases hu : u ∈ B
      · exact ⟨⟨u, hu⟩, (hc_of ⟨u, hu⟩).2.1 _ (Sym2.mem_mk_left u v)⟩
      · by_cases hv : v ∈ B
        · exact ⟨⟨v, hv⟩, (hc_of ⟨v, hv⟩).2.1 _ (Sym2.mem_mk_right u v)⟩
        · have hu_c : u ∈ Bᶜ := hu
          have hv_c : v ∈ Bᶜ := hv
          let K₀ := (H.induce Bᶜ).connectedComponentMk ⟨u, hu_c⟩
          have huK : (⟨u, hu_c⟩ : ↥(Bᶜ)) ∈ K₀.supp := rfl
          have hvK : (⟨v, hv_c⟩ : ↥(Bᶜ)) ∈ K₀.supp := by
            have hadj : (H.induce Bᶜ).Adj ⟨u, hu_c⟩ ⟨v, hv_c⟩ := H.mem_edgeSet.mp he
            exact (ConnectedComponent.mem_supp_iff _ _).mpr
              (ConnectedComponent.eq.mpr hadj.reachable).symm
          have hne_uv : (⟨u, hu_c⟩ : ↥(Bᶜ)) ≠ ⟨v, hv_c⟩ := fun h ↦
            (H.mem_edgeSet.mp he).ne (congrArg Subtype.val h)
          have h2le : 2 ≤ K₀.supp.ncard := by
            rw [← Set.ncard_pair hne_uv]
            exact Set.ncard_le_ncard
              (Set.insert_subset_iff.mpr ⟨huK, Set.singleton_subset_iff.mpr hvK⟩)
          let K : LB := ⟨K₀, h2le⟩
          obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin (lbR K), u = lbW K j₁ := by
            have h := huK; rw [(hlb_spec K).2.2.2.2.1] at h; exact h
          obtain ⟨j₂, hj₂⟩ : ∃ j₂ : Fin (lbR K), v = lbW K j₂ := by
            have h := hvK; rw [(hlb_spec K).2.2.2.2.1] at h; exact h
          have hadj_w : H.Adj (lbW K j₁) (lbW K j₂) := hj₁ ▸ hj₂ ▸ H.mem_edgeSet.mp he
          have hnbr_adj : j₂.1 = j₁.1 + 1 ∨ j₁.1 = j₂.1 + 1 := by
            have hr := (hlb_spec K).1
            have hinj := (hlb_spec K).2.2.1
            have hdeg_le : ∀ j : Fin (lbR K), H.degree (lbW K j) ≤ 2 := fun j ↦
              (hBc_def _).mp ((hlb_spec K).2.2.2.1 j)
            have hcase : ∀ j : Fin (lbR K), ∀ z ∈ Bᶜ, H.Adj (lbW K j) z →
                (∃ hlt : j.1 + 1 < lbR K, z = lbW K ⟨j.1 + 1, hlt⟩) ∨
                (∃ hpos : 0 < j.1, z = lbW K ⟨j.1 - 1, by omega⟩) := by
              intro j z hzB hadj_z
              rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
              · have hj1 : 1 < lbR K := by omega
                have hne_bw : lbB K ≠ lbW K ⟨1, hj1⟩ := fun h ↦
                  (hlb_spec K).2.2.2.1 ⟨1, hj1⟩ (h ▸ (hlb_spec K).2.1)
                have hpair_sub : ({lbB K, lbW K ⟨1, hj1⟩} : Finset W) ⊆
                    H.neighborFinset (lbW K j) := by
                  intro x hx
                  rw [SimpleGraph.mem_neighborFinset]
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
                    rw [hj_eq]; exact (hlb_spec K).2.2.2.2.2.2.1.symm
                  · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
                    rw [hj_eq]; exact (hlb_spec K).2.2.2.2.2.1 0 hj1
                have hpair_eq : H.neighborFinset (lbW K j) = {lbB K, lbW K ⟨1, hj1⟩} :=
                  (Finset.eq_of_subset_of_card_le hpair_sub (by
                    rw [H.card_neighborFinset_eq_degree, Finset.card_pair hne_bw]
                    exact hdeg_le j)).symm
                have hz_mem : z ∈ H.neighborFinset (lbW K j) :=
                  (H.mem_neighborFinset _ _).mpr hadj_z
                rw [hpair_eq, Finset.mem_insert, Finset.mem_singleton] at hz_mem
                rcases hz_mem with rfl | rfl
                · exact (hzB (hlb_spec K).2.1).elim
                · left; exact ⟨by omega, congrArg (lbW K) (Fin.ext (by simp [hj0]))⟩
              · by_cases hj_last : j.1 + 1 < lbR K
                · have hne_pm : lbW K ⟨j.1 - 1, by omega⟩ ≠ lbW K ⟨j.1 + 1, hj_last⟩ :=
                      fun h ↦ by
                    have := congrArg Fin.val (hinj h); dsimp at this; omega
                  have hpair_sub : ({lbW K ⟨j.1 - 1, by omega⟩, lbW K ⟨j.1 + 1, hj_last⟩} :
                      Finset W) ⊆ H.neighborFinset (lbW K j) := by
                    intro x hx
                    rw [SimpleGraph.mem_neighborFinset]
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · have h1 := (hlb_spec K).2.2.2.2.2.1 (j.1 - 1) (by omega)
                      convert h1.symm using 2; ext; dsimp; omega
                    · exact (hlb_spec K).2.2.2.2.2.1 j.1 hj_last
                  have hpair_eq : H.neighborFinset (lbW K j) =
                      {lbW K ⟨j.1 - 1, by omega⟩, lbW K ⟨j.1 + 1, hj_last⟩} :=
                    (Finset.eq_of_subset_of_card_le hpair_sub (by
                      rw [H.card_neighborFinset_eq_degree, Finset.card_pair hne_pm]
                      exact hdeg_le j)).symm
                  have hz_mem : z ∈ H.neighborFinset (lbW K j) :=
                    (H.mem_neighborFinset _ _).mpr hadj_z
                  rw [hpair_eq, Finset.mem_insert, Finset.mem_singleton] at hz_mem
                  rcases hz_mem with rfl | rfl
                  · right; exact ⟨hj_pos, rfl⟩
                  · left; exact ⟨hj_last, rfl⟩
                · have hj_eq : j = ⟨lbR K - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  have hne_bw : lbB K ≠ lbW K ⟨j.1 - 1, by omega⟩ := fun h ↦
                    (hlb_spec K).2.2.2.1 _ (h ▸ (hlb_spec K).2.1)
                  have hpair_sub : ({lbB K, lbW K ⟨j.1 - 1, by omega⟩} : Finset W) ⊆
                      H.neighborFinset (lbW K j) := by
                    intro x hx
                    rw [SimpleGraph.mem_neighborFinset]
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · rw [hj_eq]; exact (hlb_spec K).2.2.2.2.2.2.2.symm
                    · have h1 := (hlb_spec K).2.2.2.2.2.1 (j.1 - 1) (by omega)
                      convert h1.symm using 2; ext; dsimp; omega
                  have hpair_eq : H.neighborFinset (lbW K j) =
                      {lbB K, lbW K ⟨j.1 - 1, by omega⟩} :=
                    (Finset.eq_of_subset_of_card_le hpair_sub (by
                      rw [H.card_neighborFinset_eq_degree, Finset.card_pair hne_bw]
                      exact hdeg_le j)).symm
                  have hz_mem : z ∈ H.neighborFinset (lbW K j) :=
                    (H.mem_neighborFinset _ _).mpr hadj_z
                  rw [hpair_eq, Finset.mem_insert, Finset.mem_singleton] at hz_mem
                  rcases hz_mem with rfl | rfl
                  · exact (hzB (hlb_spec K).2.1).elim
                  · right; exact ⟨hj_pos, rfl⟩
            rcases hcase j₁ (lbW K j₂) ((hlb_spec K).2.2.2.1 j₂) hadj_w with
              ⟨hlt, heq⟩ | ⟨hpos, heq⟩
            · left; exact congrArg Fin.val (hinj heq)
            · right; have := congrArg Fin.val (hinj heq); dsimp at this; omega
          refine ⟨⟨lbB K, (hlb_spec K).2.1⟩, ?_⟩
          rcases hnbr_adj with h12 | h21
          · have hi_lt : j₁.1 < lbR K - 1 := by omega
            have he_eq : (⟨s(u, v), he⟩ : H.edgeSet) = midEdge K ⟨j₁.1, hi_lt⟩ := by
              apply Subtype.ext
              dsimp only [midEdge]
              rw [hj₁, hj₂]
              congr 2
              exact Fin.ext h12
            rw [he_eq]
            exact (hc_of ⟨lbB K, (hlb_spec K).2.1⟩).2.2.2 K rfl ⟨j₁.1, hi_lt⟩
          · have hi_lt : j₂.1 < lbR K - 1 := by omega
            have he_eq : (⟨s(u, v), he⟩ : H.edgeSet) = midEdge K ⟨j₂.1, hi_lt⟩ := by
              apply Subtype.ext
              dsimp only [midEdge]
              rw [hj₁, hj₂, Sym2.eq_swap]
              congr 2
              exact Fin.ext h21
            rw [he_eq]
            exact (hc_of ⟨lbB K, (hlb_spec K).2.1⟩).2.2.2 K rfl ⟨j₂.1, hi_lt⟩
  have hntW : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by
    have hleB : Fintype.card B ≤ Fintype.card W := Fintype.card_subtype_le _
    omega)
  have hne_edge : Nonempty H.edgeSet := nonempty_edgeSet_of_connected_nontrivial hconn
  have hreach_b : ∀ (b : B) {x y : H.edgeSet},
      x ∈ (c_of b).support → y ∈ (c_of b).support → G'.Reachable x y := by
    intro b x y hx hy
    obtain ⟨i, rfl⟩ := eqvB.symm.surjective b
    exact hG'_reach i hx hy
  have hu_reach : ∀ b₁ b₂ : B, G'.Reachable (u_of b₁) (u_of b₂) := fun b₁ b₂ ↦ by
    obtain ⟨p⟩ := hB_conn b₁ b₂
    induction p with
    | nil => exact .rfl
    | @cons a b c hab _ ih =>
      have hadj : H.Adj a.1 b.1 := hab
      let e₁₂ : H.edgeSet := ⟨s(a.1, b.1), hadj⟩
      have he₁ : e₁₂ ∈ (c_of a).support :=
        (hc_of a).2.1 e₁₂ (Sym2.mem_mk_left _ _)
      have he₂ : e₁₂ ∈ (c_of b).support :=
        (hc_of b).2.1 e₁₂ (Sym2.mem_mk_right _ _)
      have ha_r : G'.Reachable (u_of a) e₁₂ := hreach_b a (c_of a).start_mem_support he₁
      have hb_r : G'.Reachable e₁₂ (u_of b) := hreach_b b he₂ (c_of b).start_mem_support
      exact (ha_r.trans hb_r).trans ih
  have hG'_conn : G'.Connected := by
    refine ⟨fun e₁ e₂ ↦ ?_⟩
    obtain ⟨b₁, hb₁⟩ := hcov_all e₁
    obtain ⟨b₂, hb₂⟩ := hcov_all e₂
    have hr₁ : G'.Reachable e₁ (u_of b₁) := hreach_b b₁ hb₁ (c_of b₁).start_mem_support
    have hr₂ : G'.Reachable (u_of b₂) e₂ := hreach_b b₂ (c_of b₂).start_mem_support hb₂
    exact (hr₁.trans (hu_reach b₁ b₂)).trans hr₂
  obtain ⟨e₀, T', hT'_eul⟩ := exists_vertex_closed_isEulerian_iff.mpr
    ⟨hne_edge, hG'_conn.isActiveConnected, fun v ↦ by convert hG'_even v⟩
  have hT'_edges : ∀ f ∈ T'.edges, f ∈ H.lineGraph.edgeSet := fun f hf ↦ by
    induction f using Sym2.ind with | _ x y =>
      exact hG'_le (T'.edges_subset_edgeSet hf)
  let T : H.lineGraph.Walk e₀ e₀ := T'.transfer H.lineGraph hT'_edges
  have hT_trail : T.IsTrail := (Walk.isTrail_transfer hT'_edges).mpr hT'_eul.isTrail
  have hdom : ∀ f : H.lineGraph.edgeSet, ∃ e ∈ T.support, e ∈ (f : Sym2 H.edgeSet) := by
    rintro ⟨f, hf⟩
    induction f using Sym2.ind with | _ e₁ e₂ =>
      obtain ⟨b, hb⟩ := hcov_all e₁
      have hniso : ¬ G'.IsIsolated e₁ := by
        obtain ⟨i, rfl⟩ := eqvB.symm.surjective b
        exact hG'_niso i e₁ hb
      obtain ⟨e', he'⟩ := not_forall_not.mp hniso
      have hedge_mem : s(e₁, e') ∈ G'.edgeSet := G'.mem_edgeSet.mpr he'
      have he_in_edges : s(e₁, e') ∈ T'.edges :=
        List.count_pos_iff.mp (by rw [hT'_eul s(e₁, e') hedge_mem]; omega)
      have he₁_T' : e₁ ∈ T'.support := T'.fst_mem_support_of_mem_edges he_in_edges
      exact ⟨e₁, by simpa [T] using he₁_T', Sym2.mem_mk_left e₁ e₂⟩
  obtain ⟨b₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card B)
  have hcard_e : 3 ≤ Fintype.card H.lineGraph.edgeSet := by
    have h3 := (hc_of b₀).1.three_le_length
    have hle := (hc_of b₀).1.isTrail.length_le_card_edgeFinset
    rw [SimpleGraph.edgeFinset_card] at hle
    omega
  have hham := isHamiltonian_lineGraph_of_dominating_closed_trail hcard_e T hT_trail hdom
  exact (isHamiltonian_congr_inst (H := iterLineGraph H 2)).mp hham

end Papers.arxiv_2602_09585
