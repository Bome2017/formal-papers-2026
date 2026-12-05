module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis M. B. Varona, "A polynomial-time
   algorithm for recognizing high-bandwidth graphs", arXiv:2602.01755,
   https://arxiv.org/abs/2602.01755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.BoundedExec
public import CslibFrontier.Computability.WordRAM.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2602_01755.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# CSR Graph Representation, BFS Distance Lemmas, and Shared Word-RAM Registers

Shared compressed sparse row (CSR) graph encoding, shortest-path BFS ball lemmas, and `Fin 32`
register layout used by both the Proposition 3.4(ii) Word-RAM lower-bound algorithm
(`WordRAMAlphaGamma.lean`) and Algorithm 1 (`WordRAMCheck.lean`, `WordRAMAlgorithm.lean`).

## Main definitions

* `Papers.arxiv_2602_01755.CSRGraph`: undirected simple graph on `Fin n` with `m` edges in CSR
  adjacency-list format (`off`, `arcs`, `encode`, `inputEnd`, `spaceBound`, `FitsWidth`,
  `HasCSRMem`).
* `Papers.arxiv_2602_01755.CSRGraph.bfsBall`: closed `d`-ball around a vertex `v`.
* `Papers.arxiv_2602_01755.AGReg`: named register aliases in `Fin 32`.
* `Papers.arxiv_2602_01755.pathGraphFiveCSR`: concrete non-degenerate CSR witness on
  `pathGraph 5`.

## Main results

* `Papers.arxiv_2602_01755.CSRGraph.arcs_getElem_eq`, `hasCSRMem_init`, `fitsWidth_inputFits`:
  exact CSR flat encoding lemmas.
* `Papers.arxiv_2602_01755.CSRGraph.bfsBall_succ_iff`, `card_bfsBall_strictMono`,
  `bfsBall_succ_eq_of_ge`, `card_bfsBall_le_two_mul_m_add_one`, `eccentricity_le_two_mul_m`:
  exact BFS layering and `O(m)` component-size bounds.
* `Papers.arxiv_2602_01755.execBounded_const`, `execBounded_copy`, `execBounded_add`,
  `execBounded_sub`, `execBounded_div`, `execBounded_load`, `execBounded_store`: single-instruction
  `ExecBounded` composition lemmas on the shared `Fin 32` standard-basis Word-RAM.
-/

public section

namespace Papers.arxiv_2602_01755

open Cslib.WordRAM

/-- Undirected simple graph on `Fin n` with `m` edges in compressed sparse row (CSR)
adjacency-list representation (`2m` directed arcs). -/
structure CSRGraph where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Number of undirected edges `m`. -/
  m : ℕ
  /-- Underlying simple graph on `Fin n`. -/
  graph : SimpleGraph (Fin n)
  /-- Duplicate-free adjacency list for each vertex. -/
  adj : Fin n → List (Fin n)
  /-- Each adjacency list has no duplicate entries. -/
  adj_nodup : ∀ u : Fin n, (adj u).Nodup
  /-- Adjacency-list membership matches `graph.Adj`. -/
  mem_adj_iff : ∀ u v : Fin n, v ∈ adj u ↔ graph.Adj u v
  /-- Sum of adjacency-list lengths equals `2m`. -/
  sum_adj_length : (∑ u : Fin n, (adj u).length) = 2 * m

namespace CSRGraph

/-- CSR prefix offset `off i = ∑_{u < i} deg(u)` (`0 ≤ i ≤ n`). -/
def off (g : CSRGraph) (i : ℕ) : ℕ :=
  ∑ u ∈ (Finset.univ : Finset (Fin g.n)).filter (fun u ↦ u.val < i), (g.adj u).length

/-- Flat CSR arc array concatenating all adjacency lists (`length = 2m`). -/
def arcs (g : CSRGraph) : List ℕ :=
  (List.finRange g.n).flatMap fun u ↦ (g.adj u).map Fin.val

/-- Flat Word-RAM input encoding `[n, m, off 0, ..., off n, arcs[0], ..., arcs[2m - 1]]`. -/
def encode (g : CSRGraph) : List ℕ :=
  [g.n, g.m] ++ (List.range (g.n + 1)).map g.off ++ g.arcs

/-- First memory address strictly after the length-prefixed input `Data.init g.encode`
(`1 + g.encode.length = 4 + g.n + 2 * g.m`). -/
@[expose] def inputEnd (g : CSRGraph) : ℕ :=
  4 + g.n + 2 * g.m

/-- Total memory address frontier `inputEnd + 2 * n + 3` (`2n + 3` auxiliary words: 3-word output
header `[2, α, γ]`, `n`-word visit-stamp array, `n`-word BFS queue). -/
@[expose] def spaceBound (g : CSRGraph) : ℕ :=
  g.inputEnd + 2 * g.n + 3

/-- Word-width admissibility: `w` bits suffice to hold every address and intermediate arithmetic
value (`≤ spaceBound = 7 + 3n + 2m`, i.e., `w = O(log(n + m))`). -/
@[expose] def FitsWidth (g : CSRGraph) (w : ℕ) : Prop :=
  Fits w g.spaceBound

/-- Memory predicate stating that `off[0..n]` resides at `offBase` and `arcs[0..2m-1]` resides
at `arcBase`. -/
structure HasCSRMem (g : CSRGraph) (offBase arcBase : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Offset entries `mem[offBase + i] = g.off i` for `0 ≤ i ≤ n`. -/
  off_eq : ∀ i ≤ g.n, mem (offBase + i) = g.off i
  /-- Arc entries `mem[arcBase + e] = g.arcs[e]` for `0 ≤ e < 2m`. -/
  arc_eq : ∀ e (he : e < g.arcs.length), mem (arcBase + e) = g.arcs[e]'he

theorem layout_bounds (g : CSRGraph) :
    g.inputEnd = 4 + g.n + 2 * g.m ∧ g.spaceBound = g.inputEnd + 2 * g.n + 3 :=
  ⟨rfl, rfl⟩

theorem off_zero (g : CSRGraph) : g.off 0 = 0 := by
  simp [off]

theorem off_succ (g : CSRGraph) (u : Fin g.n) :
    g.off (u.val + 1) = g.off u.val + (g.adj u).length := by
  unfold off
  have hsub : (Finset.univ : Finset (Fin g.n)).filter (fun w ↦ w.val < u.val + 1) =
      insert u ((Finset.univ : Finset (Fin g.n)).filter (fun w ↦ w.val < u.val)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | hlt) <;> omega
  have hnotmem : u ∉ (Finset.univ : Finset (Fin g.n)).filter (fun w ↦ w.val < u.val) := by
    simp
  rw [hsub, Finset.sum_insert hnotmem, Nat.add_comm]

theorem off_n (g : CSRGraph) : g.off g.n = 2 * g.m := by
  unfold off
  have hfilt : (Finset.univ : Finset (Fin g.n)).filter (fun u ↦ u.val < g.n) = Finset.univ := by
    ext u; simp
  rw [hfilt, g.sum_adj_length]

theorem off_mono (g : CSRGraph) {i j : ℕ} (hij : i ≤ j) : g.off i ≤ g.off j := by
  unfold off
  exact Finset.sum_le_sum_of_subset fun u hu ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    omega

theorem off_le (g : CSRGraph) (i : ℕ) : g.off i ≤ 2 * g.m := by
  unfold off
  calc ∑ u ∈ (Finset.univ : Finset (Fin g.n)).filter (fun u ↦ u.val < i), (g.adj u).length
      ≤ ∑ u : Fin g.n, (g.adj u).length := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 2 * g.m := g.sum_adj_length

theorem adj_length_le_n (g : CSRGraph) (u : Fin g.n) : (g.adj u).length ≤ g.n := by
  have h1 := List.toFinset_card_of_nodup (g.adj_nodup u)
  have h2 := Finset.card_le_univ (g.adj u).toFinset
  rw [Fintype.card_fin] at h2
  omega

theorem two_mul_m_le_n_sq (g : CSRGraph) : 2 * g.m ≤ g.n * g.n := by
  calc 2 * g.m
      = ∑ u : Fin g.n, (g.adj u).length := g.sum_adj_length.symm
    _ ≤ ∑ _u : Fin g.n, g.n := Finset.sum_le_sum fun u _ ↦ g.adj_length_le_n u
    _ = g.n * g.n := by simp

private lemma length_flatMap_take (g : CSRGraph) (k : ℕ) (hk : k ≤ g.n) :
    (((List.finRange g.n).take k).flatMap fun u ↦ (g.adj u).map Fin.val).length = g.off k := by
  induction k with
  | zero => simp [off_zero]
  | succ k ih =>
    have hk' : k < g.n := by omega
    rw [List.take_succ_eq_append_getElem (by simp; omega)]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, List.length_map, List.getElem_finRange]
    rw [ih (by omega)]
    exact (g.off_succ ⟨k, hk'⟩).symm

theorem arcs_length (g : CSRGraph) : g.arcs.length = 2 * g.m := by
  have h := length_flatMap_take g g.n le_rfl
  rw [List.take_of_length_le (by simp), g.off_n] at h
  exact h

theorem arcs_getElem_eq (g : CSRGraph) (u : Fin g.n) (t : ℕ) (ht : t < (g.adj u).length) :
    g.arcs[g.off u.val + t]'(by
      rw [g.arcs_length]
      have h1 := g.off_succ u
      have h2 := g.off_le (u.val + 1)
      omega) = ((g.adj u)[t]'ht).val := by
  have hsplit : List.finRange g.n =
      (List.finRange g.n).take u.val ++ [u] ++ (List.finRange g.n).drop (u.val + 1) := by
    have h1 := (List.take_append_drop u.val (List.finRange g.n)).symm
    have h2 : (List.finRange g.n).drop u.val =
        u :: (List.finRange g.n).drop (u.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [u.isLt])]
      simp
    rw [h2] at h1
    simpa [List.append_assoc] using h1
  set f : Fin g.n → List ℕ := fun w ↦ (g.adj w).map Fin.val
  have harcs : g.arcs =
      ((List.finRange g.n).take u.val).flatMap f ++ f u ++
        ((List.finRange g.n).drop (u.val + 1)).flatMap f := by
    unfold arcs
    conv_lhs => rw [hsplit]
    simp [f, List.flatMap_append]
  have hpref : (((List.finRange g.n).take u.val).flatMap f).length = g.off u.val :=
    length_flatMap_take g u.val (Nat.le_of_lt u.isLt)
  have hmid : (f u).length = (g.adj u).length := by simp [f]
  have hlt1 : g.off u.val + t <
      (((List.finRange g.n).take u.val).flatMap f ++ f u).length := by
    rw [List.length_append, hpref, hmid]; omega
  simp only [harcs, List.getElem_append_left hlt1]
  have hge : (((List.finRange g.n).take u.val).flatMap f).length ≤ g.off u.val + t := by omega
  rw [List.getElem_append_right hge]
  simp [f, hpref]

theorem encode_length (g : CSRGraph) : g.encode.length = 3 + g.n + 2 * g.m := by
  simp [encode, arcs_length]
  omega

theorem fitsWidth_inputFits {g : CSRGraph} {w : ℕ} (hw : g.FitsWidth w) :
    InputFits w g.encode := by
  refine ⟨hw.of_le (by rw [encode_length]; unfold spaceBound inputEnd; omega), fun v hv ↦ ?_⟩
  simp only [encode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hv
  rcases hv with ((rfl | rfl) | ⟨i, _, rfl⟩) | hv
  · exact hw.of_le (by unfold spaceBound inputEnd; omega)
  · exact hw.of_le (by unfold spaceBound inputEnd; omega)
  · exact hw.of_le (by have := g.off_le i; unfold spaceBound inputEnd; omega)
  · simp only [arcs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hv
    rcases hv with ⟨_, x, _, rfl⟩
    exact hw.of_le (by have := x.isLt; unfold spaceBound inputEnd; omega)

theorem hasCSRMem_init {r : ℕ} (g : CSRGraph) :
    g.HasCSRMem 3 (4 + g.n) (Data.init g.encode : Data r).mem := by
  refine ⟨fun i hi ↦ ?_, fun e he ↦ ?_⟩
  · have hidx : 3 + i = (2 + i) + 1 := by omega
    rw [hidx, Data.init_mem_succ, encode, List.getD_eq_getElem?_getD]
    have hlt : 2 + i < ([g.n, g.m] ++ (List.range (g.n + 1)).map g.off).length := by
      simp; omega
    rw [List.getElem?_append_left hlt]
    have hge : ([g.n, g.m] : List ℕ).length ≤ 2 + i := by simp
    rw [List.getElem?_append_right hge]
    simp [show 2 + i - 2 = i by omega, show i < g.n + 1 by omega]
  · have hidx : 4 + g.n + e = (3 + g.n + e) + 1 := by omega
    rw [hidx, Data.init_mem_succ, encode, List.getD_eq_getElem?_getD]
    have hlen : ([g.n, g.m] ++ (List.range (g.n + 1)).map g.off).length = 3 + g.n := by
      simp; omega
    rw [List.getElem?_append_right (by omega), hlen]
    simp [he]

theorem init_mem_n {r : ℕ} (g : CSRGraph) :
    (Data.init g.encode : Data r).mem 1 = g.n := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, Data.init_mem_succ, encode]
  simp

theorem init_mem_m {r : ℕ} (g : CSRGraph) :
    (Data.init g.encode : Data r).mem 2 = g.m := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Data.init_mem_succ, encode]
  simp

theorem eq_zero_of_m_zero {g : CSRGraph} (hm : g.m = 0) :
    alphaBound g.graph = 0 ∧ gammaBound g.graph = 0 := by
  have hno_adj : ∀ u v : Fin g.n, ¬ g.graph.Adj u v := by
    intro u v huv
    have hmem : v ∈ g.adj u := (g.mem_adj_iff u v).mpr huv
    have hpos : 0 < (g.adj u).length := List.length_pos_of_mem hmem
    have hle : (g.adj u).length ≤ ∑ w : Fin g.n, (g.adj w).length :=
      Finset.single_le_sum (f := fun w ↦ (g.adj w).length) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ u)
    rw [g.sum_adj_length, hm] at hle
    omega
  have hecc : ∀ v : Fin g.n, eccentricity g.graph v = 0 := by
    intro v
    apply Nat.eq_zero_of_le_zero
    rw [eccentricity_le_iff]
    intro u
    by_cases hreach : g.graph.Reachable v u
    · rcases hreach with ⟨p⟩
      cases p with
      | nil => simp
      | cons hadj _ => exact False.elim (hno_adj _ _ hadj)
    · rw [SimpleGraph.dist_eq_zero_of_not_reachable hreach]
  have ha : alphaBound g.graph = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [alphaBound_le_iff]
    intro v
    rw [alphaVertex_le_iff]
    intro k hk1 hke
    rw [hecc v] at hke
    omega
  have hg : gammaBound g.graph = 0 := by
    by_cases hn : g.n = 0
    · have : IsEmpty (Fin g.n) := by rw [hn]; infer_instance
      exact gammaBound_eq_zero_of_isEmpty g.graph
    · have : Nonempty (Fin g.n) := ⟨⟨0, by omega⟩⟩
      apply Nat.eq_zero_of_le_zero
      rw [gammaBound_eq_inf']
      refine (Finset.inf'_le _ (Finset.mem_univ (⟨0, by omega⟩ : Fin g.n))).trans ?_
      rw [gammaVertex_le_iff]
      intro k hk1 hke
      rw [hecc _] at hke
      omega
  exact ⟨ha, hg⟩

theorem pos_n_of_m_pos {g : CSRGraph} (hm : 0 < g.m) : 0 < g.n := by
  by_contra h
  have hn : g.n = 0 := by omega
  have hsum := g.sum_adj_length
  have hempty : IsEmpty (Fin g.n) := by rw [hn]; infer_instance
  have hzero : (∑ u : Fin g.n, (g.adj u).length) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ isEmptyElim u
  omega

/-! ### Shortest-Path Splitting and Closed BFS Balls -/

private lemma walk_split_at {V : Type*} {G : SimpleGraph V} {v u : V}
    (p : G.Walk v u) {k : ℕ} (hk : k ≤ p.length) :
    ∃ (w : V) (p₁ : G.Walk v w) (p₂ : G.Walk w u), p₁.length = k ∧ p₂.length = p.length - k := by
  induction p generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    exact ⟨_, .nil, .nil, rfl, rfl⟩
  | @cons a b c hadj p' ih =>
    cases k with
    | zero =>
      exact ⟨a, .nil, .cons hadj p', rfl, by simp⟩
    | succ k' =>
      simp only [SimpleGraph.Walk.length_cons] at hk
      obtain ⟨w, p₁', p₂', h1, h2⟩ := ih (k := k') (by omega)
      exact ⟨w, .cons hadj p₁', p₂', by simp [h1], by simp [h2]⟩

private lemma dist_le_add_dist {V : Type*} {G : SimpleGraph V} {v w u : V}
    (h1 : G.Reachable v w) (h2 : G.Reachable w u) :
    G.dist v u ≤ G.dist v w + G.dist w u := by
  obtain ⟨p₁, hp₁⟩ := h1.exists_walk_length_eq_dist
  obtain ⟨p₂, hp₂⟩ := h2.exists_walk_length_eq_dist
  have hle := SimpleGraph.dist_le (p₁.append p₂)
  rw [SimpleGraph.Walk.length_append, hp₁, hp₂] at hle
  exact hle

private lemma dist_add_one_of_adj {V : Type*} {G : SimpleGraph V} {v x u : V}
    (hr : G.Reachable v x) (hadj : G.Adj x u) :
    G.dist v u ≤ G.dist v x + 1 := by
  have htri := dist_le_add_dist hr hadj.reachable
  have h1 : G.dist x u ≤ 1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj .nil)
  omega

/-- Every vertex `v` achieves its eccentricity at some vertex `u₀` (which is reachable whenever
`0 < eccentricity G v`). -/
theorem exists_dist_eq_eccentricity (g : CSRGraph) (v : Fin g.n) :
    ∃ u₀ : Fin g.n, g.graph.dist v u₀ = eccentricity g.graph v := by
  by_contra h
  push Not at h
  cases he : eccentricity g.graph v with
  | zero => exact h v (by simp [he])
  | succ e =>
    have hle : eccentricity g.graph v ≤ e := by
      rw [eccentricity_le_iff]
      intro u
      have h1 := dist_le_eccentricity g.graph v u
      have h2 := h u
      omega
    omega

/-- For any `d ≤ eccentricity g.graph v`, there exists a reachable vertex at exact distance `d`. -/
theorem exists_reachable_dist_eq (g : CSRGraph) (v : Fin g.n) {d : ℕ}
    (hd : d ≤ eccentricity g.graph v) :
    ∃ w : Fin g.n, g.graph.Reachable v w ∧ g.graph.dist v w = d := by
  by_cases hd0 : d = 0
  · subst hd0
    exact ⟨v, SimpleGraph.Reachable.refl v, by simp⟩
  · obtain ⟨u₀, hu₀⟩ := g.exists_dist_eq_eccentricity v
    have hru₀ : g.graph.Reachable v u₀ := by
      by_contra hnr
      have := SimpleGraph.dist_eq_zero_of_not_reachable hnr
      omega
    obtain ⟨p, hp⟩ := hru₀.exists_walk_length_eq_dist
    obtain ⟨w, p₁, p₂, h1, h2⟩ := walk_split_at p (by omega : d ≤ p.length)
    have hrw : g.graph.Reachable v w := ⟨p₁⟩
    have hdw_le : g.graph.dist v w ≤ d := (SimpleGraph.dist_le p₁).trans (le_of_eq h1)
    have hdwu_le : g.graph.dist w u₀ ≤ p.length - d := (SimpleGraph.dist_le p₂).trans (le_of_eq h2)
    have htri : g.graph.dist v u₀ ≤ g.graph.dist v w + g.graph.dist w u₀ :=
      dist_le_add_dist hrw ⟨p₂⟩
    exact ⟨w, hrw, by omega⟩

/-- Closed BFS distance ball `{u : Reachable v u ∧ dist v u ≤ d}`. -/
noncomputable def bfsBall (g : CSRGraph) (v : Fin g.n) (d : ℕ) : Finset (Fin g.n) := by
  classical
  exact Finset.univ.filter fun u ↦ g.graph.Reachable v u ∧ g.graph.dist v u ≤ d

theorem mem_bfsBall {g : CSRGraph} {v u : Fin g.n} {d : ℕ} :
    u ∈ g.bfsBall v d ↔ g.graph.Reachable v u ∧ g.graph.dist v u ≤ d := by
  classical
  simp [bfsBall]

theorem bfsBall_zero (g : CSRGraph) (v : Fin g.n) : g.bfsBall v 0 = {v} := by
  ext u
  rw [mem_bfsBall, Finset.mem_singleton]
  constructor
  · rintro ⟨hr, hd⟩
    exact (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp
      (Nat.eq_zero_of_le_zero hd)).resolve_right (not_not.mpr hr) |>.symm
  · rintro rfl
    exact ⟨SimpleGraph.Reachable.refl u, by simp⟩

theorem card_bfsBall_eq (g : CSRGraph) (v : Fin g.n) (d : ℕ) :
    (g.bfsBall v d).card = 1 + (kHopNeighborhood g.graph v d).card := by
  have hunion : g.bfsBall v d = insert v (kHopNeighborhood g.graph v d) := by
    ext u
    rw [mem_bfsBall, Finset.mem_insert, mem_kHopNeighborhood_iff_dist]
    constructor
    · rintro ⟨hr, hd⟩
      by_cases huv : u = v
      · exact Or.inl huv
      · refine Or.inr ⟨hr, ?_, hd⟩
        have hne : g.graph.dist v u ≠ 0 := by
          intro h0
          rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with rfl | hnr
          · exact huv rfl
          · exact hnr hr
        omega
    · rintro (rfl | ⟨hr, _, hd⟩)
      · exact ⟨SimpleGraph.Reachable.refl u, by simp⟩
      · exact ⟨hr, hd⟩
  have hnotmem : v ∉ kHopNeighborhood g.graph v d := by
    rw [mem_kHopNeighborhood_iff_dist]
    simp
  rw [hunion, Finset.card_insert_of_notMem hnotmem, Nat.add_comm]

theorem bfsBall_succ_iff (g : CSRGraph) (v u : Fin g.n) (d : ℕ) :
    u ∈ g.bfsBall v (d + 1) ↔
      u ∈ g.bfsBall v d ∨ ∃ x ∈ g.bfsBall v d, g.graph.dist v x = d ∧ g.graph.Adj x u := by
  rw [mem_bfsBall, mem_bfsBall]
  constructor
  · rintro ⟨hr, hd⟩
    rcases Nat.lt_or_eq_of_le hd with hlt | heq
    · exact Or.inl ⟨hr, Nat.lt_succ_iff.mp hlt⟩
    · right
      obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      obtain ⟨x, p₁, p₂, h1, h2⟩ := walk_split_at p (by omega : d ≤ p.length)
      have hp2len : p₂.length = 1 := by omega
      have hxu : g.graph.Adj x u := by
        cases p₂ with
        | nil => simp at hp2len
        | cons hadj p₃ =>
          simp only [SimpleGraph.Walk.length_cons] at hp2len
          cases p₃ with
          | nil => exact hadj
          | cons _ _ => simp at hp2len
      have hrx : g.graph.Reachable v x := ⟨p₁⟩
      have hdx_le : g.graph.dist v x ≤ d := (SimpleGraph.dist_le p₁).trans (le_of_eq h1)
      have hdx_ge : d ≤ g.graph.dist v x := by
        have htri := dist_add_one_of_adj hrx hxu
        omega
      exact ⟨x, mem_bfsBall.mpr ⟨hrx, hdx_le⟩, le_antisymm hdx_le hdx_ge, hxu⟩
  · rintro (⟨hr, hd⟩ | ⟨x, hx, hdx, hadj⟩)
    · exact ⟨hr, Nat.le_succ_of_le hd⟩
    · rw [mem_bfsBall] at hx
      exact ⟨hx.1.trans hadj.reachable, (dist_add_one_of_adj hx.1 hadj).trans (by omega)⟩

theorem card_bfsBall_strictMono (g : CSRGraph) (v : Fin g.n) {d : ℕ}
    (hd : d < eccentricity g.graph v) :
    (g.bfsBall v d).card < (g.bfsBall v (d + 1)).card := by
  have hsub : g.bfsBall v d ⊆ g.bfsBall v (d + 1) := by
    intro u hu
    rw [mem_bfsBall] at hu ⊢
    exact ⟨hu.1, Nat.le_succ_of_le hu.2⟩
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩)
  obtain ⟨w, hrw, hdw⟩ := g.exists_reachable_dist_eq v (by omega : d + 1 ≤ eccentricity g.graph v)
  have hw_in : w ∈ g.bfsBall v (d + 1) := mem_bfsBall.mpr ⟨hrw, le_of_eq hdw⟩
  rw [← heq, mem_bfsBall] at hw_in
  omega

theorem bfsBall_succ_eq_of_ge (g : CSRGraph) (v : Fin g.n) {d : ℕ}
    (hd : eccentricity g.graph v ≤ d) :
    g.bfsBall v (d + 1) = g.bfsBall v d := by
  ext u
  rw [mem_bfsBall, mem_bfsBall]
  constructor
  · rintro ⟨hr, _⟩
    exact ⟨hr, (dist_le_eccentricity g.graph v u).trans hd⟩
  · rintro ⟨hr, hdu⟩
    exact ⟨hr, Nat.le_succ_of_le hdu⟩

theorem card_bfsBall_le_two_mul_m_add_one (g : CSRGraph) (v : Fin g.n) (d : ℕ) :
    (g.bfsBall v d).card ≤ 2 * g.m + 1 := by
  have hv : v ∈ g.bfsBall v d := mem_bfsBall.mpr ⟨SimpleGraph.Reachable.refl v, by simp⟩
  have herase : ((g.bfsBall v d).erase v).card + 1 = (g.bfsBall v d).card :=
    Finset.card_erase_add_one hv
  have hdeg : ∀ u ∈ (g.bfsBall v d).erase v, 1 ≤ (g.adj u).length := by
    intro u hu
    have huv : u ≠ v := (Finset.mem_erase.mp hu).1
    have hr : g.graph.Reachable v u := (mem_bfsBall.mp (Finset.mem_erase.mp hu).2).1
    rcases hr.symm with ⟨p⟩
    cases p with
    | nil => exact absurd rfl huv
    | cons hadj _ => exact List.length_pos_of_mem ((g.mem_adj_iff u _).mpr hadj)
  have hsum : ((g.bfsBall v d).erase v).card ≤ 2 * g.m := by
    calc ((g.bfsBall v d).erase v).card
        = ∑ _u ∈ (g.bfsBall v d).erase v, 1 := by simp
      _ ≤ ∑ u ∈ (g.bfsBall v d).erase v, (g.adj u).length := Finset.sum_le_sum hdeg
      _ ≤ ∑ u : Fin g.n, (g.adj u).length := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = 2 * g.m := g.sum_adj_length
  omega

theorem card_bfsBall_ge_succ (g : CSRGraph) (v : Fin g.n) {d : ℕ}
    (hd : d ≤ eccentricity g.graph v) :
    d + 1 ≤ (g.bfsBall v d).card := by
  induction d with
  | zero => rw [bfsBall_zero]; simp
  | succ d ih =>
    have hlt := card_bfsBall_strictMono g v (d := d) (by omega)
    have hprev := ih (by omega)
    omega

theorem eccentricity_le_two_mul_m (g : CSRGraph) (v : Fin g.n) :
    eccentricity g.graph v ≤ 2 * g.m := by
  have h1 := g.card_bfsBall_ge_succ v le_rfl
  have h2 := g.card_bfsBall_le_two_mul_m_add_one v (eccentricity g.graph v)
  omega

theorem eccentricity_lt_n (g : CSRGraph) (v : Fin g.n) :
    eccentricity g.graph v < g.n := by
  have h1 := g.card_bfsBall_ge_succ v le_rfl
  have h2 : (g.bfsBall v (eccentricity g.graph v)).card ≤ g.n :=
    (Finset.card_le_univ _).trans (by simp)
  omega

end CSRGraph

/-! ### Shared `Fin 32` Word-RAM Register Aliases -/

namespace AGReg

/-- Constant register holding `0`. -/
abbrev rZero : Fin 32 := ⟨0, by decide⟩
/-- Constant register holding `1`. -/
abbrev rOne : Fin 32 := ⟨1, by decide⟩
/-- Constant register holding `2`. -/
abbrev rTwo : Fin 32 := ⟨2, by decide⟩
/-- Constant register holding `3`. -/
abbrev rThree : Fin 32 := ⟨3, by decide⟩
/-- Constant register holding `4`. -/
abbrev rFour : Fin 32 := ⟨4, by decide⟩
/-- Register holding the vertex count `n`. -/
abbrev rN : Fin 32 := ⟨5, by decide⟩
/-- Register holding the undirected edge count `m`. -/
abbrev rM : Fin 32 := ⟨6, by decide⟩
/-- Register holding the base address of the CSR offset array. -/
abbrev rOffBase : Fin 32 := ⟨7, by decide⟩
/-- Register holding the base address of the CSR arc array. -/
abbrev rArcBase : Fin 32 := ⟨8, by decide⟩
/-- Register holding the base address of the output buffer. -/
abbrev rOutBase : Fin 32 := ⟨9, by decide⟩
/-- Register holding the base address of the BFS `vis` / DFS `L` array. -/
abbrev rVisBase : Fin 32 := ⟨10, by decide⟩
/-- Register holding the base address of the BFS queue / DFS `used` array. -/
abbrev rQBase : Fin 32 := ⟨11, by decide⟩
/-- Register holding the lower bound `α(G)` (and DFS active flag in Phase 2). -/
abbrev rAlpha : Fin 32 := ⟨12, by decide⟩
/-- Register holding the lower bound `γ(G)` (and DFS found flag in Phase 2). -/
abbrev rGamma : Fin 32 := ⟨13, by decide⟩
/-- Working register for the current source vertex `v` or loop index. -/
abbrev rV : Fin 32 := ⟨14, by decide⟩
/-- Working register for the current BFS visit stamp or binary-search bound. -/
abbrev rStamp : Fin 32 := ⟨15, by decide⟩
/-- Working register for the BFS queue head or binary-search lower bound. -/
abbrev rHead : Fin 32 := ⟨16, by decide⟩
/-- Working register for the BFS queue tail or binary-search upper bound. -/
abbrev rTail : Fin 32 := ⟨17, by decide⟩
/-- Working register for the BFS layer boundary or binary-search midpoint. -/
abbrev rLvlEnd : Fin 32 := ⟨18, by decide⟩
/-- Working register for the current BFS depth or DFS recursion depth. -/
abbrev rDepth : Fin 32 := ⟨19, by decide⟩
/-- Working register for per-vertex `α_G(v)` or counting-sort base address. -/
abbrev rAlphaV : Fin 32 := ⟨20, by decide⟩
/-- Working register for per-vertex `γ_G(v)` or `blockedArr` base address. -/
abbrev rGammaV : Fin 32 := ⟨21, by decide⟩
/-- Working register for the current CSR arc cursor `e`. -/
abbrev rE : Fin 32 := ⟨22, by decide⟩
/-- Working register for the end offset of the current vertex's CSR adjacency slice. -/
abbrev rEEnd : Fin 32 := ⟨23, by decide⟩
/-- Working register for computed memory addresses. -/
abbrev rAddr : Fin 32 := ⟨24, by decide⟩
/-- Working register for a vertex index `u`. -/
abbrev rU : Fin 32 := ⟨25, by decide⟩
/-- Working register for a neighbor vertex or intermediate value `w`. -/
abbrev rW : Fin 32 := ⟨26, by decide⟩
/-- Scratch working register. -/
abbrev rTmp : Fin 32 := ⟨27, by decide⟩
/-- Register holding the target bandwidth threshold `k`. -/
abbrev rK : Fin 32 := ⟨28, by decide⟩
/-- Register holding the partial-layout domain size `d = n - k - 1`. -/
abbrev rD : Fin 32 := ⟨29, by decide⟩
/-- Auxiliary base-address register (DFS `nextBase`). -/
abbrev rAuxA : Fin 32 := ⟨30, by decide⟩
/-- Auxiliary base-address register (`bMapBase`). -/
abbrev rAuxB : Fin 32 := ⟨31, by decide⟩

end AGReg

/-! ### Non-Degenerate CSR Witness on `pathGraph 5` -/

/-- Concrete non-degenerate CSR representation of `pathGraph 5` (`n = 5`, `m = 4`), witnessing
that `CSRGraph` and `FitsWidth` are jointly inhabited on intended-domain graphs. -/
@[expose] def pathGraphFiveCSR : CSRGraph where
  n := 5
  m := 4
  graph := SimpleGraph.pathGraph 5
  adj
    | ⟨0, _⟩ => [⟨1, by decide⟩]
    | ⟨1, _⟩ => [⟨0, by decide⟩, ⟨2, by decide⟩]
    | ⟨2, _⟩ => [⟨1, by decide⟩, ⟨3, by decide⟩]
    | ⟨3, _⟩ => [⟨2, by decide⟩, ⟨4, by decide⟩]
    | ⟨4, _⟩ => [⟨3, by decide⟩]
  adj_nodup := by decide
  mem_adj_iff := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [SimpleGraph.pathGraph_adj]
  sum_adj_length := by decide

/-! ### Concise Frontier-Bounded Single-Instruction Helpers -/

theorem execBounded_const {r w L : ℕ} {d : Fin r} {x : Data r} {v : ℕ} (hfit : Fits w v) :
    ExecBounded (B := .standard) w L (.op (.const d v)) x (x.set d v) 1 :=
  ExecBounded.const hfit

theorem execBounded_copy {r w L : ℕ} {d s : Fin r} {x : Data r} {v : ℕ} (hs : x.regs s = v) :
    ExecBounded (B := .standard) w L (.op (.copy d s)) x (x.set d v) 1 :=
  hs ▸ ExecBounded.copy

theorem execBounded_add {r w L : ℕ} {d i j : Fin r} {x : Data r} {vi vj : ℕ}
    (hi : x.regs i = vi) (hj : x.regs j = vj) (hfit : Fits w (vi + vj)) :
    ExecBounded (B := .standard) w L (.op (.bin .add d i j)) x (x.set d (vi + vj)) 1 := by
  simpa [BinOp.eval, hi, hj] using
    ExecBounded.bin (w := w) (L := L) (f := .add) (d := d) (i := i) (j := j) (x := x)
      (by simpa [BinOp.eval, hi, hj] using hfit)

theorem execBounded_sub {r w L : ℕ} {d i j : Fin r} {x : Data r} {vi vj : ℕ}
    (hi : x.regs i = vi) (hj : x.regs j = vj) (hfit : Fits w (vi - vj)) :
    ExecBounded (B := .standard) w L (.op (.bin .sub d i j)) x (x.set d (vi - vj)) 1 := by
  simpa [BinOp.eval, hi, hj] using
    ExecBounded.bin (w := w) (L := L) (f := .sub) (d := d) (i := i) (j := j) (x := x)
      (by simpa [BinOp.eval, hi, hj] using hfit)

theorem execBounded_div {r w L : ℕ} {d i j : Fin r} {x : Data r} {vi vj : ℕ}
    (hi : x.regs i = vi) (hj : x.regs j = vj) (hfit : Fits w (vi / vj)) :
    ExecBounded (B := .standard) w L (.op (.bin .div d i j)) x (x.set d (vi / vj)) 1 := by
  simpa [BinOp.eval, hi, hj] using
    ExecBounded.bin (w := w) (L := L) (f := .div) (d := d) (i := i) (j := j) (x := x)
      (by simpa [BinOp.eval, hi, hj] using hfit)

theorem execBounded_load {r w L : ℕ} {d a : Fin r} {x : Data r} {addr val : ℕ}
    (ha : x.regs a = addr) (hmem : x.mem addr = val) (hL : addr < L) :
    ExecBounded (B := .standard) w L (.op (.load d a)) x (x.set d val) 1 := by
  simpa [ha, hmem] using
    ExecBounded.load (B := .standard) (w := w) (L := L) (d := d) (a := a) (x := x) (ha ▸ hL)

theorem execBounded_store {r w L : ℕ} {a s : Fin r} {x : Data r} {addr val : ℕ}
    (ha : x.regs a = addr) (hs : x.regs s = val) (hL : addr < L) :
    ExecBounded (B := .standard) w L (.op (.store a s)) x (x.write addr val) 1 := by
  simpa [ha, hs] using
    ExecBounded.store (B := .standard) (w := w) (L := L) (a := a) (s := s) (x := x) (ha ▸ hL)

/-! ### Queue Neighbor-Deduplication Helpers -/

/-- Appends each vertex in `nbs` not already in `q` to the end of `q`. -/
@[expose] def appendNewNeighbors {n : ℕ} (q : List (Fin n)) (nbs : List (Fin n)) : List (Fin n) :=
  nbs.foldl (fun acc w ↦ if w ∈ acc then acc else acc ++ [w]) q

@[simp]
theorem appendNewNeighbors_nil {n : ℕ} (q : List (Fin n)) :
    appendNewNeighbors q [] = q := by rfl

theorem appendNewNeighbors_prefix {n : ℕ} (q nbs : List (Fin n)) :
    q <+: appendNewNeighbors q nbs := by
  induction nbs generalizing q with
  | nil => exact List.prefix_rfl
  | cons w ws ih =>
    simp only [appendNewNeighbors, List.foldl_cons]
    split_ifs
    · exact ih q
    · exact (List.prefix_append q [w]).trans (ih (q ++ [w]))

theorem mem_appendNewNeighbors_iff {n : ℕ} (q nbs : List (Fin n)) (w : Fin n) :
    w ∈ appendNewNeighbors q nbs ↔ w ∈ q ∨ w ∈ nbs := by
  induction nbs generalizing q with
  | nil => simp [appendNewNeighbors]
  | cons a ws ih =>
    have hstep : appendNewNeighbors q (a :: ws) =
        appendNewNeighbors (if a ∈ q then q else q ++ [a]) ws := rfl
    rw [hstep, ih, List.mem_cons]
    split_ifs with h
    · constructor
      · rintro (hq | hws)
        · exact Or.inl hq
        · exact Or.inr (Or.inr hws)
      · rintro (hq | rfl | hws)
        · exact Or.inl hq
        · exact Or.inl h
        · exact Or.inr hws
    · simp only [List.mem_append, List.mem_singleton]; tauto

end Papers.arxiv_2602_01755
