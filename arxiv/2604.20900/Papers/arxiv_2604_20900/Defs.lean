/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman R. Goswami, "On Weighted
   Star--Convex Graphs", arXiv:2604.20900 (v1), https://arxiv.org/abs/2604.20900v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.Starlike
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# Core Definitions for Weighted Star-Convex Graphs

Foundational definitions and walk-monotonicity API for Angshuman R. Goswami,
*On Weighted Star--Convex Graphs* (`arXiv:2604.20900v1`), built on canonical
`Mathlib.Combinatorics.SimpleGraph` and `PaperLib.Combinatorics.DistanceSpectrum.Starlike`
carriers.

## Main declarations

- `IsWeightedNondecreasing`, `IsWeightedNonincreasing`, `IsWeightedMonotoneWalk`:
  monotonicity of vertex weights along a walk in a simple graph, with reversal, homomorphism
  mapping, loop-erasure (`bypass`), prefix/suffix slicing (`takeUntil`/`dropUntil`),
  prefix-replacement, and endpoint-value bound lemmas.
- `core`: the core $C(G)$ of a weighted simple graph, consisting of vertices possessing a
  weighted-monotone path to every leaf vertex in $V_\ell(G)$.
- `IsStarConvex`: star-convexity of a weighted simple graph ($V_\ell(G)$ and $C(G)$ both
  non-empty).
- `IsConvexSeq`, `IsFiniteConvexSeq`: infinite and finite real convex sequences and their
  equivalences with the second-difference inequality $2 u_{i+1} \le u_i + u_{i+2}$.
- `regularSpider`: the regular (balanced) spider graph with $2n$ legs of uniform length $\ell$,
  specialized from `SimpleGraph.spiderGraph`.

## Source correspondence

`Star_Convex_Graph.tex` (`arXiv:2604.20900v1`):
- Abstract & Introduction (lines 110–145): `IsWeightedNondecreasing`, `IsWeightedNonincreasing`,
  `IsWeightedMonotoneWalk`, `core`, `IsStarConvex`, `IsConvexSeq`, `IsFiniteConvexSeq`, and
  `regularSpider`.

## Formalization Notes

None in the definitions (see `README.md#formalization-notes` for Proposition 2.3).
-/

@[expose] public section

namespace Papers.arxiv_2604_20900

open SimpleGraph

section WeightedWalks

variable {V W α : Type*} [LinearOrder α] {G : SimpleGraph V} {H : SimpleGraph W}

/-- A walk `p` in `G` is **weighted non-decreasing** with respect to `w : V → α` if the weights
along `p.support` are pairwise non-decreasing. -/
def IsWeightedNondecreasing (w : V → α) {u v : V} (p : G.Walk u v) : Prop :=
  List.Pairwise (· ≤ ·) (p.support.map w)

lemma isWeightedNondecreasing_def (w : V → α) {u v : V} (p : G.Walk u v) :
    IsWeightedNondecreasing w p = List.Pairwise (· ≤ ·) (p.support.map w) := rfl

@[simp] lemma isWeightedNondecreasing_iff (w : V → α) {u v : V} (p : G.Walk u v) :
    IsWeightedNondecreasing w p ↔ List.Pairwise (· ≤ ·) (p.support.map w) := Iff.rfl

lemma isWeightedNondecreasing_nil (w : V → α) (u : V) :
    IsWeightedNondecreasing w (Walk.nil : G.Walk u u) := by
  simp [IsWeightedNondecreasing]

lemma isWeightedNondecreasing_cons_iff {w : V → α} {u v z : V} (h : G.Adj u v)
    (p : G.Walk v z) :
    IsWeightedNondecreasing w (Walk.cons h p) ↔
      w u ≤ w v ∧ IsWeightedNondecreasing w p := by
  simp only [isWeightedNondecreasing_iff, Walk.support_cons, List.map_cons, List.pairwise_cons]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 (w v) (List.mem_map_of_mem p.start_mem_support), h2⟩,
    fun ⟨huv, hp⟩ ↦ ⟨fun y hy ↦ ?_, hp⟩⟩
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  cases hsupp : p.support with
  | nil => simp [hsupp] at hx
  | cons hd tl =>
    have hhd : hd = v := by
      have := Walk.head_support p
      simp only [hsupp, List.head_cons] at this
      exact this
    subst hhd
    rw [hsupp, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact huv
    · rw [hsupp, List.map_cons, List.pairwise_cons] at hp
      exact huv.trans (hp.1 (w x) (List.mem_map_of_mem hx))

/-- A walk `p` in `G` is **weighted non-increasing** with respect to `w : V → α` if the weights
along `p.support` are pairwise non-increasing. -/
def IsWeightedNonincreasing (w : V → α) {u v : V} (p : G.Walk u v) : Prop :=
  List.Pairwise (· ≥ ·) (p.support.map w)

lemma isWeightedNonincreasing_def (w : V → α) {u v : V} (p : G.Walk u v) :
    IsWeightedNonincreasing w p = List.Pairwise (· ≥ ·) (p.support.map w) := rfl

@[simp] lemma isWeightedNonincreasing_iff (w : V → α) {u v : V} (p : G.Walk u v) :
    IsWeightedNonincreasing w p ↔ List.Pairwise (· ≥ ·) (p.support.map w) := Iff.rfl

lemma isWeightedNonincreasing_nil (w : V → α) (u : V) :
    IsWeightedNonincreasing w (Walk.nil : G.Walk u u) := by
  simp [IsWeightedNonincreasing]

lemma isWeightedNonincreasing_cons_iff {w : V → α} {u v z : V} (h : G.Adj u v)
    (p : G.Walk v z) :
    IsWeightedNonincreasing w (Walk.cons h p) ↔
      w v ≤ w u ∧ IsWeightedNonincreasing w p := by
  simp only [isWeightedNonincreasing_iff, Walk.support_cons, List.map_cons, List.pairwise_cons,
    ge_iff_le]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 (w v) (List.mem_map_of_mem p.start_mem_support), h2⟩,
    fun ⟨huv, hp⟩ ↦ ⟨fun y hy ↦ ?_, hp⟩⟩
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  cases hsupp : p.support with
  | nil => simp [hsupp] at hx
  | cons hd tl =>
    have hhd : hd = v := by
      have := Walk.head_support p
      simp only [hsupp, List.head_cons] at this
      exact this
    subst hhd
    rw [hsupp, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact huv
    · rw [hsupp, List.map_cons, List.pairwise_cons] at hp
      exact (hp.1 (w x) (List.mem_map_of_mem hx)).trans huv

/-- A walk `p` in `G` is **weighted-monotone** with respect to `w` if the weights along its
support are either non-decreasing or non-increasing. -/
def IsWeightedMonotoneWalk (w : V → α) {u v : V} (p : G.Walk u v) : Prop :=
  IsWeightedNondecreasing w p ∨ IsWeightedNonincreasing w p

lemma isWeightedMonotoneWalk_def (w : V → α) {u v : V} (p : G.Walk u v) :
    IsWeightedMonotoneWalk w p =
      (IsWeightedNondecreasing w p ∨ IsWeightedNonincreasing w p) := rfl

@[simp] lemma isWeightedMonotoneWalk_iff (w : V → α) {u v : V} (p : G.Walk u v) :
    IsWeightedMonotoneWalk w p ↔
      IsWeightedNondecreasing w p ∨ IsWeightedNonincreasing w p := Iff.rfl

lemma isWeightedMonotoneWalk_nil (w : V → α) (u : V) :
    IsWeightedMonotoneWalk w (Walk.nil : G.Walk u u) :=
  Or.inl (isWeightedNondecreasing_nil w u)

lemma isWeightedNondecreasing_reverse_iff {w : V → α} {u v : V} (p : G.Walk u v) :
    IsWeightedNondecreasing w p.reverse ↔ IsWeightedNonincreasing w p := by
  simp only [isWeightedNondecreasing_iff, isWeightedNonincreasing_iff, Walk.support_reverse,
    List.map_reverse, List.pairwise_reverse, ge_iff_le]

lemma isWeightedNonincreasing_reverse_iff {w : V → α} {u v : V} (p : G.Walk u v) :
    IsWeightedNonincreasing w p.reverse ↔ IsWeightedNondecreasing w p := by
  simpa using (isWeightedNondecreasing_reverse_iff (w := w) p.reverse).symm

lemma isWeightedMonotoneWalk_reverse_iff {w : V → α} {u v : V} (p : G.Walk u v) :
    IsWeightedMonotoneWalk w p.reverse ↔ IsWeightedMonotoneWalk w p := by
  simp only [isWeightedMonotoneWalk_iff, isWeightedNondecreasing_reverse_iff,
    isWeightedNonincreasing_reverse_iff, or_comm]

lemma isWeightedNondecreasing_map_iff (w : W → α) (f : G →g H) {u v : V}
    (p : G.Walk u v) :
    IsWeightedNondecreasing w (p.map f) ↔ IsWeightedNondecreasing (w ∘ f) p := by
  simp only [isWeightedNondecreasing_iff, Walk.support_map, List.map_map]

lemma isWeightedNonincreasing_map_iff (w : W → α) (f : G →g H) {u v : V}
    (p : G.Walk u v) :
    IsWeightedNonincreasing w (p.map f) ↔ IsWeightedNonincreasing (w ∘ f) p := by
  simp only [isWeightedNonincreasing_iff, Walk.support_map, List.map_map]

lemma isWeightedMonotoneWalk_map_iff (w : W → α) (f : G →g H) {u v : V}
    (p : G.Walk u v) :
    IsWeightedMonotoneWalk w (p.map f) ↔ IsWeightedMonotoneWalk (w ∘ f) p := by
  simp only [isWeightedMonotoneWalk_iff, isWeightedNondecreasing_map_iff,
    isWeightedNonincreasing_map_iff]

lemma isWeightedNondecreasing_copy_iff (w : V → α) {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') :
    IsWeightedNondecreasing w (p.copy hu hv) ↔ IsWeightedNondecreasing w p := by
  subst hu; subst hv; rfl

lemma isWeightedNonincreasing_copy_iff (w : V → α) {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') :
    IsWeightedNonincreasing w (p.copy hu hv) ↔ IsWeightedNonincreasing w p := by
  subst hu; subst hv; rfl

lemma isWeightedMonotoneWalk_copy_iff (w : V → α) {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') :
    IsWeightedMonotoneWalk w (p.copy hu hv) ↔ IsWeightedMonotoneWalk w p := by
  subst hu; subst hv; rfl

/-- Loop-erasure (`Walk.bypass`) preserves weighted non-decreasing walks. -/
lemma IsWeightedNondecreasing.bypass {w : V → α} {u v : V} {p : G.Walk u v}
    (hp : IsWeightedNondecreasing w p) :
    by classical exact IsWeightedNondecreasing w p.bypass := by
  classical
  exact hp.sublist ((Walk.support_bypass_sublist_support p).map w)

/-- Loop-erasure (`Walk.bypass`) preserves weighted non-increasing walks. -/
lemma IsWeightedNonincreasing.bypass {w : V → α} {u v : V} {p : G.Walk u v}
    (hp : IsWeightedNonincreasing w p) :
    by classical exact IsWeightedNonincreasing w p.bypass := by
  classical
  exact hp.sublist ((Walk.support_bypass_sublist_support p).map w)

/-- Loop-erasure (`Walk.bypass`) preserves weighted-monotone walks. -/
lemma IsWeightedMonotoneWalk.bypass {w : V → α} {u v : V} {p : G.Walk u v}
    (hp : IsWeightedMonotoneWalk w p) :
    by classical exact IsWeightedMonotoneWalk w p.bypass := by
  classical
  exact hp.imp IsWeightedNondecreasing.bypass IsWeightedNonincreasing.bypass

/-- Every vertex on a weighted non-decreasing walk `p : G.Walk u v` has weight in `[w u, w v]`. -/
lemma IsWeightedNondecreasing.mem_support_bounds {w : V → α} {u v : V} {p : G.Walk u v}
    (hp : IsWeightedNondecreasing w p) {x : V} (hx : x ∈ p.support) :
    w u ≤ w x ∧ w x ≤ w v := by
  induction p generalizing x with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨le_rfl, le_rfl⟩
  | @cons a b c hab q ih =>
    rw [isWeightedNondecreasing_cons_iff] at hp
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨le_rfl, hp.1.trans (ih hp.2 q.start_mem_support).2⟩
    · obtain ⟨hbx, hxc⟩ := ih hp.2 hx
      exact ⟨hp.1.trans hbx, hxc⟩

/-- Every vertex on a weighted non-increasing walk `p : G.Walk u v` has weight in `[w v, w u]`. -/
lemma IsWeightedNonincreasing.mem_support_bounds {w : V → α} {u v : V} {p : G.Walk u v}
    (hp : IsWeightedNonincreasing w p) {x : V} (hx : x ∈ p.support) :
    w v ≤ w x ∧ w x ≤ w u := by
  have hrev := (isWeightedNondecreasing_reverse_iff p).mpr hp
  have hx' : x ∈ p.reverse.support := by
    rw [Walk.support_reverse, List.mem_reverse]
    exact hx
  exact hrev.mem_support_bounds hx'

/-- Every vertex on a weighted-monotone walk `p : G.Walk u v` has weight bounded between `w u` and
`w v`. -/
lemma IsWeightedMonotoneWalk.mem_support_bounds {w : V → α} {u v : V} {p : G.Walk u v}
    (hp : IsWeightedMonotoneWalk w p) {x : V} (hx : x ∈ p.support) :
    (w u ≤ w x ∧ w x ≤ w v) ∨ (w v ≤ w x ∧ w x ≤ w u) :=
  hp.imp (fun h ↦ h.mem_support_bounds hx) (fun h ↦ h.mem_support_bounds hx)

end WeightedWalks

section CoreAndStarConvex

variable {V α : Type*} [LinearOrder α]

/-- The **core** $C(G)$ of a weighted simple graph $(G, w)$: the set of vertices $u \in V$ from
which there exists a weighted-monotone path in $G$ to every leaf vertex $v \in V_\ell(G)$. -/
def core (G : SimpleGraph V) (w : V → α) : Set V :=
  {u : V | ∀ v ∈ G.leafSet, ∃ p : G.Walk u v, p.IsPath ∧ IsWeightedMonotoneWalk w p}

lemma core_def (G : SimpleGraph V) (w : V → α) :
    core G w =
      {u : V | ∀ v ∈ G.leafSet, ∃ p : G.Walk u v, p.IsPath ∧ IsWeightedMonotoneWalk w p} := rfl

@[simp] lemma mem_core_iff {G : SimpleGraph V} {w : V → α} {u : V} :
    u ∈ core G w ↔
      ∀ v ∈ G.leafSet, ∃ p : G.Walk u v, p.IsPath ∧ IsWeightedMonotoneWalk w p := Iff.rfl

/-- A weighted simple graph $(G, w)$ is **star-convex** if its leaf set $V_\ell(G)$ is non-empty
and its core $C(G)$ is non-empty. -/
def IsStarConvex (G : SimpleGraph V) (w : V → α) : Prop :=
  G.leafSet.Nonempty ∧ (core G w).Nonempty

lemma isStarConvex_def (G : SimpleGraph V) (w : V → α) :
    IsStarConvex G w = (G.leafSet.Nonempty ∧ (core G w).Nonempty) := rfl

@[simp] lemma isStarConvex_iff {G : SimpleGraph V} {w : V → α} :
    IsStarConvex G w ↔ G.leafSet.Nonempty ∧ (core G w).Nonempty := Iff.rfl

end CoreAndStarConvex

section ConvexSequencesAndSpider

/-- An infinite real sequence $(u_n)_{n=0}^\infty$ is **convex** if its forward differences are
non-decreasing: $u_{i+1} - u_i \le u_{j+1} - u_j$ for all $i \le j$. -/
def IsConvexSeq (u : ℕ → ℝ) : Prop :=
  ∀ ⦃i j : ℕ⦄, i ≤ j → u (i + 1) - u i ≤ u (j + 1) - u j

lemma isConvexSeq_def (u : ℕ → ℝ) :
    IsConvexSeq u = (∀ ⦃i j : ℕ⦄, i ≤ j → u (i + 1) - u i ≤ u (j + 1) - u j) := rfl

@[simp] lemma isConvexSeq_iff {u : ℕ → ℝ} :
    IsConvexSeq u ↔ ∀ ⦃i j : ℕ⦄, i ≤ j → u (i + 1) - u i ≤ u (j + 1) - u j := Iff.rfl

/-- Equivalence between non-decreasing first differences and the midpoint inequality
$2 u_{i+1} \le u_i + u_{i+2}$ for infinite real sequences. -/
theorem isConvexSeq_iff_two_mul_le {u : ℕ → ℝ} :
    IsConvexSeq u ↔ ∀ i : ℕ, 2 * u (i + 1) ≤ u i + u (i + 2) := by
  constructor
  · intro h i
    have h1 := h (Nat.le_succ i)
    linarith
  · intro h i j hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := h (i + k)
      have ih' := ih (Nat.le_add_right i k)
      have h1 : i + (k + 1) = i + k + 1 := by omega
      rw [h1]
      have h2 : i + k + 1 + 1 = i + k + 2 := by omega
      rw [h2]
      linarith

/-- A finite real sequence $(u_0, \dots, u_{m-1})$ is **convex** if its forward differences are
non-decreasing. -/
def IsFiniteConvexSeq {m : ℕ} (u : Fin m → ℝ) : Prop :=
  ∀ (i j : ℕ) (hi : i + 1 < m) (hj : j + 1 < m), i ≤ j →
    u ⟨i + 1, hi⟩ - u ⟨i, by omega⟩ ≤ u ⟨j + 1, hj⟩ - u ⟨j, by omega⟩

lemma isFiniteConvexSeq_def {m : ℕ} (u : Fin m → ℝ) :
    IsFiniteConvexSeq u =
      (∀ (i j : ℕ) (hi : i + 1 < m) (hj : j + 1 < m), i ≤ j →
        u ⟨i + 1, hi⟩ - u ⟨i, by omega⟩ ≤ u ⟨j + 1, hj⟩ - u ⟨j, by omega⟩) := rfl

@[simp] lemma isFiniteConvexSeq_iff {m : ℕ} {u : Fin m → ℝ} :
    IsFiniteConvexSeq u ↔
      ∀ (i j : ℕ) (hi : i + 1 < m) (hj : j + 1 < m), i ≤ j →
        u ⟨i + 1, hi⟩ - u ⟨i, by omega⟩ ≤ u ⟨j + 1, hj⟩ - u ⟨j, by omega⟩ := Iff.rfl

/-- Equivalence between non-decreasing first differences and the midpoint inequality
$2 u_{i+1} \le u_i + u_{i+2}$ for finite real sequences. -/
theorem isFiniteConvexSeq_iff_two_mul_le {m : ℕ} {u : Fin m → ℝ} :
    IsFiniteConvexSeq u ↔
      ∀ (i : ℕ) (hi : i + 2 < m), 2 * u ⟨i + 1, by omega⟩ ≤ u ⟨i, by omega⟩ + u ⟨i + 2, hi⟩ := by
  constructor
  · intro h i hi
    have h1 := h i (i + 1) (by omega) hi (Nat.le_succ i)
    linarith
  · intro h i j hi hj hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := h (i + k) (by omega)
      have ih' := ih (by omega) (Nat.le_add_right i k)
      have h1 : (⟨i + (k + 1), by omega⟩ : Fin m) = ⟨i + k + 1, by omega⟩ := by
        ext; dsimp; omega
      have h2 : (⟨i + (k + 1) + 1, hj⟩ : Fin m) = ⟨i + k + 2, by omega⟩ := by
        ext; dsimp; omega
      rw [h1, h2]
      linarith

/-- The **regular spider graph** with $2n$ legs of uniform length $\ell$, defined via the canonical
`SimpleGraph.spiderGraph` carrier. -/
def regularSpider (n ℓ : ℕ) : SimpleGraph (Option (Σ _ : Fin (2 * n), Fin ℓ)) :=
  SimpleGraph.spiderGraph (fun _ : Fin (2 * n) ↦ ℓ)

lemma regularSpider_def (n ℓ : ℕ) :
    regularSpider n ℓ = SimpleGraph.spiderGraph (fun _ : Fin (2 * n) ↦ ℓ) := rfl

/-- Every regular spider graph is a tree. -/
theorem isTree_regularSpider (n ℓ : ℕ) : (regularSpider n ℓ).IsTree :=
  SimpleGraph.isTree_spiderGraph _

end ConvexSequencesAndSpider

end Papers.arxiv_2604_20900
