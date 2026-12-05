module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Lahtin, Viktor Zamaraev, "Exploration
   of $k$-edge-deficient temporal graphs in linear time", arXiv:2605.15833 (v1),
   https://arxiv.org/abs/2605.15833v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card

/-!
# Temporal Graphs, Temporal Walks, and $k$-Edge-Deficiency

This module formalizes the foundational definitions of Section 1.1 of Ivan Lahtin and Viktor
Zamaraev, *"Exploration of $k$-edge-deficient temporal graphs in linear time"*
(`arXiv:2605.15833v1`):

* `TemporalGraph V`: an ordered sequence `⟨G_1, ..., G_L⟩` of simple graphs (`snapshot`) on a
  common vertex type `V` with lifetime `L` (`lifetime`).
* `TemporalGraph.underlyingGraph`: the static graph on `V` containing every edge that appears in
  at least one snapshot of `G`.
* `TemporalGraph.window` and `TemporalGraph.slice`: restriction `G_{[t, t']}` of a temporal graph
  to a consecutive interval of snapshots.
* `TemporalGraph.TemporalWalk`: a walk `(v = v_0, v_1, ..., v_ℓ = u)` paired with a strictly
  increasing sequence of time steps `t_1 < t_2 < ... < t_ℓ` such that `{v_{i-1}, v_i}` is an edge
  of snapshot `G_{t_i}`.
* `TemporalGraph.CanExploreInSteps` and `TemporalGraph.CanExploreFrom`: temporal exploration of all
  vertices of `G` starting from a designated vertex `v`.
* `TemporalGraph.IsTemporallyConnected`, `TemporalGraph.IsDeltaTemporallyConnected`, and
  `TemporalGraph.IsAlwaysConnected`, together with the proof that every always-connected temporal
  graph on `n` vertices is `(n - 1)`-temporally connected.
* `IsKEdgeDeficientSnapshot`, `TemporalGraph.IsKEdgeDeficient`, and
  `TemporalGraph.kDeficientSnapshotCount`: $k$-edge-deficiency of snapshots and temporal graphs
  with respect to a canonical `SimpleGraph.SpanningTree` of the underlying graph.
-/

public section

namespace Papers.arxiv_2605_15833

open SimpleGraph

variable {V : Type*}

/-! ### Temporal Graphs and Underlying Graphs -/

/-- A temporal graph `𝒢 = ⟨G_1, G_2, ..., G_L⟩` on vertex set `V` is an ordered sequence of
`lifetime = L` simple graphs (`snapshot`) on `V` (Section 1.1, p. 2). -/
@[ext]
structure TemporalGraph (V : Type*) where
  /-- The number `L` of snapshots in the temporal graph. -/
  lifetime : ℕ
  /-- The snapshot graph at time step `t ∈ Fin lifetime`. -/
  snapshot : Fin lifetime → SimpleGraph V

namespace TemporalGraph

/-- The underlying static graph of a temporal graph `G` has the same vertex set `V` and contains
exactly those edges that appear in at least one snapshot of `G` (Section 1.1, p. 2). -/
def underlyingGraph (G : TemporalGraph V) : SimpleGraph V :=
  ⨆ t : Fin G.lifetime, G.snapshot t

theorem underlyingGraph_def (G : TemporalGraph V) :
    G.underlyingGraph = ⨆ t : Fin G.lifetime, G.snapshot t := by rfl

@[simp]
theorem underlyingGraph_adj (G : TemporalGraph V) (u v : V) :
    G.underlyingGraph.Adj u v ↔ ∃ t : Fin G.lifetime, (G.snapshot t).Adj u v := by
  simp [underlyingGraph, SimpleGraph.iSup_adj]

theorem snapshot_le_underlyingGraph (G : TemporalGraph V) (t : Fin G.lifetime) :
    G.snapshot t ≤ G.underlyingGraph :=
  le_iSup G.snapshot t

theorem edgeSet_snapshot_subset_underlyingGraph (G : TemporalGraph V) (t : Fin G.lifetime) :
    (G.snapshot t).edgeSet ⊆ G.underlyingGraph.edgeSet :=
  SimpleGraph.edgeSet_mono (G.snapshot_le_underlyingGraph t)

/-- The restriction of a temporal graph `G` to a window of `len` consecutive snapshots starting at
index `start`, where `start + len ≤ G.lifetime`. -/
@[expose]
def window (G : TemporalGraph V) (start len : ℕ) (h : start + len ≤ G.lifetime) :
    TemporalGraph V where
  lifetime := len
  snapshot i := G.snapshot ⟨start + i.1, by omega⟩

@[simp]
theorem window_lifetime (G : TemporalGraph V) (start len : ℕ) (h : start + len ≤ G.lifetime) :
    (G.window start len h).lifetime = len := by rfl

@[simp]
theorem window_snapshot (G : TemporalGraph V) (start len : ℕ) (h : start + len ≤ G.lifetime)
    (i : Fin len) :
    (G.window start len h).snapshot i = G.snapshot ⟨start + i.1, by omega⟩ := by rfl

/-- The sub-temporal graph `𝒢_{[t, t']}` consisting of the consecutive snapshots with indices from
`t` to `t'` inclusive (0-indexed, `t ≤ t' < G.lifetime`; Section 1.1, p. 2). -/
@[expose]
def slice (G : TemporalGraph V) (t t' : ℕ) (ht : t ≤ t') (ht' : t' < G.lifetime) :
    TemporalGraph V :=
  G.window t (t' - t + 1) (by omega)

@[simp]
theorem slice_lifetime (G : TemporalGraph V) (t t' : ℕ) (ht : t ≤ t') (ht' : t' < G.lifetime) :
    (G.slice t t' ht ht').lifetime = t' - t + 1 := by rfl

@[simp]
theorem slice_snapshot (G : TemporalGraph V) (t t' : ℕ) (ht : t ≤ t') (ht' : t' < G.lifetime)
    (i : Fin (t' - t + 1)) :
    (G.slice t t' ht ht').snapshot i = G.snapshot ⟨t + i.1, by omega⟩ := by rfl

/-- The prefix temporal graph `𝒢_{[1, m]}` consisting of the first `m` snapshots of `G`. -/
@[expose]
def prefixGraph (G : TemporalGraph V) (m : ℕ) (hm : m ≤ G.lifetime) : TemporalGraph V :=
  G.window 0 m (by omega)

@[simp]
theorem prefixGraph_lifetime (G : TemporalGraph V) (m : ℕ) (hm : m ≤ G.lifetime) :
    (G.prefixGraph m hm).lifetime = m := by rfl

@[simp]
theorem prefixGraph_snapshot (G : TemporalGraph V) (m : ℕ) (hm : m ≤ G.lifetime) (i : Fin m) :
    (G.prefixGraph m hm).snapshot i = G.snapshot ⟨i.1, by omega⟩ := by
  simp [prefixGraph]

theorem underlyingGraph_prefixGraph_le (G : TemporalGraph V) (m : ℕ) (hm : m ≤ G.lifetime) :
    (G.prefixGraph m hm).underlyingGraph ≤ G.underlyingGraph := by
  intro u v huv
  rw [underlyingGraph_adj] at huv ⊢
  rcases huv with ⟨i, hi⟩
  have hi_lt : i.1 < m := i.2
  exact ⟨⟨i.1, by omega⟩, by simpa [prefixGraph, window] using hi⟩

/-! ### Temporal Walks -/

/-- A temporal walk in `G` from vertex `v` to vertex `u` is a sequence of vertices
`(v = v_0, v_1, ..., v_ℓ = u)` together with a strictly increasing sequence of time steps
`t_1 < t_2 < ... < t_ℓ` in `Fin G.lifetime` such that for each `i`, the edge `{v_i, v_{i+1}}`
is present in snapshot `G_{t_i}` (Section 1.1, p. 2). -/
structure TemporalWalk (G : TemporalGraph V) (v u : V) where
  /-- The number `ℓ` of edges traversed by the temporal walk. -/
  length : ℕ
  /-- The sequence of vertices `v_0, v_1, ..., v_ℓ` visited by the walk. -/
  vertices : Fin (length + 1) → V
  /-- The strictly increasing sequence of snapshot indices `t_1 < ... < t_ℓ`. -/
  times : Fin length → Fin G.lifetime
  /-- The initial vertex is `v`. -/
  start_eq : vertices 0 = v
  /-- The terminal vertex is `u`. -/
  end_eq : vertices (Fin.last length) = u
  /-- The snapshot indices are strictly increasing. -/
  times_strictMono : StrictMono times
  /-- Each traversed edge is present in the corresponding snapshot. -/
  adj_step : ∀ i : Fin length,
    (G.snapshot (times i)).Adj (vertices i.castSucc) (vertices i.succ)

namespace TemporalWalk

variable {G : TemporalGraph V} {v w u : V}

/-- The set of vertices visited by a temporal walk `p`. -/
def visitedSet (p : G.TemporalWalk v u) : Set V :=
  Set.range p.vertices

theorem visitedSet_def (p : G.TemporalWalk v u) :
    p.visitedSet = Set.range p.vertices := by rfl

@[simp]
theorem mem_visitedSet_iff (p : G.TemporalWalk v u) (x : V) :
    x ∈ p.visitedSet ↔ ∃ i : Fin (p.length + 1), p.vertices i = x := by rfl

theorem start_mem_visitedSet (p : G.TemporalWalk v u) : v ∈ p.visitedSet :=
  ⟨0, p.start_eq⟩

theorem end_mem_visitedSet (p : G.TemporalWalk v u) : u ∈ p.visitedSet :=
  ⟨Fin.last p.length, p.end_eq⟩

/-- The length of any temporal walk in `G` is at most `G.lifetime`, since its time steps form a
strictly increasing sequence in `Fin G.lifetime`. -/
theorem length_le_lifetime (p : G.TemporalWalk v u) : p.length ≤ G.lifetime := by
  simpa using Fintype.card_le_of_injective p.times p.times_strictMono.injective

/-- The trivial temporal walk of length `0` at vertex `v`. -/
@[expose]
def nil (G : TemporalGraph V) (v : V) : G.TemporalWalk v v where
  length := 0
  vertices := fun _ => v
  times := Fin.elim0
  start_eq := rfl
  end_eq := rfl
  times_strictMono := fun i => Fin.elim0 i
  adj_step := fun i => Fin.elim0 i

@[simp]
theorem nil_length (G : TemporalGraph V) (v : V) : (nil G v).length = 0 := by rfl

@[simp]
theorem nil_visitedSet (G : TemporalGraph V) (v : V) : (nil G v).visitedSet = {v} := by
  ext x
  simp [visitedSet, nil, eq_comm]

/-- A single-step temporal walk traversing an edge `{v, u}` available at snapshot `t`. -/
@[expose]
def single (G : TemporalGraph V) {v u : V} (t : Fin G.lifetime)
    (hadj : (G.snapshot t).Adj v u) : G.TemporalWalk v u where
  length := 1
  vertices := fun i => if i.1 = 0 then v else u
  times := fun _ => t
  start_eq := rfl
  end_eq := rfl
  times_strictMono := fun i j hij => by omega
  adj_step := fun i => by
    have hi : i.1 = 0 := by omega
    simpa [Fin.castSucc, Fin.succ, hi] using hadj

@[simp]
theorem single_length (G : TemporalGraph V) {v u : V} (t : Fin G.lifetime)
    (hadj : (G.snapshot t).Adj v u) : (single G t hadj).length = 1 := by rfl

@[simp]
theorem single_times (G : TemporalGraph V) {v u : V} (t : Fin G.lifetime)
    (hadj : (G.snapshot t).Adj v u) (i : Fin 1) : (single G t hadj).times i = t := by rfl

theorem mem_single_visitedSet_left (G : TemporalGraph V) {v u : V} (t : Fin G.lifetime)
    (hadj : (G.snapshot t).Adj v u) : v ∈ (single G t hadj).visitedSet :=
  (single G t hadj).start_mem_visitedSet

theorem mem_single_visitedSet_right (G : TemporalGraph V) {v u : V} (t : Fin G.lifetime)
    (hadj : (G.snapshot t).Adj v u) : u ∈ (single G t hadj).visitedSet :=
  (single G t hadj).end_mem_visitedSet

/-- Concatenation of two temporal walks `p₁ : G.TemporalWalk v w` and `p₂ : G.TemporalWalk w u`
when every time step of `p₁` strictly precedes every time step of `p₂`. -/
@[expose]
def append (p₁ : G.TemporalWalk v w) (p₂ : G.TemporalWalk w u)
    (ht : ∀ (i : Fin p₁.length) (j : Fin p₂.length), p₁.times i < p₂.times j) :
    G.TemporalWalk v u where
  length := p₁.length + p₂.length
  vertices := fun k =>
    if hk : k.1 ≤ p₁.length then
      p₁.vertices ⟨k.1, by omega⟩
    else
      p₂.vertices ⟨k.1 - p₁.length, by omega⟩
  times := fun k =>
    if hk : k.1 < p₁.length then
      p₁.times ⟨k.1, hk⟩
    else
      p₂.times ⟨k.1 - p₁.length, by omega⟩
  start_eq := by
    simp [p₁.start_eq]
  end_eq := by
    by_cases h2 : p₂.length = 0
    · have hle : (Fin.last (p₁.length + p₂.length)).1 ≤ p₁.length := by
        simp [Fin.last, h2]
      simp only [hle, ↓reduceDIte]
      have hidx : (⟨(Fin.last (p₁.length + p₂.length)).1, by omega⟩ : Fin (p₁.length + 1)) =
          Fin.last p₁.length := by
        ext
        simp [Fin.last, h2]
      have h0 : (0 : Fin (p₂.length + 1)) = Fin.last p₂.length := by
        ext
        simp [Fin.last, h2]
      rw [hidx, p₁.end_eq, ← p₂.start_eq, h0, p₂.end_eq]
    · have hnot : ¬ ((Fin.last (p₁.length + p₂.length)).1 ≤ p₁.length) := by
        simp [Fin.last, h2]
      simp only [hnot, ↓reduceDIte]
      have hidx : (⟨(Fin.last (p₁.length + p₂.length)).1 - p₁.length, by omega⟩ :
          Fin (p₂.length + 1)) = Fin.last p₂.length := by
        ext
        simp [Fin.last]
      rw [hidx, p₂.end_eq]
  times_strictMono := by
    intro i j hij
    change (if hi : i.1 < p₁.length then p₁.times ⟨i.1, hi⟩
        else p₂.times ⟨i.1 - p₁.length, by omega⟩) <
      (if hj : j.1 < p₁.length then p₁.times ⟨j.1, hj⟩
        else p₂.times ⟨j.1 - p₁.length, by omega⟩)
    by_cases hi : i.1 < p₁.length
    · by_cases hj : j.1 < p₁.length
      · simp only [hi, hj, ↓reduceDIte]
        exact p₁.times_strictMono hij
      · simp only [hi, hj, ↓reduceDIte]
        exact ht ⟨i.1, hi⟩ ⟨j.1 - p₁.length, by omega⟩
    · have hj : ¬ j.1 < p₁.length := by omega
      simp only [hi, hj, ↓reduceDIte]
      apply p₂.times_strictMono
      change i.1 - p₁.length < j.1 - p₁.length
      omega
  adj_step := by
    intro i
    by_cases hi : i.1 < p₁.length
    · have h1 : i.castSucc.1 ≤ p₁.length := by
        simp [Fin.castSucc]
        omega
      have h2 : i.succ.1 ≤ p₁.length := by
        simp [Fin.succ]
        omega
      simp only [hi, h1, h2, ↓reduceDIte]
      exact p₁.adj_step ⟨i.1, hi⟩
    · by_cases heq : i.1 = p₁.length
      · have h1 : i.castSucc.1 ≤ p₁.length := by
          simp [Fin.castSucc, heq]
        have h2 : ¬ (i.succ.1 ≤ p₁.length) := by
          simp [Fin.succ, heq]
        simp only [hi, h1, h2, ↓reduceDIte]
        have h0_lt : 0 < p₂.length := by omega
        have hcast : p₁.vertices ⟨i.castSucc.1, by omega⟩ =
            p₂.vertices (⟨0, h0_lt⟩ : Fin p₂.length).castSucc := by
          have hc1 : (⟨i.castSucc.1, by omega⟩ : Fin (p₁.length + 1)) =
              Fin.last p₁.length := by
            ext
            simp [Fin.castSucc, heq]
          have hc2 : (⟨0, h0_lt⟩ : Fin p₂.length).castSucc = 0 := rfl
          rw [hc1, hc2, p₁.end_eq, p₂.start_eq]
        have hsucc : (⟨i.succ.1 - p₁.length, by omega⟩ : Fin (p₂.length + 1)) =
            (⟨0, h0_lt⟩ : Fin p₂.length).succ := by
          ext
          simp [Fin.succ, heq]
        have htime : (⟨i.1 - p₁.length, by omega⟩ : Fin p₂.length) = ⟨0, h0_lt⟩ := by
          ext
          simp [heq]
        rw [hcast, hsucc, htime]
        exact p₂.adj_step ⟨0, h0_lt⟩
      · have h1 : ¬ (i.castSucc.1 ≤ p₁.length) := by
          simp [Fin.castSucc]
          omega
        have h2 : ¬ (i.succ.1 ≤ p₁.length) := by
          simp [Fin.succ]
          omega
        simp only [hi, h1, h2, ↓reduceDIte]
        let j : Fin p₂.length := ⟨i.1 - p₁.length, by omega⟩
        have hcast : (⟨i.castSucc.1 - p₁.length, by omega⟩ : Fin (p₂.length + 1)) =
            j.castSucc := by
          ext
          simp [j, Fin.castSucc]
        have hsucc : (⟨i.succ.1 - p₁.length, by omega⟩ : Fin (p₂.length + 1)) =
            j.succ := by
          ext
          simp [j, Fin.succ]
          omega
        rw [hcast, hsucc]
        exact p₂.adj_step j

@[simp]
theorem append_length (p₁ : G.TemporalWalk v w) (p₂ : G.TemporalWalk w u)
    (ht : ∀ (i : Fin p₁.length) (j : Fin p₂.length), p₁.times i < p₂.times j) :
    (p₁.append p₂ ht).length = p₁.length + p₂.length := by rfl

theorem append_times_mem (p₁ : G.TemporalWalk v w) (p₂ : G.TemporalWalk w u)
    (ht : ∀ (i : Fin p₁.length) (j : Fin p₂.length), p₁.times i < p₂.times j)
    (k : Fin (p₁.append p₂ ht).length) :
    (∃ i : Fin p₁.length, (p₁.append p₂ ht).times k = p₁.times i) ∨
      (∃ j : Fin p₂.length, (p₁.append p₂ ht).times k = p₂.times j) := by
  have hk_lt : k.1 < p₁.length + p₂.length := k.2
  dsimp [append]
  by_cases hk : k.1 < p₁.length
  · left
    exact ⟨⟨k.1, hk⟩, by simp [hk]⟩
  · right
    exact ⟨⟨k.1 - p₁.length, by omega⟩, by simp [hk]⟩

theorem visitedSet_subset_append_left (p₁ : G.TemporalWalk v w) (p₂ : G.TemporalWalk w u)
    (ht : ∀ (i : Fin p₁.length) (j : Fin p₂.length), p₁.times i < p₂.times j) :
    p₁.visitedSet ⊆ (p₁.append p₂ ht).visitedSet := by
  rintro x ⟨i, rfl⟩
  have hi_lt : i.1 < p₁.length + 1 := i.2
  refine ⟨⟨i.1, by change i.1 < p₁.length + p₂.length + 1; omega⟩, ?_⟩
  have hi : i.1 ≤ p₁.length := by omega
  simp [append, hi]

theorem visitedSet_subset_append_right (p₁ : G.TemporalWalk v w) (p₂ : G.TemporalWalk w u)
    (ht : ∀ (i : Fin p₁.length) (j : Fin p₂.length), p₁.times i < p₂.times j) :
    p₂.visitedSet ⊆ (p₁.append p₂ ht).visitedSet := by
  rintro x ⟨j, rfl⟩
  have hj_lt : j.1 < p₂.length + 1 := j.2
  by_cases hj0 : j.1 = 0
  · have hj : j = 0 := Fin.ext hj0
    have hjeq : p₂.vertices j = p₁.vertices (Fin.last p₁.length) := by
      rw [hj, p₂.start_eq, p₁.end_eq]
    rw [hjeq]
    exact visitedSet_subset_append_left p₁ p₂ ht ⟨Fin.last p₁.length, rfl⟩
  · refine ⟨⟨p₁.length + j.1, by change p₁.length + j.1 < p₁.length + p₂.length + 1; omega⟩, ?_⟩
    have hnot : ¬ (p₁.length + j.1 ≤ p₁.length) := by omega
    simp [append, hnot]

theorem union_visitedSet_subset_append (p₁ : G.TemporalWalk v w) (p₂ : G.TemporalWalk w u)
    (ht : ∀ (i : Fin p₁.length) (j : Fin p₂.length), p₁.times i < p₂.times j) :
    p₁.visitedSet ∪ p₂.visitedSet ⊆ (p₁.append p₂ ht).visitedSet :=
  Set.union_subset (visitedSet_subset_append_left p₁ p₂ ht)
    (visitedSet_subset_append_right p₁ p₂ ht)

/-- Lift a temporal walk in a window `G.window start len h` to a temporal walk in `G` whose
timestamps all lie in `[start, start + len)`. -/
@[expose]
def liftWindow {G : TemporalGraph V} {start len : ℕ} (h : start + len ≤ G.lifetime)
    {v u : V} (p : (G.window start len h).TemporalWalk v u) : G.TemporalWalk v u where
  length := p.length
  vertices := p.vertices
  times := fun i =>
    have hi : (p.times i).1 < len := (p.times i).2
    ⟨start + (p.times i).1, by omega⟩
  start_eq := p.start_eq
  end_eq := p.end_eq
  times_strictMono := fun i j hij => by
    have := p.times_strictMono hij
    change start + (p.times i).1 < start + (p.times j).1
    omega
  adj_step := fun i => p.adj_step i

@[simp]
theorem liftWindow_length {G : TemporalGraph V} {start len : ℕ} (h : start + len ≤ G.lifetime)
    {v u : V} (p : (G.window start len h).TemporalWalk v u) :
    (p.liftWindow h).length = p.length := by rfl

@[simp]
theorem liftWindow_visitedSet {G : TemporalGraph V} {start len : ℕ} (h : start + len ≤ G.lifetime)
    {v u : V} (p : (G.window start len h).TemporalWalk v u) :
    (p.liftWindow h).visitedSet = p.visitedSet := by rfl

theorem liftWindow_times_ge {G : TemporalGraph V} {start len : ℕ} (h : start + len ≤ G.lifetime)
    {v u : V} (p : (G.window start len h).TemporalWalk v u) (i : Fin (p.liftWindow h).length) :
    start ≤ ((p.liftWindow h).times i).1 := by
  dsimp [liftWindow]
  omega

theorem liftWindow_times_lt {G : TemporalGraph V} {start len : ℕ} (h : start + len ≤ G.lifetime)
    {v u : V} (p : (G.window start len h).TemporalWalk v u) (i : Fin (p.liftWindow h).length) :
    ((p.liftWindow h).times i).1 < start + len := by
  have hi : (p.times i).1 < len := (p.times i).2
  dsimp [liftWindow]
  omega

/-- Lift a temporal walk in `G.prefixGraph m hm` to a temporal walk in `G`. -/
@[expose]
def liftPrefix {G : TemporalGraph V} {m : ℕ} (hm : m ≤ G.lifetime)
    {v u : V} (p : (G.prefixGraph m hm).TemporalWalk v u) : G.TemporalWalk v u :=
  p.liftWindow (by omega)

@[simp]
theorem liftPrefix_length {G : TemporalGraph V} {m : ℕ} (hm : m ≤ G.lifetime)
    {v u : V} (p : (G.prefixGraph m hm).TemporalWalk v u) :
    (p.liftPrefix hm).length = p.length := by rfl

@[simp]
theorem liftPrefix_visitedSet {G : TemporalGraph V} {m : ℕ} (hm : m ≤ G.lifetime)
    {v u : V} (p : (G.prefixGraph m hm).TemporalWalk v u) :
    (p.liftPrefix hm).visitedSet = p.visitedSet := by rfl

end TemporalWalk

/-! ### Temporal Exploration and Temporal Connectivity -/

/-- A temporal graph `G` can be explored from vertex `v` in at most `ℓ` steps if there exists a
temporal walk of length at most `ℓ` starting at `v` that visits all vertices of `G`
(Section 1.1, p. 2). -/
def CanExploreInSteps (G : TemporalGraph V) (v : V) (ℓ : ℕ) : Prop :=
  ∃ (u : V) (p : G.TemporalWalk v u), p.length ≤ ℓ ∧ p.visitedSet = Set.univ

theorem canExploreInSteps_iff (G : TemporalGraph V) (v : V) (ℓ : ℕ) :
    G.CanExploreInSteps v ℓ ↔
      ∃ (u : V) (p : G.TemporalWalk v u), p.length ≤ ℓ ∧ p.visitedSet = Set.univ := by rfl

/-- A temporal graph `G` can be explored from vertex `v` if it can be explored from `v` within its
lifetime `G.lifetime` (Section 1.1, p. 2). -/
def CanExploreFrom (G : TemporalGraph V) (v : V) : Prop :=
  G.CanExploreInSteps v G.lifetime

theorem canExploreFrom_def (G : TemporalGraph V) (v : V) :
    G.CanExploreFrom v = G.CanExploreInSteps v G.lifetime := by rfl

theorem canExploreFrom_iff (G : TemporalGraph V) (v : V) :
    G.CanExploreFrom v ↔ ∃ (u : V) (p : G.TemporalWalk v u), p.visitedSet = Set.univ := by
  constructor
  · rintro ⟨u, p, _, hp⟩
    exact ⟨u, p, hp⟩
  · rintro ⟨u, p, hp⟩
    exact ⟨u, p, p.length_le_lifetime, hp⟩

theorem canExploreInSteps_mono {G : TemporalGraph V} {v : V} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂)
    (hexp : G.CanExploreInSteps v ℓ₁) : G.CanExploreInSteps v ℓ₂ := by
  rcases hexp with ⟨u, p, hlen, hp⟩
  exact ⟨u, p, le_trans hlen h, hp⟩

theorem CanExploreFrom.of_prefixGraph {G : TemporalGraph V} {m : ℕ} (hm : m ≤ G.lifetime)
    {v : V} (hexp : (G.prefixGraph m hm).CanExploreFrom v) :
    G.CanExploreInSteps v m ∧ G.CanExploreFrom v := by
  rcases hexp with ⟨u, p, hlen, hp⟩
  refine ⟨⟨u, p.liftPrefix hm, ?_, ?_⟩, ?_⟩
  · simpa using hlen
  · simpa using hp
  · rw [canExploreFrom_iff]
    exact ⟨u, p.liftPrefix hm, by simpa using hp⟩

/-- A temporal graph `G` is temporally connected if for every ordered pair of vertices `v, u`,
there exists a temporal walk from `v` to `u` in `G` (Section 1.1, p. 2). -/
def IsTemporallyConnected (G : TemporalGraph V) : Prop :=
  ∀ v u : V, Nonempty (G.TemporalWalk v u)

theorem isTemporallyConnected_iff (G : TemporalGraph V) :
    G.IsTemporallyConnected ↔ ∀ v u : V, Nonempty (G.TemporalWalk v u) := by rfl

/-- For a natural number `Δ`, a temporal graph `G` is `Δ`-temporally connected if for every window
of `Δ` consecutive time steps in `G`, the restricted temporal graph is temporally connected
(Section 1.1, p. 2). -/
def IsDeltaTemporallyConnected (Δ : ℕ) (G : TemporalGraph V) : Prop :=
  ∀ (start : ℕ) (h : start + Δ ≤ G.lifetime), (G.window start Δ h).IsTemporallyConnected

theorem isDeltaTemporallyConnected_iff (Δ : ℕ) (G : TemporalGraph V) :
    G.IsDeltaTemporallyConnected Δ ↔
      ∀ (start : ℕ) (h : start + Δ ≤ G.lifetime), (G.window start Δ h).IsTemporallyConnected := by
  rfl

theorem IsDeltaTemporallyConnected.window {Δ : ℕ} {G : TemporalGraph V}
    (hG : G.IsDeltaTemporallyConnected Δ) (start : ℕ) (h : start + Δ ≤ G.lifetime) :
    (G.window start Δ h).IsTemporallyConnected :=
  hG start h

theorem IsDeltaTemporallyConnected.prefixGraph {Δ : ℕ} {G : TemporalGraph V}
    (hG : G.IsDeltaTemporallyConnected Δ) (m : ℕ) (hm : m ≤ G.lifetime) :
    (G.prefixGraph m hm).IsDeltaTemporallyConnected Δ := by
  intro start hstart
  have hstart_m : start + Δ ≤ m := hstart
  have hwin : (G.prefixGraph m hm).window start Δ hstart =
      G.window start Δ (by omega) := by
    ext
    · rfl
    · refine heq_of_eq ?_
      funext i
      simp [TemporalGraph.window, TemporalGraph.prefixGraph]
  rw [hwin]
  exact hG start (by omega)

/-- A temporal graph `G` is always-connected if every snapshot of `G` is a connected graph
(Section 1, p. 1). -/
def IsAlwaysConnected (G : TemporalGraph V) : Prop :=
  ∀ t : Fin G.lifetime, (G.snapshot t).Connected

theorem isAlwaysConnected_iff (G : TemporalGraph V) :
    G.IsAlwaysConnected ↔ ∀ t : Fin G.lifetime, (G.snapshot t).Connected := by rfl

/-- In a connected simple graph on a finite vertex type `V`, any nonempty proper subset `S` of
vertices has an edge connecting some vertex in `S` to some vertex outside `S`. -/
private theorem exists_adj_not_mem_of_connected [Fintype V]
    {H : SimpleGraph V} (hH : H.Connected) {S : Finset V}
    (hS_nonempty : S.Nonempty) (hS_lt : S.card < Fintype.card V) :
    ∃ x ∈ S, ∃ y ∉ S, H.Adj x y := by
  classical
  have h_not_univ : S ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ] at hS_lt
    exact lt_irrefl _ hS_lt
  obtain ⟨v₀, hv₀⟩ := hS_nonempty
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ ∉ S := by
    by_contra! h_all
    apply h_not_univ
    ext x
    simp [h_all x]
  obtain ⟨w⟩ := hH v₀ u₀
  have h_step : ∀ {a b : V} (p : H.Walk a b), a ∈ S → b ∉ S → ∃ x ∈ S, ∃ y ∉ S, H.Adj x y := by
    intro a b p
    induction p with
    | nil =>
      intro ha hb
      exact (hb ha).elim
    | @cons a c b hadj p ih =>
      intro ha hb
      by_cases hc : c ∈ S
      · exact ih hc hb
      · exact ⟨a, ha, c, hc, hadj⟩
  exact h_step w hv₀ hu₀

/-- Every always-connected temporal graph on `n` vertices with lifetime at least `n - 1` is
temporally connected (Michail and Spirakis [MS16], cited in Section 1.1, p. 2). -/
theorem IsAlwaysConnected.isTemporallyConnected [Fintype V] {G : TemporalGraph V}
    (hG : G.IsAlwaysConnected) (hL : Fintype.card V - 1 ≤ G.lifetime) :
    G.IsTemporallyConnected := by
  classical
  intro v u
  let R : ℕ → Finset V := fun k =>
    Finset.univ.filter fun x =>
      ∃ p : G.TemporalWalk v x, ∀ i : Fin p.length, (p.times i).1 < k
  have hvR : ∀ k, v ∈ R k := by
    intro k
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨TemporalWalk.nil G v, fun i => Fin.elim0 i⟩
  have hR_sub : ∀ k, R k ⊆ R (k + 1) := by
    intro k x hx
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨p, hp⟩
    exact ⟨p, fun i => lt_trans (hp i) (Nat.lt_succ_self k)⟩
  have hR_card : ∀ k ≤ G.lifetime, min (Fintype.card V) (k + 1) ≤ (R k).card := by
    intro k hk
    induction k with
    | zero =>
      have : ({v} : Finset V) ⊆ R 0 := by
        intro x hx
        simp only [Finset.mem_singleton] at hx
        subst hx
        exact hvR 0
      have hcard := Finset.card_le_card this
      simp only [Finset.card_singleton] at hcard
      exact le_trans (Nat.min_le_right _ _) hcard
    | succ k ih =>
      have ihk := ih (by omega)
      by_cases hfull : (R k).card = Fintype.card V
      · have hle := Finset.card_le_card (hR_sub k)
        rw [hfull] at hle
        exact le_trans (Nat.min_le_left _ _) hle
      · have hlt : (R k).card < Fintype.card V :=
          lt_of_le_of_ne (Finset.card_le_univ (R k)) hfull
        have hlt_step : k + 1 ≤ (R k).card := by
          have : min (Fintype.card V) (k + 1) = k + 1 :=
            min_eq_right (by omega)
          rwa [this] at ihk
        let tk : Fin G.lifetime := ⟨k, hk⟩
        obtain ⟨x, hxR, y, hyR, hadj⟩ :=
          exists_adj_not_mem_of_connected (hG tk) ⟨v, hvR k⟩ hlt
        have hy_next : y ∈ R (k + 1) := by
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hxR ⊢
          rcases hxR with ⟨px, hpx⟩
          let py := TemporalWalk.single G tk hadj
          have htime : ∀ (i : Fin px.length) (j : Fin py.length), px.times i < py.times j := by
            intro i j
            change (px.times i).1 < k
            exact hpx i
          refine ⟨px.append py htime, ?_⟩
          intro i
          rcases TemporalWalk.append_times_mem px py htime i with ⟨i₁, hi₁⟩ | ⟨j₁, hj₁⟩
          · rw [hi₁]
            exact lt_trans (hpx i₁) (Nat.lt_succ_self k)
          · rw [hj₁]
            exact Nat.lt_succ_self k
        have hssub : R k ⊂ R (k + 1) :=
          Finset.ssubset_iff_of_subset (hR_sub k) |>.mpr ⟨y, hy_next, hyR⟩
        have hcard_lt := Finset.card_lt_card hssub
        omega
  have hfull : (R (Fintype.card V - 1)).card = Fintype.card V := by
    have h1 := hR_card (Fintype.card V - 1) hL
    have h2 : (R (Fintype.card V - 1)).card ≤ Fintype.card V := Finset.card_le_univ _
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have hmin : min (Fintype.card V) (Fintype.card V - 1 + 1) = Fintype.card V := by
      rw [Nat.sub_add_cancel hpos, min_self]
    rw [hmin] at h1
    omega
  have huniv : R (Fintype.card V - 1) = Finset.univ :=
    Finset.eq_univ_of_card _ hfull
  have hu : u ∈ R (Fintype.card V - 1) := by
    rw [huniv]
    exact Finset.mem_univ u
  simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with ⟨p, _⟩
  exact ⟨p⟩

/-- Every always-connected temporal graph on `n` vertices is `(n - 1)`-temporally connected
(Michail and Spirakis [MS16], Section 1.1, p. 2). -/
theorem IsAlwaysConnected.isDeltaTemporallyConnected [Fintype V] {G : TemporalGraph V}
    (hG : G.IsAlwaysConnected) :
    G.IsDeltaTemporallyConnected (Fintype.card V - 1) := by
  intro start hstart
  have hwin : (G.window start (Fintype.card V - 1) hstart).IsAlwaysConnected := by
    intro i
    have hi : i.1 < Fintype.card V - 1 := i.2
    exact hG ⟨start + i.1, by omega⟩
  exact hwin.isTemporallyConnected (by simp)

end TemporalGraph

/-! ### $k$-Edge-Deficiency and Spanning Trees -/

/-- For a natural number `k` and a static graph `F` on `V`, a snapshot `G` is `$k$-edge-deficient
with respect to $F$` if all but at most `k` edges of `F` are present in `G`
(Section 1.1, p. 2). -/
def IsKEdgeDeficientSnapshot (k : ℕ) (F G : SimpleGraph V) : Prop :=
  (F.edgeSet \ G.edgeSet).ncard ≤ k

@[simp]
theorem isKEdgeDeficientSnapshot_iff (k : ℕ) (F G : SimpleGraph V) :
    IsKEdgeDeficientSnapshot k F G ↔ (F.edgeSet \ G.edgeSet).ncard ≤ k := by rfl

theorem IsKEdgeDeficientSnapshot.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {F G : SimpleGraph V}
    (h : IsKEdgeDeficientSnapshot k₁ F G) : IsKEdgeDeficientSnapshot k₂ F G :=
  le_trans h hk

/-- A temporal graph `G` is `$k$-edge-deficient` if all snapshots of `G` are `$k$-edge-deficient`
with respect to a spanning tree of the underlying graph of `G` (Section 1.1, p. 2). -/
def TemporalGraph.IsKEdgeDeficient (k : ℕ) (G : TemporalGraph V) : Prop :=
  ∃ T : G.underlyingGraph.SpanningTree,
    ∀ t : Fin G.lifetime, IsKEdgeDeficientSnapshot k T.toSimpleGraph (G.snapshot t)

theorem TemporalGraph.isKEdgeDeficient_iff (k : ℕ) (G : TemporalGraph V) :
    G.IsKEdgeDeficient k ↔
      ∃ T : G.underlyingGraph.SpanningTree,
        ∀ t : Fin G.lifetime, IsKEdgeDeficientSnapshot k T.toSimpleGraph (G.snapshot t) := by
  rfl

theorem TemporalGraph.IsKEdgeDeficient.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {G : TemporalGraph V}
    (h : G.IsKEdgeDeficient k₁) : G.IsKEdgeDeficient k₂ := by
  rcases h with ⟨T, hT⟩
  exact ⟨T, fun t => (hT t).mono hk⟩

/-- The finite set of snapshot indices in `G` that are `$k$-edge-deficient` with respect to `T`. -/
noncomputable def TemporalGraph.kDeficientSnapshotSet (k : ℕ) (T : SimpleGraph V)
    (G : TemporalGraph V) : Finset (Fin G.lifetime) := by
  classical
  exact Finset.univ.filter fun t : Fin G.lifetime =>
    IsKEdgeDeficientSnapshot k T (G.snapshot t)

@[simp]
theorem TemporalGraph.mem_kDeficientSnapshotSet_iff (k : ℕ) (T : SimpleGraph V)
    (G : TemporalGraph V) (t : Fin G.lifetime) :
    t ∈ G.kDeficientSnapshotSet k T ↔ IsKEdgeDeficientSnapshot k T (G.snapshot t) := by
  classical
  simp [kDeficientSnapshotSet]

/-- The number of snapshots in `G` that are `$k$-edge-deficient` with respect to `T`. -/
noncomputable def TemporalGraph.kDeficientSnapshotCount (k : ℕ) (T : SimpleGraph V)
    (G : TemporalGraph V) : ℕ :=
  (G.kDeficientSnapshotSet k T).card

theorem TemporalGraph.kDeficientSnapshotCount_def (k : ℕ) (T : SimpleGraph V)
    (G : TemporalGraph V) :
    G.kDeficientSnapshotCount k T = (G.kDeficientSnapshotSet k T).card := by rfl

theorem TemporalGraph.kDeficientSnapshotCount_le_lifetime (k : ℕ) (T : SimpleGraph V)
    (G : TemporalGraph V) :
    G.kDeficientSnapshotCount k T ≤ G.lifetime := by
  rw [kDeficientSnapshotCount_def]
  simpa using Finset.card_le_univ (G.kDeficientSnapshotSet k T)

theorem TemporalGraph.kDeficientSnapshotCount_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (T : SimpleGraph V) (G : TemporalGraph V) :
    G.kDeficientSnapshotCount k₁ T ≤ G.kDeficientSnapshotCount k₂ T := by
  rw [kDeficientSnapshotCount_def, kDeficientSnapshotCount_def]
  refine Finset.card_le_card fun t ht => ?_
  rw [mem_kDeficientSnapshotSet_iff] at ht ⊢
  exact ht.mono hk

end Papers.arxiv_2605_15833
