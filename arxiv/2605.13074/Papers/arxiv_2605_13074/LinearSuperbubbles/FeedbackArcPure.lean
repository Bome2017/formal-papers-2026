module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.LinearSuperbubbles.FeedbackArcSpec
public import Papers.arxiv_2605_13074.MemUtils
public import CslibFrontier.Algorithms.WordRAM.DFS.Programs
import Mathlib.Tactic.Linarith

/-!
# Engine 3b (Pure Specification): Cycle Extraction, Kahn Order, and Linear-Time Feedback-Arc DP

Provides the pure mathematical bridge between `FeedbackArcSpec` (`isFeedbackArc_iff_not_killed`)
and the `O(n + m)` Word-RAM program `feedbackArcProg`:

1. **Deterministic cycle extraction** (`orbitVert`, `simpleCycleOfOrbit`): from `nextArc` with
   `∀ v, M.src (nextArc v) = v`, walking from vertex `0` until the first repeated vertex yields
   a `SimpleArcCycle M` in `≤ M.n + 1` steps.
2. **Off-cycle graph & topological-order DP characterization**: given any topological ordering
   `topo : List (Fin M.n)` of `M_off = M \ γ.arcSet`, proves that the three linear-time DP tables
   (`dpMaxI1`, `dpMaxJ1`, `dpMinJ`) and the two `O(L)` sweeps (`lastBadJ1`, prefix `prefMaxJ` /
   `prefBadMin`) decide `¬IsKilledByOffPath M γ k` — hence `IsFeedbackArc M (γ.arcs k)` — exactly.
3. **Kahn in-degree witness for cyclicity**: if a nonempty subset of vertices all have positive
   in-degree in `M_off`, then `M_off` is cyclic (`¬Relation.Acyclic (M.EdgeOff γ.arcSet)`).

## Main definitions

* `Papers.«arxiv-2605.13074».orbitNext`, `Papers.«arxiv-2605.13074».orbitCycle`: simple cycle
  extracted by following `nextArc` from `0`.
* `Papers.«arxiv-2605.13074».offPairs`, `Papers.«arxiv-2605.13074».offGraph`: off-cycle digraph.
* `Papers.«arxiv-2605.13074».IsTopoOrderOff`: topological ordering predicate for `M_off`.
* `Papers.«arxiv-2605.13074».IsMaxI1Table`, `Papers.«arxiv-2605.13074».IsMaxJ1Table`,
  `Papers.«arxiv-2605.13074».IsMinJTable`: exact DP table specifications.

## Main results

* `Papers.«arxiv-2605.13074».not_acyclic_of_closed_indeg_pos`: Kahn leftover certifies cyclicity.
* `Papers.«arxiv-2605.13074».isFeedbackArc_iff_dp_sweep`: exact equivalence between
  `IsFeedbackArc M (γ.arcs k)` and the two `O(L)` sweeps over `maxI1`, `maxJ1`, `minJ`.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS

/-! ### Part 1: Deterministic cycle extraction from `nextArc` -/

/-- Follow `f : Fin n → Fin n` from `start` for `steps` iterations. -/
@[expose] def orbitVert {n : ℕ} (f : Fin n → Fin n) (start : Fin n) : ℕ → Fin n
  | 0 => start
  | k + 1 => f (orbitVert f start k)

/-- First step `t ≤ n` at which `orbitVert f start t` repeats an earlier vertex `s < t`. -/
theorem exists_orbit_repeat {n : ℕ} (f : Fin n → Fin n) (start : Fin n) :
    ∃ t ≤ n, (∀ i j, i < j → j < t → orbitVert f start i ≠ orbitVert f start j) ∧
      ∃ s < t, orbitVert f start s = orbitVert f start t := by
  classical
  have hrep : ∃ t ≤ n, ∃ s < t, orbitVert f start s = orbitVert f start t := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective (fun i : Fin (n + 1) => orbitVert f start i.val) := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hno j.val (by omega) i.val hlt hij
      · exact hno i.val (by omega) j.val hgt hij.symm
    have hc := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hc; omega
  let P : ℕ → Prop := fun t => ∃ s < t, orbitVert f start s = orbitVert f start t
  have hne : ∃ t, P t := by obtain ⟨t, _, h⟩ := hrep; exact ⟨t, h⟩
  let t0 := Nat.find hne
  have ht0_spec : P t0 := Nat.find_spec hne
  have ht0_le : t0 ≤ n := by
    obtain ⟨t, htn, ht⟩ := hrep; exact le_trans (Nat.find_min' hne ht) htn
  refine ⟨t0, ht0_le, fun i j hij hjt heq => ?_, ht0_spec⟩
  exact Nat.find_min hne hjt ⟨i, hij, heq⟩

/-- Construct a `SimpleArcCycle M` from a first-repeat witness `(s, t)` along `nextArc`. -/
@[expose] def simpleCycleOfOrbit {M : MultiDigraph} (nextArc : Fin M.n → Fin M.m)
    (hsrc : ∀ v, M.src (nextArc v) = v) (start : Fin M.n) {s t : ℕ} (hst : s < t)
    (hdist : ∀ i j, i < j → j < t →
      orbitVert (fun v => M.dst (nextArc v)) start i ≠
        orbitVert (fun v => M.dst (nextArc v)) start j)
    (hrep : orbitVert (fun v => M.dst (nextArc v)) start s =
      orbitVert (fun v => M.dst (nextArc v)) start t) : SimpleArcCycle M where
  len := t - s
  len_pos := by omega
  verts i := orbitVert (fun v => M.dst (nextArc v)) start (s + i.val)
  arcs i := nextArc (orbitVert (fun v => M.dst (nextArc v)) start (s + i.val))
  verts_inj := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hdist (s + i.val) (s + j.val) (by omega) (by have := j.isLt; omega) hij
    · exact hdist (s + j.val) (s + i.val) (by omega) (by have := i.isLt; omega) hij.symm
  src_arcs i := hsrc _
  dst_arcs i := by
    change orbitVert (fun v => M.dst (nextArc v)) start (s + i.val + 1) =
      orbitVert (fun v => M.dst (nextArc v)) start (s + (i.val + 1) % (t - s))
    by_cases hwrap : i.val + 1 < t - s
    · rw [Nat.mod_eq_of_lt hwrap, Nat.add_assoc]
    · have heq : i.val + 1 = t - s := by have := i.isLt; omega
      have hst_eq : s + i.val + 1 = t := by omega
      rw [hst_eq, heq, Nat.mod_self, Nat.add_zero, hrep]

/-- Every strongly connected `MultiDigraph` with `m ≥ 1` has out-degree `≥ 1` at every vertex. -/
theorem forall_exists_src_of_stronglyConnected {M : MultiDigraph} (hm : 0 < M.m)
    (hsc : ∀ u v : Fin M.n, Relation.ReflTransGen M.EdgeAll u v) (v : Fin M.n) :
    ∃ e : Fin M.m, M.src e = v := by
  by_cases h1 : M.n = 1
  · refine ⟨⟨0, hm⟩, Fin.ext ?_⟩
    have := (M.src ⟨0, hm⟩).isLt; have := v.isLt; omega
  · have hv' : ∃ u : Fin M.n, u ≠ v := by
      by_cases hv0 : v.val = 0
      · exact ⟨⟨1, by have := v.isLt; omega⟩, fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega⟩
      · exact ⟨⟨0, by have := v.isLt; omega⟩, fun h => hv0 (congrArg Fin.val h).symm⟩
    obtain ⟨u, huv⟩ := hv'
    cases hsc v u using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd rfl huv
    | head hstep _ => obtain ⟨e, hs, _⟩ := hstep; exact ⟨e, hs⟩

/-! ### Part 2: Off-cycle multigraph, topological ordering, and Kahn cyclicity witness -/

/-- List of off-cycle arc pairs `(M.src e, M.dst e)` for `e ∉ γ.arcSet`, in index order `0..m-1`. -/
@[expose] noncomputable def offPairs (M : MultiDigraph) (γ : SimpleArcCycle M) :
    List (Fin M.n × Fin M.n) :=
  (List.finRange M.m).filterMap fun e =>
    if e ∈ γ.arcSet then none else some (M.src e, M.dst e)

theorem offPairs_eq (M : MultiDigraph) (γ : SimpleArcCycle M) :
    offPairs M γ = (List.finRange M.m).filterMap fun e =>
      if e ∈ γ.arcSet then none else some (M.src e, M.dst e) := rfl

theorem length_offPairs_le (M : MultiDigraph) (γ : SimpleArcCycle M) :
    (offPairs M γ).length ≤ M.m := by
  unfold offPairs
  exact le_trans (List.length_filterMap_le _ _) (by simp)

/-- Off-cycle `Graph` built from `offPairs M γ`. -/
@[expose] noncomputable def offGraph (M : MultiDigraph) (γ : SimpleArcCycle M) :
    Cslib.Algorithms.WordRAM.DFS.Graph :=
  ⟨M.n, adjFromPairs M.n (offPairs M γ)⟩

theorem edge_offGraph_iff (M : MultiDigraph) (γ : SimpleArcCycle M) (u v : Fin M.n) :
    Edge (offGraph M γ).adj u v ↔ M.EdgeOff γ.arcSet u v := by
  change v ∈ adjFromPairs M.n (offPairs M γ) u ↔ _
  rw [mem_adjFromPairs_iff]
  simp only [offPairs, List.mem_filterMap, List.mem_finRange, true_and, MultiDigraph.edgeOff_iff]
  constructor
  · rintro ⟨e, he⟩
    by_cases hmem : e ∈ γ.arcSet
    · simp [hmem] at he
    · simp only [hmem, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
      exact ⟨e, hmem, he.1, he.2⟩
  · rintro ⟨e, hmem, hs, hd⟩
    refine ⟨e, ?_⟩
    simp [hmem, hs, hd]

/-- A list `topo : List (Fin M.n)` is a valid topological ordering of `M_off` iff it is a
permutation of `Fin M.n` and every `M_off`-edge goes strictly forward in `topo`. -/
structure IsTopoOrderOff (M : MultiDigraph) (γ : SimpleArcCycle M)
    (topo : List (Fin M.n)) : Prop where
  nodup : topo.Nodup
  length_eq : topo.length = M.n
  edge_lt : ∀ u v : Fin M.n, M.EdgeOff γ.arcSet u v → topo.idxOf u < topo.idxOf v

theorem IsTopoOrderOff.mem_all {M : MultiDigraph} {γ : SimpleArcCycle M} {topo : List (Fin M.n)}
    (ht : IsTopoOrderOff M γ topo) (v : Fin M.n) : v ∈ topo := by
  have hcard : topo.toFinset.card = Fintype.card (Fin M.n) := by
    rw [List.toFinset_card_of_nodup ht.nodup, ht.length_eq, Fintype.card_fin]
  have huniv : topo.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
  exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ v)

theorem IsTopoOrderOff.acyclic {M : MultiDigraph} {γ : SimpleArcCycle M} {topo : List (Fin M.n)}
    (ht : IsTopoOrderOff M γ topo) : Relation.Acyclic (M.EdgeOff γ.arcSet) := by
  have htr : ∀ {u v}, Relation.TransGen (M.EdgeOff γ.arcSet) u v →
      topo.idxOf u < topo.idxOf v := by
    intro u v h
    induction h with
    | single e => exact ht.edge_lt _ _ e
    | tail _ e ih => exact lt_trans ih (ht.edge_lt _ _ e)
  exact ⟨fun v hv => Nat.lt_irrefl _ (htr hv)⟩

/-- If a nonempty set `S : Finset (Fin M.n)` has the property that every `v ∈ S` has an incoming
`M_off`-arc from some `u ∈ S` (as holds for the unqueued vertices when Kahn's algorithm halts
early), then `M_off` is cyclic. -/
theorem not_acyclic_of_closed_indeg_pos {M : MultiDigraph} {γ : SimpleArcCycle M}
    (S : Finset (Fin M.n)) (hne : S.Nonempty)
    (hin : ∀ v ∈ S, ∃ u ∈ S, M.EdgeOff γ.arcSet u v) :
    ¬Relation.Acyclic (M.EdgeOff γ.arcSet) := by
  classical
  intro hacyc
  obtain ⟨v0, hv0⟩ := hne
  let prev : Fin M.n → Fin M.n := fun v =>
    if h : v ∈ S then (hin v h).choose else v
  have hprev_mem : ∀ v ∈ S, prev v ∈ S := fun v hv => by
    simp only [prev, hv, ↓reduceDIte]; exact (hin v hv).choose_spec.1
  have hprev_edge : ∀ v ∈ S, M.EdgeOff γ.arcSet (prev v) v := fun v hv => by
    simp only [prev, hv, ↓reduceDIte]; exact (hin v hv).choose_spec.2
  have horb_mem : ∀ k, orbitVert prev v0 k ∈ S := by
    intro k; induction k with
    | zero => exact hv0
    | succ k ih => exact hprev_mem _ ih
  have horb_reach : ∀ i j, i < j →
      Relation.TransGen (M.EdgeOff γ.arcSet) (orbitVert prev v0 j) (orbitVert prev v0 i) := by
    intro i j hij
    have hgo : ∀ d, Relation.TransGen (M.EdgeOff γ.arcSet)
        (orbitVert prev v0 (i + 1 + d)) (orbitVert prev v0 i) := by
      intro d; induction d with
      | zero => exact .single (hprev_edge _ (horb_mem i))
      | succ d ih =>
        have hstep : M.EdgeOff γ.arcSet (orbitVert prev v0 (i + 1 + d + 1))
            (orbitVert prev v0 (i + 1 + d)) := hprev_edge _ (horb_mem _)
        exact .head hstep ih
    have hjeq : j = i + 1 + (j - i - 1) := by omega
    rw [hjeq]; exact hgo (j - i - 1)
  obtain ⟨t, _, _, s, hst, hrep⟩ := exists_orbit_repeat prev v0
  have hcyc := horb_reach s t hst
  rw [← hrep] at hcyc
  exact hacyc.irrefl _ hcyc

/-! ### Part 3: Exact DP table specifications and `O(L)` sweep equivalence -/

/-- Exact specification of the `+1`-encoded `maxI1` table:
`maxI1 v` is `0` if no cycle vertex reaches `v` via a nonempty `M_off`-path, and otherwise equals
`1 + max { i < L | γ.verts i ⇝⁺_{M_off} v }`. -/
@[expose] def IsMaxI1Table (M : MultiDigraph) (γ : SimpleArcCycle M) (maxI1 : Fin M.n → ℕ) : Prop :=
  (∀ v, maxI1 v ≤ γ.len) ∧
  (∀ v (i : Fin γ.len), Relation.TransGen (M.EdgeOff γ.arcSet) (γ.verts i) v →
    i.val + 1 ≤ maxI1 v) ∧
  (∀ v, 0 < maxI1 v →
    ∃ i : Fin γ.len, maxI1 v = i.val + 1 ∧ Relation.TransGen (M.EdgeOff γ.arcSet) (γ.verts i) v)

/-- Exact specification of the `+1`-encoded `maxJ1` table:
`maxJ1 v` is `0` if `v` reaches no cycle vertex via a nonempty `M_off`-path, and otherwise equals
`1 + max { j < L | v ⇝⁺_{M_off} γ.verts j }`. -/
@[expose] def IsMaxJ1Table (M : MultiDigraph) (γ : SimpleArcCycle M) (maxJ1 : Fin M.n → ℕ) : Prop :=
  (∀ v, maxJ1 v ≤ γ.len) ∧
  (∀ v (j : Fin γ.len), Relation.TransGen (M.EdgeOff γ.arcSet) v (γ.verts j) →
    j.val + 1 ≤ maxJ1 v) ∧
  (∀ v, 0 < maxJ1 v →
    ∃ j : Fin γ.len, maxJ1 v = j.val + 1 ∧ Relation.TransGen (M.EdgeOff γ.arcSet) v (γ.verts j))

/-- Exact specification of the `minJ` table (sentinel `γ.len` for unreachable):
`minJ v` is `γ.len` if `v` reaches no cycle vertex via a nonempty `M_off`-path, and otherwise equals
`min { j < L | v ⇝⁺_{M_off} γ.verts j }`. -/
@[expose] def IsMinJTable (M : MultiDigraph) (γ : SimpleArcCycle M) (minJ : Fin M.n → ℕ) : Prop :=
  (∀ v, minJ v ≤ γ.len) ∧
  (∀ v (j : Fin γ.len), Relation.TransGen (M.EdgeOff γ.arcSet) v (γ.verts j) →
    minJ v ≤ j.val) ∧
  (∀ v, minJ v < γ.len →
    ∃ j : Fin γ.len, minJ v = j.val ∧ Relation.TransGen (M.EdgeOff γ.arcSet) v (γ.verts j))

/-- `+1`-encoded cycle vertex index (`i + 1` if `v = γ.verts i`, else `0`). -/
@[expose] def cycIdx1 {M : MultiDigraph} (γ : SimpleArcCycle M) (v : Fin M.n) : ℕ :=
  ((List.finRange γ.len).find? (fun i => decide (γ.verts i = v))).elim 0 (fun i => i.val + 1)

theorem cycIdx1_verts {M : MultiDigraph} (γ : SimpleArcCycle M) (i : Fin γ.len) :
    cycIdx1 γ (γ.verts i) = i.val + 1 := by
  dsimp only [cycIdx1]
  have hmem : i ∈ List.finRange γ.len := List.mem_finRange i
  cases hf : (List.finRange γ.len).find? (fun j => decide (γ.verts j = γ.verts i)) with
  | none =>
    have hnone := List.find?_eq_none.mp hf i hmem
    simp at hnone
  | some j =>
    have hsat := List.find?_some hf
    simp only [decide_eq_true_eq] at hsat
    have hji : j = i := γ.verts_inj hsat
    subst hji; rfl

theorem cycIdx1_eq_zero_of_not_mem {M : MultiDigraph} (γ : SimpleArcCycle M) {v : Fin M.n}
    (hv : ∀ i : Fin γ.len, γ.verts i ≠ v) : cycIdx1 γ v = 0 := by
  dsimp only [cycIdx1]
  have hnone : (List.finRange γ.len).find? (fun j => decide (γ.verts j = v)) = none :=
    List.find?_eq_none.mpr fun j _ => by simp [hv j]
  rw [hnone]; rfl

theorem cycIdx1_pos_iff {M : MultiDigraph} (γ : SimpleArcCycle M) (v : Fin M.n) :
    0 < cycIdx1 γ v ↔ ∃ i : Fin γ.len, γ.verts i = v ∧ cycIdx1 γ v = i.val + 1 := by
  constructor
  · intro hpos
    by_cases hex : ∃ i : Fin γ.len, γ.verts i = v
    · obtain ⟨i, hi⟩ := hex; exact ⟨i, hi, hi ▸ cycIdx1_verts γ i⟩
    · push Not at hex; rw [cycIdx1_eq_zero_of_not_mem γ hex] at hpos; omega
  · rintro ⟨i, _, heq⟩; omega

/-- Forward DP recurrence characterizes `IsMaxI1Table` on any topological ordering of `M_off`. -/
theorem isMaxI1Table_of_recurrence {M : MultiDigraph} {γ : SimpleArcCycle M}
    {topo : List (Fin M.n)} (ht : IsTopoOrderOff M γ topo) {maxI1 : Fin M.n → ℕ}
    (hrec : ∀ v : Fin M.n, maxI1 v ≤ γ.len ∧
      (∀ u, M.EdgeOff γ.arcSet u v → max (maxI1 u) (cycIdx1 γ u) ≤ maxI1 v) ∧
      (0 < maxI1 v → ∃ u, M.EdgeOff γ.arcSet u v ∧ maxI1 v ≤ max (maxI1 u) (cycIdx1 γ u))) :
    IsMaxI1Table M γ maxI1 := by
  have hle_all : ∀ v, maxI1 v ≤ γ.len := fun v => (hrec v).1
  have hcomplete : ∀ {u v}, Relation.TransGen (M.EdgeOff γ.arcSet) u v →
      ∀ i : Fin γ.len, u = γ.verts i → i.val + 1 ≤ maxI1 v := by
    intro u v htr
    induction htr with
    | single e =>
      intro i rfl
      have h1 := (hrec _).2.1 _ e
      rw [cycIdx1_verts] at h1; omega
    | tail _ e ih =>
      intro i rfl
      have h1 := ih i rfl
      have h2 := (hrec _).2.1 _ e
      omega
  have hsound : ∀ r (v : Fin M.n), topo.idxOf v = r → 0 < maxI1 v →
      ∃ i : Fin γ.len, maxI1 v = i.val + 1 ∧
        Relation.TransGen (M.EdgeOff γ.arcSet) (γ.verts i) v := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro v hidx hpos
      obtain ⟨u, huv, hle⟩ := (hrec v).2.2 hpos
      have hlt : topo.idxOf u < r := hidx ▸ ht.edge_lt u v huv
      by_cases h1 : maxI1 v ≤ cycIdx1 γ u
      · have hcpos : 0 < cycIdx1 γ u := by omega
        obtain ⟨i, hi_eq, hci⟩ := (cycIdx1_pos_iff γ u).mp hcpos
        have hback := hcomplete (.single huv) i hi_eq.symm
        exact ⟨i, by omega, hi_eq ▸ .single huv⟩
      · have h2 : maxI1 v ≤ maxI1 u := by omega
        obtain ⟨i, hi_val, hi_tr⟩ := ih (topo.idxOf u) hlt u rfl (by omega)
        have htr_v : Relation.TransGen (M.EdgeOff γ.arcSet) (γ.verts i) v := hi_tr.tail huv
        have hback := hcomplete htr_v i rfl
        exact ⟨i, by omega, htr_v⟩
  exact ⟨hle_all, fun v i htr => hcomplete htr i rfl,
    fun v hpos => hsound (topo.idxOf v) v rfl hpos⟩

/-- Reverse DP recurrence characterizes `IsMaxJ1Table` on any topological ordering of `M_off`. -/
theorem isMaxJ1Table_of_recurrence {M : MultiDigraph} {γ : SimpleArcCycle M}
    {topo : List (Fin M.n)} (ht : IsTopoOrderOff M γ topo) {maxJ1 : Fin M.n → ℕ}
    (hrec : ∀ u : Fin M.n, maxJ1 u ≤ γ.len ∧
      (∀ v, M.EdgeOff γ.arcSet u v → max (maxJ1 v) (cycIdx1 γ v) ≤ maxJ1 u) ∧
      (0 < maxJ1 u → ∃ v, M.EdgeOff γ.arcSet u v ∧ maxJ1 u ≤ max (maxJ1 v) (cycIdx1 γ v))) :
    IsMaxJ1Table M γ maxJ1 := by
  have hle_all : ∀ v, maxJ1 v ≤ γ.len := fun v => (hrec v).1
  have hcomplete : ∀ {u v}, Relation.TransGen (M.EdgeOff γ.arcSet) u v →
      ∀ j : Fin γ.len, v = γ.verts j → j.val + 1 ≤ maxJ1 u := by
    intro u v htr
    induction htr using Relation.TransGen.head_induction_on with
    | single e =>
      intro j rfl
      have h1 := (hrec _).2.1 _ e
      rw [cycIdx1_verts] at h1; omega
    | head e _ ih =>
      intro j rfl
      have h1 := ih j rfl
      have h2 := (hrec _).2.1 _ e
      omega
  have hsound : ∀ r (u : Fin M.n), M.n - 1 - topo.idxOf u = r → 0 < maxJ1 u →
      ∃ j : Fin γ.len, maxJ1 u = j.val + 1 ∧
        Relation.TransGen (M.EdgeOff γ.arcSet) u (γ.verts j) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro u hidx hpos
      obtain ⟨v, huv, hle⟩ := (hrec u).2.2 hpos
      have hv_lt : topo.idxOf v < M.n := by
        have h := List.idxOf_lt_length_of_mem (ht.mem_all v); rw [ht.length_eq] at h; exact h
      have hu_lt : topo.idxOf u < topo.idxOf v := ht.edge_lt u v huv
      have hlt_r : M.n - 1 - topo.idxOf v < r := by omega
      by_cases h1 : maxJ1 u ≤ cycIdx1 γ v
      · have hcpos : 0 < cycIdx1 γ v := by omega
        obtain ⟨j, hj_eq, hcj⟩ := (cycIdx1_pos_iff γ v).mp hcpos
        have hback := hcomplete (.single huv) j hj_eq.symm
        exact ⟨j, by omega, hj_eq ▸ .single huv⟩
      · have h2 : maxJ1 u ≤ maxJ1 v := by omega
        obtain ⟨j, hj_val, hj_tr⟩ := ih (M.n - 1 - topo.idxOf v) hlt_r v rfl (by omega)
        have htr_u : Relation.TransGen (M.EdgeOff γ.arcSet) u (γ.verts j) := .head huv hj_tr
        have hback := hcomplete htr_u j rfl
        exact ⟨j, by omega, htr_u⟩
  exact ⟨hle_all, fun v j htr => hcomplete htr j rfl,
    fun u hpos => hsound (M.n - 1 - topo.idxOf u) u rfl hpos⟩

/-- Reverse DP recurrence characterizes `IsMinJTable` on any topological ordering of `M_off`. -/
theorem isMinJTable_of_recurrence {M : MultiDigraph} {γ : SimpleArcCycle M}
    {topo : List (Fin M.n)} (ht : IsTopoOrderOff M γ topo) {minJ : Fin M.n → ℕ}
    (hrec : ∀ u : Fin M.n, minJ u ≤ γ.len ∧
      (∀ v, M.EdgeOff γ.arcSet u v →
        minJ u ≤ if 0 < cycIdx1 γ v then min (minJ v) (cycIdx1 γ v - 1) else minJ v) ∧
      (minJ u < γ.len → ∃ v, M.EdgeOff γ.arcSet u v ∧
        (if 0 < cycIdx1 γ v then min (minJ v) (cycIdx1 γ v - 1) else minJ v) ≤ minJ u)) :
    IsMinJTable M γ minJ := by
  have hle_all : ∀ v, minJ v ≤ γ.len := fun v => (hrec v).1
  have hcomplete : ∀ {u v}, Relation.TransGen (M.EdgeOff γ.arcSet) u v →
      ∀ j : Fin γ.len, v = γ.verts j → minJ u ≤ j.val := by
    intro u v htr
    induction htr using Relation.TransGen.head_induction_on with
    | single e =>
      intro j rfl
      have h1 := (hrec _).2.1 _ e
      rw [cycIdx1_verts] at h1
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel] at h1
      exact le_trans h1 (min_le_right _ _)
    | head e _ ih =>
      intro j rfl
      have h1 := ih j rfl
      have h2 := (hrec _).2.1 _ e
      split_ifs at h2 <;> omega
  have hsound : ∀ r (u : Fin M.n), M.n - 1 - topo.idxOf u = r → minJ u < γ.len →
      ∃ j : Fin γ.len, minJ u = j.val ∧
        Relation.TransGen (M.EdgeOff γ.arcSet) u (γ.verts j) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro u hidx hlt
      obtain ⟨v, huv, hle⟩ := (hrec u).2.2 hlt
      have hv_lt : topo.idxOf v < M.n := by
        have h := List.idxOf_lt_length_of_mem (ht.mem_all v); rw [ht.length_eq] at h; exact h
      have hu_lt : topo.idxOf u < topo.idxOf v := ht.edge_lt u v huv
      have hlt_r : M.n - 1 - topo.idxOf v < r := by omega
      by_cases hcpos : 0 < cycIdx1 γ v
      · rw [ite_eq_left hcpos] at hle
        by_cases h1 : cycIdx1 γ v - 1 ≤ minJ u
        · obtain ⟨j, hj_eq, hcj⟩ := (cycIdx1_pos_iff γ v).mp hcpos
          have hback := hcomplete (.single huv) j hj_eq.symm
          exact ⟨j, by omega, hj_eq ▸ .single huv⟩
        · have h2 : minJ v ≤ minJ u := by omega
          obtain ⟨j, hj_val, hj_tr⟩ := ih (M.n - 1 - topo.idxOf v) hlt_r v rfl (by omega)
          have htr_u : Relation.TransGen (M.EdgeOff γ.arcSet) u (γ.verts j) := .head huv hj_tr
          have hback := hcomplete htr_u j rfl
          exact ⟨j, by omega, htr_u⟩
      · rw [ite_eq_right hcpos] at hle
        obtain ⟨j, hj_val, hj_tr⟩ := ih (M.n - 1 - topo.idxOf v) hlt_r v rfl (by omega)
        have htr_u : Relation.TransGen (M.EdgeOff γ.arcSet) u (γ.verts j) := .head huv hj_tr
        have hback := hcomplete htr_u j rfl
        exact ⟨j, by omega, htr_u⟩
  exact ⟨hle_all, fun v j htr => hcomplete htr j rfl,
    fun u hlt => hsound (M.n - 1 - topo.idxOf u) u rfl hlt⟩

/-- **Exact equivalence between `IsFeedbackArc M (γ.arcs k)` and the two `O(L)` sweeps over
`maxI1`, `maxJ1`, `minJ`** (assuming `M_off` is acyclic). -/
theorem isFeedbackArc_iff_dp_sweep {M : MultiDigraph} {γ : SimpleArcCycle M}
    (hoff : Relation.Acyclic (M.EdgeOff γ.arcSet))
    {maxI1 maxJ1 minJ : Fin M.n → ℕ}
    (hI : IsMaxI1Table M γ maxI1) (hJmax : IsMaxJ1Table M γ maxJ1) (hJmin : IsMinJTable M γ minJ)
    (lastBadJ1 : ℕ)
    (hlast : (∀ j : Fin γ.len, j.val + 1 < maxI1 (γ.verts j) → j.val + 1 ≤ lastBadJ1) ∧
      (0 < lastBadJ1 → ∃ j : Fin γ.len, lastBadJ1 = j.val + 1 ∧ j.val + 1 < maxI1 (γ.verts j)))
    (k : Fin γ.len) :
    IsFeedbackArc M (γ.arcs k) ↔
      (∀ i : Fin γ.len, i.val ≤ k.val → maxJ1 (γ.verts i) ≤ k.val + 1) ∧
      (∀ i : Fin γ.len, i.val ≤ k.val → i.val ≤ minJ (γ.verts i)) ∧
      lastBadJ1 ≤ k.val + 1 := by
  rw [isFeedbackArc_iff_not_killed γ hoff k]
  rw [isKilledByOffPath_iff]
  have h1 : (∃ i j : Fin γ.len, i.val ≤ k.val ∧ k.val < j.val ∧
      Relation.TransGen (M.EdgeOff γ.arcSet) (γ.verts i) (γ.verts j)) ↔
      ¬(∀ i : Fin γ.len, i.val ≤ k.val → maxJ1 (γ.verts i) ≤ k.val + 1) := by
    push Not
    constructor
    · rintro ⟨i, j, hik, hkj, htr⟩
      have hle := hJmax.2.1 (γ.verts i) j htr
      exact ⟨i, hik, by omega⟩
    · rintro ⟨i, hik, hgt⟩
      obtain ⟨j, hj_eq, htr⟩ := hJmax.2.2 (γ.verts i) (by omega)
      exact ⟨i, j, hik, by omega, htr⟩
  have h2 : (∃ i j : Fin γ.len, i.val ≤ k.val ∧ j.val < i.val ∧
      Relation.TransGen (M.EdgeOff γ.arcSet) (γ.verts i) (γ.verts j)) ↔
      ¬(∀ i : Fin γ.len, i.val ≤ k.val → i.val ≤ minJ (γ.verts i)) := by
    push Not
    constructor
    · rintro ⟨i, j, hik, hji, htr⟩
      have hle := hJmin.2.1 (γ.verts i) j htr
      exact ⟨i, hik, by omega⟩
    · rintro ⟨i, hik, hlt⟩
      obtain ⟨j, hj_eq, htr⟩ := hJmin.2.2 (γ.verts i) (by have := i.isLt; omega)
      exact ⟨i, j, hik, by omega, htr⟩
  have h3 : (∃ i j : Fin γ.len, k.val < j.val ∧ j.val < i.val ∧
      Relation.TransGen (M.EdgeOff γ.arcSet) (γ.verts i) (γ.verts j)) ↔
      ¬(lastBadJ1 ≤ k.val + 1) := by
    push Not
    constructor
    · rintro ⟨i, j, hkj, hji, htr⟩
      have hle := hI.2.1 (γ.verts j) i htr
      have hlb := hlast.1 j (by omega)
      omega
    · intro hgt
      obtain ⟨j, hj_eq, hj_bad⟩ := hlast.2 (by omega)
      obtain ⟨i, hi_eq, htr⟩ := hI.2.2 (γ.verts j) (by omega)
      exact ⟨i, j, by omega, by omega, htr⟩
  rw [h1, h2, h3]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> by_contra hc
    · exact h (Or.inl hc)
    · exact h (Or.inr (Or.inl hc))
    · exact h (Or.inr (Or.inr hc))
  · rintro ⟨ha, hb, hc⟩ (h | h | h)
    · exact h ha
    · exact h hb
    · exact h hc

end Papers.arxiv_2605_13074
