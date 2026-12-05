module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Júlia Baligács, Jan Hązła, Lena Volk,
   "Randomization Helps in Online Graph Exploration: Breaking the Deterministic Lower Bound on
   Cycles", arXiv:2607.11203, https://arxiv.org/abs/2607.11203. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11203.Model

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

/-!
# Walk-Cut Parity, Prefix-Suffix Splitting, and Execution Indistinguishability

Shared combinatorial lemmas for the Section 4 lower-bound proofs of `arXiv:2607.11203`:

* `walkEdgeCount` and Boolean vertex-cut parity (`walkCutCrossings`, `walkCutCrossings_parity`,
  `walkCutCrossings_ge_two_of_mem_support`, `walkCutCrossings_eq_sum`).
* Prefix/suffix walk decomposition (`det_walk_split`) of any deterministic exploration algorithm
  `DetCycleAlg` at an arbitrary intermediate step `k ≤ det.stopTime Γ`.
* Cross-cycle execution indistinguishability (`SameExec`, `localView_eq_of_sameExec`,
  `sameExec_run_of_agree`).
* Measurability of execution states (`measurable_run_state`) for arbitrary `RandCycleAlg`.
-/

public section

namespace Papers.arxiv_2607_11203

universe u

/-! ### Walk edge counts and Boolean vertex-cut parity -/

/-- Number of times a walk `q` on `Γ` traverses `Γ.cycleEdge i`. -/
def walkEdgeCount (Γ : WeightedCycle) {u v : Fin Γ.numVertices}
    (q : Γ.graph.Walk u v) (i : Fin Γ.numVertices) : ℕ :=
  q.edges.count (Γ.cycleEdge i)

/-- Explicit formula for `walkEdgeCount`. -/
theorem walkEdgeCount_eq (Γ : WeightedCycle) {u v : Fin Γ.numVertices}
    (q : Γ.graph.Walk u v) (i : Fin Γ.numVertices) :
    walkEdgeCount Γ q i = q.edges.count (Γ.cycleEdge i) := by rfl

/-- The empty walk traverses every edge zero times. -/
@[simp]
theorem walkEdgeCount_nil (Γ : WeightedCycle) (u i : Fin Γ.numVertices) :
    walkEdgeCount Γ (.nil : Γ.graph.Walk u u) i = 0 := by
  simp [walkEdgeCount]

/-- Copying endpoints preserves `walkEdgeCount`. -/
@[simp]
theorem walkEdgeCount_copy (Γ : WeightedCycle) {u v u' v' : Fin Γ.numVertices}
    (q : Γ.graph.Walk u v) (hu : u = u') (hv : v = v') (i : Fin Γ.numVertices) :
    walkEdgeCount Γ (q.copy hu hv) i = walkEdgeCount Γ q i := by
  simp [walkEdgeCount, SimpleGraph.Walk.edges_copy]

/-- `walkEdgeCount` is additive under walk concatenation. -/
theorem walkEdgeCount_append (Γ : WeightedCycle) {u v w : Fin Γ.numVertices}
    (p : Γ.graph.Walk u v) (q : Γ.graph.Walk v w) (i : Fin Γ.numVertices) :
    walkEdgeCount Γ (p.append q) i = walkEdgeCount Γ p i + walkEdgeCount Γ q i := by
  simp [walkEdgeCount, SimpleGraph.Walk.edges_append, List.count_append]

/-- Weighted walk length equals the sum of edge traversal counts times edge weights. -/
theorem walkLength_eq_sum_walkEdgeCount (Γ : WeightedCycle) {u v : Fin Γ.numVertices}
    (q : Γ.graph.Walk u v) :
    SimpleGraph.walkLength Γ.weight q =
      ∑ i : Fin Γ.numVertices, (walkEdgeCount Γ q i : ℝ) * Γ.edgeWeight i := by
  induction q with
  | nil => simp [walkEdgeCount]
  | @cons a b c hab q ih =>
    rw [SimpleGraph.walkLength_cons, ih]
    obtain ⟨i₀, hi₀, huniq⟩ := Γ.existsUnique_cycleEdge_of_adj hab
    have hcount : ∀ i : Fin Γ.numVertices,
        (walkEdgeCount Γ (.cons hab q) i : ℝ) =
          (if i = i₀ then 1 else 0) + (walkEdgeCount Γ q i : ℝ) := by
      intro i
      simp only [walkEdgeCount, SimpleGraph.Walk.edges_cons, List.count_cons]
      by_cases hi : i = i₀
      · subst hi; simp [hi₀, add_comm]
      · have hne : s(a, b) ≠ Γ.cycleEdge i := fun h ↦ hi (huniq i h.symm)
        simp [hi, beq_eq_false_iff_ne.mpr hne]
    calc Γ.weight s(a, b) +
          ∑ i : Fin Γ.numVertices, (walkEdgeCount Γ q i : ℝ) * Γ.edgeWeight i
        = Γ.edgeWeight i₀ +
          ∑ i : Fin Γ.numVertices, (walkEdgeCount Γ q i : ℝ) * Γ.edgeWeight i := by
          rw [Γ.edgeWeight_eq, hi₀]
      _ = ∑ i : Fin Γ.numVertices,
            ((if i = i₀ then (1 : ℝ) else 0) * Γ.edgeWeight i +
              (walkEdgeCount Γ q i : ℝ) * Γ.edgeWeight i) := by
          rw [Finset.sum_add_distrib]; simp
      _ = ∑ i : Fin Γ.numVertices,
            (walkEdgeCount Γ (.cons hab q) i : ℝ) * Γ.edgeWeight i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hcount i, add_mul]

/-- Number of edges in a walk crossing a Boolean vertex cut `P`. -/
def walkCutCrossings {V : Type*} {G : SimpleGraph V} {u v : V}
    (P : V → Bool) : G.Walk u v → ℕ
  | .nil => 0
  | .cons (v := b) _ q => (if P u != P b then 1 else 0) + walkCutCrossings P q

/-- Parity of cut crossings equals whether endpoints lie on opposite sides of the cut. -/
theorem walkCutCrossings_parity {V : Type*} {G : SimpleGraph V}
    (P : V → Bool) {u v : V} (q : G.Walk u v) :
    walkCutCrossings P q % 2 = if P u != P v then 1 else 0 := by
  induction q with
  | nil => simp [walkCutCrossings]
  | @cons a b c _ q ih =>
    simp only [walkCutCrossings]
    cases ha : P a <;> cases hb : P b <;> cases hc : P c <;> simp_all <;> omega

/-- A walk starting and ending on the `false` side of `P` that visits a `true` vertex crosses `P`
at least twice. -/
theorem walkCutCrossings_ge_two_of_mem_support {V : Type*} {G : SimpleGraph V}
    (P : V → Bool) {u v w : V} (q : G.Walk u v) (hu : P u = false) (hv : P v = false)
    (hw_supp : w ∈ q.support) (hw : P w = true) :
    2 ≤ walkCutCrossings P q := by
  have hpos : 0 < walkCutCrossings P q := by
    induction q with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw_supp
      subst hw_supp; simp [hu] at hw
    | @cons a b c _ q ih =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw_supp
      rcases hw_supp with rfl | hmem
      · simp [hu] at hw
      · by_cases hb : P b = false
        · have := ih hb hv hmem
          simp only [walkCutCrossings]; omega
        · have hb' : P b = true := Bool.eq_true_of_not_eq_false hb
          simp [walkCutCrossings, hu, hb']
  have hpar := walkCutCrossings_parity P q
  rw [hu, hv] at hpar
  simp at hpar
  omega

/-- Cut crossings equal the sum of `walkEdgeCount` over cycle edges crossing `P`. -/
theorem walkCutCrossings_eq_sum (Γ : WeightedCycle) (P : Fin Γ.numVertices → Bool)
    {u v : Fin Γ.numVertices} (q : Γ.graph.Walk u v) :
    walkCutCrossings P q =
      ∑ i ∈ Finset.univ.filter
          (fun i : Fin Γ.numVertices ↦ (P (Γ.start + i) != P (Γ.start + i + 1)) = true),
        walkEdgeCount Γ q i := by
  induction q with
  | nil => simp [walkCutCrossings, walkEdgeCount]
  | @cons a b c hab q ih =>
    simp only [walkCutCrossings, ih]
    obtain ⟨i₀, hi₀, huniq⟩ := Γ.existsUnique_cycleEdge_of_adj hab
    have hcount : ∀ i : Fin Γ.numVertices,
        walkEdgeCount Γ (.cons hab q) i =
          (if i = i₀ then 1 else 0) + walkEdgeCount Γ q i := by
      intro i
      simp only [walkEdgeCount, SimpleGraph.Walk.edges_cons, List.count_cons]
      by_cases hi : i = i₀
      · subst hi; simp [hi₀, add_comm]
      · have hne : s(a, b) ≠ Γ.cycleEdge i := fun h ↦ hi (huniq i h.symm)
        simp [hi, beq_eq_false_iff_ne.mpr hne]
    have hsym : (P a != P b) = (P (Γ.start + i₀) != P (Γ.start + i₀ + 1)) := by
      rw [Γ.cycleEdge_eq, Sym2.eq_iff] at hi₀
      rcases hi₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]
      · rw [← h1, ← h2]; cases P (Γ.start + i₀) <;> cases P (Γ.start + i₀ + 1) <;> rfl
    set S := Finset.univ.filter
      (fun i : Fin Γ.numVertices ↦ (P (Γ.start + i) != P (Γ.start + i + 1)) = true)
    have hsum_eq : ∑ i ∈ S, walkEdgeCount Γ (.cons hab q) i =
        (∑ i ∈ S, if i = i₀ then 1 else 0) + ∑ i ∈ S, walkEdgeCount Γ q i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hcount i
    rw [hsum_eq, hsym]
    congr 1
    simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and, S]

/-! ### Prefix/suffix walk splitting for `ExecState.run` -/

/-- Endpoint obtained by applying a reverse-chronological move list starting from `u`. -/
def shiftVert (Γ : WeightedCycle) (u : Fin Γ.numVertices) : List Dir → Fin Γ.numVertices
  | [] => u
  | .plus :: rest => shiftVert Γ u rest + 1
  | .minus :: rest => shiftVert Γ u rest - 1

theorem endVert_append (Γ : WeightedCycle) (suf pre : List Dir) :
    ExecState.endVert Γ (suf ++ pre) = shiftVert Γ (ExecState.endVert Γ pre) suf := by
  induction suf with
  | nil => rfl
  | cons d rest ih =>
    cases d <;>
      simp [List.cons_append, ExecState.endVert_cons_plus, ExecState.endVert_cons_minus,
        shiftVert, ih]

/-- Walk starting at `u` tracing a reverse-chronological move list. -/
def walkFromMoves (Γ : WeightedCycle) (u : Fin Γ.numVertices) :
    (moves : List Dir) → Γ.graph.Walk u (shiftVert Γ u moves)
  | [] => .nil
  | .plus :: rest =>
    (walkFromMoves Γ u rest).append (Γ.adj_add_one (shiftVert Γ u rest)).toWalk
  | .minus :: rest =>
    (walkFromMoves Γ u rest).append (Γ.adj_sub_one (shiftVert Γ u rest)).toWalk

theorem edges_walkOfMoves_append (Γ : WeightedCycle) (suf pre : List Dir) :
    (ExecState.walkOfMoves Γ (suf ++ pre)).edges =
      (ExecState.walkOfMoves Γ pre).edges ++
        (walkFromMoves Γ (ExecState.endVert Γ pre) suf).edges := by
  induction suf with
  | nil =>
    change (ExecState.walkOfMoves Γ pre).edges = (ExecState.walkOfMoves Γ pre).edges ++ []
    simp
  | cons d rest ih =>
    cases d with
    | plus =>
      rw [List.cons_append, ExecState.edges_walkOfMoves_cons_plus, ih, endVert_append]
      change _ = (ExecState.walkOfMoves Γ pre).edges ++
        ((walkFromMoves Γ (ExecState.endVert Γ pre) rest).append
          (Γ.adj_add_one (shiftVert Γ (ExecState.endVert Γ pre) rest)).toWalk).edges
      rw [SimpleGraph.Walk.edges_append]
      change _ = (ExecState.walkOfMoves Γ pre).edges ++
        ((walkFromMoves Γ (ExecState.endVert Γ pre) rest).edges ++
          [s(shiftVert Γ (ExecState.endVert Γ pre) rest,
            shiftVert Γ (ExecState.endVert Γ pre) rest + 1)])
      rw [List.append_assoc]
    | minus =>
      rw [List.cons_append, ExecState.edges_walkOfMoves_cons_minus, ih, endVert_append]
      change _ = (ExecState.walkOfMoves Γ pre).edges ++
        ((walkFromMoves Γ (ExecState.endVert Γ pre) rest).append
          (Γ.adj_sub_one (shiftVert Γ (ExecState.endVert Γ pre) rest)).toWalk).edges
      rw [SimpleGraph.Walk.edges_append]
      change _ = (ExecState.walkOfMoves Γ pre).edges ++
        ((walkFromMoves Γ (ExecState.endVert Γ pre) rest).edges ++
          [s(shiftVert Γ (ExecState.endVert Γ pre) rest,
            shiftVert Γ (ExecState.endVert Γ pre) rest - 1)])
      rw [List.append_assoc]

theorem mem_support_walkOfMoves_append (Γ : WeightedCycle) (suf pre : List Dir)
    (v : Fin Γ.numVertices) :
    v ∈ (ExecState.walkOfMoves Γ (suf ++ pre)).support ↔
      v ∈ (ExecState.walkOfMoves Γ pre).support ∨
        v ∈ (walkFromMoves Γ (ExecState.endVert Γ pre) suf).support := by
  induction suf with
  | nil =>
    change v ∈ (ExecState.walkOfMoves Γ pre).support ↔
      v ∈ (ExecState.walkOfMoves Γ pre).support ∨
        v ∈ (SimpleGraph.Walk.nil : Γ.graph.Walk _ _).support
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
    constructor
    · exact Or.inl
    · rintro (h | rfl)
      · exact h
      · exact SimpleGraph.Walk.end_mem_support _
  | cons d rest ih =>
    cases d with
    | plus =>
      rw [List.cons_append, ExecState.mem_support_walkOfMoves_cons_plus, ih, endVert_append]
      change (v ∈ (ExecState.walkOfMoves Γ pre).support ∨
          v ∈ (walkFromMoves Γ (ExecState.endVert Γ pre) rest).support) ∨
          v = shiftVert Γ (ExecState.endVert Γ pre) rest + 1 ↔
        v ∈ (ExecState.walkOfMoves Γ pre).support ∨
          v ∈ ((walkFromMoves Γ (ExecState.endVert Γ pre) rest).append
            (Γ.adj_add_one (shiftVert Γ (ExecState.endVert Γ pre) rest)).toWalk).support
      rw [SimpleGraph.Walk.mem_support_append_iff]
      change _ ↔ v ∈ (ExecState.walkOfMoves Γ pre).support ∨
        (v ∈ (walkFromMoves Γ (ExecState.endVert Γ pre) rest).support ∨
          v ∈ [shiftVert Γ (ExecState.endVert Γ pre) rest,
            shiftVert Γ (ExecState.endVert Γ pre) rest + 1])
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h | h) | rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (h | (h | rfl | rfl))
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inr (SimpleGraph.Walk.end_mem_support _))
        · exact Or.inr rfl
    | minus =>
      rw [List.cons_append, ExecState.mem_support_walkOfMoves_cons_minus, ih, endVert_append]
      change (v ∈ (ExecState.walkOfMoves Γ pre).support ∨
          v ∈ (walkFromMoves Γ (ExecState.endVert Γ pre) rest).support) ∨
          v = shiftVert Γ (ExecState.endVert Γ pre) rest - 1 ↔
        v ∈ (ExecState.walkOfMoves Γ pre).support ∨
          v ∈ ((walkFromMoves Γ (ExecState.endVert Γ pre) rest).append
            (Γ.adj_sub_one (shiftVert Γ (ExecState.endVert Γ pre) rest)).toWalk).support
      rw [SimpleGraph.Walk.mem_support_append_iff]
      change _ ↔ v ∈ (ExecState.walkOfMoves Γ pre).support ∨
        (v ∈ (walkFromMoves Γ (ExecState.endVert Γ pre) rest).support ∨
          v ∈ [shiftVert Γ (ExecState.endVert Γ pre) rest,
            shiftVert Γ (ExecState.endVert Γ pre) rest - 1])
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h | h) | rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (h | (h | rfl | rfl))
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inr (SimpleGraph.Walk.end_mem_support _))
        · exact Or.inr rfl

theorem pastMoves_run_exists_append (decide : LocalView → List Dir → Action)
    (Γ : WeightedCycle) {k m : ℕ} (hkm : k ≤ m) :
    ∃ suf : List Dir,
      (ExecState.run decide Γ m).pastMoves = suf ++ (ExecState.run decide Γ k).pastMoves := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction d with
  | zero => exact ⟨[], rfl⟩
  | succ d ih =>
    obtain ⟨suf, hsuf⟩ := ih
    rw [← Nat.add_assoc, ExecState.run_succ]
    set st := ExecState.run decide Γ (k + d)
    by_cases hh : st.halted = true
    · rw [ExecState.step_of_halted _ _ hh]; exact ⟨suf, hsuf⟩
    · have hhf : st.halted = false := Bool.eq_false_iff.mpr hh
      cases hact : decide (ExecState.localView Γ st) st.pastMoves with
      | stop =>
        rw [ExecState.step_of_stop _ _ hhf hact]; exact ⟨suf, hsuf⟩
      | stepPlus =>
        rw [ExecState.step_of_stepPlus _ _ hhf hact]
        exact ⟨.plus :: suf, by simp [hsuf]⟩
      | stepMinus =>
        rw [ExecState.step_of_stepMinus _ _ hhf hact]
        exact ⟨.minus :: suf, by simp [hsuf]⟩

/-- Splitting the full exploration walk of `det` on `Γ` at step `k ≤ det.stopTime Γ` into the
prefix walk up to step `k` and a suffix walk from `(run k).cur` back to `Γ.start`. -/
theorem det_walk_split (det : DetCycleAlg) (Γ : WeightedCycle) {k : ℕ}
    (hk : k ≤ det.stopTime Γ) :
    ∃ sufWalk : Γ.graph.Walk (ExecState.run det.decide Γ k).cur Γ.start,
      (∀ i : Fin Γ.numVertices,
        walkEdgeCount Γ (det.walk Γ) i =
          walkEdgeCount Γ (ExecState.walkOfMoves Γ (ExecState.run det.decide Γ k).pastMoves) i +
            walkEdgeCount Γ sufWalk i) ∧
      (∀ v : Fin Γ.numVertices,
        v ∈ (ExecState.walkOfMoves Γ (ExecState.run det.decide Γ k).pastMoves).support ∨
          v ∈ sufWalk.support) := by
  obtain ⟨suf, hsuf⟩ := pastMoves_run_exists_append det.decide Γ hk
  have hcur : ExecState.endVert Γ (ExecState.run det.decide Γ k).pastMoves =
      (ExecState.run det.decide Γ k).cur :=
    (ExecState.cur_eq_endVert_run det.decide Γ k).symm
  have hend : shiftVert Γ (ExecState.endVert Γ (ExecState.run det.decide Γ k).pastMoves) suf =
      Γ.start := by
    rw [← endVert_append, ← hsuf]
    have hval := (det.finalState_valid Γ).2
    rw [DetCycleAlg.finalState_eq] at hval
    exact (ExecState.cur_eq_endVert_run det.decide Γ (det.stopTime Γ)).symm.trans hval
  refine ⟨(walkFromMoves Γ (ExecState.endVert Γ (ExecState.run det.decide Γ k).pastMoves) suf).copy
    hcur hend, ?_, ?_⟩
  · intro i
    rw [walkEdgeCount, walkEdgeCount, walkEdgeCount, det.edges_walk, DetCycleAlg.finalState_eq,
      hsuf, edges_walkOfMoves_append, SimpleGraph.Walk.edges_copy, List.count_append]
  · intro v
    have hmem : v ∈ (det.walk Γ).support :=
      (WeightedCycle.isSpanningClosedWalk_iff Γ).mp (det.isSpanningClosedWalk_walk Γ) v
    rw [det.support_walk, DetCycleAlg.finalState_eq, hsuf, mem_support_walkOfMoves_append] at hmem
    simpa [SimpleGraph.Walk.support_copy] using hmem

theorem walkEdgeCount_walkOfMoves_cons_plus (Γ : WeightedCycle) (rest : List Dir)
    (i : Fin Γ.numVertices) :
    walkEdgeCount Γ (ExecState.walkOfMoves Γ (.plus :: rest)) i =
      walkEdgeCount Γ (ExecState.walkOfMoves Γ rest) i +
        if s(ExecState.endVert Γ rest, ExecState.endVert Γ rest + 1) = Γ.cycleEdge i
        then 1 else 0 := by
  simp only [walkEdgeCount, ExecState.edges_walkOfMoves_cons_plus, List.count_append,
    List.count_singleton, beq_iff_eq]

theorem walkEdgeCount_walkOfMoves_cons_minus (Γ : WeightedCycle) (rest : List Dir)
    (i : Fin Γ.numVertices) :
    walkEdgeCount Γ (ExecState.walkOfMoves Γ (.minus :: rest)) i =
      walkEdgeCount Γ (ExecState.walkOfMoves Γ rest) i +
        if s(ExecState.endVert Γ rest, ExecState.endVert Γ rest - 1) = Γ.cycleEdge i
        then 1 else 0 := by
  simp only [walkEdgeCount, ExecState.edges_walkOfMoves_cons_minus, List.count_append,
    List.count_singleton, beq_iff_eq]

theorem det_cost_eq_sum_walkEdgeCount (det : DetCycleAlg) (Γ : WeightedCycle) :
    det.cost Γ =
      ∑ i : Fin Γ.numVertices, (walkEdgeCount Γ (det.walk Γ) i : ℝ) * Γ.edgeWeight i := by
  rw [det.cost_eq_walkLength]
  exact walkLength_eq_sum_walkEdgeCount Γ (det.walk Γ)

/-! ### Indistinguishability across cycles agreeing on explored edges -/

/-- Equality of execution states across two weighted cycles via offset from `start`. -/
def SameExec {Γ₁ Γ₂ : WeightedCycle} (st₁ : ExecState Γ₁) (st₂ : ExecState Γ₂) : Prop :=
  (st₁.cur - Γ₁.start).val = (st₂.cur - Γ₂.start).val ∧
  st₁.plusExp = st₂.plusExp ∧
  st₁.minusExp = st₂.minusExp ∧
  st₁.pastMoves = st₂.pastMoves ∧
  st₁.halted = st₂.halted

theorem sameExec_iff {Γ₁ Γ₂ : WeightedCycle} (st₁ : ExecState Γ₁) (st₂ : ExecState Γ₂) :
    SameExec st₁ st₂ ↔
      (st₁.cur - Γ₁.start).val = (st₂.cur - Γ₂.start).val ∧
      st₁.plusExp = st₂.plusExp ∧ st₁.minusExp = st₂.minusExp ∧
      st₁.pastMoves = st₂.pastMoves ∧ st₁.halted = st₂.halted := by rfl

theorem sameExec_init (Γ₁ Γ₂ : WeightedCycle) :
    SameExec (ExecState.init Γ₁) (ExecState.init Γ₂) := by
  simp [SameExec]

theorem localView_eq_of_sameExec {Γ₁ Γ₂ : WeightedCycle}
    (hn : Γ₁.numVertices = Γ₂.numVertices)
    {st₁ : ExecState Γ₁} {st₂ : ExecState Γ₂} (hs : SameExec st₁ st₂)
    (hlt : st₁.plusExp + st₁.minusExp + 1 < Γ₁.numVertices)
    (hplus : ∀ j ≤ st₁.plusExp,
      Γ₁.edgeWeight (Fin.ofNat Γ₁.numVertices j) = Γ₂.edgeWeight (Fin.ofNat Γ₂.numVertices j))
    (hminus : ∀ j ≤ st₁.minusExp,
      Γ₁.edgeWeight (Fin.ofNat Γ₁.numVertices (Γ₁.numVertices - 1 - j)) =
        Γ₂.edgeWeight (Fin.ofNat Γ₂.numVertices (Γ₂.numVertices - 1 - j))) :
    ExecState.localView Γ₁ st₁ = ExecState.localView Γ₂ st₂ := by
  rcases hs with ⟨hcur, hr, hl, _, _⟩
  have hlt2 : st₂.plusExp + st₂.minusExp + 1 < Γ₂.numVertices := by omega
  rw [ExecState.localView_of_lt Γ₁ st₁ hlt, ExecState.localView_of_lt Γ₂ st₂ hlt2]
  congr 1
  · rw [← hr]; apply List.map_congr_left; intro j hj
    exact hplus j (le_of_lt (List.mem_range.mp hj))
  · rw [← hl]; apply List.map_congr_left; intro j hj
    exact hminus j (le_of_lt (List.mem_range.mp hj))
  · rw [← hr]; exact hplus st₁.plusExp le_rfl
  · rw [← hl]; exact hminus st₁.minusExp le_rfl
  · simp [hn, hr, hl]
  · simp [hn, hr, hcur]

theorem fin_val_add_one_eq {n : ℕ} [NeZero n] (x : Fin n) :
    (x + 1).val = (x.val + 1) % n := by
  change (x.val + 1 % n) % n = (x.val + 1) % n
  simp [Nat.add_mod]

theorem fin_val_sub_one_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : Fin n) :
    (x - 1).val = (x.val + (n - 1)) % n := by
  by_cases hx : x = 0
  · subst hx
    change (0 - (1 : Fin n)).val = (0 + (n - 1)) % n
    rw [zero_sub, Fin.val_neg']
    have h1val : (1 : Fin n).val = 1 := by
      change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [h1val, zero_add]
  · have hxpos : 0 < x.val := Nat.pos_of_ne_zero (fun h ↦ hx (Fin.ext h))
    have hxlt : x.val < n := x.isLt
    rw [Fin.val_sub_one_of_ne_zero hx]
    have heq : x.val + (n - 1) = (x.val - 1) + n := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem sameExec_step (decide : LocalView → List Dir → Action)
    {Γ₁ Γ₂ : WeightedCycle} (hn : Γ₁.numVertices = Γ₂.numVertices)
    {st₁ : ExecState Γ₁} {st₂ : ExecState Γ₂} (hs : SameExec st₁ st₂)
    (hview : ExecState.localView Γ₁ st₁ = ExecState.localView Γ₂ st₂) :
    SameExec (ExecState.step decide Γ₁ st₁) (ExecState.step decide Γ₂ st₂) := by
  rcases hs with ⟨hcur, hr, hl, hpm, hhalt⟩
  have hn1 : 3 ≤ Γ₁.numVertices := Γ₁.three_le
  have hn2 : 3 ≤ Γ₂.numVertices := Γ₂.three_le
  by_cases hh : st₁.halted = true
  · have hh2 : st₂.halted = true := hhalt ▸ hh
    rw [ExecState.step_of_halted _ _ hh, ExecState.step_of_halted _ _ hh2]
    exact ⟨hcur, hr, hl, hpm, hhalt⟩
  · have hhf1 : st₁.halted = false := Bool.eq_false_iff.mpr hh
    have hhf2 : st₂.halted = false := hhalt ▸ hhf1
    cases hact : decide (ExecState.localView Γ₁ st₁) st₁.pastMoves with
    | stop =>
      have hact2 : decide (ExecState.localView Γ₂ st₂) st₂.pastMoves = .stop := by
        rw [← hview, ← hpm]; exact hact
      rw [ExecState.step_of_stop _ _ hhf1 hact, ExecState.step_of_stop _ _ hhf2 hact2]
      exact ⟨hcur, hr, hl, hpm, rfl⟩
    | stepPlus =>
      have hact2 : decide (ExecState.localView Γ₂ st₂) st₂.pastMoves = .stepPlus := by
        rw [← hview, ← hpm]; exact hact
      rw [ExecState.step_of_stepPlus _ _ hhf1 hact, ExecState.step_of_stepPlus _ _ hhf2 hact2]
      refine ⟨?_, ?_, hl, by simp [hpm], hhalt⟩
      · have h1 : st₁.cur + 1 - Γ₁.start = (st₁.cur - Γ₁.start) + 1 := by abel
        have h2 : st₂.cur + 1 - Γ₂.start = (st₂.cur - Γ₂.start) + 1 := by abel
        rw [h1, h2, fin_val_add_one_eq, fin_val_add_one_eq, hcur, hn]
      · have hcond : (st₁.plusExp + st₁.minusExp + 1 < Γ₁.numVertices ∧
            st₁.cur = Γ₁.start + Fin.ofNat Γ₁.numVertices st₁.plusExp) ↔
          (st₂.plusExp + st₂.minusExp + 1 < Γ₂.numVertices ∧
            st₂.cur = Γ₂.start + Fin.ofNat Γ₂.numVertices st₂.plusExp) := by
          have heq1 : st₁.cur = Γ₁.start + Fin.ofNat Γ₁.numVertices st₁.plusExp ↔
              (st₁.cur - Γ₁.start).val = st₁.plusExp % Γ₁.numVertices := by
            constructor
            · intro h; have : st₁.cur - Γ₁.start = Fin.ofNat Γ₁.numVertices st₁.plusExp := by
                rw [h]; abel
              rw [this]; rfl
            · intro h
              have hsub : st₁.cur - Γ₁.start = Fin.ofNat Γ₁.numVertices st₁.plusExp := Fin.ext h
              calc st₁.cur = Γ₁.start + (st₁.cur - Γ₁.start) := by abel
                _ = Γ₁.start + Fin.ofNat Γ₁.numVertices st₁.plusExp := by rw [hsub]
          have heq2 : st₂.cur = Γ₂.start + Fin.ofNat Γ₂.numVertices st₂.plusExp ↔
              (st₂.cur - Γ₂.start).val = st₂.plusExp % Γ₂.numVertices := by
            constructor
            · intro h; have : st₂.cur - Γ₂.start = Fin.ofNat Γ₂.numVertices st₂.plusExp := by
                rw [h]; abel
              rw [this]; rfl
            · intro h
              have hsub : st₂.cur - Γ₂.start = Fin.ofNat Γ₂.numVertices st₂.plusExp := Fin.ext h
              calc st₂.cur = Γ₂.start + (st₂.cur - Γ₂.start) := by abel
                _ = Γ₂.start + Fin.ofNat Γ₂.numVertices st₂.plusExp := by rw [hsub]
          rw [heq1, heq2, hcur, hr, hl, hn]
        rw [if_congr hcond (by rw [hr]) (by rw [hr])]
    | stepMinus =>
      have hact2 : decide (ExecState.localView Γ₂ st₂) st₂.pastMoves = .stepMinus := by
        rw [← hview, ← hpm]; exact hact
      rw [ExecState.step_of_stepMinus _ _ hhf1 hact, ExecState.step_of_stepMinus _ _ hhf2 hact2]
      refine ⟨?_, hr, ?_, by simp [hpm], hhalt⟩
      · have h1 : st₁.cur - 1 - Γ₁.start = (st₁.cur - Γ₁.start) - 1 := by abel
        have h2 : st₂.cur - 1 - Γ₂.start = (st₂.cur - Γ₂.start) - 1 := by abel
        rw [h1, h2, fin_val_sub_one_eq (by omega), fin_val_sub_one_eq (by omega), hcur, hn]
      · have hcond : (st₁.plusExp + st₁.minusExp + 1 < Γ₁.numVertices ∧
            st₁.cur = Γ₁.start - Fin.ofNat Γ₁.numVertices st₁.minusExp) ↔
          (st₂.plusExp + st₂.minusExp + 1 < Γ₂.numVertices ∧
            st₂.cur = Γ₂.start - Fin.ofNat Γ₂.numVertices st₂.minusExp) := by
          have hneg : ∀ (Γ : WeightedCycle) (l : ℕ), l < Γ.numVertices →
              (-Fin.ofNat Γ.numVertices l).val = (Γ.numVertices - l) % Γ.numVertices := by
            intro Γ l hl'
            rw [Fin.val_neg']
            change (Γ.numVertices - l % Γ.numVertices) % Γ.numVertices = _
            rw [Nat.mod_eq_of_lt hl']
          constructor
          · rintro ⟨hlt, hst⟩
            refine ⟨by omega, ?_⟩
            have hsub : st₁.cur - Γ₁.start = -Fin.ofNat Γ₁.numVertices st₁.minusExp := by
              rw [hst]; abel
            have hv : (st₂.cur - Γ₂.start).val = (-Fin.ofNat Γ₂.numVertices st₂.minusExp).val := by
              rw [← hcur, hsub, hneg Γ₁ st₁.minusExp (by omega), hneg Γ₂ st₂.minusExp (by omega),
                hn, hl]
            have hsub2 : st₂.cur - Γ₂.start = -Fin.ofNat Γ₂.numVertices st₂.minusExp := Fin.ext hv
            calc st₂.cur = Γ₂.start + (st₂.cur - Γ₂.start) := by abel
              _ = Γ₂.start - Fin.ofNat Γ₂.numVertices st₂.minusExp := by rw [hsub2]; abel
          · rintro ⟨hlt, hst⟩
            refine ⟨by omega, ?_⟩
            have hsub : st₂.cur - Γ₂.start = -Fin.ofNat Γ₂.numVertices st₂.minusExp := by
              rw [hst]; abel
            have hv : (st₁.cur - Γ₁.start).val = (-Fin.ofNat Γ₁.numVertices st₁.minusExp).val := by
              rw [hcur, hsub, hneg Γ₁ st₁.minusExp (by omega), hneg Γ₂ st₂.minusExp (by omega),
                hn, hl]
            have hsub1 : st₁.cur - Γ₁.start = -Fin.ofNat Γ₁.numVertices st₁.minusExp := Fin.ext hv
            calc st₁.cur = Γ₁.start + (st₁.cur - Γ₁.start) := by abel
              _ = Γ₁.start - Fin.ofNat Γ₁.numVertices st₁.minusExp := by rw [hsub1]; abel
        rw [if_congr hcond (by rw [hl]) (by rw [hl])]

theorem sameExec_run_of_agree (decide : LocalView → List Dir → Action)
    {Γ₁ Γ₂ : WeightedCycle} (hn : Γ₁.numVertices = Γ₂.numVertices)
    {r l : ℕ} (hrl : r + l + 1 < Γ₁.numVertices)
    (hplus : ∀ j ≤ r,
      Γ₁.edgeWeight (Fin.ofNat Γ₁.numVertices j) = Γ₂.edgeWeight (Fin.ofNat Γ₂.numVertices j))
    (hminus : ∀ j ≤ l,
      Γ₁.edgeWeight (Fin.ofNat Γ₁.numVertices (Γ₁.numVertices - 1 - j)) =
        Γ₂.edgeWeight (Fin.ofNat Γ₂.numVertices (Γ₂.numVertices - 1 - j))) :
    ∀ k : ℕ,
      (∀ j < k, (ExecState.run decide Γ₁ j).plusExp ≤ r ∧
        (ExecState.run decide Γ₁ j).minusExp ≤ l) →
      SameExec (ExecState.run decide Γ₁ k) (ExecState.run decide Γ₂ k) := by
  intro k
  induction k with
  | zero => intro _; rw [ExecState.run_zero, ExecState.run_zero]; exact sameExec_init Γ₁ Γ₂
  | succ k ih =>
    intro hlt
    rw [ExecState.run_succ, ExecState.run_succ]
    have hprev := ih (fun j hj ↦ hlt j (by omega))
    have hbk := hlt k (by omega)
    have hview := localView_eq_of_sameExec hn hprev (by omega)
      (fun j hj ↦ hplus j (by omega)) (fun j hj ↦ hminus j (by omega))
    exact sameExec_step decide hn hprev hview

theorem plusExp_mono_step (decide : LocalView → List Dir → Action) (Γ : WeightedCycle)
    (st : ExecState Γ) :
    st.plusExp ≤ (ExecState.step decide Γ st).plusExp ∧
      st.minusExp ≤ (ExecState.step decide Γ st).minusExp ∧
      (ExecState.step decide Γ st).plusExp + (ExecState.step decide Γ st).minusExp ≤
        st.plusExp + st.minusExp + 1 := by
  by_cases hh : st.halted = true
  · rw [ExecState.step_of_halted _ _ hh]; omega
  · have hhf : st.halted = false := Bool.eq_false_iff.mpr hh
    cases hact : decide (ExecState.localView Γ st) st.pastMoves with
    | stop => rw [ExecState.step_of_stop _ _ hhf hact]; dsimp only; omega
    | stepPlus =>
      rw [ExecState.step_of_stepPlus _ _ hhf hact]; dsimp only; split_ifs <;> omega
    | stepMinus =>
      rw [ExecState.step_of_stepMinus _ _ hhf hact]; dsimp only; split_ifs <;> omega

theorem plusExp_mono_run (decide : LocalView → List Dir → Action) (Γ : WeightedCycle)
    {j k : ℕ} (hjk : j ≤ k) :
    (ExecState.run decide Γ j).plusExp ≤ (ExecState.run decide Γ k).plusExp ∧
      (ExecState.run decide Γ j).minusExp ≤ (ExecState.run decide Γ k).minusExp := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  induction d with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ d ih =>
    rw [← Nat.add_assoc, ExecState.run_succ]
    have hs := plusExp_mono_step decide Γ (ExecState.run decide Γ (j + d))
    exact ⟨le_trans ih.1 hs.1, le_trans ih.2 hs.2.1⟩

theorem halted_false_of_lt_numVertices (det : DetCycleAlg) (Γ : WeightedCycle) {k : ℕ}
    (hlt : (ExecState.run det.decide Γ k).plusExp +
      (ExecState.run det.decide Γ k).minusExp + 1 < Γ.numVertices) :
    (ExecState.run det.decide Γ k).halted = false := by
  by_contra h
  have ht : (ExecState.run det.decide Γ k).halted = true := Bool.eq_true_of_not_eq_false h
  have hv := (det.valid_halt Γ k ht).1
  omega

theorem le_stopTime_of_lt_numVertices (det : DetCycleAlg) (Γ : WeightedCycle) {k : ℕ}
    (hlt : ∀ j < k, (ExecState.run det.decide Γ j).plusExp +
      (ExecState.run det.decide Γ j).minusExp + 1 < Γ.numVertices) :
    k ≤ det.stopTime Γ := by
  by_contra hgt
  push Not at hgt
  have hhalted : (ExecState.run det.decide Γ (det.stopTime Γ)).halted = true := by
    rw [← DetCycleAlg.finalState_eq]; exact det.finalState_halted Γ
  have hf := halted_false_of_lt_numVertices det Γ (hlt (det.stopTime Γ) hgt)
  rw [hhalted] at hf
  exact Bool.noConfusion hf

theorem actionAt_zero_ne_stop (det : DetCycleAlg) (Γ : WeightedCycle) :
    det.actionAt Γ 0 ≠ .stop := by
  intro hstop
  rw [DetCycleAlg.actionAt_eq, ExecState.run_zero, ExecState.init_halted] at hstop
  simp only [Bool.false_eq_true, ↓reduceIte] at hstop
  have h1 : (ExecState.run det.decide Γ 1).halted = true := by
    rw [ExecState.run_succ, ExecState.run_zero,
      ExecState.step_of_stop _ _ (ExecState.init_halted Γ) hstop]
  have hv := (det.valid_halt Γ 1 h1).1
  rw [ExecState.run_succ, ExecState.run_zero,
    ExecState.step_of_stop _ _ (ExecState.init_halted Γ) hstop] at hv
  have h3 := Γ.three_le
  simp at hv
  omega

/-- Measurability of the step-`k` execution state (into discrete `ExecState Γ`) for any
`RandCycleAlg`. -/
theorem measurable_run_state (alg : RandCycleAlg.{u}) (Γ : WeightedCycle) (k : ℕ) :
    @Measurable alg.Ω (ExecState Γ) alg.instMeasurableSpace (⊤ : MeasurableSpace (ExecState Γ))
      (fun ω ↦ ExecState.run (alg.det ω).decide Γ k) := by
  let _ := alg.instMeasurableSpace
  induction k with
  | zero =>
    simp only [ExecState.run_zero]
    exact measurable_const
  | succ k ih =>
    let stepOfAct : ExecState Γ → Action → ExecState Γ := fun st act ↦
      if st.halted then st
      else
        let n := Γ.numVertices
        match act with
        | .stop => { st with halted := true }
        | .stepPlus =>
          let cur' := st.cur + 1
          let r' :=
            if st.plusExp + st.minusExp + 1 < n ∧ st.cur = Γ.start + Fin.ofNat n st.plusExp
            then st.plusExp + 1 else st.plusExp
          { st with cur := cur', plusExp := r', pastMoves := Dir.plus :: st.pastMoves }
        | .stepMinus =>
          let cur' := st.cur - 1
          let l' :=
            if st.plusExp + st.minusExp + 1 < n ∧ st.cur = Γ.start - Fin.ofNat n st.minusExp
            then st.minusExp + 1 else st.minusExp
          { st with cur := cur', minusExp := l', pastMoves := Dir.minus :: st.pastMoves }
    have hfun : (fun ω ↦ ExecState.run (alg.det ω).decide Γ (k + 1)) =
        fun ω ↦ stepOfAct (ExecState.run (alg.det ω).decide Γ k) ((alg.det ω).actionAt Γ k) := by
      funext ω
      rw [ExecState.run_succ, DetCycleAlg.actionAt_eq]
      set st := ExecState.run (alg.det ω).decide Γ k
      by_cases hh : st.halted = true
      · rw [ExecState.step_of_halted _ _ hh]; simp [stepOfAct, hh]
      · have hhf : st.halted = false := Bool.eq_false_iff.mpr hh
        cases hact : (alg.det ω).decide (ExecState.localView Γ st) st.pastMoves with
        | stop =>
          rw [ExecState.step_of_stop _ _ hhf hact]; simp [stepOfAct, hhf]
        | stepPlus =>
          rw [ExecState.step_of_stepPlus _ _ hhf hact]; simp [stepOfAct, hhf]
        | stepMinus =>
          rw [ExecState.step_of_stepMinus _ _ hhf hact]; simp [stepOfAct, hhf]
    rw [hfun]
    let _ : MeasurableSpace (ExecState Γ) := ⊤
    have hpair : Measurable
        (fun ω ↦ (ExecState.run (alg.det ω).decide Γ k, (alg.det ω).actionAt Γ k)) :=
      ih.prodMk (alg.measurable_step Γ k)
    have hdisc : Measurable (fun p : ExecState Γ × Action ↦ stepOfAct p.1 p.2) := by
      intro s _
      have hdecomp : (fun p : ExecState Γ × Action ↦ stepOfAct p.1 p.2) ⁻¹' s =
          ({ st : ExecState Γ | stepOfAct st .stepPlus ∈ s } ×ˢ
            ({Action.stepPlus} : Set Action)) ∪
          ({ st : ExecState Γ | stepOfAct st .stepMinus ∈ s } ×ˢ
            ({Action.stepMinus} : Set Action)) ∪
          ({ st : ExecState Γ | stepOfAct st .stop ∈ s } ×ˢ
            ({Action.stop} : Set Action)) := by
        ext ⟨st, a⟩; cases a <;> simp
      rw [hdecomp]
      have hdisc_set : ∀ t : Set (ExecState Γ), MeasurableSet t := fun _ ↦ trivial
      exact ((MeasurableSet.prod (hdisc_set _) (measurableSet_singleton _)).union
        (MeasurableSet.prod (hdisc_set _) (measurableSet_singleton _))).union
        (MeasurableSet.prod (hdisc_set _) (measurableSet_singleton _))
    exact hdisc.comp hpair

end Papers.arxiv_2607_11203
