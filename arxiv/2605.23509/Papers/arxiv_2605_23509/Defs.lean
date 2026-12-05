module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Kumar, Abhiruk Lahiri, C. Seshadhri,
   "Reducing the Randomness in Partition Oracles for Bounded Degree Minor-Free Graphs",
   arXiv:2605.23509, https://arxiv.org/abs/2605.23509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Logic.Equiv.Fin.Basic
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Core Definitions: Partition Oracles, General-Label-Model, and Canonical Decision Trees

This module formalizes the foundational models and definitions from
*Reducing the Randomness in Partition Oracles for Bounded Degree Minor-Free Graphs*
(`arXiv:2605.23509`, `main.tex`):

- `GeneralLabelInstance` (`\label{def:huge}`, `main.tex:632-639`): bounded-degree graphs with
  adjacency-list neighbor access and injective vertex labels drawn from `Fin N`.
- `QueryTree` and `QueryTree.OnlyDiscovered`: adaptive decision trees making at most `q` label
  or neighbor queries to a `GeneralLabelInstance`.
- `IsPartitionOracleOn`, `IsGeneralLabelPartitionOracle`, `IsStandardPartitionOracle`
  (`\label{def:oracle}`, `main.tex:498-509`): $(\varepsilon, T, \ell)$-partition oracles in both
  the `General-Label-Model` and the standard `[n]`-labeled model (`N = n`).
- `IsProperMinorClosedFamily`: bounded-degree minor-closed graph families excluding a finite
  forbidden minor (equivalently a finite clique minor `K_r`).
- `IsCutPartitionOracle` (`\label{def:cut}`, `main.tex:659-662`): $q$-query cut-function partition
  oracles on the $n$-cycle `cycleGraph n`.
- `CanonicalTree`, `obs_trees_are_funcs` (`\label{obs:trees-are-funcs}`, `main.tex:704-706`), and
  `simulateByCanonical_eval`: canonical $q$-query decision trees on `cycleGraph n`, exact
  simulation of arbitrary adaptive $q$-query cut-function algorithms, and representation as
  $q + 1 = O(q) \le O(q^2)$ functions.
-/

public section

namespace Papers.arxiv_2605_23509

open SimpleGraph Finset

/-! ### 1. General-Label-Model and Adjacency-List Graph Instances -/

/-- An instance of a `d`-bounded-degree `n`-vertex graph in the `General-Label-Model`
(`\label{def:huge}`, `main.tex:632-639`) with vertex labels in `Fin N`. Adjacency-list access is
given by `nbr`, where for each vertex `v` the non-`none` entries of `nbr v` enumerate the
distinct neighbors of `v` in `graph`. -/
@[ext]
structure GeneralLabelInstance (n d N : ℕ) where
  /-- The underlying `n`-vertex simple graph. -/
  graph : SimpleGraph (Fin n)
  /-- Injective assignment of vertex labels from `Fin N`. -/
  label : Fin n ↪ Fin N
  /-- Adjacency-list neighbor table with `d` slots per vertex. -/
  nbr : Fin n → Fin d → Option (Fin n)
  /-- Distinct slots of a vertex's adjacency list hold distinct neighbors. -/
  nbr_inj : ∀ v r₁ r₂ w, nbr v r₁ = some w → nbr v r₂ = some w → r₁ = r₂
  /-- The adjacency list of `v` contains precisely the neighbors of `v` in `graph`. -/
  mem_nbr_iff : ∀ v w, (∃ r : Fin d, nbr v r = some w) ↔ graph.Adj v w

namespace GeneralLabelInstance

variable {n d N : ℕ}

/-- Label query (`\label{def:huge}`): returns the label of the `i`-th vertex. -/
def labelQuery (inst : GeneralLabelInstance n d N) (i : Fin n) : Fin N :=
  inst.label i

/-- Neighbor query (`\label{def:huge}`): given a label `x ∈ Fin N` and slot `r ∈ Fin d`, returns
the label of the `r`-th neighbor of `v` when `x = inst.label v`, or `none` otherwise. -/
noncomputable def nbrQuery (inst : GeneralLabelInstance n d N) (x : Fin N) (r : Fin d) :
    Option (Fin N) := by
  classical
  exact if h : ∃ v : Fin n, inst.label v = x then
    (inst.nbr h.choose r).map inst.label
  else
    none

@[simp]
theorem labelQuery_eq (inst : GeneralLabelInstance n d N) (i : Fin n) :
    inst.labelQuery i = inst.label i := by
  rfl

theorem nbrQuery_label (inst : GeneralLabelInstance n d N) (v : Fin n) (r : Fin d) :
    inst.nbrQuery (inst.label v) r = (inst.nbr v r).map inst.label := by
  classical
  unfold nbrQuery
  have hex : ∃ u : Fin n, inst.label u = inst.label v := ⟨v, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hch : hex.choose = v := inst.label.injective hex.choose_spec
  rw [hch]

theorem nbrQuery_eq_none_of_not_mem (inst : GeneralLabelInstance n d N) {x : Fin N}
    (hx : ∀ v : Fin n, inst.label v ≠ x) (r : Fin d) :
    inst.nbrQuery x r = none := by
  classical
  unfold nbrQuery
  have hne : ¬ ∃ v : Fin n, inst.label v = x := by
    rintro ⟨v, hv⟩
    exact hx v hv
  simp only [hne, ↓reduceDIte]

/-- Every vertex in a `GeneralLabelInstance n d N` has degree at most `d`. -/
theorem degree_le (inst : GeneralLabelInstance n d N) [DecidableRel inst.graph.Adj] (v : Fin n) :
    inst.graph.degree v ≤ d := by
  classical
  have hsub : inst.graph.neighborFinset v ⊆
      (Finset.univ : Finset (Fin d)).biUnion (fun r => (inst.nbr v r).toFinset) := by
    intro w hw
    rw [mem_neighborFinset] at hw
    obtain ⟨r, hr⟩ := (inst.mem_nbr_iff v w).mpr hw
    exact mem_biUnion.mpr ⟨r, mem_univ r, by simp [hr]⟩
  calc inst.graph.degree v
      = #(inst.graph.neighborFinset v) := rfl
    _ ≤ #((Finset.univ : Finset (Fin d)).biUnion (fun r => (inst.nbr v r).toFinset)) :=
        card_le_card hsub
    _ ≤ ∑ r : Fin d, #((inst.nbr v r).toFinset) := card_biUnion_le
    _ ≤ ∑ _r : Fin d, 1 := sum_le_sum fun r _ => by cases inst.nbr v r <;> simp
    _ = d := by simp

/-- Every `d`-bounded-degree simple graph on `Fin n` with an injective labeling `L : Fin n ↪ Fin N`
admits a canonical `GeneralLabelInstance`. -/
noncomputable def ofBoundedDegree (G : SimpleGraph (Fin n))
    (hdeg : ∀ v : Fin n, ∀ [DecidableRel G.Adj], G.degree v ≤ d)
    (L : Fin n ↪ Fin N) : GeneralLabelInstance n d N := by
  classical
  let enum (v : Fin n) : Fin #(G.neighborFinset v) ≃ G.neighborFinset v :=
    (G.neighborFinset v).equivFin.symm
  let nbrFn (v : Fin n) (r : Fin d) : Option (Fin n) :=
    if hr : r.1 < #(G.neighborFinset v) then some (enum v ⟨r.1, hr⟩).1 else none
  refine
    { graph := G
      label := L
      nbr := nbrFn
      nbr_inj := fun v r₁ r₂ w h₁ h₂ => ?_
      mem_nbr_iff := fun v w => ?_ }
  · simp only [nbrFn] at h₁ h₂
    by_cases hr₁ : r₁.1 < #(G.neighborFinset v)
    · by_cases hr₂ : r₂.1 < #(G.neighborFinset v)
      · simp only [hr₁, hr₂, ↓reduceDIte] at h₁ h₂
        have hw : (enum v ⟨r₁.1, hr₁⟩).1 = (enum v ⟨r₂.1, hr₂⟩).1 :=
          (Option.some.inj h₁).trans (Option.some.inj h₂).symm
        have heq : (⟨r₁.1, hr₁⟩ : Fin #(G.neighborFinset v)) = ⟨r₂.1, hr₂⟩ :=
          (enum v).injective (Subtype.ext hw)
        exact Fin.ext (congrArg (fun x : Fin #(G.neighborFinset v) => x.1) heq)
      · simp only [hr₂, ↓reduceDIte] at h₂
        exact absurd h₂ (by simp)
    · simp only [hr₁, ↓reduceDIte] at h₁
      exact absurd h₁ (by simp)
  · constructor
    · rintro ⟨r, hr⟩
      simp only [nbrFn] at hr
      by_cases hlt : r.1 < #(G.neighborFinset v)
      · simp only [hlt, ↓reduceDIte] at hr
        have hw : (enum v ⟨r.1, hlt⟩).1 = w := Option.some.inj hr
        rw [← hw]
        exact (mem_neighborFinset G v _).mp (enum v ⟨r.1, hlt⟩).2
      · simp only [hlt, ↓reduceDIte] at hr
        exact absurd hr (by simp)
    · intro hadj
      have hwmem : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hadj
      let idx := (enum v).symm ⟨w, hwmem⟩
      have hle : #(G.neighborFinset v) ≤ d := hdeg v
      refine ⟨⟨idx.1, lt_of_lt_of_le idx.2 hle⟩, ?_⟩
      simp only [nbrFn, idx.2, ↓reduceDIte]
      have hval : enum v ⟨idx.1, idx.2⟩ = ⟨w, hwmem⟩ := (enum v).apply_symm_apply ⟨w, hwmem⟩
      exact congrArg some (congrArg Subtype.val hval)

@[simp]
theorem ofBoundedDegree_graph (G : SimpleGraph (Fin n))
    (hdeg : ∀ v : Fin n, ∀ [DecidableRel G.Adj], G.degree v ≤ d) (L : Fin n ↪ Fin N) :
    (ofBoundedDegree G hdeg L).graph = G := by
  rfl

@[simp]
theorem ofBoundedDegree_label (G : SimpleGraph (Fin n))
    (hdeg : ∀ v : Fin n, ∀ [DecidableRel G.Adj], G.degree v ≤ d) (L : Fin n ↪ Fin N) :
    (ofBoundedDegree G hdeg L).label = L := by
  rfl

/-- Predecessor on `Fin n` modulo `n`: sends `v` to `(v + n - 1) % n`. -/
def cyclePred {n : ℕ} (v : Fin n) : Fin n :=
  ⟨(v.1 + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt v.2)⟩

/-- Successor on `Fin n` modulo `n`: sends `v` to `(v + 1) % n`. -/
def cycleSucc {n : ℕ} (v : Fin n) : Fin n :=
  ⟨(v.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt v.2)⟩

theorem cycleSucc_eq_add_one {n : ℕ} [NeZero n] (v : Fin n) :
    cycleSucc v = v + 1 := by
  apply Fin.ext
  simp only [cycleSucc, Fin.val_add]
  have hone : (1 : Fin n).1 = 1 % n := Fin.val_one' n
  rw [hone, Nat.add_mod_mod]

theorem cycleSucc_cyclePred {n : ℕ} (v : Fin n) :
    cycleSucc (cyclePred v) = v := by
  have hv := v.2
  apply Fin.ext
  simp only [cycleSucc, cyclePred, Nat.mod_add_mod]
  have h1 : v.1 + n - 1 + 1 = v.1 + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

theorem cyclePred_cycleSucc {n : ℕ} (v : Fin n) :
    cyclePred (cycleSucc v) = v := by
  have hv := v.2
  apply Fin.ext
  simp only [cyclePred, cycleSucc]
  by_cases hlast : v.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlast]
    have h1 : v.1 + 1 + n - 1 = v.1 + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
  · have hv' : v.1 + 1 = n := by omega
    rw [hv', Nat.mod_self]
    have h1 : 0 + n - 1 = v.1 := by omega
    rw [h1, Nat.mod_eq_of_lt hv]

/-- Canonical `GeneralLabelInstance` for the `n`-cycle `cycleGraph n` (`n ≥ 3`, `d = 2`) where slot
`0` is `cyclePred v` and slot `1` is `cycleSucc v`. -/
def cycleInstance {n N : ℕ} (hn : 3 ≤ n) (L : Fin n ↪ Fin N) : GeneralLabelInstance n 2 N where
  graph := cycleGraph n
  label := L
  nbr v r := if r.1 = 0 then some (cyclePred v) else some (cycleSucc v)
  nbr_inj v r₁ r₂ w h₁ h₂ := by
    have hne : cyclePred v ≠ cycleSucc v := by
      intro h
      have hval := congrArg Fin.val h
      simp only [cyclePred, cycleSucc] at hval
      have hv := v.2
      by_cases hv0 : v.1 = 0
      · rw [hv0] at hval
        have ha : (0 + n - 1) % n = n - 1 := by
          have h1 : 0 + n - 1 = n - 1 := by omega
          rw [h1, Nat.mod_eq_of_lt (by omega)]
        have hb : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
        omega
      · by_cases hvlast : v.1 + 1 = n
        · have ha : (v.1 + n - 1) % n = v.1 - 1 := by
            have h1 : v.1 + n - 1 = (v.1 - 1) + n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hb : (v.1 + 1) % n = 0 := by rw [hvlast, Nat.mod_self]
          omega
        · have ha : (v.1 + n - 1) % n = v.1 - 1 := by
            have h1 : v.1 + n - 1 = (v.1 - 1) + n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hb : (v.1 + 1) % n = v.1 + 1 := Nat.mod_eq_of_lt (by omega)
          omega
    fin_cases r₁ <;> fin_cases r₂
    · rfl
    · simp only [↓reduceIte, one_ne_zero, Option.some.injEq] at h₁ h₂
      exact absurd (h₁.trans h₂.symm) hne
    · simp only [one_ne_zero, ↓reduceIte, Option.some.injEq] at h₁ h₂
      exact absurd (h₂.trans h₁.symm) hne
    · rfl
  mem_nbr_iff v w := by
    have : NeZero n := ⟨by omega⟩
    constructor
    · rintro ⟨r, hr⟩
      fin_cases r
      · simp only [↓reduceIte, Option.some.injEq] at hr
        subst hr
        have hadj := TauCeti.cycleGraph_adj_add_one hn (cyclePred v)
        rw [← cycleSucc_eq_add_one, cycleSucc_cyclePred] at hadj
        exact hadj.symm
      · simp only [one_ne_zero, ↓reduceIte, Option.some.injEq] at hr
        subst hr
        rw [cycleSucc_eq_add_one]
        exact TauCeti.cycleGraph_adj_add_one hn v
    · intro hadj
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | h
      · exact ⟨1, by simp [cycleSucc_eq_add_one]⟩
      · refine ⟨0, ?_⟩
        simp only [Fin.val_zero, ↓reduceIte, Option.some.injEq]
        rw [h, ← cycleSucc_eq_add_one, cyclePred_cycleSucc]

@[simp]
theorem cycleInstance_graph {n N : ℕ} (hn : 3 ≤ n) (L : Fin n ↪ Fin N) :
    (cycleInstance hn L).graph = cycleGraph n := by
  rfl

@[simp]
theorem cycleInstance_label {n N : ℕ} (hn : 3 ≤ n) (L : Fin n ↪ Fin N) :
    (cycleInstance hn L).label = L := by
  rfl

@[simp]
theorem cycleInstance_nbr_zero {n N : ℕ} (hn : 3 ≤ n) (L : Fin n ↪ Fin N) (v : Fin n) :
    (cycleInstance hn L).nbr v 0 = some (cyclePred v) := by
  rfl

@[simp]
theorem cycleInstance_nbr_one {n N : ℕ} (hn : 3 ≤ n) (L : Fin n ↪ Fin N) (v : Fin n) :
    (cycleInstance hn L).nbr v 1 = some (cycleSucc v) := by
  rfl

end GeneralLabelInstance

/-! ### 2. Adaptive Query Decision Trees -/

/-- An adaptive decision tree making at most `q` label or neighbor queries to a
`GeneralLabelInstance n d N` and returning a value of type `α`. Query complexity is structurally
bounded by the depth index `q`. -/
inductive QueryTree (n d N : ℕ) (α : Type*) : ℕ → Type _ where
  /-- Stop and output `a` without further queries. -/
  | ret {q : ℕ} (a : α) : QueryTree n d N α q
  /-- Issue a label query at index `i ∈ Fin n` and branch on the returned label. -/
  | labelQuery {q : ℕ} (i : Fin n) (k : Fin N → QueryTree n d N α q) :
      QueryTree n d N α (q + 1)
  /-- Issue a neighbor query for vertex label `v` and slot `r ∈ Fin d` and branch on the result. -/
  | nbrQuery {q : ℕ} (v : Fin N) (r : Fin d) (k : Option (Fin N) → QueryTree n d N α q) :
      QueryTree n d N α (q + 1)

namespace QueryTree

variable {n d N : ℕ} {α β : Type*}

/-- Evaluate a `QueryTree` on a `GeneralLabelInstance`. -/
noncomputable def eval (inst : GeneralLabelInstance n d N) :
    {q : ℕ} → QueryTree n d N α q → α
  | _, .ret a => a
  | _, .labelQuery i k => (k (inst.labelQuery i)).eval inst
  | _, .nbrQuery v r k => (k (inst.nbrQuery v r)).eval inst

@[simp]
theorem eval_ret (inst : GeneralLabelInstance n d N) {q : ℕ} (a : α) :
    (QueryTree.ret (n := n) (d := d) (N := N) (q := q) a).eval inst = a := by
  rfl

@[simp]
theorem eval_labelQuery (inst : GeneralLabelInstance n d N) {q : ℕ} (i : Fin n)
    (k : Fin N → QueryTree n d N α q) :
    (QueryTree.labelQuery i k).eval inst = (k (inst.labelQuery i)).eval inst := by
  rfl

@[simp]
theorem eval_nbrQuery (inst : GeneralLabelInstance n d N) {q : ℕ} (v : Fin N) (r : Fin d)
    (k : Option (Fin N) → QueryTree n d N α q) :
    (QueryTree.nbrQuery v r k).eval inst = (k (inst.nbrQuery v r)).eval inst := by
  rfl

/-- Map a function over the return value of a `QueryTree` without increasing query depth. -/
@[expose] def map (f : α → β) : {q : ℕ} → QueryTree n d N α q → QueryTree n d N β q
  | _, .ret a => .ret (f a)
  | _, .labelQuery i k => .labelQuery i (fun x => (k x).map f)
  | _, .nbrQuery v r k => .nbrQuery v r (fun o => (k o).map f)

@[simp]
theorem eval_map (inst : GeneralLabelInstance n d N) (f : α → β) :
    ∀ {q : ℕ} (t : QueryTree n d N α q), (t.map f).eval inst = f (t.eval inst)
  | _, .ret _ => by rfl
  | _, .labelQuery i k => eval_map inst f (k (inst.labelQuery i))
  | _, .nbrQuery v r k => eval_map inst f (k (inst.nbrQuery v r))

/-- Relax the query-depth upper bound of a `QueryTree`. -/
@[expose] def weaken : {q q' : ℕ} → QueryTree n d N α q → q ≤ q' → QueryTree n d N α q'
  | _, _, .ret a, _ => .ret a
  | _ + 1, _ + 1, .labelQuery i k, h =>
      .labelQuery i (fun x => (k x).weaken (Nat.le_of_succ_le_succ h))
  | _ + 1, _ + 1, .nbrQuery v r k, h =>
      .nbrQuery v r (fun o => (k o).weaken (Nat.le_of_succ_le_succ h))
  | _ + 1, 0, _, h => (Nat.not_succ_le_zero _ h).elim

@[simp]
theorem eval_weaken (inst : GeneralLabelInstance n d N) :
    ∀ {q q' : ℕ} (t : QueryTree n d N α q) (h : q ≤ q'), (t.weaken h).eval inst = t.eval inst
  | _, _, .ret _, _ => by simp [weaken]
  | _ + 1, _ + 1, .labelQuery i k, h =>
      eval_weaken inst (k (inst.labelQuery i)) (Nat.le_of_succ_le_succ h)
  | _ + 1, _ + 1, .nbrQuery v r k, h =>
      eval_weaken inst (k (inst.nbrQuery v r)) (Nat.le_of_succ_le_succ h)
  | _ + 1, 0, _, h => (Nat.not_succ_le_zero _ h).elim

/-- Cast the depth index of a `QueryTree` along an equality. -/
@[expose] def castDepth {q₁ q₂ : ℕ} (h : q₁ = q₂) (t : QueryTree n d N α q₁) :
    QueryTree n d N α q₂ :=
  h ▸ t

@[simp]
theorem eval_castDepth (inst : GeneralLabelInstance n d N) {q₁ q₂ : ℕ} (h : q₁ = q₂)
    (t : QueryTree n d N α q₁) : (t.castDepth h).eval inst = t.eval inst := by
  subst h
  rfl

/-- Sequential composition of adaptive query trees, adding query budgets. -/
@[expose] def bind : {q₁ q₂ : ℕ} → QueryTree n d N α q₁ → (α → QueryTree n d N β q₂) →
    QueryTree n d N β (q₁ + q₂)
  | _, _, .ret a, f => (f a).weaken (Nat.le_add_left _ _)
  | q₁ + 1, q₂, .labelQuery i k, f =>
      castDepth (Nat.succ_add q₁ q₂).symm (.labelQuery i (fun x => (k x).bind f))
  | q₁ + 1, q₂, .nbrQuery v r k, f =>
      castDepth (Nat.succ_add q₁ q₂).symm (.nbrQuery v r (fun o => (k o).bind f))

@[simp]
theorem eval_bind (inst : GeneralLabelInstance n d N) :
    ∀ {q₁ q₂ : ℕ} (t : QueryTree n d N α q₁) (f : α → QueryTree n d N β q₂),
      (t.bind f).eval inst = (f (t.eval inst)).eval inst
  | _, _, .ret a, f => by
      simp [bind]
  | q₁ + 1, q₂, .labelQuery i k, f => by
      change (castDepth (Nat.succ_add q₁ q₂).symm
        (.labelQuery i (fun x => (k x).bind f))).eval inst = _
      rw [eval_castDepth, eval_labelQuery]
      exact eval_bind inst (k (inst.labelQuery i)) f
  | q₁ + 1, q₂, .nbrQuery v r k, f => by
      change (castDepth (Nat.succ_add q₁ q₂).symm
        (.nbrQuery v r (fun o => (k o).bind f))).eval inst = _
      rw [eval_castDepth, eval_nbrQuery]
      exact eval_bind inst (k (inst.nbrQuery v r)) f

/-- A query tree satisfies `OnlyDiscovered known` if every neighbor query is issued strictly on
a vertex label already in the discovered set (initially `{inputLabel}`, extended by every label
returned by label and neighbor queries). This matches `def:huge` (`main.tex:637`) and `sec:canon`
(`main.tex:670-675`). -/
def OnlyDiscovered : {q : ℕ} → Finset (Fin N) → QueryTree n d N α q → Prop
  | _, _, .ret _ => True
  | _, known, .labelQuery _ k => ∀ y : Fin N, (k y).OnlyDiscovered (insert y known)
  | _, known, .nbrQuery v _ k =>
      v ∈ known ∧ ∀ o : Option (Fin N),
        (k o).OnlyDiscovered (match o with | none => known | some y => insert y known)

theorem onlyDiscovered_ret {q : ℕ} (known : Finset (Fin N)) (a : α) :
    (QueryTree.ret (n := n) (d := d) (N := N) (q := q) a).OnlyDiscovered known := by
  trivial

theorem onlyDiscovered_labelQuery {q : ℕ} {known : Finset (Fin N)} {i : Fin n}
    {k : Fin N → QueryTree n d N α q}
    (hk : ∀ y : Fin N, (k y).OnlyDiscovered (insert y known)) :
    (QueryTree.labelQuery i k).OnlyDiscovered known :=
  hk

theorem onlyDiscovered_nbrQuery {q : ℕ} {known : Finset (Fin N)} {v : Fin N} {r : Fin d}
    {k : Option (Fin N) → QueryTree n d N α q}
    (hv : v ∈ known)
    (hk : ∀ o : Option (Fin N),
      (k o).OnlyDiscovered (match o with | none => known | some y => insert y known)) :
    (QueryTree.nbrQuery v r k).OnlyDiscovered known :=
  ⟨hv, hk⟩

theorem onlyDiscovered_mono :
    ∀ {q : ℕ} {s₁ s₂ : Finset (Fin N)} {t : QueryTree n d N α q},
      s₁ ⊆ s₂ → t.OnlyDiscovered s₁ → t.OnlyDiscovered s₂
  | _, _, _, .ret _, _, _ => by trivial
  | _, _, _, .labelQuery _ _, hsub, h =>
      fun y => onlyDiscovered_mono (insert_subset_insert y hsub) (h y)
  | _, _, _, .nbrQuery _ _ _, hsub, h => by
      obtain ⟨hv, hk⟩ := h
      refine ⟨hsub hv, fun o => ?_⟩
      cases o with
      | none => exact onlyDiscovered_mono hsub (hk none)
      | some y => exact onlyDiscovered_mono (insert_subset_insert y hsub) (hk (some y))

theorem onlyDiscovered_map (f : α → β) :
    ∀ {q : ℕ} {known : Finset (Fin N)} {t : QueryTree n d N α q},
      t.OnlyDiscovered known → (t.map f).OnlyDiscovered known
  | _, _, .ret _, _ => by trivial
  | _, _, .labelQuery _ _, h => fun y => onlyDiscovered_map f (h y)
  | _, _, .nbrQuery _ _ _, h => by
      obtain ⟨hv, hk⟩ := h
      exact ⟨hv, fun o => onlyDiscovered_map f (hk o)⟩

theorem onlyDiscovered_weaken :
    ∀ {q q' : ℕ} (hqq : q ≤ q') {known : Finset (Fin N)} {t : QueryTree n d N α q},
      t.OnlyDiscovered known → (t.weaken hqq).OnlyDiscovered known
  | _, _, _, _, .ret _, _ => by simp [weaken, OnlyDiscovered]
  | _ + 1, _ + 1, hqq, _, .labelQuery _ _, h =>
      fun y => onlyDiscovered_weaken (Nat.le_of_succ_le_succ hqq) (h y)
  | _ + 1, _ + 1, hqq, _, .nbrQuery _ _ _, h => by
      obtain ⟨hv, hk⟩ := h
      exact ⟨hv, fun o => onlyDiscovered_weaken (Nat.le_of_succ_le_succ hqq) (hk o)⟩
  | _ + 1, 0, hqq, _, _, _ => (Nat.not_succ_le_zero _ hqq).elim

theorem onlyDiscovered_castDepth {q₁ q₂ : ℕ} (h : q₁ = q₂) {known : Finset (Fin N)}
    {t : QueryTree n d N α q₁} (ht : t.OnlyDiscovered known) :
    (t.castDepth h).OnlyDiscovered known := by
  subst h
  exact ht

theorem onlyDiscovered_bind :
    ∀ {q₁ q₂ : ℕ} {known : Finset (Fin N)} {t : QueryTree n d N α q₁}
      {f : α → QueryTree n d N β q₂},
      t.OnlyDiscovered known →
      (∀ (a : α) (s : Finset (Fin N)), known ⊆ s → (f a).OnlyDiscovered s) →
      (t.bind f).OnlyDiscovered known
  | _, _, known, .ret a, f, _, hf => by
      simpa [bind] using onlyDiscovered_weaken (Nat.le_add_left _ _) (hf a known Subset.rfl)
  | q₁ + 1, q₂, known, .labelQuery i k, f, h, hf =>
      onlyDiscovered_castDepth (Nat.succ_add q₁ q₂).symm fun y =>
        onlyDiscovered_bind (h y) fun a s hs => hf a s ((subset_insert y known).trans hs)
  | q₁ + 1, q₂, known, .nbrQuery v r k, f, h, hf => by
      obtain ⟨hv, hk⟩ := h
      refine onlyDiscovered_castDepth (Nat.succ_add q₁ q₂).symm ⟨hv, fun o => ?_⟩
      cases o with
      | none => exact onlyDiscovered_bind (hk none) hf
      | some y =>
          exact onlyDiscovered_bind (hk (some y)) fun a s hs =>
            hf a s ((subset_insert y known).trans hs)

end QueryTree

/-! ### 3. Partition Oracles and Proper Minor-Closed Graph Families -/

/-- Number of edges of `G` whose endpoints lie in different parts of `P : Fin n → Finset (Fin n)`.
Counted as unordered edges in `G.edgeFinset`. -/
noncomputable def crossingEdgeCount {n : ℕ} (G : SimpleGraph (Fin n))
    (P : Fin n → Finset (Fin n)) : ℕ := by
  classical
  exact #(G.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => P u ≠ P v, fun _ _ => propext ne_comm⟩ e)

/-- The crossing edge count is half the number of ordered adjacent pairs with distinct parts. -/
theorem two_mul_crossingEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P : Fin n → Finset (Fin n)) :
    2 * crossingEdgeCount G P =
      #((Finset.univ : Finset (Fin n × Fin n)).filter fun p => G.Adj p.1 p.2 ∧ P p.1 ≠ P p.2) := by
  classical
  set S : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => G.Adj p.1 p.2 ∧ P p.1 ≠ P p.2
  set E : Finset (Sym2 (Fin n)) :=
    G.edgeFinset.filter fun e => Sym2.lift ⟨fun u v => P u ≠ P v, fun _ _ => propext ne_comm⟩ e
  have hEeq : crossingEdgeCount G P = #E := by
    unfold crossingEdgeCount
    congr 1
    ext e
    simp [E]
  rw [hEeq]
  have hfib : #S = ∑ e ∈ E, #(S.filter fun p => s(p.1, p.2) = e) := by
    rw [← card_biUnion]
    · congr 1
      ext ⟨u, v⟩
      simp only [mem_biUnion, mem_filter, mem_univ, true_and, S, E, mem_edgeFinset]
      constructor
      · rintro ⟨hadj, hne⟩
        exact ⟨s(u, v), ⟨hadj, hne⟩, ⟨hadj, hne⟩, rfl⟩
      · rintro ⟨_, _, h, _⟩
        exact h
    · intro e₁ _ e₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hne ((mem_filter.mp hp₁).2.symm.trans (mem_filter.mp hp₂).2)
  rw [hfib]
  have htwo : ∀ e ∈ E, #(S.filter fun p => s(p.1, p.2) = e) = 2 := by
    intro e he
    rcases e with ⟨u, v⟩
    simp only [E, mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.lift_mk] at he
    obtain ⟨hadj, hne⟩ := he
    have huv : u ≠ v := hadj.ne
    have heq : S.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [S, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq,
        Sym2.eq_iff]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨hadj, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hadj.symm, hne.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [heq, card_pair]
    intro hpair
    exact huv (Prod.mk.inj hpair).1
  rw [sum_congr rfl htwo, sum_const, smul_eq_mul, mul_comm]

/-- A `d`-bounded-degree graph family `P` (over all finite sizes `n`) is a *proper minor-closed
family* if it excludes some finite clique minor `K_r` (equivalently excludes some finite graph
`H`, since `H` is a subgraph and hence minor of `K_{|V(H)|}`). -/
structure IsProperMinorClosedFamily (d : ℕ)
    (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) : Prop where
  /-- Every graph in `P` has maximum degree at most `d`. -/
  degree_le :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], P G → ∀ v, G.degree v ≤ d
  /-- There exists `r` such that no graph in `P` contains `K_r` as a minor. -/
  excludes_clique_minor : ∃ r : ℕ, ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
    P G → ¬ IsMinor (completeGraph (Fin r)) G

/-- Excluding any finite graph `H` implies excluding `K_{Fintype.card W}` as a minor. -/
theorem not_isMinor_completeGraph_of_not_isMinor {W V : Type*} [Fintype W]
    {H : SimpleGraph W} {G : SimpleGraph V} (h : ¬ IsMinor H G) :
    ¬ IsMinor (completeGraph (Fin (Fintype.card W))) G := by
  intro hK
  apply h
  have hHle : IsMinor H (completeGraph (Fin (Fintype.card W))) := by
    let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    exact IsMinor.of_injective_of_adj e.injective fun _ _ hadj => e.injective.ne hadj.ne
  exact hHle.trans hK

/-- Pull back a set of vertex labels returned by a `General-Label-Model` algorithm to a finset of
graph vertices in `Fin n`. -/
noncomputable def pullBackLabels {n d N : ℕ} (inst : GeneralLabelInstance n d N)
    (S : Finset (Fin N)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u => inst.label u ∈ S

@[simp]
theorem mem_pullBackLabels {n d N : ℕ} (inst : GeneralLabelInstance n d N)
    (S : Finset (Fin N)) (u : Fin n) :
    u ∈ pullBackLabels inst S ↔ inst.label u ∈ S := by
  classical
  simp [pullBackLabels]

/-- A randomized query algorithm `alg` with `s`-bit uniform random seed `Fin s → Bool` and query
depth `T` is an `(ε, T, s)`-partition oracle (`\label{def:oracle}`, `main.tex:498-509`) on a graph
instance `inst : GeneralLabelInstance n d N` if:
1. Every tree queries only previously discovered labels;
2. (Consistency) For every seed `r`, the outputs form a valid partition of `Fin n` into connected
   subgraphs;
3. (Cut bound) For at least `2/3` of all seeds `r : Fin s → Bool`, the number of crossing edges
   is at most `ε * d * n`. -/
structure IsPartitionOracleOn {n d N T s : ℕ} (ε : ℝ)
    (inst : GeneralLabelInstance n d N)
    (alg : (Fin s → Bool) → Fin N → QueryTree n d N (Finset (Fin N)) T) : Prop where
  /-- Every query tree inspects only previously discovered vertices. -/
  onlyDiscovered : ∀ r x, (alg r x).OnlyDiscovered {x}
  /-- Every returned label belongs to the graph's label set. -/
  subset_labels : ∀ r v, (alg r (inst.label v)).eval inst ⊆ Finset.univ.image inst.label
  /-- Consistency (reflexivity): every vertex lies in its own returned component. -/
  mem_self : ∀ r v, v ∈ pullBackLabels inst ((alg r (inst.label v)).eval inst)
  /-- Consistency (partition): any vertex in `v`'s component gets the same component. -/
  consistent : ∀ r v u,
    u ∈ pullBackLabels inst ((alg r (inst.label v)).eval inst) →
      pullBackLabels inst ((alg r (inst.label u)).eval inst) =
        pullBackLabels inst ((alg r (inst.label v)).eval inst)
  /-- Consistency (connectedness): each part induces a connected subgraph of `inst.graph`. -/
  connected : ∀ r v,
    (inst.graph.induce
      (pullBackLabels inst ((alg r (inst.label v)).eval inst) : Set (Fin n))).Connected
  /-- Component size bound (`main.tex:511`): each returned part has size at most `T`. -/
  card_le : ∀ r v, #(pullBackLabels inst ((alg r (inst.label v)).eval inst)) ≤ T
  /-- Cut bound: with probability at least `2/3` over the uniform seed `r : Fin s → Bool`,
  at most `ε * d * n` edges cross the partition. -/
  cut_bound :
    let good : Finset (Fin s → Bool) :=
      Finset.univ.filter fun r =>
        (crossingEdgeCount inst.graph
          (fun v => pullBackLabels inst ((alg r (inst.label v)).eval inst)) : ℝ) ≤
          ε * (d : ℝ) * (n : ℝ)
    (2 : ℝ) / 3 * (2 ^ s : ℝ) ≤ (#good : ℝ)

/-- A family-level `(ε, T, ℓ)`-partition oracle in the `General-Label-Model` (`\label{def:oracle}` +
`\label{def:huge}`): for every `n ≤ N` and every `d`-bounded-degree instance whose underlying graph
belongs to `P`, the algorithm with seed length `ℓ n N d ε` and query depth `T d ε` satisfies
`IsPartitionOracleOn ε inst`. -/
@[expose] def IsGeneralLabelPartitionOracle (d : ℕ) (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop)
    (ε : ℝ) (T : ℕ → ℝ → ℕ) (seedLen : ℕ → ℕ → ℕ → ℝ → ℕ) : Prop :=
  ∀ (n N : ℕ), n ≤ N →
    ∃ alg : (Fin (seedLen n N d ε) → Bool) → Fin N → QueryTree n d N (Finset (Fin N)) (T d ε),
      ∀ inst : GeneralLabelInstance n d N, P inst.graph →
        IsPartitionOracleOn ε inst alg

/-- Specialization of `IsGeneralLabelPartitionOracle` to the standard `[n]`-labeled Goldreich–Ron
model (`N = n`, `label = id`), matching Remark at `main.tex:1314-1316`. -/
@[expose] def IsStandardPartitionOracle (d : ℕ) (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop)
    (ε : ℝ) (T : ℕ → ℝ → ℕ) (seedLen : ℕ → ℕ → ℝ → ℕ) : Prop :=
  ∀ (n : ℕ),
    ∃ alg : (Fin (seedLen n d ε) → Bool) → Fin n → QueryTree n d n (Finset (Fin n)) (T d ε),
      ∀ inst : GeneralLabelInstance n d n, inst.label = Function.Embedding.refl (Fin n) →
        P inst.graph → IsPartitionOracleOn ε inst alg

/-- Any `General-Label-Model` partition oracle yields a standard-model partition oracle by setting
`N = n` (Remark at `main.tex:1314-1316`). -/
theorem isStandardPartitionOracle_of_generalLabel {d : ℕ}
    {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop} {ε : ℝ} {T : ℕ → ℝ → ℕ}
    {seedLen : ℕ → ℕ → ℕ → ℝ → ℕ}
    (h : IsGeneralLabelPartitionOracle d P ε T seedLen) :
    IsStandardPartitionOracle d P ε T (fun n d ε => seedLen n n d ε) := by
  intro n
  obtain ⟨alg, halg⟩ := h n n le_rfl
  exact ⟨alg, fun inst _ hP => halg inst hP⟩

/-! ### 4. Cut-Function Partition Oracles and Canonical Decision Trees on the `n`-Cycle -/

/-- A randomized `q`-query cut-function partition oracle on the `n`-cycle (`\label{def:cut}`,
`main.tex:659-662`) using `r` random bits (`Fin r → Bool`). Output `true` marks a vertex as cut;
for every seed and every injective labeling `L : Fin n ↪ Fin N`, every contiguous interval of
strictly more than `q` vertices on `cycleGraph n` must contain at least one cut vertex (so every
uncut connected component has size at most `q`). -/
structure IsCutPartitionOracle (n N q r : ℕ) (hn : 3 ≤ n)
    (alg : (Fin r → Bool) → Fin N → QueryTree n 2 N Bool q) : Prop where
  /-- Every query tree inspects only previously discovered vertex labels. -/
  onlyDiscovered : ∀ seed x, (alg seed x).OnlyDiscovered {x}
  /-- Component size bound: no contiguous arc of `q + 1` vertices on `cycleGraph n` can be
  completely uncut. -/
  component_size_le : ∀ (seed : Fin r → Bool) (L : Fin n ↪ Fin N) (start : Fin n),
    ∃ j : Fin (q + 1),
      (alg seed (L ⟨(start.1 + j.1) % n, Nat.mod_lt _ (by omega)⟩)).eval
        (GeneralLabelInstance.cycleInstance hn L) = true

/-- Shift a vertex `v : Fin n` by `j - q` modulo `n` along `cycleGraph n`. -/
def cycleOffset {n : ℕ} (hn : 0 < n) (q : ℕ) (v : Fin n) (j : ℕ) : Fin n :=
  ⟨(v.1 + j + q * n - q) % n, Nat.mod_lt _ hn⟩

theorem cycleOffset_val {n : ℕ} (hn : 0 < n) (q : ℕ) (v : Fin n) (j : ℕ) :
    (cycleOffset hn q v j).1 = (v.1 + j + q * n - q) % n := by
  rfl

/-- The ordered list of `2 * q + 1` vertex labels at cyclic distance at most `q` from vertex `v` on
`cycleGraph n` (`B(ℓ)` in `main.tex:691-692`), with index `j : Fin (2 * q + 1)` corresponding to
vertex `cycleOffset hn q v j.1`. -/
def cycleBall {n N : ℕ} (hn : 0 < n) (q : ℕ) (L : Fin n ↪ Fin N) (v : Fin n) :
    Fin (2 * q + 1) → Fin N :=
  fun j => L (cycleOffset hn q v j.1)

theorem cycleBall_apply {n N : ℕ} (hn : 0 < n) (q : ℕ) (L : Fin n ↪ Fin N) (v : Fin n)
    (j : Fin (2 * q + 1)) :
    cycleBall hn q L v j = L (cycleOffset hn q v j.1) := by
  rfl

/-- A canonical `q`-query decision tree on the `n`-cycle (`\label{sec:canon}`, `main.tex:681-706`).
By merging the depth-`s` decision functions across all nodes at depth `s` (whose path is already
determined by the previous balls), a canonical `q`-query decision tree is represented by `q`
seed-index functions `nextIdx` (one per step `0 ≤ s < q`) plus `1` boolean output function `out`,
for a total of `q + 1` functions (`\label{obs:trees-are-funcs}`, `main.tex:704-706`). -/
structure CanonicalTree (n q : ℕ) where
  /-- At step `s < q`, given the `s + 1` balls of radius `q` around the input and previous seeds,
  choose the next label-query index in `Fin n`. -/
  nextIdx : (s : Fin q) → (Fin (s.1 + 1) → Fin (2 * q + 1) → ℕ) → Fin n
  /-- Given all `q + 1` balls of radius `q`, output the cut bit. -/
  out : (Fin (q + 1) → Fin (2 * q + 1) → ℕ) → Bool

namespace CanonicalTree

/-- Collect the sequence of `s + 1` seed vertices visited by a `CanonicalTree` up to step `s ≤ q`
when run on input vertex `v` of `cycleGraph n` with labeling `L`. -/
def seedSeq {n N q : ℕ} (hn : 0 < n) (T : CanonicalTree n q) (L : Fin n ↪ Fin N) (v : Fin n) :
    (s : ℕ) → s ≤ q → Fin (s + 1) → Fin n
  | 0, _, _ => v
  | s + 1, hs, i =>
      let prev := T.seedSeq hn L v s (Nat.le_of_succ_le hs)
      let balls : Fin (s + 1) → Fin (2 * q + 1) → ℕ :=
        fun r j => (cycleBall hn q L (prev r) j).1
      let nextV := T.nextIdx ⟨s, hs⟩ balls
      Fin.lastCases nextV prev i

/-- The `s + 1` balls of radius `q` collected by `T` after `s` label queries. -/
def ballSeq {n N q : ℕ} (hn : 0 < n) (T : CanonicalTree n q) (L : Fin n ↪ Fin N) (v : Fin n)
    (s : ℕ) (hs : s ≤ q) : Fin (s + 1) → Fin (2 * q + 1) → ℕ :=
  fun r j => (cycleBall hn q L (T.seedSeq hn L v s hs r) j).1

/-- Evaluate a `CanonicalTree` on input vertex `v` under labeling `L`. -/
def eval {n N q : ℕ} (hn : 0 < n) (T : CanonicalTree n q) (L : Fin n ↪ Fin N) (v : Fin n) : Bool :=
  T.out (T.ballSeq hn L v q le_rfl)

/-- The set of label-query indices in `Fin n` issued by `T` when invoked on vertex `v` under `L`. -/
def queriedIndices {n N q : ℕ} (hn : 0 < n) (T : CanonicalTree n q) (L : Fin n ↪ Fin N)
    (v : Fin n) : Finset (Fin n) :=
  Finset.univ.image fun s : Fin q =>
    T.nextIdx s (T.ballSeq hn L v s.1 (Nat.le_of_lt s.2))

@[simp]
theorem seedSeq_zero {n N q : ℕ} (hn : 0 < n) (T : CanonicalTree n q) (L : Fin n ↪ Fin N)
    (v : Fin n) (i : Fin 1) :
    T.seedSeq hn L v 0 (Nat.zero_le q) i = v := by
  rfl

theorem ballSeq_apply {n N q : ℕ} (hn : 0 < n) (T : CanonicalTree n q) (L : Fin n ↪ Fin N)
    (v : Fin n) (s : ℕ) (hs : s ≤ q) (r : Fin (s + 1)) (j : Fin (2 * q + 1)) :
    T.ballSeq hn L v s hs r j = (cycleBall hn q L (T.seedSeq hn L v s hs r) j).1 := by
  rfl

theorem eval_eq {n N q : ℕ} (hn : 0 < n) (T : CanonicalTree n q) (L : Fin n ↪ Fin N)
    (v : Fin n) :
    T.eval hn L v = T.out (T.ballSeq hn L v q le_rfl) := by
  rfl

theorem mem_queriedIndices {n N q : ℕ} (hn : 0 < n) (T : CanonicalTree n q) (L : Fin n ↪ Fin N)
    (v : Fin n) (i : Fin n) :
    i ∈ T.queriedIndices hn L v ↔
      ∃ s : Fin q, T.nextIdx s (T.ballSeq hn L v s.1 (Nat.le_of_lt s.2)) = i := by
  simp [queriedIndices]

@[simp]
theorem seedSeq_castSucc {n N q : ℕ} (hn : 0 < n) (T : CanonicalTree n q) (L : Fin n ↪ Fin N)
    (v : Fin n) (s : ℕ) (hs : s + 1 ≤ q) (i : Fin (s + 1)) :
    T.seedSeq hn L v (s + 1) hs i.castSucc = T.seedSeq hn L v s (Nat.le_of_succ_le hs) i := by
  simp [seedSeq]

@[simp]
theorem seedSeq_last {n N q : ℕ} (hn : 0 < n) (T : CanonicalTree n q) (L : Fin n ↪ Fin N)
    (v : Fin n) (s : ℕ) (hs : s + 1 ≤ q) :
    T.seedSeq hn L v (s + 1) hs (Fin.last (s + 1)) =
      T.nextIdx ⟨s, hs⟩ (T.ballSeq hn L v s (Nat.le_of_succ_le hs)) := by
  simp [seedSeq]
  rfl

/-- **Observation 2.3 (`\label{obs:trees-are-funcs}`, `main.tex:704-706`)**: a canonical `q`-query
decision tree is represented by a finite family of `q + 1` functions `f_i : (Fin (k_i) → ℕ) → ℕ`
(with `q + 1 ≤ 2 * (q + 1)^2` and each `k_i ≤ (q + 1) * (2 * q + 1)`): the first `q` functions
give the label-query indices at each depth and the last gives the boolean output. -/
theorem obs_trees_are_funcs {n q : ℕ} (T : CanonicalTree n q) :
    ∃ (arities : Fin (q + 1) → ℕ) (funcs : (i : Fin (q + 1)) → (Fin (arities i) → ℕ) → ℕ),
      (∀ i, arities i = (i.1 + 1) * (2 * q + 1)) ∧
      (∀ i, arities i ≤ (q + 1) * (2 * q + 1)) ∧
      (∀ (s : Fin q) (balls : Fin (s.1 + 1) → Fin (2 * q + 1) → ℕ)
        (h : arities s.castSucc = (s.1 + 1) * (2 * q + 1)),
        funcs s.castSucc (fun idx =>
          let p := finProdFinEquiv.symm (Fin.cast h idx)
          balls p.1 p.2) = (T.nextIdx s balls).1) ∧
      (∀ (balls : Fin (q + 1) → Fin (2 * q + 1) → ℕ)
        (h : arities (Fin.last q) = (q + 1) * (2 * q + 1)),
        funcs (Fin.last q) (fun idx =>
          let p := finProdFinEquiv.symm (Fin.cast h idx)
          balls p.1 p.2) = if T.out balls then 1 else 0) := by
  let arities : Fin (q + 1) → ℕ := fun i => (i.1 + 1) * (2 * q + 1)
  let funcs : (i : Fin (q + 1)) → (Fin (arities i) → ℕ) → ℕ := fun i x =>
    if h : i.1 < q then
      (T.nextIdx ⟨i.1, h⟩ (fun r j => x (finProdFinEquiv (r, j)))).1
    else
      if T.out (fun r j => x (finProdFinEquiv (⟨r.1, by omega⟩, j))) then 1 else 0
  refine ⟨arities, funcs, fun _ => rfl, fun i => Nat.mul_le_mul_right _ (by omega), ?_, ?_⟩
  · intro s balls _
    simp only [funcs, Fin.val_castSucc, s.2, ↓reduceDIte, Fin.eta]
    congr 1
    apply congrArg (T.nextIdx s)
    funext r j
    simp
  · intro balls _
    simp only [funcs, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
    simp

end CanonicalTree

/-- Trace neighbor queries of `t : QueryTree n 2 N Bool rem` inside the already-collected
radius-`q` cycle balls, stopping at the first `labelQuery` or `ret`. -/
private def canonStepTrace {n N q : ℕ} :
    (rem : ℕ) → QueryTree n 2 N Bool rem → (s : ℕ) →
    (Fin (s + 1) → Fin (2 * q + 1) → ℕ) →
    (ℕ → Option (Fin (s + 1) × ℕ)) →
    (Σ rem' : ℕ, Fin n × (Fin N → QueryTree n 2 N Bool rem') ×
      (ℕ → Option (Fin (s + 1) × ℕ))) ⊕ Bool
  | _, .ret b, _, _, _ => Sum.inr b
  | rem + 1, .labelQuery i k, _, _, posOf => Sum.inl ⟨rem, i, k, posOf⟩
  | rem + 1, .nbrQuery x r k, s, balls, posOf =>
      match posOf x.1 with
      | none => Sum.inr false
      | some (seedIdx, offset) =>
          let nextOff := if r.1 = 0 then offset - 1 else offset + 1
          if hlt : nextOff < 2 * q + 1 then
            let yVal := balls seedIdx ⟨nextOff, hlt⟩
            let o : Option (Fin N) :=
              if hy : yVal < N then some ⟨yVal, hy⟩ else none
            let posOf' : ℕ → Option (Fin (s + 1) × ℕ) := fun z =>
              if z = yVal then some (seedIdx, nextOff) else posOf z
            canonStepTrace rem (k o) s balls posOf'
          else
            Sum.inr false

/-- Replay a `QueryTree` family `alg` across `step` label queries using `step + 1` cycle balls. -/
private def canonReplayState {n N q : ℕ} (alg : Fin N → QueryTree n 2 N Bool q) :
    (step : ℕ) → step ≤ q →
    (Fin (step + 1) → Fin (2 * q + 1) → ℕ) →
    (Σ rem : ℕ, QueryTree n 2 N Bool rem × (ℕ → Option (Fin (step + 1) × ℕ))) ⊕ Bool
  | 0, _, balls =>
      let x0 := balls 0 ⟨q, by omega⟩
      if hx0 : x0 < N then
        let pos0 : ℕ → Option (Fin 1 × ℕ) := fun z => if z = x0 then some (0, q) else none
        Sum.inl ⟨q, alg ⟨x0, hx0⟩, pos0⟩
      else
        Sum.inr false
  | step + 1, hs, balls =>
      let prevBalls : Fin (step + 1) → Fin (2 * q + 1) → ℕ := fun r => balls r.castSucc
      match canonReplayState alg step (Nat.le_of_succ_le hs) prevBalls with
      | Sum.inr b => Sum.inr b
      | Sum.inl ⟨rem, t, posOf⟩ =>
          match canonStepTrace rem t step prevBalls posOf with
          | Sum.inr b => Sum.inr b
          | Sum.inl ⟨rem', _, k, posOfMid⟩ =>
              let newVal := balls (Fin.last (step + 1)) ⟨q, by omega⟩
              if hnew : newVal < N then
                let posOf' : ℕ → Option (Fin (step + 2) × ℕ) := fun z =>
                  if z = newVal then some (Fin.last (step + 1), q)
                  else (posOfMid z).map fun p => (p.1.castSucc, p.2)
                Sum.inl ⟨rem', k ⟨newVal, hnew⟩, posOf'⟩
              else
                Sum.inr false

/-- Any `OnlyDiscovered` `q`-query adaptive algorithm on `cycleGraph n` (`n ≥ 3`) is simulated by
a `CanonicalTree n q` (`\label{sec:canon}`, `main.tex:670-706`). -/
def simulateByCanonical {n N q : ℕ} (hn : 3 ≤ n)
    (alg : Fin N → QueryTree n 2 N Bool q) : CanonicalTree n q where
  nextIdx s balls :=
    match canonReplayState alg s.1 (Nat.le_of_lt s.2) balls with
    | Sum.inr _ => ⟨0, by omega⟩
    | Sum.inl ⟨rem, t, posOf⟩ =>
        match canonStepTrace rem t s.1 balls posOf with
        | Sum.inl ⟨_, i, _, _⟩ => i
        | Sum.inr _ => ⟨0, by omega⟩
  out balls :=
    match canonReplayState alg q le_rfl balls with
    | Sum.inr b => b
    | Sum.inl ⟨rem, t, posOf⟩ =>
        match canonStepTrace rem t q balls posOf with
        | Sum.inl _ => false
        | Sum.inr b => b

/-! ### Helper lemmas verifying `simulateByCanonical` matches `QueryTree.eval` -/

private lemma cycleOffset_center {n : ℕ} (hn : 0 < n) (q : ℕ) (v : Fin n) :
    cycleOffset hn q v q = v := by
  apply Fin.ext
  simp only [cycleOffset]
  have h1 : v.1 + q + q * n - q = v.1 + q * n := by omega
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.2]

private lemma cycleBall_center {n N : ℕ} (hn : 0 < n) (q : ℕ) (L : Fin n ↪ Fin N) (v : Fin n) :
    cycleBall hn q L v ⟨q, by omega⟩ = L v := by
  simp [cycleBall, cycleOffset_center]

private lemma cycleOffset_step_pred {n : ℕ} (hn : 0 < n) (q : ℕ) (v : Fin n)
    {off : ℕ} (h1 : 1 ≤ off) :
    cycleOffset hn q v (off - 1) = GeneralLabelInstance.cyclePred (cycleOffset hn q v off) := by
  apply Fin.ext
  simp only [cycleOffset, GeneralLabelInstance.cyclePred]
  have hqn : q ≤ q * n := Nat.le_mul_of_pos_right q hn
  have ha : v.1 + (off - 1) + q * n - q + n = v.1 + off + q * n - q + (n - 1) := by omega
  have hb : (v.1 + off + q * n - q) % n + n - 1 =
      (v.1 + off + q * n - q) % n + (n - 1) := by omega
  rw [hb, Nat.mod_add_mod, ← ha, Nat.add_mod_right]

private lemma cycleOffset_step_succ {n : ℕ} (hn : 0 < n) (q : ℕ) (v : Fin n) (off : ℕ) :
    cycleOffset hn q v (off + 1) = GeneralLabelInstance.cycleSucc (cycleOffset hn q v off) := by
  apply Fin.ext
  simp only [cycleOffset, GeneralLabelInstance.cycleSucc, Nat.mod_add_mod]
  have hqn : q ≤ q * n := Nat.le_mul_of_pos_right q hn
  have h1 : v.1 + (off + 1) + q * n - q = v.1 + off + q * n - q + 1 := by omega
  rw [h1]

/-- Invariant linking `posOf` to the discovered labels `known` inside `seeds`. -/
private def PosInv {n N s : ℕ} (q : ℕ) (hn : 0 < n) (L : Fin n ↪ Fin N)
    (seeds : Fin (s + 1) → Fin n) (rem : ℕ) (known : Finset (Fin N))
    (posOf : ℕ → Option (Fin (s + 1) × ℕ)) : Prop :=
  ∀ x ∈ known, ∃ (seedIdx : Fin (s + 1)) (off : ℕ) (hlt : off < 2 * q + 1),
    posOf x.1 = some (seedIdx, off) ∧
    rem ≤ off ∧ off + rem ≤ 2 * q ∧
    cycleBall hn q L (seeds seedIdx) ⟨off, hlt⟩ = x

private lemma canonStepTrace_correct {n N q s : ℕ} (hn : 3 ≤ n) (L : Fin n ↪ Fin N)
    (seeds : Fin (s + 1) → Fin n) :
    ∀ {rem : ℕ} (t : QueryTree n 2 N Bool rem) (known : Finset (Fin N))
      (posOf : ℕ → Option (Fin (s + 1) × ℕ)),
      t.OnlyDiscovered known →
      PosInv q (by omega) L seeds rem known posOf →
      let balls : Fin (s + 1) → Fin (2 * q + 1) → ℕ :=
        fun r j => (cycleBall (by omega) q L (seeds r) j).1
      match canonStepTrace rem t s balls posOf with
      | Sum.inr b => b = t.eval (GeneralLabelInstance.cycleInstance hn L)
      | Sum.inl ⟨rem', i, k, posOf'⟩ =>
          rem' + 1 ≤ rem ∧
          ∃ known' : Finset (Fin N),
            (∀ y, (k y).OnlyDiscovered (insert y known')) ∧
            PosInv q (by omega) L seeds (rem' + 1) known' posOf' ∧
            (k (L i)).eval (GeneralLabelInstance.cycleInstance hn L) =
              t.eval (GeneralLabelInstance.cycleInstance hn L)
  | _, .ret b, _, _, _, _ => rfl
  | rem + 1, .labelQuery i k, known, posOf, hdisc, hinv =>
      ⟨le_rfl, known, hdisc, hinv, rfl⟩
  | rem + 1, .nbrQuery x r k, known, posOf, hdisc, hinv => by
      obtain ⟨hxmem, hkdisc⟩ := hdisc
      have hn0 : 0 < n := by omega
      obtain ⟨seedIdx, off, hlt, hpos, hoff1, hoff2, hball⟩ := hinv x hxmem
      let balls : Fin (s + 1) → Fin (2 * q + 1) → ℕ :=
        fun r j => (cycleBall hn0 q L (seeds r) j).1
      let nextOff := if r.1 = 0 then off - 1 else off + 1
      have hnext_lt : nextOff < 2 * q + 1 := by
        dsimp only [nextOff]
        split_ifs <;> omega
      let inst := GeneralLabelInstance.cycleInstance hn L
      let vVert : Fin n := cycleOffset hn0 q (seeds seedIdx) off
      have hx_eq : L vVert = x := by simpa [cycleBall, vVert] using hball
      let nextVert : Fin n :=
        if r.1 = 0 then GeneralLabelInstance.cyclePred vVert
        else GeneralLabelInstance.cycleSucc vVert
      have hnbr : inst.nbrQuery x r = some (L nextVert) := by
        rw [← hx_eq, ← GeneralLabelInstance.cycleInstance_label hn L,
          GeneralLabelInstance.nbrQuery_label]
        fin_cases r <;> simp [inst, nextVert]
      have hnextBall : cycleBall hn0 q L (seeds seedIdx) ⟨nextOff, hnext_lt⟩ = L nextVert := by
        fin_cases r
        · simp only [↓reduceIte, nextOff, nextVert, vVert, cycleBall]
          rw [cycleOffset_step_pred hn0 q (seeds seedIdx) (by omega)]
        · simp only [one_ne_zero, ↓reduceIte, nextOff, nextVert, vVert, cycleBall]
          rw [cycleOffset_step_succ hn0 q (seeds seedIdx) off]
      have hyVal_eq : balls seedIdx ⟨nextOff, hnext_lt⟩ = (L nextVert).1 := by
        simpa [balls] using congrArg Fin.val hnextBall
      have hy_lt : balls seedIdx ⟨nextOff, hnext_lt⟩ < N := by
        rw [hyVal_eq]; exact (L nextVert).2
      have ho_eq : (if hy : balls seedIdx ⟨nextOff, hnext_lt⟩ < N
          then some ⟨balls seedIdx ⟨nextOff, hnext_lt⟩, hy⟩ else none) = some (L nextVert) := by
        simp only [hy_lt, ↓reduceDIte]
        exact congrArg some (Fin.ext hyVal_eq)
      let posOf' : ℕ → Option (Fin (s + 1) × ℕ) := fun z =>
        if z = balls seedIdx ⟨nextOff, hnext_lt⟩ then some (seedIdx, nextOff) else posOf z
      have hinv' : PosInv q hn0 L seeds rem (insert (L nextVert) known) posOf' := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz'
        · refine ⟨seedIdx, nextOff, hnext_lt, ?_, ?_, ?_, hnextBall⟩
          · simp [posOf', hyVal_eq]
          · dsimp only [nextOff]; split_ifs <;> omega
          · dsimp only [nextOff]; split_ifs <;> omega
        · by_cases hzeq : z.1 = balls seedIdx ⟨nextOff, hnext_lt⟩
          · have hzval : z = L nextVert := Fin.ext (hzeq.trans hyVal_eq)
            subst hzval
            refine ⟨seedIdx, nextOff, hnext_lt, ?_, ?_, ?_, hnextBall⟩
            · simp [posOf', hyVal_eq]
            · dsimp only [nextOff]; split_ifs <;> omega
            · dsimp only [nextOff]; split_ifs <;> omega
          · obtain ⟨si, o', ho'lt, hpo', ho1, ho2, hbo'⟩ := hinv z hz'
            refine ⟨si, o', ho'lt, ?_, by omega, by omega, hbo'⟩
            simp [posOf', hzeq, hpo']
      have hstep_eq : canonStepTrace (rem + 1) (.nbrQuery x r k) s balls posOf =
          canonStepTrace rem (k (some (L nextVert))) s balls posOf' := by
        simp only [canonStepTrace, hpos, nextOff, hnext_lt, ↓reduceDIte, ho_eq, posOf']
      have heval_eq : (QueryTree.nbrQuery x r k).eval inst = (k (some (L nextVert))).eval inst := by
        simp [QueryTree.eval_nbrQuery, hnbr]
      have ih := canonStepTrace_correct hn L seeds (k (some (L nextVert)))
        (insert (L nextVert) known) posOf' (hkdisc (some (L nextVert))) hinv'
      dsimp only at ih ⊢
      rw [hstep_eq]
      cases htr : canonStepTrace rem (k (some (L nextVert))) s balls posOf' with
      | inr b =>
          rw [htr] at ih
          exact ih.trans heval_eq.symm
      | inl res =>
          rw [htr] at ih
          rcases res with ⟨rem', i, k', posOfMid⟩
          obtain ⟨hle, known', hk', hinvMid, heval'⟩ := ih
          exact ⟨by omega, known', hk', hinvMid, heval'.trans heval_eq.symm⟩

/-- **Exact simulation theorem (`\label{sec:canon}`, `main.tex:670-706`)**: for every
`OnlyDiscovered` `q`-query adaptive algorithm `alg` on `cycleGraph n` (`n ≥ 3`), the canonical
decision tree `simulateByCanonical hn alg` outputs the exact same boolean on every labeling `L`
and every input vertex `v`. -/
theorem simulateByCanonical_eval {n N q : ℕ} (hn : 3 ≤ n)
    (alg : Fin N → QueryTree n 2 N Bool q)
    (hdisc : ∀ x : Fin N, (alg x).OnlyDiscovered {x})
    (L : Fin n ↪ Fin N) (v : Fin n) :
    (simulateByCanonical hn alg).eval (by omega) L v =
      (alg (L v)).eval (GeneralLabelInstance.cycleInstance hn L) := by
  have hn0 : 0 < n := by omega
  let T := simulateByCanonical hn alg
  let inst := GeneralLabelInstance.cycleInstance hn L
  have hreplay : ∀ (s : ℕ) (hs : s ≤ q),
      match canonReplayState alg s hs (T.ballSeq hn0 L v s hs) with
      | Sum.inr b => b = (alg (L v)).eval inst
      | Sum.inl ⟨rem, t, posOf⟩ =>
          s + rem ≤ q ∧
          ∃ known : Finset (Fin N),
            t.OnlyDiscovered known ∧
            PosInv q hn0 L (T.seedSeq hn0 L v s hs) rem known posOf ∧
            t.eval inst = (alg (L v)).eval inst := by
    intro s
    induction s with
    | zero =>
        intro hs
        have hball0 : T.ballSeq hn0 L v 0 hs 0 ⟨q, by omega⟩ = (L v).1 := by
          simp [CanonicalTree.ballSeq, CanonicalTree.seedSeq, cycleBall_center]
        have hlt : T.ballSeq hn0 L v 0 hs 0 ⟨q, by omega⟩ < N := by
          rw [hball0]; exact (L v).2
        simp only [canonReplayState, hlt, ↓reduceDIte]
        have hfin : (⟨T.ballSeq hn0 L v 0 hs 0 ⟨q, by omega⟩, hlt⟩ : Fin N) = L v :=
          Fin.ext hball0
        rw [hfin]
        refine ⟨by omega, {L v}, hdisc (L v), ?_, rfl⟩
        intro z hz
        rw [mem_singleton.mp hz]
        refine ⟨0, q, by omega, ?_, le_rfl, by omega, ?_⟩
        · simp [hball0]
        · simpa [CanonicalTree.seedSeq] using cycleBall_center hn0 q L v
    | succ s ih =>
        intro hs
        have hs' : s ≤ q := Nat.le_of_succ_le hs
        have hprevBalls : (fun r : Fin (s + 1) => T.ballSeq hn0 L v (s + 1) hs r.castSucc) =
            T.ballSeq hn0 L v s hs' := by
          funext r j
          simp [CanonicalTree.ballSeq, CanonicalTree.seedSeq_castSucc]
        simp only [canonReplayState, hprevBalls]
        have hih := ih hs'
        cases hst : canonReplayState alg s hs' (T.ballSeq hn0 L v s hs') with
        | inr b =>
            rw [hst] at hih
            exact hih
        | inl st =>
            rw [hst] at hih
            rcases st with ⟨rem, t, posOf⟩
            dsimp only
            obtain ⟨hrem, known, htd, hinv, heval⟩ := hih
            have htr := canonStepTrace_correct hn L (T.seedSeq hn0 L v s hs') t known posOf htd hinv
            change (match canonStepTrace rem t s (T.ballSeq hn0 L v s hs') posOf with
              | Sum.inr b => b = t.eval inst
              | Sum.inl ⟨rem', i, k, posOf'⟩ =>
                  rem' + 1 ≤ rem ∧
                  ∃ known' : Finset (Fin N),
                    (∀ y, (k y).OnlyDiscovered (insert y known')) ∧
                    PosInv q hn0 L (T.seedSeq hn0 L v s hs') (rem' + 1) known' posOf' ∧
                    (k (L i)).eval inst = t.eval inst) at htr
            cases htrCase : canonStepTrace rem t s (T.ballSeq hn0 L v s hs') posOf with
            | inr b =>
                rw [htrCase] at htr
                exact htr.trans heval
            | inl res =>
                rw [htrCase] at htr
                rcases res with ⟨rem', i, k, posOfMid⟩
                dsimp only
                obtain ⟨hle, known', hkdisc, hinvMid, hkeval⟩ := htr
                have hnextIdx : T.nextIdx ⟨s, hs⟩ (T.ballSeq hn0 L v s hs') = i := by
                  have hdef : ∀ balls, T.nextIdx ⟨s, hs⟩ balls =
                      match canonReplayState alg s hs' balls with
                      | Sum.inr _ => ⟨0, hn0⟩
                      | Sum.inl ⟨rem, t, posOf⟩ =>
                          match canonStepTrace rem t s balls posOf with
                          | Sum.inl ⟨_, i, _, _⟩ => i
                          | Sum.inr _ => ⟨0, hn0⟩ := by
                    intro balls
                    simp only [T, simulateByCanonical]
                    cases canonReplayState alg s hs' balls with
                    | inr _ => rfl
                    | inl st =>
                        rcases st with ⟨rem₁, t₁, posOf₁⟩
                        dsimp only
                        cases canonStepTrace rem₁ t₁ s balls posOf₁ <;> rfl
                  rw [hdef, hst]
                  dsimp only
                  rw [htrCase]
                have hlastSeed : T.seedSeq hn0 L v (s + 1) hs (Fin.last (s + 1)) = i := by
                  rw [CanonicalTree.seedSeq_last, hnextIdx]
                have hlastBall :
                    T.ballSeq hn0 L v (s + 1) hs (Fin.last (s + 1)) ⟨q, by omega⟩ = (L i).1 := by
                  simp [CanonicalTree.ballSeq, hlastSeed, cycleBall_center]
                have hnewLt :
                    T.ballSeq hn0 L v (s + 1) hs (Fin.last (s + 1)) ⟨q, by omega⟩ < N := by
                  rw [hlastBall]; exact (L i).2
                simp only [hnewLt, ↓reduceDIte]
                have hfin : (⟨T.ballSeq hn0 L v (s + 1) hs (Fin.last (s + 1)) ⟨q, by omega⟩,
                    hnewLt⟩ : Fin N) = L i := Fin.ext hlastBall
                rw [hfin]
                refine ⟨by omega, insert (L i) known', hkdisc (L i), ?_, hkeval.trans heval⟩
                intro z hz
                rcases mem_insert.mp hz with rfl | hz'
                · refine ⟨Fin.last (s + 1), q, by omega, ?_, by omega, by omega, ?_⟩
                  · simp [hlastBall]
                  · rw [hlastSeed]; exact cycleBall_center hn0 q L i
                · by_cases hzeq :
                      z.1 = T.ballSeq hn0 L v (s + 1) hs (Fin.last (s + 1)) ⟨q, by omega⟩
                  · have hzval : z = L i := Fin.ext (hzeq.trans hlastBall)
                    subst hzval
                    refine ⟨Fin.last (s + 1), q, by omega, ?_, by omega, by omega, ?_⟩
                    · simp [hlastBall]
                    · rw [hlastSeed]; exact cycleBall_center hn0 q L i
                  · obtain ⟨si, o', ho'lt, hpo', ho1, ho2, hbo'⟩ := hinvMid z hz'
                    refine ⟨si.castSucc, o', ho'lt, ?_, by omega, by omega, ?_⟩
                    · simp [hzeq, hpo']
                    · rw [CanonicalTree.seedSeq_castSucc]; exact hbo'
  have hq := hreplay q le_rfl
  change (match canonReplayState alg q le_rfl (T.ballSeq hn0 L v q le_rfl) with
    | Sum.inr b => b
    | Sum.inl ⟨rem, t, posOf⟩ =>
        match canonStepTrace rem t q (T.ballSeq hn0 L v q le_rfl) posOf with
        | Sum.inl _ => false
        | Sum.inr b => b) = (alg (L v)).eval inst
  cases hst : canonReplayState alg q le_rfl (T.ballSeq hn0 L v q le_rfl) with
  | inr b =>
      rw [hst] at hq
      exact hq
  | inl st =>
      rw [hst] at hq
      rcases st with ⟨rem, t, posOf⟩
      obtain ⟨hrem, known, htd, hinv, heval⟩ := hq
      have hrem0 : rem = 0 := by omega
      subst hrem0
      cases t with
      | ret b => simpa [canonStepTrace, QueryTree.eval_ret] using heval

/-- Concrete non-vacuity witness for `GeneralLabelInstance` and `IsPartitionOracleOn`: the
`4`-cycle with a `0`-bit deterministic `1`-query-budget singleton partition oracle at `ε = 1`. -/
theorem nonvacuity_partition_oracle :
    ∃ (inst : GeneralLabelInstance 4 2 8)
      (alg : (Fin 0 → Bool) → Fin 8 → QueryTree 4 2 8 (Finset (Fin 8)) 1),
      inst.graph = cycleGraph 4 ∧
      IsPartitionOracleOn 1 inst alg := by
  classical
  let L : Fin 4 ↪ Fin 8 := ⟨fun i => ⟨2 * i.1, by omega⟩, fun a b h => by
    have : 2 * a.1 = 2 * b.1 := congrArg Fin.val h
    exact Fin.ext (by omega)⟩
  let inst := GeneralLabelInstance.cycleInstance (n := 4) (N := 8) (by omega) L
  let alg : (Fin 0 → Bool) → Fin 8 → QueryTree 4 2 8 (Finset (Fin 8)) 1 :=
    fun _ x => .ret {x}
  refine ⟨inst, alg, GeneralLabelInstance.cycleInstance_graph (by omega) L, ?_⟩
  refine
    { onlyDiscovered := fun _ _ => QueryTree.onlyDiscovered_ret _ _
      subset_labels := fun _ v => by
        simp only [alg, QueryTree.eval_ret, singleton_subset_iff, mem_image, mem_univ, true_and]
        exact ⟨v, rfl⟩
      mem_self := fun _ v => by
        simp [alg, QueryTree.eval_ret, pullBackLabels]
      consistent := fun _ v u hu => by
        simp only [alg, QueryTree.eval_ret, pullBackLabels, mem_filter, mem_univ, true_and,
          mem_singleton] at hu ⊢
        rw [inst.label.injective hu]
      connected := fun r v => by
        have hpb : pullBackLabels inst ((alg r (inst.label v)).eval inst) = {v} := by
          ext u
          simp [alg, QueryTree.eval_ret, pullBackLabels, inst.label.injective.eq_iff]
        rw [hpb]
        have : Nonempty (({v} : Finset (Fin 4)) : Set (Fin 4)) :=
          ⟨⟨v, by simp⟩⟩
        refine ⟨fun a b => ?_⟩
        have ha : a.1 = v := by simpa using a.2
        have hb : b.1 = v := by simpa using b.2
        have hab : a = b := Subtype.ext (ha.trans hb.symm)
        subst hab
        exact .refl _
      card_le := fun r v => by
        have hpb : pullBackLabels inst ((alg r (inst.label v)).eval inst) = {v} := by
          ext u
          simp [alg, QueryTree.eval_ret, pullBackLabels, inst.label.injective.eq_iff]
        rw [hpb]
        simp
      cut_bound := ?_ }
  intro good
  have hgood : good = Finset.univ := by
    ext r
    simp only [good, mem_filter, mem_univ, true_and, iff_true]
    have hle : crossingEdgeCount inst.graph
        (fun v => pullBackLabels inst ((alg r (inst.label v)).eval inst)) ≤ 4 * 2 := by
      have h2 := two_mul_crossingEdgeCount inst.graph
        (fun v => pullBackLabels inst ((alg r (inst.label v)).eval inst))
      have hcard : #((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p =>
          inst.graph.Adj p.1 p.2 ∧
            pullBackLabels inst ((alg r (inst.label p.1)).eval inst) ≠
              pullBackLabels inst ((alg r (inst.label p.2)).eval inst)) ≤ 16 := by
        calc _ ≤ #(Finset.univ : Finset (Fin 4 × Fin 4)) := card_filter_le _ _
          _ = 16 := by decide
      omega
    have hcast : (crossingEdgeCount inst.graph
        (fun v => pullBackLabels inst ((alg r (inst.label v)).eval inst)) : ℝ) ≤ (4 * 2 : ℕ) := by
      exact_mod_cast hle
    norm_num at hcast ⊢
    linarith
  rw [hgood, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  norm_num

end Papers.arxiv_2605_23509
