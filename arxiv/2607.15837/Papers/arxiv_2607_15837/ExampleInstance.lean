module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Ghannam, Ambros Gleixner, Gioni
   Mexi, Edward Lam, "A Numerically-safe Branch-Price-and-Cut Algorithm for the
   Length-Constrained Cycle Partition Problem", arXiv:2607.15837 (v1),
   https://arxiv.org/abs/2607.15837v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15837.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Motivating 5-Node LCCP Instance (Example 1)

Formalizes the 5-node LCCP instance from Section 1 of Ghannam, Gleixner, Mexi, and Lam,
`arXiv:2607.15837v1`, proving
that `(a, b, d, e, c, a)` is the unique undirected Hamiltonian cycle, violates the length constraint
(`7 > 4`), forces at least `2` cycles in any feasible partition, and is solved to optimality by
`{(a, b, c, a), (d, e, d)}`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2607_15837.ExNode`, `exAdj`, `exGraph`, `exTravelTime`, `exCritTime`.
- `Papers.arxiv_2607_15837.exHamCycle`, `exHamCycle_unique`, `not_isLengthFeasible_exHamCycle`.
- `Papers.arxiv_2607_15837.two_le_card_of_ex_isCyclePartition`,
  `Papers.arxiv_2607_15837.exOptimalPartition`,
  `Papers.arxiv_2607_15837.exOptimalPartition_optimal`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2607.15837v1`):
- `\label{fig:example-instance}`, `\label{ex:lccp-instance}` (lines 105–148).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_15837

/-- The 5 vertices `a, b, c, d, e` of the motivating LCCP instance. -/
inductive ExNode : Type
  /-- Left degree-2 vertex (`q = 5`). -/ | a
  /-- Upper-middle degree-3 vertex (`q = 4`). -/ | b
  /-- Lower-middle degree-3 vertex (`q = 4`). -/ | c
  /-- Upper-right degree-2 vertex (`q = 6`). -/ | d
  /-- Lower-right degree-2 vertex (`q = 6`). -/ | e
  deriving DecidableEq, Repr

namespace ExNode

/-- Explicit `Fintype` enumeration `{a, b, c, d, e}` of `ExNode`. -/
instance instFintype : Fintype ExNode where
  elems := {.a, .b, .c, .d, .e}
  complete x := by cases x <;> simp

@[simp, grind =] lemma card_eq : Fintype.card ExNode = 5 := rfl

end ExNode

/-- Boolean adjacency function for the 5-node LCCP instance graph. -/
@[expose] def exAdj : ExNode → ExNode → Bool
  | .a, .b | .b, .a | .a, .c | .c, .a | .b, .c | .c, .b => true
  | .b, .d | .d, .b | .c, .e | .e, .c | .d, .e | .e, .d => true
  | _, _ => false

lemma exAdj_def (u v : ExNode) :
    exAdj u v =
      match u, v with
      | .a, .b | .b, .a | .a, .c | .c, .a | .b, .c | .c, .b => true
      | .b, .d | .d, .b | .c, .e | .e, .c | .d, .e | .e, .d => true
      | _, _ => false := by
  cases u <;> cases v <;> rfl

/-- Undirected 5-node graph `exGraph` with edges `{a,b}, {a,c}, {b,c}, {b,d}, {c,e}, {d,e}`. -/
def exGraph : SimpleGraph ExNode where
  Adj u v := exAdj u v = true
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [exAdj]⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp [exAdj] at h⟩

/-- Computable `DecidableRel` instance on `exGraph.Adj`. -/
instance instDecidableRelExGraphAdj : DecidableRel exGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (exAdj u v = true))

@[simp, grind =] lemma exGraph_adj_iff (u v : ExNode) : exGraph.Adj u v ↔ exAdj u v = true := by
  rfl

/-- Symmetric edge travel times `exTravelTime`: `1` on `{a,b}, {a,c}, {b,c}, {d,e}` and `2` on
`{b,d}, {c,e}`. -/
@[expose] def exTravelTime : ExNode → ExNode → ℝ
  | .a, .b | .b, .a | .a, .c | .c, .a | .b, .c | .c, .b | .d, .e | .e, .d => 1
  | .b, .d | .d, .b | .c, .e | .e, .c => 2
  | _, _ => 0

lemma exTravelTime_def (u v : ExNode) :
    exTravelTime u v =
      match u, v with
      | .a, .b | .b, .a | .a, .c | .c, .a | .b, .c | .c, .b | .d, .e | .e, .d => 1
      | .b, .d | .d, .b | .c, .e | .e, .c => 2
      | _, _ => 0 := by
  cases u <;> cases v <;> rfl

theorem exTravelTime_symm (u v : ExNode) : exTravelTime u v = exTravelTime v u := by
  cases u <;> cases v <;> rfl

theorem exTravelTime_nonneg (u v : ExNode) : 0 ≤ exTravelTime u v := by
  cases u <;> cases v <;> norm_num [exTravelTime]

/-- Node critical times `exCritTime`: `(a, b, c, d, e) ↦ (5, 4, 4, 6, 6)`. -/
@[expose] def exCritTime : ExNode → ℝ
  | .a => 5 | .b => 4 | .c => 4 | .d => 6 | .e => 6

lemma exCritTime_def (u : ExNode) :
    exCritTime u = match u with | .a => 5 | .b => 4 | .c => 4 | .d => 6 | .e => 6 := by
  cases u <;> rfl

theorem exCritTime_pos (u : ExNode) : 0 < exCritTime u := by cases u <;> norm_num [exCritTime]

private lemma getElem_congr_ex {α : Type*} (l : List α) {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (hab : a = b) : l[a]'ha = l[b]'hb := by
  subst hab; rfl

/-- Rooted representation `(a, b, d, e, c, a)` of the Hamiltonian cycle in `exGraph`. -/
def exHamPreCycle : PreCycle exGraph where
  verts := [.a, .b, .d, .e, .c]
  verts_ne_nil := by simp
  nodup := by decide
  adj_cyclic _ := fun ⟨k, hk⟩ ↦ by
    match k with
    | 0 | 1 | 2 | 3 | 4 => simp [exGraph, exAdj]
    | k + 5 => simp at hk

/-- Undirected Hamiltonian cycle `(a, b, d, e, c, a)` in `exGraph`. -/
def exHamCycle : ElementaryCycle exGraph := ElementaryCycle.mk exHamPreCycle

lemma exHamCycle_def : exHamCycle = ElementaryCycle.mk exHamPreCycle := by rfl

@[simp, grind =] theorem exHamCycle_nodes : exHamCycle.nodes = Finset.univ := by
  rw [exHamCycle_def, ElementaryCycle.nodes_mk]
  ext x; cases x <;> decide

@[simp, grind =] theorem exHamCycle_travelTime : exHamCycle.travelTime exTravelTime = 7 := by
  rw [exHamCycle_def, ElementaryCycle.travelTime_mk_of_symm exTravelTime_symm,
    ite_eq_right_iff.mpr (by decide), ← List.sum_ofFn]
  have hof : (List.ofFn fun k : Fin exHamPreCycle.verts.length ↦
      exTravelTime (exHamPreCycle.verts[k.1])
        (exHamPreCycle.verts[(k.1 + 1) % exHamPreCycle.verts.length]'(Nat.mod_lt _
          exHamPreCycle.length_pos))) = [1, 2, 1, 2, 1] := by
    refine List.ext_getElem (by simp [exHamPreCycle]) fun i _ hi2 ↦ ?_
    simp only [List.getElem_ofFn, exHamPreCycle]
    rcases i with _ | _ | _ | _ | _ | _
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd hi2 (by simp)
  rw [hof]; norm_num

@[simp, grind =] theorem exHamCycle_critTime : exHamCycle.critTime exCritTime = 4 := by
  apply le_antisymm ((ElementaryCycle.critTime_le_of_mem exCritTime (i := .b) (by simp)).trans_eq
    rfl)
  rw [ElementaryCycle.le_critTime_iff]; intro x _; cases x <;> norm_num [exCritTime]

/-- `exHamCycle` violates the length constraint (`7 > 4`). -/
theorem not_isLengthFeasible_exHamCycle :
    ¬ exHamCycle.IsLengthFeasible exTravelTime exCritTime := by
  rw [ElementaryCycle.isLengthFeasible_iff, exHamCycle_travelTime, exHamCycle_critTime]; norm_num

private lemma exHam_cases (v₁ v₂ v₃ v₄ : ExNode)
    (hnd : [ExNode.a, v₁, v₂, v₃, v₄].Nodup)
    (h01 : exAdj .a v₁ = true) (h12 : exAdj v₁ v₂ = true) (h23 : exAdj v₂ v₃ = true)
    (h34 : exAdj v₃ v₄ = true) (h40 : exAdj v₄ .a = true) :
    [ExNode.a, v₁, v₂, v₃, v₄] = [.a, .b, .d, .e, .c] ∨
      [ExNode.a, v₁, v₂, v₃, v₄] = [.a, .c, .e, .d, .b] := by
  cases v₁ <;> cases v₄ <;> cases v₂ <;> cases v₃ <;> revert hnd h01 h12 h23 h34 h40 <;> decide

/-- `exHamCycle` is the **unique** undirected Hamiltonian cycle in `exGraph`. -/
theorem exHamCycle_unique : ∃! C : ElementaryCycle exGraph, C.nodes = Finset.univ := by
  refine ⟨exHamCycle, exHamCycle_nodes, fun C hC ↦ ?_⟩
  obtain ⟨c, rfl⟩ := C.exists_rep
  have hcard : c.verts.length = 5 := by
    rw [← ElementaryCycle.card_nodes_mk, hC, Finset.card_univ, ExNode.card_eq]
  have ha_mem : ExNode.a ∈ c.verts := by
    rw [← ElementaryCycle.mem_nodes_mk, hC]; exact Finset.mem_univ _
  obtain ⟨idx, hidx, ha_eq⟩ := List.mem_iff_getElem.mp ha_mem
  let l : List ExNode := c.verts.rotate idx
  have hl_rot : c.verts ~r l := ⟨idx, rfl⟩
  have hl_len : l.length = 5 := by simp [l, List.length_rotate, hcard]
  have hl_nodup : l.Nodup := (List.IsRotated.nodup_iff hl_rot).mp c.nodup
  have hl0 : l[0]'(by omega) = .a := by
    simp [l, List.getElem_rotate, Nat.mod_eq_of_lt hidx, ha_eq]
  have hl_adj : ∀ (i : ℕ) (hi : i < 5),
      exAdj (l[i]'(by omega)) (l[(i + 1) % 5]'(by omega)) = true := fun i hi ↦ by
    have hpos : 0 < c.verts.length := by omega
    have h1 : l[i]'(by omega) = c.verts[(i + idx) % c.verts.length]'(Nat.mod_lt _ hpos) := by
      simp [l, List.getElem_rotate]
    have h2 : l[(i + 1) % 5]'(by omega) =
        c.verts[((i + idx) % c.verts.length + 1) % c.verts.length]'(Nat.mod_lt _ hpos) := by
      simp only [l, List.getElem_rotate, hcard]
      refine getElem_congr_ex c.verts _ _ ?_
      rw [Nat.mod_add_mod, show i + 1 + idx = i + idx + 1 by omega, ← Nat.mod_add_mod]
    rw [← exGraph_adj_iff, h1, h2]
    exact c.adj_cyclic (by omega) ⟨(i + idx) % c.verts.length, Nat.mod_lt _ hpos⟩
  obtain ⟨v₀, v₁, v₂, v₃, v₄, hl_eq⟩ : ∃ v₀ v₁ v₂ v₃ v₄, l = [v₀, v₁, v₂, v₃, v₄] := by
    have h4 : 4 < l.length := by omega
    have h3 : 3 < l.length := by omega
    have h2 : 2 < l.length := by omega
    have h1 : 1 < l.length := by omega
    have h0 : 0 < l.length := by omega
    refine ⟨l[0]'h0, l[1]'h1, l[2]'h2, l[3]'h3, l[4]'h4, ?_⟩
    refine List.ext_getElem (by simpa using hl_len) fun i hi1 hi2 ↦ ?_
    rcases i with _ | _ | _ | _ | _ | _ <;> first | rfl | omega
  rw [hl_eq] at hl_nodup hl_rot
  obtain rfl : v₀ = .a := by simpa [hl_eq] using hl0
  have h01 : exAdj .a v₁ = true := by simpa [hl_eq] using hl_adj 0 (by decide)
  have h12 : exAdj v₁ v₂ = true := by simpa [hl_eq] using hl_adj 1 (by decide)
  have h23 : exAdj v₂ v₃ = true := by simpa [hl_eq] using hl_adj 2 (by decide)
  have h34 : exAdj v₃ v₄ = true := by simpa [hl_eq] using hl_adj 3 (by decide)
  have h40 : exAdj v₄ .a = true := by simpa [hl_eq] using hl_adj 4 (by decide)
  have hcases := exHam_cases v₁ v₂ v₃ v₄ hl_nodup h01 h12 h23 h34 h40
  rw [exHamCycle_def, ElementaryCycle.mk_eq_mk_iff, PreCycle.dihedralEquiv_iff]
  refine hcases.elim (fun hfwd ↦ Or.inl ?_) fun hrev ↦ Or.inr ?_
  · exact hl_rot.trans (hfwd ▸ List.IsRotated.refl _)
  · have hrev' : c.verts.reverse ~r [ExNode.a, v₁, v₂, v₃, v₄].reverse :=
      List.isRotated_reverse_iff.mpr hl_rot
    rw [hrev] at hrev'
    exact hrev'.trans ⟨4, rfl⟩

/-- Every feasible cycle partition of `(exGraph, exTravelTime, exCritTime)` has `2 ≤ P.card`. -/
theorem two_le_card_of_ex_isCyclePartition
    {P : Finset (FeasibleCycle exGraph exTravelTime exCritTime)} (hP : IsCyclePartition P) :
    2 ≤ P.card := by
  by_contra hlt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : P.card ≤ 1) with h0 | h1
  · rw [Finset.card_eq_zero] at h0; subst h0
    have hcov := (isCyclePartition_iff.mp hP).2
    rw [Finset.biUnion_empty] at hcov
    exact Finset.notMem_empty ExNode.a (hcov ▸ Finset.mem_univ _)
  · obtain ⟨C, rfl⟩ := Finset.card_eq_one.mp h1
    have hcov := (isCyclePartition_iff.mp hP).2
    rw [Finset.singleton_biUnion] at hcov
    exact not_isLengthFeasible_exHamCycle (exHamCycle_unique.unique hcov exHamCycle_nodes ▸ C.2)

/-- First optimal cycle `C₁ = (a, b, c, a)` in `exGraph`. -/
def exCycle1 : ElementaryCycle exGraph :=
  ElementaryCycle.mk ⟨[.a, .b, .c], by simp, by decide, fun _ ⟨k, hk⟩ ↦ by
    match k with
    | 0 | 1 | 2 => simp [exGraph, exAdj]
    | k + 3 => simp at hk⟩

lemma exCycle1_def : exCycle1 = ElementaryCycle.mk ⟨[.a, .b, .c], by simp, by decide,
    fun _ ⟨k, hk⟩ ↦ by
      match k with
      | 0 | 1 | 2 => simp [exGraph, exAdj]
      | k + 3 => simp at hk⟩ := by rfl

/-- Second optimal cycle `C₂ = (d, e, d)` in `exGraph`. -/
def exCycle2 : ElementaryCycle exGraph := ElementaryCycle.twoCycle (u := .d) (v := .e) (by decide)

@[simp, grind =] theorem exCycle1_nodes : exCycle1.nodes = {.a, .b, .c} := by
  ext x; cases x <;> simp [exCycle1]

@[simp, grind =] theorem exCycle2_nodes : exCycle2.nodes = {.d, .e} := by simp [exCycle2]

@[simp, grind =] theorem exCycle1_travelTime : exCycle1.travelTime exTravelTime = 3 := by
  change (ElementaryCycle.mk _).travelTime exTravelTime = 3
  rw [ElementaryCycle.travelTime_mk_of_symm exTravelTime_symm, ite_eq_right_iff.mpr (by decide)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  rw [Fin.sum_univ_three]
  dsimp [exTravelTime]
  norm_num

@[simp, grind =] theorem exCycle1_critTime : exCycle1.critTime exCritTime = 4 := by
  apply le_antisymm ((ElementaryCycle.critTime_le_of_mem exCritTime (i := .b) (by simp)).trans_eq
    rfl)
  rw [ElementaryCycle.le_critTime_iff]; intro x hx; rw [exCycle1_nodes] at hx
  rcases x with _ | _ | _ | _ | _ <;> simp at hx <;> norm_num [exCritTime]

@[simp, grind =] theorem exCycle2_travelTime : exCycle2.travelTime exTravelTime = 2 := by
  simp [exCycle2, exTravelTime]; norm_num

@[simp, grind =] theorem exCycle2_critTime : exCycle2.critTime exCritTime = 6 := by
  simp [exCycle2, exCritTime]

/-- `exCycle1 = (a, b, c, a)` is length-feasible (`3 ≤ 4`). -/
theorem isLengthFeasible_exCycle1 : exCycle1.IsLengthFeasible exTravelTime exCritTime := by
  rw [ElementaryCycle.isLengthFeasible_iff, exCycle1_travelTime, exCycle1_critTime]; norm_num

/-- `exCycle2 = (d, e, d)` is length-feasible (`2 ≤ 6`). -/
theorem isLengthFeasible_exCycle2 : exCycle2.IsLengthFeasible exTravelTime exCritTime := by
  rw [ElementaryCycle.isLengthFeasible_iff, exCycle2_travelTime, exCycle2_critTime]; norm_num

/-- Feasible cycle element `C₁ ∈ Ω` for `(a, b, c, a)`. -/
def exFeasibleCycle1 : FeasibleCycle exGraph exTravelTime exCritTime :=
  ⟨exCycle1, isLengthFeasible_exCycle1⟩

@[simp, grind =] lemma exFeasibleCycle1_val : exFeasibleCycle1.1 = exCycle1 := by rfl

/-- Feasible cycle element `C₂ ∈ Ω` for `(d, e, d)`. -/
def exFeasibleCycle2 : FeasibleCycle exGraph exTravelTime exCritTime :=
  ⟨exCycle2, isLengthFeasible_exCycle2⟩

/-- Optimal 2-cycle partition `{C₁, C₂}` on `(exGraph, exTravelTime, exCritTime)`. -/
def exOptimalPartition : Finset (FeasibleCycle exGraph exTravelTime exCritTime) :=
  {exFeasibleCycle1, exFeasibleCycle2}

/-- `exOptimalPartition` has cardinality `2` and forms a valid `IsCyclePartition`. -/
theorem isCyclePartition_exOptimalPartition :
    IsCyclePartition exOptimalPartition ∧ exOptimalPartition.card = 2 := by
  have hne : exFeasibleCycle1 ≠ exFeasibleCycle2 := fun h ↦ by
    have hn := congrArg (fun C : FeasibleCycle exGraph exTravelTime exCritTime ↦
      ExNode.a ∈ C.1.nodes) h
    simp [exFeasibleCycle1, exFeasibleCycle2] at hn
  refine ⟨isCyclePartition_iff.mpr ⟨fun C₁ hC₁ C₂ hC₂ hne12 ↦ ?_, ?_⟩, Finset.card_pair hne⟩
  · simp only [exOptimalPartition, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hC₁ hC₂
    rcases hC₁ with rfl | rfl <;> rcases hC₂ with rfl | rfl
    · exact absurd rfl hne12
    · change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
      cases x <;> simp [exFeasibleCycle1, exFeasibleCycle2] at hx1 hx2
    · change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
      cases x <;> simp [exFeasibleCycle1, exFeasibleCycle2] at hx1 hx2
    · exact absurd rfl hne12
  · ext x; cases x <;> simp [exOptimalPartition, exFeasibleCycle1, exFeasibleCycle2]

/-- `exOptimalPartition = {(a, b, c, a), (d, e, d)}` achieves the minimum cardinality `2` among
all feasible cycle partitions of `(exGraph, exTravelTime, exCritTime)`. -/
theorem exOptimalPartition_optimal :
    IsCyclePartition exOptimalPartition ∧ exOptimalPartition.card = 2 ∧
      ∀ P : Finset (FeasibleCycle exGraph exTravelTime exCritTime),
        IsCyclePartition P → exOptimalPartition.card ≤ P.card :=
  ⟨isCyclePartition_exOptimalPartition.1, isCyclePartition_exOptimalPartition.2,
    fun _ hP ↦ isCyclePartition_exOptimalPartition.2.trans_le
      (two_le_card_of_ex_isCyclePartition hP)⟩

end Papers.arxiv_2607_15837
