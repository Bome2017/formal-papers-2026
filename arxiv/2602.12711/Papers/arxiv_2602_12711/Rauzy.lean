module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitatsu Tomita, Tomohiro I, "Another Way to
   Lower the Bound for Distinct Squares", arXiv:2602.12711, https://arxiv.org/abs/2602.12711.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Bounds.Defs
public import PaperLib.Combinatorics.Graph.CycleSpace
public import PaperLib.Combinatorics.Graph.Tree
public import Papers.arxiv_2602_12711.Words
public import TauCeti.Combinatorics.Graph.Orientation.Walk

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Rotate
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Multigraph Cycle Independence, Berge's Theorem, and Rauzy Graphs for `arXiv:2602.12711`

This module formalizes the graph-theoretic preliminaries from Section 2 of
Eitatsu Tomita and Tomohiro I, *"Another Way to Lower the Bound for Distinct Squares"*
(`arXiv:2602.12711`):

- Cycle-vectors (`cycleVector`) and independent cycle sets (`IsIndependentCycleSet`,
  `main.tex:221-229`), reusing `Graph.Orientation.walkChain` from
  `PaperLib.Combinatorics.Graph.CycleSpace`.
- **Theorem `theo:cyclomatic`** (`berge_cyclomatic_isGreatest`, `main.tex:231-234`):
  Berge's theorem equating the cyclomatic number `n_a - n_v + n_c` of a finite multigraph with
  the maximum size of an independent cycle set.
- Rauzy graphs `rauzyGraph w ℓ` (`Γ_w(ℓ)`) and full Rauzy graph `fullRauzyGraph w` (`Γ_w`,
  `main.tex:237-242`) with their canonical orientations, connectedness per order, component count
  `|w| + 1`, and **Lemma `lemma:rauzy_max_cycle`** (`rauzy_max_independent_cycles`,
  `main.tex:244-251`).
- Elementary directed circuits (`ElementaryCircuit G o`), defined as directed simple cycles
  modulo cyclic shift, with extensionality by arc set (`ElementaryCircuit.ext_arcSet`).
-/

public section

open Set Graph

namespace Papers.arxiv_2602_12711

section BergeCyclomatic

universe u v

variable {V : Type u} {E : Type v}

/-- A closed walk (undirected cycle) in a multigraph `G`, bundling its base vertex. -/
abbrev ClosedWalk (G : Graph V E) : Type (max u v) :=
  Σ x : V, G.Walk x x

/-- The cycle-vector `μ(C)` of a closed walk `C` in an oriented multigraph `(G, o)`
(`main.tex:221-226`), defined directly as the signed 1-chain `o.walkChain R C.2`. -/
noncomputable def cycleVector {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R]
    (c : ClosedWalk G) : E(G) →₀ R :=
  o.walkChain R c.2

theorem cycleVector_eq_walkChain {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R]
    (c : ClosedWalk G) : cycleVector o R c = o.walkChain R c.2 := by
  simp [cycleVector]

/-- A family of closed walks is independent if their cycle-vectors are linearly independent over
`R` (`main.tex:227-229`). -/
def IsIndependentCycleSet {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R] {ι : Type*}
    (C : ι → ClosedWalk G) : Prop :=
  LinearIndependent R fun i ↦ cycleVector o R (C i)

theorem isIndependentCycleSet_iff {G : Graph V E} (o : G.Orientation) (R : Type*) [Ring R]
    {ι : Type*} (C : ι → ClosedWalk G) :
    IsIndependentCycleSet o R C ↔ LinearIndependent R fun i ↦ cycleVector o R (C i) := by
  simp [IsIndependentCycleSet]

/-- Every finite independent cycle family has cardinality at most `G.cyclomaticNumber`. -/
theorem card_le_cyclomaticNumber_of_isIndependentCycleSet {G : Graph V E} [Finite V(G)]
    [Finite E(G)] (o : G.Orientation) (R : Type*) [Ring R] [StrongRankCondition R]
    {ι : Type*} [Fintype ι] {C : ι → ClosedWalk G} (hC : IsIndependentCycleSet o R C) :
    Fintype.card ι ≤ G.cyclomaticNumber :=
  o.fintype_card_le_cyclomaticNumber_of_linearIndependent_walkChain R (fun i ↦ (C i).2) hC

/-- **Attainment half of Theorem `theo:cyclomatic`**: every finite oriented multigraph admits
an independent family of `G.cyclomaticNumber` elementary cycles. -/
theorem exists_independent_cycles_card_eq_cyclomaticNumber {G : Graph V E} [Finite V(G)]
    [Finite E(G)] (o : G.Orientation) (R : Type*) [Ring R] :
    ∃ C : Fin G.cyclomaticNumber → ClosedWalk G,
      (∀ i, (C i).2.IsCycle) ∧ IsIndependentCycleSet o R C := by
  obtain ⟨F, hF⟩ := G.exists_isSpanningForest
  have hfin : Finite ↑(E(G) \ E(F)) :=
    Set.Finite.to_subtype ((Set.toFinite E(G)).subset Set.sdiff_subset)
  have hcard : Nat.card ↑(E(G) \ E(F)) = G.cyclomaticNumber := by
    rw [Nat.card_coe_set_eq, hF.ncard_sdiff_edgeSet_eq_cyclomaticNumber]
  let e : Fin G.cyclomaticNumber ≃ ↑(E(G) \ E(F)) :=
    (Finite.equivFinOfCardEq hcard).symm
  let C : Fin G.cyclomaticNumber → ClosedWalk G := fun i ↦
    ⟨(o.tail ⟨(e i).1, (e i).2.1⟩).1, hF.fundamentalCycleWalk o (e i)⟩
  refine ⟨C, fun i ↦ hF.fundamentalCycleWalk_isCycle o (e i), ?_⟩
  have hli_sub : LinearIndependent R fun i ↦ hF.fundamentalCycle o R (e i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum i
    have heval := congrArg
      (fun z : o.cycleSpace R ↦ (z : E(G) →₀ R) ⟨(e i).1, (e i).2.1⟩) hsum
    rw [ZeroMemClass.coe_zero, Finsupp.zero_apply, Submodule.coe_sum, Finset.sum_apply'] at heval
    have hsingle : (∑ j : Fin G.cyclomaticNumber,
        (c j • hF.fundamentalCycle o R (e j) : o.cycleSpace R).1 ⟨(e i).1, (e i).2.1⟩) =
        c i := by
      rw [Finset.sum_eq_single i]
      · rw [Submodule.coe_smul, Finsupp.smul_apply, smul_eq_mul,
          hF.fundamentalCycle_apply_self o R (e i), mul_one]
      · intro j _ hji
        have hne : (⟨(e i).1, (e i).2.1⟩ : E(G)).1 ≠ (e j).1 :=
          fun h ↦ hji (e.injective (Subtype.ext h)).symm
        rw [Submodule.coe_smul, Finsupp.smul_apply, smul_eq_mul,
          hF.fundamentalCycle_apply_of_ne o R (e j) (e i).2.2 hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    exact hsingle.symm.trans heval
  have hcoe : (fun i ↦ cycleVector o R (C i)) =
      (o.cycleSpace R).subtype ∘ fun i ↦ hF.fundamentalCycle o R (e i) := rfl
  rw [IsIndependentCycleSet, hcoe]
  exact hli_sub.map' (o.cycleSpace R).subtype (Submodule.ker_subtype _)

/-- **Theorem `theo:cyclomatic` (`main.tex:231-234`, Berge Ch. 4, Thm. 2)**: for any finite
oriented multigraph `(G, o)` and ring `R` satisfying `StrongRankCondition R`, the cyclomatic
number `G.cyclomaticNumber = E(G).ncard + G.componentCount - V(G).ncard` equals the maximum size
of an independent cycle set. -/
theorem berge_cyclomatic_isGreatest {G : Graph V E} [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) (R : Type*) [Ring R] [StrongRankCondition R] :
    IsGreatest {k : ℕ | ∃ C : Fin k → ClosedWalk G, IsIndependentCycleSet o R C}
      G.cyclomaticNumber := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, _, hC⟩ := exists_independent_cycles_card_eq_cyclomaticNumber o R
    exact ⟨C, hC⟩
  · rintro k ⟨C, hC⟩
    simpa [Fintype.card_fin] using card_le_cyclomaticNumber_of_isIndependentCycleSet o R hC

end BergeCyclomatic

section ElementaryCircuits

universe u v

variable {V : Type u} {E : Type v}

/-- A rooted elementary directed circuit in an oriented multigraph `(G, o)`. -/
structure DirectedCycle (G : Graph V E) (o : G.Orientation) where
  /-- Base vertex of the cycle. -/
  start : V
  /-- Underlying closed walk. -/
  walk : G.Walk start start
  /-- The walk is an elementary cycle (`Walk.IsCycle`). -/
  isCycle : walk.IsCycle
  /-- Every step follows the orientation `o`. -/
  follows : walk.FollowsOrientation o

/-- Underlying set of arcs traversed by a rooted directed cycle. -/
def DirectedCycle.arcSet {G : Graph V E} {o : G.Orientation} (c : DirectedCycle G o) : Set E :=
  {e | e ∈ c.walk.edges}

theorem DirectedCycle.arcSet_eq {G : Graph V E} {o : G.Orientation} (c : DirectedCycle G o) :
    c.arcSet = {e | e ∈ c.walk.edges} := by
  simp [DirectedCycle.arcSet]

/-- Two rooted directed cycles are equivalent if their arc lists are cyclic shifts of each
other. -/
def directedCycleSetoid (G : Graph V E) (o : G.Orientation) : Setoid (DirectedCycle G o) where
  r c₁ c₂ := ∃ k : ℕ, c₁.walk.edges.rotate k = c₂.walk.edges
  iseqv :=
    { refl := fun c ↦ ⟨0, List.rotate_zero _⟩
      symm := by
        rintro c₁ c₂ ⟨k, hk⟩
        have hlen : c₁.walk.edges.length = c₂.walk.edges.length := by
          rw [← hk, List.length_rotate]
        by_cases h0 : c₁.walk.edges.length = 0
        · refine ⟨0, ?_⟩
          rw [List.rotate_zero, ← hk, List.length_eq_zero_iff.mp h0, List.rotate_nil]
        · refine ⟨c₁.walk.edges.length - k % c₁.walk.edges.length, ?_⟩
          rw [← hk, List.rotate_rotate, ← List.rotate_mod]
          have hpos : 0 < c₁.walk.edges.length := Nat.pos_of_ne_zero h0
          have hlt : k % c₁.walk.edges.length < c₁.walk.edges.length := Nat.mod_lt k hpos
          have hmod : (k + (c₁.walk.edges.length - k % c₁.walk.edges.length)) %
              c₁.walk.edges.length = 0 := by
            rw [← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.le_of_lt hlt), Nat.mod_self]
          rw [hmod, List.rotate_zero]
      trans := by
        rintro c₁ c₂ c₃ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
        exact ⟨k₁ + k₂, by rw [← List.rotate_rotate, hk₁, hk₂]⟩ }

/-- An elementary directed circuit in `(G, o)`, defined as a rooted elementary directed cycle
modulo cyclic shift. -/
def ElementaryCircuit (G : Graph V E) (o : G.Orientation) : Type (max u v) :=
  Quotient (directedCycleSetoid G o)

/-- Canonical quotient constructor for `ElementaryCircuit`. -/
def ElementaryCircuit.mk {G : Graph V E} {o : G.Orientation} (c : DirectedCycle G o) :
    ElementaryCircuit G o :=
  Quotient.mk (directedCycleSetoid G o) c

/-- The arc set of an elementary directed circuit (invariant under cyclic shift). -/
def ElementaryCircuit.arcSet {G : Graph V E} {o : G.Orientation}
    (C : ElementaryCircuit G o) : Set E :=
  Quotient.lift (fun c : DirectedCycle G o ↦ c.arcSet)
    (by
      rintro c₁ c₂ ⟨k, hk⟩
      ext e
      simp only [DirectedCycle.arcSet, Set.mem_ofPred_eq, ← hk, List.mem_rotate])
    C

@[simp]
theorem ElementaryCircuit.arcSet_mk {G : Graph V E} {o : G.Orientation}
    (c : DirectedCycle G o) : (ElementaryCircuit.mk c).arcSet = c.arcSet := by
  simp [ElementaryCircuit.arcSet, ElementaryCircuit.mk]

/-- The cycle-vector `μ(C)` of an elementary directed circuit (invariant under cyclic shift). -/
noncomputable def ElementaryCircuit.cycleVector {G : Graph V E} {o : G.Orientation}
    (R : Type*) [Ring R] (C : ElementaryCircuit G o) : E(G) →₀ R :=
  Quotient.lift (fun c : DirectedCycle G o ↦ o.walkChain R c.walk)
    (by
      rintro c₁ c₂ ⟨k, hk⟩
      classical
      ext e
      rw [o.walkChain_apply_of_followsOrientation_of_isTrail R c₁.follows c₁.isCycle.isTrail,
        o.walkChain_apply_of_followsOrientation_of_isTrail R c₂.follows c₂.isCycle.isTrail]
      simp only [← hk, List.mem_rotate])
    C

@[simp]
theorem ElementaryCircuit.cycleVector_mk {G : Graph V E} {o : G.Orientation}
    (R : Type*) [Ring R] (c : DirectedCycle G o) :
    (ElementaryCircuit.mk c).cycleVector R = o.walkChain R c.walk := by
  simp [ElementaryCircuit.cycleVector, ElementaryCircuit.mk]

/-- On an arc belonging to `C.arcSet`, `C.cycleVector R` evaluates to `1`. -/
theorem ElementaryCircuit.cycleVector_apply_of_mem {G : Graph V E} {o : G.Orientation}
    (R : Type*) [Ring R] (C : ElementaryCircuit G o) {e : E(G)} (he : e.1 ∈ C.arcSet) :
    C.cycleVector R e = 1 := by
  induction C using Quotient.ind with
  | _ c =>
    classical
    change o.walkChain R c.walk e = 1
    rw [o.walkChain_apply_of_followsOrientation_of_isTrail R c.follows c.isCycle.isTrail]
    have hmem : e.1 ∈ c.walk.edges := he
    simp [hmem]

/-- On an arc outside `C.arcSet`, `C.cycleVector R` evaluates to `0`. -/
theorem ElementaryCircuit.cycleVector_apply_of_notMem {G : Graph V E} {o : G.Orientation}
    (R : Type*) [Ring R] (C : ElementaryCircuit G o) {e : E(G)} (he : e.1 ∉ C.arcSet) :
    C.cycleVector R e = 0 := by
  induction C using Quotient.ind with
  | _ c =>
    classical
    change o.walkChain R c.walk e = 0
    rw [o.walkChain_apply_of_followsOrientation_of_isTrail R c.follows c.isCycle.isTrail]
    have hnot : e.1 ∉ c.walk.edges := he
    simp [hnot]

theorem ElementaryCircuit.cycleVector_mem_cycleSpace {G : Graph V E} {o : G.Orientation}
    (R : Type*) [Ring R] (C : ElementaryCircuit G o) :
    C.cycleVector R ∈ o.cycleSpace R := by
  induction C using Quotient.ind with
  | _ c => exact o.walkChain_mem_cycleSpace R c.walk

private theorem walk_support_dropLast_getElem_eq_tail {G : Graph V E} {o : G.Orientation}
    {x y : V} (p : G.Walk x y) (hp : p.FollowsOrientation o) :
    ∀ (i : ℕ) (hi : i < p.edges.length),
      p.support.dropLast[i]'(by
        have := p.length_edges
        rw [List.length_dropLast, Graph.Walk.length_support]; omega) =
        (o.tail ⟨p.edges[i], p.edges_subset_edgeSet (List.getElem_mem hi)⟩).1 := by
  induction p with
  | nil => intro i hi; simp at hi
  | @cons x y z e h q ih =>
    obtain ⟨ht, _, hq⟩ := (Graph.Walk.followsOrientation_cons h q).mp hp
    intro i hi
    cases i with
    | zero =>
      simp only [Graph.Walk.support_cons, List.dropLast_cons_of_ne_nil q.support_ne_nil,
        List.getElem_cons_zero, Graph.Walk.edges_cons]
      exact ht.symm
    | succ i =>
      simp only [Graph.Walk.support_cons, List.dropLast_cons_of_ne_nil q.support_ne_nil,
        List.getElem_cons_succ, Graph.Walk.edges_cons]
      exact ih hq i (by simpa using hi)

private theorem walk_support_tail_getElem_eq_head {G : Graph V E} {o : G.Orientation}
    {x y : V} (p : G.Walk x y) (hp : p.FollowsOrientation o) :
    ∀ (i : ℕ) (hi : i < p.edges.length),
      p.support.tail[i]'(by
        have := p.length_edges
        rw [List.length_tail, Graph.Walk.length_support]; omega) =
        (o.head ⟨p.edges[i], p.edges_subset_edgeSet (List.getElem_mem hi)⟩).1 := by
  induction p with
  | nil => intro i hi; simp at hi
  | @cons x y z e h q ih =>
    obtain ⟨_, hh, hq⟩ := (Graph.Walk.followsOrientation_cons h q).mp hp
    intro i hi
    cases i with
    | zero =>
      simp only [Graph.Walk.support_cons, List.tail_cons, Graph.Walk.edges_cons,
        List.getElem_cons_zero]
      have hhd : q.support[0]'(List.length_pos_iff.mpr q.support_ne_nil) = y := by
        cases q <;> simp
      exact hhd.trans hh.symm
    | succ i =>
      simp only [Graph.Walk.support_cons, List.tail_cons, Graph.Walk.edges_cons,
        List.getElem_cons_succ]
      have htail_get : q.support[i + 1]'(by
          rw [Graph.Walk.length_support]; simp only [Graph.Walk.edges_cons, List.length_cons,
            Graph.Walk.length_edges] at hi; omega) =
          q.support.tail[i]'(by
            rw [List.length_tail, Graph.Walk.length_support]; simp only [Graph.Walk.edges_cons,
              List.length_cons, Graph.Walk.length_edges] at hi; omega) := by
        rw [List.getElem_tail]
      rw [htail_get]
      exact ih hq i (by simpa using hi)

private theorem directedCycle_head_eq_tail_succ {G : Graph V E} {o : G.Orientation}
    (c : DirectedCycle G o) {i : ℕ} (hi : i < c.walk.edges.length) :
    (o.head ⟨c.walk.edges[i], c.walk.edges_subset_edgeSet (List.getElem_mem hi)⟩).1 =
      (o.tail ⟨c.walk.edges[(i + 1) % c.walk.edges.length]'(Nat.mod_lt _ (by omega)),
        c.walk.edges_subset_edgeSet (List.getElem_mem (Nat.mod_lt _ (by omega)))⟩).1 := by
  have h1 := walk_support_tail_getElem_eq_head c.walk c.follows i hi
  have h2 := walk_support_dropLast_getElem_eq_tail c.walk c.follows
    ((i + 1) % c.walk.edges.length) (Nat.mod_lt _ (by omega))
  rw [← h1, ← h2]
  have hlen_s : c.walk.support.length = c.walk.edges.length + 1 := by
    rw [Graph.Walk.length_support, Graph.Walk.length_edges]
  by_cases hlast : i + 1 < c.walk.edges.length
  · simp only [Nat.mod_eq_of_lt hlast, List.getElem_dropLast, List.getElem_tail]
  · have heq_last : i + 1 = c.walk.edges.length := by omega
    simp only [heq_last, Nat.mod_self, List.getElem_dropLast, List.getElem_tail]
    have hdrop0 : c.walk.support[0]'(by omega) = c.start := by
      simpa [List.head_eq_getElem_zero] using c.walk.head_support
    have htail_last : c.walk.support[c.walk.edges.length]'(by omega) = c.start := by
      have hgl := c.walk.getLast_support
      rw [List.getLast_eq_getElem] at hgl
      convert hgl using 2
      omega
    rw [htail_last, hdrop0]

private theorem directedCycle_tail_inj {G : Graph V E} {o : G.Orientation}
    (c : DirectedCycle G o) {e₁ e₂ : E(G)} (h₁ : e₁.1 ∈ c.walk.edges) (h₂ : e₂.1 ∈ c.walk.edges)
    (ht : o.tail e₁ = o.tail e₂) : e₁ = e₂ := by
  obtain ⟨i, hi, rfl_e1⟩ := List.getElem_of_mem h₁
  obtain ⟨j, hj, rfl_e2⟩ := List.getElem_of_mem h₂
  have hnd : c.walk.support.dropLast.Nodup :=
    c.walk.tail_support_perm_dropLast_support.nodup_iff.mp c.isCycle.support_tail_nodup
  have hti := walk_support_dropLast_getElem_eq_tail c.walk c.follows i hi
  have htj := walk_support_dropLast_getElem_eq_tail c.walk c.follows j hj
  have hlen_e : c.walk.edges.length = c.walk.length := c.walk.length_edges
  have hval : c.walk.support.dropLast[i]'(by
      rw [List.length_dropLast, Graph.Walk.length_support]; omega) =
      c.walk.support.dropLast[j]'(by
      rw [List.length_dropLast, Graph.Walk.length_support]; omega) := by
    rw [hti, htj]
    have he1 : (⟨c.walk.edges[i], c.walk.edges_subset_edgeSet (List.getElem_mem hi)⟩ : E(G)) =
        e₁ := Subtype.ext rfl_e1
    have he2 : (⟨c.walk.edges[j], c.walk.edges_subset_edgeSet (List.getElem_mem hj)⟩ : E(G)) =
        e₂ := Subtype.ext rfl_e2
    rw [he1, he2, ht]
  have hij : i = j := (List.Nodup.getElem_inj_iff hnd).mp hval
  apply Subtype.ext
  rw [← rfl_e1, ← rfl_e2]
  subst hij
  rfl

/-- **Extensionality of elementary directed circuits**: two elementary directed circuits in `(G, o)`
are equal if and only if they have the same arc set. -/
theorem ElementaryCircuit.ext_arcSet {G : Graph V E} {o : G.Orientation}
    {C₁ C₂ : ElementaryCircuit G o} (h : C₁.arcSet = C₂.arcSet) : C₁ = C₂ := by
  induction C₁ using Quotient.ind with
  | _ c₁ =>
    induction C₂ using Quotient.ind with
    | _ c₂ =>
      apply Quotient.sound
      have hmem : ∀ e, e ∈ c₁.walk.edges ↔ e ∈ c₂.walk.edges := fun e ↦ by
        simpa [ElementaryCircuit.arcSet, DirectedCycle.arcSet] using
          Set.ext_iff.mp h e
      have hperm : c₁.walk.edges.Perm c₂.walk.edges :=
        (List.perm_ext_iff_of_nodup ((Graph.Walk.isTrail_def _).mp c₁.isCycle.isTrail)
          ((Graph.Walk.isTrail_def _).mp c₂.isCycle.isTrail)).mpr hmem
      have hlen : c₁.walk.edges.length = c₂.walk.edges.length := hperm.length_eq
      have hpos : 0 < c₂.walk.edges.length := by
        rw [Graph.Walk.length_edges]; exact c₂.isCycle.length_pos
      have h0_mem : c₂.walk.edges[0]'hpos ∈ c₁.walk.edges :=
        (hmem _).mpr (List.getElem_mem hpos)
      obtain ⟨k, hk, hk_eq⟩ := List.getElem_of_mem h0_mem
      refine ⟨k, List.ext_getElem (by rw [List.length_rotate, hlen]) fun i hi hi' ↦ ?_⟩
      induction i with
      | zero =>
        rw [getElem_rotate' k hi]
        have hk' : k < c₁.walk.length := by simpa [Graph.Walk.length_edges] using hk
        simpa [Nat.mod_eq_of_lt hk'] using hk_eq
      | succ i ih =>
        have hi_prev : i < (c₁.walk.edges.rotate k).length := by omega
        have hi'_prev : i < c₂.walk.edges.length := by omega
        have hprev := ih hi_prev hi'_prev
        rw [getElem_rotate' k hi_prev] at hprev
        rw [getElem_rotate' k hi]
        have hpos1 : 0 < c₁.walk.edges.length := by omega
        have hidx1 : (k + i) % c₁.walk.edges.length < c₁.walk.edges.length := Nat.mod_lt _ hpos1
        have hidx1' : (k + (i + 1)) % c₁.walk.edges.length < c₁.walk.edges.length :=
          Nat.mod_lt _ hpos1
        have hmod_step : ((k + i) % c₁.walk.edges.length + 1) % c₁.walk.edges.length =
            (k + (i + 1)) % c₁.walk.edges.length := by
          rw [Nat.mod_add_mod, Nat.add_assoc]
        have hstep1 := directedCycle_head_eq_tail_succ c₁ hidx1
        have hstep2 := directedCycle_head_eq_tail_succ c₂ hi'_prev
        simp only [Nat.mod_eq_of_lt hi'] at hstep2
        have hhead_eq :
            (o.head ⟨c₁.walk.edges[(k + i) % c₁.walk.edges.length],
              c₁.walk.edges_subset_edgeSet (List.getElem_mem hidx1)⟩).1 =
            (o.head ⟨c₂.walk.edges[i],
              c₂.walk.edges_subset_edgeSet (List.getElem_mem hi'_prev)⟩).1 := by
          congr 2; exact Subtype.ext hprev
        have htail_eq :
            o.tail ⟨c₁.walk.edges[(k + (i + 1)) % c₁.walk.edges.length],
              c₁.walk.edges_subset_edgeSet (List.getElem_mem hidx1')⟩ =
            o.tail ⟨c₂.walk.edges[i + 1],
              c₂.walk.edges_subset_edgeSet (List.getElem_mem hi')⟩ := by
          apply Subtype.ext
          have h1' : (o.head ⟨c₁.walk.edges[(k + i) % c₁.walk.edges.length],
              c₁.walk.edges_subset_edgeSet (List.getElem_mem hidx1)⟩).1 =
              (o.tail ⟨c₁.walk.edges[(k + (i + 1)) % c₁.walk.edges.length],
                c₁.walk.edges_subset_edgeSet (List.getElem_mem hidx1')⟩).1 := by
            simpa only [hmod_step] using hstep1
          rw [← h1', hhead_eq, hstep2]
        have hin2 : c₁.walk.edges[(k + (i + 1)) % c₁.walk.edges.length] ∈ c₂.walk.edges :=
          (hmem _).mp (List.getElem_mem hidx1')
        exact congrArg Subtype.val
          (directedCycle_tail_inj c₂ hin2 (List.getElem_mem hi') htail_eq)

theorem ElementaryCircuit.arcSet_injective {G : Graph V E} {o : G.Orientation} :
    Function.Injective (ElementaryCircuit.arcSet (G := G) (o := o)) :=
  fun _ _ h ↦ ElementaryCircuit.ext_arcSet h

/-- Every elementary directed circuit admits a rooted `DirectedCycle` representative. -/
theorem ElementaryCircuit.exists_rep {G : Graph V E} {o : G.Orientation}
    (C : ElementaryCircuit G o) :
    ∃ c : DirectedCycle G o, ElementaryCircuit.mk c = C :=
  Quotient.exists_rep C

/-- Every arc of an elementary directed circuit belongs to the edge set of `G`. -/
theorem ElementaryCircuit.arcSet_subset_edgeSet {G : Graph V E} {o : G.Orientation}
    (C : ElementaryCircuit G o) : C.arcSet ⊆ E(G) := by
  obtain ⟨c, rfl⟩ := C.exists_rep
  intro e he
  rw [ElementaryCircuit.arcSet_mk, DirectedCycle.arcSet_eq] at he
  exact c.walk.edges_subset_edgeSet he

end ElementaryCircuits

section RauzyGraphs

variable {α : Type*} [DecidableEq α]

/-- **Rauzy graph `Γ_w(ℓ)` of order `ℓ`** (`main.tex:237-239`): vertices are factors of `w` of
length `ℓ`, and arcs are factors `u` of `w` of length `ℓ + 1` from `u.dropLast` to `u.tail`. -/
def rauzyGraph (w : List α) (ℓ : ℕ) : Graph (List α) (List α) where
  vertexSet := {v | v ∈ factorsLen w ℓ}
  edgeSet := {u | u ∈ factorsLen w (ℓ + 1)}
  IsLink u x y :=
    u ∈ factorsLen w (ℓ + 1) ∧
      ((x = u.dropLast ∧ y = u.tail) ∨ (x = u.tail ∧ y = u.dropLast))
  isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦
    ⟨h.1, h.2.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro u x y v z ⟨_, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ ⟨_, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> simp
  edge_mem_iff_exists_isLink := fun u ↦
    ⟨fun hu ↦ ⟨u.dropLast, u.tail, hu, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, hu, _⟩ ↦ hu⟩
  left_mem_of_isLink := by
    rintro u x y ⟨hu, hxy⟩
    obtain ⟨hu_fac, hu_len⟩ := mem_factorsLen_iff.mp hu
    rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact mem_factorsLen_iff.mpr
        ⟨isInfix_trans_mem_factors (List.dropLast_prefix u).isInfix hu_fac,
          by rw [List.length_dropLast, hu_len]; omega⟩
    · exact mem_factorsLen_iff.mpr
        ⟨isInfix_trans_mem_factors (List.tail_suffix u).isInfix hu_fac,
          by rw [List.length_tail, hu_len]; omega⟩

/-- Canonical orientation of `rauzyGraph w ℓ`: each arc `u ∈ Fac_w(ℓ+1)` goes from `u.dropLast`
to `u.tail`. -/
def rauzyOrientation (w : List α) (ℓ : ℕ) : (rauzyGraph w ℓ).Orientation where
  tail u := ⟨u.1.dropLast, by
    obtain ⟨hu_fac, hu_len⟩ := mem_factorsLen_iff.mp u.2
    exact mem_factorsLen_iff.mpr
      ⟨isInfix_trans_mem_factors (List.dropLast_prefix u.1).isInfix hu_fac,
        by rw [List.length_dropLast, hu_len]; omega⟩⟩
  head u := ⟨u.1.tail, by
    obtain ⟨hu_fac, hu_len⟩ := mem_factorsLen_iff.mp u.2
    exact mem_factorsLen_iff.mpr
      ⟨isInfix_trans_mem_factors (List.tail_suffix u.1).isInfix hu_fac,
        by rw [List.length_tail, hu_len]; omega⟩⟩
  isLink u := ⟨u.2, Or.inl ⟨rfl, rfl⟩⟩

@[simp]
theorem rauzyGraph_vertexSet (w : List α) (ℓ : ℕ) :
    V(rauzyGraph w ℓ) = (factorsLen w ℓ : Set (List α)) := by
  simp [rauzyGraph]

@[simp]
theorem rauzyGraph_edgeSet (w : List α) (ℓ : ℕ) :
    E(rauzyGraph w ℓ) = (factorsLen w (ℓ + 1) : Set (List α)) := by
  simp [rauzyGraph]

theorem rauzyGraph_isLink_iff (w : List α) (ℓ : ℕ) (u x y : List α) :
    (rauzyGraph w ℓ).IsLink u x y ↔
      u ∈ factorsLen w (ℓ + 1) ∧
        ((x = u.dropLast ∧ y = u.tail) ∨ (x = u.tail ∧ y = u.dropLast)) := by
  simp [rauzyGraph]

@[simp]
theorem rauzyOrientation_tail (w : List α) (ℓ : ℕ) (u : E(rauzyGraph w ℓ)) :
    ((rauzyOrientation w ℓ).tail u : List α) = u.1.dropLast := by
  simp [rauzyOrientation]

@[simp]
theorem rauzyOrientation_head (w : List α) (ℓ : ℕ) (u : E(rauzyGraph w ℓ)) :
    ((rauzyOrientation w ℓ).head u : List α) = u.1.tail := by
  simp [rauzyOrientation]

instance instFiniteVertexSetRauzyGraph (w : List α) (ℓ : ℕ) : Finite V(rauzyGraph w ℓ) :=
  (factorsLen w ℓ).finite_toSet.to_subtype

instance instFiniteEdgeSetRauzyGraph (w : List α) (ℓ : ℕ) : Finite E(rauzyGraph w ℓ) :=
  (factorsLen w (ℓ + 1)).finite_toSet.to_subtype

/-- **Full Rauzy graph `Γ_w = ⋃_{ℓ=0}^{|w|} Γ_w(ℓ)`** (`main.tex:240-242`): vertices are all
factors `Fac_w`, arcs are all nonempty factors `Fac_w \ {ε}`, with each arc `u` oriented from
`u.dropLast` to `u.tail`. -/
def fullRauzyGraph (w : List α) : Graph (List α) (List α) where
  vertexSet := {v | v ∈ factors w}
  edgeSet := {u | u ∈ factors w ∧ u ≠ []}
  IsLink u x y :=
    u ∈ factors w ∧ u ≠ [] ∧
      ((x = u.dropLast ∧ y = u.tail) ∨ (x = u.tail ∧ y = u.dropLast))
  isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦
    ⟨h.1, h.2.1, h.2.2.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro u x y v z ⟨_, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ ⟨_, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> simp
  edge_mem_iff_exists_isLink := fun u ↦
    ⟨fun ⟨hu, hne⟩ ↦ ⟨u.dropLast, u.tail, hu, hne, Or.inl ⟨rfl, rfl⟩⟩,
     fun ⟨_, _, hu, hne, _⟩ ↦ ⟨hu, hne⟩⟩
  left_mem_of_isLink := by
    rintro u x y ⟨hu, _, (⟨rfl, _⟩ | ⟨rfl, _⟩)⟩
    · exact isInfix_trans_mem_factors (List.dropLast_prefix u).isInfix hu
    · exact isInfix_trans_mem_factors (List.tail_suffix u).isInfix hu

/-- Canonical orientation of `fullRauzyGraph w`: each nonempty factor `u` goes from `u.dropLast`
to `u.tail`. -/
def fullRauzyOrientation (w : List α) : (fullRauzyGraph w).Orientation where
  tail u := ⟨u.1.dropLast, isInfix_trans_mem_factors (List.dropLast_prefix u.1).isInfix u.2.1⟩
  head u := ⟨u.1.tail, isInfix_trans_mem_factors (List.tail_suffix u.1).isInfix u.2.1⟩
  isLink u := ⟨u.2.1, u.2.2, Or.inl ⟨rfl, rfl⟩⟩

@[simp]
theorem fullRauzyGraph_vertexSet (w : List α) :
    V(fullRauzyGraph w) = (factors w : Set (List α)) := by
  simp [fullRauzyGraph]

@[simp]
theorem fullRauzyGraph_edgeSet (w : List α) :
    E(fullRauzyGraph w) = ((factors w).erase [] : Set (List α)) := by
  ext u
  simp [fullRauzyGraph, and_comm]

@[simp]
theorem fullRauzyOrientation_tail (w : List α) (u : E(fullRauzyGraph w)) :
    ((fullRauzyOrientation w).tail u : List α) = u.1.dropLast := by
  simp [fullRauzyOrientation]

@[simp]
theorem fullRauzyOrientation_head (w : List α) (u : E(fullRauzyGraph w)) :
    ((fullRauzyOrientation w).head u : List α) = u.1.tail := by
  simp [fullRauzyOrientation]

instance instFiniteVertexSetFullRauzyGraph (w : List α) : Finite V(fullRauzyGraph w) :=
  (factors w).finite_toSet.to_subtype

instance instFiniteEdgeSetFullRauzyGraph (w : List α) : Finite E(fullRauzyGraph w) := by
  rw [fullRauzyGraph_edgeSet]
  exact ((factors w).erase []).finite_toSet.to_subtype

theorem rauzyGraph_le_fullRauzyGraph (w : List α) (ℓ : ℕ) :
    rauzyGraph w ℓ ≤ fullRauzyGraph w :=
  ⟨fun _ hv ↦ (mem_factorsLen_iff.mp hv).1, fun _ _ _ h ↦ by
    obtain ⟨hu_fac, hu_len⟩ := mem_factorsLen_iff.mp h.1
    exact ⟨hu_fac, List.ne_nil_of_length_pos (by omega), h.2⟩⟩

theorem fullRauzyGraph_isLink_length_eq {w u x y : List α}
    (h : (fullRauzyGraph w).IsLink u x y) : x.length = y.length := by
  rcases h.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem fullRauzyGraph_reachable_length_eq {w x y : List α}
    (h : (fullRauzyGraph w).Reachable x y) : x.length = y.length := by
  obtain ⟨hx, ⟨p⟩⟩ := Graph.reachable_def.mp h
  clear h hx
  induction p with
  | nil => rfl
  | cons _ hlink _ ih => exact (fullRauzyGraph_isLink_length_eq hlink).trans ih

/-- Every order-`ℓ` Rauzy graph `Γ_w(ℓ)` (`ℓ ≤ |w|`) is connected, because the sliding window of
length `ℓ` along `w` yields a walk from `w.take ℓ` to every factor of length `ℓ`. -/
theorem rauzyGraph_connected (w : List α) {ℓ : ℕ} (hℓ : ℓ ≤ w.length) :
    (rauzyGraph w ℓ).Connected := by
  have hwalk : ∀ k : ℕ, k + ℓ ≤ w.length →
      (rauzyGraph w ℓ).Reachable (w.take ℓ) ((w.drop k).take ℓ) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [List.drop_zero]
      exact Graph.Reachable.refl (mem_factorsLen_iff.mpr
        ⟨mem_factors_iff.mpr (List.take_prefix ℓ w).isInfix, List.length_take_of_le hℓ⟩)
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      set u := (w.drop k).take (ℓ + 1)
      have hu_fac : u ∈ factors w :=
        mem_factors_iff.mpr
          ((List.take_prefix (ℓ + 1) _).isInfix.trans (List.drop_suffix k w).isInfix)
      have hu_len : u.length = ℓ + 1 := by
        rw [List.length_take, List.length_drop]; omega
      have hu_dropLast : u.dropLast = (w.drop k).take ℓ := by
        rw [List.dropLast_eq_take, hu_len, Nat.add_sub_cancel, List.take_take,
          Nat.min_eq_left (Nat.le_succ ℓ)]
      have hu_tail : u.tail = (w.drop (k + 1)).take ℓ := by
        refine List.ext_getElem
          (by rw [List.length_tail, hu_len, List.length_take, List.length_drop]; omega)
          fun i hi hi' ↦ ?_
        have hiℓ : i < ℓ := by rw [List.length_tail, hu_len] at hi; omega
        rw [List.getElem_tail, List.getElem_take, List.getElem_drop,
          List.getElem_take, List.getElem_drop]
        congr 1; omega
      have hlink : (rauzyGraph w ℓ).IsLink u ((w.drop k).take ℓ) ((w.drop (k + 1)).take ℓ) :=
        ⟨mem_factorsLen_iff.mpr ⟨hu_fac, hu_len⟩, Or.inl ⟨hu_dropLast.symm, hu_tail.symm⟩⟩
      exact hprev.trans hlink.reachable
  refine Graph.connected_iff_forall_reachable.mpr ⟨⟨w.take ℓ, mem_factorsLen_iff.mpr
    ⟨mem_factors_iff.mpr (List.take_prefix ℓ w).isInfix, List.length_take_of_le hℓ⟩⟩, ?_⟩
  intro x y hx hy
  have hreach : ∀ v ∈ V(rauzyGraph w ℓ), (rauzyGraph w ℓ).Reachable (w.take ℓ) v := by
    intro v hv
    obtain ⟨hv_fac, hv_len⟩ := mem_factorsLen_iff.mp hv
    obtain ⟨s, t, hst⟩ := mem_factors_iff.mp hv_fac
    have hslen : s.length + ℓ ≤ w.length := by
      rw [← hst, List.length_append, List.length_append, hv_len]; omega
    have hv_eq : (w.drop s.length).take ℓ = v := by
      rw [← hst, List.append_assoc, List.drop_left, ← hv_len, List.take_left]
    rw [← hv_eq]
    exact hwalk s.length hslen
  exact (hreach x hx).symm.trans (hreach y hy)

theorem rauzyGraph_cyclomaticNumber (w : List α) {ℓ : ℕ} (hℓ : ℓ ≤ w.length) :
    (rauzyGraph w ℓ).cyclomaticNumber =
      (factorsLen w (ℓ + 1)).card + 1 - (factorsLen w ℓ).card := by
  rw [(rauzyGraph_connected w hℓ).cyclomaticNumber_eq, rauzyGraph_edgeSet, rauzyGraph_vertexSet,
    Set.ncard_coe_finset, Set.ncard_coe_finset]

theorem rauzyGraph_cyclomaticNumber_add (w : List α) {ℓ : ℕ} (hℓ : ℓ ≤ w.length) :
    (factorsLen w ℓ).card + (rauzyGraph w ℓ).cyclomaticNumber =
      (factorsLen w (ℓ + 1)).card + 1 := by
  have h := (rauzyGraph_connected w hℓ).ncard_vertexSet_add_cyclomaticNumber
  rw [rauzyGraph_vertexSet, rauzyGraph_edgeSet, Set.ncard_coe_finset, Set.ncard_coe_finset] at h
  exact h

/-- The sum of the cyclomatic numbers of `Γ_w(ℓ)` for `ℓ = 0, ..., |w|` telescopes to `|w|`. -/
theorem sum_rauzyGraph_cyclomaticNumber (w : List α) :
    ∑ ℓ ∈ Finset.range (w.length + 1), (rauzyGraph w ℓ).cyclomaticNumber = w.length := by
  have hsum :
      (∑ ℓ ∈ Finset.range (w.length + 1), (factorsLen w ℓ).card) +
        (∑ ℓ ∈ Finset.range (w.length + 1), (rauzyGraph w ℓ).cyclomaticNumber) =
      (∑ ℓ ∈ Finset.range (w.length + 1), (factorsLen w (ℓ + 1)).card) + (w.length + 1) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ ℓ ∈ Finset.range (w.length + 1),
            ((factorsLen w ℓ).card + (rauzyGraph w ℓ).cyclomaticNumber)
        = ∑ ℓ ∈ Finset.range (w.length + 1), ((factorsLen w (ℓ + 1)).card + 1) := by
          refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
          exact rauzyGraph_cyclomaticNumber_add w (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))
      _ = (∑ ℓ ∈ Finset.range (w.length + 1), (factorsLen w (ℓ + 1)).card) + (w.length + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hshift1 :
      ∑ ℓ ∈ Finset.range (w.length + 1), (factorsLen w ℓ).card =
        (factorsLen w 0).card + ∑ ℓ ∈ Finset.range w.length, (factorsLen w (ℓ + 1)).card :=
    (Finset.sum_range_succ' (fun ℓ ↦ (factorsLen w ℓ).card) w.length).trans (Nat.add_comm _ _)
  have hshift2 :
      ∑ ℓ ∈ Finset.range (w.length + 1), (factorsLen w (ℓ + 1)).card =
        (∑ ℓ ∈ Finset.range w.length, (factorsLen w (ℓ + 1)).card) +
          (factorsLen w (w.length + 1)).card :=
    Finset.sum_range_succ (fun ℓ ↦ (factorsLen w (ℓ + 1)).card) w.length
  have h0 : (factorsLen w 0).card = 1 := by rw [factorsLen_zero, Finset.card_singleton]
  have htop : (factorsLen w (w.length + 1)).card = 0 := by
    rw [factorsLen_eq_empty_of_gt (Nat.lt_succ_self w.length), Finset.card_empty]
  omega

/-- The full Rauzy graph `Γ_w` has exactly `|w| + 1` connected components (`main.tex:240`). -/
theorem fullRauzyGraph_componentCount (w : List α) :
    (fullRauzyGraph w).componentCount = w.length + 1 := by
  let f : Fin (w.length + 1) → (fullRauzyGraph w).ConnectedComponent := fun ℓ ↦
    (fullRauzyGraph w).connectedComponentOf (w.take ℓ.1)
      (mem_factors_iff.mpr (List.take_prefix ℓ.1 w).isInfix)
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro ℓ₁ ℓ₂ heq
      have hreach : (fullRauzyGraph w).Reachable (w.take ℓ₁.1) (w.take ℓ₂.1) :=
        (Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mp heq
      have hlen := fullRauzyGraph_reachable_length_eq hreach
      rw [List.length_take_of_le (Nat.le_of_lt_succ ℓ₁.2),
        List.length_take_of_le (Nat.le_of_lt_succ ℓ₂.2)] at hlen
      exact Fin.ext hlen
    · intro C
      obtain ⟨v, hv⟩ := C.2.nonempty
      have hv_full : v ∈ V(fullRauzyGraph w) := C.2.le.vertexSet_mono hv
      have hv_len : v.length ≤ w.length := length_le_of_mem_factors hv_full
      refine ⟨⟨v.length, Nat.lt_succ_of_le hv_len⟩, ?_⟩
      have hv_in : v ∈ V(rauzyGraph w v.length) := mem_factorsLen_iff.mpr ⟨hv_full, rfl⟩
      have htake_in : w.take v.length ∈ V(rauzyGraph w v.length) :=
        mem_factorsLen_iff.mpr ⟨mem_factors_iff.mpr (List.take_prefix _ w).isInfix,
          List.length_take_of_le hv_len⟩
      have hreach_l : (rauzyGraph w v.length).Reachable (w.take v.length) v :=
        (rauzyGraph_connected w hv_len).reachable htake_in hv_in
      have hreach_full : (fullRauzyGraph w).Reachable (w.take v.length) v :=
        hreach_l.mono (rauzyGraph_le_fullRauzyGraph w v.length)
      calc f ⟨v.length, Nat.lt_succ_of_le hv_len⟩
          = (fullRauzyGraph w).connectedComponentOf v hv_full :=
            (Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mpr hreach_full
        _ = C := (Graph.ConnectedComponent.eq_connectedComponentOf hv).symm
  rw [Graph.componentCount_def, ← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_fin]

/-- The cyclomatic number of `Γ_w` equals `|w|` (`main.tex:248-249`). -/
theorem fullRauzyGraph_cyclomaticNumber (w : List α) :
    (fullRauzyGraph w).cyclomaticNumber = w.length := by
  rw [Graph.cyclomaticNumber_def, fullRauzyGraph_edgeSet, fullRauzyGraph_vertexSet,
    Set.ncard_coe_finset, Set.ncard_coe_finset, fullRauzyGraph_componentCount,
    Finset.card_erase_of_mem (nil_mem_factors w)]
  have hpos : 1 ≤ (factors w).card := Finset.card_pos.mpr ⟨[], nil_mem_factors w⟩
  omega

/-- **Lemma `lemma:rauzy_max_cycle` (`main.tex:244-251`)**: for any word `w`, the maximum size of
an independent cycle set of `Γ_w` is `|w|`. -/
theorem rauzy_max_independent_cycles (w : List α) (R : Type*) [Ring R] [StrongRankCondition R] :
    IsGreatest
      {k : ℕ | ∃ C : Fin k → ClosedWalk (fullRauzyGraph w),
        IsIndependentCycleSet (fullRauzyOrientation w) R C}
      w.length := by
  simpa only [fullRauzyGraph_cyclomaticNumber] using
    berge_cyclomatic_isGreatest (fullRauzyOrientation w) R

end RauzyGraphs

end Papers.arxiv_2602_12711
