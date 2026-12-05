module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Schulz, Jakob Ternes, Henning
   Woydt, "Advances in Exact and Approximate Group Closeness Centrality Maximization",
   arXiv:2603.25642, https://arxiv.org/abs/2603.25642. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25642.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorbed Vertices, Reduced ILP, and Correctness of Grover

This module formalizes Section 4 (`sec:grover`, `main.tex:305-665`) of Christian Schulz, Jakob
Ternes, and Henning Woydt, *Advances in Exact and Approximate Group Closeness Centrality
Maximization* (`arXiv:2603.25642`), including:

* Section 4.2 (`subsec:absorbed-vertices`, `main.tex:343-535`): cut-vertex and degree-1 absorbed
  components (`IsAbsorbedComponent`, `ValidAbsorption`), absorber uniqueness, and the distance
  identity $\mathrm{dist}(a, S) = \mathrm{dist}(\rho(a), S) + 1$.
* Section 3.1 & 4.3 (`main.tex:222-254, 536-665`): the `ILPind` model of Staus et al. (2023)
  and Grover's reduced ILP, exact variable/bound transformations Eqs. (8)–(9) (`liftedBound`,
  `liftedAssignment`), the absorbed-cost reindexing identity Eq. (10) (`absorbed_cost_identity`),
  objective preservation Eq. (11) (`reducedILPObj_eq_ilpIndObj_lifted`), and Theorem 1
  (`grover_reduced_ilp_correct`, `main.tex:603-606`).
* Section 4.1 & Algorithm 1 (`alg:grover`, `main.tex:320-342, 563-595`): the initial bound
  estimate `groverInitBound`, one-iteration sufficiency (`grover_opt_one_iteration_sufficient`),
  exactness for `k = 1` (`greedy_exact_k_one`), and termination and global optimality of the
  iterative Grover loop (`grover_loop_terminates_and_optimal`).

Concrete witnesses (Figure 1(a) and the formalization-note counterexample to the literal Eq. (6)
range $i \le \widetilde{d}(v)$) live in `Papers.arxiv_2603_25642.Witnesses`. All results are
proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_25642

open SimpleGraph

/-! ### Section 4.2: Absorbed Vertices -/

section AbsorbedVertices

variable {V : Type*}

/-- A nonempty vertex set `C ⊆ D` is an **absorbed component** for vertex `u` if every vertex in
`C` is dominated by `u` and every edge leaving `C` goes to `u` (`main.tex:365-367`). -/
structure IsAbsorbedComponent (G : SimpleGraph V) (D : Finset V) (u : V) (C : Finset V) : Prop
    where
  nonempty : C.Nonempty
  subset_dom : C ⊆ D
  all_dominated : ∀ w ∈ C, Dominates G u w
  boundary_eq : ∀ w ∈ C, ∀ z : V, G.Adj w z → z = u ∨ z ∈ C

/-- In a graph with a valid dominated set `D`, the absorber `u` of any absorbed component `C`
necessarily lies outside `D`. -/
theorem IsAbsorbedComponent.absorber_notMem {G : SimpleGraph V} {D : Finset V}
    (hD : IsDominatedSet G D) {u : V} {C : Finset V} (hC : IsAbsorbedComponent G D u C) :
    u ∉ D := by
  intro huD
  obtain ⟨u', hu'D, hdom⟩ := isDominatedSet_iff.mp hD u huD
  obtain ⟨w, hwC⟩ := hC.nonempty
  have hwu : w ≠ u := by
    intro h
    have huC : u ∈ C := h ▸ hwC
    have hu'u : u' ≠ u := fun heq ↦ hu'D (heq ▸ huD)
    have hadj : G.Adj u u' := (hdom.adj_of_ne hu'u).symm
    rcases hC.boundary_eq u huC u' hadj with heq | hu'C
    · exact hu'u heq
    · exact hu'D (hC.subset_dom hu'C)
  have huw : G.Adj u w := (hC.all_dominated w hwC).adj_of_ne hwu.symm
  have hwu' : w ≠ u' := fun heq ↦ hu'D (heq ▸ hC.subset_dom hwC)
  have hu'w : G.Adj u' w := by
    rcases hdom.eq_or_adj_of_adj huw.symm with h | hadj
    · exact absurd h hwu'
    · exact hadj
  rcases hC.boundary_eq w hwC u' hu'w.symm with heq | hu'C
  · exact hu'D (heq ▸ huD)
  · exact hu'D (hC.subset_dom hu'C)

/-- An absorber `u` does not belong to its own absorbed component `C`. -/
theorem IsAbsorbedComponent.absorber_notMem_comp {G : SimpleGraph V} {D : Finset V}
    (hD : IsDominatedSet G D) {u : V} {C : Finset V} (hC : IsAbsorbedComponent G D u C) :
    u ∉ C :=
  fun huC ↦ hC.absorber_notMem hD (hC.subset_dom huC)

/-- Every vertex in an absorbed component `C` is adjacent to its absorber `u`. -/
theorem IsAbsorbedComponent.adj_absorber {G : SimpleGraph V} {D : Finset V}
    (hD : IsDominatedSet G D) {u : V} {C : Finset V} (hC : IsAbsorbedComponent G D u C)
    {a : V} (ha : a ∈ C) : G.Adj a u := by
  have hau : u ≠ a := fun h ↦ hC.absorber_notMem_comp hD (h ▸ ha)
  exact ((hC.all_dominated a ha).adj_of_ne hau).symm

/-- The absorber of a vertex `a` is unique across all absorbed components containing `a`. -/
theorem IsAbsorbedComponent.absorber_unique {G : SimpleGraph V} {D : Finset V}
    (hD : IsDominatedSet G D) {u₁ u₂ : V} {C₁ C₂ : Finset V}
    (hC₁ : IsAbsorbedComponent G D u₁ C₁) (hC₂ : IsAbsorbedComponent G D u₂ C₂)
    {a : V} (ha₁ : a ∈ C₁) (ha₂ : a ∈ C₂) : u₁ = u₂ := by
  by_contra hne
  have hadj₂ : G.Adj a u₂ := hC₂.adj_absorber hD ha₂
  rcases hC₁.boundary_eq a ha₁ u₂ hadj₂ with heq | hu₂C₁
  · exact hne heq.symm
  · exact hC₂.absorber_notMem hD (hC₁.subset_dom hu₂C₁)

/-- Every walk from a vertex inside an absorbed component `C` to a vertex outside `C` visits the
absorber `u`. -/
theorem IsAbsorbedComponent.mem_support_of_walk {G : SimpleGraph V} {D : Finset V}
    {u : V} {C : Finset V} (hC : IsAbsorbedComponent G D u C)
    {a s : V} (ha : a ∈ C) (hs : s ∉ C) (p : G.Walk a s) : u ∈ p.support := by
  induction p with
  | nil => exact absurd ha hs
  | @cons x y z hadj q ih =>
    rcases hC.boundary_eq x ha y hadj with rfl | hyC
    · exact List.mem_cons_of_mem x (Walk.start_mem_support q)
    · exact List.mem_cons_of_mem x (ih hyC hs)

/-- **Distance identity for absorbed components** (`main.tex:353, 367`): for every `a ∈ C` and
every `s ∉ C`, $\mathrm{dist}(a, s) = \mathrm{dist}(u, s) + 1$. -/
theorem IsAbsorbedComponent.dist_eq_succ {G : SimpleGraph V} (hconn : G.Connected)
    {D : Finset V} (hD : IsDominatedSet G D) {u : V} {C : Finset V}
    (hC : IsAbsorbedComponent G D u C) {a s : V} (ha : a ∈ C) (hs : s ∉ C) :
    G.dist a s = G.dist u s + 1 := by
  classical
  have hau : G.Adj a u := hC.adj_absorber hD ha
  have hle : G.dist a s ≤ G.dist u s + 1 := by
    have htri : G.dist a s ≤ G.dist a u + G.dist u s := hconn.dist_triangle
    have h1 : G.dist a u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hau
    omega
  have hge : G.dist u s + 1 ≤ G.dist a s := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a s
    have hu_supp : u ∈ p.support := hC.mem_support_of_walk ha hs p
    have hsplit : (p.takeUntil u hu_supp).length + (p.dropUntil u hu_supp).length = p.length := by
      have hcat := Walk.take_spec p hu_supp
      rw [← Walk.length_append, hcat]
    have h1 : 1 ≤ (p.takeUntil u hu_supp).length := by
      have hnotnil : ¬(p.takeUntil u hu_supp).Nil := Walk.not_nil_of_ne hau.ne
      have hne0 : (p.takeUntil u hu_supp).length ≠ 0 := by
        intro h0
        exact hnotnil (Walk.length_eq_zero_iff.mp h0)
      omega
    have h2 : G.dist u s ≤ (p.dropUntil u hu_supp).length :=
      SimpleGraph.dist_le (p.dropUntil u hu_supp)
    omega
  omega

/-- A connected component `comp` of $G - u$ (`G.induce {u}ᶜ`) whose vertex set `C` is contained in
`D` and dominated by `u` is an absorbed component (`main.tex:365-367`). -/
theorem cutVertex_component_isAbsorbedComponent {G : SimpleGraph V}
    {D : Finset V} {u : V} (_hcut : G.IsCutVertex u)
    (comp : (G.induce ({u}ᶜ : Set V)).ConnectedComponent)
    {C : Finset V} (hCeq : ∀ w : V, w ∈ C ↔ ∃ hw : w ≠ u,
      (G.induce ({u}ᶜ : Set V)).connectedComponentMk ⟨w, hw⟩ = comp)
    (hsub : C ⊆ D) (hdom : ∀ w ∈ C, Dominates G u w) :
    IsAbsorbedComponent G D u C where
  nonempty := by
    obtain ⟨⟨w, hw⟩, hcomp⟩ := comp.nonempty_supp
    exact ⟨w, (hCeq w).mpr ⟨hw, hcomp⟩⟩
  subset_dom := hsub
  all_dominated := hdom
  boundary_eq := by
    intro w hwC z hadj
    by_cases hzu : z = u
    · exact Or.inl hzu
    · right
      obtain ⟨hwu, hwc⟩ := (hCeq w).mp hwC
      refine (hCeq z).mpr ⟨hzu, ?_⟩
      rw [← hwc]
      exact (ConnectedComponent.eq).mpr (Adj.reachable (show (G.induce ({u}ᶜ : Set V)).Adj
        ⟨z, hzu⟩ ⟨w, hwu⟩ from hadj.symm))

/-- **Degree-1 absorption** (`main.tex:352-361`): in a connected graph on at least `3` vertices,
a degree-1 vertex `v ∈ D` with unique neighbor `u` makes `u` a cut vertex and `{v}` an absorbed
component for `u`. -/
theorem degree_one_isAbsorbedComponent [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    {D : Finset V} {u v : V} (hvD : v ∈ D) (hdeg : G.neighborFinset v = {u}) :
    G.IsCutVertex u ∧ Dominates G u v ∧ IsAbsorbedComponent G D u {v} := by
  classical
  have huv : G.Adj v u := by
    have : u ∈ G.neighborFinset v := by rw [hdeg]; exact Finset.mem_singleton_self u
    exact (SimpleGraph.mem_neighborFinset G v u).mp this
  have hnb : ∀ z, G.Adj v z → z = u := by
    intro z hz
    have : z ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v z).mpr hz
    rw [hdeg] at this
    exact Finset.mem_singleton.mp this
  have hdom : Dominates G u v := by
    rw [dominates_iff]
    intro z hz
    rcases mem_closedNeighborSet_iff.mp hz with rfl | hadj
    · exact mem_closedNeighborSet_iff.mpr (Or.inr huv.symm)
    · rw [hnb z hadj]
      exact self_mem_closedNeighborSet G u
  have hcomp : IsAbsorbedComponent G D u {v} := {
    nonempty := Finset.singleton_nonempty v
    subset_dom := Finset.singleton_subset_iff.mpr hvD
    all_dominated := by
      intro w hw
      rw [Finset.mem_singleton.mp hw]
      exact hdom
    boundary_eq := by
      intro w hw z hadj
      rw [Finset.mem_singleton.mp hw] at hadj
      exact Or.inl (hnb z hadj)
  }
  have hcut : G.IsCutVertex u := by
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
    have hex : ∃ w : V, w ≠ u ∧ w ≠ v := by
      have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
        have hle : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_univ]
        omega
      obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      exact ⟨w, hw.1, hw.2⟩
    obtain ⟨w, hwu, hwv⟩ := hex
    refine ⟨v, w, huv.ne, hwu, hconn v w, fun p ↦ ?_⟩
    exact hcomp.mem_support_of_walk (Finset.mem_singleton_self v) (by simp [hwv]) p
  exact ⟨hcut, hdom, hcomp⟩

/-- A **valid absorption scheme** `(A, ρ)` for `(G, D)` (`main.tex:360-369, 619`): `A ⊆ D`,
every `a ∈ A` has absorber `ρ a ∉ D` adjacent to `a`, and for every `s ∉ D`,
$\mathrm{dist}(a, s) = \mathrm{dist}(\rho(a), s) + 1$. -/
structure ValidAbsorption (G : SimpleGraph V) (D A : Finset V) (ρ : V → V) : Prop where
  subset_dom : A ⊆ D
  absorber_notMem_dom : ∀ a ∈ A, ρ a ∉ D
  adj_absorber : ∀ a ∈ A, G.Adj a (ρ a)
  dist_eq_succ : ∀ a ∈ A, ∀ s : V, s ∉ D → G.dist a s = G.dist (ρ a) s + 1

/-- The empty absorption scheme is always valid. -/
theorem validAbsorption_empty (G : SimpleGraph V) (D : Finset V) (ρ : V → V) :
    ValidAbsorption G D ∅ ρ where
  subset_dom := Finset.empty_subset D
  absorber_notMem_dom := fun _ h ↦ absurd h (Finset.notMem_empty _)
  adj_absorber := fun _ h ↦ absurd h (Finset.notMem_empty _)
  dist_eq_succ := fun _ h ↦ absurd h (Finset.notMem_empty _)

/-- Any family of absorbed components yields a valid absorption scheme (`main.tex:365-369`). -/
theorem validAbsorption_of_components {G : SimpleGraph V} (hconn : G.Connected)
    {D A : Finset V} (hD : IsDominatedSet G D) (ρ : V → V)
    (hcover : ∀ a ∈ A, ∃ C : Finset V, a ∈ C ∧ IsAbsorbedComponent G D (ρ a) C) :
    ValidAbsorption G D A ρ where
  subset_dom := fun a ha ↦ by
    obtain ⟨C, haC, hC⟩ := hcover a ha
    exact hC.subset_dom haC
  absorber_notMem_dom := fun a ha ↦ by
    obtain ⟨C, _, hC⟩ := hcover a ha
    exact hC.absorber_notMem hD
  adj_absorber := fun a ha ↦ by
    obtain ⟨C, haC, hC⟩ := hcover a ha
    exact hC.adj_absorber hD haC
  dist_eq_succ := fun a ha s hsD ↦ by
    obtain ⟨C, haC, hC⟩ := hcover a ha
    have hsC : s ∉ C := fun hsC ↦ hsD (hC.subset_dom hsC)
    exact hC.dist_eq_succ hconn hD haC hsC

/-- Every absorber lies outside `A` (since `A ⊆ D` and `ρ a ∉ D`). -/
theorem ValidAbsorption.absorber_notMem_abs {G : SimpleGraph V} {D A : Finset V} {ρ : V → V}
    (hA : ValidAbsorption G D A ρ) {a : V} (ha : a ∈ A) : ρ a ∉ A :=
  fun hmem ↦ hA.absorber_notMem_dom a ha (hA.subset_dom hmem)

/-- For any nonempty `S ⊆ V \ D` and any absorbed vertex `a ∈ A`,
$\mathrm{dist}(a, S) = \mathrm{dist}(\rho(a), S) + 1$ (`main.tex:353, 367`). -/
theorem ValidAbsorption.distToSet_eq_succ {G : SimpleGraph V} {D A : Finset V} {ρ : V → V}
    (hA : ValidAbsorption G D A ρ) {a : V} (ha : a ∈ A) {S : Finset V}
    (hSne : S.Nonempty) (hSD : ∀ s ∈ S, s ∉ D) :
    distToSet G a S = distToSet G (ρ a) S + 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs, hds⟩ := exists_mem_dist_eq_distToSet (G := G) (v := ρ a) hSne
    calc distToSet G a S
        ≤ G.dist a s := distToSet_le_of_mem hs
      _ = G.dist (ρ a) s + 1 := hA.dist_eq_succ a ha s (hSD s hs)
      _ = distToSet G (ρ a) S + 1 := by rw [hds]
  · obtain ⟨s, hs, hds⟩ := exists_mem_dist_eq_distToSet (G := G) (v := a) hSne
    rw [← hds, hA.dist_eq_succ a ha s (hSD s hs)]
    exact Nat.add_le_add_right (distToSet_le_of_mem hs) 1

/-- Number $\alpha(v)$ of vertices absorbed by `v` (`main.tex:360`). -/
def absorbCount [DecidableEq V] (A : Finset V) (ρ : V → V) (v : V) : ℕ :=
  (A.filter fun a ↦ ρ a = v).card

/-- Card characterization of `absorbCount`. -/
theorem absorbCount_eq_card [DecidableEq V] (A : Finset V) (ρ : V → V) (v : V) :
    absorbCount A ρ v = (A.filter fun a ↦ ρ a = v).card := by
  rfl

end AbsorbedVertices

/-! ### Helper for One-Hot Binary Vectors -/

section OneHotHelpers

/-- If `f : ℕ → ℕ` takes values in `{0, 1}` on `{0, ..., m}` and sums to `1`, then there is a
unique index `i₀ ≤ m` with `f i₀ = 1`, and `∑_{i ≤ m} g i * f i = g i₀`. -/
theorem exists_unique_one_hot {m : ℕ} {f : ℕ → ℕ}
    (hbin : ∀ i ≤ m, f i = 0 ∨ f i = 1)
    (hsum : ∑ i ∈ Finset.range (m + 1), f i = 1) :
    ∃ i₀ ≤ m, f i₀ = 1 ∧ (∀ j ≤ m, f j = 1 → j = i₀) ∧
      ∀ g : ℕ → ℕ, ∑ i ∈ Finset.range (m + 1), g i * f i = g i₀ := by
  have hex : ∃ i₀ ∈ Finset.range (m + 1), f i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i ∈ Finset.range (m + 1), f i = 0 := Finset.sum_eq_zero hall
    omega
  obtain ⟨i₀, hi₀_mem, hi₀_ne⟩ := hex
  have hi₀_le : i₀ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀_mem)
  have hi₀_eq : f i₀ = 1 := (hbin i₀ hi₀_le).resolve_left hi₀_ne
  have hrest_zero : ∀ j ∈ Finset.range (m + 1), j ≠ i₀ → f j = 0 := by
    intro j hj hne
    have hsum' := hsum
    rw [← Finset.add_sum_erase _ _ hi₀_mem, hi₀_eq] at hsum'
    have herase0 : ∑ i ∈ (Finset.range (m + 1)).erase i₀, f i = 0 := by omega
    exact (Finset.sum_eq_zero_iff.mp herase0) j (Finset.mem_erase.mpr ⟨hne, hj⟩)
  refine ⟨i₀, hi₀_le, hi₀_eq, ?_, ?_⟩
  · intro j hj hfj
    by_contra hne
    have := hrest_zero j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hne
    omega
  · intro g
    rw [← Finset.add_sum_erase _ _ hi₀_mem, hi₀_eq, mul_one]
    have hzero : ∑ i ∈ (Finset.range (m + 1)).erase i₀, g i * f i = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hrest_zero j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj), mul_zero]
    omega

end OneHotHelpers

/-! ### Section 3.1 & 4.3: `ILPind` and Reduced ILP Formulations -/

section ILPModels

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Solution set $S = \{v \in V \setminus D \mid x_{v, 0} = 1\}$ extracted from an ILP variable
assignment (`main.tex:552, 589, 605`). -/
def extractedSolution (D : Finset V) (x : V → ℕ → ℕ) : Finset V :=
  (Finset.univ \ D).filter fun v ↦ x v 0 = 1

/-- Membership characterization for `extractedSolution`. -/
theorem mem_extractedSolution_iff {D : Finset V} {x : V → ℕ → ℕ} {v : V} :
    v ∈ extractedSolution D x ↔ v ∉ D ∧ x v 0 = 1 := by
  simp [extractedSolution]

/-- Feasible variable assignment for the `ILPind` formulation of Staus et al. (2023)
(`main.tex:222-254, 611-629`), where the valid-distance constraint holds for $i < d(v)$ so that
$x_{v, d(v)} = 1$ encodes $\mathrm{dist}(v, S^*) \ge d(v)$ (`main.tex:241-242`). -/
structure ILPIndFeasible (G : SimpleGraph V) (D : Finset V) (k : ℕ)
    (d : V → ℕ) (x : V → ℕ → ℕ) : Prop where
  binary : ∀ v : V, ∀ i ≤ d v, x v i = 0 ∨ x v i = 1
  dom_zero : ∀ v ∈ D, x v 0 = 0
  sum_k : ∑ v ∈ Finset.univ \ D, x v 0 = k
  one_distance : ∀ v : V, ∑ i ∈ Finset.range (d v + 1), x v i = 1
  valid_distance : ∀ v : V, ∀ i < d v,
    x v i ≤ ∑ w ∈ (Finset.univ \ D).filter (fun w ↦ G.dist v w = i), x w 0

/-- Objective function of `ILPind` (`main.tex:223, 651`). -/
def ilpIndObj (d : V → ℕ) (x : V → ℕ → ℕ) : ℕ :=
  ∑ v : V, ∑ i ∈ Finset.range (d v + 1), i * x v i

/-- Sufficiency of an `ILPind` solution (`main.tex:243, 610`): whenever $x_{v, d(v)} = 1$,
$\mathrm{ecc}(v) \le d(v)$. -/
def ILPIndSufficient (G : SimpleGraph V) (d : V → ℕ) (x : V → ℕ → ℕ) : Prop :=
  ∀ v : V, x v (d v) = 1 → eccentricity G v ≤ d v

/-- Optimality of an `ILPind` solution among all feasible assignments. -/
def ILPIndOptimal (G : SimpleGraph V) (D : Finset V) (k : ℕ)
    (d : V → ℕ) (x : V → ℕ → ℕ) : Prop :=
  ILPIndFeasible G D k d x ∧
    ∀ y : V → ℕ → ℕ, ILPIndFeasible G D k d y → ilpIndObj d x ≤ ilpIndObj d y

/-- Canonical `ILPind` assignment associated to a size-`k` subset `T ⊆ V \ D`: sets
$x_{v, i} = 1$ iff $i = \min(\mathrm{dist}(v, T), d(v))$. -/
noncomputable def canonicalILPIndAssignment (G : SimpleGraph V) (d : V → ℕ) (T : Finset V)
    (v : V) (i : ℕ) : ℕ :=
  if i = min (distToSet G v T) (d v) then 1 else 0

/-- For any `ILPIndFeasible` assignment `x`, the extracted solution has cardinality `k`. -/
theorem ILPIndFeasible.card_extractedSolution {G : SimpleGraph V} {D : Finset V} {k : ℕ}
    {d : V → ℕ} {x : V → ℕ → ℕ} (hx : ILPIndFeasible G D k d x) :
    (extractedSolution D x).card = k := by
  have hsum : ∑ v ∈ Finset.univ \ D, x v 0 = (extractedSolution D x).card := by
    unfold extractedSolution
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rcases hx.binary v 0 (Nat.zero_le _) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hsk := hx.sum_k
  omega

/-- If `x` is a feasible and sufficient `ILPind` assignment with `1 ≤ k`, then the true group
farness of `extractedSolution D x` is at most the `ILPind` objective value `ilpIndObj d x`. -/
theorem ILPIndFeasible.groupFarness_extractedSolution_le {G : SimpleGraph V} (hconn : G.Connected)
    {D : Finset V} {k : ℕ} (hk : 1 ≤ k) {d : V → ℕ} {x : V → ℕ → ℕ}
    (hx : ILPIndFeasible G D k d x) (hsuff : ILPIndSufficient G d x) :
    groupFarness G (extractedSolution D x) ≤ ilpIndObj d x := by
  have hSne : (extractedSolution D x).Nonempty :=
    Finset.card_pos.mp (by rw [hx.card_extractedSolution]; omega)
  rw [groupFarness_eq_sum]
  unfold ilpIndObj
  refine Finset.sum_le_sum fun v _ ↦ ?_
  obtain ⟨i₀, hi₀_le, hi₀_eq, -, hsum_g⟩ :=
    exists_unique_one_hot (hx.binary v) (hx.one_distance v)
  rw [hsum_g (fun i ↦ i)]
  rcases Nat.lt_or_eq_of_le hi₀_le with hlt | rfl
  · have hval := hx.valid_distance v i₀ hlt
    rw [hi₀_eq] at hval
    have hex : ∃ w ∈ (Finset.univ \ D).filter (fun w ↦ G.dist v w = i₀), x w 0 ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 := Finset.sum_eq_zero hall
      omega
    obtain ⟨w, hw_mem, hxw_ne⟩ := hex
    have hwVD : w ∈ Finset.univ \ D := (Finset.mem_filter.mp hw_mem).1
    have hdw : G.dist v w = i₀ := (Finset.mem_filter.mp hw_mem).2
    have hxw1 : x w 0 = 1 := (hx.binary w 0 (Nat.zero_le _)).resolve_left hxw_ne
    have hwS : w ∈ extractedSolution D x := Finset.mem_filter.mpr ⟨hwVD, hxw1⟩
    exact (distToSet_le_of_mem hwS).trans hdw.le
  · exact (distToSet_le_eccentricity hconn v hSne).trans (hsuff v hi₀_eq)

/-- The canonical assignment of any size-`k` subset `T ⊆ V \ D` (`1 ≤ k`) is feasible for
`ILPind` whenever `∀ v, 1 ≤ d v`, with objective at most `groupFarness G T`. -/
theorem canonicalILPIndAssignment_feasible_and_le {G : SimpleGraph V} (hconn : G.Connected)
    {D : Finset V} {k : ℕ} (hk : 1 ≤ k) {d : V → ℕ} (hd : ∀ v : V, 1 ≤ d v)
    {T : Finset V} (hTD : T ⊆ Finset.univ \ D) (hTk : T.card = k) :
    ILPIndFeasible G D k d (canonicalILPIndAssignment G d T) ∧
      ilpIndObj d (canonicalILPIndAssignment G d T) ≤ groupFarness G T := by
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hzero_iff : ∀ v : V,
      canonicalILPIndAssignment G d T v 0 = if v ∈ T then 1 else 0 := by
    intro v
    have hdv : 1 ≤ d v := hd v
    unfold canonicalILPIndAssignment
    have hiff : 0 = min (distToSet G v T) (d v) ↔ v ∈ T := by
      rw [eq_comm, Nat.min_eq_zero_iff, distToSet_eq_zero_iff hconn hTne]
      have hne0 : d v ≠ 0 := by omega
      simp [hne0]
    by_cases hv : v ∈ T
    · simp [hiff.mpr hv, hv]
    · simp [mt hiff.mp hv, hv]
  have hfeas : ILPIndFeasible G D k d (canonicalILPIndAssignment G d T) := {
    binary := fun v i _ ↦ by
      unfold canonicalILPIndAssignment
      split_ifs <;> simp
    dom_zero := fun v hvD ↦ by
      rw [hzero_iff v]
      have hvT : v ∉ T := fun h ↦ (Finset.mem_sdiff.mp (hTD h)).2 hvD
      simp [hvT]
    sum_k := by
      have hcongr : ∑ v ∈ Finset.univ \ D, canonicalILPIndAssignment G d T v 0 =
          ∑ v ∈ Finset.univ \ D, if v ∈ T then 1 else 0 :=
        Finset.sum_congr rfl fun v _ ↦ hzero_iff v
      rw [hcongr, ← Finset.card_filter]
      have hfilt : (Finset.univ \ D).filter (fun v ↦ v ∈ T) = T := by
        ext v
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hv ↦ hTD hv
      rw [hfilt, hTk]
    one_distance := fun v ↦ by
      have hmem : min (distToSet G v T) (d v) ∈ Finset.range (d v + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right _ _))
      unfold canonicalILPIndAssignment
      simp [hmem]
    valid_distance := fun v i hi ↦ by
      by_cases heq : i = min (distToSet G v T) (d v)
      · have hlhs : canonicalILPIndAssignment G d T v i = 1 := by
          simp [canonicalILPIndAssignment, heq]
        rw [hlhs]
        have hdist : distToSet G v T = i := by omega
        obtain ⟨w, hwT, hdw⟩ := exists_mem_dist_eq_distToSet (G := G) (v := v) hTne
        have hw_filt : w ∈ (Finset.univ \ D).filter (fun w ↦ G.dist v w = i) :=
          Finset.mem_filter.mpr ⟨hTD hwT, hdw.trans hdist⟩
        have h1 : canonicalILPIndAssignment G d T w 0 = 1 := by
          rw [hzero_iff w]
          simp [hwT]
        have hle := Finset.single_le_sum (f := fun u ↦ canonicalILPIndAssignment G d T u 0)
          (fun _ _ ↦ Nat.zero_le _) hw_filt
        omega
      · have hlhs : canonicalILPIndAssignment G d T v i = 0 := by
          simp [canonicalILPIndAssignment, heq]
        rw [hlhs]
        exact Nat.zero_le _
  }
  refine ⟨hfeas, ?_⟩
  rw [groupFarness_eq_sum]
  unfold ilpIndObj
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hmem : min (distToSet G v T) (d v) ∈ Finset.range (d v + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right _ _))
  have hval : ∑ i ∈ Finset.range (d v + 1), i * canonicalILPIndAssignment G d T v i =
      min (distToSet G v T) (d v) := by
    unfold canonicalILPIndAssignment
    simp [hmem]
  rw [hval]
  exact Nat.min_le_left _ _

/-- **Correctness of `ILPind`** (Staus et al. 2023; cited at `main.tex:600`, proved unconditionally
here under standard Lean axioms): any sufficient optimal solution of `ILPind` extracts a globally
optimal GCCM solution. -/
theorem ilpInd_sufficient_optimal_isOptimalGCCM {G : SimpleGraph V} (hconn : G.Connected)
    {D : Finset V} (hD : IsDominatedSet G D) {k : ℕ} (hk : 1 ≤ k)
    (hkD : k ≤ (Finset.univ \ D).card) {d : V → ℕ} (hd : ∀ v : V, 1 ≤ d v)
    {x : V → ℕ → ℕ} (hopt : ILPIndOptimal G D k d x) (hsuff : ILPIndSufficient G d x) :
    IsOptimalGCCM G k (extractedSolution D x) := by
  rw [isOptimalGCCM_iff]
  refine ⟨hopt.1.card_extractedSolution, fun U hUk ↦ ?_⟩
  obtain ⟨T, hTD, hTk, hTU⟩ := exists_subset_compl_farness_le hconn hD hkD U hUk
  obtain ⟨hTfeas, hTobj⟩ := canonicalILPIndAssignment_feasible_and_le hconn hk hd hTD hTk
  calc groupFarness G (extractedSolution D x)
      ≤ ilpIndObj d x := hopt.1.groupFarness_extractedSolution_le hconn hk hsuff
    _ ≤ ilpIndObj d (canonicalILPIndAssignment G d T) := hopt.2 _ hTfeas
    _ ≤ groupFarness G T := hTobj
    _ ≤ groupFarness G U := hTU

/-! ### Grover's Reduced ILP (`main.tex:542-665`) -/

/-- Feasible variable assignment for Grover's reduced ILP (`main.tex:542-547`), with the
valid-distance constraint enforced for $i < \widetilde{d}(v)$ so that $x_{v, \widetilde{d}(v)} = 1$
encodes $\mathrm{dist}(v, S^*) \ge \widetilde{d}(v)$ (`main.tex:241-242`). -/
structure ReducedILPFeasible (G : SimpleGraph V) (D A : Finset V) (k : ℕ)
    (dTilde : V → ℕ) (x : V → ℕ → ℕ) : Prop where
  binary : ∀ v : V, v ∉ A → ∀ i ≤ dTilde v, x v i = 0 ∨ x v i = 1
  dom_zero : ∀ v ∈ D, v ∉ A → x v 0 = 0
  sum_k : ∑ v ∈ Finset.univ \ D, x v 0 = k
  one_distance : ∀ v : V, v ∉ A → ∑ i ∈ Finset.range (dTilde v + 1), x v i = 1
  valid_distance : ∀ v : V, v ∉ A → ∀ i < dTilde v,
    x v i ≤ ∑ w ∈ (Finset.univ \ D).filter (fun w ↦ G.dist v w = i), x w 0

/-- Objective function of Grover's reduced ILP (`main.tex:543`):
$\sum_{v \in V \setminus A} \sum_{i = 0}^{\widetilde{d}(v)}
  x_{v, i} \cdot (\alpha(v) \cdot (i + 1) + i)$. -/
def reducedILPObj (A : Finset V) (ρ : V → V) (dTilde : V → ℕ) (x : V → ℕ → ℕ) : ℕ :=
  ∑ v ∈ Finset.univ \ A, ∑ i ∈ Finset.range (dTilde v + 1),
    x v i * (absorbCount A ρ v * (i + 1) + i)

/-- Sum formula for `reducedILPObj`. -/
theorem reducedILPObj_eq_sum (A : Finset V) (ρ : V → V) (dTilde : V → ℕ) (x : V → ℕ → ℕ) :
    reducedILPObj A ρ dTilde x =
      ∑ v ∈ Finset.univ \ A, ∑ i ∈ Finset.range (dTilde v + 1),
        x v i * (absorbCount A ρ v * (i + 1) + i) := by
  rfl

/-- Sufficiency of a reduced ILP solution (`main.tex:550, 581, 610`): for every
$v \in V \setminus A$, if $x_{v, \widetilde{d}(v)} = 1$ then $\mathrm{ecc}(v) \le \widetilde{d}(v)$.
-/
def ReducedILPSufficient (G : SimpleGraph V) (A : Finset V)
    (dTilde : V → ℕ) (x : V → ℕ → ℕ) : Prop :=
  ∀ v : V, v ∉ A → x v (dTilde v) = 1 → eccentricity G v ≤ dTilde v

omit [Fintype V] [DecidableEq V] in
/-- Characterization of `ReducedILPSufficient`. -/
theorem reducedILPSufficient_iff {G : SimpleGraph V} {A : Finset V}
    {dTilde : V → ℕ} {x : V → ℕ → ℕ} :
    ReducedILPSufficient G A dTilde x ↔
      ∀ v : V, v ∉ A → x v (dTilde v) = 1 → eccentricity G v ≤ dTilde v := by
  rfl

/-- Optimality of a reduced ILP solution among all feasible assignments. -/
def ReducedILPOptimal (G : SimpleGraph V) (D A : Finset V) (ρ : V → V) (k : ℕ)
    (dTilde : V → ℕ) (x : V → ℕ → ℕ) : Prop :=
  ReducedILPFeasible G D A k dTilde x ∧
    ∀ y : V → ℕ → ℕ, ReducedILPFeasible G D A k dTilde y →
      reducedILPObj A ρ dTilde x ≤ reducedILPObj A ρ dTilde y

/-- Characterization of `ReducedILPOptimal`. -/
theorem reducedILPOptimal_iff {G : SimpleGraph V} {D A : Finset V} {ρ : V → V} {k : ℕ}
    {dTilde : V → ℕ} {x : V → ℕ → ℕ} :
    ReducedILPOptimal G D A ρ k dTilde x ↔
      ReducedILPFeasible G D A k dTilde x ∧
        ∀ y : V → ℕ → ℕ, ReducedILPFeasible G D A k dTilde y →
          reducedILPObj A ρ dTilde x ≤ reducedILPObj A ρ dTilde y := by
  rfl

/-- Bound transformation Eq. (8) (`dv_transform`, `main.tex:613-618`):
$d(v) = \widetilde{d}(v)$ for $v \in V \setminus A$ and
$d(v) = \widetilde{d}(\rho(v)) + 1$ for $v \in A$. -/
def liftedBound (A : Finset V) (ρ : V → V) (dTilde : V → ℕ) (v : V) : ℕ :=
  if v ∈ A then dTilde (ρ v) + 1 else dTilde v

/-- Variable transformation Eq. (9) (`var_transform`, `main.tex:622-628`):
$x_{v, 0} = 0$ and $x_{v, i} = \widetilde{x}_{\rho(v), i - 1}$ ($i \ge 1$) for $v \in A$, and
$x_{v, i} = \widetilde{x}_{v, i}$ for $v \in V \setminus A$. -/
def liftedAssignment (A : Finset V) (ρ : V → V) (x : V → ℕ → ℕ) (v : V) (i : ℕ) : ℕ :=
  if v ∈ A then (if i = 0 then 0 else x (ρ v) (i - 1)) else x v i

/-- **Absorbed-cost reindexing identity** Eq. (10) (`redu_identity`, `main.tex:634-636`):
$\sum_{v \in V \setminus A} \sum_{i = 0}^{\widetilde{d}(v)} \alpha(v) (i + 1) \widetilde{x}_{v, i}
= \sum_{a \in A} \sum_{i = 0}^{\widetilde{d}(\rho(a))} (i + 1) \widetilde{x}_{\rho(a), i}$. -/
theorem absorbed_cost_identity {G : SimpleGraph V} {D A : Finset V} {ρ : V → V}
    (hA : ValidAbsorption G D A ρ) (dTilde : V → ℕ) (x : V → ℕ → ℕ) :
    ∑ v ∈ Finset.univ \ A, ∑ i ∈ Finset.range (dTilde v + 1),
        absorbCount A ρ v * (i + 1) * x v i =
      ∑ a ∈ A, ∑ i ∈ Finset.range (dTilde (ρ a) + 1), (i + 1) * x (ρ a) i := by
  let g : V → ℕ := fun v ↦ ∑ i ∈ Finset.range (dTilde v + 1), (i + 1) * x v i
  have hlhs :
      ∑ v ∈ Finset.univ \ A, ∑ i ∈ Finset.range (dTilde v + 1),
          absorbCount A ρ v * (i + 1) * x v i =
        ∑ v ∈ Finset.univ \ A, absorbCount A ρ v * g v := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hlhs]
  have hrhs : ∑ a ∈ A, g (ρ a) = ∑ v ∈ Finset.univ \ A, absorbCount A ρ v * g v := by
    have hmaps : ∀ a ∈ A, ρ a ∈ Finset.univ \ A := fun a ha ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hA.absorber_notMem_abs ha⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun a ↦ g (ρ a))]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_congr rfl (fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]),
      Finset.sum_const, smul_eq_mul, absorbCount]
  exact hrhs.symm

/-- **Objective preservation under lifting** Eq. (11) (`f_transform`, `main.tex:640-655`):
the reduced ILP objective of $\widetilde{x}$ equals the `ILPind` objective of the lifted
assignment $x$. -/
theorem reducedILPObj_eq_ilpIndObj_lifted {G : SimpleGraph V} {D A : Finset V} {ρ : V → V}
    (hA : ValidAbsorption G D A ρ) (dTilde : V → ℕ) (x : V → ℕ → ℕ) :
    reducedILPObj A ρ dTilde x =
      ilpIndObj (liftedBound A ρ dTilde) (liftedAssignment A ρ x) := by
  have hsplit :
      reducedILPObj A ρ dTilde x =
        (∑ v ∈ Finset.univ \ A, ∑ i ∈ Finset.range (dTilde v + 1), i * x v i) +
          ∑ v ∈ Finset.univ \ A, ∑ i ∈ Finset.range (dTilde v + 1),
            absorbCount A ρ v * (i + 1) * x v i := by
    unfold reducedILPObj
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsplit, absorbed_cost_identity hA dTilde x]
  have hpart :
      ilpIndObj (liftedBound A ρ dTilde) (liftedAssignment A ρ x) =
        (∑ v ∈ Finset.univ \ A,
            ∑ i ∈ Finset.range (liftedBound A ρ dTilde v + 1),
              i * liftedAssignment A ρ x v i) +
          ∑ a ∈ A,
            ∑ i ∈ Finset.range (liftedBound A ρ dTilde a + 1),
              i * liftedAssignment A ρ x a i := by
    unfold ilpIndObj
    rw [← Finset.sum_sdiff (Finset.subset_univ A)]
  rw [hpart]
  congr 1
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
    simp only [liftedBound, liftedAssignment, hvA, ↓reduceIte]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp only [liftedBound, liftedAssignment, ha, ↓reduceIte]
    symm
    rw [Finset.sum_range_succ']
    simp

/-- Lifting a feasible reduced ILP assignment via Eqs. (8)–(9) produces a feasible `ILPind`
assignment (`main.tex:629`). -/
theorem liftedAssignment_feasible {G : SimpleGraph V} {D A : Finset V} {ρ : V → V}
    (hA : ValidAbsorption G D A ρ) {k : ℕ} {dTilde : V → ℕ} {x : V → ℕ → ℕ}
    (hx : ReducedILPFeasible G D A k dTilde x) :
    ILPIndFeasible G D k (liftedBound A ρ dTilde) (liftedAssignment A ρ x) := by
  have hx_eq_outside : ∀ w ∈ Finset.univ \ D, liftedAssignment A ρ x w 0 = x w 0 := by
    intro w hw
    have hwA : w ∉ A := fun h ↦ (Finset.mem_sdiff.mp hw).2 (hA.subset_dom h)
    simp only [liftedAssignment, hwA, ↓reduceIte]
  refine {
    binary := fun v i hi ↦ ?_
    dom_zero := fun v hvD ↦ ?_
    sum_k := ?_
    one_distance := fun v ↦ ?_
    valid_distance := fun v i hi ↦ ?_
  }
  · by_cases hvA : v ∈ A
    · simp only [liftedBound, liftedAssignment, hvA, ↓reduceIte] at hi ⊢
      by_cases hi0 : i = 0
      · simp [hi0]
      · simp only [hi0, ↓reduceIte]
        exact hx.binary (ρ v) (hA.absorber_notMem_abs hvA) (i - 1) (by omega)
    · simp only [liftedBound, liftedAssignment, hvA, ↓reduceIte] at hi ⊢
      exact hx.binary v hvA i hi
  · by_cases hvA : v ∈ A
    · simp [liftedAssignment, hvA]
    · simp only [liftedAssignment, hvA, ↓reduceIte]
      exact hx.dom_zero v hvD hvA
  · rw [Finset.sum_congr rfl hx_eq_outside]
    exact hx.sum_k
  · by_cases hvA : v ∈ A
    · simp only [liftedBound, liftedAssignment, hvA, ↓reduceIte]
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, add_zero]
      exact hx.one_distance (ρ v) (hA.absorber_notMem_abs hvA)
    · simp only [liftedBound, liftedAssignment, hvA, ↓reduceIte]
      exact hx.one_distance v hvA
  · by_cases hvA : v ∈ A
    · have hsum_eq :
          ∑ w ∈ (Finset.univ \ D).filter (fun w ↦ G.dist v w = i),
              liftedAssignment A ρ x w 0 =
            ∑ w ∈ (Finset.univ \ D).filter (fun w ↦ G.dist v w = i), x w 0 :=
        Finset.sum_congr rfl fun w hw ↦ hx_eq_outside w (Finset.mem_filter.mp hw).1
      rw [hsum_eq]
      simp only [liftedBound, liftedAssignment, hvA, ↓reduceIte] at hi ⊢
      by_cases hi0 : i = 0
      · simp [hi0]
      · simp only [hi0, ↓reduceIte]
        have hfilt :
            (Finset.univ \ D).filter (fun w ↦ G.dist v w = i) =
              (Finset.univ \ D).filter (fun w ↦ G.dist (ρ v) w = i - 1) := by
          ext w
          simp only [Finset.mem_filter]
          refine and_congr_right fun hw ↦ ?_
          rw [hA.dist_eq_succ v hvA w (Finset.mem_sdiff.mp hw).2]
          omega
        rw [hfilt]
        exact hx.valid_distance (ρ v) (hA.absorber_notMem_abs hvA) (i - 1) (by omega)
    · have hsum_eq :
          ∑ w ∈ (Finset.univ \ D).filter (fun w ↦ G.dist v w = i),
              liftedAssignment A ρ x w 0 =
            ∑ w ∈ (Finset.univ \ D).filter (fun w ↦ G.dist v w = i), x w 0 :=
        Finset.sum_congr rfl fun w hw ↦ hx_eq_outside w (Finset.mem_filter.mp hw).1
      rw [hsum_eq]
      simp only [liftedBound, liftedAssignment, hvA, ↓reduceIte] at hi ⊢
      exact hx.valid_distance v hvA i hi

omit [Fintype V] in
/-- Sufficiency transfers from a reduced ILP assignment to its lifted `ILPind` assignment
(`main.tex:629`). -/
theorem liftedAssignment_sufficient [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {D A : Finset V} {ρ : V → V} (hA : ValidAbsorption G D A ρ)
    {dTilde : V → ℕ} {x : V → ℕ → ℕ} (hsuff : ReducedILPSufficient G A dTilde x) :
    ILPIndSufficient G (liftedBound A ρ dTilde) (liftedAssignment A ρ x) := by
  intro v hv1
  by_cases hvA : v ∈ A
  · simp only [liftedBound, liftedAssignment, hvA, ↓reduceIte,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel] at hv1 ⊢
    have hecc_rho : eccentricity G (ρ v) ≤ dTilde (ρ v) :=
      hsuff (ρ v) (hA.absorber_notMem_abs hvA) hv1
    have hecc_v : eccentricity G v ≤ eccentricity G (ρ v) + 1 :=
      eccentricity_le_succ_of_adj hconn (hA.adj_absorber v hvA).symm
    omega
  · simp only [liftedBound, liftedAssignment, hvA, ↓reduceIte] at hv1 ⊢
    exact hsuff v hvA hv1

/-- Any feasible `ILPind` solution `y` for the lifted bounds `liftedBound A ρ dTilde` yields a
feasible reduced ILP solution with objective at most `ilpIndObj (liftedBound A ρ dTilde) y`
(`main.tex:658-664`). -/
theorem exists_reducedILP_le_of_ilpIndFeasible {G : SimpleGraph V} (hconn : G.Connected)
    {D A : Finset V} {ρ : V → V} (hA : ValidAbsorption G D A ρ) {k : ℕ} (hk : 1 ≤ k)
    {dTilde : V → ℕ} (hd : ∀ v : V, v ∉ A → 1 ≤ dTilde v)
    {y : V → ℕ → ℕ} (hy : ILPIndFeasible G D k (liftedBound A ρ dTilde) y) :
    ∃ x' : V → ℕ → ℕ, ReducedILPFeasible G D A k dTilde x' ∧
      reducedILPObj A ρ dTilde x' ≤ ilpIndObj (liftedBound A ρ dTilde) y := by
  let S := extractedSolution D y
  have hSk : S.card = k := hy.card_extractedSolution
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSD : S ⊆ Finset.univ \ D := Finset.filter_subset _ _
  let x' : V → ℕ → ℕ := canonicalILPIndAssignment G dTilde S
  have hzero_iff : ∀ v : V, v ∉ A → x' v 0 = if v ∈ S then 1 else 0 := by
    intro v hvA
    have hdv : 1 ≤ dTilde v := hd v hvA
    unfold x' canonicalILPIndAssignment
    have hiff : 0 = min (distToSet G v S) (dTilde v) ↔ v ∈ S := by
      rw [eq_comm, Nat.min_eq_zero_iff, distToSet_eq_zero_iff hconn hSne]
      have hne0 : dTilde v ≠ 0 := by omega
      simp [hne0]
    by_cases hv : v ∈ S
    · simp [hiff.mpr hv, hv]
    · simp [mt hiff.mp hv, hv]
  have hx'_feas : ReducedILPFeasible G D A k dTilde x' := {
    binary := fun v _ i _ ↦ by
      unfold x' canonicalILPIndAssignment
      split_ifs <;> simp
    dom_zero := fun v hvD hvA ↦ by
      rw [hzero_iff v hvA]
      have hvS : v ∉ S := fun h ↦ (Finset.mem_sdiff.mp (hSD h)).2 hvD
      simp [hvS]
    sum_k := by
      have hcongr : ∑ v ∈ Finset.univ \ D, x' v 0 =
          ∑ v ∈ Finset.univ \ D, if v ∈ S then 1 else 0 :=
        Finset.sum_congr rfl fun v hv ↦
          hzero_iff v (fun h ↦ (Finset.mem_sdiff.mp hv).2 (hA.subset_dom h))
      rw [hcongr, ← Finset.card_filter]
      have hfilt : (Finset.univ \ D).filter (fun v ↦ v ∈ S) = S := by
        ext v
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hv ↦ hSD hv
      rw [hfilt, hSk]
    one_distance := fun v _ ↦ by
      have hmem : min (distToSet G v S) (dTilde v) ∈ Finset.range (dTilde v + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right _ _))
      unfold x' canonicalILPIndAssignment
      simp [hmem]
    valid_distance := fun v _ i hi ↦ by
      by_cases heq : i = min (distToSet G v S) (dTilde v)
      · have hlhs : x' v i = 1 := by simp [x', canonicalILPIndAssignment, heq]
        rw [hlhs]
        have hdist : distToSet G v S = i := by omega
        obtain ⟨w, hwS, hdw⟩ := exists_mem_dist_eq_distToSet (G := G) (v := v) hSne
        have hwVD : w ∈ Finset.univ \ D := hSD hwS
        have hwA : w ∉ A := fun h ↦ (Finset.mem_sdiff.mp hwVD).2 (hA.subset_dom h)
        have hw_filt : w ∈ (Finset.univ \ D).filter (fun w ↦ G.dist v w = i) :=
          Finset.mem_filter.mpr ⟨hwVD, hdw.trans hdist⟩
        have h1 : x' w 0 = 1 := by rw [hzero_iff w hwA]; simp [hwS]
        have hle := Finset.single_le_sum (f := fun u ↦ x' u 0)
          (fun _ _ ↦ Nat.zero_le _) hw_filt
        omega
      · have hlhs : x' v i = 0 := by simp [x', canonicalILPIndAssignment, heq]
        rw [hlhs]
        exact Nat.zero_le _
  }
  refine ⟨x', hx'_feas, ?_⟩
  rw [reducedILPObj_eq_ilpIndObj_lifted hA dTilde x']
  unfold ilpIndObj
  refine Finset.sum_le_sum fun v _ ↦ ?_
  obtain ⟨j₀, hj₀_le, hj₀_eq, -, hj_sum⟩ :=
    exists_unique_one_hot (hy.binary v) (hy.one_distance v)
  rw [hj_sum (fun i ↦ i)]
  have hj₀_ge : min (distToSet G v S) (liftedBound A ρ dTilde v) ≤ j₀ := by
    rcases Nat.lt_or_eq_of_le hj₀_le with hlt | rfl
    · have hval := hy.valid_distance v j₀ hlt
      rw [hj₀_eq] at hval
      have hex : ∃ w ∈ (Finset.univ \ D).filter (fun w ↦ G.dist v w = j₀), y w 0 ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 := Finset.sum_eq_zero hall
        omega
      obtain ⟨w, hw_mem, hyw_ne⟩ := hex
      have hwVD : w ∈ Finset.univ \ D := (Finset.mem_filter.mp hw_mem).1
      have hdw : G.dist v w = j₀ := (Finset.mem_filter.mp hw_mem).2
      have hyw1 : y w 0 = 1 := (hy.binary w 0 (Nat.zero_le _)).resolve_left hyw_ne
      have hwS : w ∈ S := Finset.mem_filter.mpr ⟨hwVD, hyw1⟩
      exact (Nat.min_le_left _ _).trans ((distToSet_le_of_mem hwS).trans hdw.le)
    · exact Nat.min_le_right _ _
  have hterm :
      ∑ i ∈ Finset.range (liftedBound A ρ dTilde v + 1), i * liftedAssignment A ρ x' v i =
        min (distToSet G v S) (liftedBound A ρ dTilde v) := by
    by_cases hvA : v ∈ A
    · simp only [liftedBound, liftedAssignment, hvA, ↓reduceIte]
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, mul_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, add_zero]
      have hmem : min (distToSet G (ρ v) S) (dTilde (ρ v)) ∈ Finset.range (dTilde (ρ v) + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right _ _))
      have hval :
          ∑ i ∈ Finset.range (dTilde (ρ v) + 1), (i + 1) * x' (ρ v) i =
            min (distToSet G (ρ v) S) (dTilde (ρ v)) + 1 := by
        unfold x' canonicalILPIndAssignment
        simp [hmem]
      rw [hval, hA.distToSet_eq_succ hvA hSne (fun s hs ↦ (Finset.mem_sdiff.mp (hSD hs)).2)]
      omega
    · simp only [liftedBound, liftedAssignment, hvA, ↓reduceIte]
      have hmem : min (distToSet G v S) (dTilde v) ∈ Finset.range (dTilde v + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right _ _))
      unfold x' canonicalILPIndAssignment
      simp [hmem]
  rw [hterm]
  exact hj₀_ge

/-- Optimality transfers from a reduced ILP assignment to its lifted `ILPind` assignment
(`main.tex:630, 658-664`). -/
theorem liftedAssignment_optimal {G : SimpleGraph V} (hconn : G.Connected)
    {D A : Finset V} {ρ : V → V} (hA : ValidAbsorption G D A ρ) {k : ℕ} (hk : 1 ≤ k)
    {dTilde : V → ℕ} (hd : ∀ v : V, v ∉ A → 1 ≤ dTilde v)
    {x : V → ℕ → ℕ} (hopt : ReducedILPOptimal G D A ρ k dTilde x) :
    ILPIndOptimal G D k (liftedBound A ρ dTilde) (liftedAssignment A ρ x) := by
  refine ⟨liftedAssignment_feasible hA hopt.1, fun y hy ↦ ?_⟩
  obtain ⟨x', hx'feas, hx'le⟩ := exists_reducedILP_le_of_ilpIndFeasible hconn hA hk hd hy
  rw [← reducedILPObj_eq_ilpIndObj_lifted hA dTilde x]
  exact (hopt.2 x' hx'feas).trans hx'le

/-- **Theorem 1** (`main.tex:603-606`): if a reduced optimized ILP is sufficient, then the
extracted solution $S^* = \{v \in V \setminus D \mid x_{v, 0} = 1\}$ is a globally optimal
solution to GCCM. -/
theorem grover_reduced_ilp_correct {G : SimpleGraph V} (hconn : G.Connected)
    {D A : Finset V} {ρ : V → V} (hD : IsDominatedSet G D)
    (hA : ValidAbsorption G D A ρ) {k : ℕ} (hk : 1 ≤ k)
    (hkD : k ≤ (Finset.univ \ D).card) {dTilde : V → ℕ} (hd : ∀ v : V, v ∉ A → 1 ≤ dTilde v)
    {x : V → ℕ → ℕ} (hopt : ReducedILPOptimal G D A ρ k dTilde x)
    (hsuff : ReducedILPSufficient G A dTilde x) :
    IsOptimalGCCM G k (extractedSolution D x) := by
  have hlift_opt : ILPIndOptimal G D k (liftedBound A ρ dTilde) (liftedAssignment A ρ x) :=
    liftedAssignment_optimal hconn hA hk hd hopt
  have hlift_suff : ILPIndSufficient G (liftedBound A ρ dTilde) (liftedAssignment A ρ x) :=
    liftedAssignment_sufficient hconn hA hsuff
  have hd_lift : ∀ v : V, 1 ≤ liftedBound A ρ dTilde v := by
    intro v
    by_cases hvA : v ∈ A
    · simp only [liftedBound, hvA, ↓reduceIte]; omega
    · simp only [liftedBound, hvA, ↓reduceIte]; exact hd v hvA
  have hsol_eq : extractedSolution D (liftedAssignment A ρ x) = extractedSolution D x := by
    ext v
    simp only [extractedSolution, Finset.mem_filter]
    refine and_congr_right fun hv ↦ ?_
    have hvA : v ∉ A := fun h ↦ (Finset.mem_sdiff.mp hv).2 (hA.subset_dom h)
    simp only [liftedAssignment, hvA, ↓reduceIte]
  rw [← hsol_eq]
  exact ilpInd_sufficient_optimal_isOptimalGCCM hconn hD hk hkD hd_lift hlift_opt hlift_suff

/-! ### Section 4.1 & Algorithm 1 (`Grover`): Iteration Reduction, Termination, and Exactness -/

/-- Grover's initial distance bound estimate
$\widetilde{d}(v) = \max\{2, \mathrm{dist}(v, \widetilde{S}) + 1\}$ from an initial heuristic
solution $\widetilde{S}$ (`main.tex:337, 539, 573`). -/
noncomputable def groverInitBound (G : SimpleGraph V) (S_tilde : Finset V) (v : V) : ℕ :=
  max 2 (distToSet G v S_tilde + 1)

omit [Fintype V] [DecidableEq V] in
/-- Formula for `groverInitBound`. -/
theorem groverInitBound_eq (G : SimpleGraph V) (S_tilde : Finset V) (v : V) :
    groverInitBound G S_tilde v = max 2 (distToSet G v S_tilde + 1) := by
  rfl

omit [Fintype V] [DecidableEq V] in
/-- `groverInitBound` is always at least `1` (in fact at least `2`). -/
theorem one_le_groverInitBound (G : SimpleGraph V) (S_tilde : Finset V) (v : V) :
    1 ≤ groverInitBound G S_tilde v := by
  rw [groverInitBound_eq]
  omega

/-- Grover's bound update step (`main.tex:551, 581-585`): increments $\widetilde{d}(v)$ by `1` for
every vertex $v \in V \setminus A$ failing the sufficiency check. -/
noncomputable def groverUpdateBound (G : SimpleGraph V) (A : Finset V)
    (dTilde : V → ℕ) (x : V → ℕ → ℕ) (v : V) : ℕ :=
  if v ∉ A ∧ x v (dTilde v) = 1 ∧ dTilde v < eccentricity G v then dTilde v + 1 else dTilde v

/-- Every reduced ILP instance with `1 ≤ k ≤ |V \ D|` and `∀ v ∉ A, 1 ≤ dTilde v` admits an
optimal solution. -/
theorem exists_reducedILPOptimal {G : SimpleGraph V} (hconn : G.Connected)
    {D A : Finset V} {ρ : V → V} (hA : ValidAbsorption G D A ρ)
    {k : ℕ} (hk : 1 ≤ k) (hkD : k ≤ (Finset.univ \ D).card)
    {dTilde : V → ℕ} (hd : ∀ v : V, v ∉ A → 1 ≤ dTilde v) :
    ∃ x : V → ℕ → ℕ, ReducedILPOptimal G D A ρ k dTilde x := by
  obtain ⟨T, hTD, hTk⟩ := Finset.exists_subset_card_eq hkD
  have hd_lift : ∀ v : V, 1 ≤ liftedBound A ρ dTilde v := by
    intro v
    by_cases hvA : v ∈ A
    · simp only [liftedBound, hvA, ↓reduceIte]; omega
    · simp only [liftedBound, hvA, ↓reduceIte]; exact hd v hvA
  obtain ⟨hTfeas, -⟩ := canonicalILPIndAssignment_feasible_and_le hconn hk hd_lift hTD hTk
  obtain ⟨x₀, hx₀, -⟩ := exists_reducedILP_le_of_ilpIndFeasible hconn hA hk hd hTfeas
  let P : ℕ → Prop := fun m ↦
    ∃ x : V → ℕ → ℕ, ReducedILPFeasible G D A k dTilde x ∧ reducedILPObj A ρ dTilde x = m
  have hexP : ∃ m, P m := ⟨reducedILPObj A ρ dTilde x₀, x₀, hx₀, rfl⟩
  classical
  let m₀ := Nat.find hexP
  obtain ⟨x_opt, hx_feas, hx_obj⟩ := Nat.find_spec hexP
  refine ⟨x_opt, hx_feas, fun y hy ↦ ?_⟩
  rw [hx_obj]
  exact Nat.find_min' hexP ⟨y, hy, rfl⟩

/-- **First-iteration sufficiency at exact distance bounds** (`main.tex:330`): if
$\widetilde{d}(v) = \mathrm{dist}(v, S^*) + 1$ for all $v \in V \setminus A$ and an optimal
reduced ILP solution `x` extracts $S^* \subseteq V \setminus D$, then `x` is immediately
sufficient in iteration 1. -/
theorem grover_opt_one_iteration_sufficient {G : SimpleGraph V} (hconn : G.Connected)
    {D A : Finset V} {ρ : V → V} (hA : ValidAbsorption G D A ρ)
    {k : ℕ} (hk : 1 ≤ k)
    {S_star : Finset V} (hSsub : S_star ⊆ Finset.univ \ D) (hSk : S_star.card = k)
    {dTilde : V → ℕ} (hdEq : ∀ v : V, v ∉ A → dTilde v = distToSet G v S_star + 1)
    {x : V → ℕ → ℕ} (hopt : ReducedILPOptimal G D A ρ k dTilde x)
    (hS_eq : extractedSolution D x = S_star) :
    ReducedILPSufficient G A dTilde x := by
  have hSne : S_star.Nonempty := Finset.card_pos.mp (by omega)
  have hd_pos : ∀ v : V, v ∉ A → 1 ≤ dTilde v := fun v hvA ↦ by rw [hdEq v hvA]; omega
  have hd_lift : ∀ v : V, 1 ≤ liftedBound A ρ dTilde v := by
    intro v
    by_cases hvA : v ∈ A
    · simp only [liftedBound, hvA, ↓reduceIte]; omega
    · simp only [liftedBound, hvA, ↓reduceIte]; exact hd_pos v hvA
  obtain ⟨hSfeas, hSobj⟩ :=
    canonicalILPIndAssignment_feasible_and_le hconn hk hd_lift hSsub hSk
  have hlift_opt := liftedAssignment_optimal hconn hA hk hd_pos hopt
  have hobj_le : ilpIndObj (liftedBound A ρ dTilde) (liftedAssignment A ρ x) ≤
      groupFarness G S_star := (hlift_opt.2 _ hSfeas).trans hSobj
  have hlift_feas := hlift_opt.1
  have hsol_lift : extractedSolution D (liftedAssignment A ρ x) = S_star := by
    rw [← hS_eq]
    ext v
    simp only [extractedSolution, Finset.mem_filter]
    refine and_congr_right fun hv ↦ ?_
    have hvA : v ∉ A := fun h ↦ (Finset.mem_sdiff.mp hv).2 (hA.subset_dom h)
    simp only [liftedAssignment, hvA, ↓reduceIte]
  have hterm_ge : ∀ v : V,
      distToSet G v S_star ≤
        ∑ i ∈ Finset.range (liftedBound A ρ dTilde v + 1), i * liftedAssignment A ρ x v i := by
    intro v
    obtain ⟨j₀, hj₀_le, hj₀_eq, -, hj_sum⟩ :=
      exists_unique_one_hot (hlift_feas.binary v) (hlift_feas.one_distance v)
    rw [hj_sum (fun i ↦ i)]
    rcases Nat.lt_or_eq_of_le hj₀_le with hlt | rfl
    · have hval := hlift_feas.valid_distance v j₀ hlt
      rw [hj₀_eq] at hval
      have hex : ∃ w ∈ (Finset.univ \ D).filter (fun w ↦ G.dist v w = j₀),
          liftedAssignment A ρ x w 0 ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 := Finset.sum_eq_zero hall
        omega
      obtain ⟨w, hw_mem, hxw_ne⟩ := hex
      have hwVD : w ∈ Finset.univ \ D := (Finset.mem_filter.mp hw_mem).1
      have hdw : G.dist v w = j₀ := (Finset.mem_filter.mp hw_mem).2
      have hxw1 : liftedAssignment A ρ x w 0 = 1 :=
        (hlift_feas.binary w 0 (Nat.zero_le _)).resolve_left hxw_ne
      have hwS : w ∈ S_star := hsol_lift ▸ Finset.mem_filter.mpr ⟨hwVD, hxw1⟩
      exact (distToSet_le_of_mem hwS).trans hdw.le
    · by_cases hvA : v ∈ A
      · simp only [liftedBound, hvA, ↓reduceIte]
        rw [hdEq (ρ v) (hA.absorber_notMem_abs hvA),
          hA.distToSet_eq_succ hvA hSne (fun s hs ↦ (Finset.mem_sdiff.mp (hSsub hs)).2)]
        omega
      · simp only [liftedBound, hvA, ↓reduceIte]
        rw [hdEq v hvA]
        omega
  intro v hvA hv1
  exfalso
  have hlift_v :
      ∑ i ∈ Finset.range (liftedBound A ρ dTilde v + 1), i * liftedAssignment A ρ x v i =
        dTilde v := by
    obtain ⟨j₀, hj₀_le, hj₀_eq, huniq_j, hj_sum⟩ :=
      exists_unique_one_hot (hlift_feas.binary v) (hlift_feas.one_distance v)
    rw [hj_sum (fun i ↦ i)]
    have hdv1 : liftedAssignment A ρ x v (liftedBound A ρ dTilde v) = 1 := by
      simp only [liftedBound, liftedAssignment, hvA, ↓reduceIte, hv1]
    have hEq := huniq_j (liftedBound A ρ dTilde v) le_rfl hdv1
    simp only [liftedBound, hvA, ↓reduceIte] at hEq
    exact hEq.symm
  have hstrict : distToSet G v S_star <
      ∑ i ∈ Finset.range (liftedBound A ρ dTilde v + 1), i * liftedAssignment A ρ x v i := by
    rw [hlift_v, hdEq v hvA]
    omega
  have hsum_strict : groupFarness G S_star <
      ilpIndObj (liftedBound A ρ dTilde) (liftedAssignment A ρ x) := by
    rw [groupFarness_eq_sum]
    exact Finset.sum_lt_sum (fun u _ ↦ hterm_ge u) ⟨v, Finset.mem_univ v, hstrict⟩
  omega

/-- Potential function $\sum_{v \in V \setminus A} (\mathrm{ecc}(v) - \widetilde{d}(v))$
measuring remaining bound increments in the Grover while-loop (`alg:grover`, `main.tex:575-591`). -/
noncomputable def groverPotential (G : SimpleGraph V) (A : Finset V) (dTilde : V → ℕ) : ℕ :=
  ∑ v ∈ Finset.univ \ A, (eccentricity G v - dTilde v)

/-- If `x` is not sufficient, then `groverUpdateBound` strictly decreases `groverPotential`. -/
theorem groverPotential_update_lt {G : SimpleGraph V} {A : Finset V}
    {dTilde : V → ℕ} {x : V → ℕ → ℕ} (hnot : ¬ReducedILPSufficient G A dTilde x) :
    groverPotential G A (groverUpdateBound G A dTilde x) < groverPotential G A dTilde := by
  unfold ReducedILPSufficient at hnot
  push Not at hnot
  obtain ⟨v₀, hv₀A, hv₀1, hv₀lt⟩ := hnot
  unfold groverPotential
  refine Finset.sum_lt_sum ?_ ⟨v₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv₀A⟩, ?_⟩
  · intro v _
    unfold groverUpdateBound
    split_ifs <;> omega
  · have hupd : groverUpdateBound G A dTilde x v₀ = dTilde v₀ + 1 := by
      unfold groverUpdateBound
      simp only [hv₀A, hv₀1, hv₀lt, not_false_eq_true, and_self, ↓reduceIte]
    rw [hupd]
    omega

/-- **Termination and global optimality of Algorithm 1 (`Grover`, `main.tex:563-595`)**:
given any exact reduced-ILP solver oracle and any initial bounds `dTilde₀` with `1 ≤ dTilde₀ v`
(such as `groverInitBound G S_tilde`), the Grover iterative refinement loop terminates within
`groverPotential G A dTilde₀` updates and produces a globally optimal GCCM solution. -/
theorem grover_loop_terminates_and_optimal {G : SimpleGraph V} (hconn : G.Connected)
    {D A : Finset V} {ρ : V → V} (hD : IsDominatedSet G D)
    (hA : ValidAbsorption G D A ρ) {k : ℕ} (hk : 1 ≤ k)
    (hkD : k ≤ (Finset.univ \ D).card)
    (solve : (dTilde : V → ℕ) → (∀ v, v ∉ A → 1 ≤ dTilde v) →
      { x : V → ℕ → ℕ // ReducedILPOptimal G D A ρ k dTilde x })
    (dTilde₀ : V → ℕ) (hd₀ : ∀ v : V, v ∉ A → 1 ≤ dTilde₀ v) :
    ∃ (steps : ℕ) (dFinal : V → ℕ) (xFinal : V → ℕ → ℕ),
      steps ≤ groverPotential G A dTilde₀ ∧
      ReducedILPOptimal G D A ρ k dFinal xFinal ∧
      ReducedILPSufficient G A dFinal xFinal ∧
      IsOptimalGCCM G k (extractedSolution D xFinal) := by
  suffices ∀ pot : ℕ, ∀ dTilde : V → ℕ, (∀ v, v ∉ A → 1 ≤ dTilde v) →
      groverPotential G A dTilde = pot →
      ∃ (steps : ℕ) (dFinal : V → ℕ) (xFinal : V → ℕ → ℕ),
        steps ≤ pot ∧
        ReducedILPOptimal G D A ρ k dFinal xFinal ∧
        ReducedILPSufficient G A dFinal xFinal ∧
        IsOptimalGCCM G k (extractedSolution D xFinal) by
    exact this (groverPotential G A dTilde₀) dTilde₀ hd₀ rfl
  intro pot
  induction pot using Nat.strong_induction_on with
  | ind pot ih =>
    intro dTilde hd hpot
    obtain ⟨x, hxopt⟩ := solve dTilde hd
    by_cases hsuff : ReducedILPSufficient G A dTilde x
    · exact ⟨0, dTilde, x, Nat.zero_le _, hxopt, hsuff,
        grover_reduced_ilp_correct hconn hD hA hk hkD hd hxopt hsuff⟩
    · let dNext := groverUpdateBound G A dTilde x
      have hdNext : ∀ v, v ∉ A → 1 ≤ dNext v := by
        intro v hvA
        have := hd v hvA
        unfold dNext groverUpdateBound
        split_ifs <;> omega
      have hlt : groverPotential G A dNext < pot := by
        rw [← hpot]
        exact groverPotential_update_lt hsuff
      obtain ⟨steps, dFinal, xFinal, hsteps, hoptF, hsuffF, hgccm⟩ :=
        ih (groverPotential G A dNext) hlt dNext hdNext rfl
      exact ⟨steps + 1, dFinal, xFinal, by omega, hoptF, hsuffF, hgccm⟩

omit [DecidableEq V] in
/-- **Exactness of `Greedy` for `k = 1`** (`alg:grover`, `main.tex:568`): any vertex maximizing
`groupCloseness G {v}` (equivalently minimizing `groupFarness G {v}`) yields a globally optimal
GCCM solution for `k = 1`. -/
theorem greedy_exact_k_one {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {v : V}
    (hv : ∀ u : V, groupCloseness G {u} ≤ groupCloseness G {v}) :
    IsOptimalGCCM G 1 {v} := by
  rw [isOptimalGCCM_iff]
  refine ⟨Finset.card_singleton v, fun T hT ↦ ?_⟩
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hT
  exact (groupCloseness_le_iff_groupFarness_ge hconn le_rfl (by omega)
    (Finset.card_singleton u) (Finset.card_singleton v)).mp (hv u)

end ILPModels

end Papers.arxiv_2603_25642
