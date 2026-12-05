module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Wu, Yong Lu, "A Proof of the
   Chen--Raspaud Conjecture", arXiv:2608.15257, https://arxiv.org/abs/2608.15257. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_15257/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree

/-!
# Graph Potential, Threads, Strong Threads, and Pendent Cycles

This module formalizes the graph potential $\rho_k(G) = (2k + 1)|V(G)| - 2k|E(G)|$, its
equivalence with $\mathrm{mad}(G) < 2 + 1/k$, and the definitions and structural APIs for
$t$-threads, strong threads, and pendent cycles from Section 2 of Qi Wu
and Yong Lu, *A Proof of the Chen--Raspaud Conjecture* (`arXiv:2608.15257`).

## Main declarations

- **Potential & maximum average degree**: `graphPotential`, `graphPotential_def`,
  `graphPotential_bot`, `graphPotential_le_of_le`, `iso_graphPotential_eq`,
  `graphPotential_pos_iff_averageDegree_lt`,
  `maxAverageDegree_lt_iff_forall_induce_graphPotential_pos`,
  `graphPotential_induce_pos_of_maxAverageDegree_lt`,
  `one_le_graphPotential_of_le_induce_of_maxAverageDegree_lt`,
  `maxAverageDegree_lt_iff_forall_subgraph_one_le_graphPotential`.
- **Threads & pendent cycles**: `IsThread`, `isThread_def`, `isThread_iff`, `IsThread.isPath`,
  `IsThread.length_eq`, `IsThread.degree_getVert_eq_two`, `IsThread.reverse`, `IsStrongThread`,
  `isStrongThread_def`, `isStrongThread_iff`, `IsStrongThread.isThread`,
  `IsStrongThread.reverse`, `IsStrongThread.card_edges_eq_length`, `strongThreadEdgeSets`,
  `strongThreadEdgeSets_def`, `mem_strongThreadEdgeSets`,
  `mem_strongThreadEdgeSets_iff_toFinset`, `IsStrongThread.mem_strongThreadEdgeSets`,
  `IsStrongThread.card_eq_length_of_coe_eq_edgeSet`, `HasPendentCycle`, `hasPendentCycle_def`,
  `hasPendentCycle_iff`, `iso_hasPendentCycle_iff`.

## Source correspondence

Corresponds to `A_Proof_of_the_Chen__Raspaud_Conjecture.tex`,
Section 2:
- Lines 185--191: `IsThread`, `IsStrongThread`, `strongThreadEdgeSets`, `HasPendentCycle`.
- Lines 234--240: `graphPotential` and equivalence with $\mathrm{mad}(G) < (2k + 1)/k$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15257

open SimpleGraph

/-! ### 1. Graph Potential and Maximum Average Degree -/

section GraphPotential

/-- The **potential** $\rho_k(G) = (2k + 1)|V(G)| - 2k|E(G)|$ of a finite simple graph `G` at
parameter `k`. -/
def graphPotential {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℤ :=
  (2 * (k : ℤ) + 1) * (Fintype.card V : ℤ) - 2 * (k : ℤ) * (G.edgeFinset.card : ℤ)

/-- Definitional expansion of `graphPotential`. -/
theorem graphPotential_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    graphPotential G k =
      (2 * (k : ℤ) + 1) * (Fintype.card V : ℤ) - 2 * (k : ℤ) * (G.edgeFinset.card : ℤ) := by
  rfl

/-- The edgeless graph `⊥` has potential `(2k + 1) * |V|`. -/
@[simp]
theorem graphPotential_bot {V : Type*} [Fintype V] (k : ℕ) :
    graphPotential (⊥ : SimpleGraph V) k = (2 * (k : ℤ) + 1) * (Fintype.card V : ℤ) := by
  simp [graphPotential_def]

/-- Adding edges cannot increase the graph potential: if `H ≤ G`, then
`graphPotential G k ≤ graphPotential H k`. -/
theorem graphPotential_le_of_le {V : Type*} [Fintype V] {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (h : H ≤ G) (k : ℕ) :
    graphPotential G k ≤ graphPotential H k := by
  rw [graphPotential_def, graphPotential_def]
  have hedge : (H.edgeFinset.card : ℤ) ≤ (G.edgeFinset.card : ℤ) :=
    Int.ofNat_le.mpr (Finset.card_le_card (edgeFinset_mono h))
  have hk0 : (0 : ℤ) ≤ 2 * (k : ℤ) := by positivity
  nlinarith

/-- Graph isomorphisms preserve `graphPotential`. -/
theorem iso_graphPotential_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (k : ℕ) :
    graphPotential G k = graphPotential H k := by
  rw [graphPotential_def, graphPotential_def, e.card_edgeFinset_eq, Fintype.card_congr e.toEquiv]

/-- On a nonempty finite simple graph `G` with `1 ≤ k`, the potential `graphPotential G k` is
positive if and only if `G.averageDegree < 2 + 1 / (k : ℝ)`. -/
theorem graphPotential_pos_iff_averageDegree_lt {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    0 < graphPotential G k ↔ G.averageDegree < 2 + 1 / (k : ℝ) := by
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  rw [← Int.cast_pos (R := ℝ), graphPotential_def, averageDegree_def, div_lt_iff₀ hV_pos]
  push_cast
  have hrhs : (2 + 1 / (k : ℝ)) * (Fintype.card V : ℝ) * (k : ℝ) =
      (2 * (k : ℝ) + 1) * (Fintype.card V : ℝ) := by
    field_simp [hk_ne]
  constructor
  · intro hpos
    have hmul : 2 * (G.edgeFinset.card : ℝ) * (k : ℝ) <
        (2 + 1 / (k : ℝ)) * (Fintype.card V : ℝ) * (k : ℝ) := by
      rw [hrhs]; linarith
    exact lt_of_mul_lt_mul_right hmul hk_pos.le
  · intro hlt
    have hmul : 2 * (G.edgeFinset.card : ℝ) * (k : ℝ) <
        (2 + 1 / (k : ℝ)) * (Fintype.card V : ℝ) * (k : ℝ) :=
      mul_lt_mul_of_pos_right hlt hk_pos
    rw [hrhs] at hmul
    linarith

/-- On a nonempty finite simple graph `G` with `1 ≤ k`, `G.maxAverageDegree < 2 + 1 / (k : ℝ)` holds
if and only if every nonempty induced subgraph `G.induce (S : Set V)` has positive potential. -/
theorem maxAverageDegree_lt_iff_forall_induce_graphPotential_pos {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    G.maxAverageDegree < 2 + 1 / (k : ℝ) ↔
      ∀ S : Finset V, S.Nonempty → 0 < graphPotential (G.induce (S : Set V)) k := by
  rw [maxAverageDegree_lt_iff]
  refine forall₂_congr fun S hS ↦ ?_
  have : Nonempty (S : Set V) := hS.coe_sort
  rw [G.inducedAverageDegree_eq_averageDegree_induce S,
    (graphPotential_pos_iff_averageDegree_lt (G.induce (S : Set V)) hk).symm]

/-- If `G.maxAverageDegree < 2 + 1 / (k : ℝ)` and `1 ≤ k`, every nonempty vertex subset
`S : Finset V` induces a subgraph of positive potential (without ambient `[Nonempty V]`). -/
theorem graphPotential_induce_pos_of_maxAverageDegree_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hmad : G.maxAverageDegree < 2 + 1 / (k : ℝ)) {S : Finset V} (hS : S.Nonempty) :
    0 < graphPotential (G.induce (S : Set V)) k := by
  have : Nonempty V := ⟨hS.choose⟩
  exact (maxAverageDegree_lt_iff_forall_induce_graphPotential_pos G hk).mp hmad S hS

/-- If `G.maxAverageDegree < 2 + 1 / (k : ℝ)` and `1 ≤ k`, every nonempty subgraph
`H ≤ G.induce (S : Set V)` satisfies `1 ≤ graphPotential H k`. -/
theorem one_le_graphPotential_of_le_induce_of_maxAverageDegree_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hmad : G.maxAverageDegree < 2 + 1 / (k : ℝ)) {S : Finset V} (hS : S.Nonempty)
    {H : SimpleGraph (S : Set V)} [DecidableRel H.Adj] (hHG : H ≤ G.induce (S : Set V)) :
    1 ≤ graphPotential H k := by
  classical
  have hpos := graphPotential_induce_pos_of_maxAverageDegree_lt hk hmad hS
  have hle := graphPotential_le_of_le hHG k
  omega

/-- Arbitrary-subgraph form of the potential characterization: for `1 ≤ k`, a finite simple graph
`G` (possibly empty) satisfies `G.maxAverageDegree < 2 + 1 / (k : ℝ)` if and only if every nonempty
subgraph `H ≤ G.induce (S : Set V)` satisfies `1 ≤ graphPotential H k`. -/
theorem maxAverageDegree_lt_iff_forall_subgraph_one_le_graphPotential {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    G.maxAverageDegree < 2 + 1 / (k : ℝ) ↔
      ∀ (S : Finset V), S.Nonempty →
        ∀ (H : SimpleGraph (S : Set V)) [DecidableRel H.Adj],
          H ≤ G.induce (S : Set V) → 1 ≤ graphPotential H k := by
  classical
  refine ⟨fun hmad S hS H _ hHG ↦
    one_le_graphPotential_of_le_induce_of_maxAverageDegree_lt hk hmad hS hHG, fun h ↦ ?_⟩
  cases isEmpty_or_nonempty V
  · rw [maxAverageDegree_eq_zero_of_isEmpty]
    positivity
  · rw [maxAverageDegree_lt_iff_forall_induce_graphPotential_pos G hk]
    intro S hS
    have h1 := h S hS (G.induce (S : Set V)) le_rfl
    omega

end GraphPotential

/-! ### 2. Threads, Strong Threads, and Pendent Cycles -/

section ThreadsAndPendentCycles

/-- A **`t`-thread** in a finite simple graph `G` is a simple path `p : G.Walk u v` of length `t`
every internal vertex of which (`0 < i < p.length`) has degree `2` in `G`. -/
def IsThread {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (p : G.Walk u v) (t : ℕ) : Prop :=
  p.IsPath ∧ p.length = t ∧ ∀ i : ℕ, 0 < i → i < p.length → G.degree (p.getVert i) = 2

/-- Definitional expansion of `IsThread`. -/
theorem isThread_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (p : G.Walk u v) (t : ℕ) :
    IsThread G p t =
      (p.IsPath ∧ p.length = t ∧ ∀ i : ℕ, 0 < i → i < p.length → G.degree (p.getVert i) = 2) := by
  rfl

@[simp, grind =]
theorem isThread_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    {p : G.Walk u v} {t : ℕ} :
    IsThread G p t ↔
      p.IsPath ∧ p.length = t ∧ ∀ i : ℕ, 0 < i → i < p.length → G.degree (p.getVert i) = 2 := by
  rfl

/-- Every `t`-thread is a simple path. -/
theorem IsThread.isPath {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {p : G.Walk u v} {t : ℕ} (hp : IsThread G p t) : p.IsPath := hp.1

/-- Length equality for a `t`-thread. -/
theorem IsThread.length_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {p : G.Walk u v} {t : ℕ} (hp : IsThread G p t) : p.length = t := hp.2.1

/-- Internal vertices of a `t`-thread have degree `2`. -/
theorem IsThread.degree_getVert_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} {t : ℕ} (hp : IsThread G p t)
    {i : ℕ} (hi0 : 0 < i) (hil : i < p.length) : G.degree (p.getVert i) = 2 :=
  hp.2.2 i hi0 hil

/-- Reversing a `t`-thread yields a `t`-thread. -/
theorem IsThread.reverse {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {p : G.Walk u v} {t : ℕ} (hp : IsThread G p t) : IsThread G p.reverse t := by
  refine ⟨hp.1.reverse, by rw [Walk.length_reverse, hp.2.1], fun i hi0 hil ↦ ?_⟩
  rw [Walk.length_reverse] at hil
  rw [Walk.getVert_reverse p i]
  exact hp.2.2 (p.length - i) (by omega) (by omega)

/-- A **strong thread** in a finite simple graph `G` is a simple path `p : G.Walk u v` of positive
length between distinct `3⁺`-vertices (`3 ≤ G.degree u` and `3 ≤ G.degree v`) whose internal
vertices all have degree `2` in `G`. -/
def IsStrongThread {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (p : G.Walk u v) : Prop :=
  p.IsPath ∧ 1 ≤ p.length ∧ u ≠ v ∧ 3 ≤ G.degree u ∧ 3 ≤ G.degree v ∧
    ∀ i : ℕ, 0 < i → i < p.length → G.degree (p.getVert i) = 2

/-- Definitional expansion of `IsStrongThread`. -/
theorem isStrongThread_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (p : G.Walk u v) :
    IsStrongThread G p =
      (p.IsPath ∧ 1 ≤ p.length ∧ u ≠ v ∧ 3 ≤ G.degree u ∧ 3 ≤ G.degree v ∧
        ∀ i : ℕ, 0 < i → i < p.length → G.degree (p.getVert i) = 2) := by
  rfl

@[simp, grind =]
theorem isStrongThread_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {p : G.Walk u v} :
    IsStrongThread G p ↔
      p.IsPath ∧ 1 ≤ p.length ∧ u ≠ v ∧ 3 ≤ G.degree u ∧ 3 ≤ G.degree v ∧
        ∀ i : ℕ, 0 < i → i < p.length → G.degree (p.getVert i) = 2 := by
  rfl

/-- Every strong thread `p` is a `p.length`-thread. -/
theorem IsStrongThread.isThread {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {p : G.Walk u v} (hp : IsStrongThread G p) :
    IsThread G p p.length :=
  ⟨hp.1, rfl, hp.2.2.2.2.2⟩

/-- Reversing a strong thread yields a strong thread. -/
theorem IsStrongThread.reverse {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {p : G.Walk u v} (hp : IsStrongThread G p) : IsStrongThread G p.reverse :=
  ⟨hp.1.reverse, by rw [Walk.length_reverse]; exact hp.2.1, hp.2.2.1.symm, hp.2.2.2.2.1,
    hp.2.2.2.1, hp.isThread.reverse.2.2⟩

/-- The edge `Finset` of a strong thread has cardinality equal to its length. -/
theorem IsStrongThread.card_edges_eq_length {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {p : G.Walk u v}
    (hp : IsStrongThread G p) : p.edges.toFinset.card = p.length := by
  rw [List.toFinset_card_of_nodup hp.1.isTrail.edges_nodup, Walk.length_edges]

/-- The finite family of edge sets of strong threads in `G` (identifying a strong thread with its
reverse, and requiring no `[DecidableEq V]` assumption). -/
noncomputable def strongThreadEdgeSets {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) :=
  @Finset.filter (Finset (Sym2 V))
    (fun E : Finset (Sym2 V) ↦
      ∃ (u v : V) (p : G.Walk u v), IsStrongThread G p ∧ (E : Set (Sym2 V)) = p.edgeSet)
    (Classical.decPred _) G.edgeFinset.powerset

/-- Definitional expansion of `strongThreadEdgeSets`. -/
theorem strongThreadEdgeSets_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    strongThreadEdgeSets G =
      @Finset.filter (Finset (Sym2 V))
        (fun E : Finset (Sym2 V) ↦
          ∃ (u v : V) (p : G.Walk u v), IsStrongThread G p ∧ (E : Set (Sym2 V)) = p.edgeSet)
        (Classical.decPred _) G.edgeFinset.powerset := by
  rfl

@[simp, grind =]
theorem mem_strongThreadEdgeSets {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {E : Finset (Sym2 V)} :
    E ∈ strongThreadEdgeSets G ↔
      ∃ (u v : V) (p : G.Walk u v), IsStrongThread G p ∧ (E : Set (Sym2 V)) = p.edgeSet := by
  rw [strongThreadEdgeSets_def, @Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun h ↦ h.2, fun ⟨u, v, p, hp, hE⟩ ↦ ⟨?_, u, v, p, hp, hE⟩⟩
  rw [← Finset.coe_subset, hE, coe_edgeFinset]
  exact p.edges_subset_edgeSet

/-- With `[DecidableEq V]`, membership in `strongThreadEdgeSets G` is equivalently witnessed by
`p.edges.toFinset = E`. -/
theorem mem_strongThreadEdgeSets_iff_toFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {E : Finset (Sym2 V)} :
    E ∈ strongThreadEdgeSets G ↔
      ∃ (u v : V) (p : G.Walk u v), IsStrongThread G p ∧ p.edges.toFinset = E := by
  rw [mem_strongThreadEdgeSets]
  refine exists_congr fun u ↦ exists_congr fun v ↦ exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
  rw [← Finset.coe_inj, List.coe_toFinset, eq_comm]
  rfl

/-- The edge `Finset` of any strong thread belongs to `strongThreadEdgeSets G`. -/
theorem IsStrongThread.mem_strongThreadEdgeSets {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {p : G.Walk u v}
    (hp : IsStrongThread G p) : p.edges.toFinset ∈ strongThreadEdgeSets G :=
  mem_strongThreadEdgeSets_iff_toFinset.mpr ⟨u, v, p, hp, rfl⟩

/-- Any `E : Finset (Sym2 V)` representing the edge set of a strong thread `p` satisfies
`E.card = p.length` (without `[DecidableEq V]`). -/
theorem IsStrongThread.card_eq_length_of_coe_eq_edgeSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {p : G.Walk u v}
    (hp : IsStrongThread G p) {E : Finset (Sym2 V)} (hE : (E : Set (Sym2 V)) = p.edgeSet) :
    E.card = p.length := by
  classical
  have heq : E = p.edges.toFinset := by
    rw [← Finset.coe_inj, hE, List.coe_toFinset]; rfl
  rw [heq, hp.card_edges_eq_length]

/-- A finite simple graph `G` contains a **pendent cycle** if it has a simple cycle containing a
`3⁺`-vertex `v` all of whose remaining vertices have degree `2` in `G`. -/
def HasPendentCycle {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (v : V) (c : G.Walk v v),
    c.IsCycle ∧ 3 ≤ G.degree v ∧ ∀ w ∈ c.support, w ≠ v → G.degree w = 2

/-- Definitional expansion of `HasPendentCycle`. -/
theorem hasPendentCycle_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasPendentCycle G =
      ∃ (v : V) (c : G.Walk v v),
        c.IsCycle ∧ 3 ≤ G.degree v ∧ ∀ w ∈ c.support, w ≠ v → G.degree w = 2 := by
  rfl

@[simp, grind =]
theorem hasPendentCycle_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    HasPendentCycle G ↔
      ∃ (v : V) (c : G.Walk v v),
        c.IsCycle ∧ 3 ≤ G.degree v ∧ ∀ w ∈ c.support, w ≠ v → G.degree w = 2 := by
  rfl

private lemma iso_hasPendentCycle_imp {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ≃g H) (hG : HasPendentCycle G) : HasPendentCycle H := by
  obtain ⟨v, c, hc, hdegv, hdegw⟩ := hG
  refine ⟨f v, c.map f.toHom, hc.map f.injective, ?_, ?_⟩
  · rwa [f.degree_eq v]
  · intro w' hw' hne
    rw [Walk.support_map, List.mem_map] at hw'
    obtain ⟨w, hw, rfl⟩ := hw'
    change H.degree (f w) = 2
    rw [f.degree_eq w]
    exact hdegw w hw (fun hwv ↦ hne (congrArg f hwv))

/-- Graph isomorphisms preserve `HasPendentCycle`. -/
theorem iso_hasPendentCycle_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    HasPendentCycle G ↔ HasPendentCycle H :=
  ⟨iso_hasPendentCycle_imp e, iso_hasPendentCycle_imp e.symm⟩

end ThreadsAndPendentCycles

end Papers.arxiv_2608_15257
