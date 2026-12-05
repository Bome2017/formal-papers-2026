module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mauro Lucci, Graciela Nasini, Paola Tolomei,
and Luis Miguel Torres, "Double-Partition Coloring problem: a unified approach for conflict-free
coloring of hypergraphs and other coloring problems in graphs", arXiv:2610.09154 (v1),
https://arxiv.org/abs/2610.09154. Original paper copyright (c) 2026 Mauro Lucci, Graciela Nasini,
Paola Tolomei, Luis Miguel Torres, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_09154.RepresentativeSet
public import PaperLib.Combinatorics.Hypergraph.ConflictFreeColoring

/-!
# Incidence Conflict Graphs and the CFCP-to-DPCP Reduction

This module formalizes Definition 3.1 (the incidence conflict graph `G(H)` of a hypergraph `H`
together with its hyperedge and vertex flag partitions `P` and `Q`), Proposition 3.2 (the reduction
from the Conflict-Free Coloring Problem on hypergraphs to the Double-Partition Coloring Problem),
the four-vertex forward color-count counterexample, and Smorodinsky's three-antenna hypergraph
benchmark from `arXiv:2610.09154v1` under standard Lean axioms.

## Main declarations

- **Incidence flags and conflict graph (`Papers.arxiv_2610_09154`)**:
  `Flag`, `Flag.edge`, `Flag.vert`, `Flag.mk'`, `conflictGraph`, `edgeFlagSet`, `vertFlagSet`,
  `conflictEdgePartition`, `conflictVertPartition`, `isPartition_conflictEdgePartition`,
  `isPartition_conflictVertPartition`, `isClique_edgeFlagSet`, `isIndepSet_vertFlagSet`,
  `finite_flag_of_finite_vertexSet`.
- **CFCP-to-DPCP reduction, counterexample & benchmark (`Papers.arxiv_2610_09154`)**:
  `cfToDPCPColoring`, `isDoublePartitionColoring_cfToDPCPColoring`,
  `usedColors_cfToDPCPColoring_subset`, `ncard_usedColors_cfToDPCPColoring_le`,
  `dpcpToCFColoring`, `isPartialCFColoring_dpcpToCFColoring`,
  `partialUsedColors_dpcpToCFColoring`, `usedColors_dpcpToCFColoring`,
  `isPartialCFColorable_iff_isDoublePartitionColorable`,
  `cfChromaticNumber_eq_doublePartitionChromaticNumber`,
  `ncard_usedColors_cfToDPCPColoring_eq_of_optimal`, `isDPCPFeasible_conflictGraph`,
  `cfcpColorCountCounterexample`, `cfcpRedundantThreeColoring`,
  `ncard_usedColors_le_two_of_cfcpColorCountCounterexample`,
  `ncard_usedColors_ne_three_of_cfcpColorCountCounterexample`,
  `doublePartitionChromaticNumber_threeAntennaHypergraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.09154v1`):
- Figure 1 (lines 266–330):
  `doublePartitionChromaticNumber_threeAntennaHypergraph`.
- Definition 3.1 (lines 505–530): `Flag`, `conflictGraph`, `edgeFlagSet`, `vertFlagSet`,
  `conflictEdgePartition`, `conflictVertPartition`, `isPartition_conflictEdgePartition`,
  `isPartition_conflictVertPartition`, `isClique_edgeFlagSet`, `isIndepSet_vertFlagSet`.
- Proposition 3.2 (lines 558–601): `cfToDPCPColoring`, `dpcpToCFColoring`,
  `isPartialCFColorable_iff_isDoublePartitionColorable`,
  `cfChromaticNumber_eq_doublePartitionChromaticNumber`, `isDPCPFeasible_conflictGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2610_09154

open SimpleGraph

/-! ### 1. Incidence Flags, Conflict Graph `G(H)`, and Canonical Partitions (Definition 3.1) -/

section ConflictGraph

variable {V : Type*}

/-- An *incidence flag* of a hypergraph `H`: a pair `(e, v)` with `e ∈ H.edgeSet` and `v ∈ e`. -/
def Flag (H : Hypergraph V) : Type _ := {p : Set V × V // p.1 ∈ H.edgeSet ∧ p.2 ∈ p.1}

/-- The hyperedge component of an incidence flag `p : Flag H`. -/
def Flag.edge {H : Hypergraph V} (p : Flag H) : Set V := p.1.1

/-- The vertex component of an incidence flag `p : Flag H`. -/
def Flag.vert {H : Hypergraph V} (p : Flag H) : V := p.1.2

/-- The hyperedge component `p.edge` belongs to `H.edgeSet`. -/
theorem Flag.edge_mem {H : Hypergraph V} (p : Flag H) : p.edge ∈ H.edgeSet := p.2.1

/-- The vertex component `p.vert` belongs to `p.edge`. -/
theorem Flag.vert_mem {H : Hypergraph V} (p : Flag H) : p.vert ∈ p.edge := p.2.2

/-- The vertex component `p.vert` belongs to `H.vertexSet`. -/
theorem Flag.vert_mem_vertexSet {H : Hypergraph V} (p : Flag H) : p.vert ∈ H.vertexSet :=
  H.mem_vertexSet_of_mem_edgeSet p.edge_mem p.vert_mem

/-- Two incidence flags are equal iff they have the same hyperedge and vertex components. -/
@[ext]
theorem Flag.ext {H : Hypergraph V} {p q : Flag H} (he : p.edge = q.edge) (hv : p.vert = q.vert) :
    p = q := Subtype.ext (Prod.ext he hv)

/-- Construct an incidence flag from `e ∈ H.edgeSet` and `v ∈ e`. -/
def Flag.mk' {H : Hypergraph V} (e : Set V) (v : V) (he : e ∈ H.edgeSet) (hv : v ∈ e) : Flag H :=
  ⟨(e, v), he, hv⟩

@[simp, grind =]
theorem Flag.mk'_edge {H : Hypergraph V} (e : Set V) (v : V) (he : e ∈ H.edgeSet) (hv : v ∈ e) :
    (Flag.mk' e v he hv).edge = e := rfl

@[simp, grind =]
theorem Flag.mk'_vert {H : Hypergraph V} (e : Set V) (v : V) (he : e ∈ H.edgeSet) (hv : v ∈ e) :
    (Flag.mk' e v he hv).vert = v := rfl

/-- The *conflict graph* `G(H)` of a hypergraph `H` (Definition 3.1): incidence flags `p` and `q`
are adjacent iff `p.vert ≠ q.vert` and `(p.vert ∈ q.edge ∨ q.vert ∈ p.edge)`. -/
def conflictGraph (H : Hypergraph V) : SimpleGraph (Flag H) where
  Adj p q := p.vert ≠ q.vert ∧ (p.vert ∈ q.edge ∨ q.vert ∈ p.edge)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma conflictGraph_def (H : Hypergraph V) :
    (conflictGraph H).Adj =
      fun p q : Flag H ↦ p.vert ≠ q.vert ∧ (p.vert ∈ q.edge ∨ q.vert ∈ p.edge) := rfl

@[simp, grind =]
theorem conflictGraph_adj {H : Hypergraph V} {p q : Flag H} :
    (conflictGraph H).Adj p q ↔ p.vert ≠ q.vert ∧ (p.vert ∈ q.edge ∨ q.vert ∈ p.edge) := Iff.rfl

/-- The fiber `P_E` of incidence flags over a hyperedge `e : Set V`. -/
def edgeFlagSet (H : Hypergraph V) (e : Set V) : Set (Flag H) := {p : Flag H | p.edge = e}

lemma edgeFlagSet_def (H : Hypergraph V) (e : Set V) :
    edgeFlagSet H e = {p : Flag H | p.edge = e} := rfl

@[simp, grind =]
theorem mem_edgeFlagSet_iff {H : Hypergraph V} {e : Set V} {p : Flag H} :
    p ∈ edgeFlagSet H e ↔ p.edge = e := Iff.rfl

/-- For `e ∈ H.edgeSet`, `edgeFlagSet H e` is nonempty if and only if `e` is nonempty. -/
theorem nonempty_edgeFlagSet_iff {H : Hypergraph V} {e : Set V} (he : e ∈ H.edgeSet) :
    (edgeFlagSet H e).Nonempty ↔ e.Nonempty :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p.vert, hp ▸ p.vert_mem⟩, fun ⟨v, hv⟩ ↦ ⟨Flag.mk' e v he hv, rfl⟩⟩

/-- The fiber `Q_v` of incidence flags over a vertex `v : V`. -/
def vertFlagSet (H : Hypergraph V) (v : V) : Set (Flag H) := {p : Flag H | p.vert = v}

lemma vertFlagSet_def (H : Hypergraph V) (v : V) :
    vertFlagSet H v = {p : Flag H | p.vert = v} := rfl

@[simp, grind =]
theorem mem_vertFlagSet_iff {H : Hypergraph V} {v : V} {p : Flag H} :
    p ∈ vertFlagSet H v ↔ p.vert = v := Iff.rfl

/-- The canonical partition `P = {P_E : E ∈ E(H)}` of `Flag H` into nonempty hyperedge fibers. -/
def conflictEdgePartition (H : Hypergraph V) : Set (Set (Flag H)) :=
  {s : Set (Flag H) | ∃ e ∈ H.edgeSet, e.Nonempty ∧ s = edgeFlagSet H e}

lemma conflictEdgePartition_def (H : Hypergraph V) :
    conflictEdgePartition H =
      {s : Set (Flag H) | ∃ e ∈ H.edgeSet, e.Nonempty ∧ s = edgeFlagSet H e} := rfl

@[simp, grind =]
theorem mem_conflictEdgePartition_iff {H : Hypergraph V} {s : Set (Flag H)} :
    s ∈ conflictEdgePartition H ↔ ∃ e ∈ H.edgeSet, e.Nonempty ∧ s = edgeFlagSet H e := Iff.rfl

/-- When `H` has nonempty hyperedges, `conflictEdgePartition H = edgeFlagSet H '' H.edgeSet`. -/
theorem conflictEdgePartition_eq_image {H : Hypergraph V} (hne : H.HasNonemptyEdges) :
    conflictEdgePartition H = edgeFlagSet H '' H.edgeSet := by
  ext s; simp only [mem_conflictEdgePartition_iff, Set.mem_image]
  exact ⟨fun ⟨e, he, _, hs⟩ ↦ ⟨e, he, hs.symm⟩, fun ⟨e, he, hs⟩ ↦ ⟨e, he, hne e he, hs.symm⟩⟩

/-- The canonical partition `Q = {Q_v : v ∈ V, Q_v ≠ ∅}` of `Flag H` into nonempty vertex fibers. -/
def conflictVertPartition (H : Hypergraph V) : Set (Set (Flag H)) :=
  {s : Set (Flag H) | ∃ v : V, (vertFlagSet H v).Nonempty ∧ s = vertFlagSet H v}

lemma conflictVertPartition_def (H : Hypergraph V) :
    conflictVertPartition H =
      {s : Set (Flag H) | ∃ v : V, (vertFlagSet H v).Nonempty ∧ s = vertFlagSet H v} := rfl

@[simp, grind =]
theorem mem_conflictVertPartition_iff {H : Hypergraph V} {s : Set (Flag H)} :
    s ∈ conflictVertPartition H ↔ ∃ v : V, (vertFlagSet H v).Nonempty ∧ s = vertFlagSet H v :=
  Iff.rfl

/-- Hyperedge fibers partition `Flag H`. -/
theorem isPartition_conflictEdgePartition (H : Hypergraph V) :
    Setoid.IsPartition (conflictEdgePartition H) := by
  refine ⟨fun ⟨e, he, hne, hemp⟩ ↦
      ((nonempty_edgeFlagSet_iff he).mpr hne).ne_empty hemp.symm, fun p ↦ ?_⟩
  refine ⟨edgeFlagSet H p.edge, ⟨⟨p.edge, p.edge_mem, ⟨p.vert, p.vert_mem⟩, rfl⟩, rfl⟩, ?_⟩
  rintro s ⟨⟨e, _, _, rfl⟩, hp⟩; rw [mem_edgeFlagSet_iff.mp hp]

/-- Vertex fibers partition `Flag H`. -/
theorem isPartition_conflictVertPartition (H : Hypergraph V) :
    Setoid.IsPartition (conflictVertPartition H) := by
  refine ⟨fun ⟨_, hne, hemp⟩ ↦ hne.ne_empty hemp.symm, fun p ↦ ?_⟩
  refine ⟨vertFlagSet H p.vert, ⟨⟨p.vert, ⟨p, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  rintro s ⟨⟨v, _, rfl⟩, hp⟩; rw [mem_vertFlagSet_iff.mp hp]

/-- Every hyperedge fiber `edgeFlagSet H e` is a clique in `conflictGraph H` (line 528). -/
theorem isClique_edgeFlagSet (H : Hypergraph V) (e : Set V) :
    (conflictGraph H).IsClique (edgeFlagSet H e) := fun p hp q hq hpq ↦ by
  have hp_eq : p.edge = e := hp; have hq_eq : q.edge = e := hq
  exact ⟨fun hv ↦ hpq (Flag.ext (hp_eq.trans hq_eq.symm) hv),
    Or.inl (hq_eq.symm ▸ hp_eq ▸ p.vert_mem)⟩

/-- Every vertex fiber `vertFlagSet H v` is an independent set in `conflictGraph H`. -/
theorem isIndepSet_vertFlagSet (H : Hypergraph V) (v : V) :
    (conflictGraph H).IsIndepSet (vertFlagSet H v) :=
  fun _ hp _ hq _ hadj ↦ hadj.1 (hp.trans hq.symm)

/-- When `H.vertexSet` is finite, the incidence flag type `Flag H` is finite. -/
theorem finite_flag_of_finite_vertexSet {H : Hypergraph V} (hV : H.vertexSet.Finite) :
    Finite (Flag H) := by
  have : Finite H.edgeSet := (H.finite_edgeSet_of_finite_vertexSet hV).to_subtype
  have : Finite H.vertexSet := hV.to_subtype
  refine Finite.of_injective
    (fun p : Flag H ↦
      ((⟨p.edge, p.edge_mem⟩ : H.edgeSet), (⟨p.vert, p.vert_mem_vertexSet⟩ : H.vertexSet)))
    fun p q hpq ↦
      Flag.ext (congrArg (fun x : H.edgeSet × H.vertexSet ↦ (x.1 : Set V)) hpq)
        (congrArg (fun x : H.edgeSet × H.vertexSet ↦ (x.2 : V)) hpq)

end ConflictGraph

/-! ### 2. CFCP-to-DPCP Reduction, Color-Count Counterexample, and Three-Antenna Benchmark -/

section CFCPToDPCP

variable {V α : Type*} {H : Hypergraph V}

/-- Forward CFCP-to-DPCP coloring map: given a partial conflict-free coloring `c` of `H`, colors
the chosen unique-color incidence flag `(e, v_e)` in each hyperedge `e ∈ H.edgeSet` with `c v_e`
and leaves all other flags uncolored. -/
noncomputable def cfToDPCPColoring {c : V → Option α} (hc : H.IsPartialCFColoring c) :
    Flag H → Option α := by
  classical
  exact fun p ↦ if p.vert = (hc p.edge p.edge_mem).choose then c p.vert else none

@[simp, grind =]
theorem cfToDPCPColoring_eq_some_iff {c : V → Option α} (hc : H.IsPartialCFColoring c)
    {p : Flag H} {a : α} :
    cfToDPCPColoring hc p = some a ↔
      p.vert = (hc p.edge p.edge_mem).choose ∧ c p.vert = some a := by
  classical
  simp only [cfToDPCPColoring]
  split_ifs with hp <;> simp [hp]

/-- Any partial conflict-free coloring `hc : H.IsPartialCFColoring c` induces a double-partition
coloring `cfToDPCPColoring hc` of `(conflictGraph H, conflictEdgePartition H,
conflictVertPartition H)`. -/
theorem isDoublePartitionColoring_cfToDPCPColoring {c : V → Option α}
    (hc : H.IsPartialCFColoring c) :
    IsDoublePartitionColoring (conflictGraph H) (conflictEdgePartition H) (conflictVertPartition H)
      (cfToDPCPColoring hc) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p₁ p₂ hadj a hp₁ hp₂
    rcases (cfToDPCPColoring_eq_some_iff hc).mp hp₁ with ⟨hw₁, hcp₁⟩
    rcases (cfToDPCPColoring_eq_some_iff hc).mp hp₂ with ⟨hw₂, hcp₂⟩
    obtain ⟨_, a₁, hca₁, huniq₁⟩ := (hc p₁.edge p₁.edge_mem).choose_spec
    obtain ⟨_, a₂, hca₂, huniq₂⟩ := (hc p₂.edge p₂.edge_mem).choose_spec
    rcases hadj with ⟨hne, hmem₂ | hmem₁⟩
    · have ha₂ : a₂ = a := Option.some.inj (hca₂.symm.trans (hw₂ ▸ hcp₂))
      exact hne ((huniq₂ p₁.vert hmem₂ (ha₂ ▸ hcp₁)).trans hw₂.symm)
    · have ha₁ : a₁ = a := Option.some.inj (hca₁.symm.trans (hw₁ ▸ hcp₁))
      exact hne (hw₁.trans (huniq₁ p₂.vert hmem₁ (ha₁ ▸ hcp₂)).symm)
  · intro s hs
    obtain ⟨e, he, _, rfl⟩ := (mem_conflictEdgePartition_iff (H := H)).mp hs
    obtain ⟨hve, a, hca, -⟩ := (hc e he).choose_spec
    let p₀ : Flag H := Flag.mk' e (hc e he).choose he hve
    have hp₀_some : (cfToDPCPColoring hc p₀).isSome :=
      Option.isSome_iff_exists.mpr ⟨a, (cfToDPCPColoring_eq_some_iff hc).mpr ⟨rfl, hca⟩⟩
    refine ⟨p₀, ⟨Flag.mk'_edge _ _ _ _, hp₀_some⟩, ?_⟩
    rintro p ⟨hp_edge, hp_some⟩
    have hp_eq : p.edge = e := hp_edge; subst hp_eq
    obtain ⟨b, hpb⟩ := Option.isSome_iff_exists.mp hp_some
    exact Flag.ext rfl ((cfToDPCPColoring_eq_some_iff hc).mp hpb).1
  · intro q hq p₁ p₂ hp₁ hp₂ a b hcp₁ hcp₂
    obtain ⟨v, _, rfl⟩ := (mem_conflictVertPartition_iff (H := H)).mp hq
    have hv₁ : p₁.vert = v := hp₁; have hv₂ : p₂.vert = v := hp₂
    exact Option.some.inj
      ((hv₁ ▸ ((cfToDPCPColoring_eq_some_iff hc).mp hcp₁).2).symm.trans
        (hv₂ ▸ ((cfToDPCPColoring_eq_some_iff hc).mp hcp₂).2))

/-- Every color used by `cfToDPCPColoring hc` belongs to `H.partialUsedColors c`. -/
theorem usedColors_cfToDPCPColoring_subset {c : V → Option α} (hc : H.IsPartialCFColoring c) :
    usedColors (cfToDPCPColoring hc) ⊆ H.partialUsedColors c := by
  rintro a ⟨p, hp⟩
  exact ⟨p.vert, p.vert_mem_vertexSet, ((cfToDPCPColoring_eq_some_iff hc).mp hp).2⟩

/-- When `H.partialUsedColors c` is finite, `(usedColors (cfToDPCPColoring hc)).ncard ≤
(H.partialUsedColors c).ncard`. -/
theorem ncard_usedColors_cfToDPCPColoring_le {c : V → Option α} (hc : H.IsPartialCFColoring c)
    (hfin : (H.partialUsedColors c).Finite) :
    (usedColors (cfToDPCPColoring hc)).ncard ≤ (H.partialUsedColors c).ncard :=
  Set.ncard_le_ncard (usedColors_cfToDPCPColoring_subset hc) hfin

/-- Converse DPCP-to-CFCP coloring map: from any partial coloring `c' : Flag H → Option α`, assigns
to each vertex `v : V` meeting `coloredSet c'` in `vertFlagSet H v` the color `c' p` of a colored
incident flag `p ∈ vertFlagSet H v`, and `none` otherwise. -/
noncomputable def dpcpToCFColoring (H : Hypergraph V) (c' : Flag H → Option α) (v : V) :
    Option α := by
  classical
  exact if h : (vertFlagSet H v ∩ coloredSet c').Nonempty then c' h.choose else none

private lemma dpcpToCFColoring_eq_of_mem_vertFlagSet {c' : Flag H → Option α}
    (hc' : IsDoublePartitionColoring (conflictGraph H) (conflictEdgePartition H)
      (conflictVertPartition H) c') {p : Flag H} (hp : (c' p).isSome) :
    dpcpToCFColoring H c' p.vert = c' p := by
  classical
  have hne : (vertFlagSet H p.vert ∩ coloredSet c').Nonempty := ⟨p, rfl, hp⟩
  simp only [dpcpToCFColoring, hne, ↓reduceDIte]
  have hq : vertFlagSet H p.vert ∈ conflictVertPartition H := ⟨p.vert, ⟨p, rfl⟩, rfl⟩
  exact hc'.color_eq_of_mem_part hq hne.choose_spec.1 rfl hne.choose_spec.2 hp

/-- For any hypergraph `H` with nonempty hyperedges, every double-partition coloring `c'` of
`(conflictGraph H, conflictEdgePartition H, conflictVertPartition H)` induces a partial
conflict-free coloring `dpcpToCFColoring H c'` of `H`. -/
theorem isPartialCFColoring_dpcpToCFColoring (hne : H.HasNonemptyEdges) {c' : Flag H → Option α}
    (hc' : IsDoublePartitionColoring (conflictGraph H) (conflictEdgePartition H)
      (conflictVertPartition H) c') :
    H.IsPartialCFColoring (dpcpToCFColoring H c') := by
  classical
  intro e he
  have hs : edgeFlagSet H e ∈ conflictEdgePartition H := ⟨e, he, hne e he, rfl⟩
  obtain ⟨p, ⟨hp_edge, hp_some⟩, -⟩ := hc'.existsUnique_part hs
  obtain ⟨a, hpa⟩ := Option.isSome_iff_exists.mp hp_some
  have hp_eq : p.edge = e := hp_edge
  refine ⟨p.vert, hp_eq ▸ p.vert_mem, a,
    (dpcpToCFColoring_eq_of_mem_vertFlagSet hc' hp_some).trans hpa, fun w hwe hcw ↦ ?_⟩
  simp only [dpcpToCFColoring] at hcw
  split_ifs at hcw with hw_ne
  have hq_vert : hw_ne.choose.vert = w := hw_ne.choose_spec.1
  by_contra hne_vw
  have hadj : (conflictGraph H).Adj p hw_ne.choose :=
    ⟨fun hv ↦ hne_vw (hq_vert.symm.trans hv.symm), Or.inr (hp_eq.symm ▸ hq_vert.symm ▸ hwe)⟩
  exact hc'.isPartialProperColoring hadj a hpa hcw

/-- The active colors of `dpcpToCFColoring H c'` on `H.vertexSet` coincide with `usedColors c'`. -/
theorem partialUsedColors_dpcpToCFColoring {c' : Flag H → Option α}
    (hc' : IsDoublePartitionColoring (conflictGraph H) (conflictEdgePartition H)
      (conflictVertPartition H) c') :
    H.partialUsedColors (dpcpToCFColoring H c') = usedColors c' := by
  classical
  ext a
  simp only [Hypergraph.mem_partialUsedColors_iff, mem_usedColors_iff]
  refine ⟨fun ⟨v, _, hv⟩ ↦ ?_, fun ⟨p, hp⟩ ↦
    ⟨p.vert, p.vert_mem_vertexSet,
      (dpcpToCFColoring_eq_of_mem_vertFlagSet hc' (by simp [hp])).trans hp⟩⟩
  simp only [dpcpToCFColoring] at hv; split_ifs at hv with hne; exact ⟨hne.choose, hv⟩

/-- The ambient active colors of `dpcpToCFColoring H c'` also coincide with `usedColors c'`. -/
theorem usedColors_dpcpToCFColoring {c' : Flag H → Option α}
    (hc' : IsDoublePartitionColoring (conflictGraph H) (conflictEdgePartition H)
      (conflictVertPartition H) c') :
    usedColors (dpcpToCFColoring H c') = usedColors c' := by
  classical
  ext a
  simp only [mem_usedColors_iff]
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨p, hp⟩ ↦
    ⟨p.vert, (dpcpToCFColoring_eq_of_mem_vertFlagSet hc' (by simp [hp])).trans hp⟩⟩
  simp only [dpcpToCFColoring] at hv; split_ifs at hv with hne; exact ⟨hne.choose, hv⟩

/-- For any hypergraph `H` with nonempty hyperedges, `H` is partially `k`-conflict-free colorable
if and only if `(conflictGraph H, conflictEdgePartition H, conflictVertPartition H)` is
`k`-double-partition colorable. -/
theorem isPartialCFColorable_iff_isDoublePartitionColorable (hne : H.HasNonemptyEdges) {k : ℕ} :
    H.IsPartialCFColorable k ↔
      IsDoublePartitionColorable (conflictGraph H) (conflictEdgePartition H)
        (conflictVertPartition H) k := by
  refine ⟨?_, ?_⟩
  · intro hk
    obtain ⟨c, hc, hfin, hle⟩ :=
      Hypergraph.isPartialCFColorable_iff_exists_partialUsedColors_ncard_le.mp hk
    have hsub := usedColors_cfToDPCPColoring_subset hc
    exact (isDoublePartitionColoring_cfToDPCPColoring hc).isDoublePartitionColorable_of_ncard_le
      (hfin.subset hsub) ((Set.ncard_le_ncard hsub hfin).trans hle)
  · intro hk
    obtain ⟨c', hc', hfin, hle⟩ := isDoublePartitionColorable_iff_exists_nat.mp hk
    rw [Hypergraph.isPartialCFColorable_iff_exists_partialUsedColors_ncard_le]
    refine ⟨dpcpToCFColoring H c', isPartialCFColoring_dpcpToCFColoring hne hc', ?_, ?_⟩ <;>
      rwa [partialUsedColors_dpcpToCFColoring hc']

/-- For any hypergraph `H` with nonempty hyperedges, the partial conflict-free chromatic number of
`H` equals the double-partition chromatic number of `(conflictGraph H, conflictEdgePartition H,
conflictVertPartition H)` (Proposition 3.2). -/
theorem cfChromaticNumber_eq_doublePartitionChromaticNumber (hne : H.HasNonemptyEdges) :
    H.cfChromaticNumber =
      doublePartitionChromaticNumber (conflictGraph H) (conflictEdgePartition H)
        (conflictVertPartition H) := by
  refine le_antisymm ?_ ?_
  · rw [doublePartitionChromaticNumber_def]
    exact le_iInf₂ fun k hk ↦
      ((isPartialCFColorable_iff_isDoublePartitionColorable hne).mpr hk).cfChromaticNumber_le
  · rw [Hypergraph.cfChromaticNumber_def]
    exact le_iInf₂ fun k hk ↦ doublePartitionChromaticNumber_le_iff.mpr
      ((isPartialCFColorable_iff_isDoublePartitionColorable hne).mp hk)

/-- At any optimal partial conflict-free coloring `c` attaining `H.cfChromaticNumber = k` with
`(H.partialUsedColors c).ncard = k`, `cfToDPCPColoring hc` uses all `k` colors. -/
theorem ncard_usedColors_cfToDPCPColoring_eq_of_optimal {c : V → Option α} {k : ℕ}
    (hc : H.IsPartialCFColoring c) (hfin : (H.partialUsedColors c).Finite)
    (hcard : (H.partialUsedColors c).ncard = k) (hopt : H.cfChromaticNumber = k) :
    (usedColors (cfToDPCPColoring hc)).ncard = k := by
  have hsub := usedColors_cfToDPCPColoring_subset hc
  have hle : (usedColors (cfToDPCPColoring hc)).ncard ≤ k :=
    (Set.ncard_le_ncard hsub hfin).trans_eq hcard
  have hdp : IsDoublePartitionColorable (conflictGraph H) (conflictEdgePartition H)
      (conflictVertPartition H) (usedColors (cfToDPCPColoring hc)).ncard :=
    (isDoublePartitionColoring_cfToDPCPColoring hc).isDoublePartitionColorable_of_ncard_le
      (hfin.subset hsub) le_rfl
  have hcf := (isPartialCFColorable_iff_isDoublePartitionColorable hc.hasNonemptyEdges).mpr hdp
  exact le_antisymm hle (Nat.cast_le.mp (hopt ▸ hcf.cfChromaticNumber_le))

/-- Every finite-vertex hypergraph `H` with nonempty hyperedges produces a feasible DPCP instance
`(conflictGraph H, conflictEdgePartition H, conflictVertPartition H)`. -/
theorem isDPCPFeasible_conflictGraph (hV : H.vertexSet.Finite) (hne : H.HasNonemptyEdges) :
    IsDPCPFeasible (conflictGraph H) (conflictEdgePartition H) (conflictVertPartition H) :=
  ⟨H.order, (isPartialCFColorable_iff_isDoublePartitionColorable hne).mp
    (hne.isPartialCFColorable_order hV)⟩

/-- Four-vertex hypergraph with two disjoint edges `{0, 1}` and `{2, 3}`, witnessing that a
non-minimal partial conflict-free coloring can use strictly more colors than any double-partition
coloring of its conflict graph. -/
def cfcpColorCountCounterexample : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {2, 3}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

theorem cfcpColorCountCounterexample_def :
    cfcpColorCountCounterexample =
      ⟨Set.univ, {{0, 1}, {2, 3}}, fun _ _ ↦ Set.subset_univ _⟩ := rfl

/-- `cfcpColorCountCounterexample` has nonempty hyperedges. -/
theorem hasNonemptyEdges_cfcpColorCountCounterexample :
    cfcpColorCountCounterexample.HasNonemptyEdges := by rintro e (rfl | rfl) <;> simp

/-- `cfcpColorCountCounterexample` covers its vertex set `Fin 4`. -/
theorem isEdgeCovering_cfcpColorCountCounterexample :
    cfcpColorCountCounterexample.IsEdgeCovering := by
  rw [Hypergraph.isEdgeCovering_iff_forall_mem]
  intro v _; fin_cases v
  · exact ⟨{0, 1}, Or.inl rfl, by simp⟩
  · exact ⟨{0, 1}, Or.inl rfl, by simp⟩
  · exact ⟨{2, 3}, Or.inr rfl, by simp⟩
  · exact ⟨{2, 3}, Or.inr rfl, by simp⟩

/-- `cfcpColorCountCounterexample` has a finite vertex set. -/
theorem finite_vertexSet_cfcpColorCountCounterexample :
    cfcpColorCountCounterexample.vertexSet.Finite := Set.finite_univ

/-- Partial conflict-free `3`-coloring of `cfcpColorCountCounterexample` assigning three distinct
colors to `0, 1, 2` and `none` to `3`. -/
def cfcpRedundantThreeColoring : Fin 4 → Option (Fin 3) := ![some 0, some 1, some 2, none]

theorem cfcpRedundantThreeColoring_def :
    cfcpRedundantThreeColoring = ![some 0, some 1, some 2, none] := rfl

/-- `cfcpRedundantThreeColoring` is a valid partial conflict-free coloring of
`cfcpColorCountCounterexample`. -/
theorem isPartialCFColoring_cfcpRedundantThreeColoring :
    cfcpColorCountCounterexample.IsPartialCFColoring cfcpRedundantThreeColoring := by
  rintro e (rfl | rfl)
  · refine ⟨0, by simp, 0, rfl, fun w hw hcw ↦ ?_⟩
    fin_cases w <;> simp [cfcpRedundantThreeColoring] at hw hcw ⊢
  · refine ⟨2, by simp, 2, rfl, fun w hw hcw ↦ ?_⟩
    fin_cases w <;> simp [cfcpRedundantThreeColoring] at hw hcw ⊢

/-- `cfcpRedundantThreeColoring` uses `3` distinct colors on `cfcpColorCountCounterexample`. -/
theorem ncard_partialUsedColors_cfcpRedundantThreeColoring :
    (cfcpColorCountCounterexample.partialUsedColors cfcpRedundantThreeColoring).ncard = 3 := by
  have huniv :
      cfcpColorCountCounterexample.partialUsedColors cfcpRedundantThreeColoring = Set.univ := by
    ext a; simp only [Hypergraph.mem_partialUsedColors_iff, Set.mem_univ, iff_true]
    fin_cases a
    · exact ⟨0, trivial, rfl⟩
    · exact ⟨1, trivial, rfl⟩
    · exact ⟨2, trivial, rfl⟩
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every double-partition coloring of the conflict graph of `cfcpColorCountCounterexample` uses at
most `2` colors. -/
theorem ncard_usedColors_le_two_of_cfcpColorCountCounterexample
    {c' : Flag cfcpColorCountCounterexample → Option α}
    (hc' : IsDoublePartitionColoring (conflictGraph cfcpColorCountCounterexample)
      (conflictEdgePartition cfcpColorCountCounterexample)
      (conflictVertPartition cfcpColorCountCounterexample) c') :
    (usedColors c').ncard ≤ 2 := by
  have : Finite (Flag cfcpColorCountCounterexample) :=
    finite_flag_of_finite_vertexSet finite_vertexSet_cfcpColorCountCounterexample
  have hcol_eq : (coloredSet c').ncard =
      (conflictEdgePartition cfcpColorCountCounterexample).ncard :=
    hc'.isFeasibleRepresentativeSet_coloredSet.1.ncard_eq
      (isPartition_conflictEdgePartition cfcpColorCountCounterexample)
  have hpart_le : (conflictEdgePartition cfcpColorCountCounterexample).ncard ≤ 2 := by
    rw [conflictEdgePartition_eq_image hasNonemptyEdges_cfcpColorCountCounterexample]
    refine (Set.ncard_image_le (by simp [cfcpColorCountCounterexample_def])).trans ?_
    change ({{(0 : Fin 4), 1}, {2, 3}} : Set (Set (Fin 4))).ncard ≤ 2
    exact (Set.ncard_insert_le _ _).trans (by simp)
  exact (ncard_usedColors_le_ncard_coloredSet c').trans (hcol_eq.trans_le hpart_le)

/-- No double-partition coloring of the conflict graph of `cfcpColorCountCounterexample` can use
`3` colors, matching the `3`-color count of `cfcpRedundantThreeColoring`. -/
theorem ncard_usedColors_ne_three_of_cfcpColorCountCounterexample
    {c' : Flag cfcpColorCountCounterexample → Option α}
    (hc' : IsDoublePartitionColoring (conflictGraph cfcpColorCountCounterexample)
      (conflictEdgePartition cfcpColorCountCounterexample)
      (conflictVertPartition cfcpColorCountCounterexample) c') :
    (usedColors c').ncard ≠
      (cfcpColorCountCounterexample.partialUsedColors cfcpRedundantThreeColoring).ncard := by
  rw [ncard_partialUsedColors_cfcpRedundantThreeColoring]
  have hle := ncard_usedColors_le_two_of_cfcpColorCountCounterexample hc'
  omega

private lemma hasNonemptyEdges_threeAntennaHypergraph :
    Hypergraph.threeAntennaHypergraph.HasNonemptyEdges := by
  rw [Hypergraph.hasNonemptyEdges_def, Hypergraph.threeAntennaHypergraph_edgeSet]
  rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

/-- The DPCP instance arising from Smorodinsky's three-antenna hypergraph has double-partition
chromatic number `2`. -/
theorem doublePartitionChromaticNumber_threeAntennaHypergraph :
    doublePartitionChromaticNumber (conflictGraph Hypergraph.threeAntennaHypergraph)
      (conflictEdgePartition Hypergraph.threeAntennaHypergraph)
      (conflictVertPartition Hypergraph.threeAntennaHypergraph) = 2 := by
  rw [← cfChromaticNumber_eq_doublePartitionChromaticNumber
    hasNonemptyEdges_threeAntennaHypergraph, Hypergraph.cfChromaticNumber_threeAntennaHypergraph]

end CFCPToDPCP

end Papers.arxiv_2610_09154
