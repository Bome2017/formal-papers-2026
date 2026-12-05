module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Chehade, Andrew Vlasic, Rebekah
   Herrman, Rick Mukherjee, "Pauli Supported Invariants for Periodic Graphs-Derived
   Hamiltonians", arXiv:2609.14209 (v1), https://arxiv.org/abs/2609.14209. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14209.CrystalGraphs
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Hop Neighborhoods, Edge-Span, and Unit-Cell Containment in Space Graphs

This module formalizes graph-metric neighborhoods, unit-cell diameters, edge-spans, and
uniform hop-ball containment of translated motifs for lattice-periodic space graphs under
standard Lean axioms:

- closed `h`-hop balls `hopBall` defined via `SimpleGraph.edist`, with monotonicity,
  inductive expansion, isomorphism equivariance `isoInduceHopBall`, and local finiteness,
- the unit-cell diameter `unitCellDiameter` of a fundamental domain,
- the edge-span `edgeSpan` and extended unit cell `extendedUnitCell`, together with
  finiteness of neighborhoods under finite edge-span,
- uniform hop-radius containment of translated extended unit cells
  (`exists_hop_bound_extendedUnitCell`), unit cells (`exists_hop_bound_unitCell`), and
  all edges incident to a translated unit cell,
- a concrete 1D complete-graph space graph on `ℤ` exhibiting an infinite edge-span.
-/

public section

namespace Papers.arxiv_2609_14209

/-! ### Hop Balls -/

section HopBalls

variable {V V₁ V₂ : Type*} {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- The closed `h`-hop ball around a vertex `v` in a simple graph `G`, consisting of all
vertices at extended graph distance at most `h` from `v`. Using `SimpleGraph.edist` excludes
vertices in other connected components (whose extended distance is `⊤`). -/
def hopBall {V : Type*} (G : SimpleGraph V) (h : ℕ) (v : V) : Set V :=
  { u : V | G.edist u v ≤ h }

/-- Defining equation for `hopBall`. -/
theorem hopBall_def (G : SimpleGraph V) (h : ℕ) (v : V) :
    hopBall G h v = { u : V | G.edist u v ≤ h } := by
  rfl

/-- Membership characterization for `hopBall`. -/
@[simp]
theorem mem_hopBall_iff {h : ℕ} {u v : V} :
    u ∈ hopBall G h v ↔ G.edist u v ≤ h :=
  Iff.rfl

/-- Membership in an `h`-hop ball is symmetric in the two vertices. -/
theorem mem_hopBall_comm {h : ℕ} {u v : V} :
    u ∈ hopBall G h v ↔ v ∈ hopBall G h u := by
  simp only [mem_hopBall_iff, SimpleGraph.edist_comm]

/-- In any graph, membership in `hopBall G h v` is equivalent to reachability together with
graph distance at most `h`. -/
theorem mem_hopBall_iff_reachable_and_dist_le {h : ℕ} {u v : V} :
    u ∈ hopBall G h v ↔ G.Reachable u v ∧ G.dist u v ≤ h := by
  rw [mem_hopBall_iff]
  constructor
  · intro hle
    have hne : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top h) hle
    have hreach : G.Reachable u v := SimpleGraph.reachable_of_edist_ne_top hne
    refine ⟨hreach, ?_⟩
    rw [← hreach.coe_dist_eq_edist] at hle
    exact Nat.cast_le.mp hle
  · rintro ⟨hreach, hle⟩
    rw [← hreach.coe_dist_eq_edist]
    exact Nat.cast_le.mpr hle

/-- In a connected graph, membership in `hopBall G h v` is equivalent to `G.dist u v ≤ h`. -/
theorem mem_hopBall_iff_dist_le (hconn : G.Connected) {h : ℕ} {u v : V} :
    u ∈ hopBall G h v ↔ G.dist u v ≤ h := by
  rw [mem_hopBall_iff, ← (hconn u v).coe_dist_eq_edist, Nat.cast_le]

/-- Every vertex belongs to its own `h`-hop ball. -/
theorem mem_hopBall_self (G : SimpleGraph V) (h : ℕ) (v : V) :
    v ∈ hopBall G h v := by
  simp

/-- The `0`-hop ball around `v` is the singleton `{v}`. -/
@[simp]
theorem hopBall_zero (G : SimpleGraph V) (v : V) :
    hopBall G 0 v = {v} := by
  ext u
  simp [mem_hopBall_iff, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]

/-- The `1`-hop ball around `v` consists of `v` and its neighbors. -/
theorem hopBall_one (G : SimpleGraph V) (v : V) :
    hopBall G 1 v = insert v (G.neighborSet v) := by
  ext u
  simp only [mem_hopBall_iff, Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq,
    Set.mem_insert_iff, SimpleGraph.mem_neighborSet, SimpleGraph.adj_comm, or_comm]

/-- Hop balls are monotone in the radius. -/
theorem hopBall_mono {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) {v : V} :
    hopBall G h₁ v ⊆ hopBall G h₂ v := fun _ hu ↦
  mem_hopBall_iff.mpr (le_trans (mem_hopBall_iff.mp hu) (Nat.cast_le.mpr hle))

/-- Inductive expansion of hop balls: the `(h + 1)`-hop ball is the union of the `h`-hop ball
with the neighbor sets of all its vertices. -/
theorem hopBall_succ (G : SimpleGraph V) (h : ℕ) (v : V) :
    hopBall G (h + 1) v = hopBall G h v ∪ ⋃ u ∈ hopBall G h v, G.neighborSet u := by
  ext w
  constructor
  · intro hw
    have hne : G.edist w v ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top (h + 1)) hw
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    have hlen : p.length ≤ h + 1 := Nat.cast_le.mp (hp.trans_le hw)
    cases p with
    | nil =>
      exact Or.inl (mem_hopBall_self G h v)
    | @cons _ u _ hadj q =>
      have hq : q.length ≤ h := Nat.le_of_succ_le_succ hlen
      have hu : u ∈ hopBall G h v :=
        le_trans q.edist_le (Nat.cast_le.mpr hq)
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨u, hu, (G.mem_neighborSet u w).mpr hadj.symm⟩)
  · rintro (hw | hw)
    · exact hopBall_mono (Nat.le_succ h) hw
    · obtain ⟨u, hu, hwu⟩ := Set.mem_iUnion₂.mp hw
      have hadj : G.Adj w u := ((G.mem_neighborSet u w).mp hwu).symm
      have h1 : G.edist w u = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
      have htri : G.edist w v ≤ G.edist w u + G.edist u v := SimpleGraph.edist_triangle
      rw [mem_hopBall_iff] at hu ⊢
      calc G.edist w v
          ≤ G.edist w u + G.edist u v := htri
        _ = 1 + G.edist u v := by rw [h1]
        _ ≤ 1 + (h : ℕ∞) := add_le_add le_rfl hu
        _ = ((h + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]

/-- A graph isomorphism maps `h`-hop balls onto `h`-hop balls around the image vertex. -/
theorem iso_image_hopBall (φ : G₁ ≃g G₂) (h : ℕ) (v : V₁) :
    φ '' hopBall G₁ h v = hopBall G₂ h (φ v) := by
  ext w
  simp only [Set.mem_image, mem_hopBall_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rwa [φ.edist_eq]
  · intro hw
    refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
    have heq : G₁.edist (φ.symm w) v = G₂.edist (φ (φ.symm w)) (φ v) :=
      (φ.edist_eq (φ.symm w) v).symm
    rwa [heq, φ.apply_symm_apply]

/-- Restriction of a graph isomorphism `φ : G₁ ≃g G₂` to an isomorphism between the induced
subgraphs on the `h`-hop balls around `v` and `φ v`. -/
def isoInduceHopBall (φ : G₁ ≃g G₂) (h : ℕ) (v : V₁) :
    G₁.induce (hopBall G₁ h v) ≃g G₂.induce (hopBall G₂ h (φ v)) where
  toFun u := ⟨φ u.1, by
    rw [mem_hopBall_iff, φ.edist_eq]
    exact mem_hopBall_iff.mp u.2⟩
  invFun w := ⟨φ.symm w.1, by
    rw [mem_hopBall_iff, ← φ.edist_eq, φ.apply_symm_apply]
    exact mem_hopBall_iff.mp w.2⟩
  left_inv u := Subtype.ext (φ.symm_apply_apply u.1)
  right_inv w := Subtype.ext (φ.apply_symm_apply w.1)
  map_rel_iff' := fun {_ _} ↦ φ.map_rel_iff

/-- Underlying vertex action of `isoInduceHopBall`. -/
@[simp]
theorem isoInduceHopBall_apply (φ : G₁ ≃g G₂) (h : ℕ) (v : V₁) (u : hopBall G₁ h v) :
    (isoInduceHopBall φ h v u : V₂) = φ u.1 := by
  rfl

/-- Underlying vertex action of the inverse of `isoInduceHopBall`. -/
@[simp]
theorem isoInduceHopBall_symm_apply (φ : G₁ ≃g G₂) (h : ℕ) (v : V₁)
    (w : hopBall G₂ h (φ v)) :
    ((isoInduceHopBall φ h v).symm w : V₁) = φ.symm w.1 := by
  rfl

/-- `isoInduceHopBall` preserves the distinguished root vertex of the hop ball. -/
@[simp]
theorem isoInduceHopBall_root (φ : G₁ ≃g G₂) (h : ℕ) (v : V₁) :
    isoInduceHopBall φ h v ⟨v, mem_hopBall_self G₁ h v⟩ =
      ⟨φ v, mem_hopBall_self G₂ h (φ v)⟩ := by
  apply Subtype.ext
  rfl

/-- In any locally finite graph, every `h`-hop ball is finite. -/
theorem finite_hopBall_of_locallyFinite (hloc : ∀ u : V, (G.neighborSet u).Finite)
    (h : ℕ) (v : V) : (hopBall G h v).Finite := by
  induction h with
  | zero =>
    rw [hopBall_zero]
    exact Set.finite_singleton v
  | succ h ih =>
    rw [hopBall_succ]
    exact ih.union (ih.biUnion fun u _ ↦ hloc u)

end HopBalls

/-! ### Unit-Cell Diameter -/

section UnitCellDiameter

variable {d : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
variable {V Y : Set (EuclideanSpace ℝ (Fin d))} {G : SimpleGraph V}

/-- The graph-distance diameter of the unit cell `unitCell V Y` inside `G`, defined as the
supremum of pairwise distances `G.dist u v` for `u, v ∈ unitCell V Y`. -/
noncomputable def unitCellDiameter (G : SimpleGraph V)
    (Y : Set (EuclideanSpace ℝ (Fin d))) : ℕ :=
  sSup { n : ℕ | ∃ u ∈ unitCell V Y, ∃ v ∈ unitCell V Y, n = G.dist u v }

/-- Defining equation for `unitCellDiameter`. -/
theorem unitCellDiameter_def (G : SimpleGraph V) (Y : Set (EuclideanSpace ℝ (Fin d))) :
    unitCellDiameter G Y =
      sSup { n : ℕ | ∃ u ∈ unitCell V Y, ∃ v ∈ unitCell V Y, n = G.dist u v } := by
  rfl

private theorem finite_unitCell_distSet (hG : IsSpaceGraph Λ G)
    (hY : IsFundamentalDomain Λ Y) :
    { n : ℕ | ∃ u ∈ unitCell V Y, ∃ v ∈ unitCell V Y, n = G.dist u v }.Finite := by
  have hprod : (unitCell V Y ×ˢ unitCell V Y).Finite :=
    (hG.finite_unitCell hY).prod (hG.finite_unitCell hY)
  refine (hprod.image fun p : V × V ↦ G.dist p.1 p.2).subset ?_
  rintro n ⟨u, hu, v, hv, rfl⟩
  exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩

/-- Every pair of vertices in the unit cell has graph distance at most `unitCellDiameter`. -/
theorem dist_le_unitCellDiameter (hG : IsSpaceGraph Λ G) (hY : IsFundamentalDomain Λ Y)
    {u v : V} (hu : u ∈ unitCell V Y) (hv : v ∈ unitCell V Y) :
    G.dist u v ≤ unitCellDiameter G Y := by
  rw [unitCellDiameter_def]
  exact le_csSup (finite_unitCell_distSet hG hY).bddAbove ⟨u, hu, v, hv, rfl⟩

/-- When the unit cell is nonempty, `unitCellDiameter` is attained by some pair of unit-cell
vertices. -/
theorem exists_dist_eq_unitCellDiameter (hG : IsSpaceGraph Λ G)
    (hY : IsFundamentalDomain Λ Y) (hne : (unitCell V Y).Nonempty) :
    ∃ u ∈ unitCell V Y, ∃ v ∈ unitCell V Y, G.dist u v = unitCellDiameter G Y := by
  obtain ⟨u₀, hu₀⟩ := hne
  have hSfin := finite_unitCell_distSet hG hY
  have hSne : { n : ℕ | ∃ u ∈ unitCell V Y, ∃ v ∈ unitCell V Y, n = G.dist u v }.Nonempty :=
    ⟨G.dist u₀ u₀, u₀, hu₀, u₀, hu₀, rfl⟩
  have hmem : unitCellDiameter G Y ∈
      { n : ℕ | ∃ u ∈ unitCell V Y, ∃ v ∈ unitCell V Y, n = G.dist u v } := by
    rw [unitCellDiameter_def]
    exact Nat.sSup_mem hSne hSfin.bddAbove
  obtain ⟨u, hu, v, hv, hEq⟩ := hmem
  exact ⟨u, hu, v, hv, hEq.symm⟩

/-- Upper-bound characterization of `unitCellDiameter`. -/
theorem unitCellDiameter_le_iff (hG : IsSpaceGraph Λ G) (hY : IsFundamentalDomain Λ Y)
    (k : ℕ) :
    unitCellDiameter G Y ≤ k ↔
      ∀ u ∈ unitCell V Y, ∀ v ∈ unitCell V Y, G.dist u v ≤ k := by
  constructor
  · intro hk u hu v hv
    exact (dist_le_unitCellDiameter hG hY hu hv).trans hk
  · intro h
    by_cases hne : (unitCell V Y).Nonempty
    · obtain ⟨u, hu, v, hv, hEq⟩ := exists_dist_eq_unitCellDiameter hG hY hne
      rw [← hEq]
      exact h u hu v hv
    · have hempty : { n : ℕ | ∃ u ∈ unitCell V Y, ∃ v ∈ unitCell V Y, n = G.dist u v } = ∅ := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro u hu
        exact (hne ⟨u, hu⟩).elim
      rw [unitCellDiameter_def, hempty, csSup_empty]
      exact Nat.zero_le k

end UnitCellDiameter

/-! ### Edge-Span and Extended Unit Cell -/

section EdgeSpan

variable {d : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
variable {V Y : Set (EuclideanSpace ℝ (Fin d))} {G : SimpleGraph V}

/-- The edge-span of a space graph `G` with respect to a fundamental domain `Y`: the set of
lattice displacements `lam : Λ` connecting some vertex of `unitCell V Y` to the `lam`-translate
of another vertex of `unitCell V Y`. -/
def edgeSpan (hG : IsSpaceGraph Λ G) (Y : Set (EuclideanSpace ℝ (Fin d))) : Set Λ :=
  { lam : Λ | ∃ u ∈ unitCell V Y, ∃ w ∈ unitCell V Y, G.Adj u (hG.translateVertex lam w) }

/-- Defining equation for `edgeSpan`. -/
theorem edgeSpan_def (hG : IsSpaceGraph Λ G) (Y : Set (EuclideanSpace ℝ (Fin d))) :
    edgeSpan hG Y =
      { lam : Λ |
        ∃ u ∈ unitCell V Y, ∃ w ∈ unitCell V Y, G.Adj u (hG.translateVertex lam w) } := by
  rfl

/-- Membership characterization for `edgeSpan`. -/
@[simp]
theorem mem_edgeSpan_iff {hG : IsSpaceGraph Λ G} {lam : Λ} :
    lam ∈ edgeSpan hG Y ↔
      ∃ u ∈ unitCell V Y, ∃ w ∈ unitCell V Y, G.Adj u (hG.translateVertex lam w) :=
  Iff.rfl

/-- The edge-span is closed under negation of lattice displacements. -/
theorem edgeSpan_neg_mem {hG : IsSpaceGraph Λ G} {lam : Λ} (hlam : lam ∈ edgeSpan hG Y) :
    -lam ∈ edgeSpan hG Y := by
  obtain ⟨u, hu, w, hw, hadj⟩ := mem_edgeSpan_iff.mp hlam
  have hadj' : G.Adj (hG.translateVertex (-lam) u)
      (hG.translateVertex (-lam) (hG.translateVertex lam w)) :=
    (hG.adj_translateVertex_iff (-lam) u (hG.translateVertex lam w)).mpr hadj
  rw [hG.translateVertex_neg_add] at hadj'
  exact mem_edgeSpan_iff.mpr ⟨w, hw, u, hu, hadj'.symm⟩

/-- Membership in `edgeSpan` is invariant under negation. -/
theorem edgeSpan_neg_iff {hG : IsSpaceGraph Λ G} {lam : Λ} :
    -lam ∈ edgeSpan hG Y ↔ lam ∈ edgeSpan hG Y :=
  ⟨fun h ↦ by simpa only [neg_neg] using edgeSpan_neg_mem h, edgeSpan_neg_mem⟩

/-- The extended unit cell `S` of a space graph with respect to a fundamental domain `Y`,
consisting of the unit cell together with all translates of the unit cell by displacements in
`edgeSpan hG Y`. -/
def extendedUnitCell (hG : IsSpaceGraph Λ G) (Y : Set (EuclideanSpace ℝ (Fin d))) : Set V :=
  unitCell V Y ∪ ⋃ lam ∈ edgeSpan hG Y, (fun w ↦ hG.translateVertex lam w) '' unitCell V Y

/-- Defining equation for `extendedUnitCell`. -/
theorem extendedUnitCell_def (hG : IsSpaceGraph Λ G) (Y : Set (EuclideanSpace ℝ (Fin d))) :
    extendedUnitCell hG Y =
      unitCell V Y ∪
        ⋃ lam ∈ edgeSpan hG Y, (fun w ↦ hG.translateVertex lam w) '' unitCell V Y := by
  rfl

/-- Membership characterization for `extendedUnitCell`. -/
@[simp]
theorem mem_extendedUnitCell_iff {hG : IsSpaceGraph Λ G} {x : V} :
    x ∈ extendedUnitCell hG Y ↔
      x ∈ unitCell V Y ∨
        ∃ lam ∈ edgeSpan hG Y, ∃ w ∈ unitCell V Y, hG.translateVertex lam w = x := by
  simp only [extendedUnitCell_def, Set.mem_union, Set.mem_iUnion₂, Set.mem_image, exists_prop]

/-- The unit cell is contained in the extended unit cell. -/
theorem unitCell_subset_extendedUnitCell (hG : IsSpaceGraph Λ G)
    (Y : Set (EuclideanSpace ℝ (Fin d))) :
    unitCell V Y ⊆ extendedUnitCell hG Y :=
  Set.subset_union_left

/-- For every displacement in the edge-span, the corresponding translate of the unit cell is
contained in the extended unit cell. -/
theorem translate_unitCell_subset_extendedUnitCell {hG : IsSpaceGraph Λ G} {lam : Λ}
    (hlam : lam ∈ edgeSpan hG Y) :
    (fun w ↦ hG.translateVertex lam w) '' unitCell V Y ⊆ extendedUnitCell hG Y := by
  rintro _ ⟨w, hw, rfl⟩
  exact mem_extendedUnitCell_iff.mpr (Or.inr ⟨lam, hlam, w, hw, rfl⟩)

/-- Every neighbor of a vertex in the unit cell belongs to the extended unit cell. -/
theorem neighborSet_subset_extendedUnitCell (hG : IsSpaceGraph Λ G)
    (hY : IsFundamentalDomain Λ Y) {u : V} (hu : u ∈ unitCell V Y) :
    G.neighborSet u ⊆ extendedUnitCell hG Y := by
  intro x hx
  obtain ⟨⟨⟨w, hw⟩, lam⟩, hxw, _⟩ := hG.existsUnique_unitCell_translate hY x
  have hadj : G.Adj u (hG.translateVertex lam w) := by
    rw [← hxw]
    exact (G.mem_neighborSet u x).mp hx
  have hlam : lam ∈ edgeSpan hG Y := mem_edgeSpan_iff.mpr ⟨u, hu, w, hw, hadj⟩
  exact mem_extendedUnitCell_iff.mpr (Or.inr ⟨lam, hlam, w, hw, hxw.symm⟩)

/-- If the edge-span is finite, then the extended unit cell is finite. -/
theorem finite_extendedUnitCell (hG : IsSpaceGraph Λ G)
    (hfin : (edgeSpan hG Y).Finite) (hY : IsFundamentalDomain Λ Y) :
    (extendedUnitCell hG Y).Finite := by
  have hVfin : (unitCell V Y).Finite := hG.finite_unitCell hY
  rw [extendedUnitCell_def]
  exact hVfin.union (hfin.biUnion fun _ _ ↦ hVfin.image _)

/-- A space graph with finite edge-span is locally finite. -/
theorem locallyFinite_of_finite_edgeSpan (hG : IsSpaceGraph Λ G)
    (hfin : (edgeSpan hG Y).Finite) (hY : IsFundamentalDomain Λ Y) (v : V) :
    (G.neighborSet v).Finite := by
  obtain ⟨⟨⟨u, hu⟩, lam⟩, hv, _⟩ := hG.existsUnique_unitCell_translate hY v
  have hSfin : ((fun w ↦ hG.translateVertex lam w) '' extendedUnitCell hG Y).Finite :=
    (finite_extendedUnitCell hG hfin hY).image _
  refine hSfin.subset ?_
  intro x hx
  have hadj : G.Adj (hG.translateVertex lam u) x := by
    rw [← hv]
    exact (G.mem_neighborSet v x).mp hx
  have hadj' : G.Adj u (hG.translateVertex (-lam) x) := by
    have h := (hG.adj_translateVertex_iff (-lam) (hG.translateVertex lam u) x).mpr hadj
    rwa [hG.translateVertex_neg_add] at h
  have hmem : hG.translateVertex (-lam) x ∈ extendedUnitCell hG Y :=
    neighborSet_subset_extendedUnitCell hG hY hu ((G.mem_neighborSet u _).mpr hadj')
  exact ⟨hG.translateVertex (-lam) x, hmem, hG.translateVertex_add_neg lam x⟩

/-- In a space graph with finite edge-span, every `h`-hop ball is finite. -/
theorem finite_hopBall_of_finite_edgeSpan (hG : IsSpaceGraph Λ G)
    (hfin : (edgeSpan hG Y).Finite) (hY : IsFundamentalDomain Λ Y) (h : ℕ) (v : V) :
    (hopBall G h v).Finite :=
  finite_hopBall_of_locallyFinite (locallyFinite_of_finite_edgeSpan hG hfin hY) h v

/-- Lattice translations preserve extended graph distances. -/
@[simp]
theorem edist_translateVertex (hG : IsSpaceGraph Λ G) (lam : Λ) (u v : V) :
    G.edist (hG.translateVertex lam u) (hG.translateVertex lam v) = G.edist u v := by
  simpa only [IsSpaceGraph.translationAut_apply] using (hG.translationAut lam).edist_eq u v

/-- Lattice translations preserve graph distances. -/
@[simp]
theorem dist_translateVertex (hG : IsSpaceGraph Λ G) (lam : Λ) (u v : V) :
    G.dist (hG.translateVertex lam u) (hG.translateVertex lam v) = G.dist u v := by
  simpa only [IsSpaceGraph.translationAut_apply] using (hG.translationAut lam).dist_eq u v

/-- A translation automorphism maps `hopBall G h v` onto `hopBall G h (translateVertex lam v)`. -/
theorem translationAut_image_hopBall (hG : IsSpaceGraph Λ G) (lam : Λ) (h : ℕ) (v : V) :
    (hG.translationAut lam) '' hopBall G h v = hopBall G h (hG.translateVertex lam v) := by
  simpa only [IsSpaceGraph.translationAut_apply] using
    iso_image_hopBall (hG.translationAut lam) h v

/-- Vertex translation by `lam` maps `hopBall G h v` onto
`hopBall G h (translateVertex lam v)`. -/
theorem translateVertex_image_hopBall (hG : IsSpaceGraph Λ G) (lam : Λ) (h : ℕ) (v : V) :
    (fun w ↦ hG.translateVertex lam w) '' hopBall G h v =
      hopBall G h (hG.translateVertex lam v) := by
  have hfun : (fun w ↦ hG.translateVertex lam w) = (hG.translationAut lam : V → V) :=
    funext fun w ↦ (hG.translationAut_apply lam w).symm
  rw [hfun]
  exact translationAut_image_hopBall hG lam h v

/-- Lattice translation by `lam` restricts to a rooted graph isomorphism from the induced
subgraph on `hopBall G h v` to the induced subgraph on `hopBall G h (translateVertex lam v)`. -/
def translateInduceHopBall (hG : IsSpaceGraph Λ G) (lam : Λ) (h : ℕ) (v : V) :
    G.induce (hopBall G h v) ≃g G.induce (hopBall G h (hG.translateVertex lam v)) where
  toFun u := ⟨hG.translateVertex lam u.1, by
    rw [mem_hopBall_iff, edist_translateVertex]
    exact mem_hopBall_iff.mp u.2⟩
  invFun w := ⟨hG.translateVertex (-lam) w.1, by
    rw [mem_hopBall_iff, ← edist_translateVertex hG lam, hG.translateVertex_add_neg]
    exact mem_hopBall_iff.mp w.2⟩
  left_inv u := Subtype.ext (hG.translateVertex_neg_add lam u.1)
  right_inv w := Subtype.ext (hG.translateVertex_add_neg lam w.1)
  map_rel_iff' := fun {u₁ u₂} ↦ hG.adj_translateVertex_iff lam u₁.1 u₂.1

/-- Underlying vertex action of `translateInduceHopBall`. -/
@[simp]
theorem translateInduceHopBall_apply (hG : IsSpaceGraph Λ G) (lam : Λ) (h : ℕ) (v : V)
    (u : hopBall G h v) :
    (translateInduceHopBall hG lam h v u : V) = hG.translateVertex lam u.1 := by
  rfl

/-- Underlying vertex action of the inverse of `translateInduceHopBall`. -/
@[simp]
theorem translateInduceHopBall_symm_apply (hG : IsSpaceGraph Λ G) (lam : Λ) (h : ℕ) (v : V)
    (w : hopBall G h (hG.translateVertex lam v)) :
    ((translateInduceHopBall hG lam h v).symm w : V) = hG.translateVertex (-lam) w.1 := by
  rfl

/-- `translateInduceHopBall` maps the root `v` to its lattice translate
`hG.translateVertex lam v`. -/
@[simp]
theorem translateInduceHopBall_root (hG : IsSpaceGraph Λ G) (lam : Λ) (h : ℕ) (v : V) :
    translateInduceHopBall hG lam h v ⟨v, mem_hopBall_self G h v⟩ =
      ⟨hG.translateVertex lam v, mem_hopBall_self G h (hG.translateVertex lam v)⟩ := by
  apply Subtype.ext
  rfl

end EdgeSpan

/-! ### Uniform Hop-Radius Containment of Translated Motifs -/

section UnitCellTranslation

variable {d : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
variable {V Y : Set (EuclideanSpace ℝ (Fin d))} {G : SimpleGraph V}

/-- For a connected space graph with finite edge-span, there is a uniform hop radius `h₀`
such that every `h`-hop ball with `h ≥ h₀` contains a lattice translate of the extended unit
cell `extendedUnitCell hG Y`. -/
theorem exists_hop_bound_extendedUnitCell (hG : IsSpaceGraph Λ G)
    (hY : IsFundamentalDomain Λ Y) (hconn : G.Connected)
    (hfin : (edgeSpan hG Y).Finite) :
    ∃ h₀ : ℕ, ∀ v : V, ∀ h ≥ h₀, ∃ lam : Λ,
      (fun w ↦ hG.translateVertex lam w) '' extendedUnitCell hG Y ⊆ hopBall G h v := by
  obtain ⟨v₀, hv₀⟩ := hG.nonempty_unitCell_of_nonempty hY hconn.nonempty
  have hSfin : (extendedUnitCell hG Y).Finite := finite_extendedUnitCell hG hfin hY
  let distImg : Set ℕ := (fun x ↦ G.dist v₀ x) '' extendedUnitCell hG Y
  have hbdd : BddAbove distImg := (hSfin.image _).bddAbove
  let r₀ : ℕ := sSup distImg
  refine ⟨r₀ + unitCellDiameter G Y, fun v h hh ↦ ?_⟩
  obtain ⟨⟨⟨u, hu⟩, mu⟩, hv, _⟩ := hG.existsUnique_unitCell_translate hY v
  refine ⟨mu, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  rw [mem_hopBall_iff_dist_le hconn]
  have hx_le : G.dist v₀ x ≤ r₀ := le_csSup hbdd ⟨x, hx, rfl⟩
  have hvu_le : G.dist v₀ u ≤ unitCellDiameter G Y :=
    dist_le_unitCellDiameter hG hY hv₀ hu
  calc G.dist (hG.translateVertex mu x) v
      ≤ G.dist (hG.translateVertex mu x) (hG.translateVertex mu v₀) +
          G.dist (hG.translateVertex mu v₀) v := hconn.dist_triangle
    _ = G.dist (hG.translateVertex mu x) (hG.translateVertex mu v₀) +
          G.dist (hG.translateVertex mu v₀) (hG.translateVertex mu u) := by rw [hv]
    _ = G.dist x v₀ + G.dist v₀ u := by rw [dist_translateVertex, dist_translateVertex]
    _ = G.dist v₀ x + G.dist v₀ u := by rw [SimpleGraph.dist_comm]
    _ ≤ r₀ + unitCellDiameter G Y := Nat.add_le_add hx_le hvu_le
    _ ≤ h := hh

/-- For any connected space graph and any radius `h ≥ unitCellDiameter G Y`, every `h`-hop ball
contains a lattice translate of the unit cell `unitCell V Y`. -/
theorem exists_translate_unitCell_subset_hopBall (hG : IsSpaceGraph Λ G)
    (hY : IsFundamentalDomain Λ Y) (hconn : G.Connected)
    (v : V) {h : ℕ} (hh : unitCellDiameter G Y ≤ h) :
    ∃ lam : Λ, (fun w ↦ hG.translateVertex lam w) '' unitCell V Y ⊆ hopBall G h v := by
  obtain ⟨⟨⟨u, hu⟩, mu⟩, hv, _⟩ := hG.existsUnique_unitCell_translate hY v
  refine ⟨mu, ?_⟩
  rintro y ⟨w, hw, rfl⟩
  rw [mem_hopBall_iff_dist_le hconn, hv, dist_translateVertex]
  exact (dist_le_unitCellDiameter hG hY hw hu).trans hh

/-- For a connected space graph and fixed fundamental domain `Y`, there exists a uniform hop
radius `h₀` such that every `h`-hop ball with `h ≥ h₀` contains a lattice translate of the
unit cell `unitCell V Y`. -/
theorem exists_hop_bound_unitCell (hG : IsSpaceGraph Λ G)
    (hY : IsFundamentalDomain Λ Y) (hconn : G.Connected) :
    ∃ h₀ : ℕ, ∀ v : V, ∀ h ≥ h₀, ∃ lam : Λ,
      (fun w ↦ hG.translateVertex lam w) '' unitCell V Y ⊆ hopBall G h v :=
  ⟨unitCellDiameter G Y, fun v _ hh ↦
    exists_translate_unitCell_subset_hopBall hG hY hconn v hh⟩

/-- Motif-edge capture: in a connected space graph with finite edge-span, there is a uniform
hop radius `h₀` such that every `h`-hop ball with `h ≥ h₀` contains a translate of the unit
cell together with every neighbor in `G` of every vertex in that translated unit cell (capturing
both internal unit-cell edges and inter-cell edges). -/
theorem exists_hop_bound_unitCell_and_neighbors (hG : IsSpaceGraph Λ G)
    (hY : IsFundamentalDomain Λ Y) (hconn : G.Connected)
    (hfin : (edgeSpan hG Y).Finite) :
    ∃ h₀ : ℕ, ∀ v : V, ∀ h ≥ h₀, ∃ lam : Λ,
      ∀ u ∈ unitCell V Y,
        hG.translateVertex lam u ∈ hopBall G h v ∧
          G.neighborSet (hG.translateVertex lam u) ⊆ hopBall G h v := by
  obtain ⟨h₀, hh₀⟩ := exists_hop_bound_extendedUnitCell hG hY hconn hfin
  refine ⟨h₀, fun v h hh ↦ ?_⟩
  obtain ⟨lam, hsub⟩ := hh₀ v h hh
  refine ⟨lam, fun u hu ↦ ⟨?_, ?_⟩⟩
  · exact hsub ⟨u, unitCell_subset_extendedUnitCell hG Y hu, rfl⟩
  · intro x hx
    have hadj : G.Adj (hG.translateVertex lam u) x := (G.mem_neighborSet _ x).mp hx
    have hadj' : G.Adj u (hG.translateVertex (-lam) x) := by
      have h' := (hG.adj_translateVertex_iff (-lam) (hG.translateVertex lam u) x).mpr hadj
      rwa [hG.translateVertex_neg_add] at h'
    have hmem : hG.translateVertex (-lam) x ∈ extendedUnitCell hG Y :=
      neighborSet_subset_extendedUnitCell hG hY hu ((G.mem_neighborSet u _).mpr hadj')
    exact hsub ⟨hG.translateVertex (-lam) x, hmem, hG.translateVertex_add_neg lam x⟩

end UnitCellTranslation

/-! ### 1D Space Graph with Infinite Edge-Span -/

section InfiniteEdgeSpanExample

/-- The standard basis of `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def stdBasis1 : Module.Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis

/-- Defining equation for `stdBasis1`. -/
theorem stdBasis1_def :
    stdBasis1 = (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis := by
  rfl

/-- Coordinate evaluation of the unique standard basis vector in `ℝ¹`. -/
@[simp]
theorem stdBasis1_apply_zero : stdBasis1 0 0 = 1 := by
  rw [stdBasis1_def]
  simp [EuclideanSpace.basisFun_apply]

/-- The 1D integer lattice `ℤ · e₀ ⊂ ℝ¹`. -/
noncomputable def intLattice1D : Submodule ℤ (EuclideanSpace ℝ (Fin 1)) :=
  Submodule.span ℤ (Set.range stdBasis1)

/-- Defining equation for `intLattice1D`. -/
theorem intLattice1D_def :
    intLattice1D = Submodule.span ℤ (Set.range stdBasis1) := by
  rfl

/-- The half-open unit interval `[0, 1)` realized as `ZSpan.fundamentalDomain stdBasis1`. -/
noncomputable def intDomain1D : Set (EuclideanSpace ℝ (Fin 1)) :=
  ZSpan.fundamentalDomain stdBasis1

/-- Defining equation for `intDomain1D`. -/
theorem intDomain1D_def :
    intDomain1D = ZSpan.fundamentalDomain stdBasis1 := by
  rfl

/-- Coordinate characterization of `intDomain1D` as `{ x ∈ ℝ¹ | 0 ≤ x 0 ∧ x 0 < 1 }`. -/
theorem mem_intDomain1D_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ intDomain1D ↔ 0 ≤ x 0 ∧ x 0 < 1 := by
  rw [intDomain1D_def, ZSpan.mem_fundamentalDomain]
  constructor
  · intro hx
    have h0 := hx 0
    simp only [Set.mem_Ico, stdBasis1_def, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr] at h0
    exact h0
  · intro hx i
    fin_cases i
    simp only [Set.mem_Ico, stdBasis1_def, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    exact hx

/-- `intLattice1D` is a full-rank lattice in `ℝ¹`. -/
theorem isFullLattice_intLattice1D : IsFullLattice intLattice1D :=
  isFullLattice_zspan stdBasis1

/-- `intDomain1D` is a fundamental domain for `intLattice1D`. -/
theorem isFundamentalDomain_intDomain1D :
    IsFundamentalDomain intLattice1D intDomain1D :=
  isFundamentalDomain_zspan stdBasis1

/-- The complete simple graph on the 1D integer lattice `intLattice1D`, where every lattice
vertex `v` is adjacent to every distinct lattice translate `v + k · e₀` (`k ∈ ℤ \ {0}`). -/
abbrev completeInt1D : SimpleGraph (intLattice1D : Set (EuclideanSpace ℝ (Fin 1))) :=
  ⊤

/-- The complete graph on the 1D integer lattice is a `intLattice1D`-space graph. -/
theorem isSpaceGraph_completeInt1D : IsSpaceGraph intLattice1D completeInt1D where
  isLattice := isFullLattice_intLattice1D
  discrete := isFullLattice_intLattice1D.discreteTopology
  vertex_trans := fun lam hlam ↦ by
    ext x
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact intLattice1D.add_mem hy hlam
    · intro hx
      exact ⟨x - lam, intLattice1D.sub_mem hx hlam, sub_add_cancel x lam⟩
  edge_trans := fun u v lam _ hu hv ↦ by
    simp only [SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq, add_left_inj]
    exact not_congr Subtype.ext_iff
  finite_quotient := by
    have : Subsingleton (Quotient (orbitSetoid intLattice1D
        (intLattice1D : Set (EuclideanSpace ℝ (Fin 1))))) := by
      refine ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun u v ↦ ?_⟩
      rw [quotient_mk_orbitSetoid_eq_iff]
      exact ⟨(v : EuclideanSpace ℝ (Fin 1)) - (u : EuclideanSpace ℝ (Fin 1)),
        intLattice1D.sub_mem v.2 u.2, by abel⟩
    infer_instance

/-- The complete graph on the 1D integer lattice is connected. -/
theorem connected_completeInt1D : completeInt1D.Connected where
  preconnected u v := by
    by_cases huv : u = v
    · rw [huv]
    · exact SimpleGraph.Adj.reachable huv
  nonempty := ⟨⟨0, intLattice1D.zero_mem⟩⟩

/-- The unit cell of `completeInt1D` with respect to `intDomain1D` is the singleton `{0}`. -/
theorem unitCell_completeInt1D :
    unitCell (intLattice1D : Set (EuclideanSpace ℝ (Fin 1))) intDomain1D =
      {⟨0, intLattice1D.zero_mem⟩} := by
  have h0dom : (0 : EuclideanSpace ℝ (Fin 1)) ∈ intDomain1D :=
    (mem_intDomain1D_iff 0).mpr ⟨le_rfl, zero_lt_one⟩
  ext v
  simp only [mem_unitCell_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    have hsub : (v : EuclideanSpace ℝ (Fin 1)) - 0 ∈ intLattice1D := by
      simpa only [sub_zero] using SetLike.mem_coe.mp v.2
    exact Subtype.ext (isFundamentalDomain_intDomain1D.eq_of_sub_mem hv h0dom hsub)
  · rintro rfl
    exact h0dom

/-- The edge-span of `completeInt1D` consists of all nonzero lattice vectors in
`intLattice1D`. -/
theorem edgeSpan_completeInt1D :
    edgeSpan isSpaceGraph_completeInt1D intDomain1D = { lam : intLattice1D | lam ≠ 0 } := by
  ext lam
  simp only [mem_edgeSpan_iff, unitCell_completeInt1D, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, SimpleGraph.top_adj, ne_eq]
  constructor
  · rintro ⟨u, rfl, w, rfl, hne⟩ hzero
    apply hne
    apply Subtype.ext
    rw [isSpaceGraph_completeInt1D.coe_translateVertex, hzero]
    simp
  · intro hne
    refine ⟨⟨0, intLattice1D.zero_mem⟩, rfl, ⟨0, intLattice1D.zero_mem⟩, rfl, ?_⟩
    intro heq
    apply hne
    apply Subtype.ext
    have hval := congrArg Subtype.val heq
    rw [isSpaceGraph_completeInt1D.coe_translateVertex] at hval
    simpa only [zero_add, Submodule.coe_zero] using hval.symm

/-- The complete graph on the 1D integer lattice has an infinite edge-span, witnessing that
finite edge-span is an independent hypothesis beyond being a connected space graph. -/
theorem not_finite_edgeSpan_completeInt1D :
    ¬ (edgeSpan isSpaceGraph_completeInt1D intDomain1D).Finite := by
  rw [edgeSpan_completeInt1D]
  have hmem : ∀ n : ℕ, ((n + 1 : ℕ) : ℤ) • stdBasis1 0 ∈ intLattice1D := fun n ↦
    intLattice1D.smul_mem ((n + 1 : ℕ) : ℤ)
      (by rw [intLattice1D_def]; exact Submodule.subset_span (Set.mem_range_self 0))
  let f : ℕ → intLattice1D := fun n ↦ ⟨((n + 1 : ℕ) : ℤ) • stdBasis1 0, hmem n⟩
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have hcoord := congrArg (fun x : intLattice1D ↦ (x : EuclideanSpace ℝ (Fin 1)) 0) hmn
    simp only [f, PiLp.smul_apply, zsmul_eq_mul, Int.cast_natCast, stdBasis1_apply_zero,
      mul_one] at hcoord
    exact Nat.succ_injective (Nat.cast_injective hcoord)
  have hf_mem : ∀ n : ℕ, f n ∈ { lam : intLattice1D | lam ≠ 0 } := by
    intro n hzero
    have hcoord := congrArg (fun x : intLattice1D ↦ (x : EuclideanSpace ℝ (Fin 1)) 0) hzero
    simp only [f, PiLp.smul_apply, zsmul_eq_mul, Int.cast_natCast, stdBasis1_apply_zero,
      mul_one, Submodule.coe_zero, PiLp.zero_apply] at hcoord
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) hcoord
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

end InfiniteEdgeSpanExample

end Papers.arxiv_2609_14209
