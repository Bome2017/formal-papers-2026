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

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Crystal Graphs and Space-Graph Equivalence

This module formalizes the crystal-graph foundations for periodic graphs embedded in
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms:

- full-rank lattices `IsFullLattice` and equivalence with Mathlib's `IsZLattice`,
- periodic sets `IsPeriodicSet` invariant under lattice translations,
- vertex translation orbits `vertexOrbit` and the orbit equivalence relation `orbitSetoid`,
- lattice-periodic space graphs `IsSpaceGraph` and their translation automorphisms
  `IsSpaceGraph.translationAut`,
- fundamental domains `IsFundamentalDomain`, including `ZSpan.fundamentalDomain`,
- unit cells `unitCell` and induced motifs `motif`, with finiteness via the orbit quotient,
- space-graph equivalences `SpaceGraphEquiv`, the unique `ℝ`-linear extension
  `latticeIsoLinearEquiv` of a lattice isomorphism, and unit-cell generation of the image.
-/

public section

namespace Papers.arxiv_2609_14209

open scoped BigOperators

/-! ### Full-Rank Lattices -/

section Lattices

variable {d : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}

/-- A full-rank lattice in `ℝ^d` is the `ℤ`-span of an `ℝ`-basis of
`EuclideanSpace ℝ (Fin d)`. -/
def IsFullLattice {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
    Λ = Submodule.span ℤ (Set.range b)

/-- Defining characterization of `IsFullLattice`. -/
theorem isFullLattice_iff :
    IsFullLattice Λ ↔
      ∃ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
        Λ = Submodule.span ℤ (Set.range b) :=
  Iff.rfl

/-- A `ℤ`-submodule of `ℝ^d` is a full-rank lattice if and only if it is the `ℤ`-span of `d`
`ℝ`-linearly independent vectors. -/
theorem isFullLattice_iff_exists_linearIndependent :
    IsFullLattice Λ ↔
      ∃ a : Fin d → EuclideanSpace ℝ (Fin d),
        LinearIndependent ℝ a ∧ Λ = Submodule.span ℤ (Set.range a) := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, b.linearIndependent, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    by_cases hd : d = 0
    · subst hd
      refine ⟨Module.Basis.empty (EuclideanSpace ℝ (Fin 0)), ?_⟩
      simp [Set.range_eq_empty]
    · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      let b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
        basisOfLinearIndependentOfCardEqFinrank ha (by simp)
      refine ⟨b, ?_⟩
      have hrange : Set.range b = Set.range a := by ext x; simp [b]
      rw [hrange]

/-- The `ℤ`-span of any `ℝ`-basis of `EuclideanSpace ℝ (Fin d)` is a full-rank lattice. -/
theorem isFullLattice_zspan (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    IsFullLattice (Submodule.span ℤ (Set.range b)) :=
  ⟨b, rfl⟩

/-- Every full-rank lattice in `ℝ^d` has the discrete subspace topology. -/
theorem IsFullLattice.discreteTopology (hΛ : IsFullLattice Λ) : DiscreteTopology Λ := by
  obtain ⟨b, rfl⟩ := hΛ
  infer_instance

/-- Every full-rank lattice in `ℝ^d` spans the ambient space over `ℝ`. -/
theorem IsFullLattice.span_real_eq_top (hΛ : IsFullLattice Λ) :
    Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
  obtain ⟨b, rfl⟩ := hΛ
  exact ZSpan.span_top b

/-- Every full-rank lattice satisfies Mathlib's `IsZLattice ℝ` predicate. -/
theorem IsFullLattice.isZLattice (hΛ : IsFullLattice Λ) [DiscreteTopology Λ] :
    IsZLattice ℝ Λ :=
  ⟨hΛ.span_real_eq_top⟩

/-- Conversely, every discrete `IsZLattice ℝ` submodule of `ℝ^d` is a full-rank lattice. -/
theorem isFullLattice_of_isZLattice (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] : IsFullLattice Λ := by
  have : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  have : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  let bℤ := Module.Free.chooseBasis ℤ Λ
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) = Fintype.card (Fin d) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ Λ,
      finrank_euclideanSpace_fin, Fintype.card_fin]
  let bℤ' : Module.Basis (Fin d) ℤ Λ := bℤ.reindex (Fintype.equivOfCardEq hcard)
  exact ⟨bℤ'.ofZLatticeBasis ℝ Λ, (bℤ'.ofZLatticeBasis_span ℝ).symm⟩

/-- For a discrete `ℤ`-submodule of `ℝ^d`, `IsFullLattice` is equivalent to `IsZLattice ℝ`. -/
theorem isFullLattice_iff_isZLattice [DiscreteTopology Λ] :
    IsFullLattice Λ ↔ IsZLattice ℝ Λ :=
  ⟨fun h ↦ h.isZLattice, fun _ ↦ isFullLattice_of_isZLattice Λ⟩

/-- A full-rank lattice in `ℝ^d` has `ℤ`-rank equal to `d`. -/
theorem IsFullLattice.finrank_eq (hΛ : IsFullLattice Λ) : Module.finrank ℤ Λ = d := by
  have := hΛ.discreteTopology
  have := hΛ.isZLattice
  rw [ZLattice.rank ℝ Λ, finrank_euclideanSpace_fin]

end Lattices

/-! ### Periodic Sets -/

section PeriodicSets

variable {d : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
variable {X : Set (EuclideanSpace ℝ (Fin d))}

/-- A periodic set in `ℝ^d` with respect to a lattice `Λ` is a discrete subset invariant under
all translations by elements of `Λ`. -/
def IsPeriodicSet {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (X : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsFullLattice Λ ∧ DiscreteTopology X ∧ ∀ lam ∈ Λ, (fun x ↦ x + lam) '' X = X

/-- Defining characterization of `IsPeriodicSet`. -/
theorem isPeriodicSet_iff :
    IsPeriodicSet Λ X ↔
      IsFullLattice Λ ∧ DiscreteTopology X ∧ ∀ lam ∈ Λ, (fun x ↦ x + lam) '' X = X :=
  Iff.rfl

/-- The underlying lattice of a periodic set is full-rank. -/
theorem IsPeriodicSet.isFullLattice (hX : IsPeriodicSet Λ X) : IsFullLattice Λ := hX.1

/-- A periodic set has the discrete subspace topology. -/
theorem IsPeriodicSet.discreteTopology (hX : IsPeriodicSet Λ X) : DiscreteTopology X := hX.2.1

/-- Translation by any lattice vector maps a periodic set onto itself. -/
theorem IsPeriodicSet.image_translate (hX : IsPeriodicSet Λ X)
    {lam : EuclideanSpace ℝ (Fin d)} (hlam : lam ∈ Λ) : (fun x ↦ x + lam) '' X = X :=
  hX.2.2 lam hlam

/-- A periodic set is closed under adding lattice vectors. -/
theorem IsPeriodicSet.add_mem (hX : IsPeriodicSet Λ X)
    {x lam : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hlam : lam ∈ Λ) : x + lam ∈ X := by
  rw [← hX.image_translate hlam]
  exact ⟨x, hx, rfl⟩

/-- A periodic set is closed under subtracting lattice vectors. -/
theorem IsPeriodicSet.sub_mem (hX : IsPeriodicSet Λ X)
    {x lam : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hlam : lam ∈ Λ) : x - lam ∈ X := by
  rw [sub_eq_add_neg]
  exact hX.add_mem hx (Λ.neg_mem hlam)

/-- Membership in a periodic set is invariant under adding a lattice vector. -/
theorem IsPeriodicSet.add_mem_iff (hX : IsPeriodicSet Λ X)
    {x lam : EuclideanSpace ℝ (Fin d)} (hlam : lam ∈ Λ) : x + lam ∈ X ↔ x ∈ X :=
  ⟨fun h ↦ by simpa only [add_sub_cancel_right] using hX.sub_mem h hlam,
    fun h ↦ hX.add_mem h hlam⟩

end PeriodicSets

/-! ### Vertex Orbits and Orbit Setoid -/

section Orbits

variable {d : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
variable {V : Set (EuclideanSpace ℝ (Fin d))}

/-- The lattice translation orbit of a vertex `v` in `V` under `Λ`. -/
def vertexOrbit {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (V : Set (EuclideanSpace ℝ (Fin d))) (v : V) : Set V :=
  { w : V | ∃ lam ∈ Λ,
      (w : EuclideanSpace ℝ (Fin d)) = (v : EuclideanSpace ℝ (Fin d)) + lam }

/-- Membership characterization for `vertexOrbit`. -/
@[simp]
theorem mem_vertexOrbit_iff {v w : V} :
    w ∈ vertexOrbit Λ V v ↔
      ∃ lam ∈ Λ, (w : EuclideanSpace ℝ (Fin d)) = (v : EuclideanSpace ℝ (Fin d)) + lam :=
  Iff.rfl

/-- The equivalence relation on `V` identifying vertices that differ by an element of `Λ`. -/
def orbitSetoid {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (V : Set (EuclideanSpace ℝ (Fin d))) : Setoid V where
  r v w := ∃ lam ∈ Λ,
    (w : EuclideanSpace ℝ (Fin d)) = (v : EuclideanSpace ℝ (Fin d)) + lam
  iseqv :=
    { refl := fun v ↦ ⟨0, Λ.zero_mem, by simp⟩
      symm := fun ⟨lam, hlam, h⟩ ↦ ⟨-lam, Λ.neg_mem hlam, by rw [h, add_neg_cancel_right]⟩
      trans := fun ⟨lam₁, h₁, h12⟩ ⟨lam₂, h₂, h23⟩ ↦
        ⟨lam₁ + lam₂, Λ.add_mem h₁ h₂, by rw [h23, h12, add_assoc]⟩ }

/-- Defining characterization of the relation in `orbitSetoid`. -/
theorem orbitSetoid_rel_iff {v w : V} :
    (orbitSetoid Λ V).r v w ↔
      ∃ lam ∈ Λ, (w : EuclideanSpace ℝ (Fin d)) = (v : EuclideanSpace ℝ (Fin d)) + lam :=
  Iff.rfl

/-- Two vertices represent the same orbit-quotient class if and only if they differ by a
lattice vector. -/
theorem quotient_mk_orbitSetoid_eq_iff {v w : V} :
    Quotient.mk (orbitSetoid Λ V) v = Quotient.mk (orbitSetoid Λ V) w ↔
      ∃ lam ∈ Λ, (w : EuclideanSpace ℝ (Fin d)) = (v : EuclideanSpace ℝ (Fin d)) + lam :=
  Quotient.eq (r := orbitSetoid Λ V)

/-- Every vertex belongs to its own translation orbit. -/
theorem vertexOrbit_self (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (V : Set (EuclideanSpace ℝ (Fin d))) (v : V) :
    v ∈ vertexOrbit Λ V v :=
  ⟨0, Λ.zero_mem, by simp⟩

/-- Two vertices have the same translation orbit if and only if they differ by a lattice
vector. -/
theorem vertexOrbit_eq_iff {v w : V} :
    vertexOrbit Λ V v = vertexOrbit Λ V w ↔
      ∃ lam ∈ Λ, (w : EuclideanSpace ℝ (Fin d)) = (v : EuclideanSpace ℝ (Fin d)) + lam := by
  constructor
  · intro h
    have hw : w ∈ vertexOrbit Λ V v := h ▸ vertexOrbit_self Λ V w
    exact mem_vertexOrbit_iff.mp hw
  · intro hvw
    ext u
    exact ⟨fun hvu ↦ (orbitSetoid Λ V).trans ((orbitSetoid Λ V).symm hvw) hvu,
      fun hwu ↦ (orbitSetoid Λ V).trans hvw hwu⟩

/-- Translation orbits partition the vertex set: any two orbits are either disjoint or
equal. -/
theorem disjoint_or_eq_vertexOrbit (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (V : Set (EuclideanSpace ℝ (Fin d))) (v w : V) :
    Disjoint (vertexOrbit Λ V v) (vertexOrbit Λ V w) ∨
      vertexOrbit Λ V v = vertexOrbit Λ V w := by
  classical
  by_cases h : ∃ u : V, u ∈ vertexOrbit Λ V v ∧ u ∈ vertexOrbit Λ V w
  · right
    obtain ⟨u, hvu, hwu⟩ := h
    rw [vertexOrbit_eq_iff]
    exact (orbitSetoid Λ V).trans hvu ((orbitSetoid Λ V).symm hwu)
  · left
    exact Set.disjoint_left.mpr fun u hvu hwu ↦ h ⟨u, hvu, hwu⟩

end Orbits

/-! ### Space Graphs and Translation Automorphisms -/

section SpaceGraphs

variable {d : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
variable {V : Set (EuclideanSpace ℝ (Fin d))} {G : SimpleGraph V}

/-- A simple graph `G` embedded on a vertex set `V ⊆ ℝ^d` is a `Λ`-space graph if `Λ` is a
full-rank lattice, `V` is discrete and `Λ`-translation invariant, adjacency is `Λ`-translation
invariant, and the orbit quotient `V / Λ` is finite. -/
structure IsSpaceGraph {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    {V : Set (EuclideanSpace ℝ (Fin d))} (G : SimpleGraph V) : Prop where
  /-- `Λ` is a full-rank lattice in `ℝ^d`. -/
  isLattice : IsFullLattice Λ
  /-- The vertex set `V` is discrete in `ℝ^d`. -/
  discrete : DiscreteTopology V
  /-- The vertex set `V` is invariant under translation by elements of `Λ`. -/
  vertex_trans : ∀ lam ∈ Λ, (fun x ↦ x + lam) '' V = V
  /-- Adjacency in `G` is invariant under simultaneous lattice translation. -/
  edge_trans : ∀ (u v : V) (lam : EuclideanSpace ℝ (Fin d)), lam ∈ Λ →
    ∀ (hu : (u : EuclideanSpace ℝ (Fin d)) + lam ∈ V)
      (hv : (v : EuclideanSpace ℝ (Fin d)) + lam ∈ V),
      G.Adj u v ↔
        G.Adj ⟨(u : EuclideanSpace ℝ (Fin d)) + lam, hu⟩
          ⟨(v : EuclideanSpace ℝ (Fin d)) + lam, hv⟩
  /-- The set of lattice translation orbits of vertices is finite. -/
  finite_quotient : Finite (Quotient (orbitSetoid Λ V))

/-- The vertex set of a `Λ`-space graph is a `Λ`-periodic set. -/
theorem IsSpaceGraph.isPeriodicSet (hG : IsSpaceGraph Λ G) : IsPeriodicSet Λ V :=
  ⟨hG.isLattice, hG.discrete, hG.vertex_trans⟩

/-- Adding a lattice vector preserves membership in the vertex set of a space graph. -/
theorem IsSpaceGraph.add_mem_vertices (hG : IsSpaceGraph Λ G)
    {x lam : EuclideanSpace ℝ (Fin d)} (hx : x ∈ V) (hlam : lam ∈ Λ) : x + lam ∈ V :=
  hG.isPeriodicSet.add_mem hx hlam

/-- Subtracting a lattice vector preserves membership in the vertex set of a space graph. -/
theorem IsSpaceGraph.sub_mem_vertices (hG : IsSpaceGraph Λ G)
    {x lam : EuclideanSpace ℝ (Fin d)} (hx : x ∈ V) (hlam : lam ∈ Λ) : x - lam ∈ V :=
  hG.isPeriodicSet.sub_mem hx hlam

/-- Translation of a vertex of a `Λ`-space graph by a lattice vector `lam : Λ`. -/
def IsSpaceGraph.translateVertex (hG : IsSpaceGraph Λ G) (lam : Λ) (v : V) : V :=
  ⟨(v : EuclideanSpace ℝ (Fin d)) + (lam : EuclideanSpace ℝ (Fin d)),
    hG.add_mem_vertices v.2 lam.2⟩

/-- Ambient-space coordinate of a translated vertex. -/
@[simp]
theorem IsSpaceGraph.coe_translateVertex (hG : IsSpaceGraph Λ G) (lam : Λ) (v : V) :
    (hG.translateVertex lam v : EuclideanSpace ℝ (Fin d)) =
      (v : EuclideanSpace ℝ (Fin d)) + (lam : EuclideanSpace ℝ (Fin d)) := by
  rfl

/-- Translating a vertex by the zero lattice vector is the identity. -/
@[simp]
theorem IsSpaceGraph.translateVertex_zero (hG : IsSpaceGraph Λ G) (v : V) :
    hG.translateVertex 0 v = v := by
  apply Subtype.ext; simp

/-- Translating by a sum of lattice vectors is the composition of the translations. -/
theorem IsSpaceGraph.translateVertex_add (hG : IsSpaceGraph Λ G) (lam₁ lam₂ : Λ) (v : V) :
    hG.translateVertex (lam₁ + lam₂) v =
      hG.translateVertex lam₁ (hG.translateVertex lam₂ v) := by
  apply Subtype.ext
  simp only [coe_translateVertex, Submodule.coe_add]
  abel

/-- Translating by `-lam` cancels translating by `lam`. -/
@[simp]
theorem IsSpaceGraph.translateVertex_neg_add (hG : IsSpaceGraph Λ G) (lam : Λ) (v : V) :
    hG.translateVertex (-lam) (hG.translateVertex lam v) = v := by
  rw [← hG.translateVertex_add, neg_add_cancel, hG.translateVertex_zero]

/-- Translating by `lam` cancels translating by `-lam`. -/
@[simp]
theorem IsSpaceGraph.translateVertex_add_neg (hG : IsSpaceGraph Λ G) (lam : Λ) (v : V) :
    hG.translateVertex lam (hG.translateVertex (-lam) v) = v := by
  rw [← hG.translateVertex_add, add_neg_cancel, hG.translateVertex_zero]

/-- Lattice translation preserves and reflects graph adjacency. -/
@[simp]
theorem IsSpaceGraph.adj_translateVertex_iff (hG : IsSpaceGraph Λ G) (lam : Λ) (u v : V) :
    G.Adj (hG.translateVertex lam u) (hG.translateVertex lam v) ↔ G.Adj u v :=
  (hG.edge_trans u v lam.1 lam.2 (hG.add_mem_vertices u.2 lam.2)
    (hG.add_mem_vertices v.2 lam.2)).symm

/-- Translating a vertex does not change its orbit-quotient class. -/
@[simp]
theorem IsSpaceGraph.quotient_mk_translateVertex (hG : IsSpaceGraph Λ G) (lam : Λ) (v : V) :
    Quotient.mk (orbitSetoid Λ V) (hG.translateVertex lam v) =
      Quotient.mk (orbitSetoid Λ V) v := by
  rw [quotient_mk_orbitSetoid_eq_iff]
  exact ⟨-lam.1, Λ.neg_mem lam.2, by simp⟩

/-- Every lattice vector `lam : Λ` induces a graph automorphism of a `Λ`-space graph via
vertex translation, with inverse given by translation by `-lam`. -/
def IsSpaceGraph.translationAut (hG : IsSpaceGraph Λ G) (lam : Λ) : G ≃g G where
  toFun := hG.translateVertex lam
  invFun := hG.translateVertex (-lam)
  left_inv := hG.translateVertex_neg_add lam
  right_inv := hG.translateVertex_add_neg lam
  map_rel_iff' := fun {u v} ↦ hG.adj_translateVertex_iff lam u v

/-- Application of `translationAut` agrees with `translateVertex`. -/
@[simp]
theorem IsSpaceGraph.translationAut_apply (hG : IsSpaceGraph Λ G) (lam : Λ) (v : V) :
    hG.translationAut lam v = hG.translateVertex lam v := by
  rfl

/-- Ambient-space coordinate of `translationAut lam v`. -/
theorem IsSpaceGraph.coe_translationAut_apply (hG : IsSpaceGraph Λ G) (lam : Λ) (v : V) :
    (hG.translationAut lam v : EuclideanSpace ℝ (Fin d)) =
      (v : EuclideanSpace ℝ (Fin d)) + (lam : EuclideanSpace ℝ (Fin d)) := by
  rfl

/-- The inverse of `translationAut lam` is `translationAut (-lam)`. -/
@[simp]
theorem IsSpaceGraph.translationAut_symm (hG : IsSpaceGraph Λ G) (lam : Λ) :
    (hG.translationAut lam).symm = hG.translationAut (-lam) := by
  ext v; rfl

/-- Translation by zero is the identity graph automorphism. -/
@[simp]
theorem IsSpaceGraph.translationAut_zero (hG : IsSpaceGraph Λ G) :
    hG.translationAut 0 = SimpleGraph.Iso.refl := by
  ext v; simp

/-- Composing two translation automorphisms corresponds to adding the lattice vectors. -/
theorem IsSpaceGraph.translationAut_trans (hG : IsSpaceGraph Λ G) (lam₁ lam₂ : Λ) :
    (hG.translationAut lam₁).trans (hG.translationAut lam₂) =
      hG.translationAut (lam₁ + lam₂) := by
  ext v
  simp only [RelIso.trans_apply, translationAut_apply]
  rw [add_comm, hG.translateVertex_add]

/-- The translation automorphism of a sum splits as the composition of the two translations. -/
theorem IsSpaceGraph.translationAut_add (hG : IsSpaceGraph Λ G) (lam₁ lam₂ : Λ) :
    hG.translationAut (lam₁ + lam₂) =
      (hG.translationAut lam₁).trans (hG.translationAut lam₂) :=
  (hG.translationAut_trans lam₁ lam₂).symm

end SpaceGraphs

/-! ### Fundamental Domains -/

section FundamentalDomains

variable {d : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
variable {Y : Set (EuclideanSpace ℝ (Fin d))}

/-- A fundamental domain for a full-rank lattice `Λ` in `ℝ^d` is a subset `Y ⊆ ℝ^d` whose
`Λ`-translates cover `ℝ^d` and are pairwise disjoint. -/
structure IsFundamentalDomain {d : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (Y : Set (EuclideanSpace ℝ (Fin d))) : Prop where
  /-- `Λ` is a full-rank lattice in `ℝ^d`. -/
  isLattice : IsFullLattice Λ
  /-- The `Λ`-translates of `Y` cover `ℝ^d`. -/
  cover : Set.univ =
    ⋃ lam : Λ, (fun y ↦ y + (lam : EuclideanSpace ℝ (Fin d))) '' Y
  /-- Distinct `Λ`-translates of `Y` are disjoint. -/
  disjoint : ∀ lam₁ lam₂ : Λ, lam₁ ≠ lam₂ →
    Disjoint ((fun y ↦ y + (lam₁ : EuclideanSpace ℝ (Fin d))) '' Y)
      ((fun y ↦ y + (lam₂ : EuclideanSpace ℝ (Fin d))) '' Y)

/-- Every point of `ℝ^d` is a lattice translate of some point in a fundamental domain. -/
theorem IsFundamentalDomain.exists_mem_add (hY : IsFundamentalDomain Λ Y)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ y ∈ Y, ∃ lam : Λ, x = y + (lam : EuclideanSpace ℝ (Fin d)) := by
  have hx : x ∈ ⋃ lam : Λ, (fun y ↦ y + (lam : EuclideanSpace ℝ (Fin d))) '' Y := by
    rw [← hY.cover]; exact Set.mem_univ x
  obtain ⟨_, ⟨lam, rfl⟩, y, hy, hxy⟩ := hx
  exact ⟨y, hy, lam, hxy.symm⟩

/-- The decomposition of a point into a fundamental-domain element plus a lattice vector is
unique. -/
theorem IsFundamentalDomain.unique_decomp (hY : IsFundamentalDomain Λ Y)
    {y₁ y₂ : EuclideanSpace ℝ (Fin d)} (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) {lam₁ lam₂ : Λ}
    (heq : y₁ + (lam₁ : EuclideanSpace ℝ (Fin d)) = y₂ + (lam₂ : EuclideanSpace ℝ (Fin d))) :
    y₁ = y₂ ∧ lam₁ = lam₂ := by
  have hlam : lam₁ = lam₂ := by
    by_contra hne
    exact Set.disjoint_left.mp (hY.disjoint lam₁ lam₂ hne) ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq.symm⟩
  subst hlam
  exact ⟨add_right_cancel heq, rfl⟩

/-- Every point of `ℝ^d` decomposes uniquely as `y + lam` with `y ∈ Y` and `lam ∈ Λ`. -/
theorem IsFundamentalDomain.existsUnique_decomp (hY : IsFundamentalDomain Λ Y)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃! p : Y × Λ, x = (p.1 : EuclideanSpace ℝ (Fin d)) + (p.2 : EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨y, hy, lam, hxy⟩ := hY.exists_mem_add x
  refine ⟨(⟨y, hy⟩, lam), hxy, ?_⟩
  rintro ⟨⟨y', hy'⟩, lam'⟩ hxy'
  obtain ⟨hy_eq, hlam_eq⟩ := hY.unique_decomp hy' hy (hxy'.symm.trans hxy)
  exact Prod.ext (Subtype.ext hy_eq) hlam_eq

/-- Two points of a fundamental domain whose difference lies in the lattice must coincide. -/
theorem IsFundamentalDomain.eq_of_sub_mem (hY : IsFundamentalDomain Λ Y)
    {y₁ y₂ : EuclideanSpace ℝ (Fin d)} (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y)
    (hsub : y₁ - y₂ ∈ Λ) : y₁ = y₂ := by
  have heq : y₁ + ((0 : Λ) : EuclideanSpace ℝ (Fin d)) =
      y₂ + ((⟨y₁ - y₂, hsub⟩ : Λ) : EuclideanSpace ℝ (Fin d)) := by simp
  exact (hY.unique_decomp hy₁ hy₂ heq).1

/-- Mathlib's `ZSpan.fundamentalDomain b` coincides with the half-open parallelepiped
`{ ∑ i, t i • b i | ∀ i, 0 ≤ t i ∧ t i < 1 }`. -/
theorem zspan_fundamentalDomain_eq_sum_Ico
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    ZSpan.fundamentalDomain b =
      { x : EuclideanSpace ℝ (Fin d) |
        ∃ t : Fin d → ℝ, (∀ i, 0 ≤ t i ∧ t i < 1) ∧ x = ∑ i, t i • b i } := by
  ext x
  simp only [ZSpan.mem_fundamentalDomain, Set.mem_Ico, Set.mem_ofPred_eq]
  constructor
  · intro hx
    exact ⟨fun i ↦ b.repr x i, hx, (b.sum_repr x).symm⟩
  · rintro ⟨t, ht, rfl⟩ i
    have hrepr : b.repr (∑ j, t j • b j) i = t i := by
      simp [map_sum, map_smul, Finsupp.single_apply]
    rw [hrepr]
    exact ht i

/-- The half-open fundamental parallelepiped `ZSpan.fundamentalDomain b` of a basis `b` is a
fundamental domain for the lattice `Submodule.span ℤ (Set.range b)`. -/
theorem isFundamentalDomain_zspan
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    IsFundamentalDomain (Submodule.span ℤ (Set.range b)) (ZSpan.fundamentalDomain b) where
  isLattice := isFullLattice_zspan b
  cover := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_image, true_iff]
    refine ⟨ZSpan.floor b x, ZSpan.fract b x, ZSpan.fract_mem_fundamentalDomain b x, ?_⟩
    rw [ZSpan.fract_apply, sub_add_cancel]
  disjoint := by
    intro lam₁ lam₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxy⟩
    dsimp only at hxy
    have h₁ : (-lam₁) +ᵥ (y₁ + (lam₁ : EuclideanSpace ℝ (Fin d))) ∈
        ZSpan.fundamentalDomain b := by
      have : (-lam₁) +ᵥ (y₁ + (lam₁ : EuclideanSpace ℝ (Fin d))) = y₁ := by
        change (-(lam₁ : EuclideanSpace ℝ (Fin d))) +
          (y₁ + (lam₁ : EuclideanSpace ℝ (Fin d))) = y₁
        abel
      rwa [this]
    have h₂ : (-lam₂) +ᵥ (y₁ + (lam₁ : EuclideanSpace ℝ (Fin d))) ∈
        ZSpan.fundamentalDomain b := by
      have : (-lam₂) +ᵥ (y₁ + (lam₁ : EuclideanSpace ℝ (Fin d))) = y₂ := by
        rw [← hxy]
        change (-(lam₂ : EuclideanSpace ℝ (Fin d))) +
          (y₂ + (lam₂ : EuclideanSpace ℝ (Fin d))) = y₂
        abel
      rwa [this]
    have heq₁ := (ZSpan.vadd_mem_fundamentalDomain b (-lam₁) _).mp h₁
    have heq₂ := (ZSpan.vadd_mem_fundamentalDomain b (-lam₂) _).mp h₂
    exact hne (neg_injective (heq₁.trans heq₂.symm))

/-- Every full-rank lattice admits a fundamental domain. -/
theorem IsFullLattice.exists_fundamentalDomain (hΛ : IsFullLattice Λ) :
    ∃ Y : Set (EuclideanSpace ℝ (Fin d)), IsFundamentalDomain Λ Y := by
  obtain ⟨b, rfl⟩ := hΛ
  exact ⟨ZSpan.fundamentalDomain b, isFundamentalDomain_zspan b⟩

end FundamentalDomains

/-! ### Unit Cells and Motifs -/

section UnitCellMotif

variable {d : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
variable {V Y : Set (EuclideanSpace ℝ (Fin d))} {G : SimpleGraph V}

/-- The unit cell of a vertex set `V ⊆ ℝ^d` with respect to a fundamental domain `Y` is the
subset of vertices lying in `Y`. -/
def unitCell {d : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (Y : Set (EuclideanSpace ℝ (Fin d))) : Set V :=
  { v : V | (v : EuclideanSpace ℝ (Fin d)) ∈ Y }

/-- Membership characterization for `unitCell`. -/
@[simp]
theorem mem_unitCell_iff {v : V} :
    v ∈ unitCell V Y ↔ (v : EuclideanSpace ℝ (Fin d)) ∈ Y :=
  Iff.rfl

/-- The motif of a space graph `G` with respect to a fundamental domain `Y` is the induced
subgraph of `G` on the unit cell `unitCell V Y`. -/
def motif {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))} (G : SimpleGraph V)
    (Y : Set (EuclideanSpace ℝ (Fin d))) : SimpleGraph (unitCell V Y) :=
  G.induce (unitCell V Y)

/-- Defining equation for `motif`. -/
theorem motif_def (G : SimpleGraph V) (Y : Set (EuclideanSpace ℝ (Fin d))) :
    motif G Y = G.induce (unitCell V Y) := by
  rfl

/-- Adjacency in `motif G Y` agrees with adjacency in `G` on the underlying vertices. -/
@[simp]
theorem motif_adj_iff (G : SimpleGraph V) (Y : Set (EuclideanSpace ℝ (Fin d)))
    (u v : unitCell V Y) : (motif G Y).Adj u v ↔ G.Adj u.1 v.1 :=
  Iff.rfl

/-- Every vertex of a space graph decomposes uniquely as a lattice translate of a vertex in
the unit cell. -/
theorem IsSpaceGraph.existsUnique_unitCell_translate (hG : IsSpaceGraph Λ G)
    (hY : IsFundamentalDomain Λ Y) (v : V) :
    ∃! p : unitCell V Y × Λ, v = hG.translateVertex p.2 p.1.1 := by
  obtain ⟨⟨⟨y, hy⟩, lam⟩, hvy, huniq⟩ := hY.existsUnique_decomp (v : EuclideanSpace ℝ (Fin d))
  have hyV : y ∈ V := by
    have : y = (v : EuclideanSpace ℝ (Fin d)) - (lam : EuclideanSpace ℝ (Fin d)) :=
      eq_sub_of_add_eq hvy.symm
    rw [this]
    exact hG.sub_mem_vertices v.2 lam.2
  let u : unitCell V Y := ⟨⟨y, hyV⟩, hy⟩
  refine ⟨(u, lam), Subtype.ext hvy, ?_⟩
  rintro ⟨⟨u', hu'⟩, lam'⟩ hv'
  have hvy' : (v : EuclideanSpace ℝ (Fin d)) =
      (u' : EuclideanSpace ℝ (Fin d)) + (lam' : EuclideanSpace ℝ (Fin d)) :=
    congrArg Subtype.val hv'
  have hp := huniq (⟨(u' : EuclideanSpace ℝ (Fin d)), hu'⟩, lam') hvy'
  have hu_eq : (u' : EuclideanSpace ℝ (Fin d)) = y :=
    congrArg (fun q : Y × Λ ↦ (q.1 : EuclideanSpace ℝ (Fin d))) hp
  have hlam_eq : lam' = lam := congrArg Prod.snd hp
  exact Prod.ext (Subtype.ext (Subtype.ext hu_eq)) hlam_eq

/-- The unit cell of a space graph is in canonical bijection with the orbit quotient `V / Λ`,
mapping each unit-cell vertex to its lattice translation orbit. -/
noncomputable def IsSpaceGraph.unitCellEquivQuotient (hG : IsSpaceGraph Λ G)
    (hY : IsFundamentalDomain Λ Y) :
    unitCell V Y ≃ Quotient (orbitSetoid Λ V) :=
  Equiv.ofBijective (fun u : unitCell V Y ↦ Quotient.mk (orbitSetoid Λ V) u.1)
    ⟨by
      intro u₁ u₂ hq
      obtain ⟨lam, hlam, hEq⟩ := quotient_mk_orbitSetoid_eq_iff.mp hq
      have hsub : (u₂.1 : EuclideanSpace ℝ (Fin d)) - (u₁.1 : EuclideanSpace ℝ (Fin d)) ∈ Λ := by
        rw [hEq, add_sub_cancel_left]; exact hlam
      exact Subtype.ext (Subtype.ext (hY.eq_of_sub_mem u₂.2 u₁.2 hsub).symm),
    by
      intro q
      refine Quotient.inductionOn q fun v ↦ ?_
      obtain ⟨⟨u, _⟩, hv, _⟩ := hG.existsUnique_unitCell_translate hY v
      exact ⟨u, by rw [hv, hG.quotient_mk_translateVertex]⟩⟩

/-- Application formula for `unitCellEquivQuotient`. -/
@[simp]
theorem IsSpaceGraph.unitCellEquivQuotient_apply (hG : IsSpaceGraph Λ G)
    (hY : IsFundamentalDomain Λ Y) (u : unitCell V Y) :
    hG.unitCellEquivQuotient hY u = Quotient.mk (orbitSetoid Λ V) u.1 := by
  rfl

/-- Every unit cell of a space graph is finite as a subtype. -/
theorem IsSpaceGraph.finite_coe_unitCell (hG : IsSpaceGraph Λ G)
    (hY : IsFundamentalDomain Λ Y) : Finite (unitCell V Y) := by
  have := hG.finite_quotient
  exact Finite.of_equiv (Quotient (orbitSetoid Λ V)) (hG.unitCellEquivQuotient hY).symm

/-- Every unit cell of a space graph is a finite subset of vertices. -/
theorem IsSpaceGraph.finite_unitCell (hG : IsSpaceGraph Λ G)
    (hY : IsFundamentalDomain Λ Y) : (unitCell V Y).Finite :=
  Set.finite_coe_iff.mp (hG.finite_coe_unitCell hY)

/-- A space graph with at least one vertex has a nonempty unit cell. -/
theorem IsSpaceGraph.nonempty_unitCell_of_nonempty (hG : IsSpaceGraph Λ G)
    (hY : IsFundamentalDomain Λ Y) (hV : Nonempty V) : (unitCell V Y).Nonempty := by
  obtain ⟨v⟩ := hV
  obtain ⟨⟨u, _⟩, _, _⟩ := hG.existsUnique_unitCell_translate hY v
  exact ⟨u.1, u.2⟩

end UnitCellMotif

/-! ### Space-Graph Equivalence and Linear Extension of Lattice Isomorphisms -/

section SpaceGraphEquivSection

variable {d d₁ d₂ d₃ : ℕ}
variable {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
variable {Λ₁ : Submodule ℤ (EuclideanSpace ℝ (Fin d₁))}
variable {Λ₂ : Submodule ℤ (EuclideanSpace ℝ (Fin d₂))}
variable {Λ₃ : Submodule ℤ (EuclideanSpace ℝ (Fin d₃))}
variable {V : Set (EuclideanSpace ℝ (Fin d))}
variable {V₁ : Set (EuclideanSpace ℝ (Fin d₁))}
variable {V₂ : Set (EuclideanSpace ℝ (Fin d₂))}
variable {V₃ : Set (EuclideanSpace ℝ (Fin d₃))}
variable {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
variable {hG₁ : IsSpaceGraph Λ₁ G₁} {hG₂ : IsSpaceGraph Λ₂ G₂} {hG₃ : IsSpaceGraph Λ₃ G₃}

/-- A space-graph equivalence between two space graphs consists of a graph isomorphism and a
lattice isomorphism intertwined by lattice translations. -/
structure SpaceGraphEquiv {d₁ d₂ : ℕ}
    {Λ₁ : Submodule ℤ (EuclideanSpace ℝ (Fin d₁))}
    {Λ₂ : Submodule ℤ (EuclideanSpace ℝ (Fin d₂))}
    {V₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {V₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : IsSpaceGraph Λ₁ G₁) (hG₂ : IsSpaceGraph Λ₂ G₂) where
  /-- The underlying graph isomorphism. -/
  graphIso : G₁ ≃g G₂
  /-- The underlying additive group isomorphism between the lattices. -/
  latticeIso : Λ₁ ≃+ Λ₂
  /-- Translation equivariance intertwining `graphIso` and `latticeIso`. -/
  equivariant : ∀ (v : V₁) (lam : Λ₁),
    graphIso (hG₁.translateVertex lam v) =
      hG₂.translateVertex (latticeIso lam) (graphIso v)

/-- The identity space-graph equivalence on a space graph. -/
def SpaceGraphEquiv.refl (hG : IsSpaceGraph Λ G) : SpaceGraphEquiv hG hG where
  graphIso := SimpleGraph.Iso.refl
  latticeIso := AddEquiv.refl Λ
  equivariant := fun _ _ ↦ rfl

/-- The inverse of a space-graph equivalence. -/
def SpaceGraphEquiv.symm (e : SpaceGraphEquiv hG₁ hG₂) : SpaceGraphEquiv hG₂ hG₁ where
  graphIso := e.graphIso.symm
  latticeIso := e.latticeIso.symm
  equivariant := fun w mu ↦ by
    apply e.graphIso.injective
    rw [e.equivariant, RelIso.apply_symm_apply, RelIso.apply_symm_apply,
      AddEquiv.apply_symm_apply]

/-- Composition of two space-graph equivalences. -/
def SpaceGraphEquiv.trans (e₁ : SpaceGraphEquiv hG₁ hG₂) (e₂ : SpaceGraphEquiv hG₂ hG₃) :
    SpaceGraphEquiv hG₁ hG₃ where
  graphIso := e₁.graphIso.trans e₂.graphIso
  latticeIso := e₁.latticeIso.trans e₂.latticeIso
  equivariant := fun v lam ↦ by
    simp only [RelIso.trans_apply, AddEquiv.trans_apply, e₁.equivariant, e₂.equivariant]

/-- Underlying graph isomorphism of `SpaceGraphEquiv.refl`. -/
@[simp]
theorem SpaceGraphEquiv.refl_graphIso (hG : IsSpaceGraph Λ G) :
    (SpaceGraphEquiv.refl hG).graphIso = SimpleGraph.Iso.refl := by rfl

/-- Underlying lattice isomorphism of `SpaceGraphEquiv.refl`. -/
@[simp]
theorem SpaceGraphEquiv.refl_latticeIso (hG : IsSpaceGraph Λ G) :
    (SpaceGraphEquiv.refl hG).latticeIso = AddEquiv.refl Λ := by rfl

/-- Underlying graph isomorphism of `SpaceGraphEquiv.symm`. -/
@[simp]
theorem SpaceGraphEquiv.symm_graphIso (e : SpaceGraphEquiv hG₁ hG₂) :
    e.symm.graphIso = e.graphIso.symm := by rfl

/-- Underlying lattice isomorphism of `SpaceGraphEquiv.symm`. -/
@[simp]
theorem SpaceGraphEquiv.symm_latticeIso (e : SpaceGraphEquiv hG₁ hG₂) :
    e.symm.latticeIso = e.latticeIso.symm := by rfl

/-- Underlying graph isomorphism of `SpaceGraphEquiv.trans`. -/
@[simp]
theorem SpaceGraphEquiv.trans_graphIso (e₁ : SpaceGraphEquiv hG₁ hG₂)
    (e₂ : SpaceGraphEquiv hG₂ hG₃) :
    (e₁.trans e₂).graphIso = e₁.graphIso.trans e₂.graphIso := by rfl

/-- Underlying lattice isomorphism of `SpaceGraphEquiv.trans`. -/
@[simp]
theorem SpaceGraphEquiv.trans_latticeIso (e₁ : SpaceGraphEquiv hG₁ hG₂)
    (e₂ : SpaceGraphEquiv hG₂ hG₃) :
    (e₁.trans e₂).latticeIso = e₁.latticeIso.trans e₂.latticeIso := by rfl

/-- Two space graphs are space-graph equivalent if there exists a `SpaceGraphEquiv` between
them. -/
def AreSpaceGraphEquiv {d₁ d₂ : ℕ}
    {Λ₁ : Submodule ℤ (EuclideanSpace ℝ (Fin d₁))}
    {Λ₂ : Submodule ℤ (EuclideanSpace ℝ (Fin d₂))}
    {V₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {V₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : IsSpaceGraph Λ₁ G₁) (hG₂ : IsSpaceGraph Λ₂ G₂) : Prop :=
  Nonempty (SpaceGraphEquiv hG₁ hG₂)

/-- Defining characterization of `AreSpaceGraphEquiv`. -/
theorem areSpaceGraphEquiv_iff :
    AreSpaceGraphEquiv hG₁ hG₂ ↔ Nonempty (SpaceGraphEquiv hG₁ hG₂) :=
  Iff.rfl

/-- Space-graph equivalence is reflexive. -/
theorem AreSpaceGraphEquiv.refl (hG : IsSpaceGraph Λ G) : AreSpaceGraphEquiv hG hG :=
  ⟨SpaceGraphEquiv.refl hG⟩

/-- Space-graph equivalence is symmetric. -/
theorem AreSpaceGraphEquiv.symm (h : AreSpaceGraphEquiv hG₁ hG₂) :
    AreSpaceGraphEquiv hG₂ hG₁ :=
  let ⟨e⟩ := h; ⟨e.symm⟩

/-- Space-graph equivalence is transitive. -/
theorem AreSpaceGraphEquiv.trans (h₁ : AreSpaceGraphEquiv hG₁ hG₂)
    (h₂ : AreSpaceGraphEquiv hG₂ hG₃) : AreSpaceGraphEquiv hG₁ hG₃ :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩

/-- Given a lattice isomorphism `A : Λ₁ ≃+ Λ₂` between two full-rank lattices, construct the
unique `ℝ`-linear equivalence `ℝ^{d₁} ≃ₗ[ℝ] ℝ^{d₂}` extending `A`. -/
noncomputable def latticeIsoLinearEquiv
    (hΛ₁ : IsFullLattice Λ₁) (hΛ₂ : IsFullLattice Λ₂) (A : Λ₁ ≃+ Λ₂) :
    EuclideanSpace ℝ (Fin d₁) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d₂) := by
  have := hΛ₂.discreteTopology
  have := hΛ₂.isZLattice
  let b₁ : Module.Basis (Fin d₁) ℝ (EuclideanSpace ℝ (Fin d₁)) := hΛ₁.choose
  have hb₁ : Λ₁ = Submodule.span ℤ (Set.range b₁) := hΛ₁.choose_spec
  let b₁ℤ : Module.Basis (Fin d₁) ℤ Λ₁ :=
    (b₁.restrictScalars ℤ).map (LinearEquiv.ofEq _ _ hb₁.symm)
  let b₂ : Module.Basis (Fin d₁) ℝ (EuclideanSpace ℝ (Fin d₂)) :=
    (b₁ℤ.map A.toIntLinearEquiv).ofZLatticeBasis ℝ Λ₂
  exact b₁.equiv b₂ (Equiv.refl (Fin d₁))

/-- On every element of `Λ₁`, `latticeIsoLinearEquiv` agrees with the lattice isomorphism
`A`. -/
theorem latticeIsoLinearEquiv_apply_mem
    (hΛ₁ : IsFullLattice Λ₁) (hΛ₂ : IsFullLattice Λ₂) (A : Λ₁ ≃+ Λ₂) (lam : Λ₁) :
    latticeIsoLinearEquiv hΛ₁ hΛ₂ A (lam : EuclideanSpace ℝ (Fin d₁)) =
      (A lam : EuclideanSpace ℝ (Fin d₂)) := by
  have := hΛ₂.discreteTopology
  have := hΛ₂.isZLattice
  let b₁ : Module.Basis (Fin d₁) ℝ (EuclideanSpace ℝ (Fin d₁)) := hΛ₁.choose
  have hb₁ : Λ₁ = Submodule.span ℤ (Set.range b₁) := hΛ₁.choose_spec
  let b₁ℤ : Module.Basis (Fin d₁) ℤ Λ₁ :=
    (b₁.restrictScalars ℤ).map (LinearEquiv.ofEq _ _ hb₁.symm)
  let lhs : Λ₁ →ₗ[ℤ] EuclideanSpace ℝ (Fin d₂) :=
    ((latticeIsoLinearEquiv hΛ₁ hΛ₂ A).toLinearMap.restrictScalars ℤ).comp Λ₁.subtype
  let rhs : Λ₁ →ₗ[ℤ] EuclideanSpace ℝ (Fin d₂) :=
    Λ₂.subtype.comp A.toIntLinearEquiv.toLinearMap
  suffices h : lhs = rhs from LinearMap.congr_fun h lam
  refine b₁ℤ.ext fun i ↦ ?_
  change latticeIsoLinearEquiv hΛ₁ hΛ₂ A (b₁ℤ i : EuclideanSpace ℝ (Fin d₁)) =
    (A (b₁ℤ i) : EuclideanSpace ℝ (Fin d₂))
  have hcoe : (b₁ℤ i : EuclideanSpace ℝ (Fin d₁)) = b₁ i := by simp [b₁ℤ]
  rw [hcoe, latticeIsoLinearEquiv]
  simp [b₁, b₁ℤ]

/-- Any `ℝ`-linear map agreeing with `A` on `Λ₁` equals `latticeIsoLinearEquiv hΛ₁ hΛ₂ A`. -/
theorem latticeIsoLinearEquiv_unique_linearMap
    (hΛ₁ : IsFullLattice Λ₁) (hΛ₂ : IsFullLattice Λ₂) (A : Λ₁ ≃+ Λ₂)
    (g : EuclideanSpace ℝ (Fin d₁) →ₗ[ℝ] EuclideanSpace ℝ (Fin d₂))
    (hg : ∀ lam : Λ₁,
      g (lam : EuclideanSpace ℝ (Fin d₁)) = (A lam : EuclideanSpace ℝ (Fin d₂))) :
    g = (latticeIsoLinearEquiv hΛ₁ hΛ₂ A).toLinearMap := by
  have ⟨b₁, hb₁⟩ := hΛ₁
  refine b₁.ext fun i ↦ ?_
  have hmem : b₁ i ∈ Λ₁ := by rw [hb₁]; exact Submodule.subset_span (Set.mem_range_self i)
  let lam : Λ₁ := ⟨b₁ i, hmem⟩
  calc g (b₁ i)
      = g (lam : EuclideanSpace ℝ (Fin d₁)) := rfl
    _ = (A lam : EuclideanSpace ℝ (Fin d₂)) := hg lam
    _ = latticeIsoLinearEquiv hΛ₁ hΛ₂ A (lam : EuclideanSpace ℝ (Fin d₁)) :=
        (latticeIsoLinearEquiv_apply_mem hΛ₁ hΛ₂ A lam).symm
    _ = (latticeIsoLinearEquiv hΛ₁ hΛ₂ A).toLinearMap (b₁ i) := rfl

/-- Uniqueness of the `ℝ`-linear equivalence extending a lattice isomorphism `A`. -/
theorem latticeIsoLinearEquiv_unique
    (hΛ₁ : IsFullLattice Λ₁) (hΛ₂ : IsFullLattice Λ₂) (A : Λ₁ ≃+ Λ₂)
    (g : EuclideanSpace ℝ (Fin d₁) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d₂))
    (hg : ∀ lam : Λ₁,
      g (lam : EuclideanSpace ℝ (Fin d₁)) = (A lam : EuclideanSpace ℝ (Fin d₂))) :
    g = latticeIsoLinearEquiv hΛ₁ hΛ₂ A :=
  LinearEquiv.ext fun x ↦
    LinearMap.congr_fun (latticeIsoLinearEquiv_unique_linearMap hΛ₁ hΛ₂ A g.toLinearMap hg) x

/-- If two full-rank lattices in `ℝ^{d₁}` and `ℝ^{d₂}` are isomorphic as additive groups,
then `d₁ = d₂`. -/
theorem IsFullLattice.dim_eq_of_addEquiv
    (hΛ₁ : IsFullLattice Λ₁) (hΛ₂ : IsFullLattice Λ₂) (A : Λ₁ ≃+ Λ₂) : d₁ = d₂ := by
  simpa [finrank_euclideanSpace_fin] using (latticeIsoLinearEquiv hΛ₁ hΛ₂ A).finrank_eq

/-- The unique ambient `ℝ`-linear equivalence induced by a space-graph equivalence. -/
noncomputable def SpaceGraphEquiv.linearEquiv (e : SpaceGraphEquiv hG₁ hG₂) :
    EuclideanSpace ℝ (Fin d₁) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d₂) :=
  latticeIsoLinearEquiv hG₁.isLattice hG₂.isLattice e.latticeIso

/-- Defining equation for `SpaceGraphEquiv.linearEquiv`. -/
theorem SpaceGraphEquiv.linearEquiv_def (e : SpaceGraphEquiv hG₁ hG₂) :
    e.linearEquiv = latticeIsoLinearEquiv hG₁.isLattice hG₂.isLattice e.latticeIso := by
  rfl

/-- Coordinate form of translation equivariance using the induced `ℝ`-linear equivalence. -/
theorem SpaceGraphEquiv.equivariant_coe (e : SpaceGraphEquiv hG₁ hG₂) (v : V₁) (lam : Λ₁) :
    (e.graphIso (hG₁.translateVertex lam v) : EuclideanSpace ℝ (Fin d₂)) =
      (e.graphIso v : EuclideanSpace ℝ (Fin d₂)) +
        e.linearEquiv (lam : EuclideanSpace ℝ (Fin d₁)) := by
  rw [e.equivariant, hG₂.coe_translateVertex, e.linearEquiv_def,
    latticeIsoLinearEquiv_apply_mem]

/-- Under a space-graph equivalence, every vertex of the target space graph decomposes uniquely
as the `e.latticeIso lam`-translate of the image `e.graphIso v` of a unit-cell vertex `v`. -/
theorem SpaceGraphEquiv.existsUnique_unitCell_translate_image
    (e : SpaceGraphEquiv hG₁ hG₂) {Y₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    (hY₁ : IsFundamentalDomain Λ₁ Y₁) (w : V₂) :
    ∃! p : unitCell V₁ Y₁ × Λ₁,
      w = hG₂.translateVertex (e.latticeIso p.2) (e.graphIso p.1.1) := by
  obtain ⟨p, hp, huniq⟩ := hG₁.existsUnique_unitCell_translate hY₁ (e.graphIso.symm w)
  refine ⟨p, ?_, ?_⟩
  · have h := congrArg e.graphIso hp
    rw [RelIso.apply_symm_apply, e.equivariant] at h
    exact h
  · intro q hq
    apply huniq
    apply e.graphIso.injective
    rw [RelIso.apply_symm_apply, e.equivariant]
    exact hq

/-- Under a space-graph equivalence `e`, every vertex of the target space graph can be written
as `hG₂.translateVertex (e.latticeIso lam) (e.graphIso v)` for some `v ∈ unitCell V₁ Y₁` and
`lam : Λ₁`. -/
theorem SpaceGraphEquiv.exists_unitCell_translate_image
    (e : SpaceGraphEquiv hG₁ hG₂) {Y₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    (hY₁ : IsFundamentalDomain Λ₁ Y₁) (w : V₂) :
    ∃ v ∈ unitCell V₁ Y₁, ∃ lam : Λ₁,
      w = hG₂.translateVertex (e.latticeIso lam) (e.graphIso v) := by
  obtain ⟨⟨⟨v, hv⟩, lam⟩, hw, _⟩ := e.existsUnique_unitCell_translate_image hY₁ w
  exact ⟨v, hv, lam, hw⟩

/-- A space-graph equivalence induces a bijection between orbit quotients. -/
def SpaceGraphEquiv.quotientEquiv (e : SpaceGraphEquiv hG₁ hG₂) :
    Quotient (orbitSetoid Λ₁ V₁) ≃ Quotient (orbitSetoid Λ₂ V₂) where
  toFun := Quotient.map' e.graphIso fun v w hvw ↦ by
    obtain ⟨lam, hlam, hw⟩ := orbitSetoid_rel_iff.mp hvw
    have hw' : w = hG₁.translateVertex ⟨lam, hlam⟩ v := Subtype.ext hw
    rw [hw', e.equivariant]
    exact ⟨(e.latticeIso ⟨lam, hlam⟩).1, (e.latticeIso ⟨lam, hlam⟩).2, rfl⟩
  invFun := Quotient.map' e.symm.graphIso fun v w hvw ↦ by
    obtain ⟨lam, hlam, hw⟩ := orbitSetoid_rel_iff.mp hvw
    have hw' : w = hG₂.translateVertex ⟨lam, hlam⟩ v := Subtype.ext hw
    rw [hw', e.symm.equivariant]
    exact ⟨(e.symm.latticeIso ⟨lam, hlam⟩).1, (e.symm.latticeIso ⟨lam, hlam⟩).2, rfl⟩
  left_inv := fun q ↦ Quotient.inductionOn q fun v ↦ by
    change Quotient.mk (orbitSetoid Λ₁ V₁) (e.graphIso.symm (e.graphIso v)) = _
    rw [RelIso.symm_apply_apply]
  right_inv := fun q ↦ Quotient.inductionOn q fun w ↦ by
    change Quotient.mk (orbitSetoid Λ₂ V₂) (e.graphIso (e.graphIso.symm w)) = _
    rw [RelIso.apply_symm_apply]

/-- Application of `SpaceGraphEquiv.quotientEquiv` on a quotient class. -/
@[simp]
theorem SpaceGraphEquiv.quotientEquiv_mk (e : SpaceGraphEquiv hG₁ hG₂) (v : V₁) :
    e.quotientEquiv (Quotient.mk (orbitSetoid Λ₁ V₁) v) =
      Quotient.mk (orbitSetoid Λ₂ V₂) (e.graphIso v) := by
  rfl

end SpaceGraphEquivSection

end Papers.arxiv_2609_14209
