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

public import Mathlib.LinearAlgebra.Projection
public import Papers.arxiv_2609_14209.CrystalExamples
public import Papers.arxiv_2609_14209.LocalInvariant

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Aperiodic Graphs, Finite Local Complexity, and Cut-and-Project Lifts

This module extends the local Pauli-supported invariant framework beyond lattice-periodic crystal
graphs to aperiodic and quasicrystalline graphs under standard Lean axioms:

- **Aperiodic embedded graphs**: `IsAperiodic` for simple graphs embedded in
  `EuclideanSpace ℝ (Fin d)`, together with the fact that no `Λ`-space graph in positive
  ambient dimension is aperiodic (`not_isAperiodic_of_spaceGraph`, `not_isAperiodic_squareGraph`).
- **Rooted neighborhood equivalence**: `RootedHopEquiv`, `rootedHopSetoid`, and the quotient
  `RootedNeighborhoodClasses` of rooted $h$-hop isomorphism classes $\mathcal{N}_h(G)$, with
  translation invariance in space graphs and invariance of `localRootSet`.
- **Finite local complexity (FLC)**: `HasFiniteLocalComplexity`, proved for every space graph
  (`hasFiniteLocalComplexity_of_spaceGraph`), together with the well-defined class assignment
  `rootSetOfClass` and finiteness of both the family of local root sets
  (`finite_range_localRootSet_of_flc`) and the global root set (`finite_globalRootSet_of_flc`).
- **Infinite aperiodic FLC witness**: the broken integer line `brokenLineGraph` on `ℤ ⊂ ℝ¹`
  (obtained by deleting the single edge between `0` and `1`), verified to be infinite, aperiodic,
  locally finite, and of finite local complexity.
- **Cut-and-project lifts**: complementary projections `projParallel` and `projPerp`, the
  cut-and-project point set `cutAndProjectSet`, the injectivity criterion
  `injOn_projParallel_iff`, and a concrete 2D-to-1D irrational-slope witness projecting `ℤ²`
  onto `ℝ · (1, √2)`.
-/

public section

namespace Papers.arxiv_2609_14209

/-! ### Aperiodic Embedded Graphs -/

section AperiodicGraphs

variable {d : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
variable {V : Set (EuclideanSpace ℝ (Fin d))} {G : SimpleGraph V}

/-- A simple graph `G` embedded on a vertex set `V ⊆ ℝ^d` is aperiodic if it admits no nonzero
global translation symmetry preserving both the vertex set and adjacency. -/
def IsAperiodic {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))} (G : SimpleGraph V) : Prop :=
  ¬ ∃ lam : EuclideanSpace ℝ (Fin d),
    lam ≠ 0 ∧ (fun x ↦ x + lam) '' V = V ∧
      ∀ (u v : V) (hu : (u : EuclideanSpace ℝ (Fin d)) + lam ∈ V)
        (hv : (v : EuclideanSpace ℝ (Fin d)) + lam ∈ V),
        G.Adj u v ↔
          G.Adj ⟨(u : EuclideanSpace ℝ (Fin d)) + lam, hu⟩
            ⟨(v : EuclideanSpace ℝ (Fin d)) + lam, hv⟩

/-- Defining characterization of `IsAperiodic`. -/
theorem isAperiodic_def {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))} (G : SimpleGraph V) :
    IsAperiodic G ↔
      ¬ ∃ lam : EuclideanSpace ℝ (Fin d),
        lam ≠ 0 ∧ (fun x ↦ x + lam) '' V = V ∧
          ∀ (u v : V) (hu : (u : EuclideanSpace ℝ (Fin d)) + lam ∈ V)
            (hv : (v : EuclideanSpace ℝ (Fin d)) + lam ∈ V),
            G.Adj u v ↔
              G.Adj ⟨(u : EuclideanSpace ℝ (Fin d)) + lam, hu⟩
                ⟨(v : EuclideanSpace ℝ (Fin d)) + lam, hv⟩ :=
  Iff.rfl

/-- In any positive ambient dimension `0 < d`, no `Λ`-space graph is aperiodic because every
full-rank lattice contains a nonzero translation vector. -/
theorem not_isAperiodic_of_spaceGraph (hd : 0 < d) (hG : IsSpaceGraph Λ G) :
    ¬ IsAperiodic G := by
  obtain ⟨b, hb⟩ := isFullLattice_iff.mp hG.isLattice
  let i₀ : Fin d := ⟨0, hd⟩
  have hmem : b i₀ ∈ Λ := by
    rw [hb]
    exact Submodule.subset_span (Set.mem_range_self i₀)
  rw [isAperiodic_def, not_not]
  exact ⟨b i₀, b.ne_zero i₀, hG.vertex_trans (b i₀) hmem,
    fun u v hu hv ↦ hG.edge_trans u v (b i₀) hmem hu hv⟩

/-- The planar square-lattice graph is not aperiodic. -/
theorem not_isAperiodic_squareGraph : ¬ IsAperiodic squareGraph :=
  not_isAperiodic_of_spaceGraph (by decide : 0 < 2) isSpaceGraph_square

end AperiodicGraphs

/-! ### Rooted Hop-Neighborhood Equivalence Classes -/

section RootedNeighborhoods

variable {V : Type*} {G : SimpleGraph V}

/-- Two vertices `v` and `w` of a simple graph `G` are rooted `h`-hop equivalent if there is a
graph isomorphism between the induced subgraphs on their closed `h`-hop balls sending `v` to
`w`. -/
def RootedHopEquiv {V : Type*} (G : SimpleGraph V) (h : ℕ) (v w : V) : Prop :=
  ∃ φ : G.induce (hopBall G h v) ≃g G.induce (hopBall G h w),
    φ ⟨v, mem_hopBall_self G h v⟩ = ⟨w, mem_hopBall_self G h w⟩

/-- Defining characterization of `RootedHopEquiv`. -/
theorem rootedHopEquiv_def (G : SimpleGraph V) (h : ℕ) (v w : V) :
    RootedHopEquiv G h v w ↔
      ∃ φ : G.induce (hopBall G h v) ≃g G.induce (hopBall G h w),
        φ ⟨v, mem_hopBall_self G h v⟩ = ⟨w, mem_hopBall_self G h w⟩ :=
  Iff.rfl

/-- Rooted `h`-hop equivalence is reflexive. -/
theorem rootedHopEquiv_refl (G : SimpleGraph V) (h : ℕ) (v : V) :
    RootedHopEquiv G h v v :=
  ⟨SimpleGraph.Iso.refl, rfl⟩

/-- Rooted `h`-hop equivalence is symmetric. -/
theorem rootedHopEquiv_symm {h : ℕ} {v w : V} (hvw : RootedHopEquiv G h v w) :
    RootedHopEquiv G h w v := by
  obtain ⟨φ, hφ⟩ := hvw
  exact ⟨φ.symm, by rw [← hφ, RelIso.symm_apply_apply]⟩

/-- Rooted `h`-hop equivalence is transitive. -/
theorem rootedHopEquiv_trans {h : ℕ} {u v w : V} (huv : RootedHopEquiv G h u v)
    (hvw : RootedHopEquiv G h v w) : RootedHopEquiv G h u w := by
  obtain ⟨φ₁, hφ₁⟩ := huv
  obtain ⟨φ₂, hφ₂⟩ := hvw
  exact ⟨φ₁.trans φ₂, by simp only [RelIso.trans_apply, hφ₁, hφ₂]⟩

/-- Rooted `h`-hop equivalence is an equivalence relation on the vertex set of `G`. -/
theorem rootedHopEquiv_equivalence (G : SimpleGraph V) (h : ℕ) :
    Equivalence (RootedHopEquiv G h) :=
  ⟨rootedHopEquiv_refl G h, fun h ↦ rootedHopEquiv_symm h,
    fun h₁ h₂ ↦ rootedHopEquiv_trans h₁ h₂⟩

/-- The setoid on `V` identifying vertices with rooted-isomorphic closed `h`-hop neighborhoods. -/
def rootedHopSetoid {V : Type*} (G : SimpleGraph V) (h : ℕ) : Setoid V where
  r := RootedHopEquiv G h
  iseqv := rootedHopEquiv_equivalence G h

/-- Defining characterization of the relation in `rootedHopSetoid`. -/
theorem rootedHopSetoid_rel_iff (G : SimpleGraph V) (h : ℕ) (v w : V) :
    (rootedHopSetoid G h).r v w ↔ RootedHopEquiv G h v w :=
  Iff.rfl

/-- Two vertices represent the same class in `RootedNeighborhoodClasses G h` if and only if they
are rooted `h`-hop equivalent. -/
theorem quotient_mk_rootedHopSetoid_eq_iff (G : SimpleGraph V) (h : ℕ) {v w : V} :
    Quotient.mk (rootedHopSetoid G h) v = Quotient.mk (rootedHopSetoid G h) w ↔
      RootedHopEquiv G h v w :=
  Quotient.eq (r := rootedHopSetoid G h)

/-- The set $\mathcal{N}_h(G)$ of rooted isomorphism classes of closed $h$-hop neighborhoods in
`G`. -/
abbrev RootedNeighborhoodClasses {V : Type*} (G : SimpleGraph V) (h : ℕ) : Type _ :=
  Quotient (rootedHopSetoid G h)

/-- In any `Λ`-space graph, every vertex is rooted `h`-hop equivalent to each of its lattice
translates. -/
theorem rootedHopEquiv_translateVertex {d : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    {U : Set (EuclideanSpace ℝ (Fin d))} {H : SimpleGraph U}
    (hH : IsSpaceGraph Λ H) (lam : Λ) (h : ℕ) (v : U) :
    RootedHopEquiv H h v (hH.translateVertex lam v) :=
  ⟨translateInduceHopBall hH lam h v, translateInduceHopBall_root hH lam h v⟩

/-- Rooted `h`-hop equivalent vertices have identical canonical local Pauli root sets. -/
theorem localRootSet_eq_of_rootedHopEquiv {h : ℕ} {v w : V}
    (hvw : RootedHopEquiv G h v w)
    (hfv : (hopBall G h v).Finite) (hfw : (hopBall G h w).Finite) :
    localRootSet G h v hfv = localRootSet G h w hfw := by
  obtain ⟨φ, hφ⟩ := hvw
  exact localRootSet_eq_of_rootedIso φ hφ

end RootedNeighborhoods

/-! ### Finite Local Complexity and Finiteness of Local Root Sets -/

section FiniteLocalComplexity

variable {V : Type*} {G : SimpleGraph V}

/-- A simple graph `G` has finite local complexity (FLC) if for every hop radius `h : ℕ` there
are only finitely many rooted isomorphism classes of closed `h`-hop neighborhoods. -/
def HasFiniteLocalComplexity {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ h : ℕ, Finite (RootedNeighborhoodClasses G h)

/-- Defining characterization of `HasFiniteLocalComplexity`. -/
theorem hasFiniteLocalComplexity_def (G : SimpleGraph V) :
    HasFiniteLocalComplexity G ↔ ∀ h : ℕ, Finite (RootedNeighborhoodClasses G h) :=
  Iff.rfl

/-- Every `Λ`-space graph has finite local complexity, since its finite orbit quotient surjects
onto the rooted `h`-hop neighborhood classes for every radius `h`. -/
theorem hasFiniteLocalComplexity_of_spaceGraph {d : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    {U : Set (EuclideanSpace ℝ (Fin d))} {H : SimpleGraph U}
    (hH : IsSpaceGraph Λ H) : HasFiniteLocalComplexity H := by
  intro h
  have := hH.finite_quotient
  let f : Quotient (orbitSetoid Λ U) → RootedNeighborhoodClasses H h :=
    Quotient.lift (fun v : U ↦ Quotient.mk (rootedHopSetoid H h) v) fun v w hvw ↦ by
      obtain ⟨lam, hlam, hEq⟩ := orbitSetoid_rel_iff.mp hvw
      have hw : w = hH.translateVertex ⟨lam, hlam⟩ v :=
        Subtype.ext (hEq.trans (hH.coe_translateVertex ⟨lam, hlam⟩ v).symm)
      rw [quotient_mk_rootedHopSetoid_eq_iff, hw]
      exact rootedHopEquiv_translateVertex hH ⟨lam, hlam⟩ h v
  have hf_surj : Function.Surjective f := fun q ↦
    Quotient.inductionOn q fun v ↦ ⟨Quotient.mk (orbitSetoid Λ U) v, rfl⟩
  exact Finite.of_surjective f hf_surj

/-- The planar square-lattice graph has finite local complexity. -/
theorem hasFiniteLocalComplexity_squareGraph : HasFiniteLocalComplexity squareGraph :=
  hasFiniteLocalComplexity_of_spaceGraph isSpaceGraph_square

/-- The well-defined assignment sending each rooted `h`-hop neighborhood class in
`RootedNeighborhoodClasses G h` to its common local Pauli root set `localRootSet`. -/
noncomputable def rootSetOfClass (G : SimpleGraph V) (h : ℕ)
    (hf : ∀ v : V, (hopBall G h v).Finite) :
    RootedNeighborhoodClasses G h → Finset PauliString :=
  Quotient.lift (fun v : V ↦ localRootSet G h v (hf v)) fun v w hvw ↦
    localRootSet_eq_of_rootedHopEquiv hvw (hf v) (hf w)

/-- Evaluation of `rootSetOfClass` on the equivalence class of a vertex `v`. -/
@[simp]
theorem rootSetOfClass_mk (G : SimpleGraph V) (h : ℕ)
    (hf : ∀ v : V, (hopBall G h v).Finite) (v : V) :
    rootSetOfClass G h hf (Quotient.mk (rootedHopSetoid G h) v) =
      localRootSet G h v (hf v) := by
  rfl

/-- The image of `rootSetOfClass` coincides with the set of all local root sets across `V`. -/
theorem range_rootSetOfClass (G : SimpleGraph V) (h : ℕ)
    (hf : ∀ v : V, (hopBall G h v).Finite) :
    Set.range (rootSetOfClass G h hf) =
      Set.range (fun v : V ↦ localRootSet G h v (hf v)) := by
  ext R
  simp only [Set.mem_range]
  constructor
  · rintro ⟨q, rfl⟩
    exact Quotient.inductionOn q fun v ↦ ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨Quotient.mk (rootedHopSetoid G h) v, rfl⟩

/-- If `G` has finite local complexity and finite `h`-hop balls, then only finitely many distinct
local Pauli root sets occur across all vertices of `G`. -/
theorem finite_range_localRootSet_of_flc (hflc : HasFiniteLocalComplexity G) (h : ℕ)
    (hf : ∀ v : V, (hopBall G h v).Finite) :
    (Set.range (fun v : V ↦ localRootSet G h v (hf v))).Finite := by
  have : Finite (RootedNeighborhoodClasses G h) := hflc h
  rw [← range_rootSetOfClass G h hf]
  exact Set.finite_range (rootSetOfClass G h hf)

/-- Corollary: if `G` has finite local complexity and finite `h`-hop balls, then its global
Pauli root set is finite. -/
theorem finite_globalRootSet_of_flc (hflc : HasFiniteLocalComplexity G) (h : ℕ)
    (hf : ∀ v : V, (hopBall G h v).Finite) :
    (globalRootSet G h hf).Finite := by
  have hEq : globalRootSet G h hf =
      ⋃ R ∈ Set.range (fun v : V ↦ localRootSet G h v (hf v)), (R : Set PauliString) := by
    ext s
    simp only [mem_globalRootSet_iff, Set.mem_iUnion, Set.mem_range, Finset.mem_coe, exists_prop]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨localRootSet G h v (hf v), ⟨v, rfl⟩, hv⟩,
      fun ⟨_, ⟨v, rfl⟩, hv⟩ ↦ ⟨v, hv⟩⟩
  rw [hEq]
  exact (finite_range_localRootSet_of_flc hflc h hf).biUnion fun R _ ↦ R.finite_toSet

end FiniteLocalComplexity

/-! ### Concrete Infinite Aperiodic FLC Witness: Broken Integer Line -/

section BrokenLineWitness

/-- The embedded integer point `(n) ∈ ℝ¹`. -/
def brokenLinePt (n : ℤ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(n : ℝ)]

/-- Coordinate evaluation of `brokenLinePt`. -/
@[simp]
theorem brokenLinePt_apply (n : ℤ) : brokenLinePt n 0 = (n : ℝ) := by
  rfl

/-- Every integer point `brokenLinePt n` belongs to `intLattice1D`. -/
theorem brokenLinePt_mem_intLattice1D (n : ℤ) : brokenLinePt n ∈ intLattice1D := by
  have hEq : brokenLinePt n = n • stdBasis1 0 := by
    ext i
    fin_cases i
    simp [zsmul_eq_mul]
  rw [hEq, intLattice1D_def]
  exact Submodule.smul_mem _ n (Submodule.subset_span (Set.mem_range_self 0))

/-- A point of `ℝ¹` belongs to `intLattice1D` if and only if it is `brokenLinePt n` for some
integer `n`. -/
theorem mem_intLattice1D_iff_exists_brokenLinePt (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ intLattice1D ↔ ∃ n : ℤ, x = brokenLinePt n := by
  constructor
  · intro hx
    rw [intLattice1D_def, Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    refine ⟨c 0, ?_⟩
    ext i
    fin_cases i
    simp [zsmul_eq_mul]
  · rintro ⟨n, rfl⟩
    exact brokenLinePt_mem_intLattice1D n

/-- The vertex set `ℤ ⊂ ℝ¹` of the broken-line graph. -/
noncomputable def brokenLineVertices : Set (EuclideanSpace ℝ (Fin 1)) :=
  (intLattice1D : Set (EuclideanSpace ℝ (Fin 1)))

/-- Membership characterization for `brokenLineVertices`. -/
@[simp]
theorem mem_brokenLineVertices_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ brokenLineVertices ↔ x ∈ intLattice1D := by
  rfl

/-- The broken-line vertex at integer coordinate `n`. -/
def brokenLineVertex (n : ℤ) : brokenLineVertices :=
  ⟨brokenLinePt n, (mem_brokenLineVertices_iff _).mpr (brokenLinePt_mem_intLattice1D n)⟩

/-- Underlying ambient point of `brokenLineVertex n`. -/
@[simp]
theorem coe_brokenLineVertex (n : ℤ) :
    (brokenLineVertex n : EuclideanSpace ℝ (Fin 1)) = brokenLinePt n := by
  rfl

/-- Equality of broken-line vertices is equivalent to equality of their integer coordinates. -/
@[simp]
theorem brokenLineVertex_eq_iff (m n : ℤ) :
    brokenLineVertex m = brokenLineVertex n ↔ m = n := by
  constructor
  · intro h
    have h0 := congrArg (fun v : brokenLineVertices ↦ v.1 0) h
    simp only [coe_brokenLineVertex, brokenLinePt_apply] at h0
    exact Int.cast_injective h0
  · rintro rfl
    rfl

/-- Every vertex of `brokenLineVertices` has the form `brokenLineVertex n` for some `n : ℤ`. -/
theorem exists_eq_brokenLineVertex (v : brokenLineVertices) :
    ∃ n : ℤ, v = brokenLineVertex n := by
  obtain ⟨n, hn⟩ := (mem_intLattice1D_iff_exists_brokenLinePt v.1).mp v.2
  exact ⟨n, Subtype.ext hn⟩

private noncomputable def brokenLineCoord (v : brokenLineVertices) : ℤ :=
  (exists_eq_brokenLineVertex v).choose

private theorem brokenLineVertex_coord (v : brokenLineVertices) :
    brokenLineVertex (brokenLineCoord v) = v :=
  (exists_eq_brokenLineVertex v).choose_spec.symm

private theorem brokenLineCoord_vertex (n : ℤ) :
    brokenLineCoord (brokenLineVertex n) = n :=
  (brokenLineVertex_eq_iff _ _).mp (brokenLineVertex_coord (brokenLineVertex n))

/-- The vertex set of the broken-line graph is infinite. -/
theorem infinite_brokenLineVertices : brokenLineVertices.Infinite := by
  have hinj : Function.Injective brokenLinePt := fun m n h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
    simp only [brokenLinePt_apply] at h0
    exact Int.cast_injective h0
  exact Set.infinite_of_injective_forall_mem hinj brokenLinePt_mem_intLattice1D

/-- The broken-line graph on `ℤ ⊂ ℝ¹`, with edges between consecutive integers `(n, n + 1)`
for all `n ≠ 0` (removing the single edge between `0` and `1`). -/
def brokenLineGraph : SimpleGraph brokenLineVertices where
  Adj u v :=
    |u.1 0 - v.1 0| = 1 ∧ ¬ ((u.1 0 = 0 ∧ v.1 0 = 1) ∨ (u.1 0 = 1 ∧ v.1 0 = 0))
  symm := ⟨fun _ _ ⟨hdist, hcut⟩ ↦
    ⟨by rwa [abs_sub_comm],
      fun h ↦ hcut (h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩))⟩⟩
  loopless := ⟨fun _ ⟨hdist, _⟩ ↦ by simp at hdist⟩

/-- Adjacency characterization for `brokenLineGraph` in ambient coordinates. -/
theorem brokenLineGraph_adj_iff (u v : brokenLineVertices) :
    brokenLineGraph.Adj u v ↔
      |u.1 0 - v.1 0| = 1 ∧ ¬ ((u.1 0 = 0 ∧ v.1 0 = 1) ∨ (u.1 0 = 1 ∧ v.1 0 = 0)) :=
  Iff.rfl

/-- Adjacency characterization for `brokenLineGraph` in integer coordinates. -/
theorem brokenLineGraph_adj_vertex_iff (m n : ℤ) :
    brokenLineGraph.Adj (brokenLineVertex m) (brokenLineVertex n) ↔
      (n = m + 1 ∧ m ≠ 0) ∨ (m = n + 1 ∧ n ≠ 0) := by
  rw [brokenLineGraph_adj_iff]
  simp only [coe_brokenLineVertex, brokenLinePt_apply]
  have habs : (|(m : ℝ) - (n : ℝ)| = 1) ↔ (|m - n| = (1 : ℤ)) := by
    have h : |(m : ℝ) - (n : ℝ)| = ((|m - n| : ℤ) : ℝ) := by push_cast; rfl
    rw [h]
    exact ⟨fun h' ↦ by exact_mod_cast h', fun h' ↦ by exact_mod_cast h'⟩
  have hcast :
      (((m : ℝ) = 0 ∧ (n : ℝ) = 1) ∨ ((m : ℝ) = 1 ∧ (n : ℝ) = 0)) ↔
        ((m = 0 ∧ n = 1) ∨ (m = 1 ∧ n = 0)) := by
    norm_cast
  rw [habs, hcast]
  rcases le_or_gt 0 (m - n) with hmn | hmn <;>
    simp only [abs_of_nonneg, abs_of_neg, hmn] <;>
    omega

private theorem brokenLineGraph_uniqueNeighbor_iff (m : ℤ) :
    (∀ w₁ w₂, brokenLineGraph.Adj (brokenLineVertex m) w₁ →
      brokenLineGraph.Adj (brokenLineVertex m) w₂ → w₁ = w₂) ↔ m = 0 ∨ m = 1 := by
  constructor
  · intro huniq
    by_contra hne
    push Not at hne
    have hleft : brokenLineGraph.Adj (brokenLineVertex m) (brokenLineVertex (m - 1)) :=
      (brokenLineGraph_adj_vertex_iff m (m - 1)).mpr (Or.inr ⟨by omega, by omega⟩)
    have hright : brokenLineGraph.Adj (brokenLineVertex m) (brokenLineVertex (m + 1)) :=
      (brokenLineGraph_adj_vertex_iff m (m + 1)).mpr (Or.inl ⟨rfl, hne.1⟩)
    have hmEq : m - 1 = m + 1 := (brokenLineVertex_eq_iff _ _).mp (huniq _ _ hleft hright)
    omega
  · rintro (rfl | rfl) w₁ w₂ h₁ h₂
    · obtain ⟨n₁, rfl⟩ := exists_eq_brokenLineVertex w₁
      obtain ⟨n₂, rfl⟩ := exists_eq_brokenLineVertex w₂
      have := (brokenLineGraph_adj_vertex_iff 0 n₁).mp h₁
      have := (brokenLineGraph_adj_vertex_iff 0 n₂).mp h₂
      exact congrArg brokenLineVertex (by omega)
    · obtain ⟨n₁, rfl⟩ := exists_eq_brokenLineVertex w₁
      obtain ⟨n₂, rfl⟩ := exists_eq_brokenLineVertex w₂
      have := (brokenLineGraph_adj_vertex_iff 1 n₁).mp h₁
      have := (brokenLineGraph_adj_vertex_iff 1 n₂).mp h₂
      exact congrArg brokenLineVertex (by omega)

/-- The broken-line graph is aperiodic: `0` and `1` are its unique degree-`1` vertices, so any
global translation symmetry must fix `{0, 1}` and therefore be zero. -/
theorem isAperiodic_brokenLineGraph : IsAperiodic brokenLineGraph := by
  rw [isAperiodic_def]
  rintro ⟨lam, hlam_ne, hvtrans, hetrans⟩
  have hlam_mem : lam ∈ brokenLineVertices := by
    have h0lam : (0 : EuclideanSpace ℝ (Fin 1)) + lam ∈ brokenLineVertices := by
      rw [← hvtrans]
      exact ⟨0, intLattice1D.zero_mem, rfl⟩
    simpa only [zero_add] using h0lam
  obtain ⟨k, hk⟩ := (mem_intLattice1D_iff_exists_brokenLinePt lam).mp hlam_mem
  have hk_ne : k ≠ 0 := fun hk0 ↦ hlam_ne (by ext i; fin_cases i; simp [hk, hk0])
  have hadd : ∀ m : ℤ, (brokenLineVertex m : EuclideanSpace ℝ (Fin 1)) + lam =
      brokenLinePt (m + k) := fun m ↦ by ext i; fin_cases i; simp [hk]
  have hadj_shift : ∀ m n : ℤ,
      brokenLineGraph.Adj (brokenLineVertex m) (brokenLineVertex n) ↔
        brokenLineGraph.Adj (brokenLineVertex (m + k)) (brokenLineVertex (n + k)) := fun m n ↦ by
    have hm : (brokenLineVertex m : EuclideanSpace ℝ (Fin 1)) + lam ∈ brokenLineVertices := by
      rw [hadd m]; exact brokenLinePt_mem_intLattice1D (m + k)
    have hn : (brokenLineVertex n : EuclideanSpace ℝ (Fin 1)) + lam ∈ brokenLineVertices := by
      rw [hadd n]; exact brokenLinePt_mem_intLattice1D (n + k)
    have hEq := hetrans (brokenLineVertex m) (brokenLineVertex n) hm hn
    have hvm : (⟨_, hm⟩ : brokenLineVertices) = brokenLineVertex (m + k) := Subtype.ext (hadd m)
    have hvn : (⟨_, hn⟩ : brokenLineVertices) = brokenLineVertex (n + k) := Subtype.ext (hadd n)
    rwa [hvm, hvn] at hEq
  have hpres : ∀ m : ℤ, (m = 0 ∨ m = 1) → m + k = 0 ∨ m + k = 1 := fun m hm ↦ by
    rw [← brokenLineGraph_uniqueNeighbor_iff] at hm ⊢
    intro w₁ w₂ h₁ h₂
    obtain ⟨n₁, rfl⟩ := exists_eq_brokenLineVertex w₁
    obtain ⟨n₂, rfl⟩ := exists_eq_brokenLineVertex w₂
    have h₁' : brokenLineGraph.Adj (brokenLineVertex m) (brokenLineVertex (n₁ - k)) := by
      rw [hadj_shift m (n₁ - k), sub_add_cancel]; exact h₁
    have h₂' : brokenLineGraph.Adj (brokenLineVertex m) (brokenLineVertex (n₂ - k)) := by
      rw [hadj_shift m (n₂ - k), sub_add_cancel]; exact h₂
    have hsub : n₁ - k = n₂ - k := (brokenLineVertex_eq_iff _ _).mp (hm _ _ h₁' h₂')
    exact congrArg brokenLineVertex (by omega)
  have h0k := hpres 0 (Or.inl rfl)
  have h1k := hpres 1 (Or.inr rfl)
  omega

/-- Every vertex of `brokenLineGraph` has at most two neighbors, so `brokenLineGraph` is locally
finite. -/
theorem locallyFinite_brokenLineGraph (v : brokenLineVertices) :
    (brokenLineGraph.neighborSet v).Finite := by
  obtain ⟨m, rfl⟩ := exists_eq_brokenLineVertex v
  have hfin : ({brokenLineVertex (m + 1), brokenLineVertex (m - 1)} :
      Set brokenLineVertices).Finite := (Set.finite_singleton _).insert _
  refine hfin.subset fun w hw ↦ ?_
  obtain ⟨n, rfl⟩ := exists_eq_brokenLineVertex w
  have hadj :=
    (brokenLineGraph_adj_vertex_iff m n).mp ((brokenLineGraph.mem_neighborSet _ _).mp hw)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, brokenLineVertex_eq_iff]
  omega

/-- Every closed `h`-hop ball in `brokenLineGraph` is finite. -/
theorem finite_hopBall_brokenLineGraph (h : ℕ) (v : brokenLineVertices) :
    (hopBall brokenLineGraph h v).Finite :=
  finite_hopBall_of_locallyFinite locallyFinite_brokenLineGraph h v

private theorem brokenLine_walk_dist_le {u v : brokenLineVertices}
    (p : brokenLineGraph.Walk u v) :
    |v.1 0 - u.1 0| ≤ (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have hstep : |b.1 0 - a.1 0| = 1 := by
      rw [abs_sub_comm]; exact hadj.1
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have htri : |c.1 0 - a.1 0| ≤ |c.1 0 - b.1 0| + |b.1 0 - a.1 0| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (c.1 0 - b.1 0) (b.1 0 - a.1 0)
    linarith

private theorem brokenLine_edist_add_nat {a : ℤ} {k : ℕ}
    (hstep : ∀ j : ℕ, j < k → a + (j : ℤ) ≠ 0) :
    brokenLineGraph.edist (brokenLineVertex a) (brokenLineVertex (a + k)) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadj : brokenLineGraph.Adj (brokenLineVertex (a + (k : ℤ)))
        (brokenLineVertex (a + ((k + 1 : ℕ) : ℤ))) :=
      (brokenLineGraph_adj_vertex_iff _ _).mpr
        (Or.inl ⟨by push_cast; ring, hstep k (Nat.lt_succ_self k)⟩)
    calc brokenLineGraph.edist (brokenLineVertex a) (brokenLineVertex (a + ((k + 1 : ℕ) : ℤ)))
        ≤ brokenLineGraph.edist (brokenLineVertex a) (brokenLineVertex (a + (k : ℤ))) +
            brokenLineGraph.edist (brokenLineVertex (a + (k : ℤ)))
              (brokenLineVertex (a + ((k + 1 : ℕ) : ℤ))) := SimpleGraph.edist_triangle
      _ = brokenLineGraph.edist (brokenLineVertex a) (brokenLineVertex (a + (k : ℤ))) + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
      _ ≤ (k : ℕ∞) + 1 := add_le_add (ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)) le_rfl
      _ = ((k + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]

private theorem mem_hopBall_brokenLine_of_avoid_cut (h : ℕ) {m : ℤ}
    (havoid : (h : ℤ) + 1 ≤ m ∨ m ≤ -(h : ℤ)) (n : ℤ) :
    brokenLineVertex n ∈ hopBall brokenLineGraph h (brokenLineVertex m) ↔ |n - m| ≤ (h : ℤ) := by
  rw [mem_hopBall_iff]
  constructor
  · intro hmem
    have hne : brokenLineGraph.edist (brokenLineVertex m) (brokenLineVertex n) ≠ ⊤ := by
      rw [SimpleGraph.edist_comm]
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top h) hmem
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    have hlen : p.length ≤ h := Nat.cast_le.mp (hp.trans_le (by rwa [SimpleGraph.edist_comm]))
    have hdist := brokenLine_walk_dist_le p
    simp only [coe_brokenLineVertex, brokenLinePt_apply] at hdist
    have hreal : |(n : ℝ) - (m : ℝ)| ≤ (h : ℝ) := hdist.trans (by exact_mod_cast hlen)
    have hcast : |(n : ℝ) - (m : ℝ)| = ((|n - m| : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast] at hreal
    exact_mod_cast hreal
  · intro hle
    have hbounds : (1 ≤ n ∧ 1 ≤ m) ∨ (n ≤ 0 ∧ m ≤ 0) := by
      rcases le_or_gt 0 (n - m) with hnm | hnm <;>
        simp only [abs_of_nonneg, abs_of_neg, hnm] at hle <;> omega
    rcases le_or_gt n m with hnm | hnm
    · let k : ℕ := (m - n).toNat
      have hk_eq : n + (k : ℤ) = m := by omega
      have hk_le : k ≤ h := by rw [abs_of_nonpos (by omega)] at hle; omega
      rw [← hk_eq]
      exact (brokenLine_edist_add_nat fun j hj ↦ by omega).trans (Nat.cast_le.mpr hk_le)
    · let k : ℕ := (n - m).toNat
      have hk_eq : m + (k : ℤ) = n := by omega
      have hk_le : k ≤ h := by rw [abs_of_pos (by omega)] at hle; omega
      rw [SimpleGraph.edist_comm, ← hk_eq]
      exact (brokenLine_edist_add_nat fun j hj ↦ by omega).trans (Nat.cast_le.mpr hk_le)

private theorem brokenLine_rootedHopEquiv_of_avoid_cut (h : ℕ) {m₁ m₂ : ℤ}
    (h₁ : (h : ℤ) + 1 ≤ m₁ ∨ m₁ ≤ -(h : ℤ)) (h₂ : (h : ℤ) + 1 ≤ m₂ ∨ m₂ ≤ -(h : ℤ)) :
    RootedHopEquiv brokenLineGraph h (brokenLineVertex m₁) (brokenLineVertex m₂) := by
  have hball₁ := mem_hopBall_brokenLine_of_avoid_cut h h₁
  have hball₂ := mem_hopBall_brokenLine_of_avoid_cut h h₂
  have hadj : ∀ {m₀ : ℤ}, ((h : ℤ) + 1 ≤ m₀ ∨ m₀ ≤ -(h : ℤ)) →
      ∀ a b : ℤ, |a - m₀| ≤ (h : ℤ) → |b - m₀| ≤ (h : ℤ) →
      (brokenLineGraph.Adj (brokenLineVertex a) (brokenLineVertex b) ↔ |a - b| = 1) := by
    intro m₀ hm₀ a b ha hb
    have hab : (1 ≤ a ∧ 1 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0) := by
      rcases le_or_gt 0 (a - m₀) with ha' | ha' <;>
        rcases le_or_gt 0 (b - m₀) with hb' | hb' <;>
        simp only [abs_of_nonneg, abs_of_neg, ha', hb'] at ha hb <;> omega
    rw [brokenLineGraph_adj_vertex_iff]
    rcases le_or_gt 0 (a - b) with h' | h' <;>
      simp only [abs_of_nonneg, abs_of_neg, h'] <;> omega
  let φ : brokenLineGraph.induce (hopBall brokenLineGraph h (brokenLineVertex m₁)) ≃g
      brokenLineGraph.induce (hopBall brokenLineGraph h (brokenLineVertex m₂)) :=
    { toFun := fun u ↦ ⟨brokenLineVertex (brokenLineCoord u.1 + (m₂ - m₁)), by
        rw [hball₂]
        have hle : |brokenLineCoord u.1 - m₁| ≤ (h : ℤ) :=
          (hball₁ _).mp (by rw [brokenLineVertex_coord]; exact u.2)
        have hsub : brokenLineCoord u.1 + (m₂ - m₁) - m₂ = brokenLineCoord u.1 - m₁ := by ring
        rwa [hsub]⟩
      invFun := fun w ↦ ⟨brokenLineVertex (brokenLineCoord w.1 + (m₁ - m₂)), by
        rw [hball₁]
        have hle : |brokenLineCoord w.1 - m₂| ≤ (h : ℤ) :=
          (hball₂ _).mp (by rw [brokenLineVertex_coord]; exact w.2)
        have hsub : brokenLineCoord w.1 + (m₁ - m₂) - m₁ = brokenLineCoord w.1 - m₂ := by ring
        rwa [hsub]⟩
      left_inv := fun u ↦ Subtype.ext (by
        simp only [brokenLineCoord_vertex, add_assoc, sub_add_sub_cancel',
          sub_self, add_zero, brokenLineVertex_coord])
      right_inv := fun w ↦ Subtype.ext (by
        simp only [brokenLineCoord_vertex, add_assoc, sub_add_sub_cancel',
          sub_self, add_zero, brokenLineVertex_coord])
      map_rel_iff' := by
        intro u v
        change brokenLineGraph.Adj
            (brokenLineVertex (brokenLineCoord u.1 + (m₂ - m₁)))
            (brokenLineVertex (brokenLineCoord v.1 + (m₂ - m₁))) ↔
          brokenLineGraph.Adj u.1 v.1
        have hu₁ : |brokenLineCoord u.1 - m₁| ≤ (h : ℤ) :=
          (hball₁ _).mp (by rw [brokenLineVertex_coord]; exact u.2)
        have hv₁ : |brokenLineCoord v.1 - m₁| ≤ (h : ℤ) :=
          (hball₁ _).mp (by rw [brokenLineVertex_coord]; exact v.2)
        have hu₂ : |brokenLineCoord u.1 + (m₂ - m₁) - m₂| ≤ (h : ℤ) := by
          have : brokenLineCoord u.1 + (m₂ - m₁) - m₂ = brokenLineCoord u.1 - m₁ := by ring
          rwa [this]
        have hv₂ : |brokenLineCoord v.1 + (m₂ - m₁) - m₂| ≤ (h : ℤ) := by
          have : brokenLineCoord v.1 + (m₂ - m₁) - m₂ = brokenLineCoord v.1 - m₁ := by ring
          rwa [this]
        conv_rhs => rw [← brokenLineVertex_coord u.1, ← brokenLineVertex_coord v.1]
        rw [hadj h₁ _ _ hu₁ hv₁, hadj h₂ _ _ hu₂ hv₂]
        have hdiff : brokenLineCoord u.1 + (m₂ - m₁) - (brokenLineCoord v.1 + (m₂ - m₁)) =
            brokenLineCoord u.1 - brokenLineCoord v.1 := by ring
        rw [hdiff] }
  refine ⟨φ, Subtype.ext ?_⟩
  change brokenLineVertex (brokenLineCoord (brokenLineVertex m₁) + (m₂ - m₁)) =
    brokenLineVertex m₂
  rw [brokenLineCoord_vertex, add_sub_cancel]

/-- The broken-line graph has finite local complexity: for any hop radius `h`, every vertex
outside the finite interval `[-h, h + 1]` is rooted `h`-hop equivalent to either `-h` or
`h + 1`. -/
theorem hasFiniteLocalComplexity_brokenLineGraph :
    HasFiniteLocalComplexity brokenLineGraph := by
  intro h
  let S : Finset ℤ := Finset.Icc (-(h : ℤ)) ((h : ℤ) + 1)
  let f : S → RootedNeighborhoodClasses brokenLineGraph h :=
    fun k ↦ Quotient.mk (rootedHopSetoid brokenLineGraph h) (brokenLineVertex k.1)
  have hf_surj : Function.Surjective f := by
    intro q
    refine Quotient.inductionOn q fun v ↦ ?_
    obtain ⟨m, rfl⟩ := exists_eq_brokenLineVertex v
    by_cases hhi : (h : ℤ) + 1 ≤ m
    · refine ⟨⟨(h : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩, ?_⟩
      exact (quotient_mk_rootedHopSetoid_eq_iff brokenLineGraph h).mpr
        (brokenLine_rootedHopEquiv_of_avoid_cut h (Or.inl le_rfl) (Or.inl hhi))
    · by_cases hlo : m ≤ -(h : ℤ)
      · refine ⟨⟨-(h : ℤ), Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩, ?_⟩
        exact (quotient_mk_rootedHopSetoid_eq_iff brokenLineGraph h).mpr
          (brokenLine_rootedHopEquiv_of_avoid_cut h (Or.inr le_rfl) (Or.inr hlo))
      · exact ⟨⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, rfl⟩
  exact Finite.of_surjective f hf_surj

/-- Application of the FLC finiteness theorem to the infinite aperiodic broken-line graph: only
finitely many local Pauli root sets occur at any fixed hop radius `h`. -/
theorem finite_range_localRootSet_brokenLineGraph (h : ℕ) :
    (Set.range (fun v : brokenLineVertices ↦
      localRootSet brokenLineGraph h v (finite_hopBall_brokenLineGraph h v))).Finite :=
  finite_range_localRootSet_of_flc hasFiniteLocalComplexity_brokenLineGraph h
    (finite_hopBall_brokenLineGraph h)

/-- Application of the FLC finiteness corollary to the infinite aperiodic broken-line graph: its
global Pauli root set at any fixed hop radius `h` is finite. -/
theorem finite_globalRootSet_brokenLineGraph (h : ℕ) :
    (globalRootSet brokenLineGraph h (finite_hopBall_brokenLineGraph h)).Finite :=
  finite_globalRootSet_of_flc hasFiniteLocalComplexity_brokenLineGraph h
    (finite_hopBall_brokenLineGraph h)

end BrokenLineWitness

/-! ### Cut-and-Project Lifts -/

section CutAndProject

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {E_par E_perp : Submodule ℝ E}

/-- Projection $\pi_\parallel : E \to E_\parallel$ onto the physical space along a complementary
internal space $E_\perp$. -/
noncomputable def projParallel (hcompl : IsCompl E_par E_perp) : E →ₗ[ℝ] E_par :=
  E_par.projectionOnto E_perp hcompl

/-- Projection $\pi_\perp : E \to E_\perp$ onto the internal space along a complementary physical
space $E_\parallel$. -/
noncomputable def projPerp (hcompl : IsCompl E_par E_perp) : E →ₗ[ℝ] E_perp :=
  E_perp.projectionOnto E_par hcompl.symm

/-- Defining formula for `projParallel`. -/
theorem projParallel_def (hcompl : IsCompl E_par E_perp) :
    projParallel hcompl = E_par.projectionOnto E_perp hcompl := by
  rfl

/-- Defining formula for `projPerp`. -/
theorem projPerp_def (hcompl : IsCompl E_par E_perp) :
    projPerp hcompl = E_perp.projectionOnto E_par hcompl.symm := by
  rfl

/-- Direct-sum decomposition: every ambient vector equals the sum of its physical-space and
internal-space projections. -/
theorem projParallel_add_projPerp (hcompl : IsCompl E_par E_perp) (x : E) :
    (projParallel hcompl x : E) + (projPerp hcompl x : E) = x := by
  rw [projParallel_def, projPerp_def, Submodule.coe_projectionOnto_apply,
    Submodule.coe_projectionOnto_apply]
  exact Submodule.projection_add_projection_eq_self hcompl x

/-- The cut-and-project set $\mathcal{P}(W) = \{ \pi_\parallel(x) : x \in \Lambda,\ \pi_\perp(x)
\in W \}$ associated with a lattice `Λ`, complementary subspaces `E_par ⊕ E_perp`, and an
internal-space window `W ⊆ E_perp`. -/
def cutAndProjectSet (Λ : Submodule ℤ E) (hcompl : IsCompl E_par E_perp) (W : Set E_perp) :
    Set E_par :=
  { y : E_par | ∃ x ∈ Λ, projPerp hcompl x ∈ W ∧ projParallel hcompl x = y }

/-- Membership characterization for `cutAndProjectSet`. -/
@[simp]
theorem mem_cutAndProjectSet_iff (Λ : Submodule ℤ E) (hcompl : IsCompl E_par E_perp)
    (W : Set E_perp) (y : E_par) :
    y ∈ cutAndProjectSet Λ hcompl W ↔
      ∃ x ∈ Λ, projPerp hcompl x ∈ W ∧ projParallel hcompl x = y :=
  Iff.rfl

/-- Cut-and-project sets are monotone in the internal-space window `W`. -/
theorem cutAndProjectSet_mono (Λ : Submodule ℤ E) (hcompl : IsCompl E_par E_perp)
    {W₁ W₂ : Set E_perp} (hW : W₁ ⊆ W₂) :
    cutAndProjectSet Λ hcompl W₁ ⊆ cutAndProjectSet Λ hcompl W₂ := by
  rintro y ⟨x, hx, hperp, hpar⟩
  exact ⟨x, hx, hW hperp, hpar⟩

/-- The physical-space projection $\pi_\parallel$ is injective on the lattice `Λ` if and only if
`Λ` intersects the internal space `E_perp` trivially. -/
theorem injOn_projParallel_iff (Λ : Submodule ℤ E) (hcompl : IsCompl E_par E_perp) :
    Set.InjOn (projParallel hcompl) (Λ : Set E) ↔ ∀ x ∈ Λ, x ∈ E_perp → x = 0 := by
  constructor
  · intro hinj x hx hperp
    have h0 : projParallel hcompl x = 0 := by
      rw [projParallel_def]
      exact (Submodule.projectionOnto_apply_eq_zero_iff hcompl).mpr hperp
    exact hinj hx Λ.zero_mem (h0.trans (map_zero _).symm)
  · intro h x hx y hy hxy
    have hsub : projParallel hcompl (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hperp : x - y ∈ E_perp := by
      rw [projParallel_def] at hsub
      exact (Submodule.projectionOnto_apply_eq_zero_iff hcompl).mp hsub
    exact sub_eq_zero.mp (h (x - y) (Λ.sub_mem hx hy) hperp)

end CutAndProject

/-! ### Concrete 2D-to-1D Irrational-Slope Cut-and-Project Witness -/

section IrrationalSlopeWitness

/-- Direction vector `(1, √2)` spanning the physical line in `ℝ²`. -/
noncomputable def irrationalParVec : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℝ), Real.sqrt 2]

/-- Direction vector `(-√2, 1)` spanning the orthogonal internal line in `ℝ²`. -/
noncomputable def irrationalPerpVec : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sqrt 2, (1 : ℝ)]

/-- First coordinate of `irrationalParVec`. -/
@[simp]
theorem irrationalParVec_apply_zero : irrationalParVec 0 = 1 := by
  rfl

/-- Second coordinate of `irrationalParVec`. -/
@[simp]
theorem irrationalParVec_apply_one : irrationalParVec 1 = Real.sqrt 2 := by
  rfl

/-- First coordinate of `irrationalPerpVec`. -/
@[simp]
theorem irrationalPerpVec_apply_zero : irrationalPerpVec 0 = -Real.sqrt 2 := by
  rfl

/-- Second coordinate of `irrationalPerpVec`. -/
@[simp]
theorem irrationalPerpVec_apply_one : irrationalPerpVec 1 = 1 := by
  rfl

/-- The one-dimensional physical space `E_∥ = ℝ · (1, √2)` inside `ℝ²`. -/
noncomputable def irrationalParSpace : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ ({irrationalParVec} : Set (EuclideanSpace ℝ (Fin 2)))

/-- The one-dimensional internal space `E_⊥ = ℝ · (-√2, 1)` inside `ℝ²`. -/
noncomputable def irrationalPerpSpace : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ ({irrationalPerpVec} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Defining equation for `irrationalParSpace`. -/
theorem irrationalParSpace_def :
    irrationalParSpace =
      Submodule.span ℝ ({irrationalParVec} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- Defining equation for `irrationalPerpSpace`. -/
theorem irrationalPerpSpace_def :
    irrationalPerpSpace =
      Submodule.span ℝ ({irrationalPerpVec} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- The physical line `ℝ · (1, √2)` and internal line `ℝ · (-√2, 1)` are complementary subspaces
of `ℝ²`. -/
theorem isCompl_irrationalSlope : IsCompl irrationalParSpace irrationalPerpSpace := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [isCompl_iff]
  constructor
  · rw [Submodule.disjoint_def]
    intro x hpar hperp
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hpar
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hperp
    have h0 : a * 1 = b * (-Real.sqrt 2) := by
      have := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (ha.trans hb.symm)
      simpa [PiLp.smul_apply, smul_eq_mul] using this
    have h1 : a * Real.sqrt 2 = b * 1 := by
      have := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) (ha.trans hb.symm)
      simpa [PiLp.smul_apply, smul_eq_mul] using this
    have hb0 : b = 0 := by
      have hmul : b = -b * (Real.sqrt 2 * Real.sqrt 2) := by
        calc b = a * Real.sqrt 2 := by linarith
          _ = (b * (-Real.sqrt 2)) * Real.sqrt 2 := by rw [← mul_one a, h0]
          _ = -b * (Real.sqrt 2 * Real.sqrt 2) := by ring
      rw [hsq] at hmul
      linarith
    rw [← hb, hb0, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let a : ℝ := (x 0 + Real.sqrt 2 * x 1) / 3
    let b : ℝ := (-Real.sqrt 2 * x 0 + x 1) / 3
    have hu : a • irrationalParVec ∈ irrationalParSpace :=
      Submodule.mem_span_singleton.mpr ⟨a, rfl⟩
    have hv : b • irrationalPerpVec ∈ irrationalPerpSpace :=
      Submodule.mem_span_singleton.mpr ⟨b, rfl⟩
    have hsum : a • irrationalParVec + b • irrationalPerpVec = x := by
      refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, irrationalParVec_apply_zero,
          irrationalPerpVec_apply_zero, a, b]
        calc (x 0 + Real.sqrt 2 * x 1) / 3 * 1 + (-Real.sqrt 2 * x 0 + x 1) / 3 * -Real.sqrt 2
            = (x 0 + x 0 * (Real.sqrt 2 * Real.sqrt 2)) / 3 := by ring
          _ = (x 0 + x 0 * 2) / 3 := by rw [hsq]
          _ = x 0 := by ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, irrationalParVec_apply_one,
          irrationalPerpVec_apply_one, a, b]
        calc (x 0 + Real.sqrt 2 * x 1) / 3 * Real.sqrt 2 + (-Real.sqrt 2 * x 0 + x 1) / 3 * 1
            = (x 1 * (Real.sqrt 2 * Real.sqrt 2) + x 1) / 3 := by ring
          _ = (x 1 * 2 + x 1) / 3 := by rw [hsq]
          _ = x 1 := by ring
    rw [← hsum]
    exact Submodule.add_mem_sup hu hv

/-- The irrational-slope physical-space projection onto `ℝ · (1, √2)` is injective on the square
lattice `ℤ²`. -/
theorem injOn_projParallel_irrationalSlope :
    Set.InjOn (projParallel isCompl_irrationalSlope)
      (squareLattice : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [injOn_projParallel_iff]
  intro x hx hperp
  obtain ⟨m, n, h0, h1⟩ := (mem_squareLattice_iff x).mp hx
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hperp
  have ht1 : t = (n : ℝ) := by
    have := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ht
    simpa [PiLp.smul_apply, smul_eq_mul, h1] using this
  have ht0 : t * (-Real.sqrt 2) = (m : ℝ) := by
    have := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ht
    simpa [PiLp.smul_apply, smul_eq_mul, h0] using this
  have hn0 : n = 0 := by
    by_contra hne
    have hnr : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
    have hrat : ((-(m : ℚ) / (n : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      rw [ht1] at ht0
      have hmul : (n : ℝ) * Real.sqrt 2 = -(m : ℝ) := by linarith
      exact (div_eq_iff hnr).mpr (by linarith)
    exact irrational_sqrt_two ⟨-(m : ℚ) / (n : ℚ), hrat⟩
  have ht_zero : t = 0 := by
    rw [ht1, hn0, Int.cast_zero]
  rw [← ht, ht_zero, zero_smul]

/-- The closed unit ball window in `ℝ · (-√2, 1)` produces a nonempty irrational-slope
cut-and-project set containing the origin. -/
theorem zero_mem_cutAndProjectSet_irrationalSlope :
    (0 : irrationalParSpace) ∈
      cutAndProjectSet squareLattice isCompl_irrationalSlope
        { y : irrationalPerpSpace | ‖(y : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 } := by
  rw [mem_cutAndProjectSet_iff]
  exact ⟨0, squareLattice.zero_mem, by simp, map_zero _⟩

end IrrationalSlopeWitness

end Papers.arxiv_2609_14209
