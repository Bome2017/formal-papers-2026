module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoto Morikawa, "A novel mathematical model
   of protein interactions (2): The mathematics behind the model", arXiv:2608.29086,
   https://arxiv.org/abs/2608.29086. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29086.Holes
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Card

/-!
# Flows, Trajectories, Loops, Molecules, and Singularities

Formalizes flows, trajectories of triangles, normal edges, loops, extended regions, loop
decompositions, molecules, molecular interaction, singularities, and the canonical $6$-triangle
hexagon molecule `hexLoop`.

## Main declarations

* `Flow`, `Flow.IsRegular`, `Flow.IsBoundaryNormal`, `Flow.restrict`, `Flow.trajectories`:
  flows on submeshes determined by their normal-edge sets, regularity, restriction, and trajectory
  decomposition.
* `Trajectory`, `Trajectory.IsLoop`, `Trajectory.IsLocallyRegular`, `Trajectory.IsRegularLoop`,
  `Trajectory.IsMolecule`, `Interacts`, `IsLoopDecomposable`, `IsSingular`: trajectories, loops,
  molecules, loop decompositions, and singularities.
* `isLoopDecomposable_iff_exists_flow`: equivalence between loop decomposability and existence of
  a regular boundary-normal flow on finite nonempty submeshes.
* `lemma_INT_and_LD`: interaction criterion for molecules whose union is the extended region of
  a loop with loop-decomposable holes.
* `hexLoop`, `hexLoop_isLoop`, `hexLoop_isMolecule`: the canonical $6$-triangle hexagon loop.

## Source correspondence

* `manu2_Morikawa_2026.tex` (`arXiv:2608.29086`):
  * Section 2 (`def_traj`, `def_loop`, `def_decomp`, `def_mol`, `INT_and_LD`),
  * Section 3.2.1 (`Singularities`),
  * Section 3.2.2 (`FLOW(M)`, regular flows, `Ψ|_S`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29086

/-! ### Flows and Triangle Classifications -/

/-- A flow $\Psi \in \mathrm{FLOW}(M)$ on a submesh $M \subset H_0$, determined by its set of
normal edges (edges not crossed by the flow). -/
@[ext]
structure Flow (M : Submesh) where
  /-- The subset of edges of `M` that are normal edges of the flow. -/
  normalEdges : Set FlatEdge
  /-- Every normal edge belongs to `edgeSet M`. -/
  normalEdges_subset : normalEdges ⊆ edgeSet M

/-- Connection adjacency between triangles of `M` under a flow `Ψ`: two distinct triangles of `M`
sharing a non-normal edge. -/
def Flow.connAdj {M : Submesh} (Ψ : Flow M) (t₁ t₂ : FlatTriangle) : Prop :=
  t₁ ∈ M ∧ t₂ ∈ M ∧ t₁ ≠ t₂ ∧ ∃ e : FlatEdge, e ∈ t₁.edges ∧ e ∈ t₂.edges ∧ e ∉ Ψ.normalEdges

lemma Flow.connAdj_symm {M : Submesh} {Ψ : Flow M} {t₁ t₂ : FlatTriangle}
    (h : Ψ.connAdj t₁ t₂) : Ψ.connAdj t₂ t₁ :=
  ⟨h.2.1, h.1, h.2.2.1.symm, let ⟨e, h1, h2, hn⟩ := h.2.2.2; ⟨e, h2, h1, hn⟩⟩

/-- Branch triangle: `0` normal edges (connected along all `3` edges). -/
def Flow.IsBranchTri {M : Submesh} (Ψ : Flow M) (t : FlatTriangle) : Prop :=
  ∀ e ∈ t.edges, e ∉ Ψ.normalEdges

/-- Regular triangle: exactly `1` normal edge (connected along `2` edges). -/
def Flow.IsRegularTri {M : Submesh} (Ψ : Flow M) (t : FlatTriangle) : Prop :=
  ∃! e : FlatEdge, e ∈ t.edges ∧ e ∈ Ψ.normalEdges

/-- Terminal triangle: `2` normal edges (exactly `1` non-normal edge). -/
def Flow.IsTerminalTri {M : Submesh} (Ψ : Flow M) (t : FlatTriangle) : Prop :=
  ∃! e : FlatEdge, e ∈ t.edges ∧ e ∉ Ψ.normalEdges

/-- Isolated triangle: all `3` edges are normal edges. -/
def Flow.IsIsolatedTri {M : Submesh} (Ψ : Flow M) (t : FlatTriangle) : Prop :=
  ∀ e ∈ t.edges, e ∈ Ψ.normalEdges

/-- A flow `Ψ` on `M` is regular if every triangle in `M` is regular (has a unique normal edge). -/
def Flow.IsRegular {M : Submesh} (Ψ : Flow M) : Prop :=
  ∀ t ∈ M, Ψ.IsRegularTri t

/-- A flow `Ψ` on `M` is boundary-normal if every boundary edge of `M` is a normal edge of `Ψ`. -/
def Flow.IsBoundaryNormal {M : Submesh} (Ψ : Flow M) : Prop :=
  ∀ e ∈ boundaryEdges M, e ∈ Ψ.normalEdges

/-- Restriction $\Psi|_S$ of a flow `Ψ` on `M` to a submesh `S ⊆ M`. -/
def Flow.restrict {M : Submesh} (Ψ : Flow M) (S : Submesh) : Flow S where
  normalEdges := Ψ.normalEdges ∩ edgeSet S
  normalEdges_subset := Set.inter_subset_right

lemma Flow.mem_restrict_normalEdges {M : Submesh} (Ψ : Flow M) (S : Submesh) {e : FlatEdge} :
    e ∈ (Ψ.restrict S).normalEdges ↔ e ∈ Ψ.normalEdges ∧ e ∈ edgeSet S := Iff.rfl

lemma Flow.restrict_isRegularTri {M S : Submesh} {Ψ : Flow M} {t : FlatTriangle}
    (ht : t ∈ S) : (Ψ.restrict S).IsRegularTri t ↔ Ψ.IsRegularTri t := by
  simp only [Flow.IsRegularTri, Flow.mem_restrict_normalEdges]
  have hsub : ∀ e ∈ t.edges, e ∈ edgeSet S := fun e he => ⟨t, ht, he⟩
  exact ⟨fun ⟨e, ⟨he, hne, _⟩, huniq⟩ => ⟨e, ⟨he, hne⟩, fun e' ⟨he', hne'⟩ =>
      huniq e' ⟨he', hne', hsub e' he'⟩⟩,
    fun ⟨e, ⟨he, hne⟩, huniq⟩ => ⟨e, ⟨he, hne, hsub e he⟩, fun e' ⟨he', hne', _⟩ =>
      huniq e' ⟨he', hne'⟩⟩⟩

lemma Flow.restrict_isRegular {M S : Submesh} {Ψ : Flow M} (hSM : S ⊆ M)
    (hreg : Ψ.IsRegular) : (Ψ.restrict S).IsRegular :=
  fun t ht => (Ψ.restrict_isRegularTri ht).mpr (hreg t (hSM ht))

lemma Flow.restrict_restrict {M S₁ S₂ : Submesh} (Ψ : Flow M) (h21 : S₂ ⊆ S₁) :
    (Ψ.restrict S₁).restrict S₂ = Ψ.restrict S₂ := by
  ext e
  simp only [Flow.mem_restrict_normalEdges]
  exact ⟨fun ⟨⟨he, _⟩, he2⟩ => ⟨he, he2⟩,
    fun ⟨he, he2⟩ => ⟨⟨he, let ⟨t, ht, hte⟩ := he2; ⟨t, h21 ht, hte⟩⟩, he2⟩⟩

/-! ### Trajectories, Loops, Loop Decompositions, and Molecules -/

/-- A trajectory $\psi \in \mathrm{TRAJ}(M)$ on a submesh $M \subset H_0$: a nonempty connected
arrangement of triangles in `M` together with its normal edges. -/
@[ext]
structure Trajectory (M : Submesh) where
  /-- Set of triangles contained in the trajectory. -/
  tris : Submesh
  /-- All triangles lie in `M`. -/
  tris_subset : tris ⊆ M
  /-- A trajectory is nonempty. -/
  nonempty : tris.Nonempty
  /-- Normal edges (edges not used for connections) of the trajectory. -/
  normalEdges : Set FlatEdge
  /-- Every normal edge belongs to `edgeSet tris`. -/
  normalEdges_subset : normalEdges ⊆ edgeSet tris
  /-- All triangles in `tris` are connected via non-normal shared edges. -/
  connected : ∀ t₁ ∈ tris, ∀ t₂ ∈ tris,
    Relation.ReflTransGen
      (fun a b => a ∈ tris ∧ b ∈ tris ∧ a ≠ b ∧
        ∃ e : FlatEdge, e ∈ a.edges ∧ e ∈ b.edges ∧ e ∉ normalEdges) t₁ t₂

/-- The trajectory of a flow `Ψ` passing through a triangle `t ∈ M`. -/
def Flow.trajectoryAt {M : Submesh} (Ψ : Flow M) {t : FlatTriangle} (ht : t ∈ M) :
    Trajectory M where
  tris := {t' ∈ M | Relation.ReflTransGen Ψ.connAdj t t'}
  tris_subset := fun _ h => h.1
  nonempty := ⟨t, ht, Relation.ReflTransGen.refl⟩
  normalEdges := Ψ.normalEdges ∩ edgeSet {t' ∈ M | Relation.ReflTransGen Ψ.connAdj t t'}
  normalEdges_subset := Set.inter_subset_right
  connected := by
    have hsymm : ∀ a b, Relation.ReflTransGen Ψ.connAdj a b →
        Relation.ReflTransGen Ψ.connAdj b a := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact Relation.ReflTransGen.head (Flow.connAdj_symm hbc) ih
    have lift_reach : ∀ a b, Relation.ReflTransGen Ψ.connAdj t a →
        Relation.ReflTransGen Ψ.connAdj a b →
        Relation.ReflTransGen (fun x y => x ∈ {t' ∈ M | Relation.ReflTransGen Ψ.connAdj t t'} ∧
          y ∈ {t' ∈ M | Relation.ReflTransGen Ψ.connAdj t t'} ∧ x ≠ y ∧
          ∃ e : FlatEdge, e ∈ x.edges ∧ e ∈ y.edges ∧
            e ∉ Ψ.normalEdges ∩ edgeSet {t' ∈ M | Relation.ReflTransGen Ψ.connAdj t t'}) a b := by
      intro a b hta hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | @tail c d hac hcd ih =>
        have htc : Relation.ReflTransGen Ψ.connAdj t c := Relation.ReflTransGen.trans hta hac
        have htd : Relation.ReflTransGen Ψ.connAdj t d := Relation.ReflTransGen.tail htc hcd
        rcases hcd with ⟨hcM, hdM, hne, e, hce, hde, hneN⟩
        exact Relation.ReflTransGen.tail ih
          ⟨⟨hcM, htc⟩, ⟨hdM, htd⟩, hne, e, hce, hde, fun h => hneN h.1⟩
    intro t₁ ht₁ t₂ ht₂
    exact lift_reach t₁ t₂ ht₁.2 (Relation.ReflTransGen.trans (hsymm t t₁ ht₁.2) ht₂.2)

/-- The set of trajectories comprising a flow `Ψ : Flow M`. -/
def Flow.trajectories {M : Submesh} (Ψ : Flow M) : Set (Trajectory M) :=
  {ψ | ∃ (t : FlatTriangle) (ht : t ∈ M), ψ = Ψ.trajectoryAt ht}

lemma Flow.existsUnique_trajectory_mem {M : Submesh} (Ψ : Flow M) {t : FlatTriangle}
    (ht : t ∈ M) : ∃! ψ ∈ Ψ.trajectories, t ∈ ψ.tris := by
  have hsymm : ∀ a b, Relation.ReflTransGen Ψ.connAdj a b →
      Relation.ReflTransGen Ψ.connAdj b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (Flow.connAdj_symm hbc) ih
  refine ⟨Ψ.trajectoryAt ht, ⟨⟨t, ht, rfl⟩, ht, Relation.ReflTransGen.refl⟩, ?_⟩
  rintro ψ ⟨⟨t₀, ht₀, rfl⟩, htψ⟩
  apply Trajectory.ext
  · ext x
    exact ⟨fun hx => ⟨hx.1, Relation.ReflTransGen.trans (hsymm t₀ t htψ.2) hx.2⟩,
      fun hx => ⟨hx.1, Relation.ReflTransGen.trans htψ.2 hx.2⟩⟩
  · have htris : (Ψ.trajectoryAt ht₀).tris = (Ψ.trajectoryAt ht).tris := by
      ext x
      exact ⟨fun hx => ⟨hx.1, Relation.ReflTransGen.trans (hsymm t₀ t htψ.2) hx.2⟩,
        fun hx => ⟨hx.1, Relation.ReflTransGen.trans htψ.2 hx.2⟩⟩
    change Ψ.normalEdges ∩ edgeSet (Ψ.trajectoryAt ht₀).tris =
      Ψ.normalEdges ∩ edgeSet (Ψ.trajectoryAt ht).tris
    rw [htris]

lemma Flow.restrict_trajectory_subset {M S : Submesh} (Ψ : Flow M) (hSM : S ⊆ M)
    {φ : Trajectory S} (hφ : φ ∈ (Ψ.restrict S).trajectories) :
    ∃ ψ ∈ Ψ.trajectories, φ.tris ⊆ ψ.tris := by
  rcases hφ with ⟨t, htS, rfl⟩
  refine ⟨Ψ.trajectoryAt (hSM htS), ⟨t, hSM htS, rfl⟩, ?_⟩
  intro x hx
  rcases hx with ⟨hxS, hreach⟩
  refine ⟨hSM hxS, ?_⟩
  induction hreach with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    rcases hbc with ⟨hbS, hcS, hne, e, hbe, hce, hnot⟩
    have hnotM : e ∉ Ψ.normalEdges := fun h => hnot ⟨h, ⟨_, hbS, hbe⟩⟩
    exact Relation.ReflTransGen.tail (ih hbS) ⟨hSM hbS, hSM hcS, hne, e, hbe, hce, hnotM⟩

/-- The region $|\psi|_0$ occupied by a trajectory `ψ`. -/
noncomputable def Trajectory.region₀ {M : Submesh} (ψ : Trajectory M) : Set Space3 :=
  geomRegion ψ.tris

/-- The length $\mathrm{len}_0(\psi)$ of a trajectory `ψ` (in `ℕ∞`, avoiding junk values). -/
noncomputable def Trajectory.len₀ {M : Submesh} (ψ : Trajectory M) : ℕ∞ :=
  ψ.tris.encard

/-- The holes `HOLE(ψ)` within `|ψ|₀`. -/
def Trajectory.holes {M : Submesh} (ψ : Trajectory M) : Set Submesh :=
  holesOf ψ.tris

/-- The submesh of triangles in the extended region `|ψ|`. -/
def Trajectory.extendedSubmesh {M : Submesh} (ψ : Trajectory M) : Submesh :=
  fillHoles ψ.tris

/-- The extended region $|\psi| = |\psi|_0 \cup \bigcup_{r \in \mathrm{HOLE}(\psi)} r$. -/
noncomputable def Trajectory.extendedRegion {M : Submesh} (ψ : Trajectory M) : Set Space3 :=
  geomRegion ψ.extendedSubmesh

/-- The extended length $\mathrm{len}(\psi)$ of a trajectory `ψ` (in `ℕ∞`). -/
noncomputable def Trajectory.len {M : Submesh} (ψ : Trajectory M) : ℕ∞ :=
  ψ.extendedSubmesh.encard

/-- A trajectory `ψ` is a loop if it is finite (closed), every triangle in `ψ` is regular (unique
normal edge), and every boundary edge of `ψ.tris` is a normal edge. -/
def Trajectory.IsLoop {M : Submesh} (ψ : Trajectory M) : Prop :=
  ψ.tris.Finite ∧
  (∀ t ∈ ψ.tris, ∃! e : FlatEdge, e ∈ t.edges ∧ e ∈ ψ.normalEdges) ∧
  (∀ e ∈ boundaryEdges ψ.tris, e ∈ ψ.normalEdges)

lemma Trajectory.IsLoop.finite_extendedSubmesh {M : Submesh} {ψ : Trajectory M}
    (hψ : ψ.IsLoop) : ψ.extendedSubmesh.Finite :=
  finite_fillHoles_of_finite hψ.1

/-- Re-indexes a trajectory on `S` as a trajectory on a larger submesh `M ⊇ S`. -/
def Trajectory.lift {S M : Submesh} (hSM : S ⊆ M) (ψ : Trajectory S) : Trajectory M where
  tris := ψ.tris
  tris_subset := ψ.tris_subset.trans hSM
  nonempty := ψ.nonempty
  normalEdges := ψ.normalEdges
  normalEdges_subset := ψ.normalEdges_subset
  connected := ψ.connected

lemma Trajectory.lift_isLoop {S M : Submesh} (hSM : S ⊆ M) {ψ : Trajectory S} :
    (ψ.lift hSM).IsLoop ↔ ψ.IsLoop := Iff.rfl

/-- A region (submesh `U ⊆ M`) is loop decomposable on `M` if it can be partitioned into
finitely many (`k > 0`) pairwise disjoint loops on `M`. -/
def IsLoopDecomposable (M : Submesh) (U : Submesh) : Prop :=
  U ⊆ M ∧ ∃ (k : ℕ) (_ : 0 < k) (ψ : Fin k → Trajectory M),
    (∀ i, (ψ i).IsLoop) ∧
    Pairwise (fun i j => Disjoint (ψ i).tris (ψ j).tris) ∧
    U = ⋃ i, (ψ i).tris

/-- Equivalence between loop decomposability of a finite nonempty submesh `U ⊆ M` and the
existence of a regular boundary-normal flow on `U`. -/
lemma isLoopDecomposable_iff_exists_flow {M U : Submesh} (hUM : U ⊆ M)
    (hfin : U.Finite) (hne : U.Nonempty) :
    IsLoopDecomposable M U ↔ ∃ Ψ : Flow U, Ψ.IsRegular ∧ Ψ.IsBoundaryNormal := by
  classical
  constructor
  · rintro ⟨_, k, _, ψ, hloop, hdisj, hUeq⟩
    have hsub : ∀ i, (ψ i).tris ⊆ U := fun i => hUeq ▸ Set.subset_iUnion (fun j => (ψ j).tris) i
    let N : Set FlatEdge := ⋃ i, (ψ i).normalEdges
    have hNsub : N ⊆ edgeSet U := by
      intro e he
      rcases Set.mem_iUnion.mp he with ⟨i, hei⟩
      rcases (ψ i).normalEdges_subset hei with ⟨t, ht, hte⟩
      exact ⟨t, hsub i ht, hte⟩
    let Ψ : Flow U := ⟨N, hNsub⟩
    refine ⟨Ψ, ?_, ?_⟩
    · intro t htU
      rw [hUeq] at htU
      rcases Set.mem_iUnion.mp htU with ⟨i, hti⟩
      have huniq := (hloop i).2.1 t hti
      rcases huniq with ⟨e₀, ⟨he₀t, he₀N⟩, huniq'⟩
      refine ⟨e₀, ⟨he₀t, Set.mem_iUnion.mpr ⟨i, he₀N⟩⟩, ?_⟩
      rintro e ⟨het, heN⟩
      rcases Set.mem_iUnion.mp heN with ⟨j, hej⟩
      by_cases hij : i = j
      · subst hij; exact huniq' e ⟨het, hej⟩
      · have hbd : e ∈ boundaryEdges (ψ i).tris := by
          rcases (ψ j).normalEdges_subset hej with ⟨t', ht'j, het'⟩
          refine ⟨⟨t, hti, het⟩, t', ?_, het'⟩
          intro ht'i
          exact Set.disjoint_left.mp (hdisj hij) ht'i ht'j
        exact huniq' e ⟨het, (hloop i).2.2 e hbd⟩
    · intro e ⟨⟨t, htU, het⟩, t', ht'notU, het'⟩
      rw [hUeq] at htU
      rcases Set.mem_iUnion.mp htU with ⟨i, hti⟩
      have hbd : e ∈ boundaryEdges (ψ i).tris :=
        ⟨⟨t, hti, het⟩, t', fun h => ht'notU (hsub i h), het'⟩
      exact Set.mem_iUnion.mpr ⟨i, (hloop i).2.2 e hbd⟩
  · rintro ⟨Ψ, hreg, hbd⟩
    have htr_fin : Ψ.trajectories.Finite := by
      have : Finite U := hfin.to_subtype
      have hsub : Ψ.trajectories ⊆ (fun t : U => Ψ.trajectoryAt t.2) '' Set.univ := by
        rintro ψ ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, Set.mem_univ _, rfl⟩
      exact (Set.finite_univ.image (fun t : U => Ψ.trajectoryAt t.2)).subset hsub
    have htr_ne : Ψ.trajectories.Nonempty := by
      rcases hne with ⟨t, ht⟩
      exact ⟨Ψ.trajectoryAt ht, t, ht, rfl⟩
    let fs := htr_fin.toFinset
    have hcard : 0 < fs.card := Finset.card_pos.mpr (by
      rcases htr_ne with ⟨ψ, hψ⟩; exact ⟨ψ, htr_fin.mem_toFinset.mpr hψ⟩)
    let eFin : Fin fs.card ≃ fs := fs.equivFin.symm
    let ψ : Fin fs.card → Trajectory M := fun i => (eFin i).1.lift hUM
    refine ⟨hUM, fs.card, hcard, ψ, ?_, ?_, ?_⟩
    · intro i
      have hmem : (eFin i).1 ∈ Ψ.trajectories := htr_fin.mem_toFinset.mp (eFin i).2
      rcases hmem with ⟨t₀, ht₀, heq⟩
      rw [Trajectory.lift_isLoop, heq]
      refine ⟨hfin.subset (Ψ.trajectoryAt ht₀).tris_subset, ?_, ?_⟩
      · intro t ht
        have hregt := hreg t ht.1
        rcases hregt with ⟨e₀, ⟨he₀t, he₀N⟩, huniq⟩
        refine ⟨e₀, ⟨he₀t, ⟨he₀N, ⟨t, ht, he₀t⟩⟩⟩, ?_⟩
        rintro e ⟨het, heN, _⟩
        exact huniq e ⟨het, heN⟩
      · intro e ⟨⟨t, ht, het⟩, t', ht'not, het'⟩
        refine ⟨?_, ⟨t, ht, het⟩⟩
        by_cases ht'U : t' ∈ U
        · by_contra hnotN
          have hne_tt' : t ≠ t' := fun h => ht'not (h ▸ ht)
          have hconn : Ψ.connAdj t t' := ⟨ht.1, ht'U, hne_tt', e, het, het', hnotN⟩
          exact ht'not ⟨ht'U, Relation.ReflTransGen.tail ht.2 hconn⟩
        · exact hbd e ⟨⟨t, ht.1, het⟩, t', ht'U, het'⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro t hti htj
      have hi_mem : (eFin i).1 ∈ Ψ.trajectories := htr_fin.mem_toFinset.mp (eFin i).2
      have hj_mem : (eFin j).1 ∈ Ψ.trajectories := htr_fin.mem_toFinset.mp (eFin j).2
      have htU : t ∈ U := (eFin i).1.tris_subset hti
      have huniq := (Ψ.existsUnique_trajectory_mem htU).unique ⟨hi_mem, hti⟩ ⟨hj_mem, htj⟩
      exact hij (eFin.injective (Subtype.ext huniq))
    · ext t
      constructor
      · intro htU
        have hmem : Ψ.trajectoryAt htU ∈ fs := htr_fin.mem_toFinset.mpr ⟨t, htU, rfl⟩
        refine Set.mem_iUnion.mpr ⟨eFin.symm ⟨Ψ.trajectoryAt htU, hmem⟩, ?_⟩
        have heq : (eFin (eFin.symm ⟨Ψ.trajectoryAt htU, hmem⟩)).1 = Ψ.trajectoryAt htU := by
          simp
        change t ∈ (eFin (eFin.symm ⟨Ψ.trajectoryAt htU, hmem⟩)).1.tris
        rw [heq]
        exact ⟨htU, Relation.ReflTransGen.refl⟩
      · intro ht
        rcases Set.mem_iUnion.mp ht with ⟨i, hti⟩
        exact (eFin i).1.tris_subset hti

/-- A loop is locally regular (on $M_0$) if all regions in `HOLE(ψ)` are loop decomposable. -/
def Trajectory.IsLocallyRegular {M : Submesh} (ψ : Trajectory M) : Prop :=
  ψ.IsLoop ∧ ∀ U ∈ ψ.holes, IsLoopDecomposable fullMesh U

/-- A locally regular loop is regular (on $M_0$) if the complement of its extended region can be
decomposed into regular trajectories (a regular boundary-normal flow). -/
def Trajectory.IsRegularLoop {M : Submesh} (ψ : Trajectory M) : Prop :=
  ψ.IsLocallyRegular ∧ ∃ Ψ : Flow ψ.extendedSubmeshᶜ, Ψ.IsRegular ∧ Ψ.IsBoundaryNormal

/-- A loop is a molecule (on `M`) if it is locally regular and has finite extended length. -/
def Trajectory.IsMolecule {M : Submesh} (ψ : Trajectory M) : Prop :=
  ψ.IsLocallyRegular ∧ ψ.extendedSubmesh.Finite

/-- Two molecules $\psi_1, \psi_2$ on `M` interact if there exists a molecule $\psi_3$ on `M`
with $|\psi_3| = |\psi_1| \cup |\psi_2|$. -/
def Interacts {M : Submesh} (ψ₁ ψ₂ : Trajectory M) : Prop :=
  ψ₁.IsMolecule ∧ ψ₂.IsMolecule ∧
    ∃ ψ₃ : Trajectory M, ψ₃.IsMolecule ∧ ψ₃.extendedRegion = ψ₁.extendedRegion ∪ ψ₂.extendedRegion

/-- **Lemma (`INT_and_LD`)**: Given molecules $\psi_1, \psi_2$ on $M$ and a loop $\psi_3$ on $M$
with $|\psi_3| = |\psi_1| \cup |\psi_2|$, if every hole of $\psi_3$ is loop decomposable, then
$\psi_1$ and $\psi_2$ interact. -/
lemma lemma_INT_and_LD {M : Submesh} {ψ₁ ψ₂ ψ₃ : Trajectory M}
    (h₁ : ψ₁.IsMolecule) (h₂ : ψ₂.IsMolecule) (h₃ : ψ₃.IsLoop)
    (hreg : ψ₃.extendedRegion = ψ₁.extendedRegion ∪ ψ₂.extendedRegion)
    (hholes : ∀ U ∈ ψ₃.holes, IsLoopDecomposable fullMesh U) :
    Interacts ψ₁ ψ₂ := by
  refine ⟨h₁, h₂, ψ₃, ⟨⟨h₃, hholes⟩, ?_⟩, hreg⟩
  have hsub : ψ₃.extendedSubmesh = ψ₁.extendedSubmesh ∪ ψ₂.extendedSubmesh := by
    apply geomRegion_injective
    rw [geomRegion_union]
    exact hreg
  rw [hsub]
  exact h₁.2.union h₂.2

/-- A hole $U$ is singular if it cannot be decomposed into loops on $M_0$. -/
def IsSingular (U : Submesh) : Prop :=
  ¬ IsLoopDecomposable fullMesh U

/-! ### Canonical 6-Triangle Hexagon Loop -/

/-- The canonical $6$-triangle loop around a vertex `v` (hexagon of length $6$). -/
def hexLoop (v : FlatVertex) : Trajectory fullMesh where
  tris := (hexAround v : Submesh)
  tris_subset := Set.subset_univ _
  nonempty := ⟨⟨v.x, v.y, true⟩, by simp [hexAround_def]⟩
  normalEdges := boundaryEdges (hexAround v : Submesh)
  normalEdges_subset := fun _ h => h.1
  connected := by
    let R : FlatTriangle → FlatTriangle → Prop := fun x y =>
      x ∈ (hexAround v : Submesh) ∧ y ∈ (hexAround v : Submesh) ∧ x ≠ y ∧
      ∃ e : FlatEdge, e ∈ x.edges ∧ e ∈ y.edges ∧ e ∉ boundaryEdges (hexAround v : Submesh)
    let T0 : FlatTriangle := ⟨v.x, v.y, true⟩
    let T1 : FlatTriangle := ⟨v.x, v.y, false⟩
    let T2 : FlatTriangle := ⟨v.x - 1, v.y, true⟩
    let T3 : FlatTriangle := ⟨v.x - 1, v.y - 1, false⟩
    let T4 : FlatTriangle := ⟨v.x - 1, v.y - 1, true⟩
    let T5 : FlatTriangle := ⟨v.x, v.y - 1, false⟩
    have hmem : T0 ∈ hexAround v ∧ T1 ∈ hexAround v ∧ T2 ∈ hexAround v ∧
        T3 ∈ hexAround v ∧ T4 ∈ hexAround v ∧ T5 ∈ hexAround v := by
      simp [hexAround_def, T0, T1, T2, T3, T4, T5]
    have not_bd : ∀ a b : FlatTriangle, a ∈ hexAround v → b ∈ hexAround v → a ≠ b →
        ∀ e, e ∈ a.edges → e ∈ b.edges → e ∉ boundaryEdges (hexAround v : Submesh) := by
      intro a b ha hb hne e hea heb hbd
      rcases hbd with ⟨_, c, hcnot, hec⟩
      rcases FlatEdge.mem_edges_unique_other hea heb hec with h | h | h
      · exact hne h
      · exact hcnot (h ▸ ha)
      · exact hcnot (h ▸ hb)
    have step : ∀ a b : FlatTriangle, a ∈ hexAround v → b ∈ hexAround v → dualGraph.Adj a b →
        Relation.ReflTransGen R a b := by
      intro a b ha hb ⟨hne, e, hea, heb⟩
      exact Relation.ReflTransGen.single ⟨ha, hb, hne, e, hea, heb, not_bd a b ha hb hne e hea heb⟩
    have h01 := step T0 T1 hmem.1 hmem.2.1 (dualAdj_same_cell v.x v.y).symm
    have h12 := step T1 T2 hmem.2.1 hmem.2.2.1
      (by simpa [show v.x - 1 + 1 = v.x by omega] using (dualAdj_up_right (v.x - 1) v.y).symm)
    have h23 := step T2 T3 hmem.2.2.1 hmem.2.2.2.1
      (by simpa [show v.y - 1 + 1 = v.y by omega] using
        (dualAdj_down_up (v.x - 1) (v.y - 1)).symm)
    have h34 := step T3 T4 hmem.2.2.2.1 hmem.2.2.2.2.1 (dualAdj_same_cell (v.x - 1) (v.y - 1))
    have h45 := step T4 T5 hmem.2.2.2.2.1 hmem.2.2.2.2.2
      (by simpa [show v.x - 1 + 1 = v.x by omega] using dualAdj_up_right (v.x - 1) (v.y - 1))
    have h50 := step T5 T0 hmem.2.2.2.2.2 hmem.1
      (by simpa [show v.y - 1 + 1 = v.y by omega] using dualAdj_down_up v.x (v.y - 1))
    have to0 : ∀ t ∈ (hexAround v : Submesh), Relation.ReflTransGen R t T0 := by
      intro t ht
      simp only [Finset.mem_coe, hexAround_def, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact h12.trans (h23.trans (h34.trans (h45.trans h50)))
      · exact h23.trans (h34.trans (h45.trans h50))
      · exact h34.trans (h45.trans h50)
      · exact h45.trans h50
      · exact h50
    have from0 : ∀ t ∈ (hexAround v : Submesh), Relation.ReflTransGen R T0 t := by
      intro t ht
      simp only [Finset.mem_coe, hexAround_def, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact h01
      · exact h01.trans h12
      · exact h01.trans (h12.trans h23)
      · exact h01.trans (h12.trans (h23.trans h34))
      · exact h01.trans (h12.trans (h23.trans (h34.trans h45)))
    intro t₁ ht₁ t₂ ht₂
    exact (to0 t₁ ht₁).trans (from0 t₂ ht₂)

lemma hexLoop_isLoop (v : FlatVertex) : (hexLoop v).IsLoop := by
  refine ⟨(hexAround v).finite_toSet, ?_, fun _ h => h⟩
  intro t ht
  have hv_mem : v ∈ t.vertexSet := mem_hexAround_iff.mp ht
  have hbd_iff : ∀ e ∈ t.edges, e ∈ boundaryEdges (hexAround v : Submesh) ↔ v ∉ e.vertexSet := by
    intro e he
    constructor
    · rintro ⟨_, t', ht'not, het'⟩ hve
      have hvt' : v ∈ t'.vertexSet := (FlatTriangle.mem_edges_iff.mp het') hve
      exact ht'not (mem_hexAround_iff.mpr hvt')
    · intro hvnot
      refine ⟨⟨t, ht, he⟩, e.otherTriangle t, ?_, FlatEdge.mem_otherTriangle_edges he⟩
      intro hmem
      have hvo : v ∈ (e.otherTriangle t).vertexSet := mem_hexAround_iff.mp hmem
      have hne := FlatEdge.otherTriangle_ne he
      have hsub : e.vertexSet ⊆ t.vertexSet ∩ (e.otherTriangle t).vertexSet :=
        Finset.subset_inter (FlatTriangle.mem_edges_iff.mp he)
          (FlatTriangle.mem_edges_iff.mp (FlatEdge.mem_otherTriangle_edges he))
      have hcard_ge : 3 ≤ (t.vertexSet ∩ (e.otherTriangle t).vertexSet).card := by
        have hlt : e.vertexSet.card < (insert v e.vertexSet).card := by
          rw [Finset.card_insert_of_notMem hvnot]; omega
        have hle :
            (insert v e.vertexSet).card ≤ (t.vertexSet ∩ (e.otherTriangle t).vertexSet).card :=
          Finset.card_le_card (Finset.insert_subset (Finset.mem_inter.mpr ⟨hv_mem, hvo⟩) hsub)
        rw [FlatEdge.card_vertexSet] at hlt
        omega
      have heq1 : t.vertexSet ∩ (e.otherTriangle t).vertexSet = t.vertexSet :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [FlatTriangle.card_vertexSet]; exact hcard_ge)
      have heq2 : t.vertexSet ∩ (e.otherTriangle t).vertexSet = (e.otherTriangle t).vertexSet :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [FlatTriangle.card_vertexSet]; exact hcard_ge)
      exact hne (FlatTriangle.vertexSet_inj (heq2.symm.trans heq1))
  have h1 : ∀ e, e ∈ t.edges ∧ e ∈ boundaryEdges (hexAround v : Submesh) ↔
      e ∈ t.edges ∧ v ∉ e.vertexSet :=
    fun e => ⟨fun ⟨he, hb⟩ => ⟨he, (hbd_iff e he).mp hb⟩,
      fun ⟨he, hv⟩ => ⟨he, (hbd_iff e he).mpr hv⟩⟩
  simp_rw [hexLoop, h1]
  have unique_opp : ∀ {a b : FlatVertex} (hab : IsMeshEdge a b),
      mkFlatEdge hab ∈ t.edges → v ≠ a → v ≠ b →
      (∀ e ∈ t.edges, e ≠ mkFlatEdge hab → v ∈ e.vertexSet) →
      ∃! e : FlatEdge, e ∈ t.edges ∧ v ∉ e.vertexSet := by
    intro a b hab hmem hna hnb hother
    refine ⟨mkFlatEdge hab, ⟨hmem, by rw [FlatEdge.mem_vertexSet_mk]; push Not; exact ⟨hna, hnb⟩⟩,
      fun e ⟨he, hnv⟩ => by_contra fun hne => hnv (hother e he hne)⟩
  rcases t with ⟨tx, ty, (_ | _)⟩
  · simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte] at hv_mem
    rcases hv_mem with rfl | rfl | rfl
    · refine unique_opp (a := ⟨tx + 1, ty + 1⟩) (b := ⟨tx, ty + 1⟩) (by simp [isMeshEdge_iff])
        (by simp [FlatTriangle.edges_down]) (by simp [FlatVertex.mk.injEq])
        (by simp [FlatVertex.mk.injEq]) fun e he hne => ?_
      rw [FlatTriangle.edges_down] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · simp [FlatEdge.mem_vertexSet_mk]
      · exact absurd rfl hne
      · simp [FlatEdge.mem_vertexSet_mk]
    · refine unique_opp (a := ⟨tx, ty + 1⟩) (b := ⟨tx, ty⟩) (by simp [isMeshEdge_iff])
        (by simp [FlatTriangle.edges_down]) (by simp [FlatVertex.mk.injEq])
        (by simp [FlatVertex.mk.injEq]) fun e he hne => ?_
      rw [FlatTriangle.edges_down] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · simp [FlatEdge.mem_vertexSet_mk]
      · simp [FlatEdge.mem_vertexSet_mk]
      · exact absurd rfl hne
    · refine unique_opp (a := ⟨tx, ty⟩) (b := ⟨tx + 1, ty + 1⟩) (by simp [isMeshEdge_iff])
        (by simp [FlatTriangle.edges_down]) (by simp [FlatVertex.mk.injEq])
        (by simp [FlatVertex.mk.injEq]) fun e he hne => ?_
      rw [FlatTriangle.edges_down] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact absurd rfl hne
      · simp [FlatEdge.mem_vertexSet_mk]
      · simp [FlatEdge.mem_vertexSet_mk]
  · simp only [FlatTriangle.mem_vertexSet_iff, ↓reduceIte] at hv_mem
    rcases hv_mem with rfl | rfl | rfl
    · refine unique_opp (a := ⟨tx + 1, ty⟩) (b := ⟨tx + 1, ty + 1⟩) (by simp [isMeshEdge_iff])
        (by simp [FlatTriangle.edges_up]) (by simp [FlatVertex.mk.injEq])
        (by simp [FlatVertex.mk.injEq]) fun e he hne => ?_
      rw [FlatTriangle.edges_up] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · simp [FlatEdge.mem_vertexSet_mk]
      · exact absurd rfl hne
      · simp [FlatEdge.mem_vertexSet_mk]
    · refine unique_opp (a := ⟨tx + 1, ty + 1⟩) (b := ⟨tx, ty⟩) (by simp [isMeshEdge_iff])
        (by simp [FlatTriangle.edges_up]) (by simp [FlatVertex.mk.injEq])
        (by simp [FlatVertex.mk.injEq]) fun e he hne => ?_
      rw [FlatTriangle.edges_up] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · simp [FlatEdge.mem_vertexSet_mk]
      · simp [FlatEdge.mem_vertexSet_mk]
      · exact absurd rfl hne
    · refine unique_opp (a := ⟨tx, ty⟩) (b := ⟨tx + 1, ty⟩) (by simp [isMeshEdge_iff])
        (by simp [FlatTriangle.edges_up]) (by simp [FlatVertex.mk.injEq])
        (by simp [FlatVertex.mk.injEq]) fun e he hne => ?_
      rw [FlatTriangle.edges_up] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact absurd rfl hne
      · simp [FlatEdge.mem_vertexSet_mk]
      · simp [FlatEdge.mem_vertexSet_mk]

lemma hexLoop_holes (v : FlatVertex) : (hexLoop v).holes = ∅ :=
  isHoleFree_hexAround v

lemma hexLoop_extendedSubmesh (v : FlatVertex) :
    (hexLoop v).extendedSubmesh = (hexAround v : Submesh) :=
  fillHoles_eq_self_of_isHoleFree (isHoleFree_hexAround v)

lemma hexLoop_len₀ (v : FlatVertex) : (hexLoop v).len₀ = 6 := by
  simp [Trajectory.len₀, hexLoop, card_hexAround]

lemma hexLoop_isMolecule (v : FlatVertex) : (hexLoop v).IsMolecule := by
  refine ⟨⟨hexLoop_isLoop v, fun U hU => ?_⟩, ?_⟩
  · rw [hexLoop_holes] at hU; exact absurd hU (Set.notMem_empty _)
  · rw [hexLoop_extendedSubmesh]; exact (hexAround v).finite_toSet

/-- **Remark** (Section 2, `manu2_Morikawa_2026.tex:375–378`):
$\mathrm{REG}(M_0) \not\subset |\mathrm{LOOP}|(M_0)$: there exist molecules
$\psi_1, \psi_2 \in \mathrm{MOL}(M_0)$ for which no loop $\psi_3 \in \mathrm{LOOP}(M_0)$ satisfies
$|\psi_3| = |\psi_1| \cup |\psi_2|$. -/
lemma exists_molecules_no_loop_union :
    ∃ ψ₁ ψ₂ : Trajectory fullMesh, ψ₁.IsMolecule ∧ ψ₂.IsMolecule ∧
      ¬ ∃ ψ₃ : Trajectory fullMesh, ψ₃.IsLoop ∧
        ψ₃.extendedRegion = ψ₁.extendedRegion ∪ ψ₂.extendedRegion := by
  refine ⟨hexLoop ⟨0, 0⟩, hexLoop ⟨3, 0⟩, hexLoop_isMolecule ⟨0, 0⟩, hexLoop_isMolecule ⟨3, 0⟩, ?_⟩
  rintro ⟨ψ₃, _, hreg⟩
  have hsub : ψ₃.extendedSubmesh =
      (hexAround ⟨0, 0⟩ : Submesh) ∪ (hexAround ⟨3, 0⟩ : Submesh) := by
    apply geomRegion_injective
    rw [geomRegion_union]
    simpa [Trajectory.extendedRegion, hexLoop_extendedSubmesh] using hreg
  have hleft_x : ∀ t : FlatTriangle, t ∈ (hexAround ⟨0, 0⟩ : Submesh) → t.x ≤ 0 := by
    intro t ht; simp only [Finset.mem_coe, hexAround_def, Finset.mem_insert,
      Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp; omega)
  have hright_x : ∀ t : FlatTriangle, t ∈ (hexAround ⟨3, 0⟩ : Submesh) → 2 ≤ t.x := by
    intro t ht; simp only [Finset.mem_coe, hexAround_def, Finset.mem_insert,
      Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp; omega)
  have hstep_x : ∀ a b : FlatTriangle, (∃ e : FlatEdge, e ∈ a.edges ∧ e ∈ b.edges) →
      a.x - b.x ≤ 1 ∧ b.x - a.x ≤ 1 := by
    intro a b ⟨e, hea, heb⟩
    have hne : e.vertexSet.Nonempty := Finset.card_pos.mp (by rw [FlatEdge.card_vertexSet]; omega)
    rcases hne with ⟨v, hv⟩
    have hva : v ∈ a.vertexSet := FlatTriangle.mem_edges_iff.mp hea hv
    have hvb : v ∈ b.vertexSet := FlatTriangle.mem_edges_iff.mp heb hv
    have hax : a.x ≤ v.x ∧ v.x ≤ a.x + 1 := by
      rcases a with ⟨ax, ay, (_ | _)⟩ <;>
        simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte] at hva <;>
        rcases hva with rfl | rfl | rfl <;> (dsimp; omega)
    have hbx : b.x ≤ v.x ∧ v.x ≤ b.x + 1 := by
      rcases b with ⟨bx, by_, (_ | _)⟩ <;>
        simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte] at hvb <;>
        rcases hvb with rfl | rfl | rfl <;> (dsimp; omega)
    omega
  have htris_sub : ψ₃.tris ⊆ (hexAround ⟨0, 0⟩ : Submesh) ∪ (hexAround ⟨3, 0⟩ : Submesh) :=
    hsub ▸ subset_fillHoles ψ₃.tris
  have hstay_left : ∀ {a b : FlatTriangle}, a ∈ ψ₃.tris → b ∈ ψ₃.tris →
      a ∈ (hexAround ⟨0, 0⟩ : Submesh) → b ∈ (hexAround ⟨0, 0⟩ : Submesh) := by
    intro a b ha hb hal
    have hreach := ψ₃.connected a ha b hb
    induction hreach with
    | refl => exact hal
    | @tail c d _ hcd ih =>
      rcases hcd with ⟨hct, hdt, _, e, hec, hed, _⟩
      rcases htris_sub hdt with hdl | hdr
      · exact hdl
      · have hx1 := hleft_x c (ih hct); have hx2 := hright_x d hdr
        have hdx := hstep_x c d ⟨e, hec, hed⟩; omega
  have hstay_right : ∀ {a b : FlatTriangle}, a ∈ ψ₃.tris → b ∈ ψ₃.tris →
      a ∈ (hexAround ⟨3, 0⟩ : Submesh) → b ∈ (hexAround ⟨3, 0⟩ : Submesh) := by
    intro a b ha hb har
    have hreach := ψ₃.connected a ha b hb
    induction hreach with
    | refl => exact har
    | @tail c d _ hcd ih =>
      rcases hcd with ⟨hct, hdt, _, e, hec, hed, _⟩
      rcases htris_sub hdt with hdl | hdr
      · have hx1 := hleft_x d hdl; have hx2 := hright_x c (ih hct)
        have hdx := hstep_x c d ⟨e, hec, hed⟩; omega
      · exact hdr
  rcases ψ₃.nonempty with ⟨t₀, ht₀⟩
  rcases htris_sub ht₀ with ht₀l | ht₀r
  · have htris_l : ψ₃.tris ⊆ (hexAround ⟨0, 0⟩ : Submesh) :=
      fun t ht => hstay_left ht₀ ht ht₀l
    have hhf : IsHoleFree ψ₃.tris := isHoleFree_of_subset_hexAround htris_l
    have hext : ψ₃.extendedSubmesh = ψ₃.tris := fillHoles_eq_self_of_isHoleFree hhf
    have hmem : (⟨3, 0, true⟩ : FlatTriangle) ∈ (hexAround ⟨0, 0⟩ : Submesh) := by
      have : (⟨3, 0, true⟩ : FlatTriangle) ∈ ψ₃.extendedSubmesh := by
        rw [hsub]; exact Or.inr (by simp [hexAround_def])
      rw [hext] at this; exact htris_l this
    have hle := hleft_x ⟨3, 0, true⟩ hmem; dsimp at hle; omega
  · have htris_r : ψ₃.tris ⊆ (hexAround ⟨3, 0⟩ : Submesh) :=
      fun t ht => hstay_right ht₀ ht ht₀r
    have hhf : IsHoleFree ψ₃.tris := isHoleFree_of_subset_hexAround htris_r
    have hext : ψ₃.extendedSubmesh = ψ₃.tris := fillHoles_eq_self_of_isHoleFree hhf
    have hmem : (⟨0, 0, true⟩ : FlatTriangle) ∈ (hexAround ⟨3, 0⟩ : Submesh) := by
      have : (⟨0, 0, true⟩ : FlatTriangle) ∈ ψ₃.extendedSubmesh := by
        rw [hsub]; exact Or.inl (by simp [hexAround_def])
      rw [hext] at this; exact htris_r this
    have hge := hright_x ⟨0, 0, true⟩ hmem; dsimp at hge; omega

end Papers.arxiv_2608_29086
