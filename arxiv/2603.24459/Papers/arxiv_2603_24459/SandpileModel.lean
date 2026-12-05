module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maike C. de Jongh, Richard J. Boucherie, M.
   N. M. van Lieshout, "Optimal local interventions in the two-dimensional Abelian sandpile
   model", arXiv:2603.24459, https://arxiv.org/abs/2603.24459. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.RectGrid
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Two-Dimensional Abelian Sandpile Model, Relaxation, and Local Interventions

Foundational definitions and structural theorems of the two-dimensional Abelian sandpile model on a
finite wired square lattice of side length $L$, Dhar's Abelian stabilization theory, Markov chain
transition probabilities, conditional expected avalanche sizes, stability levels, and cornerstone
vertices under grain-removal interventions, formalized under standard Lean axioms.

## Main declarations
- `Vertex`, `latticeGraph`, `boxCoordEquiv`, `sinkEdgeMultiplicity`, `wiredEdgeMultiplicity`:
  $L \times L$ lattice box, bijection with $\{1, \ldots, L\}^2 \cap \mathbb{Z}^2$, degree bounds,
  and wired multigraph edge multiplicities with sink $s = \mathrm{none}$.
- `Sandpile`, `sandpileMass`, `IsStableVertex`, `IsStable`, `StableSandpile`, `IsCritical`,
  `IsNoncritical`, `topplingMatrix`, `addGrain`, `removeGrains`, `topple`, `identityOp`,
  `IsLegalTopple`: sandpile configurations, $4^{L^2}$ stable states, toppling Laplacian $\Delta$,
  and commuting grain-addition and toppling operators.
- `toppleSeq`, `IsLegalSeq`, `IsStabilizingSeq`, `exists_isStabilizingSeq`,
  `count_le_of_isLegalSeq_of_isStabilizingSeq`, `relax`, `topplingCount`, `avalancheSize`: finite
  stabilization via a superharmonic row potential, Dhar's Abelian least-action principle, unique
  relaxation $R\eta$, toppling counts $n(u, v; \eta)$, and monotone avalanche size $x(\eta, u)$.
- `uniformVertexMeasure`, `sandpileTransitionProb`, `sandpileStepPMF`, `condExpAvalancheSize`,
  `stabilityLevel`, `cornerstones`: sandpile Markov kernel, conditional expected avalanche size
  $\mathbb{E}[X(\eta) \mid Y \in A]$ via `ProbabilityTheory.cond`, stability level
  $\lambda(\eta, A)$, and cornerstone vertices $B^*_A(\eta)$.

## Source correspondence
- `20260316.tex`, Section 2 (`Definition of the Abelian sandpile
  model`, lines 149–209): wired lattice, sandpiles, stability, criticality, operators
  $\Delta, \alpha_i, \gamma_i, \tau_i, I, R$, Markov transition kernel, and avalanche size.
- `20260316.tex`, Section 4, eq. (`stability_level`, lines 394–400)
  and Remark (`remark`, line 520): stability level $\lambda(\eta, A)$, cornerstone vertices
  $B^*_A(\eta)$, and monotonicity of avalanche size $x(\eta, v)$ in $\eta$.
-/

@[expose] public section

namespace Papers.arxiv_2603_24459

open scoped ENNReal ProbabilityTheory

/-! ### Grid Box and Wired Lattice -/

/-- The finite $L \times L$ square box of vertices $\mathrm{Fin}\,L \times \mathrm{Fin}\,L$. -/
abbrev Vertex (L : ℕ) : Type := Fin L × Fin L
/-- The nearest-neighbor square lattice graph on $\mathrm{Vertex}\,L$. -/
abbrev latticeGraph (L : ℕ) : SimpleGraph (Vertex L) := Combinatorics.Grid.rectGridGraph L L
/-- The box $\mathrm{Vertex}\,L$ contains exactly $L^2$ vertices. -/
theorem card_vertex (L : ℕ) : Fintype.card (Vertex L) = L ^ 2 := by simp [Vertex, sq]
/-- Canonical coordinate bijection between $0$-indexed box vertices $(r, c)$ and $1$-indexed
integer box coordinates $(r + 1, c + 1) \in \{1, \ldots, L\}^2 \cap \mathbb{Z}^2$. -/
def boxCoordEquiv (L : ℕ) :
    Vertex L ≃ ↥(Finset.Icc (1 : ℤ) (L : ℤ) ×ˢ Finset.Icc (1 : ℤ) (L : ℤ)) where
  toFun v := ⟨((v.1.1 : ℤ) + 1, (v.2.1 : ℤ) + 1), by
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; have := v.1.2; have := v.2.2; omega⟩
  invFun p :=
    have hp := Finset.mem_product.mp p.2
    have := Finset.mem_Icc.mp hp.1; have := Finset.mem_Icc.mp hp.2
    (⟨(p.1.1 - 1).toNat, by omega⟩, ⟨(p.1.2 - 1).toNat, by omega⟩)
  left_inv v := by ext <;> simp
  right_inv p := by
    have hp := Finset.mem_product.mp p.2
    have := Finset.mem_Icc.mp hp.1; have := Finset.mem_Icc.mp hp.2
    ext <;> dsimp <;> omega
/-- Underlying $\mathbb{Z} \times \mathbb{Z}$ coordinates of `boxCoordEquiv`. -/
@[simp, grind =] lemma boxCoordEquiv_apply_coe {L : ℕ} (v : Vertex L) :
    (boxCoordEquiv L v : ℤ × ℤ) = ((v.1.1 : ℤ) + 1, (v.2.1 : ℤ) + 1) := rfl
/-- `boxCoordEquiv` intertwines adjacency in `latticeGraph L` with `Combinatorics.Grid.gridGraphZ2`.
-/
theorem boxCoordEquiv_adj_iff {L : ℕ} (u v : Vertex L) :
    Combinatorics.Grid.gridGraphZ2.Adj (boxCoordEquiv L u).1 (boxCoordEquiv L v).1 ↔
      (latticeGraph L).Adj u v := by
  rw [Combinatorics.Grid.gridGraphZ2_adj, boxCoordEquiv_apply_coe, boxCoordEquiv_apply_coe,
    Combinatorics.Grid.rectGridGraph_adj, Combinatorics.Grid.rectGridDist_def]; dsimp only; omega
private def coordNeighbors {L : ℕ} (i : Fin L) : Finset (Fin L) :=
  (if h : 0 < (i : ℕ) then {⟨(i : ℕ) - 1, by omega⟩} else ∅) ∪
    (if h : (i : ℕ) + 1 < L then {⟨(i : ℕ) + 1, by omega⟩} else ∅)
private lemma mem_coordNeighbors {L : ℕ} {i j : Fin L} :
    j ∈ coordNeighbors i ↔ (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i := by
  simp only [coordNeighbors, Finset.mem_union]
  have := i.2; have := j.2; split_ifs <;> simp [Fin.ext_iff] <;> omega
private lemma disjoint_coordNeighbors_parts {L : ℕ} (i : Fin L) :
    Disjoint (if h : 0 < (i : ℕ) then ({⟨(i : ℕ) - 1, by omega⟩} : Finset (Fin L)) else ∅)
      (if h : (i : ℕ) + 1 < L then ({⟨(i : ℕ) + 1, by omega⟩} : Finset (Fin L)) else ∅) := by
  rw [Finset.disjoint_left]; intro j hj1 hj2
  split_ifs at hj1 hj2 <;> simp [Fin.ext_iff] at hj1 hj2; omega
private lemma sum_coordNeighbors {L : ℕ} {M : Type*} [AddCommMonoid M] (i : Fin L)
    (g : Fin L → M) : ∑ j ∈ coordNeighbors i, g j =
      (if h : 0 < (i : ℕ) then g ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        (if h : (i : ℕ) + 1 < L then g ⟨(i : ℕ) + 1, by omega⟩ else 0) := by
  rw [coordNeighbors, Finset.sum_union (disjoint_coordNeighbors_parts i)]
  congr 1 <;> split_ifs <;> simp
private lemma card_coordNeighbors {L : ℕ} (i : Fin L) : (coordNeighbors i).card =
    (if 0 < (i : ℕ) then 1 else 0) + (if (i : ℕ) + 1 < L then 1 else 0) := by
  rw [coordNeighbors, Finset.card_union_of_disjoint (disjoint_coordNeighbors_parts i)]
  congr 1 <;> split_ifs <;> simp
private lemma card_coordNeighbors_le_two {L : ℕ} (i : Fin L) : (coordNeighbors i).card ≤ 2 := by
  rw [card_coordNeighbors]; split_ifs <;> omega
/-- Coordinate characterization of `(latticeGraph L).neighborFinset v`. -/
theorem mem_neighborFinset_latticeGraph {L : ℕ} {v w : Vertex L} :
    w ∈ (latticeGraph L).neighborFinset v ↔
      (v.1 = w.1 ∧ ((v.2 : ℕ) + 1 = w.2 ∨ (w.2 : ℕ) + 1 = v.2)) ∨
        (v.2 = w.2 ∧ ((v.1 : ℕ) + 1 = w.1 ∨ (w.1 : ℕ) + 1 = v.1)) := by
  rw [SimpleGraph.mem_neighborFinset, Combinatorics.Grid.rectGridGraph_adj_iff]
private def vertNeighborFinset {L : ℕ} (v : Vertex L) : Finset (Vertex L) :=
  (coordNeighbors v.1).map ⟨fun r' ↦ (r', v.2), fun _ _ h ↦ (Prod.mk.inj h).1⟩
private def horizNeighborFinset {L : ℕ} (v : Vertex L) : Finset (Vertex L) :=
  (coordNeighbors v.2).map ⟨fun c' ↦ (v.1, c'), fun _ _ h ↦ (Prod.mk.inj h).2⟩
private lemma disjoint_vert_horiz {L : ℕ} (v : Vertex L) :
    Disjoint (vertNeighborFinset v) (horizNeighborFinset v) := by
  rw [Finset.disjoint_left]; intro w hw1 hw2
  simp only [vertNeighborFinset, horizNeighborFinset, Finset.mem_map, mem_coordNeighbors] at hw1 hw2
  rcases hw1 with ⟨r', hr', rfl⟩; rcases hw2 with ⟨_, _, heq⟩
  have hrv : r' = v.1 := (Prod.mk.inj heq).1.symm; subst hrv; omega
private lemma neighborFinset_eq_vert_union_horiz {L : ℕ} (v : Vertex L) :
    (latticeGraph L).neighborFinset v = vertNeighborFinset v ∪ horizNeighborFinset v := by
  ext w; rw [mem_neighborFinset_latticeGraph, Finset.mem_union]
  simp only [vertNeighborFinset, horizNeighborFinset, Finset.mem_map, mem_coordNeighbors]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨w.2, h2, Prod.ext h1 rfl⟩)
      (fun ⟨h2, h1⟩ ↦ Or.inl ⟨w.1, h1, Prod.ext rfl h2⟩),
    fun h ↦ h.elim (fun ⟨_, hr', hw⟩ ↦ hw ▸ Or.inr ⟨rfl, hr'⟩)
      (fun ⟨_, hc', hw⟩ ↦ hw ▸ Or.inl ⟨rfl, hc'⟩)⟩
private lemma sum_neighborFinset_latticeGraph {L : ℕ} {M : Type*} [AddCommMonoid M] (v : Vertex L)
    (f : Vertex L → M) : ∑ w ∈ (latticeGraph L).neighborFinset v, f w =
      (∑ r' ∈ coordNeighbors v.1, f (r', v.2)) + (∑ c' ∈ coordNeighbors v.2, f (v.1, c')) := by
  rw [neighborFinset_eq_vert_union_horiz, Finset.sum_union (disjoint_vert_horiz v),
    vertNeighborFinset, horizNeighborFinset, Finset.sum_map, Finset.sum_map]; rfl
/-- Exact formula for the lattice degree of any vertex $v \in \mathrm{Vertex}\,L$. -/
theorem latticeGraph_degree_eq {L : ℕ} (v : Vertex L) : (latticeGraph L).degree v =
    (if 0 < v.1.1 then 1 else 0) + (if v.1.1 + 1 < L then 1 else 0) +
      ((if 0 < v.2.1 then 1 else 0) + (if v.2.1 + 1 < L then 1 else 0)) := by
  rw [SimpleGraph.degree, neighborFinset_eq_vert_union_horiz,
    Finset.card_union_of_disjoint (disjoint_vert_horiz v), vertNeighborFinset, horizNeighborFinset,
    Finset.card_map, Finset.card_map, card_coordNeighbors, card_coordNeighbors]
/-- Every vertex in `latticeGraph L` has degree at most $4$. -/
theorem latticeGraph_degree_le_four {L : ℕ} (v : Vertex L) : (latticeGraph L).degree v ≤ 4 := by
  rw [latticeGraph_degree_eq]; split_ifs <;> omega
/-- Number of edges $4 - \deg(v)$ connecting box vertex $v$ to the sink $s$ in the wired lattice. -/
def sinkEdgeMultiplicity {L : ℕ} (v : Vertex L) : ℕ := 4 - (latticeGraph L).degree v
/-- Definitional unfolding of `sinkEdgeMultiplicity`. -/
lemma sinkEdgeMultiplicity_def {L : ℕ} (v : Vertex L) :
    sinkEdgeMultiplicity v = 4 - (latticeGraph L).degree v := rfl
/-- The internal lattice degree of $v$ plus its sink-edge multiplicity equals $4$. -/
theorem degree_add_sinkEdgeMultiplicity {L : ℕ} (v : Vertex L) :
    (latticeGraph L).degree v + sinkEdgeMultiplicity v = 4 := by
  have := latticeGraph_degree_le_four v; rw [sinkEdgeMultiplicity_def]; omega
/-- Edge multiplicity of the wired lattice multigraph on $\mathrm{Option}\,(\mathrm{Vertex}\,L)$,
where `none` is the sink $s$ (self-loops removed) and `some v` is box vertex $v$. -/
def wiredEdgeMultiplicity (L : ℕ) : Option (Vertex L) → Option (Vertex L) → ℕ
  | none, none => 0
  | none, some v => sinkEdgeMultiplicity v
  | some v, none => sinkEdgeMultiplicity v
  | some u, some v => if (latticeGraph L).Adj u v then 1 else 0
/-- All self-loops at the sink `none` are removed in the wired lattice. -/
@[simp, grind =] theorem wiredEdgeMultiplicity_none_none (L : ℕ) :
    wiredEdgeMultiplicity L none none = 0 := rfl
/-- Edge multiplicity between the sink `none` and `some v` is `sinkEdgeMultiplicity v`. -/
@[simp, grind =] lemma wiredEdgeMultiplicity_none_some {L : ℕ} (v : Vertex L) :
    wiredEdgeMultiplicity L none (some v) = sinkEdgeMultiplicity v := rfl
/-- Edge multiplicity between `some v` and the sink `none` is `sinkEdgeMultiplicity v`. -/
@[simp, grind =] lemma wiredEdgeMultiplicity_some_none {L : ℕ} (v : Vertex L) :
    wiredEdgeMultiplicity L (some v) none = sinkEdgeMultiplicity v := rfl
/-- Edge multiplicity between `some u` and `some v` is the adjacency indicator in `latticeGraph L`.
-/
@[simp, grind =] lemma wiredEdgeMultiplicity_some_some {L : ℕ} (u v : Vertex L) :
    wiredEdgeMultiplicity L (some u) (some v) = if (latticeGraph L).Adj u v then 1 else 0 := rfl
/-- No vertex of the wired lattice has a self-loop. -/
@[simp, grind =] theorem wiredEdgeMultiplicity_self {L : ℕ} (x : Option (Vertex L)) :
    wiredEdgeMultiplicity L x x = 0 := by cases x <;> simp
/-- Symmetry of `wiredEdgeMultiplicity` on the wired lattice. -/
theorem wiredEdgeMultiplicity_comm (L : ℕ) (x y : Option (Vertex L)) :
    wiredEdgeMultiplicity L x y = wiredEdgeMultiplicity L y x := by
  cases x <;> cases y <;> simp [SimpleGraph.adj_comm]
/-- Every box vertex `some v` has total degree $4$ in the wired lattice multigraph. -/
theorem sum_wiredEdgeMultiplicity_some {L : ℕ} (v : Vertex L) :
    ∑ y : Option (Vertex L), wiredEdgeMultiplicity L (some v) y = 4 := by
  rw [Fintype.sum_option, wiredEdgeMultiplicity_some_none]
  have hdeg : (∑ u : Vertex L, wiredEdgeMultiplicity L (some v) (some u)) =
      (latticeGraph L).degree v := by
    simp only [wiredEdgeMultiplicity_some_some, Finset.sum_boole, Nat.cast_id]
    have hflt : Finset.univ.filter ((latticeGraph L).Adj v) =
        (latticeGraph L).neighborFinset v := by ext u; simp [SimpleGraph.mem_neighborFinset]
    rw [hflt, SimpleGraph.degree]
  rw [hdeg, add_comm, degree_add_sinkEdgeMultiplicity]
/-- For $L \ge 2$, every corner vertex of the $L \times L$ box has $2$ edges to the sink. -/
theorem sinkEdgeMultiplicity_eq_two_of_corner {L : ℕ} (hL : 2 ≤ L) {v : Vertex L}
    (hv : (v.1.1 = 0 ∨ v.1.1 + 1 = L) ∧ (v.2.1 = 0 ∨ v.2.1 + 1 = L)) :
    sinkEdgeMultiplicity v = 2 := by
  rw [sinkEdgeMultiplicity_def, latticeGraph_degree_eq]
  have := v.1.2; have := v.2.2; split_ifs <;> omega
/-- For $L \ge 2$, every non-corner boundary vertex of the box has $1$ edge to the sink. -/
theorem sinkEdgeMultiplicity_eq_one_of_boundary_not_corner {L : ℕ} (hL : 2 ≤ L) {v : Vertex L}
    (hb : v.1.1 = 0 ∨ v.1.1 + 1 = L ∨ v.2.1 = 0 ∨ v.2.1 + 1 = L)
    (hc : ¬ ((v.1.1 = 0 ∨ v.1.1 + 1 = L) ∧ (v.2.1 = 0 ∨ v.2.1 + 1 = L))) :
    sinkEdgeMultiplicity v = 1 := by
  rw [sinkEdgeMultiplicity_def, latticeGraph_degree_eq]
  have := v.1.2; have := v.2.2; split_ifs <;> omega
/-- Every interior vertex of the $L \times L$ box has $0$ edges to the sink. -/
theorem sinkEdgeMultiplicity_eq_zero_of_interior {L : ℕ} {v : Vertex L}
    (hv : 0 < v.1.1 ∧ v.1.1 + 1 < L ∧ 0 < v.2.1 ∧ v.2.1 + 1 < L) :
    sinkEdgeMultiplicity v = 0 := by
  rw [sinkEdgeMultiplicity_def, latticeGraph_degree_eq]; split_ifs <;> omega

/-! ### Sandpiles, Stability, Criticality, and Operators -/

/-- A sandpile configuration $\eta : V \to \mathbb{Z}$ on the $L \times L$ wired lattice box. -/
abbrev Sandpile (L : ℕ) : Type := Vertex L → ℤ
/-- The total mass $m(\eta) = \sum_{v \in V} \eta(v)$ of a sandpile $\eta$. -/
def sandpileMass {L : ℕ} (η : Sandpile L) : ℤ := ∑ v : Vertex L, η v
/-- Definitional unfolding of `sandpileMass`. -/
lemma sandpileMass_def {L : ℕ} (η : Sandpile L) : sandpileMass η = ∑ v : Vertex L, η v := rfl
/-- A vertex $v \in V$ is stable in $\eta$ if $0 \le \eta(v) < 4$. -/
def IsStableVertex {L : ℕ} (η : Sandpile L) (v : Vertex L) : Prop := 0 ≤ η v ∧ η v < 4
/-- Characterization of vertex stability $0 \le \eta(v) < 4$. -/
@[simp, grind =] lemma isStableVertex_iff {L : ℕ} {η : Sandpile L} {v : Vertex L} :
    IsStableVertex η v ↔ 0 ≤ η v ∧ η v < 4 := Iff.rfl
/-- A sandpile $\eta$ is stable ($\eta \in \Omega$) if every vertex $v \in V$ is stable in $\eta$.
-/
def IsStable {L : ℕ} (η : Sandpile L) : Prop := ∀ v : Vertex L, IsStableVertex η v
/-- Definitional unfolding of `IsStable`. -/
lemma isStable_def {L : ℕ} (η : Sandpile L) :
    IsStable η = ∀ v : Vertex L, IsStableVertex η v := rfl
/-- Pointwise height characterization of `IsStable`. -/
lemma isStable_iff {L : ℕ} {η : Sandpile L} :
    IsStable η ↔ ∀ v : Vertex L, 0 ≤ η v ∧ η v < 4 := Iff.rfl
/-- The set $\Omega \subseteq \mathcal{X}$ of all stable sandpiles on $\mathrm{Vertex}\,L$. -/
def stableSandpiles (L : ℕ) : Set (Sandpile L) := {η | IsStable η}
/-- Membership in `stableSandpiles L` is `IsStable`. -/
@[simp, grind =] lemma mem_stableSandpiles_iff {L : ℕ} {η : Sandpile L} :
    η ∈ stableSandpiles L ↔ IsStable η := Iff.rfl
/-- Subtype of stable sandpiles $\Omega = \{\eta \mid \mathrm{IsStable}\,\eta\}$. -/
abbrev StableSandpile (L : ℕ) : Type := {η : Sandpile L // IsStable η}
/-- Canonical equivalence between stable sandpiles $\Omega$ and
$\mathrm{Vertex}\,L \to \mathrm{Fin}\,4$. -/
def stableSandpileEquiv (L : ℕ) : StableSandpile L ≃ (Vertex L → Fin 4) where
  toFun η v := ⟨(η.1 v).toNat, by have ⟨h0, h4⟩ := η.2 v; omega⟩
  invFun f :=
    ⟨fun v ↦ ((f v).1 : ℤ), fun v ↦ ⟨Int.natCast_nonneg _, by dsimp; exact_mod_cast (f v).2⟩⟩
  left_inv η := by ext v; dsimp; have ⟨h0, _⟩ := η.2 v; omega
  right_inv f := by ext v; simp
/-- Finite type instance on `StableSandpile L` transported along `stableSandpileEquiv`. -/
instance instFintypeStableSandpile (L : ℕ) : Fintype (StableSandpile L) :=
  Fintype.ofEquiv (Vertex L → Fin 4) (stableSandpileEquiv L).symm
/-- There are exactly $4^{L^2}$ stable sandpile configurations on the $L \times L$ box. -/
theorem card_stableSandpile (L : ℕ) : Fintype.card (StableSandpile L) = 4 ^ (L ^ 2) := by
  rw [Fintype.card_congr (stableSandpileEquiv L), Fintype.card_fun, Fintype.card_fin, card_vertex]
/-- A vertex $v \in V$ is critical in $\eta$ if $\eta(v) = 3$. -/
def IsCritical {L : ℕ} (η : Sandpile L) (v : Vertex L) : Prop := η v = 3
/-- Characterization of criticality $\eta(v) = 3$. -/
@[simp, grind =] lemma isCritical_iff {L : ℕ} {η : Sandpile L} {v : Vertex L} :
    IsCritical η v ↔ η v = 3 := Iff.rfl
/-- A vertex $v \in V$ is noncritical in $\eta$ if $\eta(v) < 3$. -/
def IsNoncritical {L : ℕ} (η : Sandpile L) (v : Vertex L) : Prop := η v < 3
/-- Characterization of noncriticality $\eta(v) < 3$. -/
@[simp, grind =] lemma isNoncritical_iff {L : ℕ} {η : Sandpile L} {v : Vertex L} :
    IsNoncritical η v ↔ η v < 3 := Iff.rfl
/-- The $L^2 \times L^2$ toppling matrix $\Delta$ on $\mathrm{Vertex}\,L$. -/
def topplingMatrix (L : ℕ) : Matrix (Vertex L) (Vertex L) ℤ :=
  Matrix.of fun u v ↦ if u = v then 4 else if (latticeGraph L).Adj u v then -1 else 0
/-- Matrix entry evaluation of `topplingMatrix`. -/
@[simp, grind =] lemma topplingMatrix_apply {L : ℕ} (u v : Vertex L) :
    topplingMatrix L u v = if u = v then 4 else if (latticeGraph L).Adj u v then -1 else 0 := rfl
/-- Symmetry of the toppling matrix $\Delta$. -/
theorem topplingMatrix_symm (L : ℕ) (u v : Vertex L) :
    topplingMatrix L u v = topplingMatrix L v u := by
  simp only [topplingMatrix_apply, eq_comm, SimpleGraph.adj_comm]
/-- The grain-addition operator $\alpha_v : \mathcal{X} \to \mathcal{X}$ at vertex $v$. -/
def addGrain {L : ℕ} (v : Vertex L) (η : Sandpile L) : Sandpile L :=
  fun w ↦ if w = v then η w + 1 else η w
/-- Pointwise evaluation of `addGrain`. -/
@[simp, grind =] lemma addGrain_apply {L : ℕ} (v : Vertex L) (η : Sandpile L) (w : Vertex L) :
    addGrain v η w = if w = v then η w + 1 else η w := rfl
/-- The grain-removal operator $\gamma_v : \mathcal{X} \to \mathcal{X}$ emptying vertex $v$. -/
def removeGrains {L : ℕ} (v : Vertex L) (η : Sandpile L) : Sandpile L :=
  fun w ↦ if w = v then 0 else η w
/-- Pointwise evaluation of `removeGrains`. -/
@[simp, grind =] lemma removeGrains_apply {L : ℕ} (v : Vertex L) (η : Sandpile L) (w : Vertex L) :
    removeGrains v η w = if w = v then 0 else η w := rfl
/-- The toppling operator $\tau_v : \mathcal{X} \to \mathcal{X}$ given by
$(\tau_v \eta)(w) = \eta(w) - \Delta_{v,w}$. -/
def topple {L : ℕ} (v : Vertex L) (η : Sandpile L) : Sandpile L :=
  fun w ↦ η w - topplingMatrix L v w
/-- Pointwise evaluation of `topple`. -/
@[simp, grind =] lemma topple_apply {L : ℕ} (v : Vertex L) (η : Sandpile L) (w : Vertex L) :
    topple v η w = η w - topplingMatrix L v w := rfl
/-- Toppling vertex $v$ decreases the height at $v$ by $4$. -/
lemma topple_self {L : ℕ} (v : Vertex L) (η : Sandpile L) : topple v η v = η v - 4 := by simp
/-- Toppling vertex $v$ increases the height at each lattice neighbor $w \sim v$ by $1$. -/
lemma topple_of_adj {L : ℕ} {v w : Vertex L} (h : (latticeGraph L).Adj v w) (η : Sandpile L) :
    topple v η w = η w + 1 := by
  rw [topple_apply, topplingMatrix_apply]; simp only [h.ne, ↓reduceIte, h]; omega
/-- Toppling vertex $v$ leaves non-adjacent vertices $w \ne v$ unchanged. -/
lemma topple_of_ne_of_not_adj {L : ℕ} {v w : Vertex L} (hne : v ≠ w)
    (hnadj : ¬ (latticeGraph L).Adj v w) (η : Sandpile L) : topple v η w = η w := by
  rw [topple_apply, topplingMatrix_apply]; simp only [hne, ↓reduceIte, hnadj, sub_zero]
/-- The identity operator $I : \mathcal{X} \to \mathcal{X}$ on sandpiles. -/
def identityOp (L : ℕ) : Sandpile L → Sandpile L := fun η ↦ η
/-- Evaluation of `identityOp`. -/
@[simp, grind =] lemma identityOp_apply {L : ℕ} (η : Sandpile L) : identityOp L η = η := rfl
/-- Toppling a vertex $v \in V$ is legal with respect to $\eta$ if $\eta(v) > 3$. -/
def IsLegalTopple {L : ℕ} (η : Sandpile L) (v : Vertex L) : Prop := 3 < η v
/-- Characterization of legal toppling $\eta(v) > 3$. -/
@[simp, grind =] lemma isLegalTopple_iff {L : ℕ} {η : Sandpile L} {v : Vertex L} :
    IsLegalTopple η v ↔ 3 < η v := Iff.rfl
/-- Toppling operators commute: $\tau_u (\tau_v \eta) = \tau_v (\tau_u \eta)$. -/
theorem topple_comm {L : ℕ} (u v : Vertex L) (η : Sandpile L) :
    topple u (topple v η) = topple v (topple u η) := by ext w; simp only [topple_apply]; ring
/-- Addition operators commute: $\alpha_u (\alpha_v \eta) = \alpha_v (\alpha_u \eta)$. -/
theorem addGrain_comm {L : ℕ} (u v : Vertex L) (η : Sandpile L) :
    addGrain u (addGrain v η) = addGrain v (addGrain u η) := by
  ext w; simp only [addGrain_apply]; split_ifs <;> ring
/-- Toppling operators commute with grain-addition operators. -/
theorem topple_addGrain_comm {L : ℕ} (u v : Vertex L) (η : Sandpile L) :
    topple u (addGrain v η) = addGrain v (topple u η) := by
  ext w; simp only [topple_apply, addGrain_apply]; split_ifs <;> ring
/-- Toppling is monotone with respect to the pointwise order on sandpiles. -/
theorem topple_mono {L : ℕ} {η₁ η₂ : Sandpile L} (h : η₁ ≤ η₂) (v : Vertex L) :
    topple v η₁ ≤ topple v η₂ := fun w ↦ by
  have hw : η₁ w ≤ η₂ w := h w; simp only [topple_apply]; omega
/-- Grain addition is monotone with respect to the pointwise order on sandpiles. -/
theorem addGrain_mono {L : ℕ} {η₁ η₂ : Sandpile L} (h : η₁ ≤ η₂) (v : Vertex L) :
    addGrain v η₁ ≤ addGrain v η₂ := fun w ↦ by
  have hw : η₁ w ≤ η₂ w := h w; simp only [addGrain_apply]; split_ifs <;> omega
/-- Adding a grain at $v$ pointwise dominates the original sandpile $\eta$. -/
theorem le_addGrain {L : ℕ} (v : Vertex L) (η : Sandpile L) : η ≤ addGrain v η := fun w ↦ by
  simp only [addGrain_apply]; split_ifs <;> omega
/-- Emptying vertex $v$ on a nonnegative sandpile $\eta$ yields $\gamma_v \eta \le \eta$. -/
theorem removeGrains_le_of_nonneg {L : ℕ} {η : Sandpile L} (hη : ∀ w, 0 ≤ η w) (v : Vertex L) :
    removeGrains v η ≤ η := fun w ↦ by
  have := hη w; simp only [removeGrains_apply]; split_ifs <;> omega
/-- Removing all grains from any vertex preserves sandpile stability. -/
theorem isStable_removeGrains {L : ℕ} {η : Sandpile L} (hη : IsStable η) (v : Vertex L) :
    IsStable (removeGrains v η) := fun w ↦ by
  obtain ⟨h0, h4⟩ := hη w; simp only [isStableVertex_iff, removeGrains_apply]; split_ifs <;> omega
/-- Adding a sand grain increases total sandpile mass by $1$. -/
theorem sandpileMass_addGrain {L : ℕ} (v : Vertex L) (η : Sandpile L) :
    sandpileMass (addGrain v η) = sandpileMass η + 1 := by
  have h : ∀ w : Vertex L, addGrain v η w = η w + (if w = v then 1 else 0) := fun w ↦ by
    simp only [addGrain_apply]; split_ifs <;> ring
  rw [sandpileMass_def, sandpileMass_def]; simp_rw [h, Finset.sum_add_distrib]; simp
private lemma filter_erase_adj_eq {L : ℕ} (v : Vertex L) :
    (Finset.univ.erase v).filter ((latticeGraph L).Adj v) = (latticeGraph L).neighborFinset v := by
  ext w; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
    SimpleGraph.mem_neighborFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩
/-- Toppling vertex $v$ decreases total sandpile mass by `sinkEdgeMultiplicity v`. -/
theorem sandpileMass_topple {L : ℕ} (v : Vertex L) (η : Sandpile L) :
    sandpileMass (topple v η) = sandpileMass η - (sinkEdgeMultiplicity v : ℤ) := by
  rw [sandpileMass_def, sandpileMass_def]; simp only [topple_apply, Finset.sum_sub_distrib]
  have hlap : (∑ w : Vertex L, topplingMatrix L v w) = (sinkEdgeMultiplicity v : ℤ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), topplingMatrix_apply]
    simp only [↓reduceIte]
    have hite : ∀ w ∈ Finset.univ.erase v,
        topplingMatrix L v w = if (latticeGraph L).Adj v w then (-1 : ℤ) else 0 := fun w hw ↦ by
      have hne : v ≠ w := (Finset.ne_of_mem_erase hw).symm
      rw [topplingMatrix_apply]; simp only [hne, ↓reduceIte]
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, filter_erase_adj_eq, Finset.sum_const,
      ← SimpleGraph.degree, smul_neg, nsmul_one, sinkEdgeMultiplicity_def]
    have := latticeGraph_degree_le_four v; omega
  linarith

/-! ### Legal Toppling Sequences and Dhar's Abelian Stabilization -/

/-- Left-to-right application of toppling sequence $s = [v_1, \ldots, v_k]$. -/
def toppleSeq {L : ℕ} (s : List (Vertex L)) (η : Sandpile L) : Sandpile L :=
  s.foldl (fun ξ v ↦ topple v ξ) η
/-- Definitional unfolding of `toppleSeq`. -/
lemma toppleSeq_def {L : ℕ} (s : List (Vertex L)) (η : Sandpile L) :
    toppleSeq s η = s.foldl (fun ξ v ↦ topple v ξ) η := rfl
/-- Applying the empty toppling sequence leaves $\eta$ unchanged. -/
@[simp, grind =] lemma toppleSeq_nil {L : ℕ} (η : Sandpile L) : toppleSeq [] η = η := rfl
/-- Cons recursion for `toppleSeq`. -/
@[simp, grind =] lemma toppleSeq_cons {L : ℕ} (v : Vertex L) (s : List (Vertex L))
    (η : Sandpile L) : toppleSeq (v :: s) η = toppleSeq s (topple v η) := rfl
/-- Concatenation rule for `toppleSeq`. -/
@[simp, grind =] lemma toppleSeq_append {L : ℕ} (s₁ s₂ : List (Vertex L)) (η : Sandpile L) :
    toppleSeq (s₁ ++ s₂) η = toppleSeq s₂ (toppleSeq s₁ η) := List.foldl_append
/-- `toppleSeq` commutes with every single-vertex toppling operator $\tau_v$. -/
theorem toppleSeq_topple_comm {L : ℕ} (s : List (Vertex L)) (v : Vertex L) (η : Sandpile L) :
    toppleSeq s (topple v η) = topple v (toppleSeq s η) := by
  induction s generalizing η with
  | nil => rfl
  | cons u t ih => rw [toppleSeq_cons, topple_comm, ih, toppleSeq_cons]
/-- `toppleSeq` commutes with every grain-addition operator $\alpha_v$. -/
theorem toppleSeq_addGrain_comm {L : ℕ} (s : List (Vertex L)) (v : Vertex L) (η : Sandpile L) :
    toppleSeq s (addGrain v η) = addGrain v (toppleSeq s η) := by
  induction s generalizing η with
  | nil => rfl
  | cons u t ih => rw [toppleSeq_cons, topple_addGrain_comm, ih, toppleSeq_cons]
/-- Monotonicity of `toppleSeq` in the initial sandpile configuration. -/
theorem toppleSeq_mono {L : ℕ} {η₁ η₂ : Sandpile L} (h : η₁ ≤ η₂) (s : List (Vertex L)) :
    toppleSeq s η₁ ≤ toppleSeq s η₂ := by
  induction s generalizing η₁ η₂ with
  | nil => exact h
  | cons v t ih => exact ih (topple_mono h v)
/-- Explicit height formula after applying any toppling sequence $s$ in terms of vertex counts. -/
theorem toppleSeq_apply {L : ℕ} (s : List (Vertex L)) (η : Sandpile L) (w : Vertex L) :
    toppleSeq s η w = η w - 4 * (s.count w : ℤ) +
      ∑ u ∈ (latticeGraph L).neighborFinset w, (s.count u : ℤ) := by
  induction s generalizing η with
  | nil => simp
  | cons v t ih =>
    rw [toppleSeq_cons, ih]
    by_cases hvw : v = w
    · subst hvw
      have hsum : (∑ u ∈ (latticeGraph L).neighborFinset v, ((v :: t).count u : ℤ)) =
          ∑ u ∈ (latticeGraph L).neighborFinset v, (t.count u : ℤ) :=
        Finset.sum_congr rfl fun u hu ↦ by
          rw [SimpleGraph.mem_neighborFinset] at hu; rw [List.count_cons_of_ne hu.ne]
      rw [topple_self, List.count_cons_self, hsum]; push_cast; ring
    · by_cases hadj : (latticeGraph L).Adj v w
      · have hv_mem : v ∈ (latticeGraph L).neighborFinset w := by
          rw [SimpleGraph.mem_neighborFinset]; exact hadj.symm
        have hsum : (∑ u ∈ (latticeGraph L).neighborFinset w, ((v :: t).count u : ℤ)) =
            (∑ u ∈ (latticeGraph L).neighborFinset w, (t.count u : ℤ)) + 1 := by
          rw [← Finset.add_sum_erase _ _ hv_mem,
            ← Finset.add_sum_erase _ (fun u ↦ (t.count u : ℤ)) hv_mem]
          have hrest : (∑ u ∈ ((latticeGraph L).neighborFinset w).erase v, ((v :: t).count u : ℤ)) =
              ∑ u ∈ ((latticeGraph L).neighborFinset w).erase v, (t.count u : ℤ) :=
            Finset.sum_congr rfl fun u hu ↦ by
              rw [List.count_cons_of_ne (Finset.ne_of_mem_erase hu).symm]
          rw [hrest, List.count_cons_self]; push_cast; ring
        rw [topple_of_adj hadj, List.count_cons_of_ne hvw, hsum]; ring
      · have hsum : (∑ u ∈ (latticeGraph L).neighborFinset w, ((v :: t).count u : ℤ)) =
            ∑ u ∈ (latticeGraph L).neighborFinset w, (t.count u : ℤ) :=
          Finset.sum_congr rfl fun u hu ↦ by
            rw [SimpleGraph.mem_neighborFinset] at hu
            have hvu : v ≠ u := by rintro rfl; exact hadj hu.symm
            rw [List.count_cons_of_ne hvu]
        rw [topple_of_ne_of_not_adj hvw hadj, List.count_cons_of_ne hvw, hsum]
/-- Two toppling sequences with identical vertex-multiplicity counts yield the same sandpile. -/
theorem toppleSeq_eq_of_count_eq {L : ℕ} {s₁ s₂ : List (Vertex L)}
    (h : ∀ v, s₁.count v = s₂.count v) (η : Sandpile L) :
    toppleSeq s₁ η = toppleSeq s₂ η := by ext w; simp [toppleSeq_apply, h]
/-- Permuting a toppling sequence leaves the resulting sandpile unchanged. -/
theorem toppleSeq_perm {L : ℕ} {s₁ s₂ : List (Vertex L)} (h : s₁.Perm s₂) (η : Sandpile L) :
    toppleSeq s₁ η = toppleSeq s₂ η := toppleSeq_eq_of_count_eq h.count_eq η
/-- Predicate asserting that $s$ is a legal toppling sequence starting from $\eta$. -/
def IsLegalSeq {L : ℕ} (η : Sandpile L) : List (Vertex L) → Prop
  | [] => True
  | v :: s => IsLegalTopple η v ∧ IsLegalSeq (topple v η) s
/-- The empty sequence is always legal. -/
@[simp] lemma isLegalSeq_nil {L : ℕ} (η : Sandpile L) : IsLegalSeq η [] := trivial
/-- Cons characterization of `IsLegalSeq`. -/
@[simp, grind =] lemma isLegalSeq_cons {L : ℕ} (η : Sandpile L) (v : Vertex L)
    (s : List (Vertex L)) :
    IsLegalSeq η (v :: s) ↔ IsLegalTopple η v ∧ IsLegalSeq (topple v η) s := Iff.rfl
/-- Concatenation characterization of `IsLegalSeq`. -/
theorem isLegalSeq_append {L : ℕ} (η : Sandpile L) (s₁ s₂ : List (Vertex L)) :
    IsLegalSeq η (s₁ ++ s₂) ↔ IsLegalSeq η s₁ ∧ IsLegalSeq (toppleSeq s₁ η) s₂ := by
  induction s₁ generalizing η with
  | nil => simp
  | cons v t ih =>
    rw [List.cons_append, isLegalSeq_cons, ih, toppleSeq_cons, ← and_assoc, ← isLegalSeq_cons]
/-- Legal toppling sequences remain legal when the initial sandpile increases pointwise. -/
theorem isLegalSeq_mono {L : ℕ} {η₁ η₂ : Sandpile L} (h : η₁ ≤ η₂) {s : List (Vertex L)}
    (hs : IsLegalSeq η₁ s) : IsLegalSeq η₂ s := by
  induction s generalizing η₁ η₂ with
  | nil => trivial
  | cons v t ih =>
    have hvw : η₁ v ≤ η₂ v := h v
    exact ⟨by have hv := hs.1; simp only [isLegalTopple_iff] at hv ⊢; omega,
      ih (topple_mono h v) hs.2⟩
/-- A toppling sequence $s$ is stabilizing for $\eta$ if it is legal and leaves all heights $\le 3$.
-/
def IsStabilizingSeq {L : ℕ} (η : Sandpile L) (s : List (Vertex L)) : Prop :=
  IsLegalSeq η s ∧ ∀ v : Vertex L, toppleSeq s η v ≤ 3
/-- Definitional unfolding of `IsStabilizingSeq`. -/
lemma isStabilizingSeq_def {L : ℕ} (η : Sandpile L) (s : List (Vertex L)) :
    IsStabilizingSeq η s = (IsLegalSeq η s ∧ ∀ v : Vertex L, toppleSeq s η v ≤ 3) := rfl
/-- Characterization of `IsStabilizingSeq`. -/
@[simp, grind =] lemma isStabilizingSeq_iff {L : ℕ} {η : Sandpile L} {s : List (Vertex L)} :
    IsStabilizingSeq η s ↔ IsLegalSeq η s ∧ ∀ v : Vertex L, toppleSeq s η v ≤ 3 := Iff.rfl
private lemma min_zero_le_min_topple {L : ℕ} {η : Sandpile L} {u : Vertex L}
    (hu : IsLegalTopple η u) (v : Vertex L) : min (η v) 0 ≤ min (topple u η v) 0 := by
  rw [isLegalTopple_iff] at hu; simp only [topple_apply, topplingMatrix_apply]
  split_ifs <;> subst_vars <;> omega
/-- Every legal toppling sequence preserves the lower bound $\min(\eta(v), 0)$ at each vertex $v$.
-/
theorem min_zero_le_toppleSeq_of_isLegalSeq {L : ℕ} {η : Sandpile L} {s : List (Vertex L)}
    (hs : IsLegalSeq η s) (v : Vertex L) : min (η v) 0 ≤ toppleSeq s η v := by
  induction s generalizing η with
  | nil => exact min_le_left _ _
  | cons u t ih => exact (min_zero_le_min_topple hs.1 v).trans (ih hs.2)
/-- Legal toppling sequences preserve nonnegativity of sandpile heights. -/
theorem nonneg_toppleSeq_of_isLegalSeq {L : ℕ} {η : Sandpile L} {s : List (Vertex L)}
    (hη : ∀ v, 0 ≤ η v) (hs : IsLegalSeq η s) (v : Vertex L) : 0 ≤ toppleSeq s η v := by
  have := min_zero_le_toppleSeq_of_isLegalSeq hs v; have := hη v; omega
/-- Any stabilizing sequence from a nonnegative sandpile produces a stable sandpile in $\Omega$. -/
theorem isStable_toppleSeq_of_isStabilizingSeq {L : ℕ} {η : Sandpile L} {s : List (Vertex L)}
    (hη : ∀ v, 0 ≤ η v) (hs : IsStabilizingSeq η s) : IsStable (toppleSeq s η) := fun v ↦
  ⟨nonneg_toppleSeq_of_isLegalSeq hη hs.1 v, by have := hs.2 v; omega⟩

/-! #### Superharmonic Row Potential, Finite Stabilization, and Least-Action Principle -/

private def rowWeight {L : ℕ} (v : Vertex L) : ℕ := (v.1.1 + 1) * (L - v.1.1)
private def rowPotential {L : ℕ} (η : Sandpile L) : ℤ := ∑ v : Vertex L, (rowWeight v : ℤ) * η v
private lemma sum_neighbor_rowWeight_le {L : ℕ} (v : Vertex L) :
    (∑ u ∈ (latticeGraph L).neighborFinset v, (rowWeight u : ℤ)) ≤ 4 * (rowWeight v : ℤ) - 2 := by
  rw [sum_neighborFinset_latticeGraph, sum_coordNeighbors]
  have hv1 := v.1.2
  have hprev : (if h : 0 < v.1.1 then
      (rowWeight (L := L) (⟨v.1.1 - 1, by omega⟩, v.2) : ℤ) else 0) =
      (v.1.1 : ℤ) * ((L : ℤ) - ((v.1.1 : ℤ) - 1)) := by
    split_ifs with h
    · simp only [rowWeight]
      have hsub1 : v.1.1 - 1 + 1 = v.1.1 := by omega
      have hsub2 : ((L - (v.1.1 - 1) : ℕ) : ℤ) = (L : ℤ) - ((v.1.1 : ℤ) - 1) := by omega
      rw [hsub1, Nat.cast_mul, hsub2]
    · have hz : v.1.1 = 0 := by omega
      simp [hz]
  have hnext : (if h : v.1.1 + 1 < L then
      (rowWeight (L := L) (⟨v.1.1 + 1, by omega⟩, v.2) : ℤ) else 0) =
      ((v.1.1 : ℤ) + 2) * ((L : ℤ) - ((v.1.1 : ℤ) + 1)) := by
    split_ifs with h
    · simp only [rowWeight]
      have hsub : ((L - (v.1.1 + 1) : ℕ) : ℤ) = (L : ℤ) - ((v.1.1 : ℤ) + 1) := by omega
      rw [Nat.cast_mul, hsub]; push_cast; ring
    · have hz : (L : ℤ) - ((v.1.1 : ℤ) + 1) = 0 := by omega
      rw [hz, mul_zero]
  have hvert : (v.1.1 : ℤ) * ((L : ℤ) - ((v.1.1 : ℤ) - 1)) +
      ((v.1.1 : ℤ) + 2) * ((L : ℤ) - ((v.1.1 : ℤ) + 1)) = 2 * (rowWeight v : ℤ) - 2 := by
    have hrw : (rowWeight v : ℤ) = ((v.1.1 : ℤ) + 1) * ((L : ℤ) - (v.1.1 : ℤ)) := by
      simp only [rowWeight, Nat.cast_mul]
      have hsub : ((L - v.1.1 : ℕ) : ℤ) = (L : ℤ) - (v.1.1 : ℤ) := by omega
      rw [hsub]; push_cast; rfl
    rw [hrw]; ring
  have hhoriz : (∑ c' ∈ coordNeighbors v.2, (rowWeight (v.1, c') : ℤ)) ≤ 2 * (rowWeight v : ℤ) := by
    have hconst : (∑ c' ∈ coordNeighbors v.2, (rowWeight (v.1, c') : ℤ)) =
        ((coordNeighbors v.2).card : ℤ) * (rowWeight v : ℤ) := by simp [rowWeight]
    rw [hconst]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_coordNeighbors_le_two v.2)
      (Int.natCast_nonneg _)
  linarith
private lemma rowPotential_topple_le {L : ℕ} (v : Vertex L) (η : Sandpile L) :
    rowPotential (topple v η) ≤ rowPotential η - 2 := by
  have hdiff : rowPotential η - rowPotential (topple v η) =
      4 * (rowWeight v : ℤ) - ∑ u ∈ (latticeGraph L).neighborFinset v, (rowWeight u : ℤ) := by
    rw [rowPotential, rowPotential, ← Finset.sum_sub_distrib]
    have hterm : ∀ w : Vertex L, (rowWeight w : ℤ) * η w - (rowWeight w : ℤ) * topple v η w =
        (rowWeight w : ℤ) * topplingMatrix L v w := fun w ↦ by simp only [topple_apply]; ring
    simp_rw [hterm]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), topplingMatrix_apply]
    simp only [↓reduceIte]; rw [mul_comm]
    have hite : ∀ w ∈ Finset.univ.erase v, (rowWeight w : ℤ) * topplingMatrix L v w =
        if (latticeGraph L).Adj v w then -(rowWeight w : ℤ) else 0 := fun w hw ↦ by
      have hne : v ≠ w := (Finset.ne_of_mem_erase hw).symm
      rw [topplingMatrix_apply]; simp only [hne, ↓reduceIte]; split_ifs <;> ring
    have hrest : (∑ w ∈ Finset.univ.erase v, (rowWeight w : ℤ) * topplingMatrix L v w) =
        -(∑ u ∈ (latticeGraph L).neighborFinset v, (rowWeight u : ℤ)) := by
      rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, filter_erase_adj_eq,
        Finset.sum_neg_distrib]
    linarith
  linarith [sum_neighbor_rowWeight_le v]
private lemma rowPotential_toppleSeq_le {L : ℕ} (s : List (Vertex L)) (η : Sandpile L) :
    rowPotential (toppleSeq s η) ≤ rowPotential η - 2 * (s.length : ℤ) := by
  induction s generalizing η with
  | nil => simp
  | cons v t ih =>
    rw [toppleSeq_cons, List.length_cons]
    have := rowPotential_topple_le v η; have := ih (topple v η); push_cast; linarith
/-- Uniform finite bound on the length of all legal toppling sequences starting from $\eta$. -/
theorem exists_legalSeq_length_bound {L : ℕ} (η : Sandpile L) :
    ∃ B : ℕ, ∀ s : List (Vertex L), IsLegalSeq η s → s.length ≤ B := by
  let minPot : ℤ := ∑ v : Vertex L, (rowWeight v : ℤ) * min (η v) 0
  refine ⟨(rowPotential η - minPot).toNat, fun s hs ↦ ?_⟩
  have hlow : minPot ≤ rowPotential (toppleSeq s η) := Finset.sum_le_sum fun v _ ↦
    mul_le_mul_of_nonneg_left (min_zero_le_toppleSeq_of_isLegalSeq hs v) (Int.natCast_nonneg _)
  have := rowPotential_toppleSeq_le s η; omega
/-- Every sandpile configuration $\eta$ admits a finite stabilizing legal toppling sequence. -/
theorem exists_isStabilizingSeq {L : ℕ} (η : Sandpile L) :
    ∃ s : List (Vertex L), IsStabilizingSeq η s := by
  obtain ⟨B, hB⟩ := exists_legalSeq_length_bound η
  suffices ∀ k : ℕ, ∀ s : List (Vertex L), IsLegalSeq η s → B - s.length ≤ k →
      ∃ t : List (Vertex L), IsStabilizingSeq η t from this B [] trivial (Nat.sub_le B 0)
  intro k; induction k with
  | zero =>
    intro s hs hk; by_cases hstab : ∀ v : Vertex L, toppleSeq s η v ≤ 3
    · exact ⟨s, hs, hstab⟩
    · push Not at hstab; obtain ⟨v, hv⟩ := hstab
      have hlen := hB (s ++ [v]) ((isLegalSeq_append η s [v]).mpr ⟨hs, hv, trivial⟩)
      rw [List.length_append, List.length_singleton] at hlen; omega
  | succ k ih =>
    intro s hs hk; by_cases hstab : ∀ v : Vertex L, toppleSeq s η v ≤ 3
    · exact ⟨s, hs, hstab⟩
    · push Not at hstab; obtain ⟨v, hv⟩ := hstab
      have hleg : IsLegalSeq η (s ++ [v]) := (isLegalSeq_append η s [v]).mpr ⟨hs, hv, trivial⟩
      have hlen := hB (s ++ [v]) hleg; rw [List.length_append, List.length_singleton] at hlen
      exact ih (s ++ [v]) hleg (by rw [List.length_append, List.length_singleton]; omega)
private lemma exists_split_first {α : Type*} {x : α} {l : List α} (hx : x ∈ l) :
    ∃ a b : List α, l = a ++ x :: b ∧ x ∉ a := by
  classical
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hxy : x = y
    · subst hxy; exact ⟨[], ys, rfl, by simp⟩
    · obtain ⟨a, b, rfl, hna⟩ := ih ((List.mem_cons.mp hx).resolve_left hxy)
      exact ⟨y :: a, b, rfl, by simp [hxy, hna]⟩
private lemma le_topple_of_ne {L : ℕ} {v u : Vertex L} (h : u ≠ v) (η : Sandpile L) :
    η u ≤ topple v η u := by
  rw [topple_apply, topplingMatrix_apply]; simp only [h.symm, ↓reduceIte]; split_ifs <;> omega
private lemma isLegalSeq_topple_of_notMem {L : ℕ} {η : Sandpile L} {v : Vertex L}
    {a : List (Vertex L)} (ha : IsLegalSeq η a) (hna : v ∉ a) : IsLegalSeq (topple v η) a := by
  induction a generalizing η with
  | nil => trivial
  | cons u a' ih =>
    simp only [List.mem_cons, not_or] at hna
    have hleg_u : IsLegalTopple (topple v η) u := by
      have := le_topple_of_ne (Ne.symm hna.1) η; have hu := ha.1
      simp only [isLegalTopple_iff] at hu ⊢; omega
    exact ⟨hleg_u, topple_comm u v η ▸ ih ha.2 hna.2⟩
/-- **Dhar's Abelian Least-Action Principle**: every legal toppling sequence $s_1$ from $\eta$
topples each vertex $w$ at most as many times as any stabilizing sequence $s_2$ from $\eta$. -/
theorem count_le_of_isLegalSeq_of_isStabilizingSeq {L : ℕ} {η : Sandpile L}
    {s₁ s₂ : List (Vertex L)} (h₁ : IsLegalSeq η s₁) (h₂ : IsStabilizingSeq η s₂)
    (w : Vertex L) : s₁.count w ≤ s₂.count w := by
  induction s₁ generalizing η s₂ with
  | nil => exact Nat.zero_le _
  | cons v t ih =>
    obtain ⟨hv, ht⟩ := h₁
    have hv_mem : v ∈ s₂ := by
      by_contra hv_not
      have hcnt : s₂.count v = 0 := List.count_eq_zero.mpr hv_not
      have happ := toppleSeq_apply s₂ η v
      have hnn : (0 : ℤ) ≤ ∑ u ∈ (latticeGraph L).neighborFinset v, (s₂.count u : ℤ) :=
        Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
      have h3 := h₂.2 v; rw [isLegalTopple_iff] at hv
      rw [hcnt, Nat.cast_zero, mul_zero, sub_zero] at happ; linarith
    obtain ⟨a, b, rfl, hna⟩ := exists_split_first hv_mem
    obtain ⟨ha, _, hb⟩ := (isLegalSeq_append η a (v :: b)).mp h₂.1
    have hab_leg : IsLegalSeq (topple v η) (a ++ b) :=
      (isLegalSeq_append (topple v η) a b).mpr
        ⟨isLegalSeq_topple_of_notMem ha hna, by rwa [toppleSeq_topple_comm]⟩
    have hperm : (v :: (a ++ b)).Perm (a ++ v :: b) := List.perm_middle.symm
    have hab_stab : IsStabilizingSeq (topple v η) (a ++ b) :=
      ⟨hab_leg, fun u ↦ by rw [← toppleSeq_cons, toppleSeq_perm hperm η]; exact h₂.2 u⟩
    have hih := ih ht hab_stab
    have hcnt_perm := hperm.count_eq w
    by_cases hvw : w = v
    · subst hvw; simp only [List.count_cons_self] at hcnt_perm ⊢; omega
    · simp only [List.count_cons_of_ne (Ne.symm hvw)] at hcnt_perm ⊢; omega
/-- Any two stabilizing toppling sequences for $\eta$ are permutations of each other. -/
theorem perm_of_isStabilizingSeq {L : ℕ} {η : Sandpile L} {s₁ s₂ : List (Vertex L)}
    (h₁ : IsStabilizingSeq η s₁) (h₂ : IsStabilizingSeq η s₂) : s₁.Perm s₂ :=
  List.perm_iff_count.mpr fun w ↦
    le_antisymm (count_le_of_isLegalSeq_of_isStabilizingSeq h₁.1 h₂ w)
      (count_le_of_isLegalSeq_of_isStabilizingSeq h₂.1 h₁ w)
/-- Any two stabilizing toppling sequences for $\eta$ produce the exact same final sandpile. -/
theorem toppleSeq_eq_of_isStabilizingSeq {L : ℕ} {η : Sandpile L} {s₁ s₂ : List (Vertex L)}
    (h₁ : IsStabilizingSeq η s₁) (h₂ : IsStabilizingSeq η s₂) : toppleSeq s₁ η = toppleSeq s₂ η :=
  toppleSeq_perm (perm_of_isStabilizingSeq h₁ h₂) η

/-! #### Relaxation Operator, Toppling Counts, and Avalanche Size -/

/-- The relaxation operator $R : \mathcal{X} \to \mathcal{X}$. -/
noncomputable def relax {L : ℕ} (η : Sandpile L) : Sandpile L :=
  toppleSeq (exists_isStabilizingSeq η).choose η
/-- `relax η` agrees with `toppleSeq s η` for every stabilizing sequence $s$ of $\eta$. -/
theorem relax_eq_toppleSeq {L : ℕ} {η : Sandpile L} {s : List (Vertex L)}
    (hs : IsStabilizingSeq η s) : relax η = toppleSeq s η :=
  toppleSeq_eq_of_isStabilizingSeq (exists_isStabilizingSeq η).choose_spec hs
/-- Every vertex has height at most $3$ in `relax η`. -/
theorem relax_le_three {L : ℕ} (η : Sandpile L) (v : Vertex L) : relax η v ≤ 3 :=
  (exists_isStabilizingSeq η).choose_spec.2 v
/-- Relaxing any nonnegative sandpile $\eta$ produces a stable sandpile in $\Omega$. -/
theorem isStable_relax {L : ℕ} {η : Sandpile L} (hη : ∀ v, 0 ≤ η v) : IsStable (relax η) :=
  isStable_toppleSeq_of_isStabilizingSeq hη (exists_isStabilizingSeq η).choose_spec
/-- Dropping a grain onto $\eta \in \Omega$ and relaxing yields $R\alpha_v \eta \in \Omega$. -/
theorem isStable_relax_addGrain {L : ℕ} {η : Sandpile L} (hη : IsStable η) (v : Vertex L) :
    IsStable (relax (addGrain v η)) :=
  isStable_relax fun w ↦ (hη w).1.trans (le_addGrain v η w)
/-- If every vertex already has height at most $3$ in $\eta$, then $R\eta = \eta$. -/
theorem relax_eq_self_of_le_three {L : ℕ} {η : Sandpile L} (hη : ∀ v, η v ≤ 3) : relax η = η :=
  relax_eq_toppleSeq (s := []) ⟨trivial, hη⟩
/-- Number of times $n(u, v; \eta)$ that $v$ topples during the relaxation of $\alpha_u \eta$. -/
noncomputable def topplingCount {L : ℕ} (η : Sandpile L) (u v : Vertex L) : ℕ :=
  (exists_isStabilizingSeq (addGrain u η)).choose.count v
/-- Total avalanche size $x(\eta, u) = \sum_{v \in V} n(u, v; \eta)$ caused by dropping at $u$. -/
noncomputable def avalancheSize {L : ℕ} (η : Sandpile L) (u : Vertex L) : ℕ :=
  ∑ v : Vertex L, topplingCount η u v
/-- Definitional unfolding of `avalancheSize`. -/
lemma avalancheSize_def {L : ℕ} (η : Sandpile L) (u : Vertex L) :
    avalancheSize η u = ∑ v : Vertex L, topplingCount η u v := rfl
/-- `topplingCount η u v` equals the count of $v$ in any stabilizing sequence for $\alpha_u \eta$.
-/
theorem topplingCount_eq_count {L : ℕ} {η : Sandpile L} {u : Vertex L} {s : List (Vertex L)}
    (hs : IsStabilizingSeq (addGrain u η) s) (v : Vertex L) : topplingCount η u v = s.count v :=
  (perm_of_isStabilizingSeq (exists_isStabilizingSeq (addGrain u η)).choose_spec hs).count_eq v
private lemma sum_list_count_univ {α : Type*} [Fintype α] [DecidableEq α] (s : List α) :
    (∑ a : α, s.count a) = s.length := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    have hstep : ∀ a : α, (x :: xs).count a = xs.count a + (if a = x then 1 else 0) := fun a ↦ by
      by_cases hax : a = x
      · subst hax; simp
      · rw [List.count_cons_of_ne (Ne.symm hax)]; simp [hax]
    simp_rw [hstep, Finset.sum_add_distrib]; simp [ih]
/-- `avalancheSize η u` equals the length of any stabilizing toppling sequence for $\alpha_u \eta$.
-/
theorem avalancheSize_eq_length {L : ℕ} {η : Sandpile L} {u : Vertex L} {s : List (Vertex L)}
    (hs : IsStabilizingSeq (addGrain u η) s) : avalancheSize η u = s.length := by
  rw [avalancheSize_def]; simp_rw [topplingCount_eq_count hs]; exact sum_list_count_univ s
/-- Dropping a grain onto a noncritical vertex $u$ ($\eta(u) < 3$) when $\eta \le 3$ triggers zero
topplings at every vertex $v$. -/
theorem topplingCount_eq_zero_of_le_two {L : ℕ} {η : Sandpile L} {u : Vertex L}
    (hη : ∀ w, η w ≤ 3) (hu : η u < 3) (v : Vertex L) : topplingCount η u v = 0 := by
  have hstab : IsStabilizingSeq (addGrain u η) [] := ⟨trivial, fun w ↦ by
    have := hη w; simp only [toppleSeq_nil, addGrain_apply]
    split_ifs with hwu <;> [subst hwu; skip] <;> omega⟩
  simpa using topplingCount_eq_count hstab v
/-- Dropping a grain onto a noncritical vertex $u$ ($\eta(u) < 3$) when $\eta \le 3$ causes an
avalanche of size $0$. -/
theorem avalancheSize_eq_zero_of_lt_three {L : ℕ} {η : Sandpile L} {u : Vertex L}
    (hη : ∀ w, η w ≤ 3) (hu : η u < 3) : avalancheSize η u = 0 := by
  simp [avalancheSize_def, topplingCount_eq_zero_of_le_two hη hu]
/-- Pointwise monotonicity of toppling counts:
$\eta' \le \eta \implies n(u, v; \eta') \le n(u, v; \eta)$. -/
theorem topplingCount_mono {L : ℕ} {η' η : Sandpile L} (h : η' ≤ η) (u v : Vertex L) :
    topplingCount η' u v ≤ topplingCount η u v :=
  count_le_of_isLegalSeq_of_isStabilizingSeq
    (isLegalSeq_mono (addGrain_mono h u) (exists_isStabilizingSeq (addGrain u η')).choose_spec.1)
    (exists_isStabilizingSeq (addGrain u η)).choose_spec v
/-- Pointwise monotonicity of avalanche size: $\eta' \le \eta \implies x(\eta', u) \le x(\eta, u)$.
-/
theorem avalancheSize_mono {L : ℕ} {η' η : Sandpile L} (h : η' ≤ η) (u : Vertex L) :
    avalancheSize η' u ≤ avalancheSize η u :=
  Finset.sum_le_sum fun v _ ↦ topplingCount_mono h u v

/-! ### Sandpile Markov Chain, Conditional Expectation, Stability Level & Cornerstones -/

/-- Uniform probability measure on $\mathrm{Vertex}\,L$, defined via `ProbabilityTheory.uniformOn`.
-/
noncomputable def uniformVertexMeasure (L : ℕ) : MeasureTheory.Measure (Vertex L) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (Vertex L))
/-- Random variable $Y : \mathrm{Vertex}\,L \to \mathrm{Vertex}\,L$ representing the landing vertex.
-/
def landingVertex (L : ℕ) : Vertex L → Vertex L := id
/-- Random variable $X(\eta) : \mathrm{Vertex}\,L \to \mathbb{R}$ giving the next avalanche size. -/
noncomputable def randomAvalancheSize {L : ℕ} (η : Sandpile L) : Vertex L → ℝ :=
  fun y ↦ (avalancheSize η y : ℝ)
/-- Transition probability kernel $\mathbb{P}(\eta, \eta')$ of the sandpile Markov chain. -/
noncomputable def sandpileTransitionProb {L : ℕ} (η η' : Sandpile L) : ℝ :=
  (uniformVertexMeasure L).real {v : Vertex L | relax (addGrain v η) = η'}
/-- Uniform probability mass function on $\mathrm{Vertex}\,L$ for $L \ge 1$. -/
noncomputable def uniformVertexPMF (L : ℕ) [NeZero L] : PMF (Vertex L) :=
  PMF.ofFintype (fun _ ↦ (Fintype.card (Vertex L) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel]
    · simp [NeZero.ne L]
    · exact ENNReal.natCast_ne_top _)
/-- One-step Markov transition kernel on stable sandpiles $\Omega$ as a probability mass function.
-/
noncomputable def sandpileStepPMF {L : ℕ} [NeZero L] (η : StableSandpile L) :
    PMF (StableSandpile L) :=
  (uniformVertexPMF L).map fun v ↦ ⟨relax (addGrain v η.1), isStable_relax_addGrain η.2 v⟩
private lemma uniformVertexMeasure_real_setOf {L : ℕ} (P : Vertex L → Prop)
    [DecidablePred P] : (uniformVertexMeasure L).real {v : Vertex L | P v} =
      (1 / (L ^ 2 : ℝ)) * ∑ v : Vertex L, if P v then (1 : ℝ) else 0 := by
  let F : Finset (Vertex L) := Finset.univ.filter P
  have hF : (F : Set (Vertex L)) = {v : Vertex L | P v} := by ext v; simp [F]
  have huniv : ((Finset.univ : Finset (Vertex L)) : Set (Vertex L)) = Set.univ := Finset.coe_univ
  rw [MeasureTheory.measureReal_def, uniformVertexMeasure, ← hF, ← huniv,
    ProbabilityTheory.uniformOn_apply_finset, Finset.univ_inter, Finset.card_univ, card_vertex,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_pow]
  have hcard : (F.card : ℝ) = ∑ v : Vertex L, if P v then (1 : ℝ) else 0 := by
    simp [F, Finset.sum_boole]
  rw [hcard, one_div_mul_eq_div]
/-- Indicator-sum formula for the sandpile Markov chain transition kernel:
$\mathbb{P}(\eta, \eta') = \frac{1}{L^2} \sum_{v \in V} \mathbf{1}[\eta' = R\alpha_v \eta]$. -/
theorem sandpileTransitionProb_eq_sum {L : ℕ} (η η' : Sandpile L) :
    sandpileTransitionProb η η' =
      (1 / (L ^ 2 : ℝ)) * ∑ v : Vertex L, if η' = relax (addGrain v η) then 1 else 0 := by
  classical
  have heq : {v : Vertex L | relax (addGrain v η) = η'} =
      {v : Vertex L | η' = relax (addGrain v η)} := by ext v; exact eq_comm
  rw [sandpileTransitionProb, heq, uniformVertexMeasure_real_setOf]
/-- Compatibility of `sandpileStepPMF` on $\Omega$ with `sandpileTransitionProb`. -/
theorem sandpileStepPMF_toReal {L : ℕ} [NeZero L] (η η' : StableSandpile L) :
    (sandpileStepPMF η η').toReal = sandpileTransitionProb η.1 η'.1 := by
  classical
  rw [sandpileTransitionProb_eq_sum]
  simp only [sandpileStepPMF, uniformVertexPMF, PMF.map_apply, PMF.ofFintype_apply, card_vertex]
  rw [tsum_fintype, ENNReal.toReal_sum]
  · simp_rw [Subtype.ext_iff]
    have hterm : ∀ v : Vertex L,
        (if η'.1 = relax (addGrain v η.1) then ((L ^ 2 : ℕ) : ℝ≥0∞)⁻¹ else 0).toReal =
          (1 / (L ^ 2 : ℝ)) * (if η'.1 = relax (addGrain v η.1) then 1 else 0) := fun v ↦ by
      split_ifs
      · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, one_div, mul_one]
      · simp
    simp_rw [hterm, ← Finset.mul_sum]
  · intro v _; split_ifs <;> simp [ENNReal.inv_eq_top, NeZero.ne L]
/-- Distribution formula for the random avalanche size $X(\eta)$:
$\mathbb{P}(X(\eta) = k) = \frac{1}{L^2} \sum_{v \in V} \mathbf{1}[x(\eta, v) = k]$. -/
theorem prob_randomAvalancheSize_eq_sum {L : ℕ} (η : Sandpile L) (k : ℕ) :
    (uniformVertexMeasure L).real {y : Vertex L | avalancheSize η y = k} =
      (1 / (L ^ 2 : ℝ)) * ∑ v : Vertex L, if avalancheSize η v = k then 1 else 0 :=
  uniformVertexMeasure_real_setOf (fun y ↦ avalancheSize η y = k)
/-- Conditional expected avalanche size $\mathbb{E}[X(\eta) \mid Y \in A]$, defined via
`ProbabilityTheory.cond`. -/
noncomputable def condExpAvalancheSize {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) : ℝ :=
  ∫ y, randomAvalancheSize η (landingVertex L y) ∂((uniformVertexMeasure L)[|(A : Set (Vertex L))])
/-- Definitional unfolding of `condExpAvalancheSize`. -/
lemma condExpAvalancheSize_def {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) :
    condExpAvalancheSize η A = ∫ y, randomAvalancheSize η (landingVertex L y)
      ∂((uniformVertexMeasure L)[|(A : Set (Vertex L))]) := rfl
/-- For any nonempty $A \subseteq V$,
$\mathbb{E}[X(\eta) \mid Y \in A] = \frac{1}{|A|} \sum_{v \in A} x(\eta, v)$. -/
theorem condExpAvalancheSize_eq_sum_div {L : ℕ} (η : Sandpile L) {A : Finset (Vertex L)}
    (hA : A.Nonempty) :
    condExpAvalancheSize η A = (∑ v ∈ A, (avalancheSize η v : ℝ)) / (A.card : ℝ) := by
  obtain ⟨v₀, hv₀⟩ := hA
  have hL : NeZero L := ⟨Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt v₀.1.2)⟩
  have hfin : MeasureTheory.IsFiniteMeasure (uniformVertexMeasure L) := by
    rw [uniformVertexMeasure]; infer_instance
  have huniv : ((Finset.univ : Finset (Vertex L)) : Set (Vertex L)) = Set.univ := Finset.coe_univ
  have hmeasA : uniformVertexMeasure L (A : Set (Vertex L)) = (A.card : ℝ≥0∞) / (L ^ 2 : ℝ≥0∞) := by
    rw [uniformVertexMeasure, ← huniv, ProbabilityTheory.uniformOn_apply_finset,
      Finset.univ_inter, Finset.card_univ, card_vertex, Nat.cast_pow]
  have hcard_pos : 0 < A.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  rw [condExpAvalancheSize_def, ProbabilityTheory.cond, MeasureTheory.integral_smul_measure,
    smul_eq_mul, MeasureTheory.setIntegral_finset _ MeasureTheory.Integrable.of_finite.integrableOn,
    hmeasA, ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, inv_div]
  have hsing : ∀ v ∈ A,
      (uniformVertexMeasure L).real {v} • randomAvalancheSize η (landingVertex L v) =
        (avalancheSize η v : ℝ) / (L ^ 2 : ℝ) := fun v _ ↦ by
    have hcoe : ({v} : Set (Vertex L)) = (({v} : Finset (Vertex L)) : Set (Vertex L)) := by simp
    rw [smul_eq_mul, MeasureTheory.measureReal_def, uniformVertexMeasure, hcoe, ← huniv,
      ProbabilityTheory.uniformOn_apply_finset, Finset.univ_inter, Finset.card_singleton,
      Finset.card_univ, card_vertex, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, Nat.cast_one, Nat.cast_pow, landingVertex, id_eq,
      randomAvalancheSize, one_div_mul_eq_div]
  rw [Finset.sum_congr rfl hsing, ← Finset.sum_div]
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.out
  have hA_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  field_simp
/-- Conditional expected avalanche size on the empty region is $0$. -/
@[simp, grind =] theorem condExpAvalancheSize_empty {L : ℕ} (η : Sandpile L) :
    condExpAvalancheSize η ∅ = 0 := by simp [condExpAvalancheSize_def]
/-- Conditional expected avalanche size is nonnegative for every sandpile $\eta$ and region $A$. -/
theorem condExpAvalancheSize_nonneg {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) :
    0 ≤ condExpAvalancheSize η A :=
  MeasureTheory.integral_nonneg fun _ ↦ Nat.cast_nonneg _
/-- Conditional expected avalanche size is monotone in $\eta$. -/
theorem condExpAvalancheSize_mono {L : ℕ} {η' η : Sandpile L} (h : η' ≤ η)
    (A : Finset (Vertex L)) : condExpAvalancheSize η' A ≤ condExpAvalancheSize η A :=
  MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite MeasureTheory.Integrable.of_finite
    fun y ↦ Nat.cast_le.mpr (avalancheSize_mono h y)
/-- The stability level $\lambda(\eta, A) = \min_{v \in A}
\frac{\mathbb{E}[X(\gamma_v \eta) \mid Y \in A]}{\mathbb{E}[X(\eta) \mid Y \in A]}$ ($0$ when
$A = \emptyset$). -/
noncomputable def stabilityLevel {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) : ℝ :=
  if hA : A.Nonempty then
    (A.image fun v ↦
      condExpAvalancheSize (removeGrains v η) A / condExpAvalancheSize η A).min' (hA.image _)
  else 0
/-- Definitional unfolding of `stabilityLevel`. -/
lemma stabilityLevel_def {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) :
    stabilityLevel η A = if hA : A.Nonempty then
      (A.image fun v ↦
        condExpAvalancheSize (removeGrains v η) A / condExpAvalancheSize η A).min' (hA.image _)
    else 0 := rfl
/-- The stability level of the empty region is $0$. -/
@[simp, grind =] theorem stabilityLevel_empty {L : ℕ} (η : Sandpile L) :
    stabilityLevel η ∅ = 0 := by simp [stabilityLevel_def]
/-- `stabilityLevel η A` lower-bounds the grain-removal ratio at every vertex $v \in A$. -/
theorem stabilityLevel_le_of_mem {L : ℕ} {η : Sandpile L} {A : Finset (Vertex L)} {v : Vertex L}
    (hv : v ∈ A) :
    stabilityLevel η A ≤ condExpAvalancheSize (removeGrains v η) A / condExpAvalancheSize η A := by
  have hA : A.Nonempty := ⟨v, hv⟩
  simp only [stabilityLevel_def, hA, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv)
/-- For any nonempty $A \subseteq V$, some vertex $v \in A$ attains `stabilityLevel η A`. -/
theorem exists_mem_eq_stabilityLevel {L : ℕ} (η : Sandpile L) {A : Finset (Vertex L)}
    (hA : A.Nonempty) : ∃ v ∈ A,
      condExpAvalancheSize (removeGrains v η) A / condExpAvalancheSize η A =
        stabilityLevel η A := by
  have hmem := Finset.min'_mem
    (A.image fun v ↦ condExpAvalancheSize (removeGrains v η) A / condExpAvalancheSize η A)
    (hA.image _)
  obtain ⟨v, hvA, hveq⟩ := Finset.mem_image.mp hmem
  exact ⟨v, hvA, by simp only [stabilityLevel_def, hA, ↓reduceDIte, hveq]⟩
/-- The stability level $\lambda(\eta, A)$ is always nonnegative. -/
theorem stabilityLevel_nonneg {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) :
    0 ≤ stabilityLevel η A := by
  by_cases hA : A.Nonempty
  · obtain ⟨v, _, heq⟩ := exists_mem_eq_stabilityLevel η hA
    exact heq ▸ div_nonneg (condExpAvalancheSize_nonneg _ _) (condExpAvalancheSize_nonneg _ _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, stabilityLevel_empty]
/-- For any nonnegative sandpile $\eta$, $\lambda(\eta, A) \le 1$. -/
theorem stabilityLevel_le_one_of_nonneg {L : ℕ} {η : Sandpile L} (hη : ∀ w, 0 ≤ η w)
    (A : Finset (Vertex L)) : stabilityLevel η A ≤ 1 := by
  by_cases hA : A.Nonempty
  · obtain ⟨v, hvA⟩ := hA
    exact (stabilityLevel_le_of_mem hvA).trans (div_le_one_of_le₀
      (condExpAvalancheSize_mono (removeGrains_le_of_nonneg hη v) A)
      (condExpAvalancheSize_nonneg η A))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, stabilityLevel_empty]; norm_num
/-- The set $B^*_A(\eta)$ of cornerstone vertices of $A$ in sandpile $\eta$. -/
noncomputable def cornerstones {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) :
    Finset (Vertex L) :=
  A.filter fun v ↦ ∀ w ∈ A,
    condExpAvalancheSize (removeGrains v η) A / condExpAvalancheSize η A ≤
      condExpAvalancheSize (removeGrains w η) A / condExpAvalancheSize η A
/-- Membership characterization of `cornerstones η A`. -/
@[simp, grind =] theorem mem_cornerstones_iff {L : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    {v : Vertex L} : v ∈ cornerstones η A ↔ v ∈ A ∧ ∀ w ∈ A,
      condExpAvalancheSize (removeGrains v η) A / condExpAvalancheSize η A ≤
        condExpAvalancheSize (removeGrains w η) A / condExpAvalancheSize η A :=
  Finset.mem_filter
/-- Every cornerstone vertex of $A$ belongs to $A$. -/
theorem cornerstones_subset {L : ℕ} (η : Sandpile L) (A : Finset (Vertex L)) :
    cornerstones η A ⊆ A := Finset.filter_subset _ _
/-- Every nonempty subset $A \subseteq V$ has at least one cornerstone vertex in $B^*_A(\eta)$. -/
theorem cornerstones_nonempty_of_nonempty {L : ℕ} (η : Sandpile L) {A : Finset (Vertex L)}
    (hA : A.Nonempty) : (cornerstones η A).Nonempty := by
  obtain ⟨v, hvA, heq⟩ := exists_mem_eq_stabilityLevel η hA
  exact ⟨v, mem_cornerstones_iff.mpr ⟨hvA, fun _ hwA ↦ heq ▸ stabilityLevel_le_of_mem hwA⟩⟩
/-- Every cornerstone vertex $v \in B^*_A(\eta)$ attains the stability level $\lambda(\eta, A)$. -/
theorem stabilityLevel_eq_of_mem_cornerstones {L : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    {v : Vertex L} (hv : v ∈ cornerstones η A) :
    stabilityLevel η A = condExpAvalancheSize (removeGrains v η) A / condExpAvalancheSize η A := by
  obtain ⟨hvA, hmin⟩ := mem_cornerstones_iff.mp hv
  apply le_antisymm (stabilityLevel_le_of_mem hvA)
  obtain ⟨w, hwA, hweq⟩ := exists_mem_eq_stabilityLevel η ⟨v, hvA⟩
  exact hweq ▸ hmin w hwA
/-- Characterization of `cornerstones η A` as the vertices in $A$ attaining `stabilityLevel η A`. -/
theorem mem_cornerstones_iff_eq_stabilityLevel {L : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    {v : Vertex L} : v ∈ cornerstones η A ↔ v ∈ A ∧
      condExpAvalancheSize (removeGrains v η) A / condExpAvalancheSize η A = stabilityLevel η A :=
  ⟨fun hv ↦ ⟨(mem_cornerstones_iff.mp hv).1, (stabilityLevel_eq_of_mem_cornerstones hv).symm⟩,
    fun ⟨hvA, heq⟩ ↦ mem_cornerstones_iff.mpr ⟨hvA, fun _ hwA ↦ heq ▸ stabilityLevel_le_of_mem hwA⟩⟩
/-- When $\mathbb{E}[X(\eta) \mid Y \in A] > 0$, $v \in B^*_A(\eta)$ iff $v \in A$ minimizes
$\mathbb{E}[X(\gamma_v \eta) \mid Y \in A]$ on $A$. -/
theorem mem_cornerstones_iff_le_condExp_of_pos {L : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    (hpos : 0 < condExpAvalancheSize η A) {v : Vertex L} :
    v ∈ cornerstones η A ↔ v ∈ A ∧ ∀ w ∈ A,
      condExpAvalancheSize (removeGrains v η) A ≤ condExpAvalancheSize (removeGrains w η) A := by
  rw [mem_cornerstones_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ div_le_div_iff_of_pos_right hpos

/-! ### Non-Degenerate Benchmark Witnesses on the $3 \times 3$ Wired Lattice -/

/-- On the $3 \times 3$ wired lattice, corner $(0, 0)$, boundary $(0, 1)$, and interior $(1, 1)$
realize sink-edge multiplicities $2$, $1$, and $0$ respectively. -/
theorem sinkEdgeMultiplicity_three_examples :
    sinkEdgeMultiplicity ((0 : Fin 3), (0 : Fin 3)) = 2 ∧
      sinkEdgeMultiplicity ((0 : Fin 3), (1 : Fin 3)) = 1 ∧
      sinkEdgeMultiplicity ((1 : Fin 3), (1 : Fin 3)) = 0 :=
  ⟨sinkEdgeMultiplicity_eq_two_of_corner (by omega) ⟨Or.inl rfl, Or.inl rfl⟩,
    sinkEdgeMultiplicity_eq_one_of_boundary_not_corner (by omega) (Or.inl rfl) (by decide),
    sinkEdgeMultiplicity_eq_zero_of_interior (by decide)⟩
/-- Dropping a sand grain onto the center $(1, 1)$ of $\eta \equiv 3$ on the $3 \times 3$ lattice
triggers a strictly positive avalanche with positive conditional expectation and nonempty
cornerstones. -/
theorem maximallyCritical_three_nonvacuous :
    let η : Sandpile 3 := fun _ ↦ 3
    IsStable η ∧ 0 < avalancheSize η ((1 : Fin 3), (1 : Fin 3)) ∧
      0 < condExpAvalancheSize η Finset.univ ∧ (cornerstones η Finset.univ).Nonempty := by
  dsimp only; let η : Sandpile 3 := fun _ ↦ 3; let c : Vertex 3 := ((1 : Fin 3), (1 : Fin 3))
  have hav : 0 < avalancheSize η c := by
    have hcnt : 1 ≤ topplingCount η c c := count_le_of_isLegalSeq_of_isStabilizingSeq (s₁ := [c])
      ⟨by simp [η, c], trivial⟩ (exists_isStabilizingSeq (addGrain c η)).choose_spec c
    exact lt_of_lt_of_le Nat.zero_lt_one
      (hcnt.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)))
  have hne : (Finset.univ : Finset (Vertex 3)).Nonempty := ⟨c, Finset.mem_univ _⟩
  have hcond : 0 < condExpAvalancheSize η Finset.univ := by
    rw [condExpAvalancheSize_eq_sum_div η hne]; refine div_pos ?_ (Nat.cast_pos.mpr hne.card_pos)
    exact lt_of_lt_of_le (Nat.cast_pos.mpr hav)
      (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ c))
  exact ⟨fun _ ↦ by simp, hav, hcond, cornerstones_nonempty_of_nonempty η hne⟩

end Papers.arxiv_2603_24459
