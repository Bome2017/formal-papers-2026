module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Grid Basics, Subgrids, Grid Orientations, and Unique Sink Orientations

This module formalizes the basic definitions of $r$-dimensional grids, subgrids, grid
orientations, dimension-preserving grid isomorphisms, sinks, sources, acyclicity, and unique sink
orientations from Section 1 (lines 77–84) of Sandro M. Roch, *Signotopes Induce Unique Sink
Orientations on Grids* (`arXiv:2604.04097v1`).

## Main declarations

* `Papers.arxiv_2604_04097.Subgrid`: finite nonempty coordinate blocks
  $V_1 \times \cdots \times V_r$.
* `Papers.arxiv_2604_04097.AdjInDim`, `Papers.arxiv_2604_04097.GridAdj`,
  `Papers.arxiv_2604_04097.SameDim`: coordinatewise grid edge adjacency relations.
* `Papers.arxiv_2604_04097.GridOrientation`, `Papers.arxiv_2604_04097.GridIso`,
  `Papers.arxiv_2604_04097.IsGridIso`, `Papers.arxiv_2604_04097.ContainsOrientation`:
  grid orientations, dimension-preserving isomorphisms, and subgrid containment.
* `Papers.arxiv_2604_04097.IsSinkIn`, `Papers.arxiv_2604_04097.IsSourceIn`,
  `Papers.arxiv_2604_04097.IsUSO`, `Papers.arxiv_2604_04097.IsAcyclicIn`: sinks, sources,
  acyclicity, and unique sink orientations.

## Source correspondence

* Section 1, lines 77–84: `Subgrid`, `Subgrid.gridDim`, `Subgrid.polytopeDim`,
  `GridOrientation`, `GridIso`, `IsGridIso`, `ContainsOrientation`, `IsSinkIn`, `IsSourceIn`,
  `IsUSO`, `IsAcyclicIn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open scoped Finset

/-! ### 1. Grids and subgrids -/

/-- A subgrid of an $r$-dimensional grid, specified by nonempty finite coordinate blocks
$V_1, \ldots, V_r \subseteq \mathbb{N}$. -/
@[ext]
structure Subgrid (r : ℕ) where
  /-- The finite nonempty coordinate sets $V_1, \ldots, V_r$. -/
  blocks : Fin r → Finset ℕ
  /-- Each coordinate block is nonempty. -/
  nonempty : ∀ i : Fin r, (blocks i).Nonempty

namespace Subgrid

variable {r : ℕ}

/-- The vertex set $V_1 \times \cdots \times V_r$ of a subgrid $S$. -/
def verts (S : Subgrid r) : Finset (Fin r → ℕ) := Fintype.piFinset S.blocks

theorem verts_def (S : Subgrid r) : S.verts = Fintype.piFinset S.blocks := rfl

@[simp, grind =]
theorem mem_verts {S : Subgrid r} {v : Fin r → ℕ} :
    v ∈ S.verts ↔ ∀ i : Fin r, v i ∈ S.blocks i :=
  Fintype.mem_piFinset

/-- The number of vertices of a subgrid is the product of the sizes of its coordinate blocks. -/
theorem card_verts (S : Subgrid r) : #S.verts = ∏ i : Fin r, #(S.blocks i) :=
  Fintype.card_piFinset S.blocks

/-- Each coordinate block of a subgrid has positive cardinality. -/
theorem card_blocks_pos (S : Subgrid r) (i : Fin r) : 0 < #(S.blocks i) :=
  Finset.Nonempty.card_pos (S.nonempty i)

/-- Each coordinate block of a subgrid has cardinality at least $1$. -/
theorem one_le_card_blocks (S : Subgrid r) (i : Fin r) : 1 ≤ #(S.blocks i) :=
  S.card_blocks_pos i

/-- The vertex set of any subgrid is nonempty. -/
theorem verts_nonempty (S : Subgrid r) : S.verts.Nonempty :=
  ⟨fun i ↦ (S.nonempty i).choose, mem_verts.mpr fun i ↦ (S.nonempty i).choose_spec⟩

/-- Subgrid inclusion order: $S' \le S$ when $S'_i \subseteq S_i$ for all coordinates $i$. -/
instance instLE : LE (Subgrid r) where
  le S' S := ∀ i : Fin r, S'.blocks i ⊆ S.blocks i

@[simp, grind =]
theorem le_def {S' S : Subgrid r} : S' ≤ S ↔ ∀ i : Fin r, S'.blocks i ⊆ S.blocks i := Iff.rfl

/-- Subgrids of arity $r$ form a partial order under coordinatewise block inclusion. -/
instance instPartialOrder : PartialOrder (Subgrid r) where
  le_refl _ _ := Finset.Subset.rfl
  le_trans _ _ _ h₁ h₂ i := (h₁ i).trans (h₂ i)
  le_antisymm _ _ h₁ h₂ := Subgrid.ext (funext fun i ↦ Finset.Subset.antisymm (h₁ i) (h₂ i))

/-- Vertex sets are monotone with respect to subgrid inclusion. -/
theorem verts_mono {S' S : Subgrid r} (h : S' ≤ S) : S'.verts ⊆ S.verts :=
  fun _ hv ↦ mem_verts.mpr fun i ↦ h i (mem_verts.mp hv i)

/-- Vertex inclusion between subgrids is equivalent to coordinatewise block inclusion. -/
theorem verts_subset_iff {S' S : Subgrid r} : S'.verts ⊆ S.verts ↔ S' ≤ S := by
  refine ⟨fun h i c hc ↦ ?_, verts_mono⟩
  classical
  let v : Fin r → ℕ := Function.update (fun j ↦ (S'.nonempty j).choose) i c
  have hv : v ∈ S'.verts := by
    rw [mem_verts]
    intro j
    obtain rfl | hji := eq_or_ne j i
    · simpa [v] using hc
    · simpa [v, hji] using (S'.nonempty j).choose_spec
  simpa [v] using mem_verts.mp (h hv) i

/-- The standard grid $[n_1] \times \cdots \times [n_r]$ with blocks $\{1, \ldots, n_i\}$ for
$n_i \ge 1$. -/
def stdGrid (n : Fin r → ℕ) (hn : ∀ i : Fin r, 1 ≤ n i) : Subgrid r where
  blocks i := Finset.Icc 1 (n i)
  nonempty i := Finset.nonempty_Icc.mpr (hn i)

@[simp, grind =]
theorem stdGrid_blocks (n : Fin r → ℕ) (hn : ∀ i : Fin r, 1 ≤ n i) (i : Fin r) :
    (stdGrid n hn).blocks i = Finset.Icc 1 (n i) := rfl

theorem card_stdGrid_blocks (n : Fin r → ℕ) (hn : ∀ i : Fin r, 1 ≤ n i) (i : Fin r) :
    #((stdGrid n hn).blocks i) = n i := by simp

/-- The grid dimension $\dim S$: the number of coordinates $i$ with $|S_i| > 1$. -/
def gridDim (S : Subgrid r) : ℕ := #{i : Fin r | 1 < #(S.blocks i)}

theorem gridDim_def (S : Subgrid r) : S.gridDim = #{i : Fin r | 1 < #(S.blocks i)} := rfl

/-- The grid dimension of an $r$-subgrid is at most $r$. -/
theorem gridDim_le (S : Subgrid r) : S.gridDim ≤ r := by
  simpa [gridDim] using Finset.card_le_univ ({i : Fin r | 1 < #(S.blocks i)})

/-- Grid dimension is monotone with respect to subgrid inclusion. -/
theorem gridDim_mono {S' S : Subgrid r} (h : S' ≤ S) : S'.gridDim ≤ S.gridDim := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, lt_of_lt_of_le hi.2 (Finset.card_le_card (h i))⟩

/-- The polytope dimension $\sum_{i=1}^r (|S_i| - 1)$ of the face corresponding to $S$ in a
product of simplices. -/
def polytopeDim (S : Subgrid r) : ℕ := ∑ i : Fin r, (#(S.blocks i) - 1)

theorem polytopeDim_def (S : Subgrid r) : S.polytopeDim = ∑ i : Fin r, (#(S.blocks i) - 1) := rfl

/-- Polytope dimension is monotone with respect to subgrid inclusion. -/
theorem polytopeDim_mono {S' S : Subgrid r} (h : S' ≤ S) : S'.polytopeDim ≤ S.polytopeDim :=
  Finset.sum_le_sum fun i _ ↦ Nat.sub_le_sub_right (Finset.card_le_card (h i)) 1

end Subgrid

section GridEdges

variable {r : ℕ}

/-- Two $r$-tuples $u, v$ form a grid edge of dimension $i$ if they differ in coordinate $i$
and agree in all other coordinates. -/
def AdjInDim (i : Fin r) (u v : Fin r → ℕ) : Prop :=
  u i ≠ v i ∧ ∀ j : Fin r, j ≠ i → u j = v j

theorem adjInDim_def (i : Fin r) (u v : Fin r → ℕ) :
    AdjInDim i u v ↔ u i ≠ v i ∧ ∀ j : Fin r, j ≠ i → u j = v j := Iff.rfl

/-- Adjacency in dimension $i$ is symmetric. -/
theorem AdjInDim.symm {i : Fin r} {u v : Fin r → ℕ} (h : AdjInDim i u v) : AdjInDim i v u :=
  ⟨h.1.symm, fun j hj ↦ (h.2 j hj).symm⟩

theorem adjInDim_comm {i : Fin r} {u v : Fin r → ℕ} : AdjInDim i u v ↔ AdjInDim i v u :=
  ⟨AdjInDim.symm, AdjInDim.symm⟩

/-- Tuples adjacent in dimension $i$ are distinct. -/
theorem AdjInDim.ne {i : Fin r} {u v : Fin r → ℕ} (h : AdjInDim i u v) : u ≠ v :=
  fun hEq ↦ h.1 (congrFun hEq i)

/-- The dimension of a grid edge is uniquely determined by its endpoints. -/
theorem AdjInDim.eq_of_adjInDim {i j : Fin r} {u v : Fin r → ℕ}
    (hi : AdjInDim i u v) (hj : AdjInDim j u v) : i = j := by
  by_contra hij
  exact hi.1 (hj.2 i hij)

/-- Updating coordinate $i$ of $v$ to a value $c \ne v_i$ produces a neighbor in dimension $i$. -/
theorem adjInDim_update_right {v : Fin r → ℕ} {i : Fin r} {c : ℕ} (hc : v i ≠ c) :
    AdjInDim i v (Function.update v i c) :=
  ⟨by simpa using hc, fun j hj ↦ by simp [hj]⟩

/-- Updating coordinate $i$ of $v$ to $c \ne v_i$ is adjacent in dimension $i$ to $v$. -/
theorem adjInDim_update_left {v : Fin r → ℕ} {i : Fin r} {c : ℕ} (hc : c ≠ v i) :
    AdjInDim i (Function.update v i c) v :=
  (adjInDim_update_right hc.symm).symm

/-- If $u$ and $v$ are adjacent in dimension $i$, then $v$ is obtained from $u$ by updating
coordinate $i$ to $v_i$. -/
theorem AdjInDim.eq_update {i : Fin r} {u v : Fin r → ℕ} (h : AdjInDim i u v) :
    v = Function.update u i (v i) := by
  ext j
  obtain rfl | hji := eq_or_ne j i
  · simp
  · simp [hji, (h.2 j hji).symm]

/-- Two $r$-tuples $u, v$ are grid-adjacent if they differ in exactly one coordinate. -/
def GridAdj (u v : Fin r → ℕ) : Prop := ∃ i : Fin r, AdjInDim i u v

theorem gridAdj_def (u v : Fin r → ℕ) : GridAdj u v ↔ ∃ i : Fin r, AdjInDim i u v := Iff.rfl

/-- Adjacency in dimension $i$ implies grid adjacency. -/
theorem AdjInDim.gridAdj {i : Fin r} {u v : Fin r → ℕ} (h : AdjInDim i u v) : GridAdj u v :=
  ⟨i, h⟩

/-- Grid adjacency is symmetric. -/
theorem GridAdj.symm {u v : Fin r → ℕ} (h : GridAdj u v) : GridAdj v u :=
  let ⟨i, hi⟩ := h; ⟨i, hi.symm⟩

theorem gridAdj_comm {u v : Fin r → ℕ} : GridAdj u v ↔ GridAdj v u :=
  ⟨GridAdj.symm, GridAdj.symm⟩

/-- Grid-adjacent vertices are distinct. -/
theorem GridAdj.ne {u v : Fin r → ℕ} (h : GridAdj u v) : u ≠ v :=
  let ⟨_, hi⟩ := h; hi.ne

@[simp]
theorem not_gridAdj_self (v : Fin r → ℕ) : ¬GridAdj v v := fun h ↦ h.ne rfl

/-- Two pairs of vertices $(u, v)$ and $(u', v')$ form grid edges of the same dimension. -/
def SameDim (u v u' v' : Fin r → ℕ) : Prop :=
  ∃ i : Fin r, AdjInDim i u v ∧ AdjInDim i u' v'

theorem sameDim_def (u v u' v' : Fin r → ℕ) :
    SameDim u v u' v' ↔ ∃ i : Fin r, AdjInDim i u v ∧ AdjInDim i u' v' := Iff.rfl

@[simp]
theorem sameDim_self_iff (u v : Fin r → ℕ) : SameDim u v u v ↔ GridAdj u v :=
  ⟨fun ⟨i, hi, _⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi, hi⟩⟩

end GridEdges

/-! ### 2. Grid orientations, isomorphism, and containment -/

/-- A grid orientation on $r$-tuples: an orientation of the grid edges of $\mathbb{N}^r$ that is
asymmetric and total on grid-adjacent pairs. -/
@[ext]
structure GridOrientation (r : ℕ) where
  /-- Directed edge relation on $r$-tuples. -/
  arc : (Fin r → ℕ) → (Fin r → ℕ) → Prop
  /-- Every directed edge is a grid edge. -/
  arc_gridAdj : ∀ {u v}, arc u v → GridAdj u v
  /-- Orientation is asymmetric. -/
  arc_asymm : ∀ {u v}, arc u v → ¬arc v u
  /-- Every grid edge is oriented in at least one direction. -/
  arc_total : ∀ {u v}, GridAdj u v → arc u v ∨ arc v u

namespace GridOrientation

variable {r : ℕ} (O : GridOrientation r)

/-- No vertex has a directed loop in a grid orientation. -/
@[simp]
theorem arc_irrefl (v : Fin r → ℕ) : ¬O.arc v v := fun h ↦ O.arc_asymm h h

/-- Endpoints of a directed edge in a grid orientation are distinct. -/
theorem arc_ne {u v : Fin r → ℕ} (h : O.arc u v) : u ≠ v := (O.arc_gridAdj h).ne

/-- On a grid edge $\{u, v\}$, the arc $u \to v$ fails if and only if $v \to u$ holds. -/
theorem not_arc_iff_arc {u v : Fin r → ℕ} (h : GridAdj u v) : ¬O.arc u v ↔ O.arc v u :=
  ⟨fun hnot ↦ (O.arc_total h).resolve_left hnot, fun hvu huv ↦ O.arc_asymm huv hvu⟩

/-- Reversing all arcs of a grid orientation yields a grid orientation. -/
def reverse (O : GridOrientation r) : GridOrientation r where
  arc u v := O.arc v u
  arc_gridAdj h := (O.arc_gridAdj h).symm
  arc_asymm h := O.arc_asymm h
  arc_total h := (O.arc_total h).symm

@[simp, grind =]
theorem reverse_arc (u v : Fin r → ℕ) : O.reverse.arc u v ↔ O.arc v u := Iff.rfl

@[simp]
theorem reverse_reverse : O.reverse.reverse = O := rfl

end GridOrientation

/-- A dimension-preserving isomorphism between grid orientations $(O_1, S_1)$ and $(O_2, S_2)$:
a bijection between $S_1.\mathrm{verts}$ and $S_2.\mathrm{verts}$ that preserves directed edges
and same-dimension edge pairs. -/
structure GridIso {r₁ r₂ : ℕ} (O₁ : GridOrientation r₁) (S₁ : Subgrid r₁)
    (O₂ : GridOrientation r₂) (S₂ : Subgrid r₂) where
  /-- The vertex bijection between the subgrids. -/
  toEquiv : S₁.verts ≃ S₂.verts
  /-- The bijection preserves directed edges. -/
  arc_iff : ∀ u v : S₁.verts, O₁.arc u.1 v.1 ↔ O₂.arc (toEquiv u).1 (toEquiv v).1
  /-- A pair of edges in $S_1$ has the same dimension if and only if their images in $S_2$
  have the same dimension. -/
  sameDim_iff : ∀ u v u' v' : S₁.verts,
    SameDim u.1 v.1 u'.1 v'.1 ↔
      SameDim (toEquiv u).1 (toEquiv v).1 (toEquiv u').1 (toEquiv v').1

namespace GridIso

variable {r₁ r₂ r₃ : ℕ}
variable {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
variable {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂}
variable {O₃ : GridOrientation r₃} {S₃ : Subgrid r₃}

/-- Identity dimension-preserving grid isomorphism. -/
def refl (O : GridOrientation r₁) (S : Subgrid r₁) : GridIso O S O S where
  toEquiv := Equiv.refl _
  arc_iff _ _ := Iff.rfl
  sameDim_iff _ _ _ _ := Iff.rfl

/-- Inverse of a dimension-preserving grid isomorphism. -/
def symm (e : GridIso O₁ S₁ O₂ S₂) : GridIso O₂ S₂ O₁ S₁ where
  toEquiv := e.toEquiv.symm
  arc_iff u v := by simpa using (e.arc_iff (e.toEquiv.symm u) (e.toEquiv.symm v)).symm
  sameDim_iff u v u' v' := by
    simpa using (e.sameDim_iff (e.toEquiv.symm u) (e.toEquiv.symm v)
      (e.toEquiv.symm u') (e.toEquiv.symm v')).symm

/-- Composition of dimension-preserving grid isomorphisms. -/
def trans (e₁ : GridIso O₁ S₁ O₂ S₂) (e₂ : GridIso O₂ S₂ O₃ S₃) : GridIso O₁ S₁ O₃ S₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  arc_iff u v := (e₁.arc_iff u v).trans (e₂.arc_iff (e₁.toEquiv u) (e₁.toEquiv v))
  sameDim_iff u v u' v' :=
    (e₁.sameDim_iff u v u' v').trans
      (e₂.sameDim_iff (e₁.toEquiv u) (e₁.toEquiv v) (e₁.toEquiv u') (e₁.toEquiv v'))

/-- A grid isomorphism preserves grid adjacency. -/
theorem gridAdj_iff (e : GridIso O₁ S₁ O₂ S₂) (u v : S₁.verts) :
    GridAdj u.1 v.1 ↔ GridAdj (e.toEquiv u).1 (e.toEquiv v).1 := by
  rw [← sameDim_self_iff, ← sameDim_self_iff]
  exact e.sameDim_iff u v u v

/-- Permutation of $r$-tuples induced by a coordinate permutation `σ : Fin r ≃ Fin r` and
coordinate value permutations `φ : Fin r → (ℕ ≃ ℕ)`. -/
def coordPermEquiv {r : ℕ} (σ : Fin r ≃ Fin r) (φ : Fin r → (ℕ ≃ ℕ)) :
    (Fin r → ℕ) ≃ (Fin r → ℕ) where
  toFun u j := φ (σ.symm j) (u (σ.symm j))
  invFun v i := (φ i).symm (v (σ i))
  left_inv u := by ext i; simp
  right_inv v := by ext j; simp


theorem coordPermEquiv_def {r : ℕ} (σ : Fin r ≃ Fin r) (φ : Fin r → (ℕ ≃ ℕ))
    (u : Fin r → ℕ) (j : Fin r) :
    coordPermEquiv σ φ u j = φ (σ.symm j) (u (σ.symm j)) := rfl

@[simp]
theorem coordPermEquiv_apply {r : ℕ} (σ : Fin r ≃ Fin r) (φ : Fin r → (ℕ ≃ ℕ))
    (u : Fin r → ℕ) (j : Fin r) :
    coordPermEquiv σ φ u j = φ (σ.symm j) (u (σ.symm j)) := rfl

theorem coordPermEquiv_apply_sigma {r : ℕ} (σ : Fin r ≃ Fin r) (φ : Fin r → (ℕ ≃ ℕ))
    (u : Fin r → ℕ) (i : Fin r) :
    coordPermEquiv σ φ u (σ i) = φ i (u i) := by
  simp [coordPermEquiv]

theorem adjInDim_coordPermEquiv {r : ℕ} (σ : Fin r ≃ Fin r) (φ : Fin r → (ℕ ≃ ℕ))
    (i : Fin r) (u v : Fin r → ℕ) :
    AdjInDim (σ i) (coordPermEquiv σ φ u) (coordPermEquiv σ φ v) ↔ AdjInDim i u v := by
  refine ⟨fun ⟨hne, hother⟩ ↦ ⟨?_, fun k hk ↦ ?_⟩,
    fun ⟨hne, hother⟩ ↦ ⟨?_, fun j hj ↦ ?_⟩⟩
  · simpa using hne
  · have h := hother (σ k) fun hEq ↦ hk (σ.injective hEq)
    simpa using h
  · simpa using hne
  · obtain ⟨k, rfl⟩ := σ.surjective j
    have h := hother k fun hEq ↦ hj (congrArg σ hEq)
    simpa using h

/-- Construct a dimension-preserving grid isomorphism from a coordinate permutation
`σ : Fin r ≃ Fin r` and coordinate value permutations `φ : Fin r → (ℕ ≃ ℕ)` mapping
`S₁.blocks i` onto `S₂.blocks (σ i)` and preserving directed edges. -/
def ofCoordPerm {r : ℕ} {O₁ O₂ : GridOrientation r} {S₁ S₂ : Subgrid r}
    (σ : Fin r ≃ Fin r) (φ : Fin r → (ℕ ≃ ℕ))
    (hblocks : ∀ i c, c ∈ S₁.blocks i ↔ φ i c ∈ S₂.blocks (σ i))
    (harc : ∀ u ∈ S₁.verts, ∀ v ∈ S₁.verts,
      O₁.arc u v ↔ O₂.arc (coordPermEquiv σ φ u) (coordPermEquiv σ φ v)) :
    GridIso O₁ S₁ O₂ S₂ where
  toEquiv :=
    { toFun := fun u ↦ ⟨coordPermEquiv σ φ u.1, Subgrid.mem_verts.mpr fun j ↦ by
        obtain ⟨i, rfl⟩ := σ.surjective j
        simpa [← hblocks i] using Subgrid.mem_verts.mp u.2 i⟩
      invFun := fun w ↦ ⟨(coordPermEquiv σ φ).symm w.1, Subgrid.mem_verts.mpr fun i ↦ by
        simpa [coordPermEquiv, hblocks i] using Subgrid.mem_verts.mp w.2 (σ i)⟩
      left_inv := fun u ↦ Subtype.ext ((coordPermEquiv σ φ).left_inv u.1)
      right_inv := fun w ↦ Subtype.ext ((coordPermEquiv σ φ).right_inv w.1) }
  arc_iff u v := harc u.1 u.2 v.1 v.2
  sameDim_iff u v u' v' := by
    change SameDim u.1 v.1 u'.1 v'.1 ↔
      SameDim (coordPermEquiv σ φ u.1) (coordPermEquiv σ φ v.1)
        (coordPermEquiv σ φ u'.1) (coordPermEquiv σ φ v'.1)
    refine ⟨fun ⟨i, h₁, h₂⟩ ↦ ⟨σ i,
      (adjInDim_coordPermEquiv σ φ i u.1 v.1).mpr h₁,
      (adjInDim_coordPermEquiv σ φ i u'.1 v'.1).mpr h₂⟩, fun ⟨j, h₁, h₂⟩ ↦ ?_⟩
    obtain ⟨i, rfl⟩ := σ.surjective j
    exact ⟨i, (adjInDim_coordPermEquiv σ φ i u.1 v.1).mp h₁,
      (adjInDim_coordPermEquiv σ φ i u'.1 v'.1).mp h₂⟩

end GridIso

/-- Two grid orientations on subgrids $(O_1, S_1)$ and $(O_2, S_2)$ are isomorphic if there exists
a dimension-preserving grid isomorphism between them. -/
def IsGridIso {r₁ r₂ : ℕ} (O₁ : GridOrientation r₁) (S₁ : Subgrid r₁)
    (O₂ : GridOrientation r₂) (S₂ : Subgrid r₂) : Prop :=
  Nonempty (GridIso O₁ S₁ O₂ S₂)

theorem isGridIso_def {r₁ r₂ : ℕ} (O₁ : GridOrientation r₁) (S₁ : Subgrid r₁)
    (O₂ : GridOrientation r₂) (S₂ : Subgrid r₂) :
    IsGridIso O₁ S₁ O₂ S₂ ↔ Nonempty (GridIso O₁ S₁ O₂ S₂) := Iff.rfl

namespace IsGridIso

variable {r₁ r₂ r₃ : ℕ}
variable {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
variable {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂}
variable {O₃ : GridOrientation r₃} {S₃ : Subgrid r₃}

/-- Grid orientation isomorphism is reflexive. -/
theorem refl (O : GridOrientation r₁) (S : Subgrid r₁) : IsGridIso O S O S := ⟨GridIso.refl O S⟩

/-- Grid orientation isomorphism is symmetric. -/
theorem symm (h : IsGridIso O₁ S₁ O₂ S₂) : IsGridIso O₂ S₂ O₁ S₁ := let ⟨e⟩ := h; ⟨e.symm⟩

/-- Grid orientation isomorphism is transitive. -/
theorem trans (h₁ : IsGridIso O₁ S₁ O₂ S₂) (h₂ : IsGridIso O₂ S₂ O₃ S₃) : IsGridIso O₁ S₁ O₃ S₃ :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩

end IsGridIso

/-- A grid orientation $(O, S_0)$ contains $(O', S')$ if there is a subgrid $S \le S_0$ on which
the induced orientation is isomorphic to $(O', S')$. -/
def ContainsOrientation {r r' : ℕ} (O : GridOrientation r) (S₀ : Subgrid r)
    (O' : GridOrientation r') (S' : Subgrid r') : Prop :=
  ∃ S ≤ S₀, IsGridIso O S O' S'

theorem containsOrientation_def {r r' : ℕ} (O : GridOrientation r) (S₀ : Subgrid r)
    (O' : GridOrientation r') (S' : Subgrid r') :
    ContainsOrientation O S₀ O' S' ↔ ∃ S ≤ S₀, IsGridIso O S O' S' := Iff.rfl

/-- Containment of grid orientations is monotone in the ambient subgrid. -/
theorem ContainsOrientation.mono {r r' : ℕ} {O : GridOrientation r} {S₁ S₀ : Subgrid r}
    {O' : GridOrientation r'} {S' : Subgrid r'}
    (hS : S₁ ≤ S₀) (h : ContainsOrientation O S₁ O' S') :
    ContainsOrientation O S₀ O' S' :=
  let ⟨S, hSS₁, hiso⟩ := h; ⟨S, hSS₁.trans hS, hiso⟩

/-! ### 3. Sinks, sources, USOs, and acyclicity -/

section SinksAndUSO

variable {r : ℕ}

/-- A vertex $v$ is a sink in subgrid $S$ with respect to orientation $O$ if $v \in S$ and all
grid edges in $S$ incident to $v$ are incoming. -/
def IsSinkIn (O : GridOrientation r) (S : Subgrid r) (v : Fin r → ℕ) : Prop :=
  v ∈ S.verts ∧ ∀ w ∈ S.verts, GridAdj v w → O.arc w v

theorem isSinkIn_def (O : GridOrientation r) (S : Subgrid r) (v : Fin r → ℕ) :
    IsSinkIn O S v ↔ v ∈ S.verts ∧ ∀ w ∈ S.verts, GridAdj v w → O.arc w v := Iff.rfl

/-- A vertex $v$ is a source in subgrid $S$ with respect to orientation $O$ if $v \in S$ and all
grid edges in $S$ incident to $v$ are outgoing. -/
def IsSourceIn (O : GridOrientation r) (S : Subgrid r) (v : Fin r → ℕ) : Prop :=
  v ∈ S.verts ∧ ∀ w ∈ S.verts, GridAdj v w → O.arc v w

theorem isSourceIn_def (O : GridOrientation r) (S : Subgrid r) (v : Fin r → ℕ) :
    IsSourceIn O S v ↔ v ∈ S.verts ∧ ∀ w ∈ S.verts, GridAdj v w → O.arc v w := Iff.rfl

/-- A vertex $v \in S$ is a sink in $S$ if and only if it has no outgoing arcs to any vertex in
$S$. -/
theorem isSinkIn_iff_forall_not_arc {O : GridOrientation r} {S : Subgrid r} {v : Fin r → ℕ} :
    IsSinkIn O S v ↔ v ∈ S.verts ∧ ∀ w ∈ S.verts, ¬O.arc v w :=
  ⟨fun ⟨hv, h⟩ ↦ ⟨hv, fun w hw hvw ↦ O.arc_asymm hvw (h w hw (O.arc_gridAdj hvw))⟩,
   fun ⟨hv, h⟩ ↦ ⟨hv, fun w hw hadj ↦ (O.arc_total hadj).resolve_left (h w hw)⟩⟩

/-- A vertex $v \in S$ is a source in $S$ if and only if it has no incoming arcs from any vertex in
$S$. -/
theorem isSourceIn_iff_forall_not_arc {O : GridOrientation r} {S : Subgrid r} {v : Fin r → ℕ} :
    IsSourceIn O S v ↔ v ∈ S.verts ∧ ∀ w ∈ S.verts, ¬O.arc w v :=
  ⟨fun ⟨hv, h⟩ ↦ ⟨hv, fun w hw hwv ↦ O.arc_asymm hwv (h w hw (O.arc_gridAdj hwv).symm)⟩,
   fun ⟨hv, h⟩ ↦ ⟨hv, fun w hw hadj ↦ (O.arc_total hadj).resolve_right (h w hw)⟩⟩

@[simp]
theorem isSinkIn_reverse {O : GridOrientation r} {S : Subgrid r} {v : Fin r → ℕ} :
    IsSinkIn O.reverse S v ↔ IsSourceIn O S v := Iff.rfl

@[simp]
theorem isSourceIn_reverse {O : GridOrientation r} {S : Subgrid r} {v : Fin r → ℕ} :
    IsSourceIn O.reverse S v ↔ IsSinkIn O S v := Iff.rfl

/-- If $v$ is a sink in $S$ and $S' \le S$ contains $v$, then $v$ is a sink in $S'$. -/
theorem IsSinkIn.of_le {O : GridOrientation r} {S' S : Subgrid r} {v : Fin r → ℕ}
    (hS : S' ≤ S) (hv : v ∈ S'.verts) (h : IsSinkIn O S v) : IsSinkIn O S' v :=
  ⟨hv, fun w hw ↦ h.2 w (Subgrid.verts_mono hS hw)⟩

/-- If $v$ is a source in $S$ and $S' \le S$ contains $v$, then $v$ is a source in $S'$. -/
theorem IsSourceIn.of_le {O : GridOrientation r} {S' S : Subgrid r} {v : Fin r → ℕ}
    (hS : S' ≤ S) (hv : v ∈ S'.verts) (h : IsSourceIn O S v) : IsSourceIn O S' v :=
  ⟨hv, fun w hw ↦ h.2 w (Subgrid.verts_mono hS hw)⟩

/-- A dimension-preserving grid isomorphism preserves sinks. -/
theorem GridIso.isSinkIn_iff {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
    {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂) (v : S₁.verts) :
    IsSinkIn O₁ S₁ v.1 ↔ IsSinkIn O₂ S₂ (e.toEquiv v).1 := by
  rw [isSinkIn_iff_forall_not_arc, isSinkIn_iff_forall_not_arc]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨(e.toEquiv v).2, fun w hw ↦ ?_⟩, fun ⟨_, h⟩ ↦ ⟨v.2, fun w hw ↦ ?_⟩⟩
  · have hu : (e.toEquiv (e.toEquiv.symm ⟨w, hw⟩)).1 = w :=
      congrArg Subtype.val (e.toEquiv.apply_symm_apply ⟨w, hw⟩)
    rw [← hu, ← e.arc_iff v (e.toEquiv.symm ⟨w, hw⟩)]
    exact h _ (e.toEquiv.symm ⟨w, hw⟩).2
  · rw [e.arc_iff v ⟨w, hw⟩]; exact h (e.toEquiv ⟨w, hw⟩).1 (e.toEquiv ⟨w, hw⟩).2

/-- A dimension-preserving grid isomorphism preserves sources. -/
theorem GridIso.isSourceIn_iff {r₁ r₂ : ℕ} {O₁ : GridOrientation r₁} {S₁ : Subgrid r₁}
    {O₂ : GridOrientation r₂} {S₂ : Subgrid r₂} (e : GridIso O₁ S₁ O₂ S₂) (v : S₁.verts) :
    IsSourceIn O₁ S₁ v.1 ↔ IsSourceIn O₂ S₂ (e.toEquiv v).1 := by
  rw [isSourceIn_iff_forall_not_arc, isSourceIn_iff_forall_not_arc]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨(e.toEquiv v).2, fun w hw ↦ ?_⟩, fun ⟨_, h⟩ ↦ ⟨v.2, fun w hw ↦ ?_⟩⟩
  · have hu : (e.toEquiv (e.toEquiv.symm ⟨w, hw⟩)).1 = w :=
      congrArg Subtype.val (e.toEquiv.apply_symm_apply ⟨w, hw⟩)
    rw [← hu, ← e.arc_iff (e.toEquiv.symm ⟨w, hw⟩) v]
    exact h _ (e.toEquiv.symm ⟨w, hw⟩).2
  · rw [e.arc_iff ⟨w, hw⟩ v]; exact h (e.toEquiv ⟨w, hw⟩).1 (e.toEquiv ⟨w, hw⟩).2

/-- A grid orientation $O$ is a unique sink orientation (USO) on $S_0$ if every subgrid
$S \le S_0$ contains a unique sink. -/
def IsUSO (O : GridOrientation r) (S₀ : Subgrid r) : Prop :=
  ∀ S : Subgrid r, S ≤ S₀ → ∃! v, IsSinkIn O S v

theorem isUSO_def (O : GridOrientation r) (S₀ : Subgrid r) :
    IsUSO O S₀ ↔ ∀ S : Subgrid r, S ≤ S₀ → ∃! v, IsSinkIn O S v := Iff.rfl

/-- The USO property is inherited by all subgrids. -/
theorem IsUSO.mono {O : GridOrientation r} {S₁ S₀ : Subgrid r}
    (h : S₁ ≤ S₀) (hO : IsUSO O S₀) : IsUSO O S₁ :=
  fun S hS ↦ hO S (hS.trans h)

/-- An orientation $O$ is acyclic in a subgrid $S$ if there is no nonempty directed cycle in
$S.\mathrm{verts}$. -/
def IsAcyclicIn (O : GridOrientation r) (S : Subgrid r) : Prop :=
  ∀ v ∈ S.verts, ¬Relation.TransGen (fun x y ↦ x ∈ S.verts ∧ y ∈ S.verts ∧ O.arc x y) v v

theorem isAcyclicIn_def (O : GridOrientation r) (S : Subgrid r) :
    IsAcyclicIn O S ↔
      ∀ v ∈ S.verts, ¬Relation.TransGen (fun x y ↦ x ∈ S.verts ∧ y ∈ S.verts ∧ O.arc x y) v v :=
  Iff.rfl

private lemma transGen_mono {α : Type*} {R S : α → α → Prop}
    (h : ∀ x y, R x y → S x y) {a b : α} (hab : Relation.TransGen R a b) :
    Relation.TransGen S a b := by
  induction hab with
  | single h₁ => exact Relation.TransGen.single (h _ _ h₁)
  | tail _ h₂ ih => exact Relation.TransGen.tail ih (h _ _ h₂)

/-- Acyclicity is inherited by all subgrids. -/
theorem IsAcyclicIn.mono {O : GridOrientation r} {S' S : Subgrid r}
    (h : S' ≤ S) (hO : IsAcyclicIn O S) : IsAcyclicIn O S' :=
  fun v hv hcyc ↦ hO v (Subgrid.verts_mono h hv)
    (transGen_mono (fun _ _ ⟨hx, hy, harc⟩ ↦
      ⟨Subgrid.verts_mono h hx, Subgrid.verts_mono h hy, harc⟩) hcyc)

private lemma transGen_reverse {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.TransGen (fun x y ↦ R y x) a b) :
    Relation.TransGen R b a := by
  induction h with
  | single h₁ => exact Relation.TransGen.single h₁
  | tail _ h₂ ih => exact Relation.TransGen.head h₂ ih

/-- Reversing all arcs preserves acyclicity in a subgrid. -/
theorem IsAcyclicIn.reverse {O : GridOrientation r} {S : Subgrid r}
    (hO : IsAcyclicIn O S) : IsAcyclicIn O.reverse S :=
  fun v hv hcyc ↦ hO v hv
    (transGen_reverse (transGen_mono (fun _ _ ⟨hx, hy, harc⟩ ↦ ⟨hy, hx, harc⟩) hcyc))

/-- Every finite subgrid on which $O$ is acyclic contains at least one sink. -/
theorem IsAcyclicIn.exists_isSinkIn {O : GridOrientation r} {S : Subgrid r}
    (hA : IsAcyclicIn O S) : ∃ v, IsSinkIn O S v := by
  classical
  let R : (Fin r → ℕ) → (Fin r → ℕ) → Prop := fun x y ↦ x ∈ S.verts ∧ y ∈ S.verts ∧ O.arc x y
  let reach (v : Fin r → ℕ) : Finset (Fin r → ℕ) := {w ∈ S.verts | Relation.TransGen R v w}
  have hmain : ∀ n : ℕ, ∀ v ∈ S.verts, #(reach v) ≤ n → ∃ s, IsSinkIn O S s := by
    intro n
    induction n with
    | zero =>
      intro v hv hcard
      refine ⟨v, isSinkIn_iff_forall_not_arc.mpr ⟨hv, fun w hw hvw ↦ ?_⟩⟩
      have hw_mem : w ∈ reach v :=
        Finset.mem_filter.mpr ⟨hw, Relation.TransGen.single ⟨hv, hw, hvw⟩⟩
      have hpos : 0 < #(reach v) := Finset.card_pos.mpr ⟨w, hw_mem⟩
      omega
    | succ n ih =>
      intro v hv hcard
      by_cases hsink : ∀ w ∈ S.verts, ¬O.arc v w
      · exact ⟨v, isSinkIn_iff_forall_not_arc.mpr ⟨hv, hsink⟩⟩
      · push Not at hsink
        rcases hsink with ⟨w, hw, hvw⟩
        have hRvw : R v w := ⟨hv, hw, hvw⟩
        have hsub : reach w ⊂ reach v := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨w, Finset.mem_filter.mpr ⟨hw, Relation.TransGen.single hRvw⟩, ?_⟩
            simp only [reach, Finset.mem_filter, not_and]
            exact fun _ ↦ hA w hw
          · intro z hz
            simp only [reach, Finset.mem_filter] at hz ⊢
            exact ⟨hz.1, Relation.TransGen.head hRvw hz.2⟩
        have hlt : #(reach w) < #(reach v) := Finset.card_lt_card hsub
        exact ih w hw (by omega)
  rcases S.verts_nonempty with ⟨v₀, hv₀⟩
  exact hmain #(reach v₀) v₀ hv₀ le_rfl

/-- Every finite subgrid on which $O$ is acyclic contains at least one source. -/
theorem IsAcyclicIn.exists_isSourceIn {O : GridOrientation r} {S : Subgrid r}
    (hA : IsAcyclicIn O S) : ∃ v, IsSourceIn O S v :=
  hA.reverse.exists_isSinkIn

/-- If $O$ is acyclic in $S_0$ and every subgrid $S \le S_0$ contains at most one sink, then $O$
is a unique sink orientation on $S_0$. -/
theorem isUSO_of_isAcyclicIn_of_subsingleton_sink {O : GridOrientation r} {S₀ : Subgrid r}
    (hA : IsAcyclicIn O S₀)
    (hU : ∀ S ≤ S₀, ∀ u v, IsSinkIn O S u → IsSinkIn O S v → u = v) :
    IsUSO O S₀ := by
  intro S hS
  rcases (hA.mono hS).exists_isSinkIn with ⟨v, hv⟩
  exact ⟨v, hv, fun u hu ↦ hU S hS u v hu hv⟩

end SinksAndUSO

end Papers.arxiv_2604_04097
