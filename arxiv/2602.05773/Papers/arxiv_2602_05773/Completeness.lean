module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yılmaz Arslanoğlu, "A Structural Equivalence of Symmetric TSP to a Constrained Group Steiner Tree
Problem", arXiv:2602.05773 (v1), https://arxiv.org/abs/2602.05773v1. Original paper copyright (c)
2026 Yılmaz Arslanoğlu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2602_05773.IncidenceGraph

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Fan Triangulation and Completeness of the Simplicial TSP Reduction

This module formalizes the completeness direction of the equivalence theorem (Section 3, Theorem 3
of `arXiv:2602.05773v1`): every Hamiltonian cycle $C = (v_1, v_2, \dots, v_n)$ on a vertex set $V$
with $|V| \ge 3$ induces, via its fan triangulation
$K = \{\{v_1, v_i, v_{i+1}\} : i = 2, \dots, n - 1\}$ rooted at $v_1$, an admissible binary
selection $S = (x, y, z)$ satisfying constraints (C1)--(C5) whose boundary $\partial K$ equals $C$
and whose net weight satisfies $W(B') = -L(C)$.

## Main declarations

- `Papers.arxiv_2602_05773.fanTriangleNode`, `Papers.arxiv_2602_05773.fanTriangles`,
  `Papers.arxiv_2602_05773.fanSelection`: the $i$-th fan triangle
  $\{\sigma(0), \sigma(i+1), \sigma(i+2)\}$, the $(n - 2)$-element fan triangle set $K$, and the
  induced binary selection.
- `Papers.arxiv_2602_05773.spokeEdge`, `Papers.arxiv_2602_05773.rimEdge`,
  `Papers.arxiv_2602_05773.spokeEdges`, `Papers.arxiv_2602_05773.rimEdges`: the $n - 1$ spoke
  edges $\{\sigma(0), \sigma(j+1)\}$ and $n - 2$ rim edges $\{\sigma(i+1), \sigma(i+2)\}$.
- `Papers.arxiv_2602_05773.fanSelection_boundaryEdges`: the boundary $\partial K$ of the fan
  selection equals the Hamiltonian cycle $C$.
- `Papers.arxiv_2602_05773.fanSelection_satisfiesC1`--`fanSelection_satisfiesC5`,
  `Papers.arxiv_2602_05773.fanSelection_isAdmissible`: verification of (C1)--(C5).
- `Papers.arxiv_2602_05773.fanSelection_netWeight`,
  `Papers.arxiv_2602_05773.exists_isAdmissible_of_isHamiltonianCycle`: completeness of the cGSTP
  reduction.

## Source correspondence

- Section 3, Theorem 3 completeness proof (`note.tex`, lines 3274--3284):
  `fanTriangles`, `fanSelection`, `fanSelection_boundaryEdges`, `fanSelection_isAdmissible`,
  `fanSelection_netWeight`, `exists_isAdmissible_of_isHamiltonianCycle`.
-/

public section

namespace Papers.arxiv_2602_05773

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 1. Fan Triangulation, Spoke Edges, and Rim Edges -/

/-- The $i$-th triangle $\{\sigma(0), \sigma(i+1), \sigma(i+2)\} \in \binom{V}{3}$ of the fan
triangulation of a Hamiltonian cycle ordered by $\sigma : \mathrm{Fin}\ |V| \simeq V$, for
$i \in \mathrm{Fin}\ (|V| - 2)$. -/
def fanTriangleNode (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V)
    (i : Fin (Fintype.card V - 2)) : TriangleNode V :=
  mkTriangleNode
    (σ ⟨0, by omega⟩)
    (σ ⟨i.1 + 1, by omega⟩)
    (σ ⟨i.1 + 2, by omega⟩)
    (σ.injective.ne (by intro h; simp only [Fin.ext_iff] at h; omega))
    (σ.injective.ne (by intro h; simp only [Fin.ext_iff] at h; omega))
    (σ.injective.ne (by intro h; simp only [Fin.ext_iff] at h; omega))

@[simp, grind =]
theorem fanTriangleNode_val (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V)
    (i : Fin (Fintype.card V - 2)) :
    (fanTriangleNode hn σ i).1 =
      {σ ⟨0, by omega⟩, σ ⟨i.1 + 1, by omega⟩, σ ⟨i.1 + 2, by omega⟩} := by
  simp [fanTriangleNode]

/-- Characterization of vertex membership $\sigma(k) \in t_i$ in the $i$-th fan triangle. -/
theorem apply_mem_fanTriangleNode_iff (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V)
    (i : Fin (Fintype.card V - 2)) (k : Fin (Fintype.card V)) :
    σ k ∈ (fanTriangleNode hn σ i).1 ↔ k.1 = 0 ∨ k.1 = i.1 + 1 ∨ k.1 = i.1 + 2 := by
  simp only [fanTriangleNode_val, Finset.mem_insert, Finset.mem_singleton, σ.injective.eq_iff,
    Fin.ext_iff]

/-- Distinct indices $i \in \mathrm{Fin}\ (|V| - 2)$ produce distinct fan triangles. -/
theorem fanTriangleNode_injective (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    Function.Injective (fanTriangleNode hn σ) := by
  intro i₁ i₂ h
  have h1 : σ ⟨i₁.1 + 1, by omega⟩ ∈ (fanTriangleNode hn σ i₂).1 := by rw [← h]; simp
  have h2 : σ ⟨i₁.1 + 2, by omega⟩ ∈ (fanTriangleNode hn σ i₂).1 := by rw [← h]; simp
  simp only [apply_mem_fanTriangleNode_iff] at h1 h2
  ext
  omega

/-- The set $K = \{\{\sigma(0), \sigma(i+1), \sigma(i+2)\} : i \in \mathrm{Fin}\ (|V| - 2)\}$ of
$|V| - 2$ fan triangles of the Hamiltonian cycle ordered by $\sigma$. -/
def fanTriangles (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    Finset (TriangleNode V) :=
  Finset.univ.image (fanTriangleNode hn σ)

@[simp, grind =]
theorem mem_fanTriangles {hn : 3 ≤ Fintype.card V} {σ : Fin (Fintype.card V) ≃ V}
    {t : TriangleNode V} :
    t ∈ fanTriangles hn σ ↔ ∃ i : Fin (Fintype.card V - 2), fanTriangleNode hn σ i = t := by
  simp [fanTriangles]

/-- The fan triangulation consists of $|V| - 2$ triangles. -/
@[simp]
theorem card_fanTriangles (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    (fanTriangles hn σ).card = Fintype.card V - 2 := by
  rw [fanTriangles, Finset.card_image_of_injective _ (fanTriangleNode_injective hn σ),
    Finset.card_fin]

/-- The binary selection $S = (x, y, z)$ induced by the fan triangulation `fanTriangles hn σ`. -/
def fanSelection (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) : Selection V :=
  selectionOfTriangles (fanTriangles hn σ)

@[simp, grind =]
theorem fanSelection_selectedTriangles (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    (fanSelection hn σ).selectedTriangles = fanTriangles hn σ :=
  selectionOfTriangles_selectedTriangles (fanTriangles hn σ)

/-- The fan triangulation selection satisfies constraint (C1). -/
theorem fanSelection_satisfiesC1 (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    (fanSelection hn σ).SatisfiesC1 :=
  selectionOfTriangles_satisfiesC1 (fanTriangles hn σ)

/-- The $j$-th spoke edge $\{\sigma(0), \sigma(j+1)\} \in \binom{V}{2}$ of the fan triangulation,
for $j \in \mathrm{Fin}\ (|V| - 1)$. -/
def spokeEdge (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V)
    (j : Fin (Fintype.card V - 1)) : EdgeNode V :=
  mkEdgeNode
    (σ ⟨0, by omega⟩)
    (σ ⟨j.1 + 1, by omega⟩)
    (σ.injective.ne (by intro h; simp only [Fin.ext_iff] at h; omega))

@[simp, grind =]
theorem spokeEdge_val (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V)
    (j : Fin (Fintype.card V - 1)) :
    (spokeEdge hn σ j).1 = {σ ⟨0, by omega⟩, σ ⟨j.1 + 1, by omega⟩} := by
  simp [spokeEdge]

/-- Characterization of vertex membership $\sigma(k) \in e_j$ in the $j$-th spoke edge. -/
theorem apply_mem_spokeEdge_iff (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V)
    (j : Fin (Fintype.card V - 1)) (k : Fin (Fintype.card V)) :
    σ k ∈ (spokeEdge hn σ j).1 ↔ k.1 = 0 ∨ k.1 = j.1 + 1 := by
  simp only [spokeEdge_val, Finset.mem_insert, Finset.mem_singleton, σ.injective.eq_iff,
    Fin.ext_iff]

/-- Distinct indices $j \in \mathrm{Fin}\ (|V| - 1)$ produce distinct spoke edges. -/
theorem spokeEdge_injective (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    Function.Injective (spokeEdge hn σ) := by
  intro j₁ j₂ h
  have h1 : σ ⟨j₁.1 + 1, by omega⟩ ∈ (spokeEdge hn σ j₂).1 := by rw [← h]; simp
  simp only [apply_mem_spokeEdge_iff] at h1
  ext
  omega

/-- The $i$-th rim edge $\{\sigma(i+1), \sigma(i+2)\} \in \binom{V}{2}$ of the fan triangulation,
for $i \in \mathrm{Fin}\ (|V| - 2)$. -/
def rimEdge (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V)
    (i : Fin (Fintype.card V - 2)) : EdgeNode V :=
  mkEdgeNode
    (σ ⟨i.1 + 1, by omega⟩)
    (σ ⟨i.1 + 2, by omega⟩)
    (σ.injective.ne (by intro h; simp only [Fin.ext_iff] at h; omega))

@[simp, grind =]
theorem rimEdge_val (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V)
    (i : Fin (Fintype.card V - 2)) :
    (rimEdge hn σ i).1 = {σ ⟨i.1 + 1, by omega⟩, σ ⟨i.1 + 2, by omega⟩} := by
  simp [rimEdge]

/-- Characterization of vertex membership $\sigma(k) \in r_i$ in the $i$-th rim edge. -/
theorem apply_mem_rimEdge_iff (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V)
    (i : Fin (Fintype.card V - 2)) (k : Fin (Fintype.card V)) :
    σ k ∈ (rimEdge hn σ i).1 ↔ k.1 = i.1 + 1 ∨ k.1 = i.1 + 2 := by
  simp only [rimEdge_val, Finset.mem_insert, Finset.mem_singleton, σ.injective.eq_iff,
    Fin.ext_iff]

/-- Distinct indices $i \in \mathrm{Fin}\ (|V| - 2)$ produce distinct rim edges. -/
theorem rimEdge_injective (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    Function.Injective (rimEdge hn σ) := by
  intro i₁ i₂ h
  have h1 : σ ⟨i₁.1 + 1, by omega⟩ ∈ (rimEdge hn σ i₂).1 := by rw [← h]; simp
  have h2 : σ ⟨i₁.1 + 2, by omega⟩ ∈ (rimEdge hn σ i₂).1 := by rw [← h]; simp
  simp only [apply_mem_rimEdge_iff] at h1 h2
  ext
  omega

/-- No spoke edge equals any rim edge, since every spoke edge contains $\sigma(0)$ while no rim
edge contains $\sigma(0)$. -/
theorem spokeEdge_ne_rimEdge (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V)
    (j : Fin (Fintype.card V - 1)) (i : Fin (Fintype.card V - 2)) :
    spokeEdge hn σ j ≠ rimEdge hn σ i := by
  intro h
  have h0 : σ ⟨0, by omega⟩ ∈ (rimEdge hn σ i).1 := by rw [← h]; simp
  simp only [apply_mem_rimEdge_iff] at h0
  omega

/-- The set of $|V| - 1$ spoke edges $\{\{\sigma(0), \sigma(j+1)\} : j \in \mathrm{Fin}\ (|V|-1)\}$
of the fan triangulation. -/
def spokeEdges (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) : Finset (EdgeNode V) :=
  Finset.univ.image (spokeEdge hn σ)

@[simp, grind =]
theorem mem_spokeEdges {hn : 3 ≤ Fintype.card V} {σ : Fin (Fintype.card V) ≃ V}
    {e : EdgeNode V} :
    e ∈ spokeEdges hn σ ↔ ∃ j : Fin (Fintype.card V - 1), spokeEdge hn σ j = e := by
  simp [spokeEdges]

/-- The fan triangulation has $|V| - 1$ spoke edges. -/
@[simp]
theorem card_spokeEdges (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    (spokeEdges hn σ).card = Fintype.card V - 1 := by
  rw [spokeEdges, Finset.card_image_of_injective _ (spokeEdge_injective hn σ), Finset.card_fin]

/-- The set of $|V| - 2$ rim edges
$\{\{\sigma(i+1), \sigma(i+2)\} : i \in \mathrm{Fin}\ (|V|-2)\}$ of the fan triangulation. -/
def rimEdges (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) : Finset (EdgeNode V) :=
  Finset.univ.image (rimEdge hn σ)

@[simp, grind =]
theorem mem_rimEdges {hn : 3 ≤ Fintype.card V} {σ : Fin (Fintype.card V) ≃ V}
    {e : EdgeNode V} :
    e ∈ rimEdges hn σ ↔ ∃ i : Fin (Fintype.card V - 2), rimEdge hn σ i = e := by
  simp [rimEdges]

/-- The fan triangulation has $|V| - 2$ rim edges. -/
@[simp]
theorem card_rimEdges (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    (rimEdges hn σ).card = Fintype.card V - 2 := by
  rw [rimEdges, Finset.card_image_of_injective _ (rimEdge_injective hn σ), Finset.card_fin]

/-- The spoke edges and rim edges of the fan triangulation are disjoint. -/
theorem disjoint_spokeEdges_rimEdges (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    Disjoint (spokeEdges hn σ) (rimEdges hn σ) := by
  rw [Finset.disjoint_left]
  rintro e hs hr
  rcases mem_spokeEdges.mp hs with ⟨j, rfl⟩
  rcases mem_rimEdges.mp hr with ⟨i, hi⟩
  exact spokeEdge_ne_rimEdge hn σ j i hi.symm

/-! ### 2. Incidence Classification, Selected Edges, Boundary $\partial K = C$, and (C2)--(C3) -/

/-- The three primal edges incident to `fanTriangleNode hn σ i` are the two consecutive spoke edges
`spokeEdge hn σ i` and `spokeEdge hn σ (i + 1)` together with `rimEdge hn σ i`. -/
theorem incidentEdges_fanTriangleNode (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V)
    (i : Fin (Fintype.card V - 2)) :
    incidentEdges (fanTriangleNode hn σ i) =
      {spokeEdge hn σ ⟨i.1, by omega⟩,
       spokeEdge hn σ ⟨i.1 + 1, by omega⟩,
       rimEdge hn σ i} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rw [mem_incidentEdges, isIncident_iff]
    rcases he with rfl | rfl | rfl <;>
      · intro x hx
        simp only [spokeEdge_val, rimEdge_val, fanTriangleNode_val, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp
  · rw [card_incidentEdges]
    have h12 : spokeEdge hn σ ⟨i.1, by omega⟩ ≠ spokeEdge hn σ ⟨i.1 + 1, by omega⟩ :=
      (spokeEdge_injective hn σ).ne (by intro h; simp only [Fin.ext_iff] at h; omega)
    have h13 : spokeEdge hn σ ⟨i.1, by omega⟩ ≠ rimEdge hn σ i := spokeEdge_ne_rimEdge hn σ _ _
    have h23 : spokeEdge hn σ ⟨i.1 + 1, by omega⟩ ≠ rimEdge hn σ i :=
      spokeEdge_ne_rimEdge hn σ _ _
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]

/-- An edge node $e$ is incident to `fanTriangleNode hn σ i` if and only if $e$ is one of its two
spoke edges or its rim edge. -/
theorem isIncident_fanTriangleNode_iff (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V)
    (i : Fin (Fintype.card V - 2)) (e : EdgeNode V) :
    IsIncident (fanTriangleNode hn σ i) e ↔
      e = spokeEdge hn σ ⟨i.1, by omega⟩ ∨
        e = spokeEdge hn σ ⟨i.1 + 1, by omega⟩ ∨
        e = rimEdge hn σ i := by
  rw [← mem_incidentEdges, incidentEdges_fanTriangleNode]
  simp

/-- A spoke edge `spokeEdge hn σ j` is incident to `fanTriangleNode hn σ i` if and only if
$j = i$ or $j = i + 1$. -/
theorem isIncident_fanTriangleNode_spokeEdge_iff (hn : 3 ≤ Fintype.card V)
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V - 2))
    (j : Fin (Fintype.card V - 1)) :
    IsIncident (fanTriangleNode hn σ i) (spokeEdge hn σ j) ↔
      j.1 = i.1 ∨ j.1 = i.1 + 1 := by
  rw [isIncident_fanTriangleNode_iff]
  simp only [(spokeEdge_injective hn σ).eq_iff, Fin.ext_iff, spokeEdge_ne_rimEdge hn σ j i,
    or_false]

/-- A rim edge `rimEdge hn σ i'` is incident to `fanTriangleNode hn σ i` if and only if
$i' = i$. -/
theorem isIncident_fanTriangleNode_rimEdge_iff (hn : 3 ≤ Fintype.card V)
    (σ : Fin (Fintype.card V) ≃ V) (i i' : Fin (Fintype.card V - 2)) :
    IsIncident (fanTriangleNode hn σ i) (rimEdge hn σ i') ↔ i' = i := by
  rw [isIncident_fanTriangleNode_iff]
  simp only [(spokeEdge_ne_rimEdge hn σ _ i').symm, (rimEdge_injective hn σ).eq_iff, false_or]

/-- The selected primal edges of `fanSelection hn σ` are precisely the spoke edges and the rim
edges. -/
theorem fanSelection_selectedEdges (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    (fanSelection hn σ).selectedEdges = spokeEdges hn σ ∪ rimEdges hn σ := by
  ext e
  rw [fanSelection, mem_selectionOfTriangles_selectedEdges, Finset.mem_union, mem_spokeEdges,
    mem_rimEdges]
  constructor
  · rintro ⟨t, ht, hinc⟩
    rcases mem_fanTriangles.mp ht with ⟨i, rfl⟩
    rw [isIncident_fanTriangleNode_iff] at hinc
    rcases hinc with h1 | h2 | h3
    · exact Or.inl ⟨⟨i.1, by omega⟩, h1.symm⟩
    · exact Or.inl ⟨⟨i.1 + 1, by omega⟩, h2.symm⟩
    · exact Or.inr ⟨i, h3.symm⟩
  · rintro (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · by_cases hj : j.1 < Fintype.card V - 2
      · refine ⟨fanTriangleNode hn σ ⟨j.1, hj⟩, mem_fanTriangles.mpr ⟨⟨j.1, hj⟩, rfl⟩, ?_⟩
        rw [isIncident_fanTriangleNode_spokeEdge_iff]; exact Or.inl rfl
      · let i₀ : Fin (Fintype.card V - 2) := ⟨Fintype.card V - 3, by omega⟩
        refine ⟨fanTriangleNode hn σ i₀, mem_fanTriangles.mpr ⟨i₀, rfl⟩, ?_⟩
        rw [isIncident_fanTriangleNode_spokeEdge_iff]; right; dsimp [i₀]; omega
    · refine ⟨fanTriangleNode hn σ i, mem_fanTriangles.mpr ⟨i, rfl⟩, ?_⟩
      rw [isIncident_fanTriangleNode_rimEdge_iff]

/-- The fan selection selects exactly $(|V| - 1) + (|V| - 2) = 2|V| - 3$ primal edges. -/
@[simp]
theorem card_fanSelection_selectedEdges (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    (fanSelection hn σ).selectedEdges.card = 2 * Fintype.card V - 3 := by
  rw [fanSelection_selectedEdges, Finset.card_union_of_disjoint (disjoint_spokeEdges_rimEdges hn σ),
    card_spokeEdges, card_rimEdges]; omega

/-- The fan triangulation selection satisfies constraint (C3): $\sum_t x_t = |V| - 2$ and
$\sum_e y_e = 2|V| - 3$. -/
theorem fanSelection_satisfiesC3 (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    (fanSelection hn σ).SatisfiesC3 := by
  rw [Selection.satisfiesC3_def]
  refine ⟨?_, ?_⟩
  · rw [Selection.sum_x_eq_card_selectedTriangles, fanSelection_selectedTriangles,
      card_fanTriangles]
  · rw [Selection.sum_y_eq_card_selectedEdges, card_fanSelection_selectedEdges]

/-- For any edge $e$, `(fanSelection hn σ).incidentTriangleSum e` equals the number of fan triangle
indices $i \in \mathrm{Fin}\ (|V| - 2)$ such that $e \subset t_i$. -/
theorem fanSelection_incidentTriangleSum_eq_card_filter (hn : 3 ≤ Fintype.card V)
    (σ : Fin (Fintype.card V) ≃ V) (e : EdgeNode V) :
    (fanSelection hn σ).incidentTriangleSum e =
      (Finset.univ.filter (fun i : Fin (Fintype.card V - 2) ↦
        IsIncident (fanTriangleNode hn σ i) e)).card := by
  rw [(fanSelection_satisfiesC1 hn σ).incidentTriangleSum_eq_card, fanSelection_selectedTriangles,
    fanTriangles, Finset.filter_image,
    Finset.card_image_of_injective _ (fanTriangleNode_injective hn σ)]

/-- Every rim edge `rimEdge hn σ i` is incident to a single selected fan triangle, so its incident
triangle sum is $1$. -/
@[simp]
theorem fanSelection_incidentTriangleSum_rimEdge (hn : 3 ≤ Fintype.card V)
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V - 2)) :
    (fanSelection hn σ).incidentTriangleSum (rimEdge hn σ i) = 1 := by
  rw [fanSelection_incidentTriangleSum_eq_card_filter]
  have hfilter :
      Finset.univ.filter (fun i' : Fin (Fintype.card V - 2) ↦
        IsIncident (fanTriangleNode hn σ i') (rimEdge hn σ i)) = {i} := by
    ext i'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isIncident_fanTriangleNode_rimEdge_iff, Finset.mem_singleton, eq_comm]
  rw [hfilter, Finset.card_singleton]

/-- The first spoke edge `spokeEdge hn σ 0` ($\{\sigma(0), \sigma(1)\}$) is incident only to the
first fan triangle `fanTriangleNode hn σ 0`, so its incident triangle sum is $1$. -/
@[simp]
theorem fanSelection_incidentTriangleSum_spokeEdge_zero (hn : 3 ≤ Fintype.card V)
    (σ : Fin (Fintype.card V) ≃ V) :
    (fanSelection hn σ).incidentTriangleSum (spokeEdge hn σ ⟨0, by omega⟩) = 1 := by
  rw [fanSelection_incidentTriangleSum_eq_card_filter]
  have hfilter :
      Finset.univ.filter (fun i : Fin (Fintype.card V - 2) ↦
        IsIncident (fanTriangleNode hn σ i) (spokeEdge hn σ ⟨0, by omega⟩)) = {⟨0, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isIncident_fanTriangleNode_spokeEdge_iff, Finset.mem_singleton, Fin.ext_iff]; omega
  rw [hfilter, Finset.card_singleton]

/-- The last spoke edge `spokeEdge hn σ (|V| - 2)` ($\{\sigma(0), \sigma(|V| - 1)\}$) is incident
only to the last fan triangle `fanTriangleNode hn σ (|V| - 3)`, so its incident triangle sum is
$1$. -/
@[simp]
theorem fanSelection_incidentTriangleSum_spokeEdge_last (hn : 3 ≤ Fintype.card V)
    (σ : Fin (Fintype.card V) ≃ V) :
    (fanSelection hn σ).incidentTriangleSum
      (spokeEdge hn σ ⟨Fintype.card V - 2, by omega⟩) = 1 := by
  rw [fanSelection_incidentTriangleSum_eq_card_filter]
  have hfilter :
      Finset.univ.filter (fun i : Fin (Fintype.card V - 2) ↦
        IsIncident (fanTriangleNode hn σ i)
          (spokeEdge hn σ ⟨Fintype.card V - 2, by omega⟩)) =
        {⟨Fintype.card V - 3, by omega⟩} := by
    ext i; have hi := i.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isIncident_fanTriangleNode_spokeEdge_iff, Finset.mem_singleton, Fin.ext_iff]; omega
  rw [hfilter, Finset.card_singleton]

/-- Every internal spoke edge `spokeEdge hn σ j` with $1 \le j < |V| - 2$ is shared by the two
consecutive fan triangles `fanTriangleNode hn σ (j - 1)` and `fanTriangleNode hn σ j`, so its
incident triangle sum is $2$. -/
theorem fanSelection_incidentTriangleSum_spokeEdge_of_pos_of_lt (hn : 3 ≤ Fintype.card V)
    (σ : Fin (Fintype.card V) ≃ V) (j : Fin (Fintype.card V - 1))
    (hj1 : 1 ≤ j.1) (hj2 : j.1 < Fintype.card V - 2) :
    (fanSelection hn σ).incidentTriangleSum (spokeEdge hn σ j) = 2 := by
  rw [fanSelection_incidentTriangleSum_eq_card_filter]
  let i₁ : Fin (Fintype.card V - 2) := ⟨j.1 - 1, by omega⟩
  let i₂ : Fin (Fintype.card V - 2) := ⟨j.1, hj2⟩
  have hfilter :
      Finset.univ.filter (fun i : Fin (Fintype.card V - 2) ↦
        IsIncident (fanTriangleNode hn σ i) (spokeEdge hn σ j)) = {i₁, i₂} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isIncident_fanTriangleNode_spokeEdge_iff, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, i₁, i₂]; omega
  have hne : i₁ ≠ i₂ := by intro h; simp only [Fin.ext_iff, i₁, i₂] at h; omega
  rw [hfilter, Finset.card_pair hne]

/-- Any unselected primal edge $e \notin S.\mathrm{selectedEdges}$ has incident triangle sum $0$. -/
theorem fanSelection_incidentTriangleSum_of_notMem_selectedEdges (hn : 3 ≤ Fintype.card V)
    (σ : Fin (Fintype.card V) ≃ V) {e : EdgeNode V}
    (he : e ∉ (fanSelection hn σ).selectedEdges) :
    (fanSelection hn σ).incidentTriangleSum e = 0 := by
  rw [fanSelection, mem_selectionOfTriangles_selectedEdges] at he
  rw [fanSelection_incidentTriangleSum_eq_card_filter, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro i _ hinc
  exact he ⟨fanTriangleNode hn σ i, mem_fanTriangles.mpr ⟨i, rfl⟩, hinc⟩

/-- The fan triangulation selection satisfies constraint (C2) (manifold regularity:
$y_e \le \sum_{t \supset e} z_{t,e} \le 2 y_e$). -/
theorem fanSelection_satisfiesC2 (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    (fanSelection hn σ).SatisfiesC2 := by
  rw [Selection.satisfiesC2_def]
  intro e
  by_cases he : e ∈ (fanSelection hn σ).selectedEdges
  · have hy : (fanSelection hn σ).y e = 1 := Selection.mem_selectedEdges.mp he
    rw [fanSelection_selectedEdges, Finset.mem_union, mem_spokeEdges, mem_rimEdges] at he
    rcases he with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · by_cases hj0 : j.1 = 0
      · have hj_eq : j = ⟨0, by omega⟩ := by ext; exact hj0
        rw [hy, hj_eq, fanSelection_incidentTriangleSum_spokeEdge_zero]; omega
      · by_cases hj_lt : j.1 < Fintype.card V - 2
        · rw [hy, fanSelection_incidentTriangleSum_spokeEdge_of_pos_of_lt hn σ j (by omega) hj_lt]
          omega
        · have hj_eq : j = ⟨Fintype.card V - 2, by omega⟩ := by ext; dsimp; have := j.2; omega
          rw [hy, hj_eq, fanSelection_incidentTriangleSum_spokeEdge_last]; omega
    · rw [hy, fanSelection_incidentTriangleSum_rimEdge]; omega
  · have hy : (fanSelection hn σ).y e = 0 := by
      rw [Selection.y_eq_zero_iff]; exact fun h ↦ he (Selection.mem_selectedEdges.mpr h)
    rw [hy, fanSelection_incidentTriangleSum_of_notMem_selectedEdges hn σ he]; omega

/-- Classification of the boundary edges $\partial K$ of `fanSelection hn σ`: an edge has incident
triangle sum $1$ if and only if it is the first spoke edge, the last spoke edge, or one of the
$|V| - 2$ rim edges. -/
theorem mem_fanSelection_boundaryEdges_iff (hn : 3 ≤ Fintype.card V)
    (σ : Fin (Fintype.card V) ≃ V) (e : EdgeNode V) :
    e ∈ (fanSelection hn σ).boundaryEdges ↔
      e = spokeEdge hn σ ⟨0, by omega⟩ ∨
        e = spokeEdge hn σ ⟨Fintype.card V - 2, by omega⟩ ∨
        ∃ i : Fin (Fintype.card V - 2), rimEdge hn σ i = e := by
  rw [Selection.mem_boundaryEdges]
  constructor
  · intro hsum
    have he : e ∈ (fanSelection hn σ).selectedEdges := by
      by_contra hnot
      have h0 := fanSelection_incidentTriangleSum_of_notMem_selectedEdges hn σ hnot
      omega
    rw [fanSelection_selectedEdges, Finset.mem_union, mem_spokeEdges, mem_rimEdges] at he
    rcases he with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · by_cases hj0 : j.1 = 0
      · left; exact congrArg (spokeEdge hn σ) (by ext; exact hj0)
      · by_cases hj_lt : j.1 < Fintype.card V - 2
        · have h2 :=
            fanSelection_incidentTriangleSum_spokeEdge_of_pos_of_lt hn σ j (by omega) hj_lt
          omega
        · right; left; exact congrArg (spokeEdge hn σ) (by ext; dsimp; have := j.2; omega)
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
  · rintro (h | h | ⟨i, rfl⟩)
    · rw [h]; exact fanSelection_incidentTriangleSum_spokeEdge_zero hn σ
    · rw [h]; exact fanSelection_incidentTriangleSum_spokeEdge_last hn σ
    · exact fanSelection_incidentTriangleSum_rimEdge hn σ i

/-- The boundary $\partial K$ of the fan triangulation selection equals the Hamiltonian cycle
$C = \mathrm{cycleEdgesOfInj}\ hn\ \sigma\ \sigma.\mathrm{injective}$. -/
theorem fanSelection_boundaryEdges (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    (fanSelection hn σ).boundaryEdges = cycleEdgesOfInj hn σ σ.injective := by
  ext e
  rw [mem_fanSelection_boundaryEdges_iff, cycleEdgesOfInj_def, Finset.mem_image]
  constructor
  · rintro (h | h | ⟨i, rfl⟩)
    · rw [h]
      refine ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
      have hstep : cycleStep hn ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
        ext; simp only [cycleStep_val, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      ext x; simp [hstep]
    · rw [h]
      refine ⟨⟨Fintype.card V - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      have hstep : cycleStep hn ⟨Fintype.card V - 1, by omega⟩ = ⟨0, by omega⟩ := by
        ext; simp only [cycleStep_val]
        have hadd : Fintype.card V - 1 + 1 = Fintype.card V := by omega
        rw [hadd, Nat.mod_self]
      have hidx :
          (⟨Fintype.card V - 2 + 1, by omega⟩ : Fin (Fintype.card V)) =
            ⟨Fintype.card V - 1, by omega⟩ := by ext; dsimp; omega
      ext x
      simp only [mkEdgeNode_val, spokeEdge_val, hstep, hidx, Finset.mem_insert,
        Finset.mem_singleton, or_comm]
    · refine ⟨⟨i.1 + 1, by omega⟩, Finset.mem_univ _, ?_⟩
      have hstep : cycleStep hn ⟨i.1 + 1, by omega⟩ = ⟨i.1 + 2, by omega⟩ := by
        ext; simp only [cycleStep_val]; exact Nat.mod_eq_of_lt (by omega)
      ext x; simp [hstep]
  · rintro ⟨k, _, rfl⟩
    by_cases hk0 : k.1 = 0
    · left
      have hk : k = ⟨0, by omega⟩ := by ext; exact hk0
      have hstep :
          cycleStep hn k =
            ⟨(⟨0, by omega⟩ : Fin (Fintype.card V - 1)).1 + 1, by omega⟩ := by
        ext; simp only [cycleStep_val, hk0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      apply Subtype.ext
      rw [mkEdgeNode_val, spokeEdge_val, ← hstep, ← hk]
    · by_cases hk_lt : k.1 < Fintype.card V - 1
      · right; right
        refine ⟨⟨k.1 - 1, by omega⟩, ?_⟩
        have hk1 : (⟨k.1 - 1 + 1, by omega⟩ : Fin (Fintype.card V)) = k := by ext; dsimp; omega
        have hk2 : (⟨k.1 - 1 + 2, by omega⟩ : Fin (Fintype.card V)) = cycleStep hn k := by
          ext; simp only [cycleStep_val]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        ext x; rw [rimEdge_val, mkEdgeNode_val, hk1, hk2]
      · right; left
        have hstep : cycleStep hn k = ⟨0, by omega⟩ := by
          ext; simp only [cycleStep_val]
          have hadd : k.1 + 1 = Fintype.card V := by have := k.2; omega
          rw [hadd, Nat.mod_self]
        have hidx :
            (⟨(⟨Fintype.card V - 2, by omega⟩ : Fin (Fintype.card V - 1)).1 + 1, by omega⟩ :
              Fin (Fintype.card V)) = k := by ext; dsimp; have := k.2; omega
        apply Subtype.ext
        rw [mkEdgeNode_val, spokeEdge_val, ← hstep, hidx, Finset.pair_comm]

/-! ### 3. Constraint (C4): Global Tree Property of the Fan Selection -/

variable (V) in
/-- Index carrier for the active nodes of `fanSelection hn σ`: `Fin (|V| - 2)` for the fan
triangles, `Fin (|V| - 1)` for the spoke edges, and `Fin (|V| - 2)` for the rim edges. -/
abbrev FanActiveIdx :=
  Fin (Fintype.card V - 2) ⊕ (Fin (Fintype.card V - 1) ⊕ Fin (Fintype.card V - 2))

/-- Canonical parameterization of the active nodes of `fanSelection hn σ` by `FanActiveIdx V`. -/
def fanActiveNodeMap (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    FanActiveIdx V → (fanSelection hn σ).ActiveNode
  | Sum.inl i =>
    ⟨Sum.inl (fanTriangleNode hn σ i),
      ((fanSelection hn σ).isActiveNode_inl _).mpr (Selection.mem_selectedTriangles.mp
        (by rw [fanSelection_selectedTriangles]; exact mem_fanTriangles.mpr ⟨i, rfl⟩))⟩
  | Sum.inr (Sum.inl j) =>
    ⟨Sum.inr (spokeEdge hn σ j),
      ((fanSelection hn σ).isActiveNode_inr _).mpr (Selection.mem_selectedEdges.mp (by
        rw [fanSelection_selectedEdges, Finset.mem_union]
        exact Or.inl (mem_spokeEdges.mpr ⟨j, rfl⟩)))⟩
  | Sum.inr (Sum.inr i) =>
    ⟨Sum.inr (rimEdge hn σ i),
      ((fanSelection hn σ).isActiveNode_inr _).mpr (Selection.mem_selectedEdges.mp (by
        rw [fanSelection_selectedEdges, Finset.mem_union]
        exact Or.inr (mem_rimEdges.mpr ⟨i, rfl⟩)))⟩

/-- The parameterization `fanActiveNodeMap hn σ` is bijective. -/
theorem fanActiveNodeMap_bijective (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    Function.Bijective (fanActiveNodeMap hn σ) := by
  refine ⟨?_, ?_⟩
  · rintro (i₁ | (j₁ | i₁)) (i₂ | (j₂ | i₂)) h
    · have h' : fanTriangleNode hn σ i₁ = fanTriangleNode hn σ i₂ := by
        injection Subtype.ext_iff.mp h
      exact congrArg Sum.inl (fanTriangleNode_injective hn σ h')
    · cases Subtype.ext_iff.mp h
    · cases Subtype.ext_iff.mp h
    · cases Subtype.ext_iff.mp h
    · have h' : spokeEdge hn σ j₁ = spokeEdge hn σ j₂ := by injection Subtype.ext_iff.mp h
      exact congrArg (Sum.inr ∘ Sum.inl) (spokeEdge_injective hn σ h')
    · have h' : spokeEdge hn σ j₁ = rimEdge hn σ i₂ := by injection Subtype.ext_iff.mp h
      exact False.elim (spokeEdge_ne_rimEdge hn σ j₁ i₂ h')
    · cases Subtype.ext_iff.mp h
    · have h' : rimEdge hn σ i₁ = spokeEdge hn σ j₂ := by injection Subtype.ext_iff.mp h
      exact False.elim (spokeEdge_ne_rimEdge hn σ j₂ i₁ h'.symm)
    · have h' : rimEdge hn σ i₁ = rimEdge hn σ i₂ := by injection Subtype.ext_iff.mp h
      exact congrArg (Sum.inr ∘ Sum.inr) (rimEdge_injective hn σ h')
  · rintro ⟨t | e, hact⟩
    · have ht : t ∈ fanTriangles hn σ := by
        rw [← fanSelection_selectedTriangles, Selection.mem_selectedTriangles]
        exact ((fanSelection hn σ).isActiveNode_inl t).mp hact
      rcases mem_fanTriangles.mp ht with ⟨i, rfl⟩
      exact ⟨Sum.inl i, rfl⟩
    · have he : e ∈ spokeEdges hn σ ∪ rimEdges hn σ := by
        rw [← fanSelection_selectedEdges, Selection.mem_selectedEdges]
        exact ((fanSelection hn σ).isActiveNode_inr e).mp hact
      rw [Finset.mem_union] at he
      rcases he with hs | hr
      · rcases mem_spokeEdges.mp hs with ⟨j, rfl⟩; exact ⟨Sum.inr (Sum.inl j), rfl⟩
      · rcases mem_rimEdges.mp hr with ⟨i, rfl⟩; exact ⟨Sum.inr (Sum.inr i), rfl⟩

/-- Equivalence between `FanActiveIdx V` and `(fanSelection hn σ).ActiveNode`. -/
noncomputable def fanActiveNodeEquiv (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    FanActiveIdx V ≃ (fanSelection hn σ).ActiveNode :=
  Equiv.ofBijective (fanActiveNodeMap hn σ) (fanActiveNodeMap_bijective hn σ)

@[simp]
theorem fanActiveNodeEquiv_apply (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V)
    (x : FanActiveIdx V) :
    fanActiveNodeEquiv hn σ x = fanActiveNodeMap hn σ x := by
  rfl

/-- Height function on `FanActiveIdx V` witnessing acyclicity of `(fanSelection hn σ).activeGraph`:
fan triangle $i$ has height $2i + 1$, spoke edge $j$ has height $2j$, and rim edge $i$ has height
$2i + 2$. -/
def fanActiveIdxHeight : FanActiveIdx V → ℕ
  | Sum.inl i => 2 * i.1 + 1
  | Sum.inr (Sum.inl j) => 2 * j.1
  | Sum.inr (Sum.inr i) => 2 * i.1 + 2

/-- Two active nodes `(Sum.inl t)` and `(Sum.inr e)` of `(fanSelection hn σ).activeGraph` are
adjacent if and only if $e \subset t$. -/
theorem fanSelection_activeGraph_adj_inl_inr_iff (hn : 3 ≤ Fintype.card V)
    (σ : Fin (Fintype.card V) ≃ V) {t : TriangleNode V} {e : EdgeNode V}
    (ht : (fanSelection hn σ).IsActiveNode (Sum.inl t))
    (he : (fanSelection hn σ).IsActiveNode (Sum.inr e)) :
    (fanSelection hn σ).activeGraph.Adj ⟨Sum.inl t, ht⟩ ⟨Sum.inr e, he⟩ ↔ IsIncident t e := by
  rw [Selection.activeGraph_adj_inl_inr_iff, (fanSelection_satisfiesC1 hn σ).z_eq_one_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨((fanSelection hn σ).isActiveNode_inl t).mp ht, h⟩⟩

/-- Adjacency in `(fanSelection hn σ).activeGraph` between active fan triangle $i$ and active spoke
edge $j$. -/
theorem fanActiveNodeMap_adj_inl_spoke_iff (hn : 3 ≤ Fintype.card V)
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V - 2))
    (j : Fin (Fintype.card V - 1)) :
    (fanSelection hn σ).activeGraph.Adj
      (fanActiveNodeMap hn σ (Sum.inl i)) (fanActiveNodeMap hn σ (Sum.inr (Sum.inl j))) ↔
      j.1 = i.1 ∨ j.1 = i.1 + 1 :=
  (fanSelection_activeGraph_adj_inl_inr_iff hn σ _ _).trans
    (isIncident_fanTriangleNode_spokeEdge_iff hn σ i j)

/-- Adjacency in `(fanSelection hn σ).activeGraph` between active fan triangle $i$ and active rim
edge $i'$. -/
theorem fanActiveNodeMap_adj_inl_rim_iff (hn : 3 ≤ Fintype.card V)
    (σ : Fin (Fintype.card V) ≃ V) (i i' : Fin (Fintype.card V - 2)) :
    (fanSelection hn σ).activeGraph.Adj
      (fanActiveNodeMap hn σ (Sum.inl i)) (fanActiveNodeMap hn σ (Sum.inr (Sum.inr i'))) ↔
      i' = i :=
  (fanSelection_activeGraph_adj_inl_inr_iff hn σ _ _).trans
    (isIncident_fanTriangleNode_rimEdge_iff hn σ i i')

/-- Every active node of `(fanSelection hn σ).activeGraph` has at most one neighbor of height at
most its own under `fanActiveIdxHeight`. -/
theorem fanActiveNodeMap_eq_of_adj_of_height_le (hn : 3 ≤ Fintype.card V)
    (σ : Fin (Fintype.card V) ≃ V) {v₀ u₀ w₀ : FanActiveIdx V}
    (hvu : (fanSelection hn σ).activeGraph.Adj
      (fanActiveNodeMap hn σ v₀) (fanActiveNodeMap hn σ u₀))
    (hvw : (fanSelection hn σ).activeGraph.Adj
      (fanActiveNodeMap hn σ v₀) (fanActiveNodeMap hn σ w₀))
    (hfu : fanActiveIdxHeight u₀ ≤ fanActiveIdxHeight v₀)
    (hfw : fanActiveIdxHeight w₀ ≤ fanActiveIdxHeight v₀) :
    u₀ = w₀ := by
  have hlow_tri :
      ∀ (i : Fin (Fintype.card V - 2)) (x : FanActiveIdx V),
        (fanSelection hn σ).activeGraph.Adj
          (fanActiveNodeMap hn σ (Sum.inl i)) (fanActiveNodeMap hn σ x) →
        fanActiveIdxHeight x ≤ fanActiveIdxHeight (Sum.inl i) →
        x = Sum.inr (Sum.inl ⟨i.1, by omega⟩) := by
    intro i x hadj hle
    rcases x with i' | (j | i')
    · exact False.elim (Selection.not_activeGraph_adj_inl_inl _ _ _ hadj)
    · rw [fanActiveNodeMap_adj_inl_spoke_iff] at hadj
      simp only [fanActiveIdxHeight] at hle; congr 2; ext; dsimp; omega
    · rw [fanActiveNodeMap_adj_inl_rim_iff] at hadj
      simp only [fanActiveIdxHeight] at hle; subst hadj; omega
  have hlow_spoke :
      ∀ (j : Fin (Fintype.card V - 1)) (x : FanActiveIdx V),
        (fanSelection hn σ).activeGraph.Adj
          (fanActiveNodeMap hn σ (Sum.inr (Sum.inl j))) (fanActiveNodeMap hn σ x) →
        fanActiveIdxHeight x ≤ fanActiveIdxHeight (Sum.inr (Sum.inl j)) →
        ∃ i : Fin (Fintype.card V - 2), x = Sum.inl i ∧ i.1 + 1 = j.1 := by
    intro j x hadj hle
    rcases x with i | (j' | i')
    · have hadj' := hadj.symm
      rw [fanActiveNodeMap_adj_inl_spoke_iff] at hadj'
      simp only [fanActiveIdxHeight] at hle; exact ⟨i, rfl, by omega⟩
    · exact False.elim (Selection.not_activeGraph_adj_inr_inr _ _ _ hadj)
    · exact False.elim (Selection.not_activeGraph_adj_inr_inr _ _ _ hadj)
  have hlow_rim :
      ∀ (i : Fin (Fintype.card V - 2)) (x : FanActiveIdx V),
        (fanSelection hn σ).activeGraph.Adj
          (fanActiveNodeMap hn σ (Sum.inr (Sum.inr i))) (fanActiveNodeMap hn σ x) →
        x = Sum.inl i := by
    intro i x hadj
    rcases x with i' | (j' | i')
    · have hadj' := hadj.symm
      rw [fanActiveNodeMap_adj_inl_rim_iff] at hadj'
      exact congrArg Sum.inl hadj'.symm
    · exact False.elim (Selection.not_activeGraph_adj_inr_inr _ _ _ hadj)
    · exact False.elim (Selection.not_activeGraph_adj_inr_inr _ _ _ hadj)
  rcases v₀ with i | (j | i)
  · rw [hlow_tri i u₀ hvu hfu, hlow_tri i w₀ hvw hfw]
  · rcases hlow_spoke j u₀ hvu hfu with ⟨i₁, rfl, hi₁⟩
    rcases hlow_spoke j w₀ hvw hfw with ⟨i₂, rfl, hi₂⟩
    congr 1; ext; omega
  · rw [hlow_rim i u₀ hvu, hlow_rim i w₀ hvw]

/-- The active incidence subgraph `(fanSelection hn σ).activeGraph` of the fan triangulation is
acyclic. -/
theorem fanSelection_activeGraph_isAcyclic (hn : 3 ≤ Fintype.card V)
    (σ : Fin (Fintype.card V) ≃ V) :
    (fanSelection hn σ).activeGraph.IsAcyclic := by
  refine SimpleGraph.isAcyclic_of_forall_adj_le_eq
    (fun u ↦ fanActiveIdxHeight ((fanActiveNodeEquiv hn σ).symm u)) ?_
  intro v u w hvu hvw hfu hfw
  obtain ⟨v₀, rfl⟩ := (fanActiveNodeEquiv hn σ).surjective v
  obtain ⟨u₀, rfl⟩ := (fanActiveNodeEquiv hn σ).surjective u
  obtain ⟨w₀, rfl⟩ := (fanActiveNodeEquiv hn σ).surjective w
  simp only [Equiv.symm_apply_apply] at hfu hfw
  simp only [fanActiveNodeEquiv_apply] at hvu hvw ⊢
  rw [fanActiveNodeMap_eq_of_adj_of_height_le hn σ hvu hvw hfu hfw]

/-- The fan triangulation selection satisfies constraint (C4): its active incidence subgraph $B'$ is
a tree. -/
theorem fanSelection_satisfiesC4 (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    (fanSelection hn σ).SatisfiesC4 := by
  rw [Selection.satisfiesC4_def,
    SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
  refine ⟨fanSelection_activeGraph_isAcyclic hn σ, ?_⟩
  rw [← (fanSelection hn σ).activeGraph.coe_edgeFinset, Set.ncard_coe_finset,
    Nat.card_eq_fintype_card, card_edgeFinset_activeGraph_eq (fanSelection_satisfiesC1 hn σ),
    card_activeNode_eq, fanSelection_selectedTriangles, card_fanTriangles,
    card_fanSelection_selectedEdges]
  omega

/-! ### 4. Constraint (C5), Full Admissibility, and Completeness of the cGSTP Reduction -/

/-- For every vertex $\sigma(m)$, the number of selected fan triangles containing $\sigma(m)$ equals
the number of indices $i \in \mathrm{Fin}\ (|V| - 2)$ with $m = 0 \lor m = i + 1 \lor m = i + 2$. -/
theorem card_fanSelection_selectedTrianglesThrough (hn : 3 ≤ Fintype.card V)
    (σ : Fin (Fintype.card V) ≃ V) (m : Fin (Fintype.card V)) :
    ((fanSelection hn σ).selectedTrianglesThrough (σ m)).card =
      (Finset.univ.filter (fun i : Fin (Fintype.card V - 2) ↦
        m.1 = 0 ∨ m.1 = i.1 + 1 ∨ m.1 = i.1 + 2)).card := by
  have hset :
      (fanSelection hn σ).selectedTrianglesThrough (σ m) =
        (fanTriangles hn σ).filter (fun t ↦ σ m ∈ t.1) := by
    ext t
    rw [Selection.mem_selectedTrianglesThrough, Finset.mem_filter,
      ← Selection.mem_selectedTriangles, fanSelection_selectedTriangles]
  rw [hset, fanTriangles, Finset.filter_image,
    Finset.card_image_of_injective _ (fanTriangleNode_injective hn σ)]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, apply_mem_fanTriangleNode_iff]

/-- For every vertex $\sigma(m)$, the number of selected primal edges containing $\sigma(m)$ equals
the sum of the number of spoke edges containing $\sigma(m)$ and the number of rim edges containing
$\sigma(m)$. -/
theorem card_fanSelection_selectedEdgesThrough (hn : 3 ≤ Fintype.card V)
    (σ : Fin (Fintype.card V) ≃ V) (m : Fin (Fintype.card V)) :
    ((fanSelection hn σ).selectedEdgesThrough (σ m)).card =
      (Finset.univ.filter (fun j : Fin (Fintype.card V - 1) ↦
        m.1 = 0 ∨ m.1 = j.1 + 1)).card +
      (Finset.univ.filter (fun i : Fin (Fintype.card V - 2) ↦
        m.1 = i.1 + 1 ∨ m.1 = i.1 + 2)).card := by
  have hset :
      (fanSelection hn σ).selectedEdgesThrough (σ m) =
        (fanSelection hn σ).selectedEdges.filter (fun e ↦ σ m ∈ e.1) := by
    ext e
    rw [Selection.mem_selectedEdgesThrough, Finset.mem_filter, ← Selection.mem_selectedEdges]
  rw [hset, fanSelection_selectedEdges, Finset.filter_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (disjoint_spokeEdges_rimEdges hn σ))]
  congr 1
  · rw [spokeEdges, Finset.filter_image,
      Finset.card_image_of_injective _ (spokeEdge_injective hn σ)]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, apply_mem_spokeEdge_iff]
  · rw [rimEdges, Finset.filter_image,
      Finset.card_image_of_injective _ (rimEdge_injective hn σ)]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, apply_mem_rimEdge_iff]

/-- The fan triangulation selection satisfies constraint (C5): for every city $v \in V$, the local
Euler characteristic is $\chi(H_v) = |Y_v| - |K_v| = 1$. -/
theorem fanSelection_satisfiesC5 (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    (fanSelection hn σ).SatisfiesC5 := by
  rw [Selection.satisfiesC5_def]
  intro v
  obtain ⟨m, rfl⟩ := σ.surjective v
  rw [localEulerChar_eq_sub (fanSelection_satisfiesC1 hn σ),
    card_fanSelection_selectedEdgesThrough, card_fanSelection_selectedTrianglesThrough]
  by_cases hm0 : m.1 = 0
  · have hspoke :
        Finset.univ.filter (fun j : Fin (Fintype.card V - 1) ↦
          m.1 = 0 ∨ m.1 = j.1 + 1) = Finset.univ := by ext j; simp [hm0]
    have hrim :
        Finset.univ.filter (fun i : Fin (Fintype.card V - 2) ↦
          m.1 = i.1 + 1 ∨ m.1 = i.1 + 2) = ∅ := by ext i; simp [hm0]
    have htri :
        Finset.univ.filter (fun i : Fin (Fintype.card V - 2) ↦
          m.1 = 0 ∨ m.1 = i.1 + 1 ∨ m.1 = i.1 + 2) = Finset.univ := by ext i; simp [hm0]
    rw [hspoke, hrim, htri, Finset.card_fin, Finset.card_empty, Finset.card_fin]; omega
  · have hspoke :
        Finset.univ.filter (fun j : Fin (Fintype.card V - 1) ↦
          m.1 = 0 ∨ m.1 = j.1 + 1) = {⟨m.1 - 1, by omega⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    have htri_eq_rim :
        Finset.univ.filter (fun i : Fin (Fintype.card V - 2) ↦
          m.1 = 0 ∨ m.1 = i.1 + 1 ∨ m.1 = i.1 + 2) =
        Finset.univ.filter (fun i : Fin (Fintype.card V - 2) ↦
          m.1 = i.1 + 1 ∨ m.1 = i.1 + 2) := by ext i; simp [hm0]
    rw [hspoke, htri_eq_rim, Finset.card_singleton]; omega

/-- The fan triangulation selection `fanSelection hn σ` is admissible, satisfying constraints
(C1)--(C5). -/
theorem fanSelection_isAdmissible (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    (fanSelection hn σ).IsAdmissible :=
  (Selection.isAdmissible_def _).mpr
    ⟨fanSelection_satisfiesC1 hn σ, fanSelection_satisfiesC2 hn σ, fanSelection_satisfiesC3 hn σ,
     fanSelection_satisfiesC4 hn σ, fanSelection_satisfiesC5 hn σ⟩

/-- The net weight $W(B')$ of the fan triangulation selection equals the negated tour length
$-L(C)$ of the Hamiltonian cycle
$C = \mathrm{cycleEdgesOfInj}\ hn\ \sigma\ \sigma.\mathrm{injective}$. -/
theorem fanSelection_netWeight (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V)
    (L : EdgeNode V → ℝ) :
    (fanSelection hn σ).netWeight L = -tourLength L (cycleEdgesOfInj hn σ σ.injective) := by
  have hneg :=
    neg_netWeight_eq_sum_boundaryEdges_of_isAdmissible L (fanSelection_isAdmissible hn σ)
  rw [fanSelection_boundaryEdges] at hneg
  rw [tourLength_def, ← hneg, neg_neg]

/-- Completeness of the simplicial TSP reduction: every Hamiltonian cycle $C$ on a vertex set $V$
with $|V| \ge 3$ is the boundary $\partial K = S.\mathrm{boundaryEdges}$ of an admissible selection
$S$ satisfying (C1)--(C5) with net weight $W(B') = -L(C)$. -/
theorem exists_isAdmissible_of_isHamiltonianCycle {C : Finset (EdgeNode V)}
    (hn : 3 ≤ Fintype.card V) (hC : IsHamiltonianCycle C) :
    ∃ S : Selection V,
      S.IsAdmissible ∧
        S.boundaryEdges = C ∧
        ∀ L : EdgeNode V → ℝ, S.netWeight L = -tourLength L C := by
  rcases (isHamiltonianCycle_iff_exists_equiv hn C).mp hC with ⟨σ, rfl⟩
  exact ⟨fanSelection hn σ, fanSelection_isAdmissible hn σ, fanSelection_boundaryEdges hn σ,
    fanSelection_netWeight hn σ⟩

end Papers.arxiv_2602_05773
end
