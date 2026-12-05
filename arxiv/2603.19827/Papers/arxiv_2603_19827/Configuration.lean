module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Richter-Gebert, "An almost trivial
   observation about the icosahedron", arXiv:2603.19827, https://arxiv.org/abs/2603.19827.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceRegular.TaylorGraph
public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import PaperLib.LinearAlgebra.Projectivization.Frame
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TauCeti.LinearAlgebra.Projectivization.AffineChart

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The Icosahedral Coplanarity Configuration `D` and Projective Equivalence

Combinatorics of the 12-point icosahedral coplanarity configuration `D` from Jürgen
Richter-Gebert's *An almost trivial observation about the icosahedron* (`arXiv:2603.19827`).

## Main declarations

* `IcoVertex`, `IcoVertex.antipode`, `IcoVertex.trans`: the 12 vertex labels
  `{o0, ..., o5, u0, ..., u5}`, antipodal involution, and vertex permutation Eq. (1).
* `pentagonTuple`, `pentagonTupleLiteral`: the 12 combinatorial pentagons of `D` (with Tuple 9
  corrected to `(u0, u2, o4, o3, u5)` and Tuple 12 oriented for the closed surface) and the
  literal list printed in `Kepler.tex`.
* `toIcoGraphVertex`, `pentagonTuple_edge_adj`, `pentagonTuple_directedEdge_unique`: equivalence
  with `SimpleGraph.icosahedronGraph` and the Section 3 closed-surface edge incidence check.
* `IsCoplanarRealization`, `IsNondegenerate`, `toProj3`, `ProjectivelyEquiv`: realization
  predicates, `PGL(4, ℝ)` equivalence, and the literal-Tuple-9 obstruction
  `not_isNondegenerate_of_literalTuple9`.

## Source correspondence

* `Kepler.tex`, Section 2 (`Kepler.tex:192-265`), Eq. (1)
  (`Kepler.tex:244-259`), Section 3 (`Kepler.tex:270-290`).
-/

public section

open scoped LinearAlgebra.Projectivization MatrixGroups InnerProductSpace

namespace Papers.arxiv_2603_19827

/-! ### 1. Vertex Labels, Antipodes, Permutation, and Pentagon Configuration -/

/-- The 12 vertex indices `{o0, ..., o5, u0, ..., u5}` of the icosahedral configuration. -/
inductive IcoVertex : Type where
  /-- Top pole `o0`. -/
  | o0
  /-- Upper ring vertex `o1`. -/
  | o1
  /-- Upper ring vertex `o2`. -/
  | o2
  /-- Upper ring vertex `o3`. -/
  | o3
  /-- Upper ring vertex `o4`. -/
  | o4
  /-- Upper ring vertex `o5`. -/
  | o5
  /-- Bottom pole `u0`. -/
  | u0
  /-- Lower ring vertex `u1`. -/
  | u1
  /-- Lower ring vertex `u2`. -/
  | u2
  /-- Lower ring vertex `u3`. -/
  | u3
  /-- Lower ring vertex `u4`. -/
  | u4
  /-- Lower ring vertex `u5`. -/
  | u5
  deriving DecidableEq, Repr

namespace IcoVertex

/-- Bijection between `IcoVertex` and `Fin 12`. -/
@[expose]
def toFin12 : IcoVertex ≃ Fin 12 where
  toFun
    | .o0 => 0
    | .o1 => 1
    | .o2 => 2
    | .o3 => 3
    | .o4 => 4
    | .o5 => 5
    | .u0 => 6
    | .u1 => 7
    | .u2 => 8
    | .u3 => 9
    | .u4 => 10
    | .u5 => 11
  invFun i := match i.1 with
    | 0 => .o0
    | 1 => .o1
    | 2 => .o2
    | 3 => .o3
    | 4 => .o4
    | 5 => .o5
    | 6 => .u0
    | 7 => .u1
    | 8 => .u2
    | 9 => .u3
    | 10 => .u4
    | _ => .u5
  left_inv v := by cases v <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Fintype instance on `IcoVertex` via `toFin12`. -/
instance instFintypeIcoVertex : Fintype IcoVertex :=
  Fintype.ofEquiv (Fin 12) toFin12.symm

/-- `IcoVertex` has 12 vertices. -/
@[simp]
theorem card_icoVertex : Fintype.card IcoVertex = 12 := by
  decide

/-- Linear order on `IcoVertex` transported from `Fin 12`. -/
instance instLinearOrderIcoVertex : LinearOrder IcoVertex :=
  LinearOrder.lift' toFin12 toFin12.injective

/-- The upper pentagonal ring `(o1, o2, o3, o4, o5)`. -/
@[expose]
def overRing : Fin 5 → IcoVertex :=
  ![.o1, .o2, .o3, .o4, .o5]

/-- Definitional formula for `IcoVertex.overRing`. -/
theorem overRing_def : overRing = ![.o1, .o2, .o3, .o4, .o5] := rfl

/-- Coordinatewise evaluation of `IcoVertex.overRing`. -/
theorem overRing_apply (k : Fin 5) :
    overRing k = match k with | 0 => .o1 | 1 => .o2 | 2 => .o3 | 3 => .o4 | 4 => .o5 := by
  fin_cases k <;> rfl

/-- The lower pentagonal ring `(u1, u2, u3, u4, u5)`. -/
@[expose]
def underRing : Fin 5 → IcoVertex :=
  ![.u1, .u2, .u3, .u4, .u5]

/-- Definitional formula for `IcoVertex.underRing`. -/
theorem underRing_def : underRing = ![.u1, .u2, .u3, .u4, .u5] := rfl

/-- Coordinatewise evaluation of `IcoVertex.underRing`. -/
theorem underRing_apply (k : Fin 5) :
    underRing k = match k with | 0 => .u1 | 1 => .u2 | 2 => .u3 | 3 => .u4 | 4 => .u5 := by
  fin_cases k <;> rfl

/-- The antipodal involution swapping `o_i` and `u_i`. -/
@[expose]
def antipode : IcoVertex → IcoVertex
  | .o0 => .u0
  | .o1 => .u1
  | .o2 => .u2
  | .o3 => .u3
  | .o4 => .u4
  | .o5 => .u5
  | .u0 => .o0
  | .u1 => .o1
  | .u2 => .o2
  | .u3 => .o3
  | .u4 => .o4
  | .u5 => .o5

/-- Applying `antipode` twice returns the original vertex. -/
@[simp]
theorem antipode_antipode (v : IcoVertex) : v.antipode.antipode = v := by
  cases v <;> rfl

/-- `antipode` maps `overRing k` to `underRing k`. -/
@[simp]
theorem antipode_overRing (k : Fin 5) : (overRing k).antipode = underRing k := by
  fin_cases k <;> rfl

/-- `antipode` maps `underRing k` to `overRing k`. -/
@[simp]
theorem antipode_underRing (k : Fin 5) : (underRing k).antipode = overRing k := by
  fin_cases k <;> rfl

/-- The vertex permutation from Eq. (1) of the paper relating the two realizations. -/
@[expose]
def trans : IcoVertex → IcoVertex
  | .o0 => .o0
  | .o1 => .u1
  | .o2 => .u3
  | .o3 => .u5
  | .o4 => .u2
  | .o5 => .u4
  | .u0 => .u0
  | .u1 => .o1
  | .u2 => .o3
  | .u3 => .o5
  | .u4 => .o2
  | .u5 => .o4

/-- `trans` commutes with the antipodal involution. -/
@[simp]
theorem trans_antipode (v : IcoVertex) : v.antipode.trans = v.trans.antipode := by
  cases v <;> rfl

/-- `trans` has order `4`. -/
@[simp]
theorem trans_iterate_four (v : IcoVertex) : trans^[4] v = v := by
  cases v <;> rfl

/-- `IcoVertex.trans` as a bijection on `IcoVertex`. -/
@[expose]
def transEquiv : IcoVertex ≃ IcoVertex where
  toFun := trans
  invFun := trans^[3]
  left_inv v := by cases v <;> rfl
  right_inv v := by cases v <;> rfl

@[simp]
theorem coe_transEquiv : (transEquiv : IcoVertex → IcoVertex) = trans := rfl

/-- `trans` maps `overRing k` to `underRing (2 * k)`. -/
theorem trans_overRing (k : Fin 5) : trans (overRing k) = underRing (2 * k) := by
  fin_cases k <;> rfl

/-- `trans` maps `underRing k` to `overRing (2 * k)`. -/
theorem trans_underRing (k : Fin 5) : trans (underRing k) = overRing (2 * k) := by
  fin_cases k <;> rfl

end IcoVertex

/-- The 12 combinatorial pentagons `D` (with Tuple 9 corrected to `(u0, u2, o4, o3, u5)` and
Tuple 12 oriented as `(u5, u4, u3, u2, u1)` for the oriented closed surface). -/
@[expose]
def pentagonTuple : Fin 12 → (Fin 5 → IcoVertex)
  | 0 => ![.o1, .o2, .o3, .o4, .o5]
  | 1 => ![.o0, .o5, .u3, .u4, .o2]
  | 2 => ![.o0, .o1, .u4, .u5, .o3]
  | 3 => ![.o0, .o2, .u5, .u1, .o4]
  | 4 => ![.o0, .o3, .u1, .u2, .o5]
  | 5 => ![.o0, .o4, .u2, .u3, .o1]
  | 6 => ![.u0, .u5, .o2, .o1, .u3]
  | 7 => ![.u0, .u1, .o3, .o2, .u4]
  | 8 => ![.u0, .u2, .o4, .o3, .u5]
  | 9 => ![.u0, .u3, .o5, .o4, .u1]
  | 10 => ![.u0, .u4, .o1, .o5, .u2]
  | 11 => ![.u5, .u4, .u3, .u2, .u1]

/-- Definitional evaluation of `pentagonTuple`. -/
theorem pentagonTuple_apply (k : Fin 12) :
    pentagonTuple k = match k with
      | 0 => ![.o1, .o2, .o3, .o4, .o5]
      | 1 => ![.o0, .o5, .u3, .u4, .o2]
      | 2 => ![.o0, .o1, .u4, .u5, .o3]
      | 3 => ![.o0, .o2, .u5, .u1, .o4]
      | 4 => ![.o0, .o3, .u1, .u2, .o5]
      | 5 => ![.o0, .o4, .u2, .u3, .o1]
      | 6 => ![.u0, .u5, .o2, .o1, .u3]
      | 7 => ![.u0, .u1, .o3, .o2, .u4]
      | 8 => ![.u0, .u2, .o4, .o3, .u5]
      | 9 => ![.u0, .u3, .o5, .o4, .u1]
      | 10 => ![.u0, .u4, .o1, .o5, .u2]
      | 11 => ![.u5, .u4, .u3, .u2, .u1] := by
  fin_cases k <;> rfl

/-- The literal 12 pentagons as printed in `Kepler.tex` lines 212-215 (recording the typographic
slips in Tuple 9 and Tuple 12). -/
@[expose]
def pentagonTupleLiteral : Fin 12 → (Fin 5 → IcoVertex)
  | 0 => ![.o1, .o2, .o3, .o4, .o5]
  | 1 => ![.o0, .o5, .u3, .u4, .o2]
  | 2 => ![.o0, .o1, .u4, .u5, .o3]
  | 3 => ![.o0, .o2, .u5, .u1, .o4]
  | 4 => ![.o0, .o3, .u1, .u2, .o5]
  | 5 => ![.o0, .o4, .u2, .u3, .o1]
  | 6 => ![.u0, .u5, .o2, .o1, .u3]
  | 7 => ![.u0, .u1, .o3, .o2, .u4]
  | 8 => ![.u0, .o2, .o4, .o3, .u5]
  | 9 => ![.u0, .u3, .o5, .o4, .u1]
  | 10 => ![.u0, .u4, .o1, .o5, .u2]
  | 11 => ![.u1, .u2, .u3, .u4, .u5]

/-- Definitional evaluation of `pentagonTupleLiteral`. -/
theorem pentagonTupleLiteral_apply (k : Fin 12) :
    pentagonTupleLiteral k = match k with
      | 0 => ![.o1, .o2, .o3, .o4, .o5]
      | 1 => ![.o0, .o5, .u3, .u4, .o2]
      | 2 => ![.o0, .o1, .u4, .u5, .o3]
      | 3 => ![.o0, .o2, .u5, .u1, .o4]
      | 4 => ![.o0, .o3, .u1, .u2, .o5]
      | 5 => ![.o0, .o4, .u2, .u3, .o1]
      | 6 => ![.u0, .u5, .o2, .o1, .u3]
      | 7 => ![.u0, .u1, .o3, .o2, .u4]
      | 8 => ![.u0, .o2, .o4, .o3, .u5]
      | 9 => ![.u0, .u3, .o5, .o4, .u1]
      | 10 => ![.u0, .u4, .o1, .o5, .u2]
      | 11 => ![.u1, .u2, .u3, .u4, .u5] := by
  fin_cases k <;> rfl

/-! ### 2. Connection to `SimpleGraph.icosahedronGraph` and Closed-Surface Incidence -/

/-- Equivalence between `IcoVertex` and the vertices `Fin 12` of
`SimpleGraph.icosahedronGraph`. -/
@[expose]
def toIcoGraphVertex : IcoVertex ≃ Fin 12 where
  toFun
    | .o0 => 10
    | .o1 => 0
    | .o2 => 1
    | .o3 => 2
    | .o4 => 3
    | .o5 => 4
    | .u0 => 11
    | .u1 => 8
    | .u2 => 9
    | .u3 => 5
    | .u4 => 6
    | .u5 => 7
  invFun i := match i.1 with
    | 0 => .o1
    | 1 => .o2
    | 2 => .o3
    | 3 => .o4
    | 4 => .o5
    | 5 => .u3
    | 6 => .u4
    | 7 => .u5
    | 8 => .u1
    | 9 => .u2
    | 10 => .o0
    | _ => .u0
  left_inv v := by cases v <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `toIcoGraphVertex` intertwines `IcoVertex.antipode` with `SimpleGraph.icosahedronAntipode`. -/
@[simp]
theorem toIcoGraphVertex_antipode (v : IcoVertex) :
    toIcoGraphVertex v.antipode = SimpleGraph.icosahedronAntipode (toIcoGraphVertex v) := by
  cases v <;> decide

/-- Each pentagon in `pentagonTuple` has five distinct vertices. -/
theorem pentagonTuple_injective (k : Fin 12) : Function.Injective (pentagonTuple k) := by
  revert k; decide

/-- Each directed edge `(a, b)` of a pentagon in `pentagonTuple` is an edge of
`SimpleGraph.icosahedronGraph`. -/
theorem pentagonTuple_edge_adj (k : Fin 12) (i : Fin 5) :
    SimpleGraph.icosahedronGraph.Adj
      (toIcoGraphVertex (pentagonTuple k i))
      (toIcoGraphVertex (pentagonTuple k (i + 1))) := by
  revert k i; decide

private lemma pentagonTuple_directedEdge_exists (u v : IcoVertex)
    (huv : SimpleGraph.icosahedronGraph.Adj (toIcoGraphVertex u) (toIcoGraphVertex v)) :
    ∃ p : Fin 12 × Fin 5, pentagonTuple p.1 p.2 = u ∧ pentagonTuple p.1 (p.2 + 1) = v := by
  cases u <;> (revert v huv; decide)

private lemma pentagonTuple_directedEdge_inj (p q : Fin 12 × Fin 5)
    (h1 : pentagonTuple p.1 p.2 = pentagonTuple q.1 q.2)
    (h2 : pentagonTuple p.1 (p.2 + 1) = pentagonTuple q.1 (q.2 + 1)) : p = q := by
  rcases p with ⟨kp, ip⟩
  fin_cases kp <;> fin_cases ip <;> (revert q h1 h2; decide)

/-- Every directed edge of `SimpleGraph.icosahedronGraph` occurs in a unique pentagon of
`pentagonTuple` (and hence its opposite edge occurs in a unique other pentagon). -/
theorem pentagonTuple_directedEdge_unique (u v : IcoVertex)
    (huv : SimpleGraph.icosahedronGraph.Adj (toIcoGraphVertex u) (toIcoGraphVertex v)) :
    ∃! p : Fin 12 × Fin 5, pentagonTuple p.1 p.2 = u ∧ pentagonTuple p.1 (p.2 + 1) = v := by
  obtain ⟨p, hp1, hp2⟩ := pentagonTuple_directedEdge_exists u v huv
  refine ⟨p, ⟨hp1, hp2⟩, fun q ⟨hq1, hq2⟩ ↦ ?_⟩
  exact pentagonTuple_directedEdge_inj q p (hq1.trans hp1.symm) (hq2.trans hp2.symm)

/-- Opposite directed edges `(u, v)` and `(v, u)` belong to distinct pentagons of
`pentagonTuple`. -/
theorem pentagonTuple_opposite_edge_ne {p q : Fin 12 × Fin 5}
    (h1 : pentagonTuple p.1 p.2 = pentagonTuple q.1 (q.2 + 1))
    (h2 : pentagonTuple p.1 (p.2 + 1) = pentagonTuple q.1 q.2) : p.1 ≠ q.1 := by
  rcases p with ⟨kp, ip⟩
  fin_cases kp <;> fin_cases ip <;> (revert q h1 h2; decide)

/-- Five pentagons of `pentagonTuple` meet at each vertex of `IcoVertex`. -/
theorem card_pentagonTuple_mem_eq_five (v : IcoVertex) :
    (Finset.univ.filter fun k : Fin 12 ↦ v ∈ Set.range (pentagonTuple k)).card = 5 := by
  revert v; decide

/-- The icosahedron (and great dodecahedron) edge graph has 30 undirected edges. -/
@[simp]
theorem card_icosahedronGraph_edgeFinset :
    SimpleGraph.icosahedronGraph.edgeFinset.card = 30 := by
  decide

/-- The great dodecahedron surface of 12 pentagonal faces (`Fin 12`), 30 edges
(`SimpleGraph.icosahedronGraph.edgeFinset`), and 12 vertices (`IcoVertex`) has Euler
characteristic `F - E + V = -6 = 2 - 2 * 4` (orientable surface of genus 4). -/
theorem greatDodecahedron_eulerCharacteristic :
    (Fintype.card (Fin 12) : ℤ) - SimpleGraph.icosahedronGraph.edgeFinset.card +
      Fintype.card IcoVertex = -6 := by
  simp

/-- Literal Tuple 12 (`Kepler.tex:215`) shares directed edge `(u1, u2)` with Tuple 5, unlike the
consistently oriented `pentagonTuple`. -/
theorem literalTuple12_duplicate_directedEdge :
    pentagonTupleLiteral 4 2 = .u1 ∧ pentagonTupleLiteral 4 3 = .u2 ∧
    pentagonTupleLiteral 11 0 = .u1 ∧ pentagonTupleLiteral 11 1 = .u2 := by
  decide

private def pentagonIndexOfTrans : Fin 12 → Fin 12
  | 0 => 11
  | 1 => 1
  | 2 => 3
  | 3 => 5
  | 4 => 2
  | 5 => 4
  | 6 => 9
  | 7 => 6
  | 8 => 8
  | 9 => 10
  | 10 => 7
  | 11 => 0

private lemma trans_pentagon_mem_iff :
    ∀ (k : Fin 12) (v : IcoVertex),
      (∃ i : Fin 5, IcoVertex.trans (pentagonTuple k i) = v) ↔
        (∃ i : Fin 5, pentagonTuple (pentagonIndexOfTrans k) i = v) := by
  decide

/-- `IcoVertex.trans` preserves the family of 5-element vertex sets of `pentagonTuple`. -/
theorem trans_preserves_pentagonSets (k : Fin 12) :
    ∃ k' : Fin 12,
      Set.range (IcoVertex.trans ∘ pentagonTuple k) = Set.range (pentagonTuple k') := by
  refine ⟨pentagonIndexOfTrans k, ?_⟩
  ext v
  simpa only [Set.mem_range, Function.comp_apply] using trans_pentagon_mem_iff k v

/-! ### 3. Realizations, Non-Degeneracy, and Projective Equivalence -/

/-- A configuration `p : IcoVertex → ℝ³` satisfies the coplanarity list `D` if all 12 pentagons
in `pentagonTuple` are coplanar. -/
def IsCoplanarRealization (p : IcoVertex → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ k : Fin 12, Coplanar ℝ (Set.range (p ∘ pentagonTuple k))

theorem isCoplanarRealization_iff (p : IcoVertex → EuclideanSpace ℝ (Fin 3)) :
    IsCoplanarRealization p ↔ ∀ k : Fin 12, Coplanar ℝ (Set.range (p ∘ pentagonTuple k)) :=
  Iff.rfl

/-- The explicit non-degeneracy assumptions `ND` stated in `Kepler.tex:261-263`:
the planes `A` and `B` spanned by `{o1, ..., o5}` and `{u1, ..., u5}` do not coincide,
`o0` and `u0` lie outside `A` and `B`, and no three points are collinear. -/
structure IsNondegenerate (p : IcoVertex → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The affine planes spanned by the upper and lower pentagonal rings do not coincide. -/
  planes_ne :
    affineSpan ℝ (p '' Set.range IcoVertex.overRing) ≠
      affineSpan ℝ (p '' Set.range IcoVertex.underRing)
  /-- `o0` does not lie in plane `A`. -/
  o0_notMem_over : p .o0 ∉ affineSpan ℝ (p '' Set.range IcoVertex.overRing)
  /-- `o0` does not lie in plane `B`. -/
  o0_notMem_under : p .o0 ∉ affineSpan ℝ (p '' Set.range IcoVertex.underRing)
  /-- `u0` does not lie in plane `A`. -/
  u0_notMem_over : p .u0 ∉ affineSpan ℝ (p '' Set.range IcoVertex.overRing)
  /-- `u0` does not lie in plane `B`. -/
  u0_notMem_under : p .u0 ∉ affineSpan ℝ (p '' Set.range IcoVertex.underRing)
  /-- No three points of the 12-point configuration are collinear. -/
  not_collinear_triple :
    ∀ a b c : IcoVertex, a ≠ b → a ≠ c → b ≠ c →
      ¬ Collinear ℝ ({p a, p b, p c} : Set (EuclideanSpace ℝ (Fin 3)))

/-- In any configuration satisfying literal Tuple 9 `(u0, o2, o4, o3, u5)` and Tuple 1
`(o1, o2, o3, o4, o5)`, the non-degeneracy conditions fail. -/
theorem not_isNondegenerate_of_literalTuple9 (p : IcoVertex → EuclideanSpace ℝ (Fin 3))
    (h0 : Coplanar ℝ (Set.range (p ∘ pentagonTupleLiteral 0)))
    (h8 : Coplanar ℝ (Set.range (p ∘ pentagonTupleLiteral 8))) :
    ¬ IsNondegenerate p := by
  intro hnd
  have h234_A :
      ({p .o2, p .o3, p .o4} : Set _) ⊆ affineSpan ℝ (p '' Set.range IcoVertex.overRing) := by
    intro x hx
    refine subset_affineSpan ℝ _ ?_
    rcases hx with rfl | rfl | rfl
    · exact ⟨.o2, ⟨1, rfl⟩, rfl⟩
    · exact ⟨.o3, ⟨2, rfl⟩, rfl⟩
    · exact ⟨.o4, ⟨3, rfl⟩, rfl⟩
  have hnotcol : ¬ Collinear ℝ ({p .o2, p .o3, p .o4} : Set (EuclideanSpace ℝ (Fin 3))) :=
    hnd.not_collinear_triple .o2 .o3 .o4 (by decide) (by decide) (by decide)
  have hspan_sub_A :
      affineSpan ℝ ({p .o2, p .o3, p .o4} : Set (EuclideanSpace ℝ (Fin 3))) ≤
        affineSpan ℝ (p '' Set.range IcoVertex.overRing) :=
    affineSpan_le.2 h234_A
  have hA_copl : Coplanar ℝ (p '' Set.range IcoVertex.overRing) := by
    refine h0.subset ?_
    rintro x ⟨v, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, by fin_cases k <;> rfl⟩
  have : FiniteDimensional ℝ (affineSpan ℝ (p '' Set.range IcoVertex.overRing)).direction :=
    hA_copl.finiteDimensional_direction_affineSpan
  have : FiniteDimensional ℝ
      (affineSpan ℝ ({p .o2, p .o3, p .o4} : Set (EuclideanSpace ℝ (Fin 3)))).direction :=
    (coplanar_triple ℝ (p .o2) (p .o3) (p .o4)).finiteDimensional_direction_affineSpan
  have hrank_234 :
      Module.finrank ℝ
          (affineSpan ℝ ({p .o2, p .o3, p .o4} : Set (EuclideanSpace ℝ (Fin 3)))).direction =
        2 := by
    have hgt1 : 1 < Module.finrank ℝ (vectorSpan ℝ ({p .o2, p .o3, p .o4} : Set _)) := by
      by_contra hle
      have hcol : Collinear ℝ ({p .o2, p .o3, p .o4} : Set _) := by
        rw [collinear_iff_finrank_le_one]
        omega
      exact hnotcol hcol
    have hle2 : Module.finrank ℝ (vectorSpan ℝ ({p .o2, p .o3, p .o4} : Set _)) ≤ 2 :=
      (coplanar_triple ℝ (p .o2) (p .o3) (p .o4)).finrank_le_two
    rw [direction_affineSpan]
    omega
  have hrank_A :
      Module.finrank ℝ (affineSpan ℝ (p '' Set.range IcoVertex.overRing)).direction ≤ 2 := by
    rw [direction_affineSpan]
    exact hA_copl.finrank_le_two
  have hle_rank := Submodule.finrank_mono (AffineSubspace.direction_le hspan_sub_A)
  have hdir_eq :
      (affineSpan ℝ ({p .o2, p .o3, p .o4} : Set (EuclideanSpace ℝ (Fin 3)))).direction =
        (affineSpan ℝ (p '' Set.range IcoVertex.overRing)).direction := by
    refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hspan_sub_A) ?_
    omega
  have hspan_eq_A :
      affineSpan ℝ ({p .o2, p .o3, p .o4} : Set (EuclideanSpace ℝ (Fin 3))) =
        affineSpan ℝ (p '' Set.range IcoVertex.overRing) :=
    AffineSubspace.ext_of_direction_eq hdir_eq
      ⟨p .o2, subset_affineSpan ℝ _ (by simp), h234_A (by simp)⟩
  have h8_sub : ({p .o2, p .o3, p .o4} : Set _) ⊆ Set.range (p ∘ pentagonTupleLiteral 8) := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
  have hu0_mem : p .u0 ∈ Set.range (p ∘ pentagonTupleLiteral 8) := ⟨0, rfl⟩
  have hu0_span :
      p .u0 ∈ affineSpan ℝ ({p .o2, p .o3, p .o4} : Set (EuclideanSpace ℝ (Fin 3))) := by
    have : FiniteDimensional ℝ (vectorSpan ℝ (Set.range (p ∘ pentagonTupleLiteral 8))) :=
      h8.finiteDimensional_vectorSpan
    have hle :
        affineSpan ℝ ({p .o2, p .o3, p .o4} : Set (EuclideanSpace ℝ (Fin 3))) ≤
          affineSpan ℝ (Set.range (p ∘ pentagonTupleLiteral 8)) :=
      affineSpan_mono ℝ h8_sub
    have hle8 := Submodule.finrank_mono (AffineSubspace.direction_le hle)
    have hrank8 := h8.finrank_le_two
    rw [← direction_affineSpan] at hrank8
    have hdir8 :
        (affineSpan ℝ ({p .o2, p .o3, p .o4} : Set (EuclideanSpace ℝ (Fin 3)))).direction =
          (affineSpan ℝ (Set.range (p ∘ pentagonTupleLiteral 8))).direction := by
      refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) ?_
      omega
    have heq8 :
        affineSpan ℝ ({p .o2, p .o3, p .o4} : Set (EuclideanSpace ℝ (Fin 3))) =
          affineSpan ℝ (Set.range (p ∘ pentagonTupleLiteral 8)) :=
      AffineSubspace.ext_of_direction_eq hdir8
        ⟨p .o2, subset_affineSpan ℝ _ (by simp), subset_affineSpan ℝ _ (h8_sub (by simp))⟩
    rw [heq8]
    exact subset_affineSpan ℝ _ hu0_mem
  rw [hspan_eq_A] at hu0_span
  exact hnd.u0_notMem_over hu0_span

/-- Coplanarity of `pentagonTuple` is unchanged by the cyclic orientation of Tuple 12: it agrees
with `pentagonTupleLiteral` once only Tuple 9's `o2 ↦ u2` slip is repaired. -/
theorem range_pentagonTuple_11_eq_literal :
    Set.range (pentagonTuple 11) = Set.range (pentagonTupleLiteral 11) := by
  ext v
  simp only [Set.mem_range]
  cases v <;> decide

/-- Homogeneous vector `![x 0, x 1, x 2, 1]` of a point `x : EuclideanSpace ℝ (Fin 3)`. -/
def homVec3 (x : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  ![x 0, x 1, x 2, 1]

theorem homVec3_def (x : EuclideanSpace ℝ (Fin 3)) : homVec3 x = ![x 0, x 1, x 2, 1] := by rfl

@[simp]
theorem homVec3_zero (x : EuclideanSpace ℝ (Fin 3)) : homVec3 x 0 = x 0 := by rfl

@[simp]
theorem homVec3_one (x : EuclideanSpace ℝ (Fin 3)) : homVec3 x 1 = x 1 := by rfl

@[simp]
theorem homVec3_two (x : EuclideanSpace ℝ (Fin 3)) : homVec3 x 2 = x 2 := by rfl

@[simp]
theorem homVec3_three (x : EuclideanSpace ℝ (Fin 3)) : homVec3 x 3 = 1 := by rfl

theorem homVec3_ne_zero (x : EuclideanSpace ℝ (Fin 3)) : homVec3 x ≠ 0 := by
  intro h
  have h3 := congrFun h 3
  simp at h3

/-- Embeds `ℝ³` (`EuclideanSpace ℝ (Fin 3)`) into `ℙ ℝ (Fin 4 → ℝ)` via `[x₀, x₁, x₂, 1]`. -/
@[expose]
noncomputable def toProj3 (x : EuclideanSpace ℝ (Fin 3)) : ℙ ℝ (Fin 4 → ℝ) :=
  (Projectivization.affineChart (3 : Fin 4)).symm x.ofLp

theorem toProj3_def (x : EuclideanSpace ℝ (Fin 3)) :
    toProj3 x = (Projectivization.affineChart (3 : Fin 4)).symm x.ofLp := rfl

/-- `toProj3` sends `x` to `Projectivization.mk ℝ (homVec3 x) (homVec3_ne_zero x)`. -/
theorem toProj3_eq_mk (x : EuclideanSpace ℝ (Fin 3)) :
    toProj3 x = Projectivization.mk ℝ (homVec3 x) (homVec3_ne_zero x) := by
  rw [toProj3_def, Projectivization.affineChart_symm_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- `toProj3` is injective. -/
theorem toProj3_injective : Function.Injective toProj3 := by
  intro x y h
  have h' : Projectivization.affineChart (3 : Fin 4) (toProj3 x) =
      Projectivization.affineChart (3 : Fin 4) (toProj3 y) := congrArg _ h
  have hx : x.ofLp ∈ (Projectivization.affineChart (K := ℝ) (3 : Fin 4)).target := by
    rw [Projectivization.affineChart_target]; trivial
  have hy : y.ofLp ∈ (Projectivization.affineChart (K := ℝ) (3 : Fin 4)).target := by
    rw [Projectivization.affineChart_target]; trivial
  simp only [toProj3_def] at h'
  rw [(Projectivization.affineChart (3 : Fin 4)).right_inv hx,
    (Projectivization.affineChart (3 : Fin 4)).right_inv hy] at h'
  ext i
  exact congrFun h' i

/-- Projective equivalence of two 12-point configurations in `ℝ³` under `PGL(4, ℝ)`. -/
def ProjectivelyEquiv (p q : IcoVertex → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ g : PGL(4, ℝ), ∀ v : IcoVertex, g • toProj3 (p v) = toProj3 (q v)

theorem projectivelyEquiv_def (p q : IcoVertex → EuclideanSpace ℝ (Fin 3)) :
    ProjectivelyEquiv p q ↔ ∃ g : PGL(4, ℝ), ∀ v : IcoVertex, g • toProj3 (p v) = toProj3 (q v) :=
  Iff.rfl

theorem projectivelyEquiv_refl (p : IcoVertex → EuclideanSpace ℝ (Fin 3)) :
    ProjectivelyEquiv p p :=
  ⟨1, fun _ ↦ one_smul _ _⟩

theorem projectivelyEquiv_symm {p q : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (h : ProjectivelyEquiv p q) : ProjectivelyEquiv q p := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g⁻¹, fun v ↦ by rw [← hg v, inv_smul_smul]⟩

theorem projectivelyEquiv_trans {p q r : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hpq : ProjectivelyEquiv p q) (hqr : ProjectivelyEquiv q r) : ProjectivelyEquiv p r := by
  obtain ⟨g₁, hg₁⟩ := hpq
  obtain ⟨g₂, hg₂⟩ := hqr
  exact ⟨g₂ * g₁, fun v ↦ by rw [mul_smul, hg₁ v, hg₂ v]⟩

end Papers.arxiv_2603_19827

end
