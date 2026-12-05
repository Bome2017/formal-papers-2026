module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Hibi, Selvi Kara, Dalena Vien,
   "Pseudo-Gorenstein$^{*}$ Graphs", arXiv:2603.08502 (v1), https://arxiv.org/abs/2603.08502v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.ErdosHajnal.KleitmanWinston
public import PaperLib.Combinatorics.SimpleGraph.IndependenceRecurrence
public import PaperLib.RingTheory.GradedAlgebra.HilbertReduction
public import PaperLib.RingTheory.StanleyReisner.Defs
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import PaperLib.RingTheory.StanleyReisner.EdgeRingDim
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Core Definitions for Pseudo-Gorenstein$^{*}$ Graphs (`arXiv:2603.08502v1`)

This module defines the shared graded edge-ring invariants, $h$-polynomial,
$\mathfrak{a}$-invariant,
pseudo-Gorenstein and pseudo-Gorenstein$^{*}$ predicates, and $C$-suspension / full-suspension
graph constructions for Takayuki Hibi, Selvi Kara, and Dalena Vien, *"Pseudo-Gorenstein$^{*}$
Graphs"* (`arXiv:2603.08502v1`).

## Main declarations

- **Graded edge ring and Hilbert series**: `isHomogeneous_edgeIdeal`, `edgeRingGrade`,
  `instGradedAlgebraEdgeRingGrade`, `edgeRingHilbertSeries`, `ringKrullDim_edgeRing_eq_indepNum`.
- **$h$-polynomial, $\mathfrak{a}$-invariant, and pseudo-Gorenstein$^{*}$ predicates**:
  `graphHPoly`, `hPolyDegree`, `hCoeff`, `aInvariant`, `rootMultiplicityNegOne`,
  `IsPseudoGorenstein`, `IsPseudoGorensteinStar`.
- **Vertex-subset suspension and cone**: `vertexSuspension`, `fullSuspension`.
-/

public section

namespace Papers.arxiv_2603_08502

section GradedEdgeRing

attribute [local instance] MvPolynomial.gradedAlgebra

variable {V : Type*}

/-- The edge ideal `G.edgeIdeal K` is homogeneous with respect to the standard $\mathbb{N}$-grading
on `MvPolynomial V K`. -/
theorem isHomogeneous_edgeIdeal (K : Type*) [Field K] (G : SimpleGraph V) :
    (G.edgeIdeal K).IsHomogeneous (MvPolynomial.homogeneousSubmodule V K) := by
  rw [SimpleGraph.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet]
  exact MvPolynomial.isHomogeneous_stanleyReisnerIdeal K G.indepLowerSet

/-- The degree-`n` homogeneous component of the edge ring `G.EdgeRing K`. -/
@[expose] noncomputable def edgeRingGrade (K : Type*) [Field K] (G : SimpleGraph V) :
    ℕ → Submodule K (G.EdgeRing K) :=
  TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule V K) (G.edgeIdeal K)

/-- Definitional unfolding of `edgeRingGrade`. -/
lemma edgeRingGrade_def (K : Type*) [Field K] (G : SimpleGraph V) :
    edgeRingGrade K G =
      TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule V K) (G.edgeIdeal K) :=
  rfl

/-- Membership characterization for `edgeRingGrade K G n`. -/
@[simp, grind =]
lemma mem_edgeRingGrade_iff (K : Type*) [Field K] (G : SimpleGraph V) (n : ℕ)
    (x : G.EdgeRing K) :
    x ∈ edgeRingGrade K G n ↔
      ∃ f : MvPolynomial V K, f.IsHomogeneous n ∧ G.edgeRingMk K f = x := by
  rw [edgeRingGrade_def, TauCeti.GradedAlgebra.mem_quotientPiece_iff]
  simp only [MvPolynomial.mem_homogeneousSubmodule, SimpleGraph.edgeRingMk_def,
    Ideal.Quotient.mkₐ_eq_mk]

/-- The standard $\mathbb{N}$-graded `K`-algebra structure on the edge ring `G.EdgeRing K`. -/
noncomputable instance instGradedAlgebraEdgeRingGrade (K : Type*) [Field K] (G : SimpleGraph V) :
    GradedAlgebra (edgeRingGrade K G) :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece
    (MvPolynomial.homogeneousSubmodule V K) (G.edgeIdeal K) (isHomogeneous_edgeIdeal K G)

/-- The integer-coefficient Hilbert series of the graded edge ring `G.EdgeRing K`. -/
@[expose] noncomputable def edgeRingHilbertSeries (K : Type*) [Field K] (G : SimpleGraph V) :
    PowerSeries ℤ :=
  GradedAlgebra.hilbertSeries K (edgeRingGrade K G)

/-- Definitional unfolding of `edgeRingHilbertSeries`. -/
lemma edgeRingHilbertSeries_def (K : Type*) [Field K] (G : SimpleGraph V) :
    edgeRingHilbertSeries K G = GradedAlgebra.hilbertSeries K (edgeRingGrade K G) := rfl

/-- Over a field `K` and finite vertex type `V`, the Krull dimension of `G.EdgeRing K` equals
`G.indepNum`. -/
theorem ringKrullDim_edgeRing_eq_indepNum (K : Type*) [Field K] [Finite V] (G : SimpleGraph V) :
    ringKrullDim (G.EdgeRing K) = (G.indepNum : WithBot ℕ∞) :=
  SimpleGraph.ringKrullDim_edgeRing K G

end GradedEdgeRing

section InvariantsAndDefs

variable {V : Type*}

/-- The $h$-polynomial
$$h_G(t) = \sum_{i=0}^{\alpha(G)} g_i t^i (1 - t)^{\alpha(G) - i}$$
of a finite simple graph `G`, where $g_i$ counts independent sets of size $i$. -/
@[expose] noncomputable def graphHPoly (G : SimpleGraph V) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (G.indepNum + 1),
    Polynomial.C (G.indepSetCount i : ℤ) * Polynomial.X ^ i *
      (1 - Polynomial.X) ^ (G.indepNum - i)

/-- Definitional unfolding of `graphHPoly`. -/
lemma graphHPoly_def (G : SimpleGraph V) :
    graphHPoly G =
      ∑ i ∈ Finset.range (G.indepNum + 1),
        Polynomial.C (G.indepSetCount i : ℤ) * Polynomial.X ^ i *
          (1 - Polynomial.X) ^ (G.indepNum - i) := rfl

/-- The degree $\deg h_G(t)$ of the $h$-polynomial of `G`. -/
@[expose] noncomputable def hPolyDegree (G : SimpleGraph V) : ℕ :=
  (graphHPoly G).natDegree

/-- Definitional unfolding of `hPolyDegree`. -/
lemma hPolyDegree_def (G : SimpleGraph V) :
    hPolyDegree G = (graphHPoly G).natDegree := rfl

/-- The $i$-th coefficient $h_i(G)$ of the $h$-polynomial of `G`. -/
@[expose] noncomputable def hCoeff (G : SimpleGraph V) (i : ℕ) : ℤ :=
  (graphHPoly G).coeff i

/-- Definitional unfolding of `hCoeff`. -/
lemma hCoeff_def (G : SimpleGraph V) (i : ℕ) :
    hCoeff G i = (graphHPoly G).coeff i := rfl

/-- The $\mathfrak{a}$-invariant $\mathfrak{a}(G) = \deg h_G(t) - \alpha(G)$ of `G`. -/
@[expose] noncomputable def aInvariant (G : SimpleGraph V) : ℤ :=
  (hPolyDegree G : ℤ) - (G.indepNum : ℤ)

/-- Definitional unfolding of `aInvariant`. -/
lemma aInvariant_def (G : SimpleGraph V) :
    aInvariant G = (hPolyDegree G : ℤ) - (G.indepNum : ℤ) := rfl

/-- The multiplicity $M(G) = \mathrm{ord}_{x=-1} P_G(x)$ of `-1` as a root of the independence
polynomial of `G`. -/
@[expose] noncomputable def rootMultiplicityNegOne [Fintype V] (G : SimpleGraph V) : ℕ :=
  G.independencePolynomial.rootMultiplicity (-1)

/-- Definitional unfolding of `rootMultiplicityNegOne`. -/
lemma rootMultiplicityNegOne_def [Fintype V] (G : SimpleGraph V) :
    rootMultiplicityNegOne G = G.independencePolynomial.rootMultiplicity (-1) := rfl

/-- A finite simple graph `G` is **pseudo-Gorenstein** if the leading coefficient of its
$h$-polynomial equals `1`. -/
@[expose] def IsPseudoGorenstein (G : SimpleGraph V) : Prop :=
  (graphHPoly G).leadingCoeff = 1

/-- Definitional unfolding of `IsPseudoGorenstein`. -/
lemma isPseudoGorenstein_def (G : SimpleGraph V) :
    IsPseudoGorenstein G = ((graphHPoly G).leadingCoeff = 1) := rfl

/-- Characterization of `IsPseudoGorenstein` via the leading coefficient of `graphHPoly G`. -/
@[simp, grind =]
theorem isPseudoGorenstein_iff (G : SimpleGraph V) :
    IsPseudoGorenstein G ↔ (graphHPoly G).leadingCoeff = 1 := Iff.rfl

/-- A finite simple graph `G` is **pseudo-Gorenstein$^{*}$** if `G` is pseudo-Gorenstein and
$\mathfrak{a}(G) = 0$. -/
@[expose] def IsPseudoGorensteinStar (G : SimpleGraph V) : Prop :=
  IsPseudoGorenstein G ∧ aInvariant G = 0

/-- Definitional unfolding of `IsPseudoGorensteinStar`. -/
lemma isPseudoGorensteinStar_def (G : SimpleGraph V) :
    IsPseudoGorensteinStar G = (IsPseudoGorenstein G ∧ aInvariant G = 0) := rfl

end InvariantsAndDefs

section SuspensionDef

/-- The $C$-suspension $G(C)$ of a simple graph `G` over a vertex subset `C : Set V`, obtained
by adjoining a new vertex `none` adjacent to `some v` if and only if `v ∈ C`. -/
@[expose] def vertexSuspension {V : Type*} (G : SimpleGraph V) (C : Set V) :
    SimpleGraph (Option V) where
  Adj u v := match u, v with
    | none, none => False
    | none, some v => v ∈ C
    | some u, none => u ∈ C
    | some u, some v => G.Adj u v
  symm := ⟨by
    intro u v h
    rcases u with _ | u <;> rcases v with _ | v <;> first | exact h | exact G.adj_symm h⟩
  loopless := ⟨by
    intro u h
    rcases u with _ | u
    · exact h
    · exact G.loopless.irrefl u h⟩

/-- Definitional unfolding of `vertexSuspension`. -/
lemma vertexSuspension_def {V : Type*} (G : SimpleGraph V) (C : Set V) :
    vertexSuspension G C =
      { Adj := fun u v ↦ match u, v with
          | none, none => False
          | none, some v => v ∈ C
          | some u, none => u ∈ C
          | some u, some v => G.Adj u v
        symm := (vertexSuspension G C).symm
        loopless := (vertexSuspension G C).loopless } := rfl

/-- Decidability of adjacency in `vertexSuspension G C` when `G.Adj` and membership in `C` are
decidable. -/
instance decidableRel_vertexSuspension {V : Type*} (G : SimpleGraph V) (C : Set V)
    [DecidableRel G.Adj] [DecidablePred (· ∈ C)] :
    DecidableRel (vertexSuspension G C).Adj := by
  intro u v
  rcases u with _ | u <;> rcases v with _ | v
  · exact inferInstanceAs (Decidable False)
  · exact ‹DecidablePred (· ∈ C)› v
  · exact ‹DecidablePred (· ∈ C)› u
  · exact ‹DecidableRel G.Adj› u v

/-- The suspension vertex `none` is never adjacent to itself in `vertexSuspension G C`. -/
@[grind =]
lemma vertexSuspension_adj_none_none {V : Type*} (G : SimpleGraph V) (C : Set V) :
    (vertexSuspension G C).Adj none none ↔ False := Iff.rfl

/-- In `vertexSuspension G C`, `none` is adjacent to `some v` if and only if `v ∈ C`. -/
@[simp, grind =]
lemma vertexSuspension_adj_none_some {V : Type*} (G : SimpleGraph V) (C : Set V) (v : V) :
    (vertexSuspension G C).Adj none (some v) ↔ v ∈ C := Iff.rfl

/-- In `vertexSuspension G C`, `some u` is adjacent to `none` if and only if `u ∈ C`. -/
@[simp, grind =]
lemma vertexSuspension_adj_some_none {V : Type*} (G : SimpleGraph V) (C : Set V) (u : V) :
    (vertexSuspension G C).Adj (some u) none ↔ u ∈ C := Iff.rfl

/-- In `vertexSuspension G C`, `some u` is adjacent to `some v` if and only if `G.Adj u v`. -/
@[simp, grind =]
lemma vertexSuspension_adj_some_some {V : Type*} (G : SimpleGraph V) (C : Set V) (u v : V) :
    (vertexSuspension G C).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl

/-- The full suspension (cone) $\widehat{G} = G(V(G))$ obtained by adjoining a universal
vertex `none` adjacent to every vertex of `G`. -/
@[expose] def fullSuspension {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) :=
  vertexSuspension G Set.univ

/-- Definitional unfolding of `fullSuspension`. -/
lemma fullSuspension_def {V : Type*} (G : SimpleGraph V) :
    fullSuspension G = vertexSuspension G Set.univ := rfl

/-- Decidability of adjacency in `fullSuspension G` when `G.Adj` is decidable. -/
instance decidableRel_fullSuspension {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (fullSuspension G).Adj :=
  inferInstanceAs (DecidableRel (vertexSuspension G Set.univ).Adj)

/-- The cone vertex `none` is never adjacent to itself in `fullSuspension G`. -/
@[grind =]
lemma fullSuspension_adj_none_none {V : Type*} (G : SimpleGraph V) :
    (fullSuspension G).Adj none none ↔ False := Iff.rfl

/-- In `fullSuspension G`, the cone vertex `none` is adjacent to every vertex `some v`. -/
@[simp]
lemma fullSuspension_adj_none_some {V : Type*} (G : SimpleGraph V) (v : V) :
    (fullSuspension G).Adj none (some v) ↔ True := by
  rw [fullSuspension_def, vertexSuspension_adj_none_some]
  exact iff_true_intro (Set.mem_univ v)

/-- In `fullSuspension G`, every vertex `some u` is adjacent to the cone vertex `none`. -/
@[simp]
lemma fullSuspension_adj_some_none {V : Type*} (G : SimpleGraph V) (u : V) :
    (fullSuspension G).Adj (some u) none ↔ True := by
  rw [fullSuspension_def, vertexSuspension_adj_some_none]
  exact iff_true_intro (Set.mem_univ u)

/-- In `fullSuspension G`, `some u` is adjacent to `some v` if and only if `G.Adj u v`. -/
@[simp]
lemma fullSuspension_adj_some_some {V : Type*} (G : SimpleGraph V) (u v : V) :
    (fullSuspension G).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl

end SuspensionDef

end Papers.arxiv_2603_08502
