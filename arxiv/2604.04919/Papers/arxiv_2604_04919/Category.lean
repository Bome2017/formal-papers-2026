module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Curry, Mauricio Montes, "Categorical
   Perspectives on Chemical Reaction Networks", arXiv:2604.04919,
   https://arxiv.org/abs/2604.04919v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Category of Chemical Reaction Networks

This file formalizes the category of chemical reaction networks and its categorical comparisons
with directed graphs and monomolecular reaction networks in Lean with standard Lean axioms.

A chemical reaction network $\Gamma = (V, E, s, t)$ consists of a species set $V$, a reaction
set $E$ with associated pointed hyperedge set $E_* = E \sqcup \{e_*\}$ modeled by `Option E`
pointed at `none`, and input/output maps $s, t : E_* \to \mathbb{R}^V$ vanishing on the
distinguished basepoint $e_*$. Morphisms $(\varphi_0, \varphi_1) : \Gamma \to \Gamma'$ pair an
$\mathbb{R}$-linear map $\varphi_0 : \mathbb{R}^V \to \mathbb{R}^{V'}$ on species spaces with a
pointed map $\varphi_1 : E_* \to E'_*$ intertwining $s$ and $t$. With identity morphisms and
componentwise composition, chemical reaction networks form a pointed category whose zero object is
the empty chemical reaction network $\varnothing$.

We also compare chemical reaction networks with directed graphs (equivalently functors from the
digon category $\mathbf{D}$ to $\mathbf{Set}$): every directed graph yields a monomolecular
chemical reaction network, whereas multimolecular networks such as the five-species, six-reaction
benchmark network do not arise from any directed graph.

## Main declarations

- `Papers.arxiv_2604_04919.CRN`: chemical reaction networks $\Gamma = (V, E, s, t)$ with
  pointed reaction set $E_* = \mathrm{Option}\,E$ and basepoint conditions $s(e_*) = t(e_*) = 0$.
- `Papers.arxiv_2604_04919.CRN.pointedEdges`: the pointed hyperedge set $(E_*, e_*)$ in
  `Pointed`.
- `Papers.arxiv_2604_04919.CRN.stoichMatrix` and `Papers.arxiv_2604_04919.CRN.pointedStoich`:
  the stoichiometry matrix $S_{iA} = t(e_A)(v_i) - s(e_A)(v_i)$ and pointed stoichiometry map
  $t - s$.
- `Papers.arxiv_2604_04919.CRN.IsDegenerate`: degenerate reactions $e \in E_*$ satisfying
  $s(e) = t(e) \in \mathbb{R}_{\ge 0}^V$.
- `Papers.arxiv_2604_04919.emptyCRN`: the empty (trivial) chemical reaction network
  $\varnothing$ with $V = E = \varnothing$.
- `Papers.arxiv_2604_04919.CRN.Hom` and `Papers.arxiv_2604_04919.instLargeCategoryCRN`:
  morphisms of chemical reaction networks and their `LargeCategory` instance.
- `Papers.arxiv_2604_04919.toEmptyCRN`, `Papers.arxiv_2604_04919.fromEmptyCRN`,
  `Papers.arxiv_2604_04919.isZero_emptyCRN`, and
  `Papers.arxiv_2604_04919.instHasZeroObjectCRN`: pointed category structure on `CRN` with zero
  object `emptyCRN`.
- `Papers.arxiv_2604_04919.Digraph`, `Papers.arxiv_2604_04919.Digraph.toDigonFunctor`,
  `Papers.arxiv_2604_04919.Digraph.ofDigonFunctor`, `Papers.arxiv_2604_04919.CRN.ofDigraph`,
  `Papers.arxiv_2604_04919.CRN.ofDigonFunctor`, and
  `Papers.arxiv_2604_04919.CRN.IsMonomolecular`: directed graphs as functors from the digon
  category to `Type u` and their embedding as monomolecular chemical reaction networks.
- `Papers.arxiv_2604_04919.example1CRN`,
  `Papers.arxiv_2604_04919.example1CRN_stoichMatrix_eq`,
  `Papers.arxiv_2604_04919.not_isMonomolecular_example1CRN`, and
  `Papers.arxiv_2604_04919.example1CRN_ne_ofDigraph`: the five-species, six-reaction
  multimolecular chemical reaction network, its explicit $5 \times 6$ stoichiometry matrix, and
  proof that it is not monomolecular and does not arise from any directed graph.

## Source correspondence

- Chapter 2, Definition `defn:CRN`: `CRN`, `CRN.pointedEdges`, `CRN.stoichMatrix`,
  `CRN.pointedStoich`, `CRN.IsDegenerate`, `CRN.isDegenerate_none`,
  `CRN.pointedStoich_eq_zero_of_isDegenerate`.
- Chapter 2, unlabelled example following `defn:CRN`: `emptyCRN`, `instUniqueEmptyCRNEdges`,
  `instUniqueEmptyCRNSpeciesSpace`.
- Chapter 2, Definition `defn:CRN-morphism`: `CRN.Hom`, `CRN.Hom.comm_pointedStoich`,
  `CRN.Hom.comm_stoichMatrix`.
- Chapter 2, Proposition `prop:CRN-pointed-category`: `CRN.Hom.id`, `CRN.Hom.comp`,
  `instLargeCategoryCRN`, `toEmptyCRN`, `fromEmptyCRN`, `uniqueToEmptyCRN`, `uniqueFromEmptyCRN`,
  `isZero_emptyCRN`, `instHasZeroObjectCRN`.
- Chapter 2, Subsection 2.1 and Example `ex:1`: `Digraph`, `Digraph.toDigonFunctor`,
  `Digraph.ofDigonFunctor`, `Digraph.isoToDigonFunctorOfDigonFunctor`, `CRN.ofDigraph`,
  `CRN.ofDigonFunctor`, `CRN.ofQuiver`, `CRN.IsAtMostDirac`, `CRN.IsMonomolecular`,
  `CRN.isMonomolecular_ofDigraph`, `CRN.isMonomolecular_ofDigonFunctor`,
  `CRN.isMonomolecular_ofQuiver`, `example1CRN`, `example1StoichMatrix`,
  `example1CRN_stoichMatrix_eq`, `not_isMonomolecular_example1CRN`,
  `example1CRN_ne_ofDigraph`, `example1CRN_ne_ofDigonFunctor`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04919

open CategoryTheory CategoryTheory.Limits

universe u

/-! ### Chemical reaction networks and stoichiometry -/

/-- A generalized chemical reaction network $\Gamma = (V, E, s, t)$, consisting of a type $V$ of
vertices (chemical species), a type $E$ of non-basepoint reaction hyperedges forming the pointed
set $E_* = E \sqcup \{e_*\}$ modeled by `Option E` with basepoint `none`, and source and target
maps $s, t : E_* \to \mathbb{R}^V$ sending the basepoint `none` to $0$. -/
structure CRN : Type (u + 1) where
  /-- The type of vertices, interpreted as chemical species. -/
  V : Type u
  /-- The type of non-basepoint directed hyperedges, interpreted as chemical reactions. -/
  E : Type u
  /-- The source (input) map $s : E_* \to \mathbb{R}^V$ on $E_* = \mathrm{Option}\,E$. -/
  s : Option E → (V → ℝ)
  /-- The target (output) map $t : E_* \to \mathbb{R}^V$ on $E_* = \mathrm{Option}\,E$. -/
  t : Option E → (V → ℝ)
  /-- The distinguished "do nothing" basepoint edge $e_*$ (`none`) has zero input vector. -/
  s_none : s none = 0
  /-- The distinguished "do nothing" basepoint edge $e_*$ (`none`) has zero output vector. -/
  t_none : t none = 0

attribute [scoped simp, scoped grind =] CRN.s_none CRN.t_none

namespace CRN

/-- Evaluation of the input map $s$ at the basepoint `none` vanishes at every species. -/
@[simp, grind =]
theorem s_none_apply (Γ : CRN.{u}) (v : Γ.V) : Γ.s none v = 0 := by
  rw [Γ.s_none, Pi.zero_apply]

/-- Evaluation of the output map $t$ at the basepoint `none` vanishes at every species. -/
@[simp, grind =]
theorem t_none_apply (Γ : CRN.{u}) (v : Γ.V) : Γ.t none v = 0 := by
  rw [Γ.t_none, Pi.zero_apply]

/-- The pointed set $E_* = E \sqcup \{e_*\}$ of directed reaction hyperedges of a chemical
reaction network $\Gamma$, modeled as `Option Γ.E` with distinguished basepoint `none`. -/
def pointedEdges (Γ : CRN.{u}) : Pointed.{u} :=
  ⟨Option Γ.E, none⟩

/-- Unfolding characterization of `CRN.pointedEdges`. -/
theorem pointedEdges_def (Γ : CRN.{u}) : Γ.pointedEdges = ⟨Option Γ.E, none⟩ :=
  rfl

/-- The underlying type of `Γ.pointedEdges` is `Option Γ.E`. -/
@[simp, grind =]
theorem pointedEdges_X (Γ : CRN.{u}) : Γ.pointedEdges.X = Option Γ.E :=
  rfl

/-- The coercion to sort of `Γ.pointedEdges` is `Option Γ.E`. -/
@[simp, grind =]
theorem coe_pointedEdges (Γ : CRN.{u}) : (Γ.pointedEdges : Type u) = Option Γ.E :=
  rfl

/-- The distinguished basepoint of `Γ.pointedEdges` is `none`. -/
@[simp, grind =]
theorem pointedEdges_point (Γ : CRN.{u}) : Γ.pointedEdges.point = none :=
  rfl

/-- The stoichiometry matrix $S_\Gamma = (S_{iA})$ of a chemical reaction network $\Gamma$, with
entries $S_{iA} = t(e_A)(v_i) - s(e_A)(v_i)$ indexed by species $v_i \in V$ and reactions
$e_A \in E$. -/
def stoichMatrix (Γ : CRN.{u}) : Matrix Γ.V Γ.E ℝ :=
  fun v e ↦ Γ.t (some e) v - Γ.s (some e) v

/-- Unfolding characterization of `CRN.stoichMatrix`. -/
theorem stoichMatrix_def (Γ : CRN.{u}) :
    Γ.stoichMatrix = fun v e ↦ Γ.t (some e) v - Γ.s (some e) v :=
  rfl

/-- Entrywise evaluation of `CRN.stoichMatrix`. -/
@[simp, grind =]
theorem stoichMatrix_apply (Γ : CRN.{u}) (v : Γ.V) (e : Γ.E) :
    Γ.stoichMatrix v e = Γ.t (some e) v - Γ.s (some e) v :=
  rfl

/-- The net stoichiometric change vector $t(e) - s(e) \in \mathbb{R}^V$ associated to an element
$e \in E_*$ of the pointed reaction set. -/
def pointedStoich (Γ : CRN.{u}) (e : Option Γ.E) : Γ.V → ℝ :=
  Γ.t e - Γ.s e

/-- Unfolding characterization of `CRN.pointedStoich`. -/
theorem pointedStoich_def (Γ : CRN.{u}) (e : Option Γ.E) :
    Γ.pointedStoich e = Γ.t e - Γ.s e :=
  rfl

/-- Species-wise evaluation of `CRN.pointedStoich`. -/
@[simp, grind =]
theorem pointedStoich_apply (Γ : CRN.{u}) (e : Option Γ.E) (v : Γ.V) :
    Γ.pointedStoich e v = Γ.t e v - Γ.s e v :=
  rfl

/-- The basepoint reaction `none` has zero net stoichiometry vector. -/
@[simp, grind =]
theorem pointedStoich_none (Γ : CRN.{u}) : Γ.pointedStoich none = 0 := by
  simp [pointedStoich]

/-- On non-basepoint reactions `some a`, `CRN.pointedStoich` agrees with the corresponding column
of `CRN.stoichMatrix`. -/
@[simp, grind =]
theorem pointedStoich_some (Γ : CRN.{u}) (a : Γ.E) (v : Γ.V) :
    Γ.pointedStoich (some a) v = Γ.stoichMatrix v a :=
  rfl

/-- A reaction edge $e \in E_*$ of $\Gamma$ is degenerate if its input and output vectors agree
and lie in the nonnegative orthant $\mathbb{R}_{\ge 0}^V$, i.e. $s(e) = t(e)$ and
$0 \le s(e)(v)$ for all $v \in V$. -/
def IsDegenerate (Γ : CRN.{u}) (e : Option Γ.E) : Prop :=
  Γ.s e = Γ.t e ∧ ∀ v : Γ.V, 0 ≤ Γ.s e v

/-- Unfolding characterization of `CRN.IsDegenerate`. -/
theorem isDegenerate_def (Γ : CRN.{u}) (e : Option Γ.E) :
    Γ.IsDegenerate e = (Γ.s e = Γ.t e ∧ ∀ v : Γ.V, 0 ≤ Γ.s e v) :=
  rfl

/-- Logical equivalence characterizing `CRN.IsDegenerate`. -/
@[simp, grind =]
theorem isDegenerate_iff (Γ : CRN.{u}) (e : Option Γ.E) :
    Γ.IsDegenerate e ↔ Γ.s e = Γ.t e ∧ ∀ v : Γ.V, 0 ≤ Γ.s e v :=
  Iff.rfl

/-- If $e \in E_*$ is degenerate, then $t(e)(v) \ge 0$ for every species $v \in V$. -/
theorem t_nonneg_of_isDegenerate {Γ : CRN.{u}} {e : Option Γ.E} (h : Γ.IsDegenerate e)
    (v : Γ.V) : 0 ≤ Γ.t e v := by
  rw [← h.1]
  exact h.2 v

/-- The distinguished "do nothing" basepoint edge `none` is always degenerate. -/
theorem isDegenerate_none (Γ : CRN.{u}) : Γ.IsDegenerate none :=
  ⟨by simp, fun v ↦ by simp⟩

/-- Every degenerate edge $e \in E_*$ has zero net stoichiometry vector $t(e) - s(e) = 0$. -/
theorem pointedStoich_eq_zero_of_isDegenerate {Γ : CRN.{u}} {e : Option Γ.E}
    (h : Γ.IsDegenerate e) : Γ.pointedStoich e = 0 := by
  rw [pointedStoich, h.1, sub_self]

/-- Every degenerate non-basepoint reaction $e \in E$ contributes a zero column to the
stoichiometry matrix $S_\Gamma$. -/
theorem stoichMatrix_eq_zero_of_isDegenerate {Γ : CRN.{u}} {e : Γ.E}
    (h : Γ.IsDegenerate (some e)) (v : Γ.V) : Γ.stoichMatrix v e = 0 := by
  rw [← pointedStoich_some, pointedStoich_eq_zero_of_isDegenerate h, Pi.zero_apply]

end CRN

/-! ### The trivial (empty) chemical reaction network -/

/-- The trivial (empty) chemical reaction network $\varnothing$, determined by empty species and
reaction types $V = E = \varnothing$ (`PEmpty`) and zero source and target maps. -/
def emptyCRN : CRN.{u} where
  V := PEmpty.{u + 1}
  E := PEmpty.{u + 1}
  s := 0
  t := 0
  s_none := rfl
  t_none := rfl

/-- The vertex type of `emptyCRN` is `PEmpty`. -/
@[simp, grind =]
theorem emptyCRN_V : emptyCRN.{u}.V = PEmpty.{u + 1} :=
  rfl

/-- The reaction type of `emptyCRN` is `PEmpty`. -/
@[simp, grind =]
theorem emptyCRN_E : emptyCRN.{u}.E = PEmpty.{u + 1} :=
  rfl

/-- The source map of `emptyCRN` is identically zero. -/
@[simp, grind =]
theorem emptyCRN_s (e : Option emptyCRN.{u}.E) : emptyCRN.{u}.s e = 0 :=
  rfl

/-- The target map of `emptyCRN` is identically zero. -/
@[simp, grind =]
theorem emptyCRN_t (e : Option emptyCRN.{u}.E) : emptyCRN.{u}.t e = 0 :=
  rfl

/-- In `emptyCRN`, the pointed hyperedge set $E_* = \{e_*\}$ has `none` as its unique element. -/
instance instUniqueEmptyCRNEdges : Unique (Option emptyCRN.{u}.E) where
  default := none
  uniq e := by
    cases e with
    | none => rfl
    | some a => exact PEmpty.elim a

/-- In `emptyCRN`, the species vector space $\mathbb{R}^\varnothing = 0$ has `0` as its unique
element. -/
instance instUniqueEmptyCRNSpeciesSpace : Unique (emptyCRN.{u}.V → ℝ) where
  default := 0
  uniq _ := funext fun v ↦ PEmpty.elim v

/-- Every element of `Option emptyCRN.E` equals `none`. -/
theorem emptyCRN_edge_eq_none (e : Option emptyCRN.{u}.E) : e = none :=
  Unique.eq_default e

/-- Every vector in the species space `emptyCRN.V → ℝ` equals `0`. -/
theorem emptyCRN_speciesVec_eq_zero (x : emptyCRN.{u}.V → ℝ) : x = 0 :=
  Unique.eq_default x

/-- The species space `emptyCRN.V → ℝ` is a subsingleton. -/
theorem subsingleton_emptyCRN_speciesSpace : Subsingleton (emptyCRN.{u}.V → ℝ) :=
  inferInstance

/-! ### Morphisms of chemical reaction networks -/

namespace CRN

/-- A morphism $\varphi = (\varphi_0, \varphi_1) : \Gamma \to \Gamma'$ of chemical reaction
networks consists of an $\mathbb{R}$-linear map $\varphi_0 : \mathbb{R}^V \to \mathbb{R}^{V'}$
and a pointed map $\varphi_1 : E_* \to E'_*$ commuting with both the source and target maps:
$\varphi_0 \circ s = s' \circ \varphi_1$ and $\varphi_0 \circ t = t' \circ \varphi_1$. -/
@[ext]
structure Hom (Γ Γ' : CRN.{u}) : Type u where
  /-- The $\mathbb{R}$-linear map $\varphi_0 : \mathbb{R}^V \to \mathbb{R}^{V'}$ on species vector
  spaces. -/
  φ₀ : (Γ.V → ℝ) →ₗ[ℝ] (Γ'.V → ℝ)
  /-- The pointed map $\varphi_1 : E_* \to E'_*$ on pointed reaction sets. -/
  φ₁ : Γ.pointedEdges ⟶ Γ'.pointedEdges
  /-- Commutativity of $(\varphi_0, \varphi_1)$ with the source maps:
  $\varphi_0(s(e)) = s'(\varphi_1(e))$. -/
  comm_s : ∀ e : Option Γ.E, φ₀ (Γ.s e) = Γ'.s (φ₁.toFun e)
  /-- Commutativity of $(\varphi_0, \varphi_1)$ with the target maps:
  $\varphi_0(t(e)) = t'(\varphi_1(e))$. -/
  comm_t : ∀ e : Option Γ.E, φ₀ (Γ.t e) = Γ'.t (φ₁.toFun e)

end CRN

attribute [scoped simp, scoped grind =] CRN.Hom.comm_s CRN.Hom.comm_t

namespace CRN

namespace Hom

/-- The pointed reaction map $\varphi_1$ of a CRN morphism preserves the basepoint `none`. -/
@[simp, grind =]
theorem φ₁_none {Γ Γ' : CRN.{u}} (φ : Hom Γ Γ') : φ.φ₁.toFun none = none :=
  φ.φ₁.map_point

/-- Every CRN morphism intertwines the pointed stoichiometry maps:
$\varphi_0(t(e) - s(e)) = t'(\varphi_1(e)) - s'(\varphi_1(e))$. -/
@[simp, grind =]
theorem comm_pointedStoich {Γ Γ' : CRN.{u}} (φ : Hom Γ Γ') (e : Option Γ.E) :
    φ.φ₀ (Γ.pointedStoich e) = Γ'.pointedStoich (φ.φ₁.toFun e) :=
  (map_sub φ.φ₀ (Γ.t e) (Γ.s e)).trans (congrArg₂ Sub.sub (φ.comm_t e) (φ.comm_s e))

/-- On a non-basepoint reaction $a \in E$, applying $\varphi_0$ to column $a$ of $S_\Gamma$ yields
the pointed stoichiometry of $\varphi_1(a)$ in $\Gamma'$. -/
theorem comm_stoichMatrix {Γ Γ' : CRN.{u}} (φ : Hom Γ Γ') (a : Γ.E) (v' : Γ'.V) :
    φ.φ₀ (fun v ↦ Γ.stoichMatrix v a) v' = Γ'.pointedStoich (φ.φ₁.toFun (some a)) v' :=
  congrFun (φ.comm_pointedStoich (some a)) v'

/-- The identity morphism $\mathrm{id}_\Gamma : \Gamma \to \Gamma$ of a chemical reaction network
$\Gamma$. -/
def id (Γ : CRN.{u}) : Hom Γ Γ where
  φ₀ := LinearMap.id
  φ₁ := 𝟙 Γ.pointedEdges
  comm_s := by intro _; rfl
  comm_t := by intro _; rfl

/-- Unfolding characterization of `CRN.Hom.id`. -/
theorem id_def (Γ : CRN.{u}) :
    Hom.id Γ = ⟨LinearMap.id, 𝟙 Γ.pointedEdges, fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  rfl

/-- Species-space component of `CRN.Hom.id`. -/
@[simp, grind =]
theorem id_φ₀ (Γ : CRN.{u}) : (Hom.id Γ).φ₀ = LinearMap.id :=
  rfl

/-- Pointed-edge component of `CRN.Hom.id`. -/
@[simp, grind =]
theorem id_φ₁ (Γ : CRN.{u}) : (Hom.id Γ).φ₁ = 𝟙 Γ.pointedEdges :=
  rfl

/-- Composition of CRN morphisms $\varphi : \Gamma \to \Gamma'$ and
$\varphi' : \Gamma' \to \Gamma''$ in diagrammatic order, given by
$(\varphi'_0 \circ \varphi_0, \varphi'_1 \circ \varphi_1)$. -/
def comp {Γ Γ' Γ'' : CRN.{u}} (φ : Hom Γ Γ') (φ' : Hom Γ' Γ'') : Hom Γ Γ'' where
  φ₀ := φ'.φ₀.comp φ.φ₀
  φ₁ := φ.φ₁ ≫ φ'.φ₁
  comm_s := by
    intro e
    have h₁ := congrArg φ'.φ₀ (φ.comm_s e)
    have h₂ := φ'.comm_s (φ.φ₁.toFun e)
    exact h₁.trans h₂
  comm_t := by
    intro e
    have h₁ := congrArg φ'.φ₀ (φ.comm_t e)
    have h₂ := φ'.comm_t (φ.φ₁.toFun e)
    exact h₁.trans h₂

/-- Species-space component of `CRN.Hom.comp`. -/
@[simp, grind =]
theorem comp_φ₀ {Γ Γ' Γ'' : CRN.{u}} (φ : Hom Γ Γ') (φ' : Hom Γ' Γ'') :
    (Hom.comp φ φ').φ₀ = φ'.φ₀.comp φ.φ₀ :=
  rfl

/-- Pointed-edge component of `CRN.Hom.comp`. -/
@[simp, grind =]
theorem comp_φ₁ {Γ Γ' Γ'' : CRN.{u}} (φ : Hom Γ Γ') (φ' : Hom Γ' Γ'') :
    (Hom.comp φ φ').φ₁ = φ.φ₁ ≫ φ'.φ₁ :=
  rfl

end Hom

end CRN

/-! ### Pointed category structure on `CRN` -/

/-- Chemical reaction networks and their morphisms form a large category `CRN`. -/
instance instLargeCategoryCRN : LargeCategory CRN.{u} where
  Hom := CRN.Hom
  id := CRN.Hom.id
  comp φ φ' := CRN.Hom.comp φ φ'
  id_comp φ := by
    apply CRN.Hom.ext
    · exact LinearMap.comp_id φ.φ₀
    · exact Category.id_comp φ.φ₁
  comp_id φ := by
    apply CRN.Hom.ext
    · exact LinearMap.id_comp φ.φ₀
    · exact Category.comp_id φ.φ₁
  assoc φ φ' φ'' := by
    apply CRN.Hom.ext
    · exact LinearMap.comp_assoc φ.φ₀ φ'.φ₀ φ''.φ₀
    · exact Category.assoc φ.φ₁ φ'.φ₁ φ''.φ₁

/-- Extensionality of categorical morphisms in `CRN`. -/
@[ext]
theorem crnHom_ext {Γ Γ' : CRN.{u}} {f g : Γ ⟶ Γ'} (h₀ : f.φ₀ = g.φ₀) (h₁ : f.φ₁ = g.φ₁) :
    f = g :=
  CRN.Hom.ext h₀ h₁

/-- The species linear map of the categorical identity morphism `𝟙 Γ` is `LinearMap.id`. -/
@[simp, grind =]
theorem id_φ₀ (Γ : CRN.{u}) : (𝟙 Γ : Γ ⟶ Γ).φ₀ = LinearMap.id :=
  rfl

/-- The pointed reaction map of the categorical identity morphism `𝟙 Γ` is `𝟙 Γ.pointedEdges`. -/
@[simp, grind =]
theorem id_φ₁ (Γ : CRN.{u}) : (𝟙 Γ : Γ ⟶ Γ).φ₁ = 𝟙 Γ.pointedEdges :=
  rfl

/-- The species linear map of a categorical composite `f ≫ g` in `CRN` is `g.φ₀.comp f.φ₀`. -/
@[simp, grind =]
theorem comp_φ₀ {Γ Γ' Γ'' : CRN.{u}} (f : Γ ⟶ Γ') (g : Γ' ⟶ Γ'') :
    (f ≫ g).φ₀ = g.φ₀.comp f.φ₀ :=
  rfl

/-- The pointed reaction map of a categorical composite `f ≫ g` in `CRN` is `f.φ₁ ≫ g.φ₁`. -/
@[simp, grind =]
theorem comp_φ₁ {Γ Γ' Γ'' : CRN.{u}} (f : Γ ⟶ Γ') (g : Γ' ⟶ Γ'') :
    (f ≫ g).φ₁ = f.φ₁ ≫ g.φ₁ :=
  rfl

/-- Evaluation of the pointed reaction map of `f ≫ g` on an element $e \in E_*$. -/
@[grind =]
theorem comp_φ₁_toFun {Γ Γ' Γ'' : CRN.{u}} (f : Γ ⟶ Γ') (g : Γ' ⟶ Γ'') (e : Option Γ.E) :
    (f ≫ g).φ₁.toFun e = g.φ₁.toFun (f.φ₁.toFun e) :=
  rfl

/-- The canonical morphism $\Gamma \to \varnothing$ from any chemical reaction network $\Gamma$ to
the empty chemical reaction network `emptyCRN`, sending all species vectors to $0$ and all edges
to the basepoint `none`. -/
def toEmptyCRN (Γ : CRN.{u}) : Γ ⟶ emptyCRN.{u} where
  φ₀ := 0
  φ₁ := ⟨fun _ ↦ none, rfl⟩
  comm_s := by intro _; rfl
  comm_t := by intro _; rfl

/-- Species-space component of `toEmptyCRN`. -/
@[simp, grind =]
theorem toEmptyCRN_φ₀ (Γ : CRN.{u}) : (toEmptyCRN Γ).φ₀ = 0 :=
  rfl

/-- Evaluation of the pointed-edge component of `toEmptyCRN`. -/
@[simp, grind =]
theorem toEmptyCRN_φ₁_toFun (Γ : CRN.{u}) (e : Option Γ.E) :
    (toEmptyCRN Γ).φ₁.toFun e = none :=
  rfl

/-- The canonical morphism $\varnothing \to \Gamma$ from the empty chemical reaction network
`emptyCRN` to any chemical reaction network $\Gamma$, given by the zero linear map and the unique
basepoint-preserving map $\{e_*\} \to E_*$. -/
def fromEmptyCRN (Γ : CRN.{u}) : emptyCRN.{u} ⟶ Γ where
  φ₀ := 0
  φ₁ := ⟨fun _ ↦ none, rfl⟩
  comm_s := by intro _; exact Γ.s_none.symm
  comm_t := by intro _; exact Γ.t_none.symm

/-- Species-space component of `fromEmptyCRN`. -/
@[simp, grind =]
theorem fromEmptyCRN_φ₀ (Γ : CRN.{u}) : (fromEmptyCRN Γ).φ₀ = 0 :=
  rfl

/-- Evaluation of the pointed-edge component of `fromEmptyCRN`. -/
@[simp, grind =]
theorem fromEmptyCRN_φ₁_toFun (Γ : CRN.{u}) (e : Option emptyCRN.{u}.E) :
    (fromEmptyCRN Γ).φ₁.toFun e = none :=
  rfl

/-- Every chemical reaction network $\Gamma$ admits a unique morphism to `emptyCRN`. -/
@[instance_reducible]
def uniqueToEmptyCRN (Γ : CRN.{u}) : Unique (Γ ⟶ emptyCRN.{u}) where
  default := toEmptyCRN Γ
  uniq f := by
    apply CRN.Hom.ext
    · ext x v
      exact PEmpty.elim v
    · apply Pointed.Hom.ext
      funext e
      exact emptyCRN_edge_eq_none (f.φ₁.toFun e)

/-- Every chemical reaction network $\Gamma$ admits a unique morphism from `emptyCRN`. -/
@[instance_reducible]
def uniqueFromEmptyCRN (Γ : CRN.{u}) : Unique (emptyCRN.{u} ⟶ Γ) where
  default := fromEmptyCRN Γ
  uniq f := by
    apply CRN.Hom.ext
    · ext x v
      rw [emptyCRN_speciesVec_eq_zero x, map_zero, fromEmptyCRN_φ₀, LinearMap.zero_apply]
    · apply Pointed.Hom.ext
      funext e
      have he : e = none := emptyCRN_edge_eq_none e
      subst he
      exact f.φ₁.map_point

/-- Any morphism $\Gamma \to \varnothing$ equals `toEmptyCRN Γ`. -/
theorem eq_toEmptyCRN {Γ : CRN.{u}} (f : Γ ⟶ emptyCRN.{u}) : f = toEmptyCRN Γ :=
  (uniqueToEmptyCRN Γ).uniq f

/-- Any morphism $\varnothing \to \Gamma$ equals `fromEmptyCRN Γ`. -/
theorem eq_fromEmptyCRN {Γ : CRN.{u}} (f : emptyCRN.{u} ⟶ Γ) : f = fromEmptyCRN Γ :=
  (uniqueFromEmptyCRN Γ).uniq f

/-- Existence and uniqueness of morphisms to `emptyCRN`. -/
theorem nonempty_unique_hom_to_emptyCRN (Γ : CRN.{u}) : Nonempty (Unique (Γ ⟶ emptyCRN.{u})) :=
  ⟨uniqueToEmptyCRN Γ⟩

/-- Existence and uniqueness of morphisms from `emptyCRN`. -/
theorem nonempty_unique_hom_from_emptyCRN (Γ : CRN.{u}) : Nonempty (Unique (emptyCRN.{u} ⟶ Γ)) :=
  ⟨uniqueFromEmptyCRN Γ⟩

/-- The trivial chemical reaction network `emptyCRN` is a zero object in `CRN`. -/
theorem isZero_emptyCRN : IsZero emptyCRN.{u} where
  unique_to := nonempty_unique_hom_from_emptyCRN
  unique_from := nonempty_unique_hom_to_emptyCRN

/-- The category `CRN` has a zero object (making `CRN` a pointed category). -/
instance instHasZeroObjectCRN : HasZeroObject CRN.{u} :=
  ⟨⟨emptyCRN.{u}, isZero_emptyCRN⟩⟩

/-! ### Categorical comparisons: directed graphs and monomolecular CRNs -/

/-- A directed graph $G = (V, E, \mathrm{src}, \mathrm{tgt})$ with vertex set $V$, edge set $E$,
and source and target maps $\mathrm{src}, \mathrm{tgt} : E \to V$, corresponding to a functor from
the digon category $\mathbf{D}$ (`WalkingParallelPair`) to $\mathbf{Set}$ (`Type u`). -/
structure Digraph : Type (u + 1) where
  /-- The vertex set $V$ of the directed graph. -/
  V : Type u
  /-- The directed edge set $E$ of the directed graph. -/
  E : Type u
  /-- The source vertex map $\mathrm{src} : E \to V$. -/
  src : E → V
  /-- The target vertex map $\mathrm{tgt} : E \to V$. -/
  tgt : E → V

namespace Digraph

/-- View a directed graph $G = (V, E, \mathrm{src}, \mathrm{tgt})$ as a functor from the digon
category `WalkingParallelPair` to `Type u`, sending `zero` to $E$, `one` to $V$, `left` to
`src`, and `right` to `tgt`. -/
def toDigonFunctor (G : Digraph.{u}) : WalkingParallelPair ⥤ Type u :=
  parallelPair (TypeCat.ofHom G.src) (TypeCat.ofHom G.tgt)

/-- Extract a directed graph from any functor `F : WalkingParallelPair ⥤ Type u` out of the digon
category. -/
def ofDigonFunctor (F : WalkingParallelPair ⥤ Type u) : Digraph.{u} where
  V := F.obj WalkingParallelPair.one
  E := F.obj WalkingParallelPair.zero
  src e := F.map WalkingParallelPairHom.left e
  tgt e := F.map WalkingParallelPairHom.right e

/-- Object value of `Digraph.toDigonFunctor` at `WalkingParallelPair.zero`. -/
@[simp, grind =]
theorem toDigonFunctor_obj_zero (G : Digraph.{u}) :
    G.toDigonFunctor.obj WalkingParallelPair.zero = G.E :=
  rfl

/-- Object value of `Digraph.toDigonFunctor` at `WalkingParallelPair.one`. -/
@[simp, grind =]
theorem toDigonFunctor_obj_one (G : Digraph.{u}) :
    G.toDigonFunctor.obj WalkingParallelPair.one = G.V :=
  rfl

/-- Round-trip identity `ofDigonFunctor (toDigonFunctor G) = G` confirming that directed graphs
are concretely presented functors from the digon category. -/
@[simp, grind =]
theorem ofDigonFunctor_toDigonFunctor (G : Digraph.{u}) :
    ofDigonFunctor (toDigonFunctor G) = G :=
  rfl

/-- Every functor `F : WalkingParallelPair ⥤ Type u` from the digon category is naturally
isomorphic to `toDigonFunctor (ofDigonFunctor F)`. -/
def isoToDigonFunctorOfDigonFunctor (F : WalkingParallelPair ⥤ Type u) :
    F ≅ toDigonFunctor (ofDigonFunctor F) :=
  diagramIsoParallelPair F

/-- Construct a `Digraph` from a small `Quiver.{u, u}` on vertex type $V : \mathrm{Type}\,u$
(where `u ⟶ v : Type u`), using sigma-bundled edges $\Sigma_{u, v : V} (u \longrightarrow v)$. -/
def ofQuiver (V : Type u) [Quiver.{u, u} V] : Digraph.{u} where
  V := V
  E := Σ u v : V, u ⟶ v
  src e := e.1
  tgt e := e.2.1

end Digraph

namespace CRN

/-- Unit Dirac vector $\delta_{v_0} : V \to \mathbb{R}$ assigning $1$ at species $v_0$ and $0$ at
all other species $w \ne v_0$, defined classically without requiring `[DecidableEq V]`. -/
noncomputable def diracVec {V : Type u} (v₀ : V) : V → ℝ :=
  have := Classical.propDecidable
  Pi.single v₀ (1 : ℝ)

/-- At its support vertex $v_0$, `diracVec v₀` evaluates to $1$. -/
@[simp]
theorem diracVec_self {V : Type u} (v₀ : V) : diracVec v₀ v₀ = 1 := by
  classical
  simp [diracVec]

/-- Away from its support vertex ($w \ne v_0$), `diracVec v₀` evaluates to $0$. -/
theorem diracVec_of_ne {V : Type u} {v₀ w : V} (h : w ≠ v₀) : diracVec v₀ w = 0 := by
  classical
  simp [diracVec, Pi.single_eq_of_ne h]

/-- On a species type equipped with `DecidableEq`, `diracVec v₀` coincides with
`Pi.single v₀ (1 : ℝ)`. -/
theorem diracVec_eq_single {V : Type u} [DecidableEq V] (v₀ : V) :
    diracVec v₀ = Pi.single v₀ (1 : ℝ) := by
  ext w
  by_cases hw : w = v₀
  · subst hw
    rw [diracVec_self, Pi.single_eq_same]
  · rw [diracVec_of_ne hw, Pi.single_eq_of_ne hw]

/-- The monomolecular chemical reaction network associated to a directed graph
$G = (V, E, \mathrm{src}, \mathrm{tgt})$, in which each edge $e \in E$ represents the reaction
$\delta_{\mathrm{src}(e)} \to \delta_{\mathrm{tgt}(e)}$ with unit input at `G.src e` and unit
output at `G.tgt e`. -/
noncomputable def ofDigraph (G : Digraph.{u}) : CRN.{u} where
  V := G.V
  E := G.E
  s o := o.elim 0 fun e ↦ diracVec (G.src e)
  t o := o.elim 0 fun e ↦ diracVec (G.tgt e)
  s_none := rfl
  t_none := rfl

/-- Species type of `CRN.ofDigraph G`. -/
@[simp, grind =]
theorem ofDigraph_V (G : Digraph.{u}) : (ofDigraph G).V = G.V :=
  rfl

/-- Reaction type of `CRN.ofDigraph G`. -/
@[simp, grind =]
theorem ofDigraph_E (G : Digraph.{u}) : (ofDigraph G).E = G.E :=
  rfl

/-- Input vector of `some e` in `CRN.ofDigraph G` equals `diracVec (G.src e)`. -/
@[simp, grind =]
theorem ofDigraph_s_some_diracVec (G : Digraph.{u}) (e : G.E) :
    (ofDigraph G).s (some e) = diracVec (G.src e) :=
  rfl

/-- Output vector of `some e` in `CRN.ofDigraph G` equals `diracVec (G.tgt e)`. -/
@[simp, grind =]
theorem ofDigraph_t_some_diracVec (G : Digraph.{u}) (e : G.E) :
    (ofDigraph G).t (some e) = diracVec (G.tgt e) :=
  rfl

/-- Input vector of `some e` in `CRN.ofDigraph G` when `G.V` has `DecidableEq`. -/
theorem ofDigraph_s_some (G : Digraph.{u}) [DecidableEq G.V] (e : G.E) :
    (ofDigraph G).s (some e) = Pi.single (G.src e) (1 : ℝ) :=
  diracVec_eq_single (G.src e)

/-- Output vector of `some e` in `CRN.ofDigraph G` when `G.V` has `DecidableEq`. -/
theorem ofDigraph_t_some (G : Digraph.{u}) [DecidableEq G.V] (e : G.E) :
    (ofDigraph G).t (some e) = Pi.single (G.tgt e) (1 : ℝ) :=
  diracVec_eq_single (G.tgt e)

/-- Input of `some e` in `CRN.ofDigraph G` at its source vertex `G.src e` equals $1$. -/
@[simp]
theorem ofDigraph_s_some_src (G : Digraph.{u}) (e : G.E) :
    (ofDigraph G).s (some e) (G.src e) = 1 :=
  diracVec_self (G.src e)

/-- Output of `some e` in `CRN.ofDigraph G` at its target vertex `G.tgt e` equals $1$. -/
@[simp]
theorem ofDigraph_t_some_tgt (G : Digraph.{u}) (e : G.E) :
    (ofDigraph G).t (some e) (G.tgt e) = 1 :=
  diracVec_self (G.tgt e)

/-- The monomolecular chemical reaction network associated directly to a functor
`F : WalkingParallelPair ⥤ Type u` from the digon category to `Type u`. -/
noncomputable def ofDigonFunctor (F : WalkingParallelPair ⥤ Type u) : CRN.{u} :=
  ofDigraph (Digraph.ofDigonFunctor F)

/-- Unfolding characterization of `CRN.ofDigonFunctor`. -/
theorem ofDigonFunctor_def (F : WalkingParallelPair ⥤ Type u) :
    ofDigonFunctor F = ofDigraph (Digraph.ofDigonFunctor F) :=
  rfl

/-- The monomolecular chemical reaction network associated to a small quiver on $V$. -/
noncomputable def ofQuiver (V : Type u) [Quiver.{u, u} V] : CRN.{u} :=
  ofDigraph (Digraph.ofQuiver V)

/-- Unfolding characterization of `CRN.ofQuiver`. -/
theorem ofQuiver_def (V : Type u) [Quiver.{u, u} V] :
    ofQuiver V = ofDigraph (Digraph.ofQuiver V) :=
  rfl

/-- A species vector $x : V \to \mathbb{R}$ represents at most one chemical species molecule if
it is either the zero vector (no species) or a unit Dirac vector $\delta_v$ supported at a single
species $v \in V$ with coefficient $1$. -/
def IsAtMostDirac {V : Type u} (x : V → ℝ) : Prop :=
  x = 0 ∨ ∃ v : V, x v = 1 ∧ ∀ w : V, w ≠ v → x w = 0

/-- Unfolding characterization of `CRN.IsAtMostDirac`. -/
theorem isAtMostDirac_def {V : Type u} (x : V → ℝ) :
    IsAtMostDirac x = (x = 0 ∨ ∃ v : V, x v = 1 ∧ ∀ w : V, w ≠ v → x w = 0) :=
  rfl

/-- Logical equivalence characterizing `CRN.IsAtMostDirac`. -/
theorem isAtMostDirac_iff {V : Type u} (x : V → ℝ) :
    IsAtMostDirac x ↔ x = 0 ∨ ∃ v : V, x v = 1 ∧ ∀ w : V, w ≠ v → x w = 0 :=
  Iff.rfl

/-- The zero species vector satisfies `IsAtMostDirac`. -/
@[simp]
theorem isAtMostDirac_zero (V : Type u) : IsAtMostDirac (0 : V → ℝ) :=
  Or.inl rfl

/-- Any unit Dirac vector `diracVec v` satisfies `IsAtMostDirac`. -/
theorem isAtMostDirac_diracVec {V : Type u} (v : V) :
    IsAtMostDirac (diracVec v) :=
  Or.inr ⟨v, diracVec_self v, fun _ hw ↦ diracVec_of_ne hw⟩

/-- Any unit Dirac vector `Pi.single v 1` satisfies `IsAtMostDirac`. -/
theorem isAtMostDirac_single {V : Type u} [DecidableEq V] (v : V) :
    IsAtMostDirac (Pi.single v (1 : ℝ)) := by
  rw [← diracVec_eq_single]
  exact isAtMostDirac_diracVec v

/-- If $x : V \to \mathbb{R}$ satisfies `IsAtMostDirac`, then $x$ cannot be strictly positive at
two distinct species $v_1 \ne v_2$. -/
theorem not_isAtMostDirac_of_two_pos {V : Type u} {x : V → ℝ} {v₁ v₂ : V} (hne : v₁ ≠ v₂)
    (h₁ : 0 < x v₁) (h₂ : 0 < x v₂) : ¬ IsAtMostDirac x := by
  rintro (rfl | ⟨v, _, hv0⟩)
  · simp at h₁
  · by_cases hv₁ : v₁ = v
    · subst hv₁
      have h0 : x v₂ = 0 := hv0 v₂ hne.symm
      linarith
    · have h0 : x v₁ = 0 := hv0 v₁ hv₁
      linarith

/-- A chemical reaction network $\Gamma$ is monomolecular if every reaction $e \in E$ has at most
one chemical input and at most one chemical output, i.e. both $s(e)$ and $t(e)$ satisfy
`IsAtMostDirac`. -/
def IsMonomolecular (Γ : CRN.{u}) : Prop :=
  ∀ e : Γ.E, IsAtMostDirac (Γ.s (some e)) ∧ IsAtMostDirac (Γ.t (some e))

/-- Unfolding characterization of `CRN.IsMonomolecular`. -/
theorem isMonomolecular_def (Γ : CRN.{u}) :
    Γ.IsMonomolecular =
      ∀ e : Γ.E, IsAtMostDirac (Γ.s (some e)) ∧ IsAtMostDirac (Γ.t (some e)) :=
  rfl

/-- Logical equivalence characterizing `CRN.IsMonomolecular`. -/
theorem isMonomolecular_iff (Γ : CRN.{u}) :
    Γ.IsMonomolecular ↔
      ∀ e : Γ.E, IsAtMostDirac (Γ.s (some e)) ∧ IsAtMostDirac (Γ.t (some e)) :=
  Iff.rfl

/-- The empty chemical reaction network is monomolecular. -/
@[simp]
theorem isMonomolecular_emptyCRN : emptyCRN.{u}.IsMonomolecular :=
  fun e ↦ PEmpty.elim e

/-- Every chemical reaction network arising from a directed graph via `CRN.ofDigraph` is
monomolecular. -/
theorem isMonomolecular_ofDigraph (G : Digraph.{u}) : (ofDigraph G).IsMonomolecular :=
  fun e ↦ ⟨isAtMostDirac_diracVec (G.src e), isAtMostDirac_diracVec (G.tgt e)⟩

/-- Every chemical reaction network arising from a functor out of the digon category via
`CRN.ofDigonFunctor` is monomolecular. -/
theorem isMonomolecular_ofDigonFunctor (F : WalkingParallelPair ⥤ Type u) :
    (ofDigonFunctor F).IsMonomolecular :=
  isMonomolecular_ofDigraph (Digraph.ofDigonFunctor F)

/-- Every chemical reaction network arising from a `Quiver` via `CRN.ofQuiver` is
monomolecular. -/
theorem isMonomolecular_ofQuiver (V : Type u) [Quiver.{u, u} V] :
    (ofQuiver V).IsMonomolecular :=
  isMonomolecular_ofDigraph (Digraph.ofQuiver V)

end CRN

/-! ### Benchmark multimolecular reaction network -/

/-- Source (input) vectors for the six reactions $e_1, \dots, e_6$ (`0..5` in `Fin 6`) on the five
species $v_1, \dots, v_5$ (`0..4` in `Fin 5`) of the benchmark multimolecular network:
- $e_1$ (`0`): $0 \to v_1$
- $e_2$ (`1`): $0 \to v_2$
- $e_3$ (`2`): $v_1 + v_2 \to v_3 + v_4$
- $e_4$ (`3`): $v_3 \to v_5$
- $e_5$ (`4`): $v_4 \to 0$
- $e_6$ (`5`): $v_5 \to 0$ -/
def example1Source : Option (Fin 6) → Fin 5 → ℝ
  | none => 0
  | some 0 => 0
  | some 1 => 0
  | some 2 => Pi.single (0 : Fin 5) 1 + Pi.single (1 : Fin 5) 1
  | some 3 => Pi.single (2 : Fin 5) 1
  | some 4 => Pi.single (3 : Fin 5) 1
  | some 5 => Pi.single (4 : Fin 5) 1

/-- Target (output) vectors for the six reactions $e_1, \dots, e_6$ (`0..5` in `Fin 6`) on the
five species $v_1, \dots, v_5$ (`0..4` in `Fin 5`) of the benchmark multimolecular network. -/
def example1Target : Option (Fin 6) → Fin 5 → ℝ
  | none => 0
  | some 0 => Pi.single (0 : Fin 5) 1
  | some 1 => Pi.single (1 : Fin 5) 1
  | some 2 => Pi.single (2 : Fin 5) 1 + Pi.single (3 : Fin 5) 1
  | some 3 => Pi.single (4 : Fin 5) 1
  | some 4 => 0
  | some 5 => 0

/-- The five-species, six-reaction chemical reaction network
$\Gamma = (\{v_1, \dots, v_5\}, \{e_1, \dots, e_6\})$ with inflow reactions $0 \to v_1$,
$0 \to v_2$, bimolecular reaction $v_1 + v_2 \to v_3 + v_4$, conversion $v_3 \to v_5$, and
outflow reactions $v_4 \to 0$, $v_5 \to 0$. -/
def example1CRN : CRN.{0} where
  V := Fin 5
  E := Fin 6
  s := example1Source
  t := example1Target
  s_none := rfl
  t_none := rfl

/-- Species type of `example1CRN`. -/
@[simp, grind =]
theorem example1CRN_V : example1CRN.V = Fin 5 :=
  rfl

/-- Reaction type of `example1CRN`. -/
@[simp, grind =]
theorem example1CRN_E : example1CRN.E = Fin 6 :=
  rfl

/-- Source map of `example1CRN`. -/
@[simp, grind =]
theorem example1CRN_s : example1CRN.s = example1Source :=
  rfl

/-- Target map of `example1CRN`. -/
@[simp, grind =]
theorem example1CRN_t : example1CRN.t = example1Target :=
  rfl

/-- Explicit reaction-by-reaction formula for `example1Source (some e)`. -/
theorem example1Source_some (e : Fin 6) :
    example1Source (some e) =
      match e with
      | 0 => 0
      | 1 => 0
      | 2 => Pi.single (0 : Fin 5) 1 + Pi.single (1 : Fin 5) 1
      | 3 => Pi.single (2 : Fin 5) 1
      | 4 => Pi.single (3 : Fin 5) 1
      | 5 => Pi.single (4 : Fin 5) 1 := by
  fin_cases e <;> rfl

/-- Explicit reaction-by-reaction formula for `example1Target (some e)`. -/
theorem example1Target_some (e : Fin 6) :
    example1Target (some e) =
      match e with
      | 0 => Pi.single (0 : Fin 5) 1
      | 1 => Pi.single (1 : Fin 5) 1
      | 2 => Pi.single (2 : Fin 5) 1 + Pi.single (3 : Fin 5) 1
      | 3 => Pi.single (4 : Fin 5) 1
      | 4 => 0
      | 5 => 0 := by
  fin_cases e <;> rfl

/-- The explicit $5 \times 6$ stoichiometry matrix
$$S = \begin{pmatrix}
  1 & 0 & -1 & 0 & 0 & 0 \\
  0 & 1 & -1 & 0 & 0 & 0 \\
  0 & 0 & 1 & -1 & 0 & 0 \\
  0 & 0 & 1 & 0 & -1 & 0 \\
  0 & 0 & 0 & 1 & 0 & -1
\end{pmatrix}$$
of `example1CRN`, defined via `Matrix.of`. -/
def example1StoichMatrix : Matrix (Fin 5) (Fin 6) ℝ :=
  Matrix.of fun (i : Fin 5) (j : Fin 6) ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 2 => -1
    | 1, 1 => 1
    | 1, 2 => -1
    | 2, 2 => 1
    | 2, 3 => -1
    | 3, 2 => 1
    | 3, 4 => -1
    | 4, 3 => 1
    | 4, 5 => -1
    | _, _ => 0

/-- The stoichiometry matrix `example1CRN.stoichMatrix` equals the explicit $5 \times 6$ matrix
`example1StoichMatrix`. -/
theorem example1CRN_stoichMatrix_eq :
    example1CRN.stoichMatrix = example1StoichMatrix := by
  ext (i : Fin 5) (j : Fin 6)
  change example1Target (some j) i - example1Source (some j) i = example1StoichMatrix i j
  fin_cases i <;> fin_cases j <;>
    norm_num [example1Source, example1Target, example1StoichMatrix, Pi.single_apply]

/-- Neither the input vector nor the output vector of the bimolecular reaction $e_3$ (`2 : Fin 6`)
in `example1CRN` satisfies `CRN.IsAtMostDirac`. -/
theorem example1CRN_e3_not_isAtMostDirac :
    ¬ CRN.IsAtMostDirac (example1CRN.s (some (2 : Fin 6))) ∧
      ¬ CRN.IsAtMostDirac (example1CRN.t (some (2 : Fin 6))) := by
  have h01 : ((0 : Fin 5) : example1CRN.V) ≠ (1 : Fin 5) := by decide
  have h23 : ((2 : Fin 5) : example1CRN.V) ≠ (3 : Fin 5) := by decide
  constructor
  · refine CRN.not_isAtMostDirac_of_two_pos h01 ?_ ?_
    · change (0 : ℝ) < example1Source (some 2) 0
      norm_num [example1Source, Pi.single_apply]
    · change (0 : ℝ) < example1Source (some 2) 1
      norm_num [example1Source, Pi.single_apply]
  · refine CRN.not_isAtMostDirac_of_two_pos h23 ?_ ?_
    · change (0 : ℝ) < example1Target (some 2) 2
      norm_num [example1Target, Pi.single_apply]
    · change (0 : ℝ) < example1Target (some 2) 3
      norm_num [example1Target, Pi.single_apply]

/-- The benchmark network `example1CRN` is not monomolecular, witnessed by the bimolecular
reaction $e_3 : v_1 + v_2 \to v_3 + v_4$. -/
theorem not_isMonomolecular_example1CRN : ¬ example1CRN.IsMonomolecular := by
  intro h
  exact example1CRN_e3_not_isAtMostDirac.1 (h (2 : Fin 6)).1

/-- The benchmark network `example1CRN` is not equal to `CRN.ofDigraph G` for any directed graph
$G$. -/
theorem example1CRN_ne_ofDigraph (G : Digraph.{0}) : example1CRN ≠ CRN.ofDigraph G := by
  intro h
  apply not_isMonomolecular_example1CRN
  rw [h]
  exact CRN.isMonomolecular_ofDigraph G

/-- The benchmark network `example1CRN` is not equal to `CRN.ofDigonFunctor F` for any functor
`F : WalkingParallelPair ⥤ Type` out of the digon category. -/
theorem example1CRN_ne_ofDigonFunctor (F : WalkingParallelPair ⥤ Type) :
    example1CRN ≠ CRN.ofDigonFunctor F :=
  example1CRN_ne_ofDigraph (Digraph.ofDigonFunctor F)

end Papers.arxiv_2604_04919
