

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daksh Pandey, "Metric preservation under
   approximate algebraic laws", arXiv:2610.24927, https://arxiv.org/abs/2610.24927. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Isometry
public import Papers.arxiv_2610_24927.FreeRealization
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.MonotoneConvergence
/-!
# Metric Preservation and the Geometry of Relaxation
Formalization of Section 3 (`\label{sec:preservation}`) of Daksh Pandey,
*Metric preservation under approximate algebraic laws* (`arXiv:2610.24927v1`), in
`namespace Papers.arxiv_2610_24927`, built on `Papers.arxiv_2610_24927.FreeRealization`.
## Main declarations
- `ProtectedBound`, `ProtectedBound.HoldsAlong`, `PreservesBounds`,
  `genDistBounds`, `preservesBounds_genDistBounds_iff`, `exists_admissible_isometry_iff_pathDist`:
  preservation bounds and generator-isometry characterization.
- `pathDist_ge_of_admissible_preserves`, `preservesBounds_freeEta_iff`,
  `exists_admissible_preserving_iff_pathDist`: simultaneous preservation criterion.
- `nonnegOrthant`, `VarQuantLaw`, `VarGroundConstraint`, `ParamPresentation`, `ParamBaseEdge`,
  `ParamElemEdge`, `ParamPath`, `ParamPresentation.paramPathDist`: parameterized presentations,
  budget-independent paths with affine costs, and instantiated path-distance equality.
- `ParamPresentation.paramPathDist_mono`, `ParamPresentation.concaveOn_paramPathDist`:
  coordinatewise monotonicity and concavity on `[0, ∞)^k`.
- `ParamPresentation.feasibleBudgets`, `feasibleBudgets_eq_setOf_paramPathDist`,
  `feasibleBudgets_eq_inter_halfspaces`, `isClosed_feasibleBudgets`, `convex_feasibleBudgets`,
  `mem_feasibleBudgets_of_le`, `not_mem_feasibleBudgets_iff_exists_path_lt`,
  `obstruction_certificate_sound`, `ConvexProdCarrier`: closedness, convexity, upward closure,
  halfspace description, obstruction certificates, and the semantic product carrier.
- `ParamPresentation.continuousOn_paramPathDist`, `continuous_paramPathDist_subtype`,
  `tendsto_paramPathDist_of_tendsto`, `tendsto_paramPathDist_of_antitone`,
  `abs_paramPathDist_sub_le`: global continuity on `[0, ∞)^k`, limit stability, and interior
  Lipschitz bound.
- `TwoPtUnit`, `oneGroundParamPres`, `oneGroundParamPres_paramPathDist_eq_min`,
  `mem_feasibleBudgets_oneGroundParamPres_iff`, `exists_admissible_preserving_of_finite_fragments`:
  two-point single-ground benchmark and fixed-resolution finite-fragment principle.
## Source correspondence
- `main.tex` (`arXiv:2610.24927v1`), Section 3
  (`\label{sec:preservation}`, in `namespace Papers.arxiv_2610_24927`):
  - `\label{eq:protected-distances}`: `ProtectedBound`, `ProtectedBound.HoldsAlong`,
    `PreservesBounds`, `genDistBounds`, `preservesBounds_genDistBounds_iff`,
    `preservesBounds_iff_isometry`, `exists_admissible_isometry_iff_pathDist`.
  - `\label{prop:preservation-criterion}` & `\label{eq:preservation-criterion}`:
    `pathDist_ge_of_admissible_preserves`, `preservesBounds_freeEta_iff`,
    `exists_admissible_preserving_iff_pathDist`.
  - `\label{eq:affine-path-cost}` & `\label{eq:infimum-affine}`: `nonnegOrthant`, `VarQuantLaw`,
    `VarGroundConstraint`, `ParamPresentation`, `ParamPresentation.toPresentation`,
    `ParamBaseEdge`, `ParamElemEdge`, `ParamPath`, `ParamPath.evalCost`,
    `ParamPresentation.paramPathDist`, `ParamPresentation.paramPathDist_eq_pathDist`.
  - `\label{prop:monotone-concave}`: `ParamPresentation.paramPathDist_mono`,
    `ParamPresentation.concaveOn_paramPathDist`.
  - `\label{thm:convex-feasibility}` & `\label{eq:halfspace-description}`:
    `ParamPresentation.feasibleBudgets`, `ParamPresentation.feasibleBudgets_eq_setOf_paramPathDist`,
    `ParamPresentation.feasibleBudgets_eq_inter_halfspaces`,
    `ParamPresentation.isClosed_feasibleBudgets`, `ParamPresentation.convex_feasibleBudgets`,
    `ParamPresentation.mem_feasibleBudgets_of_le`,
    `ParamPresentation.not_mem_feasibleBudgets_iff_exists_path_lt`,
    `ParamPresentation.obstruction_certificate_sound`, `ConvexProdCarrier`,
    `ConvexProdCarrier.semantic_convexity`.
  - `\label{thm:tolerance-continuity}` & `\label{eq:interior-lipschitz}`:
    `ParamPresentation.continuousOn_paramPathDist`,
    `ParamPresentation.continuous_paramPathDist_subtype`,
    `ParamPresentation.tendsto_paramPathDist_of_tendsto`,
    `ParamPresentation.tendsto_paramPathDist_of_antitone`,
    `ParamPresentation.abs_paramPathDist_sub_le`.
  - `\label{ex:one-ground-bound}`: `TwoPtUnit`, `oneGroundParamPres`,
    `oneGroundParamPres_paramPathDist_eq_min`, `mem_feasibleBudgets_oneGroundParamPres_iff`,
    `oneGroundParamPres_obstruction_edge`.
  - `\label{prop:finite-fragments}`: `exists_admissible_preserving_of_finite_fragments`.
-/
@[expose] public section
universe u v uX uJ uG uI w w₁ w₂
open Filter FirstOrder FirstOrder.Language Set
open scoped BigOperators Topology
namespace Papers.arxiv_2610_24927
/-! ### Preservation Requirements and Simultaneous Preservation Criterion -/
section PreservationCriterion

/-- A lower distance separation requirement `d_M(lhs^M(f), rhs^M(f)) ≥ sep` with `sep ≥ 0`
between two formal `L`-terms over generators `X`. -/
@[ext]
structure ProtectedBound (L : Language.{u, v}) (X : Type uX) where
  /-- Left-hand protected term over `X`. -/
  lhs : L.Term X
  /-- Right-hand protected term over `X`. -/
  rhs : L.Term X
  /-- Required minimum separation threshold `r ≥ 0`. -/
  sep : ℝ
  /-- Nonnegativity of the required separation threshold. -/
  sep_nonneg : 0 ≤ sep

namespace ProtectedBound
/-- A protected lower bound `pb` holds along `f : X → M` when
`pb.sep ≤ dist (pb.lhs.realize f) (pb.rhs.realize f)`. -/
def HoldsAlong {L : Language.{u, v}} {X : Type uX} (pb : ProtectedBound L X)
    {M : Type*} [PseudoMetricSpace M] [L.Structure M] (f : X → M) : Prop :=
  pb.sep ≤ dist (pb.lhs.realize f) (pb.rhs.realize f)
theorem holdsAlong_def {L : Language.{u, v}} {X : Type uX} (pb : ProtectedBound L X)
    {M : Type*} [PseudoMetricSpace M] [L.Structure M] (f : X → M) :
    pb.HoldsAlong f = (pb.sep ≤ dist (pb.lhs.realize f) (pb.rhs.realize f)) := rfl
@[simp, grind =] theorem holdsAlong_iff {L : Language.{u, v}} {X : Type uX}
    (pb : ProtectedBound L X) {M : Type*} [PseudoMetricSpace M] [L.Structure M] (f : X → M) :
    pb.HoldsAlong f ↔ pb.sep ≤ dist (pb.lhs.realize f) (pb.rhs.realize f) := Iff.rfl
end ProtectedBound

/-- A generator assignment `f : X → M` preserves an indexed family `bounds` of protected lower
bounds when every requirement `bounds i` holds along `f`. -/
def PreservesBounds {L : Language.{u, v}} {X : Type uX} {I : Type uI}
    (bounds : I → ProtectedBound L X) {M : Type*} [PseudoMetricSpace M] [L.Structure M]
    (f : X → M) : Prop :=
  ∀ i : I, (bounds i).HoldsAlong f
theorem preservesBounds_def {L : Language.{u, v}} {X : Type uX} {I : Type uI}
    (bounds : I → ProtectedBound L X) {M : Type*} [PseudoMetricSpace M] [L.Structure M]
    (f : X → M) : PreservesBounds bounds f = ∀ i : I, (bounds i).HoldsAlong f := rfl
@[simp, grind =] theorem preservesBounds_iff {L : Language.{u, v}} {X : Type uX} {I : Type uI}
    (bounds : I → ProtectedBound L X) {M : Type*} [PseudoMetricSpace M] [L.Structure M]
    (f : X → M) : PreservesBounds bounds f ↔ ∀ i : I, (bounds i).HoldsAlong f := Iff.rfl

/-- Canonical family of protected bounds demanding `dist (f x) (f y) ≥ dist x y` for every pair
`(x, y) : X × X` of generators. -/
def genDistBounds {L : Language.{u, v}} (X : Type uX) [PseudoMetricSpace X] :
    X × X → ProtectedBound L X :=
  fun p ↦ ⟨Term.var p.1, Term.var p.2, dist p.1 p.2, dist_nonneg⟩
theorem genDistBounds_def {L : Language.{u, v}} (X : Type uX) [PseudoMetricSpace X] :
    genDistBounds (L := L) X = fun p ↦ ⟨Term.var p.1, Term.var p.2, dist p.1 p.2, dist_nonneg⟩ :=
  rfl
@[simp, grind =] theorem genDistBounds_apply {L : Language.{u, v}} (X : Type uX)
    [PseudoMetricSpace X] (p : X × X) :
    genDistBounds (L := L) X p = ⟨Term.var p.1, Term.var p.2, dist p.1 p.2, dist_nonneg⟩ := rfl

/-- For any nonexpansive generator map `f : X → M`, protecting all generator pairwise distances
with `genDistBounds X` is equivalent to `f` being an isometry. -/
theorem preservesBounds_genDistBounds_iff {L : Language.{u, v}} {X : Type uX}
    [PseudoMetricSpace X] {M : Type*} [PseudoMetricSpace M] [L.Structure M] {f : X → M}
    (hnonexp : ∀ x y : X, dist (f x) (f y) ≤ dist x y) :
    PreservesBounds (genDistBounds (L := L) X) f ↔ Isometry f := by
  rw [preservesBounds_iff, isometry_iff_dist_eq]
  refine ⟨fun h x y ↦ le_antisymm (hnonexp x y) ?_, fun h p ↦ ?_⟩
  · simpa [ProtectedBound.holdsAlong_iff] using h (x, y)
  · simp [ProtectedBound.holdsAlong_iff, h p.1 p.2]

/-- General form of the generator-isometry observation: for any family `bounds : X × X → ...`
protecting `(Term.var p.1, Term.var p.2)` with threshold `dist p.1 p.2` and any nonexpansive
map `f : X → M`, `PreservesBounds bounds f ↔ Isometry f`. -/
theorem preservesBounds_iff_isometry {L : Language.{u, v}} {X : Type uX}
    [PseudoMetricSpace X] (bounds : X × X → ProtectedBound L X)
    (hbounds : ∀ p : X × X, bounds p = ⟨Term.var p.1, Term.var p.2, dist p.1 p.2, dist_nonneg⟩)
    {M : Type*} [PseudoMetricSpace M] [L.Structure M] {f : X → M}
    (hnonexp : ∀ x y : X, dist (f x) (f y) ≤ dist x y) :
    PreservesBounds bounds f ↔ Isometry f := by
  rw [show bounds = genDistBounds (L := L) X from funext hbounds]
  exact preservesBounds_genDistBounds_iff hnonexp

/-- Necessary direction of the simultaneous preservation criterion: if an admissible complete model
`M` and admissible assignment `f : X → M` (in any universe) preserve `bounds`, then every
protected pair has path distance at least its threshold. -/
theorem pathDist_ge_of_admissible_preserves {L : Language.{u, v}} {X : Type uX}
    {J : Type uJ} {G : Type uG} {I : Type uI} [PseudoMetricSpace X]
    {P : QuantPresentation L X J G} {bounds : I → ProtectedBound L X}
    {M : Type*} [MetricSpace M] [L.Structure M] (hM : P.IsAdmissibleModel M)
    {f : X → M} (hf : P.IsAdmissibleAssignment f) (hpres : PreservesBounds bounds f) :
    ∀ i : I, (bounds i).sep ≤ P.pathDist (bounds i).lhs (bounds i).rhs := fun i ↦
  (hpres i).trans (dist_realize_le_pathDist P hM hf (bounds i).lhs (bounds i).rhs)

/-- Simultaneous attainment in the free realization: the canonical map `freeEta P` preserves
`bounds` if and only if every protected pair has `P.pathDist` at least its threshold. -/
theorem preservesBounds_freeEta_iff {L : Language.{u, v}} {X : Type uX}
    {J : Type uJ} {G : Type uG} {I : Type uI} [PseudoMetricSpace X]
    (P : QuantPresentation L X J G) (bounds : I → ProtectedBound L X) :
    PreservesBounds bounds (freeEta P) ↔
      ∀ i : I, (bounds i).sep ≤ P.pathDist (bounds i).lhs (bounds i).rhs := by
  rw [preservesBounds_iff]
  exact forall_congr' fun i ↦ by
    rw [ProtectedBound.holdsAlong_iff, realize_freeEta_eq_freeTermCoe,
      realize_freeEta_eq_freeTermCoe, dist_freeTermCoe]

/-- Simultaneous preservation criterion: for nonempty `X`, there exists a complete admissible
realization `(M, f)` preserving all protected bounds `bounds` if and only if every protected
pair satisfies `(bounds i).sep ≤ P.pathDist (bounds i).lhs (bounds i).rhs`. -/
theorem exists_admissible_preserving_iff_pathDist {L : Language.{u, v}} {X : Type uX}
    {J : Type uJ} {G : Type uG} {I : Type uI} [PseudoMetricSpace X] [Nonempty X]
    (P : QuantPresentation L X J G) (bounds : I → ProtectedBound L X) :
    (∃ (M : Type (max u uX)) (_ : MetricSpace M) (_ : L.Structure M) (f : X → M),
        P.IsAdmissibleModel M ∧ P.IsAdmissibleAssignment f ∧ PreservesBounds bounds f) ↔
      ∀ i : I, (bounds i).sep ≤ P.pathDist (bounds i).lhs (bounds i).rhs :=
  ⟨fun ⟨_, _, _, _, hM, hf, hpres⟩ ↦ pathDist_ge_of_admissible_preserves hM hf hpres,
    fun hpath ↦ ⟨FreeRealization P, inferInstance, inferInstance, freeEta P,
      isAdmissibleModel_freeRealization P, isAdmissibleAssignment_freeEta P,
      (preservesBounds_freeEta_iff P bounds).mpr hpath⟩⟩

/-- Existence of an admissible isometric generator assignment is equivalent to every generator
pair having path distance at least `dist x y`. -/
theorem exists_admissible_isometry_iff_pathDist {L : Language.{u, v}} {X : Type uX}
    {J : Type uJ} {G : Type uG} [PseudoMetricSpace X] [Nonempty X]
    (P : QuantPresentation L X J G) :
    (∃ (M : Type (max u uX)) (_ : MetricSpace M) (_ : L.Structure M) (f : X → M),
        P.IsAdmissibleModel M ∧ P.IsAdmissibleAssignment f ∧ Isometry f) ↔
      ∀ x y : X, dist x y ≤ P.pathDist (Term.var x) (Term.var y) := by
  constructor
  · rintro ⟨M, _, _, f, hM, hf, hiso⟩ x y
    simpa [genDistBounds_apply] using pathDist_ge_of_admissible_preserves hM hf
      ((preservesBounds_genDistBounds_iff (L := L) hf.1).mpr hiso) (x, y)
  · intro hpath
    exact ⟨FreeRealization P, inferInstance, inferInstance, freeEta P,
      isAdmissibleModel_freeRealization P, isAdmissibleAssignment_freeEta P,
      (preservesBounds_genDistBounds_iff (L := L) (dist_freeEta_le P)).mp
        ((preservesBounds_freeEta_iff P (genDistBounds (L := L) X)).mpr fun p ↦ hpath p.1 p.2)⟩

end PreservationCriterion

/-! ### Parameterized Presentations and Affine Path Costs -/

section NonnegOrthant
/-- The nonnegative orthant `[0, ∞)^k` in `Fin k → ℝ`. -/
def nonnegOrthant (k : ℕ) : Set (Fin k → ℝ) := {ε : Fin k → ℝ | ∀ j : Fin k, 0 ≤ ε j}
theorem nonnegOrthant_def (k : ℕ) :
    nonnegOrthant k = {ε : Fin k → ℝ | ∀ j : Fin k, 0 ≤ ε j} := rfl
@[simp, grind =] theorem mem_nonnegOrthant_iff {k : ℕ} {ε : Fin k → ℝ} :
    ε ∈ nonnegOrthant k ↔ ∀ j : Fin k, 0 ≤ ε j := Iff.rfl
theorem zero_mem_nonnegOrthant (k : ℕ) : (0 : Fin k → ℝ) ∈ nonnegOrthant k :=
  fun _ ↦ le_rfl
/-- The nonnegative orthant `nonnegOrthant k` is closed in `Fin k → ℝ`. -/
theorem isClosed_nonnegOrthant (k : ℕ) : IsClosed (nonnegOrthant k) := by
  have hEq : nonnegOrthant k = ⋂ j : Fin k, (fun ε : Fin k → ℝ ↦ ε j) ⁻¹' Ici 0 := by
    ext ε; simp [nonnegOrthant_def]
  rw [hEq]; exact isClosed_iInter fun j ↦ isClosed_Ici.preimage (continuous_apply j)
/-- The nonnegative orthant `nonnegOrthant k` is convex in `Fin k → ℝ`. -/
theorem convex_nonnegOrthant (k : ℕ) : Convex ℝ (nonnegOrthant k) :=
  fun _ hx _ hy _ _ ha hb _ j ↦ add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))
end NonnegOrthant

section ParamPresentationDefs

/-- A universal quantitative law whose permitted tolerance is indexed by coordinate `param : Fin k`
in a budget vector `ε : Fin k → ℝ`. -/
structure VarQuantLaw (L : Language.{u, v}) (k : ℕ) where
  /-- Number of placeholder variables occurring in the law. -/
  arity : ℕ
  /-- Left-hand term of the parameterized quantitative law. -/
  lhs : L.Term (Fin arity)
  /-- Right-hand term of the parameterized quantitative law. -/
  rhs : L.Term (Fin arity)
  /-- Budget coordinate `param : Fin k` controlling this law's tolerance. -/
  param : Fin k

namespace VarQuantLaw
variable {L : Language.{u, v}} {k : ℕ} (law : VarQuantLaw L k)
  (ε : Fin k → ℝ) (hε : ε ∈ nonnegOrthant k)
/-- Instantiates a parameterized quantitative law at a nonnegative budget vector `ε`. -/
def toQuantLaw : QuantLaw L := ⟨law.arity, law.lhs, law.rhs, ε law.param, hε law.param⟩
theorem toQuantLaw_def :
    law.toQuantLaw ε hε = ⟨law.arity, law.lhs, law.rhs, ε law.param, hε law.param⟩ := rfl
@[simp] theorem toQuantLaw_arity : (law.toQuantLaw ε hε).arity = law.arity := rfl
@[simp] theorem toQuantLaw_lhs : (law.toQuantLaw ε hε).lhs = law.lhs := rfl
@[simp] theorem toQuantLaw_rhs : (law.toQuantLaw ε hε).rhs = law.rhs := rfl
@[simp] theorem toQuantLaw_tol : (law.toQuantLaw ε hε).tol = ε law.param := rfl
end VarQuantLaw

/-- A ground constraint between terms over `X` whose permitted error tolerance is indexed by
coordinate `param : Fin k` in a budget vector `ε : Fin k → ℝ`. -/
@[ext]
structure VarGroundConstraint (L : Language.{u, v}) (X : Type uX) (k : ℕ) where
  /-- Left-hand ground term over `X`. -/
  lhs : L.Term X
  /-- Right-hand ground term over `X`. -/
  rhs : L.Term X
  /-- Budget coordinate `param : Fin k` controlling this ground constraint's tolerance. -/
  param : Fin k

namespace VarGroundConstraint
variable {L : Language.{u, v}} {X : Type uX} {k : ℕ} (gc : VarGroundConstraint L X k)
  (ε : Fin k → ℝ) (hε : ε ∈ nonnegOrthant k)
/-- Instantiates a parameterized ground constraint at a nonnegative budget vector `ε`. -/
def toGroundConstraint : GroundConstraint L X := ⟨gc.lhs, gc.rhs, ε gc.param, hε gc.param⟩
theorem toGroundConstraint_def :
    gc.toGroundConstraint ε hε = ⟨gc.lhs, gc.rhs, ε gc.param, hε gc.param⟩ := rfl
@[simp] theorem toGroundConstraint_lhs : (gc.toGroundConstraint ε hε).lhs = gc.lhs := rfl
@[simp] theorem toGroundConstraint_rhs : (gc.toGroundConstraint ε hε).rhs = gc.rhs := rfl
@[simp] theorem toGroundConstraint_tol : (gc.toGroundConstraint ε hε).tol = ε gc.param := rfl
end VarGroundConstraint

/-- A quantitative algebraic presentation parameterized by `ε : Fin k → ℝ`, separating fixed
universal laws and ground constraints from parameter-controlled ones. -/
@[ext]
structure ParamPresentation (L : Language.{u, v}) (X : Type uX) (k : ℕ)
    (J₀ Jᵥ G₀ Gᵥ : Type*) where
  /-- Fixed weighted signature assigning nonnegative coordinate Lipschitz constants. -/
  sig : WeightedSignature L
  /-- Fixed universal quantitative laws independent of `ε`. -/
  fixedLaws : J₀ → QuantLaw L
  /-- Parameterized universal quantitative laws whose tolerances come from `ε`. -/
  varLaws : Jᵥ → VarQuantLaw L k
  /-- Fixed ground constraints independent of `ε`. -/
  fixedGrounds : G₀ → GroundConstraint L X
  /-- Parameterized ground constraints whose tolerances come from `ε`. -/
  varGrounds : Gᵥ → VarGroundConstraint L X k

namespace ParamPresentation
variable {L : Language.{u, v}} {X : Type uX} {k : ℕ} {J₀ Jᵥ G₀ Gᵥ : Type*}
  (Q : ParamPresentation L X k J₀ Jᵥ G₀ Gᵥ) (ε : Fin k → ℝ) (hε : ε ∈ nonnegOrthant k)
/-- Instantiates a parameterized presentation `Q` at `ε ∈ nonnegOrthant k`. -/
def toPresentation : QuantPresentation L X (J₀ ⊕ Jᵥ) (G₀ ⊕ Gᵥ) where
  sig := Q.sig
  laws := Sum.elim Q.fixedLaws fun j ↦ (Q.varLaws j).toQuantLaw ε hε
  grounds := Sum.elim Q.fixedGrounds fun g ↦ (Q.varGrounds g).toGroundConstraint ε hε
theorem toPresentation_def :
    Q.toPresentation ε hε =
      ⟨Q.sig, Sum.elim Q.fixedLaws fun j ↦ (Q.varLaws j).toQuantLaw ε hε,
        Sum.elim Q.fixedGrounds fun g ↦ (Q.varGrounds g).toGroundConstraint ε hε⟩ := rfl
@[simp] theorem toPresentation_sig : (Q.toPresentation ε hε).sig = Q.sig := rfl
@[simp] theorem toPresentation_laws_inl (j : J₀) :
    (Q.toPresentation ε hε).laws (Sum.inl j) = Q.fixedLaws j := rfl
@[simp] theorem toPresentation_laws_inr (j : Jᵥ) :
    (Q.toPresentation ε hε).laws (Sum.inr j) = (Q.varLaws j).toQuantLaw ε hε := rfl
@[simp] theorem toPresentation_grounds_inl (g : G₀) :
    (Q.toPresentation ε hε).grounds (Sum.inl g) = Q.fixedGrounds g := rfl
@[simp] theorem toPresentation_grounds_inr (g : Gᵥ) :
    (Q.toPresentation ε hε).grounds (Sum.inr g) = (Q.varGrounds g).toGroundConstraint ε hε := rfl
end ParamPresentation
end ParamPresentationDefs

section ParamTermGraph

/-- Budget-independent generating edges in the term graph of a parameterized presentation `Q`. -/
inductive ParamBaseEdge {L : Language.{u, v}} {X : Type uX} {k : ℕ}
    {J₀ : Type*} {Jᵥ : Type*} {G₀ : Type*} {Gᵥ : Type*}
    (Q : ParamPresentation L X k J₀ Jᵥ G₀ Gᵥ) : L.Term X → L.Term X → Type _ where
  /-- Edge between generators `x, y : X`. -/
  | gen (x y : X) : ParamBaseEdge Q (Term.var x) (Term.var y)
  /-- Unit-diameter edge between any two terms `s, t : L.Term X`. -/
  | diamOne (s t : L.Term X) : ParamBaseEdge Q s t
  /-- Forward substitution instance of fixed universal law `j : J₀`. -/
  | fixedLawFwd (j : J₀) (σ : Fin (Q.fixedLaws j).arity → L.Term X) :
      ParamBaseEdge Q ((Q.fixedLaws j).lhs.realize σ) ((Q.fixedLaws j).rhs.realize σ)
  /-- Backward substitution instance of fixed universal law `j : J₀`. -/
  | fixedLawBwd (j : J₀) (σ : Fin (Q.fixedLaws j).arity → L.Term X) :
      ParamBaseEdge Q ((Q.fixedLaws j).rhs.realize σ) ((Q.fixedLaws j).lhs.realize σ)
  /-- Forward substitution instance of parameterized universal law `j : Jᵥ`. -/
  | varLawFwd (j : Jᵥ) (σ : Fin (Q.varLaws j).arity → L.Term X) :
      ParamBaseEdge Q ((Q.varLaws j).lhs.realize σ) ((Q.varLaws j).rhs.realize σ)
  /-- Backward substitution instance of parameterized universal law `j : Jᵥ`. -/
  | varLawBwd (j : Jᵥ) (σ : Fin (Q.varLaws j).arity → L.Term X) :
      ParamBaseEdge Q ((Q.varLaws j).rhs.realize σ) ((Q.varLaws j).lhs.realize σ)
  /-- Forward fixed ground constraint `g : G₀`. -/
  | fixedGroundFwd (g : G₀) : ParamBaseEdge Q (Q.fixedGrounds g).lhs (Q.fixedGrounds g).rhs
  /-- Backward fixed ground constraint `g : G₀`. -/
  | fixedGroundBwd (g : G₀) : ParamBaseEdge Q (Q.fixedGrounds g).rhs (Q.fixedGrounds g).lhs
  /-- Forward parameterized ground constraint `g : Gᵥ`. -/
  | varGroundFwd (g : Gᵥ) : ParamBaseEdge Q (Q.varGrounds g).lhs (Q.varGrounds g).rhs
  /-- Backward parameterized ground constraint `g : Gᵥ`. -/
  | varGroundBwd (g : Gᵥ) : ParamBaseEdge Q (Q.varGrounds g).rhs (Q.varGrounds g).lhs

namespace ParamBaseEdge

section Coeffs
variable {L : Language.{u, v}} {X : Type uX} {k : ℕ} {J₀ Jᵥ G₀ Gᵥ : Type*}
  {Q : ParamPresentation L X k J₀ Jᵥ G₀ Gᵥ}

/-- Budget coefficient vector `β_b ∈ [0, ∞)^k` of a parameterized generating edge. -/
def coeffVec : ∀ {u v : L.Term X}, ParamBaseEdge Q u v → Fin k → ℝ
  | _, _, .gen _ _ | _, _, .diamOne _ _ | _, _, .fixedLawFwd _ _ | _, _, .fixedLawBwd _ _
  | _, _, .fixedGroundFwd _ | _, _, .fixedGroundBwd _ => 0
  | _, _, .varLawFwd j _ | _, _, .varLawBwd j _ => Pi.single (Q.varLaws j).param 1
  | _, _, .varGroundFwd g | _, _, .varGroundBwd g => Pi.single (Q.varGrounds g).param 1

@[simp] theorem coeffVec_nonneg {u v : L.Term X} (b : ParamBaseEdge Q u v) (r : Fin k) :
    0 ≤ b.coeffVec r := by
  cases b <;> simp [coeffVec, Pi.single_apply] <;> split_ifs <;> norm_num
end Coeffs

section CostsAndEquiv
variable {L : Language.{u, v}} {X : Type uX} {k : ℕ} {J₀ Jᵥ G₀ Gᵥ : Type*}
  [PseudoMetricSpace X] {Q : ParamPresentation L X k J₀ Jᵥ G₀ Gᵥ}

/-- Constant cost contribution `c_b ≥ 0` of a parameterized generating edge. -/
def constCost : ∀ {u v : L.Term X}, ParamBaseEdge Q u v → ℝ
  | _, _, .gen x y => dist x y | _, _, .diamOne _ _ => 1
  | _, _, .fixedLawFwd j _ | _, _, .fixedLawBwd j _ => (Q.fixedLaws j).tol
  | _, _, .varLawFwd _ _ | _, _, .varLawBwd _ _
  | _, _, .varGroundFwd _ | _, _, .varGroundBwd _ => 0
  | _, _, .fixedGroundFwd g | _, _, .fixedGroundBwd g => (Q.fixedGrounds g).tol

@[simp] theorem constCost_nonneg {u v : L.Term X} (b : ParamBaseEdge Q u v) : 0 ≤ b.constCost := by
  cases b with
  | gen => exact dist_nonneg | diamOne => exact zero_le_one
  | fixedLawFwd j | fixedLawBwd j => exact (Q.fixedLaws j).tol_nonneg
  | fixedGroundFwd g | fixedGroundBwd g => exact (Q.fixedGrounds g).tol_nonneg
  | _ => exact le_rfl

/-- Affine evaluation cost `b.constCost + ∑ r, b.coeffVec r * ε r` of a generating edge. -/
def evalCost {u v : L.Term X} (b : ParamBaseEdge Q u v) (ε : Fin k → ℝ) : ℝ :=
  b.constCost + ∑ r : Fin k, b.coeffVec r * ε r

theorem evalCost_def {u v : L.Term X} (b : ParamBaseEdge Q u v) (ε : Fin k → ℝ) :
    b.evalCost ε = b.constCost + ∑ r : Fin k, b.coeffVec r * ε r := rfl
@[simp, grind =] theorem evalCost_gen (x y : X) (ε : Fin k → ℝ) :
    (ParamBaseEdge.gen (Q := Q) x y).evalCost ε = dist x y := by
  simp [evalCost, constCost, coeffVec]
@[simp, grind =] theorem evalCost_diamOne (s t : L.Term X) (ε : Fin k → ℝ) :
    (ParamBaseEdge.diamOne (Q := Q) s t).evalCost ε = 1 := by simp [evalCost, constCost, coeffVec]
@[simp, grind =] theorem evalCost_fixedLawFwd (j : J₀)
    (σ : Fin (Q.fixedLaws j).arity → L.Term X) (ε : Fin k → ℝ) :
    (ParamBaseEdge.fixedLawFwd (Q := Q) j σ).evalCost ε = (Q.fixedLaws j).tol := by
  simp [evalCost, constCost, coeffVec]
@[simp, grind =] theorem evalCost_fixedLawBwd (j : J₀)
    (σ : Fin (Q.fixedLaws j).arity → L.Term X) (ε : Fin k → ℝ) :
    (ParamBaseEdge.fixedLawBwd (Q := Q) j σ).evalCost ε = (Q.fixedLaws j).tol := by
  simp [evalCost, constCost, coeffVec]
@[simp, grind =] theorem evalCost_varLawFwd (j : Jᵥ)
    (σ : Fin (Q.varLaws j).arity → L.Term X) (ε : Fin k → ℝ) :
    (ParamBaseEdge.varLawFwd (Q := Q) j σ).evalCost ε = ε (Q.varLaws j).param := by
  simp [evalCost, constCost, coeffVec, Pi.single_apply]
@[simp, grind =] theorem evalCost_varLawBwd (j : Jᵥ)
    (σ : Fin (Q.varLaws j).arity → L.Term X) (ε : Fin k → ℝ) :
    (ParamBaseEdge.varLawBwd (Q := Q) j σ).evalCost ε = ε (Q.varLaws j).param := by
  simp [evalCost, constCost, coeffVec, Pi.single_apply]
@[simp, grind =] theorem evalCost_fixedGroundFwd (g : G₀) (ε : Fin k → ℝ) :
    (ParamBaseEdge.fixedGroundFwd (Q := Q) g).evalCost ε = (Q.fixedGrounds g).tol := by
  simp [evalCost, constCost, coeffVec]
@[simp, grind =] theorem evalCost_fixedGroundBwd (g : G₀) (ε : Fin k → ℝ) :
    (ParamBaseEdge.fixedGroundBwd (Q := Q) g).evalCost ε = (Q.fixedGrounds g).tol := by
  simp [evalCost, constCost, coeffVec]
@[simp, grind =] theorem evalCost_varGroundFwd (g : Gᵥ) (ε : Fin k → ℝ) :
    (ParamBaseEdge.varGroundFwd (Q := Q) g).evalCost ε = ε (Q.varGrounds g).param := by
  simp [evalCost, constCost, coeffVec, Pi.single_apply]
@[simp, grind =] theorem evalCost_varGroundBwd (g : Gᵥ) (ε : Fin k → ℝ) :
    (ParamBaseEdge.varGroundBwd (Q := Q) g).evalCost ε = ε (Q.varGrounds g).param := by
  simp [evalCost, constCost, coeffVec, Pi.single_apply]

/-- Maps a budget-independent generating edge into `BaseEdge (Q.toPresentation ε hε)`. -/
def toBaseEdge (ε : Fin k → ℝ) (hε : ε ∈ nonnegOrthant k) :
    ∀ {u v : L.Term X}, ParamBaseEdge Q u v → BaseEdge (Q.toPresentation ε hε) u v
  | _, _, .gen x y => BaseEdge.gen x y
  | _, _, .diamOne s t => BaseEdge.diamOne s t
  | _, _, .fixedLawFwd j σ => BaseEdge.lawFwd (P := Q.toPresentation ε hε) (Sum.inl j) σ
  | _, _, .fixedLawBwd j σ => BaseEdge.lawBwd (P := Q.toPresentation ε hε) (Sum.inl j) σ
  | _, _, .varLawFwd j σ => BaseEdge.lawFwd (P := Q.toPresentation ε hε) (Sum.inr j) σ
  | _, _, .varLawBwd j σ => BaseEdge.lawBwd (P := Q.toPresentation ε hε) (Sum.inr j) σ
  | _, _, .fixedGroundFwd g => BaseEdge.groundFwd (P := Q.toPresentation ε hε) (Sum.inl g)
  | _, _, .fixedGroundBwd g => BaseEdge.groundBwd (P := Q.toPresentation ε hε) (Sum.inl g)
  | _, _, .varGroundFwd g => BaseEdge.groundFwd (P := Q.toPresentation ε hε) (Sum.inr g)
  | _, _, .varGroundBwd g => BaseEdge.groundBwd (P := Q.toPresentation ε hε) (Sum.inr g)

/-- Inverse map from `BaseEdge (Q.toPresentation ε hε)` to `ParamBaseEdge Q`. -/
def ofBaseEdge (ε : Fin k → ℝ) (hε : ε ∈ nonnegOrthant k) :
    ∀ {u v : L.Term X}, BaseEdge (Q.toPresentation ε hε) u v → ParamBaseEdge Q u v
  | _, _, .gen x y => ParamBaseEdge.gen x y
  | _, _, .diamOne s t => ParamBaseEdge.diamOne s t
  | _, _, .lawFwd (Sum.inl j) σ => ParamBaseEdge.fixedLawFwd (Q := Q) j σ
  | _, _, .lawFwd (Sum.inr j) σ => ParamBaseEdge.varLawFwd (Q := Q) j σ
  | _, _, .lawBwd (Sum.inl j) σ => ParamBaseEdge.fixedLawBwd (Q := Q) j σ
  | _, _, .lawBwd (Sum.inr j) σ => ParamBaseEdge.varLawBwd (Q := Q) j σ
  | _, _, .groundFwd (Sum.inl g) => ParamBaseEdge.fixedGroundFwd (Q := Q) g
  | _, _, .groundFwd (Sum.inr g) => ParamBaseEdge.varGroundFwd (Q := Q) g
  | _, _, .groundBwd (Sum.inl g) => ParamBaseEdge.fixedGroundBwd (Q := Q) g
  | _, _, .groundBwd (Sum.inr g) => ParamBaseEdge.varGroundBwd (Q := Q) g

/-- Canonical bijection between parameterized generating edges and generating edges of
`Q.toPresentation ε hε`. -/
def equivBaseEdge (ε : Fin k → ℝ) (hε : ε ∈ nonnegOrthant k) (u v : L.Term X) :
    ParamBaseEdge Q u v ≃ BaseEdge (Q.toPresentation ε hε) u v where
  toFun := toBaseEdge ε hε
  invFun := ofBaseEdge ε hε
  left_inv b := by cases b <;> rfl
  right_inv b := by
    cases b with
    | gen | diamOne => rfl
    | lawFwd j _ | lawBwd j _ => rcases j with j | j <;> rfl
    | groundFwd g | groundBwd g => rcases g with g | g <;> rfl

@[simp] theorem cost_toBaseEdge (ε : Fin k → ℝ) (hε : ε ∈ nonnegOrthant k) {u v : L.Term X}
    (b : ParamBaseEdge Q u v) : (b.toBaseEdge ε hε).cost = b.evalCost ε := by
  cases b with
  | gen | diamOne => simp [toBaseEdge]
  | fixedLawFwd j σ => simpa [toBaseEdge] using
      BaseEdge.cost_lawFwd (P := Q.toPresentation ε hε) (Sum.inl j) σ
  | varLawFwd j σ => simpa [toBaseEdge] using
      BaseEdge.cost_lawFwd (P := Q.toPresentation ε hε) (Sum.inr j) σ
  | fixedLawBwd j σ => simpa [toBaseEdge] using
      BaseEdge.cost_lawBwd (P := Q.toPresentation ε hε) (Sum.inl j) σ
  | varLawBwd j σ => simpa [toBaseEdge] using
      BaseEdge.cost_lawBwd (P := Q.toPresentation ε hε) (Sum.inr j) σ
  | fixedGroundFwd g => simpa [toBaseEdge] using
      BaseEdge.cost_groundFwd (P := Q.toPresentation ε hε) (Sum.inl g)
  | varGroundFwd g => simpa [toBaseEdge] using
      BaseEdge.cost_groundFwd (P := Q.toPresentation ε hε) (Sum.inr g)
  | fixedGroundBwd g => simpa [toBaseEdge] using
      BaseEdge.cost_groundBwd (P := Q.toPresentation ε hε) (Sum.inl g)
  | varGroundBwd g => simpa [toBaseEdge] using
      BaseEdge.cost_groundBwd (P := Q.toPresentation ε hε) (Sum.inr g)
end CostsAndEquiv
end ParamBaseEdge

/-- Budget-independent elementary edges in the term graph of `Q`, placing a `ParamBaseEdge` inside
a one-hole context `ctx : TermContext L X`. -/
inductive ParamElemEdge {L : Language.{u, v}} {X : Type uX} {k : ℕ}
    {J₀ : Type*} {Jᵥ : Type*} {G₀ : Type*} {Gᵥ : Type*}
    (Q : ParamPresentation L X k J₀ Jᵥ G₀ Gᵥ) : L.Term X → L.Term X → Type _ where
  /-- Contextual image `ctx.plug u ↔ ctx.plug v` of a parameterized generating edge `base`. -/
  | mk (ctx : TermContext L X) {u v : L.Term X} (base : ParamBaseEdge Q u v) :
      ParamElemEdge Q (ctx.plug u) (ctx.plug v)

namespace ParamElemEdge

section Ops
variable {L : Language.{u, v}} {X : Type uX} {k : ℕ} {J₀ Jᵥ G₀ Gᵥ : Type*}
  {Q : ParamPresentation L X k J₀ Jᵥ G₀ Gᵥ}

/-- Embeds a parameterized generating edge into the empty context `TermContext.hole`. -/
def ofBase {u v : L.Term X} (base : ParamBaseEdge Q u v) : ParamElemEdge Q u v := .mk .hole base

/-- Budget coefficient vector of a contextualized parameterized elementary edge. -/
def coeffVec : ∀ {s t : L.Term X}, ParamElemEdge Q s t → Fin k → ℝ
  | _, _, .mk ctx base => fun r ↦ ctx.weight Q.sig * base.coeffVec r

@[simp] theorem coeffVec_nonneg {s t : L.Term X} (e : ParamElemEdge Q s t) (r : Fin k) :
    0 ≤ e.coeffVec r := by
  cases e with | mk ctx base => exact mul_nonneg (ctx.weight_nonneg Q.sig) (base.coeffVec_nonneg r)
end Ops

section CostsAndEquiv
variable {L : Language.{u, v}} {X : Type uX} {k : ℕ} {J₀ Jᵥ G₀ Gᵥ : Type*}
  [PseudoMetricSpace X] {Q : ParamPresentation L X k J₀ Jᵥ G₀ Gᵥ}

/-- Constant cost contribution of a contextualized parameterized elementary edge. -/
def constCost : ∀ {s t : L.Term X}, ParamElemEdge Q s t → ℝ
  | _, _, .mk ctx base => ctx.weight Q.sig * base.constCost

@[simp] theorem constCost_nonneg {s t : L.Term X} (e : ParamElemEdge Q s t) : 0 ≤ e.constCost := by
  cases e with | mk ctx base => exact mul_nonneg (ctx.weight_nonneg Q.sig) base.constCost_nonneg

/-- Affine evaluation cost `e.constCost + ∑ r, e.coeffVec r * ε r` of an elementary edge. -/
def evalCost {s t : L.Term X} (e : ParamElemEdge Q s t) (ε : Fin k → ℝ) : ℝ :=
  e.constCost + ∑ r : Fin k, e.coeffVec r * ε r

theorem evalCost_def {s t : L.Term X} (e : ParamElemEdge Q s t) (ε : Fin k → ℝ) :
    e.evalCost ε = e.constCost + ∑ r : Fin k, e.coeffVec r * ε r := rfl
@[simp, grind =] theorem evalCost_mk (ctx : TermContext L X) {u v : L.Term X}
    (base : ParamBaseEdge Q u v) (ε : Fin k → ℝ) :
    (ParamElemEdge.mk ctx base).evalCost ε = ctx.weight Q.sig * base.evalCost ε := by
  simp only [evalCost, constCost, coeffVec, ParamBaseEdge.evalCost_def, mul_add, mul_assoc,
    Finset.mul_sum]
@[simp, grind =] theorem evalCost_ofBase {u v : L.Term X} (base : ParamBaseEdge Q u v)
    (ε : Fin k → ℝ) : (ofBase base).evalCost ε = base.evalCost ε := by
  simpa [ofBase] using evalCost_mk TermContext.hole base ε

/-- Maps a parameterized elementary edge into `ElemEdge (Q.toPresentation ε hε)`. -/
def toElemEdge (ε : Fin k → ℝ) (hε : ε ∈ nonnegOrthant k) :
    ∀ {s t : L.Term X}, ParamElemEdge Q s t → ElemEdge (Q.toPresentation ε hε) s t
  | _, _, .mk ctx base => .mk ctx (base.toBaseEdge ε hε)

/-- Inverse map from `ElemEdge (Q.toPresentation ε hε)` to `ParamElemEdge Q`. -/
def ofElemEdge (ε : Fin k → ℝ) (hε : ε ∈ nonnegOrthant k) :
    ∀ {s t : L.Term X}, ElemEdge (Q.toPresentation ε hε) s t → ParamElemEdge Q s t
  | _, _, .mk ctx base => .mk ctx (ParamBaseEdge.ofBaseEdge ε hε base)

/-- Canonical bijection between parameterized elementary edges and elementary edges of
`Q.toPresentation ε hε`. -/
def equivElemEdge (ε : Fin k → ℝ) (hε : ε ∈ nonnegOrthant k) (s t : L.Term X) :
    ParamElemEdge Q s t ≃ ElemEdge (Q.toPresentation ε hε) s t where
  toFun := toElemEdge ε hε
  invFun := ofElemEdge ε hε
  left_inv e := by
    cases e with | mk ctx base =>
      exact congrArg (ParamElemEdge.mk ctx) ((ParamBaseEdge.equivBaseEdge ε hε _ _).left_inv base)
  right_inv e := by
    cases e with | mk ctx base =>
      exact congrArg (ElemEdge.mk ctx) ((ParamBaseEdge.equivBaseEdge ε hε _ _).right_inv base)

@[simp] theorem cost_toElemEdge (ε : Fin k → ℝ) (hε : ε ∈ nonnegOrthant k) {s t : L.Term X}
    (e : ParamElemEdge Q s t) : (e.toElemEdge ε hε).cost = e.evalCost ε := by
  cases e; simp [toElemEdge]

end CostsAndEquiv
end ParamElemEdge

/-- Finite undirected paths in the budget-independent term graph of `Q`. -/
inductive ParamPath {L : Language.{u, v}} {X : Type uX} {k : ℕ}
    {J₀ : Type*} {Jᵥ : Type*} {G₀ : Type*} {Gᵥ : Type*}
    (Q : ParamPresentation L X k J₀ Jᵥ G₀ Gᵥ) : L.Term X → L.Term X → Type _ where
  /-- Empty zero-step path from a term to itself. -/
  | nil (t : L.Term X) : ParamPath Q t t
  /-- Prepending a parameterized elementary edge `s ↔ u` onto a path `u ↔ t`. -/
  | cons {s u t : L.Term X} (e : ParamElemEdge Q s u) (rest : ParamPath Q u t) : ParamPath Q s t

namespace ParamPath

section CoeffOps
variable {L : Language.{u, v}} {X : Type uX} {k : ℕ} {J₀ Jᵥ G₀ Gᵥ : Type*}
  {Q : ParamPresentation L X k J₀ Jᵥ G₀ Gᵥ}

/-- Single-edge path in `ParamPath Q`. -/
def single {s t : L.Term X} (e : ParamElemEdge Q s t) : ParamPath Q s t := .cons e (.nil t)

/-- Total budget coefficient vector `β_P ∈ [0, ∞)^k` accumulated along `P`. -/
def coeffVec : ∀ {s t : L.Term X}, ParamPath Q s t → Fin k → ℝ
  | _, _, .nil _ => 0 | _, _, .cons e rest => e.coeffVec + rest.coeffVec

@[simp, grind =] theorem coeffVec_nil (t : L.Term X) :
    (ParamPath.nil (Q := Q) t).coeffVec = 0 := rfl
@[simp, grind =] theorem coeffVec_cons {s u t : L.Term X} (e : ParamElemEdge Q s u)
    (rest : ParamPath Q u t) : (ParamPath.cons e rest).coeffVec = e.coeffVec + rest.coeffVec :=
  rfl
@[simp] theorem coeffVec_nonneg {s t : L.Term X} (P : ParamPath Q s t) (r : Fin k) :
    0 ≤ P.coeffVec r := by
  induction P with | nil => simp | cons e _ ih => exact add_nonneg (e.coeffVec_nonneg r) ih

/-- Every pair of terms is joined by a unit-diameter path in `ParamPath Q s t`. -/
theorem nonempty_paramPath (Q : ParamPresentation L X k J₀ Jᵥ G₀ Gᵥ) (s t : L.Term X) :
    Nonempty (ParamPath Q s t) := ⟨ParamPath.single (ParamElemEdge.ofBase (.diamOne s t))⟩
end CoeffOps

section CostOps
variable {L : Language.{u, v}} {X : Type uX} {k : ℕ} {J₀ Jᵥ G₀ Gᵥ : Type*}
  [PseudoMetricSpace X] {Q : ParamPresentation L X k J₀ Jᵥ G₀ Gᵥ}

/-- Total constant cost `c_P ≥ 0` accumulated along a finite parameterized path `P`. -/
def constCost : ∀ {s t : L.Term X}, ParamPath Q s t → ℝ
  | _, _, .nil _ => 0 | _, _, .cons e rest => e.constCost + rest.constCost

@[simp, grind =] theorem constCost_nil (t : L.Term X) :
    (ParamPath.nil (Q := Q) t).constCost = 0 := rfl
@[simp, grind =] theorem constCost_cons {s u t : L.Term X} (e : ParamElemEdge Q s u)
    (rest : ParamPath Q u t) : (ParamPath.cons e rest).constCost = e.constCost + rest.constCost :=
  rfl
@[simp] theorem constCost_nonneg {s t : L.Term X} (P : ParamPath Q s t) : 0 ≤ P.constCost := by
  induction P with | nil => exact le_rfl | cons e _ ih => exact add_nonneg e.constCost_nonneg ih

/-- Affine path cost `P.constCost + ∑ j : Fin k, P.coeffVec j * ε j` evaluated at budget `ε`. -/
def evalCost {s t : L.Term X} (P : ParamPath Q s t) (ε : Fin k → ℝ) : ℝ :=
  P.constCost + ∑ j : Fin k, P.coeffVec j * ε j

theorem evalCost_def {s t : L.Term X} (P : ParamPath Q s t) (ε : Fin k → ℝ) :
    P.evalCost ε = P.constCost + ∑ j : Fin k, P.coeffVec j * ε j := rfl

/-- Bridge expressing `ParamPath.evalCost` in matrix `dotProduct` form. -/
theorem evalCost_eq_add_dotProduct {s t : L.Term X} (P : ParamPath Q s t) (ε : Fin k → ℝ) :
    P.evalCost ε = P.constCost + dotProduct P.coeffVec ε := rfl
@[simp, grind =] theorem evalCost_nil (t : L.Term X) (ε : Fin k → ℝ) :
    (ParamPath.nil (Q := Q) t).evalCost ε = 0 := by simp [evalCost]
@[simp, grind =] theorem evalCost_cons {s u t : L.Term X} (e : ParamElemEdge Q s u)
    (rest : ParamPath Q u t) (ε : Fin k → ℝ) :
    (ParamPath.cons e rest).evalCost ε = e.evalCost ε + rest.evalCost ε := by
  simp only [evalCost, ParamElemEdge.evalCost_def, constCost_cons, coeffVec_cons, Pi.add_apply,
    add_mul, Finset.sum_add_distrib]
  ring
@[simp, grind =] theorem evalCost_single {s t : L.Term X} (e : ParamElemEdge Q s t)
    (ε : Fin k → ℝ) : (single e).evalCost ε = e.evalCost ε := by simp [single]

/-- Nonnegativity of `ParamPath.evalCost` at any budget vector in `nonnegOrthant k`. -/
theorem evalCost_nonneg {s t : L.Term X} (P : ParamPath Q s t) {ε : Fin k → ℝ}
    (hε : ε ∈ nonnegOrthant k) : 0 ≤ P.evalCost ε :=
  add_nonneg P.constCost_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.coeffVec_nonneg j) (hε j))

/-- Affine linearity of `ParamPath.evalCost` under affine combinations with `a + b = 1`. -/
theorem evalCost_affine_combo {s t : L.Term X} (P : ParamPath Q s t)
    {x y : Fin k → ℝ} {a b : ℝ} (hab : a + b = 1) :
    P.evalCost (a • x + b • y) = a * P.evalCost x + b * P.evalCost y := by
  simp only [evalCost_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : (∑ j : Fin k, P.coeffVec j * (a * x j)) = ∑ j : Fin k, a * (P.coeffVec j * x j) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ j : Fin k, P.coeffVec j * (b * y j)) = ∑ j : Fin k, b * (P.coeffVec j * y j) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  have h0 : P.constCost = a * P.constCost + b * P.constCost := by rw [← add_mul, hab, one_mul]
  conv_lhs => rw [h0]
  rw [h1, h2]; ring

/-- Maps a budget-independent path `ParamPath Q s t` to `TermPath (Q.toPresentation ε hε) s t`. -/
def toTermPath (ε : Fin k → ℝ) (hε : ε ∈ nonnegOrthant k) :
    ∀ {s t : L.Term X}, ParamPath Q s t → TermPath (Q.toPresentation ε hε) s t
  | _, _, .nil t => .nil t | _, _, .cons e rest => .cons (e.toElemEdge ε hε) (rest.toTermPath ε hε)

/-- Inverse map from `TermPath (Q.toPresentation ε hε) s t` to `ParamPath Q s t`. -/
def ofTermPath (ε : Fin k → ℝ) (hε : ε ∈ nonnegOrthant k) :
    ∀ {s t : L.Term X}, TermPath (Q.toPresentation ε hε) s t → ParamPath Q s t
  | _, _, .nil t => .nil t
  | _, _, .cons e rest => .cons (ParamElemEdge.ofElemEdge ε hε e) (ofTermPath ε hε rest)

/-- Canonical bijection between `ParamPath Q s t` and `TermPath (Q.toPresentation ε hε) s t`. -/
def equivTermPath (ε : Fin k → ℝ) (hε : ε ∈ nonnegOrthant k) (s t : L.Term X) :
    ParamPath Q s t ≃ TermPath (Q.toPresentation ε hε) s t where
  toFun := toTermPath ε hε; invFun := ofTermPath ε hε
  left_inv P := by induction P with | nil => rfl | cons e _ ih =>
    have he : ParamElemEdge.ofElemEdge ε hε (e.toElemEdge ε hε) = e :=
      (ParamElemEdge.equivElemEdge ε hε _ _).left_inv e
    exact congrArg₂ ParamPath.cons he ih
  right_inv p := by induction p with | nil => rfl | cons e _ ih =>
    have he : (ParamElemEdge.ofElemEdge ε hε e).toElemEdge ε hε = e :=
      (ParamElemEdge.equivElemEdge ε hε _ _).right_inv e
    exact congrArg₂ TermPath.cons he ih

@[simp] theorem cost_toTermPath (ε : Fin k → ℝ) (hε : ε ∈ nonnegOrthant k) {s t : L.Term X}
    (P : ParamPath Q s t) : (P.toTermPath ε hε).cost = P.evalCost ε := by
  induction P with | nil => simp [toTermPath] | cons e _ ih => simp [toTermPath, ih]
@[simp] theorem evalCost_ofTermPath (ε : Fin k → ℝ) (hε : ε ∈ nonnegOrthant k) {s t : L.Term X}
    (p : TermPath (Q.toPresentation ε hε) s t) : (ofTermPath ε hε p).evalCost ε = p.cost := by
  have hinv : toTermPath ε hε (ofTermPath ε hε p) = p := (equivTermPath ε hε _ _).right_inv p
  rw [← cost_toTermPath ε hε (ofTermPath ε hε p), hinv]

/-- At any budget `ε ∈ nonnegOrthant k`, the range of path costs is bounded below by `0`. -/
theorem bddBelow_range_evalCost (Q : ParamPresentation L X k J₀ Jᵥ G₀ Gᵥ)
    {ε : Fin k → ℝ} (hε : ε ∈ nonnegOrthant k) (s t : L.Term X) :
    BddBelow (Set.range fun P : ParamPath Q s t ↦ P.evalCost ε) :=
  ⟨0, by rintro _ ⟨P, rfl⟩; exact P.evalCost_nonneg hε⟩
end CostOps
end ParamPath

namespace ParamPresentation
variable {L : Language.{u, v}} {X : Type uX} {k : ℕ} {J₀ Jᵥ G₀ Gᵥ : Type*}
  [PseudoMetricSpace X] (Q : ParamPresentation L X k J₀ Jᵥ G₀ Gᵥ)

/-- Infimum of affine path costs `δ_ε(s, t) = inf_{P : s ⇝ t} (c_P + β_P · ε)` over
budget-independent finite paths `ParamPath Q s t`. -/
noncomputable def paramPathDist (ε : Fin k → ℝ) (s t : L.Term X) : ℝ :=
  sInf (Set.range fun P : ParamPath Q s t ↦ P.evalCost ε)

theorem paramPathDist_def (ε : Fin k → ℝ) (s t : L.Term X) :
    Q.paramPathDist ε s t = sInf (Set.range fun P : ParamPath Q s t ↦ P.evalCost ε) := rfl

/-- At every nonnegative budget `ε ∈ nonnegOrthant k`, `Q.paramPathDist ε s t` coincides with
`(Q.toPresentation ε hε).pathDist s t`. -/
theorem paramPathDist_eq_pathDist {ε : Fin k → ℝ} (hε : ε ∈ nonnegOrthant k) (s t : L.Term X) :
    Q.paramPathDist ε s t = (Q.toPresentation ε hε).pathDist s t := by
  rw [paramPathDist_def, QuantPresentation.pathDist_def]; congr 1; ext r; constructor
  · rintro ⟨P, rfl⟩; exact ⟨P.toTermPath ε hε, ParamPath.cost_toTermPath ε hε P⟩
  · rintro ⟨p, rfl⟩; exact ⟨ParamPath.ofTermPath ε hε p, ParamPath.evalCost_ofTermPath ε hε p⟩

/-- Upper bound on `Q.paramPathDist ε s t` by the cost of any finite path at `ε ∈ nonnegOrthant k`.
-/
theorem paramPathDist_le_evalCost {ε : Fin k → ℝ} (hε : ε ∈ nonnegOrthant k) {s t : L.Term X}
    (P : ParamPath Q s t) : Q.paramPathDist ε s t ≤ P.evalCost ε :=
  csInf_le (ParamPath.bddBelow_range_evalCost Q hε s t) ⟨P, rfl⟩

/-- Lower-bound characterization for `Q.paramPathDist ε s t` at `ε ∈ nonnegOrthant k`. -/
theorem le_paramPathDist_iff {ε : Fin k → ℝ} (hε : ε ∈ nonnegOrthant k) {r : ℝ}
    {s t : L.Term X} : r ≤ Q.paramPathDist ε s t ↔ ∀ P : ParamPath Q s t, r ≤ P.evalCost ε :=
  ⟨fun hr P ↦ hr.trans (Q.paramPathDist_le_evalCost hε P), fun h ↦ by
    obtain ⟨P⟩ := ParamPath.nonempty_paramPath Q s t
    exact le_csInf ⟨P.evalCost ε, P, rfl⟩ (by rintro _ ⟨P, rfl⟩; exact h P)⟩

/-- Strict upper-bound characterization for `Q.paramPathDist ε s t` at `ε ∈ nonnegOrthant k`. -/
theorem paramPathDist_lt_iff_exists_path {ε : Fin k → ℝ} (hε : ε ∈ nonnegOrthant k) {r : ℝ}
    {s t : L.Term X} : Q.paramPathDist ε s t < r ↔ ∃ P : ParamPath Q s t, P.evalCost ε < r := by
  obtain ⟨P⟩ := ParamPath.nonempty_paramPath Q s t
  rw [paramPathDist_def,
    csInf_lt_iff (ParamPath.bddBelow_range_evalCost Q hε s t) ⟨P.evalCost ε, P, rfl⟩]
  simp

@[simp] theorem paramPathDist_nonneg {ε : Fin k → ℝ} (hε : ε ∈ nonnegOrthant k) (s t : L.Term X) :
    0 ≤ Q.paramPathDist ε s t := by
  rw [Q.paramPathDist_eq_pathDist hε s t]; exact (Q.toPresentation ε hε).pathDist_nonneg s t

/-- Unit upper bound `Q.paramPathDist ε s t ≤ 1` on `nonnegOrthant k`. -/
theorem paramPathDist_le_one {ε : Fin k → ℝ} (hε : ε ∈ nonnegOrthant k) (s t : L.Term X) :
    Q.paramPathDist ε s t ≤ 1 := by
  rw [Q.paramPathDist_eq_pathDist hε s t]; exact (Q.toPresentation ε hε).pathDist_le_one s t

/-- Coordinatewise monotonicity of `Q.paramPathDist · s t` on the nonnegative orthant. -/
theorem paramPathDist_mono {ε ε' : Fin k → ℝ} (hε : ε ∈ nonnegOrthant k)
    (hε' : ε' ∈ nonnegOrthant k) (hle : ∀ j : Fin k, ε j ≤ ε' j) (s t : L.Term X) :
    Q.paramPathDist ε s t ≤ Q.paramPathDist ε' s t := by
  refine (Q.le_paramPathDist_iff hε').mpr fun P ↦ (Q.paramPathDist_le_evalCost hε P).trans ?_
  simp only [ParamPath.evalCost_def]; gcongr with j _; exacts [P.coeffVec_nonneg j, hle j]

/-- Concavity of `ε ↦ Q.paramPathDist ε s t` on the nonnegative orthant `nonnegOrthant k`. -/
theorem concaveOn_paramPathDist (s t : L.Term X) :
    ConcaveOn ℝ (nonnegOrthant k) (fun ε ↦ Q.paramPathDist ε s t) := by
  refine ⟨convex_nonnegOrthant k, fun ε hε ε' hε' a b ha hb hab ↦ ?_⟩
  have hcomb : a • ε + b • ε' ∈ nonnegOrthant k := convex_nonnegOrthant k hε hε' ha hb hab
  refine (Q.le_paramPathDist_iff hcomb).mpr fun P ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, P.evalCost_affine_combo hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (Q.paramPathDist_le_evalCost hε P) ha)
    (mul_le_mul_of_nonneg_left (Q.paramPathDist_le_evalCost hε' P) hb)

end ParamPresentation
end ParamTermGraph

/-! ### Geometry of Admissible Error Budgets and Semantic Product Model -/

section FeasibleGeometry
namespace ParamPresentation
variable {L : Language.{u, v}} {X : Type uX} {k : ℕ} {J₀ Jᵥ G₀ Gᵥ I : Type*}
  [PseudoMetricSpace X] (Q : ParamPresentation L X k J₀ Jᵥ G₀ Gᵥ)
  (bounds : I → ProtectedBound L X)
/-- The set `ℛ` of nonnegative error budget vectors `ε ∈ [0, ∞)^k` admitting at least one
complete admissible realization `(M, f)` preserving all protected bounds `bounds`. -/
def feasibleBudgets : Set (Fin k → ℝ) :=
  {ε : Fin k → ℝ | ∃ hε : ε ∈ nonnegOrthant k,
    ∃ (M : Type (max u uX)) (_ : MetricSpace M) (_ : L.Structure M) (f : X → M),
      (Q.toPresentation ε hε).IsAdmissibleModel M ∧
      (Q.toPresentation ε hε).IsAdmissibleAssignment f ∧ PreservesBounds bounds f}
theorem feasibleBudgets_def : Q.feasibleBudgets bounds =
    {ε : Fin k → ℝ | ∃ hε : ε ∈ nonnegOrthant k,
      ∃ (M : Type (max u uX)) (_ : MetricSpace M) (_ : L.Structure M) (f : X → M),
        (Q.toPresentation ε hε).IsAdmissibleModel M ∧
        (Q.toPresentation ε hε).IsAdmissibleAssignment f ∧ PreservesBounds bounds f} := rfl
@[simp, grind =] theorem mem_feasibleBudgets_iff {ε : Fin k → ℝ} :
    ε ∈ Q.feasibleBudgets bounds ↔ ∃ hε : ε ∈ nonnegOrthant k,
      ∃ (M : Type (max u uX)) (_ : MetricSpace M) (_ : L.Structure M) (f : X → M),
        (Q.toPresentation ε hε).IsAdmissibleModel M ∧
        (Q.toPresentation ε hε).IsAdmissibleAssignment f ∧ PreservesBounds bounds f := Iff.rfl

/-- Characterization of the feasible budget set `ℛ` via parameterized free path distances. -/
theorem feasibleBudgets_eq_setOf_paramPathDist [Nonempty X] :
    Q.feasibleBudgets bounds =
      {ε ∈ nonnegOrthant k |
        ∀ i : I, (bounds i).sep ≤ Q.paramPathDist ε (bounds i).lhs (bounds i).rhs} := by
  ext ε; simp only [mem_feasibleBudgets_iff, Set.mem_ofPred_eq]; constructor
  · rintro ⟨hε, M, _, _, f, hM, hf, hpres⟩; refine ⟨hε, fun i ↦ ?_⟩
    rw [Q.paramPathDist_eq_pathDist hε]; exact pathDist_ge_of_admissible_preserves hM hf hpres i
  · rintro ⟨hε, hpath⟩
    exact ⟨hε, (exists_admissible_preserving_iff_pathDist (Q.toPresentation ε hε) bounds).mpr
      fun i ↦ by rw [← Q.paramPathDist_eq_pathDist hε]; exact hpath i⟩

/-- Halfspace representation of `ℛ`: intersection of the nonnegative orthant with all closed
affine halfspaces `c_P + β_P · ε ≥ r_i` indexed by protected pairs `i` and finite paths `P`. -/
theorem feasibleBudgets_eq_inter_halfspaces [Nonempty X] :
    Q.feasibleBudgets bounds =
      nonnegOrthant k ∩
        ⋂ (i : I) (P : ParamPath Q (bounds i).lhs (bounds i).rhs),
          {ε : Fin k → ℝ | (bounds i).sep ≤ P.constCost + ∑ j : Fin k, P.coeffVec j * ε j} := by
  rw [Q.feasibleBudgets_eq_setOf_paramPathDist bounds]; ext ε
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hε, hpath⟩ ↦ ⟨hε, fun i P ↦ (Q.le_paramPathDist_iff hε).mp (hpath i) P⟩,
    fun ⟨hε, hhalf⟩ ↦ ⟨hε, fun i ↦ (Q.le_paramPathDist_iff hε).mpr fun P ↦ hhalf i P⟩⟩

/-- The feasible budget region `ℛ` is closed in `Fin k → ℝ`. -/
theorem isClosed_feasibleBudgets [Nonempty X] : IsClosed (Q.feasibleBudgets bounds) := by
  rw [Q.feasibleBudgets_eq_inter_halfspaces bounds]
  exact (isClosed_nonnegOrthant k).inter <| isClosed_iInter fun i ↦ isClosed_iInter fun P ↦
    isClosed_le continuous_const <| continuous_const.add
      (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j))

/-- The feasible budget region `ℛ` is convex in `Fin k → ℝ`. -/
theorem convex_feasibleBudgets [Nonempty X] : Convex ℝ (Q.feasibleBudgets bounds) := by
  rw [Q.feasibleBudgets_eq_setOf_paramPathDist bounds]
  have hEq : {ε ∈ nonnegOrthant k | ∀ i : I, (bounds i).sep ≤ Q.paramPathDist ε (bounds i).lhs
      (bounds i).rhs} = nonnegOrthant k ∩ ⋂ i : I, {ε ∈ nonnegOrthant k |
      (bounds i).sep ≤ Q.paramPathDist ε (bounds i).lhs (bounds i).rhs} := by
    ext ε; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ ⟨h1, h2 i⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ (h2 i).2⟩⟩
  rw [hEq]; exact (convex_nonnegOrthant k).inter
    (convex_iInter fun i ↦ (Q.concaveOn_paramPathDist (bounds i).lhs (bounds i).rhs).convex_ge _)

/-- The feasible budget region `ℛ` is upward closed in `nonnegOrthant k`. -/
theorem mem_feasibleBudgets_of_le [Nonempty X] {ε ε' : Fin k → ℝ}
    (hε : ε ∈ Q.feasibleBudgets bounds) (hε' : ε' ∈ nonnegOrthant k)
    (hle : ∀ j : Fin k, ε j ≤ ε' j) : ε' ∈ Q.feasibleBudgets bounds := by
  rw [Q.feasibleBudgets_eq_setOf_paramPathDist bounds] at hε ⊢
  exact ⟨hε', fun i ↦ (hε.2 i).trans (Q.paramPathDist_mono hε.1 hε' hle _ _)⟩

/-- Finite-path obstruction certificate characterization: a nonnegative budget `ε` is infeasible
if and only if some protected pair `i` admits a finite path `P` with cost `< (bounds i).sep`. -/
theorem not_mem_feasibleBudgets_iff_exists_path_lt [Nonempty X] {ε : Fin k → ℝ}
    (hε : ε ∈ nonnegOrthant k) :
    ε ∉ Q.feasibleBudgets bounds ↔
      ∃ (i : I) (P : ParamPath Q (bounds i).lhs (bounds i).rhs),
        P.constCost + ∑ j : Fin k, P.coeffVec j * ε j < (bounds i).sep := by
  rw [Q.feasibleBudgets_eq_setOf_paramPathDist bounds, Set.mem_ofPred_eq]
  simp only [hε, true_and, not_forall, not_le]
  exact exists_congr fun i ↦ by
    simpa only [ParamPath.evalCost_def] using Q.paramPathDist_lt_iff_exists_path hε

/-- Soundness of a finite-path obstruction certificate in arbitrary universes: if a finite path `P`
for protected pair `i` has cost strictly less than `(bounds i).sep` at `ε`, then no admissible
model `(M, f)` (in any universe) at budget `ε` can preserve `(bounds i)`. -/
theorem obstruction_certificate_sound {ε : Fin k → ℝ} (hε : ε ∈ nonnegOrthant k) {i : I}
    (P : ParamPath Q (bounds i).lhs (bounds i).rhs)
    (hlt : P.constCost + ∑ j : Fin k, P.coeffVec j * ε j < (bounds i).sep)
    {M : Type*} [MetricSpace M] [L.Structure M]
    (hM : (Q.toPresentation ε hε).IsAdmissibleModel M)
    {f : X → M} (hf : (Q.toPresentation ε hε).IsAdmissibleAssignment f) :
    ¬ (bounds i).HoldsAlong f := fun hhold ↦ not_lt_of_ge (calc
  (bounds i).sep ≤ dist ((bounds i).lhs.realize f) ((bounds i).rhs.realize f) := hhold
  _ ≤ (Q.toPresentation ε hε).pathDist (bounds i).lhs (bounds i).rhs :=
    dist_realize_le_pathDist (Q.toPresentation ε hε) hM hf _ _
  _ = Q.paramPathDist ε (bounds i).lhs (bounds i).rhs := (Q.paramPathDist_eq_pathDist hε _ _).symm
  _ ≤ P.evalCost ε := Q.paramPathDist_le_evalCost hε P) hlt
end ParamPresentation

/-- Product carrier `M₁ × M₂` equipped with the `θ`-convex combination metric
`d_θ((x₁, x₂), (y₁, y₂)) = θ * d₁(x₁, y₁) + (1 - θ) * d₂(x₂, y₂)` for `0 < θ < 1` and
coordinatewise `L`-algebra operations. -/
@[ext]
structure ConvexProdCarrier (θ : ℝ) (M₁ : Type w₁) (M₂ : Type w₂) where
  /-- First coordinate in `M₁`. -/
  fst : M₁
  /-- Second coordinate in `M₂`. -/
  snd : M₂

namespace ConvexProdCarrier

section MetricStructure
variable {θ : ℝ} {M₁ : Type w₁} {M₂ : Type w₂}

/-- Distance function `θ * dist x.fst y.fst + (1 - θ) * dist x.snd y.snd`. -/
instance instDist [Dist M₁] [Dist M₂] : Dist (ConvexProdCarrier θ M₁ M₂) where
  dist x y := θ * dist x.fst y.fst + (1 - θ) * dist x.snd y.snd

@[simp, grind =] theorem dist_eq [Dist M₁] [Dist M₂] (x y : ConvexProdCarrier θ M₁ M₂) :
    dist x y = θ * dist x.fst y.fst + (1 - θ) * dist x.snd y.snd := rfl

/-- Metric space structure on `ConvexProdCarrier θ M₁ M₂` for `0 < θ < 1`. -/
noncomputable instance instMetricSpace [MetricSpace M₁] [MetricSpace M₂]
    [Fact (0 < θ)] [Fact (θ < 1)] : MetricSpace (ConvexProdCarrier θ M₁ M₂) where
  dist_self x := by simp
  dist_comm x y := by simp [dist_comm]
  dist_triangle x y z := by
    have hθ₀ : 0 < θ := Fact.out; have hθ₁ : 0 < 1 - θ := sub_pos.mpr Fact.out; simp only [dist_eq]
    linarith [mul_le_mul_of_nonneg_left (dist_triangle x.fst y.fst z.fst) hθ₀.le,
      mul_le_mul_of_nonneg_left (dist_triangle x.snd y.snd z.snd) hθ₁.le]
  eq_of_dist_eq_zero {x y} h := by
    have hθ₀ : 0 < θ := Fact.out; have hθ₁ : 0 < 1 - θ := sub_pos.mpr Fact.out
    simp only [dist_eq] at h
    have h1 : 0 ≤ θ * dist x.fst y.fst := mul_nonneg hθ₀.le dist_nonneg
    have h2 : 0 ≤ (1 - θ) * dist x.snd y.snd := mul_nonneg hθ₁.le dist_nonneg
    exact ConvexProdCarrier.ext
      (eq_of_dist_eq_zero ((mul_eq_zero.mp (by linarith)).resolve_left hθ₀.ne'))
      (eq_of_dist_eq_zero ((mul_eq_zero.mp (by linarith)).resolve_left hθ₁.ne'))

/-- First projection `ConvexProdCarrier.fst` is `θ⁻¹`-Lipschitz for `0 < θ < 1`. -/
theorem lipschitzWith_fst [MetricSpace M₁] [MetricSpace M₂] [Fact (0 < θ)] [Fact (θ < 1)] :
    LipschitzWith ⟨θ⁻¹, inv_nonneg.mpr (Fact.out : 0 < θ).le⟩
      (ConvexProdCarrier.fst : ConvexProdCarrier θ M₁ M₂ → M₁) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hθ₀ : 0 < θ := Fact.out; have hθ₁ : 0 < 1 - θ := sub_pos.mpr Fact.out
    change dist x.fst y.fst ≤ θ⁻¹ * dist x y
    rw [inv_mul_eq_div, le_div_iff₀' hθ₀]
    exact le_add_of_nonneg_right (mul_nonneg hθ₁.le dist_nonneg)

/-- Second projection `ConvexProdCarrier.snd` is `(1 - θ)⁻¹`-Lipschitz for `0 < θ < 1`. -/
theorem lipschitzWith_snd [MetricSpace M₁] [MetricSpace M₂] [Fact (0 < θ)] [Fact (θ < 1)] :
    LipschitzWith ⟨(1 - θ)⁻¹, inv_nonneg.mpr (sub_pos.mpr (Fact.out : θ < 1)).le⟩
      (ConvexProdCarrier.snd : ConvexProdCarrier θ M₁ M₂ → M₂) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hθ₀ : 0 < θ := Fact.out; have hθ₁ : 0 < 1 - θ := sub_pos.mpr Fact.out
    change dist x.snd y.snd ≤ (1 - θ)⁻¹ * dist x y
    rw [inv_mul_eq_div, le_div_iff₀' hθ₁]
    exact le_add_of_nonneg_left (mul_nonneg hθ₀.le dist_nonneg)

/-- Completeness of `ConvexProdCarrier θ M₁ M₂` when `M₁` and `M₂` are complete. -/
instance instCompleteSpace [MetricSpace M₁] [MetricSpace M₂] [CompleteSpace M₁]
    [CompleteSpace M₂] [Fact (0 < θ)] [Fact (θ < 1)] :
    CompleteSpace (ConvexProdCarrier θ M₁ M₂) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨x₁, hx₁⟩ := cauchySeq_tendsto_of_complete (lipschitzWith_fst.cauchySeq_comp hu)
  obtain ⟨x₂, hx₂⟩ := cauchySeq_tendsto_of_complete (lipschitzWith_snd.cauchySeq_comp hu)
  refine ⟨⟨x₁, x₂⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hθ₀ : 0 < θ := Fact.out; have hθ₁ : 0 < 1 - θ := sub_pos.mpr Fact.out
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hx₁ (ε / (2 * θ)) (div_pos hε (by positivity))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hx₂ (ε / (2 * (1 - θ))) (div_pos hε (by positivity))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 : θ * dist (u n).fst x₁ < ε / 2 := (mul_lt_mul_of_pos_left
    (hN₁ n (le_trans (le_max_left _ _) hn)) hθ₀).trans_eq (by field_simp : θ * (ε / (2 * θ)) = _)
  have h2 : (1 - θ) * dist (u n).snd x₂ < ε / 2 := (mul_lt_mul_of_pos_left
    (hN₂ n (le_trans (le_max_right _ _) hn)) hθ₁).trans_eq
    (by field_simp : (1 - θ) * (ε / (2 * (1 - θ))) = _)
  change θ * dist (u n).fst x₁ + (1 - θ) * dist (u n).snd x₂ < ε; linarith

/-- Boundedness of `ConvexProdCarrier θ M₁ M₂` when `M₁` and `M₂` are bounded. -/
instance instBoundedSpace [MetricSpace M₁] [MetricSpace M₂] [BoundedSpace M₁]
    [BoundedSpace M₂] [Fact (0 < θ)] [Fact (θ < 1)] :
    BoundedSpace (ConvexProdCarrier θ M₁ M₂) := by
  obtain ⟨C₁, hC₁⟩ := Metric.boundedSpace_iff.mp (inferInstance : BoundedSpace M₁)
  obtain ⟨C₂, hC₂⟩ := Metric.boundedSpace_iff.mp (inferInstance : BoundedSpace M₂)
  refine Metric.boundedSpace_iff.mpr ⟨θ * C₁ + (1 - θ) * C₂, fun x y ↦ ?_⟩
  have hθ₀ : 0 < θ := Fact.out; have hθ₁ : 0 < 1 - θ := sub_pos.mpr Fact.out
  exact add_le_add (mul_le_mul_of_nonneg_left (hC₁ x.fst y.fst) hθ₀.le)
    (mul_le_mul_of_nonneg_left (hC₂ x.snd y.snd) hθ₁.le)

/-- Pairwise distances in `ConvexProdCarrier θ M₁ M₂` are at most `1` whenever both factors
have pairwise distances at most `1`. -/
theorem dist_le_one [MetricSpace M₁] [MetricSpace M₂] [Fact (0 < θ)] [Fact (θ < 1)]
    (h₁ : ∀ a b : M₁, dist a b ≤ 1) (h₂ : ∀ a b : M₂, dist a b ≤ 1)
    (x y : ConvexProdCarrier θ M₁ M₂) : dist x y ≤ 1 := by
  have hθ₀ : 0 < θ := Fact.out; have hθ₁ : 0 < 1 - θ := sub_pos.mpr Fact.out
  change θ * dist x.fst y.fst + (1 - θ) * dist x.snd y.snd ≤ 1
  linarith [mul_le_mul_of_nonneg_left (h₁ x.fst y.fst) hθ₀.le,
    mul_le_mul_of_nonneg_left (h₂ x.snd y.snd) hθ₁.le]

/-- Diameter bound `diam univ ≤ 1` for `ConvexProdCarrier θ M₁ M₂` when `diam univ ≤ 1` on both
bounded factors. -/
theorem diam_le_one [MetricSpace M₁] [MetricSpace M₂] [BoundedSpace M₁] [BoundedSpace M₂]
    [Fact (0 < θ)] [Fact (θ < 1)] (hd₁ : Metric.diam (Set.univ : Set M₁) ≤ 1)
    (hd₂ : Metric.diam (Set.univ : Set M₂) ≤ 1) :
    Metric.diam (Set.univ : Set (ConvexProdCarrier θ M₁ M₂)) ≤ 1 :=
  Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ dist_le_one
    (fun a b ↦ (Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
      (mem_univ a) (mem_univ b)).trans hd₁)
    (fun a b ↦ (Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
      (mem_univ a) (mem_univ b)).trans hd₂) x y

instance instNonempty [Nonempty M₁] [Nonempty M₂] : Nonempty (ConvexProdCarrier θ M₁ M₂) :=
  ⟨⟨Classical.arbitrary M₁, Classical.arbitrary M₂⟩⟩
end MetricStructure

section AlgebraStructure
variable {L : Language.{u, v}} {θ : ℝ} {M₁ : Type w₁} {M₂ : Type w₂}

/-- Coordinatewise `L`-structure on `ConvexProdCarrier θ M₁ M₂`. -/
instance instStructure [L.Structure M₁] [L.Structure M₂] :
    L.Structure (ConvexProdCarrier θ M₁ M₂) where
  funMap f x := ⟨Structure.funMap f (fun i ↦ (x i).fst), Structure.funMap f (fun i ↦ (x i).snd)⟩
  RelMap r x := Structure.RelMap r (fun i ↦ (x i).fst) ∧ Structure.RelMap r (fun i ↦ (x i).snd)

@[simp, grind =] theorem funMap_eq [L.Structure M₁] [L.Structure M₂] {n : ℕ} (f : L.Functions n)
    (x : Fin n → ConvexProdCarrier θ M₁ M₂) : Structure.funMap (L := L) f x =
      ⟨Structure.funMap f (fun i ↦ (x i).fst), Structure.funMap f (fun i ↦ (x i).snd)⟩ := rfl
@[simp, grind =] theorem fst_realize [L.Structure M₁] [L.Structure M₂] {α : Type*} (t : L.Term α)
    (v : α → ConvexProdCarrier θ M₁ M₂) : (t.realize v).fst = t.realize (fun a ↦ (v a).fst) := by
  induction t with | var => rfl | func _ _ ih => simp [Term.realize_func, ih]
@[simp, grind =] theorem snd_realize [L.Structure M₁] [L.Structure M₂] {α : Type*} (t : L.Term α)
    (v : α → ConvexProdCarrier θ M₁ M₂) : (t.realize v).snd = t.realize (fun a ↦ (v a).snd) := by
  induction t with | var => rfl | func _ _ ih => simp [Term.realize_func, ih]

/-- Weighted algebra instance on `ConvexProdCarrier θ M₁ M₂` induced from `M₁` and `M₂`. -/
instance instIsWeightedAlgebra (S : WeightedSignature L) [MetricSpace M₁] [MetricSpace M₂]
    [L.Structure M₁] [L.Structure M₂] [IsWeightedAlgebra S M₁] [IsWeightedAlgebra S M₂]
    [Fact (0 < θ)] [Fact (θ < 1)] : IsWeightedAlgebra S (ConvexProdCarrier θ M₁ M₂) where
  dist_funMap_le σ u v := by
    have hθ₀ : 0 < θ := Fact.out; have hθ₁ : 0 < 1 - θ := sub_pos.mpr Fact.out
    have h1 := mul_le_mul_of_nonneg_left (IsWeightedAlgebra.dist_funMap_le (S := S) σ
      (fun i ↦ (u i).fst) (fun i ↦ (v i).fst)) hθ₀.le
    have h2 := mul_le_mul_of_nonneg_left (IsWeightedAlgebra.dist_funMap_le (S := S) σ
      (fun i ↦ (u i).snd) (fun i ↦ (v i).snd)) hθ₁.le
    simp only [dist_eq, funMap_eq]
    calc _ ≤ θ * (∑ i, S.weight σ i * dist (u i).fst (v i).fst) +
              (1 - θ) * (∑ i, S.weight σ i * dist (u i).snd (v i).snd) := add_le_add h1 h2
      _ = ∑ i, S.weight σ i * (θ * dist (u i).fst (v i).fst +
            (1 - θ) * dist (u i).snd (v i).snd) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
end AlgebraStructure
section AdmissibilityAndPreservation

/-- Preservation of all protected bounds `bounds` along the paired generator assignment
`x ↦ ⟨f₁ x, f₂ x⟩` into `ConvexProdCarrier θ M₁ M₂`. -/
theorem preservesBounds_pair {L : Language.{u, v}} {X : Type uX} {I : Type*} {θ : ℝ}
    [Fact (0 < θ)] [Fact (θ < 1)] {M₁ : Type w₁} [MetricSpace M₁] [L.Structure M₁]
    {M₂ : Type w₂} [MetricSpace M₂] [L.Structure M₂]
    (bounds : I → ProtectedBound L X) {f₁ : X → M₁} {f₂ : X → M₂}
    (hp₁ : PreservesBounds bounds f₁) (hp₂ : PreservesBounds bounds f₂) :
    PreservesBounds bounds (fun x ↦ (⟨f₁ x, f₂ x⟩ : ConvexProdCarrier θ M₁ M₂)) := by
  have hθ₀ : 0 < θ := Fact.out; have hθ₁ : 0 < 1 - θ := sub_pos.mpr Fact.out
  rw [preservesBounds_iff]; intro i
  have h1 := mul_le_mul_of_nonneg_left (hp₁ i) hθ₀.le
  have h2 := mul_le_mul_of_nonneg_left (hp₂ i) hθ₁.le
  simp only [ProtectedBound.holdsAlong_iff, dist_eq, fst_realize, snd_realize]; linarith

/-- Admissibility of `ConvexProdCarrier θ M₁ M₂` at `θ • ε + (1 - θ) • ε'`. -/
theorem isAdmissibleModel {L : Language.{u, v}} {X : Type uX} {k : ℕ} {J₀ Jᵥ G₀ Gᵥ : Type*}
    (Q : ParamPresentation L X k J₀ Jᵥ G₀ Gᵥ) {θ : ℝ} [Fact (0 < θ)] [Fact (θ < 1)]
    {M₁ : Type w₁} [MetricSpace M₁] [L.Structure M₁]
    {M₂ : Type w₂} [MetricSpace M₂] [L.Structure M₂]
    {ε ε' : Fin k → ℝ} (hε : ε ∈ nonnegOrthant k) (hε' : ε' ∈ nonnegOrthant k)
    (hM₁ : (Q.toPresentation ε hε).IsAdmissibleModel M₁)
    (hM₂ : (Q.toPresentation ε' hε').IsAdmissibleModel M₂) :
    (Q.toPresentation (θ • ε + (1 - θ) • ε')
      (convex_nonnegOrthant k hε hε' (Fact.out : 0 < θ).le
        (sub_nonneg.mpr (Fact.out : θ < 1).le) (add_sub_cancel θ 1))).IsAdmissibleModel
      (ConvexProdCarrier θ M₁ M₂) := by
  have hθ₀ : 0 < θ := Fact.out; have hθ₁ : 0 < 1 - θ := sub_pos.mpr Fact.out
  have hC : CompleteSpace (ConvexProdCarrier θ M₁ M₂) := by
    have : CompleteSpace M₁ := hM₁.1; have : CompleteSpace M₂ := hM₂.1; infer_instance
  have hN : Nonempty (ConvexProdCarrier θ M₁ M₂) := by
    have : Nonempty M₁ := hM₁.2.1; have : Nonempty M₂ := hM₂.2.1; infer_instance
  have hA : IsWeightedAlgebra Q.sig (ConvexProdCarrier θ M₁ M₂) := by
    have : IsWeightedAlgebra Q.sig M₁ := hM₁.2.2.2.2.1
    have : IsWeightedAlgebra Q.sig M₂ := hM₂.2.2.2.2.1; infer_instance
  rw [QuantPresentation.isAdmissibleModel_iff]
  refine isAdmissibleRealization_of_dist_le_one hC hN
    (dist_le_one (dist_le_one_of_isAdmissibleRealization hM₁)
      (dist_le_one_of_isAdmissibleRealization hM₂)) hA fun j ↦ ?_
  rcases j with j₀ | jᵥ
  · rw [ParamPresentation.toPresentation_laws_inl, QuantLaw.holdsIn_iff]; intro u
    have h1 := hM₁.2.2.2.2.2 (Sum.inl j₀) (fun a ↦ (u a).fst)
    have h2 := hM₂.2.2.2.2.2 (Sum.inl j₀) (fun a ↦ (u a).snd)
    simp only [ParamPresentation.toPresentation_laws_inl, dist_eq, fst_realize,
      snd_realize] at h1 h2 ⊢
    linarith [mul_le_mul_of_nonneg_left h1 hθ₀.le, mul_le_mul_of_nonneg_left h2 hθ₁.le]
  · simp only [ParamPresentation.toPresentation_laws_inr, VarQuantLaw.toQuantLaw_arity,
      VarQuantLaw.toQuantLaw_lhs, VarQuantLaw.toQuantLaw_rhs, VarQuantLaw.toQuantLaw_tol,
      QuantLaw.holdsIn_iff]; intro u
    have h1 := hM₁.2.2.2.2.2 (Sum.inr jᵥ) (fun a ↦ (u a).fst)
    have h2 := hM₂.2.2.2.2.2 (Sum.inr jᵥ) (fun a ↦ (u a).snd)
    simp only [ParamPresentation.toPresentation_laws_inr, VarQuantLaw.toQuantLaw_lhs,
      VarQuantLaw.toQuantLaw_rhs, VarQuantLaw.toQuantLaw_tol] at h1 h2
    simp only [dist_eq, fst_realize, snd_realize, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 hθ₀.le) (mul_le_mul_of_nonneg_left h2 hθ₁.le)

/-- Admissibility of the paired generator assignment `x ↦ ⟨f₁ x, f₂ x⟩` into
`ConvexProdCarrier θ M₁ M₂` at budget `θ • ε + (1 - θ) • ε'`. -/
theorem isAdmissibleAssignment_pair {L : Language.{u, v}} {X : Type uX} {k : ℕ}
    {J₀ Jᵥ G₀ Gᵥ : Type*} [PseudoMetricSpace X] (Q : ParamPresentation L X k J₀ Jᵥ G₀ Gᵥ)
    {θ : ℝ} [Fact (0 < θ)] [Fact (θ < 1)] {M₁ : Type w₁} [MetricSpace M₁] [L.Structure M₁]
    {M₂ : Type w₂} [MetricSpace M₂] [L.Structure M₂]
    {ε ε' : Fin k → ℝ} (hε : ε ∈ nonnegOrthant k) (hε' : ε' ∈ nonnegOrthant k)
    {f₁ : X → M₁} {f₂ : X → M₂}
    (hf₁ : (Q.toPresentation ε hε).IsAdmissibleAssignment f₁)
    (hf₂ : (Q.toPresentation ε' hε').IsAdmissibleAssignment f₂) :
    (Q.toPresentation (θ • ε + (1 - θ) • ε') (convex_nonnegOrthant k hε hε' (Fact.out : 0 < θ).le
      (sub_nonneg.mpr (Fact.out : θ < 1).le) (add_sub_cancel θ 1))).IsAdmissibleAssignment
      (fun x ↦ (⟨f₁ x, f₂ x⟩ : ConvexProdCarrier θ M₁ M₂)) := by
  have hθ₀ : 0 < θ := Fact.out; have hθ₁ : 0 < 1 - θ := sub_pos.mpr Fact.out
  refine (QuantPresentation.isAdmissibleAssignment_iff _ _).mpr ⟨fun x y ↦ ?_, fun g ↦ ?_⟩
  · simp only [dist_eq]; linarith [mul_le_mul_of_nonneg_left (hf₁.1 x y) hθ₀.le,
      mul_le_mul_of_nonneg_left (hf₂.1 x y) hθ₁.le]
  · rw [GroundConstraint.holdsAlong_iff]; rcases g with g₀ | gᵥ
    · have h1 := hf₁.2 (Sum.inl g₀); have h2 := hf₂.2 (Sum.inl g₀)
      simp only [ParamPresentation.toPresentation_grounds_inl, GroundConstraint.holdsAlong_iff,
        dist_eq, fst_realize, snd_realize] at h1 h2 ⊢
      linarith [mul_le_mul_of_nonneg_left h1 hθ₀.le, mul_le_mul_of_nonneg_left h2 hθ₁.le]
    · have h1 := hf₁.2 (Sum.inr gᵥ); have h2 := hf₂.2 (Sum.inr gᵥ)
      simp only [ParamPresentation.toPresentation_grounds_inr, GroundConstraint.holdsAlong_iff,
        VarGroundConstraint.toGroundConstraint_lhs, VarGroundConstraint.toGroundConstraint_rhs,
        VarGroundConstraint.toGroundConstraint_tol, dist_eq, fst_realize, snd_realize,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      exact add_le_add (mul_le_mul_of_nonneg_left h1 hθ₀.le) (mul_le_mul_of_nonneg_left h2 hθ₁.le)

/-- Semantic convexity via `ConvexProdCarrier θ M₁ M₂`: given complete admissible models
`M₁, M₂` preserving `bounds` at budgets `ε, ε' ∈ [0, ∞)^k` and `0 < θ < 1`, the product carrier
`ConvexProdCarrier θ M₁ M₂` with paired assignment `x ↦ ⟨f₁ x, f₂ x⟩` is a complete admissible
model preserving `bounds` at budget `θ • ε + (1 - θ) • ε'`. -/
theorem semantic_convexity {L : Language.{u, v}} {X : Type uX} {k : ℕ}
    {J₀ Jᵥ G₀ Gᵥ I : Type*} [PseudoMetricSpace X] (Q : ParamPresentation L X k J₀ Jᵥ G₀ Gᵥ)
    (bounds : I → ProtectedBound L X) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {M₁ : Type w₁} [MetricSpace M₁] [L.Structure M₁]
    {M₂ : Type w₂} [MetricSpace M₂] [L.Structure M₂]
    {ε ε' : Fin k → ℝ} (hε : ε ∈ nonnegOrthant k) (hε' : ε' ∈ nonnegOrthant k)
    (hM₁ : (Q.toPresentation ε hε).IsAdmissibleModel M₁)
    (hM₂ : (Q.toPresentation ε' hε').IsAdmissibleModel M₂)
    {f₁ : X → M₁} {f₂ : X → M₂}
    (hf₁ : (Q.toPresentation ε hε).IsAdmissibleAssignment f₁)
    (hf₂ : (Q.toPresentation ε' hε').IsAdmissibleAssignment f₂)
    (hp₁ : PreservesBounds bounds f₁) (hp₂ : PreservesBounds bounds f₂) :
    let _ : Fact (0 < θ) := ⟨hθ₀⟩; let _ : Fact (θ < 1) := ⟨hθ₁⟩
    (Q.toPresentation (θ • ε + (1 - θ) • ε') (convex_nonnegOrthant k hε hε' hθ₀.le
      (sub_nonneg.mpr hθ₁.le) (add_sub_cancel θ 1))).IsAdmissibleModel
      (ConvexProdCarrier θ M₁ M₂) ∧
    (Q.toPresentation (θ • ε + (1 - θ) • ε') (convex_nonnegOrthant k hε hε' hθ₀.le
      (sub_nonneg.mpr hθ₁.le) (add_sub_cancel θ 1))).IsAdmissibleAssignment
      (fun x ↦ (⟨f₁ x, f₂ x⟩ : ConvexProdCarrier θ M₁ M₂)) ∧
    PreservesBounds bounds (fun x ↦ (⟨f₁ x, f₂ x⟩ : ConvexProdCarrier θ M₁ M₂)) := by
  let _ : Fact (0 < θ) := ⟨hθ₀⟩; let _ : Fact (θ < 1) := ⟨hθ₁⟩
  exact ⟨isAdmissibleModel Q hε hε' hM₁ hM₂,
    isAdmissibleAssignment_pair Q hε hε' hf₁ hf₂, preservesBounds_pair bounds hp₁ hp₂⟩
end AdmissibilityAndPreservation
end ConvexProdCarrier
end FeasibleGeometry

/-! ### Continuity on the Orthant and Interior Lipschitz Stability -/
section ToleranceContinuity
namespace ParamPresentation
variable {L : Language.{u, v}} {X : Type uX} {k : ℕ} {J₀ Jᵥ G₀ Gᵥ : Type*}
  [PseudoMetricSpace X] (Q : ParamPresentation L X k J₀ Jᵥ G₀ Gᵥ)

/-- Global continuity of the parameterized free distance `ε ↦ Q.paramPathDist ε s t` across the
entire nonnegative orthant `[0, ∞)^k`, including boundary points where coordinates vanish. -/
theorem continuousOn_paramPathDist (s t : L.Term X) :
    ContinuousOn (fun ε ↦ Q.paramPathDist ε s t) (nonnegOrthant k) := by
  rw [Metric.continuousOn_iff]; intro ε₀ hε₀ η hη
  obtain ⟨P, hP⟩ := (Q.paramPathDist_lt_iff_exists_path hε₀).mp
    (lt_add_of_pos_right (Q.paramPathDist ε₀ s t) hη)
  have hPcont : Continuous (fun ε : Fin k → ℝ ↦ P.evalCost ε) := continuous_const.add
    (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hPcont.continuousAt
    (Q.paramPathDist ε₀ s t + η - P.evalCost ε₀) (sub_pos.mpr hP)
  let θ : ℝ := 1 - min (1 / 2) (η / 2)
  have hθ₀ : 0 < θ := by linarith [min_le_left (1 / 2 : ℝ) (η / 2)]
  have hθ₁ : θ < 1 := by linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hη)]
  have h1θ_lt : 1 - θ < η := by linarith [min_le_right (1 / 2 : ℝ) (η / 2)]
  let posCoords : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ 0 < ε₀ j
  let δ₂ : ℝ := if hne : posCoords.Nonempty then posCoords.inf' hne fun j ↦ (1 - θ) * ε₀ j else 1
  have hδ₂_pos : 0 < δ₂ := by
    by_cases hne : posCoords.Nonempty
    · simp only [δ₂, hne, ↓reduceDIte, Finset.lt_inf'_iff]
      exact fun j hj ↦ mul_pos (sub_pos.mpr hθ₁) (Finset.mem_filter.mp hj).2
    · simp [δ₂, hne]
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun ε hε hdist ↦ ?_⟩
  have hUpper : Q.paramPathDist ε s t - Q.paramPathDist ε₀ s t < η := by
    have hPε := hδ₁ (hdist.trans_le (min_le_left _ _)); rw [Real.dist_eq] at hPε
    linarith [(abs_lt.mp hPε).2, Q.paramPathDist_le_evalCost hε P]
  have hcoord : ∀ j : Fin k, (θ • ε₀) j ≤ ε j := fun j ↦ by
    rw [Pi.smul_apply, smul_eq_mul]
    rcases (hε₀ j).eq_or_lt with hj0 | hjpos
    · rw [← hj0, mul_zero]; exact hε j
    · have hjmem : j ∈ posCoords := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjpos⟩
      have hδ₂_le : δ₂ ≤ (1 - θ) * ε₀ j := by
        simp only [δ₂, show posCoords.Nonempty from ⟨j, hjmem⟩, ↓reduceDIte]
        exact Finset.inf'_le (fun r ↦ (1 - θ) * ε₀ r) hjmem
      have hcomp : |ε j - ε₀ j| ≤ ‖ε - ε₀‖ :=
        (Real.norm_eq_abs (ε j - ε₀ j)).symm ▸ norm_le_pi_norm (ε - ε₀) j
      have hle1 : ε₀ j - ε j ≤ |ε j - ε₀ j| :=
        (le_abs_self (ε₀ j - ε j)).trans_eq (abs_sub_comm _ _)
      have hdist₂ : dist ε ε₀ < δ₂ := hdist.trans_le (min_le_right _ _)
      rw [dist_eq_norm] at hdist₂; linarith
  have hmono : Q.paramPathDist (θ • ε₀) s t ≤ Q.paramPathDist ε s t :=
    Q.paramPathDist_mono (fun j ↦ mul_nonneg hθ₀.le (hε₀ j)) hε hcoord s t
  have hconc : θ * Q.paramPathDist ε₀ s t + (1 - θ) * Q.paramPathDist 0 s t ≤
      Q.paramPathDist (θ • ε₀) s t := by
    simpa [smul_eq_mul] using (Q.concaveOn_paramPathDist s t).2 hε₀ (zero_mem_nonnegOrthant k)
      hθ₀.le (sub_nonneg.mpr hθ₁.le) (add_sub_cancel θ 1)
  have h0nonneg : 0 ≤ (1 - θ) * Q.paramPathDist 0 s t :=
    mul_nonneg (sub_nonneg.mpr hθ₁.le) (Q.paramPathDist_nonneg (zero_mem_nonnegOrthant k) s t)
  have hle2 : (1 - θ) * Q.paramPathDist ε₀ s t ≤ 1 - θ :=
    mul_le_of_le_one_right (sub_nonneg.mpr hθ₁.le) (Q.paramPathDist_le_one hε₀ s t)
  rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith, hUpper⟩

/-- Subtype continuity of `ε ↦ Q.paramPathDist ε.1 s t` on `nonnegOrthant k`. -/
theorem continuous_paramPathDist_subtype (s t : L.Term X) :
    Continuous (fun ε : nonnegOrthant k ↦ Q.paramPathDist ε.1 s t) :=
  continuousOn_iff_continuous_domRestrict.mp (Q.continuousOn_paramPathDist s t)

/-- Limit stability along any convergent sequence of nonnegative budget vectors. -/
theorem tendsto_paramPathDist_of_tendsto {ε : ℕ → Fin k → ℝ}
    (hmem : ∀ n : ℕ, ε n ∈ nonnegOrthant k) {ε₀ : Fin k → ℝ} (hε₀ : ε₀ ∈ nonnegOrthant k)
    (htend : Tendsto ε atTop (𝓝 ε₀)) (s t : L.Term X) :
    Tendsto (fun n : ℕ ↦ Q.paramPathDist (ε n) s t) atTop (𝓝 (Q.paramPathDist ε₀ s t)) :=
  ((Q.continuousOn_paramPathDist s t).continuousWithinAt hε₀).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend (Eventually.of_forall hmem))

/-- Limit stability along any coordinatewise decreasing sequence of nonnegative budget vectors,
converging to the free distance at the coordinatewise limit `fun j ↦ ⨅ n, ε n j`. -/
theorem tendsto_paramPathDist_of_antitone {ε : ℕ → Fin k → ℝ}
    (hmem : ∀ n : ℕ, ε n ∈ nonnegOrthant k) (hanti : Antitone ε) (s t : L.Term X) :
    Tendsto (fun n : ℕ ↦ Q.paramPathDist (ε n) s t) atTop
      (𝓝 (Q.paramPathDist (fun j ↦ ⨅ n : ℕ, ε n j) s t)) :=
  Q.tendsto_paramPathDist_of_tendsto hmem (fun j ↦ le_ciInf fun n ↦ hmem n j)
    (tendsto_pi_nhds.mpr fun j ↦
      tendsto_atTop_ciInf (fun _ _ hmn ↦ hanti hmn j) ⟨0, by rintro _ ⟨n, rfl⟩; exact hmem n j⟩)
    s t

private lemma paramPathDist_sub_le_of_pos {ε ε' : Fin k → ℝ} {h : ℝ} (hh : 0 < h)
    (hε : ∀ j : Fin k, h ≤ ε j) (hε' : ∀ j : Fin k, h ≤ ε' j) (s t : L.Term X) :
    Q.paramPathDist ε' s t - Q.paramPathDist ε s t ≤ h⁻¹ * ‖ε - ε'‖ := by
  have hmem : ε ∈ nonnegOrthant k := fun j ↦ hh.le.trans (hε j)
  have hmem' : ε' ∈ nonnegOrthant k := fun j ↦ hh.le.trans (hε' j)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hden_pos : 0 < 2 * (1 + ‖ε - ε'‖ / h) := by positivity
  let ξ : ℝ := η / (2 * (1 + ‖ε - ε'‖ / h))
  obtain ⟨P, hP⟩ := (Q.paramPathDist_lt_iff_exists_path hmem).mp
    (lt_add_of_pos_right (Q.paramPathDist ε s t) (div_pos hη hden_pos))
  have hsum_coeff : h * (∑ j : Fin k, P.coeffVec j) ≤ 1 + ξ := calc
    h * (∑ j : Fin k, P.coeffVec j) = ∑ j : Fin k, P.coeffVec j * h := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm h _
    _ ≤ ∑ j : Fin k, P.coeffVec j * ε j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hε j) (P.coeffVec_nonneg j)
    _ ≤ P.evalCost ε := le_add_of_nonneg_left P.constCost_nonneg
    _ ≤ 1 + ξ := by linarith [Q.paramPathDist_le_one hmem s t]
  have hsum_le : ∑ j : Fin k, P.coeffVec j ≤ (1 + ξ) / h := (le_div_iff₀' hh).mpr hsum_coeff
  have hdiff_eval : P.evalCost ε' - P.evalCost ε ≤ ((1 + ξ) / h) * ‖ε - ε'‖ := by
    have hsub : P.evalCost ε' - P.evalCost ε = ∑ j : Fin k, P.coeffVec j * (ε' j - ε j) := by
      simp only [ParamPath.evalCost_def, mul_sub, Finset.sum_sub_distrib]; ring
    rw [hsub]
    calc ∑ j : Fin k, P.coeffVec j * (ε' j - ε j) ≤ ∑ j : Fin k, P.coeffVec j * ‖ε - ε'‖ := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (P.coeffVec_nonneg j)
          have hcomp : |ε' j - ε j| ≤ ‖ε' - ε‖ := by
            rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (ε' - ε) j
          rw [norm_sub_rev] at hcomp; exact (le_abs_self _).trans hcomp
      _ = (∑ j : Fin k, P.coeffVec j) * ‖ε - ε'‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ ((1 + ξ) / h) * ‖ε - ε'‖ := mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)
  have h1 := Q.paramPathDist_le_evalCost hmem' P
  have h2 : ξ + ((1 + ξ) / h) * ‖ε - ε'‖ = h⁻¹ * ‖ε - ε'‖ + ξ * (1 + ‖ε - ε'‖ / h) := by
    field_simp; ring
  have hξ_prod : ξ * (1 + ‖ε - ε'‖ / h) = η / 2 := by
    have hne : 1 + ‖ε - ε'‖ / h ≠ 0 := by positivity
    dsimp [ξ]; field_simp
  linarith

/-- Interior Lipschitz bound on `[h, ∞)^k`: when all coordinates of `ε` and `ε'` are at least
`h > 0`, `|Q.paramPathDist ε s t - Q.paramPathDist ε' s t| ≤ h⁻¹ * ‖ε - ε'‖`. -/
theorem abs_paramPathDist_sub_le {ε ε' : Fin k → ℝ} {h : ℝ} (hh : 0 < h)
    (hε : ∀ j : Fin k, h ≤ ε j) (hε' : ∀ j : Fin k, h ≤ ε' j) (s t : L.Term X) :
    |Q.paramPathDist ε s t - Q.paramPathDist ε' s t| ≤ h⁻¹ * ‖ε - ε'‖ :=
  abs_le.mpr ⟨by linarith [paramPathDist_sub_le_of_pos Q hh hε hε' s t],
    by have h2 := paramPathDist_sub_le_of_pos Q hh hε' hε s t; rw [norm_sub_rev] at h2; linarith⟩
end ParamPresentation
end ToleranceContinuity

/-! ### Two-Point Single-Ground Example and Fixed-Resolution Finite-Fragment Principle -/

section ExamplesAndFragments

/-- Two-point discrete metric space `{false, true}` of distance `1` between distinct points. -/
@[ext]
structure TwoPtUnit where
  /-- Constructs a point of `TwoPtUnit` from a Boolean label. -/
  ofBool ::
  /-- Boolean coordinate identifying the two generators `false` (`p`) and `true` (`q`). -/
  toBool : Bool

namespace TwoPtUnit
instance instDecidableEq : DecidableEq TwoPtUnit :=
  fun a b ↦ decidable_of_iff (a.toBool = b.toBool) TwoPtUnit.ext_iff.symm
instance instInhabited : Inhabited TwoPtUnit := ⟨ofBool false⟩

/-- Discrete metric space structure on `TwoPtUnit` with unit distance between `false` and
`true`. -/
instance instMetricSpace : MetricSpace TwoPtUnit where
  dist a b := if a.toBool = b.toBool then 0 else 1
  dist_self a := by simp
  dist_comm a b := by by_cases h : a.toBool = b.toBool <;> simp [h, eq_comm]
  dist_triangle a b c := by cases a.toBool <;> cases b.toBool <;> cases c.toBool <;> norm_num
  eq_of_dist_eq_zero {a b} h := by
    by_cases hab : a.toBool = b.toBool; · exact TwoPtUnit.ext hab
    · simp [hab] at h

@[simp, grind =] theorem dist_eq (a b : TwoPtUnit) :
    dist a b = if a.toBool = b.toBool then 0 else 1 := rfl
private lemma dist_ofBool_false_true : dist (ofBool false) (ofBool true) = 1 := by simp
end TwoPtUnit

/-- Parameterized presentation on `TwoPtUnit` over `Language.empty` (no operations) with one
variable ground constraint `d(ofBool false, ofBool true) ≤ γ` controlled by budget coordinate `0`
in `[0, ∞)^1`. -/
def oneGroundParamPres :
    ParamPresentation Language.empty TwoPtUnit 1 Empty Empty Empty Unit where
  sig := ⟨fun σ ↦ Empty.elim σ, fun σ ↦ Empty.elim σ⟩
  fixedLaws := Empty.elim; varLaws := Empty.elim
  fixedGrounds := Empty.elim
  varGrounds := fun _ ↦ ⟨Term.var (.ofBool false), Term.var (.ofBool true), 0⟩

private lemma oneGround_termContext_eq_hole (C : TermContext Language.empty TwoPtUnit) :
    C = TermContext.hole := by cases C with | hole => rfl | step σ _ _ _ => exact Empty.elim σ

private lemma oneGround_elemEdge_ge_min {γ : ℝ}
    {s t : Language.empty.Term TwoPtUnit} (hne : s ≠ t)
    (e : ParamElemEdge oneGroundParamPres s t) : min 1 γ ≤ e.evalCost (fun _ ↦ γ) := by
  cases e with | mk ctx base =>
    obtain rfl := oneGround_termContext_eq_hole ctx
    rw [ParamElemEdge.evalCost_mk, TermContext.weight_hole, one_mul]
    rw [TermContext.plug_hole, TermContext.plug_hole] at hne
    cases base with
    | gen x y =>
      simp [show x.toBool ≠ y.toBool from fun h ↦ hne (congrArg Term.var (TwoPtUnit.ext h))]
    | diamOne | varGroundFwd | varGroundBwd => simp
    | fixedLawFwd j _ | fixedLawBwd j _ | fixedGroundFwd j | fixedGroundBwd j
    | varLawFwd j _ | varLawBwd j _ => exact Empty.elim j

private lemma oneGround_path_ge_min {γ : ℝ} (hγ : 0 ≤ γ)
    {s t : Language.empty.Term TwoPtUnit} (P : ParamPath oneGroundParamPres s t) :
    s ≠ t → min 1 γ ≤ P.evalCost (fun _ ↦ γ) := by
  induction P with
  | nil => exact fun h ↦ absurd rfl h
  | @cons s u t e rest ih =>
    intro hne; have hε : (fun _ : Fin 1 ↦ γ) ∈ nonnegOrthant 1 := fun _ ↦ hγ
    by_cases hsu : s = u
    · have he0 : 0 ≤ e.evalCost (fun _ ↦ γ) :=
        ((ParamPath.single e).evalCost_nonneg hε).trans_eq (ParamPath.evalCost_single e _)
      rw [ParamPath.evalCost_cons]; linarith [ih (hsu ▸ hne)]
    · rw [ParamPath.evalCost_cons]
      linarith [oneGround_elemEdge_ge_min (γ := γ) hsu e, rest.evalCost_nonneg hε]

/-- Exact free distance formula for the single-ground-constraint two-point example:
`δ_γ(false, true) = min 1 γ` for every `γ ≥ 0`. -/
theorem oneGroundParamPres_paramPathDist_eq_min {γ : ℝ} (hγ : 0 ≤ γ) :
    oneGroundParamPres.paramPathDist (fun _ ↦ γ)
      (Term.var (.ofBool false)) (Term.var (.ofBool true)) = min 1 γ := by
  have hε : (fun _ : Fin 1 ↦ γ) ∈ nonnegOrthant 1 := fun _ ↦ hγ
  refine le_antisymm (le_min (oneGroundParamPres.paramPathDist_le_one hε _ _) ?_) ?_
  · simpa [oneGroundParamPres] using oneGroundParamPres.paramPathDist_le_evalCost hε
      (ParamPath.single (.ofBase (.varGroundFwd (Q := oneGroundParamPres) ())))
  · exact (oneGroundParamPres.le_paramPathDist_iff hε).mpr fun P ↦ oneGround_path_ge_min hγ P
      fun h ↦ absurd (congrArg TwoPtUnit.toBool (Term.var_injective h)) (by decide)

/-- Preservation threshold for the single-ground-constraint two-point example: for `0 < r ≤ 1`,
preserving `d(false, true) ≥ r` is feasible at budget `γ` if and only if `r ≤ γ`. -/
theorem mem_feasibleBudgets_oneGroundParamPres_iff {r γ : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    (fun _ : Fin 1 ↦ γ) ∈
        oneGroundParamPres.feasibleBudgets
          (fun _ : Unit ↦
            ⟨Term.var (TwoPtUnit.ofBool false), Term.var (TwoPtUnit.ofBool true), r, hr₀.le⟩) ↔
      r ≤ γ := by
  rw [oneGroundParamPres.feasibleBudgets_eq_setOf_paramPathDist, Set.mem_ofPred_eq]; constructor
  · rintro ⟨hε, hpath⟩
    have h0 := hpath (); rw [oneGroundParamPres_paramPathDist_eq_min (hε 0)] at h0
    exact le_trans h0 (min_le_right 1 γ)
  · intro hrγ; refine ⟨fun _ ↦ hr₀.le.trans hrγ, fun _ ↦ ?_⟩
    rw [oneGroundParamPres_paramPathDist_eq_min (hr₀.le.trans hrγ)]; exact le_min hr₁ hrγ

/-- When `0 ≤ γ < r`, the single ground edge in `oneGroundParamPres` already witnesses the
finite-path obstruction certificate refuting `d(false, true) ≥ r`. -/
theorem oneGroundParamPres_obstruction_edge {r γ : ℝ} (hγ : 0 ≤ γ) (hlt : γ < r) :
    ∃ P : ParamPath oneGroundParamPres
        (Term.var (TwoPtUnit.ofBool false)) (Term.var (TwoPtUnit.ofBool true)),
      P.constCost + ∑ j : Fin 1, P.coeffVec j * γ < r := by
  let e : ParamElemEdge oneGroundParamPres
      (Term.var (TwoPtUnit.ofBool false)) (Term.var (TwoPtUnit.ofBool true)) :=
    ParamElemEdge.ofBase (.varGroundFwd (Q := oneGroundParamPres) ())
  refine ⟨ParamPath.single e, ?_⟩
  have hev := ParamPath.evalCost_single e (fun _ : Fin 1 ↦ γ)
  have he0 : e.evalCost (fun _ : Fin 1 ↦ γ) = γ := by simp [e, oneGroundParamPres]
  have hγ_nonneg := hγ; rw [ParamPath.evalCost_def] at hev; linarith
section FiniteFragments
variable {L : Language.{u, v}} {X : Type uX} {J : Type uJ} {Γ : Type*} [PseudoMetricSpace X]
private abbrev fullPres (sig : WeightedSignature L) (laws : J → QuantLaw L)
    (grounds : Γ → GroundConstraint L X) : QuantPresentation L X J Γ :=
  { sig := sig, laws := laws, grounds := grounds }
private abbrev fragPres (sig : WeightedSignature L) (laws : J → QuantLaw L)
    (grounds : Γ → GroundConstraint L X) (F : Finset Γ) : QuantPresentation L X J F :=
  { sig := sig, laws := laws, grounds := fun g : F ↦ grounds g.1 }
private def baseGrounds {P : QuantPresentation L X J Γ} :
    ∀ {u v : L.Term X}, BaseEdge P u v → Finset Γ
  | _, _, .gen _ _ | _, _, .diamOne _ _ | _, _, .lawFwd _ _ | _, _, .lawBwd _ _ => ∅
  | _, _, .groundFwd g | _, _, .groundBwd g => {g}
private def pathGrounds [DecidableEq Γ] {P : QuantPresentation L X J Γ} :
    ∀ {s t : L.Term X}, TermPath P s t → Finset Γ
  | _, _, .nil _ => ∅
  | _, _, .cons (.mk _ base) rest => baseGrounds base ∪ pathGrounds rest
section Lift
variable {sig : WeightedSignature L} {laws : J → QuantLaw L}
  {grounds : Γ → GroundConstraint L X} {F : Finset Γ}
private def liftBaseEdge : ∀ {u v : L.Term X} (b : BaseEdge (fullPres sig laws grounds) u v),
    baseGrounds b ⊆ F → BaseEdge (fragPres sig laws grounds F) u v
  | _, _, .gen x y, _ => BaseEdge.gen x y | _, _, .diamOne s t, _ => BaseEdge.diamOne s t
  | _, _, .lawFwd j σ, _ => BaseEdge.lawFwd (P := fragPres sig laws grounds F) j σ
  | _, _, .lawBwd j σ, _ => BaseEdge.lawBwd (P := fragPres sig laws grounds F) j σ
  | _, _, .groundFwd g, hg =>
    BaseEdge.groundFwd (P := fragPres sig laws grounds F) ⟨g, hg (Finset.mem_singleton_self g)⟩
  | _, _, .groundBwd g, hg =>
    BaseEdge.groundBwd (P := fragPres sig laws grounds F) ⟨g, hg (Finset.mem_singleton_self g)⟩
private lemma cost_liftBaseEdge {u v : L.Term X} (b : BaseEdge (fullPres sig laws grounds) u v)
    (hb : baseGrounds b ⊆ F) : (liftBaseEdge b hb).cost = b.cost := by
  cases b <;> simp [liftBaseEdge]
private def liftTermPath [DecidableEq Γ] :
    ∀ {s t : L.Term X} (p : TermPath (fullPres sig laws grounds) s t),
      pathGrounds p ⊆ F → TermPath (fragPres sig laws grounds F) s t
  | _, _, .nil t, _ => .nil t
  | _, _, .cons (.mk ctx base) rest, hp => by
    dsimp only [pathGrounds] at hp
    exact .cons (.mk ctx (liftBaseEdge base (Finset.union_subset_left hp)))
      (liftTermPath rest (Finset.union_subset_right hp))
private lemma cost_liftTermPath [DecidableEq Γ] :
    ∀ {s t : L.Term X} (p : TermPath (fullPres sig laws grounds) s t)
      (hp : pathGrounds p ⊆ F), (liftTermPath p hp).cost = p.cost
  | _, _, .nil _, _ => by simp [liftTermPath]
  | _, _, .cons (.mk ctx base) rest, hp => by
    dsimp only [pathGrounds] at hp
    simp only [liftTermPath, TermPath.cost_cons, ElemEdge.cost_mk,
      cost_liftBaseEdge base (Finset.union_subset_left hp),
      cost_liftTermPath rest (Finset.union_subset_right hp)]
end Lift
end FiniteFragments

/-- Fixed-resolution finite-fragment principle: if every finite subcollection `F : Finset Γ` of
ground constraints admits a complete admissible realization preserving `bounds`, then the full
collection of ground constraints admits a complete admissible realization preserving `bounds`. -/
theorem exists_admissible_preserving_of_finite_fragments
    {L : Language.{u, v}} {X : Type uX} {J : Type uJ} {Γ : Type*} {I : Type uI}
    [PseudoMetricSpace X] [Nonempty X]
    (sig : WeightedSignature L) (laws : J → QuantLaw L) (grounds : Γ → GroundConstraint L X)
    (bounds : I → ProtectedBound L X)
    (hfrag : ∀ F : Finset Γ,
      ∃ (M : Type w) (_ : MetricSpace M) (_ : L.Structure M) (f : X → M),
    ({ sig := sig, laws := laws, grounds := fun g : F ↦ grounds g.1 } :
        QuantPresentation L X J F).IsAdmissibleModel M ∧
      ({ sig := sig, laws := laws, grounds := fun g : F ↦ grounds g.1 } :
        QuantPresentation L X J F).IsAdmissibleAssignment f ∧ PreservesBounds bounds f) :
    ∃ (M : Type (max u uX)) (_ : MetricSpace M) (_ : L.Structure M) (f : X → M),
      ({ sig := sig, laws := laws, grounds := grounds } :
        QuantPresentation L X J Γ).IsAdmissibleModel M ∧
      ({ sig := sig, laws := laws, grounds := grounds } :
        QuantPresentation L X J Γ).IsAdmissibleAssignment f ∧ PreservesBounds bounds f := by
  classical
  refine (exists_admissible_preserving_iff_pathDist (fullPres sig laws grounds) bounds).mpr
    fun i ↦ by_contra fun hlt ↦ ?_
  obtain ⟨p, hp⟩ := (fullPres sig laws grounds).pathDist_lt_iff_exists_path.mp (not_le.mp hlt)
  obtain ⟨M, _, _, f, hM, hf, hpres⟩ := hfrag (pathGrounds p)
  have hge := pathDist_ge_of_admissible_preserves hM hf hpres i
  have hle : (fragPres sig laws grounds (pathGrounds p)).pathDist (bounds i).lhs (bounds i).rhs ≤
      (liftTermPath p Finset.Subset.rfl).cost :=
    (fragPres sig laws grounds (pathGrounds p)).pathDist_le_cost (liftTermPath p Finset.Subset.rfl)
  rw [cost_liftTermPath p Finset.Subset.rfl] at hle; linarith
end ExamplesAndFragments
end Papers.arxiv_2610_24927
