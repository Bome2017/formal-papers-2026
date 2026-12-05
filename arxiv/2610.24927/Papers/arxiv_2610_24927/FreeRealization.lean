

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

public import PaperLib.ModelTheory.UniversalAlgebra.TermAlgebra
public import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Algebra.BigOperators.Fin
/-!
# Quantitative Algebraic Specifications and Free Metric Realizations

Formalization of Section 2 (`\label{sec:preliminaries}`) of Daksh Pandey,
*Metric preservation under approximate algebraic laws* (`arXiv:2610.24927v1`), in
`namespace Papers.arxiv_2610_24927`, over Mathlib's first-order languages, terms, structures,
homomorphisms, pseudometric/metric spaces, separation quotients, and Hausdorff metric completions.

## Main declarations

- `WeightedSignature`, `IsWeightedAlgebra`, `IsWeightedAlgebra.uniformContinuous_funMap`,
  `IsWeightedAlgebra.uniformContinuous_realize`, `IsWeightedAlgebra.continuous_realize`:
  weighted signatures, metric algebras, and uniform continuity of operations and terms.
- `QuantLaw`, `QuantLaw.HoldsIn`, `GroundConstraint`, `GroundConstraint.HoldsAlong`,
  `QuantPresentation`: universal quantitative laws, ground constraints, and presentations.
- `IsAdmissibleRealization`, `QuantPresentation.IsAdmissibleModel`,
  `QuantPresentation.IsAdmissibleAssignment`: admissible realizations and generator assignments.
- `TermContext`, `BaseEdge`, `ElemEdge`, `TermPath`, `QuantPresentation.pathDist`: one-hole
  contexts, weighted term graph, and finite-path infimum pseudodistance.
- `QuantPresentation.pathDist_self`, `pathDist_comm`, `pathDist_triangle`, `pathDist_le_one`,
  `pathDist_func_le`, `pathDist_var_le`, `pathDist_law_le`, `pathDist_ground_le`, `TermSpace`,
  `le_pathDist_of_compatible`, `dist_le_pathDist_of_pseudoMetric`: term pseudometric and
  maximality.
- `TermQuot`, `FreeRealization`, `freeTermCoe`, `freeEta`, `isAdmissibleModel_freeRealization`,
  `isAdmissibleAssignment_freeEta`, `dist_realize_le_pathDist`, `freeLift`,
  `existsUnique_nonexpansive_hom`, `existsUnique_lipschitzWith_hom`: metric quotient, free
  realization, and universal property.
- `QuantPresentation.pathDist_eq_sSup_admissible`,
  `freeRealization_attains_semantic_distances`: exact semantic distances and attainment.

## Source correspondence

- `main.tex` (`arXiv:2610.24927v1`), Section 2 (`\label{sec:preliminaries}`):
  - `\label{eq:weighted-operations}`: `WeightedSignature`, `IsWeightedAlgebra`,
    `IsWeightedAlgebra.uniformContinuous_funMap`.
  - `\label{eq:quant-law}`: `QuantLaw`, `QuantLaw.HoldsIn`, `GroundConstraint`,
    `GroundConstraint.HoldsAlong`, `QuantPresentation`.
  - `\label{def:admissible}`: `IsAdmissibleRealization`,
    `dist_le_one_of_isAdmissibleRealization`, `isAdmissibleRealization_of_dist_le_one`,
    `QuantPresentation.IsAdmissibleModel`, `QuantPresentation.IsAdmissibleAssignment`.
  - `\label{eq:context-bound}`: `TermContext`, `TermContext.dist_evalContext_le`.
  - `\label{eq:path-distance}`: `BaseEdge`, `ElemEdge`, `TermPath`, `QuantPresentation.pathDist`.
  - `\label{thm:largest-pseudometric}` & `\label{eq:unit-contracts}`: `pathDist_self`,
    `pathDist_comm`, `pathDist_triangle`, `pathDist_le_one`, `pathDist_func_le`,
    `pathDist_var_le`, `pathDist_law_le`, `pathDist_ground_le`, `TermSpace`,
    `le_pathDist_of_compatible`, `dist_le_pathDist_of_pseudoMetric`.
  - `\label{thm:free-realization}` & `\label{eq:evaluation-contracts}`: `TermQuot`,
    `FreeRealization`, `freeTermCoe`, `freeEta`, `isAdmissibleModel_freeRealization`,
    `isAdmissibleAssignment_freeEta`, `dist_realize_le_pathDist`, `freeLift`,
    `existsUnique_nonexpansive_hom`, `existsUnique_lipschitzWith_hom`.
  - `\label{cor:semantic-distances}`: `QuantPresentation.pathDist_eq_sSup_admissible`,
    `freeRealization_attains_semantic_distances`.
-/

@[expose] public section

universe u v uX uJ uG

open Filter FirstOrder FirstOrder.Language Set
open scoped Uniformity

namespace Papers.arxiv_2610_24927

/-! ### Weighted Signatures, Metric Algebras, and Quantitative Specifications -/

/-- A finitary algebraic signature `L` equipped with nonnegative coordinate Lipschitz weights
`w_{σ, i} ≥ 0` for each `n`-ary function symbol `σ : L.Functions n` and coordinate `i : Fin n`. -/
@[ext]
structure WeightedSignature (L : Language.{u, v}) where
  /-- Coordinate weight assigned to argument `i` of function symbol `σ`. -/
  weight : ∀ {n : ℕ}, L.Functions n → Fin n → ℝ
  /-- Nonnegativity of every coordinate weight. -/
  weight_nonneg : ∀ {n : ℕ} (σ : L.Functions n) (i : Fin n), 0 ≤ weight σ i

section WeightedAlgebras

private lemma uniformContinuous_of_weighted_bound {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (f : (Fin n → α) → β)
    (hf : ∀ u v : Fin n → α, dist (f u) (f v) ≤ ∑ i : Fin n, w i * dist (u i) (v i)) :
    UniformContinuous f := by
  rw [UniformContinuous, Metric.uniformity_basis_dist.tendsto_right_iff]
  intro ε hε
  let W : ℝ := (∑ i : Fin n, w i) + 1
  have hWpos : 0 < W := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ hw i) zero_lt_one
  have hδpos : 0 < ε / W := div_pos hε hWpos
  rw [Pi.uniformity]
  have hmem :
      (⋂ i : Fin n, (fun p : (Fin n → α) × (Fin n → α) ↦ (p.1 i, p.2 i)) ⁻¹'
        { q : α × α | dist q.1 q.2 < ε / W }) ∈
        ⨅ i : Fin n, Filter.comap (fun p : (Fin n → α) × (Fin n → α) ↦ (p.1 i, p.2 i)) (𝓤 α) :=
    Filter.iInter_mem.mpr fun i ↦
      Filter.mem_iInf_of_mem i (Filter.preimage_mem_comap (Metric.dist_mem_uniformity hδpos))
  refine Filter.mem_of_superset hmem ?_
  rintro ⟨u, v⟩ huv
  simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq] at huv
  have hle : dist (f u) (f v) ≤ (∑ i : Fin n, w i) * (ε / W) := by
    refine (hf u v).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (huv i).le (hw i)
  have hlt : (∑ i : Fin n, w i) * (ε / W) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hWpos]; nlinarith
  exact hle.trans_lt hlt

/-- A metric `L`-algebra whose `n`-ary operations satisfy the coordinatewise weighted Lipschitz
estimate with respect to `S : WeightedSignature L`. -/
class IsWeightedAlgebra {L : Language.{u, v}} (S : WeightedSignature L) (M : Type*)
    [PseudoMetricSpace M] [L.Structure M] : Prop where
  /-- Coordinatewise weighted Lipschitz inequality for every `n`-ary operation symbol `σ`. -/
  dist_funMap_le : ∀ {n : ℕ} (σ : L.Functions n) (u v : Fin n → M),
    dist (Structure.funMap σ u) (Structure.funMap σ v) ≤
      ∑ i : Fin n, S.weight σ i * dist (u i) (v i)

/-- Definitional characterization of `IsWeightedAlgebra S M`. -/
theorem isWeightedAlgebra_def {L : Language.{u, v}} (S : WeightedSignature L) (M : Type*)
    [PseudoMetricSpace M] [L.Structure M] :
    IsWeightedAlgebra S M ↔
      ∀ {n : ℕ} (σ : L.Functions n) (u v : Fin n → M),
        dist (Structure.funMap σ u) (Structure.funMap σ v) ≤
          ∑ i : Fin n, S.weight σ i * dist (u i) (v i) :=
  ⟨fun h ↦ h.dist_funMap_le, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsWeightedAlgebra S M` by coordinatewise weighted bounds. -/
@[grind =]
theorem isWeightedAlgebra_iff {L : Language.{u, v}} (S : WeightedSignature L) (M : Type*)
    [PseudoMetricSpace M] [L.Structure M] :
    IsWeightedAlgebra S M ↔
      ∀ {n : ℕ} (σ : L.Functions n) (u v : Fin n → M),
        dist (Structure.funMap σ u) (Structure.funMap σ v) ≤
          ∑ i : Fin n, S.weight σ i * dist (u i) (v i) :=
  isWeightedAlgebra_def S M

/-- Every operation symbol in a weighted metric algebra acts uniformly continuously on `Fin n → M`
with the product uniformity. -/
theorem IsWeightedAlgebra.uniformContinuous_funMap {L : Language.{u, v}}
    (S : WeightedSignature L) {M : Type*} [PseudoMetricSpace M] [L.Structure M]
    [IsWeightedAlgebra S M] {n : ℕ} (σ : L.Functions n) :
    UniformContinuous (fun u : Fin n → M ↦ Structure.funMap (L := L) σ u) :=
  uniformContinuous_of_weighted_bound (S.weight σ) (S.weight_nonneg σ)
    (fun u ↦ Structure.funMap σ u) (IsWeightedAlgebra.dist_funMap_le σ)

/-- Every first-order term `t : L.Term α` evaluates uniformly continuously on `α → M` in any
weighted metric algebra. -/
theorem IsWeightedAlgebra.uniformContinuous_realize {L : Language.{u, v}}
    (S : WeightedSignature L) {M : Type*} [PseudoMetricSpace M] [L.Structure M]
    [IsWeightedAlgebra S M] {α : Type*} (t : L.Term α) :
    UniformContinuous (fun v : α → M ↦ t.realize v) := by
  induction t with
  | var a => exact Pi.uniformContinuous_proj (fun _ : α ↦ M) a
  | func σ _ ih =>
    exact (IsWeightedAlgebra.uniformContinuous_funMap S σ).comp (uniformContinuous_pi.mpr ih)

/-- Every first-order term `t : L.Term α` evaluates continuously on `α → M` in any weighted
metric algebra. -/
theorem IsWeightedAlgebra.continuous_realize {L : Language.{u, v}}
    (S : WeightedSignature L) {M : Type*} [PseudoMetricSpace M] [L.Structure M]
    [IsWeightedAlgebra S M] {α : Type*} (t : L.Term α) :
    Continuous (fun v : α → M ↦ t.realize v) :=
  (IsWeightedAlgebra.uniformContinuous_realize S t).continuous

end WeightedAlgebras

/-- A universal quantitative law consisting of finitary `L`-terms in `Fin arity` variables and a
nonnegative permitted distance tolerance. -/
structure QuantLaw (L : Language.{u, v}) where
  /-- Number of placeholder variables occurring in the law. -/
  arity : ℕ
  /-- Left-hand term of the quantitative law. -/
  lhs : L.Term (Fin arity)
  /-- Right-hand term of the quantitative law. -/
  rhs : L.Term (Fin arity)
  /-- Permitted distance tolerance `ε ≥ 0`. -/
  tol : ℝ
  /-- Nonnegativity of the tolerance bound. -/
  tol_nonneg : 0 ≤ tol

namespace QuantLaw

/-- A universal quantitative law `law` holds in `M` when
`dist (law.lhs.realize u) (law.rhs.realize u) ≤ law.tol` for every assignment `u`. -/
def HoldsIn {L : Language.{u, v}} (law : QuantLaw L) (M : Type*)
    [PseudoMetricSpace M] [L.Structure M] : Prop :=
  ∀ u : Fin law.arity → M, dist (law.lhs.realize u) (law.rhs.realize u) ≤ law.tol

theorem holdsIn_def {L : Language.{u, v}} (law : QuantLaw L) (M : Type*)
    [PseudoMetricSpace M] [L.Structure M] :
    law.HoldsIn M =
      ∀ u : Fin law.arity → M, dist (law.lhs.realize u) (law.rhs.realize u) ≤ law.tol := rfl

@[simp, grind =] theorem holdsIn_iff {L : Language.{u, v}} (law : QuantLaw L) (M : Type*)
    [PseudoMetricSpace M] [L.Structure M] :
    law.HoldsIn M ↔
      ∀ u : Fin law.arity → M, dist (law.lhs.realize u) (law.rhs.realize u) ≤ law.tol := Iff.rfl

end QuantLaw

/-- A ground quantitative constraint between two `L`-terms over generators `X`, with a
nonnegative permitted error tolerance. -/
@[ext]
structure GroundConstraint (L : Language.{u, v}) (X : Type uX) where
  /-- Left-hand ground term over `X`. -/
  lhs : L.Term X
  /-- Right-hand ground term over `X`. -/
  rhs : L.Term X
  /-- Permitted ground error tolerance `γ ≥ 0`. -/
  tol : ℝ
  /-- Nonnegativity of the ground tolerance bound. -/
  tol_nonneg : 0 ≤ tol

namespace GroundConstraint

/-- A ground constraint `gc` holds along `f : X → M` when
`dist (gc.lhs.realize f) (gc.rhs.realize f) ≤ gc.tol`. -/
def HoldsAlong {L : Language.{u, v}} {X : Type uX} (gc : GroundConstraint L X)
    {M : Type*} [PseudoMetricSpace M] [L.Structure M] (f : X → M) : Prop :=
  dist (gc.lhs.realize f) (gc.rhs.realize f) ≤ gc.tol

theorem holdsAlong_def {L : Language.{u, v}} {X : Type uX} (gc : GroundConstraint L X)
    {M : Type*} [PseudoMetricSpace M] [L.Structure M] (f : X → M) :
    gc.HoldsAlong f = (dist (gc.lhs.realize f) (gc.rhs.realize f) ≤ gc.tol) := rfl

@[simp, grind =] theorem holdsAlong_iff {L : Language.{u, v}} {X : Type uX}
    (gc : GroundConstraint L X) {M : Type*} [PseudoMetricSpace M] [L.Structure M]
    (f : X → M) : gc.HoldsAlong f ↔ dist (gc.lhs.realize f) (gc.rhs.realize f) ≤ gc.tol :=
  Iff.rfl

end GroundConstraint

/-- A quantitative algebraic presentation over language `L` and generator type `X`, bundling a
weighted signature, universal quantitative laws, and ground constraints. -/
@[ext]
structure QuantPresentation (L : Language.{u, v}) (X : Type uX) (J : Type uJ) (G : Type uG) where
  /-- Weighted algebraic signature assigning coordinate Lipschitz constants to operations. -/
  sig : WeightedSignature L
  /-- Indexed family of universal quantitative laws. -/
  laws : J → QuantLaw L
  /-- Indexed family of ground quantitative constraints over `X`. -/
  grounds : G → GroundConstraint L X

/-! ### Admissible Realizations and Generator Assignments -/

/-- An admissible realization of `(S, laws)` is a complete, nonempty, bounded metric `L`-algebra
of diameter at most one satisfying the weighted operation bounds and every universal law. -/
def IsAdmissibleRealization {L : Language.{u, v}} (S : WeightedSignature L) {J : Type uJ}
    (laws : J → QuantLaw L) (M : Type*) [MetricSpace M] [L.Structure M] : Prop :=
  CompleteSpace M ∧ Nonempty M ∧ BoundedSpace M ∧ Metric.diam (Set.univ : Set M) ≤ 1 ∧
    IsWeightedAlgebra S M ∧ ∀ j : J, (laws j).HoldsIn M

theorem isAdmissibleRealization_def {L : Language.{u, v}} (S : WeightedSignature L)
    {J : Type uJ} (laws : J → QuantLaw L) (M : Type*) [MetricSpace M] [L.Structure M] :
    IsAdmissibleRealization S laws M =
      (CompleteSpace M ∧ Nonempty M ∧ BoundedSpace M ∧ Metric.diam (Set.univ : Set M) ≤ 1 ∧
        IsWeightedAlgebra S M ∧ ∀ j : J, (laws j).HoldsIn M) := rfl

@[simp, grind =] theorem isAdmissibleRealization_iff {L : Language.{u, v}}
    (S : WeightedSignature L) {J : Type uJ} (laws : J → QuantLaw L) (M : Type*)
    [MetricSpace M] [L.Structure M] :
    IsAdmissibleRealization S laws M ↔
      CompleteSpace M ∧ Nonempty M ∧ BoundedSpace M ∧ Metric.diam (Set.univ : Set M) ≤ 1 ∧
        IsWeightedAlgebra S M ∧ ∀ j : J, (laws j).HoldsIn M := Iff.rfl

/-- Any admissible realization has pairwise distances bounded above by `1`. -/
theorem dist_le_one_of_isAdmissibleRealization {L : Language.{u, v}} {S : WeightedSignature L}
    {J : Type uJ} {laws : J → QuantLaw L} {M : Type*} [MetricSpace M] [L.Structure M]
    (hM : IsAdmissibleRealization S laws M) (x y : M) : dist x y ≤ 1 := by
  rcases hM with ⟨_, _, hB, hdiam, _, _⟩
  exact (Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _)
    (Set.mem_univ x) (Set.mem_univ y)).trans hdiam

/-- A complete, nonempty metric `L`-algebra with pairwise distances at most `1`, weighted
operations, and all quantitative laws is an admissible realization. -/
theorem isAdmissibleRealization_of_dist_le_one {L : Language.{u, v}} {S : WeightedSignature L}
    {J : Type uJ} {laws : J → QuantLaw L} {M : Type*} [MetricSpace M] [L.Structure M]
    (hComplete : CompleteSpace M) (hNonempty : Nonempty M)
    (hdist : ∀ x y : M, dist x y ≤ 1) (hAlg : IsWeightedAlgebra S M)
    (hlaws : ∀ j : J, (laws j).HoldsIn M) : IsAdmissibleRealization S laws M :=
  ⟨hComplete, hNonempty, Metric.boundedSpace_iff.mpr ⟨1, hdist⟩,
    Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ hdist x y, hAlg, hlaws⟩

namespace QuantPresentation

/-- A metric `L`-structure `M` is an admissible model of `P` when it is an admissible realization
of `P.sig` and `P.laws`. -/
def IsAdmissibleModel {L : Language.{u, v}} {X : Type uX} {J : Type uJ} {G : Type uG}
    (P : QuantPresentation L X J G) (M : Type*) [MetricSpace M] [L.Structure M] : Prop :=
  IsAdmissibleRealization P.sig P.laws M

theorem isAdmissibleModel_def {L : Language.{u, v}} {X : Type uX} {J : Type uJ} {G : Type uG}
    (P : QuantPresentation L X J G) (M : Type*) [MetricSpace M] [L.Structure M] :
    P.IsAdmissibleModel M = IsAdmissibleRealization P.sig P.laws M := rfl

@[simp, grind =] theorem isAdmissibleModel_iff {L : Language.{u, v}} {X : Type uX}
    {J : Type uJ} {G : Type uG} (P : QuantPresentation L X J G) (M : Type*)
    [MetricSpace M] [L.Structure M] :
    P.IsAdmissibleModel M ↔ IsAdmissibleRealization P.sig P.laws M := Iff.rfl

/-- A map `f : X → M` is an admissible generator assignment for `P` when `f` is nonexpansive
and satisfies every ground constraint of `P`. -/
def IsAdmissibleAssignment {L : Language.{u, v}} {X : Type uX} {J : Type uJ} {G : Type uG}
    (P : QuantPresentation L X J G) [PseudoMetricSpace X] {M : Type*}
    [PseudoMetricSpace M] [L.Structure M] (f : X → M) : Prop :=
  (∀ x y : X, dist (f x) (f y) ≤ dist x y) ∧ ∀ g : G, (P.grounds g).HoldsAlong f

theorem isAdmissibleAssignment_def {L : Language.{u, v}} {X : Type uX} {J : Type uJ}
    {G : Type uG} (P : QuantPresentation L X J G) [PseudoMetricSpace X] {M : Type*}
    [PseudoMetricSpace M] [L.Structure M] (f : X → M) :
    P.IsAdmissibleAssignment f =
      ((∀ x y : X, dist (f x) (f y) ≤ dist x y) ∧ ∀ g : G, (P.grounds g).HoldsAlong f) := rfl

@[simp, grind =] theorem isAdmissibleAssignment_iff {L : Language.{u, v}} {X : Type uX}
    {J : Type uJ} {G : Type uG} (P : QuantPresentation L X J G) [PseudoMetricSpace X]
    {M : Type*} [PseudoMetricSpace M] [L.Structure M] (f : X → M) :
    P.IsAdmissibleAssignment f ↔
      (∀ x y : X, dist (f x) (f y) ≤ dist x y) ∧ ∀ g : G, (P.grounds g).HoldsAlong f := Iff.rfl

/-- Every admissible generator assignment is `1`-Lipschitz. -/
theorem IsAdmissibleAssignment.lipschitzWith {L : Language.{u, v}} {X : Type uX} {J : Type uJ}
    {G : Type uG} {P : QuantPresentation L X J G} [PseudoMetricSpace X] {M : Type*}
    [PseudoMetricSpace M] [L.Structure M] {f : X → M} (hf : P.IsAdmissibleAssignment f) :
    LipschitzWith 1 f := LipschitzWith.mk_one hf.1

/-- Equivalence between `IsAdmissibleAssignment` and `1`-Lipschitzness plus ground constraints. -/
theorem isAdmissibleAssignment_iff_lipschitzWith {L : Language.{u, v}} {X : Type uX}
    {J : Type uJ} {G : Type uG} (P : QuantPresentation L X J G) [PseudoMetricSpace X] {M : Type*}
    [PseudoMetricSpace M] [L.Structure M] (f : X → M) :
    P.IsAdmissibleAssignment f ↔
      LipschitzWith 1 f ∧ ∀ g : G, (P.grounds g).HoldsAlong f :=
  ⟨fun hf ↦ ⟨hf.lipschitzWith, hf.2⟩,
    fun hf ↦ ⟨fun x y ↦ by simpa using hf.1.dist_le_mul x y, hf.2⟩⟩

end QuantPresentation

/-! ### One-Hole Contexts and the Weighted-Path Term Graph -/

/-- A one-hole term context `C[-]` over language `L` and generator type `X`. -/
inductive TermContext (L : Language.{u, v}) (X : Type uX) : Type (max u uX) where
  /-- The empty context `[-]` consisting solely of the hole. -/
  | hole : TermContext L X
  /-- Wrapping an inner context in coordinate `i` of `σ`, with fixed sibling terms for `j ≠ i`. -/
  | step {n : ℕ} (σ : L.Functions n) (i : Fin n)
      (args : (j : Fin n) → j ≠ i → L.Term X) (inner : TermContext L X) : TermContext L X

namespace TermContext

variable {L : Language.{u, v}} {X : Type uX}

/-- Plugs a term `t : L.Term X` into the hole of a one-hole context `C`. -/
def plug : TermContext L X → L.Term X → L.Term X
  | .hole, t => t
  | .step σ i args inner, t =>
    Term.func σ fun j ↦ if h : j = i then inner.plug t else args j h

@[simp, grind =] theorem plug_hole (t : L.Term X) :
    (TermContext.hole : TermContext L X).plug t = t := rfl
@[simp, grind =] theorem plug_step {n : ℕ} (σ : L.Functions n) (i : Fin n)
    (args : (j : Fin n) → j ≠ i → L.Term X) (inner : TermContext L X) (t : L.Term X) :
    (TermContext.step σ i args inner).plug t =
      Term.func σ (fun j ↦ if h : j = i then inner.plug t else args j h) := rfl

/-- Outer composition `C₁.comp C₂` of one-hole contexts, corresponding to `C₁[C₂[-]]`. -/
def comp : TermContext L X → TermContext L X → TermContext L X
  | .hole, C => C
  | .step σ i args inner, C => .step σ i args (inner.comp C)

@[simp, grind =] theorem hole_comp (C : TermContext L X) :
    (TermContext.hole : TermContext L X).comp C = C := rfl
@[simp, grind =] theorem comp_hole (C : TermContext L X) : C.comp TermContext.hole = C := by
  induction C with | hole => rfl | step _ _ _ _ ih => simp [comp, ih]
@[simp, grind =] theorem plug_comp (C₁ C₂ : TermContext L X) (t : L.Term X) :
    (C₁.comp C₂).plug t = C₁.plug (C₂.plug t) := by
  induction C₁ with | hole => rfl | step _ _ _ _ ih => simp [comp, ih]

/-- Multiplicative Lipschitz weight `w(C)` along the hole path of `C` with respect to `S`. -/
def weight (S : WeightedSignature L) : TermContext L X → ℝ
  | .hole => 1
  | .step σ i _ inner => S.weight σ i * inner.weight S

@[simp, grind =] theorem weight_hole (S : WeightedSignature L) :
    (TermContext.hole : TermContext L X).weight S = 1 := rfl
@[simp, grind =] theorem weight_step (S : WeightedSignature L) {n : ℕ} (σ : L.Functions n)
    (i : Fin n) (args : (j : Fin n) → j ≠ i → L.Term X) (inner : TermContext L X) :
    (TermContext.step σ i args inner).weight S = S.weight σ i * inner.weight S := rfl
@[simp, grind =] theorem weight_comp (S : WeightedSignature L) (C₁ C₂ : TermContext L X) :
    (C₁.comp C₂).weight S = C₁.weight S * C₂.weight S := by
  induction C₁ with | hole => simp | step _ _ _ _ ih => simp [comp, ih, mul_assoc]
@[simp] theorem weight_nonneg (S : WeightedSignature L) (C : TermContext L X) :
    0 ≤ C.weight S := by
  induction C with
  | hole => exact zero_le_one
  | step σ i _ _ ih => exact mul_nonneg (S.weight_nonneg σ i) ih

/-- Evaluates a one-hole context `C` as a map `M → M` in `M` along `f : X → M`. -/
def evalContext {M : Type*} [L.Structure M] (f : X → M) : TermContext L X → M → M
  | .hole, m => m
  | .step σ i args inner, m =>
    Structure.funMap σ fun j ↦ if h : j = i then inner.evalContext f m else (args j h).realize f

@[simp, grind =] theorem evalContext_hole {M : Type*} [L.Structure M] (f : X → M) (m : M) :
    (TermContext.hole : TermContext L X).evalContext f m = m := rfl
@[simp, grind =] theorem evalContext_step {M : Type*} [L.Structure M] (f : X → M) {n : ℕ}
    (σ : L.Functions n) (i : Fin n) (args : (j : Fin n) → j ≠ i → L.Term X)
    (inner : TermContext L X) (m : M) :
    (TermContext.step σ i args inner).evalContext f m =
      Structure.funMap σ fun j ↦
        if h : j = i then inner.evalContext f m else (args j h).realize f := rfl
@[simp, grind =] theorem evalContext_comp {M : Type*} [L.Structure M] (f : X → M)
    (C₁ C₂ : TermContext L X) (m : M) :
    (C₁.comp C₂).evalContext f m = C₁.evalContext f (C₂.evalContext f m) := by
  induction C₁ with | hole => rfl | step _ _ _ _ ih => simp [comp, ih]

/-- Realizing a plugged context `(C.plug t).realize f` equals evaluating `C` at `t.realize f`. -/
@[simp, grind =]
theorem realize_plug_eq_evalContext {M : Type*} [L.Structure M] (f : X → M)
    (C : TermContext L X) (t : L.Term X) :
    (C.plug t).realize f = C.evalContext f (t.realize f) := by
  induction C with
  | hole => rfl
  | step σ i args inner ih =>
    simp only [plug_step, Term.realize_func, evalContext_step]
    refine congrArg (Structure.funMap σ) (funext fun j ↦ ?_)
    by_cases h : j = i <;> simp [h, ih]

/-- One-hole context Lipschitz bound: evaluating `C` scales distances by at most `C.weight S`. -/
theorem dist_evalContext_le {M : Type*} [PseudoMetricSpace M] [L.Structure M]
    (S : WeightedSignature L) [IsWeightedAlgebra S M] (f : X → M)
    (C : TermContext L X) (u v : M) :
    dist (C.evalContext f u) (C.evalContext f v) ≤ C.weight S * dist u v := by
  induction C with
  | hole => simp
  | step σ i args inner ih =>
    simp only [evalContext_step, weight_step]
    refine (IsWeightedAlgebra.dist_funMap_le (S := S) σ _ _).trans ?_
    have hsum :
        (∑ j : Fin _, S.weight σ j *
          dist (if h : j = i then inner.evalContext f u else (args j h).realize f)
               (if h : j = i then inner.evalContext f v else (args j h).realize f)) =
          S.weight σ i * dist (inner.evalContext f u) (inner.evalContext f v) := by
      rw [Finset.sum_eq_single (M := ℝ) i]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsum, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (S.weight_nonneg σ i)

end TermContext

/-- Generating undirected edges on `L.Term X` for generator distances, diameter `1`, universal
quantitative laws, and ground constraints. -/
inductive BaseEdge {L : Language.{u, v}} {X : Type uX} {J : Type uJ} {G : Type uG}
    [PseudoMetricSpace X] (P : QuantPresentation L X J G) :
    L.Term X → L.Term X → Type (max u uX uJ uG) where
  /-- Edge between generators `x, y : X` of cost `dist x y`. -/
  | gen (x y : X) : BaseEdge P (Term.var x) (Term.var y)
  /-- Unit-diameter edge between any two terms `s, t : L.Term X` of cost `1`. -/
  | diamOne (s t : L.Term X) : BaseEdge P s t
  /-- Forward substitution instance of universal law `j : J` of cost `(P.laws j).tol`. -/
  | lawFwd (j : J) (σ : Fin (P.laws j).arity → L.Term X) :
      BaseEdge P ((P.laws j).lhs.realize σ) ((P.laws j).rhs.realize σ)
  /-- Backward substitution instance of universal law `j : J` of cost `(P.laws j).tol`. -/
  | lawBwd (j : J) (σ : Fin (P.laws j).arity → L.Term X) :
      BaseEdge P ((P.laws j).rhs.realize σ) ((P.laws j).lhs.realize σ)
  /-- Forward ground constraint `g : G` of cost `(P.grounds g).tol`. -/
  | groundFwd (g : G) : BaseEdge P (P.grounds g).lhs (P.grounds g).rhs
  /-- Backward ground constraint `g : G` of cost `(P.grounds g).tol`. -/
  | groundBwd (g : G) : BaseEdge P (P.grounds g).rhs (P.grounds g).lhs

namespace BaseEdge

variable {L : Language.{u, v}} {X : Type uX} {J : Type uJ} {G : Type uG}
  [PseudoMetricSpace X] {P : QuantPresentation L X J G}

/-- Nonnegative cost assigned to a generating edge. -/
def cost : ∀ {u v : L.Term X}, BaseEdge P u v → ℝ
  | _, _, .gen x y => dist x y | _, _, .diamOne _ _ => 1
  | _, _, .lawFwd j _ => (P.laws j).tol | _, _, .lawBwd j _ => (P.laws j).tol
  | _, _, .groundFwd g => (P.grounds g).tol | _, _, .groundBwd g => (P.grounds g).tol

@[simp, grind =] theorem cost_gen (x y : X) : (BaseEdge.gen (P := P) x y).cost = dist x y := rfl
@[simp, grind =] theorem cost_diamOne (s t : L.Term X) :
    (BaseEdge.diamOne (P := P) s t).cost = 1 := rfl
@[simp, grind =] theorem cost_lawFwd (j : J) (σ : Fin (P.laws j).arity → L.Term X) :
    (BaseEdge.lawFwd (P := P) j σ).cost = (P.laws j).tol := rfl
@[simp, grind =] theorem cost_lawBwd (j : J) (σ : Fin (P.laws j).arity → L.Term X) :
    (BaseEdge.lawBwd (P := P) j σ).cost = (P.laws j).tol := rfl
@[simp, grind =] theorem cost_groundFwd (g : G) :
    (BaseEdge.groundFwd (P := P) g).cost = (P.grounds g).tol := rfl
@[simp, grind =] theorem cost_groundBwd (g : G) :
    (BaseEdge.groundBwd (P := P) g).cost = (P.grounds g).tol := rfl

/-- Every generating edge has nonnegative cost. -/
@[simp] theorem cost_nonneg {u v : L.Term X} (e : BaseEdge P u v) : 0 ≤ e.cost := by
  cases e with
  | gen => exact dist_nonneg | diamOne => exact zero_le_one
  | lawFwd j => exact (P.laws j).tol_nonneg | lawBwd j => exact (P.laws j).tol_nonneg
  | groundFwd g => exact (P.grounds g).tol_nonneg | groundBwd g => exact (P.grounds g).tol_nonneg

/-- Reversal of a generating edge. -/
def symm : ∀ {u v : L.Term X}, BaseEdge P u v → BaseEdge P v u
  | _, _, .gen x y => .gen y x | _, _, .diamOne s t => .diamOne t s
  | _, _, .lawFwd j σ => .lawBwd j σ | _, _, .lawBwd j σ => .lawFwd j σ
  | _, _, .groundFwd g => .groundBwd g | _, _, .groundBwd g => .groundFwd g

@[simp] theorem cost_symm {u v : L.Term X} (e : BaseEdge P u v) : e.symm.cost = e.cost := by
  cases e with | gen => exact dist_comm _ _ | _ => rfl

end BaseEdge

/-- Elementary undirected edges in the weighted term graph, placing a generating edge inside a
one-hole context `ctx : TermContext L X`. -/
inductive ElemEdge {L : Language.{u, v}} {X : Type uX} {J : Type uJ} {G : Type uG}
    [PseudoMetricSpace X] (P : QuantPresentation L X J G) :
    L.Term X → L.Term X → Type (max u uX uJ uG) where
  /-- Contextual image `ctx.plug u ↔ ctx.plug v` of a generating edge `base`. -/
  | mk (ctx : TermContext L X) {u v : L.Term X} (base : BaseEdge P u v) :
      ElemEdge P (ctx.plug u) (ctx.plug v)

namespace ElemEdge

variable {L : Language.{u, v}} {X : Type uX} {J : Type uJ} {G : Type uG}
  [PseudoMetricSpace X] {P : QuantPresentation L X J G}

/-- Embeds a generating edge directly into the empty context `TermContext.hole`. -/
def ofBase {u v : L.Term X} (base : BaseEdge P u v) : ElemEdge P u v := .mk .hole base

/-- Cost of a contextualized elementary edge, scaling the generating cost by `ctx.weight P.sig`. -/
def cost : ∀ {s t : L.Term X}, ElemEdge P s t → ℝ
  | _, _, .mk ctx base => ctx.weight P.sig * base.cost

@[simp, grind =] theorem cost_mk (ctx : TermContext L X) {u v : L.Term X}
    (base : BaseEdge P u v) : (ElemEdge.mk ctx base).cost = ctx.weight P.sig * base.cost := rfl
@[simp, grind =] theorem cost_ofBase {u v : L.Term X} (base : BaseEdge P u v) :
    (ofBase base).cost = base.cost := (cost_mk TermContext.hole base).trans (by simp)
@[simp] theorem cost_nonneg {s t : L.Term X} (e : ElemEdge P s t) : 0 ≤ e.cost := by
  cases e with | mk _ base => exact mul_nonneg (TermContext.weight_nonneg _ _) base.cost_nonneg

/-- Reversal of an elementary edge. -/
def symm : ∀ {s t : L.Term X}, ElemEdge P s t → ElemEdge P t s
  | _, _, .mk ctx base => .mk ctx base.symm

@[simp] theorem cost_symm {s t : L.Term X} (e : ElemEdge P s t) : e.symm.cost = e.cost := by
  cases e; simp [symm]

/-- Wrapping an elementary edge `s ↔ t` in an outer one-hole context `outer` yields an
elementary edge `outer.plug s ↔ outer.plug t` whose cost scales by `outer.weight P.sig`. -/
def inContext (outer : TermContext L X) :
    ∀ {s t : L.Term X}, ElemEdge P s t → ElemEdge P (outer.plug s) (outer.plug t)
  | _, _, .mk ctx (u := u) (v := v) base =>
    TermContext.plug_comp outer ctx u ▸ TermContext.plug_comp outer ctx v ▸
      .mk (outer.comp ctx) base

@[simp] theorem cost_inContext (outer : TermContext L X) {s t : L.Term X} (e : ElemEdge P s t) :
    (e.inContext outer).cost = outer.weight P.sig * e.cost := by
  have hcast : ∀ {a₁ b₁ a₂ b₂ : L.Term X} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (e' : ElemEdge P a₁ b₁), (ha ▸ hb ▸ e').cost = e'.cost := by
    rintro _ _ _ _ rfl rfl _; rfl
  cases e with
  | mk ctx base =>
    simpa [inContext, TermContext.weight_comp, mul_assoc] using
      hcast (TermContext.plug_comp outer ctx _) (TermContext.plug_comp outer ctx _)
        (.mk (outer.comp ctx) base)

end ElemEdge

/-- Finite undirected paths in the weighted term graph of `P`. -/
inductive TermPath {L : Language.{u, v}} {X : Type uX} {J : Type uJ} {G : Type uG}
    [PseudoMetricSpace X] (P : QuantPresentation L X J G) :
    L.Term X → L.Term X → Type (max u uX uJ uG) where
  /-- Empty zero-step path from a term to itself. -/
  | nil (t : L.Term X) : TermPath P t t
  /-- Prepending an elementary edge `s ↔ u` onto a path `u ↔ t`. -/
  | cons {s u t : L.Term X} (e : ElemEdge P s u) (rest : TermPath P u t) : TermPath P s t

namespace TermPath

section Ops

variable {L : Language.{u, v}} {X : Type uX} {J : Type uJ} {G : Type uG}
  [PseudoMetricSpace X] {P : QuantPresentation L X J G}

/-- Total weighted cost of a finite path in the term graph. -/
def cost : ∀ {s t : L.Term X}, TermPath P s t → ℝ
  | _, _, .nil _ => 0 | _, _, .cons e rest => e.cost + rest.cost

@[simp, grind =] theorem cost_nil (t : L.Term X) : (TermPath.nil (P := P) t).cost = 0 := rfl
@[simp, grind =] theorem cost_cons {s u t : L.Term X} (e : ElemEdge P s u)
    (rest : TermPath P u t) : (TermPath.cons e rest).cost = e.cost + rest.cost := rfl
@[simp] theorem cost_nonneg {s t : L.Term X} (p : TermPath P s t) : 0 ≤ p.cost := by
  induction p with | nil => exact le_refl 0 | cons e _ ih => exact add_nonneg e.cost_nonneg ih

/-- Single-edge path. -/
def single {s t : L.Term X} (e : ElemEdge P s t) : TermPath P s t := .cons e (.nil t)
@[simp, grind =] theorem cost_single {s t : L.Term X} (e : ElemEdge P s t) :
    (single e).cost = e.cost := by simp [single]

/-- Concatenation of finite term paths. -/
def append : ∀ {s u t : L.Term X}, TermPath P s u → TermPath P u t → TermPath P s t
  | _, _, _, .nil _, q => q | _, _, _, .cons e rest, q => .cons e (append rest q)
@[simp] theorem cost_append {s u t : L.Term X} (p : TermPath P s u) (q : TermPath P u t) :
    (p.append q).cost = p.cost + q.cost := by
  induction p with | nil => simp [append] | cons _ _ ih => simp [append, ih, add_assoc]

/-- Reversal of a finite term path. -/
def reverse : ∀ {s t : L.Term X}, TermPath P s t → TermPath P t s
  | _, _, .nil t => .nil t | _, _, .cons e rest => rest.reverse.append (single e.symm)
@[simp] theorem cost_reverse {s t : L.Term X} (p : TermPath P s t) :
    p.reverse.cost = p.cost := by
  induction p with | nil => simp [reverse] | cons _ _ ih => simp [reverse, ih, add_comm]

/-- Applying an outer one-hole context `C` to every edge of a term path. -/
def inContext (C : TermContext L X) :
    ∀ {s t : L.Term X}, TermPath P s t → TermPath P (C.plug s) (C.plug t)
  | _, _, .nil t => .nil (C.plug t) | _, _, .cons e rest => .cons (e.inContext C) (rest.inContext C)
@[simp] theorem cost_inContext (C : TermContext L X) {s t : L.Term X} (p : TermPath P s t) :
    (p.inContext C).cost = C.weight P.sig * p.cost := by
  induction p with | nil => simp [inContext] | cons _ _ ih => simp [inContext, ih, mul_add]

end Ops

variable {L : Language.{u, v}} {X : Type uX} {J : Type uJ} {G : Type uG}
  [PseudoMetricSpace X] (P : QuantPresentation L X J G)

/-- The set of costs of finite paths between any two terms is bounded below by `0`. -/
theorem bddBelow_range_cost (s t : L.Term X) :
    BddBelow (Set.range fun p : TermPath P s t ↦ p.cost) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact p.cost_nonneg⟩

/-- Every pair of terms is connected by at least a cost-one path. -/
theorem nonempty_termPath (s t : L.Term X) : Nonempty (TermPath P s t) :=
  ⟨single (.ofBase (.diamOne s t))⟩

end TermPath

namespace QuantPresentation

section PathDist

variable {L : Language.{u, v}} {X : Type uX} {J : Type uJ} {G : Type uG}
  [PseudoMetricSpace X] (P : QuantPresentation L X J G)

/-- Infimum path pseudodistance `δ_ε(s, t)` over finite paths from `s` to `t` in the weighted
term graph of `P`. -/
noncomputable def pathDist (s t : L.Term X) : ℝ :=
  sInf (Set.range fun p : TermPath P s t ↦ p.cost)

/-- Definitional equality for `QuantPresentation.pathDist`. -/
theorem pathDist_def (s t : L.Term X) :
    P.pathDist s t = sInf (Set.range fun p : TermPath P s t ↦ p.cost) := rfl

/-- The infimum path distance `P.pathDist s t` is bounded above by the cost of any finite path. -/
theorem pathDist_le_cost {s t : L.Term X} (p : TermPath P s t) : P.pathDist s t ≤ p.cost :=
  csInf_le (TermPath.bddBelow_range_cost P s t) ⟨p, rfl⟩

/-- Lower-bound characterization for `P.pathDist s t`. -/
theorem le_pathDist_iff {r : ℝ} {s t : L.Term X} :
    r ≤ P.pathDist s t ↔ ∀ p : TermPath P s t, r ≤ p.cost :=
  ⟨fun hr p ↦ hr.trans (P.pathDist_le_cost p), fun h ↦ by
    obtain ⟨p⟩ := TermPath.nonempty_termPath P s t
    exact le_csInf ⟨p.cost, p, rfl⟩ (by rintro _ ⟨p, rfl⟩; exact h p)⟩

/-- Strict upper-bound characterization for `P.pathDist s t` via witness finite paths. -/
theorem pathDist_lt_iff_exists_path {r : ℝ} {s t : L.Term X} :
    P.pathDist s t < r ↔ ∃ p : TermPath P s t, p.cost < r := by
  obtain ⟨p⟩ := TermPath.nonempty_termPath P s t
  rw [pathDist_def, csInf_lt_iff (TermPath.bddBelow_range_cost P s t) ⟨p.cost, p, rfl⟩]
  simp

/-! ### Maximal Compatible Pseudometric on Formal Terms -/

/-- `P.pathDist s t` is always nonnegative. -/
@[simp] theorem pathDist_nonneg (s t : L.Term X) : 0 ≤ P.pathDist s t :=
  P.le_pathDist_iff.mpr fun p ↦ p.cost_nonneg

/-- `P.pathDist` vanishes on the diagonal. -/
@[simp] theorem pathDist_self (t : L.Term X) : P.pathDist t t = 0 :=
  le_antisymm ((P.pathDist_le_cost (.nil t)).trans_eq (by simp)) (P.pathDist_nonneg t t)

/-- `P.pathDist` is symmetric. -/
theorem pathDist_comm (s t : L.Term X) : P.pathDist s t = P.pathDist t s :=
  le_antisymm
    (P.le_pathDist_iff.mpr fun p ↦ by simpa using P.pathDist_le_cost p.reverse)
    (P.le_pathDist_iff.mpr fun p ↦ by simpa using P.pathDist_le_cost p.reverse)

/-- `P.pathDist` satisfies the triangle inequality. -/
theorem pathDist_triangle (s t u : L.Term X) :
    P.pathDist s u ≤ P.pathDist s t + P.pathDist t u := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨p, hp⟩ := P.pathDist_lt_iff_exists_path.mp
    (lt_add_of_pos_right (P.pathDist s t) (half_pos hε))
  obtain ⟨q, hq⟩ := P.pathDist_lt_iff_exists_path.mp
    (lt_add_of_pos_right (P.pathDist t u) (half_pos hε))
  have hcost : P.pathDist s u ≤ (p.append q).cost := P.pathDist_le_cost (p.append q)
  rw [TermPath.cost_append] at hcost
  linarith

/-- `P.pathDist` is bounded above by `1` for every pair of terms. -/
theorem pathDist_le_one (s t : L.Term X) : P.pathDist s t ≤ 1 :=
  (P.pathDist_le_cost (.single (.ofBase (.diamOne s t)))).trans_eq (by simp)

/-- Wrapping terms in a one-hole context `C` scales `P.pathDist` by at most `C.weight P.sig`. -/
theorem pathDist_plug_le (C : TermContext L X) (s t : L.Term X) :
    P.pathDist (C.plug s) (C.plug t) ≤ C.weight P.sig * P.pathDist s t := by
  rcases eq_or_lt_of_le (C.weight_nonneg P.sig) with hw | hw
  · obtain ⟨p⟩ := TermPath.nonempty_termPath P s t
    have hle := P.pathDist_le_cost (p.inContext C)
    rw [TermPath.cost_inContext, ← hw, zero_mul] at hle
    simpa [← hw] using hle
  · rw [← div_le_iff₀' hw]
    refine P.le_pathDist_iff.mpr fun p ↦ ?_
    rw [div_le_iff₀' hw]
    exact (P.pathDist_le_cost (p.inContext C)).trans_eq (TermPath.cost_inContext C p)

private lemma pathDist_func_prefix_le {n : ℕ} (σ : L.Functions n) (u v : Fin n → L.Term X) :
    ∀ k : ℕ, k ≤ n →
      P.pathDist (Term.func σ u)
        (Term.func σ fun j ↦ if (j : ℕ) < k then v j else u j) ≤
        ∑ m ∈ Finset.range k,
          if hm : m < n then P.sig.weight σ ⟨m, hm⟩ * P.pathDist (u ⟨m, hm⟩) (v ⟨m, hm⟩)
          else 0
  | 0, _ => by
    simp only [Nat.not_lt_zero, ↓reduceIte, Finset.range_zero, Finset.sum_empty]
    exact (P.pathDist_self _).le
  | k + 1, hk => by
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    let mix : ℕ → Fin n → L.Term X := fun m j ↦ if (j : ℕ) < m then v j else u j
    have ih := pathDist_func_prefix_le σ u v k (Nat.le_of_lt hk_lt)
    let i : Fin n := ⟨k, hk_lt⟩
    let ctx : TermContext L X := .step σ i (fun j _ ↦ mix k j) .hole
    have hplug_u : ctx.plug (u i) = Term.func σ (mix k) := by
      refine congrArg (Term.func σ) (funext fun j ↦ ?_)
      by_cases hj : j = i <;> simp [mix, i, hj]
    have hplug_v : ctx.plug (v i) = Term.func σ (mix (k + 1)) := by
      refine congrArg (Term.func σ) (funext fun j ↦ ?_)
      by_cases hj : j = i
      · subst hj; simp [mix, i]
      · have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
        have hiff : (j : ℕ) < k + 1 ↔ (j : ℕ) < k := by omega
        simp [mix, hj, hiff]
    have hstep : P.pathDist (Term.func σ (mix k)) (Term.func σ (mix (k + 1))) ≤
        P.sig.weight σ i * P.pathDist (u i) (v i) := by
      have hplug := P.pathDist_plug_le ctx (u i) (v i)
      rw [hplug_u, hplug_v] at hplug
      simpa [ctx] using hplug
    refine (P.pathDist_triangle _ (Term.func σ (mix k)) _).trans ?_
    rw [Finset.sum_range_succ]; simp only [hk_lt, ↓reduceDIte]; exact add_le_add ih hstep

/-- Coordinatewise weighted Lipschitz inequality for `P.pathDist` on function applications. -/
theorem pathDist_func_le {n : ℕ} (σ : L.Functions n) (u v : Fin n → L.Term X) :
    P.pathDist (Term.func σ u) (Term.func σ v) ≤
      ∑ i : Fin n, P.sig.weight σ i * P.pathDist (u i) (v i) := by
  have hpref := pathDist_func_prefix_le P σ u v n le_rfl
  have hmix : (fun j : Fin n ↦ if (j : ℕ) < n then v j else u j) = v :=
    funext fun j ↦ by simp [j.isLt]
  rw [hmix] at hpref
  refine hpref.trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range (fun m ↦
    if hm : m < n then P.sig.weight σ ⟨m, hm⟩ * P.pathDist (u ⟨m, hm⟩) (v ⟨m, hm⟩) else 0)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]

/-- Generator inequalities: the path distance between variables is bounded by `dist x y`. -/
theorem pathDist_var_le (x y : X) : P.pathDist (Term.var x) (Term.var y) ≤ dist x y :=
  (P.pathDist_le_cost (.single (.ofBase (.gen x y)))).trans_eq (by simp)

/-- Universal quantitative law satisfaction for `P.pathDist`. -/
theorem pathDist_law_le (j : J) (σ : Fin (P.laws j).arity → L.Term X) :
    P.pathDist ((P.laws j).lhs.realize σ) ((P.laws j).rhs.realize σ) ≤ (P.laws j).tol :=
  (P.pathDist_le_cost (.single (.ofBase (.lawFwd j σ)))).trans_eq (by simp)

/-- Ground constraint satisfaction for `P.pathDist`. -/
theorem pathDist_ground_le (g : G) :
    P.pathDist (P.grounds g).lhs (P.grounds g).rhs ≤ (P.grounds g).tol :=
  (P.pathDist_le_cost (.single (.ofBase (.groundFwd g)))).trans_eq (by simp)

end PathDist

end QuantPresentation

/-- Type synonym wrapping `L.Term X` with the maximal compatible pseudometric `P.pathDist` and
syntactic `L`-algebra operations, keeping `L.Term X` free of extra metric instances. -/
@[ext]
structure TermSpace {L : Language.{u, v}} {X : Type uX} {J : Type uJ} {G : Type uG}
    (P : QuantPresentation L X J G) : Type (max u uX) where
  /-- Constructs a point of `TermSpace P` from a formal term. -/
  ofTerm ::
  /-- Underlying formal `L`-term. -/
  toTerm : L.Term X

namespace TermSpace

variable {L : Language.{u, v}} {X : Type uX} {J : Type uJ} {G : Type uG}
  {P : QuantPresentation L X J G}

@[simp] theorem toTerm_ofTerm (t : L.Term X) : (ofTerm (P := P) t).toTerm = t := rfl
@[simp] theorem ofTerm_toTerm (s : TermSpace P) : ofTerm s.toTerm = s := rfl

/-- Pseudometric space structure on `TermSpace P` given by `P.pathDist`. -/
noncomputable instance instPseudoMetricSpace [PseudoMetricSpace X] :
    PseudoMetricSpace (TermSpace P) where
  dist s t := P.pathDist s.toTerm t.toTerm
  dist_self s := P.pathDist_self s.toTerm
  dist_comm s t := P.pathDist_comm s.toTerm t.toTerm
  dist_triangle s t u := P.pathDist_triangle s.toTerm t.toTerm u.toTerm

/-- Distance between wrapped formal terms `ofTerm s` and `ofTerm t` equals `P.pathDist s t`. -/
@[simp, grind =]
theorem dist_ofTerm [PseudoMetricSpace X] (P : QuantPresentation L X J G) (s t : L.Term X) :
    dist (ofTerm (P := P) s) (ofTerm (P := P) t) = P.pathDist s t := rfl

/-- Distance between elements of `TermSpace P` equals `P.pathDist` of their underlying terms. -/
theorem dist_eq_pathDist [PseudoMetricSpace X] (s t : TermSpace P) :
    dist s t = P.pathDist s.toTerm t.toTerm := rfl

/-- `TermSpace P` is a bounded pseudometric space. -/
instance instBoundedSpace [PseudoMetricSpace X] : BoundedSpace (TermSpace P) :=
  Metric.boundedSpace_iff.mpr ⟨1, fun s t ↦ P.pathDist_le_one s.toTerm t.toTerm⟩

/-- The diameter of `TermSpace P` is at most `1`. -/
theorem diam_termSpace_le_one [PseudoMetricSpace X] (P : QuantPresentation L X J G) :
    Metric.diam (Set.univ : Set (TermSpace P)) ≤ 1 :=
  Metric.diam_le_of_forall_dist_le zero_le_one fun s _ t _ ↦ P.pathDist_le_one s.toTerm t.toTerm

/-- Syntactic `L`-structure on `TermSpace P`. -/
instance instStructure : L.Structure (TermSpace P) where
  funMap f ts := ofTerm (Term.func f fun i ↦ (ts i).toTerm)
  RelMap _ _ := False

@[simp, grind =] theorem funMap_termSpace {n : ℕ} (f : L.Functions n)
    (ts : Fin n → TermSpace P) :
    Structure.funMap (L := L) f ts = ofTerm (Term.func f fun i ↦ (ts i).toTerm) := rfl
@[simp, grind =] theorem relMap_termSpace {n : ℕ} (r : L.Relations n)
    (ts : Fin n → TermSpace P) : Structure.RelMap (L := L) r ts ↔ False := Iff.rfl

/-- Term realization commutes with wrapping variable values via `TermSpace.ofTerm`. -/
theorem realize_ofTerm_comp {α : Type*} (t : L.Term α) (v : α → L.Term X) :
    t.realize (fun a ↦ ofTerm (P := P) (v a)) = ofTerm (P := P) (t.realize v) := by
  induction t with | var => rfl | func _ _ ih => simp [Term.realize_func, ih]

/-- `TermSpace P` is a weighted metric `L`-algebra for `P.sig`. -/
instance instIsWeightedAlgebra [PseudoMetricSpace X] :
    IsWeightedAlgebra P.sig (TermSpace P) where
  dist_funMap_le σ u v := P.pathDist_func_le σ (fun i ↦ (u i).toTerm) (fun i ↦ (v i).toTerm)

end TermSpace

namespace QuantPresentation

section Maximality

variable {L : Language.{u, v}} {X : Type uX} {J : Type uJ} {G : Type uG}
  [PseudoMetricSpace X] (P : QuantPresentation L X J G)

/-- Maximality of `P.pathDist`: any compatible pseudometric `ρ` on `L.Term X` of diameter at most
one is pointwise bounded above by `P.pathDist`. -/
theorem le_pathDist_of_compatible (ρ : L.Term X → L.Term X → ℝ)
    (hself : ∀ t, ρ t t = 0) (hcomm : ∀ s t, ρ s t = ρ t s)
    (htri : ∀ s t u, ρ s u ≤ ρ s t + ρ t u) (hone : ∀ s t, ρ s t ≤ 1)
    (hfun : ∀ {n : ℕ} (σ : L.Functions n) (u v : Fin n → L.Term X),
      ρ (Term.func σ u) (Term.func σ v) ≤ ∑ i : Fin n, P.sig.weight σ i * ρ (u i) (v i))
    (hvar : ∀ x y : X, ρ (Term.var x) (Term.var y) ≤ dist x y)
    (hlaw : ∀ (j : J) (σ : Fin (P.laws j).arity → L.Term X),
      ρ ((P.laws j).lhs.realize σ) ((P.laws j).rhs.realize σ) ≤ (P.laws j).tol)
    (hground : ∀ g : G, ρ (P.grounds g).lhs (P.grounds g).rhs ≤ (P.grounds g).tol) :
    ∀ s t : L.Term X, ρ s t ≤ P.pathDist s t := by
  let pm : PseudoMetricSpace (L.Term X) :=
    { dist := ρ, dist_self := hself, dist_comm := hcomm, dist_triangle := htri }
  have hAlg : @IsWeightedAlgebra L P.sig (L.Term X) pm _ := ⟨fun σ u v ↦ by
    change ρ (Structure.funMap σ u) (Structure.funMap σ v) ≤
      ∑ i : Fin _, P.sig.weight σ i * ρ (u i) (v i)
    simpa [Term.funMap_termStructure] using hfun σ u v⟩
  have hbase : ∀ {u v : L.Term X} (b : BaseEdge P u v), ρ u v ≤ b.cost := by
    intro u v b
    cases b with
    | gen x y => exact hvar x y
    | diamOne => exact hone _ _
    | lawFwd j σ => exact hlaw j σ
    | lawBwd j σ => rw [hcomm]; exact hlaw j σ
    | groundFwd g => exact hground g
    | groundBwd g => rw [hcomm]; exact hground g
  have hedge : ∀ {s t : L.Term X} (e : ElemEdge P s t), ρ s t ≤ e.cost := by
    intro s t e
    cases e with
    | mk ctx base =>
      have hctx := @TermContext.dist_evalContext_le L X (L.Term X) pm _ P.sig hAlg Term.var ctx
      have hplug : ∀ w : L.Term X, ctx.evalContext Term.var w = ctx.plug w := fun w ↦ by
        have hrw := TermContext.realize_plug_eq_evalContext (M := L.Term X) Term.var ctx w
        rw [Term.realize_var_id, Term.realize_var_id] at hrw
        exact hrw.symm
      simp only [hplug] at hctx
      exact (hctx _ _).trans
        (mul_le_mul_of_nonneg_left (hbase base) (TermContext.weight_nonneg _ _))
  have hpath : ∀ {s t : L.Term X} (p : TermPath P s t), ρ s t ≤ p.cost := by
    intro s t p
    induction p with
    | nil t => exact (hself t).le
    | cons e _ ih => exact (htri _ _ _).trans (add_le_add (hedge e) ih)
  exact fun s t ↦ P.le_pathDist_iff.mpr fun p ↦ hpath p

/-- Maximality corollary for an arbitrary `PseudoMetricSpace` instance on `L.Term X`. -/
theorem dist_le_pathDist_of_pseudoMetric [pm : PseudoMetricSpace (L.Term X)]
    [IsWeightedAlgebra P.sig (L.Term X)]
    (hone : ∀ s t : L.Term X, dist s t ≤ 1)
    (hvar : ∀ x y : X, dist (Term.var x : L.Term X) (Term.var y) ≤ dist x y)
    (hlaw : ∀ j : J, (P.laws j).HoldsIn (L.Term X))
    (hground : ∀ g : G, (P.grounds g).HoldsAlong (Term.var : X → L.Term X)) :
    ∀ s t : L.Term X, dist s t ≤ P.pathDist s t :=
  P.le_pathDist_of_compatible dist dist_self dist_comm dist_triangle hone
    (fun σ u v ↦ by simpa [Term.funMap_termStructure] using
      IsWeightedAlgebra.dist_funMap_le (S := P.sig) σ u v)
    hvar (fun j σ ↦ hlaw j σ)
    (fun g ↦ by simpa [Term.realize_var_id] using hground g)

end Maximality

end QuantPresentation

/-! ### Metric Quotient, Completion, and Free Realization -/

section MetricQuotient

variable {L : Language.{u, v}} {X : Type uX} {J : Type uJ} {G : Type uG}

/-- Metric separation quotient `T / ∼` of `TermSpace P`, identifying terms at zero distance. -/
def TermQuot [PseudoMetricSpace X] (P : QuantPresentation L X J G) : Type (max u uX) :=
  SeparationQuotient (TermSpace P)

namespace TermQuot

variable [PseudoMetricSpace X] (P : QuantPresentation L X J G)

/-- Metric space structure on `TermQuot P`. -/
noncomputable instance instMetricSpace : MetricSpace (TermQuot P) :=
  inferInstanceAs <| MetricSpace (SeparationQuotient (TermSpace P))

/-- Canonical quotient map sending `t : L.Term X` to its class in `TermQuot P`. -/
noncomputable def mk (t : L.Term X) : TermQuot P :=
  SeparationQuotient.mk (TermSpace.ofTerm (P := P) t)

@[simp, grind =] theorem dist_mk (s t : L.Term X) :
    dist (mk P s) (mk P t) = P.pathDist s t :=
  SeparationQuotient.dist_mk (TermSpace.ofTerm (P := P) s) (TermSpace.ofTerm (P := P) t)

@[simp] theorem mk_eq_iff (s t : L.Term X) : mk P s = mk P t ↔ P.pathDist s t = 0 :=
  SeparationQuotient.mk_eq_mk.trans Metric.inseparable_iff

/-- `TermQuot P` is a bounded metric space. -/
instance instBoundedSpace : BoundedSpace (TermQuot P) :=
  Metric.boundedSpace_iff.mpr ⟨1, by
    refine SeparationQuotient.surjective_mk.forall₂.mpr fun s t ↦ ?_
    change dist (mk P s.toTerm) (mk P t.toTerm) ≤ 1
    rw [dist_mk]
    exact P.pathDist_le_one s.toTerm t.toTerm⟩

/-- The diameter of `TermQuot P` is at most `1`. -/
theorem diam_le_one : Metric.diam (Set.univ : Set (TermQuot P)) ≤ 1 := by
  refine Metric.diam_le_of_forall_dist_le zero_le_one ?_
  simp only [Set.mem_univ, forall_true_left]
  refine SeparationQuotient.surjective_mk.forall₂.mpr fun s t ↦ ?_
  change dist (mk P s.toTerm) (mk P t.toTerm) ≤ 1
  rw [dist_mk]
  exact P.pathDist_le_one s.toTerm t.toTerm

/-- Quotient `L`-structure on `TermQuot P`. -/
noncomputable instance instStructure : L.Structure (TermQuot P) where
  funMap {n} σ q :=
    _root_.Quotient.finLiftOn (S := fun _ : Fin n ↦ inseparableSetoid (TermSpace P)) q
      (fun u ↦ SeparationQuotient.mk (Structure.funMap σ u))
      fun u v huv ↦ SeparationQuotient.mk_eq_mk.mpr <| Metric.inseparable_iff.mpr <| by
        have hzero : ∀ i, dist (u i) (v i) = 0 := fun i ↦ Metric.inseparable_iff.mp (huv i)
        have hle : dist (Structure.funMap (L := L) σ u) (Structure.funMap (L := L) σ v) ≤ 0 :=
          (IsWeightedAlgebra.dist_funMap_le (S := P.sig) σ u v).trans_eq (by simp [hzero])
        exact le_antisymm hle dist_nonneg
  RelMap _ _ := False

@[simp] theorem funMap_mk_comp {n : ℕ} (σ : L.Functions n) (ts : Fin n → L.Term X) :
    Structure.funMap (L := L) σ (mk P ∘ ts) = mk P (Term.func σ ts) :=
  congrFun₂ (_root_.Quotient.finLiftOn_mk
    (S := fun _ : Fin n ↦ inseparableSetoid (TermSpace P)) (β := TermQuot P)
    (fun i ↦ TermSpace.ofTerm (P := P) (ts i)))
    (fun u ↦ SeparationQuotient.mk (Structure.funMap σ u)) _

@[simp, grind =] theorem relMap_mk {n : ℕ} (r : L.Relations n) (ts : Fin n → TermQuot P) :
    Structure.RelMap (L := L) r ts ↔ False := Iff.rfl

/-- `TermQuot P` is a weighted metric `L`-algebra for `P.sig`. -/
instance instIsWeightedAlgebra : IsWeightedAlgebra P.sig (TermQuot P) where
  dist_funMap_le {n} σ u v := by
    refine _root_.Quotient.induction_on_fintype_pi
      (S := fun _ : Fin n ↦ inseparableSetoid (TermSpace P)) u fun u ↦ ?_
    refine _root_.Quotient.induction_on_fintype_pi
      (S := fun _ : Fin n ↦ inseparableSetoid (TermSpace P)) v fun v ↦ ?_
    change dist (Structure.funMap (L := L) σ (mk P ∘ fun i ↦ (u i).toTerm))
      (Structure.funMap (L := L) σ (mk P ∘ fun i ↦ (v i).toTerm)) ≤
      ∑ i : Fin n, P.sig.weight σ i * dist (mk P (u i).toTerm) (mk P (v i).toTerm)
    simp only [funMap_mk_comp, dist_mk]
    exact P.pathDist_func_le σ (fun i ↦ (u i).toTerm) (fun i ↦ (v i).toTerm)

end TermQuot

end MetricQuotient

section FreeRealizationSection

variable {L : Language.{u, v}} {X : Type uX} {J : Type uJ} {G : Type uG}

/-- Free complete metric `L`-algebra `F_ε(X)` associated to `P`, defined as the Hausdorff
metric completion of `TermSpace P`. -/
def FreeRealization [PseudoMetricSpace X] (P : QuantPresentation L X J G) : Type (max u uX) :=
  UniformSpace.Completion (TermSpace P)

namespace FreeRealization

/-- Recursive coordinatewise extension of an `n`-ary function `(Fin n → α) → β` to
`(Fin n → UniformSpace.Completion α) → β`. -/
noncomputable def extendFin {α β : Type*}
    [PseudoMetricSpace α] [MetricSpace β] [CompleteSpace β] :
    ∀ (n : ℕ), ((Fin n → α) → β) → (Fin n → UniformSpace.Completion α) → β
  | 0, f, _ => f Fin.elim0
  | n + 1, f, x =>
    UniformSpace.Completion.extension
      (fun a ↦ extendFin n (fun u ↦ f (Fin.cons a u)) (Fin.tail x)) (x 0)

private lemma extendFin_spec {α β : Type*}
    [PseudoMetricSpace α] [MetricSpace β] [CompleteSpace β] :
    ∀ (n : ℕ) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
      ∀ (f : (Fin n → α) → β),
        (∀ u v : Fin n → α, dist (f u) (f v) ≤ ∑ i : Fin n, w i * dist (u i) (v i)) →
        (∀ u : Fin n → α,
          extendFin n f (fun i ↦ (u i : UniformSpace.Completion α)) = f u) ∧
        (∀ x y : Fin n → UniformSpace.Completion α,
          dist (extendFin n f x) (extendFin n f y) ≤ ∑ i : Fin n, w i * dist (x i) (y i))
  | 0, _, _, f, _ => ⟨fun u ↦ congrArg f (funext finZeroElim), fun _ _ ↦ by simp [extendFin]⟩
  | n + 1, w, hw, f, hf => by
    have hslice : ∀ a : α,
        (∀ u : Fin n → α,
          extendFin n (fun u ↦ f (Fin.cons a u))
            (fun i ↦ (u i : UniformSpace.Completion α)) = f (Fin.cons a u)) ∧
        (∀ y₁ y₂ : Fin n → UniformSpace.Completion α,
          dist (extendFin n (fun u ↦ f (Fin.cons a u)) y₁)
               (extendFin n (fun u ↦ f (Fin.cons a u)) y₂) ≤
            ∑ i : Fin n, Fin.tail w i * dist (y₁ i) (y₂ i)) := fun a ↦
      extendFin_spec n (Fin.tail w) (fun i ↦ hw i.succ) (fun u ↦ f (Fin.cons a u)) fun u v ↦ by
        refine (hf (Fin.cons a u) (Fin.cons a v)).trans_eq ?_
        rw [Fin.sum_univ_succ]; simp [Fin.tail]
    have hcont_y : ∀ a : α, Continuous
        (fun y : Fin n → UniformSpace.Completion α ↦
          extendFin n (fun u ↦ f (Fin.cons a u)) y) := fun a ↦
      (uniformContinuous_of_weighted_bound (Fin.tail w) (fun i ↦ hw i.succ)
        (fun y ↦ extendFin n (fun u ↦ f (Fin.cons a u)) y) (hslice a).2).continuous
    have hdense : DenseRange
        (fun u : Fin n → α ↦ fun i : Fin n ↦ (u i : UniformSpace.Completion α)) :=
      DenseRange.piMap fun _ ↦ UniformSpace.Completion.denseRange_coe
    have hbound_y : ∀ (a₁ a₂ : α) (y : Fin n → UniformSpace.Completion α),
        dist (extendFin n (fun u ↦ f (Fin.cons a₁ u)) y)
             (extendFin n (fun u ↦ f (Fin.cons a₂ u)) y) ≤ w 0 * dist a₁ a₂ := by
      intro a₁ a₂ y
      have hclosed : IsClosed
          { z : Fin n → UniformSpace.Completion α |
            dist (extendFin n (fun u ↦ f (Fin.cons a₁ u)) z)
                 (extendFin n (fun u ↦ f (Fin.cons a₂ u)) z) ≤ w 0 * dist a₁ a₂ } :=
        isClosed_le (continuous_dist.comp ((hcont_y a₁).prodMk (hcont_y a₂))) continuous_const
      refine hdense.induction_on y hclosed fun u ↦ ?_
      rw [(hslice a₁).1 u, (hslice a₂).1 u]
      refine (hf (Fin.cons a₁ u) (Fin.cons a₂ u)).trans_eq ?_
      rw [Fin.sum_univ_succ]; simp
    let K : NNReal := ⟨w 0, hw 0⟩
    have hK : (K : ℝ) = w 0 := rfl
    have hlip_y : ∀ y : Fin n → UniformSpace.Completion α,
        LipschitzWith K (fun a ↦ extendFin n (fun u ↦ f (Fin.cons a u)) y) := fun y ↦
      LipschitzWith.of_dist_le_mul fun a₁ a₂ ↦ by rw [hK]; exact hbound_y a₁ a₂ y
    refine ⟨fun u ↦ ?_, fun x y ↦ ?_⟩
    · simp only [extendFin]
      rw [UniformSpace.Completion.extension_coe (hlip_y _).uniformContinuous]
      have htail : (Fin.tail fun i : Fin (n + 1) ↦ (u i : UniformSpace.Completion α)) =
          fun i : Fin n ↦ (Fin.tail u i : UniformSpace.Completion α) := rfl
      rw [htail, (hslice (u 0)).1 (Fin.tail u), Fin.cons_self_tail]
    · have h1 :
          dist (extendFin (n + 1) f x)
               (UniformSpace.Completion.extension
                 (fun a ↦ extendFin n (fun u ↦ f (Fin.cons a u)) (Fin.tail x)) (y 0)) ≤
            w 0 * dist (x 0) (y 0) := by
        rw [← hK]
        exact (LipschitzWith.completion_extension (hlip_y (Fin.tail x))).dist_le_mul (x 0) (y 0)
      have h2 :
          dist (UniformSpace.Completion.extension
                 (fun a ↦ extendFin n (fun u ↦ f (Fin.cons a u)) (Fin.tail x)) (y 0))
               (extendFin (n + 1) f y) ≤
            ∑ i : Fin n, w i.succ * dist (x i.succ) (y i.succ) := by
        have hc₁ : Continuous (UniformSpace.Completion.extension
            (fun a ↦ extendFin n (fun u ↦ f (Fin.cons a u)) (Fin.tail x))) :=
          UniformSpace.Completion.continuous_extension
        have hc₂ : Continuous (UniformSpace.Completion.extension
            (fun a ↦ extendFin n (fun u ↦ f (Fin.cons a u)) (Fin.tail y))) :=
          UniformSpace.Completion.continuous_extension
        have hclosed : IsClosed
            { z : UniformSpace.Completion α |
              dist (UniformSpace.Completion.extension
                     (fun a ↦ extendFin n (fun u ↦ f (Fin.cons a u)) (Fin.tail x)) z)
                   (UniformSpace.Completion.extension
                     (fun a ↦ extendFin n (fun u ↦ f (Fin.cons a u)) (Fin.tail y)) z) ≤
                ∑ i : Fin n, w i.succ * dist (x i.succ) (y i.succ) } :=
          isClosed_le (hc₁.dist hc₂) continuous_const
        dsimp only [extendFin]
        refine UniformSpace.Completion.induction_on (y 0) hclosed fun a ↦ ?_
        rw [UniformSpace.Completion.extension_coe (hlip_y (Fin.tail x)).uniformContinuous,
          UniformSpace.Completion.extension_coe (hlip_y (Fin.tail y)).uniformContinuous]
        exact (hslice a).2 (Fin.tail x) (Fin.tail y)
      calc
        dist (extendFin (n + 1) f x) (extendFin (n + 1) f y)
            ≤ dist (extendFin (n + 1) f x)
                   (UniformSpace.Completion.extension
                     (fun a ↦ extendFin n (fun u ↦ f (Fin.cons a u)) (Fin.tail x)) (y 0)) +
              dist (UniformSpace.Completion.extension
                     (fun a ↦ extendFin n (fun u ↦ f (Fin.cons a u)) (Fin.tail x)) (y 0))
                   (extendFin (n + 1) f y) := dist_triangle _ _ _
        _ ≤ w 0 * dist (x 0) (y 0) + ∑ i : Fin n, w i.succ * dist (x i.succ) (y i.succ) :=
          add_le_add h1 h2
        _ = ∑ i : Fin (n + 1), w i * dist (x i) (y i) :=
          (Fin.sum_univ_succ (fun i : Fin (n + 1) ↦ w i * dist (x i) (y i))).symm

end FreeRealization

section Instances

variable [PseudoMetricSpace X] (P : QuantPresentation L X J G)

/-- Metric space structure on `FreeRealization P`. -/
noncomputable instance instMetricSpaceFreeRealization : MetricSpace (FreeRealization P) :=
  inferInstanceAs <| MetricSpace (UniformSpace.Completion (TermSpace P))

/-- Completeness of `FreeRealization P`. -/
instance instCompleteSpaceFreeRealization : CompleteSpace (FreeRealization P) :=
  inferInstanceAs <| CompleteSpace (UniformSpace.Completion (TermSpace P))

/-- Canonical embedding of formal terms `L.Term X` into `FreeRealization P`. -/
noncomputable def freeTermCoe (t : L.Term X) : FreeRealization P :=
  (TermSpace.ofTerm (P := P) t : UniformSpace.Completion (TermSpace P))

@[simp, grind =] theorem dist_freeTermCoe (s t : L.Term X) :
    dist (freeTermCoe P s) (freeTermCoe P t) = P.pathDist s t :=
  UniformSpace.Completion.dist_eq (TermSpace.ofTerm (P := P) s) (TermSpace.ofTerm (P := P) t)

@[simp] theorem freeTermCoe_eq_iff (s t : L.Term X) :
    freeTermCoe P s = freeTermCoe P t ↔ P.pathDist s t = 0 := by
  rw [← dist_eq_zero, dist_freeTermCoe]

/-- Formal terms have dense image in `FreeRealization P`. -/
theorem denseRange_freeTermCoe : DenseRange (freeTermCoe P) := by
  have hrange : Set.range (freeTermCoe P) =
      Set.range ((↑) : TermSpace P → UniformSpace.Completion (TermSpace P)) := by
    ext u; exact ⟨fun ⟨t, ht⟩ ↦ ⟨TermSpace.ofTerm t, ht⟩, fun ⟨s, hs⟩ ↦ ⟨s.toTerm, hs⟩⟩
  rw [DenseRange, hrange]
  exact UniformSpace.Completion.denseRange_coe (α := TermSpace P)

/-- Canonical generator map `η_ε : X → FreeRealization P`. -/
noncomputable def freeEta (x : X) : FreeRealization P := freeTermCoe P (Term.var x)

/-- Definitional equality for `freeEta`. -/
theorem freeEta_def : freeEta P = fun x ↦ freeTermCoe P (Term.var x) := rfl

@[simp, grind =] theorem dist_freeEta_eq_pathDist (x y : X) :
    dist (freeEta P x) (freeEta P y) = P.pathDist (Term.var x) (Term.var y) :=
  dist_freeTermCoe P (Term.var x) (Term.var y)

/-- `freeEta P` does not expand distances. -/
theorem dist_freeEta_le (x y : X) : dist (freeEta P x) (freeEta P y) ≤ dist x y :=
  (dist_freeEta_eq_pathDist P x y).trans_le (P.pathDist_var_le x y)

/-- `freeEta P` is `1`-Lipschitz. -/
theorem lipschitzWith_freeEta : LipschitzWith 1 (freeEta P) :=
  LipschitzWith.mk_one (dist_freeEta_le P)

/-- Every pair of points in `FreeRealization P` has distance at most `1`. -/
theorem dist_freeRealization_le_one (u v : FreeRealization P) : dist u v ≤ 1 := by
  refine UniformSpace.Completion.induction_on₂ u v ?_ ?_
  · exact isClosed_le UniformSpace.Completion.uniformContinuous_dist.continuous continuous_const
  · intro s t
    change dist (freeTermCoe P s.toTerm) (freeTermCoe P t.toTerm) ≤ 1
    rw [dist_freeTermCoe]; exact P.pathDist_le_one s.toTerm t.toTerm

/-- `FreeRealization P` is a bounded metric space. -/
instance instBoundedSpaceFreeRealization : BoundedSpace (FreeRealization P) :=
  Metric.boundedSpace_iff.mpr ⟨1, dist_freeRealization_le_one P⟩

/-- The diameter of `FreeRealization P` is at most `1`. -/
theorem diam_freeRealization_le_one : Metric.diam (Set.univ : Set (FreeRealization P)) ≤ 1 :=
  Metric.diam_le_of_forall_dist_le zero_le_one fun u _ v _ ↦ dist_freeRealization_le_one P u v

/-- Nonemptiness of `FreeRealization P` when `X` is nonempty. -/
instance instNonemptyFreeRealization [Nonempty X] : Nonempty (FreeRealization P) :=
  Nonempty.map (freeEta P) inferInstance

/-- `L`-structure on `FreeRealization P` extending the syntactic operations by continuity. -/
noncomputable instance instStructureFreeRealization : L.Structure (FreeRealization P) where
  funMap {n} σ x :=
    FreeRealization.extendFin n
      (fun u : Fin n → TermSpace P ↦ freeTermCoe P (Term.func σ fun i ↦ (u i).toTerm)) x
  RelMap _ _ := False

private lemma extendFin_freeTermCoe_spec {n : ℕ} (σ : L.Functions n) :
    (∀ u : Fin n → TermSpace P,
      FreeRealization.extendFin n
        (fun v : Fin n → TermSpace P ↦ freeTermCoe P (Term.func σ fun i ↦ (v i).toTerm))
        (fun i ↦ (u i : UniformSpace.Completion (TermSpace P))) =
        freeTermCoe P (Term.func σ fun i ↦ (u i).toTerm)) ∧
    (∀ x y : Fin n → UniformSpace.Completion (TermSpace P),
      dist (FreeRealization.extendFin n
             (fun v : Fin n → TermSpace P ↦ freeTermCoe P (Term.func σ fun i ↦ (v i).toTerm)) x)
           (FreeRealization.extendFin n
             (fun v : Fin n → TermSpace P ↦ freeTermCoe P (Term.func σ fun i ↦ (v i).toTerm)) y) ≤
        ∑ i : Fin n, P.sig.weight σ i * dist (x i) (y i)) :=
  FreeRealization.extendFin_spec n (P.sig.weight σ) (P.sig.weight_nonneg σ)
    (fun u : Fin n → TermSpace P ↦ freeTermCoe P (Term.func σ fun i ↦ (u i).toTerm))
    fun u v ↦ by
      simpa [dist_freeTermCoe, TermSpace.dist_eq_pathDist] using
        P.pathDist_func_le σ (fun i ↦ (u i).toTerm) (fun i ↦ (v i).toTerm)

/-- `FreeRealization P` is a weighted metric `L`-algebra for `P.sig`. -/
instance instIsWeightedAlgebraFreeRealization : IsWeightedAlgebra P.sig (FreeRealization P) where
  dist_funMap_le σ x y := (extendFin_freeTermCoe_spec P σ).2 x y

/-- `freeTermCoe P` commutes with every function symbol of `L`. -/
@[simp] theorem freeTermCoe_func {n : ℕ} (σ : L.Functions n) (ts : Fin n → L.Term X) :
    freeTermCoe P (Term.func σ ts) = Structure.funMap (L := L) σ (freeTermCoe P ∘ ts) :=
  ((extendFin_freeTermCoe_spec P σ).1 fun i ↦ TermSpace.ofTerm (P := P) (ts i)).symm

/-- Realizing a term `t : L.Term X` along `freeEta P` coincides with `freeTermCoe P t`. -/
@[simp] theorem realize_freeEta_eq_freeTermCoe (t : L.Term X) :
    t.realize (freeEta P) = freeTermCoe P t := by
  induction t with
  | var => rfl
  | func _ ts ih =>
    simp only [Term.realize_func]
    rw [show (fun i ↦ (ts i).realize (freeEta P)) = freeTermCoe P ∘ ts from funext ih,
      ← freeTermCoe_func]

/-- Realizing a `Fin m`-term along `freeTermCoe P ∘ σ` equals `freeTermCoe P (t.realize σ)`. -/
theorem realize_comp_freeTermCoe {m : ℕ} (t : L.Term (Fin m)) (σ : Fin m → L.Term X) :
    t.realize (freeTermCoe P ∘ σ) = freeTermCoe P (t.realize σ) := by
  induction t with
  | var => rfl
  | func _ ts ih =>
    simp only [Term.realize_func]
    rw [show (fun i ↦ (ts i).realize (freeTermCoe P ∘ σ)) =
        freeTermCoe P ∘ fun i ↦ (ts i).realize σ from funext ih,
      ← freeTermCoe_func, Term.funMap_termStructure]

/-- Every universal quantitative law of `P` holds in `FreeRealization P`. -/
theorem holdsIn_freeRealization (j : J) : (P.laws j).HoldsIn (FreeRealization P) := by
  intro u
  let law := P.laws j
  have hclosed : IsClosed
      { v : Fin law.arity → FreeRealization P |
        dist (law.lhs.realize v) (law.rhs.realize v) ≤ law.tol } :=
    isClosed_le (continuous_dist.comp ((IsWeightedAlgebra.continuous_realize P.sig law.lhs).prodMk
      (IsWeightedAlgebra.continuous_realize P.sig law.rhs))) continuous_const
  have hdense : DenseRange (fun σ : Fin law.arity → TermSpace P ↦
      fun i : Fin law.arity ↦ (σ i : UniformSpace.Completion (TermSpace P))) :=
    DenseRange.piMap fun _ ↦ UniformSpace.Completion.denseRange_coe
  refine hdense.induction_on u hclosed fun σ ↦ ?_
  have hcomp : (fun i : Fin law.arity ↦ (σ i : UniformSpace.Completion (TermSpace P))) =
      freeTermCoe P ∘ fun i ↦ (σ i).toTerm := rfl
  rw [hcomp, realize_comp_freeTermCoe, realize_comp_freeTermCoe, dist_freeTermCoe]
  exact P.pathDist_law_le j (fun i ↦ (σ i).toTerm)

/-- For any nonempty generator space `X`, `FreeRealization P` is an admissible model of `P`. -/
theorem isAdmissibleModel_freeRealization [Nonempty X] :
    P.IsAdmissibleModel (FreeRealization P) :=
  ⟨inferInstance, inferInstance, inferInstance, diam_freeRealization_le_one P,
    inferInstance, holdsIn_freeRealization P⟩

/-- The canonical generator map `freeEta P : X → FreeRealization P` is an admissible generator
assignment for `P`. -/
theorem isAdmissibleAssignment_freeEta : P.IsAdmissibleAssignment (freeEta P) := by
  refine ⟨dist_freeEta_le P, fun g ↦ ?_⟩
  rw [GroundConstraint.holdsAlong_iff, realize_freeEta_eq_freeTermCoe,
    realize_freeEta_eq_freeTermCoe, dist_freeTermCoe]
  exact P.pathDist_ground_le g

end Instances

section UniversalProperty

/-- Every admissible generator assignment `f : X → M` into an admissible model `M` contracts
term distances relative to `P.pathDist`. -/
theorem dist_realize_le_pathDist [PseudoMetricSpace X] (P : QuantPresentation L X J G)
    {M : Type*} [MetricSpace M] [L.Structure M] (hM : P.IsAdmissibleModel M)
    {f : X → M} (hf : P.IsAdmissibleAssignment f) (s t : L.Term X) :
    dist (s.realize f) (t.realize f) ≤ P.pathDist s t := by
  have hAlg : IsWeightedAlgebra P.sig M := hM.2.2.2.2.1
  refine P.le_pathDist_of_compatible (fun u v ↦ dist (u.realize f) (v.realize f))
    (fun u ↦ dist_self _) (fun u v ↦ dist_comm _ _) (fun u v w ↦ dist_triangle _ _ _)
    (fun u v ↦ dist_le_one_of_isAdmissibleRealization hM _ _)
    (fun σ u v ↦ by
      simpa [Term.realize_func] using
        IsWeightedAlgebra.dist_funMap_le (S := P.sig) σ (fun i ↦ (u i).realize f)
          (fun i ↦ (v i).realize f))
    hf.1
    (fun j σ ↦ by
      have hlaw := hM.2.2.2.2.2 j (fun i ↦ (σ i).realize f)
      rw [Term.realize_term_eq_subst, Term.realize_term_eq_subst,
        Term.realize_subst, Term.realize_subst]
      exact hlaw)
    (fun g ↦ hf.2 g) s t

private lemma evalTermSpace_lipschitz [PseudoMetricSpace X] {P : QuantPresentation L X J G}
    {M : Type*} [MetricSpace M] [L.Structure M] (hM : P.IsAdmissibleModel M)
    {f : X → M} (hf : P.IsAdmissibleAssignment f) :
    LipschitzWith 1 (fun s : TermSpace P ↦ s.toTerm.realize f) :=
  LipschitzWith.mk_one fun s t ↦ dist_realize_le_pathDist P hM hf s.toTerm t.toTerm

/-- Universal nonexpansive `L`-homomorphism `FreeRealization P →[L] M` extending an admissible
generator assignment `f : X → M` into an admissible model `M`. -/
noncomputable def freeLift [L.IsAlgebraic] [PseudoMetricSpace X]
    (P : QuantPresentation L X J G) (M : Type*) [MetricSpace M] [L.Structure M]
    (hM : P.IsAdmissibleModel M) (f : X → M) (hf : P.IsAdmissibleAssignment f) :
    FreeRealization P →[L] M where
  toFun :=
    let _ : CompleteSpace M := hM.1
    UniformSpace.Completion.extension (fun s : TermSpace P ↦ s.toTerm.realize f)
  map_fun' {n} σ x := by
    let _ : CompleteSpace M := hM.1
    let _ : IsWeightedAlgebra P.sig M := hM.2.2.2.2.1
    let evalTS : TermSpace P → M := fun s ↦ s.toTerm.realize f
    have hlip : LipschitzWith 1 evalTS := evalTermSpace_lipschitz hM hf
    have hclosed : IsClosed
        { z : Fin n → FreeRealization P |
          UniformSpace.Completion.extension evalTS
            (Structure.funMap (L := L) (M := FreeRealization P) σ z) =
            Structure.funMap (L := L) σ
              (fun i ↦ UniformSpace.Completion.extension evalTS (z i)) } :=
      isClosed_eq
        (UniformSpace.Completion.continuous_extension.comp
          (IsWeightedAlgebra.uniformContinuous_funMap (M := FreeRealization P) P.sig σ).continuous)
        ((IsWeightedAlgebra.uniformContinuous_funMap (M := M) P.sig σ).continuous.comp
          (continuous_pi fun i ↦
            UniformSpace.Completion.continuous_extension.comp (continuous_apply i)))
    have hdense : DenseRange (fun u : Fin n → TermSpace P ↦
        fun i : Fin n ↦ (u i : UniformSpace.Completion (TermSpace P))) :=
      DenseRange.piMap fun _ ↦ UniformSpace.Completion.denseRange_coe
    refine hdense.induction_on x hclosed fun u ↦ ?_
    have hcomp : (fun i : Fin n ↦ (u i : UniformSpace.Completion (TermSpace P))) =
        freeTermCoe P ∘ fun i ↦ (u i).toTerm := rfl
    change UniformSpace.Completion.extension evalTS
        (Structure.funMap (L := L) (M := FreeRealization P) σ
          (fun i ↦ (u i : UniformSpace.Completion (TermSpace P)))) =
      Structure.funMap (L := L) σ
        (fun i ↦ UniformSpace.Completion.extension evalTS
          (u i : UniformSpace.Completion (TermSpace P)))
    rw [hcomp, ← freeTermCoe_func]
    have hcoe_ts : ∀ t : L.Term X,
        UniformSpace.Completion.extension evalTS (freeTermCoe P t) = t.realize f := fun t ↦
      UniformSpace.Completion.extension_coe hlip.uniformContinuous (TermSpace.ofTerm (P := P) t)
    change UniformSpace.Completion.extension evalTS
        (freeTermCoe P (Term.func σ fun i ↦ (u i).toTerm)) =
      Structure.funMap (L := L) σ
        (fun i ↦ UniformSpace.Completion.extension evalTS (freeTermCoe P (u i).toTerm))
    rw [hcoe_ts]; simp only [hcoe_ts, Term.realize_func]
  map_rel' {_} r _ _ := isEmptyElim r

/-- Definitional equality for the underlying map of `freeLift`. -/
theorem freeLift_def [L.IsAlgebraic] [PseudoMetricSpace X]
    (P : QuantPresentation L X J G) (M : Type*) [MetricSpace M] [L.Structure M]
    (hM : P.IsAdmissibleModel M) (f : X → M) (hf : P.IsAdmissibleAssignment f) :
    ⇑(freeLift P M hM f hf) =
      let _ : CompleteSpace M := hM.1
      UniformSpace.Completion.extension (fun s : TermSpace P ↦ s.toTerm.realize f) := rfl

@[simp] theorem freeLift_freeTermCoe [L.IsAlgebraic] [PseudoMetricSpace X]
    (P : QuantPresentation L X J G) (M : Type*) [MetricSpace M] [L.Structure M]
    (hM : P.IsAdmissibleModel M) (f : X → M) (hf : P.IsAdmissibleAssignment f) (t : L.Term X) :
    freeLift P M hM f hf (freeTermCoe P t) = t.realize f := by
  let _ : CompleteSpace M := hM.1
  exact UniformSpace.Completion.extension_coe
    (evalTermSpace_lipschitz hM hf).uniformContinuous (TermSpace.ofTerm (P := P) t)

@[simp] theorem freeLift_freeEta [L.IsAlgebraic] [PseudoMetricSpace X]
    (P : QuantPresentation L X J G) (M : Type*) [MetricSpace M] [L.Structure M]
    (hM : P.IsAdmissibleModel M) (f : X → M) (hf : P.IsAdmissibleAssignment f) (x : X) :
    freeLift P M hM f hf (freeEta P x) = f x :=
  freeLift_freeTermCoe P M hM f hf (Term.var x)

/-- `freeLift P M hM f hf` is `1`-Lipschitz. -/
theorem lipschitzWith_freeLift [L.IsAlgebraic] [PseudoMetricSpace X]
    (P : QuantPresentation L X J G) (M : Type*) [MetricSpace M] [L.Structure M]
    (hM : P.IsAdmissibleModel M) (f : X → M) (hf : P.IsAdmissibleAssignment f) :
    LipschitzWith 1 (freeLift P M hM f hf) := by
  let _ : CompleteSpace M := hM.1
  exact LipschitzWith.completion_extension (evalTermSpace_lipschitz hM hf)

/-- `freeLift P M hM f hf` is nonexpansive. -/
theorem dist_freeLift_le [L.IsAlgebraic] [PseudoMetricSpace X]
    (P : QuantPresentation L X J G) (M : Type*) [MetricSpace M] [L.Structure M]
    (hM : P.IsAdmissibleModel M) (f : X → M) (hf : P.IsAdmissibleAssignment f)
    (u v : FreeRealization P) :
    dist (freeLift P M hM f hf u) (freeLift P M hM f hf v) ≤ dist u v := by
  simpa using (lipschitzWith_freeLift P M hM f hf).dist_le_mul u v

private lemma eq_freeLift_of_nonexpansive [L.IsAlgebraic] [PseudoMetricSpace X]
    {P : QuantPresentation L X J G} {M : Type*} [MetricSpace M] [L.Structure M]
    (hM : P.IsAdmissibleModel M) {f : X → M} (hf : P.IsAdmissibleAssignment f)
    {φ : FreeRealization P →[L] M}
    (hφ_lip : ∀ u v : FreeRealization P, dist (φ u) (φ v) ≤ dist u v)
    (hφ_eta : (φ : FreeRealization P → M) ∘ freeEta P = f) :
    φ = freeLift P M hM f hf := by
  have hcont_φ : Continuous (φ : FreeRealization P → M) := (LipschitzWith.mk_one hφ_lip).continuous
  have hcont_lift : Continuous (freeLift P M hM f hf : FreeRealization P → M) :=
    (lipschitzWith_freeLift P M hM f hf).continuous
  have hfun : (φ : FreeRealization P → M) = ⇑(freeLift P M hM f hf) := by
    refine UniformSpace.Completion.ext hcont_φ hcont_lift fun s ↦ ?_
    change φ (freeTermCoe P s.toTerm) = freeLift P M hM f hf (freeTermCoe P s.toTerm)
    rw [← realize_freeEta_eq_freeTermCoe, ← HomClass.realize_term φ, hφ_eta,
      realize_freeEta_eq_freeTermCoe, freeLift_freeTermCoe]
  exact Hom.ext (congr_fun hfun)

/-- Universal mapping property of `FreeRealization P`: for every admissible model `M` and every
admissible generator assignment `f : X → M`, there exists a unique nonexpansive `L`-homomorphism
`φ : FreeRealization P →[L] M` extending `f` along `freeEta P`. -/
theorem existsUnique_nonexpansive_hom [L.IsAlgebraic] [PseudoMetricSpace X]
    (P : QuantPresentation L X J G) (M : Type*) [MetricSpace M] [L.Structure M]
    (hM : P.IsAdmissibleModel M) (f : X → M) (hf : P.IsAdmissibleAssignment f) :
    ∃! φ : FreeRealization P →[L] M,
      (∀ u v : FreeRealization P, dist (φ u) (φ v) ≤ dist u v) ∧
        (φ : FreeRealization P → M) ∘ freeEta P = f :=
  ⟨freeLift P M hM f hf,
    ⟨dist_freeLift_le P M hM f hf, funext (freeLift_freeEta P M hM f hf)⟩,
    fun _ ⟨hφ_lip, hφ_eta⟩ ↦ eq_freeLift_of_nonexpansive hM hf hφ_lip hφ_eta⟩

/-- Universal mapping property of `FreeRealization P` phrased with `LipschitzWith 1`. -/
theorem existsUnique_lipschitzWith_hom [L.IsAlgebraic] [PseudoMetricSpace X]
    (P : QuantPresentation L X J G) (M : Type*) [MetricSpace M] [L.Structure M]
    (hM : P.IsAdmissibleModel M) (f : X → M) (hf : P.IsAdmissibleAssignment f) :
    ∃! φ : FreeRealization P →[L] M,
      LipschitzWith 1 φ ∧ (φ : FreeRealization P → M) ∘ freeEta P = f :=
  ⟨freeLift P M hM f hf,
    ⟨lipschitzWith_freeLift P M hM f hf, funext (freeLift_freeEta P M hM f hf)⟩,
    fun _ ⟨hφ_lip, hφ_eta⟩ ↦
      eq_freeLift_of_nonexpansive hM hf (fun u v ↦ by simpa using hφ_lip.dist_le_mul u v) hφ_eta⟩

/-- Exact semantic-distance formula: for a nonempty generator pseudometric space `X`, `P.pathDist`
equals the supremum of `dist (s.realize f) (t.realize f)` over all admissible models and
admissible assignments. -/
theorem QuantPresentation.pathDist_eq_sSup_admissible {L : Language.{u, v}} {X : Type uX}
    {J : Type uJ} {G : Type uG} [PseudoMetricSpace X] [Nonempty X]
    (P : QuantPresentation L X J G) (s t : L.Term X) :
    P.pathDist s t =
      sSup { r : ℝ | ∃ (M : Type (max u uX)) (_ : MetricSpace M) (_ : L.Structure M)
        (f : X → M), P.IsAdmissibleModel M ∧ P.IsAdmissibleAssignment f ∧
          r = dist (s.realize f) (t.realize f) } := by
  let S : Set ℝ := { r : ℝ | ∃ (M : Type (max u uX)) (_ : MetricSpace M) (_ : L.Structure M)
    (f : X → M), P.IsAdmissibleModel M ∧ P.IsAdmissibleAssignment f ∧
      r = dist (s.realize f) (t.realize f) }
  have hub : ∀ r ∈ S, r ≤ P.pathDist s t := by
    rintro r ⟨M, _, _, f, hM, hf, rfl⟩; exact dist_realize_le_pathDist P hM hf s t
  have hmem : P.pathDist s t ∈ S := by
    refine ⟨FreeRealization P, inferInstance, inferInstance, freeEta P,
      isAdmissibleModel_freeRealization P, isAdmissibleAssignment_freeEta P, ?_⟩
    rw [realize_freeEta_eq_freeTermCoe, realize_freeEta_eq_freeTermCoe, dist_freeTermCoe]
  exact le_antisymm (le_csSup ⟨P.pathDist s t, hub⟩ hmem) (csSup_le ⟨P.pathDist s t, hmem⟩ hub)

/-- Simultaneous attainment of all semantic distances on `(FreeRealization P, freeEta P)`. -/
theorem freeRealization_attains_semantic_distances {L : Language.{u, v}} {X : Type uX}
    {J : Type uJ} {G : Type uG} [PseudoMetricSpace X] [Nonempty X]
    (P : QuantPresentation L X J G) :
    P.IsAdmissibleModel (FreeRealization P) ∧ P.IsAdmissibleAssignment (freeEta P) ∧
      ∀ s t : L.Term X, dist (s.realize (freeEta P)) (t.realize (freeEta P)) = P.pathDist s t :=
  ⟨isAdmissibleModel_freeRealization P, isAdmissibleAssignment_freeEta P, fun s t ↦ by
    rw [realize_freeEta_eq_freeTermCoe, realize_freeEta_eq_freeTermCoe, dist_freeTermCoe]⟩

end UniversalProperty

end FreeRealizationSection

end Papers.arxiv_2610_24927
