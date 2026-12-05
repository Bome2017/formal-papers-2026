module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Lakzian, "A generalization of the
   inverse mapping theorem in infinite dimensions", arXiv:2604.10002 (v1),
   https://arxiv.org/abs/2604.10002. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10002.PropertyA
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue

/-!
# Scale Refinements and C^1 Realization for Property A

This module formalizes under standard Lean axioms Definition 1.2 (all-scales and
locally-uniformly-on-all-scales Property $\mathsf{A}$, the neighborhood-interior topological basis
property, and the frontier-distance estimate), Remark 1.4 (`C^1` maps with invertible
derivatives), and an oscillatory differentiable counterexample to Remark 1.5 from Section 1.1 of
`arXiv:2604.10002v1`.

## Main declarations

- **All-scales hierarchy**: `HasStrongPropAOnAllScales`, `HasPropAOnAllScales`,
  `HasWeaklyContPropAOnAllScales`, `HasQNEPropAOnAllScales`, `HasWeakPropAOnAllScales`,
  `HasStrongLinAOnAllScales`, `HasLinAOnAllScales`, `isTopologicalBasis_interiors_of_onAllScales`,
  `isTopologicalBasis_interiors_of_weakOnAllScales`.
- **Locally-uniformly-on-all-scales hierarchy**: `HasStrongPropALocallyUniformly`,
  `HasPropALocallyUniformly`, `HasWeaklyContPropALocallyUniformly`,
  `HasQNEPropALocallyUniformly`, `HasWeakPropALocallyUniformly`, `HasStrongLinALocallyUniformly`,
  implications to all-scales predicates, and `le_infDist_frontier_of_closedBall_subset`.
- **$C^1$ realization (Remark 1.4)**: `ContDiffOn.hasStrongLinALocallyUniformly`,
  `ContDiffOn.hasStrongLinAOnAllScales`.
- **Oscillatory differentiable counterexample (Remark 1.5)**: `oscDiffExample`,
  `oscDiffExample_def`, `oscDiffExample_zero`, `oscDiffExample_of_ne_zero`,
  `hasFDerivAt_oscDiffExample_zero`, `differentiable_oscDiffExample`,
  `lipschitzOnWith_oscDiffExample`, `not_hasWeakPropAAt_oscDiffExample`,
  `exists_counterexample_differentiable_invertibleDeriv_not_hasWeakPropAAt`.

## Source correspondence

Anchored to `BanachEDIMTarxivApril2026.tex` (`arXiv:2604.10002v1`):
- Definition 1.2 (all-scales and locally-uniformly-on-all-scales Property $\mathsf{A}$,
  lines 506–516): `HasStrongPropAOnAllScales` through `HasLinAOnAllScales`,
  `isTopologicalBasis_interiors_of_onAllScales`, `HasStrongPropALocallyUniformly` through
  `HasStrongLinALocallyUniformly`.
- Remark 1.4 (`\label{rem:C1}`, lines 612–626): `ContDiffOn.hasStrongLinALocallyUniformly`,
  `ContDiffOn.hasStrongLinAOnAllScales`.
- Remark 1.5 (lines 628–630): `oscDiffExample`, `hasFDerivAt_oscDiffExample_zero`,
  `differentiable_oscDiffExample`, `lipschitzOnWith_oscDiffExample`,
  `not_hasWeakPropAAt_oscDiffExample`,
  `exists_counterexample_differentiable_invertibleDeriv_not_hasWeakPropAAt`.

## Statement adjustments

- **Pointwise differentiability in Remark 1.5 (lines 628–630)**: Remark 1.5 asserts that the first
  part of the argument in Remark 1.4 only relies on differentiability at $a$, concluding that a
  Lipschitz map with invertible derivative at $a$ satisfies Property $\mathsf{A}$ at $a$. In fact,
  bounding the Lipschitz constant of the Newton step $\tilde{f}_{a, y, (D_a f)^{-1}}$ on a ball
  $B_r(a)$ requires derivative control across a neighborhood of $a$ (or strict differentiability at
  $a$), not merely Fréchet differentiability at $a$. The map `oscDiffExample`
  ($f(x) = x + 3 x^2 \sin(1 / x)$ for $x \ne 0$, $f(0) = 0$) is everywhere differentiable on
  $\mathbb{R}$, $10$-Lipschitz on $[-1, 1]$, and has invertible Fréchet derivative
  $\mathrm{id}_{\mathbb{R}}$ at $0$, yet fails even weak Property $\mathsf{A}$ at $0$ for every
  choice of auxiliary map $A$ (`not_hasWeakPropAAt_oscDiffExample`,
  `exists_counterexample_differentiable_invertibleDeriv_not_hasWeakPropAAt`). Also builds on the
  $A(0) = 0$ normalization in `Papers.«arxiv-2604.10002».PropertyA`.
-/

@[expose] public section

open Bornology Filter Function Metric Set Topology

namespace Papers.arxiv_2604_10002

/-! ### All-scales and locally-uniformly-on-all-scales predicates -/

section ScaleRefinements

/-- $f : U \to F$ satisfies strong Property $\mathsf{A}$ on $\mathcal{R} \subseteq U$ on all
scales if $\mathcal{R} \subseteq U$ and every open neighborhood $V \subseteq U$ of $a \in
\mathcal{R}$ contains a witness neighborhood $C \subseteq V$ for strong Property $\mathsf{A}$ at
$a$. -/
def HasStrongPropAOnAllScales {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U R : Set E) (f : E → F) : Prop :=
  R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
    ∃ s C A, C ⊆ V ∧ HasStrongPropAWitness U f a s C A

/-- Property $\mathsf{A}$ on $\mathcal{R} \subseteq U$ on all scales. -/
def HasPropAOnAllScales {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U R : Set E) (f : E → F) : Prop :=
  R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
    ∃ s C A, C ⊆ V ∧ HasPropAWitness U f a s C A

/-- Weakly-continuous Property $\mathsf{A}$ on $\mathcal{R} \subseteq U$ on all scales. -/
def HasWeaklyContPropAOnAllScales {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U R : Set E) (f : E → F) : Prop :=
  R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
    ∃ s C A, C ⊆ V ∧ HasWeaklyContPropAWitness U f a s C A

/-- Quasi-nonexpansive Property $\mathsf{A}$ on $\mathcal{R} \subseteq U$ on all scales. -/
def HasQNEPropAOnAllScales {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U R : Set E) (f : E → F) : Prop :=
  R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
    ∃ s C A, C ⊆ V ∧ HasQNEPropAWitness U f a s C A

/-- Weak Property $\mathsf{A}$ on $\mathcal{R} \subseteq U$ on all scales. -/
def HasWeakPropAOnAllScales {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U R : Set E) (f : E → F) : Prop :=
  R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
    ∃ s C A, C ⊆ V ∧ HasWeakPropAWitness U f a s C A

/-- Strong linear Property $\mathsf{A}$ on $\mathcal{R} \subseteq U$ on all scales. -/
def HasStrongLinAOnAllScales {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U R : Set E) (f : E → F) : Prop :=
  R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
    ∃ s C, ∃ A : F →L[ℝ] E, C ⊆ V ∧ HasStrongLinAWitness U f a s C A

/-- Linear Property $\mathsf{A}$ on $\mathcal{R} \subseteq U$ on all scales. -/
def HasLinAOnAllScales {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U R : Set E) (f : E → F) : Prop :=
  R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
    ∃ s C, ∃ A : F →L[ℝ] E, C ⊆ V ∧ HasLinAWitness U f a s C A

/-- Definitional equality for `HasStrongPropAOnAllScales`. -/
theorem hasStrongPropAOnAllScales_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U R : Set E) (f : E → F) :
    HasStrongPropAOnAllScales U R f =
      (R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
        ∃ s C A, C ⊆ V ∧ HasStrongPropAWitness U f a s C A) := rfl

/-- Unfolding equivalence for `HasStrongPropAOnAllScales`. -/
@[simp, grind =]
theorem hasStrongPropAOnAllScales_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U R : Set E} {f : E → F} :
    HasStrongPropAOnAllScales U R f ↔
      R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
        ∃ s C A, C ⊆ V ∧ HasStrongPropAWitness U f a s C A := Iff.rfl

/-- Definitional equality for `HasPropAOnAllScales`. -/
theorem hasPropAOnAllScales_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U R : Set E) (f : E → F) :
    HasPropAOnAllScales U R f =
      (R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
        ∃ s C A, C ⊆ V ∧ HasPropAWitness U f a s C A) := rfl

/-- Unfolding equivalence for `HasPropAOnAllScales`. -/
@[simp, grind =]
theorem hasPropAOnAllScales_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U R : Set E} {f : E → F} :
    HasPropAOnAllScales U R f ↔
      R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
        ∃ s C A, C ⊆ V ∧ HasPropAWitness U f a s C A := Iff.rfl

/-- Definitional equality for `HasWeaklyContPropAOnAllScales`. -/
theorem hasWeaklyContPropAOnAllScales_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U R : Set E) (f : E → F) :
    HasWeaklyContPropAOnAllScales U R f =
      (R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
        ∃ s C A, C ⊆ V ∧ HasWeaklyContPropAWitness U f a s C A) := rfl

/-- Unfolding equivalence for `HasWeaklyContPropAOnAllScales`. -/
@[simp, grind =]
theorem hasWeaklyContPropAOnAllScales_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U R : Set E} {f : E → F} :
    HasWeaklyContPropAOnAllScales U R f ↔
      R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
        ∃ s C A, C ⊆ V ∧ HasWeaklyContPropAWitness U f a s C A := Iff.rfl

/-- Definitional equality for `HasQNEPropAOnAllScales`. -/
theorem hasQNEPropAOnAllScales_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U R : Set E) (f : E → F) :
    HasQNEPropAOnAllScales U R f =
      (R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
        ∃ s C A, C ⊆ V ∧ HasQNEPropAWitness U f a s C A) := rfl

/-- Unfolding equivalence for `HasQNEPropAOnAllScales`. -/
@[simp, grind =]
theorem hasQNEPropAOnAllScales_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U R : Set E} {f : E → F} :
    HasQNEPropAOnAllScales U R f ↔
      R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
        ∃ s C A, C ⊆ V ∧ HasQNEPropAWitness U f a s C A := Iff.rfl

/-- Definitional equality for `HasWeakPropAOnAllScales`. -/
theorem hasWeakPropAOnAllScales_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U R : Set E) (f : E → F) :
    HasWeakPropAOnAllScales U R f =
      (R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
        ∃ s C A, C ⊆ V ∧ HasWeakPropAWitness U f a s C A) := rfl

/-- Unfolding equivalence for `HasWeakPropAOnAllScales`. -/
@[simp, grind =]
theorem hasWeakPropAOnAllScales_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U R : Set E} {f : E → F} :
    HasWeakPropAOnAllScales U R f ↔
      R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
        ∃ s C A, C ⊆ V ∧ HasWeakPropAWitness U f a s C A := Iff.rfl

/-- Definitional equality for `HasStrongLinAOnAllScales`. -/
theorem hasStrongLinAOnAllScales_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U R : Set E) (f : E → F) :
    HasStrongLinAOnAllScales U R f =
      (R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
        ∃ s C, ∃ A : F →L[ℝ] E, C ⊆ V ∧ HasStrongLinAWitness U f a s C A) := rfl

/-- Unfolding equivalence for `HasStrongLinAOnAllScales`. -/
@[simp, grind =]
theorem hasStrongLinAOnAllScales_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U R : Set E} {f : E → F} :
    HasStrongLinAOnAllScales U R f ↔
      R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
        ∃ s C, ∃ A : F →L[ℝ] E, C ⊆ V ∧ HasStrongLinAWitness U f a s C A := Iff.rfl

/-- Definitional equality for `HasLinAOnAllScales`. -/
theorem hasLinAOnAllScales_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U R : Set E) (f : E → F) :
    HasLinAOnAllScales U R f =
      (R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
        ∃ s C, ∃ A : F →L[ℝ] E, C ⊆ V ∧ HasLinAWitness U f a s C A) := rfl

/-- Unfolding equivalence for `HasLinAOnAllScales`. -/
@[simp, grind =]
theorem hasLinAOnAllScales_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U R : Set E} {f : E → F} :
    HasLinAOnAllScales U R f ↔
      R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
        ∃ s C, ∃ A : F →L[ℝ] E, C ⊆ V ∧ HasLinAWitness U f a s C A := Iff.rfl

/-- Strong linear Property $\mathsf{A}$ on all scales implies strong Property $\mathsf{A}$ on
all scales. -/
theorem HasStrongLinAOnAllScales.hasStrongPropAOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U R : Set E} {f : E → F}
    (h : HasStrongLinAOnAllScales U R f) : HasStrongPropAOnAllScales U R f :=
  ⟨h.1, fun a ha V hV haV hVU ↦
    let ⟨s, C, A, hCV, hW⟩ := h.2 a ha V hV haV hVU
    ⟨s, C, A, hCV, hW.hasStrongPropAWitness⟩⟩

/-- Strong Property $\mathsf{A}$ on all scales implies Property $\mathsf{A}$ on all scales. -/
theorem HasStrongPropAOnAllScales.hasPropAOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U R : Set E} {f : E → F}
    (h : HasStrongPropAOnAllScales U R f) : HasPropAOnAllScales U R f :=
  ⟨h.1, fun a ha V hV haV hVU ↦
    let ⟨s, C, A, hCV, hW⟩ := h.2 a ha V hV haV hVU
    ⟨s, C, A, hCV, hW.hasPropAWitness⟩⟩

/-- Linear Property $\mathsf{A}$ on all scales implies weakly-continuous Property $\mathsf{A}$ on
all scales. -/
theorem HasLinAOnAllScales.hasWeaklyContPropAOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U R : Set E} {f : E → F}
    (h : HasLinAOnAllScales U R f) : HasWeaklyContPropAOnAllScales U R f :=
  ⟨h.1, fun a ha V hV haV hVU ↦
    let ⟨s, C, A, hCV, hW⟩ := h.2 a ha V hV haV hVU
    ⟨s, C, A, hCV, hW.hasWeaklyContPropAWitness⟩⟩

/-- Weakly-continuous Property $\mathsf{A}$ on all scales implies Property $\mathsf{A}$ on all
scales. -/
theorem HasWeaklyContPropAOnAllScales.hasPropAOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U R : Set E} {f : E → F}
    (h : HasWeaklyContPropAOnAllScales U R f) : HasPropAOnAllScales U R f :=
  ⟨h.1, fun a ha V hV haV hVU ↦
    let ⟨s, C, A, hCV, hW⟩ := h.2 a ha V hV haV hVU
    ⟨s, C, A, hCV, hW.hasPropAWitness⟩⟩

/-- Strong Property $\mathsf{A}$ on all scales in a complete space implies quasi-nonexpansive
Property $\mathsf{A}$ on all scales. -/
theorem HasStrongPropAOnAllScales.hasQNEPropAOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] {U R : Set E} {f : E → F}
    (h : HasStrongPropAOnAllScales U R f) : HasQNEPropAOnAllScales U R f :=
  ⟨h.1, fun a ha V hV haV hVU ↦
    let ⟨s, C, A, hCV, hW⟩ := h.2 a ha V hV haV hVU
    ⟨s, C, A, hCV, hW.hasQNEPropAWitness⟩⟩

/-- Quasi-nonexpansive Property $\mathsf{A}$ on all scales implies weak Property $\mathsf{A}$ on
all scales. -/
theorem HasQNEPropAOnAllScales.hasWeakPropAOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U R : Set E} {f : E → F}
    (h : HasQNEPropAOnAllScales U R f) : HasWeakPropAOnAllScales U R f :=
  ⟨h.1, fun a ha V hV haV hVU ↦
    let ⟨s, C, A, hCV, hW⟩ := h.2 a ha V hV haV hVU
    ⟨s, C, A, hCV, hW.hasWeakPropAWitness⟩⟩

/-- Strong linear Property $\mathsf{A}$ on all scales implies linear Property $\mathsf{A}$ on all
scales. -/
theorem HasStrongLinAOnAllScales.hasLinAOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U R : Set E} {f : E → F}
    (h : HasStrongLinAOnAllScales U R f) : HasLinAOnAllScales U R f :=
  ⟨h.1, fun a ha V hV haV hVU ↦
    let ⟨s, C, A, hCV, hW⟩ := h.2 a ha V hV haV hVU
    ⟨s, C, A, hCV, hW.hasLinAWitness⟩⟩

/-- When $f : U \to F$ satisfies Property $\mathsf{A}$ on all scales on an open set $U$
(i.e. $\mathcal{R} = U$), the collection of restrictions to $U$ of witness interiors forms a
topological basis for the subspace topology on $U$. -/
theorem isTopologicalBasis_interiors_of_onAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : HasPropAOnAllScales U U f) :
    TopologicalSpace.IsTopologicalBasis
      {W : Set U | ∃ a ∈ U, ∃ s C A, HasPropAWitness U f a s C A ∧
        (Subtype.val '' W) = interior C} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro W ⟨a, -, s, C, A, hW, hW_eq⟩
    have hpre : W = Subtype.val ⁻¹' interior C := by
      rw [← hW_eq]
      exact (preimage_image_eq W Subtype.val_injective).symm
    rw [hpre]
    exact isOpen_interior.preimage continuous_subtype_val
  · intro x u hxu hu
    rw [hU.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen] at hu
    let V : Set E := Subtype.val '' u
    have hVopen : IsOpen V := hu
    have hxV : (x : E) ∈ V := ⟨x, hxu, rfl⟩
    have hVU : V ⊆ U := Subtype.coe_image_subset U u
    obtain ⟨s, C, A, hCV, hW⟩ := hf.2 x.1 x.2 V hVopen hxV hVU
    let W : Set U := Subtype.val ⁻¹' interior C
    have himg : Subtype.val '' W = interior C := by
      ext z
      simp only [W, mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hW.1.2.1 (interior_subset hz), hz⟩⟩
    refine ⟨W, ⟨x.1, x.2, s, C, A, hW, himg⟩, ?_, ?_⟩
    · simpa [W] using hW.1.2.2.2.2.2.1
    · intro z hzW
      have hzV : (z : E) ∈ V := hCV (interior_subset hzW)
      rcases hzV with ⟨z', hz'u, hz'eq⟩
      exact (Subtype.ext hz'eq.symm) ▸ hz'u

/-- When $f : U \to F$ satisfies weak Property $\mathsf{A}$ on all scales on an open set $U$, the
restrictions to $U$ of witness interiors form a topological basis for $U$. -/
theorem isTopologicalBasis_interiors_of_weakOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : HasWeakPropAOnAllScales U U f) :
    TopologicalSpace.IsTopologicalBasis
      {W : Set U | ∃ a ∈ U, ∃ s C A, HasWeakPropAWitness U f a s C A ∧
        (Subtype.val '' W) = interior C} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro W ⟨a, -, s, C, A, hW, hW_eq⟩
    have hpre : W = Subtype.val ⁻¹' interior C := by
      rw [← hW_eq]
      exact (preimage_image_eq W Subtype.val_injective).symm
    rw [hpre]
    exact isOpen_interior.preimage continuous_subtype_val
  · intro x u hxu hu
    rw [hU.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen] at hu
    let V : Set E := Subtype.val '' u
    have hVopen : IsOpen V := hu
    have hxV : (x : E) ∈ V := ⟨x, hxu, rfl⟩
    have hVU : V ⊆ U := Subtype.coe_image_subset U u
    obtain ⟨s, C, A, hCV, hW⟩ := hf.2 x.1 x.2 V hVopen hxV hVU
    let W : Set U := Subtype.val ⁻¹' interior C
    have himg : Subtype.val '' W = interior C := by
      ext z
      simp only [W, mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hW.1.2.1 (interior_subset hz), hz⟩⟩
    refine ⟨W, ⟨x.1, x.2, s, C, A, hW, himg⟩, ?_, ?_⟩
    · simpa [W] using hW.1.2.2.2.2.2.1
    · intro z hzW
      have hzV : (z : E) ∈ V := hCV (interior_subset hzW)
      rcases hzV with ⟨z', hz'u, hz'eq⟩
      exact (Subtype.ext hz'eq.symm) ▸ hz'u

/-- Strong Property $\mathsf{A}$ locally uniformly on all scales on $\mathcal{R} \subseteq U$. -/
def HasStrongPropALocallyUniformly {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U R : Set E) (f : E → F) : Prop :=
  R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
    ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
      ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
        HasStrongPropAWitness U f a s C A ∧
        closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧ diam C ≤ γ * r

/-- Property $\mathsf{A}$ locally uniformly on all scales on $\mathcal{R} \subseteq U$. -/
def HasPropALocallyUniformly {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U R : Set E) (f : E → F) : Prop :=
  R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
    ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
      ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
        HasPropAWitness U f a s C A ∧
        closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧ diam C ≤ γ * r

/-- Weakly-continuous Property $\mathsf{A}$ locally uniformly on all scales on
$\mathcal{R} \subseteq U$. -/
def HasWeaklyContPropALocallyUniformly {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U R : Set E) (f : E → F) : Prop :=
  R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
    ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
      ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
        HasWeaklyContPropAWitness U f a s C A ∧
        closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧ diam C ≤ γ * r

/-- Quasi-nonexpansive Property $\mathsf{A}$ locally uniformly on all scales on
$\mathcal{R} \subseteq U$. -/
def HasQNEPropALocallyUniformly {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U R : Set E) (f : E → F) : Prop :=
  R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
    ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
      ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
        HasQNEPropAWitness U f a s C A ∧
        closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧ diam C ≤ γ * r

/-- Weak Property $\mathsf{A}$ locally uniformly on all scales on $\mathcal{R} \subseteq U$. -/
def HasWeakPropALocallyUniformly {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U R : Set E) (f : E → F) : Prop :=
  R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
    ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
      ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
        HasWeakPropAWitness U f a s C A ∧
        closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧ diam C ≤ γ * r

/-- Strong linear Property $\mathsf{A}$ locally uniformly on all scales on
$\mathcal{R} \subseteq U$. -/
def HasStrongLinALocallyUniformly {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U R : Set E) (f : E → F) : Prop :=
  R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
    ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
      ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C, ∃ A : F →L[ℝ] E,
        HasStrongLinAWitness U f a s C A ∧
        closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧ diam C ≤ γ * r

/-- Definitional equality for `HasStrongPropALocallyUniformly`. -/
theorem hasStrongPropALocallyUniformly_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U R : Set E) (f : E → F) :
    HasStrongPropALocallyUniformly U R f =
      (R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
        ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
          ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
            HasStrongPropAWitness U f a s C A ∧
            closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧
            diam C ≤ γ * r) := rfl

/-- Unfolding equivalence for `HasStrongPropALocallyUniformly`. -/
@[simp, grind =]
theorem hasStrongPropALocallyUniformly_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U R : Set E} {f : E → F} :
    HasStrongPropALocallyUniformly U R f ↔
      R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
        ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
          ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
            HasStrongPropAWitness U f a s C A ∧
            closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧
            diam C ≤ γ * r := Iff.rfl

/-- Definitional equality for `HasPropALocallyUniformly`. -/
theorem hasPropALocallyUniformly_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U R : Set E) (f : E → F) :
    HasPropALocallyUniformly U R f =
      (R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
        ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
          ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
            HasPropAWitness U f a s C A ∧
            closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧
            diam C ≤ γ * r) := rfl

/-- Unfolding equivalence for `HasPropALocallyUniformly`. -/
@[simp, grind =]
theorem hasPropALocallyUniformly_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U R : Set E} {f : E → F} :
    HasPropALocallyUniformly U R f ↔
      R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
        ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
          ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
            HasPropAWitness U f a s C A ∧
            closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧
            diam C ≤ γ * r := Iff.rfl

/-- Definitional equality for `HasWeaklyContPropALocallyUniformly`. -/
theorem hasWeaklyContPropALocallyUniformly_def {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (U R : Set E) (f : E → F) :
    HasWeaklyContPropALocallyUniformly U R f =
      (R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
        ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
          ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
            HasWeaklyContPropAWitness U f a s C A ∧
            closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧
            diam C ≤ γ * r) := rfl

/-- Unfolding equivalence for `HasWeaklyContPropALocallyUniformly`. -/
@[simp, grind =]
theorem hasWeaklyContPropALocallyUniformly_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U R : Set E} {f : E → F} :
    HasWeaklyContPropALocallyUniformly U R f ↔
      R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
        ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
          ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
            HasWeaklyContPropAWitness U f a s C A ∧
            closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧
            diam C ≤ γ * r := Iff.rfl

/-- Definitional equality for `HasQNEPropALocallyUniformly`. -/
theorem hasQNEPropALocallyUniformly_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U R : Set E) (f : E → F) :
    HasQNEPropALocallyUniformly U R f =
      (R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
        ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
          ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
            HasQNEPropAWitness U f a s C A ∧
            closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧
            diam C ≤ γ * r) := rfl

/-- Unfolding equivalence for `HasQNEPropALocallyUniformly`. -/
@[simp, grind =]
theorem hasQNEPropALocallyUniformly_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U R : Set E} {f : E → F} :
    HasQNEPropALocallyUniformly U R f ↔
      R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
        ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
          ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
            HasQNEPropAWitness U f a s C A ∧
            closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧
            diam C ≤ γ * r := Iff.rfl

/-- Definitional equality for `HasWeakPropALocallyUniformly`. -/
theorem hasWeakPropALocallyUniformly_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (U R : Set E) (f : E → F) :
    HasWeakPropALocallyUniformly U R f =
      (R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
        ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
          ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
            HasWeakPropAWitness U f a s C A ∧
            closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧
            diam C ≤ γ * r) := rfl

/-- Unfolding equivalence for `HasWeakPropALocallyUniformly`. -/
@[simp, grind =]
theorem hasWeakPropALocallyUniformly_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {U R : Set E} {f : E → F} :
    HasWeakPropALocallyUniformly U R f ↔
      R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
        ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
          ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
            HasWeakPropAWitness U f a s C A ∧
            closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧
            diam C ≤ γ * r := Iff.rfl

/-- Definitional equality for `HasStrongLinALocallyUniformly`. -/
theorem hasStrongLinALocallyUniformly_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U R : Set E) (f : E → F) :
    HasStrongLinALocallyUniformly U R f =
      (R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
        ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
          ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C, ∃ A : F →L[ℝ] E,
            HasStrongLinAWitness U f a s C A ∧
            closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧
            diam C ≤ γ * r) := rfl

/-- Unfolding equivalence for `HasStrongLinALocallyUniformly`. -/
@[simp, grind =]
theorem hasStrongLinALocallyUniformly_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U R : Set E} {f : E → F} :
    HasStrongLinALocallyUniformly U R f ↔
      R ⊆ U ∧ ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
        ∃ α > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
          ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C, ∃ A : F →L[ℝ] E,
            HasStrongLinAWitness U f a s C A ∧
            closedBall a (β * diam C) ⊆ C ∧ α * diam C ≤ s ∧ η * r ≤ diam C ∧
            diam C ≤ γ * r := Iff.rfl

/-- Strong linear Property $\mathsf{A}$ locally uniformly on all scales implies strong Property
$\mathsf{A}$ locally uniformly on all scales. -/
theorem HasStrongLinALocallyUniformly.hasStrongPropALocallyUniformly {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U R : Set E} {f : E → F} (h : HasStrongLinALocallyUniformly U R f) :
    HasStrongPropALocallyUniformly U R f := by
  refine ⟨h.1, fun x hx ↦ ?_⟩
  rcases h.2 x hx with ⟨Ux, hUx, hxUx, hUxU, α, hα, β, hβ, η, hη, γ, hγ, r₀, hr₀, hηγ, hall⟩
  refine ⟨Ux, hUx, hxUx, hUxU, α, hα, β, hβ, η, hη, γ, hγ, r₀, hr₀, hηγ, fun a ha r hr ↦ ?_⟩
  rcases hall a ha r hr with ⟨s, C, A, hW, hball, hs, hηr, hγr⟩
  exact ⟨s, C, A, hW.hasStrongPropAWitness, hball, hs, hηr, hγr⟩

/-- Strong Property $\mathsf{A}$ locally uniformly on all scales implies Property $\mathsf{A}$
locally uniformly on all scales. -/
theorem HasStrongPropALocallyUniformly.hasPropALocallyUniformly {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] {U R : Set E} {f : E → F}
    (h : HasStrongPropALocallyUniformly U R f) : HasPropALocallyUniformly U R f := by
  refine ⟨h.1, fun x hx ↦ ?_⟩
  rcases h.2 x hx with ⟨Ux, hUx, hxUx, hUxU, α, hα, β, hβ, η, hη, γ, hγ, r₀, hr₀, hηγ, hall⟩
  refine ⟨Ux, hUx, hxUx, hUxU, α, hα, β, hβ, η, hη, γ, hγ, r₀, hr₀, hηγ, fun a ha r hr ↦ ?_⟩
  rcases hall a ha r hr with ⟨s, C, A, hW, hball, hs, hηr, hγr⟩
  exact ⟨s, C, A, hW.hasPropAWitness, hball, hs, hηr, hγr⟩

/-- Strong Property $\mathsf{A}$ locally uniformly on all scales in a complete space implies
quasi-nonexpansive Property $\mathsf{A}$ locally uniformly on all scales. -/
theorem HasStrongPropALocallyUniformly.hasQNEPropALocallyUniformly {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    {U R : Set E} {f : E → F} (h : HasStrongPropALocallyUniformly U R f) :
    HasQNEPropALocallyUniformly U R f := by
  refine ⟨h.1, fun x hx ↦ ?_⟩
  rcases h.2 x hx with ⟨Ux, hUx, hxUx, hUxU, α, hα, β, hβ, η, hη, γ, hγ, r₀, hr₀, hηγ, hall⟩
  refine ⟨Ux, hUx, hxUx, hUxU, α, hα, β, hβ, η, hη, γ, hγ, r₀, hr₀, hηγ, fun a ha r hr ↦ ?_⟩
  rcases hall a ha r hr with ⟨s, C, A, hW, hball, hs, hηr, hγr⟩
  exact ⟨s, C, A, hW.hasQNEPropAWitness, hball, hs, hηr, hγr⟩

/-- Quasi-nonexpansive Property $\mathsf{A}$ locally uniformly on all scales implies weak
Property $\mathsf{A}$ locally uniformly on all scales. -/
theorem HasQNEPropALocallyUniformly.hasWeakPropALocallyUniformly {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] {U R : Set E} {f : E → F}
    (h : HasQNEPropALocallyUniformly U R f) : HasWeakPropALocallyUniformly U R f := by
  refine ⟨h.1, fun x hx ↦ ?_⟩
  rcases h.2 x hx with ⟨Ux, hUx, hxUx, hUxU, α, hα, β, hβ, η, hη, γ, hγ, r₀, hr₀, hηγ, hall⟩
  refine ⟨Ux, hUx, hxUx, hUxU, α, hα, β, hβ, η, hη, γ, hγ, r₀, hr₀, hηγ, fun a ha r hr ↦ ?_⟩
  rcases hall a ha r hr with ⟨s, C, A, hW, hball, hs, hηr, hγr⟩
  exact ⟨s, C, A, hW.hasWeakPropAWitness, hball, hs, hηr, hγr⟩

private lemma subset_ball_of_diam_le {E : Type*} [NormedAddCommGroup E] {C : Set E} {a : E}
    (ha : a ∈ C) (hCbdd : IsBounded C) {δ : ℝ} (hδ : diam C < δ) : C ⊆ ball a δ := fun z hz ↦ by
  rw [mem_ball, dist_comm]
  exact (dist_le_diam_of_mem hCbdd ha hz).trans_lt hδ

private lemma onAllScales_of_locallyUniformly {E α : Type*} [NormedAddCommGroup E]
    {U R : Set E} {P : E → ℝ → Set E → α → Prop}
    (hbase : ∀ {a s C A}, P a s C A → a ∈ C ∧ IsBounded C)
    (hRU : R ⊆ U)
    (hloc : ∀ x ∈ U, ∃ U_x : Set E, IsOpen U_x ∧ x ∈ U_x ∧ U_x ⊆ U ∧
      ∃ α₀ > 0, ∃ β > 0, ∃ η > 0, ∃ γ > 0, ∃ r₀ > 0, η ≤ γ ∧
        ∀ a ∈ U_x ∩ R, ∀ r ∈ Ioc 0 r₀, ∃ s C A,
          P a s C A ∧
          closedBall a (β * diam C) ⊆ C ∧ α₀ * diam C ≤ s ∧ η * r ≤ diam C ∧ diam C ≤ γ * r) :
    R ⊆ U ∧ ∀ a ∈ R, ∀ V : Set E, IsOpen V → a ∈ V → V ⊆ U →
      ∃ s C A, C ⊆ V ∧ P a s C A := by
  refine ⟨hRU, fun a ha V hV haV _ ↦ ?_⟩
  obtain ⟨Ux, -, haUx, -, α₀, -, β, -, η, -, γ, hγ, r₀, hr₀, -, hall⟩ := hloc a (hRU ha)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV a haV
  let r : ℝ := min r₀ (ε / (2 * γ))
  have hr_mem : r ∈ Ioc 0 r₀ := ⟨lt_min hr₀ (div_pos hε (mul_pos zero_lt_two hγ)), min_le_left _ _⟩
  obtain ⟨s, C, A, hW, -, -, -, hγr⟩ := hall a ⟨haUx, ha⟩ r hr_mem
  have hdiam_lt : diam C < ε := by
    have hle : diam C ≤ ε / 2 := calc
      diam C ≤ γ * r := hγr
      _ ≤ γ * (ε / (2 * γ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hγ.le
      _ = ε / 2 := by field_simp [hγ.ne']
    exact hle.trans_lt (half_lt_self hε)
  exact ⟨s, C, A, (subset_ball_of_diam_le (hbase hW).1 (hbase hW).2 hdiam_lt).trans hball, hW⟩

/-- In an open set $U$, if $f$ satisfies strong Property $\mathsf{A}$ locally uniformly on all
scales on $U$, then $f$ satisfies strong Property $\mathsf{A}$ on all scales on $U$. -/
theorem HasStrongPropALocallyUniformly.hasStrongPropAOnAllScales {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] {U R : Set E} {f : E → F}
    (h : HasStrongPropALocallyUniformly U R f) : HasStrongPropAOnAllScales U R f :=
  onAllScales_of_locallyUniformly (fun hW ↦ ⟨hW.1.mem_C, hW.1.2.2.2.1⟩) h.1 h.2

/-- If $f$ satisfies Property $\mathsf{A}$ locally uniformly on all scales on $\mathcal{R} \subseteq
U$, then $f$ satisfies Property $\mathsf{A}$ on all scales on $\mathcal{R}$. -/
theorem HasPropALocallyUniformly.hasPropAOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U R : Set E} {f : E → F}
    (h : HasPropALocallyUniformly U R f) : HasPropAOnAllScales U R f :=
  onAllScales_of_locallyUniformly (fun hW ↦ ⟨hW.1.mem_C, hW.1.2.2.2.1⟩) h.1 h.2

/-- If $f$ satisfies weakly-continuous Property $\mathsf{A}$ locally uniformly on all scales on
$\mathcal{R} \subseteq U$, then $f$ satisfies weakly-continuous Property $\mathsf{A}$ on all scales
on $\mathcal{R}$. -/
theorem HasWeaklyContPropALocallyUniformly.hasWeaklyContPropAOnAllScales {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U R : Set E} {f : E → F} (h : HasWeaklyContPropALocallyUniformly U R f) :
    HasWeaklyContPropAOnAllScales U R f :=
  onAllScales_of_locallyUniformly (fun hW ↦ ⟨hW.1.1.mem_C, hW.1.1.2.2.2.1⟩) h.1 h.2

/-- If $f$ satisfies quasi-nonexpansive Property $\mathsf{A}$ locally uniformly on all scales on
$\mathcal{R} \subseteq U$, then $f$ satisfies quasi-nonexpansive Property $\mathsf{A}$ on all
scales on $\mathcal{R}$. -/
theorem HasQNEPropALocallyUniformly.hasQNEPropAOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U R : Set E} {f : E → F}
    (h : HasQNEPropALocallyUniformly U R f) : HasQNEPropAOnAllScales U R f :=
  onAllScales_of_locallyUniformly (fun hW ↦ ⟨hW.1.mem_C, hW.1.2.2.2.1⟩) h.1 h.2

/-- If $f$ satisfies weak Property $\mathsf{A}$ locally uniformly on all scales on $\mathcal{R}
\subseteq U$, then $f$ satisfies weak Property $\mathsf{A}$ on all scales on $\mathcal{R}$. -/
theorem HasWeakPropALocallyUniformly.hasWeakPropAOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {U R : Set E} {f : E → F}
    (h : HasWeakPropALocallyUniformly U R f) : HasWeakPropAOnAllScales U R f :=
  onAllScales_of_locallyUniformly (fun hW ↦ ⟨hW.1.mem_C, hW.1.2.2.2.1⟩) h.1 h.2

/-- If $f$ satisfies strong linear Property $\mathsf{A}$ locally uniformly on all scales on
$\mathcal{R} \subseteq U$, then $f$ satisfies strong linear Property $\mathsf{A}$ on all scales on
$\mathcal{R}$. -/
theorem HasStrongLinALocallyUniformly.hasStrongLinAOnAllScales {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U R : Set E} {f : E → F} (h : HasStrongLinALocallyUniformly U R f) :
    HasStrongLinAOnAllScales U R f :=
  onAllScales_of_locallyUniformly (fun hW ↦ ⟨hW.1.mem_C, hW.1.2.2.2.1⟩) h.1 h.2

/-- Frontier-distance bridge: in a nontrivial real normed space, if $C$ is bounded with
$a \in \mathrm{interior}(C)$ and $\overline{B}_d(a) \subseteq C$, then
$d \le \mathrm{dist}(a, \partial C)$. -/
theorem le_infDist_frontier_of_closedBall_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {C : Set E} (hCbdd : IsBounded C)
    {a : E} (ha : a ∈ interior C) {d : ℝ} (hball : closedBall a d ⊆ C) :
    d ≤ infDist a (frontier C) := by
  have hfront_ne : (frontier C).Nonempty := by
    refine nonempty_frontier_iff.mpr ⟨⟨a, interior_subset ha⟩, ?_⟩
    intro hCuniv
    obtain ⟨M, hM⟩ := hCbdd.subset_closedBall a
    obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm ℝ E M
    have hmem : a + v ∈ C := hCuniv.symm ▸ trivial
    have hle : dist (a + v) a ≤ M := mem_closedBall.mp (hM hmem)
    rw [dist_eq_norm, add_sub_cancel_left] at hle
    linarith
  refine (le_infDist hfront_ne).mpr fun z hz ↦ ?_
  by_contra! hlt
  have hz_ball : z ∈ ball a d := by rwa [mem_ball_comm]
  have hz_int : z ∈ interior C :=
    interior_maximal (ball_subset_closedBall.trans hball) isOpen_ball hz_ball
  exact hz.2 hz_int

end ScaleRefinements

/-! ### Continuously differentiable realization -/

section C1Realization

/-- Let $U \subseteq E$ be open in a nontrivial real normed space $E$ and let $f : E \to F$ satisfy
`ContDiffOn ℝ 1 f U` with invertible derivative $e_a \in E \simeq_L F$ matching `fderiv ℝ f a` at
every $a \in U$. Then $f$ satisfies strong linear Property $\mathsf{A}$ locally uniformly on all
scales on $U$. -/
theorem ContDiffOn.hasStrongLinALocallyUniformly {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E}
    (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ 1 f U)
    (hinv : ∀ a ∈ U, ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = fderiv ℝ f a) :
    HasStrongLinALocallyUniformly U U f := by
  classical
  have hdiff : DifferentiableOn ℝ f U := hf.differentiableOn one_ne_zero
  have hcont_fderiv : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  refine ⟨Subset.rfl, fun x hxU ↦ ?_⟩
  obtain ⟨ex, hex⟩ := hinv x hxU
  let N₀ : ℝ := max 1 ‖(ex.symm : F →L[ℝ] E)‖
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ε₀ : ℝ := 1 / (8 * N₀)
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  obtain ⟨δ, hδ_pos, hball_U⟩ := Metric.isOpen_iff.mp hU x hxU
  have hcont_x : ContinuousWithinAt (fderiv ℝ f) U x := hcont_fderiv x hxU
  rw [Metric.continuousWithinAt_iff] at hcont_x
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcont_x ε₀ hε₀_pos
  let ρ : ℝ := min (δ / 3) (δ₁ / 2)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hball_U_sub : ball x (2 * ρ) ⊆ U := fun z hz ↦ hball_U <| by
    rw [mem_ball] at hz ⊢
    exact hz.trans_le (by linarith [min_le_left (δ / 3) (δ₁ / 2)])
  have hnorm_diff : ∀ a ∈ ball x ρ, ∀ z ∈ ball x (2 * ρ),
      ‖fderiv ℝ f z - fderiv ℝ f a‖ ≤ 2 * ε₀ := by
    intro a ha z hz
    have haU : a ∈ U := hball_U_sub (ball_subset_ball (by linarith) ha)
    have hzU : z ∈ U := hball_U_sub hz
    have hax : dist a x < δ₁ :=
      (mem_ball.mp ha).trans_le (by linarith [min_le_right (δ / 3) (δ₁ / 2)])
    have hzx : dist z x < δ₁ :=
      (mem_ball.mp hz).trans_le (by linarith [min_le_right (δ / 3) (δ₁ / 2)])
    have ha' : ‖fderiv ℝ f a - fderiv ℝ f x‖ < ε₀ := by
      simpa [dist_eq_norm] using hδ₁ haU hax
    have hz' : ‖fderiv ℝ f z - fderiv ℝ f x‖ < ε₀ := by
      simpa [dist_eq_norm] using hδ₁ hzU hzx
    calc
      ‖fderiv ℝ f z - fderiv ℝ f a‖ =
          ‖(fderiv ℝ f z - fderiv ℝ f x) - (fderiv ℝ f a - fderiv ℝ f x)‖ := by congr 1; abel
      _ ≤ ‖fderiv ℝ f z - fderiv ℝ f x‖ + ‖fderiv ℝ f a - fderiv ℝ f x‖ := norm_sub_le _ _
      _ ≤ ε₀ + ε₀ := add_le_add hz'.le ha'.le
      _ = 2 * ε₀ := by ring
  have hsymm_bound : ∀ a ∈ ball x ρ, ∀ ea : E ≃L[ℝ] F,
      (ea : E →L[ℝ] F) = fderiv ℝ f a → ‖(ea.symm : F →L[ℝ] E)‖ ≤ 2 * N₀ := by
    intro a ha ea hea
    have haU : a ∈ U := hball_U_sub (ball_subset_ball (by linarith) ha)
    have hax : dist a x < δ₁ :=
      (mem_ball.mp ha).trans_le (by linarith [min_le_right (δ / 3) (δ₁ / 2)])
    have hea_x : ‖fderiv ℝ f a - fderiv ℝ f x‖ < ε₀ := by
      simpa [dist_eq_norm] using hδ₁ haU hax
    have hbound_v (v : E) : ‖v‖ ≤ (2 * N₀) * ‖ea v‖ := by
      have hv1 : ‖v‖ = ‖ex.symm (ex v)‖ := by simp
      have hv2 : ‖ex v‖ = ‖ea v - (fderiv ℝ f a - fderiv ℝ f x) v‖ := by
        congr 1
        have h1 : ea v = fderiv ℝ f a v :=
          congrArg (fun L : E →L[ℝ] F ↦ L v) hea
        have h2 : ex v = fderiv ℝ f x v :=
          congrArg (fun L : E →L[ℝ] F ↦ L v) hex
        rw [h1, h2, sub_apply]
        abel
      have hv3 : ‖ex.symm (ex v)‖ ≤ N₀ * ‖ex v‖ :=
        ((ex.symm : F →L[ℝ] E).le_opNorm (ex v)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      have hv4 : ‖ea v - (fderiv ℝ f a - fderiv ℝ f x) v‖ ≤
          ‖ea v‖ + ‖fderiv ℝ f a - fderiv ℝ f x‖ * ‖v‖ :=
        (norm_sub_le _ _).trans (add_le_add le_rfl ((fderiv ℝ f a - fderiv ℝ f x).le_opNorm v))
      have hv5 : N₀ * ‖fderiv ℝ f a - fderiv ℝ f x‖ ≤ 1 / 8 := by
        have hle := mul_le_mul_of_nonneg_left hea_x.le hN₀_pos.le
        have heq : N₀ * ε₀ = 1 / 8 := by
          dsimp [ε₀]
          field_simp [hN₀_pos.ne']
        exact hle.trans_eq heq
      have hmain : ‖v‖ ≤ N₀ * ‖ea v‖ + (1 / 8) * ‖v‖ := by
        calc
          ‖v‖ = ‖ex.symm (ex v)‖ := hv1
          _ ≤ N₀ * ‖ex v‖ := hv3
          _ ≤ N₀ * (‖ea v‖ + ‖fderiv ℝ f a - fderiv ℝ f x‖ * ‖v‖) := by
              rw [hv2]
              exact mul_le_mul_of_nonneg_left hv4 hN₀_pos.le
          _ = N₀ * ‖ea v‖ + (N₀ * ‖fderiv ℝ f a - fderiv ℝ f x‖) * ‖v‖ := by ring
          _ ≤ N₀ * ‖ea v‖ + (1 / 8) * ‖v‖ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hv5 (norm_nonneg v))
      have h78 : (7 / 8 : ℝ) * ‖v‖ ≤ N₀ * ‖ea v‖ := by linarith
      have hnv : 0 ≤ N₀ * ‖ea v‖ := mul_nonneg hN₀_pos.le (norm_nonneg _)
      linarith
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    have hy := hbound_v (ea.symm y)
    have hinv_eq : ea (ea.symm y) = y := ea.apply_symm_apply y
    rw [hinv_eq] at hy
    exact hy
  let α : ℝ := 1 / (8 * N₀)
  refine ⟨ball x ρ, isOpen_ball, mem_ball_self hρ_pos,
    (ball_subset_ball (by linarith)).trans hball_U_sub,
    α, by dsimp [α]; positivity, 1 / 2, by norm_num, 1, zero_lt_one, 1, zero_lt_one, ρ / 2,
    by positivity, le_rfl, fun a ha r hr ↦ ?_⟩
  obtain ⟨ea, hea⟩ := hinv a (hball_U_sub (ball_subset_ball (by linarith) ha.1))
  let C : Set E := closedBall a (r / 2)
  have hC_diam : diam C = r := by
    dsimp [C]
    rw [Metric.diam_closedBall_eq a (by linarith [hr.1])]
    ring
  let s : ℝ := α * r
  have hs_pos : 0 < s := mul_pos (by dsimp [α]; positivity) hr.1
  have hC_sub_ball : C ⊆ ball x (2 * ρ) := fun z hz ↦ by
    have ha_ball : a ∈ ball x ρ := ha.1
    rw [mem_ball] at ha_ball ⊢
    rw [mem_closedBall] at hz
    linarith [dist_triangle z a x, hr.2]
  have hC_sub_U : C ⊆ U := hC_sub_ball.trans hball_U_sub
  have hnorm_C : ∀ z ∈ C, ‖fderiv ℝ f z - fderiv ℝ f a‖ ≤ 2 * ε₀ :=
    fun z hz ↦ hnorm_diff a ha.1 z (hC_sub_ball hz)
  have hA_op : ‖(ea.symm : F →L[ℝ] E)‖ ≤ 2 * N₀ := hsymm_bound a ha.1 ea hea
  let K : NNReal := ⟨1 / 2, by norm_num⟩
  have hK_lt : K < 1 := by
    change ((1 / 2 : ℝ) < 1)
    norm_num
  have hderiv_step : ∀ y : F, ∀ z ∈ C,
      HasFDerivAt (newtonStep f (ea.symm : F →L[ℝ] E) y)
        (ContinuousLinearMap.id ℝ E - (ea.symm : F →L[ℝ] E).comp (fderiv ℝ f z)) z := by
    intro y z hz
    have hfz : HasFDerivAt f (fderiv ℝ f z) z :=
      ((hdiff z (hC_sub_U hz)).differentiableAt (hU.mem_nhds (hC_sub_U hz))).hasFDerivAt
    have hsub : HasFDerivAt (fun w ↦ f w - y) (fderiv ℝ f z) z := hfz.sub_const y
    have hcomp : HasFDerivAt (fun w ↦ ea.symm (f w - y))
        ((ea.symm : F →L[ℝ] E).comp (fderiv ℝ f z)) z :=
      ea.symm.toContinuousLinearMap.hasFDerivAt.comp z hsub
    exact (hasFDerivAt_id z).sub hcomp
  have hnorm_step_deriv : ∀ z ∈ C,
      ‖ContinuousLinearMap.id ℝ E - (ea.symm : F →L[ℝ] E).comp (fderiv ℝ f z)‖₊ ≤ K := by
    intro z hz
    have hid : ContinuousLinearMap.id ℝ E - (ea.symm : F →L[ℝ] E).comp (fderiv ℝ f z) =
        (ea.symm : F →L[ℝ] E).comp (fderiv ℝ f a - fderiv ℝ f z) := by
      ext v
      have h1 : fderiv ℝ f a v = ea v := (congrArg (fun L : E →L[ℝ] F ↦ L v) hea).symm
      change v - ea.symm (fderiv ℝ f z v) = ea.symm (fderiv ℝ f a v - fderiv ℝ f z v)
      rw [h1, map_sub, ea.symm_apply_apply]
    rw [← NNReal.coe_le_coe, coe_nnNorm, hid]
    calc
      ‖(ea.symm : F →L[ℝ] E).comp (fderiv ℝ f a - fderiv ℝ f z)‖
          ≤ ‖(ea.symm : F →L[ℝ] E)‖ * ‖fderiv ℝ f a - fderiv ℝ f z‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖(ea.symm : F →L[ℝ] E)‖ * ‖fderiv ℝ f z - fderiv ℝ f a‖ := by rw [norm_sub_rev]
      _ ≤ (2 * N₀) * (2 * ε₀) :=
          mul_le_mul hA_op (hnorm_C z hz) (norm_nonneg _) (by positivity)
      _ = (K : ℝ) := by
          have hN : N₀ ≠ 0 := hN₀_pos.ne'
          change (2 * N₀) * (2 * (1 / (8 * N₀))) = 1 / 2
          field_simp
          ring
  have hLip_step : ∀ y : F, LipschitzOnWith K (newtonStep f (ea.symm : F →L[ℝ] E) y) C := by
    intro y
    refine (convex_closedBall a (r / 2)).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun z hz ↦ (hderiv_step y z hz).hasFDerivWithinAt) hnorm_step_deriv
  refine ⟨s, C, ea.symm.toContinuousLinearMap, ⟨⟨hs_pos, hC_sub_U, isClosed_closedBall,
    isBounded_closedBall, convex_closedBall a (r / 2),
    ball_subset_interior_closedBall (mem_ball_self (half_pos hr.1)),
    ea.symm.continuous, ea.symm.injective, ea.symm.map_zero⟩, fun y hy ↦ ⟨fun z hz ↦ ?_,
    K, hK_lt, hLip_step y⟩⟩, ?_, ?_, ?_, ?_⟩
  · have hT0a : newtonStep f (ea.symm : F →L[ℝ] E) (f a) a = a := by
      simp [newtonStep_apply]
    have hdist1 : dist (newtonStep f (ea.symm : F →L[ℝ] E) (f a) z) a ≤ r / 4 := by
      have haC : a ∈ C := mem_closedBall_self (half_pos hr.1).le
      have hL := (hLip_step (f a)).dist_le_mul z hz a haC
      rw [hT0a] at hL
      have hza : dist z a ≤ r / 2 := mem_closedBall.mp hz
      have hK_eq : (K : ℝ) = 1 / 2 := rfl
      rw [hK_eq] at hL
      linarith
    have hdiff_y : newtonStep f (ea.symm : F →L[ℝ] E) y z -
        newtonStep f (ea.symm : F →L[ℝ] E) (f a) z = ea.symm (y - f a) := by
      simp only [newtonStep_apply, map_sub]
      abel
    have hdist2 : dist (newtonStep f (ea.symm : F →L[ℝ] E) y z)
        (newtonStep f (ea.symm : F →L[ℝ] E) (f a) z) < r / 4 := by
      rw [dist_eq_norm, hdiff_y]
      have hynorm : ‖y - f a‖ < α * r := mem_ball_iff_norm.mp hy
      have hAy : ‖ea.symm (y - f a)‖ ≤ (2 * N₀) * ‖y - f a‖ :=
        ((ea.symm : F →L[ℝ] E).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hA_op (norm_nonneg _))
      have hmul : (2 * N₀) * ‖y - f a‖ < (2 * N₀) * (α * r) :=
        mul_lt_mul_of_pos_left hynorm (by positivity)
      have hval : (2 * N₀) * (α * r) = r / 4 := by
        change (2 * N₀) * ((1 / (8 * N₀)) * r) = r / 4
        field_simp [hN₀_pos.ne']
        ring
      linarith
    rw [mem_closedBall]
    have htri := dist_triangle (newtonStep f (ea.symm : F →L[ℝ] E) y z)
      (newtonStep f (ea.symm : F →L[ℝ] E) (f a) z) a
    linarith
  · rw [hC_diam]
    exact closedBall_subset_closedBall (by linarith)
  · rw [hC_diam]
  · rw [hC_diam, one_mul]
  · rw [hC_diam, one_mul]

/-- Any `ContDiffOn ℝ 1 f U` map on an open set $U$ in a nontrivial space with invertible
derivative everywhere on $U$ satisfies strong linear Property $\mathsf{A}$ on all scales on $U$. -/
theorem ContDiffOn.hasStrongLinAOnAllScales {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E}
    (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ 1 f U)
    (hinv : ∀ a ∈ U, ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = fderiv ℝ f a) :
    HasStrongLinAOnAllScales U U f :=
  (ContDiffOn.hasStrongLinALocallyUniformly hU hf hinv).hasStrongLinAOnAllScales

end C1Realization

/-! ### Oscillatory differentiable counterexample to pointwise differentiability -/

section OscillatoryDifferentiableCounterexample

/-- Oscillatory one-dimensional map defined by $f(0) = 0$ and
$f(x) = x + 3 x^2 \sin(1 / x)$ for $x \ne 0$. -/
noncomputable def oscDiffExample (x : ℝ) : ℝ :=
  if x = 0 then 0 else x + 3 * x ^ 2 * Real.sin (1 / x)

/-- Definitional equality for `oscDiffExample`. -/
theorem oscDiffExample_def :
    oscDiffExample = fun x ↦ if x = 0 then 0 else x + 3 * x ^ 2 * Real.sin (1 / x) := rfl

/-- Evaluation of `oscDiffExample` at the origin. -/
@[simp, grind =]
theorem oscDiffExample_zero : oscDiffExample 0 = 0 := by
  simp [oscDiffExample]

/-- Evaluation of `oscDiffExample` away from the origin. -/
theorem oscDiffExample_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    oscDiffExample x = x + 3 * x ^ 2 * Real.sin (1 / x) := by
  simp [oscDiffExample, hx]

private theorem hasDerivAt_oscDiffExample_zero : HasDerivAt oscDiffExample 1 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hrem : Tendsto (fun t : ℝ ↦ 3 * t * Real.sin (1 / t)) (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun t : ℝ ↦ 3 * |t|) (fun t ↦ norm_nonneg _) (fun t ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc
        3 * |t| * |Real.sin (1 / t)| ≤ 3 * |t| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (1 / t)) (by positivity)
        _ = 3 * |t| := mul_one _
    · have hcont : Continuous (fun t : ℝ ↦ 3 * |t|) := continuous_const.mul continuous_abs
      simpa using hcont.tendsto 0
  have hlim : Tendsto (fun t : ℝ ↦ 1 + 3 * t * Real.sin (1 / t)) (𝓝[≠] 0) (𝓝 1) := by
    have hadd : Tendsto (fun t : ℝ ↦ 1 + 3 * t * Real.sin (1 / t)) (𝓝 0) (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hrem
    rw [add_zero] at hadd
    exact hadd.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := mem_compl_singleton_iff.mp ht
  rw [zero_add, oscDiffExample_zero, sub_zero, oscDiffExample_of_ne_zero ht0, smul_eq_mul]
  field_simp [ht0]

private theorem hasDerivAt_oscDiffExample_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt oscDiffExample (1 + 6 * x * Real.sin (1 / x) - 3 * Real.cos (1 / x)) x := by
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(x ^ 2)⁻¹) x := by
    simpa only [one_div] using hasDerivAt_inv hx
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (1 / t))
      (Real.cos (1 / x) * -(x ^ 2)⁻¹) x :=
    (Real.hasDerivAt_sin (1 / x)).comp x hinv
  have hsq : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (3 * (1 * x + x * 1)) x := by
    simpa only [sq, Pi.mul_apply, id_eq] using
      ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul 3
  have hprod : HasDerivAt (fun t : ℝ ↦ (3 * t ^ 2) * Real.sin (1 / t))
      ((3 * (1 * x + x * 1)) * Real.sin (1 / x) +
        (3 * x ^ 2) * (Real.cos (1 / x) * -(x ^ 2)⁻¹)) x :=
    hsq.mul hsin
  have hsum : HasDerivAt (fun t : ℝ ↦ t + 3 * t ^ 2 * Real.sin (1 / t))
      (1 + ((3 * (1 * x + x * 1)) * Real.sin (1 / x) +
        (3 * x ^ 2) * (Real.cos (1 / x) * -(x ^ 2)⁻¹))) x :=
    (hasDerivAt_id x).add hprod
  have hval : 1 + ((3 * (1 * x + x * 1)) * Real.sin (1 / x) +
      (3 * x ^ 2) * (Real.cos (1 / x) * -(x ^ 2)⁻¹)) =
      1 + 6 * x * Real.sin (1 / x) - 3 * Real.cos (1 / x) := by
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    field_simp [hx2]
    ring
  rw [hval] at hsum
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds (mem_compl_singleton_iff.mpr hx)] with t ht
  exact oscDiffExample_of_ne_zero (mem_compl_singleton_iff.mp ht)

/-- `oscDiffExample` is Fréchet differentiable at $0$ with invertible derivative equal to the
identity linear equivalence on $\mathbb{R}$. -/
theorem hasFDerivAt_oscDiffExample_zero :
    HasFDerivAt oscDiffExample (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) 0 := by
  have hd := hasDerivAt_oscDiffExample_zero.hasFDerivAt
  convert hd using 1
  ext
  simp

/-- `oscDiffExample` is everywhere Fréchet differentiable on $\mathbb{R}$. -/
theorem differentiable_oscDiffExample : Differentiable ℝ oscDiffExample := by
  intro x
  by_cases hx : x = 0
  · subst hx
    exact hasDerivAt_oscDiffExample_zero.differentiableAt
  · exact (hasDerivAt_oscDiffExample_of_ne_zero hx).differentiableAt

/-- `oscDiffExample` is $10$-Lipschitz on $[-1, 1]$. -/
theorem lipschitzOnWith_oscDiffExample :
    LipschitzOnWith 10 oscDiffExample (Icc (-1) 1) := by
  let f' : ℝ → ℝ := fun x ↦
    if x = 0 then 1 else 1 + 6 * x * Real.sin (1 / x) - 3 * Real.cos (1 / x)
  refine (convex_Icc (-1) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := f')
    (fun x _hx ↦ ?_) (fun x hx ↦ ?_)
  · by_cases hx0 : x = 0
    · subst hx0
      simpa [f'] using hasDerivAt_oscDiffExample_zero.hasDerivWithinAt
    · simpa [f', hx0] using (hasDerivAt_oscDiffExample_of_ne_zero hx0).hasDerivWithinAt
  · rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_ofNat, Real.norm_eq_abs]
    by_cases hx0 : x = 0
    · simp [f', hx0]
    · simp only [f', hx0, ↓reduceIte]
      have hxabs : |x| ≤ 1 := abs_le.mpr hx
      have hsin : |Real.sin (1 / x)| ≤ 1 := Real.abs_sin_le_one (1 / x)
      have hcos : |Real.cos (1 / x)| ≤ 1 := Real.abs_cos_le_one (1 / x)
      have hterm1 : |6 * x * Real.sin (1 / x)| ≤ 6 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        calc
          6 * |x| * |Real.sin (1 / x)| ≤ 6 * 1 * 1 := by
            gcongr
          _ = 6 := by norm_num
      have hterm2 : |3 * Real.cos (1 / x)| ≤ 3 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        linarith
      have htri1 : |1 + 6 * x * Real.sin (1 / x) - 3 * Real.cos (1 / x)| ≤
          |1 + 6 * x * Real.sin (1 / x)| + |3 * Real.cos (1 / x)| :=
        abs_sub _ _
      have htri2 : |1 + 6 * x * Real.sin (1 / x)| ≤ 1 + |6 * x * Real.sin (1 / x)| := by
        simpa using abs_add_le (1 : ℝ) (6 * x * Real.sin (1 / x))
      linarith

/-- `oscDiffExample` fails even weak Property $\mathsf{A}$ at $0$ on $\mathbb{R}$. -/
theorem not_hasWeakPropAAt_oscDiffExample :
    ¬ HasWeakPropAAt univ oscDiffExample 0 := by
  rintro ⟨s, C, A, hbase, hstep⟩
  rcases hbase with ⟨hs_pos, -, -, -, -, h0_int, -, hA_inj, hA0⟩
  obtain ⟨R, hR_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
  let r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  have hclosed_sub : closedBall (0 : ℝ) r ⊆ C :=
    (closedBall_subset_ball (half_lt_self hR_pos)).trans hball_sub
  let δ : ℝ := min s r
  have hδ_pos : 0 < δ := lt_min hs_pos hr_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / (2 * Real.pi * δ))
  let k : ℕ := max k₀ 1
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast le_max_right k₀ 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_ge_one
  have hk₀_le : (k₀ : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast le_max_left k₀ 1
  let u : ℝ := 2 * Real.pi * (k : ℝ)
  let v : ℝ := u + Real.pi / 2
  have hu_pos : 0 < u := by positivity
  have hv_pos : 0 < v := by positivity
  have hu_lt_v : u < v := by
    dsimp [v]
    linarith
  let xk : ℝ := 1 / u
  let tk : ℝ := 1 / v
  have hxk_pos : 0 < xk := one_div_pos.mpr hu_pos
  have htk_pos : 0 < tk := one_div_pos.mpr hv_pos
  have htk_lt_xk : tk < xk := one_div_lt_one_div_of_lt hu_pos hu_lt_v
  have hxk_lt_δ : xk < δ := by
    have h1 : 1 / (2 * Real.pi * δ) < (k : ℝ) := hk₀.trans_le hk₀_le
    have h2 : 1 < (k : ℝ) * (2 * Real.pi * δ) :=
      (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi * δ)).mp h1
    have h3 : 1 < δ * u := by
      dsimp [u]
      linarith
    exact (div_lt_iff₀ hu_pos).mpr h3
  have hxk_lt_s : xk < s := hxk_lt_δ.trans_le (min_le_left s r)
  have hxk_le_r : xk ≤ r := (hxk_lt_δ.trans_le (min_le_right s r)).le
  have hIcc_sub_C : Icc 0 xk ⊆ C := by
    intro w hw
    apply hclosed_sub
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hw.1]
    exact hw.2.trans hxk_le_r
  have hxk_ball : xk ∈ ball (oscDiffExample 0) s := by
    rw [oscDiffExample_zero, mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos hxk_pos]
    exact hxk_lt_s
  have hfxk : oscDiffExample xk = xk := by
    rw [oscDiffExample_of_ne_zero hxk_pos.ne']
    have hinv_xk : 1 / xk = ((2 * k : ℕ) : ℝ) * Real.pi := by
      dsimp [xk, u]
      rw [one_div_one_div]
      push_cast
      ring
    rw [hinv_xk, Real.sin_nat_mul_pi, mul_zero, add_zero]
  have hftk : oscDiffExample tk = tk + 3 * tk ^ 2 := by
    rw [oscDiffExample_of_ne_zero htk_pos.ne']
    have hinv_tk : 1 / tk = (k : ℝ) * (2 * Real.pi) + Real.pi / 2 := by
      dsimp [tk, v, u]
      rw [one_div_one_div]
      ring
    rw [hinv_tk, Real.sin_add_pi_div_two, Real.cos_nat_mul_two_pi, mul_one]
  have hxk_lt_ftk : xk < oscDiffExample tk := by
    rw [hftk]
    have hnum : v ^ 2 < u * v + 3 * u := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      dsimp [v, u]
      nlinarith
    have hdiv : v ^ 2 / (u * v ^ 2) < (u * v + 3 * u) / (u * v ^ 2) :=
      div_lt_div_of_pos_right hnum (by positivity)
    have hlhs : v ^ 2 / (u * v ^ 2) = xk := by
      dsimp [xk]
      field_simp [hu_pos.ne', hv_pos.ne']
    have hrhs : (u * v + 3 * u) / (u * v ^ 2) = tk + 3 * tk ^ 2 := by
      dsimp [tk]
      field_simp [hu_pos.ne', hv_pos.ne']
    linarith
  have hmem_Icc_val : xk ∈ Icc (oscDiffExample 0) (oscDiffExample tk) := by
    rw [oscDiffExample_zero]
    exact ⟨hxk_pos.le, hxk_lt_ftk.le⟩
  obtain ⟨z, hz_Icc, hfz⟩ := intermediate_value_Icc htk_pos.le
    differentiable_oscDiffExample.continuous.continuousOn hmem_Icc_val
  have hz_C : z ∈ C := hIcc_sub_C ⟨hz_Icc.1, hz_Icc.2.trans htk_lt_xk.le⟩
  have htk_C : tk ∈ C := hIcc_sub_C ⟨htk_pos.le, htk_lt_xk.le⟩
  have hxk_C : xk ∈ C := hIcc_sub_C ⟨hxk_pos.le, le_rfl⟩
  let g : ℝ → ℝ := newtonStep oscDiffExample A xk
  have hz_fix : z ∈ fixedPointsOn C g := by
    rw [fixedPointsOn_newtonStep_eq hA_inj hA0 xk]
    exact ⟨hfz, hz_C⟩
  have hxk_fix : xk ∈ fixedPointsOn C g := by
    rw [fixedPointsOn_newtonStep_eq hA_inj hA0 xk]
    exact ⟨hfxk, hxk_C⟩
  have hne : fixedPointsOn C g ≠ ∅ := nonempty_iff_ne_empty.mp ⟨z, hz_fix⟩
  have hqne : IsQuasiNonexpansiveOn C g :=
    ((hstep xk hxk_ball).2.resolve_left hne).2
  have hdist_z : ‖g tk - z‖ ≤ ‖tk - z‖ :=
    (isQuasiNonexpansiveOn_iff.mp hqne).2 htk_C hz_fix
  have hdist_xk : ‖g tk - xk‖ ≤ ‖tk - xk‖ :=
    (isQuasiNonexpansiveOn_iff.mp hqne).2 htk_C hxk_fix
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hz_Icc.2)] at hdist_z
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm tk xk,
    abs_of_nonneg (sub_nonneg.mpr htk_lt_xk.le)] at hdist_xk
  have hgtk_le : g tk ≤ tk := by
    linarith [le_abs_self (g tk - z)]
  have htk_le : tk ≤ g tk := by
    linarith [neg_le_abs (g tk - xk)]
  have hfix_tk : IsFixedPt g tk := le_antisymm hgtk_le htk_le
  have hftk_eq : oscDiffExample tk = xk :=
    (isFixedPt_newtonStep_iff hA_inj hA0).mp hfix_tk
  linarith

/-- Concrete one-dimensional counterexample showing that an everywhere Fréchet differentiable map
on $\mathbb{R}$ that is locally Lipschitz near $0$ and has invertible Fréchet derivative at $0$
can fail even weak Property $\mathsf{A}$ at $0$. -/
theorem exists_counterexample_differentiable_invertibleDeriv_not_hasWeakPropAAt :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ LipschitzOnWith 10 f (Icc (-1) 1) ∧
      HasFDerivAt f (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) 0 ∧
      ¬ HasWeakPropAAt univ f 0 :=
  ⟨oscDiffExample, differentiable_oscDiffExample, lipschitzOnWith_oscDiffExample,
    hasFDerivAt_oscDiffExample_zero, not_hasWeakPropAAt_oscDiffExample⟩

end OscillatoryDifferentiableCounterexample

end Papers.arxiv_2604_10002
