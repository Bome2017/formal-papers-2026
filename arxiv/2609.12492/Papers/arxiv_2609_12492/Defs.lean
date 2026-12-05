module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dev Raj Joshi, Sanjay Mishra, Piyush Kumar
   Tripathi, "Common Fixed Points of Co-Cyclic and Sub-Cyclic Mappings in Complete Metric
   Spaces", arXiv:2609.12492, https://arxiv.org/abs/2609.12492. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.CyclicContraction
public import PaperLib.Topology.FixedPoint.JungckContraction
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Definitions for Co-Cyclic and Sub-Cyclic Mappings on Metric Unions

This module formalizes the definitions of cyclic, generalized cyclic, semi-cyclic, co-cyclic,
and sub-cyclic mappings on unions of subsets of a metric or pseudometric space from Joshi, Mishra,
and Tripathi (`arXiv:2609.12492`), together with subspace-restriction bridges and unfolding APIs.
Equivalent sequences (`Metric.EquivSeq`), non-Cauchy equivalent sequences
(`Metric.NonCauchyEquivSeq`), Jungck $g$-contractions (`IsJungckContraction`), and Jungck
sequential compatibility (`Function.MetricCompatible`) are imported from
`PaperLib.Topology.FixedPoint.JungckContraction`.

## Main declarations

- `Papers.arxiv_2609_12492.restrictUnion`, `Papers.arxiv_2609_12492.continuous_restrictUnion`,
  `Papers.arxiv_2609_12492.metricCompatible_restrictUnion`: restricting self-mappings and
  sequential compatibility to $V \cup W$.
- `Papers.arxiv_2609_12492.IsCyclicOnUnion`: cyclic self-mapping $f : V \cup W \to V \cup W$
  satisfying $f(V) \subseteq W$ and $f(W) \subseteq V$ (Definition 1.1).
- `Papers.arxiv_2609_12492.IsPairCyclicRepresentation`, `Papers.arxiv_2609_12492.abbasMaxDist`,
  `Papers.arxiv_2609_12492.IsAlteringDistance`,
  `Papers.arxiv_2609_12492.IsLowerSemicontZeroControl`,
  `Papers.arxiv_2609_12492.IsGeneralizedCyclicContraction`: $(f, g)$-cyclic representations and
  generalized cyclic contractions with altering-distance control pairs (Definition 1.3).
- `Papers.arxiv_2609_12492.IsSemiCyclic`: semi-cyclic pair $f, g : V \cup W \to V \cup W$
  satisfying $f(V) \subseteq W$ and $g(W) \subseteq V$ (Definition 1.4).
- `Papers.arxiv_2609_12492.IsCoCyclic`: co-cyclic pair $f, g : V \cup W \to V \cup W$
  satisfying $f(V) \subseteq g(V) \subseteq W$ and $f(W) \subseteq g(W) \subseteq V$
  (Definition 2.6).
- `Papers.arxiv_2609_12492.IsSubCyclic`: sub-cyclic pair $f, g : V \cup W \to V \cup W$
  satisfying $f(V) \subseteq g(W) \subseteq W$ and $f(W) \subseteq g(V) \subseteq V$
  (Definition 2.7).

## Source correspondence

- `\label{def:cyclic-mapping}`: `Papers.arxiv_2609_12492.IsCyclicOnUnion`,
  `Papers.arxiv_2609_12492.isCyclicOnUnion_def`, `Papers.arxiv_2609_12492.isCyclicOnUnion_iff`.
- `\label{def:generalized-cyclic-contraction}`:
  `Papers.arxiv_2609_12492.IsPairCyclicRepresentation`,
  `Papers.arxiv_2609_12492.abbasMaxDist`, `Papers.arxiv_2609_12492.IsAlteringDistance`,
  `Papers.arxiv_2609_12492.IsLowerSemicontZeroControl`,
  `Papers.arxiv_2609_12492.IsGeneralizedCyclicContraction`.
- `\label{def:semi-cyclic-mapping}`: `Papers.arxiv_2609_12492.IsSemiCyclic`,
  `Papers.arxiv_2609_12492.isSemiCyclic_def`, `Papers.arxiv_2609_12492.isSemiCyclic_iff`.
- `\label{def:g-contraction}`: `IsJungckContraction` (imported from
  `PaperLib.Topology.FixedPoint.JungckContraction`).
- `\label{def:compatible-mappings}`: `Function.MetricCompatible` (imported from
  `PaperLib.Topology.FixedPoint.JungckContraction`).
- `\label{def:equivalent-sequences}`: `Metric.EquivSeq` (imported from
  `PaperLib.Topology.FixedPoint.JungckContraction`).
- `\label{def:non-cauchy-equivalent}`: `Metric.NonCauchyEquivSeq` (imported from
  `PaperLib.Topology.FixedPoint.JungckContraction`).
- `\label{def:co-cyclic-mapping}`: `Papers.arxiv_2609_12492.IsCoCyclic`,
  `Papers.arxiv_2609_12492.isCoCyclic_def`, `Papers.arxiv_2609_12492.isCoCyclic_iff`.
- `\label{def:sub-cyclic-mapping}`: `Papers.arxiv_2609_12492.IsSubCyclic`,
  `Papers.arxiv_2609_12492.isSubCyclic_def`, `Papers.arxiv_2609_12492.isSubCyclic_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2609_12492

open Set

section UnionRestrictions

/-- Restriction of a self-mapping $\varphi : M \to M$ preserving $V \cup W$ to a self-mapping
on the subspace $V \cup W$. -/
def restrictUnion {M : Type*} (V W : Set M) (φ : M → M)
    (hφ : MapsTo φ (V ∪ W) (V ∪ W)) : ↥(V ∪ W) → ↥(V ∪ W) :=
  hφ.restrict φ (V ∪ W) (V ∪ W)

/-- Unfolding identity for `restrictUnion`. -/
lemma restrictUnion_def {M : Type*} (V W : Set M) (φ : M → M)
    (hφ : MapsTo φ (V ∪ W) (V ∪ W)) :
    restrictUnion V W φ hφ = hφ.restrict φ (V ∪ W) (V ∪ W) :=
  rfl

/-- Subtype coercion value of `restrictUnion V W φ hφ x`. -/
@[simp, grind =]
lemma restrictUnion_apply {M : Type*} (V W : Set M) (φ : M → M)
    (hφ : MapsTo φ (V ∪ W) (V ∪ W)) (x : ↥(V ∪ W)) :
    (restrictUnion V W φ hφ x : M) = φ (x : M) :=
  rfl

/-- Continuity on $V \cup W$ induces continuity of the restricted self-mapping on $V \cup W$. -/
theorem continuous_restrictUnion {M : Type*} [TopologicalSpace M] {V W : Set M} {φ : M → M}
    {hφ : MapsTo φ (V ∪ W) (V ∪ W)} (hcont : ContinuousOn φ (V ∪ W)) :
    Continuous (restrictUnion V W φ hφ) :=
  Continuous.subtype_mk (hcont.comp_continuous continuous_subtype_val fun x ↦ x.2) _

/-- Jungck sequential compatibility on $M$ restricts to $V \cup W$ whenever both maps preserve
$V \cup W$. -/
theorem metricCompatible_restrictUnion {M : Type*} [PseudoMetricSpace M] {V W : Set M}
    {f g : M → M} {hf : MapsTo f (V ∪ W) (V ∪ W)} {hg : MapsTo g (V ∪ W) (V ∪ W)}
    (hcompat : Function.MetricCompatible f g) :
    Function.MetricCompatible (restrictUnion V W f hf) (restrictUnion V W g hg) :=
  hcompat.restrict hf hg

end UnionRestrictions

section CyclicMappings

/-- A self-mapping $f : V \cup W \to V \cup W$ on the union of two subsets $V, W \subseteq M$ is
*cyclic* if $V$ and $W$ are nonempty, $f(V) \subseteq W$, and $f(W) \subseteq V$. -/
def IsCyclicOnUnion {M : Type*} (V W : Set M) (f : ↥(V ∪ W) → ↥(V ∪ W)) : Prop :=
  V.Nonempty ∧ W.Nonempty ∧
    (∀ x : ↥(V ∪ W), (x : M) ∈ V → (f x : M) ∈ W) ∧
    (∀ y : ↥(V ∪ W), (y : M) ∈ W → (f y : M) ∈ V)

/-- Unfolding identity for `IsCyclicOnUnion V W f`. -/
lemma isCyclicOnUnion_def {M : Type*} (V W : Set M) (f : ↥(V ∪ W) → ↥(V ∪ W)) :
    IsCyclicOnUnion V W f = (V.Nonempty ∧ W.Nonempty ∧
      (∀ x : ↥(V ∪ W), (x : M) ∈ V → (f x : M) ∈ W) ∧
      (∀ y : ↥(V ∪ W), (y : M) ∈ W → (f y : M) ∈ V)) :=
  rfl

/-- Unfolding characterization of `IsCyclicOnUnion V W f`. -/
@[simp, grind =]
lemma isCyclicOnUnion_iff {M : Type*} {V W : Set M} {f : ↥(V ∪ W) → ↥(V ∪ W)} :
    IsCyclicOnUnion V W f ↔ V.Nonempty ∧ W.Nonempty ∧
      (∀ x : ↥(V ∪ W), (x : M) ∈ V → (f x : M) ∈ W) ∧
      (∀ y : ↥(V ∪ W), (y : M) ∈ W → (f y : M) ∈ V) :=
  Iff.rfl

namespace IsCyclicOnUnion

variable {M : Type*} {V W : Set M} {f : ↥(V ∪ W) → ↥(V ∪ W)}

/-- Nonemptiness of the first subset $V$ in a cyclic pair $(V, W)$. -/
lemma v_nonempty (h : IsCyclicOnUnion V W f) : V.Nonempty :=
  h.1

/-- Nonemptiness of the second subset $W$ in a cyclic pair $(V, W)$. -/
lemma w_nonempty (h : IsCyclicOnUnion V W f) : W.Nonempty :=
  h.2.1

/-- Cyclic forward inclusion $f(V) \subseteq W$. -/
lemma mem_w_of_mem_v (h : IsCyclicOnUnion V W f) (x : ↥(V ∪ W)) (hx : (x : M) ∈ V) :
    (f x : M) ∈ W :=
  h.2.2.1 x hx

/-- Cyclic backward inclusion $f(W) \subseteq V$. -/
lemma mem_v_of_mem_w (h : IsCyclicOnUnion V W f) (y : ↥(V ∪ W)) (hy : (y : M) ∈ W) :
    (f y : M) ∈ V :=
  h.2.2.2 y hy

end IsCyclicOnUnion

/-- Characterization of `IsCyclicOnUnion` for a restricted global map `restrictUnion V W φ hφ`. -/
theorem isCyclicOnUnion_restrictUnion_iff {M : Type*} {V W : Set M} {φ : M → M}
    {hφ : MapsTo φ (V ∪ W) (V ∪ W)} :
    IsCyclicOnUnion V W (restrictUnion V W φ hφ) ↔
      V.Nonempty ∧ W.Nonempty ∧ MapsTo φ V W ∧ MapsTo φ W V := by
  simp only [isCyclicOnUnion_iff, restrictUnion_apply, MapsTo]
  refine ⟨fun ⟨hV, hW, hVW, hWV⟩ ↦ ⟨hV, hW, fun x hx ↦ hVW ⟨x, subset_union_left hx⟩ hx,
      fun y hy ↦ hWV ⟨y, subset_union_right hy⟩ hy⟩,
    fun ⟨hV, hW, hVW, hWV⟩ ↦ ⟨hV, hW, fun x hx ↦ hVW hx, fun y hy ↦ hWV hy⟩⟩

end CyclicMappings

section GeneralizedCyclicContractions

/-- A finite collection $\{A_i : i \in \mathrm{Fin}\,k\}$ ($k \ge 1$) of subsets of $M$ forms an
*$(f, g)$-cyclic representation* for two self-mappings
$f, g : \bigcup_{i} A_i \to \bigcup_{i} A_i$ if every $A_i$ is nonempty and
$f(A_i) \subseteq g(A_{(i + 1) \bmod k})$ for all $i \in \mathrm{Fin}\,k$. -/
def IsPairCyclicRepresentation {M : Type*} {k : ℕ} [NeZero k] (A : Fin k → Set M)
    (f g : ↥(cyclicUnion A) → ↥(cyclicUnion A)) : Prop :=
  (∀ i, (A i).Nonempty) ∧
    ∀ i : Fin k, ∀ x : ↥(cyclicUnion A), (x : M) ∈ A i →
      ∃ y : ↥(cyclicUnion A), (y : M) ∈ A (cyclicShiftIndex i 1) ∧ g y = f x

/-- Unfolding identity for `IsPairCyclicRepresentation A f g`. -/
lemma isPairCyclicRepresentation_def {M : Type*} {k : ℕ} [NeZero k] (A : Fin k → Set M)
    (f g : ↥(cyclicUnion A) → ↥(cyclicUnion A)) :
    IsPairCyclicRepresentation A f g = ((∀ i, (A i).Nonempty) ∧
      ∀ i : Fin k, ∀ x : ↥(cyclicUnion A), (x : M) ∈ A i →
        ∃ y : ↥(cyclicUnion A), (y : M) ∈ A (cyclicShiftIndex i 1) ∧ g y = f x) :=
  rfl

/-- Unfolding characterization of `IsPairCyclicRepresentation A f g`. -/
@[simp, grind =]
lemma isPairCyclicRepresentation_iff {M : Type*} {k : ℕ} [NeZero k] {A : Fin k → Set M}
    {f g : ↥(cyclicUnion A) → ↥(cyclicUnion A)} :
    IsPairCyclicRepresentation A f g ↔ (∀ i, (A i).Nonempty) ∧
      ∀ i : Fin k, ∀ x : ↥(cyclicUnion A), (x : M) ∈ A i →
        ∃ y : ↥(cyclicUnion A), (y : M) ∈ A (cyclicShiftIndex i 1) ∧ g y = f x :=
  Iff.rfl

/-- The three-term Abbas–Nazir–Gopal displacement
$M_{g,f}(x, y) = \max\{d(g(x), g(y)), d(g(x), f(x)), d(g(y), f(x))\}$. -/
def abbasMaxDist {X : Type*} [PseudoMetricSpace X] (f g : X → X) (x y : X) : ℝ :=
  max (dist (g x) (g y)) (max (dist (g x) (f x)) (dist (g y) (f x)))

/-- Unfolding identity for `abbasMaxDist f g x y`. -/
lemma abbasMaxDist_def {X : Type*} [PseudoMetricSpace X] (f g : X → X) (x y : X) :
    abbasMaxDist f g x y =
      max (dist (g x) (g y)) (max (dist (g x) (f x)) (dist (g y) (f x))) :=
  rfl

/-- Unfolding characterization of `abbasMaxDist f g x y`. -/
@[simp, grind =]
lemma abbasMaxDist_apply {X : Type*} [PseudoMetricSpace X] (f g : X → X) (x y : X) :
    abbasMaxDist f g x y =
      max (dist (g x) (g y)) (max (dist (g x) (f x)) (dist (g y) (f x))) :=
  rfl

/-- An *altering distance function* $\psi : \mathbb{R} \to \mathbb{R}$ maps $[0, \infty)$ into
$[0, \infty)$, is continuous and monotone nondecreasing on $[0, \infty)$, and vanishes on
$[0, \infty)$ solely at $0$. -/
def IsAlteringDistance (ψ : ℝ → ℝ) : Prop :=
  MapsTo ψ (Ici 0) (Ici 0) ∧ ContinuousOn ψ (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧
    ∀ t ≥ 0, ψ t = 0 ↔ t = 0

/-- Unfolding identity for `IsAlteringDistance ψ`. -/
lemma isAlteringDistance_def (ψ : ℝ → ℝ) :
    IsAlteringDistance ψ = (MapsTo ψ (Ici 0) (Ici 0) ∧ ContinuousOn ψ (Ici 0) ∧
      MonotoneOn ψ (Ici 0) ∧ ∀ t ≥ 0, ψ t = 0 ↔ t = 0) :=
  rfl

/-- Unfolding characterization of `IsAlteringDistance ψ`. -/
@[simp, grind =]
lemma isAlteringDistance_iff {ψ : ℝ → ℝ} :
    IsAlteringDistance ψ ↔ MapsTo ψ (Ici 0) (Ici 0) ∧ ContinuousOn ψ (Ici 0) ∧
      MonotoneOn ψ (Ici 0) ∧ ∀ t ≥ 0, ψ t = 0 ↔ t = 0 :=
  Iff.rfl

/-- A lower semicontinuous zero-detecting control function $\varphi : \mathbb{R} \to \mathbb{R}$
maps $[0, \infty)$ into $[0, \infty)$, is lower semicontinuous on $[0, \infty)$, and vanishes on
$[0, \infty)$ solely at $0$. -/
def IsLowerSemicontZeroControl (φ : ℝ → ℝ) : Prop :=
  MapsTo φ (Ici 0) (Ici 0) ∧ LowerSemicontinuousOn φ (Ici 0) ∧
    ∀ t ≥ 0, φ t = 0 ↔ t = 0

/-- Unfolding identity for `IsLowerSemicontZeroControl φ`. -/
lemma isLowerSemicontZeroControl_def (φ : ℝ → ℝ) :
    IsLowerSemicontZeroControl φ = (MapsTo φ (Ici 0) (Ici 0) ∧
      LowerSemicontinuousOn φ (Ici 0) ∧ ∀ t ≥ 0, φ t = 0 ↔ t = 0) :=
  rfl

/-- Unfolding characterization of `IsLowerSemicontZeroControl φ`. -/
@[simp, grind =]
lemma isLowerSemicontZeroControl_iff {φ : ℝ → ℝ} :
    IsLowerSemicontZeroControl φ ↔ MapsTo φ (Ici 0) (Ici 0) ∧
      LowerSemicontinuousOn φ (Ici 0) ∧ ∀ t ≥ 0, φ t = 0 ↔ t = 0 :=
  Iff.rfl

/-- A pair $(f, g)$ of self-mappings on $\bigcup_{i \in \mathrm{Fin}\,k} A_i$ ($k \ge 1$) is a
*generalized cyclic contraction* with respect to closed subsets $A_i \subseteq M$ if
$\bigcup_i A_i$ has an $(f, g)$-cyclic representation and there exist an altering distance function
$\psi$ and a lower semicontinuous zero-detecting control function $\varphi$ such that
$\psi(d(f x, f y)) \le \psi(M_{g,f}(x, y)) - \varphi(M_{g,f}(x, y))$ for all $x \in A_i$ and
$y \in A_{(i + 1) \bmod k}$. -/
def IsGeneralizedCyclicContraction {M : Type*} [PseudoMetricSpace M] {k : ℕ} [NeZero k]
    (A : Fin k → Set M) (f g : ↥(cyclicUnion A) → ↥(cyclicUnion A)) : Prop :=
  (∀ i, IsClosed (A i)) ∧ IsPairCyclicRepresentation A f g ∧
    ∃ ψ φ : ℝ → ℝ, IsAlteringDistance ψ ∧ IsLowerSemicontZeroControl φ ∧
      ∀ i : Fin k, ∀ x : ↥(cyclicUnion A), (x : M) ∈ A i →
        ∀ y : ↥(cyclicUnion A), (y : M) ∈ A (cyclicShiftIndex i 1) →
          ψ (dist (f x) (f y)) ≤
            ψ (abbasMaxDist f g x y) - φ (abbasMaxDist f g x y)

/-- Unfolding identity for `IsGeneralizedCyclicContraction A f g`. -/
lemma isGeneralizedCyclicContraction_def {M : Type*} [PseudoMetricSpace M] {k : ℕ} [NeZero k]
    (A : Fin k → Set M) (f g : ↥(cyclicUnion A) → ↥(cyclicUnion A)) :
    IsGeneralizedCyclicContraction A f g = ((∀ i, IsClosed (A i)) ∧
      IsPairCyclicRepresentation A f g ∧
      ∃ ψ φ : ℝ → ℝ, IsAlteringDistance ψ ∧ IsLowerSemicontZeroControl φ ∧
        ∀ i : Fin k, ∀ x : ↥(cyclicUnion A), (x : M) ∈ A i →
          ∀ y : ↥(cyclicUnion A), (y : M) ∈ A (cyclicShiftIndex i 1) →
            ψ (dist (f x) (f y)) ≤
              ψ (abbasMaxDist f g x y) - φ (abbasMaxDist f g x y)) :=
  rfl

/-- Unfolding characterization of `IsGeneralizedCyclicContraction A f g`. -/
@[simp, grind =]
lemma isGeneralizedCyclicContraction_iff {M : Type*} [PseudoMetricSpace M] {k : ℕ} [NeZero k]
    {A : Fin k → Set M} {f g : ↥(cyclicUnion A) → ↥(cyclicUnion A)} :
    IsGeneralizedCyclicContraction A f g ↔ (∀ i, IsClosed (A i)) ∧
      IsPairCyclicRepresentation A f g ∧
      ∃ ψ φ : ℝ → ℝ, IsAlteringDistance ψ ∧ IsLowerSemicontZeroControl φ ∧
        ∀ i : Fin k, ∀ x : ↥(cyclicUnion A), (x : M) ∈ A i →
          ∀ y : ↥(cyclicUnion A), (y : M) ∈ A (cyclicShiftIndex i 1) →
            ψ (dist (f x) (f y)) ≤
              ψ (abbasMaxDist f g x y) - φ (abbasMaxDist f g x y) :=
  Iff.rfl

end GeneralizedCyclicContractions

section SemiCoAndSubCyclicMappings

/-- Two self-mappings $f, g : V \cup W \to V \cup W$ on the union of two subsets $V, W \subseteq M$
are *semi-cyclic* if $V$ and $W$ are nonempty, $f(V) \subseteq W$, and $g(W) \subseteq V$. -/
def IsSemiCyclic {M : Type*} (V W : Set M) (f g : ↥(V ∪ W) → ↥(V ∪ W)) : Prop :=
  V.Nonempty ∧ W.Nonempty ∧
    (∀ x : ↥(V ∪ W), (x : M) ∈ V → (f x : M) ∈ W) ∧
    (∀ y : ↥(V ∪ W), (y : M) ∈ W → (g y : M) ∈ V)

/-- Unfolding identity for `IsSemiCyclic V W f g`. -/
lemma isSemiCyclic_def {M : Type*} (V W : Set M) (f g : ↥(V ∪ W) → ↥(V ∪ W)) :
    IsSemiCyclic V W f g = (V.Nonempty ∧ W.Nonempty ∧
      (∀ x : ↥(V ∪ W), (x : M) ∈ V → (f x : M) ∈ W) ∧
      (∀ y : ↥(V ∪ W), (y : M) ∈ W → (g y : M) ∈ V)) :=
  rfl

/-- Unfolding characterization of `IsSemiCyclic V W f g`. -/
@[simp, grind =]
lemma isSemiCyclic_iff {M : Type*} {V W : Set M} {f g : ↥(V ∪ W) → ↥(V ∪ W)} :
    IsSemiCyclic V W f g ↔ V.Nonempty ∧ W.Nonempty ∧
      (∀ x : ↥(V ∪ W), (x : M) ∈ V → (f x : M) ∈ W) ∧
      (∀ y : ↥(V ∪ W), (y : M) ∈ W → (g y : M) ∈ V) :=
  Iff.rfl

/-- Characterization of `IsSemiCyclic` for restricted global maps. -/
theorem isSemiCyclic_restrictUnion_iff {M : Type*} {V W : Set M} {f g : M → M}
    {hf : MapsTo f (V ∪ W) (V ∪ W)} {hg : MapsTo g (V ∪ W) (V ∪ W)} :
    IsSemiCyclic V W (restrictUnion V W f hf) (restrictUnion V W g hg) ↔
      V.Nonempty ∧ W.Nonempty ∧ MapsTo f V W ∧ MapsTo g W V := by
  simp only [isSemiCyclic_iff, restrictUnion_apply, MapsTo]
  refine ⟨fun ⟨hV, hW, hVW, hWV⟩ ↦ ⟨hV, hW, fun x hx ↦ hVW ⟨x, subset_union_left hx⟩ hx,
      fun y hy ↦ hWV ⟨y, subset_union_right hy⟩ hy⟩,
    fun ⟨hV, hW, hVW, hWV⟩ ↦ ⟨hV, hW, fun x hx ↦ hVW hx, fun y hy ↦ hWV hy⟩⟩

/-- Two self-mappings $f, g : V \cup W \to V \cup W$ on the union of two subsets $V, W \subseteq M$
are *co-cyclic* if $V$ and $W$ are nonempty, $f(V) \subseteq g(V) \subseteq W$, and
$f(W) \subseteq g(W) \subseteq V$. -/
def IsCoCyclic {M : Type*} (V W : Set M) (f g : ↥(V ∪ W) → ↥(V ∪ W)) : Prop :=
  V.Nonempty ∧ W.Nonempty ∧
    (∀ x : ↥(V ∪ W), (x : M) ∈ V → ∃ y : ↥(V ∪ W), (y : M) ∈ V ∧ g y = f x) ∧
    (∀ x : ↥(V ∪ W), (x : M) ∈ V → (g x : M) ∈ W) ∧
    (∀ x : ↥(V ∪ W), (x : M) ∈ W → ∃ y : ↥(V ∪ W), (y : M) ∈ W ∧ g y = f x) ∧
    (∀ x : ↥(V ∪ W), (x : M) ∈ W → (g x : M) ∈ V)

/-- Unfolding identity for `IsCoCyclic V W f g`. -/
lemma isCoCyclic_def {M : Type*} (V W : Set M) (f g : ↥(V ∪ W) → ↥(V ∪ W)) :
    IsCoCyclic V W f g = (V.Nonempty ∧ W.Nonempty ∧
      (∀ x : ↥(V ∪ W), (x : M) ∈ V → ∃ y : ↥(V ∪ W), (y : M) ∈ V ∧ g y = f x) ∧
      (∀ x : ↥(V ∪ W), (x : M) ∈ V → (g x : M) ∈ W) ∧
      (∀ x : ↥(V ∪ W), (x : M) ∈ W → ∃ y : ↥(V ∪ W), (y : M) ∈ W ∧ g y = f x) ∧
      (∀ x : ↥(V ∪ W), (x : M) ∈ W → (g x : M) ∈ V)) :=
  rfl

/-- Unfolding characterization of `IsCoCyclic V W f g`. -/
@[simp, grind =]
lemma isCoCyclic_iff {M : Type*} {V W : Set M} {f g : ↥(V ∪ W) → ↥(V ∪ W)} :
    IsCoCyclic V W f g ↔ V.Nonempty ∧ W.Nonempty ∧
      (∀ x : ↥(V ∪ W), (x : M) ∈ V → ∃ y : ↥(V ∪ W), (y : M) ∈ V ∧ g y = f x) ∧
      (∀ x : ↥(V ∪ W), (x : M) ∈ V → (g x : M) ∈ W) ∧
      (∀ x : ↥(V ∪ W), (x : M) ∈ W → ∃ y : ↥(V ∪ W), (y : M) ∈ W ∧ g y = f x) ∧
      (∀ x : ↥(V ∪ W), (x : M) ∈ W → (g x : M) ∈ V) :=
  Iff.rfl

namespace IsCoCyclic

variable {M : Type*} {V W : Set M} {f g : ↥(V ∪ W) → ↥(V ∪ W)}

/-- Nonemptiness of the first subset $V$ for a co-cyclic pair. -/
lemma v_nonempty (h : IsCoCyclic V W f g) : V.Nonempty :=
  h.1

/-- Nonemptiness of the second subset $W$ for a co-cyclic pair. -/
lemma w_nonempty (h : IsCoCyclic V W f g) : W.Nonempty :=
  h.2.1

/-- Lifting $f(x) \in g(V)$ for $x \in V$ in a co-cyclic pair. -/
lemma exists_v_eq_of_mem_v (h : IsCoCyclic V W f g) (x : ↥(V ∪ W)) (hx : (x : M) ∈ V) :
    ∃ y : ↥(V ∪ W), (y : M) ∈ V ∧ g y = f x :=
  h.2.2.1 x hx

/-- Inclusion $g(V) \subseteq W$ in a co-cyclic pair. -/
lemma g_mem_w_of_mem_v (h : IsCoCyclic V W f g) (x : ↥(V ∪ W)) (hx : (x : M) ∈ V) :
    (g x : M) ∈ W :=
  h.2.2.2.1 x hx

/-- Lifting $f(x) \in g(W)$ for $x \in W$ in a co-cyclic pair. -/
lemma exists_w_eq_of_mem_w (h : IsCoCyclic V W f g) (x : ↥(V ∪ W)) (hx : (x : M) ∈ W) :
    ∃ y : ↥(V ∪ W), (y : M) ∈ W ∧ g y = f x :=
  h.2.2.2.2.1 x hx

/-- Inclusion $g(W) \subseteq V$ in a co-cyclic pair. -/
lemma g_mem_v_of_mem_w (h : IsCoCyclic V W f g) (x : ↥(V ∪ W)) (hx : (x : M) ∈ W) :
    (g x : M) ∈ V :=
  h.2.2.2.2.2 x hx

/-- Derived inclusion $f(V) \subseteq W$ for a co-cyclic pair. -/
theorem f_mem_w_of_mem_v (h : IsCoCyclic V W f g) (x : ↥(V ∪ W)) (hx : (x : M) ∈ V) :
    (f x : M) ∈ W := by
  obtain ⟨y, hyV, hy_eq⟩ := h.exists_v_eq_of_mem_v x hx
  simpa [hy_eq] using h.g_mem_w_of_mem_v y hyV

/-- Derived inclusion $f(W) \subseteq V$ for a co-cyclic pair. -/
theorem f_mem_v_of_mem_w (h : IsCoCyclic V W f g) (x : ↥(V ∪ W)) (hx : (x : M) ∈ W) :
    (f x : M) ∈ V := by
  obtain ⟨y, hyW, hy_eq⟩ := h.exists_w_eq_of_mem_w x hx
  simpa [hy_eq] using h.g_mem_v_of_mem_w y hyW

/-- For any co-cyclic pair $(f, g)$, the first mapping $f$ is cyclic on $V \cup W$. -/
theorem isCyclicOnUnion_left (h : IsCoCyclic V W f g) : IsCyclicOnUnion V W f :=
  ⟨h.v_nonempty, h.w_nonempty, h.f_mem_w_of_mem_v, h.f_mem_v_of_mem_w⟩

/-- For any co-cyclic pair $(f, g)$, the second mapping $g$ is cyclic on $V \cup W$. -/
theorem isCyclicOnUnion_right (h : IsCoCyclic V W f g) : IsCyclicOnUnion V W g :=
  ⟨h.v_nonempty, h.w_nonempty, h.g_mem_w_of_mem_v, h.g_mem_v_of_mem_w⟩

end IsCoCyclic

/-- Characterization of `IsCoCyclic` for restricted global maps on $V \cup W$. -/
theorem isCoCyclic_restrictUnion_iff {M : Type*} {V W : Set M} {f g : M → M}
    {hf : MapsTo f (V ∪ W) (V ∪ W)} {hg : MapsTo g (V ∪ W) (V ∪ W)} :
    IsCoCyclic V W (restrictUnion V W f hf) (restrictUnion V W g hg) ↔
      V.Nonempty ∧ W.Nonempty ∧
        (∀ x ∈ V, ∃ y ∈ V, g y = f x) ∧ MapsTo g V W ∧
        (∀ x ∈ W, ∃ y ∈ W, g y = f x) ∧ MapsTo g W V := by
  simp only [isCoCyclic_iff, restrictUnion_apply, Subtype.ext_iff, MapsTo]
  constructor
  · rintro ⟨hV, hW, h1, h2, h3, h4⟩
    refine ⟨hV, hW, ?_, fun x hx ↦ h2 ⟨x, subset_union_left hx⟩ hx, ?_,
      fun x hx ↦ h4 ⟨x, subset_union_right hx⟩ hx⟩
    · intro x hx
      obtain ⟨y, hy, heq⟩ := h1 ⟨x, subset_union_left hx⟩ hx
      exact ⟨y.1, hy, heq⟩
    · intro x hx
      obtain ⟨y, hy, heq⟩ := h3 ⟨x, subset_union_right hx⟩ hx
      exact ⟨y.1, hy, heq⟩
  · rintro ⟨hV, hW, h1, h2, h3, h4⟩
    refine ⟨hV, hW, ?_, fun x hx ↦ h2 hx, ?_, fun x hx ↦ h4 hx⟩
    · intro x hx
      obtain ⟨y, hy, heq⟩ := h1 x.1 hx
      exact ⟨⟨y, subset_union_left hy⟩, hy, heq⟩
    · intro x hx
      obtain ⟨y, hy, heq⟩ := h3 x.1 hx
      exact ⟨⟨y, subset_union_right hy⟩, hy, heq⟩

/-- For two self-mappings $f, g : V \cup W \to V \cup W$ on the union of two subsets
$V, W \subseteq M$, $f$ is *sub-cyclic in $g$* if $V$ and $W$ are nonempty,
$f(V) \subseteq g(W) \subseteq W$, and $f(W) \subseteq g(V) \subseteq V$. -/
def IsSubCyclic {M : Type*} (V W : Set M) (f g : ↥(V ∪ W) → ↥(V ∪ W)) : Prop :=
  V.Nonempty ∧ W.Nonempty ∧
    (∀ x : ↥(V ∪ W), (x : M) ∈ V → ∃ y : ↥(V ∪ W), (y : M) ∈ W ∧ g y = f x) ∧
    (∀ y : ↥(V ∪ W), (y : M) ∈ W → (g y : M) ∈ W) ∧
    (∀ y : ↥(V ∪ W), (y : M) ∈ W → ∃ x : ↥(V ∪ W), (x : M) ∈ V ∧ g x = f y) ∧
    (∀ x : ↥(V ∪ W), (x : M) ∈ V → (g x : M) ∈ V)

/-- Unfolding identity for `IsSubCyclic V W f g`. -/
lemma isSubCyclic_def {M : Type*} (V W : Set M) (f g : ↥(V ∪ W) → ↥(V ∪ W)) :
    IsSubCyclic V W f g = (V.Nonempty ∧ W.Nonempty ∧
      (∀ x : ↥(V ∪ W), (x : M) ∈ V → ∃ y : ↥(V ∪ W), (y : M) ∈ W ∧ g y = f x) ∧
      (∀ y : ↥(V ∪ W), (y : M) ∈ W → (g y : M) ∈ W) ∧
      (∀ y : ↥(V ∪ W), (y : M) ∈ W → ∃ x : ↥(V ∪ W), (x : M) ∈ V ∧ g x = f y) ∧
      (∀ x : ↥(V ∪ W), (x : M) ∈ V → (g x : M) ∈ V)) :=
  rfl

/-- Unfolding characterization of `IsSubCyclic V W f g`. -/
@[simp, grind =]
lemma isSubCyclic_iff {M : Type*} {V W : Set M} {f g : ↥(V ∪ W) → ↥(V ∪ W)} :
    IsSubCyclic V W f g ↔ V.Nonempty ∧ W.Nonempty ∧
      (∀ x : ↥(V ∪ W), (x : M) ∈ V → ∃ y : ↥(V ∪ W), (y : M) ∈ W ∧ g y = f x) ∧
      (∀ y : ↥(V ∪ W), (y : M) ∈ W → (g y : M) ∈ W) ∧
      (∀ y : ↥(V ∪ W), (y : M) ∈ W → ∃ x : ↥(V ∪ W), (x : M) ∈ V ∧ g x = f y) ∧
      (∀ x : ↥(V ∪ W), (x : M) ∈ V → (g x : M) ∈ V) :=
  Iff.rfl

namespace IsSubCyclic

variable {M : Type*} {V W : Set M} {f g : ↥(V ∪ W) → ↥(V ∪ W)}

/-- Nonemptiness of the first subset $V$ for a sub-cyclic pair. -/
lemma v_nonempty (h : IsSubCyclic V W f g) : V.Nonempty :=
  h.1

/-- Nonemptiness of the second subset $W$ for a sub-cyclic pair. -/
lemma w_nonempty (h : IsSubCyclic V W f g) : W.Nonempty :=
  h.2.1

/-- Lifting $f(x) \in g(W)$ for $x \in V$ when $f$ is sub-cyclic in $g$. -/
lemma exists_w_eq_of_mem_v (h : IsSubCyclic V W f g) (x : ↥(V ∪ W)) (hx : (x : M) ∈ V) :
    ∃ y : ↥(V ∪ W), (y : M) ∈ W ∧ g y = f x :=
  h.2.2.1 x hx

/-- Invariance $g(W) \subseteq W$ when $f$ is sub-cyclic in $g$. -/
lemma g_mem_w_of_mem_w (h : IsSubCyclic V W f g) (y : ↥(V ∪ W)) (hy : (y : M) ∈ W) :
    (g y : M) ∈ W :=
  h.2.2.2.1 y hy

/-- Lifting $f(y) \in g(V)$ for $y \in W$ when $f$ is sub-cyclic in $g$. -/
lemma exists_v_eq_of_mem_w (h : IsSubCyclic V W f g) (y : ↥(V ∪ W)) (hy : (y : M) ∈ W) :
    ∃ x : ↥(V ∪ W), (x : M) ∈ V ∧ g x = f y :=
  h.2.2.2.2.1 y hy

/-- Invariance $g(V) \subseteq V$ when $f$ is sub-cyclic in $g$. -/
lemma g_mem_v_of_mem_v (h : IsSubCyclic V W f g) (x : ↥(V ∪ W)) (hx : (x : M) ∈ V) :
    (g x : M) ∈ V :=
  h.2.2.2.2.2 x hx

/-- Derived inclusion $f(V) \subseteq W$ when $f$ is sub-cyclic in $g$. -/
theorem f_mem_w_of_mem_v (h : IsSubCyclic V W f g) (x : ↥(V ∪ W)) (hx : (x : M) ∈ V) :
    (f x : M) ∈ W := by
  obtain ⟨y, hyW, hy_eq⟩ := h.exists_w_eq_of_mem_v x hx
  simpa [hy_eq] using h.g_mem_w_of_mem_w y hyW

/-- Derived inclusion $f(W) \subseteq V$ when $f$ is sub-cyclic in $g$. -/
theorem f_mem_v_of_mem_w (h : IsSubCyclic V W f g) (y : ↥(V ∪ W)) (hy : (y : M) ∈ W) :
    (f y : M) ∈ V := by
  obtain ⟨x, hxV, hx_eq⟩ := h.exists_v_eq_of_mem_w y hy
  simpa [hx_eq] using h.g_mem_v_of_mem_v x hxV

/-- Whenever $f$ is sub-cyclic in $g$, $f$ is cyclic on $V \cup W$. -/
theorem isCyclicOnUnion (h : IsSubCyclic V W f g) : IsCyclicOnUnion V W f :=
  ⟨h.v_nonempty, h.w_nonempty, h.f_mem_w_of_mem_v, h.f_mem_v_of_mem_w⟩

end IsSubCyclic

/-- Characterization of `IsSubCyclic` for restricted global maps on $V \cup W$. -/
theorem isSubCyclic_restrictUnion_iff {M : Type*} {V W : Set M} {f g : M → M}
    {hf : MapsTo f (V ∪ W) (V ∪ W)} {hg : MapsTo g (V ∪ W) (V ∪ W)} :
    IsSubCyclic V W (restrictUnion V W f hf) (restrictUnion V W g hg) ↔
      V.Nonempty ∧ W.Nonempty ∧
        (∀ x ∈ V, ∃ y ∈ W, g y = f x) ∧ MapsTo g W W ∧
        (∀ y ∈ W, ∃ x ∈ V, g x = f y) ∧ MapsTo g V V := by
  simp only [isSubCyclic_iff, restrictUnion_apply, Subtype.ext_iff, MapsTo]
  constructor
  · rintro ⟨hV, hW, h1, h2, h3, h4⟩
    refine ⟨hV, hW, ?_, fun y hy ↦ h2 ⟨y, subset_union_right hy⟩ hy, ?_,
      fun x hx ↦ h4 ⟨x, subset_union_left hx⟩ hx⟩
    · intro x hx
      obtain ⟨y, hy, heq⟩ := h1 ⟨x, subset_union_left hx⟩ hx
      exact ⟨y.1, hy, heq⟩
    · intro y hy
      obtain ⟨x, hx, heq⟩ := h3 ⟨y, subset_union_right hy⟩ hy
      exact ⟨x.1, hx, heq⟩
  · rintro ⟨hV, hW, h1, h2, h3, h4⟩
    refine ⟨hV, hW, ?_, fun y hy ↦ h2 hy, ?_, fun x hx ↦ h4 hx⟩
    · intro x hx
      obtain ⟨y, hy, heq⟩ := h1 x.1 hx
      exact ⟨⟨y, subset_union_right hy⟩, hy, heq⟩
    · intro y hy
      obtain ⟨x, hx, heq⟩ := h3 y.1 hy
      exact ⟨⟨x, subset_union_left hx⟩, hx, heq⟩

end SemiCoAndSubCyclicMappings

end Papers.arxiv_2609_12492
