module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Khoulane, Aziz El Ghazouani,
   M'hamed El Omari, "Time Reparametrization and Chaotic Dynamics in Conformable
   $C_0$-Semigroups", arXiv:2601.04105, https://arxiv.org/abs/2601.04105. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04105.TimeReparametrizationDynamics
public import PaperLib.Dynamics.LinearDynamics.Chaos.Devaney
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Chaotic Dynamics and Desch–Schappacher–Webb Criterion for $C_0$-$\alpha$-Semigroups

Formalizes Sections 5.1 and 5.3 of Khoulane, El Ghazouani, and El Omari (`arXiv:2601.04105`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on the time
reparametrization and generator correspondence in
`Papers.arxiv_2601_04105.TimeReparametrizationDynamics`.

## Main declarations

* `alphaOrbit`, `IsAlphaHypercyclicVector`, `IsAlphaHypercyclic`, `alphaPeriodicPts`,
  `IsAlphaChaotic`, `alphaStableSet`, `alphaEscapeSet`, `IsAlphaTopologicallyTransitive`:
  $\alpha$-hypercyclicity, $\alpha$-chaos, dynamical sets, and $\alpha$-topological transitivity
  for conformable $C_0$-$\alpha$-semigroups, together with their classical counterparts.
* `alphaOrbit_eq_classicalOrbit`, `alphaStableSet_eq_classicalStableSet`,
  `alphaEscapeSet_eq_classicalEscapeSet`, `alphaPeriodicPts_eq_classicalPeriodicPts`,
  `isAlphaHypercyclic_iff_isClassicalHypercyclic`, `isAlphaChaotic_iff_isClassicalChaotic`,
  `isAlphaTopologicallyTransitive_iff_isClassicalTopologicallyTransitive`,
  `IsAlphaHypercyclic.isAlphaTopologicallyTransitive`:
  invariance of dynamical sets and chaotic properties under the time reparametrization
  $s = t^\alpha / \alpha$.
* `desch_schappacher_webb_classical`, `desch_schappacher_webb_alpha`,
  `desch_schappacher_webb_alpha_isAlphaHypercyclic`,
  `desch_schappacher_webb_alpha_isAlphaTopologicallyTransitive`:
  Desch–Schappacher–Webb spectral chaos criterion for classical and conformable $C_0$-semigroups.

## Source correspondence

* `Confshyon.tex` (`arXiv:2601.04105`):
  * Section 5.1 (Lemma 2, L871–928): `alphaOrbit`, `IsAlphaHypercyclicVector`,
    `IsAlphaHypercyclic`, `alphaPeriodicPts`, `IsAlphaChaotic`, `alphaStableSet`,
    `alphaEscapeSet`, `alphaOrbit_eq_classicalOrbit`, `alphaStableSet_eq_classicalStableSet`,
    `alphaEscapeSet_eq_classicalEscapeSet`, `alphaPeriodicPts_eq_classicalPeriodicPts`,
    `isAlphaHypercyclic_iff_isClassicalHypercyclic`, `isAlphaChaotic_iff_isClassicalChaotic`.
  * Section 5.3 (Theorem 9, L959–995): `desch_schappacher_webb_classical`,
    `desch_schappacher_webb_alpha`, `desch_schappacher_webb_alpha_isAlphaHypercyclic`,
    `IsAlphaTopologicallyTransitive`,
    `isAlphaTopologicallyTransitive_iff_isClassicalTopologicallyTransitive`,
    `IsAlphaHypercyclic.isAlphaTopologicallyTransitive`,
    `desch_schappacher_webb_alpha_isAlphaTopologicallyTransitive`.

## Formalization notes

* `Confshyon.tex:963-977` (Theorem 9): the Desch–Schappacher–Webb criterion requires
  $V$ to be connected (or to have a connected component intersecting $i\mathbb{R}$ on which the
  eigenvector evaluations separate $X^*$), since otherwise an eigenvector family on a
  disconnected open set $V$ can fail to be total on the component meeting $i\mathbb{R}$.
  See `hV_conn : IsPreconnected V` in `desch_schappacher_webb_alpha` and
  `Papers.arxiv_2601_04105.ErrataCounterexamples`.
-/

public section

noncomputable section

open Filter Set
open scoped NNReal Topology

namespace Papers.arxiv_2601_04105

private lemma rpow_alpha_inv_alpha {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (x ^ α) ^ (1 / α) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hα.ne', Real.rpow_one]

private def clockNNReal {α : ℝ} (hα : 0 < α) (t : ℝ≥0) : ℝ≥0 :=
  ⟨conformableClock α (t : ℝ), conformableClock_nonneg hα t.2⟩

private def clockInvNNReal {α : ℝ} (hα : 0 < α) (s : ℝ≥0) : ℝ≥0 :=
  ⟨conformableClockInv α (s : ℝ), conformableClockInv_nonneg hα s.2⟩

private lemma clockInvNNReal_clockNNReal {α : ℝ} (hα : 0 < α) (t : ℝ≥0) :
    clockInvNNReal hα (clockNNReal hα t) = t :=
  Subtype.ext (conformableClockInv_conformableClock hα t.2)

private lemma clockNNReal_clockInvNNReal {α : ℝ} (hα : 0 < α) (s : ℝ≥0) :
    clockNNReal hα (clockInvNNReal hα s) = s :=
  Subtype.ext (conformableClock_conformableClockInv hα s.2)

private lemma clockNNReal_zero {α : ℝ} (hα : 0 < α) : clockNNReal hα 0 = 0 :=
  Subtype.ext (conformableClock_zero hα)

private lemma clockInvNNReal_zero {α : ℝ} (hα : 0 < α) : clockInvNNReal hα 0 = 0 :=
  Subtype.ext (conformableClockInv_zero hα)

private lemma clockNNReal_pos_iff {α : ℝ} (hα : 0 < α) (t : ℝ≥0) :
    0 < clockNNReal hα t ↔ 0 < t :=
  ⟨fun h ↦ by
    by_contra ht; have ht0 : t = 0 := le_antisymm (not_lt.mp ht) t.2
    subst ht0; rw [clockNNReal_zero hα] at h; exact lt_irrefl 0 h,
   fun ht ↦ conformableClock_pos hα ht⟩

private lemma clockInvNNReal_pos_iff {α : ℝ} (hα : 0 < α) (s : ℝ≥0) :
    0 < clockInvNNReal hα s ↔ 0 < s :=
  ⟨fun h ↦ by
    by_contra hs; have hs0 : s = 0 := le_antisymm (not_lt.mp hs) s.2
    subst hs0; rw [clockInvNNReal_zero hα] at h; exact lt_irrefl 0 h,
   fun hs ↦ conformableClockInv_pos hα hs⟩

private lemma linearPMap_apply_eq_of_eq {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {A B : X →ₗ.[𝕜] X} (h : A = B) {x : X} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst h; rfl

/-! ### 1. $\alpha$-Hypercyclicity, $\alpha$-Chaos, and Invariance of Dynamical Sets -/

section AlphaHypercyclicityAndChaos

section ConformableDefs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {α : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The conformable orbit $\{S(t)x : t \ge 0\}$ of $x \in X$. -/
@[expose]
def alphaOrbit (S : ConformableC0Semigroup 𝕜 α X) (x : X) : Set X :=
  Set.range (fun t : ℝ≥0 ↦ S t x)

theorem alphaOrbit_def (S : ConformableC0Semigroup 𝕜 α X) (x : X) :
    alphaOrbit S x = Set.range (fun t : ℝ≥0 ↦ S t x) := rfl

@[simp, grind =]
theorem mem_alphaOrbit_iff (S : ConformableC0Semigroup 𝕜 α X) (x y : X) :
    y ∈ alphaOrbit S x ↔ ∃ t : ℝ≥0, S t x = y := Iff.rfl

/-- $x \in X$ is an $\alpha$-hypercyclic vector for $S$ if `alphaOrbit S x` is dense in $X$. -/
@[expose]
def IsAlphaHypercyclicVector (S : ConformableC0Semigroup 𝕜 α X) (x : X) : Prop :=
  Dense (alphaOrbit S x)

theorem isAlphaHypercyclicVector_def (S : ConformableC0Semigroup 𝕜 α X) (x : X) :
    IsAlphaHypercyclicVector S x = Dense (alphaOrbit S x) := rfl

@[simp, grind =]
theorem isAlphaHypercyclicVector_iff (S : ConformableC0Semigroup 𝕜 α X) (x : X) :
    IsAlphaHypercyclicVector S x ↔ Dense (alphaOrbit S x) := Iff.rfl

/-- A $C_0$-$\alpha$-semigroup $S$ is $\alpha$-hypercyclic if it admits an $\alpha$-hypercyclic
vector. -/
@[expose]
def IsAlphaHypercyclic (S : ConformableC0Semigroup 𝕜 α X) : Prop :=
  ∃ x : X, IsAlphaHypercyclicVector S x

theorem isAlphaHypercyclic_def (S : ConformableC0Semigroup 𝕜 α X) :
    IsAlphaHypercyclic S = ∃ x : X, IsAlphaHypercyclicVector S x := rfl

@[simp, grind =]
theorem isAlphaHypercyclic_iff (S : ConformableC0Semigroup 𝕜 α X) :
    IsAlphaHypercyclic S ↔ ∃ x : X, IsAlphaHypercyclicVector S x := Iff.rfl

/-- The set $X_p^\alpha = \{x \in X : \exists t > 0,\, S(t)x = x\}$ of $\alpha$-periodic
points. -/
@[expose]
def alphaPeriodicPts (S : ConformableC0Semigroup 𝕜 α X) : Set X :=
  {x : X | ∃ t : ℝ≥0, 0 < t ∧ S t x = x}

theorem alphaPeriodicPts_def (S : ConformableC0Semigroup 𝕜 α X) :
    alphaPeriodicPts S = {x : X | ∃ t : ℝ≥0, 0 < t ∧ S t x = x} := rfl

@[simp, grind =]
theorem mem_alphaPeriodicPts_iff (S : ConformableC0Semigroup 𝕜 α X) (x : X) :
    x ∈ alphaPeriodicPts S ↔ ∃ t : ℝ≥0, 0 < t ∧ S t x = x := Iff.rfl

/-- A $C_0$-$\alpha$-semigroup $S$ is $\alpha$-chaotic if it is $\alpha$-hypercyclic and
`alphaPeriodicPts S` is dense in $X$. -/
@[expose]
def IsAlphaChaotic (S : ConformableC0Semigroup 𝕜 α X) : Prop :=
  IsAlphaHypercyclic S ∧ Dense (alphaPeriodicPts S)

theorem isAlphaChaotic_def (S : ConformableC0Semigroup 𝕜 α X) :
    IsAlphaChaotic S = (IsAlphaHypercyclic S ∧ Dense (alphaPeriodicPts S)) := rfl

@[simp, grind =]
theorem isAlphaChaotic_iff (S : ConformableC0Semigroup 𝕜 α X) :
    IsAlphaChaotic S ↔ IsAlphaHypercyclic S ∧ Dense (alphaPeriodicPts S) := Iff.rfl

/-- The conformable stable set $X_0^\alpha = \{x \in X : \lim_{t \to \infty} S(t)x = 0\}$. -/
@[expose]
def alphaStableSet (S : ConformableC0Semigroup 𝕜 α X) : Set X :=
  {x : X | Filter.Tendsto (fun t : ℝ≥0 ↦ S t x) Filter.atTop (nhds 0)}

theorem alphaStableSet_def (S : ConformableC0Semigroup 𝕜 α X) :
    alphaStableSet S = {x : X | Filter.Tendsto (fun t : ℝ≥0 ↦ S t x) Filter.atTop (nhds 0)} := rfl

@[simp, grind =]
theorem mem_alphaStableSet_iff (S : ConformableC0Semigroup 𝕜 α X) (x : X) :
    x ∈ alphaStableSet S ↔ Filter.Tendsto (fun t : ℝ≥0 ↦ S t x) Filter.atTop (nhds 0) := Iff.rfl

/-- The conformable escape set
$X_\infty^\alpha = \{x \in X : \forall \varepsilon > 0,\, \exists y \in X, t > 0,\,
\|y\| < \varepsilon \wedge \|S(t)y - x\| < \varepsilon\}$. -/
@[expose]
def alphaEscapeSet (S : ConformableC0Semigroup 𝕜 α X) : Set X :=
  {x : X | ∀ ε > 0, ∃ (y : X) (t : ℝ≥0), 0 < t ∧ ‖y‖ < ε ∧ ‖S t y - x‖ < ε}

theorem alphaEscapeSet_def (S : ConformableC0Semigroup 𝕜 α X) :
    alphaEscapeSet S =
      {x : X | ∀ ε > 0, ∃ (y : X) (t : ℝ≥0), 0 < t ∧ ‖y‖ < ε ∧ ‖S t y - x‖ < ε} := rfl

@[simp, grind =]
theorem mem_alphaEscapeSet_iff (S : ConformableC0Semigroup 𝕜 α X) (x : X) :
    x ∈ alphaEscapeSet S ↔
      ∀ ε > 0, ∃ (y : X) (t : ℝ≥0), 0 < t ∧ ‖y‖ < ε ∧ ‖S t y - x‖ < ε := Iff.rfl

/-- A $C_0$-$\alpha$-semigroup $S$ is $\alpha$-topologically transitive if for every pair of
nonempty open sets $U_1, U_2 \subseteq X$, there exists $t \ge 0$ with
$S(t)(U_1) \cap U_2 \ne \emptyset$. -/
@[expose]
def IsAlphaTopologicallyTransitive (S : ConformableC0Semigroup 𝕜 α X) : Prop :=
  ∀ U₁ U₂ : Set X, IsOpen U₁ → U₁.Nonempty → IsOpen U₂ → U₂.Nonempty →
    ∃ t : ℝ≥0, (S t '' U₁ ∩ U₂).Nonempty

theorem isAlphaTopologicallyTransitive_def (S : ConformableC0Semigroup 𝕜 α X) :
    IsAlphaTopologicallyTransitive S =
      (∀ U₁ U₂ : Set X, IsOpen U₁ → U₁.Nonempty → IsOpen U₂ → U₂.Nonempty →
        ∃ t : ℝ≥0, (S t '' U₁ ∩ U₂).Nonempty) := rfl

@[simp, grind =]
theorem isAlphaTopologicallyTransitive_iff (S : ConformableC0Semigroup 𝕜 α X) :
    IsAlphaTopologicallyTransitive S ↔
      ∀ U₁ U₂ : Set X, IsOpen U₁ → U₁.Nonempty → IsOpen U₂ → U₂.Nonempty →
        ∃ t : ℝ≥0, (S t '' U₁ ∩ U₂).Nonempty := Iff.rfl

end ConformableDefs

section ClassicalDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The classical orbit $\{U(s)x : s \ge 0\}$ of $x \in X$. -/
@[expose]
def classicalOrbit (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) (x : X) : Set X :=
  Set.range (fun s : ℝ≥0 ↦ U s x)

theorem classicalOrbit_def (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) (x : X) :
    classicalOrbit U x = Set.range (fun s : ℝ≥0 ↦ U s x) := rfl

@[simp, grind =]
theorem mem_classicalOrbit_iff (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) (x y : X) :
    y ∈ classicalOrbit U x ↔ ∃ s : ℝ≥0, U s x = y := Iff.rfl

/-- $x \in X$ is a hypercyclic vector for the classical $C_0$-semigroup $U$. -/
@[expose]
def IsClassicalHypercyclicVector
    (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) (x : X) : Prop :=
  Dense (classicalOrbit U x)

theorem isClassicalHypercyclicVector_def
    (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) (x : X) :
    IsClassicalHypercyclicVector U x = Dense (classicalOrbit U x) := rfl

@[simp, grind =]
theorem isClassicalHypercyclicVector_iff
    (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) (x : X) :
    IsClassicalHypercyclicVector U x ↔ Dense (classicalOrbit U x) := Iff.rfl

/-- A classical $C_0$-semigroup $U$ is hypercyclic if it admits a hypercyclic vector. -/
@[expose]
def IsClassicalHypercyclic (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) : Prop :=
  ∃ x : X, IsClassicalHypercyclicVector U x

theorem isClassicalHypercyclic_def (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    IsClassicalHypercyclic U = ∃ x : X, IsClassicalHypercyclicVector U x := rfl

@[simp, grind =]
theorem isClassicalHypercyclic_iff (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    IsClassicalHypercyclic U ↔ ∃ x : X, IsClassicalHypercyclicVector U x := Iff.rfl

/-- The set $X_p = \{x \in X : \exists s > 0,\, U(s)x = x\}$ of periodic points of $U$. -/
@[expose]
def classicalPeriodicPts (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) : Set X :=
  {x : X | ∃ s : ℝ≥0, 0 < s ∧ U s x = x}

theorem classicalPeriodicPts_def (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    classicalPeriodicPts U = {x : X | ∃ s : ℝ≥0, 0 < s ∧ U s x = x} := rfl

@[simp, grind =]
theorem mem_classicalPeriodicPts_iff
    (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) (x : X) :
    x ∈ classicalPeriodicPts U ↔ ∃ s : ℝ≥0, 0 < s ∧ U s x = x := Iff.rfl

/-- A classical $C_0$-semigroup $U$ is chaotic if it is hypercyclic and $X_p$ is dense in $X$. -/
@[expose]
def IsClassicalChaotic (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) : Prop :=
  IsClassicalHypercyclic U ∧ Dense (classicalPeriodicPts U)

theorem isClassicalChaotic_def (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    IsClassicalChaotic U = (IsClassicalHypercyclic U ∧ Dense (classicalPeriodicPts U)) := rfl

@[simp, grind =]
theorem isClassicalChaotic_iff (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    IsClassicalChaotic U ↔ IsClassicalHypercyclic U ∧ Dense (classicalPeriodicPts U) := Iff.rfl

/-- The classical stable set $X_0 = \{x \in X : \lim_{s \to \infty} U(s)x = 0\}$. -/
@[expose]
def classicalStableSet (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) : Set X :=
  {x : X | Filter.Tendsto (fun s : ℝ≥0 ↦ U s x) Filter.atTop (nhds 0)}

theorem classicalStableSet_def (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    classicalStableSet U =
      {x : X | Filter.Tendsto (fun s : ℝ≥0 ↦ U s x) Filter.atTop (nhds 0)} := rfl

@[simp, grind =]
theorem mem_classicalStableSet_iff
    (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) (x : X) :
    x ∈ classicalStableSet U ↔ Filter.Tendsto (fun s : ℝ≥0 ↦ U s x) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- The classical escape set
$X_\infty = \{x \in X : \forall \varepsilon > 0,\, \exists y \in X, s > 0,\,
\|y\| < \varepsilon \wedge \|U(s)y - x\| < \varepsilon\}$. -/
@[expose]
def classicalEscapeSet (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) : Set X :=
  {x : X | ∀ ε > 0, ∃ (y : X) (s : ℝ≥0), 0 < s ∧ ‖y‖ < ε ∧ ‖U s y - x‖ < ε}

theorem classicalEscapeSet_def (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    classicalEscapeSet U =
      {x : X | ∀ ε > 0, ∃ (y : X) (s : ℝ≥0), 0 < s ∧ ‖y‖ < ε ∧ ‖U s y - x‖ < ε} := rfl

@[simp, grind =]
theorem mem_classicalEscapeSet_iff
    (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) (x : X) :
    x ∈ classicalEscapeSet U ↔
      ∀ ε > 0, ∃ (y : X) (s : ℝ≥0), 0 < s ∧ ‖y‖ < ε ∧ ‖U s y - x‖ < ε := Iff.rfl

/-- A classical $C_0$-semigroup $U$ is topologically transitive if for every pair of nonempty
open sets $U_1, U_2 \subseteq X$, there exists $s \ge 0$ with $U(s)(U_1) \cap U_2 \ne \emptyset$. -/
@[expose]
def IsClassicalTopologicallyTransitive
    (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) : Prop :=
  ∀ U₁ U₂ : Set X, IsOpen U₁ → U₁.Nonempty → IsOpen U₂ → U₂.Nonempty →
    ∃ s : ℝ≥0, (U s '' U₁ ∩ U₂).Nonempty

theorem isClassicalTopologicallyTransitive_def
    (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    IsClassicalTopologicallyTransitive U =
      (∀ U₁ U₂ : Set X, IsOpen U₁ → U₁.Nonempty → IsOpen U₂ → U₂.Nonempty →
        ∃ s : ℝ≥0, (U s '' U₁ ∩ U₂).Nonempty) := rfl

@[simp, grind =]
theorem isClassicalTopologicallyTransitive_iff
    (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    IsClassicalTopologicallyTransitive U ↔
      ∀ U₁ U₂ : Set X, IsOpen U₁ → U₁.Nonempty → IsOpen U₂ → U₂.Nonempty →
        ∃ s : ℝ≥0, (U s '' U₁ ∩ U₂).Nonempty := Iff.rfl

end ClassicalDefs

/-- Scalar restriction preserves $\alpha$-hypercyclicity. -/
theorem isAlphaHypercyclic_restrictScalars_iff (𝕜' : Type*) {𝕜 : Type*}
    [NontriviallyNormedField 𝕜'] [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜' 𝕜]
    {α : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace 𝕜' X]
    [IsScalarTower 𝕜' 𝕜 X] (S : ConformableC0Semigroup 𝕜 α X) :
    IsAlphaHypercyclic (S.restrictScalars 𝕜') ↔ IsAlphaHypercyclic S := by
  simp only [isAlphaHypercyclic_iff, isAlphaHypercyclicVector_iff, alphaOrbit,
    ConformableC0Semigroup.restrictScalars_apply]

/-- Scalar restriction preserves $\alpha$-chaos. -/
theorem isAlphaChaotic_restrictScalars_iff (𝕜' : Type*) {𝕜 : Type*}
    [NontriviallyNormedField 𝕜'] [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜' 𝕜]
    {α : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace 𝕜' X]
    [IsScalarTower 𝕜' 𝕜 X] (S : ConformableC0Semigroup 𝕜 α X) :
    IsAlphaChaotic (S.restrictScalars 𝕜') ↔ IsAlphaChaotic S := by
  simp only [isAlphaChaotic_iff, isAlphaHypercyclic_restrictScalars_iff, alphaPeriodicPts,
    ConformableC0Semigroup.restrictScalars_apply]

/-- Scalar restriction preserves $\alpha$-topological transitivity. -/
theorem isAlphaTopologicallyTransitive_restrictScalars_iff (𝕜' : Type*) {𝕜 : Type*}
    [NontriviallyNormedField 𝕜'] [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜' 𝕜]
    {α : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace 𝕜' X]
    [IsScalarTower 𝕜' 𝕜 X] (S : ConformableC0Semigroup 𝕜 α X) :
    IsAlphaTopologicallyTransitive (S.restrictScalars 𝕜') ↔
      IsAlphaTopologicallyTransitive S := by
  simp only [isAlphaTopologicallyTransitive_iff]
  refine forall₂_congr fun U₁ _ ↦ forall₄_congr fun _ _ _ _ ↦ exists_congr fun t ↦ ?_
  have h : (S.restrictScalars 𝕜' t : X → X) = S t :=
    funext fun x ↦ ConformableC0Semigroup.restrictScalars_apply 𝕜' S t x
  rw [h]

private lemma tendsto_clockNNReal_atTop {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (clockNNReal hα) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨clockInvNNReal hα B, fun t ht ↦ ?_⟩
  change (B : ℝ) ≤ conformableClock α (t : ℝ)
  rw [← conformableClock_conformableClockInv hα (NNReal.coe_nonneg B)]
  exact (conformableClock_strictMonoOn hα).monotoneOn
    (conformableClockInv_nonneg hα B.2) t.2 ht

private lemma tendsto_clockInvNNReal_atTop {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (clockInvNNReal hα) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨clockNNReal hα B, fun s hs ↦ ?_⟩
  change (B : ℝ) ≤ conformableClockInv α (s : ℝ)
  by_contra hlt; push Not at hlt
  have hle : conformableClock α (B : ℝ) ≤ conformableClock α (conformableClockInv α (s : ℝ)) := by
    rw [conformableClock_conformableClockInv hα (NNReal.coe_nonneg s)]; exact hs
  exact not_lt_of_ge hle ((conformableClock_strictMonoOn hα)
    (conformableClockInv_nonneg hα s.2) B.2 hlt)

/-- **Invariance of orbits (Lemma 2, L923–926)**:
$\{S(t)x : t \ge 0\} = \{U(s)x : s \ge 0\}$. -/
theorem alphaOrbit_eq_classicalOrbit
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℝ α X) (x : X) :
    alphaOrbit S x = classicalOrbit (toClassicalSemigroup hα S) x := by
  ext y; simp only [mem_alphaOrbit_iff, mem_classicalOrbit_iff, toClassicalSemigroup_apply]
  refine ⟨?_, fun ⟨s, hs⟩ ↦ ⟨clockInvNNReal hα s, hs⟩⟩
  rintro ⟨t, rfl⟩; refine ⟨clockNNReal hα t, ?_⟩
  change S (clockInvNNReal hα (clockNNReal hα t)) x = S t x
  rw [clockInvNNReal_clockNNReal hα t]

/-- **Invariance of the stable set (Lemma 2, L907)**: $X_0^\alpha = X_0$. -/
theorem alphaStableSet_eq_classicalStableSet
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℝ α X) :
    alphaStableSet S = classicalStableSet (toClassicalSemigroup hα S) := by
  ext x; simp only [mem_alphaStableSet_iff, mem_classicalStableSet_iff, toClassicalSemigroup_apply]
  refine ⟨fun h ↦ h.comp (tendsto_clockInvNNReal_atTop hα), fun h ↦ ?_⟩
  refine (h.comp (tendsto_clockNNReal_atTop hα)).congr fun t ↦ ?_
  simp only [Function.comp_apply]
  change S (clockInvNNReal hα (clockNNReal hα t)) x = S t x
  rw [clockInvNNReal_clockNNReal hα t]

/-- **Invariance of the escape set (Lemma 2, L908)**:
$X_\infty^\alpha = X_\infty$. -/
theorem alphaEscapeSet_eq_classicalEscapeSet
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℝ α X) :
    alphaEscapeSet S = classicalEscapeSet (toClassicalSemigroup hα S) := by
  ext x; simp only [mem_alphaEscapeSet_iff, mem_classicalEscapeSet_iff, toClassicalSemigroup_apply]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨y, t, ht, hy, hSty⟩ := h ε hε
    refine ⟨y, clockNNReal hα t, (clockNNReal_pos_iff hα t).mpr ht, hy, ?_⟩
    change ‖S (clockInvNNReal hα (clockNNReal hα t)) y - x‖ < ε
    rwa [clockInvNNReal_clockNNReal hα t]
  · obtain ⟨y, s, hs, hy, hUsy⟩ := h ε hε
    exact ⟨y, clockInvNNReal hα s, (clockInvNNReal_pos_iff hα s).mpr hs, hy, hUsy⟩

/-- **Invariance of periodic points (Lemma 2, L909)**: $X_p^\alpha = X_p$. -/
theorem alphaPeriodicPts_eq_classicalPeriodicPts
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℝ α X) :
    alphaPeriodicPts S = classicalPeriodicPts (toClassicalSemigroup hα S) := by
  ext x; simp only [mem_alphaPeriodicPts_iff, mem_classicalPeriodicPts_iff,
    toClassicalSemigroup_apply]
  refine ⟨?_, fun ⟨s, hs, hsx⟩ ↦ ⟨clockInvNNReal hα s, (clockInvNNReal_pos_iff hα s).mpr hs, hsx⟩⟩
  rintro ⟨t, ht, htx⟩; refine ⟨clockNNReal hα t, (clockNNReal_pos_iff hα t).mpr ht, ?_⟩
  change S (clockInvNNReal hα (clockNNReal hα t)) x = x
  rwa [clockInvNNReal_clockNNReal hα t]

/-- **Invariance of hypercyclicity (Lemma 2, L913–914)**:
$S$ is $\alpha$-hypercyclic iff $U = \mathrm{toClassicalSemigroup}(S)$ is hypercyclic. -/
theorem isAlphaHypercyclic_iff_isClassicalHypercyclic
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℝ α X) :
    IsAlphaHypercyclic S ↔ IsClassicalHypercyclic (toClassicalSemigroup hα S) := by
  simp only [isAlphaHypercyclic_iff, isClassicalHypercyclic_iff,
    isAlphaHypercyclicVector_iff, isClassicalHypercyclicVector_iff,
    alphaOrbit_eq_classicalOrbit hα S]

/-- **Invariance of chaos (Lemma 2, L913–914)**:
$S$ is $\alpha$-chaotic iff $U = \mathrm{toClassicalSemigroup}(S)$ is chaotic. -/
theorem isAlphaChaotic_iff_isClassicalChaotic
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℝ α X) :
    IsAlphaChaotic S ↔ IsClassicalChaotic (toClassicalSemigroup hα S) := by
  simp only [isAlphaChaotic_iff, isClassicalChaotic_iff,
    isAlphaHypercyclic_iff_isClassicalHypercyclic hα S,
    alphaPeriodicPts_eq_classicalPeriodicPts hα S]

/-- **Invariance of topological transitivity (`Confshyon.tex`, L993–994)**:
$S$ is $\alpha$-topologically transitive iff $U = \mathrm{toClassicalSemigroup}(S)$ is
topologically transitive. -/
theorem isAlphaTopologicallyTransitive_iff_isClassicalTopologicallyTransitive
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℝ α X) :
    IsAlphaTopologicallyTransitive S ↔
      IsClassicalTopologicallyTransitive (toClassicalSemigroup hα S) := by
  simp only [isAlphaTopologicallyTransitive_iff, isClassicalTopologicallyTransitive_iff,
    toClassicalSemigroup_apply]
  refine forall₂_congr fun U₁ _ ↦ forall₄_congr fun _ _ _ _ ↦ ⟨?_, fun ⟨s, hs⟩ ↦
    ⟨clockInvNNReal hα s, hs⟩⟩
  rintro ⟨t, ht⟩; refine ⟨clockNNReal hα t, ?_⟩
  change (S (clockInvNNReal hα (clockNNReal hα t)) '' U₁ ∩ _).Nonempty
  rwa [clockInvNNReal_clockNNReal hα t]

private lemma conformablePow_rpow {α : ℝ} (hα : 0 < α) (t : ℝ≥0) :
    conformablePow α ⟨(t : ℝ) ^ α, Real.rpow_nonneg t.2 α⟩ = t :=
  Subtype.ext (rpow_alpha_inv_alpha hα t.2)

private lemma norm_apply_le_of_le {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {α : ℝ} (hα : 0 < α) {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (S : ConformableC0Semigroup 𝕜 α X) (x : X) (t₁ : ℝ≥0) :
    ∃ C : ℝ, ∀ t : ℝ≥0, t ≤ t₁ → ‖S t x‖ ≤ C := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp (S.continuousAt_zero_tendsto x) 1 one_pos
  set r₀ : ℝ := δ ^ α
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hδ_pos α
  set r₀_nn : ℝ≥0 := ⟨r₀, hr₀_pos.le⟩
  set L : ℝ := max ‖S (conformablePow α r₀_nn)‖ 1
  have hL1 : 1 ≤ L := le_max_right _ _
  have hbound : ∀ (k : ℕ) (r : ℝ≥0), (r : ℝ) < ((k : ℝ) + 1) * r₀ →
      ‖S (conformablePow α r) x‖ ≤ L ^ k * (1 + ‖x‖) := by
    intro k
    induction k with
    | zero =>
      intro r hr
      have hr' : (r : ℝ) < r₀ := by simpa using hr
      have hpow : (conformablePow α r : ℝ) < δ := by
        rw [coe_conformablePow, ← rpow_alpha_inv_alpha hα hδ_pos.le]
        exact Real.rpow_lt_rpow r.2 hr' (one_div_pos.mpr hα)
      have hdist : dist (conformablePow α r) 0 < δ := by
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero,
          abs_of_nonneg (NNReal.coe_nonneg (conformablePow α r))]
        exact hpow
      have h1 := hδ hdist
      rw [dist_eq_norm] at h1
      have hle : ‖S (conformablePow α r) x‖ ≤ 1 + ‖x‖ := by
        linarith [norm_sub_norm_le (S (conformablePow α r) x) x]
      simpa only [pow_zero, one_mul] using hle
    | succ k ih =>
      intro r hr
      by_cases hk : (r : ℝ) < ((k : ℝ) + 1) * r₀
      · exact (ih r hk).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hL1 (Nat.le_succ k)) (by positivity))
      · push Not at hk
        have hr₀_le : r₀_nn ≤ r := by change r₀ ≤ (r : ℝ); nlinarith [Nat.cast_nonneg (α := ℝ) k]
        have hsub_lt : ((r - r₀_nn : ℝ≥0) : ℝ) < ((k : ℝ) + 1) * r₀ := by
          rw [NNReal.coe_sub hr₀_le]
          change (r : ℝ) - r₀ < ((k : ℝ) + 1) * r₀
          have hrc : (r : ℝ) < ((k : ℝ) + 1 + 1) * r₀ := by exact_mod_cast hr
          linarith
        have hadd_eq : conformablePow α r = conformableAdd α r₀_nn (r - r₀_nn) := by
          rw [conformableAdd_def, add_tsub_cancel_of_le hr₀_le]
        rw [hadd_eq, ← S.toConformableSemigroup_apply,
          S.toConformableSemigroup.map_conformable_add_apply, S.toConformableSemigroup_apply,
          S.toConformableSemigroup_apply]
        calc
          ‖S (conformablePow α r₀_nn) (S (conformablePow α (r - r₀_nn)) x)‖
              ≤ ‖S (conformablePow α r₀_nn)‖ * ‖S (conformablePow α (r - r₀_nn)) x‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ L * (L ^ k * (1 + ‖x‖)) :=
            mul_le_mul (le_max_left _ _) (ih _ hsub_lt) (norm_nonneg _) (by positivity)
          _ = L ^ (k + 1) * (1 + ‖x‖) := by ring
  obtain ⟨k, hk⟩ := exists_nat_gt ((t₁ : ℝ) ^ α / r₀)
  refine ⟨L ^ k * (1 + ‖x‖), fun t ht ↦ ?_⟩
  set r : ℝ≥0 := ⟨(t : ℝ) ^ α, Real.rpow_nonneg t.2 α⟩
  have hr_lt : (r : ℝ) < ((k : ℝ) + 1) * r₀ := by
    have h1 : (r : ℝ) ≤ (t₁ : ℝ) ^ α := Real.rpow_le_rpow t.2 ht hα.le
    have h2 : (t₁ : ℝ) ^ α < (k : ℝ) * r₀ := (div_lt_iff₀ hr₀_pos).mp hk
    linarith
  have hres := hbound k r hr_lt
  rwa [conformablePow_rpow hα t] at hres

/-- Every $\alpha$-hypercyclic $C_0$-$\alpha$-semigroup ($\alpha > 0$) is $\alpha$-topologically
transitive (`Confshyon.tex`, L993–994). -/
theorem IsAlphaHypercyclic.isAlphaTopologicallyTransitive
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] {α : ℝ} (hα : 0 < α)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {S : ConformableC0Semigroup 𝕜 α X} (hS : IsAlphaHypercyclic S) :
    IsAlphaTopologicallyTransitive S := by
  obtain ⟨x, hx⟩ := hS
  rw [isAlphaHypercyclicVector_iff] at hx
  have hcomm : ∀ (t₁ t₂ : ℝ≥0) (y : X), S t₁ (S t₂ y) = S t₂ (S t₁ y) := fun t₁ t₂ y ↦ by
    let r₁ : ℝ≥0 := ⟨(t₁ : ℝ) ^ α, Real.rpow_nonneg t₁.2 α⟩
    let r₂ : ℝ≥0 := ⟨(t₂ : ℝ) ^ α, Real.rpow_nonneg t₂.2 α⟩
    have h1 : S (conformableAdd α r₁ r₂) y = S t₁ (S t₂ y) := by
      rw [← S.toConformableSemigroup_apply, S.toConformableSemigroup.map_conformable_add_apply,
        S.toConformableSemigroup_apply, S.toConformableSemigroup_apply,
        conformablePow_rpow hα t₁, conformablePow_rpow hα t₂]
    have h2 : S (conformableAdd α r₂ r₁) y = S t₂ (S t₁ y) := by
      rw [← S.toConformableSemigroup_apply, S.toConformableSemigroup.map_conformable_add_apply,
        S.toConformableSemigroup_apply, S.toConformableSemigroup_apply,
        conformablePow_rpow hα t₁, conformablePow_rpow hα t₂]
    rw [← h1, ← h2, conformableAdd_def, add_comm, ← conformableAdd_def]
  have hdense : ∀ t₁ : ℝ≥0, Dense (Set.range (S t₁)) := fun t₁ ↦ by
    by_contra hnd
    let M : Submodule 𝕜 X := (LinearMap.range (S t₁ : X →ₗ[𝕜] X)).topologicalClosure
    have hnot : ¬ ∀ w : X, w ∈ M := fun hall ↦ hnd (by
      rw [dense_iff_closure_eq]
      change closure (LinearMap.range (S t₁ : X →ₗ[𝕜] X) : Set X) = Set.univ
      rw [← Submodule.topologicalClosure_coe]
      exact Set.eq_univ_of_forall hall)
    obtain ⟨w, hwM⟩ := not_forall.mp hnot
    have hw_ne : w ≠ 0 := fun h0 ↦ hwM (h0 ▸ M.zero_mem)
    obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
    have hc_ne : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hc)
    obtain ⟨C, hC⟩ := norm_apply_le_of_le hα S x t₁
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((C + 1) / ‖w‖) hc
    have hn' : C + 1 < ‖c‖ ^ n * ‖w‖ := (div_lt_iff₀ (norm_pos_iff.mpr hw_ne)).mp hn
    let V : Set X := Metric.ball (c ^ n • w) 1 ∩ (M : Set X)ᶜ
    have hV_open : IsOpen V :=
      Metric.isOpen_ball.inter (Submodule.isClosed_topologicalClosure _).isOpen_compl
    have hcw_notMem : c ^ n • w ∉ M := fun hmem ↦
      hwM (by simpa [pow_ne_zero n hc_ne] using M.smul_mem (c ^ n)⁻¹ hmem)
    obtain ⟨_, ⟨hs_ball, hs_notM⟩, s, rfl⟩ :=
      hx.inter_open_nonempty V hV_open ⟨c ^ n • w, Metric.mem_ball_self zero_lt_one, hcw_notMem⟩
    have hst₁ : s < t₁ := by
      by_contra hle; push Not at hle
      let r₁ : ℝ≥0 := ⟨(t₁ : ℝ) ^ α, Real.rpow_nonneg t₁.2 α⟩
      let r₂ : ℝ≥0 := ⟨(s : ℝ) ^ α, Real.rpow_nonneg s.2 α⟩
      have hr₁₂ : r₁ ≤ r₂ := Real.rpow_le_rpow t₁.2 hle hα.le
      have hs_eq : s = conformableAdd α r₁ (r₂ - r₁) := by
        rw [conformableAdd_def, add_tsub_cancel_of_le hr₁₂, conformablePow_rpow hα s]
      have hmem : S s x ∈ M := by
        rw [hs_eq, ← S.toConformableSemigroup_apply,
          S.toConformableSemigroup.map_conformable_add_apply, S.toConformableSemigroup_apply,
          S.toConformableSemigroup_apply, conformablePow_rpow hα t₁]
        exact Submodule.le_topologicalClosure _ ⟨S (conformablePow α (r₂ - r₁)) x, rfl⟩
      exact hs_notM hmem
    have hnorm1 : ‖c ^ n • w‖ - ‖S s x‖ < 1 := by
      calc ‖c ^ n • w‖ - ‖S s x‖ ≤ ‖c ^ n • w - S s x‖ := norm_sub_norm_le _ _
        _ = dist (S s x) (c ^ n • w) := by rw [dist_comm, dist_eq_norm]
        _ < 1 := hs_ball
    rw [norm_smul, norm_pow] at hnorm1
    linarith [hC s hst₁.le]
  intro U₁ U₂ hU₁ hU₁_ne hU₂ hU₂_ne
  obtain ⟨_, ht₁, t₁, rfl⟩ := hx.inter_open_nonempty U₁ hU₁ hU₁_ne
  obtain ⟨_, hyU₂, z, rfl⟩ := (hdense t₁).inter_open_nonempty U₂ hU₂ hU₂_ne
  obtain ⟨_, ht₂, t₂, rfl⟩ :=
    hx.inter_open_nonempty (S t₁ ⁻¹' U₂) (hU₂.preimage (S t₁).continuous) ⟨z, hyU₂⟩
  refine ⟨t₂, S t₁ (S t₂ x), ⟨S t₁ x, ht₁, (hcomm t₁ t₂ x).symm⟩, ht₂⟩

end AlphaHypercyclicityAndChaos

/-! ### 2. Desch–Schappacher–Webb Chaos Criterion for $C_0$-$\alpha$-Semigroups -/

section DeschSchappacherWebb

private lemma complexLinearOperator_apply_of_eigenvec
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) (hU_C : U.IsComplexLinear)
    {v : X} {lam : ℂ} (hv : v ∈ (U.complexGenerator hU_C).domain)
    (heig : U.complexGenerator hU_C ⟨v, hv⟩ = lam • v) (s : ℝ≥0) :
    U.complexLinearOperator hU_C s v = Complex.exp (lam * (s : ℝ)) • v := by
  have hv_dom : v ∈ U.domain := (U.mem_complexDomain_iff hU_C v).mp
    (by rwa [← U.complexGenerator_domain hU_C])
  have hv_gen : U.generator ⟨v, by rw [U.generator_domain]; exact hv_dom⟩ = lam • v := by
    simpa only [U.complexGenerator_apply hU_C] using heig
  let c : ℝ → ℂ := fun t ↦ Complex.exp (-lam * (t : ℝ))
  let u : ℝ → X := fun t ↦ U.realOperator t v
  let f : ℝ → X := fun t ↦ c t • u t
  have hf_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f 0 (Set.Ici (0 : ℝ)) t := fun t ht ↦ by
    have hc1 : HasDerivAt (fun r : ℝ ↦ -lam * (r : ℝ)) (-lam) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-lam)
    have hc2 : HasDerivWithinAt c (Complex.exp (-lam * (t : ℝ)) * (-lam)) (Set.Ici (0 : ℝ)) t :=
      (Complex.hasDerivAt_exp (-lam * (t : ℝ)) |>.comp t hc1).hasDerivWithinAt
    have hu1 : HasDerivWithinAt u (U.realOperator t (lam • v)) (Set.Ici (0 : ℝ)) t := by
      have hd := U.realOperator_hasDerivWithinAt_Ici ⟨v, hv_dom⟩ ht
      rwa [U.realOperator_generator_map ⟨v, hv_dom⟩, hv_gen] at hd
    have hu2 : HasDerivWithinAt u (lam • u t) (Set.Ici (0 : ℝ)) t := by
      simpa only [u, hU_C.realOperator_map_smul t lam v] using hu1
    have hsmul := hc2.smul hu2
    have hzero : c t • (lam • u t) + (Complex.exp (-lam * (t : ℝ)) * (-lam)) • u t = 0 := by
      dsimp only [c]; rw [smul_smul, ← add_smul, show Complex.exp (-lam * (t : ℝ)) * lam +
        Complex.exp (-lam * (t : ℝ)) * (-lam) = 0 from by ring, zero_smul]
    rwa [hzero] at hsmul
  have hf_const : f (s : ℝ) = f 0 :=
    (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hf_deriv t ht).differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hf_deriv t ht).hasFDerivWithinAt.fderivWithin
          ((uniqueDiffOn_convex (convex_Ici (0 : ℝ)) ⟨1, by simp⟩) t ht)]; simp)
      s.2 (Set.mem_Ici.mpr le_rfl)
  have hf0 : f 0 = v := by simp [f, c, u]
  rw [hf0] at hf_const
  calc
    U.complexLinearOperator hU_C s v = U.realOperator (s : ℝ) v := by
      rw [U.complexLinearOperator_apply hU_C, U.realOperator_coe]
    _ = (Complex.exp (lam * (s : ℝ)) * Complex.exp (-lam * (s : ℝ))) •
          U.realOperator (s : ℝ) v := by
      rw [← Complex.exp_add, show lam * (s : ℝ) + -lam * (s : ℝ) = 0 from by ring,
        Complex.exp_zero, one_smul]
    _ = Complex.exp (lam * (s : ℝ)) • v := by rw [mul_smul]; exact congrArg _ hf_const

private lemma dense_span_of_accPt_in_open
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {V : Set ℂ} (hV_conn : IsPreconnected V) (x : ℂ → X)
    (hx_an : ∀ phi : X →L[ℂ] ℂ, AnalyticOnNhd ℂ (fun lam ↦ phi (x lam)) V)
    (hx_tot : ∀ phi : X →L[ℂ] ℂ, (∀ lam ∈ V, phi (x lam) = 0) → phi = 0)
    (W : Set ℂ) {μ₀ : ℂ} (hμ₀V : μ₀ ∈ V)
    (hacc : ∃ᶠ lam in nhdsWithin μ₀ {μ₀}ᶜ, lam ∈ W) :
    Dense (Submodule.span ℂ (x '' W) : Set X) := by
  let M : Submodule ℂ X := Submodule.span ℂ (x '' W)
  rw [Dense]; intro z; by_contra hz
  let Mc : Submodule ℂ X := M.topologicalClosure
  have hmk_ne : Mc.mkQL z ≠ 0 := fun h0 ↦ hz ((Submodule.Quotient.mk_eq_zero Mc).mp h0)
  have hnorm_ne : ‖Mc.mkQL z‖ ≠ 0 :=
    (@norm_ne_zero_iff _
      (@Submodule.Quotient.normedAddCommGroup _ _ _ _ _ Mc
        M.isClosed_topologicalClosure).toNormedAddGroup
      (Mc.mkQL z)).mpr hmk_ne
  obtain ⟨ψ, _, hψ_eq⟩ := exists_dual_vector ℂ (Mc.mkQL z) hnorm_ne
  let phi : X →L[ℂ] ℂ := ψ.comp Mc.mkQL
  have hphi_z : phi z ≠ 0 := by
    change ψ (Mc.mkQL z) ≠ 0; rw [hψ_eq]; exact Complex.ofReal_ne_zero.mpr hnorm_ne
  have hphi_W : ∀ lam ∈ W, phi (x lam) = 0 := fun lam hlam ↦ by
    have hmem : x lam ∈ M := Submodule.subset_span ⟨lam, hlam, rfl⟩
    simp [phi, (Submodule.Quotient.mk_eq_zero Mc).mpr (M.le_topologicalClosure hmem)]
  have heqOn := (hx_an phi).eqOn_zero_of_preconnected_of_frequently_eq_zero hV_conn hμ₀V
    (hacc.mono fun lam hlam ↦ hphi_W lam hlam)
  exact hphi_z (by simp [hx_tot phi fun lam hlam ↦ heqOn hlam])

private lemma dense_span_of_isOpen_nonempty
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {V : Set ℂ} (hV_conn : IsPreconnected V) (x : ℂ → X)
    (hx_an : ∀ phi : X →L[ℂ] ℂ, AnalyticOnNhd ℂ (fun lam ↦ phi (x lam)) V)
    (hx_tot : ∀ phi : X →L[ℂ] ℂ, (∀ lam ∈ V, phi (x lam) = 0) → phi = 0)
    {W : Set ℂ} (hW_open : IsOpen W) (hWV : W ⊆ V) (hW_ne : W.Nonempty) :
    Dense (Submodule.span ℂ (x '' W) : Set X) := by
  obtain ⟨μ₀, hμ₀W⟩ := hW_ne
  exact dense_span_of_accPt_in_open hV_conn x hx_an hx_tot W (hWV hμ₀W)
    (Filter.Eventually.frequently (nhdsWithin_le_nhds (hW_open.mem_nhds hμ₀W)))

private lemma complexLinearOperator_iterate_eq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) (hU_C : U.IsComplexLinear)
    (s₀ : ℝ≥0) (n : ℕ) (y : X) :
    (⇑(U.complexLinearOperator hU_C s₀))^[n] y = U (n • s₀) y := by
  induction n generalizing y with
  | zero => simp [U.map_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, U.complexLinearOperator_apply hU_C,
      succ_nsmul, U.map_add, ContinuousLinearMap.comp_apply]

/-- **Classical Desch–Schappacher–Webb Chaos Criterion (`Confshyon.tex`, L982–985)**:
let $U$ be a complex-linear $C_0$-semigroup on a separable complex Banach space $X$ with
generator $B$. If there exist a connected open set $V \subseteq \mathbb{C}$ meeting $i\mathbb{R}$
and an analytic eigenvector family $x_\lambda \in D(B) \setminus \{0\}$ ($\lambda \in V$) whose
linear span is total, then $U$ is chaotic. -/
theorem desch_schappacher_webb_classical
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) (hU_C : U.IsComplexLinear)
    {V : Set ℂ} (hV_open : IsOpen V) (hV_conn : IsPreconnected V)
    (hV_im : (V ∩ {z : ℂ | z.re = 0}).Nonempty)
    (x : ℂ → X)
    (hx_eig : ∀ lam ∈ V, ∃ hx : x lam ∈ (U.complexGenerator hU_C).domain,
      x lam ≠ 0 ∧ U.complexGenerator hU_C ⟨x lam, hx⟩ = lam • x lam)
    (hx_an : ∀ phi : X →L[ℂ] ℂ, AnalyticOnNhd ℂ (fun lam ↦ phi (x lam)) V)
    (hx_tot : ∀ phi : X →L[ℂ] ℂ, (∀ lam ∈ V, phi (x lam) = 0) → phi = 0) :
    IsClassicalChaotic U := by
  obtain ⟨lam₀, hlam₀V, hlam₀_re⟩ := hV_im
  change lam₀.re = 0 at hlam₀_re
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hV_open lam₀ hlam₀V
  let s₀ : ℝ≥0 := ⟨Real.pi / (2 * r), by positivity⟩
  have hs₀_pos : (0 : ℝ≥0) < s₀ := by change (0 : ℝ) < Real.pi / (2 * r); positivity
  let T : X →L[ℂ] X := U.complexLinearOperator hU_C s₀
  have hT_eig : ∀ lam ∈ V, T (x lam) = Complex.exp (lam * (s₀ : ℝ)) • x lam := fun lam hlam ↦
    complexLinearOperator_apply_of_eigenvec U hU_C (hx_eig lam hlam).choose
      (hx_eig lam hlam).choose_spec.2 s₀
  have h_lt : Dense (Submodule.span ℂ {v : X | ∃ μ : ℂ, ‖μ‖ < 1 ∧ T v = μ • v} : Set X) := by
    have hmu : lam₀ - (r / 2 : ℝ) ∈ {lam ∈ Metric.ball lam₀ r | lam.re < 0} := ⟨by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]; linarith, by simp [hlam₀_re]; linarith⟩
    refine (dense_span_of_isOpen_nonempty hV_conn x hx_an hx_tot
      (Metric.isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const))
      (fun _ h ↦ hball_sub h.1) ⟨_, hmu⟩).mono
      (SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_))
    rintro _ ⟨lam, ⟨hball, hre⟩, rfl⟩
    refine ⟨Complex.exp (lam * (s₀ : ℝ)), ?_, hT_eig lam (hball_sub hball)⟩
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_neg_of_neg_of_pos hre hs₀_pos
  have h_gt : Dense (Submodule.span ℂ {v : X | ∃ μ : ℂ, 1 < ‖μ‖ ∧ T v = μ • v} : Set X) := by
    have hmu : lam₀ + (r / 2 : ℝ) ∈ {lam ∈ Metric.ball lam₀ r | 0 < lam.re} := ⟨by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]; linarith, by simp [hlam₀_re]; linarith⟩
    refine (dense_span_of_isOpen_nonempty hV_conn x hx_an hx_tot
      (Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re))
      (fun _ h ↦ hball_sub h.1) ⟨_, hmu⟩).mono
      (SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_))
    rintro _ ⟨lam, ⟨hball, hre⟩, rfl⟩
    refine ⟨Complex.exp (lam * (s₀ : ℝ)), ?_, hT_eig lam (hball_sub hball)⟩
    rw [Complex.norm_exp, Real.one_lt_exp_iff]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos hre hs₀_pos
  have h_rot : Dense (Submodule.span ℂ
      {v : X | ∃ q : ℚ, T v = Complex.exp ((q : ℂ) * Real.pi * Complex.I) • v} : Set X) := by
    let Wrot : Set ℂ :=
      {lam ∈ Metric.ball lam₀ r | ∃ q : ℚ, lam * (s₀ : ℝ) = (q : ℂ) * Real.pi * Complex.I}
    let θ₀ : ℝ := lam₀.im * (s₀ : ℝ) / Real.pi
    have hs₀_ne : (s₀ : ℝ) ≠ 0 := ne_of_gt hs₀_pos
    have hlam₀_eq : lam₀ = ((θ₀ * Real.pi / (s₀ : ℝ) : ℝ) : ℂ) * Complex.I := by
      have hθ : θ₀ * Real.pi / (s₀ : ℝ) = lam₀.im := by
        dsimp only [θ₀]; field_simp [Real.pi_ne_zero, hs₀_ne]
      rw [hθ]; apply Complex.ext <;> simp [hlam₀_re]
    have hq_exists : ∀ k : ℕ, ∃ q : ℚ,
        θ₀ < (q : ℝ) ∧ (q : ℝ) < θ₀ + 1 / (2 * ((k : ℝ) + 1)) := fun k ↦
      Rat.denseRange_cast.exists_mem_open isOpen_Ioo
        (Set.nonempty_Ioo.mpr (by linarith [show (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) by positivity]))
    let qseq : ℕ → ℚ := fun k ↦ (hq_exists k).choose
    let a : ℕ → ℂ := fun k ↦ (((qseq k : ℝ) * Real.pi / (s₀ : ℝ) : ℝ) : ℂ) * Complex.I
    have ha_norm : ∀ k : ℕ, ‖a k - lam₀‖ = ((qseq k : ℝ) - θ₀) * 2 * r := fun k ↦ by
      have hq_gt : θ₀ < (qseq k : ℝ) := (hq_exists k).choose_spec.1
      have hreal : (qseq k : ℝ) * Real.pi / (s₀ : ℝ) - θ₀ * Real.pi / (s₀ : ℝ) =
          ((qseq k : ℝ) - θ₀) * 2 * r := by
        change (qseq k : ℝ) * Real.pi / (Real.pi / (2 * r)) -
          θ₀ * Real.pi / (Real.pi / (2 * r)) = ((qseq k : ℝ) - θ₀) * 2 * r
        field_simp [Real.pi_ne_zero]
      have hdiff : a k - lam₀ = ((((qseq k : ℝ) - θ₀) * 2 * r : ℝ) : ℂ) * Complex.I := by
        dsimp only [a]; rw [hlam₀_eq, ← sub_mul, ← Complex.ofReal_sub, hreal]
      rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by nlinarith)]
    have ha_W : ∀ k : ℕ, a k ∈ Wrot := fun k ↦ by
      have hq_gt : θ₀ < (qseq k : ℝ) := (hq_exists k).choose_spec.1
      have hq_lt : (qseq k : ℝ) < θ₀ + 1 / (2 * ((k : ℝ) + 1)) := (hq_exists k).choose_spec.2
      refine ⟨?_, qseq k, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, ha_norm k]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have h1 : ((qseq k : ℝ) - θ₀) * 2 * r < r / ((k : ℝ) + 1) := by
          have := mul_lt_mul_of_pos_right (sub_lt_iff_lt_add'.mpr hq_lt) (by positivity : 0 < 2 * r)
          convert this using 1 <;> field_simp
        exact h1.trans_le (div_le_self hr_pos.le hk1)
      · push_cast [a]
        have hs₀_c : ((s₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs₀_ne
        field_simp [hs₀_c]
    have ha_ne : ∀ k : ℕ, a k ≠ lam₀ := fun k hk ↦ by
      have hq_gt : θ₀ < (qseq k : ℝ) := (hq_exists k).choose_spec.1
      have hn := ha_norm k; rw [hk, sub_self, norm_zero] at hn; nlinarith
    have ha_lim : Filter.Tendsto a Filter.atTop (nhds lam₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((tendsto_const_nhds (x := r)).div_atTop
          (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop))
      rw [ha_norm k]
      have hq_lt : (qseq k : ℝ) < θ₀ + 1 / (2 * ((k : ℝ) + 1)) := (hq_exists k).choose_spec.2
      calc ((qseq k : ℝ) - θ₀) * 2 * r ≤ (1 / (2 * ((k : ℝ) + 1))) * 2 * r := by nlinarith
        _ = r / ((k : ℝ) + 1) := by field_simp
    have hacc_rot : ∃ᶠ lam in nhdsWithin lam₀ {lam₀}ᶜ, lam ∈ Wrot :=
      (tendsto_nhdsWithin_iff.mpr ⟨ha_lim, Filter.Eventually.of_forall ha_ne⟩).frequently
        (Filter.Frequently.of_forall ha_W)
    refine (dense_span_of_accPt_in_open hV_conn x hx_an hx_tot Wrot hlam₀V hacc_rot).mono
      (SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_))
    rintro _ ⟨lam, ⟨hball, q, hq⟩, rfl⟩
    exact ⟨q, by rw [hT_eig lam (hball_sub hball), hq]⟩
  have hT_chaos : Dynamics.IsDevaneyChaotic (⇑T) :=
    Dynamics.isDevaneyChaotic_of_dense_span_rat_exp_eigenvectors h_lt h_gt h_rot
  refine ⟨?_, ?_⟩
  · obtain ⟨y₀, hy₀⟩ := Dynamics.isHypercyclic_iff.mp hT_chaos.isHypercyclic
    rw [Dynamics.isHypercyclicVector_iff] at hy₀
    refine ⟨y₀, hy₀.mono ?_⟩
    rintro _ ⟨n, rfl⟩
    exact ⟨n • s₀, (complexLinearOperator_iterate_eq U hU_C s₀ n y₀).symm.trans
      (Dynamics.clm_pow_apply_eq_iterate T n y₀).symm⟩
  · refine hT_chaos.dense_periodicPts.mono ?_
    rintro y ⟨n, hn_pos, hy⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt,
      complexLinearOperator_iterate_eq U hU_C s₀ n y] at hy
    exact ⟨n • s₀, nsmul_pos hs₀_pos hn_pos.ne', hy⟩

/-- **Desch–Schappacher–Webb Criterion for $C_0$-$\alpha$-Semigroups (Theorem 9,
Section 5.3, L963–987)**: let $X$ be a separable complex Banach space, $\alpha > 0$, and $S$ a
complex-linear $C_0$-$\alpha$-semigroup on $X$ with $\alpha$-generator $A$. If there exist a
connected open set $V \subseteq \mathbb{C}$ with $V \cap i\mathbb{R} \ne \emptyset$ and an
analytic eigenvector family $x_\lambda \in D(A) \setminus \{0\}$ ($\lambda \in V$) whose linear
span is total, then $S$ is $\alpha$-chaotic. -/
theorem desch_schappacher_webb_alpha
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℂ α X)
    {V : Set ℂ} (hV_open : IsOpen V) (hV_conn : IsPreconnected V)
    (hV_im : (V ∩ {z : ℂ | z.re = 0}).Nonempty)
    (x : ℂ → X)
    (hx_eig : ∀ lam ∈ V, ∃ hx : x lam ∈ (alphaGenerator S.toConformableSemigroup).domain,
      x lam ≠ 0 ∧ alphaGenerator S.toConformableSemigroup ⟨x lam, hx⟩ = lam • x lam)
    (hx_an : ∀ phi : X →L[ℂ] ℂ, AnalyticOnNhd ℂ (fun lam ↦ phi (x lam)) V)
    (hx_tot : ∀ phi : X →L[ℂ] ℂ, (∀ lam ∈ V, phi (x lam) = 0) → phi = 0) :
    IsAlphaChaotic S := by
  let S_R := S.restrictScalars ℝ
  let U := toClassicalSemigroup hα S_R
  have hU_C : U.IsComplexLinear := toClassicalSemigroup_restrictScalars_isComplexLinear hα S
  have hgen : alphaGenerator S.toConformableSemigroup = U.complexGenerator hU_C :=
    alphaGenerator_eq_complexGenerator hα S
  have hU_chaos : IsClassicalChaotic U := by
    refine desch_schappacher_webb_classical U hU_C hV_open hV_conn hV_im x ?_ hx_an hx_tot
    intro lam hlam
    obtain ⟨hx, hx_ne, heig⟩ := hx_eig lam hlam
    have hx' : x lam ∈ (U.complexGenerator hU_C).domain := by rw [← hgen]; exact hx
    exact ⟨hx', hx_ne, (linearPMap_apply_eq_of_eq hgen hx hx').symm.trans heig⟩
  exact (isAlphaChaotic_restrictScalars_iff ℝ S).mp
    ((isAlphaChaotic_iff_isClassicalChaotic hα S_R).mpr hU_chaos)

/-- **Hypercyclicity consequence of Theorem 9 (L976)**: under the hypotheses of
`desch_schappacher_webb_alpha`, $S$ is $\alpha$-hypercyclic. -/
theorem desch_schappacher_webb_alpha_isAlphaHypercyclic
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℂ α X)
    {V : Set ℂ} (hV_open : IsOpen V) (hV_conn : IsPreconnected V)
    (hV_im : (V ∩ {z : ℂ | z.re = 0}).Nonempty)
    (x : ℂ → X)
    (hx_eig : ∀ lam ∈ V, ∃ hx : x lam ∈ (alphaGenerator S.toConformableSemigroup).domain,
      x lam ≠ 0 ∧ alphaGenerator S.toConformableSemigroup ⟨x lam, hx⟩ = lam • x lam)
    (hx_an : ∀ phi : X →L[ℂ] ℂ, AnalyticOnNhd ℂ (fun lam ↦ phi (x lam)) V)
    (hx_tot : ∀ phi : X →L[ℂ] ℂ, (∀ lam ∈ V, phi (x lam) = 0) → phi = 0) :
    IsAlphaHypercyclic S :=
  (desch_schappacher_webb_alpha hα S hV_open hV_conn hV_im x hx_eig hx_an hx_tot).1

/-- **Topological transitivity consequence of Theorem 9 (L993–994)**: under the
hypotheses of `desch_schappacher_webb_alpha`, $S$ is $\alpha$-topologically transitive. -/
theorem desch_schappacher_webb_alpha_isAlphaTopologicallyTransitive
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℂ α X)
    {V : Set ℂ} (hV_open : IsOpen V) (hV_conn : IsPreconnected V)
    (hV_im : (V ∩ {z : ℂ | z.re = 0}).Nonempty)
    (x : ℂ → X)
    (hx_eig : ∀ lam ∈ V, ∃ hx : x lam ∈ (alphaGenerator S.toConformableSemigroup).domain,
      x lam ≠ 0 ∧ alphaGenerator S.toConformableSemigroup ⟨x lam, hx⟩ = lam • x lam)
    (hx_an : ∀ phi : X →L[ℂ] ℂ, AnalyticOnNhd ℂ (fun lam ↦ phi (x lam)) V)
    (hx_tot : ∀ phi : X →L[ℂ] ℂ, (∀ lam ∈ V, phi (x lam) = 0) → phi = 0) :
    IsAlphaTopologicallyTransitive S :=
  (desch_schappacher_webb_alpha_isAlphaHypercyclic hα S hV_open hV_conn hV_im x
    hx_eig hx_an hx_tot).isAlphaTopologicallyTransitive hα

end DeschSchappacherWebb

end Papers.arxiv_2601_04105
