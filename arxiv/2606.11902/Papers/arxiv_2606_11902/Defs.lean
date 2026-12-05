module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christina Pawlowitsch, Stefan Schrott,
   Daniel Toneian, "Delta-Epsilon-Common Knowledge and Quantitative Agreement Theorems",
   arXiv:2606.11902 (v1), https://arxiv.org/abs/2606.11902. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.MeasurableSpace.NullAugmentation
public import PaperLib.MeasureTheory.MeasurableSpace.SigmaAlgebraMetric
public import PaperLib.Probability.Moments.ConditionalVariance
public import Mathlib.Algebra.Ring.Parity

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Order.Disjointed
import Mathlib.Tactic.FinCases

/-!
# Definitions of Exact and $(\delta, \varepsilon)$-Common Knowledge on Events and Random Variables

This module formalizes the foundational definitions and structural equivalences of exact and
$(\delta, \varepsilon)$-approximate knowledge and common knowledge on events and random variables,
together with weak common $p$-belief and Nielsen's knowledge-set operator, in Lean with standard
axioms.

## Main declarations

- **Exact knowledge on an event**: `KnowsOn`, `CommonKnowledgeOn`, `commonKnowledgeOn_iff_and`,
  `HierCommonKnowledgeOn`, and `AltHierCommonKnowledgeOn`.
- **Approximate knowledge of events**: `NearMem`, `NearSubset`, `NearKnowsOn`,
  `NearCommonKnowledgeOn`, `nearCommonKnowledgeOn_iff_and`, `nearCommonKnowledgeOn_zero_iff`,
  `nearCommonKnowledgeOn_zero_iff_measurableSet`, `HierNearCommonKnowledgeOn`, and
  `AltHierNearCommonKnowledgeOn`.
- **Weak common $p$-belief**: `WeakCommonBeliefOn` and its symmetry and monotonicity API.
- **Complete $\sigma$-algebras and random-variable knowledge**: `IsCompleteSigmaAlgebra`,
  `instIsCompleteSigmaAlgebraAugmentSigma`, `exists_rvKnowsSet`, `rvKnowsSet`,
  `rvKnowsSet_measurableSet`, `rvKnowsSet_measurable_indicator`, `rvKnowsSet_max_ae`,
  `rvCommonKnowledgeSet`, `rvCommonKnowledgeSet_measurableSet`,
  `rvCommonKnowledgeSet_measurable_indicator`, `rvCommonKnowledgeSet_max_ae`, `IsInformedAbout`,
  `isInformedAbout_iff_aestronglyMeasurable`, `isInformedAbout_iff_measurable`, `IsCommonInfo`,
  `isCommonInfo_iff_and`, `IsEpsInformed`, `IsEpsCommonInfo`, `RVNearKnowsOn`,
  `RVNearCommonKnowledgeOn`, `rvNearCommonKnowledgeOn_iff_and`,
  `HierRVNearCommonKnowledgeOn`, and `AltHierRVNearCommonKnowledgeOn`.
- **Non-vacuity benchmark**: `defs_nonvacuity_witness`, instantiating all exact and approximate
  knowledge predicates on a four-point uniform probability space with two non-nested
  $\sigma$-algebras.

## Source correspondence

Source file: `arxiv_version.tex` (`arXiv:2606.11902v1`):

- Section 2.1:
  - Standing completeness assumption: `IsCompleteSigmaAlgebra`,
    `instIsCompleteSigmaAlgebraAugmentSigma`.
  - `\label{def:knowledge_on_B}`: `KnowsOn`.
  - `\label{def:cn}`: `CommonKnowledgeOn`, `commonKnowledgeOn_iff_and`.
  - `\label{def-hierarchical-Lewis}`: `HierCommonKnowledgeOn`.
  - Alternating hierarchical common knowledge: `AltHierCommonKnowledgeOn`.
- Section 3.1:
  - $\delta$-near membership: `NearMem`.
  - $\varepsilon$-near inclusion: `NearSubset`.
  - $(\delta, \varepsilon)$-knowledge and common knowledge on an event: `NearKnowsOn`,
    `NearCommonKnowledgeOn`, `nearCommonKnowledgeOn_zero_iff`.
  - `\label{remark: self-evident}`: `nearCommonKnowledgeOn_iff_and`.
  - Hierarchical and alternating hierarchical $(\delta, \varepsilon)$-common knowledge:
    `HierNearCommonKnowledgeOn`, `AltHierNearCommonKnowledgeOn`.
- Section 3.3:
  - Weak common $p$-belief: `WeakCommonBeliefOn`.
- Section 4.1:
  - `\label{def:understanding2}`: `exists_rvKnowsSet`, `rvKnowsSet`, `rvCommonKnowledgeSet`.
- Section 4.2:
  - `\label{def:informed}`: `IsInformedAbout`, `isInformedAbout_iff_aestronglyMeasurable`,
    `IsCommonInfo`.
  - `\label{remark:common_information}`: `isCommonInfo_iff_and`.
  - `\label{def:common_information}`: `IsEpsInformed`.
  - `\label{def-X-CK}`: `IsEpsCommonInfo`.
- Section 4.3:
  - $(\delta, \varepsilon)$-knowledge of a random variable on an event: `RVNearKnowsOn`.
  - `\label{def-X-deCK}`: `RVNearCommonKnowledgeOn`, `rvNearCommonKnowledgeOn_iff_and`.
  - Hierarchical and alternating hierarchical $(\delta, \varepsilon)$-common knowledge of a
    random variable: `HierRVNearCommonKnowledgeOn`, `AltHierRVNearCommonKnowledgeOn`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology symmDiff

namespace Papers.arxiv_2606_11902

/-! ### Section 2.1: Exact Knowledge on an Event -/

section ExactKnowledge

variable {Ω : Type*}

/-- An event $A$ is known on an event $B$ by a $\sigma$-algebra $G$ if $B$ is $G$-measurable
and $B \subseteq A$. -/
def KnowsOn (G : MeasurableSpace Ω) (A B : Set Ω) : Prop :=
  MeasurableSet[G] B ∧ B ⊆ A

/-- Definitional unfolding of `KnowsOn`. -/
theorem knowsOn_def (G : MeasurableSpace Ω) (A B : Set Ω) :
    KnowsOn G A B = (MeasurableSet[G] B ∧ B ⊆ A) := rfl

/-- Logical characterization of `KnowsOn`. -/
theorem knowsOn_iff (G : MeasurableSpace Ω) (A B : Set Ω) :
    KnowsOn G A B ↔ MeasurableSet[G] B ∧ B ⊆ A := Iff.rfl

/-- The conditioning event $B$ in `KnowsOn G A B` is $G$-measurable. -/
theorem KnowsOn.measurableSet {G : MeasurableSpace Ω} {A B : Set Ω} (h : KnowsOn G A B) :
    MeasurableSet[G] B := h.1

/-- The conditioning event $B$ in `KnowsOn G A B` is a subset of $A$. -/
theorem KnowsOn.subset {G : MeasurableSpace Ω} {A B : Set Ω} (h : KnowsOn G A B) :
    B ⊆ A := h.2

/-- Every $\sigma$-algebra knows any event on the empty set. -/
@[simp]
theorem knowsOn_empty (G : MeasurableSpace Ω) (A : Set Ω) : KnowsOn G A ∅ :=
  ⟨@MeasurableSet.empty Ω G, empty_subset A⟩

/-- Monotonicity of `KnowsOn` in the target event $A$. -/
theorem KnowsOn.mono_left {G : MeasurableSpace Ω} {A₁ A₂ B : Set Ω}
    (h : KnowsOn G A₁ B) (hA : A₁ ⊆ A₂) : KnowsOn G A₂ B := ⟨h.1, h.2.trans hA⟩

/-- Monotonicity of `KnowsOn` in the $\sigma$-algebra $G$. -/
theorem KnowsOn.mono_sigma {G₁ G₂ : MeasurableSpace Ω} {A B : Set Ω}
    (h : KnowsOn G₁ A B) (hG : G₁ ≤ G₂) : KnowsOn G₂ A B := ⟨hG B h.1, h.2⟩

/-- An event $A$ is common knowledge on $B$ between $G_1$ and $G_2$ if $B$ belongs to
$G_1 \sqcap G_2$ and $B \subseteq A$. -/
def CommonKnowledgeOn (G₁ G₂ : MeasurableSpace Ω) (A B : Set Ω) : Prop :=
  MeasurableSet[G₁ ⊓ G₂] B ∧ B ⊆ A

/-- Definitional unfolding of `CommonKnowledgeOn`. -/
theorem commonKnowledgeOn_def (G₁ G₂ : MeasurableSpace Ω) (A B : Set Ω) :
    CommonKnowledgeOn G₁ G₂ A B = (MeasurableSet[G₁ ⊓ G₂] B ∧ B ⊆ A) := rfl

/-- Logical characterization of `CommonKnowledgeOn`. -/
theorem commonKnowledgeOn_iff (G₁ G₂ : MeasurableSpace Ω) (A B : Set Ω) :
    CommonKnowledgeOn G₁ G₂ A B ↔ MeasurableSet[G₁ ⊓ G₂] B ∧ B ⊆ A := Iff.rfl

/-- Common knowledge on $B$ splits into individual knowledge on $B$ for $G_1$ and $G_2$. -/
theorem commonKnowledgeOn_iff_and (G₁ G₂ : MeasurableSpace Ω) (A B : Set Ω) :
    CommonKnowledgeOn G₁ G₂ A B ↔ KnowsOn G₁ A B ∧ KnowsOn G₂ A B := by
  rw [commonKnowledgeOn_iff, MeasurableSpace.measurableSet_inf (m₁ := G₁) (m₂ := G₂),
    knowsOn_iff, knowsOn_iff]
  tauto

/-- Symmetry of `CommonKnowledgeOn` in the two $\sigma$-algebras. -/
theorem commonKnowledgeOn_comm (G₁ G₂ : MeasurableSpace Ω) (A B : Set Ω) :
    CommonKnowledgeOn G₁ G₂ A B ↔ CommonKnowledgeOn G₂ G₁ A B := by
  rw [commonKnowledgeOn_iff_and, commonKnowledgeOn_iff_and, and_comm]

/-- Any event is common knowledge on the empty set. -/
@[simp]
theorem commonKnowledgeOn_empty (G₁ G₂ : MeasurableSpace Ω) (A : Set Ω) :
    CommonKnowledgeOn G₁ G₂ A ∅ :=
  ⟨@MeasurableSet.empty Ω (G₁ ⊓ G₂), empty_subset A⟩

/-- Hierarchical (Lewis-style) common knowledge of $A$ on $B$: there exist decreasing sequences
$(C_n)_{n \in \mathbb{N}}$ and $(D_n)_{n \in \mathbb{N}}$ with $K(G_1, A, C_n)$,
$K(G_2, A, D_n)$, $C_{n+1}, D_{n+1} \subseteq C_n \cap D_n$, and
$B = \bigcap_n (C_n \cap D_n)$. -/
def HierCommonKnowledgeOn (G₁ G₂ : MeasurableSpace Ω) (A B : Set Ω) : Prop :=
  ∃ C D : ℕ → Set Ω,
    (∀ n, KnowsOn G₁ A (C n) ∧ KnowsOn G₂ A (D n)) ∧
    (∀ n, C (n + 1) ⊆ C n ∩ D n ∧ D (n + 1) ⊆ C n ∩ D n) ∧
    B = ⋂ n, C n ∩ D n

/-- Definitional unfolding of `HierCommonKnowledgeOn`. -/
theorem hierCommonKnowledgeOn_def (G₁ G₂ : MeasurableSpace Ω) (A B : Set Ω) :
    HierCommonKnowledgeOn G₁ G₂ A B =
      (∃ C D : ℕ → Set Ω,
        (∀ n, KnowsOn G₁ A (C n) ∧ KnowsOn G₂ A (D n)) ∧
        (∀ n, C (n + 1) ⊆ C n ∩ D n ∧ D (n + 1) ⊆ C n ∩ D n) ∧
        B = ⋂ n, C n ∩ D n) := rfl

/-- Alternating hierarchical (Aumann-style) common knowledge of $A$ on $B$: there exists an
antitone sequence $(S_n)_{n \in \mathbb{N}}$ with $B = \bigcap_n S_n$, $K(G_1, A, S_n)$ for
odd $n$, and $K(G_2, A, S_n)$ for even $n$. -/
def AltHierCommonKnowledgeOn (G₁ G₂ : MeasurableSpace Ω) (A B : Set Ω) : Prop :=
  ∃ S : ℕ → Set Ω,
    B = ⋂ n, S n ∧
    (∀ i j, j < i → S i ⊆ S j) ∧
    (∀ n, Odd n → KnowsOn G₁ A (S n)) ∧
    (∀ n, Even n → KnowsOn G₂ A (S n))

/-- Definitional unfolding of `AltHierCommonKnowledgeOn`. -/
theorem altHierCommonKnowledgeOn_def (G₁ G₂ : MeasurableSpace Ω) (A B : Set Ω) :
    AltHierCommonKnowledgeOn G₁ G₂ A B =
      (∃ S : ℕ → Set Ω,
        B = ⋂ n, S n ∧
        (∀ i j, j < i → S i ⊆ S j) ∧
        (∀ n, Odd n → KnowsOn G₁ A (S n)) ∧
        (∀ n, Even n → KnowsOn G₂ A (S n))) := rfl

end ExactKnowledge

/-! ### Section 3.1: Approximate Knowledge of Events -/

section ApproximateEventKnowledge

/-- An event $B$ is $\delta$-nearly in a $\sigma$-algebra $G$ under $\mu$ if there exists
$G' \in G$ such that $\mu_{\mathrm{real}}(B \triangle G') \le \mu_{\mathrm{real}}(B)\,\delta$. -/
def NearMem {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω) (G : MeasurableSpace Ω)
    (δ : ℝ) (B : Set Ω) : Prop :=
  ∃ G', MeasurableSet[G] G' ∧ @Measure.real Ω m₀ μ (B ∆ G') ≤ @Measure.real Ω m₀ μ B * δ

/-- Definitional unfolding of `NearMem`. -/
theorem nearMem_def {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G : MeasurableSpace Ω) (δ : ℝ) (B : Set Ω) :
    NearMem μ G δ B =
      (∃ G', MeasurableSet[G] G' ∧
        @Measure.real Ω m₀ μ (B ∆ G') ≤ @Measure.real Ω m₀ μ B * δ) := rfl

/-- Logical characterization of `NearMem`. -/
theorem nearMem_iff {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G : MeasurableSpace Ω) (δ : ℝ) (B : Set Ω) :
    NearMem μ G δ B ↔
      ∃ G', MeasurableSet[G] G' ∧
        @Measure.real Ω m₀ μ (B ∆ G') ≤ @Measure.real Ω m₀ μ B * δ := Iff.rfl

/-- Every $G$-measurable set is $0$-nearly in $G$. -/
@[simp]
theorem nearMem_zero_of_measurableSet {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    {G : MeasurableSpace Ω} {B : Set Ω} (hB : MeasurableSet[G] B) : NearMem μ G 0 B := by
  refine ⟨B, hB, ?_⟩
  rw [symmDiff_self, Set.bot_eq_empty, @measureReal_empty Ω m₀ μ, mul_zero]

/-- Every $G$-measurable set is $\delta$-nearly in $G$ for any $\delta \ge 0$. -/
theorem nearMem_of_measurableSet {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    {G : MeasurableSpace Ω} {δ : ℝ} {B : Set Ω} (hB : MeasurableSet[G] B) (hδ : 0 ≤ δ) :
    NearMem μ G δ B := by
  refine ⟨B, hB, ?_⟩
  rw [symmDiff_self, Set.bot_eq_empty, @measureReal_empty Ω m₀ μ]
  exact mul_nonneg ENNReal.toReal_nonneg hδ

/-- The empty set is $\delta$-nearly in $G$ for every $\delta$. -/
@[simp]
theorem nearMem_empty {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G : MeasurableSpace Ω) (δ : ℝ) : NearMem μ G δ ∅ := by
  refine ⟨∅, @MeasurableSet.empty Ω G, ?_⟩
  rw [symmDiff_self, Set.bot_eq_empty, @measureReal_empty Ω m₀ μ, zero_mul]

/-- Monotonicity of `NearMem` in $\delta$. -/
theorem NearMem.mono_delta {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {G : MeasurableSpace Ω} {δ₁ δ₂ : ℝ} {B : Set Ω}
    (h : NearMem μ G δ₁ B) (hδ : δ₁ ≤ δ₂) : NearMem μ G δ₂ B := by
  obtain ⟨G', hG', hle⟩ := h
  exact ⟨G', hG', hle.trans (mul_le_mul_of_nonneg_left hδ ENNReal.toReal_nonneg)⟩

/-- Monotonicity of `NearMem` in the $\sigma$-algebra $G$. -/
theorem NearMem.mono_sigma {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {G₁ G₂ : MeasurableSpace Ω} {δ : ℝ} {B : Set Ω}
    (h : NearMem μ G₁ δ B) (hG : G₁ ≤ G₂) : NearMem μ G₂ δ B := by
  obtain ⟨G', hG', hle⟩ := h
  exact ⟨G', hG G' hG', hle⟩

/-- Variational characterization of `NearMem` via the infimum of symmetric-difference
distances over $G$-measurable sets. -/
theorem nearMem_iff_iInf_le {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {G : MeasurableSpace Ω} (hG : G ≤ m₀) (δ : ℝ)
    {B : Set Ω} (hB : MeasurableSet[m₀] B) :
    NearMem μ G δ B ↔
      (⨅ G' : {s : Set Ω // MeasurableSet[G] s}, @Measure.real Ω m₀ μ (B ∆ G'.1)) ≤
        @Measure.real Ω m₀ μ B * δ := by
  constructor
  · rintro ⟨G', hG', hle⟩
    have hbdd :
        BddBelow (Set.range fun s : {u : Set Ω // MeasurableSet[G] u} ↦
          @Measure.real Ω m₀ μ (B ∆ s.1)) :=
      ⟨0, by rintro _ ⟨s, rfl⟩; exact ENNReal.toReal_nonneg⟩
    exact (ciInf_le hbdd ⟨G', hG'⟩).trans hle
  · intro hle
    obtain ⟨Gstar, hGstar, _, hmin⟩ :=
      @exists_measurableSet_symmDiff_eq_iInf Ω G m₀ μ ‹IsFiniteMeasure μ› hG B hB
    exact ⟨Gstar, hGstar, hmin.trans_le hle⟩

/-- An event $B$ is $\varepsilon$-nearly a subset of $A$ under $\mu$ if
$\mu_{\mathrm{real}}(B \setminus A) \le \mu_{\mathrm{real}}(B)\,\varepsilon$. -/
def NearSubset {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω) (ε : ℝ)
    (B A : Set Ω) : Prop :=
  @Measure.real Ω m₀ μ (B \ A) ≤ @Measure.real Ω m₀ μ B * ε

/-- Definitional unfolding of `NearSubset`. -/
theorem nearSubset_def {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω) (ε : ℝ)
    (B A : Set Ω) :
    NearSubset μ ε B A = (@Measure.real Ω m₀ μ (B \ A) ≤ @Measure.real Ω m₀ μ B * ε) := rfl

/-- Logical characterization of `NearSubset`. -/
theorem nearSubset_iff {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω) (ε : ℝ)
    (B A : Set Ω) :
    NearSubset μ ε B A ↔ @Measure.real Ω m₀ μ (B \ A) ≤ @Measure.real Ω m₀ μ B * ε := Iff.rfl

/-- An exact subset is $0$-nearly a subset. -/
@[simp]
theorem nearSubset_zero_of_subset {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    {B A : Set Ω} (hBA : B ⊆ A) : NearSubset μ 0 B A := by
  rw [nearSubset_iff, Set.sdiff_eq_empty.mpr hBA, @measureReal_empty Ω m₀ μ, mul_zero]

/-- An exact subset is $\varepsilon$-nearly a subset for any $\varepsilon \ge 0$. -/
theorem nearSubset_of_subset {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω) {ε : ℝ}
    {B A : Set Ω} (hBA : B ⊆ A) (hε : 0 ≤ ε) : NearSubset μ ε B A := by
  rw [nearSubset_iff, Set.sdiff_eq_empty.mpr hBA, @measureReal_empty Ω m₀ μ]
  exact mul_nonneg ENNReal.toReal_nonneg hε

/-- The empty set is $\varepsilon$-nearly a subset of any set. -/
@[simp]
theorem nearSubset_empty {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω) (ε : ℝ)
    (A : Set Ω) : NearSubset μ ε ∅ A := by
  rw [nearSubset_iff, Set.empty_sdiff, @measureReal_empty Ω m₀ μ, zero_mul]

/-- Monotonicity of `NearSubset` in $\varepsilon$. -/
theorem NearSubset.mono_eps {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {ε₁ ε₂ : ℝ} {B A : Set Ω} (h : NearSubset μ ε₁ B A) (hε : ε₁ ≤ ε₂) :
    NearSubset μ ε₂ B A :=
  h.trans (mul_le_mul_of_nonneg_left hε ENNReal.toReal_nonneg)

/-- Monotonicity of `NearSubset` in the superset $A$. -/
theorem NearSubset.mono_right {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ε : ℝ} {B A₁ A₂ : Set Ω}
    (h : NearSubset μ ε B A₁) (hA : A₁ ⊆ A₂) : NearSubset μ ε B A₂ :=
  (@measureReal_mono Ω m₀ μ (B \ A₂) (B \ A₁) (Set.sdiff_subset_sdiff_right hA)
    (measure_ne_top μ _)).trans h

/-- An event $A$ is $(\delta, \varepsilon)$-known on $B$ by $G$ under $\mu$ if $B$ is
$\delta$-nearly in $G$ and $\varepsilon$-nearly a subset of $A$. -/
def NearKnowsOn {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G : MeasurableSpace Ω) (δ ε : ℝ) (A B : Set Ω) : Prop :=
  NearMem μ G δ B ∧ NearSubset μ ε B A

/-- Definitional unfolding of `NearKnowsOn`. -/
theorem nearKnowsOn_def {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G : MeasurableSpace Ω) (δ ε : ℝ) (A B : Set Ω) :
    NearKnowsOn μ G δ ε A B = (NearMem μ G δ B ∧ NearSubset μ ε B A) := rfl

/-- Logical characterization of `NearKnowsOn`. -/
theorem nearKnowsOn_iff {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G : MeasurableSpace Ω) (δ ε : ℝ) (A B : Set Ω) :
    NearKnowsOn μ G δ ε A B ↔ NearMem μ G δ B ∧ NearSubset μ ε B A := Iff.rfl

/-- Exact knowledge on $B$ implies $(0, 0)$-knowledge on $B$. -/
@[simp]
theorem nearKnowsOn_zero_of_knowsOn {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    {G : MeasurableSpace Ω} {A B : Set Ω} (h : KnowsOn G A B) :
    NearKnowsOn μ G 0 0 A B :=
  ⟨nearMem_zero_of_measurableSet μ h.1, nearSubset_zero_of_subset μ h.2⟩

/-- Exact knowledge on $B$ implies $(\delta, \varepsilon)$-knowledge on $B$ for any
$\delta, \varepsilon \ge 0$. -/
theorem KnowsOn.nearKnowsOn {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    {G : MeasurableSpace Ω} {δ ε : ℝ} {A B : Set Ω}
    (h : KnowsOn G A B) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    NearKnowsOn μ G δ ε A B :=
  ⟨nearMem_of_measurableSet μ h.1 hδ, nearSubset_of_subset μ h.2 hε⟩

/-- Monotonicity of `NearKnowsOn` in $\delta$ and $\varepsilon$. -/
theorem NearKnowsOn.mono {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {G : MeasurableSpace Ω} {δ₁ δ₂ ε₁ ε₂ : ℝ} {A B : Set Ω}
    (h : NearKnowsOn μ G δ₁ ε₁ A B) (hδ : δ₁ ≤ δ₂) (hε : ε₁ ≤ ε₂) :
    NearKnowsOn μ G δ₂ ε₂ A B :=
  ⟨h.1.mono_delta hδ, h.2.mono_eps hε⟩

/-- An event $A$ is $(\delta, \varepsilon)$-common knowledge on $B$ between $G_1$ and $G_2$
under $\mu$ if $B$ is $\delta$-nearly in both $G_1$ and $G_2$, and $\varepsilon$-nearly a
subset of $A$. -/
def NearCommonKnowledgeOn {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (A B : Set Ω) : Prop :=
  NearMem μ G₁ δ B ∧ NearMem μ G₂ δ B ∧ NearSubset μ ε B A

/-- Definitional unfolding of `NearCommonKnowledgeOn`. -/
theorem nearCommonKnowledgeOn_def {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (A B : Set Ω) :
    NearCommonKnowledgeOn μ G₁ G₂ δ ε A B =
      (NearMem μ G₁ δ B ∧ NearMem μ G₂ δ B ∧ NearSubset μ ε B A) := rfl

/-- Logical characterization of `NearCommonKnowledgeOn`. -/
theorem nearCommonKnowledgeOn_iff {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (A B : Set Ω) :
    NearCommonKnowledgeOn μ G₁ G₂ δ ε A B ↔
      NearMem μ G₁ δ B ∧ NearMem μ G₂ δ B ∧ NearSubset μ ε B A := Iff.rfl

/-- $(\delta, \varepsilon)$-common knowledge on $B$ splits into individual
$(\delta, \varepsilon)$-knowledge on $B$ for $G_1$ and $G_2$. -/
theorem nearCommonKnowledgeOn_iff_and {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (A B : Set Ω) :
    NearCommonKnowledgeOn μ G₁ G₂ δ ε A B ↔
      NearKnowsOn μ G₁ δ ε A B ∧ NearKnowsOn μ G₂ δ ε A B := by
  rw [nearCommonKnowledgeOn_iff, nearKnowsOn_iff, nearKnowsOn_iff]
  tauto

/-- Symmetry of `NearCommonKnowledgeOn` in the two $\sigma$-algebras. -/
theorem nearCommonKnowledgeOn_comm {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (A B : Set Ω) :
    NearCommonKnowledgeOn μ G₁ G₂ δ ε A B ↔ NearCommonKnowledgeOn μ G₂ G₁ δ ε A B := by
  rw [nearCommonKnowledgeOn_iff_and, nearCommonKnowledgeOn_iff_and, and_comm]

/-- Exact common knowledge on $B$ implies $(0, 0)$-common knowledge on $B$. -/
@[simp]
theorem nearCommonKnowledgeOn_zero_of_commonKnowledgeOn {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) {G₁ G₂ : MeasurableSpace Ω} {A B : Set Ω}
    (h : CommonKnowledgeOn G₁ G₂ A B) :
    NearCommonKnowledgeOn μ G₁ G₂ 0 0 A B := by
  rw [commonKnowledgeOn_iff_and] at h
  rw [nearCommonKnowledgeOn_iff_and]
  exact ⟨nearKnowsOn_zero_of_knowsOn μ h.1, nearKnowsOn_zero_of_knowsOn μ h.2⟩

/-- Exact common knowledge on $B$ implies $(\delta, \varepsilon)$-common knowledge on $B$ for
any $\delta, \varepsilon \ge 0$. -/
theorem CommonKnowledgeOn.nearCommonKnowledgeOn {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) {G₁ G₂ : MeasurableSpace Ω} {δ ε : ℝ} {A B : Set Ω}
    (h : CommonKnowledgeOn G₁ G₂ A B) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    NearCommonKnowledgeOn μ G₁ G₂ δ ε A B := by
  rw [commonKnowledgeOn_iff_and] at h
  rw [nearCommonKnowledgeOn_iff_and]
  exact ⟨h.1.nearKnowsOn μ hδ hε, h.2.nearKnowsOn μ hδ hε⟩

/-- Monotonicity of `NearCommonKnowledgeOn` in $\delta$ and $\varepsilon$. -/
theorem NearCommonKnowledgeOn.mono {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {G₁ G₂ : MeasurableSpace Ω} {δ₁ δ₂ ε₁ ε₂ : ℝ} {A B : Set Ω}
    (h : NearCommonKnowledgeOn μ G₁ G₂ δ₁ ε₁ A B) (hδ : δ₁ ≤ δ₂) (hε : ε₁ ≤ ε₂) :
    NearCommonKnowledgeOn μ G₁ G₂ δ₂ ε₂ A B :=
  ⟨h.1.mono_delta hδ, h.2.1.mono_delta hδ, h.2.2.mono_eps hε⟩

/-- Hierarchical $(\delta, \varepsilon)$-common knowledge of $A$ on $B$. -/
def HierNearCommonKnowledgeOn {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (A B : Set Ω) : Prop :=
  ∃ C D : ℕ → Set Ω,
    (∀ n, NearKnowsOn μ G₁ δ ε A (C n) ∧ NearKnowsOn μ G₂ δ ε A (D n)) ∧
    (∀ n, C (n + 1) ⊆ C n ∩ D n ∧ D (n + 1) ⊆ C n ∩ D n) ∧
    B = ⋂ n, C n ∩ D n

/-- Definitional unfolding of `HierNearCommonKnowledgeOn`. -/
theorem hierNearCommonKnowledgeOn_def {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (A B : Set Ω) :
    HierNearCommonKnowledgeOn μ G₁ G₂ δ ε A B =
      (∃ C D : ℕ → Set Ω,
        (∀ n, NearKnowsOn μ G₁ δ ε A (C n) ∧ NearKnowsOn μ G₂ δ ε A (D n)) ∧
        (∀ n, C (n + 1) ⊆ C n ∩ D n ∧ D (n + 1) ⊆ C n ∩ D n) ∧
        B = ⋂ n, C n ∩ D n) :=
  rfl

/-- Alternating hierarchical $(\delta, \varepsilon)$-common knowledge of $A$ on $B$. -/
def AltHierNearCommonKnowledgeOn {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (A B : Set Ω) : Prop :=
  ∃ S : ℕ → Set Ω,
    B = ⋂ n, S n ∧
    (∀ i j, j < i → S i ⊆ S j) ∧
    (∀ n, Odd n → NearKnowsOn μ G₁ δ ε A (S n)) ∧
    (∀ n, Even n → NearKnowsOn μ G₂ δ ε A (S n))

/-- Definitional unfolding of `AltHierNearCommonKnowledgeOn`. -/
theorem altHierNearCommonKnowledgeOn_def {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (A B : Set Ω) :
    AltHierNearCommonKnowledgeOn μ G₁ G₂ δ ε A B =
      (∃ S : ℕ → Set Ω,
        B = ⋂ n, S n ∧
        (∀ i j, j < i → S i ⊆ S j) ∧
        (∀ n, Odd n → NearKnowsOn μ G₁ δ ε A (S n)) ∧
        (∀ n, Even n → NearKnowsOn μ G₂ δ ε A (S n))) :=
  rfl

end ApproximateEventKnowledge

/-! ### Section 3.3: Weak Common $p$-Belief -/

section WeakCommonBelief

/-- An event $A$ is weak common $p$-belief on $B$ between $G_1$ and $G_2$ under $\mu$ if
$B = B_1 \cap B_2$ for some $B_1 \in G_1$ and $B_2 \in G_2$ such that
$\mu[|B_i]_{\mathrm{real}}(B_j) \ge p$ and $\mu[|B_i]_{\mathrm{real}}(A) \ge p$ for
$i, j \in \{1, 2\}$. -/
def WeakCommonBeliefOn {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (p : ℝ) (A B : Set Ω) : Prop :=
  ∃ B₁ B₂, MeasurableSet[G₁] B₁ ∧ MeasurableSet[G₂] B₂ ∧ B = B₁ ∩ B₂ ∧
    p ≤ @Measure.real Ω m₀ (@cond Ω m₀ μ B₁) B₂ ∧
    p ≤ @Measure.real Ω m₀ (@cond Ω m₀ μ B₂) B₁ ∧
    p ≤ @Measure.real Ω m₀ (@cond Ω m₀ μ B₁) A ∧
    p ≤ @Measure.real Ω m₀ (@cond Ω m₀ μ B₂) A

/-- Definitional unfolding of `WeakCommonBeliefOn`. -/
theorem weakCommonBeliefOn_def {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (p : ℝ) (A B : Set Ω) :
    WeakCommonBeliefOn μ G₁ G₂ p A B =
      (∃ B₁ B₂, MeasurableSet[G₁] B₁ ∧ MeasurableSet[G₂] B₂ ∧ B = B₁ ∩ B₂ ∧
        p ≤ @Measure.real Ω m₀ (@cond Ω m₀ μ B₁) B₂ ∧
        p ≤ @Measure.real Ω m₀ (@cond Ω m₀ μ B₂) B₁ ∧
        p ≤ @Measure.real Ω m₀ (@cond Ω m₀ μ B₁) A ∧
        p ≤ @Measure.real Ω m₀ (@cond Ω m₀ μ B₂) A) :=
  rfl

/-- Logical characterization of `WeakCommonBeliefOn`. -/
theorem weakCommonBeliefOn_iff {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (p : ℝ) (A B : Set Ω) :
    WeakCommonBeliefOn μ G₁ G₂ p A B ↔
      ∃ B₁ B₂, MeasurableSet[G₁] B₁ ∧ MeasurableSet[G₂] B₂ ∧ B = B₁ ∩ B₂ ∧
        p ≤ @Measure.real Ω m₀ (@cond Ω m₀ μ B₁) B₂ ∧
        p ≤ @Measure.real Ω m₀ (@cond Ω m₀ μ B₂) B₁ ∧
        p ≤ @Measure.real Ω m₀ (@cond Ω m₀ μ B₁) A ∧
        p ≤ @Measure.real Ω m₀ (@cond Ω m₀ μ B₂) A :=
  Iff.rfl

/-- Symmetry of `WeakCommonBeliefOn` in the two $\sigma$-algebras. -/
theorem weakCommonBeliefOn_comm {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (p : ℝ) (A B : Set Ω) :
    WeakCommonBeliefOn μ G₁ G₂ p A B ↔ WeakCommonBeliefOn μ G₂ G₁ p A B := by
  constructor <;> rintro ⟨B₁, B₂, h₁, h₂, hB, h12, h21, h1A, h2A⟩
  · exact ⟨B₂, B₁, h₂, h₁, hB.trans (inter_comm B₁ B₂), h21, h12, h2A, h1A⟩
  · exact ⟨B₂, B₁, h₂, h₁, hB.trans (inter_comm B₁ B₂), h21, h12, h2A, h1A⟩

/-- Monotonicity of `WeakCommonBeliefOn` in the belief threshold $p$. -/
theorem WeakCommonBeliefOn.mono_p {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {G₁ G₂ : MeasurableSpace Ω} {p₁ p₂ : ℝ} {A B : Set Ω}
    (h : WeakCommonBeliefOn μ G₁ G₂ p₁ A B) (hp : p₂ ≤ p₁) :
    WeakCommonBeliefOn μ G₁ G₂ p₂ A B := by
  obtain ⟨B₁, B₂, h₁, h₂, hB, h12, h21, h1A, h2A⟩ := h
  exact ⟨B₁, B₂, h₁, h₂, hB, hp.trans h12, hp.trans h21, hp.trans h1A, hp.trans h2A⟩

end WeakCommonBelief

/-! ### Section 4.1–4.3: Complete $\sigma$-Algebras and Random-Variable Knowledge -/

section CompleteSigmaAlgebra

/-- A sub-$\sigma$-algebra $G$ on $(\Omega, m_0, \mu)$ is complete if every ambient
$m_0$-measurable $\mu$-null set belongs to $G$. -/
class IsCompleteSigmaAlgebra {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G : MeasurableSpace Ω) : Prop where
  measurableSet_of_measure_zero :
    ∀ s : Set Ω, MeasurableSet[m₀] s → μ s = 0 → MeasurableSet[G] s

/-- The $\mu$-null augmentation `MeasureTheory.augmentSigma G μ` is complete with respect
to $\mu$. -/
instance instIsCompleteSigmaAlgebraAugmentSigma {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) (G : MeasurableSpace Ω) :
    IsCompleteSigmaAlgebra μ (@MeasureTheory.augmentSigma Ω G m₀ μ) where
  measurableSet_of_measure_zero s hs hμs :=
    @MeasureTheory.measurableSet_augmentSigma_of_mem_nullSetSystem Ω G m₀ μ s ⟨hs, hμs⟩

/-- Under completeness of $G$, if an ambient-measurable set $s$ is $\mu$-a.e. equal to a
$G$-measurable set $t$, then $s$ is $G$-measurable. -/
theorem measurableSet_of_ae_eq {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {G : MeasurableSpace Ω} (hG : G ≤ m₀) [IsCompleteSigmaAlgebra μ G]
    {s t : Set Ω} (hs : MeasurableSet[m₀] s) (ht : MeasurableSet[G] t) (hst : s =ᵐ[μ] t) :
    MeasurableSet[G] s := by
  have hsd : MeasurableSet[m₀] (s ∆ t) := hs.symmDiff (hG t ht)
  have hsd0 : μ (s ∆ t) = 0 := (measure_symmDiff_eq_zero_iff (μ := μ)).mpr hst
  have hsdG : MeasurableSet[G] (s ∆ t) :=
    IsCompleteSigmaAlgebra.measurableSet_of_measure_zero (s ∆ t) hsd hsd0
  simpa only [symmDiff_symmDiff_cancel_right] using
    @MeasurableSet.symmDiff Ω G (s ∆ t) t hsdG ht

/-- Completeness is monotone under enlarging the $\sigma$-algebra. -/
theorem IsCompleteSigmaAlgebra.mono {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {G₁ G₂ : MeasurableSpace Ω} [IsCompleteSigmaAlgebra μ G₁] (hG : G₁ ≤ G₂) :
    IsCompleteSigmaAlgebra μ G₂ where
  measurableSet_of_measure_zero s hs hμs :=
    hG s (IsCompleteSigmaAlgebra.measurableSet_of_measure_zero (G := G₁) s hs hμs)

/-- The infimum of two complete $\sigma$-algebras is complete. -/
instance instIsCompleteSigmaAlgebraInf {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) [IsCompleteSigmaAlgebra μ G₁] [IsCompleteSigmaAlgebra μ G₂] :
    IsCompleteSigmaAlgebra μ (G₁ ⊓ G₂) where
  measurableSet_of_measure_zero s hs hμs :=
    (MeasurableSpace.measurableSet_inf (m₁ := G₁) (m₂ := G₂)).mpr
      ⟨IsCompleteSigmaAlgebra.measurableSet_of_measure_zero (G := G₁) s hs hμs,
       IsCompleteSigmaAlgebra.measurableSet_of_measure_zero (G := G₂) s hs hμs⟩

/-- Under completeness of $G_1$ and $G_2$ on a finite measure space, $(0, 0)$-common knowledge
on $B$ agrees with $B \in G_1 \sqcap G_2$ and $\mu(B \setminus A) = 0$. -/
theorem nearCommonKnowledgeOn_zero_iff_measurableSet {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {G₁ G₂ : MeasurableSpace Ω}
    (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀)
    [IsCompleteSigmaAlgebra μ G₁] [IsCompleteSigmaAlgebra μ G₂]
    {A B : Set Ω} (hB : MeasurableSet[m₀] B) :
    NearCommonKnowledgeOn μ G₁ G₂ 0 0 A B ↔
      MeasurableSet[G₁ ⊓ G₂] B ∧ μ (B \ A) = 0 := by
  constructor
  · rintro ⟨⟨G₁', hG₁', hle₁⟩, ⟨G₂', hG₂', hle₂⟩, hsub⟩
    have h0₁ : @Measure.real Ω m₀ μ (B ∆ G₁') = 0 :=
      le_antisymm (by simpa using hle₁) ENNReal.toReal_nonneg
    have h0₂ : @Measure.real Ω m₀ μ (B ∆ G₂') = 0 :=
      le_antisymm (by simpa using hle₂) ENNReal.toReal_nonneg
    have hae₁ : B =ᵐ[μ] G₁' := (measure_symmDiff_eq_zero_iff (μ := μ)).mp
      ((measureReal_eq_zero_iff (μ := μ) (measure_ne_top μ _)).1 h0₁)
    have hae₂ : B =ᵐ[μ] G₂' := (measure_symmDiff_eq_zero_iff (μ := μ)).mp
      ((measureReal_eq_zero_iff (μ := μ) (measure_ne_top μ _)).1 h0₂)
    have hBG₁ : MeasurableSet[G₁] B := measurableSet_of_ae_eq hG₁ hB hG₁' hae₁
    have hBG₂ : MeasurableSet[G₂] B := measurableSet_of_ae_eq hG₂ hB hG₂' hae₂
    have h0sub : @Measure.real Ω m₀ μ (B \ A) = 0 := by
      rw [nearSubset_iff, mul_zero] at hsub
      exact le_antisymm hsub ENNReal.toReal_nonneg
    exact ⟨(MeasurableSpace.measurableSet_inf (m₁ := G₁) (m₂ := G₂)).mpr ⟨hBG₁, hBG₂⟩,
      (measureReal_eq_zero_iff (μ := μ) (measure_ne_top μ _)).1 h0sub⟩
  · rintro ⟨hBinf, hnull⟩
    rw [MeasurableSpace.measurableSet_inf (m₁ := G₁) (m₂ := G₂)] at hBinf
    refine ⟨nearMem_zero_of_measurableSet μ hBinf.1, nearMem_zero_of_measurableSet μ hBinf.2, ?_⟩
    rw [nearSubset_iff, @measureReal_def Ω m₀ μ, hnull]
    simp

/-- Under completeness of $G_1$ and $G_2$ on a finite measure space, $(0, 0)$-common knowledge
on $B$ agrees up to $\mu$-null sets with exact common knowledge `CommonKnowledgeOn`. -/
theorem nearCommonKnowledgeOn_zero_iff {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {G₁ G₂ : MeasurableSpace Ω}
    (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀)
    [IsCompleteSigmaAlgebra μ G₁] [IsCompleteSigmaAlgebra μ G₂]
    {A B : Set Ω} (hA : MeasurableSet[m₀] A) (hB : MeasurableSet[m₀] B) :
    NearCommonKnowledgeOn μ G₁ G₂ 0 0 A B ↔
      ∃ B', B =ᵐ[μ] B' ∧ CommonKnowledgeOn G₁ G₂ A B' := by
  rw [nearCommonKnowledgeOn_zero_iff_measurableSet hG₁ hG₂ hB]
  constructor
  · rintro ⟨hBinf, hnull⟩
    refine ⟨B ∩ A, ?_, ?_, inter_subset_right⟩
    · rw [← measure_symmDiff_eq_zero_iff (μ := μ)]
      have hsymm : B ∆ (B ∩ A) = B \ A := by
        ext ω
        simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_sdiff]
        tauto
      rwa [hsymm]
    · have hdiffG : MeasurableSet[G₁ ⊓ G₂] (B \ A) :=
        IsCompleteSigmaAlgebra.measurableSet_of_measure_zero (B \ A) (hB.diff hA) hnull
      have hinter : B ∩ A = B \ (B \ A) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_sdiff]
        tauto
      rw [hinter]
      exact hBinf.diff hdiffG
  · rintro ⟨B', hBB', hB'inf, hB'A⟩
    have hBinf : MeasurableSet[G₁ ⊓ G₂] B :=
      measurableSet_of_ae_eq (inf_le_left.trans hG₁) hB hB'inf hBB'
    have hsub : B \ A ⊆ B ∆ B' := by
      intro ω ⟨hωB, hωA⟩
      exact Or.inl ⟨hωB, fun hωB' ↦ hωA (hB'A hωB')⟩
    have hnull : μ (B \ A) = 0 :=
      measure_mono_null hsub ((measure_symmDiff_eq_zero_iff (μ := μ)).mpr hBB')
    exact ⟨hBinf, hnull⟩

end CompleteSigmaAlgebra

section RandomVariableKnowledge

private theorem measurable_indicator_iUnion {Ω : Type*} [G : MeasurableSpace Ω]
    {X : Ω → ℝ} {B : ℕ → Set Ω} (hBm : ∀ n, MeasurableSet (B n))
    (hBind : ∀ n, Measurable ((B n).indicator X)) :
    MeasurableSet (⋃ n, B n) ∧ Measurable ((⋃ n, B n).indicator X) := by
  refine ⟨MeasurableSet.iUnion hBm, ?_⟩
  let D : ℕ → Set Ω := disjointed B
  have hDind : ∀ n, Measurable ((D n).indicator X) := by
    intro n
    have hDeq : D n = (⋂ j < n, (B j)ᶜ) ∩ B n := by
      dsimp only [D]
      rw [disjointed_eq_inter_compl, inter_comm]
    rw [hDeq, ← Set.indicator_indicator]
    have hcompl : MeasurableSet (⋂ j < n, (B j)ᶜ) :=
      MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hBm j).compl
    exact (hBind n).indicator hcompl
  let F : ℕ → Ω → ℝ := fun N ω ↦ ∑ k ∈ Finset.range N, (D k).indicator X ω
  have hFmeas : ∀ N, Measurable (F N) := fun N ↦
    Finset.measurable_sum (Finset.range N) fun k _ ↦ hDind k
  have htendsto : ∀ ω, Tendsto (fun N ↦ F N ω) atTop (𝓝 ((⋃ n, B n).indicator X ω)) := by
    intro ω
    by_cases hω : ω ∈ ⋃ n, B n
    · have hωD : ω ∈ ⋃ n, D n := by rwa [iUnion_disjointed]
      obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.1 hωD
      have h_ev : ∀ᶠ N in atTop, F N ω = (⋃ n, B n).indicator X ω := by
        refine eventually_atTop.2 ⟨n₀ + 1, fun N hN ↦ ?_⟩
        have h_single : F N ω = (D n₀).indicator X ω := by
          refine Finset.sum_eq_single_of_mem n₀ (Finset.mem_range.2 (by omega)) fun k _ hk ↦ ?_
          have hnot : ω ∉ D k :=
            Set.disjoint_left.1 (disjoint_disjointed B hk.symm) hn₀
          exact Set.indicator_of_notMem hnot X
        rw [h_single, Set.indicator_of_mem hn₀, Set.indicator_of_mem hω]
      exact tendsto_const_nhds.congr' (EventuallyEq.symm h_ev)
    · have h_all : ∀ N, F N ω = (⋃ n, B n).indicator X ω := by
        intro N
        rw [Set.indicator_of_notMem hω]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hnot : ω ∉ D k := fun hk ↦ hω (Set.mem_iUnion.2 ⟨k, disjointed_subset B k hk⟩)
        exact Set.indicator_of_notMem hnot X
      exact tendsto_const_nhds.congr (fun N ↦ (h_all N).symm)
  exact measurable_of_tendsto_metrizable hFmeas (tendsto_pi_nhds.2 htendsto)

private theorem measurable_indicator_union {Ω : Type*} {G : MeasurableSpace Ω}
    {X : Ω → ℝ} {B₁ B₂ : Set Ω}
    (hB₁ : MeasurableSet[G] B₁) (hB₁_ind : Measurable[G] (B₁.indicator X))
    (hB₂ : MeasurableSet[G] B₂) (hB₂_ind : Measurable[G] (B₂.indicator X)) :
    MeasurableSet[G] (B₁ ∪ B₂) ∧ Measurable[G] ((B₁ ∪ B₂).indicator X) := by
  let S : ℕ → Set Ω := fun n ↦ if n = 0 then B₁ else B₂
  have hSm : ∀ n, MeasurableSet[G] (S n) := fun n ↦ by dsimp only [S]; split_ifs <;> assumption
  have hSind : ∀ n, Measurable[G] ((S n).indicator X) := fun n ↦ by
    dsimp only [S]; split_ifs <;> assumption
  have hunion : B₁ ∪ B₂ = ⋃ n, S n := by
    ext ω
    simp only [Set.mem_union, Set.mem_iUnion, S]
    constructor
    · rintro (h | h)
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
    · rintro ⟨n, hn⟩
      split_ifs at hn <;> tauto
  rw [hunion]
  exact @measurable_indicator_iUnion Ω G X S hSm hSind

/-- On a finite measure space, for any sub-$\sigma$-algebra $G \le m_0$ and random variable
$X : \Omega \to \mathbb{R}$, there exists a $G$-measurable set $A$ such that
$A.\mathrm{indicator}\, X$ is $G$-measurable and $A$ is $\mu$-almost everywhere maximal
among all such $G$-measurable sets. -/
theorem exists_rvKnowsSet {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {G : MeasurableSpace Ω} (hG : G ≤ m₀) (X : Ω → ℝ) :
    ∃ A : Set Ω, MeasurableSet[G] A ∧ Measurable[G] (A.indicator X) ∧
      ∀ B : Set Ω, MeasurableSet[G] B → Measurable[G] (B.indicator X) → μ (B \ A) = 0 := by
  let S : Set ℝ :=
    {r : ℝ | ∃ B : Set Ω, MeasurableSet[G] B ∧ Measurable[G] (B.indicator X) ∧ μ.real B = r}
  have hS_ne : S.Nonempty := ⟨0, ∅, @MeasurableSet.empty Ω G, by simp, by simp⟩
  have hS_bdd : BddAbove S :=
    ⟨μ.real Set.univ, by
      rintro r ⟨B, _, _, rfl⟩
      exact measureReal_mono (Set.subset_univ B) (measure_ne_top μ Set.univ)⟩
  let M : ℝ := sSup S
  have h_seq : ∀ n : ℕ, ∃ B : Set Ω,
      MeasurableSet[G] B ∧ Measurable[G] (B.indicator X) ∧ M - 1 / ((n : ℝ) + 1) < μ.real B := by
    intro n
    have hlt : M - 1 / ((n : ℝ) + 1) < M := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨r, ⟨B, hBm, hBind, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact ⟨B, hBm, hBind, hr⟩
  choose B hBm hBind hBgt using h_seq
  obtain ⟨hAm, hAind⟩ := @measurable_indicator_iUnion Ω G X B hBm hBind
  refine ⟨⋃ n, B n, hAm, hAind, fun C hCm hCind ↦ ?_⟩
  let A : Set Ω := ⋃ n, B n
  have hA_le : μ.real A ≤ M := le_csSup hS_bdd ⟨A, hAm, hAind, rfl⟩
  have hM_le : M ≤ μ.real A := by
    have htend : Tendsto (fun n : ℕ ↦ M - 1 / ((n : ℝ) + 1)) atTop (𝓝 M) := by
      simpa using (tendsto_const_nhds (x := M)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    exact (hBgt n).le.trans (measureReal_mono (Set.subset_iUnion B n) (measure_ne_top μ A))
  have hA_eq : μ.real A = M := le_antisymm hA_le hM_le
  obtain ⟨hACm, hACind⟩ := measurable_indicator_union hAm hAind hCm hCind
  have hAC_le : μ.real (A ∪ C) ≤ M := le_csSup hS_bdd ⟨A ∪ C, hACm, hACind, rfl⟩
  have hAm₀ : MeasurableSet[m₀] A := hG A hAm
  have hCm₀ : MeasurableSet[m₀] C := hG C hCm
  have h_union_eq : μ.real (A ∪ C) = μ.real A + μ.real (C \ A) := by
    rw [← Set.union_sdiff_self]
    exact measureReal_union disjoint_sdiff_self_right (hCm₀.diff hAm₀)
  have h0 : 0 ≤ μ.real (C \ A) := ENNReal.toReal_nonneg
  have h_diff_zero : μ.real (C \ A) = 0 := by linarith
  exact (measureReal_eq_zero_iff (measure_ne_top μ (C \ A))).1 h_diff_zero

/-- Nielsen's knowledge event $K(G, X)$: the $\mu$-almost everywhere largest $G$-measurable set
$A$ such that $A.\mathrm{indicator}\, X$ is $G$-measurable (when $\mu$ is finite and $G \le m_0$,
and $\emptyset$ otherwise). -/
noncomputable def rvKnowsSet {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G : MeasurableSpace Ω) (X : Ω → ℝ) : Set Ω :=
  @dite (Set Ω) (@IsFiniteMeasure Ω m₀ μ ∧ G ≤ m₀) (Classical.propDecidable _)
    (fun h ↦ (@exists_rvKnowsSet Ω m₀ μ h.1 G h.2 X).choose) (fun _ ↦ ∅)

/-- Definitional unfolding of `rvKnowsSet`. -/
theorem rvKnowsSet_def {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G : MeasurableSpace Ω) (X : Ω → ℝ) :
    rvKnowsSet μ G X =
      @dite (Set Ω) (@IsFiniteMeasure Ω m₀ μ ∧ G ≤ m₀) (Classical.propDecidable _)
        (fun h ↦ (@exists_rvKnowsSet Ω m₀ μ h.1 G h.2 X).choose) (fun _ ↦ ∅) :=
  rfl

/-- The knowledge set `rvKnowsSet μ G X` is $G$-measurable. -/
theorem rvKnowsSet_measurableSet {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [hfin : IsFiniteMeasure μ] {G : MeasurableSpace Ω} (hG : G ≤ m₀) (X : Ω → ℝ) :
    MeasurableSet[G] (rvKnowsSet μ G X) := by
  classical
  rw [rvKnowsSet_def, dite_eq_left ⟨hfin, hG⟩]
  exact (@exists_rvKnowsSet Ω m₀ μ hfin G hG X).choose_spec.1

/-- The indicator restriction `(rvKnowsSet μ G X).indicator X` is $G$-measurable. -/
theorem rvKnowsSet_measurable_indicator {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [hfin : IsFiniteMeasure μ] {G : MeasurableSpace Ω} (hG : G ≤ m₀) (X : Ω → ℝ) :
    Measurable[G] ((rvKnowsSet μ G X).indicator X) := by
  classical
  rw [rvKnowsSet_def, dite_eq_left ⟨hfin, hG⟩]
  exact (@exists_rvKnowsSet Ω m₀ μ hfin G hG X).choose_spec.2.1

/-- `rvKnowsSet μ G X` is $\mu$-almost everywhere maximal among all $G$-measurable sets $B$
for which $B.\mathrm{indicator}\, X$ is $G$-measurable. -/
theorem rvKnowsSet_max_ae {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [hfin : IsFiniteMeasure μ] {G : MeasurableSpace Ω} (hG : G ≤ m₀) (X : Ω → ℝ)
    {B : Set Ω} (hB : MeasurableSet[G] B) (hBind : Measurable[G] (B.indicator X)) :
    μ (B \ rvKnowsSet μ G X) = 0 := by
  classical
  rw [rvKnowsSet_def, dite_eq_left ⟨hfin, hG⟩]
  exact (@exists_rvKnowsSet Ω m₀ μ hfin G hG X).choose_spec.2.2 B hB hBind

/-- Any $G$-measurable set $A$ with $G$-measurable $A.\mathrm{indicator}\, X$ that is
$\mu$-a.e. maximal among such sets agrees $\mu$-almost everywhere with `rvKnowsSet μ G X`. -/
theorem rvKnowsSet_ae_unique {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {G : MeasurableSpace Ω} (hG : G ≤ m₀) (X : Ω → ℝ)
    {A : Set Ω} (hA : MeasurableSet[G] A) (hAind : Measurable[G] (A.indicator X))
    (hmax : ∀ B : Set Ω, MeasurableSet[G] B → Measurable[G] (B.indicator X) → μ (B \ A) = 0) :
    A =ᵐ[μ] rvKnowsSet μ G X := by
  rw [← measure_symmDiff_eq_zero_iff (μ := μ)]
  have h1 : μ (A \ rvKnowsSet μ G X) = 0 := rvKnowsSet_max_ae hG X hA hAind
  have h2 : μ (rvKnowsSet μ G X \ A) = 0 :=
    hmax (rvKnowsSet μ G X) (rvKnowsSet_measurableSet hG X) (rvKnowsSet_measurable_indicator hG X)
  rw [symmDiff_def]
  exact nonpos_iff_eq_zero.1
    ((measure_union_le (A \ rvKnowsSet μ G X) (rvKnowsSet μ G X \ A)).trans
      (by rw [h1, h2, add_zero]))

/-- Nielsen's common knowledge event $K(X) := K(G_1 \sqcap G_2, X)$ for a random variable $X$. -/
noncomputable def rvCommonKnowledgeSet {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (X : Ω → ℝ) : Set Ω :=
  rvKnowsSet μ (G₁ ⊓ G₂) X

/-- Definitional unfolding of `rvCommonKnowledgeSet`. -/
@[simp]
theorem rvCommonKnowledgeSet_def {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (X : Ω → ℝ) :
    rvCommonKnowledgeSet μ G₁ G₂ X = rvKnowsSet μ (G₁ ⊓ G₂) X := rfl

/-- Symmetry of `rvCommonKnowledgeSet` in the two $\sigma$-algebras. -/
theorem rvCommonKnowledgeSet_comm {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (X : Ω → ℝ) :
    rvCommonKnowledgeSet μ G₁ G₂ X = rvCommonKnowledgeSet μ G₂ G₁ X := by
  rw [rvCommonKnowledgeSet_def, rvCommonKnowledgeSet_def, inf_comm]

/-- The common knowledge set `rvCommonKnowledgeSet μ G₁ G₂ X` is $(G_1 \sqcap G_2)$-measurable. -/
theorem rvCommonKnowledgeSet_measurableSet {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {G₁ G₂ : MeasurableSpace Ω} (hG₁ : G₁ ≤ m₀) (X : Ω → ℝ) :
    MeasurableSet[G₁ ⊓ G₂] (rvCommonKnowledgeSet μ G₁ G₂ X) :=
  rvKnowsSet_measurableSet (inf_le_left.trans hG₁) X

/-- The indicator restriction `(rvCommonKnowledgeSet μ G₁ G₂ X).indicator X` is
$(G_1 \sqcap G_2)$-measurable. -/
theorem rvCommonKnowledgeSet_measurable_indicator {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {G₁ G₂ : MeasurableSpace Ω} (hG₁ : G₁ ≤ m₀) (X : Ω → ℝ) :
    Measurable[G₁ ⊓ G₂] ((rvCommonKnowledgeSet μ G₁ G₂ X).indicator X) :=
  rvKnowsSet_measurable_indicator (inf_le_left.trans hG₁) X

/-- `rvCommonKnowledgeSet μ G₁ G₂ X` is $\mu$-almost everywhere maximal among all
$(G_1 \sqcap G_2)$-measurable sets $B$ for which $B.\mathrm{indicator}\, X$ is
$(G_1 \sqcap G_2)$-measurable. -/
theorem rvCommonKnowledgeSet_max_ae {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {G₁ G₂ : MeasurableSpace Ω} (hG₁ : G₁ ≤ m₀) (X : Ω → ℝ)
    {B : Set Ω} (hB : MeasurableSet[G₁ ⊓ G₂] B) (hBind : Measurable[G₁ ⊓ G₂] (B.indicator X)) :
    μ (B \ rvCommonKnowledgeSet μ G₁ G₂ X) = 0 :=
  rvKnowsSet_max_ae (inf_le_left.trans hG₁) X hB hBind

/-- A $\sigma$-algebra $G$ is informed about a random variable $X$ under $\mu$ if
`rvKnowsSet μ G X` holds $\mu$-almost everywhere. -/
def IsInformedAbout {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G : MeasurableSpace Ω) (X : Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ω ∈ rvKnowsSet μ G X

/-- Definitional unfolding of `IsInformedAbout`. -/
theorem isInformedAbout_def {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G : MeasurableSpace Ω) (X : Ω → ℝ) :
    IsInformedAbout μ G X = (∀ᵐ ω ∂μ, ω ∈ rvKnowsSet μ G X) := rfl

/-- Logical characterization of `IsInformedAbout`. -/
theorem isInformedAbout_iff {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G : MeasurableSpace Ω) (X : Ω → ℝ) :
    IsInformedAbout μ G X ↔ ∀ᵐ ω ∂μ, ω ∈ rvKnowsSet μ G X := Iff.rfl

private theorem measurableSet_ne_of_measurable {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {f g : Ω → ℝ} (hf : Measurable[m₀] f) (hg : Measurable[m₀] g) :
    MeasurableSet[m₀] {ω | f ω ≠ g ω} :=
  (hf.prodMk hg) (measurableSet_diagonal (α := ℝ)).compl

/-- Under completeness of $G$ on a finite measure space, a measurable random variable $X$ is
informed about by $G$ if and only if $X$ is $G$-almost everywhere strongly measurable. -/
theorem isInformedAbout_iff_aestronglyMeasurable {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {G : MeasurableSpace Ω} (hG : G ≤ m₀)
    [IsCompleteSigmaAlgebra μ G] {X : Ω → ℝ} (hX : Measurable[m₀] X) :
    IsInformedAbout μ G X ↔ @AEStronglyMeasurable Ω ℝ _ G m₀ X μ := by
  constructor
  · intro hinf
    refine ⟨(rvKnowsSet μ G X).indicator X,
      (rvKnowsSet_measurable_indicator hG X).stronglyMeasurable, ?_⟩
    filter_upwards [hinf] with ω hω
    exact (Set.indicator_of_mem hω X).symm
  · rintro ⟨g, hg, hXg⟩
    let N : Set Ω := {ω | X ω ≠ g ω}
    have hNm₀ : MeasurableSet[m₀] N :=
      measurableSet_ne_of_measurable hX (hg.measurable.mono hG le_rfl)
    have hN0 : μ N = 0 := (ae_iff (μ := μ)).1 hXg
    have hNG : MeasurableSet[G] N :=
      IsCompleteSigmaAlgebra.measurableSet_of_measure_zero N hNm₀ hN0
    have hind_eq : Nᶜ.indicator X = Nᶜ.indicator g := by
      ext ω
      by_cases hω : ω ∈ Nᶜ
      · have heq : X ω = g ω := not_not.1 hω
        rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, heq]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
    have hNc_ind : Measurable[G] (Nᶜ.indicator X) := by
      rw [hind_eq]
      exact hg.measurable.indicator hNG.compl
    have hmax : μ (Nᶜ \ rvKnowsSet μ G X) = 0 := rvKnowsSet_max_ae hG X hNG.compl hNc_ind
    have hsub : (rvKnowsSet μ G X)ᶜ ⊆ N ∪ (Nᶜ \ rvKnowsSet μ G X) := by
      intro ω hω
      by_cases hωN : ω ∈ N
      · exact Or.inl hωN
      · exact Or.inr ⟨hωN, hω⟩
    exact (ae_iff (μ := μ)).2 (measure_mono_null hsub (measure_union_null hN0 hmax))

/-- Under completeness of $G$ on a finite measure space, a measurable random variable $X$ is
informed about by $G$ if and only if $X$ is $G$-measurable. -/
theorem isInformedAbout_iff_measurable {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {G : MeasurableSpace Ω} (hG : G ≤ m₀)
    [IsCompleteSigmaAlgebra μ G] {X : Ω → ℝ} (hX : Measurable[m₀] X) :
    IsInformedAbout μ G X ↔ Measurable[G] X := by
  rw [isInformedAbout_iff_aestronglyMeasurable hG hX]
  constructor
  · rintro ⟨g, hg, hXg⟩
    let N : Set Ω := {ω | X ω ≠ g ω}
    have hNm₀ : MeasurableSet[m₀] N :=
      measurableSet_ne_of_measurable hX (hg.measurable.mono hG le_rfl)
    have hN0 : μ N = 0 := (ae_iff (μ := μ)).1 hXg
    have hNG : MeasurableSet[G] N :=
      IsCompleteSigmaAlgebra.measurableSet_of_measure_zero N hNm₀ hN0
    intro s hs
    have hpre : X ⁻¹' s = (g ⁻¹' s ∩ Nᶜ) ∪ (X ⁻¹' s ∩ N) := by
      ext ω
      by_cases hω : ω ∈ N
      · simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, hω,
          not_true_eq_false, and_false, and_true, false_or]
      · have heq : X ω = g ω := not_not.1 hω
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, hω,
          not_false_eq_true, and_true, and_false, or_false, heq]
    rw [hpre]
    exact ((hg.measurable hs).inter hNG.compl).union
      (IsCompleteSigmaAlgebra.measurableSet_of_measure_zero (X ⁻¹' s ∩ N)
        ((hX hs).inter hNm₀) (measure_mono_null inter_subset_right hN0))
  · intro hXG
    exact hXG.aestronglyMeasurable

/-- Almost-everywhere equal measurable random variables have the same `IsInformedAbout`
status under a complete $\sigma$-algebra on a finite measure space. -/
theorem isInformedAbout_congr_ae {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {G : MeasurableSpace Ω} (hG : G ≤ m₀) [IsCompleteSigmaAlgebra μ G]
    {X Y : Ω → ℝ} (hX : Measurable[m₀] X) (hY : Measurable[m₀] Y) (hXY : X =ᵐ[μ] Y) :
    IsInformedAbout μ G X ↔ IsInformedAbout μ G Y := by
  rw [isInformedAbout_iff_aestronglyMeasurable hG hX,
    isInformedAbout_iff_aestronglyMeasurable hG hY]
  exact aestronglyMeasurable_congr hXY

/-- A random variable $X$ is common information between $G_1$ and $G_2$ under $\mu$ if
`rvCommonKnowledgeSet μ G₁ G₂ X` holds $\mu$-almost everywhere. -/
def IsCommonInfo {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (X : Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ω ∈ rvCommonKnowledgeSet μ G₁ G₂ X

/-- Definitional unfolding of `IsCommonInfo`. -/
theorem isCommonInfo_def {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (X : Ω → ℝ) :
    IsCommonInfo μ G₁ G₂ X = (∀ᵐ ω ∂μ, ω ∈ rvCommonKnowledgeSet μ G₁ G₂ X) := rfl

/-- Logical characterization of `IsCommonInfo`. -/
theorem isCommonInfo_iff {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (X : Ω → ℝ) :
    IsCommonInfo μ G₁ G₂ X ↔ ∀ᵐ ω ∂μ, ω ∈ rvCommonKnowledgeSet μ G₁ G₂ X := Iff.rfl

/-- Symmetry of `IsCommonInfo` in the two $\sigma$-algebras. -/
theorem isCommonInfo_comm {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (X : Ω → ℝ) :
    IsCommonInfo μ G₁ G₂ X ↔ IsCommonInfo μ G₂ G₁ X := by
  rw [isCommonInfo_iff, isCommonInfo_iff, rvCommonKnowledgeSet_comm]

/-- Under completeness of $G_1$ and $G_2$ on a finite measure space, a measurable random
variable $X$ is common information if and only if both $G_1$ and $G_2$ are informed about $X$. -/
theorem isCommonInfo_iff_and {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {G₁ G₂ : MeasurableSpace Ω} (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀)
    [IsCompleteSigmaAlgebra μ G₁] [IsCompleteSigmaAlgebra μ G₂]
    {X : Ω → ℝ} (hX : Measurable[m₀] X) :
    IsCommonInfo μ G₁ G₂ X ↔ IsInformedAbout μ G₁ X ∧ IsInformedAbout μ G₂ X := by
  rw [isCommonInfo_iff, rvCommonKnowledgeSet_def, ← isInformedAbout_iff,
    isInformedAbout_iff_measurable (inf_le_left.trans hG₁) hX,
    isInformedAbout_iff_measurable hG₁ hX, isInformedAbout_iff_measurable hG₂ hX]
  constructor
  · intro hinf
    exact ⟨Measurable.mono (ma := G₁ ⊓ G₂) (ma' := G₁) hinf inf_le_left le_rfl,
      Measurable.mono (ma := G₁ ⊓ G₂) (ma' := G₂) hinf inf_le_right le_rfl⟩
  · rintro ⟨h1, h2⟩ s hs
    exact (MeasurableSpace.measurableSet_inf (m₁ := G₁) (m₂ := G₂)).mpr ⟨h1 hs, h2 hs⟩

/-- A $\sigma$-algebra $G$ is $\varepsilon$-informed about $X$ under $\mu$ if
$\int \mathrm{Var}[X; \mu \mid G] \, d\mu \le \varepsilon$. -/
def IsEpsInformed {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G : MeasurableSpace Ω) (ε : ℝ) (X : Ω → ℝ) : Prop :=
  @MeasureTheory.integral Ω ℝ _ _ m₀ μ (fun ω ↦ (@condVar Ω m₀ G X μ) ω) ≤ ε

/-- Definitional unfolding of `IsEpsInformed`. -/
theorem isEpsInformed_def {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G : MeasurableSpace Ω) (ε : ℝ) (X : Ω → ℝ) :
    IsEpsInformed μ G ε X =
      (@MeasureTheory.integral Ω ℝ _ _ m₀ μ (fun ω ↦ (@condVar Ω m₀ G X μ) ω) ≤ ε) := rfl

/-- Logical characterization of `IsEpsInformed`. -/
theorem isEpsInformed_iff {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G : MeasurableSpace Ω) (ε : ℝ) (X : Ω → ℝ) :
    IsEpsInformed μ G ε X ↔
      @MeasureTheory.integral Ω ℝ _ _ m₀ μ (fun ω ↦ (@condVar Ω m₀ G X μ) ω) ≤ ε := Iff.rfl

/-- Monotonicity of `IsEpsInformed` in $\varepsilon$. -/
theorem IsEpsInformed.mono_eps {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {G : MeasurableSpace Ω} {ε₁ ε₂ : ℝ} {X : Ω → ℝ}
    (h : IsEpsInformed μ G ε₁ X) (hε : ε₁ ≤ ε₂) : IsEpsInformed μ G ε₂ X :=
  h.trans hε

/-- Monotonicity of `IsEpsInformed` in the conditioning $\sigma$-algebra for square-integrable
random variables on a finite measure space. -/
theorem IsEpsInformed.mono_sigma {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {G₁ G₂ : MeasurableSpace Ω} (hG₁₂ : G₁ ≤ G₂) (hG₂ : G₂ ≤ m₀)
    {ε : ℝ} {X : Ω → ℝ} (hX : MemLp X 2 μ) (h : IsEpsInformed μ G₁ ε X) :
    IsEpsInformed μ G₂ ε X :=
  (@integral_condVar_mono Ω m₀ μ ‹IsFiniteMeasure μ› G₁ G₂ hG₁₂ hG₂ X hX).trans h

/-- Under completeness of $G$ on a finite measure space, a measurable square-integrable random
variable is $0$-informed if and only if $G$ is informed about $X$. -/
theorem isEpsInformed_zero_iff_isInformedAbout {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {G : MeasurableSpace Ω} (hG : G ≤ m₀)
    [IsCompleteSigmaAlgebra μ G] {X : Ω → ℝ} (hXm : Measurable[m₀] X) (hX : MemLp X 2 μ) :
    IsEpsInformed μ G 0 X ↔ IsInformedAbout μ G X := by
  rw [isEpsInformed_iff,
    @integral_condVar_eq_integral_sq_sub Ω m₀ G μ ‹IsFiniteMeasure μ› hG X hX,
    isInformedAbout_iff_aestronglyMeasurable hG hXm]
  have hint : Integrable (fun ω ↦ (X ω - (μ[X | G]) ω) ^ 2) μ :=
    (hX.sub (MeasureTheory.MemLp.condExp one_le_two hX)).integrable_sq
  have hnonneg : 0 ≤ᵐ[μ] fun ω ↦ (X ω - (μ[X | G]) ω) ^ 2 :=
    Eventually.of_forall fun ω ↦ sq_nonneg _
  constructor
  · intro hle
    have heq0 : ∫ ω, (X ω - (μ[X | G]) ω) ^ 2 ∂μ = 0 :=
      le_antisymm hle (integral_nonneg fun ω ↦ sq_nonneg _)
    have hae0 : (fun ω ↦ (X ω - (μ[X | G]) ω) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).1 heq0
    have hXce : X =ᵐ[μ] μ[X | G] := by
      filter_upwards [hae0] with ω hω
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 hω)
    exact ⟨μ[X | G], stronglyMeasurable_condExp, hXce⟩
  · intro haesm
    have hce : μ[X | G] =ᵐ[μ] X :=
      condExp_of_aestronglyMeasurable' hG haesm (hX.integrable one_le_two)
    have hae0 : (fun ω ↦ (X ω - (μ[X | G]) ω) ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hce] with ω hω
      simp [hω]
    rw [integral_congr_ae hae0, integral_zero]

/-- A random variable $X$ is $\varepsilon$-common information between $G_1$ and $G_2$ under
$\mu$ if both $G_1$ and $G_2$ are $\varepsilon$-informed about $X$. -/
def IsEpsCommonInfo {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (ε : ℝ) (X : Ω → ℝ) : Prop :=
  IsEpsInformed μ G₁ ε X ∧ IsEpsInformed μ G₂ ε X

/-- Definitional unfolding of `IsEpsCommonInfo`. -/
theorem isEpsCommonInfo_def {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (ε : ℝ) (X : Ω → ℝ) :
    IsEpsCommonInfo μ G₁ G₂ ε X = (IsEpsInformed μ G₁ ε X ∧ IsEpsInformed μ G₂ ε X) :=
  rfl

/-- Logical characterization of `IsEpsCommonInfo`. -/
theorem isEpsCommonInfo_iff {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (ε : ℝ) (X : Ω → ℝ) :
    IsEpsCommonInfo μ G₁ G₂ ε X ↔ IsEpsInformed μ G₁ ε X ∧ IsEpsInformed μ G₂ ε X :=
  Iff.rfl

/-- Symmetry of `IsEpsCommonInfo` in the two $\sigma$-algebras. -/
theorem isEpsCommonInfo_comm {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (ε : ℝ) (X : Ω → ℝ) :
    IsEpsCommonInfo μ G₁ G₂ ε X ↔ IsEpsCommonInfo μ G₂ G₁ ε X :=
  and_comm

/-- Monotonicity of `IsEpsCommonInfo` in $\varepsilon$. -/
theorem IsEpsCommonInfo.mono_eps {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {G₁ G₂ : MeasurableSpace Ω} {ε₁ ε₂ : ℝ} {X : Ω → ℝ}
    (h : IsEpsCommonInfo μ G₁ G₂ ε₁ X) (hε : ε₁ ≤ ε₂) :
    IsEpsCommonInfo μ G₁ G₂ ε₂ X :=
  ⟨h.1.mono_eps hε, h.2.mono_eps hε⟩

/-- Under completeness of $G_1$ and $G_2$ on a finite measure space, a measurable
square-integrable random variable is $0$-common information if and only if it is common
information. -/
theorem isEpsCommonInfo_zero_iff_isCommonInfo {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {G₁ G₂ : MeasurableSpace Ω}
    (hG₁ : G₁ ≤ m₀) (hG₂ : G₂ ≤ m₀)
    [IsCompleteSigmaAlgebra μ G₁] [IsCompleteSigmaAlgebra μ G₂]
    {X : Ω → ℝ} (hXm : Measurable[m₀] X) (hX : MemLp X 2 μ) :
    IsEpsCommonInfo μ G₁ G₂ 0 X ↔ IsCommonInfo μ G₁ G₂ X := by
  rw [isEpsCommonInfo_iff, isEpsInformed_zero_iff_isInformedAbout hG₁ hXm hX,
    isEpsInformed_zero_iff_isInformedAbout hG₂ hXm hX, isCommonInfo_iff_and hG₁ hG₂ hXm]

/-- A random variable $X$ is $(\delta, \varepsilon)$-known on $B$ by $G$ under $\mu$ if $B$
is $\delta$-nearly in $G$ and the trace $\sigma$-algebra $G|_B$ is $\varepsilon$-informed
about $X|_B$ on the trace-conditioned space `(B, condSubtypeMeasure μ B)`. -/
def RVNearKnowsOn {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G : MeasurableSpace Ω) (δ ε : ℝ) (X : Ω → ℝ) (B : Set Ω) : Prop :=
  NearMem μ G δ B ∧
    @IsEpsInformed B (@Subtype.instMeasurableSpace Ω (· ∈ B) m₀)
      (@condSubtypeMeasure Ω m₀ μ B) (G.comap Subtype.val) ε (fun x : B ↦ X x)

/-- Definitional unfolding of `RVNearKnowsOn`. -/
theorem rvNearKnowsOn_def {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G : MeasurableSpace Ω) (δ ε : ℝ) (X : Ω → ℝ) (B : Set Ω) :
    RVNearKnowsOn μ G δ ε X B =
      (NearMem μ G δ B ∧
        @IsEpsInformed B (@Subtype.instMeasurableSpace Ω (· ∈ B) m₀)
          (@condSubtypeMeasure Ω m₀ μ B) (G.comap Subtype.val) ε (fun x : B ↦ X x)) :=
  rfl

/-- Logical characterization of `RVNearKnowsOn`. -/
theorem rvNearKnowsOn_iff {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G : MeasurableSpace Ω) (δ ε : ℝ) (X : Ω → ℝ) (B : Set Ω) :
    RVNearKnowsOn μ G δ ε X B ↔
      NearMem μ G δ B ∧
        @IsEpsInformed B (@Subtype.instMeasurableSpace Ω (· ∈ B) m₀)
          (@condSubtypeMeasure Ω m₀ μ B) (G.comap Subtype.val) ε (fun x : B ↦ X x) :=
  Iff.rfl

/-- Monotonicity of `RVNearKnowsOn` in $\delta$ and $\varepsilon$. -/
theorem RVNearKnowsOn.mono {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {G : MeasurableSpace Ω} {δ₁ δ₂ ε₁ ε₂ : ℝ} {X : Ω → ℝ} {B : Set Ω}
    (h : RVNearKnowsOn μ G δ₁ ε₁ X B) (hδ : δ₁ ≤ δ₂) (hε : ε₁ ≤ ε₂) :
    RVNearKnowsOn μ G δ₂ ε₂ X B :=
  ⟨h.1.mono_delta hδ, h.2.mono_eps hε⟩

/-- A random variable $X$ is $(\delta, \varepsilon)$-common knowledge on $B$ between $G_1$
and $G_2$ under $\mu$ if $B$ is $\delta$-nearly in both $G_1$ and $G_2$ and $X|_B$ is
$\varepsilon$-common information between $G_1|_B$ and $G_2|_B$ under `condSubtypeMeasure μ B`. -/
def RVNearCommonKnowledgeOn {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (X : Ω → ℝ) (B : Set Ω) : Prop :=
  NearMem μ G₁ δ B ∧ NearMem μ G₂ δ B ∧
    @IsEpsCommonInfo B (@Subtype.instMeasurableSpace Ω (· ∈ B) m₀)
      (@condSubtypeMeasure Ω m₀ μ B)
      (G₁.comap Subtype.val) (G₂.comap Subtype.val) ε (fun x : B ↦ X x)

/-- Definitional unfolding of `RVNearCommonKnowledgeOn`. -/
theorem rvNearCommonKnowledgeOn_def {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (X : Ω → ℝ) (B : Set Ω) :
    RVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B =
      (NearMem μ G₁ δ B ∧ NearMem μ G₂ δ B ∧
        @IsEpsCommonInfo B (@Subtype.instMeasurableSpace Ω (· ∈ B) m₀)
          (@condSubtypeMeasure Ω m₀ μ B)
          (G₁.comap Subtype.val) (G₂.comap Subtype.val) ε (fun x : B ↦ X x)) :=
  rfl

/-- Logical characterization of `RVNearCommonKnowledgeOn`. -/
theorem rvNearCommonKnowledgeOn_iff {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (X : Ω → ℝ) (B : Set Ω) :
    RVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B ↔
      NearMem μ G₁ δ B ∧ NearMem μ G₂ δ B ∧
        @IsEpsCommonInfo B (@Subtype.instMeasurableSpace Ω (· ∈ B) m₀)
          (@condSubtypeMeasure Ω m₀ μ B)
          (G₁.comap Subtype.val) (G₂.comap Subtype.val) ε (fun x : B ↦ X x) :=
  Iff.rfl

/-- $(\delta, \varepsilon)$-common knowledge of $X$ on $B$ splits into individual
$(\delta, \varepsilon)$-knowledge of $X$ on $B$ for $G_1$ and $G_2$. -/
theorem rvNearCommonKnowledgeOn_iff_and {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (X : Ω → ℝ) (B : Set Ω) :
    RVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B ↔
      RVNearKnowsOn μ G₁ δ ε X B ∧ RVNearKnowsOn μ G₂ δ ε X B := by
  rw [rvNearCommonKnowledgeOn_iff, isEpsCommonInfo_iff, rvNearKnowsOn_iff, rvNearKnowsOn_iff]
  tauto

/-- Symmetry of `RVNearCommonKnowledgeOn` in the two $\sigma$-algebras. -/
theorem rvNearCommonKnowledgeOn_comm {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (X : Ω → ℝ) (B : Set Ω) :
    RVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B ↔
      RVNearCommonKnowledgeOn μ G₂ G₁ δ ε X B := by
  rw [rvNearCommonKnowledgeOn_iff_and, rvNearCommonKnowledgeOn_iff_and, and_comm]

/-- Monotonicity of `RVNearCommonKnowledgeOn` in $\delta$ and $\varepsilon$. -/
theorem RVNearCommonKnowledgeOn.mono {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {G₁ G₂ : MeasurableSpace Ω} {δ₁ δ₂ ε₁ ε₂ : ℝ} {X : Ω → ℝ} {B : Set Ω}
    (h : RVNearCommonKnowledgeOn μ G₁ G₂ δ₁ ε₁ X B) (hδ : δ₁ ≤ δ₂) (hε : ε₁ ≤ ε₂) :
    RVNearCommonKnowledgeOn μ G₁ G₂ δ₂ ε₂ X B :=
  ⟨h.1.mono_delta hδ, h.2.1.mono_delta hδ, h.2.2.mono_eps hε⟩

/-- Hierarchical $(\delta, \varepsilon)$-common knowledge of a random variable $X$ on $B$. -/
def HierRVNearCommonKnowledgeOn {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (X : Ω → ℝ) (B : Set Ω) : Prop :=
  ∃ C D : ℕ → Set Ω,
    (∀ n, RVNearKnowsOn μ G₁ δ ε X (C n) ∧ RVNearKnowsOn μ G₂ δ ε X (D n)) ∧
    (∀ n, C (n + 1) ⊆ C n ∩ D n ∧ D (n + 1) ⊆ C n ∩ D n) ∧
    B = ⋂ n, C n ∩ D n

/-- Definitional unfolding of `HierRVNearCommonKnowledgeOn`. -/
theorem hierRVNearCommonKnowledgeOn_def {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (X : Ω → ℝ) (B : Set Ω) :
    HierRVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B =
      (∃ C D : ℕ → Set Ω,
        (∀ n, RVNearKnowsOn μ G₁ δ ε X (C n) ∧ RVNearKnowsOn μ G₂ δ ε X (D n)) ∧
        (∀ n, C (n + 1) ⊆ C n ∩ D n ∧ D (n + 1) ⊆ C n ∩ D n) ∧
        B = ⋂ n, C n ∩ D n) :=
  rfl

/-- Alternating hierarchical $(\delta, \varepsilon)$-common knowledge of a random variable $X$
on $B$. -/
def AltHierRVNearCommonKnowledgeOn {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (X : Ω → ℝ) (B : Set Ω) : Prop :=
  ∃ S : ℕ → Set Ω,
    B = ⋂ n, S n ∧
    (∀ i j, j < i → S i ⊆ S j) ∧
    (∀ n, Odd n → RVNearKnowsOn μ G₁ δ ε X (S n)) ∧
    (∀ n, Even n → RVNearKnowsOn μ G₂ δ ε X (S n))

/-- Definitional unfolding of `AltHierRVNearCommonKnowledgeOn`. -/
theorem altHierRVNearCommonKnowledgeOn_def {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) (G₁ G₂ : MeasurableSpace Ω) (δ ε : ℝ) (X : Ω → ℝ) (B : Set Ω) :
    AltHierRVNearCommonKnowledgeOn μ G₁ G₂ δ ε X B =
      (∃ S : ℕ → Set Ω,
        B = ⋂ n, S n ∧
        (∀ i j, j < i → S i ⊆ S j) ∧
        (∀ n, Odd n → RVNearKnowsOn μ G₁ δ ε X (S n)) ∧
        (∀ n, Even n → RVNearKnowsOn μ G₂ δ ε X (S n))) :=
  rfl

end RandomVariableKnowledge

/-! ### Non-Vacuity Benchmark Witness -/

section NonVacuityWitness

private abbrev fin4PairSigma (a b : Fin 4) : MeasurableSpace (Fin 4) :=
  MeasurableSpace.generateFrom {{a, b}}

private theorem measurableSet_generateFrom_singleton_fin4 {A s : Set (Fin 4)}
    (hs : MeasurableSet[MeasurableSpace.generateFrom {A}] s) :
    s = ∅ ∨ s = A ∨ s = Aᶜ ∨ s = Set.univ := by
  have hs' : MeasurableSet[⊥ ⊔ MeasurableSpace.generateFrom {A}] s := by rwa [bot_sup_eq]
  obtain ⟨G₁, G₂, hG₁, hG₂, rfl⟩ :=
    MeasurableSpace.measurableSet_sup_generateFrom_singleton_iff.1 hs'
  rw [MeasurableSpace.measurableSet_bot_iff] at hG₁ hG₂
  rcases hG₁ with rfl | rfl <;> rcases hG₂ with rfl | rfl
  · left; simp
  · right; right; left; simp
  · right; left; simp
  · right; right; right; simp

/-- Non-vacuity benchmark on `Fin 4` with uniform probability measure `(1/4) • Measure.count` and
non-nested $\sigma$-algebras $G_1 = \sigma(\{0, 1\})$ and $G_2 = \sigma(\{1, 2\})$, jointly
inhabiting exact knowledge, hierarchical and alternating hierarchical common knowledge,
$(\delta, \varepsilon)$-common knowledge of events and random variables, weak common $p$-belief,
completeness via `MeasureTheory.augmentSigma`, `IsInformedAbout`, and `IsEpsCommonInfo` with
non-degenerate positive parameters. -/
theorem defs_nonvacuity_witness :
    ∃ (μ : Measure (Fin 4)) (G₁ G₂ : MeasurableSpace (Fin 4)) (X : Fin 4 → ℝ),
      IsProbabilityMeasure μ ∧
      ¬ (G₁ ≤ G₂) ∧ ¬ (G₂ ≤ G₁) ∧
      IsCompleteSigmaAlgebra μ (@MeasureTheory.augmentSigma (Fin 4) G₁
        (Fin.instMeasurableSpace 4) μ) ∧
      CommonKnowledgeOn G₁ G₂ Set.univ Set.univ ∧
      HierCommonKnowledgeOn G₁ G₂ Set.univ Set.univ ∧
      AltHierCommonKnowledgeOn G₁ G₂ Set.univ Set.univ ∧
      KnowsOn G₁ {0, 1} {0, 1} ∧
      NearCommonKnowledgeOn μ G₁ G₂ (1 / 3) (1 / 3) {0, 1} {0, 1, 2} ∧
      HierNearCommonKnowledgeOn μ G₁ G₂ (1 / 3) (1 / 3) {0, 1} {0, 1, 2} ∧
      AltHierNearCommonKnowledgeOn μ G₁ G₂ (1 / 3) (1 / 3) {0, 1} {0, 1, 2} ∧
      WeakCommonBeliefOn μ G₁ G₂ (1 / 2) {0, 1} {1} ∧
      IsInformedAbout μ G₁ X ∧
      ¬ IsInformedAbout μ G₂ X ∧
      IsCommonInfo μ G₁ G₂ (fun _ ↦ 0) ∧
      ¬ IsCommonInfo μ G₁ G₂ X ∧
      IsEpsCommonInfo μ G₁ G₂ (1 / 4) X ∧
      RVNearCommonKnowledgeOn μ G₁ G₂ (1 / 3) (1 / 4) X {0, 1, 2} ∧
      HierRVNearCommonKnowledgeOn μ G₁ G₂ (1 / 3) (1 / 4) X {0, 1, 2} ∧
      AltHierRVNearCommonKnowledgeOn μ G₁ G₂ (1 / 3) (1 / 4) X {0, 1, 2} := by
  classical
  let μ : Measure (Fin 4) := (1 / 4 : ℝ≥0∞) • Measure.count
  have hμ : IsProbabilityMeasure μ := by
    refine isProbabilityMeasure_iff.2 ?_
    rw [smul_apply, smul_eq_mul, Measure.count_univ]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let E₁ : Set (Fin 4) := {0, 1}
  let E₂ : Set (Fin 4) := {1, 2}
  have hE₁G₁ : MeasurableSet[fin4PairSigma 0 1] E₁ :=
    MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton E₁)
  have hE₂G₂ : MeasurableSet[fin4PairSigma 1 2] E₂ :=
    MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton E₂)
  have h_not_12 : ¬ (fin4PairSigma 0 1 ≤ fin4PairSigma 1 2) := by
    intro hle
    rcases measurableSet_generateFrom_singleton_fin4 (hle E₁ hE₁G₁) with h | h | h | h
    · exact absurd (Set.ext_iff.1 h 0) (by decide)
    · exact absurd (Set.ext_iff.1 h 0) (by decide)
    · exact absurd (Set.ext_iff.1 h 3) (by decide)
    · exact absurd (Set.ext_iff.1 h 2) (by decide)
  have h_not_21 : ¬ (fin4PairSigma 1 2 ≤ fin4PairSigma 0 1) := by
    intro hle
    rcases measurableSet_generateFrom_singleton_fin4 (hle E₂ hE₂G₂) with h | h | h | h
    · exact absurd (Set.ext_iff.1 h 1) (by decide)
    · exact absurd (Set.ext_iff.1 h 2) (by decide)
    · exact absurd (Set.ext_iff.1 h 3) (by decide)
    · exact absurd (Set.ext_iff.1 h 0) (by decide)
  have hμ_real : ∀ s : Set (Fin 4),
      μ.real s = (∑ x : Fin 4, if x ∈ s then (1 : ℝ) else 0) / 4 := by
    intro s
    rw [Measure.real, smul_apply, smul_eq_mul, Measure.count_apply_finite s (Set.toFinite s)]
    have h_eq : (Set.toFinite s).toFinset = Finset.univ.filter (· ∈ s) := by ext x; simp
    rw [h_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    norm_num
    ring
  have h_comp : ∀ G : MeasurableSpace (Fin 4), IsCompleteSigmaAlgebra μ G := by
    intro G
    refine ⟨fun s _ hs0 ↦ ?_⟩
    have hempty : s = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hle : (1 / 4 : ℝ≥0∞) ≤ μ s := by
        calc
          (1 / 4 : ℝ≥0∞) = μ {x} := by simp [μ]
          _ ≤ μ s := measure_mono (Set.singleton_subset_iff.2 hx)
      rw [hs0] at hle
      norm_num at hle
    rw [hempty]
    exact @MeasurableSet.empty (Fin 4) G
  let A : Set (Fin 4) := {0, 1}
  let B : Set (Fin 4) := {0, 1, 2}
  have h_ck_univ : CommonKnowledgeOn (fin4PairSigma 0 1) (fin4PairSigma 1 2) Set.univ Set.univ :=
    ⟨@MeasurableSet.univ (Fin 4) (fin4PairSigma 0 1 ⊓ fin4PairSigma 1 2), Subset.rfl⟩
  have h_hier_univ :
      HierCommonKnowledgeOn (fin4PairSigma 0 1) (fin4PairSigma 1 2) Set.univ Set.univ :=
    ⟨fun _ ↦ Set.univ, fun _ ↦ Set.univ, fun _ ↦
      ⟨⟨@MeasurableSet.univ (Fin 4) (fin4PairSigma 0 1), Subset.rfl⟩,
       ⟨@MeasurableSet.univ (Fin 4) (fin4PairSigma 1 2), Subset.rfl⟩⟩,
      fun _ ↦ ⟨by simp, by simp⟩, by simp⟩
  have h_alt_univ :
      AltHierCommonKnowledgeOn (fin4PairSigma 0 1) (fin4PairSigma 1 2) Set.univ Set.univ :=
    ⟨fun _ ↦ Set.univ, by simp, fun _ _ _ ↦ Subset.rfl,
      fun _ _ ↦ ⟨@MeasurableSet.univ (Fin 4) (fin4PairSigma 0 1), Subset.rfl⟩,
      fun _ _ ↦ ⟨@MeasurableSet.univ (Fin 4) (fin4PairSigma 1 2), Subset.rfl⟩⟩
  have h_knows : KnowsOn (fin4PairSigma 0 1) A A := ⟨hE₁G₁, Subset.rfl⟩
  have h_nck :
      NearCommonKnowledgeOn μ (fin4PairSigma 0 1) (fin4PairSigma 1 2) (1 / 3) (1 / 3) A B := by
    refine ⟨⟨E₁, hE₁G₁, ?_⟩, ⟨E₂, hE₂G₂, ?_⟩, ?_⟩
    · rw [hμ_real, hμ_real, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [Set.mem_symmDiff, B, E₁]; norm_num
    · rw [hμ_real, hμ_real, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [Set.mem_symmDiff, B, E₂]; norm_num
    · rw [nearSubset_iff, hμ_real, hμ_real, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [B, A]; norm_num
  have h_hier_nck :
      HierNearCommonKnowledgeOn μ (fin4PairSigma 0 1) (fin4PairSigma 1 2)
        (1 / 3) (1 / 3) A B := by
    rw [nearCommonKnowledgeOn_iff_and] at h_nck
    exact ⟨fun _ ↦ B, fun _ ↦ B, fun _ ↦ h_nck, fun _ ↦ ⟨by simp, by simp⟩,
      by simp [Set.iInter_const]⟩
  have h_alt_nck :
      AltHierNearCommonKnowledgeOn μ (fin4PairSigma 0 1) (fin4PairSigma 1 2)
        (1 / 3) (1 / 3) A B := by
    rw [nearCommonKnowledgeOn_iff_and] at h_nck
    exact ⟨fun _ ↦ B, by simp [Set.iInter_const], fun _ _ _ ↦ Subset.rfl,
      fun _ _ ↦ h_nck.1, fun _ _ ↦ h_nck.2⟩
  have hcond_real : ∀ s t : Set (Fin 4),
      (μ[|s]).real t = (μ.real s)⁻¹ * μ.real (s ∩ t) := by
    intro s t
    rw [measureReal_def, cond_apply MeasurableSpace.measurableSet_top, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
  have h_wcb : WeakCommonBeliefOn μ (fin4PairSigma 0 1) (fin4PairSigma 1 2) (1 / 2) A {1} := by
    have h_inter : ({1} : Set (Fin 4)) = E₁ ∩ E₂ := by ext x; fin_cases x <;> simp [E₁, E₂]
    refine ⟨E₁, E₂, hE₁G₁, hE₂G₂, h_inter, ?_, ?_, ?_, ?_⟩
    · rw [hcond_real, hμ_real, hμ_real, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [E₁, E₂]; norm_num
    · rw [hcond_real, hμ_real, hμ_real, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [E₁, E₂]; norm_num
    · rw [hcond_real, hμ_real, hμ_real, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [E₁, A]; norm_num
    · rw [hcond_real, hμ_real, hμ_real, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [E₂, A]; norm_num
  let X : Fin 4 → ℝ := ![0, 0, 1, 1]
  have hXm : Measurable X := Measurable.of_discrete
  have hX2 : MemLp X 2 μ := by
    refine MemLp.of_bound hXm.aestronglyMeasurable 1 (Eventually.of_forall fun i ↦ ?_)
    fin_cases i <;> simp [X]
  have h_comp1 := h_comp (fin4PairSigma 0 1)
  have h_comp2 := h_comp (fin4PairSigma 1 2)
  have h_inf1 : IsInformedAbout μ (fin4PairSigma 0 1) X := by
    rw [isInformedAbout_iff_measurable le_top hXm]
    have hXind : X = E₁ᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
      ext i; fin_cases i <;> simp [X, E₁]
    have h1 : Measurable[fin4PairSigma 0 1] (fun _ : Fin 4 ↦ (1 : ℝ)) := measurable_const
    rw [hXind]
    exact h1.indicator hE₁G₁.compl
  have h_not_inf2 : ¬ IsInformedAbout μ (fin4PairSigma 1 2) X := by
    rw [isInformedAbout_iff_measurable le_top hXm]
    intro hXG₂
    have hpre : X ⁻¹' {0} = E₁ := by ext i; fin_cases i <;> simp [X, E₁]
    have hE₁G₂ : MeasurableSet[fin4PairSigma 1 2] E₁ := by
      rw [← hpre]; exact hXG₂ (measurableSet_singleton 0)
    exact h_not_12 (MeasurableSpace.generateFrom_le (by rintro s rfl; exact hE₁G₂))
  have h_int_fintype : ∀ (s : Set (Fin 4)) (g : Fin 4 → ℝ),
      ∫ ω in s, g ω ∂μ = (1 / 4 : ℝ) * ∑ ω : Fin 4, if ω ∈ s then g ω else 0 := by
    intro s g
    rw [← integral_indicator MeasurableSpace.measurableSet_top,
      integral_fintype Integrable.of_finite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have h_sing : μ.real {ω} = 1 / 4 := by
      rw [hμ_real, Fin.sum_univ_four]; fin_cases ω <;> simp
    rw [h_sing, smul_eq_mul]
    by_cases hω : ω ∈ s <;> simp [hω]
  have hmeanX : ∫ ω, X ω ∂μ = 1 / 2 := by
    rw [← setIntegral_univ, h_int_fintype Set.univ X, Fin.sum_univ_four]; simp [X]; norm_num
  have hVarX : Var[X; μ] = 1 / 4 := by
    rw [variance_eq_integral hXm.aemeasurable]
    simp_rw [hmeanX]
    rw [← setIntegral_univ, h_int_fintype Set.univ (fun ω ↦ (X ω - 1 / 2) ^ 2),
      Fin.sum_univ_four]
    simp [X]; norm_num
  have h_eps_ci : IsEpsCommonInfo μ (fin4PairSigma 0 1) (fin4PairSigma 1 2) (1 / 4) X := by
    rw [isEpsCommonInfo_iff, isEpsInformed_iff, isEpsInformed_iff]
    exact ⟨(integral_condVar_le_variance le_top hX2).trans_eq hVarX,
      (integral_condVar_le_variance le_top hX2).trans_eq hVarX⟩
  have hBm : MeasurableSet B := MeasurableSpace.measurableSet_top
  have hBreal : μ.real B = 3 / 4 := by
    rw [hμ_real, Fin.sum_univ_four]; simp [B]; norm_num
  have hBpos : 0 < μ.real B := by rw [hBreal]; norm_num
  have hprobB : IsProbabilityMeasure (condSubtypeMeasure μ B) :=
    isProbabilityMeasure_condSubtypeMeasure hBm hBpos
  have hXB2 : MemLp (fun x : B ↦ X x) 2 (condSubtypeMeasure μ B) :=
    memLp_comp_coe_condSubtypeMeasure hBm hBpos hX2
  have hVarXB : Var[fun x : B ↦ X x; condSubtypeMeasure μ B] = 2 / 9 := by
    have hXBm : Measurable (fun x : B ↦ X x) := hXm.comp measurable_subtype_coe
    rw [variance_eq_integral hXBm.aemeasurable]
    have hmean : ∫ x : B, X x ∂(condSubtypeMeasure μ B) = 1 / 3 := by
      rw [integral_condSubtypeMeasure hBm Integrable.of_finite.integrableOn, hBreal,
        h_int_fintype B X, Fin.sum_univ_four]
      simp [B, X]; norm_num
    simp_rw [hmean]
    have hsub := integral_condSubtypeMeasure (μ := μ) (f := fun ω ↦ (X ω - 1 / 3) ^ 2) hBm
      Integrable.of_finite.integrableOn
    rw [hsub, hBreal, h_int_fintype B (fun ω ↦ (X ω - 1 / 3) ^ 2), Fin.sum_univ_four]
    simp [B, X]; norm_num
  have h_rv_nck :
      RVNearCommonKnowledgeOn μ (fin4PairSigma 0 1) (fin4PairSigma 1 2) (1 / 3) (1 / 4) X B := by
    refine ⟨h_nck.1, h_nck.2.1, ?_, ?_⟩
    · rw [isEpsInformed_iff]
      exact (@integral_condVar_le_variance B
        (@Subtype.instMeasurableSpace (Fin 4) (· ∈ B) (Fin.instMeasurableSpace 4))
        ((fin4PairSigma 0 1).comap Subtype.val) (condSubtypeMeasure μ B) hprobB
        (MeasurableSpace.comap_mono le_top) (fun x : B ↦ X x) hXB2).trans
        (by rw [hVarXB]; norm_num)
    · rw [isEpsInformed_iff]
      exact (@integral_condVar_le_variance B
        (@Subtype.instMeasurableSpace (Fin 4) (· ∈ B) (Fin.instMeasurableSpace 4))
        ((fin4PairSigma 1 2).comap Subtype.val) (condSubtypeMeasure μ B) hprobB
        (MeasurableSpace.comap_mono le_top) (fun x : B ↦ X x) hXB2).trans
        (by rw [hVarXB]; norm_num)
  have h_hier_rv_nck :
      HierRVNearCommonKnowledgeOn μ (fin4PairSigma 0 1) (fin4PairSigma 1 2)
        (1 / 3) (1 / 4) X B := by
    rw [rvNearCommonKnowledgeOn_iff_and] at h_rv_nck
    exact ⟨fun _ ↦ B, fun _ ↦ B, fun _ ↦ h_rv_nck, fun _ ↦ ⟨by simp, by simp⟩,
      by simp [Set.iInter_const]⟩
  have h_alt_rv_nck :
      AltHierRVNearCommonKnowledgeOn μ (fin4PairSigma 0 1) (fin4PairSigma 1 2)
        (1 / 3) (1 / 4) X B := by
    rw [rvNearCommonKnowledgeOn_iff_and] at h_rv_nck
    exact ⟨fun _ ↦ B, by simp [Set.iInter_const], fun _ _ _ ↦ Subset.rfl,
      fun _ _ ↦ h_rv_nck.1, fun _ _ ↦ h_rv_nck.2⟩
  have h_ci0 : IsCommonInfo μ (fin4PairSigma 0 1) (fin4PairSigma 1 2) (fun _ ↦ 0) := by
    rw [isCommonInfo_iff_and le_top le_top measurable_const,
      isInformedAbout_iff_measurable le_top measurable_const,
      isInformedAbout_iff_measurable le_top measurable_const]
    exact ⟨measurable_const, measurable_const⟩
  have h_not_ci : ¬ IsCommonInfo μ (fin4PairSigma 0 1) (fin4PairSigma 1 2) X := by
    rw [isCommonInfo_iff_and le_top le_top hXm]
    exact fun h ↦ h_not_inf2 h.2
  exact ⟨μ, fin4PairSigma 0 1, fin4PairSigma 1 2, X, hμ, h_not_12, h_not_21, inferInstance,
    h_ck_univ, h_hier_univ, h_alt_univ, h_knows, h_nck, h_hier_nck, h_alt_nck, h_wcb,
    h_inf1, h_not_inf2, h_ci0, h_not_ci, h_eps_ci, h_rv_nck, h_hier_rv_nck, h_alt_rv_nck⟩

end NonVacuityWitness

end Papers.arxiv_2606_11902
