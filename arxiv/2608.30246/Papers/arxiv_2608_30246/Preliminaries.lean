module

/- Source paper attribution (adapted work):
   Adapted from: Mateus Jesus de Arruda Campos, Gabriel Fernandes, and Vinicius de Oliveira
   Rodrigues, "A Borel Concept Class of VC Dimension One with a Non-PAC Consistent Learner
   in ZFC", arXiv:2608.30246v1, https://arxiv.org/abs/2608.30246v1. Copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Preliminaries on Vapnik–Chervonenkis Dimension, Borel Concept Classes, and PAC Learning

Foundational definitions and basic properties for Section 2 of Campos, Fernandes, and Rodrigues
(`arXiv:2608.30246v1`): concept-class traces, Vapnik–Chervonenkis dimension in `ℕ∞` bridged to
`ProbabilityTheory.ShattersSet` and `ProbabilityTheory.HasVCDimLe`, VC dimension of inclusion
chains and invariance under symmetric-difference translation, Borel concept classes on topological
and Polish spaces, `Fin 2`-valued characteristic functions and $C$-labeled samples, proper learning
rules and consistency, true risk and bad-sample events, distribution-free PAC learnability (both in
`Measure.real` and explicit outer-measure form), and the Blumer–Ehrenfeucht–Haussler–Warmuth
non-triviality, well-behavedness, and universal separability conditions.

## Main declarations

- `Papers.arxiv_2608_30246.conceptTrace`,
  `Papers.arxiv_2608_30246.conceptTrace_eq_powerset_iff_shattersSet`,
  `Papers.arxiv_2608_30246.vcDim`, `Papers.arxiv_2608_30246.vcDim_le_natCast_iff`,
  `Papers.arxiv_2608_30246.vcDim_eq_one_of_isChain`,
  `Papers.arxiv_2608_30246.vcDim_symmDiff_image`:
  trace $\mathcal{C} \mathbin{\upharpoonright} F$, shattering equivalence, VC dimension in `ℕ∞`,
  chain VC dimension, and symmetric-difference translation invariance.
- `Papers.arxiv_2608_30246.borel_pi_eq_pi_borel`, `Papers.arxiv_2608_30246.IsBorelConceptClass`,
  `Papers.arxiv_2608_30246.charFun`, `Papers.arxiv_2608_30246.labeledSample`,
  `Papers.arxiv_2608_30246.LearningRule`, `Papers.arxiv_2608_30246.IsConsistentLearner`:
  product Borel $\sigma$-algebra identity on Polish spaces, Borel concept classes, binary
  characteristic functions, $C$-labeled samples, proper learning rules, and consistent learners.
- `Papers.arxiv_2608_30246.trueRisk`, `Papers.arxiv_2608_30246.badSampleEvent`,
  `Papers.arxiv_2608_30246.IsPACLearner`, `Papers.arxiv_2608_30246.isPACLearner_iff_outerMeasure`,
  `Papers.arxiv_2608_30246.IsPACLearnable`, `Papers.arxiv_2608_30246.IsConsistentlyPACLearnable`:
  true risk, bad-sample events, and PAC / consistent PAC learnability.
- `Papers.arxiv_2608_30246.IsTrivialConceptClass`,
  `Papers.arxiv_2608_30246.IsNontrivialConceptClass`,
  `Papers.arxiv_2608_30246.behwSingleSampleEvent`, `Papers.arxiv_2608_30246.behwDoubleSampleEvent`,
  `Papers.arxiv_2608_30246.IsWellBehavedConceptClass`,
  `Papers.arxiv_2608_30246.IsUniversallySeparable`:
  Blumer–Ehrenfeucht–Haussler–Warmuth regularity and non-triviality predicates.

## Source correspondence

Corresponds to `sections/02-preliminaries.tex`
(`\label{sec:preliminaries}`):
- Lines 7–21 (trace, shattering, and VC dimension): `conceptTrace`,
  `conceptTrace_eq_powerset_iff_shattersSet`, `vcDim`, `vcDim_le_natCast_iff`,
  `vcDim_lt_top_iff`, `vcDim_eq_top_iff`, `hasVCDimLe_one_of_isChain`,
  `shattersSet_singleton_of_empty_mem_of_univ_mem`, `vcDim_eq_one_of_isChain`,
  `shattersSet_symmDiff_image_iff`, `hasVCDimLe_symmDiff_image_iff`, `vcDim_symmDiff_image`,
  `vcDim_closedLeftHalfRays`, `vcDim_univ_int`.
- Lines 30–71 (Borel concept classes, product Borel $\sigma$-algebra, labeled samples, proper
  learning rules, and consistency): `borel_pi_eq_pi_borel`, `IsBorelConceptClass`,
  `IsBorelConceptClass.insert`, `IsBorelConceptClass.union`, `IsBorelConceptClass.symmDiff_image`,
  `isBorelConceptClass_closedLeftHalfRays`, `charFun`, `labeledSample`, `LearningRule`,
  `IsConsistentLearner`, `IsConsistentLearner.notMem_symmDiff`.
- `\label{def:true-risk}` (lines 73–91, true risk and bad-sample event): `trueRisk`,
  `trueRisk_nonneg`, `trueRisk_le_one`, `trueRisk_mem_Icc`, `ofReal_trueRisk`,
  `trueRisk_eq_zero_of_eq`, `trueRisk_univ_eq_one_of_measure_eq_zero`, `badSampleEvent`,
  `badSampleEvent_anti`, `badSampleEvent_eq_empty_of_one_le`.
- `\label{def:pac}` (lines 96–110, PAC learner, PAC learnability, consistent PAC learnability):
  `IsPACLearner`, `isPACLearner_iff_outerMeasure`,
  `not_isPACLearner_of_outerMeasure_badSampleEvent_eq_one`, `IsPACLearnable`,
  `IsConsistentlyPACLearnable`, `not_isConsistentlyPACLearnable_of_consistent_not_pac`.
- Lines 114–129 (Blumer–Ehrenfeucht–Haussler–Warmuth non-triviality, well-behavedness, and
  universal separability): `IsTrivialConceptClass`, `IsNontrivialConceptClass`,
  `vcDim_le_one_of_isTrivialConceptClass`, `isNontrivialConceptClass_of_two_le_vcDim`,
  `isNontrivialConceptClass_of_vcDim_eq_top`, `isNontrivialConceptClass_univ_int`,
  `behwSingleSampleEvent`, `badSampleEvent_subset_behwSingleSampleEvent`,
  `behwSingleSampleEvent_symmDiff_image_empty`, `behwDoubleSampleEvent`,
  `mem_behwDoubleSampleEvent_iff_exists_finset`, `mem_behwDoubleSampleEvent_iff_sum_indicator`,
  `behwDoubleSampleEvent_symmDiff_image_empty`, `IsWellBehavedConceptClass`,
  `IsUniversallySeparable`, `IsUniversallySeparable.of_countable`,
  `IsUniversallySeparable.symmDiff_image`, `isUniversallySeparable_closedLeftHalfRays`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology symmDiff

namespace Papers.arxiv_2608_30246

/-! ### 1. Trace, Shattering, and Vapnik–Chervonenkis Dimension -/

section TraceAndVCDim
variable {X : Type*}

/-- Trace $\mathcal{C} \mathbin{\upharpoonright} F := \{H \cap F : H \in \mathcal{C}\}$ of a
concept class $\mathcal{C} \subseteq \mathcal{P}(X)$ on a subset $F \subseteq X$. -/
def conceptTrace (𝒞 : Set (Set X)) (F : Set X) : Set (Set X) :=
  (fun H : Set X ↦ H ∩ F) '' 𝒞

/-- Definitional expansion of `conceptTrace`. -/
lemma conceptTrace_def (𝒞 : Set (Set X)) (F : Set X) :
    conceptTrace 𝒞 F = (fun H : Set X ↦ H ∩ F) '' 𝒞 := rfl

@[simp, grind =]
theorem mem_conceptTrace_iff {𝒞 : Set (Set X)} {F T : Set X} :
    T ∈ conceptTrace 𝒞 F ↔ ∃ H ∈ 𝒞, H ∩ F = T := Iff.rfl

@[simp]
theorem conceptTrace_empty_left (F : Set X) :
    conceptTrace (∅ : Set (Set X)) F = ∅ :=
  image_empty _

@[simp]
theorem conceptTrace_empty_right {𝒞 : Set (Set X)} (h𝒞 : 𝒞.Nonempty) :
    conceptTrace 𝒞 (∅ : Set X) = {∅} := by
  simpa [conceptTrace_def, inter_empty] using h𝒞.image_const (∅ : Set X)

@[simp]
theorem conceptTrace_nonempty_iff {𝒞 : Set (Set X)} {F : Set X} :
    (conceptTrace 𝒞 F).Nonempty ↔ 𝒞.Nonempty :=
  image_nonempty

/-- Covariant monotonicity of `conceptTrace` in the concept class $\mathcal{C}$. -/
theorem conceptTrace_mono {𝒞 𝒟 : Set (Set X)} (h : 𝒞 ⊆ 𝒟) (F : Set X) :
    conceptTrace 𝒞 F ⊆ conceptTrace 𝒟 F :=
  image_mono h

/-- A concept class $\mathcal{C}$ has full powerset trace $\mathcal{C} \mathbin{\upharpoonright} F
= \mathcal{P}(F)$ if and only if $\mathcal{C}$ shatters $F$. -/
theorem conceptTrace_eq_powerset_iff_shattersSet {𝒞 : Set (Set X)} {F : Set X} :
    conceptTrace 𝒞 F = 𝒫 F ↔ ShattersSet 𝒞 F := by
  rw [conceptTrace_def, shattersSet_iff_image_inter_eq_powerset]
  simp only [inter_comm]

/-- Vapnik–Chervonenkis dimension
$\mathrm{VCdim}(\mathcal{C}) := \sup \{|F| : F \subseteq X \text{ finite and shattered}\}$
valued in $\mathbb{N}_\infty$ (`⊤` when arbitrarily large finite subsets are shattered, and `0`
when $\mathcal{C} = \emptyset$). -/
def vcDim (𝒞 : Set (Set X)) : ℕ∞ :=
  sSup ((fun F : Finset X ↦ (F.card : ℕ∞)) '' {F : Finset X | ShattersSet 𝒞 (F : Set X)})

/-- Definitional expansion of `vcDim`. -/
lemma vcDim_def (𝒞 : Set (Set X)) :
    vcDim 𝒞 =
      sSup ((fun F : Finset X ↦ (F.card : ℕ∞)) '' {F : Finset X | ShattersSet 𝒞 (F : Set X)}) :=
  rfl

/-- Every finite subset $F$ shattered by $\mathcal{C}$ has cardinality at most `vcDim 𝒞`. -/
theorem le_vcDim_of_shattersSet {𝒞 : Set (Set X)} {F : Finset X}
    (h : ShattersSet 𝒞 (F : Set X)) : (F.card : ℕ∞) ≤ vcDim 𝒞 :=
  le_sSup ⟨F, h, rfl⟩

/-- `vcDim 𝒞 ≤ d` in $\mathbb{N}_\infty$ is equivalent to `HasVCDimLe 𝒞 d`. -/
@[simp, grind =]
theorem vcDim_le_natCast_iff {𝒞 : Set (Set X)} {d : ℕ} :
    vcDim 𝒞 ≤ (d : ℕ∞) ↔ HasVCDimLe 𝒞 d := by
  rw [vcDim_def, sSup_le_iff, forall_mem_image, hasVCDimLe_iff_forall_card_gt]
  refine ⟨fun h S hd hshat ↦ not_le_of_gt hd (Nat.cast_le.mp (h hshat)), fun h S hshat ↦ ?_⟩
  by_contra! hgt
  exact h S (Nat.cast_lt.mp hgt) hshat

/-- `vcDim 𝒞 ≤ 0` holds if and only if `HasVCDimLe 𝒞 0`. -/
theorem vcDim_le_zero_iff {𝒞 : Set (Set X)} :
    vcDim 𝒞 ≤ 0 ↔ HasVCDimLe 𝒞 0 :=
  vcDim_le_natCast_iff (d := 0)

/-- `vcDim 𝒞 = 0` holds if and only if `HasVCDimLe 𝒞 0`. -/
theorem vcDim_eq_zero_iff {𝒞 : Set (Set X)} :
    vcDim 𝒞 = 0 ↔ HasVCDimLe 𝒞 0 := by
  rw [← nonpos_iff_eq_zero, vcDim_le_zero_iff]

/-- `vcDim 𝒞 ≤ 1` holds if and only if `HasVCDimLe 𝒞 1`. -/
theorem vcDim_le_one_iff {𝒞 : Set (Set X)} :
    vcDim 𝒞 ≤ 1 ↔ HasVCDimLe 𝒞 1 :=
  vcDim_le_natCast_iff (d := 1)

/-- `vcDim 𝒞 < ⊤` holds if and only if $\mathcal{C}$ satisfies `HasVCDimLe 𝒞 d` for some
$d \in \mathbb{N}$. -/
theorem vcDim_lt_top_iff {𝒞 : Set (Set X)} :
    vcDim 𝒞 < ⊤ ↔ ∃ d : ℕ, HasVCDimLe 𝒞 d := by
  refine ⟨fun h ↦ ?_,
    fun ⟨d, hd⟩ ↦ (vcDim_le_natCast_iff.mpr hd).trans_lt (ENat.natCast_lt_top d)⟩
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp h.ne
  exact ⟨d, vcDim_le_natCast_iff.mp hd.symm.le⟩

/-- `vcDim 𝒞 = ⊤` holds if and only if $\mathcal{C}$ shatters a finite subset of every cardinality
$d \in \mathbb{N}$. -/
theorem vcDim_eq_top_iff {𝒞 : Set (Set X)} :
    vcDim 𝒞 = ⊤ ↔ ∀ d : ℕ, ∃ F : Finset X, F.card = d ∧ ShattersSet 𝒞 (F : Set X) := by
  refine ⟨fun h d ↦ ?_, fun h ↦ ?_⟩
  · have hnot : ¬ HasVCDimLe 𝒞 d := by
      rw [← vcDim_le_natCast_iff, h]
      exact not_le_of_gt (ENat.natCast_lt_top d)
    rw [hasVCDimLe_iff] at hnot
    push Not at hnot
    obtain ⟨S, hcard, hshat⟩ := hnot
    obtain ⟨F, hFS, hFcard⟩ := Finset.exists_subset_card_eq (by omega : d ≤ S.card)
    exact ⟨F, hFcard, hshat.mono_right (Finset.coe_subset.mpr hFS)⟩
  · by_contra hne
    obtain ⟨d, hd⟩ := vcDim_lt_top_iff.mp (lt_top_iff_ne_top.mpr hne)
    obtain ⟨F, hcard, hshat⟩ := h (d + 1)
    exact hasVCDimLe_iff.mp hd F hcard hshat

/-- The empty concept class on $X$ has VC dimension $0$. -/
@[simp, grind =]
theorem vcDim_empty (X : Type*) : vcDim (∅ : Set (Set X)) = 0 :=
  vcDim_eq_zero_iff.mpr (hasVCDimLe_empty 0)

/-- Every singleton concept class $\{C\}$ has VC dimension $0$. -/
@[simp, grind =]
theorem vcDim_singleton (C : Set X) : vcDim ({C} : Set (Set X)) = 0 :=
  vcDim_eq_zero_iff.mpr (hasVCDimLe_singleton C 0)

/-- Monotonicity of `vcDim` under inclusion $\mathcal{C} \subseteq \mathcal{D}$. -/
theorem vcDim_mono {𝒞 𝒟 : Set (Set X)} (h : 𝒞 ⊆ 𝒟) : vcDim 𝒞 ≤ vcDim 𝒟 :=
  sSup_le_sSup (image_mono fun _ hF ↦ hF.mono_left h)

/-- Every concept class totally ordered by inclusion has VC dimension at most $1$. -/
theorem hasVCDimLe_one_of_isChain {𝒞 : Set (Set X)} (hchain : IsChain (· ⊆ ·) 𝒞) :
    HasVCDimLe 𝒞 1 := by
  classical
  rw [hasVCDimLe_iff]
  intro S hS hshat
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
  have hpair : ShattersSet 𝒞 ({a, b} : Set X) := by simpa using hshat
  obtain ⟨C₁, hC₁, h1⟩ := shattersSet_iff.mp hpair (show ({a} : Set X) ⊆ {a, b} by simp)
  obtain ⟨C₂, hC₂, h2⟩ := shattersSet_iff.mp hpair (show ({b} : Set X) ⊆ {a, b} by simp)
  have ha₁ : a ∈ C₁ := (h1.symm ▸ mem_singleton a).2
  have hb₁ : b ∉ C₁ := fun hb ↦ hab ((mem_singleton_iff.mp (h1 ▸ ⟨by simp, hb⟩)).symm)
  have hb₂ : b ∈ C₂ := (h2.symm ▸ mem_singleton b).2
  have ha₂ : a ∉ C₂ := fun ha ↦ hab (mem_singleton_iff.mp (h2 ▸ ⟨by simp, ha⟩))
  rcases hchain.total hC₁ hC₂ with hsub | hsub
  · exact ha₂ (hsub ha₁)
  · exact hb₁ (hsub hb₂)

/-- Any concept class containing both $\emptyset$ and $X$ shatters every singleton $\{x\}$. -/
theorem shattersSet_singleton_of_empty_mem_of_univ_mem {𝒞 : Set (Set X)} (h0 : ∅ ∈ 𝒞)
    (h1 : Set.univ ∈ 𝒞) (x : X) : ShattersSet 𝒞 {x} := by
  rw [shattersSet_iff]
  intro T hT
  rcases subset_singleton_iff_eq.mp hT with rfl | rfl
  · exact ⟨∅, h0, inter_empty {x}⟩
  · exact ⟨Set.univ, h1, inter_univ {x}⟩

/-- On a nonempty space $X$, any inclusion chain containing $\emptyset$ and $X$ has exact VC
dimension $1$. -/
theorem vcDim_eq_one_of_isChain [Nonempty X] {𝒞 : Set (Set X)} (hchain : IsChain (· ⊆ ·) 𝒞)
    (h0 : ∅ ∈ 𝒞) (h1 : Set.univ ∈ 𝒞) : vcDim 𝒞 = 1 := by
  refine le_antisymm (vcDim_le_one_iff.mpr (hasVCDimLe_one_of_isChain hchain)) ?_
  obtain ⟨x⟩ := ‹Nonempty X›
  have hshat : ShattersSet 𝒞 (({x} : Finset X) : Set X) := by
    simpa using shattersSet_singleton_of_empty_mem_of_univ_mem h0 h1 x
  simpa using le_vcDim_of_shattersSet hshat

private lemma shattersSet_symmDiff_image_of_shattersSet {𝒞 : Set (Set X)} {C S : Set X}
    (h : ShattersSet 𝒞 S) : ShattersSet ((· ∆ C) '' 𝒞) S := by
  rw [shattersSet_iff]
  intro T hT
  have hsub : T ∆ (S ∩ C) ⊆ S :=
    symmDiff_le_sup.trans (union_subset hT inter_subset_left)
  obtain ⟨H, hH, hSH⟩ := shattersSet_iff.mp h hsub
  refine ⟨H ∆ C, ⟨H, hH, rfl⟩, ?_⟩
  rw [inf_symmDiff_distrib_left, hSH, symmDiff_symmDiff_cancel_right]

/-- Symmetric-difference translation by $C \subseteq X$ preserves `ShattersSet`. -/
@[simp high]
theorem shattersSet_symmDiff_image_iff {𝒞 : Set (Set X)} {C S : Set X} :
    ShattersSet ((· ∆ C) '' 𝒞) S ↔ ShattersSet 𝒞 S := by
  refine ⟨fun h ↦ ?_, shattersSet_symmDiff_image_of_shattersSet⟩
  have h2 := shattersSet_symmDiff_image_of_shattersSet (C := C) h
  rwa [image_image, show (fun x : Set X ↦ (x ∆ C) ∆ C) = id from
    funext fun x ↦ by rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]; rfl, image_id] at h2

/-- Symmetric-difference translation by $C \subseteq X$ preserves `HasVCDimLe`. -/
@[simp high]
theorem hasVCDimLe_symmDiff_image_iff {𝒞 : Set (Set X)} {C : Set X} {d : ℕ} :
    HasVCDimLe ((· ∆ C) '' 𝒞) d ↔ HasVCDimLe 𝒞 d := by
  simp only [hasVCDimLe_iff, shattersSet_symmDiff_image_iff]

/-- Symmetric-difference translation by $C \subseteq X$ preserves `vcDim`. -/
@[simp]
theorem vcDim_symmDiff_image (𝒞 : Set (Set X)) (C : Set X) :
    vcDim ((· ∆ C) '' 𝒞) = vcDim 𝒞 := by
  simp only [vcDim_def, shattersSet_symmDiff_image_iff]

end TraceAndVCDim

/-! ### 2. Borel Concept Classes, Labeled Samples, Proper Learning Rules, and Consistency -/

/-- On a Polish space $X$, the Borel $\sigma$-algebra of the finite product $X^m$ coincides with
the $m$-fold product of the Borel $\sigma$-algebra of $X$. -/
theorem borel_pi_eq_pi_borel (X : Type*) [TopologicalSpace X] [PolishSpace X] (m : ℕ) :
    borel (Fin m → X) = @MeasurableSpace.pi (Fin m) (fun _ ↦ X) fun _ ↦ borel X := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  exact BorelSpace.measurable_eq.symm

section BorelConceptClass

/-- A concept class $\mathcal{C} \subseteq \mathcal{P}(X)$ on a topological space $X$ is Borel if
every concept $C \in \mathcal{C}$ is a Borel measurable subset of $X$. -/
def IsBorelConceptClass {X : Type*} [TopologicalSpace X] (𝒞 : Set (Set X)) : Prop :=
  ∀ ⦃C : Set X⦄, C ∈ 𝒞 → MeasurableSet[borel X] C

/-- Definitional expansion of `IsBorelConceptClass`. -/
lemma isBorelConceptClass_def {X : Type*} [TopologicalSpace X] (𝒞 : Set (Set X)) :
    IsBorelConceptClass 𝒞 = (∀ ⦃C : Set X⦄, C ∈ 𝒞 → MeasurableSet[borel X] C) := rfl

@[simp, grind =]
theorem isBorelConceptClass_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {𝒞 : Set (Set X)} :
    IsBorelConceptClass 𝒞 ↔ ∀ ⦃C : Set X⦄, C ∈ 𝒞 → MeasurableSet C := by
  have h : borel X = ‹MeasurableSpace X› := BorelSpace.measurable_eq.symm
  rw [isBorelConceptClass_def, h]

/-- Every member of a Borel concept class is measurable. -/
theorem IsBorelConceptClass.measurableSet {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {𝒞 : Set (Set X)} (h𝒞 : IsBorelConceptClass 𝒞) {C : Set X} (hC : C ∈ 𝒞) :
    MeasurableSet C :=
  isBorelConceptClass_iff.mp h𝒞 hC

/-- Every subclass of a Borel concept class is Borel. -/
theorem IsBorelConceptClass.mono {X : Type*} [TopologicalSpace X]
    {𝒞 𝒟 : Set (Set X)} (h : 𝒞 ⊆ 𝒟) (h𝒟 : IsBorelConceptClass 𝒟) :
    IsBorelConceptClass 𝒞 :=
  fun _ hC ↦ h𝒟 (h hC)

/-- Translating a Borel concept class by symmetric difference with a measurable set yields a Borel
concept class. -/
theorem IsBorelConceptClass.symmDiff_image {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {𝒞 : Set (Set X)} (h𝒞 : IsBorelConceptClass 𝒞) {C : Set X}
    (hC : MeasurableSet C) : IsBorelConceptClass ((· ∆ C) '' 𝒞) := by
  rw [isBorelConceptClass_iff]
  rintro _ ⟨H, hH, rfl⟩
  exact (h𝒞.measurableSet hH).symmDiff hC

/-- Inserting a measurable set into a Borel concept class preserves `IsBorelConceptClass`. -/
theorem IsBorelConceptClass.insert {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {𝒞 : Set (Set X)} {C : Set X} (hC : MeasurableSet C)
    (h𝒞 : IsBorelConceptClass 𝒞) : IsBorelConceptClass (Set.insert C 𝒞) := by
  rw [isBorelConceptClass_iff]
  rintro _ (rfl | hH)
  · exact hC
  · exact h𝒞.measurableSet hH

/-- The union of two Borel concept classes is a Borel concept class. -/
theorem IsBorelConceptClass.union {X : Type*} [TopologicalSpace X]
    {𝒞 𝒟 : Set (Set X)} (h𝒞 : IsBorelConceptClass 𝒞)
    (h𝒟 : IsBorelConceptClass 𝒟) : IsBorelConceptClass (𝒞 ∪ 𝒟) := by
  rintro _ (h | h)
  · exact h𝒞 h
  · exact h𝒟 h

end BorelConceptClass

section SamplesAndLearningRules
variable {X : Type*}

/-- Binary characteristic function $\mathbf{1}_A : X \to \{0, 1\}$ of $A \subseteq X$, valued in
`Fin 2`. -/
def charFun (A : Set X) : X → Fin 2 :=
  A.indicator 1

/-- Definitional expansion of `charFun`. -/
lemma charFun_def (A : Set X) : charFun A = A.indicator 1 := rfl

@[simp]
theorem charFun_of_mem {A : Set X} {x : X} (hx : x ∈ A) : charFun A x = 1 := by
  simp [charFun_def, hx]

@[simp]
theorem charFun_of_notMem {A : Set X} {x : X} (hx : x ∉ A) : charFun A x = 0 := by
  simp [charFun_def, hx]

@[simp, grind =]
theorem charFun_eq_one_iff {A : Set X} {x : X} : charFun A x = 1 ↔ x ∈ A := by
  by_cases hx : x ∈ A <;> simp [hx]

@[simp, grind =]
theorem charFun_eq_zero_iff {A : Set X} {x : X} : charFun A x = 0 ↔ x ∉ A := by
  by_cases hx : x ∈ A <;> simp [hx]

/-- The $C$-labeled sample $S_C(s)$ mapping each $i \in \mathrm{Fin}\,n$ to
$(s_i, \mathbf{1}_C(s_i))$, generated by $C \subseteq X$ and $s : \mathrm{Fin}\,n \to X$. -/
def labeledSample {n : ℕ} (C : Set X) (s : Fin n → X) : Fin n → X × Fin 2 :=
  fun i ↦ (s i, charFun C (s i))

/-- Definitional expansion of `labeledSample`. -/
lemma labeledSample_def {n : ℕ} (C : Set X) (s : Fin n → X) :
    labeledSample C s = fun i ↦ (s i, charFun C (s i)) := rfl

@[simp, grind =]
theorem labeledSample_apply {n : ℕ} (C : Set X) (s : Fin n → X) (i : Fin n) :
    labeledSample C s i = (s i, charFun C (s i)) := rfl

@[simp]
theorem labeledSample_fst {n : ℕ} (C : Set X) (s : Fin n → X) (i : Fin n) :
    (labeledSample C s i).1 = s i := rfl

@[simp]
theorem labeledSample_snd {n : ℕ} (C : Set X) (s : Fin n → X) (i : Fin n) :
    (labeledSample C s i).2 = charFun C (s i) := rfl

/-- Proper learning rule $L = (L_n)_{n \ge 1}$ for a concept class $\mathcal{C} \subseteq
\mathcal{P}(X)$, assigning to each positive sample size $n \in \mathbb{N}_+$ and labeled $n$-sample
in $(X \times \{0, 1\})^n$ a hypothesis in $\mathcal{C}$. -/
def LearningRule (𝒞 : Set (Set X)) : Type _ :=
  ∀ n : ℕ+, (Fin n → X × Fin 2) → 𝒞

/-- Definitional expansion of `LearningRule`. -/
lemma learningRule_def (𝒞 : Set (Set X)) :
    LearningRule 𝒞 = ∀ n : ℕ+, (Fin n → X × Fin 2) → 𝒞 := rfl

/-- Every output of a proper `LearningRule 𝒞` belongs to $\mathcal{C}$. -/
theorem learningRule_coe_mem {𝒞 : Set (Set X)} (L : LearningRule 𝒞) (n : ℕ+)
    (σ : Fin n → X × Fin 2) : (L n σ : Set X) ∈ 𝒞 :=
  (L n σ).2

/-- A learning rule $L$ for $\mathcal{C}$ is consistent if for every target $C \in \mathcal{C}$,
every $n \ge 1$, every sample $s \in X^n$, and every coordinate $i$,
$s_i \in L_n(S_C(s)) \leftrightarrow s_i \in C$. -/
def IsConsistentLearner {𝒞 : Set (Set X)} (L : LearningRule 𝒞) : Prop :=
  ∀ ⦃C : Set X⦄, C ∈ 𝒞 → ∀ (n : ℕ+) (s : Fin n → X) (i : Fin n),
    s i ∈ (L n (labeledSample C s) : Set X) ↔ s i ∈ C

/-- Definitional expansion of `IsConsistentLearner`. -/
lemma isConsistentLearner_def {𝒞 : Set (Set X)} (L : LearningRule 𝒞) :
    IsConsistentLearner L =
      (∀ ⦃C : Set X⦄, C ∈ 𝒞 → ∀ (n : ℕ+) (s : Fin n → X) (i : Fin n),
        s i ∈ (L n (labeledSample C s) : Set X) ↔ s i ∈ C) := rfl

@[simp, grind =]
theorem isConsistentLearner_iff {𝒞 : Set (Set X)} {L : LearningRule 𝒞} :
    IsConsistentLearner L ↔
      ∀ ⦃C : Set X⦄, C ∈ 𝒞 → ∀ (n : ℕ+) (s : Fin n → X) (i : Fin n),
        s i ∈ (L n (labeledSample C s) : Set X) ↔ s i ∈ C := Iff.rfl

/-- A consistent learner produces a hypothesis whose symmetric difference with $C \in \mathcal{C}$
contains none of the sample points $s_i$. -/
theorem IsConsistentLearner.notMem_symmDiff {𝒞 : Set (Set X)} {L : LearningRule 𝒞}
    (hL : IsConsistentLearner L) {C : Set X} (hC : C ∈ 𝒞) (n : ℕ+) (s : Fin n → X) (i : Fin n) :
    s i ∉ (L n (labeledSample C s) : Set X) ∆ C := by
  simp [Set.mem_symmDiff, hL hC n s i]

end SamplesAndLearningRules

/-! ### 3. True Risk, Bad-Sample Event, and PAC Learnability -/

section TrueRiskAndBadSample
variable {X : Type*} [MeasurableSpace X] {𝒞 : Set (Set X)}

/-- True risk $r_{C, \mu, n}(s) := \mu(L_n(S_C(s)) \mathbin{\triangle} C)$ of a learning rule $L$
with respect to target concept $C \subseteq X$, measure $\mu$ on $X$, sample size $n \ge 1$, and
sample $s \in X^n$. -/
def trueRisk (L : LearningRule 𝒞) (C : Set X) (μ : Measure X) (n : ℕ+) (s : Fin n → X) : ℝ :=
  μ.real ((L n (labeledSample C s) : Set X) ∆ C)

/-- Definitional expansion of `trueRisk`. -/
lemma trueRisk_def (L : LearningRule 𝒞) (C : Set X) (μ : Measure X) (n : ℕ+) (s : Fin n → X) :
    trueRisk L C μ n s = μ.real ((L n (labeledSample C s) : Set X) ∆ C) := rfl

/-- Nonnegativity $0 \le r_{C, \mu, n}(s)$ of `trueRisk`. -/
theorem trueRisk_nonneg (L : LearningRule 𝒞) (C : Set X) (μ : Measure X) (n : ℕ+)
    (s : Fin n → X) : 0 ≤ trueRisk L C μ n s :=
  measureReal_nonneg

/-- Upper bound $r_{C, \mu, n}(s) \le 1$ of `trueRisk` under a probability measure $\mu$. -/
theorem trueRisk_le_one (L : LearningRule 𝒞) (C : Set X) (μ : Measure X)
    [IsProbabilityMeasure μ] (n : ℕ+) (s : Fin n → X) : trueRisk L C μ n s ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ

/-- Under a probability measure $\mu$, `trueRisk L C μ n s` lies in $[0, 1]$. -/
theorem trueRisk_mem_Icc (L : LearningRule 𝒞) (C : Set X) (μ : Measure X)
    [IsProbabilityMeasure μ] (n : ℕ+) (s : Fin n → X) : trueRisk L C μ n s ∈ Set.Icc 0 1 :=
  ⟨trueRisk_nonneg L C μ n s, trueRisk_le_one L C μ n s⟩

/-- Under a probability measure $\mu$, casting `trueRisk` to $\mathbb{R}_{\ge 0}^\infty$ recovers
the outer measure $\mu^*(L_n(S_C(s)) \mathbin{\triangle} C)$. -/
theorem ofReal_trueRisk (L : LearningRule 𝒞) (C : Set X) (μ : Measure X)
    [IsProbabilityMeasure μ] (n : ℕ+) (s : Fin n → X) :
    ENNReal.ofReal (trueRisk L C μ n s) =
      μ.toOuterMeasure ((L n (labeledSample C s) : Set X) ∆ C) := by
  rw [trueRisk_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rfl

/-- `trueRisk` vanishes whenever the output hypothesis coincides with the target $C$. -/
theorem trueRisk_eq_zero_of_eq {L : LearningRule 𝒞} {C : Set X} {μ : Measure X} {n : ℕ+}
    {s : Fin n → X} (hEq : (L n (labeledSample C s) : Set X) = C) :
    trueRisk L C μ n s = 0 := by
  simp [trueRisk_def, hEq]

/-- Against target $X$, any output hypothesis of $\mu$-measure $0$ under a probability measure
$\mu$ incurs `trueRisk` equal to $1$. -/
theorem trueRisk_univ_eq_one_of_measure_eq_zero {L : LearningRule 𝒞} {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ+} {s : Fin n → X}
    (hnull : μ (L n (labeledSample Set.univ s) : Set X) = 0) :
    trueRisk L Set.univ μ n s = 1 := by
  have hcompl : μ ((L n (labeledSample Set.univ s) : Set X)ᶜ) = 1 := by
    rw [measure_compl₀ (NullMeasurableSet.of_null hnull) (measure_ne_top μ _), measure_univ,
      hnull, tsub_zero]
  rw [trueRisk_def, show ((L n (labeledSample Set.univ s) : Set X) ∆ Set.univ) =
    (L n (labeledSample Set.univ s) : Set X)ᶜ from symmDiff_top _, Measure.real, hcompl,
    ENNReal.toReal_one]

/-- Bad-sample event $B_{C, \mu, n}(\varepsilon) := \{s \in X^n : r_{C, \mu, n}(s) > \varepsilon\}$
of a learning rule $L$ at accuracy threshold $\varepsilon \in \mathbb{R}$. -/
def badSampleEvent (L : LearningRule 𝒞) (C : Set X) (μ : Measure X) (n : ℕ+) (ε : ℝ) :
    Set (Fin n → X) :=
  {s : Fin n → X | ε < trueRisk L C μ n s}

/-- Definitional expansion of `badSampleEvent`. -/
lemma badSampleEvent_def (L : LearningRule 𝒞) (C : Set X) (μ : Measure X) (n : ℕ+) (ε : ℝ) :
    badSampleEvent L C μ n ε = {s : Fin n → X | ε < trueRisk L C μ n s} := rfl

@[simp, grind =]
theorem mem_badSampleEvent_iff {L : LearningRule 𝒞} {C : Set X} {μ : Measure X} {n : ℕ+}
    {ε : ℝ} {s : Fin n → X} :
    s ∈ badSampleEvent L C μ n ε ↔ ε < trueRisk L C μ n s := Iff.rfl

/-- Antitonicity of `badSampleEvent L C μ n` in the accuracy threshold $\varepsilon$. -/
theorem badSampleEvent_anti (L : LearningRule 𝒞) (C : Set X) (μ : Measure X) (n : ℕ+) :
    Antitone (badSampleEvent L C μ n) :=
  fun _ _ hε _ hs ↦ lt_of_le_of_lt hε hs

/-- Under a probability measure $\mu$, the bad-sample event is empty when $1 \le \varepsilon$. -/
theorem badSampleEvent_eq_empty_of_one_le (L : LearningRule 𝒞) (C : Set X) (μ : Measure X)
    [IsProbabilityMeasure μ] (n : ℕ+) {ε : ℝ} (hε : 1 ≤ ε) :
    badSampleEvent L C μ n ε = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun s hs ↦
    not_lt_of_ge ((trueRisk_le_one L C μ n s).trans hε) hs

end TrueRiskAndBadSample

section PACLearnability

/-- A proper learning rule $L$ for $\mathcal{C}$ is probably approximately correct (PAC) if for
every $\varepsilon, \delta > 0$ there exists $N \in \mathbb{N}_+$ such that for all $n \ge N$, all
$C \in \mathcal{C}$, and all Borel probability measures $\mu$ on $X$, the outer probability of
`badSampleEvent L C μ n ε` under $\mu^{\otimes n}$ is at most $\delta$. -/
@[nolint unusedArguments]
def IsPACLearner {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {𝒞 : Set (Set X)} (L : LearningRule 𝒞) : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N : ℕ+, ∀ n ≥ N, ∀ C ∈ 𝒞,
    ∀ (μ : Measure X) [IsProbabilityMeasure μ],
      (Measure.pi fun _ : Fin n ↦ μ).real (badSampleEvent L C μ n ε) ≤ δ

/-- Definitional expansion of `IsPACLearner`. -/
lemma isPACLearner_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {𝒞 : Set (Set X)} (L : LearningRule 𝒞) :
    IsPACLearner L =
      (∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N : ℕ+, ∀ n ≥ N, ∀ C ∈ 𝒞,
        ∀ (μ : Measure X) [IsProbabilityMeasure μ],
          (Measure.pi fun _ : Fin n ↦ μ).real (badSampleEvent L C μ n ε) ≤ δ) := rfl

@[grind =]
theorem isPACLearner_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {𝒞 : Set (Set X)} {L : LearningRule 𝒞} :
    IsPACLearner L ↔
      ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N : ℕ+, ∀ n ≥ N, ∀ C ∈ 𝒞,
        ∀ (μ : Measure X) [IsProbabilityMeasure μ],
          (Measure.pi fun _ : Fin n ↦ μ).real (badSampleEvent L C μ n ε) ≤ δ := Iff.rfl

/-- Equivalence of `IsPACLearner` with the explicit outer-measure inequality
$(\mu^{\otimes n})^*(B_{C, \mu, n}(\varepsilon)) \le \delta$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem isPACLearner_iff_outerMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {𝒞 : Set (Set X)} {L : LearningRule 𝒞} :
    IsPACLearner L ↔
      ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N : ℕ+, ∀ n ≥ N, ∀ C ∈ 𝒞,
        ∀ (μ : Measure X) [IsProbabilityMeasure μ],
          (Measure.pi fun _ : Fin n ↦ μ).toOuterMeasure (badSampleEvent L C μ n ε) ≤
            ENNReal.ofReal δ := by
  rw [isPACLearner_iff]
  refine forall₄_congr fun ε _ δ hδ ↦ exists_congr fun N ↦ forall₅_congr fun n _ C _ μ ↦ ?_
  refine forall_congr' fun _ ↦ ?_
  let ν : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ μ
  change (ν (badSampleEvent L C μ n ε)).toReal ≤ δ ↔
    ν (badSampleEvent L C μ n ε) ≤ ENNReal.ofReal δ
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top ν _) hδ.le).symm

/-- If for some $C \in \mathcal{C}$, Borel probability measure $\mu$, and $\varepsilon > 0$, the
bad-sample event has outer probability $1$ at every sample size $n \ge 1$, then $L$ is not PAC. -/
theorem not_isPACLearner_of_outerMeasure_badSampleEvent_eq_one {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {𝒞 : Set (Set X)} {L : LearningRule 𝒞} {C : Set X}
    (hC : C ∈ 𝒞) (μ : Measure X) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε)
    (hone : ∀ n : ℕ+,
      (Measure.pi fun _ : Fin n ↦ μ).toOuterMeasure (badSampleEvent L C μ n ε) = 1) :
    ¬ IsPACLearner L := by
  intro hPAC
  obtain ⟨N, hN⟩ :=
    (isPACLearner_iff_outerMeasure.mp hPAC) ε hε (1 / 2) (by norm_num)
  have hle := hN N le_rfl C hC μ
  rw [hone N] at hle
  have hlt : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
  exact not_le_of_gt hlt hle

/-- A concept class $\mathcal{C}$ is PAC learnable if it admits a PAC learning rule. -/
def IsPACLearnable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (𝒞 : Set (Set X)) : Prop :=
  ∃ L : LearningRule 𝒞, IsPACLearner L

/-- Definitional expansion of `IsPACLearnable`. -/
lemma isPACLearnable_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (𝒞 : Set (Set X)) :
    IsPACLearnable 𝒞 = (∃ L : LearningRule 𝒞, IsPACLearner L) := rfl

@[simp, grind =]
theorem isPACLearnable_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {𝒞 : Set (Set X)} :
    IsPACLearnable 𝒞 ↔ ∃ L : LearningRule 𝒞, IsPACLearner L := Iff.rfl

/-- A concept class $\mathcal{C}$ is consistently PAC learnable if every consistent proper learning
rule for $\mathcal{C}$ is PAC. -/
def IsConsistentlyPACLearnable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (𝒞 : Set (Set X)) : Prop :=
  ∀ L : LearningRule 𝒞, IsConsistentLearner L → IsPACLearner L

/-- Definitional expansion of `IsConsistentlyPACLearnable`. -/
lemma isConsistentlyPACLearnable_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (𝒞 : Set (Set X)) :
    IsConsistentlyPACLearnable 𝒞 =
      (∀ L : LearningRule 𝒞, IsConsistentLearner L → IsPACLearner L) := rfl

@[simp, grind =]
theorem isConsistentlyPACLearnable_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {𝒞 : Set (Set X)} :
    IsConsistentlyPACLearnable 𝒞 ↔
      ∀ L : LearningRule 𝒞, IsConsistentLearner L → IsPACLearner L := Iff.rfl

/-- Existence of a consistent proper learning rule that is not PAC refutes
`IsConsistentlyPACLearnable 𝒞`. -/
theorem not_isConsistentlyPACLearnable_of_consistent_not_pac {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {𝒞 : Set (Set X)} {L : LearningRule 𝒞}
    (hcons : IsConsistentLearner L) (hnPAC : ¬ IsPACLearner L) :
    ¬ IsConsistentlyPACLearnable 𝒞 :=
  fun h ↦ hnPAC (h L hcons)

end PACLearnability

/-! ### 4. BEHW Non-Triviality, Well-Behavedness, and Universal Separability -/

section BEHWRegularity

section NonTriviality
variable {X : Type*}

/-- Following Blumer, Ehrenfeucht, Haussler, and Warmuth (1989, p. 932), a concept class
$\mathcal{C} \subseteq \mathcal{P}(X)$ is trivial if $\mathcal{C}$ is empty, a singleton, or a pair
of disjoint concepts covering $X$. -/
def IsTrivialConceptClass (𝒞 : Set (Set X)) : Prop :=
  𝒞 = ∅ ∨ (∃ c : Set X, 𝒞 = {c}) ∨
    ∃ c₁ c₂ : Set X, Disjoint c₁ c₂ ∧ c₁ ∪ c₂ = Set.univ ∧ 𝒞 = {c₁, c₂}

/-- Definitional expansion of `IsTrivialConceptClass`. -/
lemma isTrivialConceptClass_def (𝒞 : Set (Set X)) :
    IsTrivialConceptClass 𝒞 =
      (𝒞 = ∅ ∨ (∃ c : Set X, 𝒞 = {c}) ∨
        ∃ c₁ c₂ : Set X, Disjoint c₁ c₂ ∧ c₁ ∪ c₂ = Set.univ ∧ 𝒞 = {c₁, c₂}) := rfl

@[grind =]
theorem isTrivialConceptClass_iff {𝒞 : Set (Set X)} :
    IsTrivialConceptClass 𝒞 ↔
      𝒞 = ∅ ∨ (∃ c : Set X, 𝒞 = {c}) ∨
        ∃ c₁ c₂ : Set X, Disjoint c₁ c₂ ∧ c₁ ∪ c₂ = Set.univ ∧ 𝒞 = {c₁, c₂} := Iff.rfl

/-- A concept class $\mathcal{C} \subseteq \mathcal{P}(X)$ is non-trivial if it is not trivial in
the sense of Blumer, Ehrenfeucht, Haussler, and Warmuth. -/
def IsNontrivialConceptClass (𝒞 : Set (Set X)) : Prop :=
  ¬ IsTrivialConceptClass 𝒞

/-- Definitional expansion of `IsNontrivialConceptClass`. -/
lemma isNontrivialConceptClass_def (𝒞 : Set (Set X)) :
    IsNontrivialConceptClass 𝒞 = ¬ IsTrivialConceptClass 𝒞 := rfl

@[grind =]
theorem isNontrivialConceptClass_iff {𝒞 : Set (Set X)} :
    IsNontrivialConceptClass 𝒞 ↔ ¬ IsTrivialConceptClass 𝒞 := Iff.rfl

private lemma hasVCDimLe_pair_one (c₁ c₂ : Set X) :
    HasVCDimLe ({c₁, c₂} : Set (Set X)) 1 := by
  classical
  rw [hasVCDimLe_iff]
  intro S hS hshat
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
  have hpair : ShattersSet ({c₁, c₂} : Set (Set X)) ({a, b} : Set X) := by simpa using hshat
  obtain ⟨H₀, hH₀, h0⟩ := shattersSet_iff.mp hpair (empty_subset ({a, b} : Set X))
  obtain ⟨H₁, hH₁, h1⟩ := shattersSet_iff.mp hpair (show ({a} : Set X) ⊆ {a, b} by simp)
  obtain ⟨H₂, hH₂, h2⟩ := shattersSet_iff.mp hpair (Subset.rfl : ({a, b} : Set X) ⊆ {a, b})
  have hne01 : ({a, b} : Set X) ∩ H₀ ≠ ({a, b} : Set X) ∩ H₁ := by
    rw [h0, h1]; exact (singleton_ne_empty a).symm
  have hne02 : ({a, b} : Set X) ∩ H₀ ≠ ({a, b} : Set X) ∩ H₂ := by
    rw [h0, h2]; exact Nonempty.ne_empty ⟨a, by simp⟩ |>.symm
  have hne12 : ({a, b} : Set X) ∩ H₁ ≠ ({a, b} : Set X) ∩ H₂ := by
    rw [h1, h2]
    intro heq
    have hb : b ∈ ({a} : Set X) := heq.symm ▸ by simp
    exact hab (mem_singleton_iff.mp hb).symm
  rcases hH₀ with rfl | rfl <;> rcases hH₁ with rfl | rfl <;> rcases hH₂ with rfl | rfl
  · exact hne01 rfl
  · exact hne01 rfl
  · exact hne02 rfl
  · exact hne12 rfl
  · exact hne12 rfl
  · exact hne02 rfl
  · exact hne01 rfl
  · exact hne01 rfl

/-- Every trivial concept class has VC dimension at most $1$. -/
theorem vcDim_le_one_of_isTrivialConceptClass {𝒞 : Set (Set X)} (h : IsTrivialConceptClass 𝒞) :
    vcDim 𝒞 ≤ 1 := by
  rcases h with rfl | ⟨c, rfl⟩ | ⟨c₁, c₂, _, _, rfl⟩
  · simp
  · simp
  · exact vcDim_le_one_iff.mpr (hasVCDimLe_pair_one c₁ c₂)

/-- Every concept class of VC dimension at least $2$ is non-trivial. -/
theorem isNontrivialConceptClass_of_two_le_vcDim {𝒞 : Set (Set X)} (h : 2 ≤ vcDim 𝒞) :
    IsNontrivialConceptClass 𝒞 := by
  intro htriv
  have hle : (2 : ℕ∞) ≤ 1 := h.trans (vcDim_le_one_of_isTrivialConceptClass htriv)
  exact absurd hle (by decide)

/-- Every concept class of infinite VC dimension (`vcDim 𝒞 = ⊤`) is automatically non-trivial. -/
theorem isNontrivialConceptClass_of_vcDim_eq_top {𝒞 : Set (Set X)} (h : vcDim 𝒞 = ⊤) :
    IsNontrivialConceptClass 𝒞 :=
  isNontrivialConceptClass_of_two_le_vcDim (by simp [h])

end NonTriviality

section SampleEventsAndWellBehavedness

/-- Blumer–Ehrenfeucht–Haussler–Warmuth single-sample bad-hypothesis event
$Q_{\varepsilon}^m(C, \mu)$ of samples $x \in X^m$ admitting $H \in \mathcal{C}$ with
$\mu(H \mathbin{\triangle} C) > \varepsilon$ and $\forall i,\, x_i \notin H \mathbin{\triangle} C$
(Blumer, Ehrenfeucht, Haussler, and Warmuth, 1989, p. 953). -/
def behwSingleSampleEvent {X : Type*} [MeasurableSpace X] (𝒞 : Set (Set X)) (C : Set X)
    (μ : Measure X) (m : ℕ+) (ε : ℝ) : Set (Fin m → X) :=
  {x : Fin m → X | ∃ H ∈ 𝒞, ε < μ.real (H ∆ C) ∧ ∀ i : Fin m, x i ∉ H ∆ C}

/-- Definitional expansion of `behwSingleSampleEvent`. -/
lemma behwSingleSampleEvent_def {X : Type*} [MeasurableSpace X] (𝒞 : Set (Set X)) (C : Set X)
    (μ : Measure X) (m : ℕ+) (ε : ℝ) :
    behwSingleSampleEvent 𝒞 C μ m ε =
      {x : Fin m → X | ∃ H ∈ 𝒞, ε < μ.real (H ∆ C) ∧ ∀ i : Fin m, x i ∉ H ∆ C} := rfl

@[simp, grind =]
theorem mem_behwSingleSampleEvent_iff {X : Type*} [MeasurableSpace X] {𝒞 : Set (Set X)}
    {C : Set X} {μ : Measure X} {m : ℕ+} {ε : ℝ} {x : Fin m → X} :
    x ∈ behwSingleSampleEvent 𝒞 C μ m ε ↔
      ∃ H ∈ 𝒞, ε < μ.real (H ∆ C) ∧ ∀ i : Fin m, x i ∉ H ∆ C := Iff.rfl

/-- For any consistent proper learner $L$ and target $C \in \mathcal{C}$, the bad-sample event at
accuracy $\varepsilon$ is contained in `behwSingleSampleEvent 𝒞 C μ m ε`. -/
theorem badSampleEvent_subset_behwSingleSampleEvent {X : Type*} [MeasurableSpace X]
    {𝒞 : Set (Set X)} {L : LearningRule 𝒞} (hL : IsConsistentLearner L) {C : Set X} (hC : C ∈ 𝒞)
    (μ : Measure X) (m : ℕ+) (ε : ℝ) :
    badSampleEvent L C μ m ε ⊆ behwSingleSampleEvent 𝒞 C μ m ε :=
  fun s hs ↦ ⟨(L m (labeledSample C s) : Set X), (L m (labeledSample C s)).2, hs,
    hL.notMem_symmDiff hC m s⟩

/-- Symmetric-difference reduction of `behwSingleSampleEvent` to target $\emptyset$. -/
theorem behwSingleSampleEvent_symmDiff_image_empty {X : Type*} [MeasurableSpace X]
    (𝒞 : Set (Set X)) (C : Set X) (μ : Measure X) (m : ℕ+) (ε : ℝ) :
    behwSingleSampleEvent ((· ∆ C) '' 𝒞) ∅ μ m ε = behwSingleSampleEvent 𝒞 C μ m ε := by
  ext x
  simp [mem_behwSingleSampleEvent_iff, ← Set.bot_eq_empty]

/-- Blumer–Ehrenfeucht–Haussler–Warmuth double-sample symmetrization event
$J_{\varepsilon}^{2m}(C) \subseteq X^m \times X^m$ consisting of sample pairs $(x, y)$ for which
some $H \in \mathcal{C}$ agrees with $C$ on all coordinates of $x$ while disagreeing with $C$ on at
least a $(\varepsilon / 2)$-fraction of coordinates of $y$ (Blumer, Ehrenfeucht, Haussler, and
Warmuth, 1989, p. 953). -/
def behwDoubleSampleEvent {X : Type*} (𝒞 : Set (Set X)) (C : Set X) (m : ℕ+) (ε : ℝ) :
    Set ((Fin m → X) × (Fin m → X)) :=
  let _ := Classical.propDecidable
  {p : (Fin m → X) × (Fin m → X) |
    ∃ H ∈ 𝒞, (∀ i : Fin m, p.1 i ∉ H ∆ C) ∧
      ε / 2 ≤ ((Finset.univ.filter fun i : Fin m ↦ p.2 i ∈ H ∆ C).card : ℝ) / (m : ℝ)}

/-- Definitional expansion of `behwDoubleSampleEvent`. -/
lemma behwDoubleSampleEvent_def {X : Type*} (𝒞 : Set (Set X)) (C : Set X) (m : ℕ+) (ε : ℝ) :
    behwDoubleSampleEvent 𝒞 C m ε =
      let _ := Classical.propDecidable
      {p : (Fin m → X) × (Fin m → X) |
        ∃ H ∈ 𝒞, (∀ i : Fin m, p.1 i ∉ H ∆ C) ∧
          ε / 2 ≤ ((Finset.univ.filter fun i : Fin m ↦ p.2 i ∈ H ∆ C).card : ℝ) / (m : ℝ)} :=
  rfl

@[simp, grind =]
theorem mem_behwDoubleSampleEvent_iff {X : Type*} {𝒞 : Set (Set X)} {C : Set X} {m : ℕ+} {ε : ℝ}
    {p : (Fin m → X) × (Fin m → X)} :
    p ∈ behwDoubleSampleEvent 𝒞 C m ε ↔
      let _ := Classical.propDecidable
      ∃ H ∈ 𝒞, (∀ i : Fin m, p.1 i ∉ H ∆ C) ∧
        ε / 2 ≤ ((Finset.univ.filter fun i : Fin m ↦ p.2 i ∈ H ∆ C).card : ℝ) / (m : ℝ) :=
  Iff.rfl

/-- Decidability-free characterization of membership in `behwDoubleSampleEvent` via finite subset
witnesses $I \subseteq \mathrm{Fin}\,m$. -/
theorem mem_behwDoubleSampleEvent_iff_exists_finset {X : Type*} {𝒞 : Set (Set X)} {C : Set X}
    {m : ℕ+} {ε : ℝ} {p : (Fin m → X) × (Fin m → X)} :
    p ∈ behwDoubleSampleEvent 𝒞 C m ε ↔
      ∃ H ∈ 𝒞, (∀ i : Fin m, p.1 i ∉ H ∆ C) ∧
        ∃ I : Finset (Fin m), (∀ i ∈ I, p.2 i ∈ H ∆ C) ∧ ε / 2 ≤ (I.card : ℝ) / (m : ℝ) := by
  classical
  rw [mem_behwDoubleSampleEvent_iff]
  refine exists_congr fun H ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, ?_⟩
  · exact ⟨Finset.univ.filter fun i : Fin m ↦ p.2 i ∈ H ∆ C,
      fun i hi ↦ (Finset.mem_filter.mp hi).2, h⟩
  · rintro ⟨I, hI, hle⟩
    have hsub : I ⊆ Finset.univ.filter fun i : Fin m ↦ p.2 i ∈ H ∆ C :=
      fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI i hi⟩
    have hcard : (I.card : ℝ) ≤ ((Finset.univ.filter fun i : Fin m ↦ p.2 i ∈ H ∆ C).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    exact hle.trans (div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _))

/-- Empirical-average indicator characterization of membership in `behwDoubleSampleEvent`. -/
theorem mem_behwDoubleSampleEvent_iff_sum_indicator {X : Type*} {𝒞 : Set (Set X)} {C : Set X}
    {m : ℕ+} {ε : ℝ} {p : (Fin m → X) × (Fin m → X)} :
    p ∈ behwDoubleSampleEvent 𝒞 C m ε ↔
      ∃ H ∈ 𝒞, (∀ i : Fin m, p.1 i ∉ H ∆ C) ∧
        ε / 2 ≤ (∑ i : Fin m, (H ∆ C).indicator (1 : X → ℝ) (p.2 i)) / (m : ℝ) := by
  classical
  rw [mem_behwDoubleSampleEvent_iff]
  refine exists_congr fun H ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hsum : (∑ i : Fin m, (H ∆ C).indicator (1 : X → ℝ) (p.2 i)) =
      ((Finset.univ.filter fun i : Fin m ↦ p.2 i ∈ H ∆ C).card : ℝ) := by
    have hterm : ∀ i : Fin m, (H ∆ C).indicator (1 : X → ℝ) (p.2 i) =
        if p.2 i ∈ H ∆ C then 1 else 0 := fun i ↦ by
      by_cases hi : p.2 i ∈ H ∆ C <;> simp [hi]
    simp [hterm]
  rw [hsum]

/-- Symmetric-difference reduction of `behwDoubleSampleEvent` to target $\emptyset$. -/
theorem behwDoubleSampleEvent_symmDiff_image_empty {X : Type*} (𝒞 : Set (Set X)) (C : Set X)
    (m : ℕ+) (ε : ℝ) :
    behwDoubleSampleEvent ((· ∆ C) '' 𝒞) ∅ m ε = behwDoubleSampleEvent 𝒞 C m ε := by
  ext p
  rw [mem_behwDoubleSampleEvent_iff_exists_finset, mem_behwDoubleSampleEvent_iff_exists_finset]
  simp [← Set.bot_eq_empty]

/-- Well-behavedness of a concept class $\mathcal{C}$ on a Borel space $X$ (Blumer, Ehrenfeucht,
Haussler, and Warmuth, 1989, p. 953): for every $C \in \mathcal{C}$, Borel probability measure
$\mu$, sample size $m \ge 1$, and $\varepsilon > 0$, the single-sample event
`behwSingleSampleEvent 𝒞 C μ m ε` is $\mu^{\otimes m}$-null-measurable and the double-sample event
`behwDoubleSampleEvent 𝒞 C m ε` is $(\mu^{\otimes m} \otimes \mu^{\otimes m})$-null-measurable. -/
@[nolint unusedArguments]
def IsWellBehavedConceptClass {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (𝒞 : Set (Set X)) : Prop :=
  ∀ ⦃C : Set X⦄, C ∈ 𝒞 → ∀ (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ+), ∀ ε > (0 : ℝ),
    NullMeasurableSet (behwSingleSampleEvent 𝒞 C μ m ε) (Measure.pi fun _ : Fin m ↦ μ) ∧
      NullMeasurableSet (behwDoubleSampleEvent 𝒞 C m ε)
        ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ))

/-- Definitional expansion of `IsWellBehavedConceptClass`. -/
lemma isWellBehavedConceptClass_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (𝒞 : Set (Set X)) :
    IsWellBehavedConceptClass 𝒞 =
      (∀ ⦃C : Set X⦄, C ∈ 𝒞 → ∀ (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ+),
        ∀ ε > (0 : ℝ),
          NullMeasurableSet (behwSingleSampleEvent 𝒞 C μ m ε) (Measure.pi fun _ : Fin m ↦ μ) ∧
            NullMeasurableSet (behwDoubleSampleEvent 𝒞 C m ε)
              ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ))) := rfl

@[grind =]
theorem isWellBehavedConceptClass_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {𝒞 : Set (Set X)} :
    IsWellBehavedConceptClass 𝒞 ↔
      ∀ ⦃C : Set X⦄, C ∈ 𝒞 → ∀ (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ+),
        ∀ ε > (0 : ℝ),
          NullMeasurableSet (behwSingleSampleEvent 𝒞 C μ m ε) (Measure.pi fun _ : Fin m ↦ μ) ∧
            NullMeasurableSet (behwDoubleSampleEvent 𝒞 C m ε)
              ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ)) := Iff.rfl

/-- Universal separability of a concept class $\mathcal{C} \subseteq \mathcal{P}(X)$ (Blumer,
Ehrenfeucht, Haussler, and Warmuth, 1989, p. 954): there exists a countable subclass
$\mathcal{C}_0 \subseteq \mathcal{C}$ such that every $C \in \mathcal{C}$ is the pointwise limit of
a sequence of concepts in $\mathcal{C}_0$. -/
def IsUniversallySeparable {X : Type*} (𝒞 : Set (Set X)) : Prop :=
  ∃ 𝒞₀ ⊆ 𝒞, 𝒞₀.Countable ∧ ∀ C ∈ 𝒞, ∃ seq : ℕ → Set X,
    (∀ k : ℕ, seq k ∈ 𝒞₀) ∧ ∀ x : X, ∀ᶠ k in Filter.atTop, x ∈ seq k ↔ x ∈ C

/-- Definitional expansion of `IsUniversallySeparable`. -/
lemma isUniversallySeparable_def {X : Type*} (𝒞 : Set (Set X)) :
    IsUniversallySeparable 𝒞 =
      (∃ 𝒞₀ ⊆ 𝒞, 𝒞₀.Countable ∧ ∀ C ∈ 𝒞, ∃ seq : ℕ → Set X,
        (∀ k : ℕ, seq k ∈ 𝒞₀) ∧ ∀ x : X, ∀ᶠ k in Filter.atTop, x ∈ seq k ↔ x ∈ C) := rfl

@[grind =]
theorem isUniversallySeparable_iff {X : Type*} {𝒞 : Set (Set X)} :
    IsUniversallySeparable 𝒞 ↔
      ∃ 𝒞₀ ⊆ 𝒞, 𝒞₀.Countable ∧ ∀ C ∈ 𝒞, ∃ seq : ℕ → Set X,
        (∀ k : ℕ, seq k ∈ 𝒞₀) ∧ ∀ x : X, ∀ᶠ k in Filter.atTop, x ∈ seq k ↔ x ∈ C := Iff.rfl

/-- Every countable concept class is universally separable. -/
theorem IsUniversallySeparable.of_countable {X : Type*} {𝒞 : Set (Set X)} (h : 𝒞.Countable) :
    IsUniversallySeparable 𝒞 :=
  ⟨𝒞, Subset.rfl, h, fun C hC ↦
    ⟨fun _ ↦ C, fun _ ↦ hC, fun _ ↦ Filter.Eventually.of_forall fun _ ↦ Iff.rfl⟩⟩

/-- Symmetric-difference translation preserves `IsUniversallySeparable`. -/
theorem IsUniversallySeparable.symmDiff_image {X : Type*} {𝒞 : Set (Set X)}
    (h : IsUniversallySeparable 𝒞) (D : Set X) :
    IsUniversallySeparable ((· ∆ D) '' 𝒞) := by
  obtain ⟨𝒞₀, hsub, hcount, happrox⟩ := h
  refine ⟨(· ∆ D) '' 𝒞₀, image_mono hsub, hcount.image _, ?_⟩
  rintro _ ⟨C, hC, rfl⟩
  obtain ⟨seq, hseq₀, hseq⟩ := happrox C hC
  refine ⟨fun k ↦ seq k ∆ D, fun k ↦ ⟨seq k, hseq₀ k, rfl⟩, fun x ↦ ?_⟩
  refine (hseq x).mono fun k hk ↦ ?_
  simp only [Set.mem_symmDiff, hk]

end SampleEventsAndWellBehavedness

end BEHWRegularity

/-! ### 5. Benchmark Sanity Checks on Canonical Concept Classes -/

section BenchmarkChecks

/-- The closed left half-ray class $\{(-\infty, t] : t \in \mathbb{R}\}$ on $\mathbb{R}$ has exact
VC dimension $1$. -/
@[simp]
theorem vcDim_closedLeftHalfRays : vcDim closedLeftHalfRays = 1 := by
  refine le_antisymm (vcDim_le_one_iff.mpr hasVCDimLe_closedLeftHalfRays_one) ?_
  have hshat : ShattersSet closedLeftHalfRays (({(0 : ℝ)} : Finset ℝ) : Set ℝ) := by
    simpa using shattersSet_closedLeftHalfRays_singleton 0
  simpa using le_vcDim_of_shattersSet hshat

/-- Every closed left half-ray $(-\infty, t] \subseteq \mathbb{R}$ is closed, hence
`closedLeftHalfRays` is a Borel concept class on $\mathbb{R}$. -/
theorem isBorelConceptClass_closedLeftHalfRays : IsBorelConceptClass closedLeftHalfRays := by
  rw [isBorelConceptClass_iff]
  intro C hC
  obtain ⟨t, rfl⟩ := mem_closedLeftHalfRays_iff.mp hC
  exact isClosed_Iic.measurableSet

/-- The uncountable Borel class `closedLeftHalfRays` on $\mathbb{R}$ is universally separable via
rational right-endpoint approximations $\{(-\infty, q] : q \in \mathbb{Q}\}$. -/
theorem isUniversallySeparable_closedLeftHalfRays :
    IsUniversallySeparable closedLeftHalfRays := by
  refine ⟨Set.range fun q : ℚ ↦ Set.Iic (q : ℝ), ?_, countable_range _, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact mem_closedLeftHalfRays_iff.mpr ⟨(q : ℝ), rfl⟩
  · intro C hC
    obtain ⟨t, rfl⟩ := mem_closedLeftHalfRays_iff.mp hC
    have hex : ∀ k : ℕ, ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + 1 / ((k : ℝ) + 1) :=
      fun k ↦ exists_rat_btwn (lt_add_of_pos_right t (by positivity))
    choose q hq_gt hq_lt using hex
    refine ⟨fun k ↦ Set.Iic (q k : ℝ), fun k ↦ ⟨q k, rfl⟩, fun x ↦ ?_⟩
    by_cases hx : x ≤ t
    · exact Filter.Eventually.of_forall fun k ↦ by
        simp only [mem_Iic, hx, iff_true]
        exact hx.trans (hq_gt k).le
    · push Not at hx
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / (x - t))
      refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
      have hpos : 0 < x - t := sub_pos.mpr hx
      have hk_gt : 1 / (x - t) < (k : ℝ) + 1 :=
        hK.trans_le (by exact_mod_cast Nat.le_add_right_of_le hk)
      have hinv : 1 / ((k : ℝ) + 1) < x - t :=
        (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hpos).mp hk_gt |>.trans_eq (mul_comm _ _))
      have hqk_lt : (q k : ℝ) < x := (hq_lt k).trans (by linarith)
      simp only [mem_Iic, not_le.mpr hx, not_le.mpr hqk_lt]

/-- On $\mathbb{Z}$, the full powerset has infinite VC dimension (`vcDim Set.univ = ⊤`). -/
theorem vcDim_univ_int : vcDim (Set.univ : Set (Set ℤ)) = ⊤ := by
  rw [vcDim_eq_top_iff]
  intro d
  obtain ⟨S, hcard, hshat⟩ := exists_shattersSet_univ_int d
  obtain ⟨F, hFS, hFcard⟩ := Finset.exists_subset_card_eq (by omega : d ≤ S.card)
  exact ⟨F, hFcard, hshat.mono_right (Finset.coe_subset.mpr hFS)⟩

/-- On $\mathbb{Z}$, the full powerset concept class is non-trivial. -/
theorem isNontrivialConceptClass_univ_int :
    IsNontrivialConceptClass (Set.univ : Set (Set ℤ)) :=
  isNontrivialConceptClass_of_vcDim_eq_top vcDim_univ_int

end BenchmarkChecks

end Papers.arxiv_2608_30246
