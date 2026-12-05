module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Park, Fanny Yang, Thomas Icard,
   "Counterfactual Spaces", arXiv:2601.00507 (v1), https://arxiv.org/abs/2601.00507. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.CausalSpace

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Preliminaries on Probability Spaces, Synchronisation, and Dormant Causal Effects

This module formalizes Section 2 of Junhyung Park, Fanny Yang, and
Thomas Icard, *Counterfactual Spaces*, `arXiv:2601.00507v1`, on canonical `Mathlib` and
`PaperLib` measure-theoretic and causal-space carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_00507.condProbSigma`,
  `Papers.arxiv_2601_00507.measureReal_inter_eq_setIntegral_condProbSigma`,
  `Papers.arxiv_2601_00507.ae_eq_condProbSigma_of_forall_setIntegral_eq`: conditional
  probability random variable $\mathbb{P}_{\mathscr{G}}(\cdot, A)$ given a sub-$\sigma$-algebra
  $\mathscr{G}$, its characterizing expectation identity, and almost-sure uniqueness.
- `Papers.arxiv_2601_00507.CondIndepSetGivenEvent`,
  `Papers.arxiv_2601_00507.CondIndepGivenEvent`,
  `Papers.arxiv_2601_00507.CondIndepSetGivenSigma`,
  `Papers.arxiv_2601_00507.subsigmaCondIndep_iff_forall_condIndepSetGivenSigma`: conditional
  independence of events and sub-$\sigma$-algebras given an event $G$ (with $\mathbb{P}(G) > 0$)
  and given a sub-$\sigma$-algebra $\mathscr{G}$ (bridging to
  `ProbabilityTheory.SubsigmaCondIndep` and `ProbabilityTheory.CondIndep`).
- `Papers.arxiv_2601_00507.AlmostSureEq`,
  `Papers.arxiv_2601_00507.CondAlmostSureEq`,
  `Papers.arxiv_2601_00507.condProbSigma_symmDiff_ae_eq_zero_iff`,
  `Papers.arxiv_2601_00507.SigmaDeterminedBy`,
  `Papers.arxiv_2601_00507.SigmaSynchronised`,
  `Papers.arxiv_2601_00507.CondSigmaDeterminedBy`,
  `Papers.arxiv_2601_00507.CondSigmaSynchronised`: almost-sure equality of events, redundancy of
  almost-sure equality given a sub-$\sigma$-algebra $\mathscr{G}$, and determination and
  synchronisation of sub-$\sigma$-algebras.

## Source correspondence

Corresponds to `Sections/Preliminaries.tex`:
-  and conditional probability formulas: `MeasureTheory.Measure`,
  `MeasureTheory.IsProbabilityMeasure`, `ProbabilityTheory.cond`, `condProbSigma`,
  `measureReal_inter_eq_setIntegral_condProbSigma`,
  `ae_eq_condProbSigma_of_forall_setIntegral_eq`.
- : `ProbabilityTheory.IndepSet`, `ProbabilityTheory.Indep`,
  `CondIndepSetGivenEvent`, `CondIndepGivenEvent`, `CondIndepSetGivenSigma`,
  `ProbabilityTheory.SubsigmaCondIndep`, `subsigmaCondIndep_iff_forall_condIndepSetGivenSigma`.
-  and line 56 redundancy remark: `AlmostSureEq`,
  `CondAlmostSureEq`, `condProbSigma_symmDiff_ae_eq_zero_iff`, `SigmaDeterminedBy`,
  `SigmaSynchronised`, `CondSigmaDeterminedBy`, `CondSigmaSynchronised`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_00507

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-! ### 1. Conditional Probabilities Given Events and Sub-$\sigma$-Algebras -/

section ProbabilityPreliminaries

variable {Ω : Type*}

/-- Conditional probability given a sub-$\sigma$-algebra $\mathscr{G}$, defined as the conditional
expectation $\mathbb{P}_{\mathscr{G}}(\omega, A) =
\mathbb{E}[\mathbf{1}_A \mid \mathscr{G}](\omega)$ of the real-valued indicator of $A$. -/
noncomputable def condProbSigma (mG : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) (A : Set Ω) : Ω → ℝ :=
  P[A.indicator (fun _ ↦ (1 : ℝ)) | mG]

/-- Definitional equation for `condProbSigma`. -/
theorem condProbSigma_def (mG : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) (A : Set Ω) :
    condProbSigma mG P A = P[A.indicator (fun _ ↦ (1 : ℝ)) | mG] := rfl

/-- Pointwise evaluation of `condProbSigma`. -/
@[simp]
theorem condProbSigma_apply (mG : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) (A : Set Ω) (ω : Ω) :
    condProbSigma mG P A ω = P[A.indicator (fun _ ↦ (1 : ℝ)) | mG] ω := rfl

/-- `condProbSigma mG P A` is strongly measurable with respect to `mG`. -/
theorem stronglyMeasurable_condProbSigma (mG : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) (A : Set Ω) :
    StronglyMeasurable[mG] (condProbSigma mG P A) :=
  stronglyMeasurable_condExp

/-- `condProbSigma mG P A` is measurable with respect to `mG`. -/
theorem measurable_condProbSigma (mG : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) (A : Set Ω) :
    Measurable[mG] (condProbSigma mG P A) :=
  stronglyMeasurable_condExp.measurable

/-- Characterizing identity
$\mathbb{P}(A \cap B) = \mathbb{E}[\mathbf{1}_B \mathbb{P}_{\mathscr{G}}(\cdot, A)]$
for every measurable event $A$ and every $\mathscr{G}$-measurable event $B$. -/
theorem measureReal_inter_eq_setIntegral_condProbSigma {mG : MeasurableSpace Ω}
    {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ) [IsFiniteMeasure P] (hmG : mG ≤ mΩ)
    {A B : Set Ω} (hA : @MeasurableSet Ω mΩ A) (hB : MeasurableSet[mG] B) :
    P.real (A ∩ B) = ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) ω * condProbSigma mG P A ω ∂P := by
  have hBm : @MeasurableSet Ω mΩ B := hmG B hB
  have hintA : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hA
  have hmul : (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) ω * condProbSigma mG P A ω) =
      B.indicator (condProbSigma mG P A) := by
    ext ω; by_cases hω : ω ∈ B <;> simp [hω]
  have hrhs : ∫ ω, B.indicator (condProbSigma mG P A) ω ∂P =
      ∫ ω in B, condProbSigma mG P A ω ∂P := integral_indicator hBm
  rw [funext_iff.mpr (congrFun hmul), hrhs, condProbSigma_def, setIntegral_condExp hmG hintA hB]
  have hlhs : ∫ ω in B, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real (A ∩ B) := by
    rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  exact hlhs.symm

/-- Almost-sure uniqueness of $\mathbb{P}_{\mathscr{G}}(\cdot, A)$: any `mG`-measurable integrable
random variable `g` satisfying $\mathbb{P}(A \cap B) = \int_B g\,d\mathbb{P}$ for all `B` in `mG`
agrees `P`-almost everywhere with `condProbSigma mG P A`. -/
theorem ae_eq_condProbSigma_of_forall_setIntegral_eq {mG : MeasurableSpace Ω}
    {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ) [IsFiniteMeasure P] (hmG : mG ≤ mΩ)
    {A : Set Ω} (hA : @MeasurableSet Ω mΩ A) {g : Ω → ℝ}
    (hg_meas : Measurable[mG] g) (hg_int : Integrable g P)
    (h_eq : ∀ ⦃B : Set Ω⦄, MeasurableSet[mG] B → ∫ ω in B, g ω ∂P = P.real (A ∩ B)) :
    g =ᵐ[P] condProbSigma mG P A := by
  refine ae_eq_condExp_of_forall_setIntegral_eq hmG ((integrable_const (1 : ℝ)).indicator hA)
    (fun _ _ _ ↦ hg_int.integrableOn) (fun B hB _ ↦ ?_)
    hg_meas.stronglyMeasurable.aestronglyMeasurable
  have hrhs : ∫ ω in B, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real (A ∩ B) := by
    rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  rw [hrhs, h_eq hB]

/-! ### 2. Conditional Independence Given Events and Sub-$\sigma$-Algebras -/

/-- Events `A` and `B` are **conditionally independent given an event `G`**
($A \perp\!\!\!\perp_{\mathbb{P}_G} B$) if $\mathbb{P}(G) \neq 0$ and
$\mathbb{P}_G(A \cap B) = \mathbb{P}_G(A)\,\mathbb{P}_G(B)$. -/
def CondIndepSetGivenEvent [MeasurableSpace Ω] (P : Measure Ω) (G A B : Set Ω) : Prop :=
  P G ≠ 0 ∧ P[A ∩ B | G] = P[A | G] * P[B | G]

/-- Definitional equation for `CondIndepSetGivenEvent`. -/
theorem condIndepSetGivenEvent_def [MeasurableSpace Ω] (P : Measure Ω) (G A B : Set Ω) :
    CondIndepSetGivenEvent P G A B = (P G ≠ 0 ∧ P[A ∩ B | G] = P[A | G] * P[B | G]) := rfl

/-- Characterization of `CondIndepSetGivenEvent`. -/
@[simp, grind =]
theorem condIndepSetGivenEvent_iff [MeasurableSpace Ω] {P : Measure Ω} {G A B : Set Ω} :
    CondIndepSetGivenEvent P G A B ↔ P G ≠ 0 ∧ P[A ∩ B | G] = P[A | G] * P[B | G] := Iff.rfl

/-- Symmetry of `CondIndepSetGivenEvent`. -/
@[symm]
theorem CondIndepSetGivenEvent.symm [MeasurableSpace Ω] {P : Measure Ω} {G A B : Set Ω}
    (h : CondIndepSetGivenEvent P G A B) : CondIndepSetGivenEvent P G B A :=
  ⟨h.1, by rw [Set.inter_comm, h.2, mul_comm]⟩

/-- Sub-$\sigma$-algebras `mF₁` and `mF₂` are **conditionally independent given an event `G`**
($\mathscr{F}_1 \perp\!\!\!\perp_{\mathbb{P}_G} \mathscr{F}_2$) if `CondIndepSetGivenEvent P G A B`
holds for all `A` in `mF₁` and `B` in `mF₂`. -/
def CondIndepGivenEvent (mF₁ mF₂ : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) (G : Set Ω) : Prop :=
  ∀ ⦃A : Set Ω⦄, MeasurableSet[mF₁] A →
    ∀ ⦃B : Set Ω⦄, MeasurableSet[mF₂] B → @CondIndepSetGivenEvent Ω mΩ P G A B

/-- Characterization of `CondIndepGivenEvent`. -/
@[simp, grind =]
theorem condIndepGivenEvent_iff {mF₁ mF₂ mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    {G : Set Ω} :
    CondIndepGivenEvent mF₁ mF₂ P G ↔
      ∀ ⦃A : Set Ω⦄, MeasurableSet[mF₁] A →
        ∀ ⦃B : Set Ω⦄, MeasurableSet[mF₂] B → @CondIndepSetGivenEvent Ω mΩ P G A B := Iff.rfl

/-- `CondIndepGivenEvent mF₁ mF₂ P G` is equivalent to `P G ≠ 0` together with
`ProbabilityTheory.Indep mF₁ mF₂ (P[|G])`. -/
theorem condIndepGivenEvent_iff_indep_cond {mF₁ mF₂ mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {G : Set Ω} :
    CondIndepGivenEvent mF₁ mF₂ P G ↔
      P G ≠ 0 ∧ @Indep Ω mF₁ mF₂ mΩ (@ProbabilityTheory.cond Ω mΩ P G) := by
  rw [Indep_iff]
  refine ⟨fun h ↦ ⟨(h (@MeasurableSet.empty _ mF₁) (@MeasurableSet.empty _ mF₂)).1,
    fun A B hA hB ↦ (h hA hB).2⟩,
    fun ⟨hG, hind⟩ A hA B hB ↦ ⟨hG, hind A B hA hB⟩⟩

/-- Events `A` and `B` are **conditionally independent given a sub-$\sigma$-algebra `mG`**
($A \perp\!\!\!\perp_{\mathbb{P}_{\mathscr{G}}} B$) if
$\mathbb{P}_{\mathscr{G}}(\cdot, A \cap B)$ agrees `P`-almost everywhere with
$\mathbb{P}_{\mathscr{G}}(\cdot, A)\,\mathbb{P}_{\mathscr{G}}(\cdot, B)$. -/
def CondIndepSetGivenSigma (mG : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (A B : Set Ω) (P : @Measure Ω mΩ) : Prop :=
  condProbSigma mG P (A ∩ B) =ᵐ[P] condProbSigma mG P A * condProbSigma mG P B

/-- Characterization of `CondIndepSetGivenSigma`. -/
@[simp, grind =]
theorem condIndepSetGivenSigma_iff {mG mΩ : MeasurableSpace Ω} {A B : Set Ω}
    {P : @Measure Ω mΩ} :
    CondIndepSetGivenSigma mG A B P ↔
      condProbSigma mG P (A ∩ B) =ᵐ[P] condProbSigma mG P A * condProbSigma mG P B := Iff.rfl

/-- Symmetry of `CondIndepSetGivenSigma`. -/
@[symm]
theorem CondIndepSetGivenSigma.symm {mG mΩ : MeasurableSpace Ω} {A B : Set Ω}
    {P : @Measure Ω mΩ} (h : CondIndepSetGivenSigma mG A B P) :
    CondIndepSetGivenSigma mG B A P := by
  rw [condIndepSetGivenSigma_iff, Set.inter_comm, mul_comm]
  exact h

/-- `ProbabilityTheory.SubsigmaCondIndep mG mF₁ mF₂ P` is equivalent to
`CondIndepSetGivenSigma mG A B P` for all `mF₁`-measurable `A` and `mF₂`-measurable `B`. -/
theorem subsigmaCondIndep_iff_forall_condIndepSetGivenSigma {mG mF₁ mF₂ mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} :
    SubsigmaCondIndep mG mF₁ mF₂ P ↔
      ∀ ⦃A : Set Ω⦄, MeasurableSet[mF₁] A →
        ∀ ⦃B : Set Ω⦄, MeasurableSet[mF₂] B → CondIndepSetGivenSigma mG A B P :=
  subsigmaCondIndep_iff

/-! ### 3. Almost-Sure Equality, Determination, and Synchronisation -/

/-- Events `A` and `B` are **almost surely equal** under `P` ($A \stackrel{\mathbb{P}}{=} B$) if
their symmetric difference `symmDiff A B` has `P`-measure zero. -/
def AlmostSureEq [MeasurableSpace Ω] (P : Measure Ω) (A B : Set Ω) : Prop :=
  P (symmDiff A B) = 0

/-- Definitional equation for `AlmostSureEq`. -/
theorem almostSureEq_def [MeasurableSpace Ω] (P : Measure Ω) (A B : Set Ω) :
    AlmostSureEq P A B = (P (symmDiff A B) = 0) := rfl

/-- Characterization of `AlmostSureEq`. -/
@[simp, grind =]
theorem almostSureEq_iff [MeasurableSpace Ω] {P : Measure Ω} {A B : Set Ω} :
    AlmostSureEq P A B ↔ P (symmDiff A B) = 0 := Iff.rfl

/-- `AlmostSureEq P A B` coincides with `A =ᵐ[P] B`. -/
theorem almostSureEq_iff_ae_eq [MeasurableSpace Ω] {P : Measure Ω} {A B : Set Ω} :
    AlmostSureEq P A B ↔ (A =ᵐ[P] B) := by
  rw [almostSureEq_iff, symmDiff_def, measure_union_null_iff, ← ae_eq_set]

/-- Reflexivity of `AlmostSureEq`. -/
@[refl]
theorem AlmostSureEq.refl [MeasurableSpace Ω] (P : Measure Ω) (A : Set Ω) :
    AlmostSureEq P A A := by
  simp [AlmostSureEq]

/-- Symmetry of `AlmostSureEq`. -/
@[symm]
theorem AlmostSureEq.symm [MeasurableSpace Ω] {P : Measure Ω} {A B : Set Ω}
    (h : AlmostSureEq P A B) : AlmostSureEq P B A := by
  rwa [almostSureEq_iff, symmDiff_comm]

/-- Transitivity of `AlmostSureEq`. -/
theorem AlmostSureEq.trans [MeasurableSpace Ω] {P : Measure Ω} {A B C : Set Ω}
    (hAB : AlmostSureEq P A B) (hBC : AlmostSureEq P B C) : AlmostSureEq P A C :=
  almostSureEq_iff_ae_eq.mpr ((almostSureEq_iff_ae_eq.mp hAB).trans (almostSureEq_iff_ae_eq.mp hBC))

/-- `AlmostSureEq P` is an equivalence relation on events. -/
theorem equivalence_almostSureEq [MeasurableSpace Ω] (P : Measure Ω) :
    Equivalence (AlmostSureEq P) :=
  ⟨AlmostSureEq.refl P, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Almost surely equal events have the same probability. -/
theorem AlmostSureEq.measure_eq [MeasurableSpace Ω] {P : Measure Ω} {A B : Set Ω}
    (h : AlmostSureEq P A B) : P A = P B :=
  measure_congr (almostSureEq_iff_ae_eq.mp h)

/-- Events `A` and `B` are **almost surely equal given an event `G`**
($A \stackrel{\mathbb{P}_G}{=} B$) if $\mathbb{P}(G) \neq 0$ and
$\mathbb{P}_G(A \triangle B) = 0$. -/
def CondAlmostSureEq [MeasurableSpace Ω] (P : Measure Ω) (G A B : Set Ω) : Prop :=
  P G ≠ 0 ∧ P[symmDiff A B | G] = 0

/-- Characterization of `CondAlmostSureEq`. -/
@[simp, grind =]
theorem condAlmostSureEq_iff [MeasurableSpace Ω] {P : Measure Ω} {G A B : Set Ω} :
    CondAlmostSureEq P G A B ↔ P G ≠ 0 ∧ P[symmDiff A B | G] = 0 := Iff.rfl

/-- `CondAlmostSureEq P G A B` is equivalent to `P G ≠ 0` and `AlmostSureEq (P[|G]) A B`. -/
theorem condAlmostSureEq_iff_almostSureEq_cond [MeasurableSpace Ω] {P : Measure Ω}
    {G A B : Set Ω} :
    CondAlmostSureEq P G A B ↔ P G ≠ 0 ∧ AlmostSureEq (P[|G]) A B := Iff.rfl

/-- For finite measures and measurable `G`, `CondAlmostSureEq P G A B` holds iff `P G ≠ 0` and
`P (G ∩ symmDiff A B) = 0`. -/
theorem condAlmostSureEq_iff_inter_eq_zero [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {G A B : Set Ω} (hGm : MeasurableSet G) :
    CondAlmostSureEq P G A B ↔ P G ≠ 0 ∧ P (G ∩ symmDiff A B) = 0 := by
  rw [condAlmostSureEq_iff, ProbabilityTheory.cond_apply hGm]
  refine and_congr_right fun _ ↦ ?_
  have hinv : (P G)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top P G)
  simp [mul_eq_zero, hinv]

/-- Redundancy of almost-sure equality given a sub-$\sigma$-algebra $\mathscr{G}$: for any
finite measure `P`, sub-$\sigma$-algebra `mG ≤ mΩ`, and measurable events `A, B`,
$\mathbb{P}_{\mathscr{G}}(\omega, A \triangle B) = 0$ almost everywhere if and only if
$A \stackrel{\mathbb{P}}{=} B$. -/
theorem condProbSigma_symmDiff_ae_eq_zero_iff {mG mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsFiniteMeasure P] (hmG : mG ≤ mΩ) {A B : Set Ω}
    (hA : @MeasurableSet Ω mΩ A) (hB : @MeasurableSet Ω mΩ B) :
    condProbSigma mG P (symmDiff A B) =ᵐ[P] 0 ↔ @AlmostSureEq Ω mΩ P A B := by
  have hSD : @MeasurableSet Ω mΩ (symmDiff A B) := hA.symmDiff hB
  refine ⟨fun hzero ↦ ?_, fun haseq ↦ ?_⟩
  · have hint : ∫ ω, condProbSigma mG P (symmDiff A B) ω ∂P = 0 := by
      rw [integral_congr_ae hzero]; simp
    rw [condProbSigma_def, integral_condExp hmG] at hint
    have hind_eq : ∫ ω, (symmDiff A B).indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂P =
        P.real (symmDiff A B) := by
      rw [integral_indicator hSD, setIntegral_const, smul_eq_mul, mul_one]
    rw [hind_eq, measureReal_eq_zero_iff] at hint
    exact hint
  · have hae : (symmDiff A B).indicator (fun _ : Ω ↦ (1 : ℝ)) =ᵐ[P] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) haseq
      by_contra hnot
      exact hω (Set.indicator_of_notMem hnot _)
    exact (condExp_congr_ae hae).trans (EventuallyEq.of_eq condExp_zero)

/-- Sub-$\sigma$-algebra `mF₁` is **determined by** `mF₂` under `P`
($\mathscr{F}_1 \subseteq_{\mathbb{P}} \mathscr{F}_2$) if every `mF₁`-measurable event is `P`-almost
surely equal to some `mF₂`-measurable event. -/
def SigmaDeterminedBy (mF₁ mF₂ : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) : Prop :=
  ∀ ⦃A : Set Ω⦄, MeasurableSet[mF₁] A →
    ∃ B : Set Ω, MeasurableSet[mF₂] B ∧ @AlmostSureEq Ω mΩ P A B

/-- Characterization of `SigmaDeterminedBy`. -/
@[simp, grind =]
theorem sigmaDeterminedBy_iff {mF₁ mF₂ mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} :
    SigmaDeterminedBy mF₁ mF₂ P ↔
      ∀ ⦃A : Set Ω⦄, MeasurableSet[mF₁] A →
        ∃ B : Set Ω, MeasurableSet[mF₂] B ∧ @AlmostSureEq Ω mΩ P A B := Iff.rfl

/-- Sub-$\sigma$-algebras `mF₁` and `mF₂` are **synchronised** under `P`
($\mathscr{F}_1 \stackrel{\mathbb{P}}{=} \mathscr{F}_2$) if each is determined by the other. -/
def SigmaSynchronised (mF₁ mF₂ : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) : Prop :=
  SigmaDeterminedBy mF₁ mF₂ P ∧ SigmaDeterminedBy mF₂ mF₁ P

/-- Characterization of `SigmaSynchronised`. -/
@[simp, grind =]
theorem sigmaSynchronised_iff {mF₁ mF₂ mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} :
    SigmaSynchronised mF₁ mF₂ P ↔
      SigmaDeterminedBy mF₁ mF₂ P ∧ SigmaDeterminedBy mF₂ mF₁ P := Iff.rfl

/-- Reflexivity of `SigmaSynchronised`. -/
theorem SigmaSynchronised.refl (mF : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) : SigmaSynchronised mF mF P :=
  ⟨fun A hA ↦ ⟨A, hA, @AlmostSureEq.refl Ω mΩ P A⟩,
   fun A hA ↦ ⟨A, hA, @AlmostSureEq.refl Ω mΩ P A⟩⟩

/-- Symmetry of `SigmaSynchronised`. -/
@[symm]
theorem SigmaSynchronised.symm {mF₁ mF₂ mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    (h : SigmaSynchronised mF₁ mF₂ P) : SigmaSynchronised mF₂ mF₁ P :=
  ⟨h.2, h.1⟩

/-- Transitivity of `SigmaSynchronised`. -/
theorem SigmaSynchronised.trans {mF₁ mF₂ mF₃ mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    (h₁₂ : SigmaSynchronised mF₁ mF₂ P) (h₂₃ : SigmaSynchronised mF₂ mF₃ P) :
    SigmaSynchronised mF₁ mF₃ P := by
  refine ⟨fun A hA ↦ ?_, fun C hC ↦ ?_⟩
  · obtain ⟨B, hB, hAB⟩ := h₁₂.1 hA
    obtain ⟨C, hC, hBC⟩ := h₂₃.1 hB
    exact ⟨C, hC, @AlmostSureEq.trans Ω mΩ P A B C hAB hBC⟩
  · obtain ⟨B, hB, hCB⟩ := h₂₃.2 hC
    obtain ⟨A, hA, hBA⟩ := h₁₂.2 hB
    exact ⟨A, hA, @AlmostSureEq.trans Ω mΩ P C B A hCB hBA⟩

/-- `fun mF₁ mF₂ ↦ SigmaSynchronised mF₁ mF₂ P` is an equivalence relation on
sub-$\sigma$-algebras. -/
theorem equivalence_sigmaSynchronised {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ) :
    Equivalence (fun mF₁ mF₂ ↦ SigmaSynchronised mF₁ mF₂ P) :=
  ⟨fun mF ↦ SigmaSynchronised.refl mF P, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Sub-$\sigma$-algebra `mF₁` is **determined by `mF₂` given an event `G`**
($\mathscr{F}_1 \subseteq_{\mathbb{P}_G} \mathscr{F}_2$) if $\mathbb{P}(G) \neq 0$ and every
`mF₁`-measurable event is almost surely equal given `G` to some `mF₂`-measurable event. -/
def CondSigmaDeterminedBy (mF₁ mF₂ : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) (G : Set Ω) : Prop :=
  P G ≠ 0 ∧ ∀ ⦃A : Set Ω⦄, MeasurableSet[mF₁] A →
    ∃ B : Set Ω, MeasurableSet[mF₂] B ∧ @CondAlmostSureEq Ω mΩ P G A B

/-- Sub-$\sigma$-algebras `mF₁` and `mF₂` are **synchronised given an event `G`**
($\mathscr{F}_1 \stackrel{\mathbb{P}_G}{=} \mathscr{F}_2$) if each is determined by the other given
`G`. -/
def CondSigmaSynchronised (mF₁ mF₂ : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) (G : Set Ω) : Prop :=
  CondSigmaDeterminedBy mF₁ mF₂ P G ∧ CondSigmaDeterminedBy mF₂ mF₁ P G

/-- `CondSigmaSynchronised mF₁ mF₂ P G` is equivalent to `P G ≠ 0` and
`SigmaSynchronised mF₁ mF₂ (P[|G])`. -/
theorem condSigmaSynchronised_iff_sigmaSynchronised_cond {mF₁ mF₂ mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {G : Set Ω} :
    CondSigmaSynchronised mF₁ mF₂ P G ↔
      P G ≠ 0 ∧ @SigmaSynchronised Ω mF₁ mF₂ mΩ (@ProbabilityTheory.cond Ω mΩ P G) := by
  refine ⟨fun ⟨⟨hG, h₁⟩, ⟨_, h₂⟩⟩ ↦ ⟨hG, fun A hA ↦ ?_, fun B hB ↦ ?_⟩,
    fun ⟨hG, h₁, h₂⟩ ↦ ⟨⟨hG, fun A hA ↦ ?_⟩, ⟨hG, fun B hB ↦ ?_⟩⟩⟩
  · obtain ⟨B, hB, _, hAB⟩ := h₁ hA; exact ⟨B, hB, hAB⟩
  · obtain ⟨A, hA, _, hBA⟩ := h₂ hB; exact ⟨A, hA, hBA⟩
  · obtain ⟨B, hB, hAB⟩ := h₁ hA; exact ⟨B, hB, hG, hAB⟩
  · obtain ⟨A, hA, hBA⟩ := h₂ hB; exact ⟨A, hA, hG, hBA⟩

end ProbabilityPreliminaries

end Papers.arxiv_2601_00507
