module

/- Source paper attribution (adapted work):
Authors: Alexander Shapiro and Yan Li.
Title: Statistical robustness and time consistency in risk averse optimization.
Source: arXiv:2611.23640 (v1), https://arxiv.org/abs/2611.23640.
Copyright © 2026 Alexander Shapiro and Yan Li.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode); provided without
  warranties per the CC BY 4.0 disclaimer of warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. -/

public import PaperLib.Probability.Decision.RiskMeasure
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Quantile

import TauCeti.Probability.Quantile.Map

/-!
# Risk Functionals, Axioms (A1)–(A4), Value-at-Risk, and Average Value-at-Risk

This module formalizes the opening of Section 2 of Shapiro and Li (`arXiv:2611.23640v1`),
developing nonatomic probability measures, risk spaces, the risk-functional axioms `(A1)`–`(A4)`,
bridges to `ProbabilityTheory.IsMonetaryRiskMeasure` and `ProbabilityTheory.IsCoherentRiskMeasure`,
Value-at-Risk, and Average Value-at-Risk.

## Main declarations

* `Papers.arxiv_2611_23640.IsNonatomicMeasure`,
  `Papers.arxiv_2611_23640.isNonatomicMeasure_volume_Ico`: nonatomic probability measures and
  nonatomicity of Lebesgue measure on `[0, 1)`.
* `Papers.arxiv_2611_23640.IsRiskSpace`, `Papers.arxiv_2611_23640.measurableRiskSpace`,
  `Papers.arxiv_2611_23640.boundedMeasurableRiskSpace`,
  `Papers.arxiv_2611_23640.integrableRiskSpace`: linear spaces of measurable random variables
  containing the constants.
* `Papers.arxiv_2611_23640.IsMonotoneOn`, `Papers.arxiv_2611_23640.IsTransEquivOn`,
  `Papers.arxiv_2611_23640.IsPosHomOn`, `Papers.arxiv_2611_23640.IsConvexOn`,
  `Papers.arxiv_2611_23640.IsRiskMeasureOn`, `Papers.arxiv_2611_23640.IsCoherentRiskOn`:
  risk-functional axioms `(A1)`–`(A4)` on a linear space `Z` under a probability measure `P`,
  together with bridges to `ProbabilityTheory.IsMonetaryRiskMeasure` and
  `ProbabilityTheory.IsCoherentRiskMeasure`.
* `Papers.arxiv_2611_23640.rvValueAtRisk_eq_sInf_cdf`,
  `Papers.arxiv_2611_23640.isRiskMeasureOn_rvValueAtRisk`,
  `Papers.arxiv_2611_23640.not_isConvexOn_rvValueAtRisk_uniformOn_fin3`: Value-at-Risk
  characterization, satisfaction of `(A1)`–`(A3)`, and failure of convexity `(A4)`.
* `Papers.arxiv_2611_23640.rvExpectedShortfall_eq_sInf`,
  `Papers.arxiv_2611_23640.rvExpectedShortfall_eq_integral_rvValueAtRisk`,
  `Papers.arxiv_2611_23640.isCoherentRiskOn_rvExpectedShortfall`: Rockafellar–Uryasev variational
  identity, integral-of-VaR representation, and coherence of Average Value-at-Risk on `L¹(P)`.

## Source correspondence

All references are to `Non-convex-Nov16.tex` (`arXiv:2611.23640v1`):

* Section 1–2 preliminaries (lines 450–466): `Papers.arxiv_2611_23640.IsNonatomicMeasure`,
  `Papers.arxiv_2611_23640.isNonatomicMeasure_volume_Ico`.
* Axioms `(A1)`–`(A4)` and Def. 2.1 (lines 476–497):
  `Papers.arxiv_2611_23640.IsRiskSpace`, `Papers.arxiv_2611_23640.IsMonotoneOn`,
  `Papers.arxiv_2611_23640.IsTransEquivOn`, `Papers.arxiv_2611_23640.IsPosHomOn`,
  `Papers.arxiv_2611_23640.IsConvexOn`, `Papers.arxiv_2611_23640.IsRiskMeasureOn`,
  `Papers.arxiv_2611_23640.IsCoherentRiskOn`.
* Eq. `(2.1)` (lines 498–503): `Papers.arxiv_2611_23640.rvValueAtRisk_eq_sInf_cdf`,
  `Papers.arxiv_2611_23640.rvValueAtRisk_eq_quantile`,
  `Papers.arxiv_2611_23640.isMonotoneOn_rvValueAtRisk`,
  `Papers.arxiv_2611_23640.isTransEquivOn_rvValueAtRisk`,
  `Papers.arxiv_2611_23640.isPosHomOn_rvValueAtRisk`,
  `Papers.arxiv_2611_23640.isRiskMeasureOn_rvValueAtRisk`,
  `Papers.arxiv_2611_23640.not_isConvexOn_rvValueAtRisk_uniformOn_fin3`.
* Eq. `(2.2)` (lines 504–511):
  `Papers.arxiv_2611_23640.isLeast_range_rvExpectedShortfall`,
  `Papers.arxiv_2611_23640.rvExpectedShortfall_eq_sInf`,
  `Papers.arxiv_2611_23640.rvExpectedShortfall_eq_integral_rvValueAtRisk`,
  `Papers.arxiv_2611_23640.isCoherentRiskOn_rvExpectedShortfall`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction ProbabilityTheory

namespace Papers.arxiv_2611_23640

/-! ### Nonatomic measures, risk spaces, and axioms (A1)–(A4) -/

section NonatomicAndRiskSpace

/-- A measure `P` is **nonatomic** if every measurable set `A` with `0 < P A` contains a
measurable subset `A' ⊆ A` with `0 < P A' < P A`. -/
@[expose]
def IsNonatomicMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) : Prop :=
  ∀ A, MeasurableSet A → 0 < P A →
    ∃ A', MeasurableSet A' ∧ A' ⊆ A ∧ 0 < P A' ∧ P A' < P A

/-- Definitional equality for `Papers.arxiv_2611_23640.IsNonatomicMeasure`. -/
lemma isNonatomicMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    IsNonatomicMeasure P =
      (∀ A, MeasurableSet A → 0 < P A →
        ∃ A', MeasurableSet A' ∧ A' ⊆ A ∧ 0 < P A' ∧ P A' < P A) := by rfl

/-- Equivalence characterization of `Papers.arxiv_2611_23640.IsNonatomicMeasure`. -/
@[simp, grind =] lemma isNonatomicMeasure_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    IsNonatomicMeasure P ↔
      ∀ A, MeasurableSet A → 0 < P A →
        ∃ A', MeasurableSet A' ∧ A' ⊆ A ∧ 0 < P A' ∧ P A' < P A := by
  rfl

/-- Lebesgue measure restricted to `[0, 1)` is nonatomic. -/
theorem isNonatomicMeasure_volume_Ico :
    IsNonatomicMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  intro A hA hpos
  have hA_Ico_pos : 0 < volume (A ∩ Set.Ico (0 : ℝ) 1) := by
    rwa [Measure.restrict_apply hA] at hpos
  have hA_Ico_lt : volume (A ∩ Set.Ico (0 : ℝ) 1) < ⊤ :=
    (measure_mono Set.inter_subset_right).trans_lt (by simp)
  let f : ℝ → ℝ := fun t ↦ (volume (A ∩ Set.Ico 0 t)).toReal
  have hf_lip : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      |f t₁ - f t₂| ≤ |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂
    wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
    · rw [abs_sub_comm (f t₁), abs_sub_comm t₁]
      exact this t₂ ht₂ t₁ ht₁ (le_of_not_ge hle)
    have hsub : A ∩ Set.Ico 0 t₁ ⊆ A ∩ Set.Ico 0 t₂ :=
      Set.inter_subset_inter_right A (Set.Ico_subset_Ico_right hle)
    have hfin2 : volume (A ∩ Set.Ico 0 t₂) < ⊤ :=
      (measure_mono ((Set.inter_subset_right).trans (Set.Ico_subset_Ico_right ht₂.2))).trans_lt
        (by simp)
    have hfin1 : volume (A ∩ Set.Ico 0 t₁) < ⊤ := (measure_mono hsub).trans_lt hfin2
    have hdiff_sub : (A ∩ Set.Ico 0 t₂) \ (A ∩ Set.Ico 0 t₁) ⊆ Set.Ico t₁ t₂ := by
      intro x ⟨⟨hxA, hx0, hx2⟩, hxnot⟩
      refine ⟨?_, hx2⟩
      by_contra hlt
      exact hxnot ⟨hxA, hx0, not_le.mp hlt⟩
    have hmeas1 : MeasurableSet (A ∩ Set.Ico 0 t₁) := hA.inter measurableSet_Ico
    have hsub_le : f t₂ - f t₁ ≤ t₂ - t₁ := by
      rw [← ENNReal.toReal_sub_of_le (measure_mono hsub) hfin2.ne,
        ← measure_sdiff hsub hmeas1.nullMeasurableSet hfin1.ne]
      have hvol : volume ((A ∩ Set.Ico 0 t₂) \ (A ∩ Set.Ico 0 t₁)) ≤
          ENNReal.ofReal (t₂ - t₁) :=
        (measure_mono hdiff_sub).trans (by rw [Real.volume_Ico])
      exact (ENNReal.toReal_mono (by simp) hvol).trans_eq
        (ENNReal.toReal_ofReal (sub_nonneg.mpr hle))
    have hnonneg : 0 ≤ f t₂ - f t₁ :=
      sub_nonneg.mpr (ENNReal.toReal_mono hfin2.ne (measure_mono hsub))
    rw [abs_sub_comm, abs_of_nonneg hnonneg, abs_sub_comm t₁, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hsub_le
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    refine ⟨ε, hε, fun s hs hdist ↦ ?_⟩
    exact (hf_lip s hs t ht).trans_lt (by simpa [Real.dist_eq] using hdist)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1_pos : 0 < f 1 := ENNReal.toReal_pos hA_Ico_pos.ne' hA_Ico_lt.ne
  have hmid : (f 1) / 2 ∈ Set.Icc (f 0) (f 1) := ⟨by linarith, by linarith⟩
  obtain ⟨t, htIcc, hft⟩ := intermediate_value_Icc zero_le_one hf_cont hmid
  have hlt_t : volume (A ∩ Set.Ico 0 t) < ⊤ :=
    (measure_mono (Set.inter_subset_right.trans (Set.Ico_subset_Ico_right htIcc.2))).trans_lt
      (by simp)
  refine ⟨A ∩ Set.Ico 0 t, hA.inter measurableSet_Ico, Set.inter_subset_left, ?_, ?_⟩
  · rw [Measure.restrict_apply (hA.inter measurableSet_Ico),
      Set.inter_assoc, Set.inter_eq_left.mpr (Set.Ico_subset_Ico_right htIcc.2)]
    exact (ENNReal.toReal_pos_iff.mp (by change 0 < f t; linarith)).1
  · rw [Measure.restrict_apply (hA.inter measurableSet_Ico), Measure.restrict_apply hA,
      Set.inter_assoc, Set.inter_eq_left.mpr (Set.Ico_subset_Ico_right htIcc.2)]
    exact lt_of_not_ge fun hge ↦
      (ENNReal.toReal_mono hlt_t.ne hge).not_gt (by change f t < f 1; linarith)

/-- A Dirac measure on a measurable-singleton space is not nonatomic. -/
theorem not_isNonatomicMeasure_dirac {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (a : Ω) : ¬ IsNonatomicMeasure (Measure.dirac a) := by
  intro h
  obtain ⟨A', _, hsub, h0, hlt⟩ := h {a} (measurableSet_singleton a) (by simp)
  rcases Set.subset_singleton_iff_eq.mp hsub with rfl | rfl
  · simp at h0
  · simp at hlt

/-- A linear subspace `Z` of `Ω → ℝ` is a **risk space** if every element is measurable and `Z`
contains the constant function `1` (hence all constant functions and shifts `f + const c`). -/
@[expose]
def IsRiskSpace {Ω : Type*} [MeasurableSpace Ω] (Z : Submodule ℝ (Ω → ℝ)) : Prop :=
  (∀ f ∈ Z, Measurable f) ∧ (fun _ : Ω ↦ (1 : ℝ)) ∈ Z

/-- Definitional equality for `Papers.arxiv_2611_23640.IsRiskSpace`. -/
lemma isRiskSpace_def {Ω : Type*} [MeasurableSpace Ω] (Z : Submodule ℝ (Ω → ℝ)) :
    IsRiskSpace Z = ((∀ f ∈ Z, Measurable f) ∧ (fun _ : Ω ↦ (1 : ℝ)) ∈ Z) := by rfl

/-- Equivalence characterization of `Papers.arxiv_2611_23640.IsRiskSpace`. -/
@[simp, grind =] lemma isRiskSpace_iff {Ω : Type*} [MeasurableSpace Ω]
    (Z : Submodule ℝ (Ω → ℝ)) :
    IsRiskSpace Z ↔ (∀ f ∈ Z, Measurable f) ∧ (fun _ : Ω ↦ (1 : ℝ)) ∈ Z := by rfl

/-- Every function in a risk space is measurable. -/
lemma IsRiskSpace.measurable {Ω : Type*} [MeasurableSpace Ω] {Z : Submodule ℝ (Ω → ℝ)}
    (hZ : IsRiskSpace Z) {f : Ω → ℝ} (hf : f ∈ Z) : Measurable f := hZ.1 f hf

/-- Every risk space contains the constant function `1`. -/
lemma IsRiskSpace.one_mem {Ω : Type*} [MeasurableSpace Ω] {Z : Submodule ℝ (Ω → ℝ)}
    (hZ : IsRiskSpace Z) : (fun _ : Ω ↦ (1 : ℝ)) ∈ Z := hZ.2

/-- Every risk space contains every constant function `fun _ ↦ c`. -/
lemma IsRiskSpace.const_mem {Ω : Type*} [MeasurableSpace Ω] {Z : Submodule ℝ (Ω → ℝ)}
    (hZ : IsRiskSpace Z) (c : ℝ) : (fun _ : Ω ↦ c) ∈ Z := by
  have heq : (fun _ : Ω ↦ c) = c • (fun _ : Ω ↦ (1 : ℝ)) := by ext; simp
  exact heq ▸ Z.smul_mem c hZ.one_mem

/-- Every risk space is closed under adding a constant `fun ω ↦ f ω + c`. -/
lemma IsRiskSpace.add_const_mem {Ω : Type*} [MeasurableSpace Ω] {Z : Submodule ℝ (Ω → ℝ)}
    (hZ : IsRiskSpace Z) {f : Ω → ℝ} (hf : f ∈ Z) (c : ℝ) : (fun ω ↦ f ω + c) ∈ Z :=
  Z.add_mem hf (hZ.const_mem c)

/-- Every risk space is closed under subtracting a constant `fun ω ↦ f ω - c`. -/
lemma IsRiskSpace.sub_const_mem {Ω : Type*} [MeasurableSpace Ω] {Z : Submodule ℝ (Ω → ℝ)}
    (hZ : IsRiskSpace Z) {f : Ω → ℝ} (hf : f ∈ Z) (c : ℝ) : (fun ω ↦ f ω - c) ∈ Z :=
  Z.sub_mem hf (hZ.const_mem c)

/-- The risk space of all measurable real-valued random variables on `Ω`. -/
@[expose]
def measurableRiskSpace (Ω : Type*) [MeasurableSpace Ω] : Submodule ℝ (Ω → ℝ) where
  carrier := {f : Ω → ℝ | Measurable f}
  add_mem' hf hg := hf.add hg
  zero_mem' := measurable_zero
  smul_mem' c _ hf := hf.const_mul c

/-- Membership in `Papers.arxiv_2611_23640.measurableRiskSpace`. -/
@[simp] lemma mem_measurableRiskSpace_iff {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) :
    f ∈ measurableRiskSpace Ω ↔ Measurable f := by rfl

/-- `Papers.arxiv_2611_23640.measurableRiskSpace` is a risk space. -/
theorem isRiskSpace_measurableRiskSpace (Ω : Type*) [MeasurableSpace Ω] :
    IsRiskSpace (measurableRiskSpace Ω) := ⟨fun _ hf ↦ hf, measurable_const⟩

/-- The risk space of all bounded measurable real-valued random variables on `Ω`. -/
@[expose]
def boundedMeasurableRiskSpace (Ω : Type*) [MeasurableSpace Ω] : Submodule ℝ (Ω → ℝ) where
  carrier := {f : Ω → ℝ | Measurable f ∧ ∃ M : ℝ, ∀ ω, |f ω| ≤ M}
  add_mem' := fun ⟨hf, Mf, hMf⟩ ⟨hg, Mg, hMg⟩ ↦
    ⟨hf.add hg, Mf + Mg, fun ω ↦ (abs_add_le _ _).trans (add_le_add (hMf ω) (hMg ω))⟩
  zero_mem' := ⟨measurable_zero, 0, fun _ ↦ by simp⟩
  smul_mem' := fun c _ ⟨hf, M, hM⟩ ↦
    ⟨hf.const_mul c, |c| * max M 0, fun ω ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left ((hM ω).trans (le_max_left M 0)) (abs_nonneg c)⟩

/-- Membership in `Papers.arxiv_2611_23640.boundedMeasurableRiskSpace`. -/
@[simp]
lemma mem_boundedMeasurableRiskSpace_iff {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) :
    f ∈ boundedMeasurableRiskSpace Ω ↔ Measurable f ∧ ∃ M : ℝ, ∀ ω, |f ω| ≤ M := by
  rfl

/-- `Papers.arxiv_2611_23640.boundedMeasurableRiskSpace` is a risk space. -/
theorem isRiskSpace_boundedMeasurableRiskSpace (Ω : Type*) [MeasurableSpace Ω] :
    IsRiskSpace (boundedMeasurableRiskSpace Ω) :=
  ⟨fun _ hf ↦ hf.1, measurable_const, 1, fun _ ↦ by norm_num⟩

/-- The risk space of measurable `P`-integrable random variables (`L¹(P)` representatives). -/
@[expose]
def integrableRiskSpace {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    Submodule ℝ (Ω → ℝ) where
  carrier := {f : Ω → ℝ | Measurable f ∧ Integrable f P}
  add_mem' := fun ⟨hf, hif⟩ ⟨hg, hig⟩ ↦ ⟨hf.add hg, hif.add hig⟩
  zero_mem' := ⟨measurable_zero, integrable_zero Ω ℝ P⟩
  smul_mem' := fun c _ ⟨hf, hif⟩ ↦ ⟨hf.const_mul c, hif.smul c⟩

/-- Membership in `Papers.arxiv_2611_23640.integrableRiskSpace`. -/
@[simp] lemma mem_integrableRiskSpace_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℝ) : f ∈ integrableRiskSpace P ↔ Measurable f ∧ Integrable f P := by rfl

/-- On a finite measure space, `Papers.arxiv_2611_23640.integrableRiskSpace P` is a risk space. -/
theorem isRiskSpace_integrableRiskSpace {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] : IsRiskSpace (integrableRiskSpace P) :=
  ⟨fun _ hf ↦ hf.1, measurable_const, integrable_const 1⟩

end NonatomicAndRiskSpace

section RiskAxioms

section PointwiseAxioms

variable {Ω : Type*}

/-- **Axiom `(A2)` (translation equivariance)** on `Z`: `R (f + c) = R f + c`. -/
@[expose]
def IsTransEquivOn (Z : Submodule ℝ (Ω → ℝ)) (R : (Ω → ℝ) → ℝ) : Prop :=
  ∀ f ∈ Z, ∀ c : ℝ, R (fun ω ↦ f ω + c) = R f + c

/-- Definitional equality for `Papers.arxiv_2611_23640.IsTransEquivOn`. -/
lemma isTransEquivOn_def (Z : Submodule ℝ (Ω → ℝ)) (R : (Ω → ℝ) → ℝ) :
    IsTransEquivOn Z R = (∀ f ∈ Z, ∀ c : ℝ, R (fun ω ↦ f ω + c) = R f + c) := by rfl

/-- Equivalence characterization of `Papers.arxiv_2611_23640.IsTransEquivOn`. -/
@[simp, grind =]
lemma isTransEquivOn_iff {Z : Submodule ℝ (Ω → ℝ)} {R : (Ω → ℝ) → ℝ} :
    IsTransEquivOn Z R ↔ ∀ f ∈ Z, ∀ c : ℝ, R (fun ω ↦ f ω + c) = R f + c := by rfl

/-- Translation equivariance applied to `f ∈ Z` and `c : ℝ`. -/
lemma IsTransEquivOn.map_add_const {Z : Submodule ℝ (Ω → ℝ)} {R : (Ω → ℝ) → ℝ}
    (h : IsTransEquivOn Z R) {f : Ω → ℝ} (hf : f ∈ Z) (c : ℝ) :
    R (fun ω ↦ f ω + c) = R f + c := h f hf c

/-- Under `(A2)`, `R (fun _ ↦ c) = R 0 + c` for every constant `c : ℝ`. -/
theorem IsTransEquivOn.map_const {Z : Submodule ℝ (Ω → ℝ)} {R : (Ω → ℝ) → ℝ}
    (h : IsTransEquivOn Z R) (c : ℝ) : R (fun _ ↦ c) = R 0 + c := by
  simpa using h 0 Z.zero_mem c

/-- **Axiom `(A3)` (positive homogeneity)** on `Z`: `0 ≤ c → R (c • f) = c * R f`. -/
@[expose]
def IsPosHomOn (Z : Submodule ℝ (Ω → ℝ)) (R : (Ω → ℝ) → ℝ) : Prop :=
  ∀ f ∈ Z, ∀ c : ℝ, 0 ≤ c → R (c • f) = c * R f

/-- Definitional equality for `Papers.arxiv_2611_23640.IsPosHomOn`. -/
lemma isPosHomOn_def (Z : Submodule ℝ (Ω → ℝ)) (R : (Ω → ℝ) → ℝ) :
    IsPosHomOn Z R = (∀ f ∈ Z, ∀ c : ℝ, 0 ≤ c → R (c • f) = c * R f) := by rfl

/-- Equivalence characterization of `Papers.arxiv_2611_23640.IsPosHomOn`. -/
@[simp, grind =] lemma isPosHomOn_iff {Z : Submodule ℝ (Ω → ℝ)} {R : (Ω → ℝ) → ℝ} :
    IsPosHomOn Z R ↔ ∀ f ∈ Z, ∀ c : ℝ, 0 ≤ c → R (c • f) = c * R f := by rfl

/-- Positive homogeneity applied to `f ∈ Z` and `0 ≤ c`. -/
lemma IsPosHomOn.map_smul_of_nonneg {Z : Submodule ℝ (Ω → ℝ)} {R : (Ω → ℝ) → ℝ}
    (h : IsPosHomOn Z R) {f : Ω → ℝ} (hf : f ∈ Z) {c : ℝ} (hc : 0 ≤ c) :
    R (c • f) = c * R f := h f hf c hc

/-- Axiom `(A3)` implies `R 0 = 0`. -/
theorem IsPosHomOn.map_zero {Z : Submodule ℝ (Ω → ℝ)} {R : (Ω → ℝ) → ℝ}
    (h : IsPosHomOn Z R) : R 0 = 0 := by
  simpa using h 0 Z.zero_mem 0 le_rfl

/-- **Axiom `(A4)` (convexity)** on `Z`: for `τ ∈ [0, 1]`,
`R (τ • f + (1 - τ) • g) ≤ τ * R f + (1 - τ) * R g`. -/
@[expose]
def IsConvexOn (Z : Submodule ℝ (Ω → ℝ)) (R : (Ω → ℝ) → ℝ) : Prop :=
  ∀ f ∈ Z, ∀ g ∈ Z, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
    R (τ • f + (1 - τ) • g) ≤ τ * R f + (1 - τ) * R g

/-- Definitional equality for `Papers.arxiv_2611_23640.IsConvexOn`. -/
lemma isConvexOn_def (Z : Submodule ℝ (Ω → ℝ)) (R : (Ω → ℝ) → ℝ) :
    IsConvexOn Z R = (∀ f ∈ Z, ∀ g ∈ Z, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      R (τ • f + (1 - τ) • g) ≤ τ * R f + (1 - τ) * R g) := by rfl

/-- Equivalence characterization of `Papers.arxiv_2611_23640.IsConvexOn`. -/
@[simp, grind =] lemma isConvexOn_iff {Z : Submodule ℝ (Ω → ℝ)} {R : (Ω → ℝ) → ℝ} :
    IsConvexOn Z R ↔ ∀ f ∈ Z, ∀ g ∈ Z, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      R (τ • f + (1 - τ) • g) ≤ τ * R f + (1 - τ) * R g := by rfl

/-- Under positive homogeneity `(A3)`, convexity `(A4)` is equivalent to subadditivity on `Z`. -/
theorem isConvexOn_iff_subadditive_of_posHom
    {Z : Submodule ℝ (Ω → ℝ)} {R : (Ω → ℝ) → ℝ} (hpos : IsPosHomOn Z R) :
    IsConvexOn Z R ↔ ∀ f ∈ Z, ∀ g ∈ Z, R (f + g) ≤ R f + R g := by
  refine ⟨fun hconv f hf g hg ↦ ?_, fun hsub f hf g hg τ hτ ↦ ?_⟩
  · have h := hconv f hf g hg (1 / 2) ⟨by norm_num, by norm_num⟩
    have hsum : (1 / 2 : ℝ) • f + (1 - 1 / 2 : ℝ) • g = (1 / 2 : ℝ) • (f + g) := by
      ext ω; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [hsum, hpos (f + g) (Z.add_mem hf hg) (1 / 2) (by norm_num), h12] at h
    linarith
  · exact (hsub _ (Z.smul_mem τ hf) _ (Z.smul_mem (1 - τ) hg)).trans_eq
      (by rw [hpos f hf τ hτ.1, hpos g hg (1 - τ) (sub_nonneg.mpr hτ.2)])

end PointwiseAxioms

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Axiom `(A1)` (monotonicity)** on `Z` under `P`: if `g ≤ᵐ[P] f`, then `R g ≤ R f`. -/
@[expose]
def IsMonotoneOn (P : Measure Ω) (Z : Submodule ℝ (Ω → ℝ))
    (R : (Ω → ℝ) → ℝ) : Prop :=
  ∀ f ∈ Z, ∀ g ∈ Z, g ≤ᵐ[P] f → R g ≤ R f

/-- Definitional equality for `Papers.arxiv_2611_23640.IsMonotoneOn`. -/
lemma isMonotoneOn_def (P : Measure Ω) (Z : Submodule ℝ (Ω → ℝ))
    (R : (Ω → ℝ) → ℝ) :
    IsMonotoneOn P Z R = (∀ f ∈ Z, ∀ g ∈ Z, g ≤ᵐ[P] f → R g ≤ R f) := by rfl

/-- Equivalence characterization of `Papers.arxiv_2611_23640.IsMonotoneOn`. -/
@[simp, grind =] lemma isMonotoneOn_iff {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    {R : (Ω → ℝ) → ℝ} :
    IsMonotoneOn P Z R ↔ ∀ f ∈ Z, ∀ g ∈ Z, g ≤ᵐ[P] f → R g ≤ R f := by rfl

/-- Monotonicity under `g ≤ᵐ[P] f`. -/
lemma IsMonotoneOn.mono_ae {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    {R : (Ω → ℝ) → ℝ} (h : IsMonotoneOn P Z R) {f g : Ω → ℝ}
    (hf : f ∈ Z) (hg : g ∈ Z) (hle : g ≤ᵐ[P] f) :
    R g ≤ R f := h f hf g hg hle

/-- Axiom `(A1)` implies `P`-almost-everywhere invariance on `Z`. -/
theorem IsMonotoneOn.ae_eq {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    {R : (Ω → ℝ) → ℝ} (h : IsMonotoneOn P Z R) {f g : Ω → ℝ}
    (hf : f ∈ Z) (hg : g ∈ Z) (heq : f =ᵐ[P] g) :
    R f = R g :=
  le_antisymm (h g hg f hf heq.le) (h f hf g hg heq.symm.le)

/-- A functional `R` on `Z` is a **risk measure** under `P` if it satisfies `(A1)` and `(A2)`. -/
@[expose]
def IsRiskMeasureOn (P : Measure Ω) (Z : Submodule ℝ (Ω → ℝ))
    (R : (Ω → ℝ) → ℝ) : Prop :=
  IsMonotoneOn P Z R ∧ IsTransEquivOn Z R

/-- Definitional equality for `Papers.arxiv_2611_23640.IsRiskMeasureOn`. -/
lemma isRiskMeasureOn_def (P : Measure Ω) (Z : Submodule ℝ (Ω → ℝ))
    (R : (Ω → ℝ) → ℝ) :
    IsRiskMeasureOn P Z R = (IsMonotoneOn P Z R ∧ IsTransEquivOn Z R) := by rfl

/-- Equivalence characterization of `Papers.arxiv_2611_23640.IsRiskMeasureOn`. -/
@[simp, grind =] lemma isRiskMeasureOn_iff {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    {R : (Ω → ℝ) → ℝ} :
    IsRiskMeasureOn P Z R ↔ IsMonotoneOn P Z R ∧ IsTransEquivOn Z R := by rfl

/-- Monotonicity `(A1)` of a risk measure. -/
lemma IsRiskMeasureOn.isMonotoneOn {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    {R : (Ω → ℝ) → ℝ} (h : IsRiskMeasureOn P Z R) : IsMonotoneOn P Z R := h.1

/-- Translation equivariance `(A2)` of a risk measure. -/
lemma IsRiskMeasureOn.isTransEquivOn {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    {R : (Ω → ℝ) → ℝ} (h : IsRiskMeasureOn P Z R) : IsTransEquivOn Z R := h.2

/-- A risk measure respects `P`-almost-everywhere equality on `Z`. -/
theorem IsRiskMeasureOn.congr_ae {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    {R : (Ω → ℝ) → ℝ} (h : IsRiskMeasureOn P Z R) {f g : Ω → ℝ}
    (hf : f ∈ Z) (hg : g ∈ Z) (heq : f =ᵐ[P] g) :
    R f = R g := h.isMonotoneOn.ae_eq hf hg heq

/-- A risk measure maps constant `c` to `R 0 + c`. -/
theorem IsRiskMeasureOn.map_const {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    {R : (Ω → ℝ) → ℝ} (h : IsRiskMeasureOn P Z R) (c : ℝ) :
    R (fun _ ↦ c) = R 0 + c :=
  h.isTransEquivOn.map_const c

/-- A positively homogeneous risk measure maps constant `c` to `c`. -/
theorem IsRiskMeasureOn.map_const_of_posHom {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    {R : (Ω → ℝ) → ℝ} (h : IsRiskMeasureOn P Z R) (hpos : IsPosHomOn Z R) (c : ℝ) :
    R (fun _ ↦ c) = c := by
  rw [h.map_const c, hpos.map_zero, zero_add]

/-- A functional `R` on `Z` is a **coherent risk measure** under `P` if it satisfies
`(A1)`–`(A4)`. -/
@[expose]
def IsCoherentRiskOn (P : Measure Ω) (Z : Submodule ℝ (Ω → ℝ))
    (R : (Ω → ℝ) → ℝ) : Prop :=
  IsRiskMeasureOn P Z R ∧ IsPosHomOn Z R ∧ IsConvexOn Z R

/-- Definitional equality for `Papers.arxiv_2611_23640.IsCoherentRiskOn`. -/
lemma isCoherentRiskOn_def (P : Measure Ω) (Z : Submodule ℝ (Ω → ℝ))
    (R : (Ω → ℝ) → ℝ) :
    IsCoherentRiskOn P Z R = (IsRiskMeasureOn P Z R ∧ IsPosHomOn Z R ∧ IsConvexOn Z R) := by rfl

/-- Equivalence characterization of `Papers.arxiv_2611_23640.IsCoherentRiskOn`. -/
@[simp, grind =] lemma isCoherentRiskOn_iff {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    {R : (Ω → ℝ) → ℝ} :
    IsCoherentRiskOn P Z R ↔ IsRiskMeasureOn P Z R ∧ IsPosHomOn Z R ∧ IsConvexOn Z R := by rfl

/-- Every coherent risk measure is a risk measure. -/
lemma IsCoherentRiskOn.isRiskMeasureOn {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    {R : (Ω → ℝ) → ℝ} (h : IsCoherentRiskOn P Z R) : IsRiskMeasureOn P Z R := h.1

/-- Monotonicity `(A1)` of a coherent risk measure. -/
lemma IsCoherentRiskOn.isMonotoneOn {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    {R : (Ω → ℝ) → ℝ} (h : IsCoherentRiskOn P Z R) : IsMonotoneOn P Z R := h.1.1

/-- Translation equivariance `(A2)` of a coherent risk measure. -/
lemma IsCoherentRiskOn.isTransEquivOn {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    {R : (Ω → ℝ) → ℝ} (h : IsCoherentRiskOn P Z R) : IsTransEquivOn Z R := h.1.2

/-- Positive homogeneity `(A3)` of a coherent risk measure. -/
lemma IsCoherentRiskOn.isPosHomOn {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    {R : (Ω → ℝ) → ℝ} (h : IsCoherentRiskOn P Z R) : IsPosHomOn Z R := h.2.1

/-- Convexity `(A4)` of a coherent risk measure. -/
lemma IsCoherentRiskOn.isConvexOn {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    {R : (Ω → ℝ) → ℝ} (h : IsCoherentRiskOn P Z R) : IsConvexOn Z R := h.2.2

/-- Every coherent risk measure vanishes at `0`. -/
theorem IsCoherentRiskOn.map_zero {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    {R : (Ω → ℝ) → ℝ} (h : IsCoherentRiskOn P Z R) : R 0 = 0 := h.isPosHomOn.map_zero

/-- Every coherent risk measure maps constant `c` to `c`. -/
theorem IsCoherentRiskOn.map_const {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    {R : (Ω → ℝ) → ℝ} (h : IsCoherentRiskOn P Z R) (c : ℝ) :
    R (fun _ ↦ c) = c :=
  h.isRiskMeasureOn.map_const_of_posHom h.isPosHomOn c

/-- Every coherent risk measure is subadditive on `Z`. -/
theorem IsCoherentRiskOn.subadditive {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    {R : (Ω → ℝ) → ℝ} (h : IsCoherentRiskOn P Z R) {f g : Ω → ℝ}
    (hf : f ∈ Z) (hg : g ∈ Z) :
    R (f + g) ≤ R f + R g :=
  (isConvexOn_iff_subadditive_of_posHom h.isPosHomOn).mp h.isConvexOn f hf g hg

end RiskAxioms

section RiskBridges

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Restricting `IsRiskMeasureOn P Z R` to the subtype `Z` (with pointwise order) yields a
`ProbabilityTheory.IsMonetaryRiskMeasure` relative to the constant unit `1 ∈ Z`. -/
theorem IsRiskMeasureOn.isMonetaryRiskMeasure {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    (hZ : IsRiskSpace Z) {R : (Ω → ℝ) → ℝ} (hR : IsRiskMeasureOn P Z R) :
    IsMonetaryRiskMeasure (⟨fun _ ↦ 1, hZ.one_mem⟩ : Z) (fun f ↦ R f) := by
  refine isMonetaryRiskMeasure_iff.mpr
    ⟨fun f g hfg ↦ hR.isMonotoneOn g.1 g.2 f.1 f.2 (ae_of_all P hfg), fun f c ↦ ?_⟩
  have heq : (↑(f + c • (⟨fun _ ↦ 1, hZ.one_mem⟩ : Z)) : Ω → ℝ) =
      fun ω ↦ (f : Ω → ℝ) ω + c := by
    ext ω; simp
  simpa only [heq] using hR.isTransEquivOn f.1 f.2 c

/-- Restricting `IsCoherentRiskOn P Z R` to the subtype `Z` yields a
`ProbabilityTheory.IsCoherentRiskMeasure` relative to the constant unit `1 ∈ Z`. -/
theorem IsCoherentRiskOn.isCoherentRiskMeasure {P : Measure Ω} {Z : Submodule ℝ (Ω → ℝ)}
    (hZ : IsRiskSpace Z) {R : (Ω → ℝ) → ℝ} (hR : IsCoherentRiskOn P Z R) :
    IsCoherentRiskMeasure (⟨fun _ ↦ 1, hZ.one_mem⟩ : Z) (fun f ↦ R f) :=
  isCoherentRiskMeasure_iff.mpr
    ⟨hR.isRiskMeasureOn.isMonetaryRiskMeasure hZ,
      fun c hc f ↦ hR.isPosHomOn f.1 f.2 c hc,
      fun f g ↦ hR.subadditive f.2 g.2⟩

/-- Restricting `IsRiskMeasureOn P Z R` to `Ω →ᵇ ℝ` yields a
`ProbabilityTheory.IsMonetaryRiskMeasure` whenever `Z` contains all bounded continuous functions. -/
theorem IsRiskMeasureOn.isMonetaryRiskMeasure_bcf [TopologicalSpace Ω] {P : Measure Ω}
    {Z : Submodule ℝ (Ω → ℝ)} (hsub : ∀ f : Ω →ᵇ ℝ, (f : Ω → ℝ) ∈ Z)
    {R : (Ω → ℝ) → ℝ} (hR : IsRiskMeasureOn P Z R) :
    IsMonetaryRiskMeasure
      (BoundedContinuousFunction.const Ω (1 : ℝ)) (fun f : Ω →ᵇ ℝ ↦ R f) := by
  refine isMonetaryRiskMeasure_iff.mpr
    ⟨fun f g hfg ↦ hR.isMonotoneOn g (hsub g) f (hsub f) (ae_of_all P hfg), fun f c ↦ ?_⟩
  have heq : (↑(f + c • BoundedContinuousFunction.const Ω (1 : ℝ)) : Ω → ℝ) =
      fun ω ↦ (f : Ω → ℝ) ω + c := by
    ext ω; simp
  simpa only [heq] using hR.isTransEquivOn f (hsub f) c

/-- Restricting `IsCoherentRiskOn P Z R` to `Ω →ᵇ ℝ` yields a
`ProbabilityTheory.IsCoherentRiskMeasure` whenever `Z` contains all bounded continuous functions. -/
theorem IsCoherentRiskOn.isCoherentRiskMeasure_bcf [TopologicalSpace Ω] {P : Measure Ω}
    {Z : Submodule ℝ (Ω → ℝ)} (hsub : ∀ f : Ω →ᵇ ℝ, (f : Ω → ℝ) ∈ Z)
    {R : (Ω → ℝ) → ℝ} (hR : IsCoherentRiskOn P Z R) :
    IsCoherentRiskMeasure
      (BoundedContinuousFunction.const Ω (1 : ℝ)) (fun f : Ω →ᵇ ℝ ↦ R f) :=
  isCoherentRiskMeasure_iff.mpr
    ⟨hR.isRiskMeasureOn.isMonetaryRiskMeasure_bcf hsub,
      fun c hc f ↦ hR.isPosHomOn f (hsub f) c hc,
      fun f g ↦ hR.subadditive (hsub f) (hsub g)⟩

/-- Restricting `IsRiskMeasureOn P (integrableRiskSpace P) R` to `Lp ℝ 1 P` yields a
`ProbabilityTheory.IsMonetaryRiskMeasure` relative to `Lp.const 1 P (1 : ℝ)`. -/
theorem IsRiskMeasureOn.isMonetaryRiskMeasure_lp {P : Measure Ω} [IsFiniteMeasure P]
    {R : (Ω → ℝ) → ℝ} (hR : IsRiskMeasureOn P (integrableRiskSpace P) R) :
    IsMonetaryRiskMeasure (Lp.const 1 P (1 : ℝ)) (fun f : Lp ℝ 1 P ↦ R f) := by
  have hmem : ∀ f : Lp ℝ 1 P, (f : Ω → ℝ) ∈ integrableRiskSpace P := fun f ↦
    ⟨(Lp.stronglyMeasurable f).measurable, L1.integrable_coeFn f⟩
  refine isMonetaryRiskMeasure_iff.mpr
    ⟨fun f g hfg ↦ hR.isMonotoneOn g (hmem g) f (hmem f) ((Lp.coeFn_le f g).mpr hfg),
      fun f c ↦ ?_⟩
  have hae : ((f + c • Lp.const 1 P (1 : ℝ) : Lp ℝ 1 P) : Ω → ℝ) =ᵐ[P]
      fun ω ↦ f ω + c := by
    filter_upwards [Lp.coeFn_add f (c • Lp.const 1 P (1 : ℝ)),
      Lp.coeFn_smul c (Lp.const 1 P (1 : ℝ)),
      Lp.coeFn_const 1 P (1 : ℝ)] with ω hadd hsmul hconst
    simp only [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hconst, Function.const_apply,
      smul_eq_mul, mul_one]
  have hadd_mem : (fun ω ↦ (f : Ω → ℝ) ω + c) ∈ integrableRiskSpace P :=
    (isRiskSpace_integrableRiskSpace P).add_const_mem (hmem f) c
  rw [hR.congr_ae (hmem _) hadd_mem hae, hR.isTransEquivOn f (hmem f) c]

/-- Restricting `IsCoherentRiskOn P (integrableRiskSpace P) R` to `Lp ℝ 1 P` yields a
`ProbabilityTheory.IsCoherentRiskMeasure` relative to `Lp.const 1 P (1 : ℝ)`. -/
theorem IsCoherentRiskOn.isCoherentRiskMeasure_lp {P : Measure Ω} [IsFiniteMeasure P]
    {R : (Ω → ℝ) → ℝ} (hR : IsCoherentRiskOn P (integrableRiskSpace P) R) :
    IsCoherentRiskMeasure (Lp.const 1 P (1 : ℝ)) (fun f : Lp ℝ 1 P ↦ R f) := by
  have hmem : ∀ f : Lp ℝ 1 P, (f : Ω → ℝ) ∈ integrableRiskSpace P := fun f ↦
    ⟨(Lp.stronglyMeasurable f).measurable, L1.integrable_coeFn f⟩
  refine isCoherentRiskMeasure_iff.mpr
    ⟨hR.isRiskMeasureOn.isMonetaryRiskMeasure_lp, fun c hc f ↦ ?_, fun f g ↦ ?_⟩
  · rw [hR.isRiskMeasureOn.congr_ae (hmem _) ((integrableRiskSpace P).smul_mem c (hmem f))
        (Lp.coeFn_smul c f),
      hR.isPosHomOn f (hmem f) c hc]
  · rw [hR.isRiskMeasureOn.congr_ae (hmem _)
        ((integrableRiskSpace P).add_mem (hmem f) (hmem g)) (Lp.coeFn_add f g)]
    exact hR.subadditive (hmem f) (hmem g)

end RiskBridges

/-! ### Value-at-Risk (Eq. 2.1) -/

section ValueAtRisk

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Value-at-Risk** `rvValueAtRisk P (1 - α) Z` equals
`sInf {z : ℝ | 1 - α ≤ cdf (P.map Z) z}` (Eq. 2.1). -/
theorem rvValueAtRisk_eq_sInf_cdf (P : Measure Ω) (α : ℝ) (Z : Ω → ℝ) :
    rvValueAtRisk P (1 - α) Z = sInf {z : ℝ | 1 - α ≤ cdf (P.map Z) z} := by
  rw [rvValueAtRisk_apply, valueAtRisk_apply, Measure.quantile_def]

/-- **Value-at-Risk** `rvValueAtRisk P (1 - α) Z` equals the left quantile
`(P.map Z).quantile (1 - α)` (Eq. 2.1). -/
theorem rvValueAtRisk_eq_quantile (P : Measure Ω) (α : ℝ) (Z : Ω → ℝ) :
    rvValueAtRisk P (1 - α) Z = (P.map Z).quantile (1 - α) := by
  rw [rvValueAtRisk_apply, valueAtRisk_apply]

/-- Monotonicity of pushforward CDFs under `g ≤ᵐ[P] f`. -/
lemma cdf_map_le_of_ae_le {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hle : g ≤ᵐ[P] f) (z : ℝ) :
    cdf (P.map f) z ≤ cdf (P.map g) z := by
  rw [Measure.cdf_map P f hf.aemeasurable, Measure.cdf_map P g hg.aemeasurable,
    Measure.real, Measure.real]
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  filter_upwards [hle] with ω hω hfz
  exact hω.trans hfz

/-- Value-at-Risk at level `α ∈ (0, 1)` satisfies monotonicity `(A1)` on all measurable
functions. -/
theorem isMonotoneOn_rvValueAtRisk (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsMonotoneOn P (measurableRiskSpace Ω) (rvValueAtRisk P (1 - α)) := by
  intro f hf g hg hle
  rw [rvValueAtRisk_eq_quantile, rvValueAtRisk_eq_quantile]
  exact (Measure.cdf_le_iff_quantile_le (P.map g) (P.map f)).mp
    (cdf_map_le_of_ae_le hf hg hle) (1 - α) (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1)

/-- Pushforward of `P` under `f + c` equals the pushforward of `P.map f` under `(· + c)`. -/
lemma map_add_const_eq (P : Measure Ω) {f : Ω → ℝ} (hf : Measurable f) (c : ℝ) :
    P.map (fun ω ↦ f ω + c) = (P.map f).map (· + c) := by
  have hcomp : (fun ω ↦ f ω + c) = (· + c) ∘ f := rfl
  have hm : Measurable (fun x : ℝ ↦ x + c) := by fun_prop
  rw [hcomp, Measure.map_map hm hf]

/-- Pushforward of `P` under `c • f` equals the pushforward of `P.map f` under `(c * ·)`. -/
lemma map_const_smul_eq (P : Measure Ω) {f : Ω → ℝ} (hf : Measurable f) (c : ℝ) :
    P.map (c • f) = (P.map f).map (c * ·) := by
  have hcomp : c • f = (c * ·) ∘ f := by ext ω; simp
  rw [hcomp, Measure.map_map (continuous_const_mul c).measurable hf]

/-- Value-at-Risk at level `α ∈ (0, 1)` satisfies translation equivariance `(A2)` on all
measurable functions. -/
theorem isTransEquivOn_rvValueAtRisk (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsTransEquivOn (measurableRiskSpace Ω) (rvValueAtRisk P (1 - α)) := by
  intro f hf c
  rw [rvValueAtRisk_eq_quantile, rvValueAtRisk_eq_quantile, map_add_const_eq P hf c,
    Measure.quantile_map_of_monotone (fun _ _ h ↦ add_le_add_left h c)
      (continuous_id.add continuous_const) (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1)]

/-- Value-at-Risk at level `α ∈ (0, 1)` satisfies positive homogeneity `(A3)` on all measurable
functions. -/
theorem isPosHomOn_rvValueAtRisk (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsPosHomOn (measurableRiskSpace Ω) (rvValueAtRisk P (1 - α)) := by
  intro f hf c hc
  rw [rvValueAtRisk_eq_quantile, rvValueAtRisk_eq_quantile, map_const_smul_eq P hf c,
    Measure.quantile_map_const_mul hc (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1)]

/-- Value-at-Risk at level `α ∈ (0, 1)` is a risk measure (satisfies `(A1)` and `(A2)`) on all
measurable functions. -/
theorem isRiskMeasureOn_rvValueAtRisk (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsRiskMeasureOn P (measurableRiskSpace Ω) (rvValueAtRisk P (1 - α)) :=
  ⟨isMonotoneOn_rvValueAtRisk P hα, isTransEquivOn_rvValueAtRisk P hα⟩

/-- Value-at-Risk fails the convexity axiom `(A4)` on a uniform 3-point probability space at
`α = 1 / 2`. -/
theorem not_isConvexOn_rvValueAtRisk_uniformOn_fin3 :
    ¬ IsConvexOn (measurableRiskSpace (Fin 3))
      (rvValueAtRisk (uniformOn (Set.univ : Set (Fin 3))) (1 - (1 / 2 : ℝ))) := by
  intro hconv
  let P := uniformOn (Set.univ : Set (Fin 3))
  let f : Fin 3 → ℝ := Set.indicator {0} 1
  let g : Fin 3 → ℝ := Set.indicator {1} 1
  have hf : f ∈ measurableRiskSpace (Fin 3) := measurable_of_finite f
  have hg : g ∈ measurableRiskSpace (Fin 3) := measurable_of_finite g
  have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  have h_ineq := hconv f hf g hg (1 / 2) ⟨by norm_num, by norm_num⟩
  have hsum : (1 / 2 : ℝ) • f + (1 - 1 / 2 : ℝ) • g = (1 / 2 : ℝ) • (f + g) := by
    ext i; simp; ring
  have hhom := isPosHomOn_rvValueAtRisk P (α := 1 / 2) ⟨by norm_num, by norm_num⟩
    (f + g) ((measurableRiskSpace (Fin 3)).add_mem hf hg) (1 / 2) (by norm_num)
  rw [hsum, hhom, h12] at h_ineq
  have hgt := rvValueAtRisk_add_gt_uniformOn_fin3
  dsimp only at hgt
  linarith

/-- Value-at-Risk at `α = 1 / 2` on `Fin 3` with `uniformOn Set.univ` is not coherent. -/
theorem not_isCoherentRiskOn_rvValueAtRisk_uniformOn_fin3 :
    ¬ IsCoherentRiskOn (uniformOn (Set.univ : Set (Fin 3))) (measurableRiskSpace (Fin 3))
      (rvValueAtRisk (uniformOn (Set.univ : Set (Fin 3))) (1 - (1 / 2 : ℝ))) :=
  fun h ↦ not_isConvexOn_rvValueAtRisk_uniformOn_fin3 h.isConvexOn

end ValueAtRisk

/-! ### Average Value-at-Risk (Eq. 2.2) -/

section AverageValueAtRisk

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_max_sub_const {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → ℝ}
    (hZ : Integrable Z P) (τ : ℝ) : Integrable (fun ω ↦ max (Z ω - τ) 0) P :=
  (hZ.sub (integrable_const τ)).sup (integrable_zero Ω ℝ P)

/-- **Rockafellar–Uryasev variational attainment for Average Value-at-Risk** when `α ∈ (0, 1)`
and `Z ∈ L¹(P)`. -/
theorem isLeast_range_rvExpectedShortfall {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {Z : Ω → ℝ} (hZ : Integrable Z P) :
    IsLeast (Set.range fun τ : ℝ ↦ τ + α⁻¹ * ∫ ω, max (Z ω - τ) 0 ∂P)
      (rvExpectedShortfall P (1 - α) Z) := by
  have hid : Integrable id (P.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mpr hZ
  have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hleast := isLeast_range_rockafellarUryasevObj hid h1α
  have hrange : Set.range (rockafellarUryasevObj (P.map Z) (1 - α)) =
      Set.range fun τ : ℝ ↦ τ + α⁻¹ * ∫ ω, max (Z ω - τ) 0 ∂P := by
    ext y
    simp only [Set.mem_range, rockafellarUryasevObj_apply, sub_sub_cancel]
    constructor <;> rintro ⟨τ, rfl⟩ <;> refine ⟨τ, ?_⟩
    · rw [integral_map hZ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    · rw [integral_map hZ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  rwa [hrange, ← rvExpectedShortfall_apply] at hleast

/-- **First identity of Eq. (2.2)**: for `α ∈ (0, 1]` and `Z ∈ L¹(P)`,
`rvExpectedShortfall P (1 - α) Z = sInf {τ + α⁻¹ * ∫ [Z - τ]_+ dP | τ ∈ ℝ}`. -/
theorem rvExpectedShortfall_eq_sInf {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {Z : Ω → ℝ} (hZ : Integrable Z P) :
    rvExpectedShortfall P (1 - α) Z =
      sInf (Set.range fun τ : ℝ ↦ τ + α⁻¹ * ∫ ω, max (Z ω - τ) 0 ∂P) := by
  rcases eq_or_lt_of_le hα.2 with rfl | hα_lt
  · have hid : ∫ x : ℝ, x ∂(P.map Z) = ∫ ω, Z ω ∂P :=
      integral_map hZ.aemeasurable continuous_id.aestronglyMeasurable
    rw [sub_self, rvExpectedShortfall_apply, expectedShortfall_zero, hid]
    simp only [inv_one, one_mul]
    set S : Set ℝ := Set.range fun τ : ℝ ↦ τ + ∫ ω, max (Z ω - τ) 0 ∂P
    have hle : ∀ y ∈ S, ∫ ω, Z ω ∂P ≤ y := by
      rintro _ ⟨τ, rfl⟩
      have hint : ∫ ω, (Z ω - τ) ∂P ≤ ∫ ω, max (Z ω - τ) 0 ∂P :=
        integral_mono (hZ.sub (integrable_const τ)) (integrable_max_sub_const hZ τ)
          fun ω ↦ le_max_left _ _
      rw [integral_sub hZ (integrable_const τ), integral_const, probReal_univ, one_smul] at hint
      linarith
    refine le_antisymm (le_csInf ⟨_, 0, rfl⟩ hle) ?_
    have hseq : Tendsto (fun n : ℕ ↦ (-(n : ℝ)) + ∫ ω, max (Z ω - (-(n : ℝ))) 0 ∂P)
        atTop (𝓝 (∫ ω, Z ω ∂P)) := by
      have heq : (fun n : ℕ ↦ (-(n : ℝ)) + ∫ ω, max (Z ω - (-(n : ℝ))) 0 ∂P) =
          fun n : ℕ ↦ ∫ ω, max (Z ω) (-(n : ℝ)) ∂P := by
        ext n
        have hint_add : ∫ ω, (-(n : ℝ) + max (Z ω - (-(n : ℝ))) 0) ∂P =
            -(n : ℝ) + ∫ ω, max (Z ω - (-(n : ℝ))) 0 ∂P := by
          rw [integral_add (integrable_const _) (integrable_max_sub_const hZ _),
            integral_const, probReal_univ, smul_eq_mul, one_mul]
        rw [← hint_add]
        refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
        dsimp only
        rw [add_max, add_zero]
        congr 1
        ring
      rw [heq]
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖Z ω‖)
        (fun n ↦ (hZ.aestronglyMeasurable.sup aestronglyMeasurable_const)) hZ.norm
        (fun n ↦ ae_of_all P fun ω ↦ ?_) (ae_of_all P fun ω ↦ ?_)
      · rw [Real.norm_eq_abs, abs_le]
        constructor
        · by_cases h : -(n : ℝ) ≤ Z ω
          · rw [max_eq_left h, Real.norm_eq_abs]; exact neg_abs_le (Z ω)
          · push Not at h
            rw [max_eq_right h.le]
            have hneg : Z ω < 0 := h.trans_le (neg_nonpos.mpr (Nat.cast_nonneg n))
            rw [Real.norm_eq_abs, abs_of_neg hneg]; linarith
        · exact max_le (Real.norm_eq_abs (Z ω) ▸ le_abs_self (Z ω))
            ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (norm_nonneg _))
      · obtain ⟨N, hN⟩ := exists_nat_gt (-Z ω)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hle_n : -(n : ℝ) ≤ Z ω := by
          have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
          linarith
        exact max_eq_left hle_n
    refine ge_of_tendsto hseq
      (Eventually.of_forall fun n ↦ csInf_le ⟨∫ ω, Z ω ∂P, hle⟩ ⟨-(n : ℝ), rfl⟩)
  · exact (isLeast_range_rvExpectedShortfall ⟨hα.1, hα_lt⟩ hZ).csInf_eq.symm

/-- **Second identity of Eq. (2.2)**: for `α ∈ (0, 1]`, Average Value-at-Risk is the tail average
of Value-at-Risk over `(0, α)`. -/
theorem rvExpectedShortfall_eq_integral_rvValueAtRisk (P : Measure Ω) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (Z : Ω → ℝ) :
    rvExpectedShortfall P (1 - α) Z =
      α⁻¹ * ∫ τ in Set.Ioo (0 : ℝ) α, rvValueAtRisk P (1 - τ) Z := by
  rw [rvExpectedShortfall_apply, expectedShortfall_apply, sub_sub_cancel]
  congr 1
  simp_rw [rvValueAtRisk_apply, valueAtRisk_apply]
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (sub_le_self 1 hα.1.le),
    ← intervalIntegral.integral_of_le hα.1.le]
  simp

/-- Average Value-at-Risk is a coherent risk measure on `L¹(P)` for every `α ∈ (0, 1]`. -/
theorem isCoherentRiskOn_rvExpectedShortfall (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    IsCoherentRiskOn P (integrableRiskSpace P) (rvExpectedShortfall P (1 - α)) := by
  rcases eq_or_lt_of_le hα.2 with rfl | hα_lt
  · have h_eq : ∀ f ∈ integrableRiskSpace P,
        rvExpectedShortfall P (1 - 1) f = ∫ ω, f ω ∂P := by
      intro f hf
      rw [sub_self, rvExpectedShortfall_apply, expectedShortfall_zero]
      exact integral_map hf.1.aemeasurable continuous_id.aestronglyMeasurable
    refine ⟨⟨fun f hf g hg hle ↦ ?_, fun f hf c ↦ ?_⟩,
        fun f hf c _ ↦ ?_, fun f hf g hg τ _ ↦ ?_⟩
    · rw [h_eq f hf, h_eq g hg]; exact integral_mono_ae hg.2 hf.2 hle
    · rw [h_eq f hf, h_eq _ ((isRiskSpace_integrableRiskSpace P).add_const_mem hf c),
        integral_add hf.2 (integrable_const c), integral_const, probReal_univ, smul_eq_mul, one_mul]
    · rw [h_eq f hf, h_eq _ ((integrableRiskSpace P).smul_mem c hf)]
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    · rw [h_eq f hf, h_eq g hg, h_eq _ ((integrableRiskSpace P).add_mem
          ((integrableRiskSpace P).smul_mem τ hf) ((integrableRiskSpace P).smul_mem (1 - τ) hg))]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add (hf.2.const_mul τ) (hg.2.const_mul (1 - τ)),
        integral_const_mul, integral_const_mul]
  · have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα_lt, sub_lt_self 1 hα.1⟩
    refine ⟨⟨fun f hf g hg hle ↦ rvExpectedShortfall_mono_ae h1α hg.2 hf.2 hle,
        fun f hf c ↦ rvExpectedShortfall_add_const h1α hf.2 c⟩,
      fun f hf c hc ↦ rvExpectedShortfall_const_smul_of_nonneg h1α hf.2 hc, ?_⟩
    rw [isConvexOn_iff_subadditive_of_posHom]
    · exact fun f hf g hg ↦ rvExpectedShortfall_add_le h1α hf.2 hg.2
    · exact fun f hf c hc ↦ rvExpectedShortfall_const_smul_of_nonneg h1α hf.2 hc

end AverageValueAtRisk

end Papers.arxiv_2611_23640
