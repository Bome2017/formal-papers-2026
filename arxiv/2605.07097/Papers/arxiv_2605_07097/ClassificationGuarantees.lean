module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasis Kratsios, Gregory Cousins, Haitz
   Sáez de Ocáriz Borde, Bum Jun Kim, Simone Brugiapaglia, "Every Feedforward Neural Network
   Definable in an o-Minimal Structure Has Finite Sample Complexity", arXiv:2605.07097 (v1),
   https://arxiv.org/abs/2605.07097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07097.SymmetrizationBounds

import PaperLib.Probability.EmpiricalProcess.L2VCCovering
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Binary Classification Generalization Bounds, VC Symmetrization, and Sample Complexity

Formalizes the binary classification generalization guarantees of Kratsios, Cousins, Sáez de Ocáriz
Borde, Kim, and Brugiapaglia (`arXiv:2605.07097v1`):

1. **Binary labels, `0-1` loss, agreement, and definable embedding**: represents binary labels in
   `{0, 1} ⊆ ℝ` via the canonical Borel subtype `↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)`, defines the
   `0-1` loss `zeroOneLoss`, agreement `zeroOneAgree`, embedding `embedBinary`, and jointly
   `S`-definable agreement family `classificationAgreeFun` / `agreeSetFamily`, and proves VC
   preservation `hasVCDimLe_agreeSetFamily`.
2. **VC Rademacher tail bound**: combines the logarithm-free Haussler–Dudley VC Rademacher bound
   `HasVCDimLe.absEmpiricalRademacherComplexity_indicatorClass_fin_le_sqrt_div` with McDiarmid's
   bounded-differences inequality `rademacher_mcDiarmid_tail_fin` to establish
   `rademacher_tail_of_hasVCDimLe`.
3. **General definable classification bound and `K = 0` boundary witness**: proves the repaired
   generalization theorem `definable_binary_classification_generalized` with `(max K 1 : ℕ)` in the
   sample-complexity numerator, and constructs the explicit `K = 0` constant-classifier
   counterexample `definable_binary_classification_counterexample_vcDim_zero`.
4. **Definable scalar and `𝔾`-neural network sample complexity**: establishes
   `definable_scalar_classification_sample_complexity` and
   `gnn_binary_classification_sample_complexity` with universal constant `classificationSampleConst`
   and architecture-dependent complexity parameter `K > 0`.

## Main declarations

- **Binary labels & agreement**: `zeroOneLoss`, `zeroOneAgree`, `embedBinary`,
  `classificationAgreeFun`, `isDefinableFun_classificationAgreeFun`, `agreeSetFamily`,
  `hasVCDimLe_agreeSetFamily`.
- **VC Rademacher tail**: `classificationSampleConst`, `rademacher_tail_of_hasVCDimLe`.
- **General definable classification & `K = 0` counterexample**:
  `definable_binary_classification_generalized`,
  `definable_binary_classification_generalized_agree`,
  `definable_binary_classification_generalized_forall`,
  `definable_binary_classification_counterexample_vcDim_zero`.
- **Scalar & `𝔾`-NN sample complexity**: `definable_scalar_classification_sample_complexity`,
  `gnn_binary_classification_sample_complexity`.

## Source correspondence

- `00___arxiv.tex` (`arXiv:2605.07097v1`):
  - `\label{thrm:class___generalized}` (`L1578-1625`):
    `definable_binary_classification_generalized` (repaired with `max K 1`),
    `definable_binary_classification_counterexample_vcDim_zero` (`K = 0` counterexample).
  - `\label{thrm:class}` and `\label{note1}` (`L516-545`):
    `definable_scalar_classification_sample_complexity`,
    `gnn_binary_classification_sample_complexity`.

## Formalization Notes

- In `arXiv:2605.07097v1` (`\label{thrm:class___generalized}`, `L1578-1625`), the sample
  complexity requirement `N ≥ C * (K + log(1/δ)) / ε²` omits the `K ≥ 1` floor when
  `K = \mathrm{VCdim}(\mathcal{F}^\star) = 0`. For any `C > 0`, a constant classifier `f ≡ 1`
  (`K = 0`) on an equiprobable `{0, 1}` label distribution yields `N = 1` failing at `ε = 1 / 4`
  with probability `1` for `δ = max (1/2) (exp(-1 / (32 * C)))`. Formalized in
  `definable_binary_classification_counterexample_vcDim_zero` and repaired using `(max K 1 : ℕ)`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_07097

open MeasureTheory Set Function
open Real (OMinimalStructure)
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 1. Binary Labels, `0-1` Loss, Agreement, and Definable Embedding -/

/-- The `0-1` binary classification loss `I(y₁ ≠ y₂)` taking values in `{0, 1} ⊆ ℝ`. -/
def zeroOneLoss (y₁ y₂ : ℝ) : ℝ := propIndicator (y₁ ≠ y₂)

/-- Definitional expansion of `zeroOneLoss`. -/
lemma zeroOneLoss_def (y₁ y₂ : ℝ) : zeroOneLoss y₁ y₂ = propIndicator (y₁ ≠ y₂) := by rfl

/-- The `0-1` binary classification agreement `I(y₁ = y₂)` taking values in `{0, 1} ⊆ ℝ`. -/
def zeroOneAgree (y₁ y₂ : ℝ) : ℝ := propIndicator (y₁ = y₂)

/-- Definitional expansion of `zeroOneAgree`. -/
lemma zeroOneAgree_def (y₁ y₂ : ℝ) : zeroOneAgree y₁ y₂ = propIndicator (y₁ = y₂) := by rfl

/-- Complement relation `zeroOneLoss y₁ y₂ = 1 - zeroOneAgree y₁ y₂`. -/
theorem zeroOneLoss_eq_one_sub_zeroOneAgree (y₁ y₂ : ℝ) :
    zeroOneLoss y₁ y₂ = 1 - zeroOneAgree y₁ y₂ := by
  rw [zeroOneLoss_def, zeroOneAgree_def]
  by_cases h : y₁ = y₂
  · rw [propIndicator_of_false (not_not.mpr h), propIndicator_of_true h, sub_self]
  · rw [propIndicator_of_true h, propIndicator_of_false h, sub_zero]

/-- Complement relation `zeroOneAgree y₁ y₂ = 1 - zeroOneLoss y₁ y₂`. -/
theorem zeroOneAgree_eq_one_sub_zeroOneLoss (y₁ y₂ : ℝ) :
    zeroOneAgree y₁ y₂ = 1 - zeroOneLoss y₁ y₂ := by
  linarith [zeroOneLoss_eq_one_sub_zeroOneAgree y₁ y₂]

/-- Nonnegativity of `zeroOneLoss`. -/
theorem zeroOneLoss_nonneg (y₁ y₂ : ℝ) : 0 ≤ zeroOneLoss y₁ y₂ :=
  propIndicator_nonneg (y₁ ≠ y₂)

/-- Upper bound `zeroOneLoss y₁ y₂ ≤ 1`. -/
theorem zeroOneLoss_le_one (y₁ y₂ : ℝ) : zeroOneLoss y₁ y₂ ≤ 1 :=
  propIndicator_le_one (y₁ ≠ y₂)

/-- Range inclusion `zeroOneLoss y₁ y₂ ∈ [0, 1]`. -/
theorem zeroOneLoss_mem_Icc (y₁ y₂ : ℝ) : zeroOneLoss y₁ y₂ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨zeroOneLoss_nonneg y₁ y₂, zeroOneLoss_le_one y₁ y₂⟩

/-- Nonnegativity of `zeroOneAgree`. -/
theorem zeroOneAgree_nonneg (y₁ y₂ : ℝ) : 0 ≤ zeroOneAgree y₁ y₂ :=
  propIndicator_nonneg (y₁ = y₂)

/-- Upper bound `zeroOneAgree y₁ y₂ ≤ 1`. -/
theorem zeroOneAgree_le_one (y₁ y₂ : ℝ) : zeroOneAgree y₁ y₂ ≤ 1 :=
  propIndicator_le_one (y₁ = y₂)

/-- Range inclusion `zeroOneAgree y₁ y₂ ∈ [0, 1]`. -/
theorem zeroOneAgree_mem_Icc (y₁ y₂ : ℝ) : zeroOneAgree y₁ y₂ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨zeroOneAgree_nonneg y₁ y₂, zeroOneAgree_le_one y₁ y₂⟩

/-- Self-evaluation of `zeroOneLoss` vanishes. -/
@[simp] theorem zeroOneLoss_self (y : ℝ) : zeroOneLoss y y = 0 := by
  rw [zeroOneLoss_def]; exact propIndicator_of_false (not_not.mpr rfl)

/-- Self-evaluation of `zeroOneAgree` equals `1`. -/
@[simp] theorem zeroOneAgree_self (y : ℝ) : zeroOneAgree y y = 1 := by
  rw [zeroOneAgree_def]; exact propIndicator_of_true rfl

/-- Characterization of `zeroOneLoss y₁ y₂ = 1`. -/
@[simp] theorem zeroOneLoss_eq_one_iff {y₁ y₂ : ℝ} : zeroOneLoss y₁ y₂ = 1 ↔ y₁ ≠ y₂ := by
  rw [zeroOneLoss_def, propIndicator_eq_one_iff]

/-- Characterization of `zeroOneLoss y₁ y₂ = 0`. -/
@[simp] theorem zeroOneLoss_eq_zero_iff {y₁ y₂ : ℝ} : zeroOneLoss y₁ y₂ = 0 ↔ y₁ = y₂ := by
  rw [zeroOneLoss_def, propIndicator_eq_zero_iff, not_ne_iff]

/-- Characterization of `zeroOneAgree y₁ y₂ = 1`. -/
@[simp] theorem zeroOneAgree_eq_one_iff {y₁ y₂ : ℝ} : zeroOneAgree y₁ y₂ = 1 ↔ y₁ = y₂ := by
  rw [zeroOneAgree_def, propIndicator_eq_one_iff]

/-- Characterization of `zeroOneAgree y₁ y₂ = 0`. -/
@[simp] theorem zeroOneAgree_eq_zero_iff {y₁ y₂ : ℝ} : zeroOneAgree y₁ y₂ = 0 ↔ y₁ ≠ y₂ := by
  rw [zeroOneAgree_def, propIndicator_eq_zero_iff]

/-- Canonical embedding of `(Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)` into `Fin (n + 1) → ℝ`
via `Fin.snoc`. -/
def embedBinary {n : ℕ} :
    (Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ) → (Fin (n + 1) → ℝ) :=
  fun p ↦ Fin.snoc p.1 p.2.1

/-- Definitional expansion of `embedBinary`. -/
lemma embedBinary_def {n : ℕ} (p : (Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)) :
    embedBinary p = Fin.snoc p.1 p.2.1 := by rfl

/-- Prefix coordinate recovery `Fin.init (embedBinary p) = p.1`. -/
@[simp] theorem embedBinary_init {n : ℕ} (p : (Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)) :
    Fin.init (embedBinary p) = p.1 := by
  rw [embedBinary_def, Fin.init_snoc]

/-- Label coordinate recovery `embedBinary p (Fin.last n) = p.2.1`. -/
@[simp] theorem embedBinary_last {n : ℕ} (p : (Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)) :
    embedBinary p (Fin.last n) = p.2.1 := by
  rw [embedBinary_def, Fin.snoc_last]

/-- Injectivity of `embedBinary`. -/
theorem embedBinary_injective {n : ℕ} : Function.Injective (embedBinary (n := n)) := by
  intro p₁ p₂ h
  have h1 : p₁.1 = p₂.1 := by simpa using congrArg Fin.init h
  have h2 : p₁.2.1 = p₂.2.1 := by
    simpa using congrArg (fun v : Fin (n + 1) → ℝ ↦ v (Fin.last n)) h
  exact Prod.ext h1 (Subtype.ext h2)

/-- Continuity of `embedBinary`. -/
theorem continuous_embedBinary {n : ℕ} : Continuous (embedBinary (n := n)) := by
  refine continuous_pi fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp_rw [embedBinary_def, Fin.snoc_last]
    exact continuous_subtype_val.comp continuous_snd
  · simp_rw [embedBinary_def, Fin.snoc_castSucc]
    exact (continuous_apply j).comp continuous_fst

/-- Borel measurability of `embedBinary`. -/
theorem measurable_embedBinary {n : ℕ} : Measurable (embedBinary (n := n)) := by
  refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp_rw [embedBinary_def, Fin.snoc_last]
    exact measurable_subtype_coe.comp measurable_snd
  · simp_rw [embedBinary_def, Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

/-- Joint agreement indicator `((x, y), θ) ↦ I(I_{(0, ∞)}(f(x, θ)) = y)` flattened onto
`Fin ((n + 1) + m) → ℝ`. -/
def classificationAgreeFun {n m : ℕ} (f : (Fin (n + m) → ℝ) → ℝ) :
    (Fin ((n + 1) + m) → ℝ) → ℝ :=
  fun z ↦ propIndicator
    (posIndicator (f (Fin.append (Fin.init (OMinimalStructure.splitLeft z))
      (OMinimalStructure.splitRight z))) = OMinimalStructure.splitLeft z (Fin.last n))

/-- Definitional expansion of `classificationAgreeFun`. -/
lemma classificationAgreeFun_def {n m : ℕ} (f : (Fin (n + m) → ℝ) → ℝ)
    (z : Fin ((n + 1) + m) → ℝ) :
    classificationAgreeFun f z = propIndicator
      (posIndicator (f (Fin.append (Fin.init (OMinimalStructure.splitLeft z))
        (OMinimalStructure.splitRight z))) = OMinimalStructure.splitLeft z (Fin.last n)) := by rfl

/-- Evaluation of `classificationAgreeFun` on embedded binary label pairs `(x, y)` and `θ`. -/
@[simp] theorem classificationAgreeFun_append_embedBinary {n m : ℕ}
    (f : (Fin (n + m) → ℝ) → ℝ) (p : (Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ))
    (θ : Fin m → ℝ) :
    classificationAgreeFun f (Fin.append (embedBinary p) θ) =
      zeroOneAgree (posIndicator (f (Fin.append p.1 θ))) p.2.1 := by
  rw [classificationAgreeFun_def, OMinimalStructure.splitLeft_append,
    OMinimalStructure.splitRight_append, embedBinary_init, embedBinary_last, zeroOneAgree_def]

/-- Range inclusion `classificationAgreeFun f z ∈ [0, 1]`. -/
theorem classificationAgreeFun_mem_Icc {n m : ℕ} (f : (Fin (n + m) → ℝ) → ℝ)
    (z : Fin ((n + 1) + m) → ℝ) : classificationAgreeFun f z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨propIndicator_nonneg _, propIndicator_le_one _⟩

/-- Joint `S`-definability and `[0, 1]`-boundedness of `classificationAgreeFun f` on
`jointDomain Set.univ X`. -/
theorem isDefinableFun_classificationAgreeFun {S : OMinimalStructure} {n m : ℕ}
    {X : Set (Fin m → ℝ)} (hX : S.IsDefinable X) {f : (Fin (n + m) → ℝ) → ℝ}
    (hf : S.IsDefinableFun (jointDomain Set.univ X) f) :
    S.IsDefinableFun (jointDomain Set.univ X) (classificationAgreeFun f) ∧
      ∀ z : Fin ((n + 1) + m) → ℝ, classificationAgreeFun f z ∈ Set.Icc (0 : ℝ) 1 := by
  let U : Set (Fin ((n + 1) + m) → ℝ) := jointDomain Set.univ X
  have hU : S.IsDefinable U :=
    isDefinable_jointDomain (OMinimalStructure.IsDefinable.univ S (n + 1)) hX
  let projL : (Fin ((n + 1) + m) → ℝ) → (Fin n → ℝ) :=
    fun z ↦ Fin.init (OMinimalStructure.splitLeft z)
  have hprojL : S.IsDefinableMap U projL :=
    ⟨hU, fun i ↦ OMinimalStructure.IsDefinableFun.proj hU (Fin.castAdd m i.castSucc)⟩
  have hproj : S.IsDefinableMap U (fun z ↦ Fin.append (projL z) (OMinimalStructure.splitRight z)) :=
    isDefinableMap_finAppend hprojL (isDefinableMap_splitRight S hU)
  have hMaps : Set.MapsTo (fun z ↦ Fin.append (projL z) (OMinimalStructure.splitRight z)) U
      (jointDomain Set.univ X) := fun z hz ↦
    append_mem_jointDomain_iff.mpr ⟨Set.mem_univ _, (mem_jointDomain_iff.mp hz).2⟩
  have hpos : S.IsDefinableFun U (fun z ↦
      posIndicator (f (Fin.append (projL z) (OMinimalStructure.splitRight z)))) :=
    isDefinableFun_posIndicator_comp (hf.comp_map hproj hMaps)
  have hlabel : S.IsDefinableFun U (fun z : Fin ((n + 1) + m) → ℝ ↦
      OMinimalStructure.splitLeft z (Fin.last n)) :=
    OMinimalStructure.IsDefinableFun.proj hU (Fin.castAdd m (Fin.last n))
  let A : Set (Fin ((n + 1) + m) → ℝ) := {z | z ∈ U ∧
    posIndicator (f (Fin.append (projL z) (OMinimalStructure.splitRight z))) =
      OMinimalStructure.splitLeft z (Fin.last n)}
  have hA : S.IsDefinable A := OMinimalStructure.IsDefinable.eq_fun hpos hlabel
  refine ⟨(isDefinableFun_setIndicator hU hA).congr fun z hzU ↦ ?_,
    fun z ↦ classificationAgreeFun_mem_Icc f z⟩
  rw [setIndicator_eq_propIndicator, classificationAgreeFun_def]
  congr 1
  exact propext ⟨fun hzA ↦ hzA.2, fun heq ↦ ⟨hzU, heq⟩⟩

/-- Parametric agreement set family on `Fin (n + 1) → ℝ`:
`{{a | posIndicator (f (Fin.append (Fin.init a) θ)) = a (Fin.last n)} : θ ∈ X}`. -/
def agreeSetFamily {n m : ℕ} (X : Set (Fin m → ℝ)) (f : (Fin (n + m) → ℝ) → ℝ) :
    Set (Set (Fin (n + 1) → ℝ)) :=
  (fun θ : Fin m → ℝ ↦
    {a : Fin (n + 1) → ℝ |
      posIndicator (f (Fin.append (Fin.init a) θ)) = a (Fin.last n)}) '' X

/-- Definitional expansion of `agreeSetFamily`. -/
lemma agreeSetFamily_def {n m : ℕ} (X : Set (Fin m → ℝ)) (f : (Fin (n + m) → ℝ) → ℝ) :
    agreeSetFamily X f = (fun θ : Fin m → ℝ ↦
      {a : Fin (n + 1) → ℝ |
        posIndicator (f (Fin.append (Fin.init a) θ)) = a (Fin.last n)}) '' X := by rfl

/-- Membership characterization for `agreeSetFamily`. -/
@[simp] theorem mem_agreeSetFamily_iff {n m : ℕ} {X : Set (Fin m → ℝ)}
    {f : (Fin (n + m) → ℝ) → ℝ} {C : Set (Fin (n + 1) → ℝ)} :
    C ∈ agreeSetFamily X f ↔ ∃ θ ∈ X,
      {a : Fin (n + 1) → ℝ | posIndicator (f (Fin.append (Fin.init a) θ)) = a (Fin.last n)} = C :=
  by rfl

/-- For every `θ ∈ X`, the fiber `a ↦ classificationAgreeFun f (Fin.append a θ)` belongs to
`ProbabilityTheory.indicatorClass (agreeSetFamily X f)`. -/
theorem classificationAgreeFun_slice_mem_indicatorClass {n m : ℕ} {X : Set (Fin m → ℝ)}
    (f : (Fin (n + m) → ℝ) → ℝ) {θ : Fin m → ℝ} (hθ : θ ∈ X) :
    (fun a : Fin (n + 1) → ℝ ↦ classificationAgreeFun f (Fin.append a θ)) ∈
      ProbabilityTheory.indicatorClass (agreeSetFamily X f) := by
  let C : Set (Fin (n + 1) → ℝ) :=
    {a | posIndicator (f (Fin.append (Fin.init a) θ)) = a (Fin.last n)}
  refine ProbabilityTheory.mem_indicatorClass_iff.mpr
    ⟨C, mem_agreeSetFamily_iff.mpr ⟨θ, hθ, rfl⟩, funext fun a ↦ ?_⟩
  rw [classificationAgreeFun_def, OMinimalStructure.splitLeft_append,
    OMinimalStructure.splitRight_append]
  by_cases ha : a ∈ C
  · rw [Set.indicator_of_mem ha, Pi.one_apply]
    exact (propIndicator_of_true (by exact ha)).symm
  · rw [Set.indicator_of_notMem ha]
    exact (propIndicator_of_false (by exact ha)).symm

/-- **VC-dimension transfer from threshold classifiers to binary-agreement sets**: any VC upper
bound `HasVCDimLe (thresholdSetFamilyUniv X f) d` passes intact to `agreeSetFamily X f`. -/
theorem hasVCDimLe_agreeSetFamily {n m d : ℕ} {X : Set (Fin m → ℝ)} {f : (Fin (n + m) → ℝ) → ℝ}
    (hvc : ProbabilityTheory.HasVCDimLe (thresholdSetFamilyUniv X f) d) :
    ProbabilityTheory.HasVCDimLe (agreeSetFamily X f) d := by
  classical
  rw [ProbabilityTheory.hasVCDimLe_iff] at hvc ⊢
  intro S hScard hshat
  have hbinary : ∀ a ∈ S, a (Fin.last n) = 1 ∨ a (Fin.last n) = 0 := fun a haS ↦ by
    obtain ⟨C, hC, hSC⟩ :=
      ProbabilityTheory.shattersSet_iff.mp hshat (Set.singleton_subset_iff.mpr haS)
    obtain ⟨θ, _, rfl⟩ := mem_agreeSetFamily_iff.mp hC
    have haC : posIndicator (f (Fin.append (Fin.init a) θ)) = a (Fin.last n) :=
      ((Set.ext_iff.mp hSC a).mpr rfl).2
    rw [← haC]
    exact posIndicator_eq_one_or_zero _
  have hinj : Set.InjOn Fin.init (S : Set (Fin (n + 1) → ℝ)) := by
    intro a haS b hbS hinit
    have hsub : ({a, b} : Set (Fin (n + 1) → ℝ)) ⊆ (S : Set (Fin (n + 1) → ℝ)) := by
      intro x hx
      rcases hx with rfl | rfl <;> assumption
    obtain ⟨C, hC, hSC⟩ := ProbabilityTheory.shattersSet_iff.mp hshat hsub
    obtain ⟨θ, _, rfl⟩ := mem_agreeSetFamily_iff.mp hC
    have haC : posIndicator (f (Fin.append (Fin.init a) θ)) = a (Fin.last n) :=
      ((Set.ext_iff.mp hSC a).mpr (Or.inl rfl)).2
    have hbC : posIndicator (f (Fin.append (Fin.init b) θ)) = b (Fin.last n) :=
      ((Set.ext_iff.mp hSC b).mpr (Or.inr rfl)).2
    have hlast : a (Fin.last n) = b (Fin.last n) := by rw [← haC, ← hbC, hinit]
    calc a = Fin.snoc (Fin.init a) (a (Fin.last n)) := (Fin.snoc_init_self a).symm
      _ = Fin.snoc (Fin.init b) (b (Fin.last n)) := by rw [hinit, hlast]
      _ = b := Fin.snoc_init_self b
  let S' : Finset (Fin n → ℝ) := S.image Fin.init
  have hS'card : S'.card = d + 1 := (Finset.card_image_of_injOn hinj).trans hScard
  refine hvc S' hS'card (ProbabilityTheory.shattersSet_iff.mpr fun T' hT' ↦ ?_)
  let T : Set (Fin (n + 1) → ℝ) :=
    {a ∈ (S : Set (Fin (n + 1) → ℝ)) | Fin.init a ∈ T' ↔ a (Fin.last n) = 1}
  have hTS : T ⊆ (S : Set (Fin (n + 1) → ℝ)) := fun _ ha ↦ ha.1
  obtain ⟨C, hC, hSC⟩ := ProbabilityTheory.shattersSet_iff.mp hshat hTS
  obtain ⟨θ, hθX, rfl⟩ := mem_agreeSetFamily_iff.mp hC
  refine ⟨{x : Fin n → ℝ | 0 < f (Fin.append x θ)},
    mem_thresholdSetFamilyUniv_iff.mpr ⟨θ, hθX, rfl⟩, Set.Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxS', hfx⟩
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxS')
    have hpos : posIndicator (f (Fin.append (Fin.init a) θ)) = 1 := posIndicator_of_pos hfx
    rcases hbinary a haS with ha1 | ha0
    · have haSC : a ∈ (S : Set (Fin (n + 1) → ℝ)) ∩
          {y | posIndicator (f (Fin.append (Fin.init y) θ)) = y (Fin.last n)} := by
        refine ⟨haS, ?_⟩
        dsimp only [Set.mem_ofPred_eq]
        rw [hpos, ha1]
      rw [hSC] at haSC
      exact haSC.2.mpr ha1
    · have haNot : a ∉ (S : Set (Fin (n + 1) → ℝ)) ∩
          {y | posIndicator (f (Fin.append (Fin.init y) θ)) = y (Fin.last n)} := by
        intro hmem
        have hEq : (1 : ℝ) = 0 := by rw [← hpos, hmem.2, ha0]
        norm_num at hEq
      rw [hSC] at haNot
      by_contra hnT
      exact haNot ⟨haS, ⟨fun h ↦ False.elim (hnT h), fun h1 ↦ by norm_num [ha0] at h1⟩⟩
  · intro x hxT'
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hT' hxT'))
    refine ⟨hT' hxT', ?_⟩
    rcases hbinary a haS with ha1 | ha0
    · have haT : a ∈ T := ⟨haS, ⟨fun _ ↦ ha1, fun _ ↦ hxT'⟩⟩
      rw [← hSC] at haT
      have hpos : posIndicator (f (Fin.append (Fin.init a) θ)) = 1 := haT.2.trans ha1
      exact posIndicator_eq_one_iff.mp hpos
    · have haNotT : a ∉ T := fun haT ↦ by
        have h1 : a (Fin.last n) = 1 := haT.2.mp hxT'
        rw [ha0] at h1
        norm_num at h1
      rw [← hSC] at haNotT
      have hne : posIndicator (f (Fin.append (Fin.init a) θ)) ≠ 0 := by
        intro h0
        refine haNotT ⟨haS, ?_⟩
        dsimp only [Set.mem_ofPred_eq]
        rw [h0, ha0]
      rcases posIndicator_eq_one_or_zero (f (Fin.append (Fin.init a) θ)) with h1 | h0
      · exact posIndicator_eq_one_iff.mp h1
      · exact False.elim (hne h0)

/-- Borel measurability of the fixed-parameter binary agreement slice on
`(Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)`. -/
theorem measurable_zeroOneAgree_slice {S : OMinimalStructure} {n m : ℕ}
    {X : Set (Fin m → ℝ)} (hX : S.IsDefinable X) {f : (Fin (n + m) → ℝ) → ℝ}
    (hf : S.IsDefinableFun (jointDomain Set.univ X) f) {θ : Fin m → ℝ} (hθ : θ ∈ X) :
    Measurable (fun p : (Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ) ↦
      zeroOneAgree (posIndicator (f (Fin.append p.1 θ))) p.2.1) := by
  have hagree := (isDefinableFun_classificationAgreeFun hX hf).1
  have hslice := measurable_slice_of_isDefinableFun hagree hθ
  have hEq : (fun p : (Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ) ↦
      zeroOneAgree (posIndicator (f (Fin.append p.1 θ))) p.2.1) =
      (fun q : Fin (n + 1) → ℝ ↦ classificationAgreeFun f (Fin.append q θ)) ∘ embedBinary := by
    ext p
    exact (classificationAgreeFun_append_embedBinary f p θ).symm
  rw [hEq]
  exact hslice.comp measurable_embedBinary

/-- Borel measurability of the fixed-parameter `0-1` loss slice on
`(Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)`. -/
theorem measurable_zeroOneLoss_slice {S : OMinimalStructure} {n m : ℕ}
    {X : Set (Fin m → ℝ)} (hX : S.IsDefinable X) {f : (Fin (n + m) → ℝ) → ℝ}
    (hf : S.IsDefinableFun (jointDomain Set.univ X) f) {θ : Fin m → ℝ} (hθ : θ ∈ X) :
    Measurable (fun p : (Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ) ↦
      zeroOneLoss (posIndicator (f (Fin.append p.1 θ))) p.2.1) := by
  have hEq : (fun p : (Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ) ↦
      zeroOneLoss (posIndicator (f (Fin.append p.1 θ))) p.2.1) =
      fun p ↦ 1 - zeroOneAgree (posIndicator (f (Fin.append p.1 θ))) p.2.1 := by
    ext p; exact zeroOneLoss_eq_one_sub_zeroOneAgree _ _
  rw [hEq]
  exact measurable_const.sub (measurable_zeroOneAgree_slice hX hf hθ)

/-- Integrability of the fixed-parameter binary agreement slice under any probability measure. -/
theorem integrable_zeroOneAgree_slice {S : OMinimalStructure} {n m : ℕ}
    {X : Set (Fin m → ℝ)} (hX : S.IsDefinable X) {f : (Fin (n + m) → ℝ) → ℝ}
    (hf : S.IsDefinableFun (jointDomain Set.univ X) f)
    (P : Measure ((Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ))) [IsProbabilityMeasure P]
    {θ : Fin m → ℝ} (hθ : θ ∈ X) :
    Integrable (fun p : (Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ) ↦
      zeroOneAgree (posIndicator (f (Fin.append p.1 θ))) p.2.1) P :=
  Integrable.of_mem_Icc 0 1 (measurable_zeroOneAgree_slice hX hf hθ).aemeasurable
    (ae_of_all P fun _ ↦ zeroOneAgree_mem_Icc _ _)

/-- Exact equality between the population-to-empirical discrepancy of `zeroOneLoss` and that of
`zeroOneAgree`, together with the deterministic envelope bound `≤ 1`. -/
theorem abs_integral_sub_empirical_zeroOneLoss_eq_zeroOneAgree {S : OMinimalStructure} {n m N : ℕ}
    (hN : 0 < N) {X : Set (Fin m → ℝ)} (hX : S.IsDefinable X) {f : (Fin (n + m) → ℝ) → ℝ}
    (hf : S.IsDefinableFun (jointDomain Set.univ X) f)
    (P : Measure ((Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ))) [IsProbabilityMeasure P]
    (z : Fin N → (Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)) {θ : Fin m → ℝ} (hθ : θ ∈ X) :
    |∫ p, zeroOneLoss (posIndicator (f (Fin.append p.1 θ))) p.2.1 ∂P -
      (1 / (N : ℝ)) * ∑ i : Fin N,
        zeroOneLoss (posIndicator (f (Fin.append (z i).1 θ))) (z i).2.1| =
    |∫ p, zeroOneAgree (posIndicator (f (Fin.append p.1 θ))) p.2.1 ∂P -
      (1 / (N : ℝ)) * ∑ i : Fin N,
        zeroOneAgree (posIndicator (f (Fin.append (z i).1 θ))) (z i).2.1| ∧
    |∫ p, zeroOneAgree (posIndicator (f (Fin.append p.1 θ))) p.2.1 ∂P -
      (1 / (N : ℝ)) * ∑ i : Fin N,
        zeroOneAgree (posIndicator (f (Fin.append (z i).1 θ))) (z i).2.1| ≤ 1 := by
  let g : (Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ) → ℝ :=
    fun p ↦ zeroOneAgree (posIndicator (f (Fin.append p.1 θ))) p.2.1
  have hgInt : Integrable g P := integrable_zeroOneAgree_slice hX hf P hθ
  have hIntEq : ∫ p, zeroOneLoss (posIndicator (f (Fin.append p.1 θ))) p.2.1 ∂P =
      1 - ∫ p, g p ∂P := by
    have hsub : (fun p : (Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ) ↦
        zeroOneLoss (posIndicator (f (Fin.append p.1 θ))) p.2.1) = fun p ↦ 1 - g p := by
      ext p; exact zeroOneLoss_eq_one_sub_zeroOneAgree _ _
    rw [hsub, integral_sub (integrable_const (1 : ℝ)) hgInt, integral_const, smul_eq_mul,
      probReal_univ, mul_one]
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hEmpEq : (1 / (N : ℝ)) * ∑ i : Fin N,
        zeroOneLoss (posIndicator (f (Fin.append (z i).1 θ))) (z i).2.1 =
      1 - (1 / (N : ℝ)) * ∑ i : Fin N, g (z i) := by
    have hsum : ∑ i : Fin N, zeroOneLoss (posIndicator (f (Fin.append (z i).1 θ))) (z i).2.1 =
        (N : ℝ) - ∑ i : Fin N, g (z i) := by
      simp_rw [zeroOneLoss_eq_one_sub_zeroOneAgree]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum, mul_sub, one_div_mul_cancel hNR.ne']
  have hExp0 : 0 ≤ ∫ p, g p ∂P := integral_nonneg fun p ↦ zeroOneAgree_nonneg _ _
  have hExp1 : ∫ p, g p ∂P ≤ 1 := by
    calc ∫ p, g p ∂P ≤ ∫ _, (1 : ℝ) ∂P :=
          integral_mono hgInt (integrable_const (1 : ℝ)) fun p ↦ zeroOneAgree_le_one _ _
      _ = 1 := by rw [integral_const, smul_eq_mul, probReal_univ, mul_one]
  have hEmp0 : 0 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, g (z i) :=
    mul_nonneg (one_div_nonneg.mpr hNR.le) (Finset.sum_nonneg fun i _ ↦ zeroOneAgree_nonneg _ _)
  have hEmp1 : (1 / (N : ℝ)) * ∑ i : Fin N, g (z i) ≤ 1 := by
    have hsum : ∑ i : Fin N, g (z i) ≤ (N : ℝ) := by
      calc ∑ i : Fin N, g (z i) ≤ ∑ _i : Fin N, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ zeroOneAgree_le_one _ _
        _ = (N : ℝ) := by simp
    calc (1 / (N : ℝ)) * ∑ i : Fin N, g (z i)
        ≤ (1 / (N : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hNR.le)
      _ = 1 := one_div_mul_cancel hNR.ne'
  refine ⟨?_, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  rw [hIntEq, hEmpEq]
  rw [show (1 - ∫ p, g p ∂P) - (1 - (1 / (N : ℝ)) * ∑ i : Fin N, g (z i)) =
    -(∫ p, g p ∂P - (1 / (N : ℝ)) * ∑ i : Fin N, g (z i)) by ring, abs_neg]

/-! ### 2. VC Rademacher Tail Bound -/

/-- Universal sample-complexity constant `C = 10^8` for binary classification VC bounds. -/
def classificationSampleConst : ℝ := 100000000

/-- Definitional expansion of `classificationSampleConst`. -/
lemma classificationSampleConst_def : classificationSampleConst = 100000000 := by rfl

/-- Strict positivity of `classificationSampleConst`. -/
theorem classificationSampleConst_pos : 0 < classificationSampleConst := by
  rw [classificationSampleConst_def]; norm_num

private lemma bddAbove_rademacher_diff {α : Type*} {N : ℕ} (hN : 0 < N) (ℱ : Set (α → ℝ))
    (hℱ : ∀ h ∈ ℱ, ∀ a : α, h a ∈ Set.Icc (0 : ℝ) 1) (z z' : Fin N → α) (σ : Fin N → ℤˣ) :
    BddAbove ((fun h : α → ℝ ↦
      |(1 / (N : ℝ)) * ∑ i : Fin N, ((σ i : ℤ) : ℝ) * (h (z i) - h (z' i))|) '' ℱ) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hterm : ∀ i : Fin N, |((σ i : ℤ) : ℝ) * (h (z i) - h (z' i))| ≤ 1 := fun i ↦ by
    have hσ : |((σ i : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (σ i) with h1 | h1 <;> simp [h1]
    have hhz := hℱ h hh (z i)
    have hhz' := hℱ h hh (z' i)
    have hdiff : |h (z i) - h (z' i)| ≤ 1 := abs_le.mpr ⟨by linarith [hhz.1, hhz'.2],
      by linarith [hhz.2, hhz'.1]⟩
    rw [abs_mul, hσ, one_mul]
    exact hdiff
  dsimp only
  rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr hNR.le)]
  calc (1 / (N : ℝ)) * |∑ i : Fin N, ((σ i : ℤ) : ℝ) * (h (z i) - h (z' i))|
      ≤ (1 / (N : ℝ)) * ∑ i : Fin N, |((σ i : ℤ) : ℝ) * (h (z i) - h (z' i))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_nonneg.mpr hNR.le)
    _ ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
          (one_div_nonneg.mpr hNR.le)
    _ = 1 := by simp [hNR.ne']

private lemma bddAbove_rademacher_single {α : Type*} {N : ℕ} (hN : 0 < N) (ℱ : Set (α → ℝ))
    (hℱ : ∀ h ∈ ℱ, ∀ a : α, h a ∈ Set.Icc (0 : ℝ) 1) (z : Fin N → α) (σ : Fin N → ℤˣ) :
    BddAbove ((fun h : α → ℝ ↦
      |(Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i : Fin N, ((σ i : ℤ) : ℝ) * h (z i)|) '' ℱ) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hterm : ∀ i : Fin N, |((σ i : ℤ) : ℝ) * h (z i)| ≤ 1 := fun i ↦ by
    have hσ : |((σ i : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (σ i) with h1 | h1 <;> simp [h1]
    have hhz := hℱ h hh (z i)
    rw [abs_mul, hσ, one_mul, abs_of_nonneg hhz.1]
    exact hhz.2
  dsimp only
  rw [Fintype.card_fin, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNR.le)]
  calc (N : ℝ)⁻¹ * |∑ i : Fin N, ((σ i : ℤ) : ℝ) * h (z i)|
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |((σ i : ℤ) : ℝ) * h (z i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNR.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (inv_nonneg.mpr hNR.le)
    _ = 1 := by simp [hNR.ne']

/-- **VC Rademacher symmetrization tail bound**: when `agreeSetFamily X f` has VC dimension at most
`d` and `N ≥ 10⁸ (max d 1 + log(1/δ)) / ε²`, the double-sample Rademacher supremum exceeds
`ε / 2` with probability at most `δ / 2`. -/
theorem rademacher_tail_of_hasVCDimLe {n m d : ℕ} {X : Set (Fin m → ℝ)} (hXne : X.Nonempty)
    {f : (Fin (n + m) → ℝ) → ℝ} (hvc : ProbabilityTheory.HasVCDimLe (agreeSetFamily X f) d)
    {N : ℕ} (hN : 0 < N) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hNbound : classificationSampleConst * ((max d 1 : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤
      (N : ℝ))
    (z z' : Fin N → Fin (n + 1) → ℝ) :
    (Measure.pi fun _ : Fin N ↦ radSignMeasure).real
      {σ | ∃ θ ∈ X, ε / 2 < |(1 / (N : ℝ)) * ∑ i : Fin N, ((σ i : ℤ) : ℝ) *
        (classificationAgreeFun f (Fin.append (z i) θ) -
          classificationAgreeFun f (Fin.append (z' i) θ))|} ≤ δ / 2 := by
  let ℱ : Set ((Fin (n + 1) → ℝ) → ℝ) := ProbabilityTheory.indicatorClass (agreeSetFamily X f)
  have hℱne : ℱ.Nonempty := by
    obtain ⟨θ₀, hθ₀⟩ := hXne
    exact ⟨_, classificationAgreeFun_slice_mem_indicatorClass f hθ₀⟩
  have hℱ01 : ∀ h ∈ ℱ, ∀ a, h a ∈ Set.Icc (0 : ℝ) 1 := fun _ hh a ↦
    ProbabilityTheory.mem_Icc_of_mem_indicatorClass hh a
  let F : (Fin N → ℤˣ) → ℝ := fun σ ↦ sSup ((fun h : (Fin (n + 1) → ℝ) → ℝ ↦
    |(1 / (N : ℝ)) * ∑ i : Fin N, ((σ i : ℤ) : ℝ) * (h (z i) - h (z' i))|) '' ℱ)
  let S₁ : (Fin N → ℤˣ) → ℝ := fun σ ↦ sSup ((fun h : (Fin (n + 1) → ℝ) → ℝ ↦
    |(Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i : Fin N, ((σ i : ℤ) : ℝ) * h (z i)|) '' ℱ)
  let S₂ : (Fin N → ℤˣ) → ℝ := fun σ ↦ sSup ((fun h : (Fin (n + 1) → ℝ) → ℝ ↦
    |(Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i : Fin N, ((σ i : ℤ) : ℝ) * h (z' i)|) '' ℱ)
  have hF_le_sum : ∀ σ : Fin N → ℤˣ, F σ ≤ S₁ σ + S₂ σ := fun σ ↦ by
    refine csSup_le (hℱne.image _) ?_
    rintro _ ⟨h, hh, rfl⟩
    dsimp only
    have hsplit : (1 / (N : ℝ)) * ∑ i : Fin N, ((σ i : ℤ) : ℝ) * (h (z i) - h (z' i)) =
        ((Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i : Fin N, ((σ i : ℤ) : ℝ) * h (z i)) -
          ((Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i : Fin N, ((σ i : ℤ) : ℝ) * h (z' i)) := by
      simp only [Fintype.card_fin, one_div, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hsplit]
    have h1 : |(Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i : Fin N, ((σ i : ℤ) : ℝ) * h (z i)| ≤
        S₁ σ :=
      le_csSup (bddAbove_rademacher_single hN ℱ hℱ01 z σ) ⟨h, hh, rfl⟩
    have h2 : |(Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i : Fin N, ((σ i : ℤ) : ℝ) * h (z' i)| ≤
        S₂ σ :=
      le_csSup (bddAbove_rademacher_single hN ℱ hℱ01 z' σ) ⟨h, hh, rfl⟩
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  let ρ : Measure (Fin N → ℤˣ) := Measure.pi fun _ : Fin N ↦ radSignMeasure
  have hmean_le : ∫ τ, F τ ∂ρ ≤
      ProbabilityTheory.absEmpiricalRademacherComplexity ℱ z +
        ProbabilityTheory.absEmpiricalRademacherComplexity ℱ z' := by
    rw [integral_radSignMeasure_pi_eq_expect]
    have hexp : Finset.univ.expect F ≤ Finset.univ.expect (fun σ ↦ S₁ σ + S₂ σ) :=
      Finset.expect_le_expect fun σ _ ↦ hF_le_sum σ
    have heq₁ : Finset.univ.expect S₁ =
        ProbabilityTheory.absEmpiricalRademacherComplexity ℱ z := by
      rw [ProbabilityTheory.absEmpiricalRademacherComplexity_def]
      dsimp only [S₁]
      convert rfl
    have heq₂ : Finset.univ.expect S₂ =
        ProbabilityTheory.absEmpiricalRademacherComplexity ℱ z' := by
      rw [ProbabilityTheory.absEmpiricalRademacherComplexity_def]
      dsimp only [S₂]
      convert rfl
    calc Finset.univ.expect F
        ≤ Finset.univ.expect (fun σ ↦ S₁ σ + S₂ σ) := hexp
      _ = Finset.univ.expect S₁ + Finset.univ.expect S₂ :=
          Finset.expect_add_distrib (s := Finset.univ) S₁ S₂
      _ = ProbabilityTheory.absEmpiricalRademacherComplexity ℱ z +
          ProbabilityTheory.absEmpiricalRademacherComplexity ℱ z' := by rw [heq₁, heq₂]
  have hvc_max : ProbabilityTheory.HasVCDimLe (agreeSetFamily X f) (max d 1) :=
    hvc.mono_dim (le_max_left d 1)
  have hconst_le : ProbabilityTheory.vcRademacherConst ≤ 288 := by
    rw [ProbabilityTheory.vcRademacherConst_def]
    have hsqrt_le : √(Real.exp 1) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.add_one_le_exp (1 : ℝ),
        Real.exp_one_lt_d9]⟩
    linarith
  have hRad₁ : ProbabilityTheory.absEmpiricalRademacherComplexity ℱ z ≤
      288 * √((max d 1 : ℝ) / (N : ℝ)) := by
    have hraw := hvc_max.absEmpiricalRademacherComplexity_indicatorClass_fin_le_sqrt_div hN
      (le_max_right d 1) z
    rw [Nat.cast_max, Nat.cast_one] at hraw
    exact hraw.trans (mul_le_mul_of_nonneg_right hconst_le (Real.sqrt_nonneg _))
  have hRad₂ : ProbabilityTheory.absEmpiricalRademacherComplexity ℱ z' ≤
      288 * √((max d 1 : ℝ) / (N : ℝ)) := by
    have hraw := hvc_max.absEmpiricalRademacherComplexity_indicatorClass_fin_le_sqrt_div hN
      (le_max_right d 1) z'
    rw [Nat.cast_max, Nat.cast_one] at hraw
    exact hraw.trans (mul_le_mul_of_nonneg_right hconst_le (Real.sqrt_nonneg _))
  have hlog_nonneg : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hmax_ge1 : (1 : ℝ) ≤ (max d 1 : ℝ) := by
    exact_mod_cast le_max_right d 1
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge_max : 100000000 * (max d 1 : ℝ) / ε ^ 2 ≤ (N : ℝ) := by
    rw [classificationSampleConst_def] at hNbound
    have hle : 100000000 * (max d 1 : ℝ) ≤ 100000000 * ((max d 1 : ℝ) + Real.log (1 / δ)) := by
      linarith
    exact (div_le_div_of_nonneg_right hle (sq_pos_of_pos hε).le).trans hNbound
  have hdiv_le : (max d 1 : ℝ) / (N : ℝ) ≤ (ε / 10000) ^ 2 := by
    have hmul : 100000000 * (max d 1 : ℝ) ≤ (N : ℝ) * ε ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hε)).mp hN_ge_max
    rw [div_le_iff₀ hNR]
    linarith
  have hsqrt_le : √((max d 1 : ℝ) / (N : ℝ)) ≤ ε / 10000 :=
    (Real.sqrt_le_sqrt hdiv_le).trans_eq (Real.sqrt_sq (div_nonneg hε.le (by norm_num)))
  have hmean_lt : ∫ τ, F τ ∂ρ ≤ ε / 4 := by
    calc ∫ τ, F τ ∂ρ
        ≤ 288 * √((max d 1 : ℝ) / (N : ℝ)) + 288 * √((max d 1 : ℝ) / (N : ℝ)) :=
          hmean_le.trans (add_le_add hRad₁ hRad₂)
      _ = 576 * √((max d 1 : ℝ) / (N : ℝ)) := by ring
      _ ≤ 576 * (ε / 10000) := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
      _ ≤ ε / 4 := by linarith
  have hosc : ∀ (σ : Fin N → ℤˣ) (i : Fin N) (b : ℤˣ),
      |F (Function.update σ i b) - F σ| ≤ 2 / (N : ℝ) := by
    have hstep : ∀ (σ₁ σ₂ : Fin N → ℤˣ) (i : Fin N),
        (∀ j ≠ i, σ₁ j = σ₂ j) → F σ₁ ≤ F σ₂ + 2 / (N : ℝ) := fun σ₁ σ₂ i hagree ↦ by
      refine csSup_le (hℱne.image _) ?_
      rintro _ ⟨h, hh, rfl⟩
      have hsub_diff : ((1 / (N : ℝ)) * ∑ j : Fin N, ((σ₁ j : ℤ) : ℝ) * (h (z j) - h (z' j))) -
          ((1 / (N : ℝ)) * ∑ j : Fin N, ((σ₂ j : ℤ) : ℝ) * (h (z j) - h (z' j))) =
          (1 / (N : ℝ)) * (((σ₁ i : ℤ) : ℝ) - ((σ₂ i : ℤ) : ℝ)) * (h (z i) - h (z' i)) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib,
          Finset.sum_eq_single i (fun j _ hji ↦ by simp [hagree j hji])
            (fun hmem ↦ False.elim (hmem (Finset.mem_univ i)))]
        ring
      have hub : ∀ u : ℤˣ, |((u : ℤ) : ℝ)| = 1 := fun u ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
      have htwo : |((σ₁ i : ℤ) : ℝ) - ((σ₂ i : ℤ) : ℝ)| ≤ 2 := by
        linarith [abs_sub ((σ₁ i : ℤ) : ℝ) ((σ₂ i : ℤ) : ℝ), hub (σ₁ i), hub (σ₂ i)]
      have hdiff1 : |h (z i) - h (z' i)| ≤ 1 :=
        ProbabilityTheory.abs_sub_le_one_of_mem_indicatorClass hh (z i) (z' i)
      have hbd : |(1 / (N : ℝ)) * (((σ₁ i : ℤ) : ℝ) - ((σ₂ i : ℤ) : ℝ)) *
          (h (z i) - h (z' i))| ≤ 2 / (N : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (one_div_nonneg.mpr hNR.le)]
        calc (1 / (N : ℝ)) * |((σ₁ i : ℤ) : ℝ) - ((σ₂ i : ℤ) : ℝ)| * |h (z i) - h (z' i)|
            ≤ (1 / (N : ℝ)) * 2 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left htwo (one_div_nonneg.mpr hNR.le)) hdiff1
                (abs_nonneg _) (mul_nonneg (one_div_nonneg.mpr hNR.le) zero_le_two)
          _ = 2 / (N : ℝ) := by ring
      have htri : |(1 / (N : ℝ)) * ∑ j : Fin N, ((σ₁ j : ℤ) : ℝ) * (h (z j) - h (z' j))| ≤
          |(1 / (N : ℝ)) * ∑ j : Fin N, ((σ₂ j : ℤ) : ℝ) * (h (z j) - h (z' j))| + 2 / (N : ℝ) := by
        calc |(1 / (N : ℝ)) * ∑ j : Fin N, ((σ₁ j : ℤ) : ℝ) * (h (z j) - h (z' j))|
            ≤ |(1 / (N : ℝ)) * ∑ j : Fin N, ((σ₂ j : ℤ) : ℝ) * (h (z j) - h (z' j))| +
                |(1 / (N : ℝ)) * ∑ j : Fin N, ((σ₁ j : ℤ) : ℝ) * (h (z j) - h (z' j)) -
                  (1 / (N : ℝ)) * ∑ j : Fin N, ((σ₂ j : ℤ) : ℝ) * (h (z j) - h (z' j))| := by
                linarith [abs_sub_abs_le_abs_sub
                  ((1 / (N : ℝ)) * ∑ j : Fin N, ((σ₁ j : ℤ) : ℝ) * (h (z j) - h (z' j)))
                  ((1 / (N : ℝ)) * ∑ j : Fin N, ((σ₂ j : ℤ) : ℝ) * (h (z j) - h (z' j)))]
          _ ≤ |(1 / (N : ℝ)) * ∑ j : Fin N, ((σ₂ j : ℤ) : ℝ) * (h (z j) - h (z' j))| +
                2 / (N : ℝ) := by rw [hsub_diff]; exact add_le_add_right hbd _
      exact htri.trans (add_le_add_left
        (le_csSup (bddAbove_rademacher_diff hN ℱ hℱ01 z z' σ₂) ⟨h, hh, rfl⟩) _)
    intro σ i b
    exact abs_sub_le_iff.mpr
      ⟨sub_le_iff_le_add'.mpr (hstep (Function.update σ i b) σ i (fun j hj ↦ by simp [hj])),
        sub_le_iff_le_add'.mpr (hstep σ (Function.update σ i b) i (fun j hj ↦ by simp [hj]))⟩
  have hSub : {σ : Fin N → ℤˣ | ∃ θ ∈ X, ε / 2 < |(1 / (N : ℝ)) * ∑ i : Fin N, ((σ i : ℤ) : ℝ) *
        (classificationAgreeFun f (Fin.append (z i) θ) -
          classificationAgreeFun f (Fin.append (z' i) θ))|} ⊆
      {σ | (∫ τ, F τ ∂ρ) + ε / 4 ≤ F σ} := by
    intro σ hσ
    obtain ⟨θ, hθ, hlt⟩ := hσ
    have hmem : (fun a ↦ classificationAgreeFun f (Fin.append a θ)) ∈ ℱ :=
      classificationAgreeFun_slice_mem_indicatorClass f hθ
    have hleF : |(1 / (N : ℝ)) * ∑ i : Fin N, ((σ i : ℤ) : ℝ) *
        (classificationAgreeFun f (Fin.append (z i) θ) -
          classificationAgreeFun f (Fin.append (z' i) θ))| ≤ F σ :=
      le_csSup (bddAbove_rademacher_diff hN ℱ hℱ01 z z' σ) ⟨_, hmem, rfl⟩
    dsimp only [Set.mem_ofPred_eq]
    calc (∫ τ, F τ ∂ρ) + ε / 4
        ≤ ε / 4 + ε / 4 := add_le_add hmean_lt le_rfl
      _ = ε / 2 := by ring
      _ ≤ F σ := (hlt.trans_le hleF).le
  have hTail := rademacher_mcDiarmid_tail_fin hN F (div_pos zero_lt_two hNR) hosc
    (by linarith : 0 ≤ ε / 4)
  have hExpEq : -2 * (ε / 4) ^ 2 / ((N : ℝ) * (2 / (N : ℝ)) ^ 2) = -(N : ℝ) * ε ^ 2 / 32 := by
    field_simp [hNR.ne']
    ring
  have hlog2 : Real.log 2 ≤ 1 := by
    refine (Real.log_le_iff_le_exp zero_lt_two).mpr ?_
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hNε_ge : 100000000 * (1 + Real.log (1 / δ)) ≤ (N : ℝ) * ε ^ 2 := by
    rw [classificationSampleConst_def] at hNbound
    have h1 : 100000000 * (1 + Real.log (1 / δ)) ≤
        100000000 * ((max d 1 : ℝ) + Real.log (1 / δ)) := by
      linarith
    exact h1.trans ((div_le_iff₀ (sq_pos_of_pos hε)).mp hNbound)
  have hExp_le : -(N : ℝ) * ε ^ 2 / 32 ≤ -(Real.log 2 + Real.log (1 / δ)) := by
    have h1 : Real.log 2 + Real.log (1 / δ) ≤ 1 + Real.log (1 / δ) := by linarith
    have h2 : 1 + Real.log (1 / δ) ≤ (N : ℝ) * ε ^ 2 / 32 := by linarith
    linarith
  have hexp_eq : Real.exp (-(Real.log 2 + Real.log (1 / δ))) = δ / 2 := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log zero_lt_two,
      Real.exp_log (one_div_pos.mpr hδ0)]
    field_simp [hδ0.ne']
  calc ρ.real {σ | ∃ θ ∈ X, ε / 2 < |(1 / (N : ℝ)) * ∑ i : Fin N, ((σ i : ℤ) : ℝ) *
          (classificationAgreeFun f (Fin.append (z i) θ) -
            classificationAgreeFun f (Fin.append (z' i) θ))|}
      ≤ ρ.real {σ | (∫ τ, F τ ∂ρ) + ε / 4 ≤ F σ} := measureReal_mono hSub
    _ ≤ Real.exp (-2 * (ε / 4) ^ 2 / ((N : ℝ) * (2 / (N : ℝ)) ^ 2)) := hTail
    _ = Real.exp (-(N : ℝ) * ε ^ 2 / 32) := by rw [hExpEq]
    _ ≤ Real.exp (-(Real.log 2 + Real.log (1 / δ))) := Real.exp_le_exp.mpr hExp_le
    _ = δ / 2 := hexp_eq

/-! ### 3. General Definable Binary Classification Bound and `K = 0` Boundary Witness -/

/-- Exact finiteness `vcDim (thresholdSetFamilyUniv X f) = (vcDim ...).toNat` for any jointly
`S`-definable function `f` on `jointDomain Set.univ X`. -/
theorem vcDim_thresholdSetFamilyUniv_eq_toNat {S : OMinimalStructure} {m n : ℕ}
    {X : Set (Fin m → ℝ)} {f : (Fin (n + m) → ℝ) → ℝ}
    (hf : S.IsDefinableFun (jointDomain Set.univ X) f) :
    vcDim (thresholdSetFamilyUniv X f) =
      ((vcDim (thresholdSetFamilyUniv X f)).toNat : ℕ∞) :=
  (ENat.natCast_toNat (exists_polynomial_trace_and_vcDim_bound_univ hf).2.2.ne).symm

/-- `HasVCDimLe (thresholdSetFamilyUniv X f) ((vcDim (thresholdSetFamilyUniv X f)).toNat)` for
any jointly `S`-definable function `f` on `jointDomain Set.univ X`. -/
theorem hasVCDimLe_thresholdSetFamilyUniv_toNat {S : OMinimalStructure} {m n : ℕ}
    {X : Set (Fin m → ℝ)} {f : (Fin (n + m) → ℝ) → ℝ}
    (hf : S.IsDefinableFun (jointDomain Set.univ X) f) :
    ProbabilityTheory.HasVCDimLe (thresholdSetFamilyUniv X f)
      (vcDim (thresholdSetFamilyUniv X f)).toNat :=
  ProbabilityTheory.vcDim_le_iff_hasVCDimLe.mp (vcDim_thresholdSetFamilyUniv_eq_toNat hf).le

private lemma sSup_discrepancy_le_iff {α : Type*} {X : Set α} (hXne : X.Nonempty)
    (g : α → ℝ) (hg1 : ∀ θ ∈ X, g θ ≤ 1) {ε : ℝ} :
    sSup {r : ℝ | ∃ θ ∈ X, r = g θ} ≤ ε ↔ ∀ θ ∈ X, g θ ≤ ε := by
  have hne : ({r : ℝ | ∃ θ ∈ X, r = g θ}).Nonempty := by
    obtain ⟨θ₀, hθ₀⟩ := hXne
    exact ⟨g θ₀, θ₀, hθ₀, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ θ ∈ X, r = g θ} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact hg1 θ hθ
  refine ⟨fun hs θ hθ ↦ ?_, fun hall ↦ csSup_le hne fun _ ⟨θ, hθ, hr⟩ ↦ hr ▸ hall θ hθ⟩
  have hmem : g θ ∈ {r : ℝ | ∃ θ ∈ X, r = g θ} := ⟨θ, hθ, rfl⟩
  exact (le_csSup hbdd hmem).trans hs

/-- Core finite-sample uniform deviation guarantee for binary `0-1` agreement of a jointly
`S`-definable classifier family under i.i.d. sampling `Z : Fin N → Ω → ...`. -/
theorem definable_binary_classification_agree_fin {S : OMinimalStructure} {m n : ℕ}
    {X : Set (Fin m → ℝ)} (hXne : X.Nonempty) (hX : S.IsDefinable X)
    {f : (Fin (n + m) → ℝ) → ℝ} (hf : S.IsDefinableFun (jointDomain Set.univ X) f)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : Measure ((Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ))) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 0 < N)
    {Z : Fin N → Ω → (Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)}
    (hZm : ∀ i, Measurable (Z i))
    (hZlaw : ∀ i, ProbabilityTheory.HasLaw (Z i) P μ)
    (hZind : ProbabilityTheory.iIndepFun Z μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hNbound : classificationSampleConst *
      (((max (vcDim (thresholdSetFamilyUniv X f)).toNat 1 : ℕ) : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤
        (N : ℝ)) :
    1 - δ ≤ μ.real {ω | ∀ θ ∈ X,
      |∫ p, zeroOneAgree (posIndicator (f (Fin.append p.1 θ))) p.2.1 ∂P -
        (1 / (N : ℝ)) * ∑ i : Fin N,
          zeroOneAgree (posIndicator (f (Fin.append (Z i ω).1 θ))) (Z i ω).2.1| ≤ ε} := by
  by_cases hε1 : ε < 1
  · let K : ℕ := (vcDim (thresholdSetFamilyUniv X f)).toNat
    have hvc : ProbabilityTheory.HasVCDimLe (agreeSetFamily X f) K :=
      hasVCDimLe_agreeSetFamily (hasVCDimLe_thresholdSetFamilyUniv_toNat hf)
    have hagreeDef := isDefinableFun_classificationAgreeFun hX hf
    let P' : Measure (Fin (n + 1) → ℝ) := P.map embedBinary
    have hP'_prob : IsProbabilityMeasure P' :=
      (Measure.isProbabilityMeasure_map_iff measurable_embedBinary.aemeasurable).mpr inferInstance
    let Z' : Fin N → Ω → Fin (n + 1) → ℝ := fun i ω ↦ embedBinary (Z i ω)
    have hZ'm : ∀ i, Measurable (Z' i) := fun i ↦ measurable_embedBinary.comp (hZm i)
    have hZ'law : ∀ i, ProbabilityTheory.HasLaw (Z' i) P' μ := fun i ↦
      (ProbabilityTheory.hasLaw_map measurable_embedBinary.aemeasurable).fun_comp (hZlaw i)
    have hZ'ind : ProbabilityTheory.iIndepFun Z' μ :=
      hZind.comp (fun _ ↦ embedBinary) (fun _ ↦ measurable_embedBinary)
    have hlog_nonneg : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
    have hNε : 2 ≤ (N : ℝ) * ε ^ 2 := by
      have hmax1 : (1 : ℝ) ≤ ((max K 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right K 1
      have h1 : classificationSampleConst * (1 + 0) ≤
          classificationSampleConst * (((max K 1 : ℕ) : ℝ) + Real.log (1 / δ)) := by
        rw [classificationSampleConst_def]
        linarith
      have h2 := h1.trans ((div_le_iff₀ (sq_pos_of_pos hε)).mp hNbound)
      rw [classificationSampleConst_def] at h2
      linarith
    have hSym : ∀ z z' : Fin N → Fin (n + 1) → ℝ,
        (Measure.pi fun _ : Fin N ↦ radSignMeasure).real
          {σ | ∃ θ ∈ X, ε / 2 < |(1 / (N : ℝ)) * ∑ i : Fin N, ((σ i : ℤ) : ℝ) *
            (classificationAgreeFun f (Fin.append (z i) θ) -
              classificationAgreeFun f (Fin.append (z' i) θ))|} ≤ δ / 2 := by
      intro z z'
      have hNbound' : classificationSampleConst * ((max K 1 : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤
          (N : ℝ) := by
        simpa [Nat.cast_max] using hNbound
      exact rademacher_tail_of_hasVCDimLe hXne hvc hN hε hδ0 hδ1 hNbound' z z'
    have hConc := definable_iid_symmetrization_ge P' hX hagreeDef.1
      (fun z _ ↦ hagreeDef.2 z) hN hε hNε hZ'm hZ'law hZ'ind hSym
    have hInt_eq : ∀ θ ∈ X, ∫ q, classificationAgreeFun f (Fin.append q θ) ∂P' =
        ∫ p, zeroOneAgree (posIndicator (f (Fin.append p.1 θ))) p.2.1 ∂P := fun θ hθ ↦ by
      have hslice_meas : Measurable (fun q : Fin (n + 1) → ℝ ↦
          classificationAgreeFun f (Fin.append q θ)) :=
        measurable_slice_of_isDefinableFun hagreeDef.1 hθ
      rw [integral_map measurable_embedBinary.aemeasurable hslice_meas.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all P fun p ↦ classificationAgreeFun_append_embedBinary f p θ)
    have hEventEq : {ω | ∀ θ ∈ X, |∫ q, classificationAgreeFun f (Fin.append q θ) ∂P' -
          (1 / (N : ℝ)) * ∑ i : Fin N,
            classificationAgreeFun f (Fin.append (Z' i ω) θ)| ≤ ε} =
        {ω | ∀ θ ∈ X, |∫ p, zeroOneAgree (posIndicator (f (Fin.append p.1 θ))) p.2.1 ∂P -
          (1 / (N : ℝ)) * ∑ i : Fin N,
            zeroOneAgree (posIndicator (f (Fin.append (Z i ω).1 θ))) (Z i ω).2.1| ≤ ε} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      refine forall₂_congr fun θ hθ ↦ ?_
      rw [hInt_eq θ hθ]
      simp_rw [Z', classificationAgreeFun_append_embedBinary]
    rw [← hEventEq]
    calc 1 - δ = 1 - 2 * (δ / 2) := by ring
      _ ≤ _ := hConc
  · have hε_ge : 1 ≤ ε := not_lt.mp hε1
    have hUniv : {ω | ∀ θ ∈ X,
        |∫ p, zeroOneAgree (posIndicator (f (Fin.append p.1 θ))) p.2.1 ∂P -
          (1 / (N : ℝ)) * ∑ i : Fin N,
            zeroOneAgree (posIndicator (f (Fin.append (Z i ω).1 θ))) (Z i ω).2.1| ≤ ε} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro θ hθ
      exact (abs_integral_sub_empirical_zeroOneLoss_eq_zeroOneAgree
        hN hX hf P (fun i ↦ Z i ω) hθ).2.trans hε_ge
    rw [hUniv, probReal_univ]
    linarith

private lemma sSup_zeroOneLoss_eq_sSup_zeroOneAgree {S : OMinimalStructure} {m n N : ℕ}
    (hN : 0 < N) {X : Set (Fin m → ℝ)} (hX : S.IsDefinable X) {f : (Fin (n + m) → ℝ) → ℝ}
    (hf : S.IsDefinableFun (jointDomain Set.univ X) f)
    (P : Measure ((Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ))) [IsProbabilityMeasure P]
    (z : Fin N → (Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)) :
    sSup {r : ℝ | ∃ θ ∈ X, r =
      |∫ p, zeroOneLoss (posIndicator (f (Fin.append p.1 θ))) p.2.1 ∂P -
        (1 / (N : ℝ)) * ∑ i : Fin N,
          zeroOneLoss (posIndicator (f (Fin.append (z i).1 θ))) (z i).2.1|} =
    sSup {r : ℝ | ∃ θ ∈ X, r =
      |∫ p, zeroOneAgree (posIndicator (f (Fin.append p.1 θ))) p.2.1 ∂P -
        (1 / (N : ℝ)) * ∑ i : Fin N,
          zeroOneAgree (posIndicator (f (Fin.append (z i).1 θ))) (z i).2.1|} := by
  congr 1
  ext r
  refine exists_congr fun θ ↦ and_congr_right fun hθ ↦ ?_
  rw [(abs_integral_sub_empirical_zeroOneLoss_eq_zeroOneAgree hN hX hf P z hθ).1]

/-- Agreement `sSup` form of the repaired general definable binary classification bound. -/
theorem definable_binary_classification_generalized_agree {S : OMinimalStructure} {m n : ℕ}
    {X : Set (Fin m → ℝ)} (hXne : X.Nonempty) (hX : S.IsDefinable X)
    {f : (Fin (n + m) → ℝ) → ℝ} (hf : S.IsDefinableFun (jointDomain Set.univ X) f)
    (P : Measure ((Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ))) [IsProbabilityMeasure P]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → (Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)}
    (hZm : ∀ i, Measurable (Z i))
    (hZlaw : ∀ i, ProbabilityTheory.HasLaw (Z i) P μ)
    (hZind : ProbabilityTheory.iIndepFun Z μ)
    {N : ℕ} (hN : 0 < N) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hNbound : classificationSampleConst *
      (((max (vcDim (thresholdSetFamilyUniv X f)).toNat 1 : ℕ) : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤
        (N : ℝ)) :
    1 - δ ≤ μ.real {ω | sSup {r : ℝ | ∃ θ ∈ X, r =
      |∫ p, zeroOneAgree (posIndicator (f (Fin.append p.1 θ))) p.2.1 ∂P -
        (1 / (N : ℝ)) * ∑ i : Fin N,
          zeroOneAgree (posIndicator (f (Fin.append (Z i.1 ω).1 θ))) (Z i.1 ω).2.1|} ≤ ε} := by
  have hConc := definable_binary_classification_agree_fin hXne hX hf P hN
    (fun i ↦ hZm i.1) (fun i ↦ hZlaw i.1) (hZind.precomp Fin.val_injective)
    hε hδ0 hδ1 hNbound
  refine hConc.trans_eq (congrArg μ.real (Set.ext fun ω ↦ ?_))
  simp only [Set.mem_ofPred_eq]
  have hLe1 : ∀ θ ∈ X,
      |∫ p, zeroOneAgree (posIndicator (f (Fin.append p.1 θ))) p.2.1 ∂P -
        (1 / (N : ℝ)) * ∑ i : Fin N,
          zeroOneAgree (posIndicator (f (Fin.append (Z i.1 ω).1 θ))) (Z i.1 ω).2.1| ≤ 1 :=
    fun θ hθ ↦ (abs_integral_sub_empirical_zeroOneLoss_eq_zeroOneAgree
      hN hX hf P (fun i ↦ Z i.1 ω) hθ).2
  exact (sSup_discrepancy_le_iff hXne _ hLe1).symm

/-- **Repaired general definable binary classification bound (`0-1` loss `sSup` form)**: uniform
empirical deviation bound for any nonempty `S`-definable family on `jointDomain Set.univ X`,
replacing `K` with `max K 1` in the sample-complexity numerator so the bound holds even when
`K = 0`. -/
theorem definable_binary_classification_generalized {S : OMinimalStructure} {m n : ℕ}
    {X : Set (Fin m → ℝ)} (hXne : X.Nonempty) (hX : S.IsDefinable X)
    {f : (Fin (n + m) → ℝ) → ℝ} (hf : S.IsDefinableFun (jointDomain Set.univ X) f)
    (P : Measure ((Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ))) [IsProbabilityMeasure P]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → (Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)}
    (hZm : ∀ i, Measurable (Z i))
    (hZlaw : ∀ i, ProbabilityTheory.HasLaw (Z i) P μ)
    (hZind : ProbabilityTheory.iIndepFun Z μ)
    {N : ℕ} (hN : 0 < N) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hNbound : classificationSampleConst *
      (((max (vcDim (thresholdSetFamilyUniv X f)).toNat 1 : ℕ) : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤
        (N : ℝ)) :
    1 - δ ≤ μ.real {ω | sSup {r : ℝ | ∃ θ ∈ X, r =
      |∫ p, zeroOneLoss (posIndicator (f (Fin.append p.1 θ))) p.2.1 ∂P -
        (1 / (N : ℝ)) * ∑ i : Fin N,
          zeroOneLoss (posIndicator (f (Fin.append (Z i.1 ω).1 θ))) (Z i.1 ω).2.1|} ≤ ε} := by
  simpa only [sSup_zeroOneLoss_eq_sSup_zeroOneAgree hN hX hf P] using
    definable_binary_classification_generalized_agree hXne hX hf P hZm hZlaw hZind hN hε hδ0 hδ1
      hNbound

/-- Universal `∀ θ ∈ X` form of `definable_binary_classification_generalized` for `0-1` loss. -/
theorem definable_binary_classification_generalized_forall {S : OMinimalStructure} {m n : ℕ}
    {X : Set (Fin m → ℝ)} (hXne : X.Nonempty) (hX : S.IsDefinable X)
    {f : (Fin (n + m) → ℝ) → ℝ} (hf : S.IsDefinableFun (jointDomain Set.univ X) f)
    (P : Measure ((Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ))) [IsProbabilityMeasure P]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → (Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)}
    (hZm : ∀ i, Measurable (Z i))
    (hZlaw : ∀ i, ProbabilityTheory.HasLaw (Z i) P μ)
    (hZind : ProbabilityTheory.iIndepFun Z μ)
    {N : ℕ} (hN : 0 < N) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hNbound : classificationSampleConst *
      (((max (vcDim (thresholdSetFamilyUniv X f)).toNat 1 : ℕ) : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤
        (N : ℝ)) :
    1 - δ ≤ μ.real {ω | ∀ θ ∈ X,
      |∫ p, zeroOneLoss (posIndicator (f (Fin.append p.1 θ))) p.2.1 ∂P -
        (1 / (N : ℝ)) * ∑ i : Fin N,
          zeroOneLoss (posIndicator (f (Fin.append (Z i.1 ω).1 θ))) (Z i.1 ω).2.1| ≤ ε} := by
  refine (definable_binary_classification_generalized hXne hX hf P hZm hZlaw hZind hN hε hδ0 hδ1
    hNbound).trans_eq (congrArg μ.real (Set.ext fun ω ↦ ?_))
  simp only [Set.mem_ofPred_eq]
  have hLe1 : ∀ θ ∈ X,
      |∫ p, zeroOneLoss (posIndicator (f (Fin.append p.1 θ))) p.2.1 ∂P -
        (1 / (N : ℝ)) * ∑ i : Fin N,
          zeroOneLoss (posIndicator (f (Fin.append (Z i.1 ω).1 θ))) (Z i.1 ω).2.1| ≤ 1 :=
    fun θ hθ ↦ by
      have hBoth := abs_integral_sub_empirical_zeroOneLoss_eq_zeroOneAgree hN hX hf P
        (fun i ↦ Z i.1 ω) hθ
      exact hBoth.1.symm ▸ hBoth.2
  exact sSup_discrepancy_le_iff hXne _ hLe1

/-- **Boundary counterexample at `K = 0`**: without replacing `K` by `max K 1`, no constant `C > 0`
can guarantee uniform `0-1` deviation `≤ 1 / 4` at `N = 1` when
`K = vcDim (thresholdSetFamilyUniv X f) = 0`. For every o-minimal structure `S` and every `C > 0`,
the constant classifier `f ≡ 1` on `ℝ¹ × ℝ¹` against an equiprobable `{0, 1}` label distribution
satisfies `N = 1 ≥ C (0 + log(1/δ)) / ε²` with `ε = 1 / 4` and
`δ = max (1/2) (exp(-1/(32C))) ∈ (0, 1)`, yet fails `≤ ε` on every sample. -/
theorem definable_binary_classification_counterexample_vcDim_zero (S : OMinimalStructure)
    {C : ℝ} (hC : 0 < C) :
    ∃ (X : Set (Fin 1 → ℝ)) (f : (Fin (1 + 1) → ℝ) → ℝ)
      (P : Measure ((Fin 1 → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)))
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (Z : ℕ → Ω → (Fin 1 → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ))
      (ε δ : ℝ),
      X.Nonempty ∧
      S.IsDefinable X ∧
      S.IsDefinableFun (jointDomain Set.univ X) f ∧
      vcDim (thresholdSetFamilyUniv X f) = 0 ∧
      IsProbabilityMeasure P ∧
      IsProbabilityMeasure μ ∧
      (∀ i, Measurable (Z i)) ∧
      (∀ i, ProbabilityTheory.HasLaw (Z i) P μ) ∧
      ProbabilityTheory.iIndepFun Z μ ∧
      0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧
      C * (((vcDim (thresholdSetFamilyUniv X f)).toNat : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤
        ((1 : ℕ) : ℝ) ∧
      μ.real {ω | sSup {r : ℝ | ∃ θ ∈ X, r =
        |∫ p, zeroOneLoss (posIndicator (f (Fin.append p.1 θ))) p.2.1 ∂P -
          (1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 1,
            zeroOneLoss (posIndicator (f (Fin.append (Z i.1 ω).1 θ))) (Z i.1 ω).2.1|} ≤ ε} <
        1 - δ := by
  let α := (Fin 1 → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)
  let X : Set (Fin 1 → ℝ) := Set.univ
  let f : (Fin (1 + 1) → ℝ) → ℝ := fun _ ↦ 1
  let y₀ : ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ) := ⟨0, Or.inl rfl⟩
  let y₁ : ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ) := ⟨1, Or.inr rfl⟩
  let p₀ : α := (0, y₀)
  let p₁ : α := (0, y₁)
  let P : Measure α := (1 / 2 : ℝ≥0) • Measure.dirac p₀ + (1 / 2 : ℝ≥0) • Measure.dirac p₁
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ .univ, Measure.dirac_apply' _ .univ]
    simp only [Set.indicator_univ, Pi.one_apply]
    norm_num [ENNReal.coe_div]
    exact ENNReal.inv_two_add_inv_two
  let Ω : Type := ℕ → α
  let μ : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ P)
  have hμ : IsProbabilityMeasure μ := inferInstance
  let Z : ℕ → Ω → α := fun i ω ↦ ω i
  let ε : ℝ := 1 / 4
  let δ : ℝ := max (1 / 2) (Real.exp (-1 / (32 * C)))
  have hXne : X.Nonempty := ⟨0, Set.mem_univ _⟩
  have hXdef : S.IsDefinable X := OMinimalStructure.IsDefinable.univ S 1
  have hfdef : S.IsDefinableFun (jointDomain Set.univ X) f := by
    rw [show jointDomain (Set.univ : Set (Fin 1 → ℝ)) X = Set.univ from jointDomain_univ_univ 1 1]
    exact OMinimalStructure.IsDefinableFun.const (OMinimalStructure.IsDefinable.univ S (1 + 1)) 1
  have hfam : thresholdSetFamilyUniv X f = {Set.univ} := by
    rw [thresholdSetFamilyUniv_def]
    ext Cset
    simp only [Set.mem_image, X, Set.mem_univ, true_and, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hEq⟩ ↦ ?_, fun hEq ↦ ⟨0, ?_⟩⟩
    · rw [← hEq]; ext x; simp [f]
    · rw [hEq]; ext x; simp [f]
  have hvc0 : vcDim (thresholdSetFamilyUniv X f) = 0 := by
    rw [hfam]
    exact ProbabilityTheory.vcDim_singleton Set.univ
  have hZm : ∀ i, Measurable (Z i) := fun i ↦ measurable_pi_apply i
  have hZlaw : ∀ i, ProbabilityTheory.HasLaw (Z i) P μ := fun i ↦
    ⟨(hZm i).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ P) i⟩
  have hZind : ProbabilityTheory.iIndepFun Z μ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ P)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hexp_lt : Real.exp (-1 / (32 * C)) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hδ_lt : δ < 1 := max_lt (by norm_num) hexp_lt
  have hNbound : C * (((vcDim (thresholdSetFamilyUniv X f)).toNat : ℝ) + Real.log (1 / δ)) /
      ε ^ 2 ≤ ((1 : ℕ) : ℝ) := by
    have hlog_le : Real.log (1 / δ) ≤ 1 / (32 * C) := by
      rw [one_div, Real.log_inv]
      have h1 : -1 / (32 * C) ≤ Real.log δ :=
        (Real.le_log_iff_exp_le hδ_pos).mpr (le_max_right _ _)
      rw [neg_div] at h1
      linarith
    have hvc_nat : (vcDim (thresholdSetFamilyUniv X f)).toNat = 0 := by simp [hvc0]
    rw [hvc_nat, Nat.cast_zero, zero_add, Nat.cast_one]
    dsimp only [ε]
    calc C * Real.log (1 / δ) / (1 / 4) ^ 2
        ≤ C * (1 / (32 * C)) / (1 / 4) ^ 2 := by
          gcongr
      _ = 1 / 2 := by field_simp [hC.ne']; norm_num
      _ ≤ 1 := by norm_num
  have hInt : ∫ p : α, zeroOneLoss 1 p.2.1 ∂P = 1 / 2 := by
    let g : α → ℝ := fun p ↦ zeroOneLoss 1 p.2.1
    have hEq : g = fun p : α ↦ if p.2.1 = 1 then (0 : ℝ) else 1 := by
      ext p
      rcases p.2.2 with hp | hp
      · have h0 : p.2.1 = 0 := hp
        simp [g, zeroOneLoss_def, h0, propIndicator_of_true]
      · have h1 : p.2.1 = 1 := hp
        simp [g, zeroOneLoss_def, h1, propIndicator_of_false]
    have hsm : StronglyMeasurable g := by
      rw [hEq]
      have hm1 : MeasurableSet {p : α | p.2.1 = 1} :=
        (isClosed_singleton.preimage (continuous_subtype_val.comp continuous_snd)).measurableSet
      exact StronglyMeasurable.ite hm1 stronglyMeasurable_const stronglyMeasurable_const
    change ∫ p, g p ∂P = 1 / 2
    rw [integral_add_measure, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_dirac' g p₀ hsm, integral_dirac' g p₁ hsm]
    · simp only [g, p₀, p₁, y₀, y₁, NNReal.smul_def, smul_eq_mul, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat, zeroOneLoss_self, mul_zero, add_zero]
      rw [show zeroOneLoss (1 : ℝ) (0 : ℝ) = 1 from zeroOneLoss_eq_one_iff.mpr one_ne_zero]
      ring
    · exact (integrable_dirac' hsm eNorm_lt_top).smul_measure (by simp)
    · exact (integrable_dirac' hsm eNorm_lt_top).smul_measure (by simp)
  have hSetEmpty : {ω : Ω | sSup {r : ℝ | ∃ θ ∈ X, r =
      |∫ p, zeroOneLoss (posIndicator (f (Fin.append p.1 θ))) p.2.1 ∂P -
        (1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 1,
          zeroOneLoss (posIndicator (f (Fin.append (Z i.1 ω).1 θ))) (Z i.1 ω).2.1|} ≤ ε} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hconst : {r : ℝ | ∃ θ ∈ X, r =
        |∫ p, zeroOneLoss (posIndicator (f (Fin.append p.1 θ))) p.2.1 ∂P -
          (1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 1,
            zeroOneLoss (posIndicator (f (Fin.append (Z i.1 ω).1 θ))) (Z i.1 ω).2.1|} =
        {1 / 2} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, f, posIndicator_of_pos zero_lt_one]
      have hval : |∫ p, zeroOneLoss 1 p.2.1 ∂P -
          (1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 1, zeroOneLoss 1 (Z i.1 ω).2.1| = 1 / 2 := by
        rw [hInt]
        simp only [Nat.cast_one, div_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
          Fin.isValue, Finset.sum_singleton, Fin.val_zero]
        rcases (Z 0 ω).2.2 with h0 | h1
        · rw [show (Z 0 ω).2.1 = 0 from h0,
            show zeroOneLoss (1 : ℝ) (0 : ℝ) = 1 from zeroOneLoss_eq_one_iff.mpr one_ne_zero]
          norm_num
        · rw [show (Z 0 ω).2.1 = 1 from h1, zeroOneLoss_self]
          norm_num
      rw [hval]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr, fun hr ↦ ⟨0, trivial, hr⟩⟩
    rw [hconst, csSup_singleton]
    norm_num [ε]
  refine ⟨X, f, P, Ω, inferInstance, μ, Z, ε, δ,
    hXne, hXdef, hfdef, hvc0, hP, hμ, hZm, hZlaw, hZind,
    by norm_num [ε], hδ_pos, hδ_lt.le, hNbound, ?_⟩
  rw [hSetEmpty, measureReal_empty]
  linarith

/-! ### 4. Definable Scalar and `𝔾`-Neural Network Classification Sample Complexity -/

/-- **Binary classification sample complexity for jointly `S`-definable scalar parametric
families**: for every `S`-definable `f : ℝ^n × ℝ^{P_dim} → ℝ`, there exists `K > 0` depending only
on `f` (independent of `P`, `Ω`, `μ`, `Z`, `N`, `ε`, `δ`) such that uniform empirical deviation
over `θ ∈ ℝ^{P_dim}` for `0-1` agreement is at most `ε` with probability at least `1 - δ` whenever
`N ≥ classificationSampleConst * (K + log(1/δ)) / ε²`. -/
theorem definable_scalar_classification_sample_complexity {S : OMinimalStructure} {n P_dim : ℕ}
    (f : (Fin n → ℝ) → (Fin P_dim → ℝ) → ℝ)
    (hf : S.IsDefinableFun Set.univ (fun z : Fin (n + P_dim) → ℝ ↦
      f (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z))) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (P : Measure ((Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ))) [IsProbabilityMeasure P]
        {N : ℕ} (_ : 0 < N)
        {Z : Fin N → Ω → (Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)}
        (_ : ∀ i, Measurable (Z i))
        (_ : ∀ i, ProbabilityTheory.HasLaw (Z i) P μ)
        (_ : ProbabilityTheory.iIndepFun Z μ)
        {ε δ : ℝ}, 0 < ε → 0 < δ → δ ≤ 1 →
        classificationSampleConst * (K + Real.log (1 / δ)) / ε ^ 2 ≤ (N : ℝ) →
        1 - δ ≤ μ.real {ω | sSup {r : ℝ | ∃ θ : Fin P_dim → ℝ, r =
          |∫ p, zeroOneAgree (posIndicator (f p.1 θ)) p.2.1 ∂P -
            (1 / (N : ℝ)) * ∑ i : Fin N,
              zeroOneAgree (posIndicator (f (Z i ω).1 θ)) (Z i ω).2.1|} ≤ ε} := by
  let g : (Fin (n + P_dim) → ℝ) → ℝ :=
    fun z ↦ f (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)
  have hg : S.IsDefinableFun (jointDomain Set.univ (Set.univ : Set (Fin P_dim → ℝ))) g := by
    rw [jointDomain_univ_univ]; exact hf
  let Knat : ℕ := max (vcDim (thresholdSetFamilyUniv Set.univ g)).toNat 1
  refine ⟨(Knat : ℝ), Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)), ?_⟩
  intro Ω _ μ _ P _ N hN Z hZm hZlaw hZind ε δ hε hδ0 hδ1 hNbound
  have hXne : (Set.univ : Set (Fin P_dim → ℝ)).Nonempty := ⟨0, trivial⟩
  have hXdef : S.IsDefinable (Set.univ : Set (Fin P_dim → ℝ)) :=
    OMinimalStructure.IsDefinable.univ S P_dim
  have hConc := definable_binary_classification_agree_fin hXne hXdef hg P hN hZm hZlaw hZind
    hε hδ0 hδ1 hNbound
  refine hConc.trans_eq (congrArg μ.real (Set.ext fun ω ↦ ?_))
  have hfg : ∀ (x : Fin n → ℝ) (θ : Fin P_dim → ℝ), g (Fin.append x θ) = f x θ := fun x θ ↦ by
    simp [g]
  simp only [Set.mem_ofPred_eq]
  have hLe1 : ∀ θ ∈ (Set.univ : Set (Fin P_dim → ℝ)),
      |∫ p, zeroOneAgree (posIndicator (g (Fin.append p.1 θ))) p.2.1 ∂P -
        (1 / (N : ℝ)) * ∑ i : Fin N,
          zeroOneAgree (posIndicator (g (Fin.append (Z i ω).1 θ))) (Z i ω).2.1| ≤ 1 :=
    fun θ hθ ↦ (abs_integral_sub_empirical_zeroOneLoss_eq_zeroOneAgree hN hXdef hg P
      (fun i ↦ Z i ω) hθ).2
  rw [← sSup_discrepancy_le_iff hXne _ hLe1]
  simp only [Set.mem_univ, true_and, hfg]

/-- **Binary classification sample complexity for feedforward `𝔾`-neural networks**: under
Assumption `DefinableGateDictionary S 𝔾`, every `𝔾`-neural network `f : ℝ^n × ℝ^{P_dim} → ℝ` has
finite VC sample complexity with universal constant `classificationSampleConst` and an
architecture-only parameter `K > 0`. -/
theorem gnn_binary_classification_sample_complexity {S : OMinimalStructure} {𝔾 : GateDictionary}
    (h𝔾 : DefinableGateDictionary S 𝔾) {n P_dim : ℕ}
    {f : (Fin n → ℝ) → (Fin P_dim → ℝ) → (Fin 1 → ℝ)} (hf : IsGNeuralNetwork 𝔾 f) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (P : Measure ((Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ))) [IsProbabilityMeasure P]
        {N : ℕ} (_ : 0 < N)
        {Z : Fin N → Ω → (Fin n → ℝ) × ↥({(0 : ℝ), (1 : ℝ)} : Set ℝ)}
        (_ : ∀ i, Measurable (Z i))
        (_ : ∀ i, ProbabilityTheory.HasLaw (Z i) P μ)
        (_ : ProbabilityTheory.iIndepFun Z μ)
        {ε δ : ℝ}, 0 < ε → 0 < δ → δ ≤ 1 →
        classificationSampleConst * (K + Real.log (1 / δ)) / ε ^ 2 ≤ (N : ℝ) →
        1 - δ ≤ μ.real {ω | sSup {r : ℝ | ∃ θ : Fin P_dim → ℝ, r =
          |∫ p, zeroOneAgree (posIndicator (f p.1 θ 0)) p.2.1 ∂P -
            (1 / (N : ℝ)) * ∑ i : Fin N,
              zeroOneAgree (posIndicator (f (Z i ω).1 θ 0)) (Z i ω).2.1|} ≤ ε} :=
  definable_scalar_classification_sample_complexity (fun x θ ↦ f x θ 0)
    ((isDefinableMap_of_isGNeuralNetwork h𝔾 hf).2 0)

end Papers.arxiv_2605_07097
