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

public import PaperLib.Analysis.AnalyticOMinimality.CellDecomposition
public import PaperLib.Probability.EmpiricalProcess.FatShattering
public import PaperLib.Probability.EmpiricalProcess.HalfspaceVC
public import Papers.arxiv_2605_07097.Defs

/-!
# O-Minimal Tame Pre-Images, Polynomial Trace Bounds, VC Dimension, and Subgraph Lifting

Formalizes Appendix A.2 and Appendix B.2 of Kratsios, Cousins, Sáez de Ocáriz Borde, Kim, and
Brugiapaglia (`arXiv:2605.07097v1`): uniform connected-component bounds on classifier zero loci,
polynomial co-VC sample trace growth `|ℱ*|_S| ≤ C N^m` and finite VC dimension of jointly definable
threshold classifiers, the `2K` VC bound for one-dimensional domains with at most `K` connected
components, and the subgraph-lifting comparison of fat-shattering, pseudo-, and VC dimensions.

## Main declarations

- **Parametric families & VC dimension**: `jointDomain`, `thresholdSetFamily`,
  `thresholdSetFamilyUniv`, `classifierFamily`, `classifierFamilyUniv`, `nonposSetFamily`,
  `realParamFamily`, `realParamFamilyUniv`, `vcDim` (re-exporting `ProbabilityTheory.vcDim`),
  `vectorPseudoDim`, `pseudoDim_indicatorClass_eq_vcDim`, `ncard_evalSet_indicatorClass`.
- **Tame pre-images & polynomial trace / VC bounds**: `exists_uniform_nonpos_component_bound`,
  `exists_polynomial_tupleTrace_bound_univ`, `exists_polynomial_trace_and_vcDim_bound`,
  `exists_polynomial_trace_and_vcDim_bound_univ`, `exists_hasVCDimLe_thresholdSetFamily`,
  `vcDim_thresholdSetFamily_lt_top`.
- **Complement invariance & 1D `2K` refinement**: `shattersSet_compl_iff`, `hasVCDimLe_compl_iff`,
  `vcDim_compl_eq`, `vcDim_thresholdSetFamily_eq_nonposSetFamily`,
  `hasVCDimLe_thresholdSetFamily_one_of_isPreconnected_union`,
  `hasVCDimLe_thresholdSetFamily_one_of_convex_union`,
  `hasVCDimLe_thresholdSetFamily_one_of_ncard_components`.
- **Subgraph lifting & pseudo- and fat-shattering bounds**: `liftedThresholdSetFamily`,
  `liftedThresholdSetFamilyUniv`, `liftedClassifierFamily`,
  `liftedThresholdSetFamily_zero_eq_subgraphClass`, `pseudoDim_realParamFamily_eq_vcDim`,
  `fatShatteringDim_le_pseudoDim_le_vcDim_lifted`, `exists_hasPseudoDimLe_realParamFamily`,
  `pseudoDim_realParamFamily_lt_top`, `fatShatteringDim_realParamFamily_lt_top`.

## Source correspondence

- `00___arxiv.tex` (`arXiv:2605.07097v1`):
  - `\label{s:MoreBackground__ss:LearningTheory}`,
    `\label{s:Intro__ss:LearningTheory___sss:VCRedux}` (`L1287-1342`): `vcDim`, `vectorPseudoDim`,
    `liftedThresholdSetFamily`, `liftedThresholdSetFamilyUniv`,
    `liftedThresholdSetFamily_zero_eq_subgraphClass`, `pseudoDim_realParamFamily_eq_vcDim`,
    `pseudoDim_realParamFamilyUniv_eq_vcDim`, `le_pseudoDim_realParamFamilyUniv_iff`.
  - `\label{lem:finite_connected_components}` (`L1416-1465`):
    `exists_uniform_nonpos_component_bound`.
  - `\label{lem:VC_Dim_Bounds}`, `\label{eq:uniform_cell}` (`L1469-1533`):
    `exists_polynomial_tupleTrace_bound_univ`, `exists_polynomial_trace_and_vcDim_bound`,
    `exists_polynomial_trace_and_vcDim_bound_univ`, `exists_hasVCDimLe_thresholdSetFamily`,
    `vcDim_thresholdSetFamily_lt_top`.
  - `\label{rem:VC_Dim_Bounds_One_Dimensional}` (`L1535-1574`): `shattersSet_compl_iff`,
    `hasVCDimLe_compl_iff`, `vcDim_compl_eq`, `nonposSetFamily`,
    `vcDim_thresholdSetFamily_eq_nonposSetFamily`,
    `hasVCDimLe_thresholdSetFamily_one_of_isPreconnected_union`,
    `hasVCDimLe_thresholdSetFamily_one_of_convex_union`,
    `hasVCDimLe_thresholdSetFamily_one_of_ncard_components`.
  - `\label{lem:pdim_fat_via_lift}` (`L1630-1711`): `liftedClassifierFamily`,
    `fatShatteringDim_le_pseudoDim_le_vcDim_lifted`, `exists_hasPseudoDimLe_realParamFamily`,
    `exists_hasPseudoDimLe_realParamFamilyUniv`, `pseudoDim_realParamFamily_lt_top`,
    `fatShatteringDim_realParamFamily_lt_top`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_07097

open Set Function
open Real (OMinimalStructure)
open scoped BigOperators

/-! ### 1. Parametric Classifier Families, Real Hypothesis Classes, and `ℕ∞`-Valued VC Dimension -/

/-- Joint input-parameter product domain `Z × X ⊆ ℝ^{n + m}` in `Fin (n + m) → ℝ`. -/
def jointDomain {n m : ℕ} (Z : Set (Fin n → ℝ)) (X : Set (Fin m → ℝ)) : Set (Fin (n + m) → ℝ) :=
  {z | OMinimalStructure.splitLeft z ∈ Z ∧ OMinimalStructure.splitRight z ∈ X}
lemma jointDomain_def {n m : ℕ} (Z : Set (Fin n → ℝ)) (X : Set (Fin m → ℝ)) :
    jointDomain Z X =
      {z | OMinimalStructure.splitLeft z ∈ Z ∧ OMinimalStructure.splitRight z ∈ X} := by rfl

/-- Membership characterization for `jointDomain`. -/
@[simp] theorem mem_jointDomain_iff {n m : ℕ} {Z : Set (Fin n → ℝ)} {X : Set (Fin m → ℝ)}
    {z : Fin (n + m) → ℝ} :
    z ∈ jointDomain Z X ↔
      OMinimalStructure.splitLeft z ∈ Z ∧ OMinimalStructure.splitRight z ∈ X := by rfl

/-- Concatenated pair `Fin.append x θ` lies in `jointDomain Z X` iff `x ∈ Z` and `θ ∈ X`. -/
theorem append_mem_jointDomain_iff {n m : ℕ} {Z : Set (Fin n → ℝ)} {X : Set (Fin m → ℝ)}
    {x : Fin n → ℝ} {θ : Fin m → ℝ} :
    Fin.append x θ ∈ jointDomain Z X ↔ x ∈ Z ∧ θ ∈ X := by simp

/-- `jointDomain Set.univ Set.univ` is the ambient Euclidean space `Set.univ`. -/
@[simp] theorem jointDomain_univ_univ (n m : ℕ) :
    jointDomain (Set.univ : Set (Fin n → ℝ)) (Set.univ : Set (Fin m → ℝ)) = Set.univ := by
  ext z; simp

/-- Definability of `jointDomain Z X` from definability of `Z` and `X`. -/
theorem isDefinable_jointDomain {S : OMinimalStructure} {n m : ℕ}
    {Z : Set (Fin n → ℝ)} {X : Set (Fin m → ℝ)} (hZ : S.IsDefinable Z) (hX : S.IsDefinable X) :
    S.IsDefinable (jointDomain Z X) := by exact isDefinable_prod S hZ hX

/-- Parametric strict-positivity threshold set family `{{x ∈ Z | 0 < f(x, θ)} : θ ∈ X}` on `Z`. -/
def thresholdSetFamily {n m : ℕ} (Z : Set (Fin n → ℝ)) (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) : Set (Set Z) :=
  (fun θ : Fin m → ℝ ↦ {x : Z | 0 < f (Fin.append x.1 θ)}) '' X
lemma thresholdSetFamily_def {n m : ℕ} (Z : Set (Fin n → ℝ)) (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) :
    thresholdSetFamily Z X f =
      (fun θ : Fin m → ℝ ↦ {x : Z | 0 < f (Fin.append x.1 θ)}) '' X := by rfl

/-- Membership characterization for `thresholdSetFamily`. -/
@[simp] theorem mem_thresholdSetFamily_iff {n m : ℕ} {Z : Set (Fin n → ℝ)} {X : Set (Fin m → ℝ)}
    {f : (Fin (n + m) → ℝ) → ℝ} {C : Set Z} :
    C ∈ thresholdSetFamily Z X f ↔ ∃ θ ∈ X, {x : Z | 0 < f (Fin.append x.1 θ)} = C := by rfl

/-- Ambient strict-positivity threshold set family `{{x ∈ ℝ^n | 0 < f(x, θ)} : θ ∈ X}` on `ℝ^n`. -/
def thresholdSetFamilyUniv {n m : ℕ} (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) : Set (Set (Fin n → ℝ)) :=
  (fun θ : Fin m → ℝ ↦ {x : Fin n → ℝ | 0 < f (Fin.append x θ)}) '' X
lemma thresholdSetFamilyUniv_def {n m : ℕ} (X : Set (Fin m → ℝ)) (f : (Fin (n + m) → ℝ) → ℝ) :
    thresholdSetFamilyUniv X f =
      (fun θ : Fin m → ℝ ↦ {x : Fin n → ℝ | 0 < f (Fin.append x θ)}) '' X := by rfl

/-- Membership characterization for `thresholdSetFamilyUniv`. -/
@[simp] theorem mem_thresholdSetFamilyUniv_iff {n m : ℕ} {X : Set (Fin m → ℝ)}
    {f : (Fin (n + m) → ℝ) → ℝ} {C : Set (Fin n → ℝ)} :
    C ∈ thresholdSetFamilyUniv X f ↔ ∃ θ ∈ X, {x : Fin n → ℝ | 0 < f (Fin.append x θ)} = C := by
  rfl

/-- Identity matching `x ↦ posIndicator (f (Fin.append x.1 θ))` with the `{0, 1}` indicator. -/
theorem posIndicator_comp_eq_indicator {n m : ℕ} (Z : Set (Fin n → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) (θ : Fin m → ℝ) :
    (fun x : Z ↦ posIndicator (f (Fin.append x.1 θ))) =
      ({x : Z | 0 < f (Fin.append x.1 θ)}).indicator (1 : Z → ℝ) := by
  ext x; by_cases hx : 0 < f (Fin.append x.1 θ)
  · rw [posIndicator_of_pos hx, Set.indicator_of_mem hx, Pi.one_apply]
  · rw [posIndicator_of_nonpos (not_lt.mp hx), Set.indicator_of_notMem hx]

/-- Ambient identity matching `x ↦ posIndicator (f (Fin.append x θ))` with the `{0, 1}` indicator.
-/
theorem posIndicator_comp_univ_eq_indicator {n m : ℕ} (f : (Fin (n + m) → ℝ) → ℝ) (θ : Fin m → ℝ) :
    (fun x : Fin n → ℝ ↦ posIndicator (f (Fin.append x θ))) =
      ({x : Fin n → ℝ | 0 < f (Fin.append x θ)}).indicator (1 : (Fin n → ℝ) → ℝ) := by
  ext x; by_cases hx : 0 < f (Fin.append x θ)
  · rw [posIndicator_of_pos hx, Set.indicator_of_mem hx, Pi.one_apply]
  · rw [posIndicator_of_nonpos (not_lt.mp hx), Set.indicator_of_notMem hx]

/-- Parametric `{0, 1}`-valued classifier family `ℱ* = {x ∈ Z ↦ I_{(0, ∞)}(f(x, θ)) : θ ∈ X}`. -/
def classifierFamily {n m : ℕ} (Z : Set (Fin n → ℝ)) (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) : Set (Z → ℝ) :=
  ProbabilityTheory.indicatorClass (thresholdSetFamily Z X f)
lemma classifierFamily_def {n m : ℕ} (Z : Set (Fin n → ℝ)) (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) :
    classifierFamily Z X f = ProbabilityTheory.indicatorClass (thresholdSetFamily Z X f) := by rfl

/-- Direct parameterization `classifierFamily Z X f = {x ↦ posIndicator (f (x, θ)) | θ ∈ X}`. -/
theorem classifierFamily_eq_image {n m : ℕ} (Z : Set (Fin n → ℝ)) (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) :
    classifierFamily Z X f =
      (fun θ : Fin m → ℝ ↦ fun x : Z ↦ posIndicator (f (Fin.append x.1 θ))) '' X := by
  rw [classifierFamily_def, ProbabilityTheory.indicatorClass_def, thresholdSetFamily_def,
    Set.image_image]
  exact Set.image_congr fun θ _ ↦ (posIndicator_comp_eq_indicator Z f θ).symm

/-- Ambient `{0, 1}`-valued classifier family `ℱ* = {x ∈ ℝ^n ↦ I_{(0, ∞)}(f(x, θ)) : θ ∈ X}`. -/
def classifierFamilyUniv {n m : ℕ} (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) : Set ((Fin n → ℝ) → ℝ) :=
  ProbabilityTheory.indicatorClass (thresholdSetFamilyUniv X f)
lemma classifierFamilyUniv_def {n m : ℕ} (X : Set (Fin m → ℝ)) (f : (Fin (n + m) → ℝ) → ℝ) :
    classifierFamilyUniv X f =
      ProbabilityTheory.indicatorClass (thresholdSetFamilyUniv X f) := by rfl

/-- Direct parameterization `classifierFamilyUniv X f = {x ↦ posIndicator (f (x, θ)) | θ ∈ X}`. -/
theorem classifierFamilyUniv_eq_image {n m : ℕ} (X : Set (Fin m → ℝ)) (f : (Fin (n + m) → ℝ) → ℝ) :
    classifierFamilyUniv X f =
      (fun θ : Fin m → ℝ ↦ fun x : Fin n → ℝ ↦ posIndicator (f (Fin.append x θ))) '' X := by
  rw [classifierFamilyUniv_def, ProbabilityTheory.indicatorClass_def, thresholdSetFamilyUniv_def,
    Set.image_image]
  exact Set.image_congr fun θ _ ↦ (posIndicator_comp_univ_eq_indicator f θ).symm

/-- Parametric scalar-valued hypothesis class `ℱ = {x ∈ Z ↦ f(x, θ) : θ ∈ X}` on `Z`. -/
def realParamFamily {n m : ℕ} (Z : Set (Fin n → ℝ)) (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) : Set (Z → ℝ) :=
  (fun θ : Fin m → ℝ ↦ fun x : Z ↦ f (Fin.append x.1 θ)) '' X
lemma realParamFamily_def {n m : ℕ} (Z : Set (Fin n → ℝ)) (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) :
    realParamFamily Z X f = (fun θ : Fin m → ℝ ↦ fun x : Z ↦ f (Fin.append x.1 θ)) '' X := by rfl

/-- Membership characterization for `realParamFamily`. -/
@[simp] theorem mem_realParamFamily_iff {n m : ℕ} {Z : Set (Fin n → ℝ)} {X : Set (Fin m → ℝ)}
    {f : (Fin (n + m) → ℝ) → ℝ} {h : Z → ℝ} :
    h ∈ realParamFamily Z X f ↔ ∃ θ ∈ X, (fun x : Z ↦ f (Fin.append x.1 θ)) = h := by rfl

/-- Ambient parametric scalar-valued hypothesis class `ℱ = {x ∈ ℝ^n ↦ f(x, θ) : θ ∈ X}`. -/
def realParamFamilyUniv {n m : ℕ} (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) : Set ((Fin n → ℝ) → ℝ) :=
  (fun θ : Fin m → ℝ ↦ fun x : Fin n → ℝ ↦ f (Fin.append x θ)) '' X
lemma realParamFamilyUniv_def {n m : ℕ} (X : Set (Fin m → ℝ)) (f : (Fin (n + m) → ℝ) → ℝ) :
    realParamFamilyUniv X f =
      (fun θ : Fin m → ℝ ↦ fun x : Fin n → ℝ ↦ f (Fin.append x θ)) '' X := by rfl

/-- Membership characterization for `realParamFamilyUniv`. -/
@[simp] theorem mem_realParamFamilyUniv_iff {n m : ℕ} {X : Set (Fin m → ℝ)}
    {f : (Fin (n + m) → ℝ) → ℝ} {h : (Fin n → ℝ) → ℝ} :
    h ∈ realParamFamilyUniv X f ↔ ∃ θ ∈ X, (fun x : Fin n → ℝ ↦ f (Fin.append x θ)) = h := by rfl

/-- Componentwise minimum pseudo-dimension of a vector-valued hypothesis class. -/
def vectorPseudoDim {α : Type*} {k : ℕ} (ℱ : Set (α → (Fin k → ℝ))) : ℕ∞ :=
  ⨅ j : Fin k, ProbabilityTheory.pseudoDim ((fun g x ↦ g x j) '' ℱ)
lemma vectorPseudoDim_def {α : Type*} {k : ℕ} (ℱ : Set (α → (Fin k → ℝ))) :
    vectorPseudoDim ℱ = ⨅ j : Fin k, ProbabilityTheory.pseudoDim ((fun g x ↦ g x j) '' ℱ) := by rfl

/-- Canonical `ℕ∞`-valued Vapnik–Chervonenkis dimension `\mathrm{VCdim}(𝒞) ∈ ℕ∞`, re-exporting
`ProbabilityTheory.vcDim` from `PaperLib.Probability.EmpiricalProcess.HalfspaceVC`. -/
abbrev vcDim {α : Type*} : Set (Set α) → ℕ∞ := @ProbabilityTheory.vcDim α

/-- `vcDim 𝒞 < ⊤` holds if and only if `𝒞` satisfies `HasVCDimLe 𝒞 d` for some `d : ℕ`. -/
theorem vcDim_lt_top_iff {α : Type*} {𝒞 : Set (Set α)} :
    vcDim 𝒞 < ⊤ ↔ ∃ d : ℕ, ProbabilityTheory.HasVCDimLe 𝒞 d := by
  cases hvc_eq : vcDim 𝒞 with
  | top =>
    simp only [lt_self_iff_false, false_iff, not_exists]
    exact fun d hd ↦
      ENat.natCast_ne_top d (top_unique (hvc_eq ▸ ProbabilityTheory.vcDim_le_iff_hasVCDimLe.mpr hd))
  | coe d =>
    exact ⟨fun _ ↦ ⟨d, ProbabilityTheory.vcDim_le_iff_hasVCDimLe.mp (by simp [hvc_eq])⟩,
      fun _ ↦ WithTop.coe_lt_top d⟩

/-- Pullback along an injective map `φ : α → β` preserves `HasVCDimLe`. -/
theorem hasVCDimLe_preimage_of_injective {α β : Type*} {φ : α → β} (hφ : Function.Injective φ)
    {𝒟 : Set (Set β)} {d : ℕ} (hd : ProbabilityTheory.HasVCDimLe 𝒟 d) :
    ProbabilityTheory.HasVCDimLe ((fun D : Set β ↦ φ ⁻¹' D) '' 𝒟) d := by
  classical
  rw [ProbabilityTheory.hasVCDimLe_iff] at hd ⊢
  intro S hcard hshat
  refine hd (S.image φ) ((Finset.card_image_of_injective S hφ).trans hcard)
    (ProbabilityTheory.shattersSet_iff.mpr fun T hT ↦ ?_)
  obtain ⟨_, ⟨D, hD, rfl⟩, hEq⟩ :=
    ProbabilityTheory.shattersSet_iff.mp hshat (Set.inter_subset_right : φ ⁻¹' T ∩ ↑S ⊆ ↑S)
  refine ⟨D, hD, Set.Subset.antisymm ?_ ?_⟩
  · rintro b ⟨hbS, hbD⟩
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hbS)
    exact ((Set.ext_iff.mp hEq a).mp ⟨Finset.mem_coe.mpr haS, hbD⟩).1
  · intro b hbT
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hT hbT))
    exact ⟨hT hbT, ((Set.ext_iff.mp hEq a).mpr ⟨hbT, Finset.mem_coe.mpr haS⟩).2⟩

private lemma eq_of_forall_le_natCast_iff {a b : ℕ∞}
    (h : ∀ d : ℕ, a ≤ (d : ℕ∞) ↔ b ≤ (d : ℕ∞)) : a = b := by
  cases a with
  | top =>
    cases b with
    | top => rfl
    | coe d => exact False.elim (ENat.natCast_ne_top d (top_unique ((h d).mpr le_rfl)))
  | coe d =>
    have hb : b ≤ (d : ℕ∞) := (h d).mp le_rfl
    cases b with
    | top => exact False.elim (ENat.natCast_ne_top d (top_unique hb))
    | coe k => exact congrArg Nat.cast (le_antisymm (Nat.cast_le.mp ((h k).mpr le_rfl))
        (Nat.cast_le.mp hb))

/-- For `{0, 1}`-indicator classes, `HasPseudoDimLe (indicatorClass 𝒞) d ↔ HasVCDimLe 𝒞 d`. -/
theorem hasPseudoDimLe_indicatorClass_iff {α : Type*} {𝒞 : Set (Set α)} {d : ℕ} :
    ProbabilityTheory.HasPseudoDimLe (ProbabilityTheory.indicatorClass 𝒞) d ↔
      ProbabilityTheory.HasVCDimLe 𝒞 d := by
  rw [ProbabilityTheory.hasPseudoDimLe_iff, ProbabilityTheory.hasVCDimLe_iff]
  constructor
  · intro h S hcard hshat
    let e : Fin (d + 1) ≃ S := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
    refine h (fun i ↦ (e i).1) (fun _ ↦ (1 / 2 : ℝ))
      (ProbabilityTheory.pseudoShatters_iff.mpr fun γ ↦ ?_)
    let T : Set α := (fun i : Fin (d + 1) ↦ (e i).1) '' {i | γ i = true}
    have hTS : T ⊆ (S : Set α) := by rintro _ ⟨i, _, rfl⟩; exact (e i).2
    obtain ⟨C, hC, hSC⟩ := ProbabilityTheory.shattersSet_iff.mp hshat hTS
    refine ⟨C.indicator 1, ProbabilityTheory.indicator_mem_indicatorClass hC, fun i ↦ ?_⟩
    have hmem : (e i).1 ∈ C ↔ γ i = true := by
      have h1 : (e i).1 ∈ (S : Set α) ∩ C ↔ (e i).1 ∈ T := by rw [hSC]
      rw [Set.mem_inter_iff, iff_true_intro (Finset.mem_coe.mpr (e i).2), true_and] at h1
      exact h1.trans ⟨fun ⟨j, hj, hij⟩ ↦ e.injective (Subtype.ext hij) ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
    by_cases hγ : γ i = true
    · rw [Set.indicator_of_mem (hmem.mpr hγ), Pi.one_apply, iff_true_intro hγ, iff_true]; norm_num
    · rw [Set.indicator_of_notMem (mt hmem.mp hγ)]
      exact ⟨fun hlt ↦ False.elim (by norm_num at hlt), fun hc ↦ False.elim (hγ hc)⟩
  · intro h x y hpshat
    rw [ProbabilityTheory.pseudoShatters_iff] at hpshat
    have hinj : Function.Injective x := by
      intro i j hij; by_contra hne
      obtain ⟨f₁, hf₁, h₁⟩ := hpshat (fun k ↦ decide (k = i))
      obtain ⟨f₀, hf₀, h₀⟩ := hpshat (fun k ↦ decide (k = j))
      have hi1 : y i < f₁ (x j) := hij ▸ (h₁ i).mpr (by simp)
      have hj1 : ¬ y j < f₁ (x j) := by simpa [Ne.symm hne] using (h₁ j).not
      have hj0 : y j < f₀ (x j) := (h₀ j).mpr (by simp)
      have hi0 : ¬ y i < f₀ (x i) := by simpa [hne] using (h₀ i).not
      rw [hij] at hi0
      obtain ⟨C₁, _, rfl⟩ := ProbabilityTheory.mem_indicatorClass_iff.mp hf₁
      obtain ⟨C₀, _, rfl⟩ := ProbabilityTheory.mem_indicatorClass_iff.mp hf₀
      by_cases hx1 : x j ∈ C₁ <;> by_cases hx0 : x j ∈ C₀ <;>
        simp [hx1, hx0] at hi1 hj1 hj0 hi0 <;> linarith
    let S : Finset α := Finset.univ.map ⟨x, hinj⟩
    refine h S (by simp [S]) (ProbabilityTheory.shattersSet_iff.mpr fun T hT ↦ ?_); classical
    obtain ⟨f, hf, hiff⟩ := hpshat (fun i ↦ decide (x i ∈ T))
    obtain ⟨f_all, hf_all, hall⟩ := hpshat (fun _ ↦ true)
    obtain ⟨f_none, hf_none, hnone⟩ := hpshat (fun _ ↦ false)
    obtain ⟨C, hC, rfl⟩ := ProbabilityTheory.mem_indicatorClass_iff.mp hf
    refine ⟨C, hC, Set.Subset.antisymm ?_ ?_⟩
    · rintro a ⟨haS, haC⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp haS)
      have hxC : x i ∈ C := haC
      have hy1 : y i < 1 := (hall i).mpr rfl |>.trans_le
        (ProbabilityTheory.mem_Icc_of_mem_indicatorClass hf_all (x i)).2
      have h1 : y i < C.indicator (1 : α → ℝ) (x i) := by
        rwa [Set.indicator_of_mem hxC, Pi.one_apply]
      exact of_decide_eq_true ((hiff i).mp h1)
    · intro a haT
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp (hT haT))
      have hxT : x i ∈ T := haT
      have hy0 : 0 ≤ y i := (ProbabilityTheory.mem_Icc_of_mem_indicatorClass hf_none (x i)).1.trans
        (not_lt.mp (by simpa using (hnone i).not))
      have hlt : y i < C.indicator (1 : α → ℝ) (x i) := (hiff i).mpr (decide_eq_true hxT)
      refine ⟨hT haT, by_contra fun hxC ↦ ?_⟩
      have hxC' : x i ∉ C := hxC; rw [Set.indicator_of_notMem hxC'] at hlt; linarith

/-- Pseudo-dimension of `{0, 1}`-indicator functions `indicatorClass 𝒞` equals `vcDim 𝒞`. -/
theorem pseudoDim_indicatorClass_eq_vcDim {α : Type*} (𝒞 : Set (Set α)) :
    ProbabilityTheory.pseudoDim (ProbabilityTheory.indicatorClass 𝒞) = vcDim 𝒞 := by
  exact eq_of_forall_le_natCast_iff fun _ ↦
    ProbabilityTheory.pseudoDim_le_iff_hasPseudoDimLe.trans
      (hasPseudoDimLe_indicatorClass_iff.trans ProbabilityTheory.vcDim_le_iff_hasVCDimLe.symm)

/-- The sample evaluation restriction `evalSet (indicatorClass 𝒞) x` is finite and has exact
cardinality `(tupleTrace 𝒞 x).card`. -/
theorem ncard_evalSet_indicatorClass {α κ : Type*} [Fintype κ] (𝒞 : Set (Set α)) (x : κ → α) :
    (ProbabilityTheory.evalSet (ProbabilityTheory.indicatorClass 𝒞) x).Finite ∧
      (ProbabilityTheory.evalSet (ProbabilityTheory.indicatorClass 𝒞) x).ncard =
        (ProbabilityTheory.tupleTrace 𝒞 x).card := by
  classical
  let φ : Finset κ → (κ → ℝ) := fun s i ↦ if i ∈ s then 1 else 0
  have hinj : Function.Injective φ := fun s₁ s₂ h ↦ Finset.ext fun i ↦ by
    have hi := congrFun h i; dsimp only [φ] at hi
    by_cases h1 : i ∈ s₁ <;> by_cases h2 : i ∈ s₂ <;> simp [h1, h2] at hi ⊢
  have himg : ((ProbabilityTheory.tupleTrace 𝒞 x).image φ : Set (κ → ℝ)) =
      ProbabilityTheory.evalSet (ProbabilityTheory.indicatorClass 𝒞) x := by
    ext u; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe,
      ProbabilityTheory.mem_tupleTrace_iff, ProbabilityTheory.mem_evalSet_iff,
      ProbabilityTheory.mem_indicatorClass_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, ⟨C, hC, hsC⟩, rfl⟩
      refine ⟨C.indicator 1, ⟨C, hC, rfl⟩, funext fun i ↦ ?_⟩
      by_cases hi : i ∈ s
      · simp [φ, hi, (hsC i).mp hi]
      · have hnot : x i ∉ C := mt (hsC i).mpr hi; simp [φ, hi, hnot]
    · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
      refine ⟨Finset.univ.filter (fun i ↦ x i ∈ C), ⟨C, hC, fun i ↦ by simp⟩, funext fun i ↦ ?_⟩
      by_cases hx : x i ∈ C <;> simp [φ, hx]
  rw [← himg]
  exact ⟨Finset.finite_toSet _,
    (Set.ncard_coe_finset _).trans (Finset.card_image_of_injective _ hinj)⟩

/-! ### 2. Uniform Connected-Component Bound on Classifier Zero Pre-Images -/

private lemma finite_and_natCard_connectedComponents_eq_ncard {α : Type*} [TopologicalSpace α]
    {A : Set α} (hfin : (connectedComponentIn A '' A).Finite) :
    Finite (ConnectedComponents ↥A) ∧
      Nat.card (ConnectedComponents ↥A) = (connectedComponentIn A '' A).ncard := by
  let ψ : ConnectedComponents ↥A → Set α :=
    Quotient.lift (fun y : ↥A ↦ connectedComponentIn A y.1) fun a b hab ↦ by
      have heq : connectedComponent a = connectedComponent b := hab
      rw [connectedComponentIn_eq_image a.2, connectedComponentIn_eq_image b.2, heq]
  have hinj : Function.Injective ψ := by
    refine Quotient.ind₂ fun a b hψ ↦ Quotient.sound ?_
    change connectedComponent a = connectedComponent b
    dsimp only [ψ, Quotient.lift_mk] at hψ
    rw [connectedComponentIn_eq_image a.2, connectedComponentIn_eq_image b.2] at hψ
    exact Set.image_injective.mpr Subtype.val_injective hψ
  have hrng : Set.range ψ = connectedComponentIn A '' A := Set.ext fun C ↦
    ⟨fun ⟨q, hq⟩ ↦ hq ▸ Quotient.inductionOn q fun y ↦ ⟨y.1, y.2, rfl⟩,
      fun ⟨x, hx, hc⟩ ↦ ⟨Quotient.mk _ ⟨x, hx⟩, hc⟩⟩
  have hsub_fin : Finite ↥(connectedComponentIn A '' A) := hfin.to_subtype
  let equiv : ConnectedComponents ↥A ≃ ↥(connectedComponentIn A '' A) :=
    Equiv.ofBijective (fun q ↦ ⟨ψ q, hrng ▸ Set.mem_range_self q⟩)
      ⟨fun q₁ q₂ h ↦ hinj (congrArg Subtype.val h), fun ⟨C, hC⟩ ↦ by
        obtain ⟨q, rfl⟩ := hrng.symm ▸ hC; exact ⟨q, rfl⟩⟩
  exact ⟨Finite.of_equiv _ equiv.symm, (Nat.card_congr equiv).trans (Nat.card_coe_set_eq _)⟩

private lemma exists_preconnected_union_of_ncard_le {α : Type*} [TopologicalSpace α]
    {A : Set α} {K : ℕ} (hfin : (connectedComponentIn A '' A).Finite)
    (hle : (connectedComponentIn A '' A).ncard ≤ K) :
    ∃ C : Fin K → Set α, (∀ k : Fin K, IsPreconnected (C k)) ∧ A = ⋃ k : Fin K, C k := by
  classical
  let F : Finset (Set α) := hfin.toFinset
  have hFcard : F.card ≤ K := by rwa [← Set.ncard_eq_toFinset_card _ hfin]
  let e : Fin F.card ≃ ↥F := F.equivFin.symm
  let C : Fin K → Set α := fun k ↦ if hk : k.1 < F.card then (e ⟨k.1, hk⟩).1 else ∅
  refine ⟨C, fun k ↦ ?_, Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion_subset fun k ↦ ?_)⟩
  · dsimp only [C]; split_ifs with hk
    · obtain ⟨y, _, hy⟩ := hfin.mem_toFinset.mp (e ⟨k.1, hk⟩).2
      exact hy ▸ isPreconnected_connectedComponentIn
    · exact isPreconnected_empty
  · have hmem : connectedComponentIn A x ∈ F := hfin.mem_toFinset.mpr ⟨x, hx, rfl⟩
    let j : Fin F.card := e.symm ⟨connectedComponentIn A x, hmem⟩
    have hj : (e j).1 = connectedComponentIn A x := congrArg Subtype.val (e.apply_symm_apply _)
    refine Set.mem_iUnion.mpr ⟨⟨j.1, j.2.trans_le hFcard⟩, ?_⟩
    have hCk : C ⟨j.1, j.2.trans_le hFcard⟩ = (e j).1 := by simp [C, j.2]
    rw [hCk, hj]; exact mem_connectedComponentIn hx
  · dsimp only [C]; split_ifs with hk
    · obtain ⟨y, _, hy⟩ := hfin.mem_toFinset.mp (e ⟨k.1, hk⟩).2
      exact hy ▸ connectedComponentIn_subset A y
    · exact Set.empty_subset A

/-- **Tame pre-images of jointly definable classifier families**: for any `S`-definable function
`f` on `ℝ^n × X`, there exists `K ∈ ℕ_+` such that for every `θ ∈ X`, the zero locus
`{x ∈ ℝ^n | I_{(0, ∞)}(f(x, θ)) = 0}` equals `{x ∈ ℝ^n | f(x, θ) ≤ 0}`, has finitely many
connected components with `Nat.card ≤ K`, and is a union of `K` preconnected subsets of `ℝ^n`. -/
theorem exists_uniform_nonpos_component_bound {S : OMinimalStructure} {m n : ℕ}
    {X : Set (Fin m → ℝ)} {f : (Fin (n + m) → ℝ) → ℝ}
    (hf : S.IsDefinableFun (jointDomain Set.univ X) f) :
    ∃ K : ℕ, 0 < K ∧ ∀ θ ∈ X,
      let Aθ : Set (Fin n → ℝ) := {x : Fin n → ℝ | f (Fin.append x θ) ≤ 0}
      {x : Fin n → ℝ | posIndicator (f (Fin.append x θ)) = 0} = Aθ ∧
      (connectedComponentIn Aθ '' Aθ).Finite ∧ (connectedComponentIn Aθ '' Aθ).ncard ≤ K ∧
      Finite (ConnectedComponents ↥Aθ) ∧ Nat.card (ConnectedComponents ↥Aθ) ≤ K ∧
      ∃ C : Fin K → Set (Fin n → ℝ), (∀ k : Fin K, IsPreconnected (C k)) ∧ Aθ = ⋃ k : Fin K, C k :=
  by
  have hle0 : S.IsDefinable {z : Fin (n + m) → ℝ | z ∈ jointDomain Set.univ X ∧ f z ≤ 0} :=
    OMinimalStructure.IsDefinable.le_fun hf
      (OMinimalStructure.IsDefinableFun.const hf.definable_domain 0)
  let σ : Fin (n + m) → Fin (m + n) :=
    Fin.addCases (fun i ↦ Fin.natAdd m i) (fun j ↦ Fin.castAdd n j)
  obtain ⟨N, hN⟩ := OMinimalStructure.exists_uniform_connectedComponent_bound
    (hle0.preimage_coord σ)
  refine ⟨N + 1, Nat.succ_pos N, fun θ hθ ↦ ?_⟩; intro Aθ
  have hfib_eq : {y : Fin n → ℝ | Fin.append θ y ∈
      {x | x ∘ σ ∈ {z : Fin (n + m) → ℝ | z ∈ jointDomain Set.univ X ∧ f z ≤ 0}}} = Aθ := by
    ext y
    have happ : Fin.append θ y ∘ σ = Fin.append y θ :=
      funext (Fin.addCases (fun i ↦ by change Fin.append θ y (σ (Fin.castAdd m i)) = _; simp [σ])
        (fun j ↦ by change Fin.append θ y (σ (Fin.natAdd n j)) = _; simp [σ]))
    simp [Aθ, happ, hθ]
  obtain ⟨hfin, hncard⟩ := hN θ
  rw [hfib_eq] at hfin hncard
  have hK : (connectedComponentIn Aθ '' Aθ).ncard ≤ N + 1 := hncard.trans (Nat.le_succ N)
  obtain ⟨hCCfin, hCCcard⟩ := finite_and_natCard_connectedComponents_eq_ncard hfin
  exact ⟨Set.ext fun x ↦ posIndicator_eq_zero_iff, hfin, hK, hCCfin, hCCcard.trans_le hK,
    exists_preconnected_union_of_ncard_le hfin hK⟩

/-! ### 3. Polynomial Co-VC Sample Trace Growth and Finite VC Dimension -/

private lemma finite_frontier_of_isPaperInterval {I : Set ℝ} (hI : IsPaperInterval I) :
    (frontier I).Finite := by
  rcases isPaperInterval_iff.mp hI with ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨b, rfl⟩
  · refine (Set.Finite.insert a (Set.finite_singleton b)).subset fun t ht ↦ ?_
    have hcl : t ∈ Set.Icc a b :=
      (isClosed_Icc.closure_subset_iff.mpr Set.Ioo_subset_Icc_self) ht.1
    have hni : t ∉ Set.Ioo a b :=
      fun hio ↦ ht.2 (isOpen_Ioo.subset_interior_iff.mpr Subset.rfl hio)
    rcases eq_or_lt_of_le hcl.1 with hta | ha
    · rw [← hta]; exact Set.mem_insert a {b}
    · rcases eq_or_lt_of_le hcl.2 with htb | hb
      · rw [htb]; exact Set.mem_insert_of_mem a (Set.mem_singleton b)
      · exact False.elim (hni ⟨ha, hb⟩)
  · refine (Set.finite_singleton a).subset fun t ht ↦ ?_
    have hcl : t ≤ a := (isClosed_Iic.closure_subset_iff.mpr Set.Iio_subset_Iic_self) ht.1
    have hni : ¬ t < a := fun hio ↦ ht.2 (isOpen_Iio.subset_interior_iff.mpr Subset.rfl hio)
    exact Set.mem_singleton_iff.mpr (le_antisymm hcl (not_lt.mp hni))
  · refine (Set.finite_singleton b).subset fun t ht ↦ ?_
    have hcl : b ≤ t := (isClosed_Ici.closure_subset_iff.mpr Set.Ioi_subset_Ici_self) ht.1
    have hni : ¬ b < t := fun hio ↦ ht.2 (isOpen_Ioi.subset_interior_iff.mpr Subset.rfl hio)
    exact Set.mem_singleton_iff.mpr (le_antisymm (not_lt.mp hni) hcl)

private lemma finite_frontier_biUnion_finset {ι : Type*} (s : Finset ι) (F : ι → Set ℝ)
    (hF : ∀ i ∈ s, (frontier (F i)).Finite) : (frontier (⋃ i ∈ s, F i)).Finite := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    have hunion : (⋃ i ∈ insert a s, F i) = F a ∪ ⋃ i ∈ s, F i := by ext t; simp
    rw [hunion]
    exact ((hF a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))).subset
      ((frontier_union_subset _ _).trans
        (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right))

private lemma finite_frontier_of_isFiniteUnionOfPointsAndIntervals {E : Set ℝ}
    (hE : E.IsFiniteUnionOfPointsAndIntervals) : (frontier E).Finite := by
  obtain ⟨pts, ivs, hivs, rfl⟩ := isFiniteUnionOfPointsAndIntervals_iff_paperIntervals.mp hE
  have hpts : (frontier (pts : Set ℝ)).Finite :=
    pts.finite_toSet.subset (frontier_subset_closure.trans pts.finite_toSet.isClosed.closure_eq.le)
  have hivs_f : (frontier (⋃ I ∈ ivs, I)).Finite :=
    finite_frontier_biUnion_finset ivs id fun I hI ↦ finite_frontier_of_isPaperInterval (hivs I hI)
  exact (hpts.union hivs_f).subset <| (frontier_union_subset _ _).trans
    (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right)

private lemma snoc_append_cast {n m : ℕ} (y : Fin n → ℝ) (w : Fin m → ℝ) (t : ℝ) :
    Fin.snoc (Fin.append y w) t ∘ Fin.cast (Nat.add_assoc n m 1).symm =
      Fin.append y (Fin.snoc w t) := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · have hc : Fin.cast (Nat.add_assoc n m 1).symm (Fin.castAdd (m + 1) i) =
        (Fin.castAdd m i).castSucc := Fin.ext rfl
    exact (congrArg (Fin.snoc (Fin.append y w) t) hc).trans <| by
      rw [Fin.snoc_castSucc, Fin.append_left, Fin.append_left]
  · refine Fin.lastCases ?_ (fun l ↦ ?_) j
    · have hc : Fin.cast (Nat.add_assoc n m 1).symm (Fin.natAdd n (Fin.last m)) =
          Fin.last (n + m) := Fin.ext (by simp)
      exact (congrArg (Fin.snoc (Fin.append y w) t) hc).trans <| by
        rw [Fin.snoc_last, Fin.append_right, Fin.snoc_last]
    · have hc : Fin.cast (Nat.add_assoc n m 1).symm (Fin.natAdd n l.castSucc) =
          (Fin.natAdd n l).castSucc := Fin.ext (by simp)
      exact (congrArg (Fin.snoc (Fin.append y w) t) hc).trans <| by
        rw [Fin.snoc_castSucc, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

private lemma isDefinable_frontier_snoc {S : OMinimalStructure} {d : ℕ}
    {G : Set (Fin (d + 1) → ℝ)} (hG : S.IsDefinable G) :
    S.IsDefinable {z : Fin (d + 1) → ℝ |
      z (Fin.last d) ∈ frontier {t : ℝ | Fin.snoc (Fin.init z) t ∈ G}} := by
  refine hG.frontier_fiber.of_eq (Set.ext fun z ↦ ?_)
  have hinit : OMinimalStructure.splitLeft z = Fin.init z :=
    funext fun i ↦ congrArg z (Fin.ext rfl)
  have happ : ∀ v : Fin 1 → ℝ, Fin.append (Fin.init z) v = Fin.snoc (Fin.init z) (v 0) :=
    fun v ↦ funext (Fin.lastCases
      (by change Fin.append (Fin.init z) v (Fin.natAdd d 0) = _; simp)
      (fun i ↦ by change Fin.append (Fin.init z) v (Fin.castAdd 1 i) = _; simp))
  let φ : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ
  have hpre : {v : Fin 1 → ℝ | Fin.append (OMinimalStructure.splitLeft z) v ∈ G} =
      φ ⁻¹' {t : ℝ | Fin.snoc (Fin.init z) t ∈ G} := Set.ext fun v ↦ by simp [hinit, happ v, φ]
  change OMinimalStructure.splitRight z ∈
      frontier {v : Fin 1 → ℝ | Fin.append (OMinimalStructure.splitLeft z) v ∈ G} ↔ _
  rw [hpre, ← φ.preimage_frontier]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, φ, Homeomorph.funUnique_apply]
  rw [show OMinimalStructure.splitRight z default = z (Fin.last d) from
    congrArg z (Fin.ext (by simp))]

private lemma exists_uniform_ncard_frontier_snoc {S : OMinimalStructure} {d : ℕ}
    {G : Set (Fin (d + 1) → ℝ)} (hG : S.IsDefinable G) :
    ∃ M : ℕ, ∀ u : Fin d → ℝ,
      let Fu : Set ℝ := frontier {t : ℝ | Fin.snoc u t ∈ G}
      Fu.Finite ∧ Fu.ncard ≤ M := by
  let Fset : Set (Fin (d + 1) → ℝ) :=
    {z | z (Fin.last d) ∈ frontier {t : ℝ | Fin.snoc (Fin.init z) t ∈ G}}
  obtain ⟨M, hM⟩ := OMinimalStructure.exists_uniform_connectedComponent_bound
    (isDefinable_frontier_snoc hG)
  refine ⟨M, fun u ↦ ?_⟩; intro Fu
  have happ : ∀ v : Fin 1 → ℝ, Fin.append u v = Fin.snoc u (v 0) := fun v ↦ funext (Fin.lastCases
    (by change Fin.append u v (Fin.natAdd d 0) = _; simp)
    (fun i ↦ by change Fin.append u v (Fin.castAdd 1 i) = _; simp))
  have hGu1 : S.IsDefinable {v : Fin 1 → ℝ | Fin.snoc u (v 0) ∈ G} :=
    (hG.fiber_left u).of_eq (by ext v; simp [happ])
  have hFu_fin : Fu.Finite := finite_frontier_of_isFiniteUnionOfPointsAndIntervals
    (by simpa using hGu1.isFiniteUnionOfPointsAndIntervals_fin_one)
  let Fu1 : Set (Fin 1 → ℝ) := {v | Fin.append u v ∈ Fset}
  have hFu1_eq : Fu1 = {v : Fin 1 → ℝ | v 0 ∈ Fu} := by ext v; simp [Fu1, Fset, happ, Fu]
  let ψ : ℝ → Set (Fin 1 → ℝ) := fun t ↦ connectedComponentIn Fu1 (fun _ ↦ t)
  have hψ_sub : ψ '' Fu ⊆ connectedComponentIn Fu1 '' Fu1 := by
    rintro _ ⟨t, ht, rfl⟩; exact ⟨fun _ ↦ t, by rw [hFu1_eq]; exact ht, rfl⟩
  have hψ_inj : Set.InjOn ψ Fu := by
    intro t₁ ht₁ t₂ ht₂ heq; by_contra hne
    have ht1_mem : (fun _ : Fin 1 ↦ t₁) ∈ ψ t₁ :=
      mem_connectedComponentIn (by rw [hFu1_eq]; exact ht₁)
    have ht2_mem : (fun _ : Fin 1 ↦ t₂) ∈ ψ t₁ := by
      rw [heq]; exact mem_connectedComponentIn (by rw [hFu1_eq]; exact ht₂)
    let P : Set ℝ := (fun v : Fin 1 → ℝ ↦ v 0) '' ψ t₁
    have hP_pre : IsPreconnected P :=
      isPreconnected_connectedComponentIn.image _ (continuous_apply 0).continuousOn
    have hP_sub : P ⊆ Fu := by
      rintro _ ⟨v, hv, rfl⟩
      have hv1 : v ∈ Fu1 := connectedComponentIn_subset Fu1 _ hv; rwa [hFu1_eq] at hv1
    have ha : min t₁ t₂ ∈ P := by
      rcases min_choice t₁ t₂ with hEq | hEq <;> rw [hEq] <;>
        [exact ⟨fun _ ↦ t₁, ht1_mem, rfl⟩; exact ⟨fun _ ↦ t₂, ht2_mem, rfl⟩]
    have hb : max t₁ t₂ ∈ P := by
      rcases max_choice t₁ t₂ with hEq | hEq <;> rw [hEq] <;>
        [exact ⟨fun _ ↦ t₁, ht1_mem, rfl⟩; exact ⟨fun _ ↦ t₂, ht2_mem, rfl⟩]
    exact Set.Ioo_infinite (min_lt_max.mpr hne)
      (hFu_fin.subset (Set.Ioo_subset_Icc_self.trans ((hP_pre.Icc_subset ha hb).trans hP_sub)))
  obtain ⟨hcomp_fin, hcomp_le⟩ := hM u
  have hnc_eq : Fu.ncard = (ψ '' Fu).ncard :=
    Set.ncard_congr (fun t _ ↦ ψ t) (fun t ht ↦ ⟨t, ht, rfl⟩)
      (fun _ _ ht₁ ht₂ h ↦ hψ_inj ht₁ ht₂ h) (fun _ ⟨t, ht, hEq⟩ ↦ ⟨t, ht, hEq⟩)
  exact ⟨hFu_fin, hnc_eq ▸ (Set.ncard_le_ncard hψ_sub hcomp_fin).trans hcomp_le⟩

private lemma isDefinable_ncard_gt_snoc {S : OMinimalStructure} {d : ℕ}
    {F : Set (Fin (d + 1) → ℝ)} (hF : S.IsDefinable F)
    (hfin : ∀ u : Fin d → ℝ, ({t : ℝ | Fin.snoc u t ∈ F}).Finite) (r : ℕ) :
    S.IsDefinable {u : Fin d → ℝ | r < ({t : ℝ | Fin.snoc u t ∈ F}).ncard} := by
  let σ : Fin (r + 1) → Fin (d + 1) → Fin (d + (r + 1)) := fun k ↦
    Fin.lastCases (Fin.natAdd d k) (fun i ↦ Fin.castAdd (r + 1) i)
  have hmem : S.IsDefinable {z : Fin (d + (r + 1)) → ℝ | ∀ k : Fin (r + 1), z ∘ σ k ∈ F} :=
    (OMinimalStructure.IsDefinable.iInter_fin fun k ↦ hF.preimage_coord (σ k)).of_eq
      (by ext z; simp)
  let pairOrd : Fin (r + 1) → Fin (r + 1) → Set (Fin (d + (r + 1)) → ℝ) := fun k₁ k₂ ↦
    if k₁ < k₂ then {z | z (Fin.natAdd d k₁) < z (Fin.natAdd d k₂)} else Set.univ
  have hp : ∀ k₁ k₂, S.IsDefinable (pairOrd k₁ k₂) := fun k₁ k₂ ↦ by
    dsimp only [pairOrd]; split_ifs with hk
    · exact OMinimalStructure.IsDefinable.lt_coord S (Fin.natAdd d k₁) (Fin.natAdd d k₂)
    · exact OMinimalStructure.IsDefinable.univ S _
  have hord : S.IsDefinable {z : Fin (d + (r + 1)) → ℝ |
      ∀ k₁ k₂ : Fin (r + 1), k₁ < k₂ → z (Fin.natAdd d k₁) < z (Fin.natAdd d k₂)} :=
    (OMinimalStructure.IsDefinable.iInter_fin fun k₁ ↦
      OMinimalStructure.IsDefinable.iInter_fin fun k₂ ↦ hp k₁ k₂).of_eq (Set.ext fun z ↦ by
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, pairOrd]
      refine forall_congr' fun k₁ ↦ forall_congr' fun k₂ ↦ ?_
      by_cases hk : k₁ < k₂ <;> simp [hk])
  refine (hmem.inter hord).exists_append.of_eq (Set.ext fun u ↦ ?_)
  have hσ : ∀ (y : Fin (r + 1) → ℝ) (k : Fin (r + 1)), Fin.append u y ∘ σ k = Fin.snoc u (y k) :=
    fun y k ↦ funext (Fin.lastCases (by simp [σ]) (fun i ↦ by simp [σ]))
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hσ, Fin.append_right]
  constructor
  · rintro ⟨y, hyF, hmono⟩
    have hsm : StrictMono y := fun k₁ k₂ hk ↦ hmono k₁ k₂ hk
    have hsub : Set.range y ⊆ {t : ℝ | Fin.snoc u t ∈ F} := by rintro _ ⟨k, rfl⟩; exact hyF k
    have hrc : (Set.range y).ncard = r + 1 := by
      rw [Set.ncard_range_of_injective hsm.injective, Nat.card_fin]
    have hle := Set.ncard_le_ncard hsub (hfin u); omega
  · intro hlt
    obtain ⟨hm, hst, _⟩ := OMinimalStructure.nthElem_spec (hfin u)
    exact ⟨fun k ↦ OMinimalStructure.nthElem {t : ℝ | Fin.snoc u t ∈ F} k.1,
      fun k ↦ hm k.1 (Nat.lt_of_lt_of_le k.2 hlt),
      fun k₁ k₂ hk ↦ hst k₁.1 k₂.1 hk (Nat.lt_of_lt_of_le k₂.2 hlt)⟩

private lemma mem_iff_mem_of_isPreconnected_disjoint_frontier {V I : Set ℝ}
    (hI : IsPreconnected I) (hdisj : Disjoint I (frontier V)) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) : a ∈ V ↔ b ∈ V := by
  have imp : ∀ {x y : ℝ}, x ∈ I → y ∈ I → x ∈ V → y ∈ V := by
    intro x y hx hy hxV; by_contra hyV
    have hcov : I ⊆ interior V ∪ (closure V)ᶜ := fun z hz ↦ by
      have hnf : z ∉ frontier V := Set.disjoint_left.mp hdisj hz
      by_cases hzc : z ∈ closure V
      · exact Or.inl (by_contra fun hzi ↦ hnf ⟨hzc, hzi⟩)
      · exact Or.inr hzc
    have hxi : x ∈ interior V :=
      by_contra fun hxi ↦ Set.disjoint_left.mp hdisj hx ⟨subset_closure hxV, hxi⟩
    have hyv : y ∈ (closure V)ᶜ := by
      rcases hcov hy with hyi | hyc <;> [exact False.elim (hyV (interior_subset hyi)); exact hyc]
    obtain ⟨c, _, hci, hcc⟩ :=
      hI (interior V) (closure V)ᶜ isOpen_interior isClosed_closure.isOpen_compl hcov
        ⟨x, hx, hxi⟩ ⟨y, hy, hyv⟩
    exact hcc (subset_closure (interior_subset hci))
  exact ⟨imp ha hb, imp hb ha⟩

/-- **Inductive polynomial tuple-trace bound on ambient Euclidean space**: for every `m : ℕ`,
`n : ℕ`, and `S`-definable function `g : ℝ^{n + m} → ℝ`, there exists `C : ℕ` (`1 ≤ C`) such
that every sample `x : Fin N → ℝ^n` (`1 ≤ N`) realizes at most `C * N ^ m` distinct threshold
sign patterns. -/
theorem exists_polynomial_tupleTrace_bound_univ (S : OMinimalStructure) (m : ℕ) :
    ∀ (n : ℕ) (g : (Fin (n + m) → ℝ) → ℝ), S.IsDefinableFun Set.univ g →
      ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ x : Fin N → (Fin n → ℝ),
        (ProbabilityTheory.tupleTrace (thresholdSetFamilyUniv Set.univ g) x).card ≤ C * N ^ m := by
  induction m with
  | zero =>
    intro n g _; refine ⟨1, le_rfl, fun N _ x ↦ ?_⟩
    have hsub : thresholdSetFamilyUniv (Set.univ : Set (Fin 0 → ℝ)) g ⊆
        {{y : Fin n → ℝ | 0 < g (Fin.append y 0)}} := by
      rintro _ ⟨θ, _, rfl⟩; rw [Subsingleton.elim θ 0]; exact Set.mem_singleton _
    have hle := Finset.card_le_card (ProbabilityTheory.tupleTrace_mono hsub x)
    rw [ProbabilityTheory.card_tupleTrace_singleton] at hle; simpa using hle
  | succ m ih =>
    intro n g hg
    let Gpos : Set (Fin ((n + m) + 1) → ℝ) :=
      {z | 0 < g (z ∘ Fin.cast (Nat.add_assoc n m 1).symm)}
    have hU1 : S.IsDefinable (Set.univ : Set (Fin ((n + m) + 1) → ℝ)) :=
      OMinimalStructure.IsDefinable.univ S ((n + m) + 1)
    have hg_cast : S.IsDefinableFun Set.univ
        (fun z : Fin ((n + m) + 1) → ℝ ↦ g (z ∘ Fin.cast (Nat.add_assoc n m 1).symm)) :=
      hg.comp_map (isDefinableMap_reindex (isDefinableMap_id S hU1)
        (Fin.cast (Nat.add_assoc n m 1).symm)) (fun _ _ ↦ trivial)
    have hGpos : S.IsDefinable Gpos :=
      (OMinimalStructure.IsDefinable.lt_fun (OMinimalStructure.IsDefinableFun.const hU1 0)
        hg_cast).of_eq (by ext z; simp [Gpos])
    let Fset : Set (Fin ((n + m) + 1) → ℝ) :=
      {z | z (Fin.last (n + m)) ∈ frontier {t : ℝ | Fin.snoc (Fin.init z) t ∈ Gpos}}
    have hFset : S.IsDefinable Fset := isDefinable_frontier_snoc hGpos
    obtain ⟨M, hM⟩ := exists_uniform_ncard_frontier_snoc hGpos
    have hFfin : ∀ u : Fin (n + m) → ℝ, ({t : ℝ | Fin.snoc u t ∈ Fset}).Finite := fun u ↦ by
      simpa [Fset] using (hM u).1
    let Dr : Fin M → Set (Fin (n + m) → ℝ) :=
      fun r ↦ {u | r.1 < ({t : ℝ | Fin.snoc u t ∈ Fset}).ncard}
    have hDr : ∀ r : Fin M, S.IsDefinable (Dr r) :=
      fun r ↦ isDefinable_ncard_gt_snoc hFset hFfin r.1
    let br : Fin M → (Fin (n + m) → ℝ) → ℝ := fun r u ↦ by
      classical exact if u ∈ Dr r then OMinimalStructure.orderStat Fset r.1 u else 0
    have hUnm : S.IsDefinable (Set.univ : Set (Fin (n + m) → ℝ)) :=
      OMinimalStructure.IsDefinable.univ S (n + m)
    have hbr : ∀ r : Fin M, S.IsDefinableFun Set.univ (br r) := fun r ↦ by
      have hord := OMinimalStructure.IsDefinableFun.orderStat (hDr r) hFset
        (fun u _ ↦ hFfin u) (fun u hu ↦ Nat.succ_le_of_lt hu) r.1 (Nat.lt_succ_self r.1)
      have hglue := hord.glue (OMinimalStructure.IsDefinableFun.const hUnm 0) (h := br r)
        (fun u hu ↦ by simp [br, hu]) (fun u hu ↦ by simp [br, hu.2])
      rwa [Set.union_eq_right.mpr (Set.subset_univ _)] at hglue
    let Aneg : Set (Fin (n + m) → ℝ) := {u | ∃ B : ℝ, ∀ t : ℝ, t < B → Fin.snoc u t ∈ Gpos}
    have hAneg : S.IsDefinable Aneg := by
      let σG : Fin ((n + m) + 1) → Fin (((n + m) + 1) + 1) :=
        Fin.lastCases (Fin.last ((n + m) + 1)) (fun i ↦ i.castSucc.castSucc)
      have hlt := OMinimalStructure.IsDefinable.lt_coord S
        (Fin.last ((n + m) + 1)) (Fin.last (n + m)).castSucc
      refine (hlt.compl.union (hGpos.preimage_coord σG)).forall_snoc.exists_snoc.of_eq
        (Set.ext fun u ↦ ?_)
      simp only [Aneg, Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
      refine exists_congr fun B ↦ forall_congr' fun t ↦ ?_
      have h1 : Fin.snoc (Fin.snoc u B) t ∘ σG = Fin.snoc u t :=
        funext (Fin.lastCases (by simp [σG]) (fun i ↦ by simp [σG]))
      rw [h1, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last, imp_iff_not_or]
    let g_neg : (Fin (n + m) → ℝ) → ℝ := setIndicator Aneg
    have hg_neg : S.IsDefinableFun Set.univ g_neg := isDefinableFun_setIndicator hUnm hAneg
    let hUnnm : S.IsDefinable (Set.univ : Set (Fin ((n + n) + m) → ℝ)) :=
      OMinimalStructure.IsDefinable.univ S ((n + n) + m)
    let mapY0 : (Fin ((n + n) + m) → ℝ) → (Fin n → ℝ) :=
      fun z ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitLeft z)
    let mapY1 : (Fin ((n + n) + m) → ℝ) → (Fin n → ℝ) :=
      fun z ↦ OMinimalStructure.splitRight (OMinimalStructure.splitLeft z)
    let mapW : (Fin ((n + n) + m) → ℝ) → (Fin m → ℝ) := OMinimalStructure.splitRight
    have hmY0 : S.IsDefinableMap Set.univ mapY0 :=
      (isDefinableMap_splitLeft S (OMinimalStructure.IsDefinable.univ S (n + n))).comp
        (isDefinableMap_splitLeft S hUnnm) (fun _ _ ↦ trivial)
    have hmY1 : S.IsDefinableMap Set.univ mapY1 :=
      (isDefinableMap_splitRight S (OMinimalStructure.IsDefinable.univ S (n + n))).comp
        (isDefinableMap_splitLeft S hUnnm) (fun _ _ ↦ trivial)
    have hmW : S.IsDefinableMap Set.univ mapW := isDefinableMap_splitRight S hUnnm
    have hmY1W : S.IsDefinableMap Set.univ (fun z ↦ Fin.append (mapY1 z) (mapW z)) :=
      isDefinableMap_finAppend hmY1 hmW
    let Aat : Fin M → Set (Fin ((n + n) + m) → ℝ) := fun r ↦
      {z | Fin.append (mapY1 z) (mapW z) ∈ Dr r ∧
        0 < g (Fin.append (mapY0 z) (Fin.snoc (mapW z) (br r (Fin.append (mapY1 z) (mapW z)))))}
    have hAat : ∀ r : Fin M, S.IsDefinable (Aat r) := fun r ↦ by
      have hDpre : S.IsDefinable {z | Fin.append (mapY1 z) (mapW z) ∈ Dr r} :=
        (OMinimalStructure.IsDefinable.preimage_map hmY1W (hDr r)).of_eq (by ext z; simp)
      have hbr_z := (hbr r).comp_map hmY1W (fun _ _ ↦ trivial)
      have hsnoc_w : S.IsDefinableMap Set.univ (fun z : Fin ((n + n) + m) → ℝ ↦
          Fin.snoc (mapW z) (br r (Fin.append (mapY1 z) (mapW z)))) :=
        ⟨hUnnm, Fin.lastCases (hbr_z.congr fun z _ ↦ by simp)
          (fun j ↦ (hmW.2 j).congr fun z _ ↦ by simp)⟩
      have heval := hg.comp_map (isDefinableMap_finAppend hmY0 hsnoc_w) (fun _ _ ↦ trivial)
      exact (hDpre.inter (OMinimalStructure.IsDefinable.lt_fun
        (OMinimalStructure.IsDefinableFun.const hUnnm 0) heval)).of_eq (by ext z; simp [Aat])
    let g_at : Fin M → (Fin ((n + n) + m) → ℝ) → ℝ := fun r ↦ setIndicator (Aat r)
    have hg_at : ∀ r : Fin M, S.IsDefinableFun Set.univ (g_at r) :=
      fun r ↦ isDefinableFun_setIndicator hUnnm (hAat r)
    let Aright : Fin M → Set (Fin ((n + n) + m) → ℝ) := fun r ↦
      {z | Fin.append (mapY1 z) (mapW z) ∈ Dr r ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ,
        br r (Fin.append (mapY1 z) (mapW z)) < t → t < br r (Fin.append (mapY1 z) (mapW z)) + δ →
        0 < g (Fin.append (mapY0 z) (Fin.snoc (mapW z) t))}
    have hAright : ∀ r : Fin M, S.IsDefinable (Aright r) := fun r ↦ by
      have hDpre : S.IsDefinable {z | Fin.append (mapY1 z) (mapW z) ∈ Dr r} :=
        (OMinimalStructure.IsDefinable.preimage_map hmY1W (hDr r)).of_eq (by ext z; simp)
      let d2 := (((n + n) + m) + 1) + 1
      have hUd2 := OMinimalStructure.IsDefinable.univ S d2
      let projZ : (Fin d2 → ℝ) → (Fin ((n + n) + m) → ℝ) := fun q ↦ Fin.init (Fin.init q)
      have hmProjZ : S.IsDefinableMap Set.univ projZ :=
        ⟨hUd2, fun i ↦ OMinimalStructure.IsDefinableFun.proj hUd2 i.castSucc.castSucc⟩
      have hBfun := (hbr r).comp_map (hmY1W.comp hmProjZ (fun _ _ ↦ trivial)) (fun _ _ ↦ trivial)
      have hTfun := OMinimalStructure.IsDefinableFun.proj hUd2 (Fin.last (((n + n) + m) + 1))
      have hDelfun := OMinimalStructure.IsDefinableFun.proj hUd2 (Fin.last ((n + n) + m)).castSucc
      have hmW_q := hmW.comp hmProjZ (fun _ _ ↦ trivial)
      have hSnocW : S.IsDefinableMap Set.univ (fun q : Fin d2 → ℝ ↦
          Fin.snoc (mapW (projZ q)) (q (Fin.last (((n + n) + m) + 1)))) :=
        ⟨hUd2, Fin.lastCases (hTfun.congr fun q _ ↦ by simp)
          (fun j ↦ (hmW_q.2 j).congr fun q _ ↦ by simp)⟩
      have hGfun := hg.comp_map
        (isDefinableMap_finAppend (hmY0.comp hmProjZ (fun _ _ ↦ trivial)) hSnocW)
        (fun _ _ ↦ trivial)
      have hc1 := OMinimalStructure.IsDefinable.lt_fun hBfun hTfun
      have hc2 := OMinimalStructure.IsDefinable.lt_fun hTfun (hBfun.add hDelfun)
      have hc3 := OMinimalStructure.IsDefinable.lt_fun
        (OMinimalStructure.IsDefinableFun.const hUd2 0) hGfun
      have hall := (hc1.compl.union (hc2.compl.union hc3)).forall_snoc
      have hdel_pos := OMinimalStructure.IsDefinable.const_lt_coord S 0 (Fin.last ((n + n) + m))
      refine (hDpre.inter (hdel_pos.inter hall).exists_snoc).of_eq (Set.ext fun z ↦ ?_)
      dsimp only [d2]
      simp only [Aright, projZ, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ,
        Set.mem_union, Set.mem_compl_iff, Function.comp_apply, Fin.init_snoc, Fin.snoc_last,
        Fin.snoc_castSucc, true_and]
      refine and_congr_right fun _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
        forall_congr' fun t ↦ ?_
      tauto
    let g_right : Fin M → (Fin ((n + n) + m) → ℝ) → ℝ := fun r ↦ setIndicator (Aright r)
    have hg_right : ∀ r : Fin M, S.IsDefinableFun Set.univ (g_right r) :=
      fun r ↦ isDefinableFun_setIndicator hUnnm (hAright r)
    obtain ⟨Cneg, hCneg_pos, hCneg⟩ := ih n g_neg hg_neg
    choose Cat _ hCat using fun r : Fin M ↦ ih (n + n) (g_at r) (hg_at r)
    choose Cright _ hCright using fun r : Fin M ↦ ih (n + n) (g_right r) (hg_right r)
    refine ⟨Cneg + ∑ r : Fin M, (Cat r + Cright r), Nat.le_add_right_of_le hCneg_pos,
      fun N hN x ↦ ?_⟩
    classical
    let xPair : Fin N → Fin N → (Fin (n + n) → ℝ) := fun i₀ i ↦ Fin.append (x i) (x i₀)
    let cover : Finset (Finset (Fin N)) :=
      ProbabilityTheory.tupleTrace (thresholdSetFamilyUniv Set.univ g_neg) x ∪
      Finset.univ.biUnion fun i₀ : Fin N ↦ Finset.univ.biUnion fun r : Fin M ↦
        ProbabilityTheory.tupleTrace (thresholdSetFamilyUniv Set.univ (g_at r)) (xPair i₀) ∪
        ProbabilityTheory.tupleTrace (thresholdSetFamilyUniv Set.univ (g_right r)) (xPair i₀)
    have hsub : ProbabilityTheory.tupleTrace (thresholdSetFamilyUniv Set.univ g) x ⊆ cover := by
      intro s hs
      obtain ⟨_, ⟨θ, _, rfl⟩, hsθ⟩ := ProbabilityTheory.mem_tupleTrace_iff.mp hs
      let w : Fin m → ℝ := Fin.init θ
      let t₀ : ℝ := θ (Fin.last m)
      have hθ_eq : θ = Fin.snoc w t₀ := (Fin.snoc_init_self θ).symm
      let Ui : Fin N → Set ℝ := fun i ↦ {t : ℝ | 0 < g (Fin.append (x i) (Fin.snoc w t))}
      have hUi_eq : ∀ i : Fin N, Ui i = {t : ℝ | Fin.snoc (Fin.append (x i) w) t ∈ Gpos} :=
        fun i ↦ Set.ext fun t ↦ by
          change 0 < g (Fin.append (x i) (Fin.snoc w t)) ↔
            0 < g (Fin.snoc (Fin.append (x i) w) t ∘ Fin.cast (Nat.add_assoc n m 1).symm)
          rw [snoc_append_cast]
      have hFr_fin : ∀ i : Fin N, (frontier (Ui i)).Finite :=
        fun i ↦ by rw [hUi_eq i]; exact (hM (Fin.append (x i) w)).1
      have hFr_le : ∀ i : Fin N, (frontier (Ui i)).ncard ≤ M :=
        fun i ↦ by rw [hUi_eq i]; exact (hM (Fin.append (x i) w)).2
      let Fw : Set ℝ := ⋃ i : Fin N, frontier (Ui i)
      have hFw_fin : Fw.Finite := Set.finite_iUnion hFr_fin
      by_cases htF : t₀ ∈ Fw
      · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp htF
        have hFi₀_eq : frontier (Ui i₀) = {t : ℝ | Fin.snoc (Fin.append (x i₀) w) t ∈ Fset} := by
          rw [hUi_eq i₀]; ext t; simp [Fset]
        obtain ⟨k, hk_lt, hk_eq⟩ := (OMinimalStructure.nthElem_spec (hFr_fin i₀)).2.2 t₀ hi₀
        let r : Fin M := ⟨k, lt_of_lt_of_le hk_lt (hFr_le i₀)⟩
        have huD : Fin.append (x i₀) w ∈ Dr r := by
          change k < ({t : ℝ | Fin.snoc (Fin.append (x i₀) w) t ∈ Fset}).ncard; rwa [← hFi₀_eq]
        have hbr_eq : br r (Fin.append (x i₀) w) = t₀ := by
          simp only [br, huD, ↓reduceIte, OMinimalStructure.orderStat_apply, ← hFi₀_eq, hk_eq, r]
        refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_union.mpr (Or.inl ?_)⟩⟩))
        refine ProbabilityTheory.mem_tupleTrace_iff.mpr
          ⟨{y | 0 < g_at r (Fin.append y w)}, ⟨w, trivial, rfl⟩, fun i ↦ (hsθ i).trans ?_⟩
        change 0 < g (Fin.append (x i) θ) ↔ 0 < g_at r (Fin.append (xPair i₀ i) w)
        have hz_at : (0 < g_at r (Fin.append (xPair i₀ i) w)) ↔
            Fin.append (xPair i₀ i) w ∈ Aat r := by
          dsimp only [g_at]; by_cases hmemA : Fin.append (xPair i₀ i) w ∈ Aat r <;> simp [hmemA]
        rw [hz_at]; dsimp only [Aat, xPair, mapY0, mapY1, mapW]
        simp only [OMinimalStructure.splitLeft_append, OMinimalStructure.splitRight_append,
          hbr_eq, ← hθ_eq, huD, true_and, Set.mem_ofPred_eq]
      · let Lset : Set ℝ := {b ∈ Fw | b < t₀}
        have hL_fin : Lset.Finite := hFw_fin.subset fun _ hb ↦ hb.1
        by_cases hLne : Lset.Nonempty
        · let b : ℝ := hL_fin.toFinset.max' (hL_fin.toFinset_nonempty.mpr hLne)
          have hb_mem : b ∈ Lset := hL_fin.mem_toFinset.mp (Finset.max'_mem _ _)
          have hb_max : ∀ s ∈ Lset, s ≤ b :=
            fun s hs ↦ Finset.le_max' _ s (hL_fin.mem_toFinset.mpr hs)
          have hdisj_Ioc : ∀ i : Fin N, Disjoint (Set.Ioc b t₀) (frontier (Ui i)) := fun i ↦
            Set.disjoint_left.mpr fun s hs hsf ↦ by
              have hsFw : s ∈ Fw := Set.mem_iUnion.mpr ⟨i, hsf⟩
              have hslt : s < t₀ := lt_of_le_of_ne hs.2 fun heq ↦ htF (heq ▸ hsFw)
              exact not_lt_of_ge (hb_max s ⟨hsFw, hslt⟩) hs.1
          obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hb_mem.1
          have hFi₀_eq : frontier (Ui i₀) = {t : ℝ | Fin.snoc (Fin.append (x i₀) w) t ∈ Fset} := by
            rw [hUi_eq i₀]; ext t; simp [Fset]
          obtain ⟨k, hk_lt, hk_eq⟩ := (OMinimalStructure.nthElem_spec (hFr_fin i₀)).2.2 b hi₀
          let r : Fin M := ⟨k, lt_of_lt_of_le hk_lt (hFr_le i₀)⟩
          have huD : Fin.append (x i₀) w ∈ Dr r := by
            change k < ({t : ℝ | Fin.snoc (Fin.append (x i₀) w) t ∈ Fset}).ncard; rwa [← hFi₀_eq]
          have hbr_eq : br r (Fin.append (x i₀) w) = b := by
            simp only [br, huD, ↓reduceIte, OMinimalStructure.orderStat_apply, ← hFi₀_eq, hk_eq, r]
          refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_union.mpr (Or.inr ?_)⟩⟩))
          refine ProbabilityTheory.mem_tupleTrace_iff.mpr
            ⟨{y | 0 < g_right r (Fin.append y w)}, ⟨w, trivial, rfl⟩, fun i ↦ (hsθ i).trans ?_⟩
          change 0 < g (Fin.append (x i) θ) ↔ 0 < g_right r (Fin.append (xPair i₀ i) w)
          have hz_rt : (0 < g_right r (Fin.append (xPair i₀ i) w)) ↔
              Fin.append (xPair i₀ i) w ∈ Aright r := by
            dsimp only [g_right]
            by_cases hmemA : Fin.append (xPair i₀ i) w ∈ Aright r <;> simp [hmemA]
          rw [hz_rt, hθ_eq]; dsimp only [Aright, xPair, mapY0, mapY1, mapW]
          simp only [OMinimalStructure.splitLeft_append, OMinimalStructure.splitRight_append,
            hbr_eq, huD, true_and, Set.mem_ofPred_eq]
          change t₀ ∈ Ui i ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, b < t → t < b + δ → t ∈ Ui i
          have ht₀_Ioc : t₀ ∈ Set.Ioc b t₀ := ⟨hb_mem.2, le_rfl⟩
          refine ⟨fun ht₀U ↦ ⟨t₀ - b, sub_pos.mpr hb_mem.2, fun t hbt htd ↦
            (mem_iff_mem_of_isPreconnected_disjoint_frontier isPreconnected_Ioc
              (hdisj_Ioc i) ht₀_Ioc ⟨hbt, by linarith⟩).mp ht₀U⟩, ?_⟩
          rintro ⟨δ, hδ, hger⟩
          let t₁ : ℝ := b + min δ (t₀ - b) / 2
          have hmin_pos : 0 < min δ (t₀ - b) := lt_min hδ (sub_pos.mpr hb_mem.2)
          have ht₁_Ioc : t₁ ∈ Set.Ioc b t₀ :=
            ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith [min_le_right δ (t₀ - b)]⟩
          have ht₁_U : t₁ ∈ Ui i :=
            hger t₁ ht₁_Ioc.1 (by dsimp [t₁]; linarith [min_le_left δ (t₀ - b)])
          exact (mem_iff_mem_of_isPreconnected_disjoint_frontier isPreconnected_Ioc
            (hdisj_Ioc i) ht₁_Ioc ht₀_Ioc).mp ht₁_U
        · have hdisj_Iic : ∀ i : Fin N, Disjoint (Set.Iic t₀) (frontier (Ui i)) := fun i ↦
            Set.disjoint_left.mpr fun s hs hsf ↦ by
              have hsFw : s ∈ Fw := Set.mem_iUnion.mpr ⟨i, hsf⟩
              exact hLne ⟨s, hsFw, lt_of_le_of_ne hs fun heq ↦ htF (heq ▸ hsFw)⟩
          refine Finset.mem_union.mpr (Or.inl ?_)
          refine ProbabilityTheory.mem_tupleTrace_iff.mpr
            ⟨{y | 0 < g_neg (Fin.append y w)}, ⟨w, trivial, rfl⟩, fun i ↦ (hsθ i).trans ?_⟩
          change 0 < g (Fin.append (x i) θ) ↔ 0 < g_neg (Fin.append (x i) w)
          have hz_neg : (0 < g_neg (Fin.append (x i) w)) ↔ Fin.append (x i) w ∈ Aneg := by
            dsimp only [g_neg]; by_cases hmemA : Fin.append (x i) w ∈ Aneg <;> simp [hmemA]
          rw [hz_neg, hθ_eq]
          change t₀ ∈ Ui i ↔ ∃ B : ℝ, ∀ t : ℝ, t < B → Fin.snoc (Fin.append (x i) w) t ∈ Gpos
          have hmemU : ∀ t : ℝ, (Fin.snoc (Fin.append (x i) w) t ∈ Gpos) ↔ t ∈ Ui i :=
            fun t ↦ (Set.ext_iff.mp (hUi_eq i) t).symm
          simp only [hmemU]
          refine ⟨fun ht₀U ↦ ⟨t₀, fun t hlt ↦ (mem_iff_mem_of_isPreconnected_disjoint_frontier
            isPreconnected_Iic (hdisj_Iic i) le_rfl hlt.le).mp ht₀U⟩, ?_⟩
          rintro ⟨B, hB⟩
          let t₁ : ℝ := min B t₀ - 1
          have ht₁_Iic : t₁ ∈ Set.Iic t₀ := by
            change min B t₀ - 1 ≤ t₀; linarith [min_le_right B t₀]
          exact (mem_iff_mem_of_isPreconnected_disjoint_frontier isPreconnected_Iic
            (hdisj_Iic i) ht₁_Iic le_rfl).mp (hB t₁ (by dsimp [t₁]; linarith [min_le_left B t₀]))
    have hcard_le := Finset.card_le_card hsub
    have h1 : cover.card ≤
        (ProbabilityTheory.tupleTrace (thresholdSetFamilyUniv Set.univ g_neg) x).card +
        ∑ i₀ : Fin N, ∑ r : Fin M,
          ((ProbabilityTheory.tupleTrace (thresholdSetFamilyUniv Set.univ (g_at r))
              (xPair i₀)).card +
            (ProbabilityTheory.tupleTrace (thresholdSetFamilyUniv Set.univ (g_right r))
              (xPair i₀)).card) :=
      (Finset.card_union_le _ _).trans <| Nat.add_le_add_left
        (Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun i₀ _ ↦
          Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun r _ ↦ Finset.card_union_le _ _) _
    have hneg_le : (ProbabilityTheory.tupleTrace (thresholdSetFamilyUniv Set.univ g_neg) x).card ≤
        Cneg * N ^ (m + 1) := by
      rw [pow_succ]; exact (hCneg N hN x).trans <| by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (Cneg * N ^ m) hN
    have hsum_le :
        (∑ i₀ : Fin N, ∑ r : Fin M,
          ((ProbabilityTheory.tupleTrace (thresholdSetFamilyUniv Set.univ (g_at r))
              (xPair i₀)).card +
            (ProbabilityTheory.tupleTrace (thresholdSetFamilyUniv Set.univ (g_right r))
              (xPair i₀)).card)) ≤ (∑ r : Fin M, (Cat r + Cright r)) * N ^ (m + 1) := by
      calc _
        _ ≤ ∑ _i₀ : Fin N, ∑ r : Fin M, (Cat r * N ^ m + Cright r * N ^ m) :=
          Finset.sum_le_sum fun i₀ _ ↦ Finset.sum_le_sum fun r _ ↦
            Nat.add_le_add (hCat r N hN (xPair i₀)) (hCright r N hN (xPair i₀))
        _ = N * ∑ r : Fin M, (Cat r + Cright r) * N ^ m := by simp [Finset.sum_const, Nat.add_mul]
        _ = (∑ r : Fin M, (Cat r + Cright r)) * N ^ (m + 1) := by
          rw [← Finset.sum_mul, pow_succ]; ring
    exact hcard_le.trans (h1.trans ((Nat.add_le_add hneg_le hsum_le).trans_eq
      (Nat.add_mul _ _ _).symm))

private lemma exists_nat_bound_of_two_pow_le_poly (C : ℝ) (m : ℕ) :
    ∃ d : ℕ, ∀ N : ℕ, 1 ≤ N → (2 : ℝ) ^ N ≤ C * (N : ℝ) ^ m → N ≤ d := by
  let B : ℝ := C * ((m + 1).factorial : ℝ) / (Real.log 2) ^ (m + 1)
  refine ⟨⌊B⌋₊, fun N hN hle ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_pow : 0 < (Real.log 2) ^ (m + 1) := pow_pos hlog2 (m + 1)
  have hexp : Real.exp ((N : ℝ) * Real.log 2) = (2 : ℝ) ^ N := by
    rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
  have hpow := Real.pow_div_factorial_le_exp ((N : ℝ) * Real.log 2)
    (mul_nonneg (Nat.cast_nonneg N) hlog2.le) (m + 1)
  rw [hexp] at hpow
  have hfact_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hmul : ((N : ℝ) * Real.log 2) ^ (m + 1) ≤ C * (N : ℝ) ^ m * ((m + 1).factorial : ℝ) :=
    (div_le_iff₀ hfact_pos).mp (hpow.trans hle)
  have hNm_pos : (0 : ℝ) < (N : ℝ) ^ m :=
    pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))) m
  have hsplit : ((N : ℝ) * Real.log 2) ^ (m + 1) =
      (N : ℝ) ^ m * ((N : ℝ) * (Real.log 2) ^ (m + 1)) := by rw [mul_pow, pow_succ]; ring
  rw [hsplit] at hmul
  have hN_mul : (N : ℝ) * (Real.log 2) ^ (m + 1) ≤ C * ((m + 1).factorial : ℝ) :=
    le_of_mul_le_mul_left (by linarith) hNm_pos
  exact Nat.le_floor ((le_div_iff₀ hlog_pow).mpr hN_mul)

private lemma extendZeroOutside {S : OMinimalStructure} {k : ℕ} {U : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → ℝ} (hf : S.IsDefinableFun U f) :
    ∃ g : (Fin k → ℝ) → ℝ, S.IsDefinableFun Set.univ g ∧ Set.EqOn g f U := by
  classical
  let g : (Fin k → ℝ) → ℝ := fun z ↦ if z ∈ U then f z else 0
  have hglue := hf.glue (OMinimalStructure.IsDefinableFun.const
      (OMinimalStructure.IsDefinable.univ S k) 0) (h := g)
    (fun z hz ↦ by simp [g, hz]) (fun z hz ↦ by simp [g, hz.2])
  rw [Set.union_eq_right.mpr (Set.subset_univ U)] at hglue
  exact ⟨g, hglue, fun z hz ↦ by simp [g, hz]⟩

/-- **Polynomial sample-trace bound (`|ℱ*|_S| ≤ C N^m`) and finite VC dimension** for jointly
`S`-definable threshold classifier families on `Z × X ⊆ ℝ^n × ℝ^m`. -/
theorem exists_polynomial_trace_and_vcDim_bound {S : OMinimalStructure} {m n : ℕ}
    {Z : Set (Fin n → ℝ)} {X : Set (Fin m → ℝ)} {f : (Fin (n + m) → ℝ) → ℝ}
    (hf : S.IsDefinableFun (jointDomain Z X) f) :
    (∃ C : ℝ, 0 < C ∧
      (∀ (N : ℕ), 0 < N → ∀ x : Fin N → Z,
        ((ProbabilityTheory.tupleTrace (thresholdSetFamily Z X f) x).card : ℝ) ≤
          C * (N : ℝ) ^ m) ∧
      (∀ (N : ℕ), 0 < N → ∀ x : Fin N → Z,
        (ProbabilityTheory.evalSet (classifierFamily Z X f) x).Finite ∧
        ((ProbabilityTheory.evalSet (classifierFamily Z X f) x).ncard : ℝ) ≤
          C * (N : ℝ) ^ m) ∧
      (∀ (N : ℕ), 0 < N → ∀ A : Finset Z, A.card = N →
        ((ProbabilityTheory.evalSet (classifierFamily Z X f) (Subtype.val : ↥A → Z)).Finite ∧
          ((ProbabilityTheory.evalSet (classifierFamily Z X f)
            (Subtype.val : ↥A → Z)).ncard : ℝ) ≤ C * (N : ℝ) ^ m))) ∧
    (∃ d : ℕ, ProbabilityTheory.HasVCDimLe (thresholdSetFamily Z X f) d) ∧
    vcDim (thresholdSetFamily Z X f) < ⊤ := by
  obtain ⟨g, hg, hgf⟩ := extendZeroOutside hf
  obtain ⟨Cnat, hCnat_pos, hCnat⟩ := exists_polynomial_tupleTrace_bound_univ S m n g hg
  have htrace_sub : ∀ {N : ℕ} (x : Fin N → Z),
      ProbabilityTheory.tupleTrace (thresholdSetFamily Z X f) x ⊆
        ProbabilityTheory.tupleTrace (thresholdSetFamilyUniv Set.univ g) (fun i ↦ (x i).1) := by
    intro N x s hs
    obtain ⟨_, ⟨θ, hθX, rfl⟩, hsθ⟩ := ProbabilityTheory.mem_tupleTrace_iff.mp hs
    refine ProbabilityTheory.mem_tupleTrace_iff.mpr
      ⟨{y : Fin n → ℝ | 0 < g (Fin.append y θ)}, ⟨θ, trivial, rfl⟩, fun i ↦ (hsθ i).trans ?_⟩
    have hmemU : Fin.append (x i).1 θ ∈ jointDomain Z X :=
      append_mem_jointDomain_iff.mpr ⟨(x i).2, hθX⟩
    change 0 < f (Fin.append (x i).1 θ) ↔ 0 < g (Fin.append (x i).1 θ); rw [hgf hmemU]
  have htrace_bound : ∀ (N : ℕ), 0 < N → ∀ x : Fin N → Z,
      ((ProbabilityTheory.tupleTrace (thresholdSetFamily Z X f) x).card : ℝ) ≤
        (Cnat : ℝ) * (N : ℝ) ^ m := fun N hN x ↦ by
    exact_mod_cast (Finset.card_le_card (htrace_sub x)).trans (hCnat N hN (fun i ↦ (x i).1))
  have hCpos : (0 : ℝ) < (Cnat : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  obtain ⟨d, hd⟩ := exists_nat_bound_of_two_pow_le_poly (Cnat : ℝ) m
  have hvc : ProbabilityTheory.HasVCDimLe (thresholdSetFamily Z X f) d := by
    rw [ProbabilityTheory.hasVCDimLe_iff]
    intro A hAcard hshat
    let e : Fin (d + 1) ≃ ↥A := (A.equivFinOfCardEq hAcard).symm
    let x : Fin (d + 1) → Z := fun i ↦ (e i).1
    have hfull : ProbabilityTheory.tupleTrace (thresholdSetFamily Z X f) x = Finset.univ := by
      ext s; simp only [Finset.mem_univ, iff_true, ProbabilityTheory.mem_tupleTrace_iff]
      let T : Set Z := x '' (s : Set (Fin (d + 1)))
      have hTA : T ⊆ (A : Set Z) := by rintro _ ⟨i, _, rfl⟩; exact (e i).2
      obtain ⟨C, hC, hAC⟩ := ProbabilityTheory.shattersSet_iff.mp hshat hTA
      refine ⟨C, hC, fun i ↦ ?_⟩
      have h1 : x i ∈ (A : Set Z) ∩ C ↔ x i ∈ T := by rw [hAC]
      rw [Set.mem_inter_iff, iff_true_intro (Finset.mem_coe.mpr (e i).2), true_and] at h1
      refine ⟨fun his ↦ h1.mpr ⟨i, his, rfl⟩, fun hxiC ↦ ?_⟩
      obtain ⟨j, hjs, hji⟩ := h1.mp hxiC
      exact (e.injective (Subtype.ext hji)) ▸ hjs
    have hcard_eq : (ProbabilityTheory.tupleTrace (thresholdSetFamily Z X f) x).card =
        2 ^ (d + 1) := by simp [hfull]
    have h2pow : (2 : ℝ) ^ (d + 1) ≤ (Cnat : ℝ) * ((d + 1 : ℕ) : ℝ) ^ m := by
      have hb := htrace_bound (d + 1) (Nat.succ_pos d) x
      rwa [hcard_eq, Nat.cast_pow, Nat.cast_ofNat] at hb
    exact Nat.not_succ_le_self d (hd (d + 1) (Nat.succ_pos d) h2pow)
  refine ⟨⟨(Cnat : ℝ), hCpos, htrace_bound, fun N hN x ↦ ?_, fun N hN A hAcard ↦ ?_⟩,
    ⟨d, hvc⟩, vcDim_lt_top_iff.mpr ⟨d, hvc⟩⟩
  · obtain ⟨hfin, hnc⟩ := ncard_evalSet_indicatorClass (thresholdSetFamily Z X f) x
    exact ⟨hfin, by rw [classifierFamily_def, hnc]; exact htrace_bound N hN x⟩
  · let e : Fin N ≃ ↥A := (A.equivFinOfCardEq hAcard).symm
    obtain ⟨hfin, hnc⟩ := ncard_evalSet_indicatorClass (thresholdSetFamily Z X f)
      (Subtype.val : ↥A → Z)
    rw [← ProbabilityTheory.card_tupleTrace_comp_equiv (thresholdSetFamily Z X f) e] at hnc
    exact ⟨hfin, by rw [classifierFamily_def, hnc]; exact htrace_bound N hN (fun i ↦ (e i).1)⟩

/-- Ambient (`Z = Set.univ`) polynomial sample-trace bound and finite VC dimension for
`thresholdSetFamilyUniv X f` and `classifierFamilyUniv X f`. -/
theorem exists_polynomial_trace_and_vcDim_bound_univ {S : OMinimalStructure} {m n : ℕ}
    {X : Set (Fin m → ℝ)} {f : (Fin (n + m) → ℝ) → ℝ}
    (hf : S.IsDefinableFun (jointDomain Set.univ X) f) :
    (∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ x : Fin N → (Fin n → ℝ),
      ((ProbabilityTheory.tupleTrace (thresholdSetFamilyUniv X f) x).card : ℝ) ≤
        C * (N : ℝ) ^ m) ∧
    (∃ d : ℕ, ProbabilityTheory.HasVCDimLe (thresholdSetFamilyUniv X f) d) ∧
    vcDim (thresholdSetFamilyUniv X f) < ⊤ := by
  obtain ⟨⟨C, hC, htr, _, _⟩, ⟨d, hvc⟩, _⟩ := exists_polynomial_trace_and_vcDim_bound hf
  let topEquiv : (Fin n → ℝ) ≃ ↥(Set.univ : Set (Fin n → ℝ)) :=
    ⟨fun y ↦ ⟨y, trivial⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfam_eq : thresholdSetFamilyUniv X f =
      (fun D : Set ↥(Set.univ : Set (Fin n → ℝ)) ↦ topEquiv ⁻¹' D) ''
        thresholdSetFamily Set.univ X f := by
    ext Cset; simp only [mem_thresholdSetFamilyUniv_iff, Set.mem_image, mem_thresholdSetFamily_iff]
    exact ⟨fun ⟨θ, hθ, hEq⟩ ↦ ⟨{x | 0 < f (Fin.append x.1 θ)}, ⟨θ, hθ, rfl⟩, hEq⟩,
      fun ⟨_, ⟨θ, hθ, rfl⟩, hEq⟩ ↦ ⟨θ, hθ, hEq⟩⟩
  have hcard_eq : ∀ {N : ℕ} (x : Fin N → (Fin n → ℝ)),
      (ProbabilityTheory.tupleTrace (thresholdSetFamilyUniv X f) x).card =
        (ProbabilityTheory.tupleTrace (thresholdSetFamily Set.univ X f) (topEquiv ∘ x)).card := by
    intro N x; congr 1; ext s
    simp only [ProbabilityTheory.mem_tupleTrace_iff, mem_thresholdSetFamilyUniv_iff,
      mem_thresholdSetFamily_iff]
    exact ⟨fun ⟨_, ⟨θ, hθ, rfl⟩, hs⟩ ↦ ⟨_, ⟨θ, hθ, rfl⟩, hs⟩,
      fun ⟨_, ⟨θ, hθ, rfl⟩, hs⟩ ↦ ⟨_, ⟨θ, hθ, rfl⟩, hs⟩⟩
  have hvc_u : ProbabilityTheory.HasVCDimLe (thresholdSetFamilyUniv X f) d :=
    hfam_eq ▸ hasVCDimLe_preimage_of_injective topEquiv.injective hvc
  exact ⟨⟨C, hC, fun N hN x ↦ by rw [hcard_eq x]; exact htr N hN (topEquiv ∘ x)⟩,
    ⟨d, hvc_u⟩, vcDim_lt_top_iff.mpr ⟨d, hvc_u⟩⟩

/-- Existence of a finite VC dimension bound `HasVCDimLe (thresholdSetFamily Z X f) d` for any
jointly `S`-definable function `f` on `Z × X`. -/
theorem exists_hasVCDimLe_thresholdSetFamily {S : OMinimalStructure} {m n : ℕ}
    {Z : Set (Fin n → ℝ)} {X : Set (Fin m → ℝ)} {f : (Fin (n + m) → ℝ) → ℝ}
    (hf : S.IsDefinableFun (jointDomain Z X) f) :
    ∃ d : ℕ, ProbabilityTheory.HasVCDimLe (thresholdSetFamily Z X f) d := by
  exact (exists_polynomial_trace_and_vcDim_bound hf).2.1

/-- Finiteness `vcDim (thresholdSetFamily Z X f) < ⊤` for any jointly `S`-definable function `f`
on `Z × X`. -/
theorem vcDim_thresholdSetFamily_lt_top {S : OMinimalStructure} {m n : ℕ}
    {Z : Set (Fin n → ℝ)} {X : Set (Fin m → ℝ)} {f : (Fin (n + m) → ℝ) → ℝ}
    (hf : S.IsDefinableFun (jointDomain Z X) f) : vcDim (thresholdSetFamily Z X f) < ⊤ := by
  exact (exists_polynomial_trace_and_vcDim_bound hf).2.2

/-! ### 4. Complement Invariance and the One-Dimensional `2K` VC Refinement -/

/-- Shattering invariance under set complementation `compl '' 𝒞`. -/
theorem shattersSet_compl_iff {α : Type*} {𝒞 : Set (Set α)} {S : Set α} :
    ProbabilityTheory.ShattersSet (compl '' 𝒞) S ↔ ProbabilityTheory.ShattersSet 𝒞 S := by
  have imp : ∀ {𝒟 : Set (Set α)},
      ProbabilityTheory.ShattersSet 𝒟 S → ProbabilityTheory.ShattersSet (compl '' 𝒟) S := by
    intro 𝒟 h T hT
    obtain ⟨C, hC, hSC⟩ := ProbabilityTheory.shattersSet_iff.mp h (Set.sdiff_subset : S \ T ⊆ S)
    refine ⟨Cᶜ, ⟨C, hC, rfl⟩, Set.ext fun a ↦ ⟨fun ⟨haS, haCc⟩ ↦ by_contra fun haT ↦ ?_,
      fun haT ↦ ⟨hT haT, fun haC ↦ ?_⟩⟩⟩
    · have ha : a ∈ S \ T := ⟨haS, haT⟩; rw [← hSC] at ha; exact haCc ha.2
    · have ha : a ∈ S ∩ C := ⟨hT haT, haC⟩; rw [hSC] at ha; exact ha.2 haT
  refine ⟨fun h ↦ ?_, imp⟩
  have hcc : compl '' (compl '' 𝒞) = 𝒞 := by rw [Set.image_image]; simp [compl_compl]
  exact hcc ▸ imp h

/-- `HasVCDimLe` invariance under set complementation `compl '' 𝒞`. -/
theorem hasVCDimLe_compl_iff {α : Type*} {𝒞 : Set (Set α)} {d : ℕ} :
    ProbabilityTheory.HasVCDimLe (compl '' 𝒞) d ↔ ProbabilityTheory.HasVCDimLe 𝒞 d := by
  simp only [ProbabilityTheory.hasVCDimLe_iff, shattersSet_compl_iff]

/-- `vcDim` invariance under set complementation `compl '' 𝒞`. -/
theorem vcDim_compl_eq {α : Type*} (𝒞 : Set (Set α)) : vcDim (compl '' 𝒞) = vcDim 𝒞 := by
  exact eq_of_forall_le_natCast_iff fun _ ↦
    ProbabilityTheory.vcDim_le_iff_hasVCDimLe.trans
      (hasVCDimLe_compl_iff.trans ProbabilityTheory.vcDim_le_iff_hasVCDimLe.symm)

/-- Complementary non-positivity set family `\tilde{ℱ} = {{x ∈ Z | f(x, θ) ≤ 0} : θ ∈ X}`. -/
def nonposSetFamily {n m : ℕ} (Z : Set (Fin n → ℝ)) (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) : Set (Set Z) :=
  (fun θ : Fin m → ℝ ↦ {x : Z | f (Fin.append x.1 θ) ≤ 0}) '' X
lemma nonposSetFamily_def {n m : ℕ} (Z : Set (Fin n → ℝ)) (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) :
    nonposSetFamily Z X f = (fun θ : Fin m → ℝ ↦ {x : Z | f (Fin.append x.1 θ) ≤ 0}) '' X := by rfl

/-- `nonposSetFamily Z X f` is the elementwise complement family of `thresholdSetFamily Z X f`. -/
theorem compl_image_thresholdSetFamily {n m : ℕ} (Z : Set (Fin n → ℝ)) (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) : compl '' thresholdSetFamily Z X f = nonposSetFamily Z X f := by
  rw [thresholdSetFamily_def, nonposSetFamily_def, Set.image_image]
  exact Set.image_congr fun θ _ ↦ by ext x; simp

/-- `vcDim` equality `\mathrm{VCdim}(ℱ*) = \mathrm{VCdim}(\tilde{ℱ})` between strict-positivity
and non-positivity set families. -/
theorem vcDim_thresholdSetFamily_eq_nonposSetFamily {n m : ℕ} (Z : Set (Fin n → ℝ))
    (X : Set (Fin m → ℝ)) (f : (Fin (n + m) → ℝ) → ℝ) :
    vcDim (thresholdSetFamily Z X f) = vcDim (nonposSetFamily Z X f) := by
  rw [← compl_image_thresholdSetFamily, vcDim_compl_eq]

/-- **One-dimensional `2K` VC bound (preconnected union form)**: if `Z ⊆ ℝ^1` and for every
`θ ∈ X` the non-positivity fiber `{t ∈ ℝ | ![t] ∈ Z ∧ f(![t], θ) ≤ 0}` is a union of `K`
preconnected subsets of `ℝ`, then `thresholdSetFamily Z X f` has VC dimension at most `2 * K`. -/
theorem hasVCDimLe_thresholdSetFamily_one_of_isPreconnected_union {m K : ℕ}
    (Z : Set (Fin 1 → ℝ)) (X : Set (Fin m → ℝ)) (f : (Fin (1 + m) → ℝ) → ℝ)
    (hcomp : ∀ θ ∈ X, ∃ Sθ : Fin K → Set ℝ, (∀ k : Fin K, IsPreconnected (Sθ k)) ∧
      {t : ℝ | ![t] ∈ Z ∧ f (Fin.append ![t] θ) ≤ 0} = ⋃ k : Fin K, Sθ k) :
    ProbabilityTheory.HasVCDimLe (thresholdSetFamily Z X f) (2 * K) ∧
      vcDim (thresholdSetFamily Z X f) ≤ (2 * K : ℕ) := by
  suffices hvc : ProbabilityTheory.HasVCDimLe (thresholdSetFamily Z X f) (2 * K) from
    ⟨hvc, ProbabilityTheory.vcDim_le_iff_hasVCDimLe.mpr hvc⟩
  rw [← hasVCDimLe_compl_iff, compl_image_thresholdSetFamily, ProbabilityTheory.hasVCDimLe_iff]
  intro A hAcard hshat; classical
  have hvec1 : ∀ y : Fin 1 → ℝ, ![y 0] = y := fun y ↦ funext fun i ↦ by fin_cases i; rfl
  let φ : Z → ℝ := fun z ↦ z.1 0
  have hφ_inj : Function.Injective φ := fun z₁ z₂ h ↦ Subtype.ext <| by
    have h0 : z₁.1 0 = z₂.1 0 := h; rw [← hvec1 z₁.1, ← hvec1 z₂.1, h0]
  let B : Finset ℝ := A.image φ
  have hBcard : B.card = 2 * K + 1 := (Finset.card_image_of_injective A hφ_inj).trans hAcard
  let e : Fin (2 * K + 1) ≃o ↥B := B.orderIsoOfFin hBcard
  let xOrd : Fin (2 * K + 1) → Z := fun j ↦ (Finset.mem_image.mp (e j).2).choose
  have hxOrd_mem : ∀ j : Fin (2 * K + 1), xOrd j ∈ A :=
    fun j ↦ (Finset.mem_image.mp (e j).2).choose_spec.1
  have hxOrd_φ : ∀ j : Fin (2 * K + 1), φ (xOrd j) = (e j).1 :=
    fun j ↦ (Finset.mem_image.mp (e j).2).choose_spec.2
  let T : Set Z := (fun r : Fin (K + 1) ↦ xOrd ⟨2 * r.1, by omega⟩) '' Set.univ
  have hTA : T ⊆ (A : Set Z) := by rintro _ ⟨r, _, rfl⟩; exact hxOrd_mem _
  obtain ⟨_, ⟨θ, hθX, rfl⟩, hAT⟩ := ProbabilityTheory.shattersSet_iff.mp hshat hTA
  obtain ⟨Sθ, hSθ_pre, hSθ_eq⟩ := hcomp θ hθX
  have heven_in : ∀ r : Fin (K + 1), ∃ k : Fin K, (e ⟨2 * r.1, by omega⟩).1 ∈ Sθ k := fun r ↦ by
    have hmemT : xOrd ⟨2 * r.1, by omega⟩ ∈ T := ⟨r, trivial, rfl⟩
    rw [← hAT] at hmemT
    have ht_in : (e ⟨2 * r.1, by omega⟩).1 ∈ {t : ℝ | ![t] ∈ Z ∧ f (Fin.append ![t] θ) ≤ 0} := by
      rw [← hxOrd_φ ⟨2 * r.1, by omega⟩]
      change ![(xOrd ⟨2 * r.1, by omega⟩).1 0] ∈ Z ∧
        f (Fin.append ![(xOrd ⟨2 * r.1, by omega⟩).1 0] θ) ≤ 0
      rw [hvec1]; exact ⟨(xOrd _).2, hmemT.2⟩
    rwa [hSθ_eq, Set.mem_iUnion] at ht_in
  choose idx hidx using heven_in
  obtain ⟨r₁, r₂, hne, hidx_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx (by simp)
  obtain ⟨a, b, hab, hab_eq⟩ : ∃ a b : Fin (K + 1), a < b ∧ idx a = idx b := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨r₁, r₂, hlt, hidx_eq⟩
    · exact ⟨r₂, r₁, hgt, hidx_eq.symm⟩
  let jEven1 : Fin (2 * K + 1) := ⟨2 * a.1, by omega⟩
  let jOdd : Fin (2 * K + 1) := ⟨2 * a.1 + 1, by omega⟩
  let jEven2 : Fin (2 * K + 1) := ⟨2 * b.1, by omega⟩
  have hj1 : jEven1 < jOdd := Fin.lt_def.mpr (by dsimp [jEven1, jOdd]; omega)
  have hj2 : jOdd < jEven2 := Fin.lt_def.mpr <| by
    have : a.1 < b.1 := hab; dsimp [jOdd, jEven2]; omega
  have ht_mem_k : (e jOdd).1 ∈ Sθ (idx a) :=
    (hSθ_pre (idx a)).Icc_subset (hidx a) (hab_eq ▸ hidx b)
      ⟨(e.strictMono hj1).le, (e.strictMono hj2).le⟩
  have ht_union : (e jOdd).1 ∈ {t : ℝ | ![t] ∈ Z ∧ f (Fin.append ![t] θ) ≤ 0} := by
    rw [hSθ_eq]; exact Set.mem_iUnion.mpr ⟨idx a, ht_mem_k⟩
  have hodd_in_T : xOrd jOdd ∈ T := by
    rw [← hAT]; refine ⟨hxOrd_mem jOdd, ?_⟩
    have h1 : f (Fin.append ![(e jOdd).1] θ) ≤ 0 := ht_union.2
    rw [← hxOrd_φ jOdd] at h1
    change f (Fin.append ![(xOrd jOdd).1 0] θ) ≤ 0 at h1; rwa [hvec1] at h1
  obtain ⟨r, _, hr_eq⟩ := hodd_in_T; dsimp only at hr_eq
  have hjeq : (⟨2 * r.1, by omega⟩ : Fin (2 * K + 1)) = jOdd := by
    apply e.injective; apply Subtype.ext; rw [← hxOrd_φ, ← hxOrd_φ, hr_eq]
  have hval_eq : 2 * r.1 = 2 * a.1 + 1 := congrArg Fin.val hjeq
  omega

/-- **One-dimensional `2K` VC bound (convex interval union form)**: specialization of
`hasVCDimLe_thresholdSetFamily_one_of_isPreconnected_union` to unions of `K` convex subsets of `ℝ`.
-/
theorem hasVCDimLe_thresholdSetFamily_one_of_convex_union {m K : ℕ}
    (Z : Set (Fin 1 → ℝ)) (X : Set (Fin m → ℝ)) (f : (Fin (1 + m) → ℝ) → ℝ)
    (hconv : ∀ θ ∈ X, ∃ Sθ : Fin K → Set ℝ, (∀ k : Fin K, Convex ℝ (Sθ k)) ∧
      {t : ℝ | ![t] ∈ Z ∧ f (Fin.append ![t] θ) ≤ 0} = ⋃ k : Fin K, Sθ k) :
    ProbabilityTheory.HasVCDimLe (thresholdSetFamily Z X f) (2 * K) ∧
      vcDim (thresholdSetFamily Z X f) ≤ (2 * K : ℕ) := by
  exact hasVCDimLe_thresholdSetFamily_one_of_isPreconnected_union Z X f fun θ hθ ↦ by
    obtain ⟨Sθ, hS, hEq⟩ := hconv θ hθ; exact ⟨Sθ, fun k ↦ (hS k).isPreconnected, hEq⟩

/-- **One-dimensional `2K` VC bound (connected-component count form)**: if for every `θ ∈ X` the
non-positivity set `{t ∈ ℝ | ![t] ∈ Z ∧ f(![t], θ) ≤ 0}` has finitely many connected components,
at most `K` in number, then `thresholdSetFamily Z X f` has VC dimension at most `2 * K`. -/
theorem hasVCDimLe_thresholdSetFamily_one_of_ncard_components {m K : ℕ}
    (Z : Set (Fin 1 → ℝ)) (X : Set (Fin m → ℝ)) (f : (Fin (1 + m) → ℝ) → ℝ)
    (hcomp : ∀ θ ∈ X,
      let Aθ : Set ℝ := {t : ℝ | ![t] ∈ Z ∧ f (Fin.append ![t] θ) ≤ 0}
      (connectedComponentIn Aθ '' Aθ).Finite ∧ (connectedComponentIn Aθ '' Aθ).ncard ≤ K) :
    ProbabilityTheory.HasVCDimLe (thresholdSetFamily Z X f) (2 * K) ∧
      vcDim (thresholdSetFamily Z X f) ≤ (2 * K : ℕ) := by
  exact hasVCDimLe_thresholdSetFamily_one_of_isPreconnected_union Z X f fun θ hθ ↦
    exists_preconnected_union_of_ncard_le (hcomp θ hθ).1 (hcomp θ hθ).2

/-! ### 5. Subgraph Lifting, Pseudo-Dimension Reduction, and Fat-Shattering Bounds -/

/-- Lifted threshold set family `{{(x, r) ∈ Z × ℝ | 0 < f(x, θ) - r - γ} : θ ∈ X}` on `Z × ℝ`. -/
def liftedThresholdSetFamily {n m : ℕ} (Z : Set (Fin n → ℝ)) (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) (γ : ℝ) : Set (Set (Z × ℝ)) :=
  (fun θ : Fin m → ℝ ↦ {p : Z × ℝ | 0 < f (Fin.append p.1.1 θ) - p.2 - γ}) '' X
lemma liftedThresholdSetFamily_def {n m : ℕ} (Z : Set (Fin n → ℝ)) (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) (γ : ℝ) :
    liftedThresholdSetFamily Z X f γ =
      (fun θ : Fin m → ℝ ↦ {p : Z × ℝ | 0 < f (Fin.append p.1.1 θ) - p.2 - γ}) '' X := by rfl

/-- Membership characterization for `liftedThresholdSetFamily`. -/
@[simp] theorem mem_liftedThresholdSetFamily_iff {n m : ℕ} {Z : Set (Fin n → ℝ)}
    {X : Set (Fin m → ℝ)} {f : (Fin (n + m) → ℝ) → ℝ} {γ : ℝ} {C : Set (Z × ℝ)} :
    C ∈ liftedThresholdSetFamily Z X f γ ↔
      ∃ θ ∈ X, {p : Z × ℝ | 0 < f (Fin.append p.1.1 θ) - p.2 - γ} = C := by rfl

/-- Ambient lifted threshold set family `{{(x, r) ∈ ℝ^n × ℝ | 0 < f(x, θ) - r - γ} : θ ∈ X}` on
`ℝ^n × ℝ`. -/
def liftedThresholdSetFamilyUniv {n m : ℕ} (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) (γ : ℝ) : Set (Set ((Fin n → ℝ) × ℝ)) :=
  (fun θ : Fin m → ℝ ↦ {p : (Fin n → ℝ) × ℝ | 0 < f (Fin.append p.1 θ) - p.2 - γ}) '' X
lemma liftedThresholdSetFamilyUniv_def {n m : ℕ} (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) (γ : ℝ) :
    liftedThresholdSetFamilyUniv X f γ =
      (fun θ : Fin m → ℝ ↦ {p : (Fin n → ℝ) × ℝ | 0 < f (Fin.append p.1 θ) - p.2 - γ}) '' X := by
  rfl

/-- Membership characterization for `liftedThresholdSetFamilyUniv`. -/
@[simp] theorem mem_liftedThresholdSetFamilyUniv_iff {n m : ℕ} {X : Set (Fin m → ℝ)}
    {f : (Fin (n + m) → ℝ) → ℝ} {γ : ℝ} {C : Set ((Fin n → ℝ) × ℝ)} :
    C ∈ liftedThresholdSetFamilyUniv X f γ ↔
      ∃ θ ∈ X, {p : (Fin n → ℝ) × ℝ | 0 < f (Fin.append p.1 θ) - p.2 - γ} = C := by rfl

/-- Lifted `{0, 1}`-valued classifier family
`ℋ_γ = {(x, r) ∈ Z × ℝ ↦ I_{(0, ∞)}(f(x, θ) - r - γ) : θ ∈ X}` on `Z × ℝ`. -/
def liftedClassifierFamily {n m : ℕ} (Z : Set (Fin n → ℝ)) (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) (γ : ℝ) : Set (Z × ℝ → ℝ) :=
  ProbabilityTheory.indicatorClass (liftedThresholdSetFamily Z X f γ)
lemma liftedClassifierFamily_def {n m : ℕ} (Z : Set (Fin n → ℝ)) (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) (γ : ℝ) :
    liftedClassifierFamily Z X f γ =
      ProbabilityTheory.indicatorClass (liftedThresholdSetFamily Z X f γ) := by rfl

/-- Direct parameterization
`liftedClassifierFamily Z X f γ = {(x, r) ↦ posIndicator (f(x, θ) - r - γ) | θ ∈ X}`. -/
theorem liftedClassifierFamily_eq_image {n m : ℕ} (Z : Set (Fin n → ℝ)) (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) (γ : ℝ) :
    liftedClassifierFamily Z X f γ =
      (fun θ : Fin m → ℝ ↦ fun p : Z × ℝ ↦ posIndicator (f (Fin.append p.1.1 θ) - p.2 - γ)) '' X :=
  by
  rw [liftedClassifierFamily_def, ProbabilityTheory.indicatorClass_def,
    liftedThresholdSetFamily_def, Set.image_image]
  refine Set.image_congr fun θ _ ↦ ?_; ext p
  by_cases hp : 0 < f (Fin.append p.1.1 θ) - p.2 - γ
  · rw [posIndicator_of_pos hp, Set.indicator_of_mem hp, Pi.one_apply]
  · rw [posIndicator_of_nonpos (not_lt.mp hp), Set.indicator_of_notMem hp]

/-- At margin `γ = 0`, `liftedThresholdSetFamily Z X f 0` coincides with the strict subgraph class
`ProbabilityTheory.subgraphClass (realParamFamily Z X f)`. -/
theorem liftedThresholdSetFamily_zero_eq_subgraphClass {n m : ℕ} (Z : Set (Fin n → ℝ))
    (X : Set (Fin m → ℝ)) (f : (Fin (n + m) → ℝ) → ℝ) :
    liftedThresholdSetFamily Z X f 0 =
      ProbabilityTheory.subgraphClass (realParamFamily Z X f) := by
  rw [liftedThresholdSetFamily_def, ProbabilityTheory.subgraphClass_def, realParamFamily_def,
    Set.image_image]
  exact Set.image_congr fun θ _ ↦ by ext p; simp [ProbabilityTheory.subgraphSet_def, sub_pos]

/-- Ambient `γ = 0` identity matching `liftedThresholdSetFamilyUniv X f 0` with
`subgraphClass (realParamFamilyUniv X f)`. -/
theorem liftedThresholdSetFamilyUniv_zero_eq_subgraphClass {n m : ℕ}
    (X : Set (Fin m → ℝ)) (f : (Fin (n + m) → ℝ) → ℝ) :
    liftedThresholdSetFamilyUniv X f 0 =
      ProbabilityTheory.subgraphClass (realParamFamilyUniv X f) := by
  rw [liftedThresholdSetFamilyUniv_def, ProbabilityTheory.subgraphClass_def,
    realParamFamilyUniv_def, Set.image_image]
  exact Set.image_congr fun θ _ ↦ by ext p; simp [ProbabilityTheory.subgraphSet_def, sub_pos]

/-- Exact equivalence between `HasPseudoDimLe (realParamFamily Z X f) d` and
`HasVCDimLe (liftedThresholdSetFamily Z X f 0) d`. -/
theorem hasPseudoDimLe_realParamFamily_iff {n m d : ℕ} {Z : Set (Fin n → ℝ)}
    {X : Set (Fin m → ℝ)} {f : (Fin (n + m) → ℝ) → ℝ} :
    ProbabilityTheory.HasPseudoDimLe (realParamFamily Z X f) d ↔
      ProbabilityTheory.HasVCDimLe (liftedThresholdSetFamily Z X f 0) d := by
  rw [ProbabilityTheory.hasPseudoDimLe_def, ← liftedThresholdSetFamily_zero_eq_subgraphClass]

/-- Ambient equivalence between `HasPseudoDimLe (realParamFamilyUniv X f) d` and
`HasVCDimLe (liftedThresholdSetFamilyUniv X f 0) d`. -/
theorem hasPseudoDimLe_realParamFamilyUniv_iff {n m d : ℕ} {X : Set (Fin m → ℝ)}
    {f : (Fin (n + m) → ℝ) → ℝ} :
    ProbabilityTheory.HasPseudoDimLe (realParamFamilyUniv X f) d ↔
      ProbabilityTheory.HasVCDimLe (liftedThresholdSetFamilyUniv X f 0) d := by
  rw [ProbabilityTheory.hasPseudoDimLe_def, ← liftedThresholdSetFamilyUniv_zero_eq_subgraphClass]

/-- **Subgraph VC reduction**: Pollard's pseudo-dimension of `realParamFamily Z X f` equals the VC
dimension of the `0`-lifted threshold family `liftedThresholdSetFamily Z X f 0`. -/
theorem pseudoDim_realParamFamily_eq_vcDim {n m : ℕ} (Z : Set (Fin n → ℝ))
    (X : Set (Fin m → ℝ)) (f : (Fin (n + m) → ℝ) → ℝ) :
    ProbabilityTheory.pseudoDim (realParamFamily Z X f) =
      vcDim (liftedThresholdSetFamily Z X f 0) := by
  rw [vcDim, ProbabilityTheory.pseudoDim_eq_vcDim_subgraphClass,
    liftedThresholdSetFamily_zero_eq_subgraphClass]

/-- Ambient subgraph VC reduction
`pseudoDim (realParamFamilyUniv X f) = vcDim (liftedThresholdSetFamilyUniv X f 0)`. -/
theorem pseudoDim_realParamFamilyUniv_eq_vcDim {n m : ℕ}
    (X : Set (Fin m → ℝ)) (f : (Fin (n + m) → ℝ) → ℝ) :
    ProbabilityTheory.pseudoDim (realParamFamilyUniv X f) =
      vcDim (liftedThresholdSetFamilyUniv X f 0) := by
  rw [vcDim, ProbabilityTheory.pseudoDim_eq_vcDim_subgraphClass,
    liftedThresholdSetFamilyUniv_zero_eq_subgraphClass]

/-- Lower-bound characterization `(V : ℕ∞) ≤ pseudoDim (realParamFamilyUniv X f)` in terms of the
subgraph VC dimension `vcDim (liftedThresholdSetFamilyUniv X f 0)`. -/
theorem le_pseudoDim_realParamFamilyUniv_iff {n m : ℕ} (X : Set (Fin m → ℝ))
    (f : (Fin (n + m) → ℝ) → ℝ) (V : ℕ) :
    (V : ℕ∞) ≤ ProbabilityTheory.pseudoDim (realParamFamilyUniv X f) ↔
      (V : ℕ∞) ≤ vcDim (liftedThresholdSetFamilyUniv X f 0) := by
  rw [pseudoDim_realParamFamilyUniv_eq_vcDim]

/-- **Subgraph lifting comparison for fat-shattering and pseudo-dimension**: for every positive
margin `γ > 0`, `\mathrm{fat}_γ(ℱ) ≤ \mathrm{Pdim}(ℱ) ≤ \mathrm{VCdim}(ℋ_0)` (with equality on the
right, and matching `pseudoDim (liftedClassifierFamily Z X f 0)`). -/
theorem fatShatteringDim_le_pseudoDim_le_vcDim_lifted {n m : ℕ}
    (Z : Set (Fin n → ℝ)) (X : Set (Fin m → ℝ)) (f : (Fin (n + m) → ℝ) → ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    ProbabilityTheory.fatShatteringDim γ (realParamFamily Z X f) ≤
        ProbabilityTheory.pseudoDim (realParamFamily Z X f) ∧
      ProbabilityTheory.pseudoDim (realParamFamily Z X f) ≤
        vcDim (liftedThresholdSetFamily Z X f 0) ∧
      ProbabilityTheory.pseudoDim (liftedClassifierFamily Z X f 0) =
        vcDim (liftedThresholdSetFamily Z X f 0) := by
  exact ⟨ProbabilityTheory.fatShatteringDim_le_pseudoDim hγ,
    (pseudoDim_realParamFamily_eq_vcDim Z X f).le,
    pseudoDim_indicatorClass_eq_vcDim (liftedThresholdSetFamily Z X f 0)⟩

/-- **Finite VC dimension of lifted threshold classes for definable functions**: if `f` is
`S`-definable on `jointDomain Z X`, then for every `γ : ℝ`, `liftedThresholdSetFamily Z X f γ`
has finite VC dimension. -/
theorem exists_hasVCDimLe_liftedThresholdSetFamily {S : OMinimalStructure} {m n : ℕ}
    {Z : Set (Fin n → ℝ)} {X : Set (Fin m → ℝ)} {f : (Fin (n + m) → ℝ) → ℝ}
    (hf : S.IsDefinableFun (jointDomain Z X) f) (γ : ℝ) :
    ∃ d : ℕ, ProbabilityTheory.HasVCDimLe (liftedThresholdSetFamily Z X f γ) d := by
  obtain ⟨g, hg, hgf⟩ := extendZeroOutside hf
  let hU : S.IsDefinable (Set.univ : Set (Fin ((n + 1) + m) → ℝ)) :=
    OMinimalStructure.IsDefinable.univ S ((n + 1) + m)
  have hinitL : S.IsDefinableMap Set.univ
      (fun z : Fin ((n + 1) + m) → ℝ ↦ Fin.init (OMinimalStructure.splitLeft z)) :=
    ⟨hU, fun i ↦ OMinimalStructure.IsDefinableFun.proj hU (Fin.castAdd m i.castSucc)⟩
  have hsplitR : S.IsDefinableMap Set.univ
      (OMinimalStructure.splitRight : (Fin ((n + 1) + m) → ℝ) → (Fin m → ℝ)) :=
    isDefinableMap_splitRight S hU
  have hg_comp := hg.comp_map (isDefinableMap_finAppend hinitL hsplitR) (fun _ _ ↦ trivial)
  have hr_proj := OMinimalStructure.IsDefinableFun.proj hU (Fin.castAdd m (Fin.last n))
  let glift : (Fin ((n + 1) + m) → ℝ) → ℝ := fun z ↦
    g (Fin.append (Fin.init (OMinimalStructure.splitLeft z)) (OMinimalStructure.splitRight z)) -
      OMinimalStructure.splitLeft z (Fin.last n) - γ
  have hglift : S.IsDefinableFun (jointDomain Set.univ Set.univ) glift := by
    rw [jointDomain_univ_univ]
    exact (hg_comp.sub hr_proj).sub (OMinimalStructure.IsDefinableFun.const hU γ)
  obtain ⟨_, ⟨d, hvc⟩, _⟩ := exists_polynomial_trace_and_vcDim_bound_univ hglift
  let φ : Z × ℝ → (Fin (n + 1) → ℝ) := fun p ↦ Fin.snoc p.1.1 p.2
  have hφ_inj : Function.Injective φ := fun p₁ p₂ h ↦ by
    have h1 : p₁.1.1 = p₂.1.1 := by simpa [φ] using congrArg Fin.init h
    have h2 : p₁.2 = p₂.2 := by
      simpa [φ] using congrArg (fun v : Fin (n + 1) → ℝ ↦ v (Fin.last n)) h
    exact Prod.ext (Subtype.ext h1) h2
  have hsub : liftedThresholdSetFamily Z X f γ ⊆
      (fun D : Set (Fin (n + 1) → ℝ) ↦ φ ⁻¹' D) '' thresholdSetFamilyUniv Set.univ glift := by
    rintro _ ⟨θ, hθX, rfl⟩
    refine ⟨{y | 0 < glift (Fin.append y θ)}, ⟨θ, trivial, rfl⟩, Set.ext fun p ↦ ?_⟩
    have hmem : Fin.append p.1.1 θ ∈ jointDomain Z X := append_mem_jointDomain_iff.mpr ⟨p.1.2, hθX⟩
    simp [glift, φ, hgf hmem]
  exact ⟨d, (hasVCDimLe_preimage_of_injective hφ_inj hvc).mono_left hsub⟩

/-- **Finite pseudo-dimension of jointly definable parametric scalar families** on `Z × X`. -/
theorem exists_hasPseudoDimLe_realParamFamily {S : OMinimalStructure} {m n : ℕ}
    {Z : Set (Fin n → ℝ)} {X : Set (Fin m → ℝ)} {f : (Fin (n + m) → ℝ) → ℝ}
    (hf : S.IsDefinableFun (jointDomain Z X) f) :
    ∃ d : ℕ, ProbabilityTheory.HasPseudoDimLe (realParamFamily Z X f) d := by
  obtain ⟨d, hd⟩ := exists_hasVCDimLe_liftedThresholdSetFamily hf 0
  exact ⟨d, hasPseudoDimLe_realParamFamily_iff.mpr hd⟩

/-- **Ambient (`Z = Set.univ`) finite pseudo-dimension** of `realParamFamilyUniv X f`. -/
theorem exists_hasPseudoDimLe_realParamFamilyUniv {S : OMinimalStructure} {m n : ℕ}
    {X : Set (Fin m → ℝ)} {f : (Fin (n + m) → ℝ) → ℝ}
    (hf : S.IsDefinableFun (jointDomain Set.univ X) f) :
    ∃ d : ℕ, ProbabilityTheory.HasPseudoDimLe (realParamFamilyUniv X f) d := by
  obtain ⟨d, hd⟩ := exists_hasPseudoDimLe_realParamFamily (Z := Set.univ) hf
  let topProdEquiv : (Fin n → ℝ) × ℝ ≃ ↥(Set.univ : Set (Fin n → ℝ)) × ℝ :=
    ⟨fun p ↦ (⟨p.1, trivial⟩, p.2), fun p ↦ (p.1.1, p.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsub : liftedThresholdSetFamilyUniv X f 0 ⊆
      (fun D : Set (↥(Set.univ : Set (Fin n → ℝ)) × ℝ) ↦ topProdEquiv ⁻¹' D) ''
        liftedThresholdSetFamily Set.univ X f 0 := by
    rintro Cset ⟨θ, hθ, rfl⟩
    exact ⟨{p | 0 < f (Fin.append p.1.1 θ) - p.2 - 0}, ⟨θ, hθ, rfl⟩, rfl⟩
  exact ⟨d, hasPseudoDimLe_realParamFamilyUniv_iff.mpr
    ((hasVCDimLe_preimage_of_injective topProdEquiv.injective
      (hasPseudoDimLe_realParamFamily_iff.mp hd)).mono_left hsub)⟩

/-- Finiteness `pseudoDim (realParamFamily Z X f) < ⊤` for jointly `S`-definable `f`. -/
theorem pseudoDim_realParamFamily_lt_top {S : OMinimalStructure} {m n : ℕ}
    {Z : Set (Fin n → ℝ)} {X : Set (Fin m → ℝ)} {f : (Fin (n + m) → ℝ) → ℝ}
    (hf : S.IsDefinableFun (jointDomain Z X) f) :
    ProbabilityTheory.pseudoDim (realParamFamily Z X f) < ⊤ := by
  obtain ⟨d, hd⟩ := exists_hasPseudoDimLe_realParamFamily hf
  exact lt_of_le_of_lt (ProbabilityTheory.pseudoDim_le_iff_hasPseudoDimLe.mpr hd)
    (WithTop.coe_lt_top d)

/-- Finiteness `fatShatteringDim γ (realParamFamily Z X f) < ⊤` at every margin `γ > 0` for
jointly `S`-definable `f`. -/
theorem fatShatteringDim_realParamFamily_lt_top {S : OMinimalStructure} {m n : ℕ}
    {Z : Set (Fin n → ℝ)} {X : Set (Fin m → ℝ)} {f : (Fin (n + m) → ℝ) → ℝ}
    (hf : S.IsDefinableFun (jointDomain Z X) f) {γ : ℝ} (hγ : 0 < γ) :
    ProbabilityTheory.fatShatteringDim γ (realParamFamily Z X f) < ⊤ := by
  exact lt_of_le_of_lt (ProbabilityTheory.fatShatteringDim_le_pseudoDim hγ)
    (pseudoDim_realParamFamily_lt_top hf)

end Papers.arxiv_2605_07097
