module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selim Gatti, "Assessing model calibration
   with boosting trees", arXiv:2606.08084v2, https://arxiv.org/abs/2606.08084. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08084.Calibration
public import Papers.arxiv_2606_08084.AutoCalibration
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Toy Example Separating Strong Calibration and Auto-Calibration

Formalization of the three-point covariate space example from Section 2.3 of Selim Gatti,
*Assessing model calibration with boosting trees* (`arXiv:2606.08084v2`, 2026), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2606_08084.Covariate`: three-element discrete covariate space `{A, B, C}`.
* `Papers.arxiv_2606_08084.toyMuStar`, `Papers.arxiv_2606_08084.toyMuStar_def`,
  `Papers.arxiv_2606_08084.toyMuHat₁`, `Papers.arxiv_2606_08084.toyMuHat₁_def`,
  `Papers.arxiv_2606_08084.toyMuHat₂`, `Papers.arxiv_2606_08084.toyMuHat₂_def`: the true
  conditional mean `μ*` and two candidate predictors `μ̂₁`, `μ̂₂`.
* `Papers.arxiv_2606_08084.surjective_of_toyProbs`,
  `Papers.arxiv_2606_08084.toy_setIntegral_Y_B`,
  `Papers.arxiv_2606_08084.toy_setIntegral_muHat₁_B`,
  `Papers.arxiv_2606_08084.toy_setIntegral_muHat₂_B`,
  `Papers.arxiv_2606_08084.not_isCalibrated_toyMuHat₁`,
  `Papers.arxiv_2606_08084.not_isCalibrated_toyMuHat₂`,
  `Papers.arxiv_2606_08084.toy_isCalibrated_iff_eq`: failure of strong calibration for `μ̂₁`
  and `μ̂₂` on `{X = B}` and uniqueness of `μ*` as the strongly calibrated regression function.
* `Papers.arxiv_2606_08084.measurableSet_comap_X_iff`,
  `Papers.arxiv_2606_08084.measurableSet_comap_toyMuHat₁_iff`,
  `Papers.arxiv_2606_08084.measurableSet_comap_toyMuHat₂_iff`,
  `Papers.arxiv_2606_08084.isAutoCalibrated_toyMuHat₁`,
  `Papers.arxiv_2606_08084.isAutoCalibrated_toyMuHat₂`: explicit descriptions and strict
  coarsening of `σ(μ̂₁(X))` and `σ(μ̂₂(X))` relative to `σ(X)`, and auto-calibration of both
  `μ̂₁` and `μ̂₂`.
* `Papers.arxiv_2606_08084.toyMeasure`, `Papers.arxiv_2606_08084.toyMeasure_def`,
  `Papers.arxiv_2606_08084.toyExample_witness`: concrete probability space witness on
  `Covariate` jointly satisfying all hypotheses and conclusions.

## Source correspondence

* Example 2.5 (`Manuscript.tex:299-362`): entire module.

## Formalization notes

None in this module; formalizes under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2606_08084

/-! ### Three-element feature space and candidate predictors -/

section FeatureSpace

/-- Three-element feature space `{A, B, C}`. -/
inductive Covariate : Type
  /-- First covariate category `A`. -/
  | A
  /-- Second covariate category `B`. -/
  | B
  /-- Third covariate category `C`. -/
  | C
  deriving DecidableEq, Repr

instance : Fintype Covariate :=
  ⟨{.A, .B, .C}, fun x ↦ by cases x <;> simp⟩

/-- `Covariate` has cardinality `3`. -/
theorem fintype_card_covariate : Fintype.card Covariate = 3 := by
  decide

instance : MeasurableSpace Covariate := ⊤

instance : MeasurableSingletonClass Covariate := ⟨fun _ ↦ trivial⟩

/-- The discrete measurable space on `Covariate` equals `⊤`. -/
theorem measurableSpace_covariate_eq_top :
    (inferInstance : MeasurableSpace Covariate) = ⊤ := by
  rfl

/-- The true conditional mean `μ*` taking values `2, 6, 10` on `A, B, C`. -/
def toyMuStar : Covariate → ℝ
  | .A => 2
  | .B => 6
  | .C => 10

/-- Definitional unfolding of `toyMuStar`. -/
theorem toyMuStar_def :
    toyMuStar = fun x ↦ match x with | .A => 2 | .B => 6 | .C => 10 := by
  rfl

/-- Pointwise expansion of `toyMuStar`. -/
theorem toyMuStar_apply (x : Covariate) :
    toyMuStar x = match x with | .A => 2 | .B => 6 | .C => 10 := by
  cases x <;> rfl

/-- Value of `toyMuStar` at `A`. -/
@[simp, grind =]
theorem toyMuStar_A : toyMuStar .A = 2 := by
  rfl

/-- Value of `toyMuStar` at `B`. -/
@[simp, grind =]
theorem toyMuStar_B : toyMuStar .B = 6 := by
  rfl

/-- Value of `toyMuStar` at `C`. -/
@[simp, grind =]
theorem toyMuStar_C : toyMuStar .C = 10 := by
  rfl

/-- Measurability of `toyMuStar`. -/
@[fun_prop]
theorem measurable_toyMuStar : Measurable toyMuStar :=
  .of_discrete

/-- The first candidate regression function `μ̂₁` taking values `2, 8, 8` on `A, B, C`. -/
def toyMuHat₁ : Covariate → ℝ
  | .A => 2
  | .B => 8
  | .C => 8

/-- Definitional unfolding of `toyMuHat₁`. -/
theorem toyMuHat₁_def :
    toyMuHat₁ = fun x ↦ match x with | .A => 2 | .B => 8 | .C => 8 := by
  rfl

/-- Pointwise expansion of `toyMuHat₁`. -/
theorem toyMuHat₁_apply (x : Covariate) :
    toyMuHat₁ x = match x with | .A => 2 | .B => 8 | .C => 8 := by
  cases x <;> rfl

/-- Value of `toyMuHat₁` at `A`. -/
@[simp, grind =]
theorem toyMuHat₁_A : toyMuHat₁ .A = 2 := by
  rfl

/-- Value of `toyMuHat₁` at `B`. -/
@[simp, grind =]
theorem toyMuHat₁_B : toyMuHat₁ .B = 8 := by
  rfl

/-- Value of `toyMuHat₁` at `C`. -/
@[simp, grind =]
theorem toyMuHat₁_C : toyMuHat₁ .C = 8 := by
  rfl

/-- Measurability of `toyMuHat₁`. -/
@[fun_prop]
theorem measurable_toyMuHat₁ : Measurable toyMuHat₁ :=
  .of_discrete

/-- The second candidate regression function `μ̂₂`, constant equal to `5`. -/
def toyMuHat₂ : Covariate → ℝ
  | .A => 5
  | .B => 5
  | .C => 5

/-- Definitional unfolding of `toyMuHat₂`. -/
theorem toyMuHat₂_def : toyMuHat₂ = fun _ ↦ (5 : ℝ) := by
  funext x
  cases x <;> rfl

/-- Pointwise evaluation of `toyMuHat₂`. -/
@[simp, grind =]
theorem toyMuHat₂_apply (x : Covariate) : toyMuHat₂ x = 5 := by
  cases x <;> rfl

/-- Measurability of `toyMuHat₂`. -/
@[fun_prop]
theorem measurable_toyMuHat₂ : Measurable toyMuHat₂ :=
  .of_discrete

end FeatureSpace

/-! ### Generated `σ`-algebras `σ(X)`, `σ(μ̂₁(X))`, and `σ(μ̂₂(X))` -/

section GeneratedSigmaAlgebras

variable {Ω : Type*}

/-- A subset of `Ω` is `σ(X)`-measurable iff it is a preimage `X ⁻¹' T`. -/
theorem measurableSet_comap_X_iff (X : Ω → Covariate) (S : Set Ω) :
    MeasurableSet[MeasurableSpace.comap X inferInstance] S ↔ ∃ T : Set Covariate, S = X ⁻¹' T := by
  constructor
  · rintro ⟨T, _, rfl⟩
    exact ⟨T, rfl⟩
  · rintro ⟨T, rfl⟩
    exact ⟨T, trivial, rfl⟩

/-- Explicit eight-set listing of `σ(X)`. -/
theorem measurableSet_comap_X_mem_iff (X : Ω → Covariate) (S : Set Ω) :
    MeasurableSet[MeasurableSpace.comap X inferInstance] S ↔
      S = ∅ ∨ S = X ⁻¹' {.A} ∨ S = X ⁻¹' {.B} ∨ S = X ⁻¹' {.C} ∨
        S = X ⁻¹' {.A, .B} ∨ S = X ⁻¹' {.A, .C} ∨ S = X ⁻¹' {.B, .C} ∨ S = Set.univ := by
  rw [measurableSet_comap_X_iff]
  constructor
  · rintro ⟨T, rfl⟩
    by_cases hA : .A ∈ T <;> by_cases hB : .B ∈ T <;> by_cases hC : .C ∈ T
    · right; right; right; right; right; right; right
      have hT : T = Set.univ := by ext x; cases x <;> simp [hA, hB, hC]
      rw [hT, Set.preimage_univ]
    · right; right; right; right; left
      congr 1; ext x; cases x <;> simp [hA, hB, hC]
    · right; right; right; right; right; left
      congr 1; ext x; cases x <;> simp [hA, hB, hC]
    · right; left
      congr 1; ext x; cases x <;> simp [hA, hB, hC]
    · right; right; right; right; right; right; left
      congr 1; ext x; cases x <;> simp [hA, hB, hC]
    · right; right; left
      congr 1; ext x; cases x <;> simp [hA, hB, hC]
    · right; right; right; left
      congr 1; ext x; cases x <;> simp [hA, hB, hC]
    · left
      have hT : T = ∅ := by ext x; cases x <;> simp [hA, hB, hC]
      rw [hT, Set.preimage_empty]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨∅, rfl⟩
    · exact ⟨{.A}, rfl⟩
    · exact ⟨{.B}, rfl⟩
    · exact ⟨{.C}, rfl⟩
    · exact ⟨{.A, .B}, rfl⟩
    · exact ⟨{.A, .C}, rfl⟩
    · exact ⟨{.B, .C}, rfl⟩
    · exact ⟨Set.univ, rfl⟩

/-- When `X` is surjective, `σ(X)` contains exactly `8` measurable sets. -/
theorem card_measurableSet_comap_X {X : Ω → Covariate} (hsurj : Function.Surjective X) :
    Nat.card {S : Set Ω | MeasurableSet[MeasurableSpace.comap X inferInstance] S} = 8 := by
  classical
  have hset :
      {S : Set Ω | MeasurableSet[MeasurableSpace.comap X inferInstance] S} =
        Set.range (Set.preimage X) := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    rw [measurableSet_comap_X_iff]
    exact ⟨fun ⟨T, hT⟩ ↦ ⟨T, hT.symm⟩, fun ⟨T, hT⟩ ↦ ⟨T, hT.symm⟩⟩
  rw [hset, Nat.card_range_of_injective (Set.preimage_injective.mpr hsurj),
    Nat.card_eq_fintype_card, Fintype.card_set, fintype_card_covariate]
  norm_num

/-- Explicit characterization of `σ(toyMuHat₁ ∘ X)` as `{∅, X ⁻¹' {A}, X ⁻¹' {B, C}, univ}`. -/
theorem measurableSet_comap_toyMuHat₁_iff (X : Ω → Covariate) (S : Set Ω) :
    MeasurableSet[MeasurableSpace.comap (toyMuHat₁ ∘ X) inferInstance] S ↔
      S ∈ ({∅, X ⁻¹' {.A}, X ⁻¹' {.B, .C}, Set.univ} : Set (Set Ω)) := by
  constructor
  · rintro ⟨B, _, rfl⟩
    by_cases h2 : (2 : ℝ) ∈ B <;> by_cases h8 : (8 : ℝ) ∈ B
    · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr ?_)))
      ext ω; cases hω : X ω <;> simp [toyMuHat₁_apply, hω, h2, h8]
    · refine Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (.inl ?_))
      ext ω; cases hω : X ω <;> simp [toyMuHat₁_apply, hω, h2, h8]
    · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_iff.mpr (.inl ?_)))
      ext ω; cases hω : X ω <;> simp [toyMuHat₁_apply, hω, h2, h8]
    · refine Set.mem_insert_iff.mpr (.inl ?_)
      ext ω; cases hω : X ω <;> simp [toyMuHat₁_apply, hω, h2, h8]
  · intro hS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · refine ⟨∅, MeasurableSet.empty, by ext ω; simp⟩
    · refine ⟨{2}, measurableSet_singleton 2, ?_⟩
      ext ω; cases hω : X ω <;> simp [toyMuHat₁_apply, hω]
    · refine ⟨{8}, measurableSet_singleton 8, ?_⟩
      ext ω; cases hω : X ω <;> simp [toyMuHat₁_apply, hω]
    · refine ⟨Set.univ, MeasurableSet.univ, by ext ω; simp⟩

/-- When `X` is surjective, `σ(toyMuHat₁ ∘ X)` contains exactly `4` measurable sets. -/
theorem card_measurableSet_comap_toyMuHat₁ {X : Ω → Covariate} (hsurj : Function.Surjective X) :
    Nat.card {S : Set Ω | MeasurableSet[MeasurableSpace.comap (toyMuHat₁ ∘ X) inferInstance] S} =
      4 := by
  classical
  obtain ⟨ωA, hωA⟩ := hsurj .A
  obtain ⟨ωB, hωB⟩ := hsurj .B
  have h1 : (∅ : Set Ω) ≠ X ⁻¹' {.A} := fun h ↦ by
    have : ωA ∈ (∅ : Set Ω) := h ▸ (by simp [hωA])
    exact this
  have h2 : (∅ : Set Ω) ≠ X ⁻¹' {.B, .C} := fun h ↦ by
    have : ωB ∈ (∅ : Set Ω) := h ▸ (by simp [hωB])
    exact this
  have h3 : (∅ : Set Ω) ≠ Set.univ := fun h ↦ by
    have : ωA ∈ (∅ : Set Ω) := h ▸ Set.mem_univ ωA
    exact this
  have h4 : X ⁻¹' {.A} ≠ X ⁻¹' {.B, .C} := fun h ↦ by
    have : ωA ∈ X ⁻¹' {.B, .C} := h ▸ (by simp [hωA])
    simp [hωA] at this
  have h5 : X ⁻¹' {.A} ≠ Set.univ := fun h ↦ by
    have : ωB ∈ X ⁻¹' {.A} := h ▸ Set.mem_univ ωB
    simp [hωB] at this
  have h6 : X ⁻¹' {.B, .C} ≠ Set.univ := fun h ↦ by
    have : ωA ∈ X ⁻¹' {.B, .C} := h ▸ Set.mem_univ ωA
    simp [hωA] at this
  let toFun :
      {S : Set Ω | MeasurableSet[MeasurableSpace.comap (toyMuHat₁ ∘ X) inferInstance] S} → Fin 4 :=
    fun S ↦
      if S.1 = ∅ then 0
      else if S.1 = X ⁻¹' {.A} then 1
      else if S.1 = X ⁻¹' {.B, .C} then 2
      else 3
  let invFun : Fin 4 →
      {S : Set Ω | MeasurableSet[MeasurableSpace.comap (toyMuHat₁ ∘ X) inferInstance] S}
    | 0 => ⟨∅, (measurableSet_comap_toyMuHat₁_iff X ∅).mpr (by simp)⟩
    | 1 => ⟨X ⁻¹' {.A}, (measurableSet_comap_toyMuHat₁_iff X _).mpr (by simp)⟩
    | 2 => ⟨X ⁻¹' {.B, .C}, (measurableSet_comap_toyMuHat₁_iff X _).mpr (by simp)⟩
    | 3 => ⟨Set.univ, (measurableSet_comap_toyMuHat₁_iff X _).mpr (by simp)⟩
  refine Nat.card_eq_of_equiv_fin ⟨toFun, invFun, ?_, ?_⟩
  · rintro ⟨S, hS⟩
    have hmem := (measurableSet_comap_toyMuHat₁_iff X S).mp hS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · apply Subtype.ext; simp [toFun, invFun]
    · apply Subtype.ext; simp [toFun, invFun, h1.symm]
    · apply Subtype.ext; simp [toFun, invFun, h2.symm, h4.symm]
    · apply Subtype.ext; simp [toFun, invFun, h3.symm, h5.symm, h6.symm]
  · intro i
    fin_cases i
    · simp [toFun, invFun]
    · simp [toFun, invFun, h1.symm]
    · simp [toFun, invFun, h2.symm, h4.symm]
    · simp [toFun, invFun, h3.symm, h5.symm, h6.symm]

/-- When `X` is surjective, `σ(toyMuHat₁ ∘ X)` is strictly coarser than `σ(X)`. -/
theorem comap_toyMuHat₁_lt_comap_X {X : Ω → Covariate} (hsurj : Function.Surjective X) :
    MeasurableSpace.comap (toyMuHat₁ ∘ X) inferInstance <
      MeasurableSpace.comap X inferInstance := by
  refine lt_of_le_not_ge (comap_comp_le measurable_toyMuHat₁) ?_
  intro hge
  have hB_meas : MeasurableSet[MeasurableSpace.comap X inferInstance] (X ⁻¹' {Covariate.B}) :=
    ⟨{Covariate.B}, measurableSet_singleton Covariate.B, rfl⟩
  have hmem := (measurableSet_comap_toyMuHat₁_iff X _).mp (hge _ hB_meas)
  obtain ⟨ωA, hωA⟩ := hsurj .A
  obtain ⟨ωB, hωB⟩ := hsurj .B
  obtain ⟨ωC, hωC⟩ := hsurj .C
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h
  · have : ωB ∈ (∅ : Set Ω) := h ▸ (by simp [hωB])
    exact this
  · have : ωB ∈ X ⁻¹' {.A} := h ▸ (by simp [hωB])
    simp [hωB] at this
  · have : ωC ∈ X ⁻¹' {Covariate.B} := h.symm ▸ (by simp [hωC])
    simp [hωC] at this
  · have : ωA ∈ X ⁻¹' {Covariate.B} := h.symm ▸ Set.mem_univ ωA
    simp [hωA] at this

/-- Explicit characterization of `σ(toyMuHat₂ ∘ X)` as `{∅, univ}`. -/
theorem measurableSet_comap_toyMuHat₂_iff (X : Ω → Covariate) (S : Set Ω) :
    MeasurableSet[MeasurableSpace.comap (toyMuHat₂ ∘ X) inferInstance] S ↔
      S ∈ ({∅, Set.univ} : Set (Set Ω)) := by
  constructor
  · rintro ⟨B, _, rfl⟩
    by_cases h5 : (5 : ℝ) ∈ B
    · refine Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr ?_)
      ext ω; simp [toyMuHat₂_apply, h5]
    · refine Set.mem_insert_iff.mpr (.inl ?_)
      ext ω; simp [toyMuHat₂_apply, h5]
  · intro hS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
    rcases hS with rfl | rfl
    · refine ⟨∅, MeasurableSet.empty, by ext ω; simp⟩
    · refine ⟨Set.univ, MeasurableSet.univ, by ext ω; simp⟩

/-- On any nonempty space `Ω`, `σ(toyMuHat₂ ∘ X)` contains exactly `2` measurable sets. -/
theorem card_measurableSet_comap_toyMuHat₂ [Nonempty Ω] (X : Ω → Covariate) :
    Nat.card {S : Set Ω | MeasurableSet[MeasurableSpace.comap (toyMuHat₂ ∘ X) inferInstance] S} =
      2 := by
  classical
  have hne : (∅ : Set Ω) ≠ Set.univ := Set.empty_ne_univ
  let toFun :
      {S : Set Ω | MeasurableSet[MeasurableSpace.comap (toyMuHat₂ ∘ X) inferInstance] S} → Fin 2 :=
    fun S ↦ if S.1 = ∅ then 0 else 1
  let invFun : Fin 2 →
      {S : Set Ω | MeasurableSet[MeasurableSpace.comap (toyMuHat₂ ∘ X) inferInstance] S}
    | 0 => ⟨∅, (measurableSet_comap_toyMuHat₂_iff X ∅).mpr (by simp)⟩
    | 1 => ⟨Set.univ, (measurableSet_comap_toyMuHat₂_iff X Set.univ).mpr (by simp)⟩
  refine Nat.card_eq_of_equiv_fin ⟨toFun, invFun, ?_, ?_⟩
  · rintro ⟨S, hS⟩
    have hmem := (measurableSet_comap_toyMuHat₂_iff X S).mp hS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · apply Subtype.ext; simp [toFun, invFun]
    · apply Subtype.ext; simp [toFun, invFun, hne.symm]
  · intro i
    fin_cases i
    · simp [toFun, invFun]
    · simp [toFun, invFun, hne.symm]

/-- When `X` is surjective, `σ(toyMuHat₂ ∘ X)` is strictly coarser than `σ(X)`. -/
theorem comap_toyMuHat₂_lt_comap_X {X : Ω → Covariate} (hsurj : Function.Surjective X) :
    MeasurableSpace.comap (toyMuHat₂ ∘ X) inferInstance <
      MeasurableSpace.comap X inferInstance := by
  refine lt_of_le_not_ge (comap_comp_le measurable_toyMuHat₂) ?_
  intro hge
  have hA_meas : MeasurableSet[MeasurableSpace.comap X inferInstance] (X ⁻¹' {Covariate.A}) :=
    ⟨{Covariate.A}, measurableSet_singleton Covariate.A, rfl⟩
  have hmem := (measurableSet_comap_toyMuHat₂_iff X _).mp (hge _ hA_meas)
  obtain ⟨ωA, hωA⟩ := hsurj .A
  obtain ⟨ωB, hωB⟩ := hsurj .B
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h
  · have : ωA ∈ (∅ : Set Ω) := h ▸ (by simp [hωA])
    exact this
  · have : ωB ∈ X ⁻¹' {Covariate.A} := h.symm ▸ Set.mem_univ ωB
    simp [hωB] at this

/-- When `X` is surjective, `σ(toyMuHat₂ ∘ X)` is strictly coarser than `σ(toyMuHat₁ ∘ X)`. -/
theorem comap_toyMuHat₂_lt_comap_toyMuHat₁ {X : Ω → Covariate} (hsurj : Function.Surjective X) :
    MeasurableSpace.comap (toyMuHat₂ ∘ X) inferInstance <
      MeasurableSpace.comap (toyMuHat₁ ∘ X) inferInstance := by
  refine lt_of_le_not_ge ?_ ?_
  · intro S hS
    rw [measurableSet_comap_toyMuHat₂_iff] at hS
    rw [measurableSet_comap_toyMuHat₁_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS ⊢
    rcases hS with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr (.inr rfl))
  · intro hge
    have hA_meas :
        MeasurableSet[MeasurableSpace.comap (toyMuHat₁ ∘ X) inferInstance] (X ⁻¹' {.A}) :=
      (measurableSet_comap_toyMuHat₁_iff X _).mpr (by simp)
    have hmem := (measurableSet_comap_toyMuHat₂_iff X _).mp (hge _ hA_meas)
    obtain ⟨ωA, hωA⟩ := hsurj .A
    obtain ⟨ωB, hωB⟩ := hsurj .B
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h
    · have : ωA ∈ (∅ : Set Ω) := h ▸ (by simp [hωA])
      exact this
    · have : ωB ∈ X ⁻¹' {.A} := h.symm ▸ Set.mem_univ ωB
      simp [hωB] at this

end GeneratedSigmaAlgebras

/-! ### Calibration, failure on `{X = B}`, uniqueness, and auto-calibration -/

section ToyExampleAnalysis

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If the true conditional mean equals `toyMuStar`, then `toyMuStar` is calibrated. -/
theorem isCalibrated_toyMuStar_of_trueCondMean_eq {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → Covariate} {Y : Ω → ℝ} (hX : Measurable X) (hY : Integrable Y P)
    (hμ : trueCondMean P X Y = toyMuStar) :
    IsCalibrated P X Y toyMuStar :=
  hμ ▸ isCalibrated_trueCondMean hX hY

/-- Positive cell probabilities on `{A, B, C}` imply `X` is surjective onto `Covariate`. -/
theorem surjective_of_toyProbs {P : Measure Ω} {X : Ω → Covariate}
    (hA : P.real {ω | X ω = .A} = 1 / 2)
    (hB : P.real {ω | X ω = .B} = 1 / 4)
    (hC : P.real {ω | X ω = .C} = 1 / 4) :
    Function.Surjective X := by
  intro x
  by_contra hne
  have hempty : {ω | X ω = x} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hω
    exact hne ⟨ω, hω⟩
  have hzero : P.real {ω | X ω = x} = 0 := by rw [hempty, measureReal_empty]
  cases x <;> linarith

private theorem measurableSet_fiber {X : Ω → Covariate} (hX : Measurable X) (x : Covariate) :
    MeasurableSet {ω | X ω = x} :=
  hX (measurableSet_singleton x)

private theorem setIntegral_comp_fiber {P : Measure Ω}
    {X : Ω → Covariate} (hX : Measurable X) (f : Covariate → ℝ) (x : Covariate) :
    ∫ ω in {ω | X ω = x}, f (X ω) ∂P = f x * P.real {ω | X ω = x} := by
  have hS := measurableSet_fiber hX x
  have h1 : ∫ ω in {ω | X ω = x}, f (X ω) ∂P = ∫ _ in {ω | X ω = x}, f x ∂P :=
    setIntegral_congr_fun hS fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω; rw [hω]
  rw [h1, setIntegral_const, smul_eq_mul, mul_comm]

private theorem setIntegral_Y_fiber {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → Covariate} {Y : Ω → ℝ} (hX : Measurable X) (hY : Integrable Y P)
    (hcalStar : IsCalibrated P X Y toyMuStar) (x : Covariate) :
    ∫ ω in {ω | X ω = x}, Y ω ∂P = toyMuStar x * P.real {ω | X ω = x} := by
  have hS : MeasurableSet[MeasurableSpace.comap X inferInstance] {ω | X ω = x} :=
    ⟨{x}, measurableSet_singleton x, rfl⟩
  have h1 := ((isCalibrated_iff_setIntegral hX hY).mp hcalStar).2.2 {ω | X ω = x} hS
  rw [h1, setIntegral_comp_fiber hX toyMuStar x]

private theorem integral_indicator_mul_eq_setIntegral {P : Measure Ω}
    {S : Set Ω} (hS : MeasurableSet S) (f : Ω → ℝ) :
    ∫ ω, f ω * S.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = ∫ ω in S, f ω ∂P := by
  have hind : (fun ω ↦ f ω * S.indicator (fun _ ↦ (1 : ℝ)) ω) = S.indicator f := by
    ext ω
    by_cases hω : ω ∈ S <;> simp [hω]
  rw [hind, integral_indicator hS]

private theorem integrable_comp_of_covariate {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → Covariate} (hX : Measurable X) (f : Covariate → ℝ) :
    Integrable (f ∘ X) P := by
  have hm : Measurable f := .of_discrete
  refine Integrable.of_bound (hm.comp hX).aestronglyMeasurable
    (max |f .A| (max |f .B| |f .C|)) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Function.comp_apply, Real.norm_eq_abs]
  cases X ω
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- On `S = {X = B}`, the response expectation `∫_S Y dP` equals `3 / 2`. -/
theorem toy_setIntegral_Y_B {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Covariate} {Y : Ω → ℝ} (hX : Measurable X) (hY : Integrable Y P)
    (hcalStar : IsCalibrated P X Y toyMuStar)
    (hB : P.real {ω | X ω = .B} = 1 / 4) :
    ∫ ω in {ω | X ω = .B}, Y ω ∂P = 3 / 2 := by
  rw [setIntegral_Y_fiber hX hY hcalStar .B, toyMuStar_B, hB]
  norm_num

/-- Indicator-product expectation `𝔼[Y 𝟙_{X = B}]` equals `3 / 2`. -/
theorem toy_integral_Y_indicator_B {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Covariate} {Y : Ω → ℝ} (hX : Measurable X) (hY : Integrable Y P)
    (hcalStar : IsCalibrated P X Y toyMuStar)
    (hB : P.real {ω | X ω = .B} = 1 / 4) :
    ∫ ω, Y ω * {ω | X ω = .B}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = 3 / 2 := by
  rw [integral_indicator_mul_eq_setIntegral (measurableSet_fiber hX .B) Y,
    toy_setIntegral_Y_B hX hY hcalStar hB]

/-- On `S = {X = B}`, `∫_S toyMuStar(X) dP` equals `3 / 2`. -/
theorem toy_setIntegral_muStar_B {P : Measure Ω}
    {X : Ω → Covariate} (hX : Measurable X)
    (hB : P.real {ω | X ω = .B} = 1 / 4) :
    ∫ ω in {ω | X ω = .B}, toyMuStar (X ω) ∂P = 3 / 2 := by
  rw [setIntegral_comp_fiber hX toyMuStar .B, toyMuStar_B, hB]
  norm_num

/-- Indicator-product expectation `𝔼[toyMuStar(X) 𝟙_{X = B}]` equals `3 / 2`. -/
theorem toy_integral_muStar_indicator_B {P : Measure Ω}
    {X : Ω → Covariate} (hX : Measurable X)
    (hB : P.real {ω | X ω = .B} = 1 / 4) :
    ∫ ω, toyMuStar (X ω) * {ω | X ω = .B}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = 3 / 2 := by
  rw [integral_indicator_mul_eq_setIntegral (measurableSet_fiber hX .B) (fun ω ↦ toyMuStar (X ω)),
    toy_setIntegral_muStar_B hX hB]

/-- On `S = {X = B}`, `∫_S toyMuHat₁(X) dP` equals `2`. -/
theorem toy_setIntegral_muHat₁_B {P : Measure Ω}
    {X : Ω → Covariate} (hX : Measurable X)
    (hB : P.real {ω | X ω = .B} = 1 / 4) :
    ∫ ω in {ω | X ω = .B}, toyMuHat₁ (X ω) ∂P = 2 := by
  rw [setIntegral_comp_fiber hX toyMuHat₁ .B, toyMuHat₁_B, hB]
  norm_num

/-- Indicator-product expectation `𝔼[toyMuHat₁(X) 𝟙_{X = B}]` equals `2`. -/
theorem toy_integral_muHat₁_indicator_B {P : Measure Ω}
    {X : Ω → Covariate} (hX : Measurable X)
    (hB : P.real {ω | X ω = .B} = 1 / 4) :
    ∫ ω, toyMuHat₁ (X ω) * {ω | X ω = .B}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = 2 := by
  rw [integral_indicator_mul_eq_setIntegral (measurableSet_fiber hX .B) (fun ω ↦ toyMuHat₁ (X ω)),
    toy_setIntegral_muHat₁_B hX hB]

/-- On `S = {X = B}`, `∫_S toyMuHat₂(X) dP` equals `5 / 4`. -/
theorem toy_setIntegral_muHat₂_B {P : Measure Ω}
    {X : Ω → Covariate} (hX : Measurable X)
    (hB : P.real {ω | X ω = .B} = 1 / 4) :
    ∫ ω in {ω | X ω = .B}, toyMuHat₂ (X ω) ∂P = 5 / 4 := by
  rw [setIntegral_comp_fiber hX toyMuHat₂ .B, toyMuHat₂_apply, hB]
  norm_num

/-- Indicator-product expectation `𝔼[toyMuHat₂(X) 𝟙_{X = B}]` equals `5 / 4`. -/
theorem toy_integral_muHat₂_indicator_B {P : Measure Ω}
    {X : Ω → Covariate} (hX : Measurable X)
    (hB : P.real {ω | X ω = .B} = 1 / 4) :
    ∫ ω, toyMuHat₂ (X ω) * {ω | X ω = .B}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = 5 / 4 := by
  rw [integral_indicator_mul_eq_setIntegral (measurableSet_fiber hX .B) (fun ω ↦ toyMuHat₂ (X ω)),
    toy_setIntegral_muHat₂_B hX hB]

/-- The predictor `toyMuHat₁` is not calibrated. -/
theorem not_isCalibrated_toyMuHat₁ {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Covariate} {Y : Ω → ℝ} (hX : Measurable X) (hY : Integrable Y P)
    (hcalStar : IsCalibrated P X Y toyMuStar)
    (hB : P.real {ω | X ω = .B} = 1 / 4) :
    ¬ IsCalibrated P X Y toyMuHat₁ := by
  intro hcal
  have hS : MeasurableSet[MeasurableSpace.comap X inferInstance] {ω | X ω = Covariate.B} :=
    ⟨{Covariate.B}, measurableSet_singleton Covariate.B, rfl⟩
  have heq := ((isCalibrated_iff_setIntegral hX hY).mp hcal).2.2 {ω | X ω = Covariate.B} hS
  rw [toy_setIntegral_Y_B hX hY hcalStar hB, toy_setIntegral_muHat₁_B hX hB] at heq
  norm_num at heq

/-- The predictor `toyMuHat₂` is not calibrated. -/
theorem not_isCalibrated_toyMuHat₂ {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Covariate} {Y : Ω → ℝ} (hX : Measurable X) (hY : Integrable Y P)
    (hcalStar : IsCalibrated P X Y toyMuStar)
    (hB : P.real {ω | X ω = .B} = 1 / 4) :
    ¬ IsCalibrated P X Y toyMuHat₂ := by
  intro hcal
  have hS : MeasurableSet[MeasurableSpace.comap X inferInstance] {ω | X ω = Covariate.B} :=
    ⟨{Covariate.B}, measurableSet_singleton Covariate.B, rfl⟩
  have heq := ((isCalibrated_iff_setIntegral hX hY).mp hcal).2.2 {ω | X ω = Covariate.B} hS
  rw [toy_setIntegral_Y_B hX hY hcalStar hB, toy_setIntegral_muHat₂_B hX hB] at heq
  norm_num at heq

/-- Since `X` charges every element of `Covariate`, `toyMuStar` is the unique calibrated
regression function. -/
theorem toy_isCalibrated_iff_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Covariate} {Y : Ω → ℝ} (hX : Measurable X) (hY : Integrable Y P)
    (hcalStar : IsCalibrated P X Y toyMuStar)
    (hA : P.real {ω | X ω = .A} = 1 / 2)
    (hB : P.real {ω | X ω = .B} = 1 / 4)
    (hC : P.real {ω | X ω = .C} = 1 / 4)
    (μ : Covariate → ℝ) :
    IsCalibrated P X Y μ ↔ μ = toyMuStar := by
  constructor
  · intro hcal
    have hae : (fun ω ↦ μ (X ω)) =ᵐ[P] fun ω ↦ toyMuStar (X ω) := by
      have h1 := ((isCalibrated_iff_ae_eq_trueCondMean hX hY).mp hcal).2
      have h2 := ((isCalibrated_iff_ae_eq_trueCondMean hX hY).mp hcalStar).2
      exact h1.trans h2.symm
    funext x
    have hpos : P {ω | X ω = x} ≠ 0 := by
      intro hz
      have hrz : P.real {ω | X ω = x} = 0 := by simp [Measure.real, hz]
      cases x <;> linarith
    have hnull : P {ω | μ (X ω) ≠ toyMuStar (X ω)} = 0 := ae_iff.mp hae
    have hex : ∃ ω, X ω = x ∧ μ (X ω) = toyMuStar (X ω) := by
      by_contra hno
      push Not at hno
      have hsub : {ω | X ω = x} ⊆ {ω | μ (X ω) ≠ toyMuStar (X ω)} := fun ω hω ↦ hno ω hω
      exact hpos (measure_mono_null hsub hnull)
    obtain ⟨ω, hω, hμω⟩ := hex
    rw [← hω, hμω]
  · rintro rfl
    exact hcalStar

omit [MeasurableSpace Ω] in
private theorem disjoint_fiber_BC (X : Ω → Covariate) :
    Disjoint {ω | X ω = .B} {ω | X ω = .C} :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    have : Covariate.B = Covariate.C := h1.symm.trans h2
    cases this

omit [MeasurableSpace Ω] in
private theorem disjoint_fiber_A_BC (X : Ω → Covariate) :
    Disjoint {ω | X ω = .A} (X ⁻¹' {.B, .C}) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_insert_iff,
      Set.mem_singleton_iff] at h1 h2
    rcases h2 with h2 | h2 <;> rw [h1] at h2 <;> cases h2

private theorem setIntegral_Y_BC {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Covariate} {Y : Ω → ℝ} (hX : Measurable X) (hY : Integrable Y P)
    (hcalStar : IsCalibrated P X Y toyMuStar)
    (hB : P.real {ω | X ω = .B} = 1 / 4)
    (hC : P.real {ω | X ω = .C} = 1 / 4) :
    ∫ ω in X ⁻¹' {.B, .C}, Y ω ∂P = 4 := by
  have hBC_eq : X ⁻¹' {.B, .C} = {ω | X ω = .B} ∪ {ω | X ω = .C} := by
    ext ω; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hB_int : ∫ ω in {ω | X ω = .B}, Y ω ∂P = 3 / 2 := toy_setIntegral_Y_B hX hY hcalStar hB
  have hC_int : ∫ ω in {ω | X ω = .C}, Y ω ∂P = 5 / 2 := by
    rw [setIntegral_Y_fiber hX hY hcalStar .C, toyMuStar_C, hC]; norm_num
  rw [hBC_eq, setIntegral_union (disjoint_fiber_BC X) (measurableSet_fiber hX .C)
    hY.integrableOn hY.integrableOn, hB_int, hC_int]
  norm_num

/-- The predictor `toyMuHat₁` is auto-calibrated for `(Y, X)` under `P`. -/
theorem isAutoCalibrated_toyMuHat₁ {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Covariate} {Y : Ω → ℝ} (hX : Measurable X) (hY : Integrable Y P)
    (hcalStar : IsCalibrated P X Y toyMuStar)
    (hA : P.real {ω | X ω = .A} = 1 / 2)
    (hB : P.real {ω | X ω = .B} = 1 / 4)
    (hC : P.real {ω | X ω = .C} = 1 / 4) :
    IsAutoCalibrated P X Y toyMuHat₁ := by
  have hInt₁ : Integrable (toyMuHat₁ ∘ X) P := integrable_comp_of_covariate hX toyMuHat₁
  have hInt₁' : Integrable (fun ω ↦ toyMuHat₁ (X ω)) P := hInt₁
  refine (isAutoCalibrated_iff_setIntegral hX hY).mpr ⟨measurable_toyMuHat₁, hInt₁, ?_⟩
  intro S hS
  rw [measurableSet_comap_toyMuHat₁_iff] at hS
  have hSBC : MeasurableSet (X ⁻¹' {.B, .C}) := hX .of_discrete
  have hBC_eq : X ⁻¹' {.B, .C} = {ω | X ω = .B} ∪ {ω | X ω = .C} := by
    ext ω; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  have huniv_eq : (Set.univ : Set Ω) = {ω | X ω = .A} ∪ X ⁻¹' {.B, .C} := by
    ext ω; cases hω : X ω <;> simp [hω]
  have hY_A : ∫ ω in {ω | X ω = .A}, Y ω ∂P = 1 := by
    rw [setIntegral_Y_fiber hX hY hcalStar .A, toyMuStar_A, hA]; norm_num
  have hY_BC : ∫ ω in X ⁻¹' {.B, .C}, Y ω ∂P = 4 := setIntegral_Y_BC hX hY hcalStar hB hC
  have h1_A : ∫ ω in {ω | X ω = .A}, toyMuHat₁ (X ω) ∂P = 1 := by
    rw [setIntegral_comp_fiber hX toyMuHat₁ .A, toyMuHat₁_A, hA]; norm_num
  have h1_C : ∫ ω in {ω | X ω = .C}, toyMuHat₁ (X ω) ∂P = 2 := by
    rw [setIntegral_comp_fiber hX toyMuHat₁ .C, toyMuHat₁_C, hC]; norm_num
  have h1_BC : ∫ ω in X ⁻¹' {.B, .C}, toyMuHat₁ (X ω) ∂P = 4 := by
    rw [hBC_eq, setIntegral_union (disjoint_fiber_BC X) (measurableSet_fiber hX .C)
      hInt₁'.integrableOn hInt₁'.integrableOn, toy_setIntegral_muHat₁_B hX hB, h1_C]
    norm_num
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
  rcases hS with rfl | rfl | rfl | rfl
  · simp
  · change ∫ ω in {ω | X ω = .A}, Y ω ∂P = ∫ ω in {ω | X ω = .A}, toyMuHat₁ (X ω) ∂P
    rw [hY_A, h1_A]
  · rw [hY_BC, h1_BC]
  · rw [huniv_eq, setIntegral_union (disjoint_fiber_A_BC X) hSBC hY.integrableOn hY.integrableOn,
      setIntegral_union (disjoint_fiber_A_BC X) hSBC hInt₁'.integrableOn hInt₁'.integrableOn,
      hY_A, hY_BC, h1_A, h1_BC]

/-- The predictor `toyMuHat₂` is auto-calibrated for `(Y, X)` under `P`. -/
theorem isAutoCalibrated_toyMuHat₂ {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Covariate} {Y : Ω → ℝ} (hX : Measurable X) (hY : Integrable Y P)
    (hcalStar : IsCalibrated P X Y toyMuStar)
    (hA : P.real {ω | X ω = .A} = 1 / 2)
    (hB : P.real {ω | X ω = .B} = 1 / 4)
    (hC : P.real {ω | X ω = .C} = 1 / 4) :
    IsAutoCalibrated P X Y toyMuHat₂ := by
  have hInt₂ : Integrable (toyMuHat₂ ∘ X) P := integrable_comp_of_covariate hX toyMuHat₂
  refine (isAutoCalibrated_iff_setIntegral hX hY).mpr ⟨measurable_toyMuHat₂, hInt₂, ?_⟩
  intro S hS
  rw [measurableSet_comap_toyMuHat₂_iff] at hS
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
  rcases hS with rfl | rfl
  · simp
  · have hSBC : MeasurableSet (X ⁻¹' {.B, .C}) := hX .of_discrete
    have huniv_eq : (Set.univ : Set Ω) = {ω | X ω = .A} ∪ X ⁻¹' {.B, .C} := by
      ext ω; cases hω : X ω <;> simp [hω]
    have hY_A : ∫ ω in {ω | X ω = .A}, Y ω ∂P = 1 := by
      rw [setIntegral_Y_fiber hX hY hcalStar .A, toyMuStar_A, hA]; norm_num
    have hY_univ : ∫ ω in (Set.univ : Set Ω), Y ω ∂P = 5 := by
      rw [huniv_eq, setIntegral_union (disjoint_fiber_A_BC X) hSBC hY.integrableOn hY.integrableOn,
        hY_A, setIntegral_Y_BC hX hY hcalStar hB hC]
      norm_num
    have h2_univ : ∫ ω in (Set.univ : Set Ω), toyMuHat₂ (X ω) ∂P = 5 := by
      have heq : (fun ω ↦ toyMuHat₂ (X ω)) = fun _ ↦ (5 : ℝ) := by
        funext ω; exact toyMuHat₂_apply (X ω)
      rw [heq, setIntegral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
        one_mul]
    rw [hY_univ, h2_univ]

end ToyExampleAnalysis

/-! ### Concrete non-vacuity witness on `Covariate` -/

section ConcreteWitness

/-- Probability measure on `Covariate` assigning weights `1/2`, `1/4`, `1/4` to `A`, `B`, `C`. -/
noncomputable def toyMeasure : Measure Covariate :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac .A +
    (1 / 4 : ℝ≥0∞) • Measure.dirac .B +
    (1 / 4 : ℝ≥0∞) • Measure.dirac .C

/-- Definitional unfolding of `toyMeasure`. -/
theorem toyMeasure_def :
    toyMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac .A +
        (1 / 4 : ℝ≥0∞) • Measure.dirac .B +
        (1 / 4 : ℝ≥0∞) • Measure.dirac .C := by
  rfl

/-- Evaluation of `toyMeasure` on a measurable set `S : Set Covariate`. -/
theorem toyMeasure_apply (S : Set Covariate) :
    toyMeasure S =
      (1 / 2 : ℝ≥0∞) * Measure.dirac .A S +
        (1 / 4 : ℝ≥0∞) * Measure.dirac .B S +
        (1 / 4 : ℝ≥0∞) * Measure.dirac .C S := by
  simp [toyMeasure_def]

/-- `toyMeasure` is a probability measure on `Covariate`. -/
instance isProbabilityMeasure_toyMeasure : IsProbabilityMeasure toyMeasure := by
  refine ⟨?_⟩
  rw [toyMeasure_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    Measure.dirac_apply_of_mem (Set.mem_univ _),
    Measure.dirac_apply_of_mem (Set.mem_univ _)]
  simp only [mul_one]
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
    ENNReal.toReal_add (by simp) (by simp),
    ENNReal.toReal_add (by simp) (by simp)]
  simp
  norm_num

/-- Probability of `{A}` under `toyMeasure` is `1 / 2`. -/
theorem toyMeasure_real_A : toyMeasure.real {x : Covariate | id x = .A} = 1 / 2 := by
  have hS : {x : Covariate | id x = .A} = {.A} := rfl
  have h1 : toyMeasure {.A} = (1 / 2 : ℝ≥0∞) := by
    rw [toyMeasure_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  rw [hS, Measure.real, h1]
  norm_num

/-- Probability of `{B}` under `toyMeasure` is `1 / 4`. -/
theorem toyMeasure_real_B : toyMeasure.real {x : Covariate | id x = .B} = 1 / 4 := by
  have hS : {x : Covariate | id x = .B} = {.B} := rfl
  have h1 : toyMeasure {.B} = (1 / 4 : ℝ≥0∞) := by
    rw [toyMeasure_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  rw [hS, Measure.real, h1]
  norm_num

/-- Probability of `{C}` under `toyMeasure` is `1 / 4`. -/
theorem toyMeasure_real_C : toyMeasure.real {x : Covariate | id x = .C} = 1 / 4 := by
  have hS : {x : Covariate | id x = .C} = {.C} := rfl
  have h1 : toyMeasure {.C} = (1 / 4 : ℝ≥0∞) := by
    rw [toyMeasure_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  rw [hS, Measure.real, h1]
  norm_num

/-- Under `(toyMeasure, id, toyMuStar)`, the true conditional mean coincides pointwise with
`toyMuStar`. -/
theorem trueCondMean_toyMeasure_eq :
    trueCondMean toyMeasure id toyMuStar = toyMuStar := by
  have hInt : Integrable toyMuStar toyMeasure :=
    integrable_comp_of_covariate measurable_id toyMuStar
  have hcal : IsCalibrated toyMeasure id toyMuStar toyMuStar := by
    refine (isCalibrated_iff_setIntegral measurable_id hInt).mpr ⟨measurable_toyMuStar, ?_, ?_⟩
    · exact hInt
    · intro S _
      rfl
  have hae := ((isCalibrated_iff_ae_eq_trueCondMean measurable_id hInt).mp hcal).2
  have hnull : toyMeasure {x : Covariate | toyMuStar x ≠ trueCondMean toyMeasure id toyMuStar x} =
      0 :=
    ae_iff.mp hae
  funext x
  have hpos : toyMeasure {x} ≠ 0 := by
    have hreal : toyMeasure.real {x} ≠ 0 := by
      cases x
      · rw [show ({.A} : Set Covariate) = {y | id y = .A} by rfl, toyMeasure_real_A]; norm_num
      · rw [show ({.B} : Set Covariate) = {y | id y = .B} by rfl, toyMeasure_real_B]; norm_num
      · rw [show ({.C} : Set Covariate) = {y | id y = .C} by rfl, toyMeasure_real_C]; norm_num
    intro hz
    exact hreal (by simp [Measure.real, hz])
  by_contra hne
  have hsub :
      {x} ⊆ {y : Covariate | toyMuStar y ≠ trueCondMean toyMeasure id toyMuStar y} := by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact fun heq ↦ hne heq.symm
  exact hpos (measure_mono_null hsub hnull)

/-- Joint non-vacuity witness showing that all hypotheses and conclusions of the three-point
calibration vs. auto-calibration separation hold simultaneously on
`(Covariate, toyMeasure, id, toyMuStar)`. -/
theorem toyExample_witness :
    IsProbabilityMeasure toyMeasure ∧
      Measurable (id : Covariate → Covariate) ∧
      Integrable toyMuStar toyMeasure ∧
      trueCondMean toyMeasure id toyMuStar = toyMuStar ∧
      IsCalibrated toyMeasure id toyMuStar toyMuStar ∧
      toyMeasure.real {x : Covariate | id x = .A} = 1 / 2 ∧
      toyMeasure.real {x : Covariate | id x = .B} = 1 / 4 ∧
      toyMeasure.real {x : Covariate | id x = .C} = 1 / 4 ∧
      IsAutoCalibrated toyMeasure id toyMuStar toyMuHat₁ ∧
      IsAutoCalibrated toyMeasure id toyMuStar toyMuHat₂ ∧
      ¬ IsCalibrated toyMeasure id toyMuStar toyMuHat₁ ∧
      ¬ IsCalibrated toyMeasure id toyMuStar toyMuHat₂ ∧
      (∀ μ : Covariate → ℝ, IsCalibrated toyMeasure id toyMuStar μ ↔ μ = toyMuStar) := by
  have hInt : Integrable toyMuStar toyMeasure :=
    integrable_comp_of_covariate measurable_id toyMuStar
  have hcalStar : IsCalibrated toyMeasure id toyMuStar toyMuStar :=
    isCalibrated_toyMuStar_of_trueCondMean_eq measurable_id hInt trueCondMean_toyMeasure_eq
  refine ⟨isProbabilityMeasure_toyMeasure, measurable_id, hInt, trueCondMean_toyMeasure_eq,
    hcalStar, toyMeasure_real_A, toyMeasure_real_B, toyMeasure_real_C, ?_, ?_, ?_, ?_, ?_⟩
  · exact isAutoCalibrated_toyMuHat₁ measurable_id hInt hcalStar
      toyMeasure_real_A toyMeasure_real_B toyMeasure_real_C
  · exact isAutoCalibrated_toyMuHat₂ measurable_id hInt hcalStar
      toyMeasure_real_A toyMeasure_real_B toyMeasure_real_C
  · exact not_isCalibrated_toyMuHat₁ measurable_id hInt hcalStar toyMeasure_real_B
  · exact not_isCalibrated_toyMuHat₂ measurable_id hInt hcalStar toyMeasure_real_B
  · exact fun μ ↦ toy_isCalibrated_iff_eq measurable_id hInt hcalStar
      toyMeasure_real_A toyMeasure_real_B toyMeasure_real_C μ

end ConcreteWitness

end Papers.arxiv_2606_08084
