/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youcef Askoura, "The Dunford-Choquet
   integral", arXiv:2606.15170, https://arxiv.org/abs/2606.15170v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.BoundedPosHom
public import PaperLib.MeasureTheory.Integral.Choquet.DominatedConvergence
public import PaperLib.MeasureTheory.Integral.PettisDunford

import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Definition and Immediate Properties of the Dunford-Choquet Integral

This module formalizes Definition 1, Remarks 1–4, and the bounded positively homogeneous
packaging `I_f(E) ∈ ℋ` under norm-Choquet integrability from Askoura's preprint *The
Dunford-Choquet integral* (`arXiv:2606.15170v1`, Section 2):

1. **Weak Choquet integrability and the Dunford-Choquet integral**:
   `IsWeaklyChoquetIntegrableOn`, `IsWeaklyChoquetIntegrable`, `IsDunfordChoquetIntegrable`, and
   `dunfordChoquetIntegral`, defined via asymmetric Choquet integrals of `E.indicator (x^* ∘ f)`
   over `x^* : StrongDual ℝ X`.
2. **Positive homogeneity and bounded positively homogeneous packaging (Remark 4 and `ℋ`)**:
   for every capacity `ν` and set `E`, `dunfordChoquetIntegral` defines an element
   `dunfordChoquetPosHom` of `Convex.posHomSubmodule (StrongDual ℝ X)`; when `ν` is monotone and
   subadditive and `‖f‖` is Choquet integrable on `E`, `dunfordChoquetBoundedPosHom` packages
   `I_f(E)` into the Banach space `Convex.BoundedPosHomFun (StrongDual ℝ X)` with
   `‖I_f(E)‖ ≤ choquetIntegral ν (E.indicator fun ω ↦ ‖f ω‖)`.
3. **Measure specialization (Remark 1)**: when `ν = μ.real` for a finite measure `μ`, weak Choquet
   integrability coincides with Dunford integrability and `dunfordChoquetIntegral` coincides with
   `MeasureTheory.dunfordExpectation (E.indicator f) μ ∈ (StrongDual ℝ X)**`.
4. **Supermodular non-linear example (Remarks 2–3)**: an explicit two-measure supermodular capacity
   `remarkThreeCap` on `Bool` realizing `I_f(E)(α • id) = min α (2 * α)` (`Convex.minRealPosHom`),
   demonstrating failure of additivity and non-membership in the bidual `(StrongDual ℝ ℝ)**`.

## Main declarations

- `Papers.arxiv_2606_15170.IsWeaklyChoquetIntegrableOn`
- `Papers.arxiv_2606_15170.IsWeaklyChoquetIntegrable`
- `Papers.arxiv_2606_15170.IsDunfordChoquetIntegrable`
- `Papers.arxiv_2606_15170.dunfordChoquetIntegral`
- `Papers.arxiv_2606_15170.dunfordChoquetPosHom`
- `Papers.arxiv_2606_15170.isWeaklyChoquetIntegrableOn_of_norm`
- `Papers.arxiv_2606_15170.dunfordChoquetBoundedPosHom`
- `Papers.arxiv_2606_15170.norm_dunfordChoquetBoundedPosHom_le`
- `Papers.arxiv_2606_15170.isWeaklyChoquetIntegrableOn_measureReal_iff`
- `Papers.arxiv_2606_15170.dunfordChoquetIntegral_measureReal_eq_dunfordExpectation`
- `Papers.arxiv_2606_15170.remarkThreeCap`
- `Papers.arxiv_2606_15170.dunfordChoquetIntegral_remarkThreeCap_notMem_bidual`

## Source correspondence

Compiled source `Dunford-Choquet22122018_copie_ArXiv.tex`
(`arXiv:2606.15170v1`, lines 182–203 and 351–359):
- `\label{DDC}` (Definition 1) — `IsWeaklyChoquetIntegrableOn`, `IsWeaklyChoquetIntegrable`,
  `IsDunfordChoquetIntegrable`, `dunfordChoquetIntegral`.
- Remark 1 — `isWeaklyChoquetIntegrableOn_measureReal_iff`,
  `dunfordChoquetIntegral_measureReal_eq_dunfordExpectation`.
- Remarks 2 & 3 — `remarkThreeCap`, `dunfordChoquetIntegral_remarkThreeCap_apply`,
  `dunfordChoquetIntegral_remarkThreeCap_not_additive`,
  `dunfordChoquetIntegral_remarkThreeCap_notMem_bidual`.
- Remark 4 & space `ℋ` — `isPositivelyHomogeneous_dunfordChoquetIntegral`,
  `dunfordChoquetPosHom`, `isWeaklyChoquetIntegrableOn_of_norm`, `dunfordChoquetBoundedPosHom`,
  `norm_dunfordChoquetBoundedPosHom_le`.

## Formalization Notes

None for Definition 1 or Remarks 1–4.
-/

public section

namespace Papers.arxiv_2606_15170

open MeasureTheory Set
open scoped ENNReal

section BasicIntegral

variable {Ω X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma indicator_strongDual_apply (E : Set Ω) (f : Ω → X) (xStar : StrongDual ℝ X) :
    E.indicator (fun ω ↦ xStar (f ω)) = fun ω ↦ xStar (E.indicator f ω) := by
  ext ω
  by_cases hω : ω ∈ E <;> simp [hω]

/-- The *Dunford-Choquet integral* `I_f(E) : X^* → ℝ` of `f : Ω → X` on `E` with respect to `ν`,
defined at each `x^* ∈ X^*` by `choquetIntegral ν (E.indicator (fun ω ↦ x^* (f ω)))`. -/
@[expose] noncomputable def dunfordChoquetIntegral (ν : Set Ω → ℝ) (f : Ω → X) (E : Set Ω)
    (xStar : StrongDual ℝ X) : ℝ :=
  choquetIntegral ν (E.indicator fun ω ↦ xStar (f ω))

theorem dunfordChoquetIntegral_def (ν : Set Ω → ℝ) (f : Ω → X) (E : Set Ω) :
    dunfordChoquetIntegral ν f E =
      fun xStar : StrongDual ℝ X ↦ choquetIntegral ν (E.indicator fun ω ↦ xStar (f ω)) := rfl

@[simp, grind =]
theorem dunfordChoquetIntegral_apply (ν : Set Ω → ℝ) (f : Ω → X) (E : Set Ω)
    (xStar : StrongDual ℝ X) :
    dunfordChoquetIntegral ν f E xStar = choquetIntegral ν (E.indicator fun ω ↦ xStar (f ω)) :=
  rfl

/-- On `Set.univ`, `dunfordChoquetIntegral ν f Set.univ xStar` reduces to
`choquetIntegral ν (fun ω ↦ xStar (f ω))`. -/
theorem dunfordChoquetIntegral_univ (ν : Set Ω → ℝ) (f : Ω → X) (xStar : StrongDual ℝ X) :
    dunfordChoquetIntegral ν f Set.univ xStar = choquetIntegral ν (fun ω ↦ xStar (f ω)) := by
  simp [dunfordChoquetIntegral]

end BasicIntegral

section Definitions

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A vector-valued function `f : Ω → X` is *weakly Choquet integrable on `E`* with respect to a
set capacity `ν` if `f` is weakly measurable and `ω ↦ x^* (f ω)` is Choquet integrable on `E` for
every `x^* : StrongDual ℝ X`. -/
@[expose] def IsWeaklyChoquetIntegrableOn (ν : Set Ω → ℝ) (f : Ω → X) (E : Set Ω) : Prop :=
  IsWeaklyMeasurable f ∧ ∀ xStar : StrongDual ℝ X,
    IsChoquetIntegrableOn ν (fun ω ↦ xStar (f ω)) E

theorem isWeaklyChoquetIntegrableOn_def (ν : Set Ω → ℝ) (f : Ω → X) (E : Set Ω) :
    IsWeaklyChoquetIntegrableOn ν f E ↔ IsWeaklyMeasurable f ∧
      ∀ xStar : StrongDual ℝ X, IsChoquetIntegrableOn ν (fun ω ↦ xStar (f ω)) E := Iff.rfl

@[simp, grind =]
theorem isWeaklyChoquetIntegrableOn_iff {ν : Set Ω → ℝ} {f : Ω → X} {E : Set Ω} :
    IsWeaklyChoquetIntegrableOn ν f E ↔ IsWeaklyMeasurable f ∧
      ∀ xStar : StrongDual ℝ X, IsChoquetIntegrableOn ν (fun ω ↦ xStar (f ω)) E := Iff.rfl

/-- Weak Choquet integrability on `E` implies weak measurability. -/
theorem IsWeaklyChoquetIntegrableOn.isWeaklyMeasurable {ν : Set Ω → ℝ} {f : Ω → X} {E : Set Ω}
    (hf : IsWeaklyChoquetIntegrableOn ν f E) : IsWeaklyMeasurable f := hf.1

/-- Weak Choquet integrability on `E` yields `IsChoquetIntegrableOn` for every `x^*`. -/
theorem IsWeaklyChoquetIntegrableOn.isChoquetIntegrableOn {ν : Set Ω → ℝ} {f : Ω → X} {E : Set Ω}
    (hf : IsWeaklyChoquetIntegrableOn ν f E) (xStar : StrongDual ℝ X) :
    IsChoquetIntegrableOn ν (fun ω ↦ xStar (f ω)) E := hf.2 xStar

/-- Weak Choquet integrability on `Set.univ` matches global Choquet integrability of each
scalar projection `x^* ∘ f`. -/
theorem isWeaklyChoquetIntegrableOn_univ_iff {ν : Set Ω → ℝ} {f : Ω → X} :
    IsWeaklyChoquetIntegrableOn ν f Set.univ ↔ IsWeaklyMeasurable f ∧
      ∀ xStar : StrongDual ℝ X, IsChoquetIntegrable ν (fun ω ↦ xStar (f ω)) := by
  simp [IsWeaklyChoquetIntegrableOn]

/-- Every weakly measurable function is weakly Choquet integrable on `∅` for any capacity `ν`. -/
theorem isWeaklyChoquetIntegrableOn_empty {ν : Set Ω → ℝ} (hν : SetCapacity.IsCapacity ν)
    {f : Ω → X} (hf : IsWeaklyMeasurable f) :
    IsWeaklyChoquetIntegrableOn ν f ∅ :=
  ⟨hf, fun _ ↦ isChoquetIntegrableOn_empty hν⟩

/-- A function `f : Ω → X` is *weakly Choquet integrable* with respect to `ν` if it is weakly
Choquet integrable on every measurable set `E`. -/
@[expose] def IsWeaklyChoquetIntegrable (ν : Set Ω → ℝ) (f : Ω → X) : Prop :=
  ∀ E : Set Ω, MeasurableSet E → IsWeaklyChoquetIntegrableOn ν f E

theorem isWeaklyChoquetIntegrable_def (ν : Set Ω → ℝ) (f : Ω → X) :
    IsWeaklyChoquetIntegrable ν f ↔
      ∀ E : Set Ω, MeasurableSet E → IsWeaklyChoquetIntegrableOn ν f E := Iff.rfl

@[simp, grind =]
theorem isWeaklyChoquetIntegrable_iff {ν : Set Ω → ℝ} {f : Ω → X} :
    IsWeaklyChoquetIntegrable ν f ↔
      ∀ E : Set Ω, MeasurableSet E → IsWeaklyChoquetIntegrableOn ν f E := Iff.rfl

/-- Weak Choquet integrability implies weak measurability. -/
theorem IsWeaklyChoquetIntegrable.isWeaklyMeasurable {ν : Set Ω → ℝ} {f : Ω → X}
    (hf : IsWeaklyChoquetIntegrable ν f) : IsWeaklyMeasurable f :=
  (hf Set.univ MeasurableSet.univ).1

/-- Specializing weak Choquet integrability to a measurable set `E`. -/
theorem IsWeaklyChoquetIntegrable.isWeaklyChoquetIntegrableOn {ν : Set Ω → ℝ} {f : Ω → X}
    (hf : IsWeaklyChoquetIntegrable ν f) {E : Set Ω} (hE : MeasurableSet E) :
    IsWeaklyChoquetIntegrableOn ν f E := hf E hE

/-- On `∅`, `dunfordChoquetIntegral` vanishes identically for any capacity `ν`. -/
theorem dunfordChoquetIntegral_empty {ν : Set Ω → ℝ} (hν : SetCapacity.IsCapacity ν)
    (f : Ω → X) : dunfordChoquetIntegral ν f ∅ = 0 := by
  ext xStar
  have h0 : (∅ : Set Ω).indicator (fun ω ↦ xStar (f ω)) = 0 := by
    ext ω; simp
  rw [dunfordChoquetIntegral_apply, h0, hν.choquetIntegral_zero]; rfl

/-- For the zero function `0 : Ω → X`, `dunfordChoquetIntegral` vanishes identically for any
capacity `ν`. -/
theorem dunfordChoquetIntegral_zero {ν : Set Ω → ℝ} (hν : SetCapacity.IsCapacity ν)
    (E : Set Ω) : dunfordChoquetIntegral ν (0 : Ω → X) E = 0 := by
  ext xStar
  have h0 : E.indicator (fun ω ↦ xStar ((0 : Ω → X) ω)) = 0 := by
    ext ω; simp
  rw [dunfordChoquetIntegral_apply, h0, hν.choquetIntegral_zero]; rfl

/-- A weakly Choquet-integrable function `f : Ω → X` is *Dunford-Choquet integrable* with respect
to `ν` when `I_f(E)` exists on every measurable set `E`. -/
@[expose] def IsDunfordChoquetIntegrable (ν : Set Ω → ℝ) (f : Ω → X) : Prop :=
  IsWeaklyChoquetIntegrable ν f

theorem isDunfordChoquetIntegrable_def (ν : Set Ω → ℝ) (f : Ω → X) :
    IsDunfordChoquetIntegrable ν f ↔ IsWeaklyChoquetIntegrable ν f := Iff.rfl

@[simp, grind =]
theorem isDunfordChoquetIntegrable_iff {ν : Set Ω → ℝ} {f : Ω → X} :
    IsDunfordChoquetIntegrable ν f ↔ IsWeaklyChoquetIntegrable ν f := Iff.rfl

theorem IsDunfordChoquetIntegrable.isWeaklyMeasurable {ν : Set Ω → ℝ} {f : Ω → X}
    (hf : IsDunfordChoquetIntegrable ν f) : IsWeaklyMeasurable f :=
  (isDunfordChoquetIntegrable_iff.mp hf).isWeaklyMeasurable

theorem IsDunfordChoquetIntegrable.isWeaklyChoquetIntegrableOn {ν : Set Ω → ℝ} {f : Ω → X}
    (hf : IsDunfordChoquetIntegrable ν f) {E : Set Ω} (hE : MeasurableSet E) :
    IsWeaklyChoquetIntegrableOn ν f E :=
  (isDunfordChoquetIntegrable_iff.mp hf).isWeaklyChoquetIntegrableOn hE

end Definitions

section PositiveHomogeneity

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Nonnegative scalar homogeneity of the Dunford-Choquet integral:
`I_f(E)(c • x^*) = c * I_f(E)(x^*)` for `c ≥ 0` when `ν` is a capacity. -/
theorem dunfordChoquetIntegral_smul_of_nonneg {ν : Set Ω → ℝ} (hν : SetCapacity.IsCapacity ν)
    (f : Ω → X) (E : Set Ω) {c : ℝ} (hc : 0 ≤ c) (xStar : StrongDual ℝ X) :
    dunfordChoquetIntegral ν f E (c • xStar) = c * dunfordChoquetIntegral ν f E xStar := by
  have hind : (E.indicator fun ω ↦ (c • xStar) (f ω)) =
      c • E.indicator (fun ω ↦ xStar (f ω)) := by
    ext ω
    by_cases hω : ω ∈ E <;> simp [hω, smul_eq_mul]
  rw [dunfordChoquetIntegral_apply, hind, hν.choquetIntegral_smul_of_nonneg hc,
    dunfordChoquetIntegral_apply]

/-- Evaluating `dunfordChoquetIntegral` at `0 : StrongDual ℝ X` yields `0`. -/
theorem dunfordChoquetIntegral_map_zero {ν : Set Ω → ℝ} (hν : SetCapacity.IsCapacity ν)
    (f : Ω → X) (E : Set Ω) : dunfordChoquetIntegral ν f E 0 = 0 := by
  simpa using dunfordChoquetIntegral_smul_of_nonneg hν f E le_rfl 0

/-- For any capacity `ν`, `dunfordChoquetIntegral ν f E` is positively homogeneous on
`StrongDual ℝ X`. -/
theorem isPositivelyHomogeneous_dunfordChoquetIntegral {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsCapacity ν) (f : Ω → X) (E : Set Ω) :
    Convex.IsPositivelyHomogeneous (dunfordChoquetIntegral ν f E) :=
  Convex.isPositivelyHomogeneous_iff.mpr fun xStar _ ht ↦
    dunfordChoquetIntegral_smul_of_nonneg hν f E ht xStar

/-- `dunfordChoquetIntegral ν f E` bundled in the real vector subspace
`Convex.posHomSubmodule (StrongDual ℝ X)` of positively homogeneous functions on `X^*`. -/
@[expose] noncomputable def dunfordChoquetPosHom {ν : Set Ω → ℝ} (hν : SetCapacity.IsCapacity ν)
    (f : Ω → X) (E : Set Ω) : Convex.posHomSubmodule (StrongDual ℝ X) :=
  ⟨dunfordChoquetIntegral ν f E, isPositivelyHomogeneous_dunfordChoquetIntegral hν f E⟩

@[simp, grind =]
theorem coe_dunfordChoquetPosHom {ν : Set Ω → ℝ} (hν : SetCapacity.IsCapacity ν)
    (f : Ω → X) (E : Set Ω) :
    (dunfordChoquetPosHom hν f E : StrongDual ℝ X → ℝ) = dunfordChoquetIntegral ν f E := rfl

/-- When `ν` is monotone and subadditive, `f` is weakly measurable, and `ω ↦ ‖f ω‖` is Choquet
integrable on `E`, `f` is weakly Choquet integrable on `E`. -/
theorem isWeaklyChoquetIntegrableOn_of_norm {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X} (hf : IsWeaklyMeasurable f) {E : Set Ω}
    (hE : MeasurableSet E) (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E) :
    IsWeaklyChoquetIntegrableOn ν f E := by
  refine ⟨hf, fun xStar ↦ ?_⟩
  rw [isChoquetIntegrableOn_iff] at hnorm ⊢
  have hsmul : IsChoquetIntegrable ν (‖xStar‖ • E.indicator fun ω ↦ ‖f ω‖) :=
    hnorm.smul_of_nonneg hν.isCapacity (norm_nonneg xStar)
  refine IsChoquetIntegrable.of_abs_le hν hsub
    ((isWeaklyMeasurable_iff.mp hf xStar).indicator hE) hsmul fun ω ↦ ?_
  by_cases hω : ω ∈ E
  · simp only [indicator_of_mem hω, Pi.smul_apply, smul_eq_mul, ← Real.norm_eq_abs]
    exact xStar.le_opNorm (f ω)
  · simp [hω]

/-- Under subadditivity and norm-Choquet integrability on `E`,
`|I_f(E)(x^*)| ≤ ‖x^*‖ * ∫_Ω ‖f‖ χ_E dν` for every `x^* : StrongDual ℝ X`. -/
theorem abs_dunfordChoquetIntegral_le_mul_choquetIntegral_norm {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X}
    (hf : IsWeaklyMeasurable f) {E : Set Ω} (hE : MeasurableSet E)
    (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E) (xStar : StrongDual ℝ X) :
    |dunfordChoquetIntegral ν f E xStar| ≤
      ‖xStar‖ * choquetIntegral ν (E.indicator fun ω ↦ ‖f ω‖) := by
  rw [isChoquetIntegrableOn_iff] at hnorm
  have hsmul : IsChoquetIntegrable ν (‖xStar‖ • E.indicator fun ω ↦ ‖f ω‖) :=
    hnorm.smul_of_nonneg hν.isCapacity (norm_nonneg xStar)
  rw [dunfordChoquetIntegral_apply,
    ← hν.isCapacity.choquetIntegral_smul_of_nonneg (norm_nonneg xStar)]
  refine abs_choquetIntegral_le_of_le hν hsub
    ((isWeaklyMeasurable_iff.mp hf xStar).indicator hE) hsmul fun ω ↦ ?_
  by_cases hω : ω ∈ E
  · simp only [indicator_of_mem hω, Pi.smul_apply, smul_eq_mul, ← Real.norm_eq_abs]
    exact xStar.le_opNorm (f ω)
  · simp [hω]

/-- Packaging `dunfordChoquetIntegral ν f E` into the Banach space
`Convex.BoundedPosHomFun (StrongDual ℝ X)` of positively homogeneous functions bounded on `B_{X^*}`
whenever `ν` is monotone and subadditive and `‖f‖` is Choquet integrable on `E`. -/
noncomputable def dunfordChoquetBoundedPosHom {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X} (hf : IsWeaklyMeasurable f) {E : Set Ω}
    (hE : MeasurableSet E) (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E) :
    Convex.BoundedPosHomFun (StrongDual ℝ X) :=
  Convex.BoundedPosHomFun.ofBound (dunfordChoquetIntegral ν f E)
    (isPositivelyHomogeneous_dunfordChoquetIntegral hν.isCapacity f E)
    (C := choquetIntegral ν (E.indicator fun ω ↦ ‖f ω‖)) fun xStar hx ↦ by
      have hx1 : ‖xStar‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx
      have h0 : 0 ≤ choquetIntegral ν (E.indicator fun ω ↦ ‖f ω‖) :=
        hν.choquetIntegral_nonneg (isChoquetIntegrableOn_iff.mp hnorm).measurable fun ω ↦
          indicator_nonneg (fun _ _ ↦ norm_nonneg _) ω
      exact (abs_dunfordChoquetIntegral_le_mul_choquetIntegral_norm hν hsub hf hE hnorm xStar).trans
        (by nlinarith)

theorem coe_dunfordChoquetBoundedPosHom {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X} (hf : IsWeaklyMeasurable f) {E : Set Ω}
    (hE : MeasurableSet E) (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E) :
    (dunfordChoquetBoundedPosHom hν hsub hf hE hnorm : StrongDual ℝ X → ℝ) =
      dunfordChoquetIntegral ν f E := by
  unfold dunfordChoquetBoundedPosHom
  rfl

@[simp, grind =]
theorem dunfordChoquetBoundedPosHom_apply {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X} (hf : IsWeaklyMeasurable f) {E : Set Ω}
    (hE : MeasurableSet E) (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E)
    (xStar : StrongDual ℝ X) :
    dunfordChoquetBoundedPosHom hν hsub hf hE hnorm xStar =
      dunfordChoquetIntegral ν f E xStar := by
  unfold dunfordChoquetBoundedPosHom
  rfl

/-- Norm bound `‖I_f(E)‖_ℋ ≤ ∫_Ω ‖f‖ χ_E dν` in `Convex.BoundedPosHomFun (StrongDual ℝ X)`. -/
theorem norm_dunfordChoquetBoundedPosHom_le {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X} (hf : IsWeaklyMeasurable f) {E : Set Ω}
    (hE : MeasurableSet E) (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E) :
    ‖dunfordChoquetBoundedPosHom hν hsub hf hE hnorm‖ ≤
      choquetIntegral ν (E.indicator fun ω ↦ ‖f ω‖) := by
  unfold dunfordChoquetBoundedPosHom
  exact Convex.BoundedPosHomFun.norm_ofBound_le _ _
    (hν.choquetIntegral_nonneg (isChoquetIntegrableOn_iff.mp hnorm).measurable fun ω ↦
      indicator_nonneg (fun _ _ ↦ norm_nonneg _) ω) _

end PositiveHomogeneity

section FiniteMeasureSpecialization

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- When `ν = μ.real` for a finite measure `μ` and `f` is weakly measurable, weak Choquet
integrability of `f` on a measurable set `E` is equivalent to classical Dunford integrability of
`E.indicator f` with respect to `μ`. -/
theorem isWeaklyChoquetIntegrableOn_measureReal_iff (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → X} (hf : IsWeaklyMeasurable f) {E : Set Ω} (hE : MeasurableSet E) :
    IsWeaklyChoquetIntegrableOn μ.real f E ↔ IsDunfordIntegrable (E.indicator f) μ := by
  rw [isWeaklyChoquetIntegrableOn_iff, isDunfordIntegrable_iff]
  refine ⟨fun ⟨_, h⟩ xStar ↦ ?_, fun h ↦ ⟨hf, fun xStar ↦ ?_⟩⟩
  · have hmeas : Measurable (fun ω ↦ xStar (E.indicator f ω)) := by
      rw [← indicator_strongDual_apply]
      exact (isWeaklyMeasurable_iff.mp hf xStar).indicator hE
    have hch : IsChoquetIntegrable μ.real (fun ω ↦ xStar (E.indicator f ω)) := by
      simpa only [indicator_strongDual_apply] using (isChoquetIntegrableOn_iff.mp (h xStar))
    exact (isChoquetIntegrable_measureReal_iff μ hmeas).mp hch
  · rw [isChoquetIntegrableOn_iff, indicator_strongDual_apply]
    have hmeas : Measurable (fun ω ↦ xStar (E.indicator f ω)) := by
      rw [← indicator_strongDual_apply]
      exact (isWeaklyMeasurable_iff.mp hf xStar).indicator hE
    exact (isChoquetIntegrable_measureReal_iff μ hmeas).mpr (h xStar)

/-- For a finite measure `μ` and weakly measurable `f`, Dunford-Choquet integrability with respect
to `μ.real` holds iff `E.indicator f` is Dunford integrable for every measurable `E`. -/
theorem isDunfordChoquetIntegrable_measureReal_iff (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → X} (hf : IsWeaklyMeasurable f) :
    IsDunfordChoquetIntegrable μ.real f ↔
      ∀ E : Set Ω, MeasurableSet E → IsDunfordIntegrable (E.indicator f) μ := by
  simp only [isDunfordChoquetIntegrable_iff, isWeaklyChoquetIntegrable_iff]
  exact forall₂_congr fun E hE ↦ isWeaklyChoquetIntegrableOn_measureReal_iff μ hf hE

/-- When `ν = μ.real` for a finite measure `μ`, the Dunford-Choquet integral of a weakly Choquet
integrable function `f` on `E` coincides pointwise with `MeasureTheory.dunfordExpectation`. -/
theorem dunfordChoquetIntegral_measureReal_eq_dunfordExpectation (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → X} {E : Set Ω} (hE : MeasurableSet E)
    (hf : IsWeaklyChoquetIntegrableOn μ.real f E) (xStar : StrongDual ℝ X) :
    dunfordChoquetIntegral μ.real f E xStar = dunfordExpectation (E.indicator f) μ xStar := by
  have hD : IsDunfordIntegrable (E.indicator f) μ :=
    (isWeaklyChoquetIntegrableOn_measureReal_iff μ hf.isWeaklyMeasurable hE).mp hf
  rw [dunfordChoquetIntegral_apply, indicator_strongDual_apply,
    choquetIntegral_measureReal_eq_integral μ (hD xStar), dunfordExpectation_apply hD]

/-- Consequently, when `ν = μ.real`, `I_f(E)` is represented by the bidual element
`dunfordExpectation (E.indicator f) μ : StrongDual ℝ (StrongDual ℝ X)`. -/
theorem dunfordChoquetIntegral_measureReal_mem_bidual (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → X} {E : Set Ω} (hE : MeasurableSet E)
    (hf : IsWeaklyChoquetIntegrableOn μ.real f E) :
    ∃ Φ : StrongDual ℝ (StrongDual ℝ X),
      ∀ xStar : StrongDual ℝ X, dunfordChoquetIntegral μ.real f E xStar = Φ xStar :=
  ⟨dunfordExpectation (E.indicator f) μ,
    dunfordChoquetIntegral_measureReal_eq_dunfordExpectation μ hE hf⟩

end FiniteMeasureSpecialization

section SupermodularNonlinearityWitness

/-- First measure `p = δ_{true} + δ_{false}` on `Bool` for the two-measure supermodular example
(with `p({true}) = 1`). -/
@[expose] noncomputable def remarkThreeMeasP : Measure Bool :=
  Measure.dirac true + Measure.dirac false

/-- Second measure `q = 2 • δ_{true}` on `Bool` for the two-measure supermodular example
(with `q({true}) = 2`). -/
@[expose] noncomputable def remarkThreeMeasQ : Measure Bool :=
  (2 : ℝ≥0∞) • Measure.dirac true

/-- Supermodular capacity `ν(A) = min (p(A), q(A))` on `Bool`, where `p({true}) = 1, p({false}) = 1`
and `q({true}) = 2, q({false}) = 0`. -/
@[expose] noncomputable def remarkThreeCap (A : Set Bool) : ℝ :=
  min (remarkThreeMeasP.real A) (remarkThreeMeasQ.real A)

theorem remarkThreeCap_def (A : Set Bool) :
    remarkThreeCap A = min (remarkThreeMeasP.real A) (remarkThreeMeasQ.real A) := rfl

@[simp, grind =]
theorem remarkThreeCap_apply (A : Set Bool) :
    remarkThreeCap A = min (remarkThreeMeasP.real A) (remarkThreeMeasQ.real A) := rfl

private lemma remarkThreeMeasP_real_apply (A : Set Bool) :
    remarkThreeMeasP.real A =
      @ite ℝ (true ∈ A) (Classical.propDecidable _) 1 0 +
        @ite ℝ (false ∈ A) (Classical.propDecidable _) 1 0 := by
  classical
  have hd : ∀ b : Bool, (Measure.dirac b) A ≠ ⊤ := fun b ↦
    measure_ne_top (Measure.dirac b) A
  rw [remarkThreeMeasP, measureReal_def, add_apply, ENNReal.toReal_add (hd true) (hd false)]
  have hval : ∀ b : Bool, ((Measure.dirac b A : ℝ≥0∞)).toReal = if b ∈ A then (1 : ℝ) else 0 := by
    intro b
    rw [Measure.dirac_apply' b MeasurableSpace.measurableSet_top]
    by_cases hb : b ∈ A <;> simp [hb]
  rw [hval true, hval false]

private lemma remarkThreeMeasQ_real_apply (A : Set Bool) :
    remarkThreeMeasQ.real A = @ite ℝ (true ∈ A) (Classical.propDecidable _) 2 0 := by
  classical
  rw [remarkThreeMeasQ, measureReal_def, smul_apply, smul_eq_mul,
    Measure.dirac_apply' true MeasurableSpace.measurableSet_top]
  by_cases ht : true ∈ A <;> simp [ht]

private lemma remarkThreeCap_eq_ite (A : Set Bool) :
    remarkThreeCap A =
      @ite ℝ (true ∈ A) (Classical.propDecidable _)
        (@ite ℝ (false ∈ A) (Classical.propDecidable _) 2 1) 0 := by
  classical
  rw [remarkThreeCap_apply, remarkThreeMeasP_real_apply, remarkThreeMeasQ_real_apply]
  by_cases ht : true ∈ A <;> by_cases hf : false ∈ A <;> simp [ht, hf]
  norm_num

/-- `remarkThreeCap` vanishes on `∅`. -/
theorem remarkThreeCap_empty : remarkThreeCap ∅ = 0 := by
  rw [remarkThreeCap_eq_ite]; simp

/-- `remarkThreeCap` evaluates to `1` on `{true}`. -/
theorem remarkThreeCap_singleton_true : remarkThreeCap {true} = 1 := by
  rw [remarkThreeCap_eq_ite]; simp

/-- `remarkThreeCap` evaluates to `0` on `{false}`. -/
theorem remarkThreeCap_singleton_false : remarkThreeCap {false} = 0 := by
  rw [remarkThreeCap_eq_ite]; simp

/-- `remarkThreeCap` evaluates to `2` on `Set.univ`. -/
theorem remarkThreeCap_univ : remarkThreeCap Set.univ = 2 := by
  rw [remarkThreeCap_eq_ite]; simp

/-- `remarkThreeCap` is a monotone capacity on `Bool`. -/
theorem isMonotone_remarkThreeCap : SetCapacity.IsMonotone remarkThreeCap := by
  classical
  refine ⟨⟨fun A _ ↦ ?_, remarkThreeCap_empty⟩, fun A B _ _ hAB ↦ ?_⟩
  · rw [remarkThreeCap_eq_ite]
    split_ifs <;> norm_num
  · rw [remarkThreeCap_eq_ite, remarkThreeCap_eq_ite]
    by_cases htA : true ∈ A
    · have htB : true ∈ B := hAB htA
      by_cases hfA : false ∈ A
      · have hfB : false ∈ B := hAB hfA
        simp [htA, hfA, htB, hfB]
      · by_cases hfB : false ∈ B <;> simp [htA, hfA, htB, hfB]
    · simp only [htA, ↓reduceIte]
      split_ifs <;> norm_num

/-- `remarkThreeCap` is supermodular on `Bool`. -/
theorem isSupermodular_remarkThreeCap : SetCapacity.IsSupermodular remarkThreeCap := by
  classical
  intro A B _ _
  simp only [remarkThreeCap_eq_ite, Set.mem_union, Set.mem_inter_iff]
  by_cases htA : true ∈ A <;> by_cases hfA : false ∈ A <;>
    by_cases htB : true ∈ B <;> by_cases hfB : false ∈ B <;>
    simp [htA, hfA, htB, hfB]
  norm_num

/-- On `Bool` with `remarkThreeCap`, `f _ = 1`, and `E = {true}`, the integral with respect to
`p` is `1` and with respect to `q` is `2`, while for every `α : ℝ` the Dunford-Choquet integral at
`α • id` equals `min α (2 * α)` (`= min (∫_E α f dp) (∫_E α f dq)`). -/
theorem dunfordChoquetIntegral_remarkThreeCap_apply (α : ℝ) :
    dunfordChoquetIntegral remarkThreeCap (fun _ : Bool ↦ (1 : ℝ)) {true}
      (α • ContinuousLinearMap.id ℝ ℝ) = Convex.minRealPosHom α := by
  have h1 : ({true} : Set Bool).indicator (fun _ ↦ (α • ContinuousLinearMap.id ℝ ℝ) 1) =
      ({true} : Set Bool).indicator fun _ ↦ α := by
    ext x
    by_cases hx : x ∈ ({true} : Set Bool) <;> simp [hx]
  rw [dunfordChoquetIntegral_apply, h1, Convex.minRealPosHom_apply]
  rcases le_total 0 α with hα | hα
  · rw [choquetIntegral_indicator_const_of_nonneg isMonotone_remarkThreeCap hα,
      remarkThreeCap_singleton_true, mul_one, min_eq_left (by linarith)]
  · rw [choquetIntegral_indicator_const_of_nonpos isMonotone_remarkThreeCap hα,
      SetCapacity.conjugate_apply, remarkThreeCap_univ]
    have hc : ({true} : Set Bool)ᶜ = {false} := by ext x; cases x <;> simp
    rw [hc, remarkThreeCap_singleton_false]
    norm_num
    rw [min_eq_right (by linarith)]
    ring

/-- Matching the representation in Remark 3: `I_f(E)(α • id)` equals the minimum of the Bochner
integrals `∫_E (α • id)(f) dp` and `∫_E (α • id)(f) dq` over `K = {p, q}`. -/
theorem dunfordChoquetIntegral_remarkThreeCap_eq_min_integral (α : ℝ) :
    dunfordChoquetIntegral remarkThreeCap (fun _ : Bool ↦ (1 : ℝ)) {true}
      (α • ContinuousLinearMap.id ℝ ℝ) =
      min (∫ _ in ({true} : Set Bool), (α • ContinuousLinearMap.id ℝ ℝ) 1 ∂remarkThreeMeasP)
          (∫ _ in ({true} : Set Bool), (α • ContinuousLinearMap.id ℝ ℝ) 1 ∂remarkThreeMeasQ) := by
  classical
  rw [dunfordChoquetIntegral_remarkThreeCap_apply, Convex.minRealPosHom_apply,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  have hp : remarkThreeMeasP.real {true} = 1 := by
    rw [remarkThreeMeasP_real_apply]; norm_num
  have hq : remarkThreeMeasQ.real {true} = 2 := by
    rw [remarkThreeMeasQ_real_apply]; norm_num
  rw [hp, hq]
  simp [mul_comm]

/-- `I_f(E)` fails additivity for `remarkThreeCap`, hence does not belong to `ℝ**`. -/
theorem dunfordChoquetIntegral_remarkThreeCap_not_additive :
    dunfordChoquetIntegral remarkThreeCap (fun _ : Bool ↦ (1 : ℝ)) {true}
        (((1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) + ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)) ≠
      dunfordChoquetIntegral remarkThreeCap (fun _ : Bool ↦ (1 : ℝ)) {true}
        ((1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) +
      dunfordChoquetIntegral remarkThreeCap (fun _ : Bool ↦ (1 : ℝ)) {true}
        ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) := by
  have hadd : ((1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) +
      ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) =
      ((1 + (-1) : ℝ) • ContinuousLinearMap.id ℝ ℝ) := by
    rw [← add_smul]
  rw [hadd, dunfordChoquetIntegral_remarkThreeCap_apply,
    dunfordChoquetIntegral_remarkThreeCap_apply, dunfordChoquetIntegral_remarkThreeCap_apply]
  exact Convex.minRealPosHom_not_additive

/-- No bidual element `Φ : StrongDual ℝ (StrongDual ℝ ℝ)` represents
`dunfordChoquetIntegral remarkThreeCap (fun _ ↦ 1) {true}` (nor any element of `ℝ`). -/
theorem dunfordChoquetIntegral_remarkThreeCap_notMem_bidual
    (Φ : StrongDual ℝ (StrongDual ℝ ℝ)) :
    ∃ xStar : StrongDual ℝ ℝ,
      dunfordChoquetIntegral remarkThreeCap (fun _ : Bool ↦ (1 : ℝ)) {true} xStar ≠ Φ xStar := by
  by_contra h
  push Not at h
  apply dunfordChoquetIntegral_remarkThreeCap_not_additive
  rw [h _, h _, h _, map_add]

end SupermodularNonlinearityWitness

end Papers.arxiv_2606_15170
