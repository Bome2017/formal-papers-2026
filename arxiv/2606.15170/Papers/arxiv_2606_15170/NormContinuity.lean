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

public import Papers.arxiv_2606_15170.Defs

import Mathlib.Order.Zorn

/-!
# Norm Continuity of the Indefinite Dunford-Choquet Capacity and Concluding Comments

This module formalizes the Banach-space-valued indefinite Dunford-Choquet capacity in `ℋ`,
its norm continuity (Theorem 2), and the concluding Comments 1 and 2 from Askoura's preprint
*The Dunford-Choquet integral* (`arXiv:2606.15170v1`), proved unconditionally under standard
Lean axioms:

1. **Bounded norm condition and `ℋ`-valued indefinite capacity**:
   `HasBoundedNormCondition` formalizes norm-Choquet integrability on every measurable set `E`,
   `indefiniteDunfordChoquetBounded` packages `E ↦ I_f(E)` into the Banach space
   `Convex.BoundedPosHomFun (StrongDual ℝ X)` of positively homogeneous functions bounded on
   `B_{X^*}`, and `IsNormContinuousFromBelow`, `IsNormContinuousFromAbove`, and
   `IsNormContinuous` express order-to-norm continuity of normed-group-valued set functions.
2. **Positive/negative part decomposition and direct norm continuity**:
   `dunfordChoquetPosPart` and `dunfordChoquetNegPart` formalize the source proof's positive and
   negative part decomposition (`I_f(E) = I^+_f(E) + I^-_f(E)`), monotonicity/antitonicity,
   monotone/antitone measurable-set limits, and bounded sequential weak* convergence lemmas;
   independently of Dini's theorem, `isNormContinuousFromAbove_indefiniteDunfordChoquetBounded`,
   `isNormContinuousFromBelow_indefiniteDunfordChoquetBounded`, and
   `isNormContinuous_indefiniteDunfordChoquetBounded` establish `IsNormContinuous` of
   `indefiniteDunfordChoquetBounded` directly for every real normed space `X` via the uniform
   nested-set norm bound `norm_indefiniteDunfordChoquetBounded_sub_le` and
   `tendsto_choquetIntegral_indicator_antitone_empty`.
3. **Restricted capacity integral vs. indicator integral**:
   `restrictedDunfordChoquetIntegral` integrates `x^* ∘ f` on the subtype `E` against
   `SetCapacity.restrict ν E`; on `Bool` with the monotone supermodular capacity
   `SetCapacity.unanimityBoolCapacity` and `f ≡ -1`, it disagrees with `dunfordChoquetIntegral`
   and fails weak superadditivity on disjoint measurable sets.
4. **Zorn's-lemma monotone capacity extension and integral coincidence**:
   `PartialMonotoneExtension` formalizes the partial-extension poset `(Σ, μ)` ordered by domain
   inclusion and restriction agreement; via `zorn_le` and the single-set outer extension step
   `μ̄(A) = sInf (μ '' {E ∈ Σ | A ⊆ E})`, every monotone capacity `ν` on `(Ω, 𝒜)` extends to a
   monotone capacity on `Set.univ`, and any set function agreeing with `ν` on measurable sets
   yields identical weak Choquet integrability and `dunfordChoquetIntegral`.

## Main declarations

- `Papers.arxiv_2606_15170.HasBoundedNormCondition`
- `Papers.arxiv_2606_15170.indefiniteDunfordChoquetBounded`
- `Papers.arxiv_2606_15170.IsNormContinuousFromBelow`
- `Papers.arxiv_2606_15170.IsNormContinuousFromAbove`
- `Papers.arxiv_2606_15170.IsNormContinuous`
- `Papers.arxiv_2606_15170.dunfordChoquetPosPart`
- `Papers.arxiv_2606_15170.dunfordChoquetNegPart`
- `Papers.arxiv_2606_15170.dunfordChoquetIntegral_eq_posPart_add_negPart`
- `Papers.arxiv_2606_15170.norm_indefiniteDunfordChoquetBounded_sub_le`
- `Papers.arxiv_2606_15170.isNormContinuousFromAbove_indefiniteDunfordChoquetBounded`
- `Papers.arxiv_2606_15170.isNormContinuousFromBelow_indefiniteDunfordChoquetBounded`
- `Papers.arxiv_2606_15170.isNormContinuous_indefiniteDunfordChoquetBounded`
- `Papers.arxiv_2606_15170.exists_nonadditive_normContinuous_indefiniteDunfordChoquetBounded`
- `Papers.arxiv_2606_15170.restrictedDunfordChoquetIntegral`
- `Papers.arxiv_2606_15170.dunfordChoquetIntegral_ne_restricted_unanimityBoolCapacity`
- `Papers.arxiv_2606_15170.restrictedDunfordChoquetIntegral_not_weaklySuperadditive`
- `Papers.arxiv_2606_15170.PartialMonotoneExtension`
- `Papers.arxiv_2606_15170.exists_monotoneOn_univ_extension_zorn`
- `Papers.arxiv_2606_15170.dunfordChoquetIntegral_congr_of_measurableSet`
- `Papers.arxiv_2606_15170.exists_monotoneOn_univ_extension_dunfordChoquetIntegral`

## Source correspondence

Compiled source `Dunford-Choquet22122018_copie_ArXiv.tex`
(`arXiv:2606.15170v1`, lines 351–391):
- Space `ℋ`, norm `‖·‖_ℋ`, and condition `\label{DCB}` on every measurable set `E`
  (lines 351–359) — `HasBoundedNormCondition`, `indefiniteDunfordChoquetBounded`,
  `IsNormContinuousFromBelow`, `IsNormContinuousFromAbove`, `IsNormContinuous`.
- `\label{TCON}` (Theorem 2, lines 361–380) — `dunfordChoquetPosPart`, `dunfordChoquetNegPart`,
  `dunfordChoquetIntegral_eq_posPart_add_negPart`,
  `norm_indefiniteDunfordChoquetBounded_sub_le`,
  `isNormContinuousFromAbove_indefiniteDunfordChoquetBounded`,
  `isNormContinuousFromBelow_indefiniteDunfordChoquetBounded`,
  `isNormContinuous_indefiniteDunfordChoquetBounded`.
- Comment 1 (lines 386–387) — `restrictedDunfordChoquetIntegral`,
  `dunfordChoquetIntegral_ne_restricted_unanimityBoolCapacity`,
  `restrictedDunfordChoquetIntegral_not_weaklySuperadditive`.
- Comment 2 (lines 388–390) — `PartialMonotoneExtension`,
  `exists_monotoneOn_univ_extension_zorn`,
  `isWeaklyChoquetIntegrableOn_congr_of_measurableSet`,
  `dunfordChoquetIntegral_congr_of_measurableSet`,
  `dunfordChoquetIntegral_outerExtension_eq`,
  `exists_monotoneOn_univ_extension_dunfordChoquetIntegral`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_15170

open Filter MeasureTheory Set
open scoped Topology

/-! ### Bounded Norm Condition, `ℋ`-Valued Indefinite Capacity, and Norm Continuity -/

section BoundedNormCondition

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X]

/-- A function `f : Ω → X` satisfies the *bounded norm condition* with respect to `ν` if
`ω ↦ ‖f ω‖` is Choquet integrable on every measurable set `E`. -/
def HasBoundedNormCondition (ν : Set Ω → ℝ) (f : Ω → X) : Prop :=
  ∀ E : Set Ω, MeasurableSet E → IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E

theorem hasBoundedNormCondition_def (ν : Set Ω → ℝ) (f : Ω → X) :
    HasBoundedNormCondition ν f ↔
      ∀ E : Set Ω, MeasurableSet E → IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E := by
  unfold HasBoundedNormCondition; exact Iff.rfl

@[simp, grind =]
theorem hasBoundedNormCondition_iff {ν : Set Ω → ℝ} {f : Ω → X} :
    HasBoundedNormCondition ν f ↔
      ∀ E : Set Ω, MeasurableSet E → IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E := by
  unfold HasBoundedNormCondition; exact Iff.rfl

/-- Specializing `HasBoundedNormCondition` to a measurable set `E`. -/
theorem HasBoundedNormCondition.isChoquetIntegrableOn {ν : Set Ω → ℝ} {f : Ω → X}
    (hnorm : HasBoundedNormCondition ν f) {E : Set Ω} (hE : MeasurableSet E) :
    IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E :=
  hasBoundedNormCondition_iff.mp hnorm E hE

/-- Global Choquet integrability of `ω ↦ ‖f ω‖` extracted from `HasBoundedNormCondition`. -/
theorem HasBoundedNormCondition.univ {ν : Set Ω → ℝ} {f : Ω → X}
    (hnorm : HasBoundedNormCondition ν f) :
    IsChoquetIntegrable ν (fun ω ↦ ‖f ω‖) :=
  isChoquetIntegrableOn_univ_iff.mp (hnorm.isChoquetIntegrableOn MeasurableSet.univ)

/-- For a monotone capacity `ν`, Choquet integrability of `‖f‖` on every measurable set is
equivalent to global Choquet integrability of `‖f‖` on `Ω`. -/
theorem hasBoundedNormCondition_iff_univ {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    {f : Ω → X} :
    HasBoundedNormCondition ν f ↔ IsChoquetIntegrable ν (fun ω ↦ ‖f ω‖) := by
  refine ⟨HasBoundedNormCondition.univ, fun huniv ↦ hasBoundedNormCondition_iff.mpr fun E hE ↦ ?_⟩
  have hsdiff := isChoquetIntegrableOn_sdiff_of_le hν hE.compl (fun _ ↦ norm_nonneg _)
    (isChoquetIntegrableOn_univ_iff.mpr huniv)
  have heq : (Set.univ : Set Ω) \ Eᶜ = E := by ext ω; simp
  rwa [heq] at hsdiff

end BoundedNormCondition

section BoundedIndefiniteCapacity

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Under monotonicity and subadditivity of `ν`, weak measurability together with
`HasBoundedNormCondition ν f` implies `IsDunfordChoquetIntegrable ν f`. -/
theorem HasBoundedNormCondition.isDunfordChoquetIntegrable {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X}
    (hf : IsWeaklyMeasurable f) (hnorm : HasBoundedNormCondition ν f) :
    IsDunfordChoquetIntegrable ν f :=
  isDunfordChoquetIntegrable_iff.mpr <| isWeaklyChoquetIntegrable_iff.mpr fun _ hE ↦
    isWeaklyChoquetIntegrableOn_of_norm hν hsub hf hE (hnorm.isChoquetIntegrableOn hE)

/-- The `ℋ`-valued indefinite Dunford-Choquet capacity sending each measurable set `E` to
`dunfordChoquetBoundedPosHom` in `Convex.BoundedPosHomFun (StrongDual ℝ X)` (and non-measurable
sets to `0`). -/
noncomputable def indefiniteDunfordChoquetBounded {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X}
    (hf : IsDunfordChoquetIntegrable ν f) (hnorm : HasBoundedNormCondition ν f) (E : Set Ω) :
    Convex.BoundedPosHomFun (StrongDual ℝ X) := by
  classical
  exact if hE : MeasurableSet E then
    dunfordChoquetBoundedPosHom hν hsub hf.isWeaklyMeasurable hE (hnorm.isChoquetIntegrableOn hE)
  else 0

theorem indefiniteDunfordChoquetBounded_def {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X}
    (hf : IsDunfordChoquetIntegrable ν f) (hnorm : HasBoundedNormCondition ν f) (E : Set Ω) :
    indefiniteDunfordChoquetBounded hν hsub hf hnorm E =
      @dite _ (MeasurableSet E) (Classical.propDecidable _)
        (fun hE ↦ dunfordChoquetBoundedPosHom hν hsub hf.isWeaklyMeasurable hE
          (hnorm.isChoquetIntegrableOn hE))
        (fun _ ↦ 0) := by
  unfold indefiniteDunfordChoquetBounded; rfl

@[simp, grind =]
theorem indefiniteDunfordChoquetBounded_of_measurableSet {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X}
    (hf : IsDunfordChoquetIntegrable ν f) (hnorm : HasBoundedNormCondition ν f) {E : Set Ω}
    (hE : MeasurableSet E) :
    indefiniteDunfordChoquetBounded hν hsub hf hnorm E =
      dunfordChoquetBoundedPosHom hν hsub hf.isWeaklyMeasurable hE
        (hnorm.isChoquetIntegrableOn hE) := by
  classical
  unfold indefiniteDunfordChoquetBounded
  split_ifs
  rfl

/-- Outside the measurable sets, `indefiniteDunfordChoquetBounded` takes the default value `0`. -/
theorem indefiniteDunfordChoquetBounded_of_not_measurableSet {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X}
    (hf : IsDunfordChoquetIntegrable ν f) (hnorm : HasBoundedNormCondition ν f) {E : Set Ω}
    (hE : ¬ MeasurableSet E) :
    indefiniteDunfordChoquetBounded hν hsub hf hnorm E = 0 := by
  classical
  unfold indefiniteDunfordChoquetBounded
  split_ifs
  rfl

/-- Vanishing of the `ℋ`-valued indefinite Dunford-Choquet capacity at `∅`. -/
theorem indefiniteDunfordChoquetBounded_empty {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X}
    (hf : IsDunfordChoquetIntegrable ν f) (hnorm : HasBoundedNormCondition ν f) :
    indefiniteDunfordChoquetBounded hν hsub hf hnorm ∅ = 0 := by
  ext xStar
  rw [indefiniteDunfordChoquetBounded_of_measurableSet hν hsub hf hnorm MeasurableSet.empty,
    dunfordChoquetBoundedPosHom_apply, dunfordChoquetIntegral_empty hν.isCapacity]
  rfl

/-- Pointwise evaluation of `indefiniteDunfordChoquetBounded` on a measurable set `E` recovers
`dunfordChoquetIntegral ν f E xStar`. -/
theorem indefiniteDunfordChoquetBounded_apply {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X}
    (hf : IsDunfordChoquetIntegrable ν f) (hnorm : HasBoundedNormCondition ν f) {E : Set Ω}
    (hE : MeasurableSet E) (xStar : StrongDual ℝ X) :
    indefiniteDunfordChoquetBounded hν hsub hf hnorm E xStar =
      dunfordChoquetIntegral ν f E xStar := by
  rw [indefiniteDunfordChoquetBounded_of_measurableSet hν hsub hf hnorm hE,
    dunfordChoquetBoundedPosHom_apply]

/-- Norm bound `‖I_f(E)‖_ℋ ≤ ∫_Ω ‖f‖ χ_E dν` on any measurable set `E`. -/
theorem norm_indefiniteDunfordChoquetBounded_le {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X}
    (hf : IsDunfordChoquetIntegrable ν f) (hnorm : HasBoundedNormCondition ν f) {E : Set Ω}
    (hE : MeasurableSet E) :
    ‖indefiniteDunfordChoquetBounded hν hsub hf hnorm E‖ ≤
      choquetIntegral ν (E.indicator fun ω ↦ ‖f ω‖) := by
  rw [indefiniteDunfordChoquetBounded_of_measurableSet hν hsub hf hnorm hE]
  exact norm_dunfordChoquetBoundedPosHom_le hν hsub hf.isWeaklyMeasurable hE
    (hnorm.isChoquetIntegrableOn hE)

end BoundedIndefiniteCapacity

section NormContinuityPredicates

variable {Ω Y : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup Y]

/-- A normed-group-valued set function `Φ : Set Ω → Y` is *continuous from below* on measurable
sets if `Φ (A n) → Φ (⋃ n, A n)` in norm along every increasing sequence of measurable sets. -/
def IsNormContinuousFromBelow (Φ : Set Ω → Y) : Prop :=
  ∀ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) → Monotone A →
    Tendsto (fun n ↦ Φ (A n)) atTop (𝓝 (Φ (⋃ n, A n)))

theorem isNormContinuousFromBelow_def (Φ : Set Ω → Y) :
    IsNormContinuousFromBelow Φ ↔ ∀ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) → Monotone A →
      Tendsto (fun n ↦ Φ (A n)) atTop (𝓝 (Φ (⋃ n, A n))) := by
  unfold IsNormContinuousFromBelow; exact Iff.rfl

@[simp, grind =]
theorem isNormContinuousFromBelow_iff {Φ : Set Ω → Y} :
    IsNormContinuousFromBelow Φ ↔ ∀ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) → Monotone A →
      Tendsto (fun n ↦ Φ (A n)) atTop (𝓝 (Φ (⋃ n, A n))) := by
  unfold IsNormContinuousFromBelow; exact Iff.rfl

/-- Characterization of `IsNormContinuousFromBelow` via `‖Φ (A n) - Φ (⋃ k, A k)‖ → 0`. -/
theorem isNormContinuousFromBelow_iff_tendsto_norm_sub_zero {Φ : Set Ω → Y} :
    IsNormContinuousFromBelow Φ ↔ ∀ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) → Monotone A →
      Tendsto (fun n ↦ ‖Φ (A n) - Φ (⋃ k, A k)‖) atTop (𝓝 0) := by
  rw [isNormContinuousFromBelow_iff]
  exact forall₃_congr fun _ _ _ ↦ tendsto_iff_norm_sub_tendsto_zero

/-- Apply `IsNormContinuousFromBelow` to an increasing sequence of measurable sets. -/
theorem IsNormContinuousFromBelow.tendsto {Φ : Set Ω → Y} (h : IsNormContinuousFromBelow Φ)
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A) :
    Tendsto (fun n ↦ Φ (A n)) atTop (𝓝 (Φ (⋃ n, A n))) :=
  isNormContinuousFromBelow_iff.mp h A hA hmono

/-- Norm-difference formulation of `IsNormContinuousFromBelow.tendsto`. -/
theorem IsNormContinuousFromBelow.tendsto_norm_sub_zero {Φ : Set Ω → Y}
    (h : IsNormContinuousFromBelow Φ) {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    (hmono : Monotone A) :
    Tendsto (fun n ↦ ‖Φ (A n) - Φ (⋃ k, A k)‖) atTop (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (h.tendsto hA hmono)

/-- A normed-group-valued set function `Φ : Set Ω → Y` is *continuous from above* on measurable
sets if `Φ (A n) → Φ (⋂ n, A n)` in norm along every decreasing sequence of measurable sets. -/
def IsNormContinuousFromAbove (Φ : Set Ω → Y) : Prop :=
  ∀ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) → Antitone A →
    Tendsto (fun n ↦ Φ (A n)) atTop (𝓝 (Φ (⋂ n, A n)))

theorem isNormContinuousFromAbove_def (Φ : Set Ω → Y) :
    IsNormContinuousFromAbove Φ ↔ ∀ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) → Antitone A →
      Tendsto (fun n ↦ Φ (A n)) atTop (𝓝 (Φ (⋂ n, A n))) := by
  unfold IsNormContinuousFromAbove; exact Iff.rfl

@[simp, grind =]
theorem isNormContinuousFromAbove_iff {Φ : Set Ω → Y} :
    IsNormContinuousFromAbove Φ ↔ ∀ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) → Antitone A →
      Tendsto (fun n ↦ Φ (A n)) atTop (𝓝 (Φ (⋂ n, A n))) := by
  unfold IsNormContinuousFromAbove; exact Iff.rfl

/-- Characterization of `IsNormContinuousFromAbove` via `‖Φ (A n) - Φ (⋂ k, A k)‖ → 0`. -/
theorem isNormContinuousFromAbove_iff_tendsto_norm_sub_zero {Φ : Set Ω → Y} :
    IsNormContinuousFromAbove Φ ↔ ∀ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) → Antitone A →
      Tendsto (fun n ↦ ‖Φ (A n) - Φ (⋂ k, A k)‖) atTop (𝓝 0) := by
  rw [isNormContinuousFromAbove_iff]
  exact forall₃_congr fun _ _ _ ↦ tendsto_iff_norm_sub_tendsto_zero

/-- Apply `IsNormContinuousFromAbove` to a decreasing sequence of measurable sets. -/
theorem IsNormContinuousFromAbove.tendsto {Φ : Set Ω → Y} (h : IsNormContinuousFromAbove Φ)
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) (hanti : Antitone A) :
    Tendsto (fun n ↦ Φ (A n)) atTop (𝓝 (Φ (⋂ n, A n))) :=
  isNormContinuousFromAbove_iff.mp h A hA hanti

/-- Norm-difference formulation of `IsNormContinuousFromAbove.tendsto`. -/
theorem IsNormContinuousFromAbove.tendsto_norm_sub_zero {Φ : Set Ω → Y}
    (h : IsNormContinuousFromAbove Φ) {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    (hanti : Antitone A) :
    Tendsto (fun n ↦ ‖Φ (A n) - Φ (⋂ k, A k)‖) atTop (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (h.tendsto hA hanti)

/-- A normed-group-valued set function `Φ : Set Ω → Y` is *norm-continuous* on measurable sets if
it is continuous both from below and from above. -/
def IsNormContinuous (Φ : Set Ω → Y) : Prop :=
  IsNormContinuousFromBelow Φ ∧ IsNormContinuousFromAbove Φ

theorem isNormContinuous_def (Φ : Set Ω → Y) :
    IsNormContinuous Φ ↔ IsNormContinuousFromBelow Φ ∧ IsNormContinuousFromAbove Φ := by
  unfold IsNormContinuous; exact Iff.rfl

@[simp, grind =]
theorem isNormContinuous_iff {Φ : Set Ω → Y} :
    IsNormContinuous Φ ↔ IsNormContinuousFromBelow Φ ∧ IsNormContinuousFromAbove Φ := by
  unfold IsNormContinuous; exact Iff.rfl

/-- Continuity from below extracted from `IsNormContinuous`. -/
theorem IsNormContinuous.below {Φ : Set Ω → Y} (h : IsNormContinuous Φ) :
    IsNormContinuousFromBelow Φ := (isNormContinuous_iff.mp h).1

/-- Continuity from above extracted from `IsNormContinuous`. -/
theorem IsNormContinuous.above {Φ : Set Ω → Y} (h : IsNormContinuous Φ) :
    IsNormContinuousFromAbove Φ := (isNormContinuous_iff.mp h).2

/-- For real-valued set functions, `IsNormContinuousFromBelow` coincides with
`SetCapacity.IsContinuousFromBelow`. -/
theorem isNormContinuousFromBelow_real_iff {ν : Set Ω → ℝ} :
    IsNormContinuousFromBelow ν ↔ SetCapacity.IsContinuousFromBelow ν := by
  rw [isNormContinuousFromBelow_iff, SetCapacity.isContinuousFromBelow_iff]

/-- For real-valued set functions, `IsNormContinuousFromAbove` coincides with
`SetCapacity.IsContinuousFromAbove`. -/
theorem isNormContinuousFromAbove_real_iff {ν : Set Ω → ℝ} :
    IsNormContinuousFromAbove ν ↔ SetCapacity.IsContinuousFromAbove ν := by
  rw [isNormContinuousFromAbove_iff, SetCapacity.isContinuousFromAbove_iff]

/-- For real-valued set functions, `IsNormContinuous` coincides with
`SetCapacity.IsContinuous`. -/
theorem isNormContinuous_real_iff {ν : Set Ω → ℝ} :
    IsNormContinuous ν ↔ SetCapacity.IsContinuous ν := by
  rw [isNormContinuous_iff, SetCapacity.isContinuous_iff, isNormContinuousFromBelow_real_iff,
    isNormContinuousFromAbove_real_iff]

end NormContinuityPredicates

/-! ### Positive/Negative Part Decomposition and Norm Continuity of `I_f` -/

section PosNegPartDefs

variable {Ω X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma indicator_max_zero_eq {α : Type*} (E : Set α) (g : α → ℝ) :
    (E.indicator fun ω ↦ max (g ω) 0) = fun ω ↦ max (E.indicator g ω) 0 := by
  ext ω; by_cases hω : ω ∈ E <;> simp [hω]

private lemma indicator_min_zero_eq {α : Type*} (E : Set α) (g : α → ℝ) :
    (E.indicator fun ω ↦ min (g ω) 0) = fun ω ↦ min (E.indicator g ω) 0 := by
  ext ω; by_cases hω : ω ∈ E <;> simp [hω]

/-- Positive scalar integrand part `∫_Ω (x^* f)^+ χ_E dν` of the Dunford-Choquet integral. -/
noncomputable def dunfordChoquetPosPart (ν : Set Ω → ℝ) (f : Ω → X) (E : Set Ω)
    (xStar : StrongDual ℝ X) : ℝ :=
  choquetIntegral ν (E.indicator fun ω ↦ max (xStar (f ω)) 0)

theorem dunfordChoquetPosPart_def (ν : Set Ω → ℝ) (f : Ω → X) (E : Set Ω) :
    dunfordChoquetPosPart ν f E =
      fun xStar : StrongDual ℝ X ↦ choquetIntegral ν (E.indicator fun ω ↦ max (xStar (f ω)) 0) :=
  by unfold dunfordChoquetPosPart; rfl

@[simp, grind =]
theorem dunfordChoquetPosPart_apply (ν : Set Ω → ℝ) (f : Ω → X) (E : Set Ω)
    (xStar : StrongDual ℝ X) :
    dunfordChoquetPosPart ν f E xStar =
      choquetIntegral ν (E.indicator fun ω ↦ max (xStar (f ω)) 0) := by
  unfold dunfordChoquetPosPart; rfl

/-- Negative scalar integrand part `∫_Ω -(x^* f)^- χ_E dν = ∫_Ω min(x^* f, 0) χ_E dν` of the
Dunford-Choquet integral. -/
noncomputable def dunfordChoquetNegPart (ν : Set Ω → ℝ) (f : Ω → X) (E : Set Ω)
    (xStar : StrongDual ℝ X) : ℝ :=
  choquetIntegral ν (E.indicator fun ω ↦ min (xStar (f ω)) 0)

theorem dunfordChoquetNegPart_def (ν : Set Ω → ℝ) (f : Ω → X) (E : Set Ω) :
    dunfordChoquetNegPart ν f E =
      fun xStar : StrongDual ℝ X ↦ choquetIntegral ν (E.indicator fun ω ↦ min (xStar (f ω)) 0) :=
  by unfold dunfordChoquetNegPart; rfl

@[simp, grind =]
theorem dunfordChoquetNegPart_apply (ν : Set Ω → ℝ) (f : Ω → X) (E : Set Ω)
    (xStar : StrongDual ℝ X) :
    dunfordChoquetNegPart ν f E xStar =
      choquetIntegral ν (E.indicator fun ω ↦ min (xStar (f ω)) 0) := by
  unfold dunfordChoquetNegPart; rfl

private lemma tendsto_indicator_iInter_of_antitone {α : Type*} {A : ℕ → Set α}
    (hanti : Antitone A) (g : α → ℝ) (ω : α) :
    Tendsto (fun n ↦ (A n).indicator g ω) atTop (𝓝 ((⋂ k, A k).indicator g ω)) := by
  by_cases hω : ω ∈ ⋂ k, A k
  · exact tendsto_const_nhds.congr fun n ↦
      (by rw [indicator_of_mem (mem_iInter.mp hω n), indicator_of_mem hω])
  · obtain ⟨N, hN⟩ := by simpa only [mem_iInter, not_forall] using hω
    rw [indicator_of_notMem hω]
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦
      (indicator_of_notMem (fun hωn ↦ hN (hanti hn hωn)) g).symm⟩)

private lemma tendsto_indicator_iUnion_of_monotone {α : Type*} {A : ℕ → Set α}
    (hmono : Monotone A) (g : α → ℝ) (ω : α) :
    Tendsto (fun n ↦ (A n).indicator g ω) atTop (𝓝 ((⋃ k, A k).indicator g ω)) := by
  by_cases hω : ω ∈ ⋃ k, A k
  · obtain ⟨N, hN⟩ := mem_iUnion.mp hω
    rw [indicator_of_mem hω]
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦
      (indicator_of_mem (hmono hn hN) g).symm⟩)
  · exact tendsto_const_nhds.congr fun n ↦
      (by rw [indicator_of_notMem (fun hωn ↦ hω (mem_iUnion.mpr ⟨n, hωn⟩)),
        indicator_of_notMem hω])

private lemma abs_max_zero_le_norm (xStar : StrongDual ℝ X) (x : X) :
    |max (xStar x) 0| ≤ ‖xStar‖ * ‖x‖ := by
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using xStar.le_opNorm x))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma abs_min_zero_le_norm (xStar : StrongDual ℝ X) (x : X) :
    |min (xStar x) 0| ≤ ‖xStar‖ * ‖x‖ := by
  rw [abs_of_nonpos (min_le_right _ _), neg_le]
  refine le_min ?_ (neg_nonpos.mpr (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  rw [neg_le]
  exact (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using xStar.le_opNorm x)

end PosNegPartDefs

section PosNegPartAndNormContinuity

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Comonotone positive/negative part decomposition of the Dunford-Choquet integral:
`I_f(E) x^* = ∫_Ω (x^* f)^+ χ_E dν + ∫_Ω -(x^* f)^- χ_E dν`. -/
theorem dunfordChoquetIntegral_eq_posPart_add_negPart {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsCapacity ν) (f : Ω → X) (E : Set Ω) (xStar : StrongDual ℝ X) :
    dunfordChoquetIntegral ν f E xStar =
      dunfordChoquetPosPart ν f E xStar + dunfordChoquetNegPart ν f E xStar := by
  rw [dunfordChoquetIntegral_apply, choquetIntegral_eq_add_max_zero_min_zero hν,
    dunfordChoquetPosPart_apply, dunfordChoquetNegPart_apply,
    indicator_max_zero_eq, indicator_min_zero_eq]

/-- Nonnegativity of `dunfordChoquetPosPart` for a monotone capacity `ν` and measurable `E`. -/
theorem dunfordChoquetPosPart_nonneg {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν) {f : Ω → X}
    (hf : IsWeaklyMeasurable f) {E : Set Ω} (hE : MeasurableSet E) (xStar : StrongDual ℝ X) :
    0 ≤ dunfordChoquetPosPart ν f E xStar :=
  hν.choquetIntegral_nonneg (((isWeaklyMeasurable_iff.mp hf xStar).max measurable_const).indicator
    hE) fun ω ↦ indicator_nonneg (fun _ _ ↦ le_max_right _ _) ω

/-- Nonpositivity of `dunfordChoquetNegPart` for a monotone capacity `ν` and measurable `E`. -/
theorem dunfordChoquetNegPart_nonpos {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν) {f : Ω → X}
    (hf : IsWeaklyMeasurable f) {E : Set Ω} (hE : MeasurableSet E) (xStar : StrongDual ℝ X) :
    dunfordChoquetNegPart ν f E xStar ≤ 0 :=
  choquetIntegral_nonpos hν (((isWeaklyMeasurable_iff.mp hf xStar).min measurable_const).indicator
    hE) fun ω ↦ indicator_nonpos (fun _ _ ↦ min_le_right _ _) ω

/-- Inclusion monotonicity of `dunfordChoquetPosPart` across measurable sets `A ⊆ B`. -/
theorem dunfordChoquetPosPart_mono {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν) {f : Ω → X}
    (hf : IsDunfordChoquetIntegrable ν f) {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : A ⊆ B) (xStar : StrongDual ℝ X) :
    dunfordChoquetPosPart ν f A xStar ≤ dunfordChoquetPosPart ν f B xStar := by
  have hIA : IsChoquetIntegrable ν (A.indicator fun ω ↦ max (xStar (f ω)) 0) := by
    rw [indicator_max_zero_eq]
    exact (isChoquetIntegrableOn_iff.mp
      ((hf.isWeaklyChoquetIntegrableOn hA).isChoquetIntegrableOn xStar)).max_zero
  have hIB : IsChoquetIntegrable ν (B.indicator fun ω ↦ max (xStar (f ω)) 0) := by
    rw [indicator_max_zero_eq]
    exact (isChoquetIntegrableOn_iff.mp
      ((hf.isWeaklyChoquetIntegrableOn hB).isChoquetIntegrableOn xStar)).max_zero
  rw [dunfordChoquetPosPart_apply, dunfordChoquetPosPart_apply]
  refine hIA.choquetIntegral_mono hν hIB fun ω ↦ ?_
  by_cases hωA : ω ∈ A
  · simp [hωA, hAB hωA]
  · simp only [indicator_of_notMem hωA]
    exact indicator_nonneg (fun _ _ ↦ le_max_right _ _) ω

/-- Inclusion antitonicity of `dunfordChoquetNegPart` across measurable sets `A ⊆ B` (since the
integrand `min (x^* (f ω)) 0` is nonpositive). -/
theorem dunfordChoquetNegPart_anti {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν) {f : Ω → X}
    (hf : IsDunfordChoquetIntegrable ν f) {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : A ⊆ B) (xStar : StrongDual ℝ X) :
    dunfordChoquetNegPart ν f B xStar ≤ dunfordChoquetNegPart ν f A xStar := by
  have hIA : IsChoquetIntegrable ν (A.indicator fun ω ↦ min (xStar (f ω)) 0) := by
    rw [indicator_min_zero_eq]
    exact (isChoquetIntegrableOn_iff.mp
      ((hf.isWeaklyChoquetIntegrableOn hA).isChoquetIntegrableOn xStar)).min_zero hν.isCapacity
  have hIB : IsChoquetIntegrable ν (B.indicator fun ω ↦ min (xStar (f ω)) 0) := by
    rw [indicator_min_zero_eq]
    exact (isChoquetIntegrableOn_iff.mp
      ((hf.isWeaklyChoquetIntegrableOn hB).isChoquetIntegrableOn xStar)).min_zero hν.isCapacity
  rw [dunfordChoquetNegPart_apply, dunfordChoquetNegPart_apply]
  refine hIB.choquetIntegral_mono hν hIA fun ω ↦ ?_
  by_cases hωA : ω ∈ A
  · simp [hωA, hAB hωA]
  · simp only [indicator_of_notMem hωA]
    exact indicator_nonpos (fun _ _ ↦ min_le_right _ _) ω

/-- Along a decreasing sequence of measurable sets `A`, `dunfordChoquetPosPart ν f (A n) xStar`
decreases monotonically. -/
theorem antitone_dunfordChoquetPosPart_of_antitone {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    {f : Ω → X} (hf : IsDunfordChoquetIntegrable ν f) {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet (A n)) (hanti : Antitone A) (xStar : StrongDual ℝ X) :
    Antitone (fun n ↦ dunfordChoquetPosPart ν f (A n) xStar) :=
  fun m n hmn ↦ dunfordChoquetPosPart_mono hν hf (hA n) (hA m) (hanti hmn) xStar

/-- Along an increasing sequence of measurable sets `A`, `dunfordChoquetPosPart ν f (A n) xStar`
increases monotonically. -/
theorem monotone_dunfordChoquetPosPart_of_monotone {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    {f : Ω → X} (hf : IsDunfordChoquetIntegrable ν f) {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A) (xStar : StrongDual ℝ X) :
    Monotone (fun n ↦ dunfordChoquetPosPart ν f (A n) xStar) :=
  fun m n hmn ↦ dunfordChoquetPosPart_mono hν hf (hA m) (hA n) (hmono hmn) xStar

/-- Along a decreasing sequence of measurable sets `A`, `dunfordChoquetNegPart ν f (A n) xStar`
increases monotonically. -/
theorem monotone_dunfordChoquetNegPart_of_antitone {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    {f : Ω → X} (hf : IsDunfordChoquetIntegrable ν f) {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet (A n)) (hanti : Antitone A) (xStar : StrongDual ℝ X) :
    Monotone (fun n ↦ dunfordChoquetNegPart ν f (A n) xStar) :=
  fun m n hmn ↦ dunfordChoquetNegPart_anti hν hf (hA n) (hA m) (hanti hmn) xStar

/-- Along an increasing sequence of measurable sets `A`, `dunfordChoquetNegPart ν f (A n) xStar`
decreases monotonically. -/
theorem antitone_dunfordChoquetNegPart_of_monotone {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    {f : Ω → X} (hf : IsDunfordChoquetIntegrable ν f) {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A) (xStar : StrongDual ℝ X) :
    Antitone (fun n ↦ dunfordChoquetNegPart ν f (A n) xStar) :=
  fun m n hmn ↦ dunfordChoquetNegPart_anti hν hf (hA m) (hA n) (hmono hmn) xStar

private lemma tendsto_choquetIntegral_indicator_iInter_of_le_norm {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν)
    (hcont : SetCapacity.IsContinuousFromAbove ν) {f : Ω → X}
    (hnorm : HasBoundedNormCondition ν f) {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    (hanti : Antitone A) {g : Ω → ℝ} (hg_meas : Measurable g) (xStar : StrongDual ℝ X)
    (hle : ∀ ω, |g ω| ≤ ‖xStar‖ * ‖f ω‖) :
    Tendsto (fun n ↦ choquetIntegral ν ((A n).indicator g)) atTop
      (𝓝 (choquetIntegral ν ((⋂ k, A k).indicator g))) :=
  (tendsto_choquetIntegral_of_dominated hν hsub hcont (fun n ↦ hg_meas.indicator (hA n))
    (tendsto_indicator_iInter_of_antitone hanti g)
    (hnorm.univ.smul_of_nonneg hν.isCapacity (norm_nonneg xStar)) fun n ω ↦ by
      by_cases hω : ω ∈ A n
      · simpa only [indicator_of_mem hω, Pi.smul_apply, smul_eq_mul] using hle ω
      · simp [hω, mul_nonneg (norm_nonneg xStar) (norm_nonneg (f ω))]).2.2

private lemma tendsto_choquetIntegral_indicator_iUnion_of_le_norm {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν)
    (hcont : SetCapacity.IsContinuousFromAbove ν) {f : Ω → X}
    (hnorm : HasBoundedNormCondition ν f) {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    (hmono : Monotone A) {g : Ω → ℝ} (hg_meas : Measurable g) (xStar : StrongDual ℝ X)
    (hle : ∀ ω, |g ω| ≤ ‖xStar‖ * ‖f ω‖) :
    Tendsto (fun n ↦ choquetIntegral ν ((A n).indicator g)) atTop
      (𝓝 (choquetIntegral ν ((⋃ k, A k).indicator g))) :=
  (tendsto_choquetIntegral_of_dominated hν hsub hcont (fun n ↦ hg_meas.indicator (hA n))
    (tendsto_indicator_iUnion_of_monotone hmono g)
    (hnorm.univ.smul_of_nonneg hν.isCapacity (norm_nonneg xStar)) fun n ω ↦ by
      by_cases hω : ω ∈ A n
      · simpa only [indicator_of_mem hω, Pi.smul_apply, smul_eq_mul] using hle ω
      · simp [hω, mul_nonneg (norm_nonneg xStar) (norm_nonneg (f ω))]).2.2

/-- Along `A_n ↓ ⋂ k, A k`, `dunfordChoquetPosPart ν f (A n) xStar` converges to
`dunfordChoquetPosPart ν f (⋂ k, A k) xStar`. -/
theorem tendsto_dunfordChoquetPosPart_iInter {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) (hcont : SetCapacity.IsContinuousFromAbove ν)
    {f : Ω → X} (hf : IsDunfordChoquetIntegrable ν f) (hnorm : HasBoundedNormCondition ν f)
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) (hanti : Antitone A)
    (xStar : StrongDual ℝ X) :
    Tendsto (fun n ↦ dunfordChoquetPosPart ν f (A n) xStar) atTop
      (𝓝 (dunfordChoquetPosPart ν f (⋂ k, A k) xStar)) := by
  simp_rw [dunfordChoquetPosPart_apply]
  exact tendsto_choquetIntegral_indicator_iInter_of_le_norm hν hsub hcont hnorm hA hanti
    ((isWeaklyMeasurable_iff.mp hf.isWeaklyMeasurable xStar).max measurable_const) xStar
    fun ω ↦ abs_max_zero_le_norm xStar (f ω)

/-- Along `A_n ↓ ⋂ k, A k`, `dunfordChoquetNegPart ν f (A n) xStar` converges to
`dunfordChoquetNegPart ν f (⋂ k, A k) xStar`. -/
theorem tendsto_dunfordChoquetNegPart_iInter {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) (hcont : SetCapacity.IsContinuousFromAbove ν)
    {f : Ω → X} (hf : IsDunfordChoquetIntegrable ν f) (hnorm : HasBoundedNormCondition ν f)
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) (hanti : Antitone A)
    (xStar : StrongDual ℝ X) :
    Tendsto (fun n ↦ dunfordChoquetNegPart ν f (A n) xStar) atTop
      (𝓝 (dunfordChoquetNegPart ν f (⋂ k, A k) xStar)) := by
  simp_rw [dunfordChoquetNegPart_apply]
  exact tendsto_choquetIntegral_indicator_iInter_of_le_norm hν hsub hcont hnorm hA hanti
    ((isWeaklyMeasurable_iff.mp hf.isWeaklyMeasurable xStar).min measurable_const) xStar
    fun ω ↦ abs_min_zero_le_norm xStar (f ω)

/-- Along `A_n ↑ ⋃ k, A k`, `dunfordChoquetPosPart ν f (A n) xStar` converges to
`dunfordChoquetPosPart ν f (⋃ k, A k) xStar`. -/
theorem tendsto_dunfordChoquetPosPart_iUnion {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) (hcont : SetCapacity.IsContinuousFromAbove ν)
    {f : Ω → X} (hf : IsDunfordChoquetIntegrable ν f) (hnorm : HasBoundedNormCondition ν f)
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A)
    (xStar : StrongDual ℝ X) :
    Tendsto (fun n ↦ dunfordChoquetPosPart ν f (A n) xStar) atTop
      (𝓝 (dunfordChoquetPosPart ν f (⋃ k, A k) xStar)) := by
  simp_rw [dunfordChoquetPosPart_apply]
  exact tendsto_choquetIntegral_indicator_iUnion_of_le_norm hν hsub hcont hnorm hA hmono
    ((isWeaklyMeasurable_iff.mp hf.isWeaklyMeasurable xStar).max measurable_const) xStar
    fun ω ↦ abs_max_zero_le_norm xStar (f ω)

/-- Along `A_n ↑ ⋃ k, A k`, `dunfordChoquetNegPart ν f (A n) xStar` converges to
`dunfordChoquetNegPart ν f (⋃ k, A k) xStar`. -/
theorem tendsto_dunfordChoquetNegPart_iUnion {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) (hcont : SetCapacity.IsContinuousFromAbove ν)
    {f : Ω → X} (hf : IsDunfordChoquetIntegrable ν f) (hnorm : HasBoundedNormCondition ν f)
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A)
    (xStar : StrongDual ℝ X) :
    Tendsto (fun n ↦ dunfordChoquetNegPart ν f (A n) xStar) atTop
      (𝓝 (dunfordChoquetNegPart ν f (⋃ k, A k) xStar)) := by
  simp_rw [dunfordChoquetNegPart_apply]
  exact tendsto_choquetIntegral_indicator_iUnion_of_le_norm hν hsub hcont hnorm hA hmono
    ((isWeaklyMeasurable_iff.mp hf.isWeaklyMeasurable xStar).min measurable_const) xStar
    fun ω ↦ abs_min_zero_le_norm xStar (f ω)

/-- Sequential weak* continuity of `dunfordChoquetPosPart` along any norm-bounded pointwise
convergent sequence in `StrongDual ℝ X` (in particular on `B_{X^*}`). -/
theorem tendsto_dunfordChoquetPosPart_of_weakStar_tendsto {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν)
    (hcont : SetCapacity.IsContinuousFromAbove ν) {f : Ω → X} (hf : IsWeaklyMeasurable f)
    {B : Set Ω} (hB : MeasurableSet B) (hnormB : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) B)
    {xStar_seq : ℕ → StrongDual ℝ X} {xStar : StrongDual ℝ X} {M : ℝ} (hM0 : 0 ≤ M)
    (hbdd : ∀ n, ‖xStar_seq n‖ ≤ M)
    (hwstar : ∀ x : X, Tendsto (fun n ↦ xStar_seq n x) atTop (𝓝 (xStar x))) :
    Tendsto (fun n ↦ dunfordChoquetPosPart ν f B (xStar_seq n)) atTop
      (𝓝 (dunfordChoquetPosPart ν f B xStar)) := by
  simp_rw [dunfordChoquetPosPart_apply]
  exact (tendsto_choquetIntegral_of_dominated hν hsub hcont
    (fun n ↦ ((isWeaklyMeasurable_iff.mp hf (xStar_seq n)).max measurable_const).indicator hB)
    (fun ω ↦ by
      by_cases hω : ω ∈ B
      · simp only [indicator_of_mem hω]; exact (hwstar (f ω)).max tendsto_const_nhds
      · simp [hω])
    ((isChoquetIntegrableOn_iff.mp hnormB).smul_of_nonneg hν.isCapacity hM0) fun n ω ↦ by
      by_cases hω : ω ∈ B
      · simp only [indicator_of_mem hω, Pi.smul_apply, smul_eq_mul]
        exact (abs_max_zero_le_norm (xStar_seq n) (f ω)).trans
          (mul_le_mul_of_nonneg_right (hbdd n) (norm_nonneg (f ω)))
      · simp [hω]).2.2

/-- Sequential weak* continuity of `dunfordChoquetNegPart` along any norm-bounded pointwise
convergent sequence in `StrongDual ℝ X` (in particular on `B_{X^*}`). -/
theorem tendsto_dunfordChoquetNegPart_of_weakStar_tendsto {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν)
    (hcont : SetCapacity.IsContinuousFromAbove ν) {f : Ω → X} (hf : IsWeaklyMeasurable f)
    {B : Set Ω} (hB : MeasurableSet B) (hnormB : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) B)
    {xStar_seq : ℕ → StrongDual ℝ X} {xStar : StrongDual ℝ X} {M : ℝ} (hM0 : 0 ≤ M)
    (hbdd : ∀ n, ‖xStar_seq n‖ ≤ M)
    (hwstar : ∀ x : X, Tendsto (fun n ↦ xStar_seq n x) atTop (𝓝 (xStar x))) :
    Tendsto (fun n ↦ dunfordChoquetNegPart ν f B (xStar_seq n)) atTop
      (𝓝 (dunfordChoquetNegPart ν f B xStar)) := by
  simp_rw [dunfordChoquetNegPart_apply]
  exact (tendsto_choquetIntegral_of_dominated hν hsub hcont
    (fun n ↦ ((isWeaklyMeasurable_iff.mp hf (xStar_seq n)).min measurable_const).indicator hB)
    (fun ω ↦ by
      by_cases hω : ω ∈ B
      · simp only [indicator_of_mem hω]; exact (hwstar (f ω)).min tendsto_const_nhds
      · simp [hω])
    ((isChoquetIntegrableOn_iff.mp hnormB).smul_of_nonneg hν.isCapacity hM0) fun n ω ↦ by
      by_cases hω : ω ∈ B
      · simp only [indicator_of_mem hω, Pi.smul_apply, smul_eq_mul]
        exact (abs_min_zero_le_norm (xStar_seq n) (f ω)).trans
          (mul_le_mul_of_nonneg_right (hbdd n) (norm_nonneg (f ω)))
      · simp [hω]).2.2

/-- Uniform nested-set `ℋ`-norm bound: for measurable `A ⊆ D`,
`‖I_f(D) - I_f(A)‖_ℋ ≤ 2 * ∫_Ω ‖f‖ χ_{D \ A} dν`. -/
theorem norm_indefiniteDunfordChoquetBounded_sub_le {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X}
    (hf : IsDunfordChoquetIntegrable ν f) (hnorm : HasBoundedNormCondition ν f)
    {A D : Set Ω} (hA : MeasurableSet A) (hD : MeasurableSet D) (hAD : A ⊆ D) :
    ‖indefiniteDunfordChoquetBounded hν hsub hf hnorm D -
        indefiniteDunfordChoquetBounded hν hsub hf hnorm A‖ ≤
      2 * choquetIntegral ν ((D \ A).indicator fun ω ↦ ‖f ω‖) := by
  have hgs : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) (D \ A) :=
    isChoquetIntegrableOn_sdiff_of_le hν hA (fun _ ↦ norm_nonneg _)
      (hnorm.isChoquetIntegrableOn hD)
  have hC0 : 0 ≤ 2 * choquetIntegral ν ((D \ A).indicator fun ω ↦ ‖f ω‖) :=
    mul_nonneg (by norm_num) (hν.choquetIntegral_nonneg
      (isChoquetIntegrableOn_iff.mp hgs).measurable fun ω ↦
        indicator_nonneg (fun _ _ ↦ norm_nonneg _) ω)
  rw [Convex.BoundedPosHomFun.norm_le_iff hC0]
  intro xStar hxStar
  have hx1 : ‖xStar‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hxStar
  rw [Convex.BoundedPosHomFun.sub_apply,
    indefiniteDunfordChoquetBounded_apply hν hsub hf hnorm hD,
    indefiniteDunfordChoquetBounded_apply hν hsub hf hnorm hA,
    dunfordChoquetIntegral_apply, dunfordChoquetIntegral_apply]
  refine abs_choquetIntegral_indicator_sub_indicator_le hν hsub hA hD hAD
    (isWeaklyMeasurable_iff.mp hf.isWeaklyMeasurable xStar)
    (hnorm.isChoquetIntegrableOn hD) fun ω ↦ ?_
  rw [← Real.norm_eq_abs]
  exact (xStar.le_opNorm (f ω)).trans (mul_le_of_le_one_left (norm_nonneg _) hx1)

/-- Norm continuity from above of `indefiniteDunfordChoquetBounded` in `ℋ`. -/
theorem isNormContinuousFromAbove_indefiniteDunfordChoquetBounded {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν)
    (hcont : SetCapacity.IsContinuousFromAbove ν) {f : Ω → X}
    (hf : IsDunfordChoquetIntegrable ν f) (hnorm : HasBoundedNormCondition ν f) :
    IsNormContinuousFromAbove (indefiniteDunfordChoquetBounded hν hsub hf hnorm) := by
  rw [isNormContinuousFromAbove_iff_tendsto_norm_sub_zero]
  intro A hA hanti
  let I : Set Ω := ⋂ k, A k
  have hI : MeasurableSet I := MeasurableSet.iInter hA
  let B : ℕ → Set Ω := fun n ↦ A n \ I
  have hBm : ∀ n, MeasurableSet (B n) := fun n ↦ (hA n).diff hI
  have hBant : Antitone B := fun _ _ hmn _ hω ↦ ⟨hanti hmn hω.1, hω.2⟩
  have hBempty : (⋂ n, B n) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hω ↦
      (mem_iInter.mp hω 0).2 (mem_iInter.mpr fun k ↦ (mem_iInter.mp hω k).1)
  have hlim := (tendsto_choquetIntegral_indicator_antitone_empty hν hcont hBm hBant hBempty
    (fun _ ↦ norm_nonneg _) (hnorm.isChoquetIntegrableOn (hBm 0))).2
  have hlim2 : Tendsto (fun n ↦ 2 * choquetIntegral ν ((B n).indicator fun ω ↦ ‖f ω‖)) atTop
      (𝓝 0) := by simpa using hlim.const_mul (2 : ℝ)
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_indefiniteDunfordChoquetBounded_sub_le hν hsub hf hnorm hI (hA n)
      (iInter_subset A n))
    hlim2

/-- Norm continuity from below of `indefiniteDunfordChoquetBounded` in `ℋ`. -/
theorem isNormContinuousFromBelow_indefiniteDunfordChoquetBounded {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν)
    (hcont : SetCapacity.IsContinuousFromAbove ν) {f : Ω → X}
    (hf : IsDunfordChoquetIntegrable ν f) (hnorm : HasBoundedNormCondition ν f) :
    IsNormContinuousFromBelow (indefiniteDunfordChoquetBounded hν hsub hf hnorm) := by
  rw [isNormContinuousFromBelow_iff_tendsto_norm_sub_zero]
  intro A hA hmono
  let U : Set Ω := ⋃ k, A k
  have hU : MeasurableSet U := MeasurableSet.iUnion hA
  let B : ℕ → Set Ω := fun n ↦ U \ A n
  have hBm : ∀ n, MeasurableSet (B n) := fun n ↦ hU.diff (hA n)
  have hBant : Antitone B := fun _ _ hmn _ hω ↦ ⟨hω.1, fun h ↦ hω.2 (hmono hmn h)⟩
  have hBempty : (⋂ n, B n) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hω ↦ by
      obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp hω 0).1
      exact (mem_iInter.mp hω k).2 hk
  have hlim := (tendsto_choquetIntegral_indicator_antitone_empty hν hcont hBm hBant hBempty
    (fun _ ↦ norm_nonneg _) (hnorm.isChoquetIntegrableOn (hBm 0))).2
  have hlim2 : Tendsto (fun n ↦ 2 * choquetIntegral ν ((B n).indicator fun ω ↦ ‖f ω‖)) atTop
      (𝓝 0) := by simpa using hlim.const_mul (2 : ℝ)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim2
  rw [norm_sub_rev]
  exact norm_indefiniteDunfordChoquetBounded_sub_le hν hsub hf hnorm (hA n) hU
    (subset_iUnion A n)

/-- If `ν` is monotone, subadditive, and continuous from above, and `f : Ω → X` is
Dunford-Choquet integrable and satisfies `HasBoundedNormCondition ν f`, then the `ℋ`-valued
indefinite capacity `indefiniteDunfordChoquetBounded` is continuous for `‖·‖_ℋ`. -/
theorem isNormContinuous_indefiniteDunfordChoquetBounded {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν)
    (hcont : SetCapacity.IsContinuousFromAbove ν) {f : Ω → X}
    (hf : IsDunfordChoquetIntegrable ν f) (hnorm : HasBoundedNormCondition ν f) :
    IsNormContinuous (indefiniteDunfordChoquetBounded hν hsub hf hnorm) :=
  isNormContinuous_iff.mpr
    ⟨isNormContinuousFromBelow_indefiniteDunfordChoquetBounded hν hsub hcont hf hnorm,
      isNormContinuousFromAbove_indefiniteDunfordChoquetBounded hν hsub hcont hf hnorm⟩

end PosNegPartAndNormContinuity

/-- Non-additive witness for `isNormContinuous_indefiniteDunfordChoquetBounded`: for every real
normed space `X` and nonzero vector `x₀ : X`, the geometric supremal capacity on `ℕ` satisfies
all hypotheses while being strictly non-additive and producing a nonzero norm-continuous
`ℋ`-valued indefinite capacity. -/
theorem exists_nonadditive_normContinuous_indefiniteDunfordChoquetBounded
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x₀ : X} (hx₀ : x₀ ≠ 0) :
    ∃ (ν : Set ℕ → ℝ) (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν)
      (_ : SetCapacity.IsContinuousFromAbove ν) (_ : ¬ SetCapacity.IsAdditive ν)
      (f : ℕ → X) (hf : IsDunfordChoquetIntegrable ν f) (hnorm : HasBoundedNormCondition ν f),
      IsNormContinuous (indefiniteDunfordChoquetBounded hν hsub hf hnorm) ∧
        indefiniteDunfordChoquetBounded hν hsub hf hnorm Set.univ ≠ 0 := by
  let ν : Set ℕ → ℝ := SetCapacity.supWeightCapacity (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k)
  have hν : SetCapacity.IsMonotone ν := SetCapacity.isMonotone_supWeightCapacity_half_pow
  have hsub : SetCapacity.IsSubadditive ν :=
    SetCapacity.isSubmodular_supWeightCapacity_half_pow.isSubadditive
      (SetCapacity.supWeightCapacity_empty _)
  have hcont : SetCapacity.IsContinuousFromAbove ν :=
    SetCapacity.isContinuous_supWeightCapacity_half_pow.above
  let f : ℕ → X := fun _ ↦ x₀
  have hwm : IsWeaklyMeasurable f :=
    isWeaklyMeasurable_iff.mpr fun xStar ↦ (measurable_const : Measurable fun _ : ℕ ↦ xStar x₀)
  have hnorm : HasBoundedNormCondition ν f :=
    (hasBoundedNormCondition_iff_univ hν).mpr (isChoquetIntegrable_const hν ‖x₀‖)
  have hf : IsDunfordChoquetIntegrable ν f :=
    hnorm.isDunfordChoquetIntegrable hν hsub hwm
  refine ⟨ν, hν, hsub, hcont, SetCapacity.not_isAdditive_supWeightCapacity_half_pow, f, hf,
    hnorm, isNormContinuous_indefiniteDunfordChoquetBounded hν hsub hcont hf hnorm, ?_⟩
  intro hzero
  obtain ⟨xStar, _, hxStar⟩ := exists_norm_le_one_apply_eq_norm x₀
  have heval : indefiniteDunfordChoquetBounded hν hsub hf hnorm Set.univ xStar = 0 := by
    rw [hzero]; rfl
  rw [indefiniteDunfordChoquetBounded_apply hν hsub hf hnorm MeasurableSet.univ,
    dunfordChoquetIntegral_univ] at heval
  have hconst : (fun _ : ℕ ↦ xStar (f 0)) = fun ω : ℕ ↦ xStar (f ω) := rfl
  rw [← hconst, hν.choquetIntegral_const, hxStar] at heval
  have hν_pos : 0 < ν Set.univ := by
    have h0 : (1 : ℝ) = ν {0} := by
      simp [ν, SetCapacity.supWeightCapacity_singleton]
    have hle : ν {0} ≤ ν Set.univ := hν.mono trivial trivial (subset_univ {0})
    linarith
  have hmul_pos : 0 < ‖x₀‖ * ν Set.univ := mul_pos (norm_pos_iff.mpr hx₀) hν_pos
  linarith

/-! ### Restricted Capacity Integral vs. Indicator Integral -/

section RestrictedIntegralComment

variable {Ω X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Variant set function obtained by integrating `ω ↦ x^* (f ω)` on the subtype `E` with respect
to the restricted capacity `SetCapacity.restrict ν E` instead of integrating `E.indicator` on
`Ω`. -/
noncomputable def restrictedDunfordChoquetIntegral (ν : Set Ω → ℝ) (f : Ω → X) (E : Set Ω)
    (xStar : StrongDual ℝ X) : ℝ :=
  choquetIntegral (SetCapacity.restrict ν E) (fun ω : E ↦ xStar (f ω))

theorem restrictedDunfordChoquetIntegral_def (ν : Set Ω → ℝ) (f : Ω → X) (E : Set Ω) :
    restrictedDunfordChoquetIntegral ν f E =
      fun xStar : StrongDual ℝ X ↦
        choquetIntegral (SetCapacity.restrict ν E) (fun ω : E ↦ xStar (f ω)) := by
  unfold restrictedDunfordChoquetIntegral; rfl

@[simp, grind =]
theorem restrictedDunfordChoquetIntegral_apply (ν : Set Ω → ℝ) (f : Ω → X) (E : Set Ω)
    (xStar : StrongDual ℝ X) :
    restrictedDunfordChoquetIntegral ν f E xStar =
      choquetIntegral (SetCapacity.restrict ν E) (fun ω : E ↦ xStar (f ω)) := by
  unfold restrictedDunfordChoquetIntegral; rfl

/-- When `x^* (f ω) ≥ 0` on `E`, `restrictedDunfordChoquetIntegral` coincides with
`dunfordChoquetIntegral` because the positive upper level-set profiles agree identically. -/
theorem restrictedDunfordChoquetIntegral_eq_dunfordChoquetIntegral_of_nonneg (ν : Set Ω → ℝ)
    (f : Ω → X) (E : Set Ω) (xStar : StrongDual ℝ X) (hnonneg : ∀ ω ∈ E, 0 ≤ xStar (f ω)) :
    restrictedDunfordChoquetIntegral ν f E xStar = dunfordChoquetIntegral ν f E xStar := by
  rw [restrictedDunfordChoquetIntegral_apply, dunfordChoquetIntegral_apply,
    choquetIntegral_eq_integral_of_nonneg (fun ω : E ↦ hnonneg ω.1 ω.2),
    choquetIntegral_eq_integral_of_nonneg (fun ω ↦ indicator_nonneg hnonneg ω)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [SetCapacity.restrict_apply]
  congr 1
  ext ω
  constructor
  · rintro ⟨⟨y, hyE⟩, hty, rfl⟩
    have hty' : t ≤ xStar (f y) := hty
    simpa only [Set.mem_ofPred_eq, indicator_of_mem hyE] using hty'
  · intro hω
    by_cases hωE : ω ∈ E
    · exact ⟨⟨ω, hωE⟩, by simpa only [Set.mem_ofPred_eq, indicator_of_mem hωE] using hω, rfl⟩
    · simp only [Set.mem_ofPred_eq, indicator_of_notMem hωE] at hω
      exact absurd hω (mem_Ioi.mp ht).not_ge

/-- On `Bool` with `SetCapacity.unanimityBoolCapacity`, `dunfordChoquetIntegral` of the constant
`-1` function on `{true}` at `id` equals `-1`. -/
theorem dunfordChoquetIntegral_neg_one_singleton_true_unanimityBoolCapacity :
    dunfordChoquetIntegral SetCapacity.unanimityBoolCapacity (fun _ : Bool ↦ (-1 : ℝ)) {true}
      (ContinuousLinearMap.id ℝ ℝ) = -1 := by
  simpa [dunfordChoquetIntegral_apply] using
    choquetIntegral_indicator_neg_one_unanimityBoolCapacity

/-- On `Bool` with `SetCapacity.unanimityBoolCapacity`, `restrictedDunfordChoquetIntegral` of the
constant `-1` function on `{true}` at `id` equals `0`. -/
theorem restrictedDunfordChoquetIntegral_neg_one_singleton_true_unanimityBoolCapacity :
    restrictedDunfordChoquetIntegral SetCapacity.unanimityBoolCapacity (fun _ : Bool ↦ (-1 : ℝ))
      {true} (ContinuousLinearMap.id ℝ ℝ) = 0 := by
  simpa [restrictedDunfordChoquetIntegral_apply] using
    choquetIntegral_restrict_neg_one_unanimityBoolCapacity

/-- On `Bool` with `SetCapacity.unanimityBoolCapacity`, `restrictedDunfordChoquetIntegral` of the
constant `-1` function on `{false}` at `id` equals `0`. -/
theorem restrictedDunfordChoquetIntegral_neg_one_singleton_false_unanimityBoolCapacity :
    restrictedDunfordChoquetIntegral SetCapacity.unanimityBoolCapacity (fun _ : Bool ↦ (-1 : ℝ))
      {false} (ContinuousLinearMap.id ℝ ℝ) = 0 := by
  have hf_ne : ({false} : Set Bool) ≠ Set.univ := fun h ↦ by
    have ht : true ∈ ({false} : Set Bool) := h ▸ mem_univ true
    simp at ht
  rw [restrictedDunfordChoquetIntegral_apply]
  change choquetIntegral (SetCapacity.restrict SetCapacity.unanimityBoolCapacity {false})
    (fun _ : ({false} : Set Bool) ↦ (-1 : ℝ)) = 0
  rw [(SetCapacity.isMonotone_unanimityBoolCapacity.restrict trivial).choquetIntegral_const (-1),
    SetCapacity.restrict_apply, Subtype.coe_image_univ,
    SetCapacity.unanimityBoolCapacity_of_ne_univ hf_ne, mul_zero]

/-- On `Bool` with `SetCapacity.unanimityBoolCapacity`, `restrictedDunfordChoquetIntegral` of the
constant `-1` function on `{true} ∪ {false}` at `id` equals `-1`. -/
theorem restrictedDunfordChoquetIntegral_neg_one_union_unanimityBoolCapacity :
    restrictedDunfordChoquetIntegral SetCapacity.unanimityBoolCapacity (fun _ : Bool ↦ (-1 : ℝ))
      (({true} : Set Bool) ∪ {false}) (ContinuousLinearMap.id ℝ ℝ) = -1 := by
  have hunion : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
  rw [restrictedDunfordChoquetIntegral_apply]
  change choquetIntegral
    (SetCapacity.restrict SetCapacity.unanimityBoolCapacity (({true} : Set Bool) ∪ {false}))
    (fun _ : (({true} : Set Bool) ∪ {false} : Set Bool) ↦ (-1 : ℝ)) = -1
  rw [(SetCapacity.isMonotone_unanimityBoolCapacity.restrict trivial).choquetIntegral_const (-1),
    SetCapacity.restrict_apply, Subtype.coe_image_univ, hunion,
    SetCapacity.unanimityBoolCapacity_univ]
  norm_num

/-- `dunfordChoquetIntegral` and `restrictedDunfordChoquetIntegral` disagree on `{true}` for the
monotone supermodular capacity `SetCapacity.unanimityBoolCapacity` and `f ≡ -1` (`-1 ≠ 0`). -/
theorem dunfordChoquetIntegral_ne_restricted_unanimityBoolCapacity :
    dunfordChoquetIntegral SetCapacity.unanimityBoolCapacity (fun _ : Bool ↦ (-1 : ℝ)) {true}
      (ContinuousLinearMap.id ℝ ℝ) ≠
    restrictedDunfordChoquetIntegral SetCapacity.unanimityBoolCapacity (fun _ : Bool ↦ (-1 : ℝ))
      {true} (ContinuousLinearMap.id ℝ ℝ) := by
  rw [dunfordChoquetIntegral_neg_one_singleton_true_unanimityBoolCapacity,
    restrictedDunfordChoquetIntegral_neg_one_singleton_true_unanimityBoolCapacity]
  norm_num

/-- Strict failure of superadditivity of `restrictedDunfordChoquetIntegral` on the disjoint sets
`{true}` and `{false}` for the supermodular capacity `SetCapacity.unanimityBoolCapacity`:
`-1 < 0 + 0`. -/
theorem restrictedDunfordChoquetIntegral_union_lt_add_unanimityBoolCapacity :
    restrictedDunfordChoquetIntegral SetCapacity.unanimityBoolCapacity (fun _ : Bool ↦ (-1 : ℝ))
      (({true} : Set Bool) ∪ {false}) (ContinuousLinearMap.id ℝ ℝ) <
    restrictedDunfordChoquetIntegral SetCapacity.unanimityBoolCapacity (fun _ : Bool ↦ (-1 : ℝ))
      {true} (ContinuousLinearMap.id ℝ ℝ) +
    restrictedDunfordChoquetIntegral SetCapacity.unanimityBoolCapacity (fun _ : Bool ↦ (-1 : ℝ))
      {false} (ContinuousLinearMap.id ℝ ℝ) := by
  rw [restrictedDunfordChoquetIntegral_neg_one_union_unanimityBoolCapacity,
    restrictedDunfordChoquetIntegral_neg_one_singleton_true_unanimityBoolCapacity,
    restrictedDunfordChoquetIntegral_neg_one_singleton_false_unanimityBoolCapacity]
  norm_num

/-- Replacing `dunfordChoquetIntegral` with `restrictedDunfordChoquetIntegral` breaks weak
superadditivity even when `ν = SetCapacity.unanimityBoolCapacity` is monotone and supermodular. -/
theorem restrictedDunfordChoquetIntegral_not_weaklySuperadditive :
    ¬ ∀ (A B : Set Bool) (xStar : StrongDual ℝ ℝ),
      MeasurableSet A → MeasurableSet B → Disjoint A B →
        restrictedDunfordChoquetIntegral SetCapacity.unanimityBoolCapacity
          (fun _ : Bool ↦ (-1 : ℝ)) A xStar +
        restrictedDunfordChoquetIntegral SetCapacity.unanimityBoolCapacity
          (fun _ : Bool ↦ (-1 : ℝ)) B xStar ≤
        restrictedDunfordChoquetIntegral SetCapacity.unanimityBoolCapacity
          (fun _ : Bool ↦ (-1 : ℝ)) (A ∪ B) xStar := by
  intro hsup
  have hle := hsup {true} {false} (ContinuousLinearMap.id ℝ ℝ) trivial trivial (by simp)
  exact not_lt_of_ge hle restrictedDunfordChoquetIntegral_union_lt_add_unanimityBoolCapacity

end RestrictedIntegralComment

/-! ### Zorn's-Lemma Monotone Capacity Extension and Integral Coincidence -/

section ZornMonotoneExtensionComment

/-- Partial monotone extension `(Σ, μ)` of a measurable-space capacity `ν`, consisting of a
family `domain` (`Σ ⊆ 𝒫(Ω)`) containing all measurable sets and a set function `cap` (`μ`) that
is a monotone capacity on `domain` and agrees with `ν` on every measurable set. -/
@[ext]
structure PartialMonotoneExtension {Ω : Type*} [MeasurableSpace Ω] (ν : Set Ω → ℝ) where
  /-- Subset family `Σ` on which the partial extension is defined. -/
  domain : Set (Set Ω)
  /-- Candidate set function `μ` on `domain`. -/
  cap : Set Ω → ℝ
  /-- Inclusion `𝒜 ⊆ Σ` of all measurable sets in `domain`. -/
  measurableSets_subset : SetCapacity.measurableSets Ω ⊆ domain
  /-- Monotonicity and capacity axioms of `cap` on `domain`. -/
  isMonotoneOn : SetCapacity.IsMonotoneOn domain cap
  /-- Agreement `μ|_𝒜 ≡ ν` on all measurable sets. -/
  eq_on_measurableSet : ∀ E : Set Ω, MeasurableSet E → cap E = ν E

/-- Preorder on `PartialMonotoneExtension ν` given by domain inclusion `Σ₁ ⊆ Σ₂` together with
restriction agreement `μ₂|_{Σ₁} ≡ μ₁`. -/
instance instPreorderPartialMonotoneExtension {Ω : Type*} [MeasurableSpace Ω]
    (ν : Set Ω → ℝ) : Preorder (PartialMonotoneExtension ν) where
  le p₁ p₂ := p₁.domain ⊆ p₂.domain ∧ ∀ A ∈ p₁.domain, p₂.cap A = p₁.cap A
  le_refl _ := ⟨Subset.rfl, fun _ _ ↦ rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ :=
    ⟨h₁₂.1.trans h₂₃.1, fun A hA ↦ (h₂₃.2 A (h₁₂.1 hA)).trans (h₁₂.2 A hA)⟩

@[simp, grind =]
theorem PartialMonotoneExtension.le_iff {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ}
    {p₁ p₂ : PartialMonotoneExtension ν} :
    p₁ ≤ p₂ ↔ p₁.domain ⊆ p₂.domain ∧ ∀ A ∈ p₁.domain, p₂.cap A = p₁.cap A := by rfl

/-- Trivial partial extension `(𝒜, ν)` on the family of measurable sets. -/
def PartialMonotoneExtension.base {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) : PartialMonotoneExtension ν where
  domain := SetCapacity.measurableSets Ω
  cap := ν
  measurableSets_subset := Subset.rfl
  isMonotoneOn := (SetCapacity.isMonotone_def ν).mp hν
  eq_on_measurableSet _ _ := rfl

@[simp, grind =]
theorem PartialMonotoneExtension.base_domain {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) :
    (PartialMonotoneExtension.base hν).domain = SetCapacity.measurableSets Ω := by
  unfold PartialMonotoneExtension.base
  rfl

@[simp, grind =]
theorem PartialMonotoneExtension.base_cap {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) :
    (PartialMonotoneExtension.base hν).cap = ν := by
  unfold PartialMonotoneExtension.base
  rfl

private lemma PartialMonotoneExtension.nonempty_superset_image {Ω : Type*} [MeasurableSpace Ω]
    {ν : Set Ω → ℝ} (p : PartialMonotoneExtension ν) (A : Set Ω) :
    (p.cap '' {E : Set Ω | E ∈ p.domain ∧ A ⊆ E}).Nonempty :=
  ⟨p.cap Set.univ, Set.univ, ⟨p.measurableSets_subset MeasurableSet.univ, subset_univ A⟩, rfl⟩

private lemma PartialMonotoneExtension.bddBelow_superset_image {Ω : Type*} [MeasurableSpace Ω]
    {ν : Set Ω → ℝ} (p : PartialMonotoneExtension ν) (A : Set Ω) :
    BddBelow (p.cap '' {E : Set Ω | E ∈ p.domain ∧ A ⊆ E}) :=
  ⟨0, by rintro _ ⟨E, ⟨hE, _⟩, rfl⟩; exact p.isMonotoneOn.nonneg hE⟩

/-- Single-set outer extension `(Σ ∪ {A}, μ̄)` adjoining `A ∉ p.domain` via
`μ̄(A) = sInf (μ '' {E ∈ Σ | A ⊆ E})` while keeping `μ̄ ≡ μ` on `Σ`. -/
noncomputable def PartialMonotoneExtension.insertSet {Ω : Type*} [MeasurableSpace Ω]
    {ν : Set Ω → ℝ} (p : PartialMonotoneExtension ν) {A : Set Ω} (hA : A ∉ p.domain) :
    PartialMonotoneExtension ν where
  domain := insert A p.domain
  cap B :=
    @ite ℝ (B = A) (Classical.propDecidable _)
      (sInf (p.cap '' {E : Set Ω | E ∈ p.domain ∧ A ⊆ E})) (p.cap B)
  measurableSets_subset := p.measurableSets_subset.trans (subset_insert A p.domain)
  isMonotoneOn := by
    have hμA : @ite ℝ (A = A) (Classical.propDecidable _)
        (sInf (p.cap '' {E : Set Ω | E ∈ p.domain ∧ A ⊆ E})) (p.cap A) =
        sInf (p.cap '' {E : Set Ω | E ∈ p.domain ∧ A ⊆ E}) :=
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hμp : ∀ {B : Set Ω}, B ∈ p.domain →
        @ite ℝ (B = A) (Classical.propDecidable _)
          (sInf (p.cap '' {E : Set Ω | E ∈ p.domain ∧ A ⊆ E})) (p.cap B) = p.cap B :=
      fun {B} hBp ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hBp) hA
    have hvalA0 : 0 ≤ sInf (p.cap '' {E : Set Ω | E ∈ p.domain ∧ A ⊆ E}) :=
      le_csInf (p.nonempty_superset_image A) <| by
        rintro _ ⟨E, ⟨hE, _⟩, rfl⟩; exact p.isMonotoneOn.nonneg hE
    refine ⟨⟨fun B hB ↦ ?_, ?_⟩, fun B₁ B₂ hB₁ hB₂ h₁₂ ↦ ?_⟩
    · dsimp only
      rcases mem_insert_iff.mp hB with hBA | hBp
      · rw [hBA, hμA]; exact hvalA0
      · rw [hμp hBp]; exact p.isMonotoneOn.nonneg hBp
    · dsimp only
      exact (hμp (p.measurableSets_subset MeasurableSet.empty)).trans p.isMonotoneOn.empty
    · dsimp only
      rcases mem_insert_iff.mp hB₁ with h₁A | hB₁p <;>
        rcases mem_insert_iff.mp hB₂ with h₂A | hB₂p
      · rw [h₁A, h₂A]
      · rw [h₁A, hμA, hμp hB₂p]
        exact csInf_le (p.bddBelow_superset_image A) ⟨B₂, ⟨hB₂p, h₁A ▸ h₁₂⟩, rfl⟩
      · rw [h₂A, hμp hB₁p, hμA]
        refine le_csInf (p.nonempty_superset_image A) ?_
        rintro _ ⟨E, ⟨hE, hAE⟩, rfl⟩
        exact p.isMonotoneOn.mono hB₁p hE ((h₂A ▸ h₁₂).trans hAE)
      · rw [hμp hB₁p, hμp hB₂p]
        exact p.isMonotoneOn.mono hB₁p hB₂p h₁₂
  eq_on_measurableSet E hE :=
    (ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ p.measurableSets_subset hE) hA).trans
      (p.eq_on_measurableSet E hE)

@[simp, grind =]
theorem PartialMonotoneExtension.insertSet_domain {Ω : Type*} [MeasurableSpace Ω]
    {ν : Set Ω → ℝ} (p : PartialMonotoneExtension ν) {A : Set Ω} (hA : A ∉ p.domain) :
    (p.insertSet hA).domain = insert A p.domain := by
  unfold PartialMonotoneExtension.insertSet
  rfl

@[simp, grind =]
theorem PartialMonotoneExtension.insertSet_cap_self {Ω : Type*} [MeasurableSpace Ω]
    {ν : Set Ω → ℝ} (p : PartialMonotoneExtension ν) {A : Set Ω} (hA : A ∉ p.domain) :
    (p.insertSet hA).cap A = sInf (p.cap '' {E : Set Ω | E ∈ p.domain ∧ A ⊆ E}) := by
  unfold PartialMonotoneExtension.insertSet
  dsimp only
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem PartialMonotoneExtension.insertSet_cap_of_ne {Ω : Type*} [MeasurableSpace Ω]
    {ν : Set Ω → ℝ} (p : PartialMonotoneExtension ν) {A : Set Ω} (hA : A ∉ p.domain)
    {B : Set Ω} (hBA : B ≠ A) : (p.insertSet hA).cap B = p.cap B := by
  unfold PartialMonotoneExtension.insertSet
  dsimp only
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hBA

/-- On sets already belonging to `p.domain`, `PartialMonotoneExtension.insertSet` agrees with
`p.cap`. -/
theorem PartialMonotoneExtension.insertSet_cap_of_mem {Ω : Type*} [MeasurableSpace Ω]
    {ν : Set Ω → ℝ} (p : PartialMonotoneExtension ν) {A : Set Ω} (hA : A ∉ p.domain)
    {B : Set Ω} (hB : B ∈ p.domain) : (p.insertSet hA).cap B = p.cap B :=
  p.insertSet_cap_of_ne hA fun h ↦ hA (h ▸ hB)

/-- Adjoining `A ∉ p.domain` yields an extension above `p`. -/
theorem PartialMonotoneExtension.le_insertSet {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ}
    (p : PartialMonotoneExtension ν) {A : Set Ω} (hA : A ∉ p.domain) :
    p ≤ p.insertSet hA := by
  rw [PartialMonotoneExtension.le_iff]
  exact ⟨p.insertSet_domain hA ▸ subset_insert A p.domain,
    fun _ hB ↦ p.insertSet_cap_of_mem hA hB⟩

/-- Adjoining `A ∉ p.domain` yields an extension strictly above `p` (`¬ (p.insertSet hA ≤ p)`). -/
theorem PartialMonotoneExtension.not_insertSet_le {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ}
    (p : PartialMonotoneExtension ν) {A : Set Ω} (hA : A ∉ p.domain) :
    ¬ (p.insertSet hA ≤ p) := by
  intro hle
  rw [PartialMonotoneExtension.le_iff] at hle
  have hmem : A ∈ (p.insertSet hA).domain :=
    (p.insertSet_domain hA).symm ▸ mem_insert A p.domain
  exact hA (hle.1 hmem)

/-- Every chain in `PartialMonotoneExtension ν` admits an upper bound in
`PartialMonotoneExtension ν`. -/
theorem PartialMonotoneExtension.bddAbove_of_isChain {Ω : Type*} [MeasurableSpace Ω]
    {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν) {c : Set (PartialMonotoneExtension ν)}
    (hc : IsChain (· ≤ ·) c) : BddAbove c := by
  classical
  rcases c.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨PartialMonotoneExtension.base hν, fun _ h ↦ False.elim h⟩
  · let dom : Set (Set Ω) := ⋃ p ∈ c, p.domain
    let μ : Set Ω → ℝ := fun A ↦
      if hA : ∃ p ∈ c, A ∈ p.domain then hA.choose.cap A else 0
    have hμ_eq : ∀ {p : PartialMonotoneExtension ν}, p ∈ c → ∀ {A : Set Ω}, A ∈ p.domain →
        μ A = p.cap A := fun {p} hp {A} hAp ↦ by
      have hex : ∃ q ∈ c, A ∈ q.domain := ⟨p, hp, hAp⟩
      dsimp only [μ]
      split_ifs
      let q := hex.choose
      have hq : q ∈ c := hex.choose_spec.1
      have hAq : A ∈ q.domain := hex.choose_spec.2
      rcases hc.total hq hp with hqp | hpq
      · exact ((PartialMonotoneExtension.le_iff.mp hqp).2 A hAq).symm
      · exact (PartialMonotoneExtension.le_iff.mp hpq).2 A hAp
    let ub : PartialMonotoneExtension ν := {
      domain := dom
      cap := μ
      measurableSets_subset := fun E hE ↦
        mem_iUnion₂.mpr ⟨p₀, hp₀, p₀.measurableSets_subset hE⟩
      isMonotoneOn := by
        refine ⟨⟨fun A hA ↦ ?_, ?_⟩, fun A B hA hB hAB ↦ ?_⟩
        · obtain ⟨p, hp, hAp⟩ := mem_iUnion₂.mp hA
          rw [hμ_eq hp hAp]
          exact p.isMonotoneOn.nonneg hAp
        · rw [hμ_eq hp₀ (p₀.measurableSets_subset MeasurableSet.empty)]
          exact p₀.isMonotoneOn.empty
        · obtain ⟨p₁, hp₁, hAp₁⟩ := mem_iUnion₂.mp hA
          obtain ⟨p₂, hp₂, hBp₂⟩ := mem_iUnion₂.mp hB
          rcases hc.total hp₁ hp₂ with h₁₂ | h₂₁
          · have hAp₂ : A ∈ p₂.domain := (PartialMonotoneExtension.le_iff.mp h₁₂).1 hAp₁
            rw [hμ_eq hp₂ hAp₂, hμ_eq hp₂ hBp₂]
            exact p₂.isMonotoneOn.mono hAp₂ hBp₂ hAB
          · have hBp₁ : B ∈ p₁.domain := (PartialMonotoneExtension.le_iff.mp h₂₁).1 hBp₂
            rw [hμ_eq hp₁ hAp₁, hμ_eq hp₁ hBp₁]
            exact p₁.isMonotoneOn.mono hAp₁ hBp₁ hAB
      eq_on_measurableSet := fun E hE ↦ by
        rw [hμ_eq hp₀ (p₀.measurableSets_subset hE)]
        exact p₀.eq_on_measurableSet E hE
    }
    exact ⟨ub, fun p hp ↦ PartialMonotoneExtension.le_iff.mpr
      ⟨fun A hAp ↦ mem_iUnion₂.mpr ⟨p, hp, hAp⟩, fun A hAp ↦ hμ_eq hp hAp⟩⟩

/-- Zorn's-lemma extension theorem: every monotone capacity `ν` on `(Ω, 𝒜)` extends to a
monotone capacity `μ` on the full power set `Set.univ` agreeing with `ν` on all measurable
sets. -/
theorem exists_monotoneOn_univ_extension_zorn {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) :
    ∃ μ : Set Ω → ℝ, SetCapacity.IsMonotoneOn Set.univ μ ∧
      ∀ E : Set Ω, MeasurableSet E → μ E = ν E := by
  obtain ⟨m, hm⟩ := zorn_le (fun c hc ↦ PartialMonotoneExtension.bddAbove_of_isChain hν hc)
  have hdom : m.domain = Set.univ := by
    ext A
    simp only [mem_univ, iff_true]
    by_contra hA
    exact m.not_insertSet_le hA (hm (m.le_insertSet hA))
  exact ⟨m.cap, hdom ▸ m.isMonotoneOn, m.eq_on_measurableSet⟩

/-- If `μ` and `ν` agree on all measurable sets, Choquet integrability of any function `h : Ω → ℝ`
with respect to `μ` coincides with Choquet integrability with respect to `ν`. -/
theorem isChoquetIntegrable_congr_of_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Set Ω → ℝ} (hμν : ∀ A : Set Ω, MeasurableSet A → μ A = ν A) {h : Ω → ℝ} :
    IsChoquetIntegrable μ h ↔ IsChoquetIntegrable ν h := by
  by_cases hh : Measurable h
  · have hup : choquetUpperProfile μ h = choquetUpperProfile ν h := by
      ext t; exact hμν _ (measurableSet_lt measurable_const hh)
    have hlow : choquetLowerProfile μ h = choquetLowerProfile ν h := by
      ext t
      simp [choquetLowerProfile_apply, hμν _ (measurableSet_lt measurable_const hh),
        hμν Set.univ MeasurableSet.univ]
    simp [isChoquetIntegrable_iff, hh, hup, hlow]
  · simp [isChoquetIntegrable_iff, hh]

/-- If `μ` and `ν` agree on all measurable sets and `h : Ω → ℝ` is measurable, then the Choquet
integrals of `h` with respect to `μ` and `ν` coincide. -/
theorem choquetIntegral_congr_of_measurableSet {Ω : Type*} [MeasurableSpace Ω] {μ ν : Set Ω → ℝ}
    (hμν : ∀ A : Set Ω, MeasurableSet A → μ A = ν A) {h : Ω → ℝ} (hh : Measurable h) :
    choquetIntegral μ h = choquetIntegral ν h := by
  have hle : ∀ t : ℝ, μ {ω | t ≤ h ω} = ν {ω | t ≤ h ω} := fun t ↦
    hμν _ (measurableSet_le measurable_const hh)
  simp only [choquetIntegral_def, hle, hμν Set.univ MeasurableSet.univ]

/-- For any set function `μ` agreeing with `ν` on all measurable sets, weak Choquet integrability
on `E` with respect to `μ` is equivalent to weak Choquet integrability on `E` with respect to
`ν`. -/
theorem isWeaklyChoquetIntegrableOn_congr_of_measurableSet {Ω X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ ν : Set Ω → ℝ}
    (hμν : ∀ A : Set Ω, MeasurableSet A → μ A = ν A) {f : Ω → X} {E : Set Ω} :
    IsWeaklyChoquetIntegrableOn μ f E ↔ IsWeaklyChoquetIntegrableOn ν f E := by
  simp only [isWeaklyChoquetIntegrableOn_iff, isChoquetIntegrableOn_iff,
    isChoquetIntegrable_congr_of_measurableSet hμν]

/-- For any set function `μ` agreeing with `ν` on all measurable sets, Dunford-Choquet
integrability with respect to `μ` is equivalent to Dunford-Choquet integrability with respect to
`ν`. -/
theorem isDunfordChoquetIntegrable_congr_of_measurableSet {Ω X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ ν : Set Ω → ℝ}
    (hμν : ∀ A : Set Ω, MeasurableSet A → μ A = ν A) {f : Ω → X} :
    IsDunfordChoquetIntegrable μ f ↔ IsDunfordChoquetIntegrable ν f := by
  simp only [isDunfordChoquetIntegrable_iff, isWeaklyChoquetIntegrable_iff,
    isWeaklyChoquetIntegrableOn_congr_of_measurableSet hμν]

/-- For any set function `μ` agreeing with `ν` on all measurable sets, the Dunford-Choquet
integral `dunfordChoquetIntegral μ f E` coincides with `dunfordChoquetIntegral ν f E` whenever `f`
is weakly measurable and `E` is measurable. -/
theorem dunfordChoquetIntegral_congr_of_measurableSet {Ω X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ ν : Set Ω → ℝ}
    (hμν : ∀ A : Set Ω, MeasurableSet A → μ A = ν A) {f : Ω → X} (hf : IsWeaklyMeasurable f)
    {E : Set Ω} (hE : MeasurableSet E) :
    dunfordChoquetIntegral μ f E = dunfordChoquetIntegral ν f E := by
  ext xStar
  rw [dunfordChoquetIntegral_apply, dunfordChoquetIntegral_apply]
  exact choquetIntegral_congr_of_measurableSet hμν
    ((isWeaklyMeasurable_iff.mp hf xStar).indicator hE)

/-- Weak Choquet integrability on `E` is invariant under replacing a monotone capacity `ν` by
`SetCapacity.outerExtension ν`. -/
theorem isWeaklyChoquetIntegrableOn_outerExtension_iff {Ω X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    {f : Ω → X} {E : Set Ω} :
    IsWeaklyChoquetIntegrableOn (SetCapacity.outerExtension ν) f E ↔
      IsWeaklyChoquetIntegrableOn ν f E :=
  isWeaklyChoquetIntegrableOn_congr_of_measurableSet fun _ hA ↦
    SetCapacity.outerExtension_eq_of_measurableSet hν hA

/-- Dunford-Choquet integrability is invariant under replacing a monotone capacity `ν` by
`SetCapacity.outerExtension ν`. -/
theorem isDunfordChoquetIntegrable_outerExtension_iff {Ω X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    {f : Ω → X} :
    IsDunfordChoquetIntegrable (SetCapacity.outerExtension ν) f ↔
      IsDunfordChoquetIntegrable ν f :=
  isDunfordChoquetIntegrable_congr_of_measurableSet fun _ hA ↦
    SetCapacity.outerExtension_eq_of_measurableSet hν hA

/-- Replacing a monotone capacity `ν` by `SetCapacity.outerExtension ν` leaves
`dunfordChoquetIntegral` unchanged for weakly measurable `f` and measurable `E`. -/
theorem dunfordChoquetIntegral_outerExtension_eq {Ω X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    {f : Ω → X} (hf : IsWeaklyMeasurable f) {E : Set Ω} (hE : MeasurableSet E) :
    dunfordChoquetIntegral (SetCapacity.outerExtension ν) f E =
      dunfordChoquetIntegral ν f E :=
  dunfordChoquetIntegral_congr_of_measurableSet
    (fun _ hA ↦ SetCapacity.outerExtension_eq_of_measurableSet hν hA) hf hE

/-- Combined Zorn extension theorem (Comment 2): every monotone capacity `ν` on `(Ω, 𝒜)` extends
to a monotone capacity `μ` on `Set.univ` with identical Dunford-Choquet integrability and identical
`dunfordChoquetIntegral` on all measurable sets. -/
theorem exists_monotoneOn_univ_extension_dunfordChoquetIntegral {Ω X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν) :
    ∃ μ : Set Ω → ℝ, SetCapacity.IsMonotoneOn Set.univ μ ∧
      (∀ E : Set Ω, MeasurableSet E → μ E = ν E) ∧
      (∀ f : Ω → X, IsDunfordChoquetIntegrable μ f ↔ IsDunfordChoquetIntegrable ν f) ∧
      (∀ (f : Ω → X) (E : Set Ω), IsWeaklyMeasurable f → MeasurableSet E →
        dunfordChoquetIntegral μ f E = dunfordChoquetIntegral ν f E) := by
  obtain ⟨μ, hμ_mono, hμ_eq⟩ := exists_monotoneOn_univ_extension_zorn hν
  exact ⟨μ, hμ_mono, hμ_eq,
    fun _ ↦ isDunfordChoquetIntegrable_congr_of_measurableSet hμ_eq,
    fun _ _ hf hE ↦ dunfordChoquetIntegral_congr_of_measurableSet hμ_eq hf hE⟩

end ZornMonotoneExtensionComment

end Papers.arxiv_2606_15170
