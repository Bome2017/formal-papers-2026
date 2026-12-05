/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Cissé, "Structural Compatibility and
   Uniform Stability of Temporally Degenerate Parabolic Systems", arXiv:2609.03136 (v1),
   https://arxiv.org/abs/2609.03136. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.BoundaryControl
public import PaperLib.Analysis.Spectral.CompactInverse
public import PaperLib.Analysis.Spectral.PositiveCompactResolvent
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Core Definitions for Temporally Degenerate Parabolic Control Systems

Temporal assumptions, principal unbounded operator structure, closed-loop operators, strong and
singular evolution solutions, invisible subspaces, and frozen operators for Amadou Cissé,
*Structural Compatibility and Uniform Stability of Temporally Degenerate Parabolic Systems*
(`arXiv:2609.03136v1`).

## Main declarations

* `Papers.arxiv_2609_03136.temporalRatio`, `Papers.arxiv_2609_03136.IsAdmissibleTemporal`,
  `Papers.arxiv_2609_03136.IsStrongTemporalDegeneracy`,
  `Papers.arxiv_2609_03136.IsAdmissibleTrajectory`,
  `Papers.arxiv_2609_03136.IsPrincipalOperator`
* `Papers.arxiv_2609_03136.compatibilityDefect`, `Papers.arxiv_2609_03136.regularFeedbackOp`,
  `Papers.arxiv_2609_03136.IsSingularEvolutionSolution`,
  `Papers.arxiv_2609_03136.IsStrongRegularSolutionOn`,
  `Papers.arxiv_2609_03136.IsRegularEvolutionFamily`
* `Papers.arxiv_2609_03136.IsCommonInvisibleSubspace`,
  `Papers.arxiv_2609_03136.IsCommonInvisibleReducingSubspace`,
  `Papers.arxiv_2609_03136.frozenOpenLoop`, `Papers.arxiv_2609_03136.frozenClosedLoop`

## Source correspondence

Corresponds to `sn-article.tex` (`arXiv:2609.03136v1`):
, , , ,
, , ,
, ,
, and .

## Formalization Notes

See `README.md#formalization-notes` for the resolvent/reducing invariance refinement
(`IsCommonInvisibleReducingSubspace`) needed for  and
.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_03136

open Filter MeasureTheory Module Submodule Topology
open scoped ENNReal InnerProductSpace LinearPMap

/-! ### Temporal coefficients and degeneracy assumptions -/

section Temporal

/-- The desingularized diffusion ratio `d(t) = β(t) / α(t)`. -/
def temporalRatio (α β : ℝ → ℝ) (t : ℝ) : ℝ := β t / α t

theorem temporalRatio_def (α β : ℝ → ℝ) : temporalRatio α β = fun t ↦ β t / α t := by rfl

@[simp]
theorem temporalRatio_apply (α β : ℝ → ℝ) (t : ℝ) : temporalRatio α β t = β t / α t := by rfl

/-- Temporal coefficient regularity and ratio bounds. -/
def IsAdmissibleTemporal (T : ℝ) (α β : ℝ → ℝ) (dMinus dPlus : ℝ) : Prop :=
  0 < T ∧
  ContDiffOn ℝ 1 α (Set.Ioc 0 T) ∧
  ContDiffOn ℝ 1 β (Set.Ioc 0 T) ∧
  (∀ t ∈ Set.Ioc 0 T, 0 < α t) ∧
  (∀ t ∈ Set.Ioc 0 T, 0 < β t) ∧
  α 0 = 0 ∧
  0 < dMinus ∧
  ∀ t ∈ Set.Ioc 0 T, dMinus ≤ temporalRatio α β t ∧ temporalRatio α β t ≤ dPlus

theorem isAdmissibleTemporal_def (T : ℝ) (α β : ℝ → ℝ) (dMinus dPlus : ℝ) :
    IsAdmissibleTemporal T α β dMinus dPlus ↔
      0 < T ∧ ContDiffOn ℝ 1 α (Set.Ioc 0 T) ∧ ContDiffOn ℝ 1 β (Set.Ioc 0 T) ∧
      (∀ t ∈ Set.Ioc 0 T, 0 < α t) ∧ (∀ t ∈ Set.Ioc 0 T, 0 < β t) ∧ α 0 = 0 ∧
      0 < dMinus ∧
      ∀ t ∈ Set.Ioc 0 T, dMinus ≤ temporalRatio α β t ∧ temporalRatio α β t ≤ dPlus := by
  rfl

theorem IsAdmissibleTemporal.pos_T {T : ℝ} {α β : ℝ → ℝ} {dMinus dPlus : ℝ}
    (h : IsAdmissibleTemporal T α β dMinus dPlus) : 0 < T := h.1

theorem IsAdmissibleTemporal.contDiffOn_alpha {T : ℝ} {α β : ℝ → ℝ} {dMinus dPlus : ℝ}
    (h : IsAdmissibleTemporal T α β dMinus dPlus) : ContDiffOn ℝ 1 α (Set.Ioc 0 T) := h.2.1

theorem IsAdmissibleTemporal.contDiffOn_beta {T : ℝ} {α β : ℝ → ℝ} {dMinus dPlus : ℝ}
    (h : IsAdmissibleTemporal T α β dMinus dPlus) : ContDiffOn ℝ 1 β (Set.Ioc 0 T) := h.2.2.1

theorem IsAdmissibleTemporal.alpha_pos {T : ℝ} {α β : ℝ → ℝ} {dMinus dPlus : ℝ}
    (h : IsAdmissibleTemporal T α β dMinus dPlus) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) : 0 < α t :=
  h.2.2.2.1 t ht

theorem IsAdmissibleTemporal.beta_pos {T : ℝ} {α β : ℝ → ℝ} {dMinus dPlus : ℝ}
    (h : IsAdmissibleTemporal T α β dMinus dPlus) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) : 0 < β t :=
  h.2.2.2.2.1 t ht

theorem IsAdmissibleTemporal.alpha_zero {T : ℝ} {α β : ℝ → ℝ} {dMinus dPlus : ℝ}
    (h : IsAdmissibleTemporal T α β dMinus dPlus) : α 0 = 0 := h.2.2.2.2.2.1

theorem IsAdmissibleTemporal.dMinus_pos {T : ℝ} {α β : ℝ → ℝ} {dMinus dPlus : ℝ}
    (h : IsAdmissibleTemporal T α β dMinus dPlus) : 0 < dMinus := h.2.2.2.2.2.2.1

theorem IsAdmissibleTemporal.ratio_bounds {T : ℝ} {α β : ℝ → ℝ} {dMinus dPlus : ℝ}
    (h : IsAdmissibleTemporal T α β dMinus dPlus) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    dMinus ≤ temporalRatio α β t ∧ temporalRatio α β t ≤ dPlus :=
  h.2.2.2.2.2.2.2 t ht

theorem IsAdmissibleTemporal.dMinus_le_dPlus {T : ℝ} {α β : ℝ → ℝ} {dMinus dPlus : ℝ}
    (h : IsAdmissibleTemporal T α β dMinus dPlus) : dMinus ≤ dPlus :=
  let hb := h.ratio_bounds ⟨h.pos_T, le_rfl⟩
  hb.1.trans hb.2

/-- Strong temporal degeneracy at `t = 0`. -/
def IsStrongTemporalDegeneracy (T : ℝ) (α : ℝ → ℝ) : Prop :=
  0 < T ∧
  ContinuousOn α (Set.Icc 0 T) ∧
  ContDiffOn ℝ 1 α (Set.Ioc 0 T) ∧
  (∀ t ∈ Set.Ioc 0 T, 0 < α t) ∧
  α 0 = 0 ∧
  ∀ δ ∈ Set.Ioc 0 T, ¬ IntegrableOn (fun t ↦ (α t)⁻¹) (Set.Ioo 0 δ) volume

theorem isStrongTemporalDegeneracy_def (T : ℝ) (α : ℝ → ℝ) :
    IsStrongTemporalDegeneracy T α ↔
      0 < T ∧ ContinuousOn α (Set.Icc 0 T) ∧ ContDiffOn ℝ 1 α (Set.Ioc 0 T) ∧
      (∀ t ∈ Set.Ioc 0 T, 0 < α t) ∧ α 0 = 0 ∧
      ∀ δ ∈ Set.Ioc 0 T, ¬ IntegrableOn (fun t ↦ (α t)⁻¹) (Set.Ioo 0 δ) volume := by
  rfl

theorem IsStrongTemporalDegeneracy.pos_T {T : ℝ} {α : ℝ → ℝ}
    (h : IsStrongTemporalDegeneracy T α) : 0 < T := h.1

theorem IsStrongTemporalDegeneracy.continuousOn {T : ℝ} {α : ℝ → ℝ}
    (h : IsStrongTemporalDegeneracy T α) : ContinuousOn α (Set.Icc 0 T) := h.2.1

theorem IsStrongTemporalDegeneracy.alpha_pos {T : ℝ} {α : ℝ → ℝ}
    (h : IsStrongTemporalDegeneracy T α) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) : 0 < α t :=
  h.2.2.2.1 t ht

theorem IsStrongTemporalDegeneracy.not_integrableOn_inv {T : ℝ} {α : ℝ → ℝ}
    (h : IsStrongTemporalDegeneracy T α) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 T) :
    ¬ IntegrableOn (fun t ↦ (α t)⁻¹) (Set.Ioo 0 δ) volume :=
  h.2.2.2.2.2 δ hδ

/-- Under strong temporal degeneracy, the Lebesgue integral of `1 / α` on `(0, δ)` equals `+∞`. -/
theorem IsStrongTemporalDegeneracy.lintegral_inv_eq_top {T : ℝ} {α : ℝ → ℝ}
    (h : IsStrongTemporalDegeneracy T α) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 T) :
    ∫⁻ t in Set.Ioo 0 δ, ENNReal.ofReal (α t)⁻¹ = ⊤ := by
  by_contra hlt
  have hfin : ∫⁻ t in Set.Ioo 0 δ, ENNReal.ofReal (α t)⁻¹ < ⊤ := lt_top_iff_ne_top.mpr hlt
  have hsub : Set.Ioo 0 δ ⊆ Set.Ioc 0 T := fun t ht ↦ ⟨ht.1, ht.2.le.trans hδ.2⟩
  have hcont : ContinuousOn (fun t ↦ (α t)⁻¹) (Set.Ioo 0 δ) :=
    (h.continuousOn.mono (fun t (ht : t ∈ Set.Ioo 0 δ) ↦ ⟨ht.1.le, ht.2.le.trans hδ.2⟩)).inv₀
      fun t ht ↦ (h.alpha_pos (hsub ht)).ne'
  have haesm : AEStronglyMeasurable (fun t ↦ (α t)⁻¹) (volume.restrict (Set.Ioo 0 δ)) :=
    hcont.aestronglyMeasurable measurableSet_Ioo
  have hhas : HasFiniteIntegral (fun t ↦ (α t)⁻¹) (volume.restrict (Set.Ioo 0 δ)) := by
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
      inv_nonneg.mpr (h.alpha_pos (hsub ht)).le)]
    exact hfin
  exact h.not_integrableOn_inv hδ ⟨haesm, hhas⟩

/-- An admissible measurable parameter trajectory `d : [0, ∞) → [dMinus, dPlus]`. -/
def IsAdmissibleTrajectory (dMinus dPlus : ℝ) (d : ℝ → ℝ) : Prop :=
  Measurable d ∧ ∀ t : ℝ, 0 ≤ t → d t ∈ Set.Icc dMinus dPlus

theorem isAdmissibleTrajectory_def (dMinus dPlus : ℝ) (d : ℝ → ℝ) :
    IsAdmissibleTrajectory dMinus dPlus d ↔
      Measurable d ∧ ∀ t : ℝ, 0 ≤ t → d t ∈ Set.Icc dMinus dPlus := by
  rfl

theorem IsAdmissibleTrajectory.measurable {dMinus dPlus : ℝ} {d : ℝ → ℝ}
    (hd : IsAdmissibleTrajectory dMinus dPlus d) : Measurable d := hd.1

theorem IsAdmissibleTrajectory.mem_Icc {dMinus dPlus : ℝ} {d : ℝ → ℝ}
    (hd : IsAdmissibleTrajectory dMinus dPlus d) {t : ℝ} (ht : 0 ≤ t) :
    d t ∈ Set.Icc dMinus dPlus := hd.2 t ht

theorem isAdmissibleTrajectory_const {dMinus dPlus d₀ : ℝ} (hd₀ : d₀ ∈ Set.Icc dMinus dPlus) :
    IsAdmissibleTrajectory dMinus dPlus (fun _ ↦ d₀) :=
  ⟨measurable_const, fun _ _ ↦ hd₀⟩

end Temporal

/-! ### Principal operator, closed-loop operators, and evolution solutions -/

section OperatorsAndSolutions

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Principal parabolic operator assumption: densely defined, self-adjoint,
strictly positive (`IsPositiveDefinite`), with compact resolvent. -/
def IsPrincipalOperator [CompleteSpace X] (A₀ : X →ₗ.[ℝ] X) : Prop :=
  Dense (A₀.domain : Set X) ∧
  IsSelfAdjoint A₀ ∧
  A₀.IsPositiveDefinite ∧
  A₀.HasCompactResolvent

theorem isPrincipalOperator_def [CompleteSpace X] (A₀ : X →ₗ.[ℝ] X) :
    IsPrincipalOperator A₀ ↔
      Dense (A₀.domain : Set X) ∧ IsSelfAdjoint A₀ ∧ A₀.IsPositiveDefinite ∧
      A₀.HasCompactResolvent := by
  rfl

theorem IsPrincipalOperator.dense_domain [CompleteSpace X] {A₀ : X →ₗ.[ℝ] X}
    (h : IsPrincipalOperator A₀) :
    Dense (A₀.domain : Set X) := h.1

theorem IsPrincipalOperator.isSelfAdjoint [CompleteSpace X] {A₀ : X →ₗ.[ℝ] X}
    (h : IsPrincipalOperator A₀) :
    IsSelfAdjoint A₀ := h.2.1

theorem IsPrincipalOperator.isPositiveDefinite [CompleteSpace X] {A₀ : X →ₗ.[ℝ] X}
    (h : IsPrincipalOperator A₀) :
    A₀.IsPositiveDefinite := h.2.2.1

theorem IsPrincipalOperator.hasCompactResolvent [CompleteSpace X] {A₀ : X →ₗ.[ℝ] X}
    (h : IsPrincipalOperator A₀) :
    A₀.HasCompactResolvent := h.2.2.2

theorem IsPrincipalOperator.isNonnegative [CompleteSpace X] {A₀ : X →ₗ.[ℝ] X}
    (h : IsPrincipalOperator A₀) :
    A₀.IsNonnegative := h.isPositiveDefinite.isNonnegative

theorem IsPrincipalOperator.hasCompactInverse [CompleteSpace X] {A₀ : X →ₗ.[ℝ] X}
    (h : IsPrincipalOperator A₀) :
    A₀.HasCompactInverse :=
  LinearPMap.hasCompactInverse_of_isPositiveDefinite_of_hasCompactResolvent
    h.isSelfAdjoint h.isPositiveDefinite h.hasCompactResolvent

/-- The compatibility defect operator `D = A₁ - B K₀ C`. -/
def compatibilityDefect {m p : ℕ} (A₁ : X →L[ℝ] X)
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (K₀ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) : X →L[ℝ] X :=
  A₁ - B.comp (K₀.comp C)

theorem compatibilityDefect_def {m p : ℕ} (A₁ : X →L[ℝ] X)
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (K₀ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    compatibilityDefect A₁ B C K₀ = A₁ - B.comp (K₀.comp C) := by rfl

@[simp]
theorem compatibilityDefect_apply {m p : ℕ} (A₁ : X →L[ℝ] X)
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (K₀ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) (x : X) :
    compatibilityDefect A₁ B C K₀ x = A₁ x - B (K₀ (C x)) := by rfl

/-- The regular lower-order feedback operator `L_K = A_r - B K₁ C`. -/
def regularFeedbackOp {m p : ℕ} (Aᵣ : X →L[ℝ] X)
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) : X →L[ℝ] X :=
  Aᵣ - B.comp (K₁.comp C)

theorem regularFeedbackOp_def {m p : ℕ} (Aᵣ : X →L[ℝ] X)
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    regularFeedbackOp Aᵣ B C K₁ = Aᵣ - B.comp (K₁.comp C) := by rfl

@[simp]
theorem regularFeedbackOp_apply {m p : ℕ} (Aᵣ : X →L[ℝ] X)
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) (x : X) :
    regularFeedbackOp Aᵣ B C K₁ x = Aᵣ x - B (K₁ (C x)) := by rfl

/-- Regular `W^{1,1}(0, T; X)` solution of the singular evolution equation
`ż + d(t) A₀ z + (1/α(t)) D_op z + L z = 0` with `z(0) = z₀`, where `t ↦ A₀ z(t)` is integrable
on `(0, T)`. -/
def IsSingularEvolutionSolution (T : ℝ) (α d : ℝ → ℝ) (A₀ : X →ₗ.[ℝ] X)
    (D_op L : X →L[ℝ] X) (z₀ : X) (z z' : ℝ → X) : Prop :=
  SemigroupTheory.IsW1pInterval 1 T z z' ∧
  z 0 = z₀ ∧
  ∃ g : ℝ → X, IntegrableOn g (Set.Ioo 0 T) volume ∧
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ∃ h : z t ∈ A₀.domain,
        g t = A₀ ⟨z t, h⟩ ∧ z' t + d t • g t + (α t)⁻¹ • D_op (z t) + L (z t) = 0

theorem isSingularEvolutionSolution_def (T : ℝ) (α d : ℝ → ℝ) (A₀ : X →ₗ.[ℝ] X)
    (D_op L : X →L[ℝ] X) (z₀ : X) (z z' : ℝ → X) :
    IsSingularEvolutionSolution T α d A₀ D_op L z₀ z z' ↔
      SemigroupTheory.IsW1pInterval 1 T z z' ∧ z 0 = z₀ ∧
      ∃ g : ℝ → X, IntegrableOn g (Set.Ioo 0 T) volume ∧
        ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
          ∃ h : z t ∈ A₀.domain,
            g t = A₀ ⟨z t, h⟩ ∧ z' t + d t • g t + (α t)⁻¹ • D_op (z t) + L (z t) = 0 := by
  rfl

/-- Strong `W^{1,1}(s, T; X)` solution of the regular evolution equation
`ż + d(t) A₀ z + L z = 0` on `[s, T]`. -/
def IsStrongRegularSolutionOn (s T : ℝ) (d : ℝ → ℝ) (A₀ : X →ₗ.[ℝ] X)
    (L : X →L[ℝ] X) (z z' : ℝ → X) : Prop :=
  s ≤ T ∧
  ContinuousOn z (Set.Icc s T) ∧
  IntegrableOn z (Set.Ioo s T) volume ∧
  IntegrableOn z' (Set.Ioo s T) volume ∧
  TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo s T, isOpen_Ioo⟩ z z' 1 ∧
  ∀ᵐ t ∂(volume.restrict (Set.Ioo s T)),
    ∃ h : z t ∈ A₀.domain, z' t + d t • A₀ ⟨z t, h⟩ + L (z t) = 0

theorem isStrongRegularSolutionOn_def (s T : ℝ) (d : ℝ → ℝ) (A₀ : X →ₗ.[ℝ] X)
    (L : X →L[ℝ] X) (z z' : ℝ → X) :
    IsStrongRegularSolutionOn s T d A₀ L z z' ↔
      s ≤ T ∧ ContinuousOn z (Set.Icc s T) ∧ IntegrableOn z (Set.Ioo s T) volume ∧
      IntegrableOn z' (Set.Ioo s T) volume ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo s T, isOpen_Ioo⟩ z z' 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioo s T)),
        ∃ h : z t ∈ A₀.domain, z' t + d t • A₀ ⟨z t, h⟩ + L (z t) = 0 := by
  rfl

/-- An evolution family `𝒰(t, s)` on `[0, ∞)` generated by the regular evolution equation
`ż + d(t) A₀ z + L z = 0`: it satisfies the evolution-family laws on `0 ≤ s ≤ t` and admits a
dense set of initial states producing `W^{1,1}` strong solutions on every `[s, T]`. -/
def IsRegularEvolutionFamily (d : ℝ → ℝ) (A₀ : X →ₗ.[ℝ] X) (L : X →L[ℝ] X)
    (𝒰 : ℝ → ℝ → X →L[ℝ] X) : Prop :=
  (∀ s : ℝ, 0 ≤ s → 𝒰 s s = ContinuousLinearMap.id ℝ X) ∧
  (∀ r s t : ℝ, 0 ≤ r → r ≤ s → s ≤ t → 𝒰 t r = (𝒰 t s).comp (𝒰 s r)) ∧
  (∀ s : ℝ, 0 ≤ s → ∀ x : X, ContinuousOn (fun t ↦ 𝒰 t s x) (Set.Ici s)) ∧
  ∀ s T : ℝ, 0 ≤ s → s ≤ T →
    ∃ S : Set X, Dense S ∧
      ∀ x ∈ S, ∃ z' : ℝ → X, IsStrongRegularSolutionOn s T d A₀ L (fun t ↦ 𝒰 t s x) z'

theorem isRegularEvolutionFamily_def (d : ℝ → ℝ) (A₀ : X →ₗ.[ℝ] X) (L : X →L[ℝ] X)
    (𝒰 : ℝ → ℝ → X →L[ℝ] X) :
    IsRegularEvolutionFamily d A₀ L 𝒰 ↔
      (∀ s : ℝ, 0 ≤ s → 𝒰 s s = ContinuousLinearMap.id ℝ X) ∧
      (∀ r s t : ℝ, 0 ≤ r → r ≤ s → s ≤ t → 𝒰 t r = (𝒰 t s).comp (𝒰 s r)) ∧
      (∀ s : ℝ, 0 ≤ s → ∀ x : X, ContinuousOn (fun t ↦ 𝒰 t s x) (Set.Ici s)) ∧
      ∀ s T : ℝ, 0 ≤ s → s ≤ T →
        ∃ S : Set X, Dense S ∧
          ∀ x ∈ S, ∃ z' : ℝ → X, IsStrongRegularSolutionOn s T d A₀ L (fun t ↦ 𝒰 t s x) z' := by
  rfl

/-- Literal common invisible invariant subspace. -/
def IsCommonInvisibleSubspace {p : ℕ} (A₀ : X →ₗ.[ℝ] X) (Aᵣ : X →L[ℝ] X)
    (C : X →L[ℝ] EuclideanSpace ℝ (Fin p)) (𝒱 : Submodule ℝ X) : Prop :=
  IsClosed (𝒱 : Set X) ∧
  𝒱 ≤ LinearMap.ker (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) ∧
  (∀ x ∈ 𝒱, Aᵣ x ∈ 𝒱) ∧
  (∀ x : A₀.domain, (x : X) ∈ 𝒱 → A₀ x ∈ 𝒱)

theorem isCommonInvisibleSubspace_def {p : ℕ} (A₀ : X →ₗ.[ℝ] X) (Aᵣ : X →L[ℝ] X)
    (C : X →L[ℝ] EuclideanSpace ℝ (Fin p)) (𝒱 : Submodule ℝ X) :
    IsCommonInvisibleSubspace A₀ Aᵣ C 𝒱 ↔
      IsClosed (𝒱 : Set X) ∧
      𝒱 ≤ LinearMap.ker (C : X →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) ∧
      (∀ x ∈ 𝒱, Aᵣ x ∈ 𝒱) ∧
      (∀ x : A₀.domain, (x : X) ∈ 𝒱 → A₀ x ∈ 𝒱) := by
  rfl

/-- Repaired common invisible reducing subspace: a common invisible invariant subspace whose
orthogonal projection commutes with `A₀` on `A₀.domain` (see
`README.md#formalization-notes`). -/
def IsCommonInvisibleReducingSubspace {p : ℕ} (A₀ : X →ₗ.[ℝ] X) (Aᵣ : X →L[ℝ] X)
    (C : X →L[ℝ] EuclideanSpace ℝ (Fin p)) (𝒱 : Submodule ℝ X)
    [𝒱.HasOrthogonalProjection] : Prop :=
  IsCommonInvisibleSubspace A₀ Aᵣ C 𝒱 ∧
  ∀ x : A₀.domain, ∃ hx : 𝒱.starProjection (x : X) ∈ A₀.domain,
    A₀ ⟨𝒱.starProjection (x : X), hx⟩ = 𝒱.starProjection (A₀ x)

theorem isCommonInvisibleReducingSubspace_def {p : ℕ} (A₀ : X →ₗ.[ℝ] X) (Aᵣ : X →L[ℝ] X)
    (C : X →L[ℝ] EuclideanSpace ℝ (Fin p)) (𝒱 : Submodule ℝ X)
    [𝒱.HasOrthogonalProjection] :
    IsCommonInvisibleReducingSubspace A₀ Aᵣ C 𝒱 ↔
      IsCommonInvisibleSubspace A₀ Aᵣ C 𝒱 ∧
      ∀ x : A₀.domain, ∃ hx : 𝒱.starProjection (x : X) ∈ A₀.domain,
        A₀ ⟨𝒱.starProjection (x : X), hx⟩ = 𝒱.starProjection (A₀ x) := by
  rfl

/-- Frozen open-loop operator `𝒜(d) = -d A₀ - Aᵣ` on `D(A₀)`. -/
def frozenOpenLoop (A₀ : X →ₗ.[ℝ] X) (Aᵣ : X →L[ℝ] X) (d : ℝ) : X →ₗ.[ℝ] X :=
  ((-Aᵣ : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ (-(d • A₀))

theorem frozenOpenLoop_def (A₀ : X →ₗ.[ℝ] X) (Aᵣ : X →L[ℝ] X) (d : ℝ) :
    frozenOpenLoop A₀ Aᵣ d = ((-Aᵣ : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ (-(d • A₀)) := by rfl

@[simp]
theorem frozenOpenLoop_domain (A₀ : X →ₗ.[ℝ] X) (Aᵣ : X →L[ℝ] X) (d : ℝ) :
    (frozenOpenLoop A₀ Aᵣ d).domain = A₀.domain := by rfl

@[simp]
theorem frozenOpenLoop_apply (A₀ : X →ₗ.[ℝ] X) (Aᵣ : X →L[ℝ] X) (d : ℝ) (x : A₀.domain) :
    frozenOpenLoop A₀ Aᵣ d ⟨(x : X), (frozenOpenLoop_domain A₀ Aᵣ d).symm ▸ x.2⟩ =
      -Aᵣ (x : X) - d • A₀ x := by
  change (-Aᵣ (x : X)) + -(d • A₀ x) = _
  rw [sub_eq_add_neg]

/-- Frozen closed-loop operator `𝒜_{K₁}(d) = -d A₀ - Aᵣ + B K₁ C` on `D(A₀)`. -/
def frozenClosedLoop {m p : ℕ} (A₀ : X →ₗ.[ℝ] X) (Aᵣ : X →L[ℝ] X)
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) (d : ℝ) : X →ₗ.[ℝ] X :=
  ((-regularFeedbackOp Aᵣ B C K₁ : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ (-(d • A₀))

theorem frozenClosedLoop_def {m p : ℕ} (A₀ : X →ₗ.[ℝ] X) (Aᵣ : X →L[ℝ] X)
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) (d : ℝ) :
    frozenClosedLoop A₀ Aᵣ B C K₁ d =
      ((-regularFeedbackOp Aᵣ B C K₁ : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ (-(d • A₀)) := by rfl

@[simp]
theorem frozenClosedLoop_domain {m p : ℕ} (A₀ : X →ₗ.[ℝ] X) (Aᵣ : X →L[ℝ] X)
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) (d : ℝ) :
    (frozenClosedLoop A₀ Aᵣ B C K₁ d).domain = A₀.domain := by rfl

@[simp]
theorem frozenClosedLoop_apply {m p : ℕ} (A₀ : X →ₗ.[ℝ] X) (Aᵣ : X →L[ℝ] X)
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] X) (C : X →L[ℝ] EuclideanSpace ℝ (Fin p))
    (K₁ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m)) (d : ℝ) (x : A₀.domain) :
    frozenClosedLoop A₀ Aᵣ B C K₁ d ⟨(x : X), (frozenClosedLoop_domain A₀ Aᵣ B C K₁ d).symm ▸ x.2⟩ =
      -d • A₀ x - Aᵣ (x : X) + B (K₁ (C (x : X))) := by
  change -(Aᵣ (x : X) - B (K₁ (C (x : X)))) + -(d • A₀ x) = _
  rw [neg_smul]
  abel

end OperatorsAndSolutions

end Papers.arxiv_2609_03136

end
