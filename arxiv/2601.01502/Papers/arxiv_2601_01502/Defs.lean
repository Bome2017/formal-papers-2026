module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Tianjiao Li, Ashwin
   Pananjady, "Multiscale replay: A robust algorithm for stochastic variational inequalities
   with a Markovian buffer", arXiv:2601.01502, https://arxiv.org/abs/2601.01502. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Process.Filtration

/-!
# Multiscale Experience Replay: Definitions, Algorithms, and Assumptions

This module formalizes the mathematical setup, projected stochastic approximation updates,
multiscale experience replay (MER) and serial skipped experience replay (SSER) algorithms,
dynamic delete-and-append buffer index invariants, Markovian mixing assumptions, and algorithm
parameters for Nakul, Li, and Pananjady, *"Multiscale replay: A robust algorithm for stochastic
variational inequalities with a Markovian buffer"* (`arXiv:2601.01502`).

## Main declarations

- **Variational inequality setup and regularity**: `IsVISolution`, `IsLipschitzOnSet`,
  `IsGenStronglyMonotone`, `IsStronglyMonotoneOn`,
  `strongMonotoneOn_imp_genStronglyMonotone`, `unique_viSolution_of_genStronglyMonotone`.
- **Projected stochastic approximation step**: `viProjStep`, `viProjStep_mem`,
  `viProjStep_inner_le`, `isMinOn_merObjective_iff_eq_viProjStep`, `three_point_MER`,
  `contraction_lemma_tight`, `contraction_lemma`, `viProjStep_nonexpansive`,
  `continuous_nearestPointProj`, `measurable_nearestPointProj`.
- **Algorithms and dynamic buffer**: `saEpochIterates`, `merIterate`, `sserIterate`,
  `unconstrainedSA`, `merDynamicBufferStep`, `merDynamicIndexStep`,
  `merDynamicIndexStep_strictMono`, `merDynamicIndexStep_le_self`,
  `merDynamic_epoch_index_gap`.
- **Assumptions and algorithm parameters**: `HasBoundedDomainAndInit`,
  `IsStochasticLipschitz1`, `HasStateDependentNoise`, `HasOptimalBiasDecay`,
  `HasDiffBiasDecay`, `combinedMixingConst`, `effectiveMixingTime`, `replayGap`, `epochSteps`,
  `alphaParam`, `combinedLipschitz`, `detPrefactor`, `logExponent`, `merStepSize`.

## Source correspondence

- `\label{eq:GMVI}`–`\label{eq:monotonicity}`: `IsVISolution`, `IsLipschitzOnSet`,
  `IsGenStronglyMonotone`, `IsStronglyMonotoneOn`,
  `strongMonotoneOn_imp_genStronglyMonotone`, `unique_viSolution_of_genStronglyMonotone`.
- `\label{alg:two}`, `\label{alg:three}`: `viProjStep`, `isMinOn_merObjective_iff_eq_viProjStep`,
  `saEpochIterates`, `merIterate`, `sserIterate`, `unconstrainedSA`, `merDynamicBufferStep`,
  `merDynamicIndexStep`, `merDynamic_epoch_index_gap`.
- `\label{assmp:optimal_ball}`–`\label{assmp:mixing_norm_revised}`:
  `HasBoundedDomainAndInit`, `IsStochasticLipschitz1`, `HasStateDependentNoise`,
  `HasOptimalBiasDecay`, `HasDiffBiasDecay`.
- `\label{eq:C_defn}`–`\label{eq:step_size}`: `combinedMixingConst`, `effectiveMixingTime`,
  `replayGap`, `epochSteps`, `alphaParam`, `combinedLipschitz`, `detPrefactor`, `logExponent`,
  `merStepSize`.
- `\label{lemma:three_point_MER}`, `\label{eq:convex_contraction}`:
  `three_point_MER`, `contraction_lemma_tight`, `contraction_lemma`, `viProjStep_nonexpansive`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace MeasureTheory Topology

namespace Papers.arxiv_2601_01502

/-! ### Variational inequality setup and operator regularity -/

section LipschitzOperator

variable {E : Type*} [NormedAddCommGroup E]

/-- An operator `F : E → E` is `L`-Lipschitz on `X` when `‖F x₁ - F x₂‖ ≤ L * ‖x₁ - x₂‖` for all
`x₁, x₂ ∈ X`. -/
def IsLipschitzOnSet (X : Set E) (F : E → E) (L : ℝ) : Prop :=
  ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖F x₁ - F x₂‖ ≤ L * ‖x₁ - x₂‖

/-- Definitional characterization of `IsLipschitzOnSet`. -/
theorem isLipschitzOnSet_def (X : Set E) (F : E → E) (L : ℝ) :
    IsLipschitzOnSet X F L ↔ ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖F x₁ - F x₂‖ ≤ L * ‖x₁ - x₂‖ :=
  Iff.rfl

/-- Equivalence unfolding of `IsLipschitzOnSet`. -/
@[simp, grind =]
theorem isLipschitzOnSet_iff {X : Set E} {F : E → E} {L : ℝ} :
    IsLipschitzOnSet X F L ↔ ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖F x₁ - F x₂‖ ≤ L * ‖x₁ - x₂‖ :=
  Iff.rfl

end LipschitzOperator

section VariationalInequality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A point `xStar ∈ X` solves the variational inequality for operator `F` on `X` when
`0 ≤ ⟪F xStar, x - xStar⟫_ℝ` for every `x ∈ X`. -/
def IsVISolution (X : Set E) (F : E → E) (xStar : E) : Prop :=
  xStar ∈ X ∧ ∀ x ∈ X, 0 ≤ inner ℝ (F xStar) (x - xStar)

/-- Definitional characterization of `IsVISolution`. -/
theorem isVISolution_def (X : Set E) (F : E → E) (xStar : E) :
    IsVISolution X F xStar ↔ xStar ∈ X ∧ ∀ x ∈ X, 0 ≤ inner ℝ (F xStar) (x - xStar) :=
  Iff.rfl

/-- Equivalence unfolding of `IsVISolution`. -/
@[simp, grind =]
theorem isVISolution_iff {X : Set E} {F : E → E} {xStar : E} :
    IsVISolution X F xStar ↔ xStar ∈ X ∧ ∀ x ∈ X, 0 ≤ inner ℝ (F xStar) (x - xStar) :=
  Iff.rfl

/-- An operator `F : E → E` is `μ`-generalized strongly monotone on `X` around `xStar` when
`μ * ‖x - xStar‖ ^ 2 ≤ ⟪F x, x - xStar⟫_ℝ` for every `x ∈ X`. -/
def IsGenStronglyMonotone (X : Set E) (F : E → E) (xStar : E) (μ : ℝ) : Prop :=
  ∀ x ∈ X, μ * ‖x - xStar‖ ^ 2 ≤ inner ℝ (F x) (x - xStar)

/-- Definitional characterization of `IsGenStronglyMonotone`. -/
theorem isGenStronglyMonotone_def (X : Set E) (F : E → E) (xStar : E) (μ : ℝ) :
    IsGenStronglyMonotone X F xStar μ ↔
      ∀ x ∈ X, μ * ‖x - xStar‖ ^ 2 ≤ inner ℝ (F x) (x - xStar) :=
  Iff.rfl

/-- Equivalence unfolding of `IsGenStronglyMonotone`. -/
@[simp, grind =]
theorem isGenStronglyMonotone_iff {X : Set E} {F : E → E} {xStar : E} {μ : ℝ} :
    IsGenStronglyMonotone X F xStar μ ↔
      ∀ x ∈ X, μ * ‖x - xStar‖ ^ 2 ≤ inner ℝ (F x) (x - xStar) :=
  Iff.rfl

/-- An operator `F : E → E` is `μ`-strongly monotone on `X` when
`μ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪F x₁ - F x₂, x₁ - x₂⟫_ℝ` for all `x₁, x₂ ∈ X`. -/
def IsStronglyMonotoneOn (X : Set E) (F : E → E) (μ : ℝ) : Prop :=
  ∀ x₁ ∈ X, ∀ x₂ ∈ X, μ * ‖x₁ - x₂‖ ^ 2 ≤ inner ℝ (F x₁ - F x₂) (x₁ - x₂)

/-- Definitional characterization of `IsStronglyMonotoneOn`. -/
theorem isStronglyMonotoneOn_def (X : Set E) (F : E → E) (μ : ℝ) :
    IsStronglyMonotoneOn X F μ ↔
      ∀ x₁ ∈ X, ∀ x₂ ∈ X, μ * ‖x₁ - x₂‖ ^ 2 ≤ inner ℝ (F x₁ - F x₂) (x₁ - x₂) :=
  Iff.rfl

/-- Equivalence unfolding of `IsStronglyMonotoneOn`. -/
@[simp, grind =]
theorem isStronglyMonotoneOn_iff {X : Set E} {F : E → E} {μ : ℝ} :
    IsStronglyMonotoneOn X F μ ↔
      ∀ x₁ ∈ X, ∀ x₂ ∈ X, μ * ‖x₁ - x₂‖ ^ 2 ≤ inner ℝ (F x₁ - F x₂) (x₁ - x₂) :=
  Iff.rfl

/-- Every `μ`-strongly monotone operator on `X` is `μ`-generalized strongly monotone around any
variational inequality solution `xStar`. -/
theorem strongMonotoneOn_imp_genStronglyMonotone {X : Set E} {F : E → E} {xStar : E} {μ : ℝ}
    (hsol : IsVISolution X F xStar) (hmono : IsStronglyMonotoneOn X F μ) :
    IsGenStronglyMonotone X F xStar μ := by
  intro x hx
  have h1 : μ * ‖x - xStar‖ ^ 2 ≤ inner ℝ (F x - F xStar) (x - xStar) :=
    hmono x hx xStar hsol.1
  have h2 : 0 ≤ inner ℝ (F xStar) (x - xStar) := hsol.2 x hx
  rw [inner_sub_left] at h1
  linarith

/-- Uniqueness of the variational inequality solution under generalized strong monotonicity with
modulus `0 < μ`. -/
theorem unique_viSolution_of_genStronglyMonotone {X : Set E} {F : E → E} {x₁ x₂ : E} {μ : ℝ}
    (hμ : 0 < μ) (h₁ : IsVISolution X F x₁) (h₂ : IsVISolution X F x₂)
    (hmono : IsGenStronglyMonotone X F x₁ μ) :
    x₂ = x₁ := by
  have hvi : 0 ≤ inner ℝ (F x₂) (x₁ - x₂) := h₂.2 x₁ h₁.1
  have hsm : μ * ‖x₂ - x₁‖ ^ 2 ≤ inner ℝ (F x₂) (x₂ - x₁) := hmono x₂ h₂.1
  have hneg : inner ℝ (F x₂) (x₁ - x₂) = -inner ℝ (F x₂) (x₂ - x₁) := by
    have hsub : x₁ - x₂ = -(x₂ - x₁) := by abel
    rw [hsub, inner_neg_right]
  have hnonpos : μ * ‖x₂ - x₁‖ ^ 2 ≤ 0 := by linarith
  have hsq_nonpos : ‖x₂ - x₁‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hnonpos hμ
  have hnorm_zero : ‖x₂ - x₁‖ = 0 := by
    nlinarith [norm_nonneg (x₂ - x₁), sq_nonneg ‖x₂ - x₁‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

/-- Uniqueness of the variational inequality solution under strong monotonicity on `X` with modulus
`0 < μ`. -/
theorem unique_viSolution_of_stronglyMonotoneOn {X : Set E} {F : E → E} {x₁ x₂ : E} {μ : ℝ}
    (hμ : 0 < μ) (h₁ : IsVISolution X F x₁) (h₂ : IsVISolution X F x₂)
    (hmono : IsStronglyMonotoneOn X F μ) :
    x₂ = x₁ :=
  unique_viSolution_of_genStronglyMonotone hμ h₁ h₂
    (strongMonotoneOn_imp_genStronglyMonotone h₁ hmono)

end VariationalInequality

/-! ### Projected stochastic approximation step and Euclidean variational optimality -/

section ProjectedStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One Euclidean projected stochastic approximation step from anchor `y` along direction `g` with
step size `η`, defined as the metric projection `Metric.nearestPointProj X (y - η • g)`. -/
noncomputable def viProjStep (X : Set E) (η : ℝ) (y g : E) : E :=
  Metric.nearestPointProj X (y - η • g)

/-- Definitional unfolding of `viProjStep`. -/
theorem viProjStep_def (X : Set E) (η : ℝ) (y g : E) :
    viProjStep X η y g = Metric.nearestPointProj X (y - η • g) :=
  rfl

/-- Taking a zero step from a feasible point `y ∈ X` leaves `y` unchanged. -/
@[simp]
theorem viProjStep_zero_step {X : Set E} {y : E} (hy : y ∈ X) (g : E) :
    viProjStep X 0 y g = y := by
  rw [viProjStep_def, zero_smul, sub_zero]
  exact Metric.nearestPointProj_of_mem hy

/-- Stepping along the zero direction from a feasible point `y ∈ X` leaves `y` unchanged. -/
@[simp]
theorem viProjStep_zero_dir {X : Set E} (η : ℝ) {y : E} (hy : y ∈ X) :
    viProjStep X η y 0 = y := by
  rw [viProjStep_def, smul_zero, sub_zero]
  exact Metric.nearestPointProj_of_mem hy

section CompleteHilbert

variable [CompleteSpace E]

/-- Feasibility of the projected stochastic approximation step on a nonempty closed convex set
`X`. -/
theorem viProjStep_mem {X : Set E} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (η : ℝ) (y g : E) :
    viProjStep X η y g ∈ X := by
  have hunp : y - η • g ∈ Metric.unpSet X := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hX_ne hX_closed hX_conv]
    exact Set.mem_univ _
  exact Metric.nearestPointProj_mem_of_mem_unpSet hunp

/-- First-order variational characterization of `viProjStep` on a nonempty closed convex set `X`. -/
theorem viProjStep_inner_le {X : Set E} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (η : ℝ) (y g : E) :
    ∀ x ∈ X, inner ℝ ((y - η • g) - viProjStep X η y g) (x - viProjStep X η y g) ≤ 0 := by
  have hunp : y - η • g ∈ Metric.unpSet X := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hX_ne hX_closed hX_conv]
    exact Set.mem_univ _
  have hproj := Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp
  exact ((Metric.mem_metricProjSet_iff_inner_le_zero hX_conv).mp hproj).2

/-- Equivalence between `p = viProjStep X η y g` and the normal-cone variational inequality. -/
theorem eq_viProjStep_iff {X : Set E} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (η : ℝ) (y g p : E) :
    p = viProjStep X η y g ↔
      p ∈ X ∧ ∀ x ∈ X, inner ℝ ((y - η • g) - p) (x - p) ≤ 0 := by
  have hunp : y - η • g ∈ Metric.unpSet X := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hX_ne hX_closed hX_conv]
    exact Set.mem_univ _
  rw [← Metric.mem_metricProjSet_iff_inner_le_zero hX_conv]
  exact ⟨fun h ↦ h ▸ Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp,
    Metric.eq_nearestPointProj_of_mem_unpSet hunp⟩

/-- Equivalence between minimizing the Euclidean proximal objective
`x ↦ η * ⟪g, x⟫_ℝ + (1 / 2) * ‖x - y‖ ^ 2` over `X` and `x' = viProjStep X η y g`. -/
theorem isMinOn_merObjective_iff_eq_viProjStep {X : Set E} {η : ℝ} (hη : 0 < η)
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (y g x' : E) :
    x' ∈ X ∧ IsMinOn (fun x ↦ η * inner ℝ g x + (1 / 2 : ℝ) * ‖x - y‖ ^ 2) X x' ↔
      x' = viProjStep X η y g := by
  have hunp : y - η • g ∈ Metric.unpSet X := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hX_ne hX_closed hX_conv]
    exact Set.mem_univ _
  have hobj : ∀ x : E, η * inner ℝ g x + (1 / 2 : ℝ) * ‖x - y‖ ^ 2 =
      η * Optimization.bregmanProxObj (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
        (innerSL ℝ g) η⁻¹ y x := by
    intro x
    rw [Optimization.bregmanProxObj_half_norm_sq, innerSL_apply_apply]
    have hη0 : η ≠ 0 := hη.ne'
    field_simp
  have hmin_iff :
      IsMinOn (fun x ↦ η * inner ℝ g x + (1 / 2 : ℝ) * ‖x - y‖ ^ 2) X x' ↔
        IsMinOn (fun x : E ↦ ‖(y - η • g) - x‖ ^ 2) X x' := by
    have h1 :
        IsMinOn (fun x ↦ η * inner ℝ g x + (1 / 2 : ℝ) * ‖x - y‖ ^ 2) X x' ↔
          IsMinOn (Optimization.bregmanProxObj (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
            (innerSL ℝ g) η⁻¹ y) X x' := by
      refine forall₂_congr fun x _ ↦ ?_
      change η * inner ℝ g x' + (1 / 2 : ℝ) * ‖x' - y‖ ^ 2 ≤
          η * inner ℝ g x + (1 / 2 : ℝ) * ‖x - y‖ ^ 2 ↔
        Optimization.bregmanProxObj (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
            (innerSL ℝ g) η⁻¹ y x' ≤
          Optimization.bregmanProxObj (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
            (innerSL ℝ g) η⁻¹ y x
      rw [hobj x', hobj x]
      exact mul_le_mul_iff_right₀ hη
    rw [h1, Optimization.isMinOn_bregmanProxObj_half_norm_sq_iff (inv_pos.mpr hη)]
    refine forall₂_congr fun x _ ↦ ?_
    change ‖x' - (y - (η⁻¹)⁻¹ • g)‖ ^ 2 ≤ ‖x - (y - (η⁻¹)⁻¹ • g)‖ ^ 2 ↔
      ‖(y - η • g) - x'‖ ^ 2 ≤ ‖(y - η • g) - x‖ ^ 2
    rw [inv_inv, norm_sub_rev x', norm_sub_rev x]
  have hnorm_iff :
      IsMinOn (fun x : E ↦ ‖(y - η • g) - x‖ ^ 2) X x' ↔
        ∀ x ∈ X, ‖(y - η • g) - x'‖ ≤ ‖(y - η • g) - x‖ := by
    refine forall₂_congr fun x _ ↦ ?_
    change ‖(y - η • g) - x'‖ ^ 2 ≤ ‖(y - η • g) - x‖ ^ 2 ↔
      ‖(y - η • g) - x'‖ ≤ ‖(y - η • g) - x‖
    exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)
  rw [hmin_iff, hnorm_iff, ← Metric.mem_metricProjSet_iff_norm]
  exact ⟨Metric.eq_nearestPointProj_of_mem_unpSet hunp,
    fun h ↦ h ▸ Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp⟩

/-- Three-point inequality for the Euclidean projected stochastic approximation step. -/
theorem three_point_MER {X : Set E} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (η : ℝ) (y g : E) {x : E} (hx : x ∈ X) :
    η * inner ℝ g (viProjStep X η y g - x) + (1 / 2 : ℝ) * ‖viProjStep X η y g - y‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖y - x‖ ^ 2 - (1 / 2 : ℝ) * ‖viProjStep X η y g - x‖ ^ 2 := by
  set p := viProjStep X η y g
  have hinner : inner ℝ ((y - η • g) - p) (x - p) ≤ 0 :=
    viProjStep_inner_le hX_ne hX_closed hX_conv η y g x hx
  have hdecomp1 : inner ℝ ((y - η • g) - p) (x - p) =
      inner ℝ (y - p) (x - p) + η * inner ℝ g (p - x) := by
    have h1 : (y - η • g) - p = (y - p) - η • g := by abel
    have h2 : x - p = -(p - x) := by abel
    rw [h1, inner_sub_left, real_inner_smul_left]
    nth_rw 2 [h2]
    rw [inner_neg_right]
    ring
  have hdecomp2 : ‖y - x‖ ^ 2 =
      ‖p - y‖ ^ 2 - 2 * inner ℝ (y - p) (x - p) + ‖p - x‖ ^ 2 := by
    have hyx : y - x = (y - p) - (x - p) := by abel
    rw [hyx, norm_sub_sq_real, norm_sub_rev y p, norm_sub_rev x p]
  linarith

/-- Nonexpansiveness of the Euclidean nearest-point projection onto a nonempty closed convex
subset `X`. -/
theorem viProjStep_nonexpansive {X : Set E} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (u v : E) :
    ‖Metric.nearestPointProj X u - Metric.nearestPointProj X v‖ ≤ ‖u - v‖ := by
  have hunp : Metric.unpSet X = Set.univ :=
    Metric.unpSet_eq_univ_of_isClosed_convex hX_ne hX_closed hX_conv
  have hu_mem : u ∈ Metric.unpSet X := hunp ▸ Set.mem_univ u
  have hv_mem : v ∈ Metric.unpSet X := hunp ▸ Set.mem_univ v
  set p := Metric.nearestPointProj X u
  set q := Metric.nearestPointProj X v
  obtain ⟨hpX, hp_in⟩ := (Metric.mem_metricProjSet_iff_inner_le_zero hX_conv).mp
    (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hu_mem)
  obtain ⟨hqX, hq_in⟩ := (Metric.mem_metricProjSet_iff_inner_le_zero hX_conv).mp
    (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hv_mem)
  have h1 : inner ℝ (u - p) (q - p) ≤ 0 := hp_in q hqX
  have h2 : inner ℝ (v - q) (p - q) ≤ 0 := hq_in p hpX
  have hsq : ‖p - q‖ ^ 2 ≤ inner ℝ (u - v) (p - q) := by
    have hdecomp : ‖p - q‖ ^ 2 - inner ℝ (u - v) (p - q) =
        inner ℝ (u - p) (q - p) + inner ℝ (v - q) (p - q) := by
      have hqp : q - p = -(p - q) := by abel
      have huv : u - v = (u - p) - (v - q) + (p - q) := by abel
      rw [hqp, inner_neg_right, huv, inner_add_left, inner_sub_left,
        real_inner_self_eq_norm_sq]
      ring
    linarith
  have hcs : inner ℝ (u - v) (p - q) ≤ ‖u - v‖ * ‖p - q‖ :=
    real_inner_le_norm (u - v) (p - q)
  have hmul : ‖p - q‖ * ‖p - q‖ ≤ ‖u - v‖ * ‖p - q‖ := by
    rw [← sq]
    exact hsq.trans hcs
  rcases eq_or_lt_of_le (norm_nonneg (p - q)) with h0 | hpos
  · rw [← h0]
    exact norm_nonneg (u - v)
  · exact le_of_mul_le_mul_right hmul hpos

/-- Tight one-step displacement bound `‖viProjStep X η y g - y‖ ≤ η * ‖g‖` when `y ∈ X` and
`0 ≤ η`. -/
theorem contraction_lemma_tight {X : Set E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {η : ℝ} (hη : 0 ≤ η) {y : E} (hy : y ∈ X) (g : E) :
    ‖viProjStep X η y g - y‖ ≤ η * ‖g‖ := by
  rw [viProjStep_def]
  have hy_proj : Metric.nearestPointProj X y = y := Metric.nearestPointProj_of_mem hy
  have hne := viProjStep_nonexpansive ⟨y, hy⟩ hX_closed hX_conv (y - η • g) y
  have hsub : (y - η • g) - y = -(η • g) := by abel
  rw [hy_proj, hsub, norm_neg, norm_smul, Real.norm_of_nonneg hη] at hne
  exact hne

/-- One-step displacement bound `‖viProjStep X η y g - y‖ ≤ 2 * η * ‖g‖` when `y ∈ X` and
`0 ≤ η`. -/
theorem contraction_lemma {X : Set E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {η : ℝ} (hη : 0 ≤ η) {y : E} (hy : y ∈ X) (g : E) :
    ‖viProjStep X η y g - y‖ ≤ 2 * η * ‖g‖ := by
  have htight := contraction_lemma_tight hX_closed hX_conv hη hy g
  have hnonneg : 0 ≤ η * ‖g‖ := mul_nonneg hη (norm_nonneg g)
  linarith

/-- Continuity of `Metric.nearestPointProj X` on any proper Hilbert space for nonempty closed
convex `X`. -/
theorem continuous_nearestPointProj [ProperSpace E] {X : Set E} (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) :
    Continuous (Metric.nearestPointProj X) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hx : x ∈ Metric.unpSet X := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hX_ne hX_closed hX_conv]
    exact Set.mem_univ x
  exact Metric.continuousAt_nearestPointProj hX_ne hX_closed hx

end CompleteHilbert

/-- Borel measurability of `Metric.nearestPointProj X` on `EuclideanSpace ℝ (Fin n)` for any
nonempty closed convex subset `X`. -/
theorem measurable_nearestPointProj {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) :
    Measurable (Metric.nearestPointProj X) :=
  (continuous_nearestPointProj hX_ne hX_closed hX_conv).measurable

/-- Measurability of `ω ↦ viProjStep X η (y ω) (g ω)` on `EuclideanSpace ℝ (Fin n)` when `y` and
`g` are measurable. -/
theorem measurable_viProjStep {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (η : ℝ) {y g : Ω → EuclideanSpace ℝ (Fin n)}
    (hy : Measurable y) (hg : Measurable g) :
    Measurable (fun ω ↦ viProjStep X η (y ω) (g ω)) :=
  (measurable_nearestPointProj hX_ne hX_closed hX_conv).comp (hy.sub (hg.const_smul η))

end ProjectedStep

/-! ### MER and SSER algorithms and dynamic delete-and-append buffer -/

section Algorithms

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Zero-indexed iterate sequence of projected stochastic approximation within an epoch starting at
`xInit` with step size `η` and sample stream `samples : ℕ → Ξ`. -/
noncomputable def saEpochIterates (X : Set E) (Ftilde : E → Ξ → E) (η : ℝ) (xInit : E)
    (samples : ℕ → Ξ) : ℕ → E
  | 0 => xInit
  | t + 1 =>
      let xt := saEpochIterates X Ftilde η xInit samples t
      viProjStep X η xt (Ftilde xt (samples t))

@[simp]
theorem saEpochIterates_zero (X : Set E) (Ftilde : E → Ξ → E) (η : ℝ) (xInit : E)
    (samples : ℕ → Ξ) :
    saEpochIterates X Ftilde η xInit samples 0 = xInit :=
  rfl

@[simp]
theorem saEpochIterates_succ (X : Set E) (Ftilde : E → Ξ → E) (η : ℝ) (xInit : E)
    (samples : ℕ → Ξ) (t : ℕ) :
    saEpochIterates X Ftilde η xInit samples (t + 1) =
      viProjStep X η (saEpochIterates X Ftilde η xInit samples t)
        (Ftilde (saEpochIterates X Ftilde η xInit samples t) (samples t)) :=
  rfl

/-- All iterates of `saEpochIterates` remain in `X` whenever `X` is closed and convex and
`xInit ∈ X`. -/
theorem saEpochIterates_mem [CompleteSpace E] {X : Set E} (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (Ftilde : E → Ξ → E) (η : ℝ) {xInit : E} (hxInit : xInit ∈ X)
    (samples : ℕ → Ξ) (t : ℕ) :
    saEpochIterates X Ftilde η xInit samples t ∈ X := by
  rcases t with _ | t
  · exact hxInit
  · rw [saEpochIterates_succ]
    exact viProjStep_mem ⟨xInit, hxInit⟩ hX_closed hX_conv _ _ _

/-- One-indexed epoch sample schedule `s ↦ ξ ((s + 1) * τ)` with replay gap `τ`. -/
def epochSampleSchedule (ξ : ℕ → Ξ) (τ : ℕ) : ℕ → Ξ :=
  fun s ↦ ξ ((s + 1) * τ)

/-- One-indexed iterate `x_t^{(k)}` of the Multiscale Experience Replay (MER) algorithm in epoch `k`
with buffer size `B`, step-size schedule `η`, epoch initializations `xInit`, and stream `ξ`. -/
noncomputable def merIterate (X : Set E) (Ftilde : E → Ξ → E) (B : ℕ) (η : ℕ → ℝ)
    (xInit : ℕ → E) (ξ : ℕ → Ξ) (k t : ℕ) : E :=
  saEpochIterates X Ftilde (η k) (xInit k) (epochSampleSchedule ξ (B / 2 ^ k)) (t - 1)

@[simp]
theorem merIterate_one (X : Set E) (Ftilde : E → Ξ → E) (B : ℕ) (η : ℕ → ℝ)
    (xInit : ℕ → E) (ξ : ℕ → Ξ) (k : ℕ) :
    merIterate X Ftilde B η xInit ξ k 1 = xInit k :=
  rfl

theorem merIterate_add_one (X : Set E) (Ftilde : E → Ξ → E) (B : ℕ) (η : ℕ → ℝ)
    (xInit : ℕ → E) (ξ : ℕ → Ξ) (k t : ℕ) :
    merIterate X Ftilde B η xInit ξ k (t + 1) =
      saEpochIterates X Ftilde (η k) (xInit k) (epochSampleSchedule ξ (B / 2 ^ k)) t :=
  rfl

theorem merIterate_succ (X : Set E) (Ftilde : E → Ξ → E) (B : ℕ) (η : ℕ → ℝ)
    (xInit : ℕ → E) (ξ : ℕ → Ξ) (k : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    merIterate X Ftilde B η xInit ξ k (t + 1) =
      viProjStep X (η k) (merIterate X Ftilde B η xInit ξ k t)
        (Ftilde (merIterate X Ftilde B η xInit ξ k t) (ξ (t * (B / 2 ^ k)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rfl

/-- One-indexed iterate of the Serial Skipped Experience Replay (SSER) algorithm with skipping gap
`stepSkip`. -/
noncomputable def sserIterate (X : Set E) (Ftilde : E → Ξ → E) (η : ℝ) (xInit : E)
    (ξ : ℕ → Ξ) (stepSkip t : ℕ) : E :=
  saEpochIterates X Ftilde η xInit (epochSampleSchedule ξ stepSkip) (t - 1)

@[simp]
theorem sserIterate_one (X : Set E) (Ftilde : E → Ξ → E) (η : ℝ) (xInit : E)
    (ξ : ℕ → Ξ) (stepSkip : ℕ) :
    sserIterate X Ftilde η xInit ξ stepSkip 1 = xInit :=
  rfl

theorem sserIterate_add_one (X : Set E) (Ftilde : E → Ξ → E) (η : ℝ) (xInit : E)
    (ξ : ℕ → Ξ) (stepSkip t : ℕ) :
    sserIterate X Ftilde η xInit ξ stepSkip (t + 1) =
      saEpochIterates X Ftilde η xInit (epochSampleSchedule ξ stepSkip) t :=
  rfl

/-- Unconstrained stochastic approximation sequence `x_{t+1}' = x_t' - η • Ftilde x_t' (samples t)`
used in the Wasserstein coupling analysis of SSER. -/
noncomputable def unconstrainedSA (Ftilde : E → Ξ → E) (η : ℝ) (xInit : E)
    (samples : ℕ → Ξ) : ℕ → E
  | 0 => xInit
  | t + 1 =>
      let xt := unconstrainedSA Ftilde η xInit samples t
      xt - η • Ftilde xt (samples t)

@[simp]
theorem unconstrainedSA_zero (Ftilde : E → Ξ → E) (η : ℝ) (xInit : E) (samples : ℕ → Ξ) :
    unconstrainedSA Ftilde η xInit samples 0 = xInit :=
  rfl

@[simp]
theorem unconstrainedSA_succ (Ftilde : E → Ξ → E) (η : ℝ) (xInit : E) (samples : ℕ → Ξ)
    (t : ℕ) :
    unconstrainedSA Ftilde η xInit samples (t + 1) =
      unconstrainedSA Ftilde η xInit samples t -
        η • Ftilde (unconstrainedSA Ftilde η xInit samples t) (samples t) :=
  rfl

/-- On `Set.univ`, projected SA iterates coincide with unconstrained SA iterates. -/
theorem saEpochIterates_univ_eq_unconstrainedSA (Ftilde : E → Ξ → E) (η : ℝ) (xInit : E)
    (samples : ℕ → Ξ) (t : ℕ) :
    saEpochIterates Set.univ Ftilde η xInit samples t =
      unconstrainedSA Ftilde η xInit samples t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [saEpochIterates_succ, unconstrainedSA_succ, ih, viProjStep_def,
        Metric.nearestPointProj_of_mem (Set.mem_univ _)]

/-- One delete-and-append update on a memory buffer `buf : Fin B → Ξ`: deletes slot `pos` and
appends `nextSample` at the end of the buffer. -/
def merDynamicBufferStep {B : ℕ} (buf : Fin B → Ξ) (pos : Fin B) (nextSample : Ξ) :
    Fin B → Ξ :=
  fun j ↦
    if _ : j.val < pos.val then buf j
    else if h : j.val + 1 < B then buf ⟨j.val + 1, h⟩
    else nextSample

/-- One delete-and-append index update on a buffer index map `idx : Fin B → ℕ`: deletes slot `pos`
and appends `nextStreamIdx` at the end of the buffer. -/
def merDynamicIndexStep {B : ℕ} (idx : Fin B → ℕ) (pos : Fin B) (nextStreamIdx : ℕ) :
    Fin B → ℕ :=
  fun j ↦
    if _ : j.val < pos.val then idx j
    else if h : j.val + 1 < B then idx ⟨j.val + 1, h⟩
    else nextStreamIdx

/-- Buffer updates commute with indexing into an underlying sample stream `stream : ℕ → Ξ`. -/
theorem merDynamicBufferStep_eq_comp {B : ℕ} (stream : ℕ → Ξ) (idx : Fin B → ℕ)
    (buf : Fin B → Ξ) (hbuf : ∀ j : Fin B, buf j = stream (idx j)) (pos : Fin B)
    (nextStreamIdx : ℕ) (j : Fin B) :
    merDynamicBufferStep buf pos (stream nextStreamIdx) j =
      stream (merDynamicIndexStep idx pos nextStreamIdx j) := by
  dsimp [merDynamicBufferStep, merDynamicIndexStep]
  split_ifs <;> simp [hbuf]

/-- Strict monotonicity of buffer stream indices is preserved by `merDynamicIndexStep` whenever the
newly appended stream index exceeds all current buffer indices. -/
theorem merDynamicIndexStep_strictMono {B : ℕ} {idx : Fin B → ℕ} {pos : Fin B}
    {nextStreamIdx : ℕ} (hmono : StrictMono idx)
    (hmax : ∀ j : Fin B, idx j < nextStreamIdx) :
    StrictMono (merDynamicIndexStep idx pos nextStreamIdx) := by
  intro i j hij
  have hij_val : i.val < j.val := hij
  dsimp [merDynamicIndexStep]
  split_ifs with hi hj1 hj2 hj1 hj2
  · exact hmono hij
  · exact hmono (Fin.lt_def.mpr (by dsimp; omega))
  · exact hmax i
  · exact absurd hij_val (by omega)
  · exact hmono (Fin.lt_def.mpr (by dsimp; omega))
  · exact hmax ⟨i.val + 1, hj1⟩
  · exact absurd hij_val (by omega)
  · exact absurd hij_val (by omega)
  · exact absurd hij_val (by omega)

/-- Every slot in the updated buffer holds a stream index at least as large as before. -/
theorem merDynamicIndexStep_le_self {B : ℕ} {idx : Fin B → ℕ} {pos : Fin B}
    {nextStreamIdx : ℕ} (hmono : Monotone idx)
    (hmax : ∀ j : Fin B, idx j ≤ nextStreamIdx) (j : Fin B) :
    idx j ≤ merDynamicIndexStep idx pos nextStreamIdx j := by
  dsimp [merDynamicIndexStep]
  split_ifs with hj1 hj2
  · exact le_rfl
  · exact hmono (Fin.le_def.mpr (by dsimp; omega))
  · exact hmax j

private lemma merDynamicIndexStep_base_le {B : ℕ} {idx : Fin B → ℕ} {pos : Fin B}
    {nextStreamIdx : ℕ} (hbase : ∀ j : Fin B, j.val + 1 ≤ idx j)
    (hmax : ∀ j : Fin B, idx j < nextStreamIdx) (j : Fin B) :
    j.val + 1 ≤ merDynamicIndexStep idx pos nextStreamIdx j := by
  have hB_pos : 0 < B := pos.pos
  have hj_lt : j.val < B := j.isLt
  dsimp [merDynamicIndexStep]
  split_ifs with hj1 hj2
  · exact hbase j
  · have h := hbase ⟨j.val + 1, hj2⟩
    dsimp at h
    omega
  · have hlast : B - 1 < B := Nat.sub_lt hB_pos Nat.zero_lt_one
    have h1 := hbase ⟨B - 1, hlast⟩
    dsimp at h1
    have h2 := hmax ⟨B - 1, hlast⟩
    omega

private lemma strictMono_add_diff_le {B : ℕ} {f : Fin B → ℕ} (hf : StrictMono f)
    {a b : Fin B} (hab : a ≤ b) :
    f a + (b.val - a.val) ≤ f b := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
  induction k generalizing a b with
  | zero =>
      have hab_eq : a = b := Fin.ext (by omega)
      subst hab_eq
      simp
  | succ k ih =>
      have ha_succ_lt : a.val + 1 < B := by omega
      let a' : Fin B := ⟨a.val + 1, ha_succ_lt⟩
      have haa' : a < a' := Fin.lt_def.mpr (by simp [a'])
      have ha'b : a' ≤ b := Fin.le_def.mpr (by simp [a']; omega)
      have hstep : f a + 1 ≤ f a' := hf haa'
      have hrest : f a' + (b.val - a'.val) ≤ f b := ih ha'b (by simp [a']; omega)
      have hval : a'.val = a.val + 1 := rfl
      omega

/-- Trajectory of buffer stream indices across steps `t = 0, 1, ...` under dynamic
delete-and-append updates. -/
def merDynamicIndexTrace {B : ℕ} (idx0 : Fin B → ℕ) (pos : ℕ → Fin B)
    (nextStreamIdx : ℕ → ℕ) : ℕ → (Fin B → ℕ)
  | 0 => idx0
  | t + 1 =>
      merDynamicIndexStep (merDynamicIndexTrace idx0 pos nextStreamIdx t)
        (pos t) (nextStreamIdx t)

/-- Buffer slot `(t + 1) * τ_k - 1` (clamped at `B - 1` for `t ≥ T_k`) accessed at step `t` of
an epoch with `B = T_k * τ_k`, `1 ≤ τ_k`, and `0 < T_k`. -/
def merEpochSlot {B T_k τ_k : ℕ} (hB : B = T_k * τ_k) (hτ : 1 ≤ τ_k) (hT : 0 < T_k)
    (t : ℕ) : Fin B :=
  if ht : t < T_k then
    ⟨(t + 1) * τ_k - 1, by
      have h1 : 1 ≤ (t + 1) * τ_k := Nat.mul_pos (Nat.succ_pos t) hτ
      have h2 : (t + 1) * τ_k ≤ B := hB ▸ Nat.mul_le_mul_right τ_k ht
      omega⟩
  else
    ⟨B - 1, by
      have h1 : 1 ≤ B := hB ▸ Nat.mul_pos hT hτ
      omega⟩

private lemma merDynamicIndexTrace_invariant {B : ℕ} (idx0 : Fin B → ℕ) (pos : ℕ → Fin B)
    (nextStreamIdx : ℕ → ℕ) (hmono : StrictMono idx0)
    (hbase : ∀ j : Fin B, j.val + 1 ≤ idx0 j) (hnext_mono : StrictMono nextStreamIdx)
    (hnext_gt : ∀ j : Fin B, idx0 j < nextStreamIdx 0) (t : ℕ) :
    StrictMono (merDynamicIndexTrace idx0 pos nextStreamIdx t) ∧
      (∀ j : Fin B, j.val + 1 ≤ merDynamicIndexTrace idx0 pos nextStreamIdx t j) ∧
      (∀ j : Fin B, merDynamicIndexTrace idx0 pos nextStreamIdx t j < nextStreamIdx t) := by
  induction t with
  | zero => exact ⟨hmono, hbase, hnext_gt⟩
  | succ t ih =>
      rcases ih with ⟨ih_mono, ih_base, ih_gt⟩
      refine ⟨merDynamicIndexStep_strictMono ih_mono ih_gt,
        merDynamicIndexStep_base_le ih_base ih_gt, fun j ↦ ?_⟩
      dsimp [merDynamicIndexTrace, merDynamicIndexStep]
      split_ifs with hj1 hj2
      · exact (ih_gt j).trans (hnext_mono (Nat.lt_succ_self t))
      · exact (ih_gt ⟨j.val + 1, hj2⟩).trans (hnext_mono (Nat.lt_succ_self t))
      · exact hnext_mono (Nat.lt_succ_self t)

/-- Under dynamic delete-and-append buffer updates with `B = T_k * τ_k` and `1 ≤ τ_k`, the
accessed stream indices `s t` at steps `t = 0, ..., T_k - 1` satisfy `τ_k ≤ s 0` and
`s t + τ_k ≤ s (t + 1)` for all `t + 1 < T_k`. -/
theorem merDynamic_epoch_index_gap {B T_k τ_k : ℕ} (hB : B = T_k * τ_k) (hτ : 1 ≤ τ_k)
    (hT : 0 < T_k) (idx0 : Fin B → ℕ) (nextStreamIdx : ℕ → ℕ) (hmono : StrictMono idx0)
    (hbase : ∀ j : Fin B, j.val + 1 ≤ idx0 j) (hnext_mono : StrictMono nextStreamIdx)
    (hnext_gt : ∀ j : Fin B, idx0 j < nextStreamIdx 0) :
    let pos := merEpochSlot hB hτ hT
    let s : ℕ → ℕ := fun t ↦ merDynamicIndexTrace idx0 pos nextStreamIdx t (pos t)
    τ_k ≤ s 0 ∧ ∀ t : ℕ, t + 1 < T_k → s t + τ_k ≤ s (t + 1) := by
  intro pos s
  have hinv := merDynamicIndexTrace_invariant idx0 pos nextStreamIdx hmono hbase hnext_mono hnext_gt
  constructor
  · have hpos0 : (pos 0).val = τ_k - 1 := by
      simp [pos, merEpochSlot, hT]
    have hb0 := (hinv 0).2.1 (pos 0)
    change (pos 0).val + 1 ≤ s 0 at hb0
    omega
  · intro t ht
    have ht0 : t < T_k := Nat.lt_of_succ_lt ht
    have hpos_t : (pos t).val = (t + 1) * τ_k - 1 := by
      simp [pos, merEpochSlot, ht0]
    have hpos_succ : (pos (t + 1)).val = (t + 2) * τ_k - 1 := by
      simp [pos, merEpochSlot, ht]
    have hpos_le : pos t ≤ pos (t + 1) := by
      rw [Fin.le_def, hpos_t, hpos_succ]
      have h1 : 1 ≤ (t + 1) * τ_k := Nat.mul_pos (Nat.succ_pos t) hτ
      have h2 : (t + 1) * τ_k ≤ (t + 2) * τ_k := Nat.mul_le_mul_right τ_k (by omega)
      omega
    have hmono_t := (hinv t).1
    have hdiff_le := strictMono_add_diff_le hmono_t hpos_le
    have hdiff_eq : (pos (t + 1)).val - (pos t).val = τ_k := by
      rw [hpos_t, hpos_succ]
      have h1 : 1 ≤ (t + 1) * τ_k := Nat.mul_pos (Nat.succ_pos t) hτ
      have h2 : (t + 2) * τ_k = (t + 1) * τ_k + τ_k := by ring
      omega
    have hstep_le : merDynamicIndexTrace idx0 pos nextStreamIdx t (pos (t + 1)) ≤ s (t + 1) :=
      merDynamicIndexStep_le_self hmono_t.monotone
        (fun j ↦ le_of_lt ((hinv t).2.2 j)) (pos (t + 1))
    change s t + ((pos (t + 1)).val - (pos t).val) ≤
      merDynamicIndexTrace idx0 pos nextStreamIdx t (pos (t + 1)) at hdiff_le
    rw [hdiff_eq] at hdiff_le
    exact hdiff_le.trans hstep_le

end Algorithms

/-! ### Assumptions 1–5 and algorithm parameters -/

section AssumptionsAndParameters

section BasicAssumptions

variable {Ω Ξ E : Type*} [NormedAddCommGroup E]

/-- Bounded solution ball and bounded independent epoch initialization: `xStar ∈ X`,
`‖xStar‖ ≤ D / 2`, and `xInit ω ∈ X` with `‖xInit ω‖ ≤ D / 2` for every `ω`. -/
def HasBoundedDomainAndInit (X : Set E) (xStar : E) (xInit : Ω → E) (D : ℝ) : Prop :=
  xStar ∈ X ∧ ‖xStar‖ ≤ D / 2 ∧ (∀ ω, xInit ω ∈ X) ∧ (∀ ω, ‖xInit ω‖ ≤ D / 2)

theorem hasBoundedDomainAndInit_def (X : Set E) (xStar : E) (xInit : Ω → E) (D : ℝ) :
    HasBoundedDomainAndInit X xStar xInit D ↔
      xStar ∈ X ∧ ‖xStar‖ ≤ D / 2 ∧ (∀ ω, xInit ω ∈ X) ∧ (∀ ω, ‖xInit ω‖ ≤ D / 2) :=
  Iff.rfl

theorem hasBoundedDomainAndInit_iff {X : Set E} {xStar : E} {xInit : Ω → E} {D : ℝ} :
    HasBoundedDomainAndInit X xStar xInit D ↔
      xStar ∈ X ∧ ‖xStar‖ ≤ D / 2 ∧ (∀ ω, xInit ω ∈ X) ∧ (∀ ω, ‖xInit ω‖ ≤ D / 2) :=
  Iff.rfl

/-- Under `HasBoundedDomainAndInit X xStar xInit D`, the initial error norm satisfies
`‖xInit ω - xStar‖ ≤ D` for all `ω`. -/
theorem norm_sub_le_of_hasBoundedDomainAndInit {X : Set E} {xStar : E} {xInit : Ω → E} {D : ℝ}
    (h : HasBoundedDomainAndInit X xStar xInit D) (ω : Ω) :
    ‖xInit ω - xStar‖ ≤ D := by
  have htri : ‖xInit ω - xStar‖ ≤ ‖xInit ω‖ + ‖xStar‖ := norm_sub_le (xInit ω) xStar
  have h1 : ‖xInit ω‖ ≤ D / 2 := h.2.2.2 ω
  have h2 : ‖xStar‖ ≤ D / 2 := h.2.1
  linarith

/-- Under `HasBoundedDomainAndInit X xStar xInit D`, the squared initial error satisfies
`‖xInit ω - xStar‖ ^ 2 ≤ D ^ 2` for all `ω`. -/
theorem norm_sub_sq_le_of_hasBoundedDomainAndInit {X : Set E} {xStar : E} {xInit : Ω → E}
    {D : ℝ} (h : HasBoundedDomainAndInit X xStar xInit D) (ω : Ω) :
    ‖xInit ω - xStar‖ ^ 2 ≤ D ^ 2 := by
  have hle := norm_sub_le_of_hasBoundedDomainAndInit h ω
  have hnonneg : 0 ≤ D + ‖xInit ω - xStar‖ := by
    have h0 : 0 ≤ ‖xInit ω - xStar‖ := norm_nonneg _
    linarith
  exact sq_le_sq' (by linarith) hle

/-- Uniform Lipschitz continuity of the stochastic operator `Ftilde` in its state variable
across all sample realizations `ξ`. -/
def IsStochasticLipschitz1 (Ftilde : E → Ξ → E) (L1Tilde : ℝ) : Prop :=
  ∀ x₁ x₂ : E, ∀ ξ : Ξ, ‖Ftilde x₁ ξ - Ftilde x₂ ξ‖ ≤ L1Tilde * ‖x₁ - x₂‖

theorem isStochasticLipschitz1_def (Ftilde : E → Ξ → E) (L1Tilde : ℝ) :
    IsStochasticLipschitz1 Ftilde L1Tilde ↔
      ∀ x₁ x₂ : E, ∀ ξ : Ξ, ‖Ftilde x₁ ξ - Ftilde x₂ ξ‖ ≤ L1Tilde * ‖x₁ - x₂‖ :=
  Iff.rfl

@[simp, grind =]
theorem isStochasticLipschitz1_iff {Ftilde : E → Ξ → E} {L1Tilde : ℝ} :
    IsStochasticLipschitz1 Ftilde L1Tilde ↔
      ∀ x₁ x₂ : E, ∀ ξ : Ξ, ‖Ftilde x₁ ξ - Ftilde x₂ ξ‖ ≤ L1Tilde * ‖x₁ - x₂‖ :=
  Iff.rfl

end BasicAssumptions

section MixingAssumptions

variable {Ω Ξ E : Type*} [m₀ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- State-dependent conditional variance bound for the stochastic operator `Ftilde` along the
1-indexed process `ξ` with respect to filtration `ℱ`. -/
def HasStateDependentNoise (ℙ : Measure Ω) (ℱ : Filtration ℕ m₀) (X : Set E)
    (Ftilde : E → Ξ → E) (ξ : ℕ → Ω → Ξ) (xStar : E) (σ ζ : ℝ) : Prop :=
  ∀ x ∈ X, ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
    ∀ᵐ ω ∂ℙ,
      (ℙ[fun ω' ↦
        ‖Ftilde x (ξ t' ω') - (ℙ[fun ω'' ↦ Ftilde x (ξ t' ω'') | ℱ (t - 1)]) ω'‖ ^ 2 |
        ℱ (t - 1)]) ω ≤
      σ ^ 2 / 2 + (ζ ^ 2 / 2) * ‖x - xStar‖ ^ 2

theorem hasStateDependentNoise_def (ℙ : Measure Ω) (ℱ : Filtration ℕ m₀) (X : Set E)
    (Ftilde : E → Ξ → E) (ξ : ℕ → Ω → Ξ) (xStar : E) (σ ζ : ℝ) :
    HasStateDependentNoise ℙ ℱ X Ftilde ξ xStar σ ζ ↔
      ∀ x ∈ X, ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
        ∀ᵐ ω ∂ℙ,
          (ℙ[fun ω' ↦
            ‖Ftilde x (ξ t' ω') - (ℙ[fun ω'' ↦ Ftilde x (ξ t' ω'') | ℱ (t - 1)]) ω'‖ ^ 2 |
            ℱ (t - 1)]) ω ≤
          σ ^ 2 / 2 + (ζ ^ 2 / 2) * ‖x - xStar‖ ^ 2 :=
  Iff.rfl

theorem hasStateDependentNoise_iff {ℙ : Measure Ω} {ℱ : Filtration ℕ m₀} {X : Set E}
    {Ftilde : E → Ξ → E} {ξ : ℕ → Ω → Ξ} {xStar : E} {σ ζ : ℝ} :
    HasStateDependentNoise ℙ ℱ X Ftilde ξ xStar σ ζ ↔
      ∀ x ∈ X, ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
        ∀ᵐ ω ∂ℙ,
          (ℙ[fun ω' ↦
            ‖Ftilde x (ξ t' ω') - (ℙ[fun ω'' ↦ Ftilde x (ξ t' ω'') | ℱ (t - 1)]) ω'‖ ^ 2 |
            ℱ (t - 1)]) ω ≤
          σ ^ 2 / 2 + (ζ ^ 2 / 2) * ‖x - xStar‖ ^ 2 :=
  Iff.rfl

/-- Geometric decay of the conditional bias at the optimal point `xStar` with rate `ρ1` and
prefactor `CM`. -/
def HasOptimalBiasDecay (ℙ : Measure Ω) (ℱ : Filtration ℕ m₀)
    (F : E → E) (Ftilde : E → Ξ → E) (ξ : ℕ → Ω → Ξ) (xStar : E) (CM ρ1 : ℝ) : Prop :=
  ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
    ∀ᵐ ω ∂ℙ,
      ‖F xStar - (ℙ[fun ω' ↦ Ftilde xStar (ξ t' ω') | ℱ (t - 1)]) ω‖ ≤
        CM * ρ1 ^ (t' - t)

theorem hasOptimalBiasDecay_def (ℙ : Measure Ω) (ℱ : Filtration ℕ m₀)
    (F : E → E) (Ftilde : E → Ξ → E) (ξ : ℕ → Ω → Ξ) (xStar : E) (CM ρ1 : ℝ) :
    HasOptimalBiasDecay ℙ ℱ F Ftilde ξ xStar CM ρ1 ↔
      ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
        ∀ᵐ ω ∂ℙ,
          ‖F xStar - (ℙ[fun ω' ↦ Ftilde xStar (ξ t' ω') | ℱ (t - 1)]) ω‖ ≤
            CM * ρ1 ^ (t' - t) :=
  Iff.rfl

theorem hasOptimalBiasDecay_iff {ℙ : Measure Ω} {ℱ : Filtration ℕ m₀}
    {F : E → E} {Ftilde : E → Ξ → E} {ξ : ℕ → Ω → Ξ} {xStar : E} {CM ρ1 : ℝ} :
    HasOptimalBiasDecay ℙ ℱ F Ftilde ξ xStar CM ρ1 ↔
      ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
        ∀ᵐ ω ∂ℙ,
          ‖F xStar - (ℙ[fun ω' ↦ Ftilde xStar (ξ t' ω') | ℱ (t - 1)]) ω‖ ≤
            CM * ρ1 ^ (t' - t) :=
  Iff.rfl

/-- Geometric decay of the conditional bias difference between any `x, y ∈ X` with rate `ρ2` and
prefactor `CB`. -/
def HasDiffBiasDecay (ℙ : Measure Ω) (ℱ : Filtration ℕ m₀) (X : Set E)
    (F : E → E) (Ftilde : E → Ξ → E) (ξ : ℕ → Ω → Ξ) (CB ρ2 : ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
    ∀ᵐ ω ∂ℙ,
      ‖F x - (ℙ[fun ω' ↦ Ftilde x (ξ t' ω') | ℱ (t - 1)]) ω -
        F y + (ℙ[fun ω' ↦ Ftilde y (ξ t' ω') | ℱ (t - 1)]) ω‖ ≤
        CB * ρ2 ^ (t' - t) * ‖x - y‖

theorem hasDiffBiasDecay_def (ℙ : Measure Ω) (ℱ : Filtration ℕ m₀) (X : Set E)
    (F : E → E) (Ftilde : E → Ξ → E) (ξ : ℕ → Ω → Ξ) (CB ρ2 : ℝ) :
    HasDiffBiasDecay ℙ ℱ X F Ftilde ξ CB ρ2 ↔
      ∀ x ∈ X, ∀ y ∈ X, ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
        ∀ᵐ ω ∂ℙ,
          ‖F x - (ℙ[fun ω' ↦ Ftilde x (ξ t' ω') | ℱ (t - 1)]) ω -
            F y + (ℙ[fun ω' ↦ Ftilde y (ξ t' ω') | ℱ (t - 1)]) ω‖ ≤
            CB * ρ2 ^ (t' - t) * ‖x - y‖ :=
  Iff.rfl

theorem hasDiffBiasDecay_iff {ℙ : Measure Ω} {ℱ : Filtration ℕ m₀} {X : Set E}
    {F : E → E} {Ftilde : E → Ξ → E} {ξ : ℕ → Ω → Ξ} {CB ρ2 : ℝ} :
    HasDiffBiasDecay ℙ ℱ X F Ftilde ξ CB ρ2 ↔
      ∀ x ∈ X, ∀ y ∈ X, ∀ t t' : ℕ, 1 ≤ t → t ≤ t' →
        ∀ᵐ ω ∂ℙ,
          ‖F x - (ℙ[fun ω' ↦ Ftilde x (ξ t' ω') | ℱ (t - 1)]) ω -
            F y + (ℙ[fun ω' ↦ Ftilde y (ξ t' ω') | ℱ (t - 1)]) ω‖ ≤
            CB * ρ2 ^ (t' - t) * ‖x - y‖ :=
  Iff.rfl

/-- Combining the optimal-point and difference conditional bias decay bounds yields an almost-sure
geometric bound on `‖F x - E[Ftilde x (ξ t') | ℱ (t - 1)]‖` with common base `ρ = max ρ1 ρ2`. -/
theorem mixing_norm_le {ℙ : Measure Ω} {ℱ : Filtration ℕ m₀} {X : Set E}
    {F : E → E} {Ftilde : E → Ξ → E} {ξ : ℕ → Ω → Ξ} {xStar : E}
    {CM CB ρ1 ρ2 : ℝ} (hxStar : xStar ∈ X)
    (hopt : HasOptimalBiasDecay ℙ ℱ F Ftilde ξ xStar CM ρ1)
    (hdiff : HasDiffBiasDecay ℙ ℱ X F Ftilde ξ CB ρ2)
    (hCM : 0 ≤ CM) (hCB : 0 ≤ CB) (hρ1 : 0 ≤ ρ1) (hρ2 : 0 ≤ ρ2)
    {x : E} (hx : x ∈ X) {t t' : ℕ} (ht : 1 ≤ t) (htt' : t ≤ t') :
    ∀ᵐ ω ∂ℙ,
      ‖F x - (ℙ[fun ω' ↦ Ftilde x (ξ t' ω') | ℱ (t - 1)]) ω‖ ≤
        CM * (max ρ1 ρ2) ^ (t' - t) + CB * (max ρ1 ρ2) ^ (t' - t) * ‖x - xStar‖ := by
  filter_upwards [hopt t t' ht htt', hdiff x hx xStar hxStar t t' ht htt'] with ω hω1 hω2
  set ex := (ℙ[fun ω' ↦ Ftilde x (ξ t' ω') | ℱ (t - 1)]) ω
  set exs := (ℙ[fun ω' ↦ Ftilde xStar (ξ t' ω') | ℱ (t - 1)]) ω
  have htri : ‖F x - ex‖ ≤ ‖(F x - ex) - (F xStar - exs)‖ + ‖F xStar - exs‖ := by
    have hsplit : F x - ex = ((F x - ex) - (F xStar - exs)) + (F xStar - exs) := by abel
    nth_rw 1 [hsplit]
    exact norm_add_le _ _
  have hsub_eq : F x - ex - F xStar + exs = (F x - ex) - (F xStar - exs) := by abel
  rw [hsub_eq] at hω2
  have hpow1 : ρ1 ^ (t' - t) ≤ (max ρ1 ρ2) ^ (t' - t) :=
    pow_le_pow_left₀ hρ1 (le_max_left ρ1 ρ2) (t' - t)
  have hpow2 : ρ2 ^ (t' - t) ≤ (max ρ1 ρ2) ^ (t' - t) :=
    pow_le_pow_left₀ hρ2 (le_max_right ρ1 ρ2) (t' - t)
  have hterm1 : CM * ρ1 ^ (t' - t) ≤ CM * (max ρ1 ρ2) ^ (t' - t) :=
    mul_le_mul_of_nonneg_left hpow1 hCM
  have hterm2 : CB * ρ2 ^ (t' - t) * ‖x - xStar‖ ≤
      CB * (max ρ1 ρ2) ^ (t' - t) * ‖x - xStar‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 hCB) (norm_nonneg _)
  linarith

end MixingAssumptions

section Parameters

/-- Combined multiplicative mixing constant `C = CM / 40 + CB`. -/
noncomputable def combinedMixingConst (CM CB : ℝ) : ℝ :=
  CM / 40 + CB

@[simp, grind =]
theorem combinedMixingConst_def (CM CB : ℝ) :
    combinedMixingConst CM CB = CM / 40 + CB :=
  rfl

theorem combinedMixingConst_nonneg {CM CB : ℝ} (hCM : 0 ≤ CM) (hCB : 0 ≤ CB) :
    0 ≤ combinedMixingConst CM CB := by
  rw [combinedMixingConst_def]
  positivity

/-- Effective mixing time `τ_M = Real.log (18 * C / μ) / Real.log (1 / ρ)`. -/
noncomputable def effectiveMixingTime (C μ ρ : ℝ) : ℝ :=
  Real.log (18 * C / μ) / Real.log (1 / ρ)

theorem effectiveMixingTime_def (C μ ρ : ℝ) :
    effectiveMixingTime C μ ρ = Real.log (18 * C / μ) / Real.log (1 / ρ) :=
  rfl

/-- Nonnegativity of `effectiveMixingTime C μ ρ` when `μ ≤ 18 * C` and `0 < ρ < 1`. -/
theorem effectiveMixingTime_nonneg {C μ ρ : ℝ} (hμ : 0 < μ) (hC : μ ≤ 18 * C)
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) :
    0 ≤ effectiveMixingTime C μ ρ := by
  rw [effectiveMixingTime_def]
  have hnum : 0 ≤ Real.log (18 * C / μ) :=
    Real.log_nonneg ((one_le_div hμ).mpr hC)
  have hden : 0 < Real.log (1 / ρ) :=
    Real.log_pos ((one_lt_div hρ_pos).mpr hρ_lt)
  exact div_nonneg hnum hden.le

/-- Exponential decay identity `ρ ^ effectiveMixingTime C μ ρ = μ / (18 * C)`. -/
theorem rpow_effectiveMixingTime {C μ ρ : ℝ} (hC : 0 < C) (hμ : 0 < μ)
    (hρ_pos : 0 < ρ) (hρ_ne : ρ ≠ 1) :
    ρ ^ effectiveMixingTime C μ ρ = μ / (18 * C) := by
  rw [effectiveMixingTime_def]
  have hpos2 : 0 < μ / (18 * C) := by positivity
  have hlog_eq : Real.log (18 * C / μ) / Real.log (1 / ρ) =
      Real.log (μ / (18 * C)) / Real.log ρ := by
    have hinv1 : 18 * C / μ = (μ / (18 * C))⁻¹ := by
      field_simp
    have hinv2 : 1 / ρ = ρ⁻¹ := one_div ρ
    rw [hinv1, hinv2, Real.log_inv, Real.log_inv]
    ring
  rw [hlog_eq, Real.rpow_def_of_pos hρ_pos]
  have hlog_ne : Real.log ρ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hρ_pos hρ_ne
  have hmul : Real.log ρ * (Real.log (μ / (18 * C)) / Real.log ρ) =
      Real.log (μ / (18 * C)) :=
    mul_div_cancel₀ _ hlog_ne
  rw [hmul, Real.exp_log hpos2]

/-- Replay gap `τ_k = B / 2 ^ k` in epoch `k` for buffer size `B`. -/
def replayGap (B k : ℕ) : ℕ :=
  B / 2 ^ k

@[simp, grind =]
theorem replayGap_def (B k : ℕ) :
    replayGap B k = B / 2 ^ k :=
  rfl

/-- Number of updates `T_k = 2 ^ k` in epoch `k`. -/
def epochSteps (k : ℕ) : ℕ :=
  2 ^ k

@[simp, grind =]
theorem epochSteps_def (k : ℕ) :
    epochSteps k = 2 ^ k :=
  rfl

theorem epochSteps_pos (k : ℕ) : 0 < epochSteps k := by
  rw [epochSteps_def]
  positivity

theorem two_le_epochSteps {k : ℕ} (hk : 1 ≤ k) : 2 ≤ epochSteps k := by
  rw [epochSteps_def]
  calc
    2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk

theorem replayGap_pos {B k : ℕ} (hB : 2 ^ k ≤ B) : 1 ≤ replayGap B k :=
  Nat.div_pos hB (by positivity)

theorem epochSteps_mul_replayGap_eq {B k : ℕ} (hdvd : 2 ^ k ∣ B) :
    epochSteps k * replayGap B k = B :=
  Nat.mul_div_cancel' hdvd

/-- Ratio `α_k = τ_M / τ_k` of effective mixing time to replay gap. -/
noncomputable def alphaParam (τM τk : ℝ) : ℝ :=
  τM / τk

@[simp, grind =]
theorem alphaParam_def (τM τk : ℝ) :
    alphaParam τM τk = τM / τk :=
  rfl

theorem alphaParam_nonneg {τM τk : ℝ} (hM : 0 ≤ τM) (hk : 0 ≤ τk) :
    0 ≤ alphaParam τM τk :=
  div_nonneg hM hk

/-- Combined Lipschitz constant `Lbar = L + L1Tilde`. -/
def combinedLipschitz (L L1Tilde : ℝ) : ℝ :=
  L + L1Tilde

@[simp, grind =]
theorem combinedLipschitz_def (L L1Tilde : ℝ) :
    combinedLipschitz L L1Tilde = L + L1Tilde :=
  rfl

theorem combinedLipschitz_nonneg {L L1Tilde : ℝ} (hL : 0 ≤ L) (hL1 : 0 ≤ L1Tilde) :
    0 ≤ combinedLipschitz L L1Tilde :=
  add_nonneg hL hL1

/-- Deterministic error prefactor `M = max (2 + 4 * C / μ) (40 * CM / μ)`. -/
noncomputable def detPrefactor (C CM μ : ℝ) : ℝ :=
  max (2 + 4 * C / μ) (40 * CM / μ)

@[simp, grind =]
theorem detPrefactor_def (C CM μ : ℝ) :
    detPrefactor C CM μ = max (2 + 4 * C / μ) (40 * CM / μ) :=
  rfl

theorem detPrefactor_ge_left (C CM μ : ℝ) :
    2 + 4 * C / μ ≤ detPrefactor C CM μ :=
  le_max_left _ _

theorem detPrefactor_ge_right (C CM μ : ℝ) :
    40 * CM / μ ≤ detPrefactor C CM μ :=
  le_max_right _ _

theorem detPrefactor_pos {C CM μ : ℝ} (hC : 0 ≤ C) (hμ : 0 < μ) :
    0 < detPrefactor C CM μ := by
  have h1 : 0 < 2 + 4 * C / μ := by positivity
  exact lt_of_lt_of_le h1 (detPrefactor_ge_left C CM μ)

/-- Logarithmic exponent `p_k` appearing in the epoch step-size schedule. -/
noncomputable def logExponent (μ M D σ FstarNorm : ℝ) (k : ℕ) : ℝ :=
  1 + (Real.log (2 ^ k : ℝ))⁻¹ *
    Real.log (μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * FstarNorm ^ 2)))

theorem logExponent_def (μ M D σ FstarNorm : ℝ) (k : ℕ) :
    logExponent μ M D σ FstarNorm k =
      1 + (Real.log (2 ^ k : ℝ))⁻¹ *
        Real.log (μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * FstarNorm ^ 2))) :=
  rfl

/-- Power-decay identity `(2 ^ k : ℝ) ^ (-logExponent μ M D σ FstarNorm k)` for `1 ≤ k`. -/
theorem rpow_neg_logExponent {μ M D σ FstarNorm : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hpos : 0 < μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * FstarNorm ^ 2))) :
    (2 ^ k : ℝ) ^ (-logExponent μ M D σ FstarNorm k) =
      (2 ^ k : ℝ)⁻¹ * (3 * (6 * σ ^ 2 + 4 * FstarNorm ^ 2) / (μ ^ 2 * M * max 1 (D ^ 2))) := by
  set R : ℝ := μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * FstarNorm ^ 2))
  have hTk_ge : (2 : ℝ) ≤ (2 ^ k : ℝ) := by
    have hk2 : 2 ≤ 2 ^ k := two_le_epochSteps hk
    exact_mod_cast hk2
  have hTk_pos : (0 : ℝ) < (2 ^ k : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (2 ^ k : ℝ) := Real.log_pos (by linarith)
  have hlog_ne : Real.log (2 ^ k : ℝ) ≠ 0 := hlog_pos.ne'
  rw [logExponent_def, Real.rpow_def_of_pos hTk_pos]
  have hexp : Real.log (2 ^ k : ℝ) * -(1 + (Real.log (2 ^ k : ℝ))⁻¹ * Real.log R) =
      Real.log ((2 ^ k : ℝ)⁻¹) + Real.log R⁻¹ := by
    rw [Real.log_inv, Real.log_inv]
    field_simp
    ring
  rw [hexp, Real.exp_add, Real.exp_log (inv_pos.mpr hTk_pos), Real.exp_log (inv_pos.mpr hpos)]
  have hR_inv : R⁻¹ = 3 * (6 * σ ^ 2 + 4 * FstarNorm ^ 2) / (μ ^ 2 * M * max 1 (D ^ 2)) := by
    simp only [R, inv_div]
  rw [hR_inv]

/-- Monotonicity `p_{k₂} ≤ p_{k₁}` across epochs `1 ≤ k₁ ≤ k₂` when the logarithmic argument is at
least `1`. -/
theorem logExponent_antitone_on_ge_one {μ M D σ FstarNorm : ℝ} {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂)
    (hge : 1 ≤ μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * FstarNorm ^ 2))) :
    logExponent μ M D σ FstarNorm k₂ ≤ logExponent μ M D σ FstarNorm k₁ := by
  rw [logExponent_def, logExponent_def]
  have hlogR :
      0 ≤ Real.log (μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * FstarNorm ^ 2))) :=
    Real.log_nonneg hge
  have hk1_ge : (2 : ℝ) ≤ (2 ^ k₁ : ℝ) := by
    have hk2 : 2 ≤ 2 ^ k₁ := two_le_epochSteps hk₁
    exact_mod_cast hk2
  have hk12_le : (2 ^ k₁ : ℝ) ≤ (2 ^ k₂ : ℝ) := by
    have hpow : 2 ^ k₁ ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by omega) hk₁₂
    exact_mod_cast hpow
  have hlog1_pos : 0 < Real.log (2 ^ k₁ : ℝ) := Real.log_pos (by linarith)
  have hlog_le : Real.log (2 ^ k₁ : ℝ) ≤ Real.log (2 ^ k₂ : ℝ) :=
    Real.log_le_log (by linarith) hk12_le
  have hinv_le : (Real.log (2 ^ k₂ : ℝ))⁻¹ ≤ (Real.log (2 ^ k₁ : ℝ))⁻¹ :=
    (inv_le_inv₀ (hlog1_pos.trans_le hlog_le) hlog1_pos).mpr hlog_le
  nlinarith

/-- Epoch step-size schedule `η_k = min (3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2)))
(pk * Real.log Tk / (μ * Tk))`. -/
noncomputable def merStepSize (μ ζ Lbar pk Tk : ℝ) : ℝ :=
  min (3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2))) (pk * Real.log Tk / (μ * Tk))

@[simp, grind =]
theorem merStepSize_def (μ ζ Lbar pk Tk : ℝ) :
    merStepSize μ ζ Lbar pk Tk =
      min (3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2))) (pk * Real.log Tk / (μ * Tk)) :=
  rfl

theorem merStepSize_le_left (μ ζ Lbar pk Tk : ℝ) :
    merStepSize μ ζ Lbar pk Tk ≤ 3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2)) :=
  min_le_left _ _

theorem merStepSize_le_right (μ ζ Lbar pk Tk : ℝ) :
    merStepSize μ ζ Lbar pk Tk ≤ pk * Real.log Tk / (μ * Tk) :=
  min_le_right _ _

theorem merStepSize_nonneg {μ ζ Lbar pk Tk : ℝ} (hμ : 0 ≤ μ) (hpk : 0 ≤ pk)
    (hTk : 1 ≤ Tk) :
    0 ≤ merStepSize μ ζ Lbar pk Tk := by
  rw [merStepSize_def]
  refine le_min (by positivity) ?_
  have hlog : 0 ≤ Real.log Tk := Real.log_nonneg hTk
  positivity

end Parameters

end AssumptionsAndParameters

end Papers.arxiv_2601_01502
