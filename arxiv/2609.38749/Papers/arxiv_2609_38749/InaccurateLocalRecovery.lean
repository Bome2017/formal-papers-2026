module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, Jingchun Shao, "Worst-Case
   Completion of Tensors with Approximately Few ANOVA Terms", arXiv:2609.38749,
   https://arxiv.org/abs/2609.38749. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2609_38749.InaccurateRegularization
public import Papers.arxiv_2609_38749.OptimalRecoveryExact
public import Papers.arxiv_2609_38749.TwoProjectorSpectrum

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Local Recovery from Inaccurate Observations and Theorem 7

This module formalizes Section 4.1 (local recovery summary, `\eqref{EqMinEval=}`,
`\eqref{MinLWCE=fla}`, trajectory `δ` identities, and feasibility `δ ≤ ε + η`) and Section 4.2
(Theorem 7 `\label{ThmNov2}` repaired with non-orthogonality `¬ (V ⟂ ker Λ)` and
feasibility `δ ≤ ε + η`) from Simon Foucart and Jingchun Shao, *Worst-Case Completion of Tensors
with Approximately Few ANOVA Terms* (`arXiv:2609.38749`), entirely under standard Lean axioms. The
`y = 0` bridge lives in `Papers.«arxiv-2609.38749».LocalSdpAndZeroBridge`, the literal Theorem 7
counterexamples and witness live in `Papers.«arxiv-2609.38749».ThmNov2Counterexamples`, and the
Section 4.3 tensor completion wiring lives in `Papers.«arxiv-2609.38749».TensorCompletion`.

## Main declarations

- **Trajectory `(u₀, v₀)`, `δ` identities, and feasibility**:
  `Papers.«arxiv-2609.38749».inaccurateDelta`, `Papers.«arxiv-2609.38749».trajectoryU`,
  `Papers.«arxiv-2609.38749».trajectoryV`, `Papers.«arxiv-2609.38749».isLeast_inaccurateDelta_proj`,
  `Papers.«arxiv-2609.38749».isLeast_inaccurateDelta_sub`,
  `Papers.«arxiv-2609.38749».norm_proj_trajectory_div`,
  `Papers.«arxiv-2609.38749».norm_sub_trajectory_div`,
  `Papers.«arxiv-2609.38749».delta_eq_norm_proj_regMap_div`,
  `Papers.«arxiv-2609.38749».exists_inaccurate_feasible_iff_inaccurateDelta_le`,
  `Papers.«arxiv-2609.38749».targetValueSet_nonempty_iff_inaccurateDelta_le`.
- **Calculus and strict convexity of Foucart (2023) dual radius**:
  `Papers.«arxiv-2609.38749».hasDerivAt_twoProjMinEig`,
  `Papers.«arxiv-2609.38749».strictConcaveOn_twoProjMinEig`,
  `Papers.«arxiv-2609.38749».rDenom`, `Papers.«arxiv-2609.38749».rNum`,
  `Papers.«arxiv-2609.38749».sexticVal`, `Papers.«arxiv-2609.38749».foucartDualObj`,
  `Papers.«arxiv-2609.38749».foucartDualObj_eq_sum_squares`,
  `Papers.«arxiv-2609.38749».strictConvexOn_foucartDualObj`,
  `Papers.«arxiv-2609.38749».hasDerivAt_foucartDualObj`.
- **Theorem 7 (`\label{ThmNov2}`) and local/global optimality**:
  `Papers.«arxiv-2609.38749».existsUnique_sextic_and_eqMinEval`,
  `Papers.«arxiv-2609.38749».rDenom_ne_zero_of_ne_of_lt`,
  `Papers.«arxiv-2609.38749».twoProjMinEig_eq_rNum_div_rDenom`,
  `Papers.«arxiv-2609.38749».thmNov2_sextic`, `Papers.«arxiv-2609.38749».inaccurateLocalCenter`,
  `Papers.«arxiv-2609.38749».isOptimalRecovery_localCenter_id`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38749

open NumericalAnalysis.OptimalRecovery Set Topology
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Regularization Trajectory `(u₀, v₀)`, `δ` Identities, and Feasibility -/

section TrajectoryAndDelta

variable {F Y : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma nontrivial_of_ne_bot {V : Submodule ℝ F} (hV : V ≠ ⊥) : Nontrivial F := by
  obtain ⟨x, _, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  exact ⟨⟨x, 0, hx0⟩⟩

/-- Minimal distance `δ = inf {‖P_{V⊥} f‖ : Λ f = y}` (`\eqref{EqMinEval=}`). -/
def inaccurateDelta (V : Submodule ℝ F) [V.HasOrthogonalProjection] (Λ : F →L[ℝ] Y) (y : Y) : ℝ :=
  sInf {r : ℝ | ∃ f : F, Λ f = y ∧ r = ‖Vᗮ.starProjection f‖}

theorem inaccurateDelta_def (V : Submodule ℝ F) [V.HasOrthogonalProjection]
    (Λ : F →L[ℝ] Y) (y : Y) :
    inaccurateDelta V Λ y = sInf {r : ℝ | ∃ f : F, Λ f = y ∧ r = ‖Vᗮ.starProjection f‖} := by
  unfold inaccurateDelta; rfl

theorem inaccurateDelta_nonneg (V : Submodule ℝ F) [V.HasOrthogonalProjection]
    (Λ : F →L[ℝ] Y) (y : Y) : 0 ≤ inaccurateDelta V Λ y :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

lemma surjective_of_comp_adjoint_eq_id [CompleteSpace F] [CompleteSpace Y] (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y) : Function.Surjective Λ := fun y ↦
  ⟨Λ.adjoint y, by rw [← ContinuousLinearMap.comp_apply, hΛ, ContinuousLinearMap.id_apply]⟩

lemma ker_starProjection_orthogonal_inter_ker_eq_bot (V : Submodule ℝ F)
    [V.HasOrthogonalProjection] (Λ : F →L[ℝ] Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) :
    LinearMap.ker (Vᗮ.starProjection : F →L[ℝ] F).toLinearMap ⊓
        LinearMap.ker Λ.toLinearMap = ⊥ := by
  have hkerV : LinearMap.ker (Vᗮ.starProjection : F →L[ℝ] F).toLinearMap = V := by
    ext x
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  rw [hkerV, hVW]

private lemma mem_orthogonal_ker_of_mem_range_adjoint [CompleteSpace F] [CompleteSpace Y]
    (Λ : F →L[ℝ] Y) {u : F} (hu : u ∈ LinearMap.range Λ.adjoint.toLinearMap) :
    u ∈ (LinearMap.ker Λ.toLinearMap)ᗮ := by
  obtain ⟨z, rfl⟩ := hu; intro w hw
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_right,
    show Λ w = 0 from hw, inner_zero_left]

private lemma norm_apply_eq_starProjection_ker [CompleteSpace F] [CompleteSpace Y] (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y) (x : F) :
    ‖Λ x‖ = ‖(LinearMap.ker Λ.toLinearMap)ᗮ.starProjection x‖ := by
  have : CompleteSpace (LinearMap.ker Λ.toLinearMap) :=
    (isClosed_singleton.preimage Λ.continuous).completeSpace_coe
  rw [starProjection_ker_orthogonal_eq Λ hΛ, ContinuousLinearMap.comp_apply,
    norm_adjoint_eq_of_comp_adjoint_eq_id Λ hΛ]

private lemma norm_apply_le_of_comp_adjoint_eq_id [CompleteSpace F] [CompleteSpace Y]
    (Λ : F →L[ℝ] Y) (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y) (x : F) :
    ‖Λ x‖ ≤ ‖x‖ := by
  have : CompleteSpace (LinearMap.ker Λ.toLinearMap) :=
    (isClosed_singleton.preimage Λ.continuous).completeSpace_coe
  rw [norm_apply_eq_starProjection_ker Λ hΛ]
  exact Submodule.norm_starProjection_apply_le _ x

private lemma norm_apply_eq_of_mem_range_adjoint [CompleteSpace F] [CompleteSpace Y]
    (Λ : F →L[ℝ] Y) (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    {u : F} (hu : u ∈ LinearMap.range Λ.adjoint.toLinearMap) : ‖Λ u‖ = ‖u‖ := by
  have : CompleteSpace (LinearMap.ker Λ.toLinearMap) :=
    (isClosed_singleton.preimage Λ.continuous).completeSpace_coe
  rw [norm_apply_eq_starProjection_ker Λ hΛ,
    Submodule.starProjection_eq_self_iff.mpr (mem_orthogonal_ker_of_mem_range_adjoint Λ hu)]

section FiniteDimTrajectory

variable [FiniteDimensional ℝ F] [CompleteSpace Y]

/-- Canonical orthogonal component `u₀ = P_{V⊥}(chebMap P_{V⊥} Λ y) ∈ Vᗮ ⊓ range Λ*`. -/
def trajectoryU (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) : F :=
  Vᗮ.starProjection (chebMap Vᗮ.starProjection Λ (surjective_of_comp_adjoint_eq_id Λ hΛ)
    (ker_starProjection_orthogonal_inter_ker_eq_bot V Λ hVW) y)

/-- Canonical model component `v₀ = P_V(chebMap P_{V⊥} Λ y) ∈ V`. -/
def trajectoryV (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) : F :=
  V.starProjection (chebMap Vᗮ.starProjection Λ (surjective_of_comp_adjoint_eq_id Λ hΛ)
    (ker_starProjection_orthogonal_inter_ker_eq_bot V Λ hVW) y)

theorem trajectoryU_def (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) :
    trajectoryU V Λ hΛ hVW y =
      Vᗮ.starProjection (chebMap Vᗮ.starProjection Λ (surjective_of_comp_adjoint_eq_id Λ hΛ)
        (ker_starProjection_orthogonal_inter_ker_eq_bot V Λ hVW) y) := by
  unfold trajectoryU; rfl

theorem trajectoryV_def (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) :
    trajectoryV V Λ hΛ hVW y =
      V.starProjection (chebMap Vᗮ.starProjection Λ (surjective_of_comp_adjoint_eq_id Λ hΛ)
        (ker_starProjection_orthogonal_inter_ker_eq_bot V Λ hVW) y) := by
  unfold trajectoryV; rfl

theorem trajectoryU_mem_orthogonal (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) :
    trajectoryU V Λ hΛ hVW y ∈ Vᗮ := Submodule.starProjection_apply_mem Vᗮ _

theorem trajectoryV_mem (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) :
    trajectoryV V Λ hΛ hVW y ∈ V := Submodule.starProjection_apply_mem V _

theorem trajectoryU_add_trajectoryV (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) :
    trajectoryU V Λ hΛ hVW y + trajectoryV V Λ hΛ hVW y =
      chebMap Vᗮ.starProjection Λ (surjective_of_comp_adjoint_eq_id Λ hΛ)
        (ker_starProjection_orthogonal_inter_ker_eq_bot V Λ hVW) y := by
  rw [trajectoryU_def, trajectoryV_def, add_comm]
  exact Submodule.starProjection_add_starProjection_orthogonal _

theorem apply_trajectoryU_add_trajectoryV (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) :
    Λ (trajectoryU V Λ hΛ hVW y + trajectoryV V Λ hΛ hVW y) = y := by
  rw [trajectoryU_add_trajectoryV, apply_chebMap]

theorem trajectoryU_mem_range_adjoint (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) :
    trajectoryU V Λ hΛ hVW y ∈ LinearMap.range Λ.adjoint.toLinearMap := by
  obtain ⟨z, hz⟩ := adjoint_comp_chebMap_mem_range_adjoint Vᗮ.starProjection Λ
    (surjective_of_comp_adjoint_eq_id Λ hΛ)
    (ker_starProjection_orthogonal_inter_ker_eq_bot V Λ hVW) y
  let f₀ := chebMap Vᗮ.starProjection Λ (surjective_of_comp_adjoint_eq_id Λ hΛ)
    (ker_starProjection_orthogonal_inter_ker_eq_bot V Λ hVW) y
  have hidem : Vᗮ.starProjection (Vᗮ.starProjection f₀) = Vᗮ.starProjection f₀ :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem Vᗮ f₀)
  rw [ContinuousLinearMap.comp_apply, (isSelfAdjoint_starProjection Vᗮ).adjoint_eq] at hz
  exact ⟨z, by rw [ContinuousLinearMap.coe_coe, ← hz, hidem, trajectoryU_def]⟩

theorem trajectoryU_mem_ker_orthogonal (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) :
    trajectoryU V Λ hΛ hVW y ∈ (LinearMap.ker Λ.toLinearMap)ᗮ :=
  mem_orthogonal_ker_of_mem_range_adjoint Λ (trajectoryU_mem_range_adjoint V Λ hΛ hVW y)

theorem trajectoryU_eq_zero_iff (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) :
    trajectoryU V Λ hΛ hVW y = 0 ↔ y ∈ Λ '' (V : Set F) := by
  constructor
  · intro h0
    refine ⟨trajectoryV V Λ hΛ hVW y, trajectoryV_mem V Λ hΛ hVW y, ?_⟩
    simpa [h0] using apply_trajectoryU_add_trajectoryV V Λ hΛ hVW y
  · rintro ⟨v, hvV, rfl⟩
    have hle := (chebMap_isMinNormInterp Vᗮ.starProjection Λ
      (surjective_of_comp_adjoint_eq_id Λ hΛ)
      (ker_starProjection_orthogonal_inter_ker_eq_bot V Λ hVW) (Λ v)).norm_le rfl
    rw [Submodule.starProjection_orthogonal_apply_eq_zero hvV, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- `inaccurateDelta V Λ y` is attained by `‖trajectoryU V Λ hΛ hVW y‖` (L1533). -/
theorem isLeast_inaccurateDelta_proj (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) :
    IsLeast {r : ℝ | ∃ f : F, Λ f = y ∧ r = ‖Vᗮ.starProjection f‖}
      ‖trajectoryU V Λ hΛ hVW y‖ ∧
      inaccurateDelta V Λ y = ‖trajectoryU V Λ hΛ hVW y‖ := by
  have hmin := chebMap_isMinNormInterp Vᗮ.starProjection Λ
    (surjective_of_comp_adjoint_eq_id Λ hΛ)
    (ker_starProjection_orthogonal_inter_ker_eq_bot V Λ hVW) y
  have hleast : IsLeast {r : ℝ | ∃ f : F, Λ f = y ∧ r = ‖Vᗮ.starProjection f‖}
      ‖trajectoryU V Λ hΛ hVW y‖ :=
    ⟨⟨_, hmin.apply_eq, rfl⟩, fun _ ⟨_, hf, hr⟩ ↦ hr ▸ hmin.norm_le hf⟩
  exact ⟨hleast, hleast.csInf_eq⟩

theorem inaccurateDelta_eq_norm_trajectoryU (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) :
    inaccurateDelta V Λ y = ‖trajectoryU V Λ hΛ hVW y‖ :=
  (isLeast_inaccurateDelta_proj V Λ hΛ hVW y).2

/-- Second characterization of `δ` (L1533): `δ = min {‖Λ v - y‖ : v ∈ V}`, attained at `v₀`. -/
theorem isLeast_inaccurateDelta_sub (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) :
    IsLeast {r : ℝ | ∃ v ∈ (V : Set F), r = ‖Λ v - y‖} (inaccurateDelta V Λ y) ∧
      inaccurateDelta V Λ y = sInf {r : ℝ | ∃ v ∈ (V : Set F), r = ‖Λ v - y‖} := by
  let u₀ := trajectoryU V Λ hΛ hVW y; let v₀ := trajectoryV V Λ hΛ hVW y
  have hδ : inaccurateDelta V Λ y = ‖u₀‖ := inaccurateDelta_eq_norm_trajectoryU V Λ hΛ hVW y
  have hv₀_dist : ‖Λ v₀ - y‖ = ‖u₀‖ := by
    rw [show Λ v₀ - y = -Λ u₀ by
        rw [← apply_trajectoryU_add_trajectoryV V Λ hΛ hVW y, map_add]; abel, norm_neg]
    exact norm_apply_eq_of_mem_range_adjoint Λ hΛ (trajectoryU_mem_range_adjoint V Λ hΛ hVW y)
  have hleast : IsLeast {r : ℝ | ∃ v ∈ (V : Set F), r = ‖Λ v - y‖} ‖u₀‖ := by
    refine ⟨⟨v₀, trajectoryV_mem V Λ hΛ hVW y, hv₀_dist.symm⟩, ?_⟩
    rintro r ⟨v, hvV, rfl⟩
    let W := LinearMap.ker Λ.toLinearMap
    have : CompleteSpace W := (isClosed_singleton.preimage Λ.continuous).completeSpace_coe
    have hnorm : ‖Λ v - y‖ = ‖Wᗮ.starProjection (v - v₀) - u₀‖ := by
      rw [show Λ v - y = Λ ((v - v₀) - u₀) by
          rw [← apply_trajectoryU_add_trajectoryV V Λ hΛ hVW y]; simp only [map_sub, map_add]; abel,
        norm_apply_eq_starProjection_ker Λ hΛ, map_sub,
        Submodule.starProjection_eq_self_iff.mpr (trajectoryU_mem_ker_orthogonal V Λ hΛ hVW y)]
    have horth : ⟪Wᗮ.starProjection (v - v₀), u₀⟫_ℝ = 0 := by
      rw [real_inner_comm, ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (trajectoryU_mem_ker_orthogonal V Λ hΛ hVW y)]
      rw [real_inner_comm]
      exact (trajectoryU_mem_orthogonal V Λ hΛ hVW y) (v - v₀)
        (V.sub_mem hvV (trajectoryV_mem V Λ hΛ hVW y))
    have hsq : ‖u₀‖ ^ 2 ≤ ‖Λ v - y‖ ^ 2 := by
      rw [hnorm, norm_sub_sq_real, horth]; nlinarith [sq_nonneg ‖Wᗮ.starProjection (v - v₀)‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  rw [hδ]; exact ⟨hleast, hleast.csInf_eq.symm⟩

/-- Third characterization of `δ` (L1930): `‖P_{V⊥}(τ • u₀ + v₀)‖ / τ = δ`. -/
theorem norm_proj_trajectory_div (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) {τ : ℝ} (hτ : 0 < τ) :
    ‖Vᗮ.starProjection (τ • trajectoryU V Λ hΛ hVW y + trajectoryV V Λ hΛ hVW y)‖ / τ =
      inaccurateDelta V Λ y := by
  rw [map_add, map_smul,
    Submodule.starProjection_eq_self_iff.mpr (trajectoryU_mem_orthogonal V Λ hΛ hVW y),
    Submodule.starProjection_orthogonal_apply_eq_zero (trajectoryV_mem V Λ hΛ hVW y),
    add_zero, norm_smul, Real.norm_of_nonneg hτ.le, mul_div_cancel_left₀ _ hτ.ne',
    inaccurateDelta_eq_norm_trajectoryU]

/-- Fourth characterization of `δ` (L1930): `‖Λ(τ • u₀ + v₀) - y‖ / (1 - τ) = δ`. -/
theorem norm_sub_trajectory_div (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (y : Y) {τ : ℝ} (hτ : τ < 1) :
    ‖Λ (τ • trajectoryU V Λ hΛ hVW y + trajectoryV V Λ hΛ hVW y) - y‖ / (1 - τ) =
      inaccurateDelta V Λ y := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ
  rw [show Λ (τ • trajectoryU V Λ hΛ hVW y + trajectoryV V Λ hΛ hVW y) - y =
      (-(1 - τ)) • Λ (trajectoryU V Λ hΛ hVW y) by
      have hy := apply_trajectoryU_add_trajectoryV V Λ hΛ hVW y
      calc Λ (τ • trajectoryU V Λ hΛ hVW y + trajectoryV V Λ hΛ hVW y) - y
          = Λ (τ • trajectoryU V Λ hΛ hVW y + trajectoryV V Λ hΛ hVW y) -
              Λ (trajectoryU V Λ hΛ hVW y + trajectoryV V Λ hΛ hVW y) :=
            congrArg (Λ (τ • trajectoryU V Λ hΛ hVW y + trajectoryV V Λ hΛ hVW y) - ·) hy.symm
        _ = (-(1 - τ)) • Λ (trajectoryU V Λ hΛ hVW y) := by
            rw [map_add, map_add, map_smul, add_sub_add_right_eq_sub, neg_sub, sub_smul,
              one_smul],
    norm_smul, norm_neg, Real.norm_of_nonneg h1τ.le,
    norm_apply_eq_of_mem_range_adjoint Λ hΛ (trajectoryU_mem_range_adjoint V Λ hΛ hVW y),
    mul_div_cancel_left₀ _ h1τ.ne', inaccurateDelta_eq_norm_trajectoryU]

/-- Regularizer `regMap` evaluation of `δ` (L1929–1930). -/
theorem delta_eq_norm_proj_regMap_div (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖Vᗮ.starProjection f‖ ‖Λ f‖)
    {ε η σ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (y : Y) :
    let T := ε⁻¹ • Vᗮ.starProjection
    let U := η⁻¹ • ContinuousLinearMap.id ℝ Y
    let fσ := regMap T U Λ (coercive_smul_of_coercive _ _ Λ hε hη hcoerc) hσ y
    inaccurateDelta V Λ y = ‖Vᗮ.starProjection fσ‖ / tauOfSigma ε η σ ∧
      inaccurateDelta V Λ y = ‖Λ fσ - y‖ / (1 - tauOfSigma ε η σ) := by
  intro T U fσ
  have hτ := tauOfSigma_mem_Ioo hε hη hσ
  have hfσ : fσ = tauOfSigma ε η σ • trajectoryU V Λ hΛ hVW y + trajectoryV V Λ hΛ hVW y := by
    dsimp [fσ, T, U]
    rw [regMap_smul_eq_tauOfSigma Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ hε hη hσ hcoerc]
    exact (eq_regMap_of_isRegMinimizer Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ hcoerc hτ
      (isRegMinimizer_trajectory V Λ hΛ (trajectoryU_mem_orthogonal V Λ hΛ hVW y)
        (trajectoryU_mem_range_adjoint V Λ hΛ hVW y) (trajectoryV_mem V Λ hΛ hVW y)
        (apply_trajectoryU_add_trajectoryV V Λ hΛ hVW y) ⟨hτ.1.le, hτ.2.le⟩)).symm
  rw [hfσ, norm_proj_trajectory_div V Λ hΛ hVW y hτ.1, norm_sub_trajectory_div V Λ hΛ hVW y hτ.2]
  exact ⟨rfl, rfl⟩

/-- Feasibility characterization for the inaccurate local fiber (L1835):
`{f : ‖P_{V⊥} f‖ ≤ ε ∧ ‖y - Λ f‖ ≤ η}` is nonempty if and only if `δ ≤ ε + η`. -/
theorem exists_inaccurate_feasible_iff_inaccurateDelta_le (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (y : Y) :
    (∃ f : F, ‖(ε⁻¹ • Vᗮ.starProjection) f‖ ≤ 1 ∧
        ‖(η⁻¹ • ContinuousLinearMap.id ℝ Y) (y - Λ f)‖ ≤ 1) ↔
      inaccurateDelta V Λ y ≤ ε + η := by
  have hnorm_iff : ∀ f : F,
      (‖(ε⁻¹ • Vᗮ.starProjection) f‖ ≤ 1 ∧
        ‖(η⁻¹ • ContinuousLinearMap.id ℝ Y) (y - Λ f)‖ ≤ 1) ↔
      (‖Vᗮ.starProjection f‖ ≤ ε ∧ ‖y - Λ f‖ ≤ η) := fun f ↦ by
    simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hε).le, Real.norm_of_nonneg (inv_pos.mpr hη).le,
      inv_mul_le_one₀ hε, inv_mul_le_one₀ hη]
  simp_rw [hnorm_iff]
  constructor
  · rintro ⟨f, hfV, hfΛ⟩
    have hδ_le := (isLeast_inaccurateDelta_sub V Λ hΛ hVW y).1.2
      ⟨V.starProjection f, Submodule.starProjection_apply_mem V f, rfl⟩
    have hdecomp : Λ (V.starProjection f) - y = (Λ f - y) - Λ (Vᗮ.starProjection f) := by
      calc Λ (V.starProjection f) - y
          = Λ (V.starProjection f + Vᗮ.starProjection f - Vᗮ.starProjection f) - y := by
              rw [add_sub_cancel_right]
        _ = (Λ f - y) - Λ (Vᗮ.starProjection f) := by
              rw [Submodule.starProjection_add_starProjection_orthogonal, map_sub]; abel
    calc inaccurateDelta V Λ y ≤ ‖Λ (V.starProjection f) - y‖ := hδ_le
      _ ≤ ‖Λ f - y‖ + ‖Λ (Vᗮ.starProjection f)‖ := by rw [hdecomp]; exact norm_sub_le _ _
      _ ≤ ‖y - Λ f‖ + ‖Vᗮ.starProjection f‖ := by
          rw [norm_sub_rev (Λ f) y]
          exact add_le_add le_rfl (norm_apply_le_of_comp_adjoint_eq_id Λ hΛ (Vᗮ.starProjection f))
      _ ≤ ε + η := by linarith
  · intro hδ
    let τ : ℝ := ε / (ε + η); have hεη : 0 < ε + η := by linarith
    have hτ0 : 0 < τ := div_pos hε hεη
    have hτ1 : τ < 1 := (div_lt_one hεη).mpr (by linarith)
    refine ⟨τ • trajectoryU V Λ hΛ hVW y + trajectoryV V Λ hΛ hVW y, ?_, ?_⟩
    · have h1 := norm_proj_trajectory_div V Λ hΛ hVW y hτ0
      rw [div_eq_iff hτ0.ne', mul_comm] at h1
      calc ‖Vᗮ.starProjection _‖ = τ * inaccurateDelta V Λ y := h1
        _ ≤ τ * (ε + η) := mul_le_mul_of_nonneg_left hδ hτ0.le
        _ = ε := by dsimp [τ]; field_simp [hεη.ne']
    · have h2 := norm_sub_trajectory_div V Λ hΛ hVW y hτ1
      rw [div_eq_iff (sub_pos.mpr hτ1).ne', mul_comm, norm_sub_rev] at h2
      have h1τ : 1 - τ = η / (ε + η) := by dsimp [τ]; field_simp [hεη.ne']; ring
      calc ‖y - Λ _‖ = (1 - τ) * inaccurateDelta V Λ y := h2
        _ ≤ (1 - τ) * (ε + η) := mul_le_mul_of_nonneg_left hδ (sub_pos.mpr hτ1).le
        _ = η := by rw [h1τ]; field_simp [hεη.ne']

theorem targetValueSet_nonempty_iff_inaccurateDelta_le {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (Γ : F →L[ℝ] G)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (y : Y) :
    (targetValueSet (compoundTargetMap Y Γ) (compoundInfoMap Λ)
        (compoundModelSet (ε⁻¹ • Vᗮ.starProjection) (η⁻¹ • ContinuousLinearMap.id ℝ Y))
        y).Nonempty ↔
      inaccurateDelta V Λ y ≤ ε + η := by
  rw [targetValueSet_compound_eq, ← exists_inaccurate_feasible_iff_inaccurateDelta_le V Λ hΛ hVW
    hε hη y]
  exact ⟨fun ⟨_, f, hf, he, _⟩ ↦ ⟨f, hf, he⟩, fun ⟨f, hf, he⟩ ↦ ⟨Γ f, f, hf, he, rfl⟩⟩

end FiniteDimTrajectory

end TrajectoryAndDelta

/-! ### 2. Calculus, Strict Concavity of `twoProjMinEig`, and Dual Objective Convexity -/

section DualCalculusAndConvexity

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Denominator `rDenom ε η δ τ = (1 - τ) ε² - τ η² + (1 - τ) τ (1 - 2τ) δ²` (`\eqref{EqMinEval=}`).
-/
def rDenom (ε η δ τ : ℝ) : ℝ :=
  (1 - τ) * ε ^ 2 - τ * η ^ 2 + (1 - τ) * τ * (1 - 2 * τ) * δ ^ 2

theorem rDenom_def (ε η δ τ : ℝ) :
    rDenom ε η δ τ = (1 - τ) * ε ^ 2 - τ * η ^ 2 + (1 - τ) * τ * (1 - 2 * τ) * δ ^ 2 := by
  unfold rDenom; rfl

/-- Numerator `rNum ε η τ = (1 - τ)² ε² - τ² η²` (`\eqref{EqMinEval=}`). -/
def rNum (ε η τ : ℝ) : ℝ := (1 - τ) ^ 2 * ε ^ 2 - τ ^ 2 * η ^ 2

theorem rNum_def (ε η τ : ℝ) : rNum ε η τ = (1 - τ) ^ 2 * ε ^ 2 - τ ^ 2 * η ^ 2 := by
  unfold rNum; rfl

/-- Sextic polynomial `\eqref{Sextic}` from Theorem 7 (`\label{ThmNov2}`). -/
def sexticVal (c ε η δ τ : ℝ) : ℝ :=
  c * rDenom ε η δ τ ^ 2 - (ε ^ 2 - η ^ 2 + (1 - 2 * τ) * δ ^ 2) * rNum ε η τ

theorem sexticVal_def (c ε η δ τ : ℝ) :
    sexticVal c ε η δ τ =
      c * rDenom ε η δ τ ^ 2 - (ε ^ 2 - η ^ 2 + (1 - 2 * τ) * δ ^ 2) * rNum ε η τ := by
  unfold sexticVal; rfl

/-- Foucart (2023) dual local worst-case error squared objective (`\eqref{MinLWCE=fla}`):
`((1 - τ) ε² + τ η² - (1 - τ) τ δ²) / twoProjMinEig V W τ`. -/
def foucartDualObj [CompleteSpace F] (V W : Submodule ℝ F) (ε η δ τ : ℝ) : ℝ :=
  ((1 - τ) * ε ^ 2 + τ * η ^ 2 - (1 - τ) * τ * δ ^ 2) / twoProjMinEig V W τ

theorem foucartDualObj_def [CompleteSpace F] (V W : Submodule ℝ F) (ε η δ τ : ℝ) :
    foucartDualObj V W ε η δ τ =
      ((1 - τ) * ε ^ 2 + τ * η ^ 2 - (1 - τ) * τ * δ ^ 2) / twoProjMinEig V W τ := by
  unfold foucartDualObj; rfl

private lemma rDenom_symm (ε η δ τ : ℝ) : rDenom η ε δ (1 - τ) = -rDenom ε η δ τ := by
  rw [rDenom_def, rDenom_def]; ring

private lemma rNum_symm (ε η τ : ℝ) : rNum η ε (1 - τ) = -rNum ε η τ := by
  rw [rNum_def, rNum_def]; ring

private lemma sexticVal_symm (c ε η δ τ : ℝ) : sexticVal c η ε δ (1 - τ) = sexticVal c ε η δ τ := by
  rw [sexticVal_def, sexticVal_def, rDenom_symm, rNum_symm]; ring

private lemma twoProjOp_swap [CompleteSpace F] (V W : Submodule ℝ F) (τ : ℝ) :
    twoProjOp W V (1 - τ) = twoProjOp V W τ := by
  ext x; simp only [twoProjOp_apply]; rw [sub_sub_cancel, add_comm]

lemma twoProjMinEig_swap [CompleteSpace F] (V W : Submodule ℝ F) (τ : ℝ) :
    twoProjMinEig W V (1 - τ) = twoProjMinEig V W τ := by
  simp_rw [twoProjMinEig_def, twoProjOp_swap]

lemma twoProjConst_swap [FiniteDimensional ℝ F] (V W : Submodule ℝ F) :
    twoProjConst W V = twoProjConst V W := by
  have hsum : twoProjSumMinEig W V = twoProjSumMinEig V W := by
    simp_rw [twoProjSumMinEig_def, add_comm Wᗮ.starProjection Vᗮ.starProjection]
  rw [twoProjConst_def, twoProjConst_def, hsum]

private lemma sextic_factor_identity {c ε η δ τ e : ℝ} (he_sq : e * (1 - e) = c * τ * (1 - τ)) :
    (e * rDenom ε η δ τ - rNum ε η τ) * ((1 - e) * rDenom ε η δ τ - rNum ε η τ) =
      τ * (1 - τ) * sexticVal c ε η δ τ := by
  have hsub : rDenom ε η δ τ - rNum ε η τ =
      τ * (1 - τ) * (ε ^ 2 - η ^ 2 + (1 - 2 * τ) * δ ^ 2) := by
    rw [rDenom_def, rNum_def]; ring
  calc (e * rDenom ε η δ τ - rNum ε η τ) * ((1 - e) * rDenom ε η δ τ - rNum ε η τ)
      = e * (1 - e) * rDenom ε η δ τ ^ 2 - (rDenom ε η δ τ - rNum ε η τ) * rNum ε η τ := by ring
    _ = c * τ * (1 - τ) * rDenom ε η δ τ ^ 2 -
          τ * (1 - τ) * (ε ^ 2 - η ^ 2 + (1 - 2 * τ) * δ ^ 2) * rNum ε η τ := by rw [he_sq, hsub]
    _ = τ * (1 - τ) * sexticVal c ε η δ τ := by rw [sexticVal_def]; ring

private lemma two_rNum_sub_rDenom (ε η δ τ : ℝ) :
    rDenom ε η δ τ - 2 * rNum ε η τ =
      (2 * τ - 1) * ((1 - τ) * ε ^ 2 + τ * η ^ 2 - (1 - τ) * τ * δ ^ 2) := by
  rw [rDenom_def, rNum_def]; ring

private lemma rDenom_decomp_add (ε η δ τ : ℝ) :
    rDenom ε η δ τ =
      ((1 - τ) * ε - τ * η) * (2 * (ε + η) * τ * (1 - τ) + (1 - τ) * ε + τ * η) +
        (1 - τ) * τ * (2 * τ - 1) * ((ε + η) ^ 2 - δ ^ 2) := by
  rw [rDenom_def]; ring

private lemma rDenom_nonneg_of_gt {ε η δ τ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε + η) (hτ_lo : 1 / 2 ≤ τ) (hτ_hi : τ ≤ ε / (ε + η)) :
    0 ≤ rDenom ε η δ τ := by
  have hεη : 0 < ε + η := by linarith
  have hτ1 : 0 ≤ 1 - τ := by have : ε / (ε + η) < 1 := (div_lt_one hεη).mpr (by linarith); linarith
  have hlin : 0 ≤ (1 - τ) * ε - τ * η := by
    have : τ * (ε + η) ≤ ε := (le_div_iff₀ hεη).mp hτ_hi; linarith
  have hδ2 : 0 ≤ (ε + η) ^ 2 - δ ^ 2 := by nlinarith
  have h2τ : 0 ≤ 2 * τ - 1 := by linarith
  rw [rDenom_decomp_add]; positivity

private lemma rDenom_pos_of_gt {ε η δ τ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hgt : η < ε)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε + η) (hτ_lo : 1 / 2 ≤ τ) (hτ_hi : τ ≤ ε / (ε + η))
    (hcase : τ < ε / (ε + η) ∨ δ < ε + η) : 0 < rDenom ε η δ τ := by
  have hεη : 0 < ε + η := by linarith
  have hτ0 : 0 < τ := by linarith
  have hτ1 : 0 < 1 - τ := by have : ε / (ε + η) < 1 := (div_lt_one hεη).mpr (by linarith); linarith
  have hlin_nn : 0 ≤ (1 - τ) * ε - τ * η := by
    have : τ * (ε + η) ≤ ε := (le_div_iff₀ hεη).mp hτ_hi; linarith
  have hlin2 : 0 < 2 * (ε + η) * τ * (1 - τ) + (1 - τ) * ε + τ * η := by positivity
  have hδ2_nn : 0 ≤ (ε + η) ^ 2 - δ ^ 2 := by nlinarith
  have h2τ : 0 ≤ 2 * τ - 1 := by linarith
  rw [rDenom_decomp_add]
  rcases hcase with hτ_lt | hδ_lt
  · have : 0 < (1 - τ) * ε - τ * η := by
      have : τ * (ε + η) < ε := (lt_div_iff₀ hεη).mp hτ_lt; linarith
    exact add_pos_of_pos_of_nonneg (mul_pos this hlin2) (by positivity)
  · have hδ2_pos : 0 < (ε + η) ^ 2 - δ ^ 2 := by nlinarith
    rcases eq_or_lt_of_le hτ_lo with rfl | hτ_half
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith)) (by positivity)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hlin_nn hlin2.le)
        (mul_pos (mul_pos (mul_pos hτ1 hτ0) (by linarith)) hδ2_pos)

private lemma rDenom_neg_of_lt {ε η δ τ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hlt : ε < η)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε + η) (hτ_lo : ε / (ε + η) ≤ τ) (hτ_hi : τ ≤ 1 / 2)
    (hcase : ε / (ε + η) < τ ∨ δ < ε + η) : rDenom ε η δ τ < 0 := by
  have hεη : 0 < ε + η := by linarith
  have h1 : 1 - τ ≤ η / (η + ε) := by
    have : ε ≤ τ * (ε + η) := (div_le_iff₀ hεη).mp hτ_lo
    rw [le_div_iff₀ (by linarith)]; linarith
  have hcase' : 1 - τ < η / (η + ε) ∨ δ < η + ε := hcase.imp
    (fun h ↦ by
      have : ε < τ * (ε + η) := (div_lt_iff₀ hεη).mp h
      rw [lt_div_iff₀ (by linarith)]; linarith)
    (fun h ↦ by linarith)
  have hpos := rDenom_pos_of_gt hη hε hlt hδ0 (by linarith) (by linarith) h1 hcase'
  rw [rDenom_symm] at hpos; linarith

section SpectralCalculus

variable [FiniteDimensional ℝ F]

/-- **Differential equation for `e(τ)`** (L1539–1540, L1787–1790): on `τ ∈ (0, 1)` with
`V ⊓ W = ⊥`, `V ≠ ⊥`, `W ≠ ⊥`, and `c = twoProjConst V W < 1`,
`e'(τ) = ((1 - 2 τ) / (τ (1 - τ))) * (e(τ) (1 - e(τ)) / (1 - 2 e(τ)))`. -/
theorem hasDerivAt_twoProjMinEig {V W : Submodule ℝ F} (hVW : V ⊓ W = ⊥) (hV : V ≠ ⊥)
    (hW : W ≠ ⊥) (hc : twoProjConst V W < 1) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    let e := twoProjMinEig V W τ
    HasDerivAt (twoProjMinEig V W)
      (((1 - 2 * τ) / (τ * (1 - τ))) * (e * (1 - e) / (1 - 2 * e))) τ := by
  intro e; let c := twoProjConst V W
  let φ : ℝ → ℝ := fun t ↦ 1 - 4 * c * t * (1 - t)
  have hφ_pos : 0 < φ τ := by
    have hc0 := (twoProjConst_pos hVW hV).le
    have h1c : 0 < 1 - c := sub_pos.mpr hc
    dsimp [φ]; rw [show 1 - 4 * c * τ * (1 - τ) = (1 - c) + c * (1 - 2 * τ) ^ 2 by ring]
    linarith [mul_nonneg hc0 (sq_nonneg (1 - 2 * τ))]
  have hφ_deriv : HasDerivAt φ (-4 * c * (1 - 2 * τ)) τ := by
    have hd : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * τ) τ := by
      have hd' := (hasDerivAt_id τ).mul ((hasDerivAt_const τ 1).sub (hasDerivAt_id τ))
      exact hd'.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
    have hraw : HasDerivAt (fun t : ℝ ↦ 1 - (4 * c) * (t * (1 - t))) (-4 * c * (1 - 2 * τ)) τ :=
      ((hasDerivAt_const τ 1).sub ((hasDerivAt_const τ (4 * c)).mul hd)).congr_deriv (by ring)
    exact hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by dsimp [φ]; ring)
  have hsqrt_deriv : HasDerivAt (fun t ↦ (1 - Real.sqrt (φ t)) / 2)
      (c * (1 - 2 * τ) / Real.sqrt (φ τ)) τ := by
    have hs := ((hasDerivAt_const τ 1).sub (hφ_deriv.sqrt hφ_pos.ne')).div_const 2
    exact hs.congr_deriv (by field_simp [Real.sqrt_ne_zero'.mpr hφ_pos]; ring)
  have hev : twoProjMinEig V W =ᶠ[𝓝 τ] fun t ↦ (1 - Real.sqrt (φ t)) / 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hτ] with t ht
    exact twoProjMinEig_eq_closed_form hVW hV hW ⟨ht.1.le, ht.2.le⟩
  have he_eq := twoProjMinEig_eq_closed_form hVW hV hW ⟨hτ.1.le, hτ.2.le⟩
  have hsq_eq : Real.sqrt (φ τ) = 1 - 2 * e := by linarith [he_eq]
  have h12e_ne : 1 - 2 * e ≠ 0 := by
    linarith [twoProjMinEig_lt_half_of_const_lt_one hVW hV hW hc ⟨hτ.1.le, hτ.2.le⟩]
  have he_sq : e * (1 - e) = c * τ * (1 - τ) :=
    twoProjMinEig_mul_one_sub hVW hV hW ⟨hτ.1.le, hτ.2.le⟩
  refine (hsqrt_deriv.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hsq_eq]; field_simp [h12e_ne, hτ.1.ne', sub_ne_zero.mpr hτ.2.ne']
  rw [mul_assoc _ e (1 - e), he_sq]; ring

private lemma strictConvexOn_sqrt_add_mul_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictConvexOn ℝ Set.univ (fun u : ℝ ↦ Real.sqrt (a + b * u ^ 2)) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ hne s t hs ht hst ↦ ?_⟩
  let R₁ := Real.sqrt (a + b * u₁ ^ 2); let R₂ := Real.sqrt (a + b * u₂ ^ 2)
  let R := Real.sqrt (a + b * (s * u₁ + t * u₂) ^ 2)
  have hR₁_sq : R₁ ^ 2 = a + b * u₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hR₂_sq : R₂ ^ 2 = a + b * u₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hR_sq : R ^ 2 = a + b * (s * u₁ + t * u₂) ^ 2 := Real.sq_sqrt (by positivity)
  have hcross_sq : (a + b * u₁ * u₂) ^ 2 < (R₁ * R₂) ^ 2 := by
    rw [mul_pow, hR₁_sq, hR₂_sq]
    have hpos : 0 < a * b * (u₁ - u₂) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith [show (a + b * u₁ ^ 2) * (a + b * u₂ ^ 2) - (a + b * u₁ * u₂) ^ 2 =
      a * b * (u₁ - u₂) ^ 2 by ring]
  have hcross : a + b * u₁ * u₂ < R₁ * R₂ := by
    rcases le_or_gt (a + b * u₁ * u₂) 0 with hle | hgt
    · exact hle.trans_lt (mul_pos (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_pos.mpr (by positivity)))
    · exact (sq_lt_sq₀ hgt.le (by positivity)).mp hcross_sq
  have hsq_lt : R ^ 2 < (s * R₁ + t * R₂) ^ 2 := by
    have hs_sq : s ^ 2 + t ^ 2 - 1 = -2 * s * t := by nlinarith [hst]
    have hid : (s * R₁ + t * R₂) ^ 2 - R ^ 2 =
        a * (s ^ 2 + t ^ 2 - 1) + 2 * s * t * (R₁ * R₂) +
          b * (s ^ 2 * u₁ ^ 2 + t ^ 2 * u₂ ^ 2 - (s * u₁ + t * u₂) ^ 2) := by
      rw [add_sq, mul_pow, mul_pow, hR₁_sq, hR₂_sq, hR_sq]; ring
    rw [hs_sq] at hid
    have hid2 : (s * R₁ + t * R₂) ^ 2 - R ^ 2 = 2 * s * t * (R₁ * R₂ - (a + b * u₁ * u₂)) := by
      linarith [show s ^ 2 * u₁ ^ 2 + t ^ 2 * u₂ ^ 2 - (s * u₁ + t * u₂) ^ 2 =
          -2 * s * t * (u₁ * u₂) by ring]
    linarith [mul_pos (by positivity : 0 < 2 * s * t) (sub_pos.mpr hcross)]
  simpa [R, R₁, R₂, smul_eq_mul] using
    (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq_lt

/-- **Strict concavity of `twoProjMinEig V W` on `[0, 1]`** when `V ⊓ W = ⊥`, `V ≠ ⊥`,
`W ≠ ⊥`, and `twoProjConst V W < 1`. -/
theorem strictConcaveOn_twoProjMinEig {V W : Submodule ℝ F} (hVW : V ⊓ W = ⊥) (hV : V ≠ ⊥)
    (hW : W ≠ ⊥) (hc : twoProjConst V W < 1) :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (twoProjMinEig V W) := by
  let c := twoProjConst V W
  have hψ := strictConvexOn_sqrt_add_mul_sq (sub_pos.mpr hc) (twoProjConst_pos hVW hV)
  refine ⟨convex_Icc 0 1, fun τ₁ hτ₁ τ₂ hτ₂ hne s t hs ht hst ↦ ?_⟩
  have hτ_mem : s • τ₁ + t • τ₂ ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc 0 1) hτ₁ hτ₂ hs.le ht.le hst
  rw [twoProjMinEig_eq_closed_form hVW hV hW hτ₁, twoProjMinEig_eq_closed_form hVW hV hW hτ₂,
    twoProjMinEig_eq_closed_form hVW hV hW hτ_mem]
  have h12 : ∀ x : ℝ, 1 - 4 * c * x * (1 - x) = (1 - c) + c * (1 - 2 * x) ^ 2 := fun x ↦ by ring
  rw [h12 τ₁, h12 τ₂, h12 (s • τ₁ + t • τ₂), show 1 - 2 * (s • τ₁ + t • τ₂) =
      s • (1 - 2 * τ₁) + t • (1 - 2 * τ₂) by simp only [smul_eq_mul]; linear_combination -hst]
  have hlt := hψ.2 (Set.mem_univ (1 - 2 * τ₁)) (Set.mem_univ (1 - 2 * τ₂))
    (fun heq ↦ hne (by linarith)) hs ht hst
  simp only [smul_eq_mul] at hlt ⊢; linarith

/-- **Sum-of-squares dual decomposition** tying `\eqref{MinLWCE=fla}` to positive perspective terms
when `V ⊓ W = ⊥`, `V ≠ ⊥`, `W ≠ ⊥`, and `τ ∈ (0, 1)`. -/
theorem foucartDualObj_eq_sum_squares {V W : Submodule ℝ F} (hVW : V ⊓ W = ⊥) (hV : V ≠ ⊥)
    (hW : W ≠ ⊥) (ε η δ : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    foucartDualObj V W ε η δ τ =
      ((1 - τ) * ε - τ * η) ^ 2 / twoProjMinEig V W τ +
        ((ε + η) ^ 2 - δ ^ 2) * (1 - twoProjMinEig V W τ) / twoProjConst V W := by
  have := nontrivial_of_ne_bot hV
  set e := twoProjMinEig V W τ; set c := twoProjConst V W
  have he_pos : 0 < e := twoProjMinEig_pos hVW hτ
  have hc_pos : 0 < c := twoProjConst_pos hVW hV
  have hfrac : (1 - e) / c = (1 - τ) * τ / e := by
    field_simp [he_pos.ne', hc_pos.ne']
    linarith [twoProjMinEig_mul_one_sub hVW hV hW ⟨hτ.1.le, hτ.2.le⟩]
  rw [foucartDualObj_def]
  change ((1 - τ) * ε ^ 2 + τ * η ^ 2 - (1 - τ) * τ * δ ^ 2) / e =
    ((1 - τ) * ε - τ * η) ^ 2 / e + ((ε + η) ^ 2 - δ ^ 2) * (1 - e) / c
  rw [show ((ε + η) ^ 2 - δ ^ 2) * (1 - e) / c =
      ((ε + η) ^ 2 - δ ^ 2) * ((1 - e) / c) by ring, hfrac]
  field_simp [he_pos.ne']; ring

private lemma strictConvexOn_sq_div_concave {e : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (he_pos : ∀ τ ∈ S, 0 < e τ) (he_conc : StrictConcaveOn ℝ S e) {a b : ℝ} (hab : a ≠ 0) :
    StrictConvexOn ℝ S (fun τ ↦ (a * τ + b) ^ 2 / e τ) := by
  refine ⟨hS, fun τ₁ hτ₁ τ₂ hτ₂ hne s t hs ht hst ↦ ?_⟩
  have he₁ := he_pos τ₁ hτ₁; have he₂ := he_pos τ₂ hτ₂
  have he_lt : s * e τ₁ + t * e τ₂ < e (s • τ₁ + t • τ₂) := by
    simpa [smul_eq_mul] using he_conc.2 hτ₁ hτ₂ hne hs ht hst
  have he_comb_pos : 0 < s * e τ₁ + t * e τ₂ := add_pos (mul_pos hs he₁) (mul_pos ht he₂)
  let x₁ := a * τ₁ + b; let x₂ := a * τ₂ + b; let x := a * (s • τ₁ + t • τ₂) + b
  have hx_eq : x = s * x₁ + t * x₂ := by
    dsimp only [x, x₁, x₂]; simp only [smul_eq_mul]; linear_combination -b * hst
  have hpersp : x ^ 2 / (s * e τ₁ + t * e τ₂) ≤ s * (x₁ ^ 2 / e τ₁) + t * (x₂ ^ 2 / e τ₂) := by
    rw [← sub_nonneg, hx_eq]
    have hid : s * (x₁ ^ 2 / e τ₁) + t * (x₂ ^ 2 / e τ₂) -
          (s * x₁ + t * x₂) ^ 2 / (s * e τ₁ + t * e τ₂) =
        (s * t * (x₁ * e τ₂ - x₂ * e τ₁) ^ 2) /
          (e τ₁ * e τ₂ * (s * e τ₁ + t * e τ₂)) := by
      field_simp [he₁.ne', he₂.ne', he_comb_pos.ne']; ring
    rw [hid]; positivity
  have hlt_persp : x ^ 2 / e (s • τ₁ + t • τ₂) < s * (x₁ ^ 2 / e τ₁) + t * (x₂ ^ 2 / e τ₂) := by
    by_cases hx0 : x = 0
    · have hne12 : x₁ ≠ x₂ := fun h ↦ hne (mul_left_cancel₀ hab (by linarith [h]))
      have hx₁_ne : x₁ ≠ 0 := fun h1 ↦ by
        rw [hx0, h1, mul_zero, zero_add] at hx_eq
        exact hne12 (h1.trans ((mul_eq_zero.mp hx_eq.symm).resolve_left ht.ne').symm)
      have hpos : 0 < s * (x₁ ^ 2 / e τ₁) + t * (x₂ ^ 2 / e τ₂) :=
        add_pos_of_pos_of_nonneg (mul_pos hs (div_pos (sq_pos_of_ne_zero hx₁_ne) he₁))
          (by positivity)
      simpa [hx0] using hpos
    · exact (div_lt_div_of_pos_left (sq_pos_of_ne_zero hx0) he_comb_pos he_lt).trans_le hpersp
  simpa [x, x₁, x₂, smul_eq_mul] using hlt_persp

/-- **Strict convexity of `foucartDualObj` on `(0, 1)`** whenever `0 < ε`, `0 < η`, `δ ≤ ε + η`,
`0 ≤ δ`, `V ⊓ W = ⊥`, `V ≠ ⊥`, `W ≠ ⊥`, and `twoProjConst V W < 1`. -/
theorem strictConvexOn_foucartDualObj {V W : Submodule ℝ F} (hVW : V ⊓ W = ⊥) (hV : V ≠ ⊥)
    (hW : W ≠ ⊥) (hc : twoProjConst V W < 1) {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε + η) :
    StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (foucartDualObj V W ε η δ) := by
  have := nontrivial_of_ne_bot hV
  have hconc : StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (twoProjMinEig V W) :=
    ⟨convex_Ioo 0 1, fun _ hx _ hy hne _ _ ha hb hab ↦
      (strictConcaveOn_twoProjMinEig hVW hV hW hc).2
        (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hne ha hb hab⟩
  have hpersp := strictConvexOn_sq_div_concave (convex_Ioo 0 1)
    (fun _ hτ ↦ twoProjMinEig_pos hVW hτ) hconc (a := -(ε + η)) (b := ε) (by linarith)
  have hcoeff_nn : 0 ≤ ((ε + η) ^ 2 - δ ^ 2) / twoProjConst V W :=
    div_nonneg (by nlinarith) (twoProjConst_pos hVW hV).le
  refine ⟨convex_Ioo 0 1, fun τ₁ hτ₁ τ₂ hτ₂ hne s t hs ht hst ↦ ?_⟩
  have hτ := (convex_Ioo (0 : ℝ) 1) hτ₁ hτ₂ hs.le ht.le hst
  rw [foucartDualObj_eq_sum_squares hVW hV hW ε η δ hτ₁,
    foucartDualObj_eq_sum_squares hVW hV hW ε η δ hτ₂,
    foucartDualObj_eq_sum_squares hVW hV hW ε η δ hτ]
  have h1 := hpersp.2 hτ₁ hτ₂ hne hs ht hst
  have h2 := hconc.concaveOn.2 hτ₁ hτ₂ hs.le ht.le hst
  have hlin : ∀ τ, (-(ε + η) * τ + ε) ^ 2 = ((1 - τ) * ε - τ * η) ^ 2 := fun τ ↦ by ring
  simp only [smul_eq_mul] at h1 h2 ⊢; rw [hlin τ₁, hlin τ₂, hlin (s * τ₁ + t * τ₂)] at h1
  have hconv : ((ε + η) ^ 2 - δ ^ 2) * (1 - twoProjMinEig V W (s * τ₁ + t * τ₂)) /
        twoProjConst V W ≤
      s * (((ε + η) ^ 2 - δ ^ 2) * (1 - twoProjMinEig V W τ₁) / twoProjConst V W) +
        t * (((ε + η) ^ 2 - δ ^ 2) * (1 - twoProjMinEig V W τ₂) / twoProjConst V W) := by
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      1 - twoProjMinEig V W (s * τ₁ + t * τ₂) ≤
        s * (1 - twoProjMinEig V W τ₁) + t * (1 - twoProjMinEig V W τ₂)) hcoeff_nn
    calc ((ε + η) ^ 2 - δ ^ 2) * (1 - twoProjMinEig V W (s * τ₁ + t * τ₂)) /
            twoProjConst V W
        = ((ε + η) ^ 2 - δ ^ 2) / twoProjConst V W *
            (1 - twoProjMinEig V W (s * τ₁ + t * τ₂)) := by ring
      _ ≤ ((ε + η) ^ 2 - δ ^ 2) / twoProjConst V W *
            (s * (1 - twoProjMinEig V W τ₁) + t * (1 - twoProjMinEig V W τ₂)) := hmul
      _ = s * (((ε + η) ^ 2 - δ ^ 2) * (1 - twoProjMinEig V W τ₁) / twoProjConst V W) +
            t * (((ε + η) ^ 2 - δ ^ 2) * (1 - twoProjMinEig V W τ₂) / twoProjConst V W) := by
          ring
  linarith

/-- **Derivative of `foucartDualObj`** on `τ ∈ (0, 1)`:
`(e(τ) * rDenom ε η δ τ - rNum ε η τ) / (τ (1 - τ) e(τ) (1 - 2 e(τ)))`. -/
theorem hasDerivAt_foucartDualObj {V W : Submodule ℝ F} (hVW : V ⊓ W = ⊥) (hV : V ≠ ⊥)
    (hW : W ≠ ⊥) (hc : twoProjConst V W < 1) (ε η δ : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    let e := twoProjMinEig V W τ
    HasDerivAt (foucartDualObj V W ε η δ)
      ((e * rDenom ε η δ τ - rNum ε η τ) / (τ * (1 - τ) * e * (1 - 2 * e))) τ := by
  intro e; have := nontrivial_of_ne_bot hV
  have he_pos := twoProjMinEig_pos hVW hτ
  have h12e_ne : 1 - 2 * e ≠ 0 := by
    linarith [twoProjMinEig_lt_half_of_const_lt_one hVW hV hW hc ⟨hτ.1.le, hτ.2.le⟩]
  let g : ℝ → ℝ := fun t ↦ (1 - t) * ε ^ 2 + t * η ^ 2 - (1 - t) * t * δ ^ 2
  have hg_deriv : HasDerivAt g (-ε ^ 2 + η ^ 2 - (1 - 2 * τ) * δ ^ 2) τ := by
    have h1 := ((hasDerivAt_const τ 1).sub (hasDerivAt_id τ)).mul_const (ε ^ 2)
    have h2 := (hasDerivAt_id τ).mul_const (η ^ 2)
    have h3 := ((hasDerivAt_const τ 1).sub (hasDerivAt_id τ)).mul (hasDerivAt_id τ)
    refine ((h1.add h2).sub (h3.mul_const (δ ^ 2))).congr_deriv
      (by simp only [Pi.sub_apply, id_eq]; ring)
  refine (HasDerivAt.fun_div hg_deriv (hasDerivAt_twoProjMinEig hVW hV hW hc hτ)
    he_pos.ne').congr_deriv ?_
  dsimp [g]
  have he_eq : twoProjMinEig V W τ = e := rfl
  simp only [he_eq]
  have h1τ_ne : 1 - τ ≠ 0 := sub_ne_zero.mpr hτ.2.ne'
  have hden_ne : τ * (1 - τ) * (1 - 2 * e) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hτ.1.ne' h1τ_ne) h12e_ne
  have hnum : (-ε ^ 2 + η ^ 2 - (1 - 2 * τ) * δ ^ 2) * e -
        ((1 - τ) * ε ^ 2 + τ * η ^ 2 - (1 - τ) * τ * δ ^ 2) *
          (((1 - 2 * τ) / (τ * (1 - τ))) * (e * (1 - e) / (1 - 2 * e))) =
      e * (e * rDenom ε η δ τ - rNum ε η τ) / (τ * (1 - τ) * (1 - 2 * e)) := by
    rw [eq_div_iff hden_ne, sub_mul, mul_assoc _ (((1 - 2 * τ) / _) * _),
      div_mul_div_comm, div_mul_cancel₀ _ hden_ne, rDenom_def, rNum_def]
    ring
  rw [hnum, div_div, div_eq_div_iff (mul_ne_zero hden_ne (pow_ne_zero 2 he_pos.ne'))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hτ.1.ne' h1τ_ne) he_pos.ne') h12e_ne)]
  ring

end SpectralCalculus

end DualCalculusAndConvexity

/-! ### 3. Theorem 7 (`\label{ThmNov2}`) and Local/Global Optimality -/

section TheoremNov2

variable {F Y : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma critical_point_unique_and_isMin {f : ℝ → ℝ} {τ₁ τ₂ : ℝ}
    (hf : StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) f)
    (hτ₁ : τ₁ ∈ Set.Ioo (0 : ℝ) 1) (hf₁ : HasDerivAt f 0 τ₁) :
    (τ₂ ∈ Set.Ioo (0 : ℝ) 1 → HasDerivAt f 0 τ₂ → τ₂ = τ₁) ∧
      (∀ τ ∈ Set.Ioo (0 : ℝ) 1, τ ≠ τ₁ → f τ₁ < f τ) := by
  refine ⟨fun hτ₂ hf₂ ↦ ?_, fun τ hτ hne ↦ ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hf.lt_slope_of_hasDerivAt hτ₂ hτ₁ hlt hf₂,
        hf.slope_lt_of_hasDerivAt hτ₂ hτ₁ hlt hf₁]
    · linarith [hf.lt_slope_of_hasDerivAt hτ₁ hτ₂ hgt hf₁,
        hf.slope_lt_of_hasDerivAt hτ₁ hτ₂ hgt hf₂]
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hslope := hf.slope_lt_of_hasDerivAt hτ hτ₁ hlt hf₁
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt), zero_mul] at hslope; linarith
    · have hslope := hf.lt_slope_of_hasDerivAt hτ₁ hτ hgt hf₁
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt), zero_mul] at hslope; linarith

/-- The unordered interval `uIcc (1 / 2) (ε / (ε + η))` is contained in `(0, 1)`. -/
lemma uIcc_subset_Ioo {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    Set.uIcc (1 / 2 : ℝ) (ε / (ε + η)) ⊆ Set.Ioo (0 : ℝ) 1 := by
  have hεη : 0 < ε + η := by linarith
  have h1 : 0 < ε / (ε + η) := div_pos hε hεη
  have h2 : ε / (ε + η) < 1 := (div_lt_one hεη).mpr (by linarith)
  intro t ht
  rcases Set.mem_uIcc.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Any root of `sexticVal` in `uIcc (1/2) (ε/(ε+η))` satisfies `e(τ) * rDenom = rNum`
(L1826–1860, covering `ε = η` and `δ = ε + η` without division by zero). -/
theorem eqMinEval_of_sexticVal_eq_zero {V W : Submodule ℝ F} (hVW : V ⊓ W = ⊥) (hV : V ≠ ⊥)
    (hW : W ≠ ⊥) (hc : twoProjConst V W < 1) {ε η δ τ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε + η) (hτ : τ ∈ Set.uIcc (1 / 2 : ℝ) (ε / (ε + η)))
    (hsex : sexticVal (twoProjConst V W) ε η δ τ = 0) :
    twoProjMinEig V W τ * rDenom ε η δ τ = rNum ε η τ := by
  have hτ_oo := uIcc_subset_Ioo hε hη hτ
  have hfac := sextic_factor_identity (c := twoProjConst V W) (ε := ε) (η := η) (δ := δ)
    (twoProjMinEig_mul_one_sub hVW hV hW ⟨hτ_oo.1.le, hτ_oo.2.le⟩)
  rw [hsex, mul_zero, mul_eq_zero] at hfac
  rcases hfac with heq | heq2
  · exact sub_eq_zero.mp heq
  · have h1m := sub_eq_zero.mp heq2
    have he_lt := twoProjMinEig_lt_half_of_const_lt_one hVW hV hW hc ⟨hτ_oo.1.le, hτ_oo.2.le⟩
    have h12e : 0 < 1 - 2 * twoProjMinEig V W τ := by linarith
    have hquad_nn : 0 ≤ (1 - τ) * ε ^ 2 + τ * η ^ 2 - (1 - τ) * τ * δ ^ 2 := by
      have hid : (1 - τ) * ε ^ 2 + τ * η ^ 2 - (1 - τ) * τ * δ ^ 2 =
          ((1 - τ) * ε - τ * η) ^ 2 + (1 - τ) * τ * ((ε + η) ^ 2 - δ ^ 2) := by ring
      rw [hid]; have : 0 ≤ (ε + η) ^ 2 - δ ^ 2 := by nlinarith
      have : 0 ≤ (1 - τ) * τ := mul_nonneg (sub_nonneg.mpr hτ_oo.2.le) hτ_oo.1.le
      positivity
    rcases lt_trichotomy ε η with hlt | rfl | hgt
    · rw [Set.uIcc_of_ge (by rw [div_le_div_iff₀ (by linarith) two_pos]; linarith)] at hτ
      have hr_le : rDenom ε η δ τ - 2 * rNum ε η τ ≤ 0 := by
        rw [two_rNum_sub_rDenom]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hτ.2]) hquad_nn
      have hden_ge : 0 ≤ rDenom ε η δ τ :=
        by nlinarith [show rDenom ε η δ τ - 2 * rNum ε η τ = -(1 - 2 * twoProjMinEig V W τ) *
          rDenom ε η δ τ by linear_combination 2 * h1m]
      have hden_le : rDenom ε η δ τ ≤ 0 := by
        have h1 : 1 - τ ≤ η / (η + ε) := by
          have : ε ≤ τ * (ε + η) := (div_le_iff₀ (by linarith)).mp hτ.1
          rw [le_div_iff₀ (by linarith)]; linarith
        have hnn := rDenom_nonneg_of_gt hη hε hδ0 (by linarith) (by linarith [hτ.2]) h1
        rw [rDenom_symm] at hnn; linarith
      have hr0 : rDenom ε η δ τ = 0 := le_antisymm hden_le hden_ge
      rw [hr0, mul_zero] at h1m ⊢; exact h1m
    · rw [show ε / (ε + ε) = 1 / 2 by field_simp [hε.ne']; ring, Set.uIcc_self] at hτ
      rcases Set.mem_singleton_iff.mp hτ with rfl; rw [rDenom_def, rNum_def]; ring
    · rw [Set.uIcc_of_le (by rw [div_le_div_iff₀ two_pos (by linarith)]; linarith)] at hτ
      have hr_ge : 0 ≤ rDenom ε η δ τ - 2 * rNum ε η τ := by
        rw [two_rNum_sub_rDenom]; exact mul_nonneg (by linarith [hτ.1]) hquad_nn
      have hden_le : rDenom ε η δ τ ≤ 0 :=
        by nlinarith [show rDenom ε η δ τ - 2 * rNum ε η τ = -(1 - 2 * twoProjMinEig V W τ) *
          rDenom ε η δ τ by linear_combination 2 * h1m]
      have hden_ge : 0 ≤ rDenom ε η δ τ := rDenom_nonneg_of_gt hε hη hδ0 hδ hτ.1 hτ.2
      have hr0 : rDenom ε η δ τ = 0 := le_antisymm hden_le hden_ge
      rw [hr0, mul_zero] at h1m ⊢; exact h1m

private lemma exists_eqMinEval_of_gt {V W : Submodule ℝ F} (hVW : V ⊓ W = ⊥) (hV : V ≠ ⊥)
    (hW : W ≠ ⊥) (hc : twoProjConst V W < 1) {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hgt : η < ε) (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε + η) :
    ∃ τ ∈ Set.Icc (1 / 2 : ℝ) (ε / (ε + η)),
      twoProjMinEig V W τ * rDenom ε η δ τ = rNum ε η τ := by
  have := nontrivial_of_ne_bot hV
  have hεη : 0 < ε + η := by linarith
  have hle : (1 / 2 : ℝ) ≤ ε / (ε + η) := by rw [div_le_div_iff₀ two_pos hεη]; linarith
  have hfrac_lt : ε / (ε + η) < 1 := (div_lt_one hεη).mpr (by linarith)
  let ψ : ℝ → ℝ := fun τ ↦ twoProjMinEig V W τ * rDenom ε η δ τ - rNum ε η τ
  have he_cont : ContinuousOn (twoProjMinEig V W) (Set.Icc (1 / 2) (ε / (ε + η))) := by
    refine ContinuousOn.congr (f := fun t ↦
        (1 - Real.sqrt (1 - 4 * twoProjConst V W * t * (1 - t))) / 2) ?_ fun t ht ↦ ?_
    · exact ((continuous_const.sub ((continuous_const.sub
        (by fun_prop : Continuous fun t : ℝ ↦ 4 * twoProjConst V W * t * (1 - t))).sqrt)).div_const
        2).continuousOn
    · exact twoProjMinEig_eq_closed_form hVW hV hW (τ := t)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hrD : Continuous (fun t ↦ rDenom ε η δ t) := by simp_rw [rDenom_def]; fun_prop
  have hrN : Continuous (fun t ↦ rNum ε η t) := by simp_rw [rNum_def]; fun_prop
  have hψ_cont : ContinuousOn ψ (Set.Icc (1 / 2) (ε / (ε + η))) :=
    (he_cont.mul hrD.continuousOn).sub hrN.continuousOn
  have hψ_half : ψ (1 / 2) ≤ 0 := by
    have he_lt := twoProjMinEig_lt_half_of_const_lt_one hVW hV hW hc (τ := 1 / 2)
      ⟨by norm_num, by norm_num⟩
    have hid : ψ (1 / 2) = -((1 - 2 * twoProjMinEig V W (1 / 2)) / 4) * (ε ^ 2 - η ^ 2) := by
      dsimp [ψ]; rw [rDenom_def, rNum_def]; ring
    rw [hid]; have : 0 ≤ ε ^ 2 - η ^ 2 := by nlinarith
    nlinarith
  have hψ_end : 0 ≤ ψ (ε / (ε + η)) := by
    have hrn : rNum ε η (ε / (ε + η)) = 0 := by rw [rNum_def]; field_simp [hεη.ne']; ring
    have hrd : 0 ≤ rDenom ε η δ (ε / (ε + η)) :=
      rDenom_nonneg_of_gt hε hη hδ0 hδ hle le_rfl
    have he0 : 0 ≤ twoProjMinEig V W (ε / (ε + η)) :=
      (twoProjMinEig_pos hVW ⟨by linarith, hfrac_lt⟩).le
    dsimp [ψ]; rw [hrn, sub_zero]; exact mul_nonneg he0 hrd
  obtain ⟨τ, hτ_mem, hψ0⟩ := intermediate_value_Icc hle hψ_cont ⟨hψ_half, hψ_end⟩
  exact ⟨τ, hτ_mem, sub_eq_zero.mp hψ0⟩

/-- **Existence and uniqueness of `τ♯` in Theorem 7 (`\label{ThmNov2}`, `\eqref{EqMinEval=}`)
**: covers all cases (`ε > η`, `ε < η`, `ε = η`, and `δ = ε + η`), establishing both `sexticVal = 0`
and the cleared identity `e(τ♯) * rDenom = rNum`. -/
theorem existsUnique_sextic_and_eqMinEval {V W : Submodule ℝ F} (hVW : V ⊓ W = ⊥) (hV : V ≠ ⊥)
    (hW : W ≠ ⊥) (hc : twoProjConst V W < 1) {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε + η) :
    ∃ τs : ℝ,
      (∀ τ : ℝ, τ ∈ Set.uIcc (1 / 2 : ℝ) (ε / (ε + η)) ∧
        sexticVal (twoProjConst V W) ε η δ τ = 0 ↔ τ = τs) ∧
      twoProjMinEig V W τs * rDenom ε η δ τs = rNum ε η τs := by
  have := nontrivial_of_ne_bot hV
  have hconv := strictConvexOn_foucartDualObj hVW hV hW hc hε hη hδ0 hδ
  have hcrit : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      twoProjMinEig V W τ * rDenom ε η δ τ = rNum ε η τ →
      HasDerivAt (foucartDualObj V W ε η δ) 0 τ := fun τ hτ heq ↦ by
    have hd := hasDerivAt_foucartDualObj hVW hV hW hc ε η δ hτ
    dsimp only at hd; rwa [sub_eq_zero.mpr heq, zero_div] at hd
  have hsex_of : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      twoProjMinEig V W τ * rDenom ε η δ τ = rNum ε η τ →
      sexticVal (twoProjConst V W) ε η δ τ = 0 := fun τ hτ heq ↦ by
    have hfac := sextic_factor_identity (c := twoProjConst V W) (ε := ε) (η := η) (δ := δ)
      (twoProjMinEig_mul_one_sub hVW hV hW ⟨hτ.1.le, hτ.2.le⟩)
    rw [sub_eq_zero.mpr heq, zero_mul] at hfac
    exact (mul_eq_zero.mp hfac.symm).resolve_left (mul_ne_zero hτ.1.ne' (sub_ne_zero.mpr hτ.2.ne'))
  have huniq : ∀ {τ₁ : ℝ}, τ₁ ∈ Set.uIcc (1 / 2 : ℝ) (ε / (ε + η)) →
      twoProjMinEig V W τ₁ * rDenom ε η δ τ₁ = rNum ε η τ₁ →
      ∃ τs : ℝ,
        (∀ τ : ℝ, τ ∈ Set.uIcc (1 / 2 : ℝ) (ε / (ε + η)) ∧
          sexticVal (twoProjConst V W) ε η δ τ = 0 ↔ τ = τs) ∧
        twoProjMinEig V W τs * rDenom ε η δ τs = rNum ε η τs := fun {τ₁} hτ₁ heq₁ ↦ by
    have hτ₁_oo := uIcc_subset_Ioo hε hη hτ₁
    refine ⟨τ₁, fun τ₂ ↦ ⟨fun ⟨hτ₂, hsex₂⟩ ↦ ?_, ?_⟩, heq₁⟩
    · have hτ₂_oo := uIcc_subset_Ioo hε hη hτ₂
      have heq₂ := eqMinEval_of_sexticVal_eq_zero hVW hV hW hc hε hη hδ0 hδ hτ₂ hsex₂
      exact (critical_point_unique_and_isMin hconv hτ₁_oo (hcrit τ₁ hτ₁_oo heq₁)).1 hτ₂_oo
        (hcrit τ₂ hτ₂_oo heq₂)
    · intro h; rw [h]
      exact ⟨hτ₁, hsex_of τ₁ hτ₁_oo heq₁⟩
  rcases lt_trichotomy ε η with hlt | rfl | hgt
  · have hVW' : W ⊓ V = ⊥ := by rw [inf_comm]; exact hVW
    have hc' : twoProjConst W V < 1 := by rw [twoProjConst_swap]; exact hc
    obtain ⟨τ', hτ', heq'⟩ := exists_eqMinEval_of_gt hVW' hW hV hc' hη hε hlt hδ0 (by linarith)
    have hmem : 1 - τ' ∈ Set.uIcc (1 / 2 : ℝ) (ε / (ε + η)) := by
      rw [Set.uIcc_of_ge (by rw [div_le_div_iff₀ (by linarith) two_pos]; linarith)]
      refine ⟨?_, by linarith [hτ'.1]⟩
      have : τ' * (η + ε) ≤ η := (le_div_iff₀ (by linarith)).mp hτ'.2
      rw [div_le_iff₀ (by linarith)]; linarith
    have heq : twoProjMinEig V W (1 - τ') * rDenom ε η δ (1 - τ') = rNum ε η (1 - τ') := by
      have h1 : twoProjMinEig W V τ' = twoProjMinEig V W (1 - τ') := by
        simpa [sub_sub_cancel] using twoProjMinEig_swap V W (1 - τ')
      have h2 : rDenom η ε δ τ' = -rDenom ε η δ (1 - τ') := by
        simpa [sub_sub_cancel] using rDenom_symm ε η δ (1 - τ')
      have h3 : rNum η ε τ' = -rNum ε η (1 - τ') := by
        simpa [sub_sub_cancel] using rNum_symm ε η (1 - τ')
      rw [h1, h2, h3] at heq'; linarith
    exact huniq hmem heq
  · have hhalf : (1 / 2 : ℝ) ∈ Set.uIcc (1 / 2 : ℝ) (ε / (ε + ε)) := Set.left_mem_uIcc
    exact huniq hhalf (by rw [rDenom_def, rNum_def]; ring)
  · obtain ⟨τ, hτ, heq⟩ := exists_eqMinEval_of_gt hVW hV hW hc hε hη hgt hδ0 hδ
    have hmem : τ ∈ Set.uIcc (1 / 2 : ℝ) (ε / (ε + η)) := by
      rwa [Set.uIcc_of_le (by rw [div_le_div_iff₀ two_pos (by linarith)]; linarith)]
    exact huniq hmem heq

theorem rDenom_ne_zero_of_ne_of_lt {ε η δ τ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hne : ε ≠ η)
    (hδ0 : 0 ≤ δ) (hδ : δ < ε + η) (hτ : τ ∈ Set.uIcc (1 / 2 : ℝ) (ε / (ε + η))) :
    rDenom ε η δ τ ≠ 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [Set.uIcc_of_ge (by rw [div_le_div_iff₀ (by linarith) two_pos]; linarith)] at hτ
    exact (rDenom_neg_of_lt hε hη hlt hδ0 hδ.le hτ.1 hτ.2 (Or.inr hδ)).ne
  · rw [Set.uIcc_of_le (by rw [div_le_div_iff₀ two_pos (by linarith)]; linarith)] at hτ
    exact (rDenom_pos_of_gt hε hη hgt hδ0 hδ.le hτ.1 hτ.2 (Or.inr hδ)).ne'

theorem twoProjMinEig_eq_rNum_div_rDenom {V W : Submodule ℝ F} {ε η δ τ : ℝ}
    (heq : twoProjMinEig V W τ * rDenom ε η δ τ = rNum ε η τ) (hne : rDenom ε η δ τ ≠ 0) :
    twoProjMinEig V W τ = rNum ε η τ / rDenom ε η δ τ := eq_div_of_mul_eq hne heq

private lemma thmNov2_upper_bound (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) {τ ε η : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (f : F) (y₀ : Y) (hf : ‖Vᗮ.starProjection f‖ ≤ ε ∧ ‖y₀ - Λ f‖ ≤ η) :
    let u₀ := trajectoryU V Λ hΛ hVW y₀
    let v₀ := trajectoryV V Λ hΛ hVW y₀
    let fτ := τ • u₀ + v₀
    let W := LinearMap.ker Λ.toLinearMap
    let δ := inaccurateDelta V Λ y₀
    ⟪f - fτ, twoProjOp V W τ (f - fτ)⟫_ℝ ≤
      (1 - τ) * ε ^ 2 + τ * η ^ 2 - (1 - τ) * τ * δ ^ 2 := by
  intro u₀ v₀ fτ W δ
  have hmin := isRegMinimizer_trajectory V Λ hΛ (trajectoryU_mem_orthogonal V Λ hΛ hVW y₀)
    (trajectoryU_mem_range_adjoint V Λ hΛ hVW y₀) (trajectoryV_mem V Λ hΛ hVW y₀)
    (apply_trajectoryU_add_trajectoryV V Λ hΛ hVW y₀) ⟨hτ.1.le, hτ.2.le⟩
  have hEL := ((isRegMinimizer_iff_eulerLagrange Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ
    ⟨hτ.1.le, hτ.2.le⟩ y₀ fτ).mp hmin) (f - fτ)
  simp only [ContinuousLinearMap.id_apply] at hEL
  have hP_exp : ‖Vᗮ.starProjection f‖ ^ 2 = ‖Vᗮ.starProjection fτ‖ ^ 2 +
      2 * ⟪Vᗮ.starProjection fτ, Vᗮ.starProjection (f - fτ)⟫_ℝ +
      ‖Vᗮ.starProjection (f - fτ)‖ ^ 2 := by
    rw [show Vᗮ.starProjection f = Vᗮ.starProjection fτ + Vᗮ.starProjection (f - fτ) by
        rw [← map_add, add_sub_cancel], norm_add_sq_real]
  have hΛ_exp : ‖y₀ - Λ f‖ ^ 2 = ‖y₀ - Λ fτ‖ ^ 2 -
      2 * ⟪y₀ - Λ fτ, Λ (f - fτ)⟫_ℝ + ‖Λ (f - fτ)‖ ^ 2 := by
    rw [show y₀ - Λ f = (y₀ - Λ fτ) - Λ (f - fτ) by rw [map_sub]; abel, norm_sub_sq_real]
  have hP_fτ : ‖Vᗮ.starProjection fτ‖ = τ * δ := by
    have h1 := norm_proj_trajectory_div V Λ hΛ hVW y₀ hτ.1
    rwa [div_eq_iff hτ.1.ne', mul_comm] at h1
  have hΛ_fτ : ‖y₀ - Λ fτ‖ = (1 - τ) * δ := by
    have h1 := norm_sub_trajectory_div V Λ hΛ hVW y₀ hτ.2
    rwa [div_eq_iff (sub_pos.mpr hτ.2).ne', mul_comm, norm_sub_rev] at h1
  have hKer : ‖Λ (f - fτ)‖ = ‖Wᗮ.starProjection (f - fτ)‖ :=
    norm_apply_eq_starProjection_ker Λ hΛ (f - fτ)
  rw [twoProjOp_inner_self, ← hKer]
  have hid : (1 - τ) * ‖Vᗮ.starProjection (f - fτ)‖ ^ 2 + τ * ‖Λ (f - fτ)‖ ^ 2 =
      (1 - τ) * ‖Vᗮ.starProjection f‖ ^ 2 + τ * ‖y₀ - Λ f‖ ^ 2 - (1 - τ) * τ * δ ^ 2 := by
    rw [hP_exp, hΛ_exp, hP_fτ, hΛ_fτ]; linear_combination -2 * hEL
  have h1 : ‖Vᗮ.starProjection f‖ ^ 2 ≤ ε ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (Vᗮ.starProjection f)]) hf.1
  have h2 : ‖y₀ - Λ f‖ ^ 2 ≤ η ^ 2 := sq_le_sq' (by linarith [norm_nonneg (y₀ - Λ f)]) hf.2
  rw [hid]; nlinarith [hτ.1.le, sub_nonneg.mpr hτ.2.le]

private lemma twoProjMinEig_mul_norm_sq_le (V W : Submodule ℝ F) (τ : ℝ) (x : F) :
    twoProjMinEig V W τ * ‖x‖ ^ 2 ≤ ⟪x, twoProjOp V W τ x⟫_ℝ := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : F := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hx
    have hbdd : BddBelow {r : ℝ | ∃ v : F, ‖v‖ = 1 ∧ r = ⟪v, twoProjOp V W τ v⟫_ℝ} := by
      refine ⟨-‖twoProjOp V W τ‖, ?_⟩; rintro r ⟨v, hv, rfl⟩
      have h1 : |⟪v, twoProjOp V W τ v⟫_ℝ| ≤ ‖v‖ * ‖twoProjOp V W τ v‖ := abs_real_inner_le_norm _ _
      have h2 := (twoProjOp V W τ).le_opNorm v; rw [hv, mul_one] at h2; rw [hv, one_mul] at h1
      linarith [neg_le_of_abs_le (h1.trans h2)]
    have hle := csInf_le hbdd ⟨u, hu_norm, rfl⟩
    rw [← twoProjMinEig_def] at hle
    have hin : ⟪u, twoProjOp V W τ u⟫_ℝ = (‖x‖ ^ 2)⁻¹ * ⟪x, twoProjOp V W τ x⟫_ℝ := by
      simp only [u, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      ring
    rw [hin] at hle
    calc twoProjMinEig V W τ * ‖x‖ ^ 2 ≤ ((‖x‖ ^ 2)⁻¹ * ⟪x, twoProjOp V W τ x⟫_ℝ) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = ⟪x, twoProjOp V W τ x⟫_ℝ := by field_simp [hpos.ne']

/-- **Theorem 7 (`\label{ThmNov2}`, L1745–1861, repaired)**: under `V ⊓ ker Λ = ⊥`,
`V ≠ ⊥`, `ker Λ ≠ ⊥`, `¬ (V ⟂ ker Λ)` (`c < 1`), `Λ ∘L Λ* = Id`, `0 < ε`, `0 < η`, and feasibility
`δ ≤ ε + η`, there exists a unique `τs ∈ uIcc (1/2) (ε/(ε+η))` solving `\eqref{Sextic}` (and
`e(τs) * rDenom = rNum`), and `fs = τs • u₀ + v₀ = Δ^{σ(τs)} y` is the **unique** Chebyshev center
of the inaccurate local fiber, achieving both `\eqref{MinLWCE=fla}` formulas. -/
theorem thmNov2_sextic (V : Submodule ℝ F) (hV : V ≠ ⊥) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (hW : LinearMap.ker Λ.toLinearMap ≠ ⊥)
    (hnot : ¬ (V ⟂ LinearMap.ker Λ.toLinearMap))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {y : Y} (hδ : inaccurateDelta V Λ y ≤ ε + η) :
    let W := LinearMap.ker Λ.toLinearMap
    let c := twoProjConst V W
    let δ := inaccurateDelta V Λ y
    let T := ε⁻¹ • Vᗮ.starProjection
    let U := η⁻¹ • ContinuousLinearMap.id ℝ Y
    let S_y := targetValueSet (compoundTargetMap Y (ContinuousLinearMap.id ℝ F))
      (compoundInfoMap Λ) (compoundModelSet T U) y
    ∃ τs : ℝ,
      (∀ τ : ℝ, τ ∈ Set.uIcc (1 / 2 : ℝ) (ε / (ε + η)) ∧
        sexticVal c ε η δ τ = 0 ↔ τ = τs) ∧
      ∃ hτ_mem : τs ∈ Set.uIcc (1 / 2 : ℝ) (ε / (ε + η)),
        sexticVal c ε η δ τs = 0 ∧
        twoProjMinEig V W τs * rDenom ε η δ τs = rNum ε η τs ∧
        let fs := τs • trajectoryU V Λ hΛ hVW y + trajectoryV V Λ hΛ hVW y
        let σs := sigmaOfTau ε η τs
        have hτs : τs ∈ Set.Ioo (0 : ℝ) 1 := uIcc_subset_Ioo hε hη hτ_mem
        have hσs : σs ∈ Set.Ioo (0 : ℝ) 1 := sigmaOfTau_mem_Ioo hε hη hτs
        have hcoerc : ∃ d : ℝ, 0 < d ∧ ∀ f : F, d * ‖f‖ ≤ max ‖Vᗮ.starProjection f‖ ‖Λ f‖ :=
          exists_coercive_of_finiteDimensional Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ
            (by simpa [ContinuousLinearMap.id_comp] using
              ker_starProjection_orthogonal_inter_ker_eq_bot V Λ hVW)
        fs = regMap T U Λ (coercive_smul_of_coercive _ _ Λ hε hη hcoerc) hσs y ∧
        IsChebyshevCenter S_y fs ∧
        (∀ g : F, IsChebyshevCenter S_y g → g = fs) ∧
        (chebyshevRadius S_y) ^ 2 = foucartDualObj V W ε η δ τs ∧
        (inaccurateLWCE T U Λ (ContinuousLinearMap.id ℝ F) y fs) ^ 2 =
          foucartDualObj V W ε η δ τs ∧
        foucartDualObj V W ε η δ τs =
          ((1 - τs) * (ε ^ 2 - ‖Vᗮ.starProjection fs‖ ^ 2) +
            τs * (η ^ 2 - ‖y - Λ fs‖ ^ 2)) / twoProjMinEig V W τs := by
  intro W c δ T U S_y
  have := nontrivial_of_ne_bot hV
  have hc : c < 1 := (twoProjConst_lt_one_iff hVW hV).mpr hnot
  have hδ0 : 0 ≤ δ := inaccurateDelta_nonneg V Λ y
  obtain ⟨τs, hτs_iff, heq⟩ :=
    existsUnique_sextic_and_eqMinEval hVW hV hW hc hε hη hδ0 hδ
  obtain ⟨hτ_mem, hsex⟩ := (hτs_iff τs).mpr rfl
  have hτ_oo := uIcc_subset_Ioo hε hη hτ_mem
  have hσs : sigmaOfTau ε η τs ∈ Set.Ioo (0 : ℝ) 1 := sigmaOfTau_mem_Ioo hε hη hτ_oo
  have hcoerc : ∃ d : ℝ, 0 < d ∧ ∀ f : F, d * ‖f‖ ≤ max ‖Vᗮ.starProjection f‖ ‖Λ f‖ :=
    exists_coercive_of_finiteDimensional Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ
      (by simpa [ContinuousLinearMap.id_comp] using
        ker_starProjection_orthogonal_inter_ker_eq_bot V Λ hVW)
  let u₀ := trajectoryU V Λ hΛ hVW y; let v₀ := trajectoryV V Λ hΛ hVW y
  let fs := τs • u₀ + v₀
  have hfs_reg : fs = regMap T U Λ (coercive_smul_of_coercive _ _ Λ hε hη hcoerc) hσs y := by
    let hcoerc' : ∃ d : ℝ, 0 < d ∧ ∀ f : F,
        d * ‖f‖ ≤ max ‖Vᗮ.starProjection f‖ ‖(ContinuousLinearMap.id ℝ Y) (Λ f)‖ := hcoerc
    have hτ_eq : tauOfSigma ε η (sigmaOfTau ε η τs) = τs :=
      tauOfSigma_sigmaOfTau hε hη ⟨hτ_oo.1.le, hτ_oo.2.le⟩
    dsimp [T, U]
    rw [regMap_smul_eq_tauOfSigma Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ hε hη hσs
      hcoerc']
    have hmin := isRegMinimizer_trajectory V Λ hΛ (trajectoryU_mem_orthogonal V Λ hΛ hVW y)
      (trajectoryU_mem_range_adjoint V Λ hΛ hVW y) (trajectoryV_mem V Λ hΛ hVW y)
      (apply_trajectoryU_add_trajectoryV V Λ hΛ hVW y) ⟨hτ_oo.1.le, hτ_oo.2.le⟩
    rw [← hτ_eq] at hmin
    have hres := eq_regMap_of_isRegMinimizer Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ
      hcoerc' (hτ_eq.symm ▸ hτ_oo) hmin
    conv_lhs at hres => rw [hτ_eq]
    exact hres
  set e := twoProjMinEig V W τs
  have he_val : twoProjMinEig V W τs = e := rfl
  have he_pos : 0 < e := twoProjMinEig_pos hVW hτ_oo
  have he_lt : e < 1 / 2 :=
    twoProjMinEig_lt_half_of_const_lt_one hVW hV hW hc ⟨hτ_oo.1.le, hτ_oo.2.le⟩
  set R := foucartDualObj V W ε η δ τs
  have hR_nn : 0 ≤ R := by
    dsimp only [R]
    rw [foucartDualObj_eq_sum_squares hVW hV hW ε η δ hτ_oo, he_val]
    have h1 : 0 ≤ ((1 - τs) * ε - τs * η) ^ 2 / e := div_nonneg (sq_nonneg _) he_pos.le
    have h2 : 0 ≤ ((ε + η) ^ 2 - δ ^ 2) * (1 - e) / c :=
      div_nonneg (mul_nonneg (by nlinarith) (by linarith)) (twoProjConst_pos hVW hV).le
    linarith
  have hmem_iff : ∀ f : F, f ∈ S_y ↔ ‖Vᗮ.starProjection f‖ ≤ ε ∧ ‖y - Λ f‖ ≤ η := fun f ↦ by
    simp only [S_y, T, U, targetValueSet_compound_eq, Set.mem_ofPred_eq,
      ContinuousLinearMap.id_apply, smul_apply, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hε).le,
      Real.norm_of_nonneg (inv_pos.mpr hη).le, inv_mul_le_one₀ hε, inv_mul_le_one₀ hη]
    exact ⟨fun ⟨g, hgV, hgΛ, hg⟩ ↦ hg ▸ ⟨hgV, hgΛ⟩, fun ⟨hfV, hfΛ⟩ ↦ ⟨f, hfV, hfΛ, rfl⟩⟩
  have hupper : ∀ f ∈ S_y, ‖f - fs‖ ≤ Real.sqrt R := fun f hf ↦ by
    obtain ⟨hfV, hfΛ⟩ := (hmem_iff f).mp hf
    have hub := thmNov2_upper_bound V Λ hΛ hVW hτ_oo f y ⟨hfV, hfΛ⟩
    have he_le := twoProjMinEig_mul_norm_sq_le V W τs (f - fs)
    have hsq : ‖f - fs‖ ^ 2 ≤ R := by
      dsimp only [R]
      rw [foucartDualObj_def, le_div_iff₀ he_pos, mul_comm]; exact he_le.trans hub
    exact Real.le_sqrt_of_sq_le hsq
  have hW_cl : CompleteSpace W := (isClosed_singleton.preimage Λ.continuous).completeSpace_coe
  obtain ⟨h, hh_norm, _, hh_orth, hh_P, hh_Q⟩ :=
    exists_minEigenvector_twoProjOp hVW hV hW hc hτ_oo
  have he_val' : twoProjMinEig V (LinearMap.ker Λ.toLinearMap) τs = e := rfl
  rw [he_val'] at hh_P hh_Q
  have hu₀_in : u₀ ∈ Vᗮ ⊓ Wᗮ :=
    ⟨trajectoryU_mem_orthogonal V Λ hΛ hVW y, trajectoryU_mem_ker_orthogonal V Λ hΛ hVW y⟩
  have hu₀h : ⟪u₀, h⟫_ℝ = 0 := hh_orth u₀ hu₀_in
  have hP_orth : ⟪Vᗮ.starProjection fs, Vᗮ.starProjection h⟫_ℝ = 0 := by
    have hPf : Vᗮ.starProjection fs = τs • u₀ := by
      rw [show fs = τs • u₀ + v₀ from rfl, map_add, map_smul,
        Submodule.starProjection_eq_self_iff.mpr (trajectoryU_mem_orthogonal V Λ hΛ hVW y),
        Submodule.starProjection_orthogonal_apply_eq_zero (trajectoryV_mem V Λ hΛ hVW y), add_zero]
    rw [hPf, inner_smul_left, starRingEnd_apply, star_trivial,
      ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (trajectoryU_mem_orthogonal V Λ hΛ hVW y), hu₀h,
      mul_zero]
  have hΛ_orth : ⟪y - Λ fs, Λ h⟫_ℝ = 0 := by
    have hΛf : y - Λ fs = (1 - τs) • Λ u₀ := by
      rw [show fs = τs • u₀ + v₀ from rfl, ← apply_trajectoryU_add_trajectoryV V Λ hΛ hVW y,
        map_add, map_add, map_smul]; module
    rw [hΛf, inner_smul_left, starRingEnd_apply, star_trivial,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
      ← starProjection_ker_orthogonal_eq Λ hΛ,
      Submodule.starProjection_eq_self_iff.mpr (trajectoryU_mem_ker_orthogonal V Λ hΛ hVW y), hu₀h,
      mul_zero]
  have hP_fs : ‖Vᗮ.starProjection fs‖ ^ 2 = τs ^ 2 * δ ^ 2 := by
    have h1 := norm_proj_trajectory_div V Λ hΛ hVW y hτ_oo.1
    rw [div_eq_iff hτ_oo.1.ne', mul_comm] at h1
    change ‖Vᗮ.starProjection fs‖ = τs * δ at h1; rw [h1]; ring
  have hΛ_fs : ‖y - Λ fs‖ ^ 2 = (1 - τs) ^ 2 * δ ^ 2 := by
    have h1 := norm_sub_trajectory_div V Λ hΛ hVW y hτ_oo.2
    rw [div_eq_iff (sub_pos.mpr hτ_oo.2).ne', mul_comm, norm_sub_rev] at h1
    change ‖y - Λ fs‖ = (1 - τs) * δ at h1; rw [h1]; ring
  have hnorm_ext : ∀ s : ℝ, s ^ 2 = R → fs + s • h ∈ S_y := fun s hs ↦ by
    rw [hmem_iff]
    have h1τ_ne : 1 - τs ≠ 0 := sub_ne_zero.mpr hτ_oo.2.ne'
    have h12e_ne : 1 - 2 * e ≠ 0 := by linarith
    have hP_sq : ‖Vᗮ.starProjection (fs + s • h)‖ ^ 2 = ε ^ 2 := by
      rw [map_add, map_smul, norm_add_sq_real, inner_smul_right, hP_orth, mul_zero, mul_zero,
        add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hs, hP_fs, hh_P]
      dsimp only [R]
      rw [foucartDualObj_def, he_val]
      have hid : ((1 - τs) * ε ^ 2 + τs * η ^ 2 - (1 - τs) * τs * δ ^ 2) * (τs - e) -
            (1 - τs) * (1 - 2 * e) * (ε ^ 2 - τs ^ 2 * δ ^ 2) =
          e * rDenom ε η δ τs - rNum ε η τs := by rw [rDenom_def, rNum_def]; ring
      have hid0 : ((1 - τs) * ε ^ 2 + τs * η ^ 2 - (1 - τs) * τs * δ ^ 2) * (τs - e) =
          (1 - τs) * (1 - 2 * e) * (ε ^ 2 - τs ^ 2 * δ ^ 2) := by
        linarith [sub_eq_zero.mpr heq]
      rw [div_mul_div_comm, ← mul_assoc _ e (τs - e), mul_comm _ e, mul_assoc e,
        mul_div_mul_left _ _ he_pos.ne', ← eq_sub_iff_add_eq',
        div_eq_iff (mul_ne_zero h1τ_ne h12e_ne)]
      linear_combination hid0
    have hΛ_sq : ‖y - Λ (fs + s • h)‖ ^ 2 = η ^ 2 := by
      rw [map_add, map_smul, sub_add_eq_sub_sub, norm_sub_sq_real, inner_smul_right, hΛ_orth,
        mul_zero, mul_zero, sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hs, hΛ_fs,
        norm_apply_eq_starProjection_ker Λ hΛ, hh_Q]
      dsimp only [R]
      rw [foucartDualObj_def, he_val]
      have hid : ((1 - τs) * ε ^ 2 + τs * η ^ 2 - (1 - τs) * τs * δ ^ 2) * (1 - τs - e) -
            τs * (1 - 2 * e) * (η ^ 2 - (1 - τs) ^ 2 * δ ^ 2) =
          -(e * rDenom ε η δ τs - rNum ε η τs) := by rw [rDenom_def, rNum_def]; ring
      have hid0 : ((1 - τs) * ε ^ 2 + τs * η ^ 2 - (1 - τs) * τs * δ ^ 2) * (1 - τs - e) =
          τs * (1 - 2 * e) * (η ^ 2 - (1 - τs) ^ 2 * δ ^ 2) := by
        linarith [sub_eq_zero.mpr heq]
      rw [div_mul_div_comm, ← mul_assoc _ e (1 - τs - e), mul_comm _ e, mul_assoc e,
        mul_div_mul_left _ _ he_pos.ne', ← eq_sub_iff_add_eq',
        div_eq_iff (mul_ne_zero hτ_oo.1.ne' h12e_ne)]
      linear_combination hid0
    exact ⟨(sq_le_sq₀ (norm_nonneg _) hε.le).mp hP_sq.le,
      (sq_le_sq₀ (norm_nonneg _) hη.le).mp hΛ_sq.le⟩
  let fPos := fs + Real.sqrt R • h; let fNeg := fs - Real.sqrt R • h
  have hfPos : fPos ∈ S_y := hnorm_ext (Real.sqrt R) (Real.sq_sqrt hR_nn)
  have hfNeg : fNeg ∈ S_y := by
    simpa [fNeg, sub_eq_add_neg, neg_smul] using
      hnorm_ext (-Real.sqrt R) (by simp [Real.sq_sqrt hR_nn])
  have hecc_fs : chebyshevEccentricity S_y fs ≤ ENNReal.ofReal (Real.sqrt R) :=
    iSup₂_le fun f hf ↦ by
      rw [edist_dist, dist_comm, dist_eq_norm]; exact ENNReal.ofReal_le_ofReal (hupper f hf)
  have hecc_ge : ∀ g : F, ENNReal.ofReal (Real.sqrt R) ≤ chebyshevEccentricity S_y g := fun g ↦ by
    have h2dist : 2 * Real.sqrt R ≤ dist g fPos + dist g fNeg := by
      have hdiff : fPos - fNeg = (2 * Real.sqrt R) • h := by dsimp [fPos, fNeg]; module
      have hnorm2 : ‖fPos - fNeg‖ = 2 * Real.sqrt R := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), hh_norm, mul_one]
      have htri := dist_triangle_left fPos fNeg g
      rwa [dist_eq_norm, hnorm2] at htri
    have h2ed : 2 * ENNReal.ofReal (Real.sqrt R) ≤ 2 * chebyshevEccentricity S_y g := by
      calc 2 * ENNReal.ofReal (Real.sqrt R) = ENNReal.ofReal (2 * Real.sqrt R) := by
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        _ ≤ ENNReal.ofReal (dist g fPos + dist g fNeg) := ENNReal.ofReal_le_ofReal h2dist
        _ = edist g fPos + edist g fNeg := by
            rw [ENNReal.ofReal_add dist_nonneg dist_nonneg, edist_dist, edist_dist]
        _ ≤ chebyshevEccentricity S_y g + chebyshevEccentricity S_y g :=
            add_le_add (edist_le_chebyshevEccentricity hfPos g)
              (edist_le_chebyshevEccentricity hfNeg g)
        _ = 2 * chebyshevEccentricity S_y g := (two_mul _).symm
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by simp)).mp h2ed
  have hcheb : IsChebyshevCenter S_y fs :=
    isChebyshevCenter_iff_forall_le.mpr fun g ↦ hecc_fs.trans (hecc_ge g)
  have herad : chebyshevERadius S_y = ENNReal.ofReal (Real.sqrt R) :=
    le_antisymm ((chebyshevERadius_le_chebyshevEccentricity S_y fs).trans hecc_fs)
      (le_iInf fun g ↦ hecc_ge g)
  have hrad_sq : (chebyshevRadius S_y) ^ 2 = R := by
    rw [chebyshevRadius_def, herad, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hR_nn]
  have hlwce_sq : (inaccurateLWCE T U Λ (ContinuousLinearMap.id ℝ F) y fs) ^ 2 = R := by
    rw [inaccurateLWCE_eq_toReal_chebyshevEccentricity,
      show targetValueSet _ _ _ y = S_y from rfl, hcheb, herad,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hR_nn]
  have hbdd : Bornology.IsBounded S_y := Metric.isBounded_closedBall.subset fun f hf ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hupper f hf
  have hform2 : R = ((1 - τs) * (ε ^ 2 - ‖Vᗮ.starProjection fs‖ ^ 2) +
      τs * (η ^ 2 - ‖y - Λ fs‖ ^ 2)) / e := by
    dsimp only [R]
    rw [foucartDualObj_def, hP_fs, hΛ_fs, he_val]; congr 1; ring
  exact ⟨τs, hτs_iff, hτ_mem, hsex, heq, hfs_reg, hcheb,
    fun g hg ↦ hg.eq_of_isBounded ⟨fPos, hfPos⟩ hbdd hcheb, hrad_sq, hlwce_sq, hform2⟩

/-- Globally defined locally optimal recovery map for `Γ = Id` selecting the unique sextic
Chebyshev center `fs(y)` from `thmNov2_sextic` on all feasible observations `δ(y) ≤ ε + η`. -/
def inaccurateLocalCenter (V : Submodule ℝ F) (hV : V ≠ ⊥) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (hW : LinearMap.ker Λ.toLinearMap ≠ ⊥)
    (hnot : ¬ (V ⟂ LinearMap.ker Λ.toLinearMap)) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (y : Y) : F :=
  if hδ : inaccurateDelta V Λ y ≤ ε + η then
    let hc : twoProjConst V (LinearMap.ker Λ.toLinearMap) < 1 :=
      (twoProjConst_lt_one_iff hVW hV).mpr hnot
    let τs := Classical.choose (existsUnique_sextic_and_eqMinEval hVW hV hW hc hε hη
      (inaccurateDelta_nonneg V Λ y) hδ)
    τs • trajectoryU V Λ hΛ hVW y + trajectoryV V Λ hΛ hVW y
  else 0

/-- **Local and global optimality of `inaccurateLocalCenter`** (L1522–1523, L1749–1756). -/
theorem isOptimalRecovery_localCenter_id (V : Submodule ℝ F) (hV : V ≠ ⊥) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (hW : LinearMap.ker Λ.toLinearMap ≠ ⊥)
    (hnot : ¬ (V ⟂ LinearMap.ker Λ.toLinearMap)) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let T := ε⁻¹ • Vᗮ.starProjection
    let U := η⁻¹ • ContinuousLinearMap.id ℝ Y
    let Δ := inaccurateLocalCenter V hV Λ hΛ hVW hW hnot hε hη
    IsOptimalRecovery (compoundTargetMap Y (ContinuousLinearMap.id ℝ F))
        (compoundInfoMap Λ) (compoundModelSet T U) Δ ∧
      (∀ y ∈ compoundInfoMap Λ '' compoundModelSet T U,
        IsChebyshevCenter (targetValueSet (compoundTargetMap Y (ContinuousLinearMap.id ℝ F))
          (compoundInfoMap Λ) (compoundModelSet T U) y) (Δ y) ∧
        ∀ g : F, inaccurateLWCE T U Λ (ContinuousLinearMap.id ℝ F) y (Δ y) ≤
          inaccurateLWCE T U Λ (ContinuousLinearMap.id ℝ F) y g) ∧
      (∀ Δ' : Y → F, recoveryError (compoundTargetMap Y (ContinuousLinearMap.id ℝ F))
          (compoundInfoMap Λ) (compoundModelSet T U) Δ' ≠ ⊤ →
        inaccurateGWCE T U Λ (ContinuousLinearMap.id ℝ F) Δ ≤
          inaccurateGWCE T U Λ (ContinuousLinearMap.id ℝ F) Δ') := by
  intro T U Δ
  have hcheb : ∀ y ∈ compoundInfoMap Λ '' compoundModelSet T U,
      IsChebyshevCenter (targetValueSet (compoundTargetMap Y (ContinuousLinearMap.id ℝ F))
        (compoundInfoMap Λ) (compoundModelSet T U) y) (Δ y) := by
    intro y hy
    have hδ : inaccurateDelta V Λ y ≤ ε + η :=
      (targetValueSet_nonempty_iff_inaccurateDelta_le V Λ hΛ hVW (ContinuousLinearMap.id ℝ F)
        hε hη y).mp (targetValueSet_nonempty_iff.mpr hy)
    have hc : twoProjConst V (LinearMap.ker Λ.toLinearMap) < 1 :=
      (twoProjConst_lt_one_iff hVW hV).mpr hnot
    obtain ⟨τs, hτs_iff, _, _, _, _, hcheb_τ, _, _, _, _⟩ :=
      thmNov2_sextic V hV Λ hΛ hVW hW hnot hε hη hδ
    obtain ⟨τ₁, hτ₁_iff, _⟩ := existsUnique_sextic_and_eqMinEval hVW hV hW hc hε hη
      (inaccurateDelta_nonneg V Λ y) hδ
    have hch := Classical.choose_spec (existsUnique_sextic_and_eqMinEval hVW hV hW hc hε hη
      (inaccurateDelta_nonneg V Λ y) hδ)
    have hτ_eq₁ : Classical.choose (existsUnique_sextic_and_eqMinEval hVW hV hW hc hε hη
        (inaccurateDelta_nonneg V Λ y) hδ) = τ₁ :=
      (hτ₁_iff _).mp ((hch.1 _).mpr rfl)
    have hτ_eq₂ : τs = τ₁ := (hτ₁_iff τs).mp ((hτs_iff τs).mpr rfl)
    have hΔy : Δ y = τs • trajectoryU V Λ hΛ hVW y + trajectoryV V Λ hΛ hVW y := by
      dsimp [Δ, inaccurateLocalCenter]
      split_ifs with hneg
      · rw [hτ_eq₁, hτ_eq₂]
      · exact absurd hδ hneg
    rwa [hΔy]
  obtain ⟨hopt, herr⟩ := isOptimalRecovery_of_forall_isChebyshevCenter hcheb
  obtain ⟨d, hd_pos, hd⟩ := exists_coercive_of_finiteDimensional Vᗮ.starProjection
    (ContinuousLinearMap.id ℝ Y) Λ
    (by simpa [ContinuousLinearMap.id_comp] using
      ker_starProjection_orthogonal_inter_ker_eq_bot V Λ hVW)
  refine ⟨hopt, fun y hy ↦ ⟨hcheb y hy, fun g ↦ ?_⟩, fun Δ' hfin ↦ ?_⟩
  · let S_y := targetValueSet (compoundTargetMap Y (ContinuousLinearMap.id ℝ F))
      (compoundInfoMap Λ) (compoundModelSet T U) y
    have hbdd : Bornology.IsBounded S_y := by
      refine Metric.isBounded_closedBall.subset (t := Metric.closedBall (0 : F)
        (max ε (‖y‖ + η) / d)) fun f hf ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [S_y] at hf
      rw [targetValueSet_compound_eq] at hf
      obtain ⟨g₀, hgV, hgΛ, hg₀⟩ := hf
      rw [hg₀, ContinuousLinearMap.id_apply]
      have hV_le : ‖Vᗮ.starProjection g₀‖ ≤ ε := by
        simpa [T, smul_apply, norm_smul,
          Real.norm_of_nonneg (inv_pos.mpr hε).le, inv_mul_le_one₀ hε] using hgV
      have hΛ_le : ‖y - Λ g₀‖ ≤ η := by
        simpa [U, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
          Real.norm_of_nonneg (inv_pos.mpr hη).le, inv_mul_le_one₀ hη] using hgΛ
      have hΛg₀ : ‖Λ g₀‖ ≤ ‖y‖ + η := by
        have htri : ‖Λ g₀‖ ≤ ‖y‖ + ‖y - Λ g₀‖ := by
          calc ‖Λ g₀‖ = ‖y - (y - Λ g₀)‖ := by rw [sub_sub_cancel]
            _ ≤ ‖y‖ + ‖y - Λ g₀‖ := norm_sub_le _ _
        linarith
      rw [le_div_iff₀ hd_pos, mul_comm]
      exact (hd g₀).trans (max_le_max hV_le hΛg₀)
    rw [inaccurateLWCE_eq_toReal_chebyshevEccentricity,
      inaccurateLWCE_eq_toReal_chebyshevEccentricity]
    exact ENNReal.toReal_mono (chebyshevEccentricity_lt_top_of_isBounded hbdd g).ne
      (isChebyshevCenter_iff_forall_le.mp (hcheb y hy) g)
  · rw [inaccurateGWCE_eq_realRecoveryError, inaccurateGWCE_eq_realRecoveryError,
      realRecoveryError_def, realRecoveryError_def, herr]
    exact ENNReal.toReal_mono hfin
      (infoERadius_le_recoveryError (compoundTargetMap Y (ContinuousLinearMap.id ℝ F))
        (compoundInfoMap Λ) (compoundModelSet T U) Δ')

end TheoremNov2

end Papers.arxiv_2609_38749

end
