module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirin Panahi, Amirhossein Nazerian, Ali
   Pezeshki, "Dynamics to decision: A mathematical theory of Lyapunov spectra and decision
   boundaries in deep classifiers", arXiv:2609.39190 (v1), https://arxiv.org/abs/2609.39190v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39190.Basic
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hidden-Layer Expansion, Task Alignment, and Geometry-Aware Fine-Tuning

Formalization of Section 5 and Appendix E of Panahi, Nazerian, and Pezeshki, *Dynamics to
decision: A mathematical theory of Lyapunov spectra and decision boundaries in deep
classifiers* (`arXiv:2609.39190v1`).

## Main declarations

* `unitReadout`, `readoutOrthProj`, `taskVisibleExpansion`, `taskAlignmentRatio`,
  `linearRobustnessRadius` — readout-aligned and readout-orthogonal decomposition of the
  hidden-layer Jacobian (`sec:hidden-decomposition`, `eq:linearized-radius`).
* `taskVisibleExpansion_eq_norm_fderiv_logit_div`, `taskVisibleExpansion_le_hiddenExpansion`,
  `taskAlignmentRatio_mem_Icc`, `linear_robustness_radius`, `readout_perturbation_bound`,
  `hidden_orthogonal_identity`, `taskAlignmentRatio_eq_one_of_orthProj_eq_zero` — exact
  identities and sharp bounds relating task-visible and hidden expansion (Section 5.1).
* `offBoundaryExampleH`, `offBoundaryExampleL`, `offBoundaryExampleReadout`,
  `hiddenExpansion_sq_offBoundaryExample`, `deriv_hiddenExpansion_sq_offBoundaryExample_zero`,
  `hiddenExpansion_offBoundaryExample_boundary_lt_offBoundary` — two-dimensional task-orthogonal
  off-boundary expansion counterexample (`ex:hidden-off-boundary`, Section 5.2).
* `prop_task_aligned_localization` — sufficient pointwise condition transferring boundary
  localization from task-visible to hidden expansion (`prop:task-aligned-localization`).
* `taskVisibleResidual`, `nuisanceResidual`, `fineTuningTaskLoss`, `fineTuningNuisanceLoss`,
  `fineTuningPreservationLoss`, `fineTuningObjective`, `thm_hidden_ridge` — geometry-aware
  fine-tuning objectives, normal hidden-FTMLE ridge theorem, boundary nuisance vanishing, and a
  non-degenerate inhabited instance (`sec:fine-tuning`, `thm:hidden-ridge`, Appendix E).

## Source correspondence

* Section 5.1 (`sec:hidden-decomposition`, `eq:linearized-radius`,
  `eq:hidden-orthogonal-identity`)
* Section 5.2 (`sec:representation-information`, `ex:hidden-off-boundary`,
  `eq:hidden-example-map`, `eq:hidden-example-expansion`)
* Section 5.3 (`sec:transfer-conditions`, `prop:task-aligned-localization`)
* Section 5.4 (`sec:fine-tuning`, `thm:hidden-ridge`)
* Appendix E (`app:hidden-ridge`, `eq:pointwise-transfer`, `eq:appendix-task-visible-decay`)

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2609_39190

/-! ### Hidden expansion, task-visible expansion, and task-alignment ratio (Section 5.1) -/

section HiddenDecomposition

/-- Unit readout direction `v̂ = v / ‖v‖_2` (`sec:hidden-decomposition`). -/
def unitReadout {q : ℕ} (v : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  ‖v‖⁻¹ • v

lemma unitReadout_apply {q : ℕ} (v : EuclideanSpace ℝ (Fin q)) :
    unitReadout v = ‖v‖⁻¹ • v := rfl

/-- The unit readout vector has Euclidean norm `1` whenever `v ≠ 0`. -/
lemma norm_unitReadout {q : ℕ} {v : EuclideanSpace ℝ (Fin q)} (hv : v ≠ 0) :
    ‖unitReadout v‖ = 1 := by
  rw [unitReadout_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Self inner product `⟪v̂, v̂⟫ = 1` whenever `v ≠ 0`. -/
lemma inner_unitReadout_self {q : ℕ} {v : EuclideanSpace ℝ (Fin q)} (hv : v ≠ 0) :
    inner ℝ (unitReadout v) (unitReadout v) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitReadout hv, one_pow]

/-- Orthogonal projector `P_v = I - v̂ v̂ᵀ` onto the subspace orthogonal to the readout
direction (`sec:hidden-decomposition`). -/
def readoutOrthProj {q : ℕ} (v : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin q)) -
    ContinuousLinearMap.smulRight (innerSL ℝ (unitReadout v)) (unitReadout v)

lemma readoutOrthProj_apply {q : ℕ} (v z : EuclideanSpace ℝ (Fin q)) :
    readoutOrthProj v z = z - inner ℝ (unitReadout v) z • unitReadout v := rfl

/-- `P_v z` is orthogonal to `v̂` whenever `v ≠ 0`. -/
lemma inner_unitReadout_readoutOrthProj {q : ℕ} {v : EuclideanSpace ℝ (Fin q)} (hv : v ≠ 0)
    (z : EuclideanSpace ℝ (Fin q)) :
    inner ℝ (unitReadout v) (readoutOrthProj v z) = 0 := by
  rw [readoutOrthProj_apply, inner_sub_right, inner_smul_right, inner_unitReadout_self hv,
    mul_one, sub_self]

/-- Task-visible expansion `Λ_T(x) = ‖v̂ᵀ D h_θ(x)‖_2` (`sec:hidden-decomposition`). -/
def taskVisibleExpansion {d q : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  rawExpansion ((innerSL ℝ (unitReadout v)).comp (fderiv ℝ h x))

lemma taskVisibleExpansion_def {d q : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin d)) :
    taskVisibleExpansion h v x =
      rawExpansion ((innerSL ℝ (unitReadout v)).comp (fderiv ℝ h x)) := rfl

/-- Task-visible expansion is always nonnegative. -/
theorem taskVisibleExpansion_nonneg {d q : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ taskVisibleExpansion h v x :=
  rawExpansion_nonneg _

/-- Task-visible expansion equals the operator norm of `v̂ᵀ D h_θ(x)`. -/
theorem taskVisibleExpansion_eq_opNorm {d q : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin d)) :
    taskVisibleExpansion h v x = ‖(innerSL ℝ (unitReadout v)).comp (fderiv ℝ h x)‖ :=
  rawExpansion_eq_opNorm _

/-- Task-alignment ratio `χ(x) = Λ_T(x) / Λ_H(x)` (`sec:hidden-decomposition`). -/
def taskAlignmentRatio {d q : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  taskVisibleExpansion h v x / hiddenExpansion h x

lemma taskAlignmentRatio_def {d q : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin d)) :
    taskAlignmentRatio h v x = taskVisibleExpansion h v x / hiddenExpansion h x := rfl

/-- Linear robustness radius `ρ_lin(x) = |ℓ_θ(x)| / (‖v‖_2 Λ_T(x))`
(`eq:linearized-radius`). -/
def linearRobustnessRadius {d q : ℕ}
    (l : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |l x| / (‖v‖ * taskVisibleExpansion h v x)

lemma linearRobustnessRadius_def {d q : ℕ}
    (l : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin d)) :
    linearRobustnessRadius l h v x = |l x| / (‖v‖ * taskVisibleExpansion h v x) := rfl

/-- For an affine readout `ℓ_θ(y) = ⟪v, h_θ(y)⟫ + β`, task-visible expansion satisfies
`Λ_T(x) = ‖D ℓ_θ(x)‖_2 / ‖v‖_2` (`sec:hidden-decomposition`). -/
theorem taskVisibleExpansion_eq_norm_fderiv_logit_div {d q : ℕ}
    {l : EuclideanSpace ℝ (Fin d) → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)}
    {v : EuclideanSpace ℝ (Fin q)} {β : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hl : ∀ y, l y = inner ℝ v (h y) + β) (hh : DifferentiableAt ℝ h x) :
    taskVisibleExpansion h v x = ‖fderiv ℝ l x‖ / ‖v‖ := by
  have hcomp : l = (fun z : EuclideanSpace ℝ (Fin q) => inner ℝ v z + β) ∘ h := funext hl
  have hfl : fderiv ℝ l x = (innerSL ℝ v).comp (fderiv ℝ h x) := by
    rw [hcomp]
    exact (((innerSL ℝ v).hasFDerivAt.add_const β).comp x hh.hasFDerivAt).fderiv
  have hlin : (innerSL ℝ (unitReadout v)).comp (fderiv ℝ h x) = ‖v‖⁻¹ • fderiv ℝ l x := by
    ext u
    rw [hfl]
    simp [unitReadout_apply]
  rw [taskVisibleExpansion_def, hlin, rawExpansion_smul, rawExpansion_eq_opNorm,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), div_eq_inv_mul]

/-- Equivalent form `Λ_T(x) = Λ_ℓ(x) / ‖v‖_2` in terms of the raw logit expansion
`Λ_ℓ(x) = ‖D ℓ_θ(x)‖_2`. -/
theorem taskVisibleExpansion_eq_logitExpansion_div {d q : ℕ}
    {l : EuclideanSpace ℝ (Fin d) → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)}
    {v : EuclideanSpace ℝ (Fin q)} {β : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hl : ∀ y, l y = inner ℝ v (h y) + β) (hh : DifferentiableAt ℝ h x) :
    taskVisibleExpansion h v x = logitExpansion l x / ‖v‖ := by
  rw [taskVisibleExpansion_eq_norm_fderiv_logit_div hl hh]
  change ‖fderiv ℝ l x‖ / ‖v‖ = rawExpansion (fderiv ℝ l x) / ‖v‖
  rw [rawExpansion_eq_opNorm]

/-- Task-visible expansion never exceeds hidden expansion: `Λ_T(x) ≤ Λ_H(x)`
(`sec:hidden-decomposition`). -/
theorem taskVisibleExpansion_le_hiddenExpansion {d q : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin d)) :
    taskVisibleExpansion h v x ≤ hiddenExpansion h x := by
  rw [taskVisibleExpansion_eq_opNorm]
  change ‖(innerSL ℝ (unitReadout v)).comp (fderiv ℝ h x)‖ ≤ rawExpansion (fderiv ℝ h x)
  rw [rawExpansion_eq_opNorm]
  have hun : ‖unitReadout v‖ ≤ 1 := by
    by_cases hv : v = 0
    · simp [unitReadout_apply, hv]
    · exact (norm_unitReadout hv).le
  calc ‖(innerSL ℝ (unitReadout v)).comp (fderiv ℝ h x)‖
      ≤ ‖innerSL ℝ (unitReadout v)‖ * ‖fderiv ℝ h x‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖unitReadout v‖ * ‖fderiv ℝ h x‖ := by rw [innerSL_apply_norm]
    _ ≤ 1 * ‖fderiv ℝ h x‖ := mul_le_mul_of_nonneg_right hun (norm_nonneg _)
    _ = ‖fderiv ℝ h x‖ := one_mul _

/-- Whenever `Λ_H(x) > 0`, the task-alignment ratio lies in `[0, 1]`
(`sec:hidden-decomposition`). -/
theorem taskAlignmentRatio_mem_Icc {d q : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin d))
    (hpos : 0 < hiddenExpansion h x) :
    taskAlignmentRatio h v x ∈ Set.Icc 0 1 := by
  rw [taskAlignmentRatio_def]
  exact ⟨div_nonneg (taskVisibleExpansion_nonneg h v x) hpos.le,
    (div_le_one hpos).mpr (taskVisibleExpansion_le_hiddenExpansion h v x)⟩

/-- Minimum-norm perturbation characterization of the linear robustness radius
(`eq:linearized-radius`): when `ℓ_θ(x) ≠ 0`, `D ℓ_θ(x) ≠ 0`, and `v ≠ 0`, `ρ_lin(x) > 0` is the
minimum Euclidean norm among all input perturbations `ξ` solving `ℓ_θ(x) + D ℓ_θ(x) ξ = 0`,
attained by `ξ⋆ = -(ℓ_θ(x) / ‖D ℓ_θ(x)‖²) (D ℓ_θ(x))†(1)`. -/
theorem linear_robustness_radius {d q : ℕ}
    {l : EuclideanSpace ℝ (Fin d) → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)}
    {v : EuclideanSpace ℝ (Fin q)} {β : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hlx : l x ≠ 0) (hfl : fderiv ℝ l x ≠ 0) (hv : v ≠ 0)
    (hl : ∀ y, l y = inner ℝ v (h y) + β) (hh : DifferentiableAt ℝ h x) :
    0 < linearRobustnessRadius l h v x ∧
      (∀ ξ : EuclideanSpace ℝ (Fin d),
        l x + fderiv ℝ l x ξ = 0 → linearRobustnessRadius l h v x ≤ ‖ξ‖) ∧
      l x + fderiv ℝ l x
        (-(l x / ‖fderiv ℝ l x‖ ^ 2) • (fderiv ℝ l x).adjoint (1 : ℝ)) = 0 ∧
      ‖-(l x / ‖fderiv ℝ l x‖ ^ 2) • (fderiv ℝ l x).adjoint (1 : ℝ)‖ =
        linearRobustnessRadius l h v x := by
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hfl_pos : 0 < ‖fderiv ℝ l x‖ := norm_pos_iff.mpr hfl
  have hrad : linearRobustnessRadius l h v x = |l x| / ‖fderiv ℝ l x‖ := by
    rw [linearRobustnessRadius_def, taskVisibleExpansion_eq_norm_fderiv_logit_div hl hh,
      mul_div_cancel₀ _ hv_norm]
  set J : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fderiv ℝ l x
  set g : EuclideanSpace ℝ (Fin d) := J.adjoint (1 : ℝ)
  have hJg : J g = ‖g‖ ^ 2 := by
    have hadj : inner ℝ g (J.adjoint (1 : ℝ)) = inner ℝ (J g) (1 : ℝ) :=
      ContinuousLinearMap.adjoint_inner_right J g (1 : ℝ)
    rw [real_inner_self_eq_norm_sq, RCLike.inner_apply, conj_trivial] at hadj
    linarith
  have hg_norm : ‖g‖ = ‖J‖ := by
    have hadj_norm : ‖J.adjoint‖ = ‖J‖ :=
      LinearIsometryEquiv.norm_map (ContinuousLinearMap.adjoint (𝕜 := ℝ)) J
    rw [← hadj_norm]
    apply le_antisymm
    · simpa using J.adjoint.le_opNorm (1 : ℝ)
    · refine ContinuousLinearMap.opNorm_le_bound J.adjoint (norm_nonneg g) fun t => ?_
      have ht : J.adjoint t = t • g := by
        calc J.adjoint t = J.adjoint (t • (1 : ℝ)) := by simp
          _ = t • J.adjoint (1 : ℝ) := map_smul _ _ _
      rw [ht, norm_smul, Real.norm_eq_abs, mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrad]
    exact div_pos (abs_pos.mpr hlx) hfl_pos
  · intro ξ hξ
    rw [hrad, div_le_iff₀ hfl_pos]
    have hJξ : J ξ = -l x := by linarith
    calc |l x| = ‖-l x‖ := by rw [norm_neg, Real.norm_eq_abs]
      _ = ‖J ξ‖ := by rw [hJξ]
      _ ≤ ‖J‖ * ‖ξ‖ := J.le_opNorm ξ
      _ = ‖ξ‖ * ‖J‖ := mul_comm _ _
  · rw [map_smul, smul_eq_mul, hJg, hg_norm]
    field_simp [hfl_pos.ne']
    ring
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_pow, abs_norm, hg_norm, hrad]
    field_simp [hfl_pos.ne']

/-- Readout perturbation upper bound (`sec:hidden-decomposition`): perturbing the readout by `ξ_v`
changes the logit derivative by `ξ_vᵀ D h_θ(x)`, whose operator norm is at most
`‖ξ_v‖_2 Λ_H(x)`. -/
theorem norm_innerSL_comp_fderiv_le {d q : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (x : EuclideanSpace ℝ (Fin d)) (ξ_v : EuclideanSpace ℝ (Fin q)) :
    ‖(innerSL ℝ ξ_v).comp (fderiv ℝ h x)‖ ≤ ‖ξ_v‖ * hiddenExpansion h x := by
  change ‖(innerSL ℝ ξ_v).comp (fderiv ℝ h x)‖ ≤ ‖ξ_v‖ * rawExpansion (fderiv ℝ h x)
  rw [rawExpansion_eq_opNorm]
  calc ‖(innerSL ℝ ξ_v).comp (fderiv ℝ h x)‖
      ≤ ‖innerSL ℝ ξ_v‖ * ‖fderiv ℝ h x‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖ξ_v‖ * ‖fderiv ℝ h x‖ := by rw [innerSL_apply_norm]

/-- Sharpness of the readout perturbation bound (`sec:hidden-decomposition`): when `Λ_H(x) > 0`,
any readout perturbation along the leading left singular vector `u₀` of `D h_θ(x)` attains
equality `‖(c • u₀)ᵀ D h_θ(x)‖_2 = ‖c • u₀‖_2 Λ_H(x)`. -/
theorem readout_perturbation_bound {d q : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (x : EuclideanSpace ℝ (Fin d)) (hpos : 0 < hiddenExpansion h x) :
    ∃ (hd : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
      let u₀ :=
        (fderiv ℝ h x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin q)).leftSingularVector ⟨0, hd⟩
      ‖(innerSL ℝ u₀).comp (fderiv ℝ h x)‖ = ‖u₀‖ * hiddenExpansion h x ∧
        ∀ c : ℝ,
          ‖(innerSL ℝ (c • u₀)).comp (fderiv ℝ h x)‖ = ‖c • u₀‖ * hiddenExpansion h x := by
  set J : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin q) := fderiv ℝ h x
  set A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin q) :=
    (J : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin q))
  have hd : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    by_contra hle
    have hzero : A.singularValues 0 = 0 := A.singularValues_of_finrank_le (Nat.not_lt.mp hle)
    exact hpos.ne' hzero
  refine ⟨hd, ?_⟩
  dsimp only
  set i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) := ⟨0, hd⟩
  set u₀ : EuclideanSpace ℝ (Fin q) := A.leftSingularVector i₀
  set v₀ : EuclideanSpace ℝ (Fin d) := A.rightSingularBasis i₀
  have hσ_ne : A.singularValues i₀ ≠ 0 := hpos.ne'
  have hu₀_inner : inner ℝ u₀ u₀ = 1 := by
    have hin := A.inner_leftSingularVector i₀ i₀
    simp only [and_self, hσ_ne, ne_eq, not_false_eq_true, ↓reduceIte] at hin
    exact hin
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hu₀_inner, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg u₀) zero_le_one).mp hsq
  have hv₀_norm : ‖v₀‖ = 1 := A.rightSingularBasis.norm_eq_one i₀
  have hAv₀ : J v₀ = hiddenExpansion h x • u₀ := A.apply_rightSingularBasis i₀
  have heq : ‖(innerSL ℝ u₀).comp J‖ = ‖u₀‖ * hiddenExpansion h x := by
    apply le_antisymm (norm_innerSL_comp_fderiv_le h x u₀)
    have heval : ((innerSL ℝ u₀).comp J) v₀ = hiddenExpansion h x := by
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply,
        hAv₀, inner_smul_right, hu₀_inner, mul_one]
    calc ‖u₀‖ * hiddenExpansion h x
        = hiddenExpansion h x := by rw [hu₀_norm, one_mul]
      _ = ‖((innerSL ℝ u₀).comp J) v₀‖ := by
            rw [heval, Real.norm_eq_abs, abs_of_pos hpos]
      _ ≤ ‖(innerSL ℝ u₀).comp J‖ * ‖v₀‖ := ((innerSL ℝ u₀).comp J).le_opNorm v₀
      _ = ‖(innerSL ℝ u₀).comp J‖ := by rw [hv₀_norm, mul_one]
  refine ⟨heq, fun c => ?_⟩
  have hsmul : (innerSL ℝ (c • u₀)).comp J = c • ((innerSL ℝ u₀).comp J) := by
    ext z
    simp
  rw [hsmul, norm_smul, norm_smul, heq, mul_assoc]

/-- Orthogonal decomposition of hidden directional sensitivity (`eq:hidden-orthogonal-identity`):
for `v ≠ 0` and every `u ∈ ℝ^d`,
`‖D h_θ(x) u‖_2^2 = |v̂ᵀ D h_θ(x) u|^2 + ‖P_v D h_θ(x) u‖_2^2`. -/
theorem hidden_orthogonal_identity {d q : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    {v : EuclideanSpace ℝ (Fin q)} (hv : v ≠ 0)
    (x u : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ h x u‖ ^ 2 =
      |inner ℝ (unitReadout v) (fderiv ℝ h x u)| ^ 2 +
        ‖readoutOrthProj v (fderiv ℝ h x u)‖ ^ 2 := by
  set y : EuclideanSpace ℝ (Fin q) := fderiv ℝ h x u
  set uhat : EuclideanSpace ℝ (Fin q) := unitReadout v
  set p : EuclideanSpace ℝ (Fin q) := inner ℝ uhat y • uhat
  set w : EuclideanSpace ℝ (Fin q) := readoutOrthProj v y
  have hy : y = p + w := by
    dsimp [p, w]
    rw [readoutOrthProj_apply]
    abel
  have horth : inner ℝ p w = 0 := by
    dsimp [p, w]
    rw [inner_smul_left, RCLike.conj_to_real, inner_unitReadout_readoutOrthProj hv y, mul_zero]
  have hp_norm : ‖p‖ ^ 2 = |inner ℝ uhat y| ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, norm_unitReadout hv, mul_one]
  calc ‖y‖ ^ 2 = ‖p + w‖ ^ 2 := by rw [← hy]
    _ = ‖p‖ ^ 2 + 2 * inner ℝ p w + ‖w‖ ^ 2 := norm_add_sq_real p w
    _ = |inner ℝ uhat y| ^ 2 + ‖w‖ ^ 2 := by rw [hp_norm, horth]; ring

/-- Upper bound on hidden expansion in terms of task-visible expansion and the operator norm of
the readout-orthogonal Jacobian `P_v D h_θ(x)` (`sec:hidden-decomposition`). -/
theorem hiddenExpansion_le_sqrt_opNorm {d q : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    {v : EuclideanSpace ℝ (Fin q)} (hv : v ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    hiddenExpansion h x ≤
      Real.sqrt (taskVisibleExpansion h v x ^ 2 +
        ‖(readoutOrthProj v).comp (fderiv ℝ h x)‖ ^ 2) := by
  change rawExpansion (fderiv ℝ h x) ≤ _
  rw [rawExpansion_eq_opNorm]
  set B : ℝ := Real.sqrt (taskVisibleExpansion h v x ^ 2 +
    ‖(readoutOrthProj v).comp (fderiv ℝ h x)‖ ^ 2)
  refine ContinuousLinearMap.opNorm_le_bound (fderiv ℝ h x) (Real.sqrt_nonneg _) fun u => ?_
  have hsq : ‖fderiv ℝ h x u‖ ^ 2 ≤ (B * ‖u‖) ^ 2 := by
    have h1 : |inner ℝ (unitReadout v) (fderiv ℝ h x u)| ≤
        taskVisibleExpansion h v x * ‖u‖ := by
      rw [taskVisibleExpansion_eq_opNorm, ← Real.norm_eq_abs]
      exact ((innerSL ℝ (unitReadout v)).comp (fderiv ℝ h x)).le_opNorm u
    have h2 : ‖readoutOrthProj v (fderiv ℝ h x u)‖ ≤
        ‖(readoutOrthProj v).comp (fderiv ℝ h x)‖ * ‖u‖ :=
      ((readoutOrthProj v).comp (fderiv ℝ h x)).le_opNorm u
    have h1sq : |inner ℝ (unitReadout v) (fderiv ℝ h x u)| ^ 2 ≤
        (taskVisibleExpansion h v x * ‖u‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h2sq : ‖readoutOrthProj v (fderiv ℝ h x u)‖ ^ 2 ≤
        (‖(readoutOrthProj v).comp (fderiv ℝ h x)‖ * ‖u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hBsq : B ^ 2 = taskVisibleExpansion h v x ^ 2 +
        ‖(readoutOrthProj v).comp (fderiv ℝ h x)‖ ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    calc ‖fderiv ℝ h x u‖ ^ 2
        = |inner ℝ (unitReadout v) (fderiv ℝ h x u)| ^ 2 +
            ‖readoutOrthProj v (fderiv ℝ h x u)‖ ^ 2 :=
          hidden_orthogonal_identity h hv x u
      _ ≤ (taskVisibleExpansion h v x * ‖u‖) ^ 2 +
            (‖(readoutOrthProj v).comp (fderiv ℝ h x)‖ * ‖u‖) ^ 2 := add_le_add h1sq h2sq
      _ = (taskVisibleExpansion h v x ^ 2 +
            ‖(readoutOrthProj v).comp (fderiv ℝ h x)‖ ^ 2) * ‖u‖ ^ 2 := by ring
      _ = (B * ‖u‖) ^ 2 := by rw [← hBsq]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- Frobenius-norm upper bound on hidden expansion (`sec:hidden-decomposition`):
`Λ_H(x) ≤ √(Λ_T(x)^2 + ‖P_v D h_θ(x)‖_F^2)`. -/
theorem hiddenExpansion_le_sqrt_frobenius {d q : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    {v : EuclideanSpace ℝ (Fin q)} (hv : v ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    hiddenExpansion h x ≤
      Real.sqrt (taskVisibleExpansion h v x ^ 2 +
        ∑ i : Fin d, ‖readoutOrthProj v (fderiv ℝ h x (EuclideanSpace.single i 1))‖ ^ 2) := by
  set Fsq : ℝ := ∑ i : Fin d, ‖readoutOrthProj v (fderiv ℝ h x (EuclideanSpace.single i 1))‖ ^ 2
  have hFsq_nn : 0 ≤ Fsq := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hop_le : ‖(readoutOrthProj v).comp (fderiv ℝ h x)‖ ^ 2 ≤ Fsq := by
    set L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
      (readoutOrthProj v).comp (fderiv ℝ h x)
    have hnorm_le : ‖L‖ ≤ Real.sqrt Fsq := by
      refine ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg _) fun u => ?_
      have hu_repr : u = ∑ i : Fin d, u i • EuclideanSpace.single i 1 := by
        ext j
        simp [EuclideanSpace.single, Pi.single_apply]
      have hLu : L u = ∑ i : Fin d, u i • L (EuclideanSpace.single i 1) := by
        conv_lhs => rw [hu_repr]
        simp [map_sum, map_smul]
      have htri : ‖L u‖ ≤ ∑ i : Fin d, |u i| * ‖L (EuclideanSpace.single i 1)‖ := by
        rw [hLu]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
      have hcs : (∑ i : Fin d, |u i| * ‖L (EuclideanSpace.single i 1)‖) ^ 2 ≤
          (∑ i : Fin d, |u i| ^ 2) * Fsq :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |u i|)
          (fun i => ‖L (EuclideanSpace.single i 1)‖)
      have hu_sq : ∑ i : Fin d, |u i| ^ 2 = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs]
      have hsq : ‖L u‖ ^ 2 ≤ (Real.sqrt Fsq * ‖u‖) ^ 2 := by
        calc ‖L u‖ ^ 2
            ≤ (∑ i : Fin d, |u i| * ‖L (EuclideanSpace.single i 1)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ (∑ i : Fin d, |u i| ^ 2) * Fsq := hcs
          _ = ‖u‖ ^ 2 * Fsq := by rw [hu_sq]
          _ = (Real.sqrt Fsq * ‖u‖) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hFsq_nn, mul_comm]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
    calc ‖L‖ ^ 2 ≤ Real.sqrt Fsq ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = Fsq := Real.sq_sqrt hFsq_nn
  refine (hiddenExpansion_le_sqrt_opNorm h hv x).trans (Real.sqrt_le_sqrt ?_)
  exact add_le_add_right hop_le _

/-- When `P_v D h_θ(x) = 0` and `Λ_H(x) > 0`, the task-alignment ratio attains its maximum
value `χ(x) = 1` (`sec:hidden-decomposition`). -/
theorem taskAlignmentRatio_eq_one_of_orthProj_eq_zero {d q : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    {v : EuclideanSpace ℝ (Fin q)} (hv : v ≠ 0)
    (x : EuclideanSpace ℝ (Fin d))
    (horth : (readoutOrthProj v).comp (fderiv ℝ h x) = 0)
    (hpos : 0 < hiddenExpansion h x) :
    taskAlignmentRatio h v x = 1 := by
  have hle1 := taskVisibleExpansion_le_hiddenExpansion h v x
  have hle2 : hiddenExpansion h x ≤ taskVisibleExpansion h v x := by
    have hsq := hiddenExpansion_le_sqrt_opNorm h hv x
    rw [horth, norm_zero] at hsq
    have hsq' : hiddenExpansion h x ≤ Real.sqrt (taskVisibleExpansion h v x ^ 2) := by
      simpa using hsq
    rwa [Real.sqrt_sq (taskVisibleExpansion_nonneg h v x)] at hsq'
  rw [taskAlignmentRatio_def, le_antisymm hle1 hle2, div_self hpos.ne']

end HiddenDecomposition

/-! ### Example 5.1: Task-orthogonal off-boundary expansion (Section 5.2) -/

section OffBoundaryExample

private lemma hasDerivAt_tanh (t : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh t)⁻¹ ^ 2) t := by
  have hfun : Real.tanh = fun s => Real.sinh s / Real.cosh s :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t)
    (Real.cosh_pos t).ne').congr_deriv ?_
  have hcosh : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hid : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
    have h := Real.cosh_sq_sub_sinh_sq t
    linarith [sq (Real.cosh t), sq (Real.sinh t)]
  rw [hid]
  field_simp [hcosh]

private lemma hasDerivAt_inv_cosh_pow_four (t : ℝ) :
    HasDerivAt (fun s => (Real.cosh s)⁻¹ ^ 4)
      (-4 * (Real.cosh t)⁻¹ ^ 4 * Real.tanh t) t := by
  have hcosh : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have h1 : HasDerivAt (fun s => (Real.cosh s)⁻¹)
      (-(Real.sinh t / Real.cosh t ^ 2)) t :=
    ((Real.hasDerivAt_cosh t).fun_inv hcosh).congr_deriv (neg_div _ _)
  have h2 := h1.pow 4
  refine h2.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh]
  simp [hcosh]
  ring

/-- Hidden representation `h_θ(x₁, x₂) = (tanh(α x₁), tanh(ν (x₁ - s₀)))` from Example 5.1
(`eq:hidden-example-map`). -/
def offBoundaryExampleH (α ν s₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.tanh (α * x 0), Real.tanh (ν * (x 0 - s₀))]

/-- Binary logit `ℓ_θ(x₁, x₂) = γ tanh(α x₁)` from Example 5.1 (`eq:hidden-example-map`). -/
def offBoundaryExampleL (α γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  γ * Real.tanh (α * x 0)

/-- Readout vector `v = (γ, 0)` from Example 5.1 (`eq:hidden-example-map`). -/
def offBoundaryExampleReadout (γ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![γ, 0]

/-- The logit `ℓ_θ(x) = γ tanh(α x₁)` agrees with the inner product `⟪v, h_θ(x)⟫`. -/
lemma offBoundaryExampleL_eq_inner_readout (α ν s₀ γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    offBoundaryExampleL α γ x =
      inner ℝ (offBoundaryExampleReadout γ) (offBoundaryExampleH α ν s₀ x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [offBoundaryExampleL, offBoundaryExampleReadout, offBoundaryExampleH, mul_comm]

/-- Fréchet derivative of `offBoundaryExampleH α ν s₀` at `x`:
`D h_θ(x) u = u₁ (α sech²(α x₁), ν sech²(ν(x₁ - s₀)))`. -/
theorem hasFDerivAt_offBoundaryExampleH (α ν s₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (offBoundaryExampleH α ν s₀)
      (ContinuousLinearMap.smulRight
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (WithLp.toLp 2 ![α * (Real.cosh (α * x 0))⁻¹ ^ 2,
          ν * (Real.cosh (ν * (x 0 - s₀)))⁻¹ ^ 2])) x := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y 0) p0 x := p0.hasFDerivAt
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => Real.tanh (α * y 0))
      ((α * (Real.cosh (α * x 0))⁻¹ ^ 2) • p0) x := by
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => α * y 0) (α • p0) x :=
      hp0.const_mul α
    refine ((hasDerivAt_tanh (α * x 0)).comp_hasFDerivAt x hmul).congr_fderiv ?_
    ext u
    simp only [smul_apply, smul_eq_mul, inv_pow, mul_assoc]
    ring
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => Real.tanh (ν * (y 0 - s₀)))
      ((ν * (Real.cosh (ν * (x 0 - s₀)))⁻¹ ^ 2) • p0) x := by
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y 0 - s₀) p0 x :=
      hp0.sub_const s₀
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => ν * (y 0 - s₀)) (ν • p0) x :=
      hsub.const_mul ν
    refine ((hasDerivAt_tanh (ν * (x 0 - s₀))).comp_hasFDerivAt x hmul).congr_fderiv ?_
    ext u
    simp only [smul_apply, smul_eq_mul, inv_pow, mul_assoc]
    ring
  have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) =>
      ![Real.tanh (α * y 0), Real.tanh (ν * (y 0 - s₀))])
      (ContinuousLinearMap.pi
        ![(α * (Real.cosh (α * x 0))⁻¹ ^ 2) • p0,
          (ν * (Real.cosh (ν * (x 0 - s₀)))⁻¹ ^ 2) • p0]) x := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact h0
    · exact h1
  have hcomp : offBoundaryExampleH α ν s₀ =
      e ∘ fun y : EuclideanSpace ℝ (Fin 2) =>
        ![Real.tanh (α * y 0), Real.tanh (ν * (y 0 - s₀))] := rfl
  rw [hcomp]
  refine (e.hasFDerivAt.comp x hpi).congr_fderiv ?_
  ext u i
  fin_cases i <;> simp [e, p0, mul_comm]

theorem fderiv_offBoundaryExampleH (α ν s₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (offBoundaryExampleH α ν s₀) x =
      ContinuousLinearMap.smulRight
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (WithLp.toLp 2 ![α * (Real.cosh (α * x 0))⁻¹ ^ 2,
          ν * (Real.cosh (ν * (x 0 - s₀)))⁻¹ ^ 2]) :=
  (hasFDerivAt_offBoundaryExampleH α ν s₀ x).fderiv

/-- Exact task-visible expansion `Λ_T(x) = α sech²(α x₁)` for Example 5.1 when `α > 0` and
`γ > 0` (`eq:hidden-example-expansion`). -/
theorem taskVisibleExpansion_offBoundaryExample {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (ν s₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    taskVisibleExpansion (offBoundaryExampleH α ν s₀) (offBoundaryExampleReadout γ) x =
      α * (Real.cosh (α * x 0))⁻¹ ^ 2 := by
  have hv_norm : ‖offBoundaryExampleReadout γ‖ = γ := by
    have hsq : ‖offBoundaryExampleReadout γ‖ ^ 2 = γ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [offBoundaryExampleReadout, Fin.sum_univ_two]
    exact (sq_eq_sq₀ (norm_nonneg _) hγ.le).mp hsq
  have hun : unitReadout (offBoundaryExampleReadout γ) = WithLp.toLp 2 ![1, 0] := by
    ext i
    fin_cases i
    · rw [unitReadout_apply, hv_norm]
      simp [offBoundaryExampleReadout, inv_mul_cancel₀ hγ.ne']
    · simp [unitReadout_apply, offBoundaryExampleReadout]
  set a : ℝ := α * (Real.cosh (α * x 0))⁻¹ ^ 2
  have ha_pos : 0 < a := mul_pos hα (sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos _)))
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hcomp : (innerSL ℝ (unitReadout (offBoundaryExampleReadout γ))).comp
      (fderiv ℝ (offBoundaryExampleH α ν s₀) x) =
      a • p0 := by
    ext u
    rw [fderiv_offBoundaryExampleH, hun]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, smul_apply, smul_eq_mul, star_trivial,
      Matrix.dotProduct_cons, Matrix.dotProduct_of_isEmpty, mul_one, mul_zero, add_zero]
    change u 0 * a = a * u 0
    ring
  rw [taskVisibleExpansion_eq_opNorm, hcomp, norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos]
  have hp0 : ‖p0‖ = 1 := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound p0 zero_le_one fun u => ?_
      rw [one_mul]
      exact PiLp.norm_apply_le u 0
    · let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      have he0 : ‖e0‖ = 1 := by simp [e0]
      calc (1 : ℝ) = ‖p0 e0‖ := by simp [p0, e0]
        _ ≤ ‖p0‖ * ‖e0‖ := p0.le_opNorm e0
        _ = ‖p0‖ := by rw [he0, mul_one]
  rw [hp0, mul_one]

/-- Exact squared hidden expansion
`Λ_H(x)² = α² sech⁴(α x₁) + ν² sech⁴(ν(x₁ - s₀))` for Example 5.1
(`eq:hidden-example-expansion`). -/
theorem hiddenExpansion_sq_offBoundaryExample (α ν s₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hiddenExpansion (offBoundaryExampleH α ν s₀) x ^ 2 =
      α ^ 2 * (Real.cosh (α * x 0))⁻¹ ^ 4 +
        ν ^ 2 * (Real.cosh (ν * (x 0 - s₀)))⁻¹ ^ 4 := by
  set w : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![α * (Real.cosh (α * x 0))⁻¹ ^ 2,
      ν * (Real.cosh (ν * (x 0 - s₀)))⁻¹ ^ 2]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hnorm : hiddenExpansion (offBoundaryExampleH α ν s₀) x = ‖w‖ := by
    change rawExpansion (fderiv ℝ (offBoundaryExampleH α ν s₀) x) = ‖w‖
    rw [rawExpansion_eq_opNorm, fderiv_offBoundaryExampleH]
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun u => ?_
      simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
      have hu0 : ‖(EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) u‖ ≤
          ‖u‖ := PiLp.norm_apply_le u 0
      rw [mul_comm ‖w‖ ‖u‖]
      exact mul_le_mul_of_nonneg_right hu0 (norm_nonneg w)
    · let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      have he0 : ‖e0‖ = 1 := by simp [e0]
      let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        ContinuousLinearMap.smulRight p0 w
      calc ‖w‖ = ‖L e0‖ := by simp [L, p0, e0]
        _ ≤ ‖L‖ * ‖e0‖ := L.le_opNorm e0
        _ = ‖L‖ := by rw [he0, mul_one]
  rw [hnorm, EuclideanSpace.norm_sq_eq]
  simp only [w, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
    sq_abs]
  ring

/-- Task-visible expansion in Example 5.1 attains its global maximum `α` along the decision
boundary `{x | x 0 = 0}` (`ex:hidden-off-boundary`). -/
theorem taskVisibleExpansion_offBoundaryExample_le_boundary {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (ν s₀ : ℝ) {b : EuclideanSpace ℝ (Fin 2)} (hb : b 0 = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    taskVisibleExpansion (offBoundaryExampleH α ν s₀) (offBoundaryExampleReadout γ) x ≤
      taskVisibleExpansion (offBoundaryExampleH α ν s₀) (offBoundaryExampleReadout γ) b := by
  rw [taskVisibleExpansion_offBoundaryExample hα hγ,
    taskVisibleExpansion_offBoundaryExample hα hγ, hb, mul_zero, Real.cosh_zero, inv_one,
    one_pow, mul_one]
  have hcosh_ge : 1 ≤ Real.cosh (α * x 0) := Real.one_le_cosh _
  have hinv_le : (Real.cosh (α * x 0))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hcosh_ge
  have hsq_le : ((Real.cosh (α * x 0))⁻¹) ^ 2 ≤ 1 := by
    nlinarith [inv_nonneg.mpr (Real.cosh_pos (α * x 0)).le]
  nlinarith

/-- Normal derivative of `Λ_H(x)²` at the boundary `x₁ = 0` in Example 5.1
(`ex:hidden-off-boundary`). -/
theorem deriv_hiddenExpansion_sq_offBoundaryExample_zero (α ν s₀ x₁ : ℝ) :
    deriv (fun t : ℝ =>
      hiddenExpansion (offBoundaryExampleH α ν s₀) (WithLp.toLp 2 ![t, x₁]) ^ 2) 0 =
      4 * ν ^ 3 * (Real.cosh (ν * s₀))⁻¹ ^ 4 * Real.tanh (ν * s₀) := by
  have hfun : (fun t : ℝ =>
      hiddenExpansion (offBoundaryExampleH α ν s₀) (WithLp.toLp 2 ![t, x₁]) ^ 2) =
      fun t : ℝ => α ^ 2 * (Real.cosh (α * t))⁻¹ ^ 4 +
        ν ^ 2 * (Real.cosh (ν * (t - s₀)))⁻¹ ^ 4 := by
    ext t
    rw [hiddenExpansion_sq_offBoundaryExample]
    simp
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ => α ^ 2 * (Real.cosh (α * t))⁻¹ ^ 4)
      (α ^ 2 * (-4 * (Real.cosh (α * 0))⁻¹ ^ 4 * Real.tanh (α * 0) * (α * 1))) 0 :=
    ((hasDerivAt_inv_cosh_pow_four (α * 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_mul α)).const_mul (α ^ 2)
  have hd2 : HasDerivAt (fun t : ℝ => ν ^ 2 * (Real.cosh (ν * (t - s₀)))⁻¹ ^ 4)
      (ν ^ 2 * (-4 * (Real.cosh (ν * (0 - s₀)))⁻¹ ^ 4 * Real.tanh (ν * (0 - s₀)) * (ν * 1))) 0 :=
    ((hasDerivAt_inv_cosh_pow_four (ν * (0 - s₀))).comp (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).sub_const s₀).const_mul ν)).const_mul (ν ^ 2)
  rw [(hd1.fun_add hd2).deriv]
  have hneg : ν * (0 - s₀) = -(ν * s₀) := by ring
  rw [mul_zero, Real.tanh_zero, hneg, Real.cosh_neg, Real.tanh_neg]
  ring

/-- For `ν > 0` and `s₀ ≠ 0`, `Λ_H²` has nonzero normal derivative on `{x | x 0 = 0}`, so `Λ_H`
is not stationary on the decision boundary (`ex:hidden-off-boundary`). -/
theorem deriv_hiddenExpansion_sq_offBoundaryExample_zero_ne_zero {ν s₀ : ℝ}
    (hν : 0 < ν) (hs₀ : s₀ ≠ 0) (α x₁ : ℝ) :
    deriv (fun t : ℝ =>
      hiddenExpansion (offBoundaryExampleH α ν s₀) (WithLp.toLp 2 ![t, x₁]) ^ 2) 0 ≠ 0 := by
  rw [deriv_hiddenExpansion_sq_offBoundaryExample_zero]
  have hν3 : ν ^ 3 ≠ 0 := pow_ne_zero 3 hν.ne'
  have hcosh : (Real.cosh (ν * s₀))⁻¹ ^ 4 ≠ 0 :=
    pow_ne_zero 4 (inv_ne_zero (Real.cosh_pos _).ne')
  have htanh : Real.tanh (ν * s₀) ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (Real.sinh_ne_zero.mpr (mul_ne_zero hν.ne' hs₀)) (Real.cosh_pos _).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hν3) hcosh) htanh

/-- Explicit numerical instantiation (`α = 1, ν = 2, s₀ = 1, γ = 1`) from Section 5.2: hidden
expansion at the boundary point `(0, 0)` is strictly smaller than at the off-boundary point
`(1, 0)`, even though task-visible expansion attains its global maximum at `(0, 0)`. -/
theorem hiddenExpansion_offBoundaryExample_boundary_lt_offBoundary :
    hiddenExpansion (offBoundaryExampleH 1 2 1) (WithLp.toLp 2 ![0, 0]) <
      hiddenExpansion (offBoundaryExampleH 1 2 1) (WithLp.toLp 2 ![1, 0]) := by
  have hsq0 : hiddenExpansion (offBoundaryExampleH 1 2 1) (WithLp.toLp 2 ![0, 0]) ^ 2 =
      1 + 4 * (Real.cosh 2)⁻¹ ^ 4 := by
    rw [hiddenExpansion_sq_offBoundaryExample]
    simp only [Matrix.cons_val_zero, mul_zero, Real.cosh_zero, inv_one, one_pow, mul_one,
      zero_sub, mul_neg, Real.cosh_neg]
    ring
  have hsq1 : hiddenExpansion (offBoundaryExampleH 1 2 1) (WithLp.toLp 2 ![1, 0]) ^ 2 =
      (Real.cosh 1)⁻¹ ^ 4 + 4 := by
    rw [hiddenExpansion_sq_offBoundaryExample]
    simp only [Matrix.cons_val_zero, mul_one, one_pow, sub_self, mul_zero, Real.cosh_zero,
      inv_one]
    ring
  have hcosh2 : 2 < Real.cosh 2 := by
    have hexp1 : 2 ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hexp2 : 4 ≤ Real.exp 2 := by
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-2 : ℝ)]
  have hinv2 : (Real.cosh 2)⁻¹ < 1 / 2 := by
    rw [inv_lt_comm₀ (Real.cosh_pos 2) (by norm_num)]
    linarith
  have hpow2 : (Real.cosh 2)⁻¹ ^ 4 < (1 / 2 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hinv2 (inv_nonneg.mpr (Real.cosh_pos 2).le) (by norm_num)
  have hcosh1_pos : 0 < (Real.cosh 1)⁻¹ ^ 4 :=
    pow_pos (inv_pos.mpr (Real.cosh_pos 1)) 4
  have hsq_lt : hiddenExpansion (offBoundaryExampleH 1 2 1) (WithLp.toLp 2 ![0, 0]) ^ 2 <
      hiddenExpansion (offBoundaryExampleH 1 2 1) (WithLp.toLp 2 ![1, 0]) ^ 2 := by
    rw [hsq0, hsq1]
    linarith
  exact (sq_lt_sq₀ (rawExpansion_nonneg _) (rawExpansion_nonneg _)).mp hsq_lt

end OffBoundaryExample

/-! ### Ridge transfer and geometry-aware fine-tuning (Sections 5.3–5.4 & Appendix E) -/

section RidgeTransferAndFineTuning

/-- Proposition 5.2 (`prop:task-aligned-localization`): if `Λ_H(x) < Λ_T(π(x))` and `Λ_H(x) > 0`,
then `Λ_H(x) < Λ_H(π(x))` and `λ_H(x) < λ_H(π(x))` for every hidden depth `K > 0`. -/
theorem prop_task_aligned_localization {d q K : ℕ} (hK : 0 < K)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin q))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d))
    (hpos : 0 < hiddenExpansion h x)
    (hlt : hiddenExpansion h x < taskVisibleExpansion h v (π x)) :
    hiddenExpansion h x < hiddenExpansion h (π x) ∧
      hiddenFTMLE K h x < hiddenFTMLE K h (π x) := by
  have hH : hiddenExpansion h x < hiddenExpansion h (π x) :=
    lt_of_lt_of_le hlt (taskVisibleExpansion_le_hiddenExpansion h v (π x))
  exact ⟨hH, ftmle_lt_ftmle_of_rawExpansion_lt hK hpos hH⟩

/-- Task-visible normal decay residual
`r_T(x) = [κ ‖x - π(x)‖² + log(Λ_T(x) / Λ_T(π(x)))]_+ / (κ ‖x - π(x)‖²)`
(`sec:fine-tuning`). -/
def taskVisibleResidual {d q : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin q))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (max (κ * ‖x - π x‖ ^ 2 +
    Real.log (taskVisibleExpansion h v x / taskVisibleExpansion h v (π x))) 0) /
    (κ * ‖x - π x‖ ^ 2)

/-- Nuisance expansion residual
`r_⊥(x) = ‖P_v D h_θ(x)‖_F² / (‖x - π(x)‖² Λ_T(x)²)` (`sec:fine-tuning`). -/
def nuisanceResidual {d q : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin q))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin d, ‖readoutOrthProj v (fderiv ℝ h x (EuclideanSpace.single i 1))‖ ^ 2) /
    (‖x - π x‖ ^ 2 * taskVisibleExpansion h v x ^ 2)

/-- Task-visible decay penalty `ℒ_T = |𝒳_O|⁻¹ ∑_{x ∈ 𝒳_O} r_T(x)²` (`sec:fine-tuning`). -/
def fineTuningTaskLoss {d q : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin q))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ : ℝ) (XO : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (1 / (XO.card : ℝ)) * ∑ x ∈ XO, taskVisibleResidual h v π κ x ^ 2

/-- Nuisance suppression penalty `ℒ_⊥ = |𝒳_O|⁻¹ ∑_{x ∈ 𝒳_O} r_⊥(x)` (`sec:fine-tuning`). -/
def fineTuningNuisanceLoss {d q : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin q))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (XO : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (1 / (XO.card : ℝ)) * ∑ x ∈ XO, nuisanceResidual h v π x

/-- Logit preservation penalty `ℒ_pres = |𝒳|⁻¹ ∑_{x ∈ 𝒳} (ℓ_θ(x) - ℓ_{θ₀}(x))²`
(`sec:fine-tuning`). -/
def fineTuningPreservationLoss {d : ℕ}
    (l l₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (1 / (X.card : ℝ)) * ∑ x ∈ X, (l x - l₀ x) ^ 2

/-- Combined geometry-aware fine-tuning objective
`ℒ_fine = ℒ_task + α_T ℒ_T + α_⊥ ℒ_⊥ + α_pres ℒ_pres` (`sec:fine-tuning`). -/
def fineTuningObjective {d q : ℕ}
    (taskLoss α_T α_perp α_pres : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin q))
    (l l₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ : ℝ) (XO X : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  taskLoss + α_T * fineTuningTaskLoss h v π κ XO +
    α_perp * fineTuningNuisanceLoss h v π XO +
    α_pres * fineTuningPreservationLoss l l₀ X

lemma taskVisibleResidual_nonneg {d q : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin q))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {κ : ℝ} (hκ : 0 ≤ κ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ taskVisibleResidual h v π κ x :=
  div_nonneg (le_max_right _ _) (mul_nonneg hκ (sq_nonneg _))

lemma nuisanceResidual_nonneg {d q : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin q))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ nuisanceResidual h v π x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma sqrt_one_add_le_exp_half (s : ℝ) :
    Real.sqrt (1 + s) ≤ Real.exp (s / 2) := by
  have h1 : 1 + s ≤ Real.exp (s / 2) ^ 2 := by
    calc 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
      _ = Real.exp (s / 2 + s / 2) := by ring_nf
      _ = Real.exp (s / 2) ^ 2 := by rw [Real.exp_add, sq]
  calc Real.sqrt (1 + s)
      ≤ Real.sqrt (Real.exp (s / 2) ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.exp (s / 2) := Real.sqrt_sq (Real.exp_pos _).le

/-- Theorem 5.3 (`thm:hidden-ridge`, Section 5.4 & Appendix E): uniform control of the
task-visible residual `r_T ≤ ε_T < 1` and nuisance residual `r_⊥ ≤ ε_⊥` on a tubular
neighborhood `𝒰_{ε₀} \ ℬ₀` under the rate condition `ε_⊥ / 2 < (1 - ε_T) κ` implies:
1. Strict normal decay `Λ_H(b + t n(b)) < Λ_H(b)` and `λ_H(b + t n(b)) < λ_H(b)` for all
   `b ∈ ℬ₀` and `0 < |t| < ε₀`.
2. Every `b ∈ ℬ₀` is a strict normal hidden-FTMLE maximum ridge along `n(b)`.
3. Boundary nuisance vanishing `P_v D h_θ(b) = 0` at every `b ∈ ℬ₀` where `D h_θ` is continuous. -/
theorem thm_hidden_ridge {d q K : ℕ} (hK : 0 < K)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    {v : EuclideanSpace ℝ (Fin q)} (hv : v ≠ 0)
    (B₀ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ε₀ κ ε_T ε_perp : ℝ}
    (hε₀ : 0 < ε₀) (hκ : 0 < κ)
    (hrate : ε_perp / 2 < (1 - ε_T) * κ)
    (hdist : ∀ b ∈ B₀, ∀ t : ℝ, |t| < ε₀ → ‖(b + t • n b) - b‖ = |t|)
    (hpos : ∀ b ∈ B₀, ∀ t : ℝ, |t| < ε₀ → 0 < taskVisibleExpansion h v (b + t • n b))
    (hrT : ∀ b ∈ B₀, ∀ t : ℝ, |t| < ε₀ → t ≠ 0 →
      taskVisibleResidual h v (fun _ => b) κ (b + t • n b) ≤ ε_T)
    (hr_perp : ∀ b ∈ B₀, ∀ t : ℝ, |t| < ε₀ → t ≠ 0 →
      nuisanceResidual h v (fun _ => b) (b + t • n b) ≤ ε_perp) :
    (∀ b ∈ B₀, ∀ t : ℝ, |t| < ε₀ → t ≠ 0 →
      hiddenExpansion h (b + t • n b) < hiddenExpansion h b ∧
        hiddenFTMLE K h (b + t • n b) < hiddenFTMLE K h b) ∧
      (∀ b ∈ B₀, IsStrictNormalFTMLEMax (hiddenFTMLE K h) b (n b)) ∧
      (∀ b ∈ B₀, ContinuousAt (fderiv ℝ h) b →
        (readoutOrthProj v).comp (fderiv ℝ h b) = 0) := by
  have hpointwise : ∀ b ∈ B₀, ∀ t : ℝ, |t| < ε₀ → t ≠ 0 →
      hiddenExpansion h (b + t • n b) < hiddenExpansion h b ∧
        hiddenFTMLE K h (b + t • n b) < hiddenFTMLE K h b := by
    intro b hb t htε ht0
    set x : EuclideanSpace ℝ (Fin d) := b + t • n b
    have hxb : ‖x - b‖ ^ 2 = t ^ 2 := by
      rw [hdist b hb t htε, sq_abs]
    have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
    have hκt_pos : 0 < κ * ‖x - b‖ ^ 2 := by
      rw [hxb]
      exact mul_pos hκ ht_sq_pos
    have hΛTx : 0 < taskVisibleExpansion h v x := hpos b hb t htε
    have hΛTb : 0 < taskVisibleExpansion h v b := by
      have h0 := hpos b hb 0 (by simpa using hε₀)
      simpa using h0
    have hlog_bound : Real.log (taskVisibleExpansion h v x / taskVisibleExpansion h v b) ≤
        -((1 - ε_T) * κ * t ^ 2) := by
      have hr := hrT b hb t htε ht0
      rw [taskVisibleResidual, div_le_iff₀ hκt_pos, hxb] at hr
      have hmax : κ * t ^ 2 +
          Real.log (taskVisibleExpansion h v x / taskVisibleExpansion h v b) ≤
          ε_T * (κ * t ^ 2) :=
        (le_max_left _ _).trans hr
      linarith
    have hΛT_decay : taskVisibleExpansion h v x ≤
        taskVisibleExpansion h v b * Real.exp (-((1 - ε_T) * κ * t ^ 2)) := by
      have hexp := Real.exp_le_exp.mpr hlog_bound
      rw [Real.exp_log (div_pos hΛTx hΛTb), div_le_iff₀ hΛTb] at hexp
      linarith
    have hFrob_bound :
        ∑ i : Fin d, ‖readoutOrthProj v (fderiv ℝ h x (EuclideanSpace.single i 1))‖ ^ 2 ≤
          taskVisibleExpansion h v x ^ 2 * (ε_perp * t ^ 2) := by
      have hrp := hr_perp b hb t htε ht0
      have hden_pos : 0 < ‖x - b‖ ^ 2 * taskVisibleExpansion h v x ^ 2 :=
        mul_pos (hxb ▸ ht_sq_pos) (sq_pos_of_pos hΛTx)
      rw [nuisanceResidual, div_le_iff₀ hden_pos, hxb] at hrp
      linarith
    have hH_le : hiddenExpansion h x ≤
        taskVisibleExpansion h v b *
          Real.exp (-(((1 - ε_T) * κ - ε_perp / 2) * t ^ 2)) := by
      have h1 := hiddenExpansion_le_sqrt_frobenius h hv x
      have h2 : taskVisibleExpansion h v x ^ 2 +
          ∑ i : Fin d, ‖readoutOrthProj v (fderiv ℝ h x (EuclideanSpace.single i 1))‖ ^ 2 ≤
          taskVisibleExpansion h v x ^ 2 * (1 + ε_perp * t ^ 2) := by
        linarith
      have h3 : Real.sqrt (taskVisibleExpansion h v x ^ 2 * (1 + ε_perp * t ^ 2)) =
          taskVisibleExpansion h v x * Real.sqrt (1 + ε_perp * t ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hΛTx.le]
      have h4 : Real.sqrt (1 + ε_perp * t ^ 2) ≤ Real.exp ((ε_perp * t ^ 2) / 2) :=
        sqrt_one_add_le_exp_half (ε_perp * t ^ 2)
      calc hiddenExpansion h x
          ≤ taskVisibleExpansion h v x * Real.sqrt (1 + ε_perp * t ^ 2) := by
            linarith [h1.trans (Real.sqrt_le_sqrt h2), h3]
        _ ≤ (taskVisibleExpansion h v b * Real.exp (-((1 - ε_T) * κ * t ^ 2))) *
              Real.exp ((ε_perp * t ^ 2) / 2) :=
            mul_le_mul hΛT_decay h4 (Real.sqrt_nonneg _)
              (mul_nonneg hΛTb.le (Real.exp_pos _).le)
        _ = taskVisibleExpansion h v b *
              Real.exp (-((1 - ε_T) * κ * t ^ 2) + (ε_perp * t ^ 2) / 2) := by
            rw [mul_assoc, ← Real.exp_add]
        _ = taskVisibleExpansion h v b *
              Real.exp (-(((1 - ε_T) * κ - ε_perp / 2) * t ^ 2)) := by
            ring_nf
    have hexp_lt : Real.exp (-(((1 - ε_T) * κ - ε_perp / 2) * t ^ 2)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have hpos_prod : 0 < ((1 - ε_T) * κ - ε_perp / 2) * t ^ 2 :=
        mul_pos (sub_pos.mpr hrate) ht_sq_pos
      linarith
    have hH_lt : hiddenExpansion h x < hiddenExpansion h b :=
      calc hiddenExpansion h x
          ≤ taskVisibleExpansion h v b *
              Real.exp (-(((1 - ε_T) * κ - ε_perp / 2) * t ^ 2)) := hH_le
        _ < taskVisibleExpansion h v b * 1 := mul_lt_mul_of_pos_left hexp_lt hΛTb
        _ = taskVisibleExpansion h v b := mul_one _
        _ ≤ hiddenExpansion h b := taskVisibleExpansion_le_hiddenExpansion h v b
    have hHx_pos : 0 < hiddenExpansion h x :=
      lt_of_lt_of_le hΛTx (taskVisibleExpansion_le_hiddenExpansion h v x)
    exact ⟨hH_lt, ftmle_lt_ftmle_of_rawExpansion_lt hK hHx_pos hH_lt⟩
  refine ⟨hpointwise, ?_, ?_⟩
  · intro b hb
    exact ⟨ε₀, hε₀, fun t ht ht0 => (hpointwise b hb t (abs_lt.mpr ht) ht0).2⟩
  · intro b hb hcont
    set g : ℝ → ℝ := fun t =>
      ∑ i : Fin d, ‖readoutOrthProj v (fderiv ℝ h (b + t • n b) (EuclideanSpace.single i 1))‖ ^ 2
    set rhs : ℝ → ℝ := fun t =>
      ε_perp * (t ^ 2 * taskVisibleExpansion h v (b + t • n b) ^ 2)
    have hline_cont : ContinuousAt (fun t : ℝ => b + t • n b) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hline_zero : b + (0 : ℝ) • n b = b := by simp
    have hcont' : ContinuousAt (fderiv ℝ h) (b + (0 : ℝ) • n b) := by
      simpa [hline_zero] using hcont
    have hfderiv_cont : ContinuousAt (fun t : ℝ => fderiv ℝ h (b + t • n b)) 0 :=
      ContinuousAt.comp (g := fderiv ℝ h) (f := fun t : ℝ => b + t • n b) hcont' hline_cont
    have hg_cont : ContinuousAt g 0 := by
      have hterm : ∀ i : Fin d, ContinuousAt
          (fun t : ℝ => ‖readoutOrthProj v (fderiv ℝ h (b + t • n b)
            (EuclideanSpace.single i 1))‖ ^ 2) 0 := by
        intro i
        have heval : ContinuousAt
            (fun t : ℝ => readoutOrthProj v (fderiv ℝ h (b + t • n b)
              (EuclideanSpace.single i 1))) 0 :=
          ((readoutOrthProj v).continuous.comp
            (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin q))
              (EuclideanSpace.single i 1)).continuous).continuousAt.comp hfderiv_cont
        exact (continuous_norm.pow 2).continuousAt.comp heval
      set S : Finset (Fin d) := Finset.univ
      change ContinuousAt (fun t : ℝ => ∑ i ∈ S,
        ‖readoutOrthProj v (fderiv ℝ h (b + t • n b) (EuclideanSpace.single i 1))‖ ^ 2) 0
      induction S using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert a s ha ih =>
        simpa [Finset.sum_insert ha] using (hterm a).fun_add ih
    have hrhs_cont : ContinuousAt rhs 0 := by
      have htv : ContinuousAt (fun t : ℝ => taskVisibleExpansion h v (b + t • n b)) 0 := by
        have heq : (fun t : ℝ => taskVisibleExpansion h v (b + t • n b)) =
            fun t : ℝ => ‖(innerSL ℝ (unitReadout v)).comp (fderiv ℝ h (b + t • n b))‖ :=
          funext fun t => taskVisibleExpansion_eq_opNorm h v _
        rw [heq]
        have hcomp_cont : Continuous
            (fun J : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin q) =>
              (innerSL ℝ (unitReadout v)).comp J) :=
          ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin q)) ℝ) (innerSL ℝ (unitReadout v))).continuous
        exact (continuous_norm.comp hcomp_cont).continuousAt.comp hfderiv_cont
      exact continuous_const.continuousAt.mul
        ((continuous_id.pow 2).continuousAt.mul (htv.pow 2))
    have hneBot : NeBot (nhdsWithin (0 : ℝ) ({0}ᶜ)) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_compl]
      simp
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) ({0}ᶜ), g t ≤ rhs t := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε₀] with t ht ht0
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have hxb : ‖(b + t • n b) - b‖ ^ 2 = t ^ 2 := by
        rw [hdist b hb t ht, sq_abs]
      have hden_pos : 0 < ‖(b + t • n b) - b‖ ^ 2 *
          taskVisibleExpansion h v (b + t • n b) ^ 2 :=
        mul_pos (hxb ▸ sq_pos_of_ne_zero ht0) (sq_pos_of_pos (hpos b hb t ht))
      have hrp := hr_perp b hb t ht ht0
      rw [nuisanceResidual, div_le_iff₀ hden_pos, hxb] at hrp
      exact hrp
    have hg0_le : g 0 ≤ 0 := by
      have hlim := le_of_tendsto_of_tendsto hg_cont.continuousWithinAt
        hrhs_cont.continuousWithinAt hev
      simpa [rhs] using hlim
    have hg0_eq : g 0 = 0 :=
      le_antisymm hg0_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hcols : ∀ i : Fin d,
        readoutOrthProj v (fderiv ℝ h b (EuclideanSpace.single i 1)) = 0 := by
      intro i
      have hsum0 : ∑ j : Fin d,
          ‖readoutOrthProj v (fderiv ℝ h b (EuclideanSpace.single j 1))‖ ^ 2 = 0 := by
        simpa [g] using hg0_eq
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at hsum0
      have hi := sq_eq_zero_iff.mp (hsum0 i (Finset.mem_univ i))
      exact norm_eq_zero.mp hi
    ext u i
    have hu_repr : u = ∑ j : Fin d, u j • EuclideanSpace.single j 1 := by
      ext k
      simp [EuclideanSpace.single, Pi.single_apply]
    have hlin : ((readoutOrthProj v).comp (fderiv ℝ h b)) u = 0 := by
      calc ((readoutOrthProj v).comp (fderiv ℝ h b)) u
          = ((readoutOrthProj v).comp (fderiv ℝ h b))
              (∑ j : Fin d, u j • EuclideanSpace.single j 1) := by rw [← hu_repr]
        _ = ∑ j : Fin d, u j • readoutOrthProj v (fderiv ℝ h b (EuclideanSpace.single j 1)) := by
              simp [map_sum, map_smul]
        _ = 0 := by simp [hcols]
    exact congr_arg (fun z : EuclideanSpace ℝ (Fin q) => z i) hlin

/-! ### Non-degenerate inhabited instance for Theorem 5.3 -/

/-- Concrete 2D hidden representation `h(x₁, x₂) = (tanh x₁, 0)` instantiating
`thm_hidden_ridge`. -/
def ridgeExampleH (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  offBoundaryExampleH 1 0 0 x

/-- Unit readout vector `v = (1, 0)` for `ridgeExampleH`. -/
def ridgeExampleReadout : EuclideanSpace ℝ (Fin 2) :=
  offBoundaryExampleReadout 1

/-- Linear decision boundary `ℬ₀ = {x ∈ ℝ² | x₁ = 0}` for `ridgeExampleH`. -/
def ridgeExampleBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 = 0}

/-- Unit normal field `n(b) = (1, 0)` along `ridgeExampleBoundary`. -/
def ridgeExampleNormal (_ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

private lemma one_add_sq_div_four_le_cosh (t : ℝ) : 1 + t ^ 2 / 4 ≤ Real.cosh t := by
  have hnonneg : ∀ s : ℝ, 0 ≤ s → 1 + s ^ 2 / 4 ≤ Real.cosh s := by
    intro s hs
    have h1 := Real.sum_le_exp_of_nonneg hs 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, div_one, zero_add, pow_one] at h1
    have h2 : -s + 1 ≤ Real.exp (-s) := Real.add_one_le_exp (-s)
    rw [Real.cosh_eq]
    linarith
  rcases le_total 0 t with ht | ht
  · exact hnonneg t ht
  · have h := hnonneg (-t) (neg_nonneg.mpr ht)
    rwa [neg_sq, Real.cosh_neg] at h

/-- Machine-checked joint satisfiability of all hypotheses of `thm_hidden_ridge` (together with
boundary continuity of `D h_θ`) on `ridgeExampleH` with `K = 1, ε₀ = 1, κ = 1, ε_T = 3/4,
ε_⊥ = 0`. -/
theorem thm_hidden_ridge_example_inhabited :
    (∀ b ∈ ridgeExampleBoundary, ∀ t : ℝ, |t| < 1 → t ≠ 0 →
      hiddenExpansion ridgeExampleH (b + t • ridgeExampleNormal b) <
          hiddenExpansion ridgeExampleH b ∧
        hiddenFTMLE 1 ridgeExampleH (b + t • ridgeExampleNormal b) <
          hiddenFTMLE 1 ridgeExampleH b) ∧
      (∀ b ∈ ridgeExampleBoundary,
        IsStrictNormalFTMLEMax (hiddenFTMLE 1 ridgeExampleH) b (ridgeExampleNormal b)) ∧
      (∀ b ∈ ridgeExampleBoundary,
        (readoutOrthProj ridgeExampleReadout).comp (fderiv ℝ ridgeExampleH b) = 0) := by
  have hv_ne : ridgeExampleReadout ≠ 0 := by
    intro h0
    have hval := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h0
    simp [ridgeExampleReadout, offBoundaryExampleReadout] at hval
  have hn_norm : ∀ b, ‖ridgeExampleNormal b‖ = 1 := by
    intro b
    have hsq : ‖ridgeExampleNormal b‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [ridgeExampleNormal, Fin.sum_univ_two]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hdist : ∀ b ∈ ridgeExampleBoundary, ∀ t : ℝ, |t| < 1 →
      ‖(b + t • ridgeExampleNormal b) - b‖ = |t| := by
    intro b _ t _
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hn_norm, mul_one]
  have htv_eval : ∀ b ∈ ridgeExampleBoundary, ∀ t : ℝ,
      taskVisibleExpansion ridgeExampleH ridgeExampleReadout (b + t • ridgeExampleNormal b) =
        (Real.cosh t)⁻¹ ^ 2 := by
    intro b hb t
    change taskVisibleExpansion (offBoundaryExampleH 1 0 0) (offBoundaryExampleReadout 1)
      (b + t • ridgeExampleNormal b) = (Real.cosh t)⁻¹ ^ 2
    rw [taskVisibleExpansion_offBoundaryExample zero_lt_one zero_lt_one]
    have hcoord : (b + t • ridgeExampleNormal b) 0 = t := by
      have hb0 : b 0 = 0 := hb
      simp [hb0, ridgeExampleNormal]
    rw [hcoord, one_mul, one_mul]
  have hpos : ∀ b ∈ ridgeExampleBoundary, ∀ t : ℝ, |t| < 1 →
      0 < taskVisibleExpansion ridgeExampleH ridgeExampleReadout
        (b + t • ridgeExampleNormal b) := by
    intro b hb t _
    rw [htv_eval b hb t]
    exact sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos t))
  have hrT : ∀ b ∈ ridgeExampleBoundary, ∀ t : ℝ, |t| < 1 → t ≠ 0 →
      taskVisibleResidual ridgeExampleH ridgeExampleReadout (fun _ => b) 1
        (b + t • ridgeExampleNormal b) ≤ 3 / 4 := by
    intro b hb t ht ht0
    have hxb : ‖(b + t • ridgeExampleNormal b) - b‖ ^ 2 = t ^ 2 := by
      rw [hdist b hb t ht, sq_abs]
    have htv_b : taskVisibleExpansion ridgeExampleH ridgeExampleReadout b = 1 := by
      simpa using htv_eval b hb 0
    have hcosh_lb : Real.exp (t ^ 2 / 8) ≤ Real.cosh t := by
      set u : ℝ := t ^ 2 / 8
      have hu_nn : 0 ≤ u := by positivity
      have ht_sq_lt : t ^ 2 < 1 := by
        have := (sq_lt_sq₀ (abs_nonneg t) zero_le_one).mpr ht
        simpa [sq_abs] using this
      have hu_lt : u < 1 / 8 := by dsimp [u]; linarith
      have h1u : 0 < 1 - u := by linarith
      have hexp_inv : Real.exp u ≤ (1 - u)⁻¹ := by
        rw [le_inv_comm₀ (Real.exp_pos u) h1u]
        have hneg := Real.add_one_le_exp (-u)
        rw [Real.exp_neg] at hneg
        linarith
      have hinv_le : (1 - u)⁻¹ ≤ 1 + 2 * u := by
        rw [inv_le_iff_one_le_mul₀ h1u]
        nlinarith
      have h12u : 1 + 2 * u = 1 + t ^ 2 / 4 := by dsimp [u]; ring
      linarith [one_add_sq_div_four_le_cosh t]
    have hlog_le : Real.log ((Real.cosh t)⁻¹ ^ 2) ≤ -(t ^ 2 / 4) := by
      rw [Real.log_pow, Real.log_inv]
      have hlog := Real.log_le_log (Real.exp_pos _) hcosh_lb
      rw [Real.log_exp] at hlog
      linarith
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
    rw [taskVisibleResidual, hxb, htv_eval b hb t, htv_b, div_one, one_mul, div_le_iff₀ ht2_pos]
    refine max_le ?_ (by positivity)
    linarith
  have hfderiv_eq : ∀ x, fderiv ℝ ridgeExampleH x =
      ContinuousLinearMap.smulRight
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (WithLp.toLp 2 ![(Real.cosh (x 0))⁻¹ ^ 2, 0]) := by
    intro x
    change fderiv ℝ (offBoundaryExampleH 1 0 0) x = _
    rw [fderiv_offBoundaryExampleH]
    simp
  have hr_perp : ∀ b ∈ ridgeExampleBoundary, ∀ t : ℝ, |t| < 1 → t ≠ 0 →
      nuisanceResidual ridgeExampleH ridgeExampleReadout (fun _ => b)
        (b + t • ridgeExampleNormal b) ≤ 0 := by
    intro b hb t ht ht0
    have hxb : ‖(b + t • ridgeExampleNormal b) - b‖ ^ 2 = t ^ 2 := by
      rw [hdist b hb t ht, sq_abs]
    have hden_pos : 0 < ‖(b + t • ridgeExampleNormal b) - b‖ ^ 2 *
        taskVisibleExpansion ridgeExampleH ridgeExampleReadout
          (b + t • ridgeExampleNormal b) ^ 2 :=
      mul_pos (hxb ▸ sq_pos_of_ne_zero ht0) (sq_pos_of_pos (hpos b hb t ht))
    rw [nuisanceResidual, div_le_iff₀ hden_pos, zero_mul]
    refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
    have hv_norm : ‖ridgeExampleReadout‖ = 1 := by
      have hsq : ‖ridgeExampleReadout‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [ridgeExampleReadout, offBoundaryExampleReadout, Fin.sum_univ_two]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have horth0 : readoutOrthProj ridgeExampleReadout
        (fderiv ℝ ridgeExampleH (b + t • ridgeExampleNormal b)
          (EuclideanSpace.single i 1)) = 0 := by
      rw [hfderiv_eq, readoutOrthProj_apply, unitReadout_apply, hv_norm]
      ext j
      fin_cases i <;> fin_cases j <;>
        simp [ridgeExampleReadout, offBoundaryExampleReadout,
          EuclideanSpace.inner_eq_star_dotProduct]
    rw [horth0, norm_zero, sq, mul_zero]
  obtain ⟨h1, h2, h3⟩ := thm_hidden_ridge Nat.zero_lt_one ridgeExampleH hv_ne
    ridgeExampleBoundary ridgeExampleNormal zero_lt_one zero_lt_one
    (by norm_num) hdist hpos hrT hr_perp
  refine ⟨h1, h2, fun b hb => h3 b hb ?_⟩
  rw [funext hfderiv_eq]
  have hvec_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) =>
      WithLp.toLp 2 ![(Real.cosh (x 0))⁻¹ ^ 2, 0] :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
    let e : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) =>
        WithLp.toLp 2 ![(Real.cosh (x 0))⁻¹ ^ 2, 0] :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
        e ∘ fun x => ![(Real.cosh (x 0))⁻¹ ^ 2, 0] := rfl
    rw [hfun]
    refine e.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact ((Real.continuous_cosh.comp
        (EuclideanSpace.proj (0 : Fin 2)).continuous).inv₀
          fun x => (Real.cosh_pos _).ne').pow 2
    · exact continuous_const
  have hsmul_cont : Continuous
      (fun w : EuclideanSpace ℝ (Fin 2) =>
        ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 2)) w) :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.proj (0 : Fin 2))).continuous
  exact (hsmul_cont.comp hvec_cont).continuousAt

end RidgeTransferAndFineTuning

end Papers.arxiv_2609_39190
