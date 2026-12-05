module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Xu, "From Weak Nonlinear Perturbation
   to the Homotopy Analysis Method: A Rigorous Derivation and Theoretical Unification",
   arXiv:2604.13063 (v1), https://arxiv.org/abs/2604.13063. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# Perturbation-Based Formulation and Algebraic Invariance

This module formalizes the perturbation-based homotopy formulation of nonlinear operator equations
on real normed spaces and Euclidean spatial domains `Ω : Set (EuclideanSpace ℝ (Fin n))` under
standard Lean axioms. Starting from an additive decomposition `F u = L u + N u - s` and bounded
continuous or real-analytic auxiliary multipliers `H`, we construct continuous linear multiplier
operators, establish scaling equivalences (both via unit multipliers in `↥Ω →ᵇ ℝ` and via the
real-analytic identity principle on preconnected open domains), derive the weak-nonlinear
perturbation family and parameterized homotopy operator, formalize reversible algebraic invariance
across all `ε ∈ ℝ`, and prove the small-parameter, local-boundedness, and Fréchet Taylor remainder
estimates.

## Main declarations

* `Papers.arxiv_2604_13063.auxMulCLM`, `Papers.arxiv_2604_13063.auxMulCLE`,
  `Papers.arxiv_2604_13063.scaledAuxCLE`: continuous linear operator `y ↦ H • y` and its
  continuous linear equivalences when `H : ↥Ω →ᵇ ℝ` is a unit and `h ≠ 0`, with `norm_auxMulCLM_le`,
  `auxMulCLM_mul`, `isInvertible_auxMulCLM_of_isUnit`, and `isInvertible_smul_auxMulCLM`.
* `Papers.arxiv_2604_13063.bcfOfAnalyticOnClosure`,
  `Papers.arxiv_2604_13063.isUnit_bcfOfAnalyticOnClosure_iff`,
  `Papers.arxiv_2604_13063.isUnit_bcfOfAnalyticOnClosure_of_forall_ne_zero`: restriction of a
  function real-analytic on `closure Ω` (for bounded `Ω`) to `↥Ω →ᵇ ℝ` and invertibility criterion.
* `Papers.arxiv_2604_13063.nonlinearOp`, `Papers.arxiv_2604_13063.scaled_eq_zero_iff`,
  `Papers.arxiv_2604_13063.scaled_nonlinearOp_eq_zero_iff`: decomposed nonlinear operator
  `L u + N u - s` and scaling equivalence under nonzero `h` and unit `H`.
* `Papers.arxiv_2604_13063.pointwise_scaled_eq_zero_iff_of_analyticOnNhd`,
  `Papers.arxiv_2604_13063.bcf_scaled_eq_zero_iff_of_analyticOnNhd`,
  `Papers.arxiv_2604_13063.exists_smooth_nonzero_mul_eq_zero_on_Ioo`: zero-locus equivalence on
  preconnected open domains via the real-analytic identity principle and `C^∞` counterexample.
* `Papers.arxiv_2604_13063.add_sub_scaled_linear`, `Papers.arxiv_2604_13063.weakPerturbOp`,
  `Papers.arxiv_2604_13063.linear_apply_eq_sub_of_map_eq_zero`,
  `Papers.arxiv_2604_13063.weakPerturbOp_eq_of_map_eq_zero`: linear-core identity, weak-nonlinear
  perturbation operator, and reference-solution deviation substitution.
* `Papers.arxiv_2604_13063.homotopyOp`, `Papers.arxiv_2604_13063.homotopyOp_eq_linear_eps`,
  `Papers.arxiv_2604_13063.homotopyOp_eq_weakPerturbOp_of_map_eq_zero`,
  `Papers.arxiv_2604_13063.homotopyOp_eq_zero_iff_eq_neg`: parameterized homotopy operator and
  its perturbation rearrangements.
* `Papers.arxiv_2604_13063.IsAlgebraicallyInvariant`,
  `Papers.arxiv_2604_13063.isAlgebraicallyInvariant_weakPerturbOp_homotopyOp`,
  `Papers.arxiv_2604_13063.isAlgebraicallyInvariant_homotopyOp_eq_neg`,
  `Papers.arxiv_2604_13063.not_forall_homotopyOp_eq_zero_iff_scaled_eq_zero`: global `ε`-wise
  invariance of reversible rearrangements versus single-endpoint (`ε = 1`) embedding.
* `Papers.arxiv_2604_13063.norm_perturbation_of_eq_zero`,
  `Papers.arxiv_2604_13063.norm_perturbation_of_eq_zero_of_nonneg`,
  `Papers.arxiv_2604_13063.norm_perturbation_lt_norm_linear`,
  `Papers.arxiv_2604_13063.norm_perturbation_core_le_on_ball`,
  `Papers.arxiv_2604_13063.optimalLinear_apply_sub`,
  `Papers.arxiv_2604_13063.taylor_residual_isBigO_sq`,
  `Papers.arxiv_2604_13063.unsubtracted_residual_isBigO_sq_iff`: perturbation norm bounds and
  quadratic Fréchet Taylor remainder around `u₀`.

## Source correspondence

* Section 2.1, `eq:sec2_1`: `nonlinearOp`, `nonlinearOp_eq_zero_iff` (`arXiv:2604.13063v1`).
* Section 2.1, `eq:sec2_2`: `scaled_eq_zero_iff`, `scaled_nonlinearOp_eq_zero_iff`,
  `pointwise_scaled_eq_zero_iff_of_analyticOnNhd`, `bcf_scaled_eq_zero_iff_of_analyticOnNhd`,
  `bcfOfAnalyticOnClosure`.
* Section 2.1, `eq:sec2_3`–`eq:sec2_7`, `HAMDeqs`: `add_sub_scaled_linear`, `weakPerturbOp`,
  `linear_apply_eq_sub_of_map_eq_zero`, `weakPerturbOp_eq_of_map_eq_zero`,
  `weakPerturbOp_eq_zero_iff_of_map_eq_zero`, `homotopyOp_eq_zero_iff_eq_neg`.
* Section 2.2, Conditions 2.1–2.3: `norm_perturbation_of_eq_zero_of_nonneg`,
  `norm_perturbation_lt_norm_linear`, `norm_perturbation_core_le_on_ball`,
  `optimalLinear_apply_sub`, `taylor_residual_isBigO_sq`, `unsubtracted_residual_isBigO_sq_iff`.
* Section 3.1, Definition 3.1, `eq:sec2_8`, and Section 3 homotopy operator:
  `IsAlgebraicallyInvariant`, `homotopyOp`, `isAlgebraicallyInvariant_weakPerturbOp_eq_neg`,
  `not_forall_homotopyOp_eq_zero_iff_scaled_eq_zero`.

## Formalization Notes

* **Section 2.2, Condition 2.3 (`arXiv:2604.13063v1`)**: Since `L_opt u₀ = 0` does not imply
  `F u₀ = 0`, the quadratic Taylor remainder holds for `F u - F u₀ - fderiv ℝ F u₀ (u - u₀)`
  (`taylor_residual_isBigO_sq`); omitting `- F u₀` holds iff `F u₀ = 0`
  (`unsubtracted_residual_isBigO_sq_iff`).
* **Section 3.1 (`eq:sec2_2` vs `eq:sec2_6`–`eq:sec2_8`, `arXiv:2604.13063v1`)**: Introducing `ε`
  in `eq:sec2_4` embeds `eq:sec2_2` at `ε = 1` (`not_forall_homotopyOp_eq_zero_iff_scaled_eq_zero`),
  whereas `eq:sec2_4`–`eq:sec2_8` are algebraically invariant across all `ε ∈ ℝ`
  (`isAlgebraicallyInvariant_weakPerturbOp_eq_neg`).
-/

public section

open Filter Asymptotics
open scoped Topology BoundedContinuousFunction ContDiff

namespace Papers.arxiv_2604_13063

/-! ### Auxiliary Multiplier Operators and Real-Analytic Domain Multipliers -/

section AuxMultipliers

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [Module (↥Ω →ᵇ ℝ) Y] [IsBoundedSMul (↥Ω →ᵇ ℝ) Y] [SMulCommClass ℝ (↥Ω →ᵇ ℝ) Y]

/-- Continuous `ℝ`-linear multiplier operator `y ↦ H • y` associated with a bounded continuous
auxiliary function `H : ↥Ω →ᵇ ℝ` acting on a normed `(↥Ω →ᵇ ℝ)`-module `Y`. -/
noncomputable def auxMulCLM (H : ↥Ω →ᵇ ℝ) : Y →L[ℝ] Y :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ H • y
      map_add' := fun y₁ y₂ ↦ smul_add H y₁ y₂
      map_smul' := fun c y ↦ by
        simp only [RingHom.id_apply]
        exact (smul_comm c H y).symm }
    ‖H‖
    (fun y ↦ norm_smul_le H y)

/-- Explicit `LinearMap.mkContinuous` characterization of `auxMulCLM`. -/
theorem auxMulCLM_def (H : ↥Ω →ᵇ ℝ) :
    auxMulCLM (Y := Y) H =
      LinearMap.mkContinuous
        { toFun := fun y ↦ H • y
          map_add' := fun y₁ y₂ ↦ smul_add H y₁ y₂
          map_smul' := fun c y ↦ (smul_comm c H y).symm }
        ‖H‖
        (fun y ↦ norm_smul_le H y) := by rfl

@[simp, grind =]
theorem auxMulCLM_apply (H : ↥Ω →ᵇ ℝ) (y : Y) : auxMulCLM H y = H • y := by rfl

@[simp, grind =]
theorem auxMulCLM_one : auxMulCLM (1 : ↥Ω →ᵇ ℝ) = ContinuousLinearMap.id ℝ Y := by ext y; simp

@[simp]
theorem auxMulCLM_zero : auxMulCLM (0 : ↥Ω →ᵇ ℝ) = (0 : Y →L[ℝ] Y) := by ext y; simp

/-- Multiplication of bounded continuous auxiliary functions corresponds to operator composition of
`auxMulCLM`. -/
theorem auxMulCLM_mul (H₁ H₂ : ↥Ω →ᵇ ℝ) :
    auxMulCLM (Y := Y) (H₁ * H₂) = (auxMulCLM H₁).comp (auxMulCLM H₂) := by
  ext y; simp [mul_smul]

/-- The operator norm of `auxMulCLM H` is bounded above by the supremum norm `‖H‖`. -/
theorem norm_auxMulCLM_le (H : ↥Ω →ᵇ ℝ) : ‖auxMulCLM (Y := Y) H‖ ≤ ‖H‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg H) _

/-- Continuous linear equivalence `y ↦ H • y` on `Y` induced by a unit `H : ↥Ω →ᵇ ℝ`, with inverse
given by action of `↑hH.unit⁻¹`. -/
noncomputable def auxMulCLE {H : ↥Ω →ᵇ ℝ} (hH : IsUnit H) : Y ≃L[ℝ] Y :=
  ContinuousLinearEquiv.equivOfInverse
    (auxMulCLM (Y := Y) H)
    (auxMulCLM (Y := Y) (↑hH.unit⁻¹ : ↥Ω →ᵇ ℝ))
    (fun y ↦ by simp [← mul_smul])
    (fun y ↦ by simp [← mul_smul])

/-- Characterization of `auxMulCLE` via `ContinuousLinearEquiv.equivOfInverse`. -/
theorem auxMulCLE_def {H : ↥Ω →ᵇ ℝ} (hH : IsUnit H) :
    auxMulCLE (Y := Y) hH =
      ContinuousLinearEquiv.equivOfInverse
        (auxMulCLM (Y := Y) H)
        (auxMulCLM (Y := Y) (↑hH.unit⁻¹ : ↥Ω →ᵇ ℝ))
        (fun y ↦ by simp [← mul_smul])
        (fun y ↦ by simp [← mul_smul]) := by rfl

@[simp, grind =]
theorem auxMulCLE_apply {H : ↥Ω →ᵇ ℝ} (hH : IsUnit H) (y : Y) : auxMulCLE hH y = H • y := by rfl

@[simp, grind =]
theorem auxMulCLE_symm_apply {H : ↥Ω →ᵇ ℝ} (hH : IsUnit H) (y : Y) :
    (auxMulCLE hH).symm y = (↑hH.unit⁻¹ : ↥Ω →ᵇ ℝ) • y := by rfl

@[simp]
theorem coe_auxMulCLE {H : ↥Ω →ᵇ ℝ} (hH : IsUnit H) :
    (auxMulCLE (Y := Y) hH : Y →L[ℝ] Y) = auxMulCLM H := by rfl

/-- Whenever `H : ↥Ω →ᵇ ℝ` is a unit, the multiplier operator `auxMulCLM H` is invertible as a
continuous linear map on `Y`. -/
theorem isInvertible_auxMulCLM_of_isUnit {H : ↥Ω →ᵇ ℝ} (hH : IsUnit H) :
    (auxMulCLM (Y := Y) H).IsInvertible :=
  ⟨auxMulCLE hH, rfl⟩

/-- Continuous linear equivalence `y ↦ h • (H • y)` induced by a nonzero convergence-control scalar
`h ≠ 0` and a unit auxiliary multiplier `H : ↥Ω →ᵇ ℝ`. -/
noncomputable def scaledAuxCLE {h : ℝ} (hh : h ≠ 0) {H : ↥Ω →ᵇ ℝ} (hH : IsUnit H) : Y ≃L[ℝ] Y :=
  (auxMulCLE (Y := Y) hH).trans (Units.mk0 h hh • ContinuousLinearEquiv.refl ℝ Y)

/-- Characterization of `scaledAuxCLE` as composition of `auxMulCLE` and scalar multiplication by
`Units.mk0 h hh`. -/
theorem scaledAuxCLE_def {h : ℝ} (hh : h ≠ 0) {H : ↥Ω →ᵇ ℝ} (hH : IsUnit H) :
    scaledAuxCLE (Y := Y) hh hH =
      (auxMulCLE (Y := Y) hH).trans (Units.mk0 h hh • ContinuousLinearEquiv.refl ℝ Y) := by rfl

@[simp, grind =]
theorem scaledAuxCLE_apply {h : ℝ} (hh : h ≠ 0) {H : ↥Ω →ᵇ ℝ} (hH : IsUnit H) (y : Y) :
    scaledAuxCLE hh hH y = h • (H • y) := by rfl

@[simp, grind =]
theorem scaledAuxCLE_symm_apply {h : ℝ} (hh : h ≠ 0) {H : ↥Ω →ᵇ ℝ} (hH : IsUnit H) (y : Y) :
    (scaledAuxCLE hh hH).symm y = h⁻¹ • ((↑hH.unit⁻¹ : ↥Ω →ᵇ ℝ) • y) := by
  exact smul_comm (↑hH.unit⁻¹ : ↥Ω →ᵇ ℝ) h⁻¹ y

@[simp]
theorem coe_scaledAuxCLE {h : ℝ} (hh : h ≠ 0) {H : ↥Ω →ᵇ ℝ} (hH : IsUnit H) :
    (scaledAuxCLE (Y := Y) hh hH : Y →L[ℝ] Y) = h • auxMulCLM H := by ext y; rfl

/-- For `h ≠ 0` and a unit `H : ↥Ω →ᵇ ℝ`, the scaled multiplier operator `h • auxMulCLM H` is
invertible on `Y`. -/
theorem isInvertible_smul_auxMulCLM {h : ℝ} (hh : h ≠ 0) {H : ↥Ω →ᵇ ℝ} (hH : IsUnit H) :
    (h • auxMulCLM (Y := Y) H).IsInvertible :=
  ⟨scaledAuxCLE hh hH, coe_scaledAuxCLE hh hH⟩

/-- Scaling an element `y : Y` by a nonzero scalar `h` and a unit multiplier `H` vanishes if and
only if `y = 0`. -/
theorem scaled_eq_zero_iff {h : ℝ} (hh : h ≠ 0) {H : ↥Ω →ᵇ ℝ} (hH : IsUnit H) (y : Y) :
    h • (H • y) = 0 ↔ y = 0 := by
  exact (scaledAuxCLE hh hH).map_eq_zero_iff

end AuxMultipliers

section AnalyticBoundedMultiplier

variable {n : ℕ}

/-- Restriction of a real-valued function `g` that is real-analytic on a neighborhood of
`closure Ω` (for a bounded Euclidean domain `Ω`) to a bounded continuous function `↥Ω →ᵇ ℝ`. -/
noncomputable def bcfOfAnalyticOnClosure {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : AnalyticOnNhd ℝ g (closure Ω)) : ↥Ω →ᵇ ℝ :=
  let hB := hΩ.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun r : ↥Ω ↦ g r.1)
    ((hg.continuousOn.mono subset_closure).comp_continuous continuous_subtype_val fun r ↦ r.2)
    (Classical.choose hB)
    (fun r ↦ Classical.choose_spec hB r.1 (subset_closure r.2))

/-- Explicit construction of `bcfOfAnalyticOnClosure` via
`BoundedContinuousFunction.ofNormedAddCommGroup`. -/
theorem bcfOfAnalyticOnClosure_def {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : AnalyticOnNhd ℝ g (closure Ω)) :
    (bcfOfAnalyticOnClosure hΩ hg : ↥Ω → ℝ) = fun r ↦ g r.1 := by rfl

@[simp, grind =]
theorem bcfOfAnalyticOnClosure_apply {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : AnalyticOnNhd ℝ g (closure Ω)) (r : ↥Ω) :
    bcfOfAnalyticOnClosure hΩ hg r = g r.1 := by rfl

/-- If `g` is real-analytic on a neighborhood of `closure Ω` for bounded `Ω` and vanishes nowhere
on `closure Ω`, then `bcfOfAnalyticOnClosure hΩ hg` is a unit in `↥Ω →ᵇ ℝ`. -/
theorem isUnit_bcfOfAnalyticOnClosure_of_forall_ne_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : AnalyticOnNhd ℝ g (closure Ω)) (hne : ∀ r ∈ closure Ω, g r ≠ 0) :
    IsUnit (bcfOfAnalyticOnClosure hΩ hg) := by
  have hcont_inv : ContinuousOn (fun x ↦ (g x)⁻¹) (closure Ω) := hg.continuousOn.inv₀ hne
  obtain ⟨C, hC⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hcont_inv
  let K : ↥Ω →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun r : ↥Ω ↦ (g r.1)⁻¹)
      ((hcont_inv.mono subset_closure).comp_continuous continuous_subtype_val fun r ↦ r.2)
      C
      (fun r ↦ hC r.1 (subset_closure r.2))
  refine isUnit_iff_exists_inv.mpr ⟨K, ?_⟩
  ext r
  exact mul_inv_cancel₀ (hne r.1 (subset_closure r.2))

/-- For a bounded domain `Ω` and a function `g` real-analytic on a neighborhood of `closure Ω`, the
restricted multiplier `bcfOfAnalyticOnClosure hΩ hg` is a unit in `↥Ω →ᵇ ℝ` if and only if `g` has
no zeros on `closure Ω`. -/
theorem isUnit_bcfOfAnalyticOnClosure_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : AnalyticOnNhd ℝ g (closure Ω)) :
    IsUnit (bcfOfAnalyticOnClosure hΩ hg) ↔ ∀ r ∈ closure Ω, g r ≠ 0 := by
  refine ⟨fun hU r hr hgr ↦ ?_, isUnit_bcfOfAnalyticOnClosure_of_forall_ne_zero hΩ hg⟩
  let K : ↥Ω →ᵇ ℝ := ↑hU.unit⁻¹
  have hmul : bcfOfAnalyticOnClosure hΩ hg * K = 1 := IsUnit.mul_val_inv hU
  have hcont : ContinuousAt (fun x ↦ ‖g x‖ * ‖K‖) r :=
    ((hg r hr).continuousAt.norm).mul continuousAt_const
  have hlim : ∀ᶠ x in 𝓝 r, ‖g x‖ * ‖K‖ < 1 := by
    refine hcont.eventually (gt_mem_nhds ?_)
    simp [hgr]
  obtain ⟨x, hx_lt, hxΩ⟩ := mem_closure_iff_nhds.mp hr {x | ‖g x‖ * ‖K‖ < 1} hlim
  have heval : g x * K ⟨x, hxΩ⟩ = 1 := by
    simpa using DFunLike.congr_fun hmul ⟨x, hxΩ⟩
  have hge : (1 : ℝ) ≤ ‖g x‖ * ‖K‖ := by
    calc
      (1 : ℝ) = ‖(1 : ℝ)‖ := by norm_num
      _ = ‖g x * K ⟨x, hxΩ⟩‖ := by rw [heval]
      _ = ‖g x‖ * ‖K ⟨x, hxΩ⟩‖ := norm_mul (g x) (K ⟨x, hxΩ⟩)
      _ ≤ ‖g x‖ * ‖K‖ :=
        mul_le_mul_of_nonneg_left (K.norm_coe_le_norm ⟨x, hxΩ⟩) (norm_nonneg (g x))
  exact not_lt_of_ge hge hx_lt

end AnalyticBoundedMultiplier

/-! ### Nonlinear System Operator and Scaling Equivalence -/

section NonlinearSystem

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Complete nonlinear system operator `F u = L u + N u - s` decomposed into a bounded linear part
`L : X →L[ℝ] Y`, a nonlinear part `N : X → Y`, and a source element `s : Y`. -/
def nonlinearOp (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u : X) : Y :=
  L u + N u - s

/-- Functional characterization of `nonlinearOp`. -/
theorem nonlinearOp_def (L : X →L[ℝ] Y) (N : X → Y) (s : Y) :
    nonlinearOp L N s = fun u ↦ L u + N u - s := by rfl

@[simp, grind =]
theorem nonlinearOp_apply (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u : X) :
    nonlinearOp L N s u = L u + N u - s := by rfl

/-- Vanishing of `nonlinearOp L N s u` is equivalent to `L u + N u = s`. -/
theorem nonlinearOp_eq_zero_iff (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u : X) :
    nonlinearOp L N s u = 0 ↔ L u + N u = s := sub_eq_zero

/-- For any nonzero scalar `h` and unit auxiliary multiplier `H : ↥Ω →ᵇ ℝ`, the scaled nonlinear
equation `h • (H • nonlinearOp L N s u) = 0` is equivalent to `nonlinearOp L N s u = 0`. -/
theorem scaled_nonlinearOp_eq_zero_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [Module (↥Ω →ᵇ ℝ) Y] [IsBoundedSMul (↥Ω →ᵇ ℝ) Y] [SMulCommClass ℝ (↥Ω →ᵇ ℝ) Y]
    {h : ℝ} (hh : h ≠ 0) {H : ↥Ω →ᵇ ℝ} (hH : IsUnit H)
    (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u : X) :
    h • (H • nonlinearOp L N s u) = 0 ↔ nonlinearOp L N s u = 0 :=
  scaled_eq_zero_iff hh hH (nonlinearOp L N s u)

end NonlinearSystem

section AnalyticIdentityEquivalence

/-- On a preconnected open Euclidean domain `Ω`, if `h ≠ 0` and `H` is real-analytic on `Ω` and
not identically zero on `Ω`, then for any continuous residual `f` on `Ω` the pointwise scaled
equation `∀ r ∈ Ω, h * H r * f r = 0` is equivalent to `∀ r ∈ Ω, f r = 0` by the identity
principle for real-analytic functions. -/
theorem pointwise_scaled_eq_zero_iff_of_analyticOnNhd {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {h : ℝ} (hh : h ≠ 0) {H : EuclideanSpace ℝ (Fin n) → ℝ} (hH_ana : AnalyticOnNhd ℝ H Ω)
    (hH_ne : ∃ r ∈ Ω, H r ≠ 0) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : ContinuousOn f Ω) :
    (∀ r ∈ Ω, h * H r * f r = 0) ↔ ∀ r ∈ Ω, f r = 0 := by
  refine ⟨fun hprod r₀ hr₀ ↦ ?_, fun hf r hr ↦ by rw [hf r hr, mul_zero]⟩
  by_contra hfr₀
  have hnhds_Ω : Ω ∈ 𝓝 r₀ := hΩ_open.mem_nhds hr₀
  have hnhds_f : ∀ᶠ x in 𝓝 r₀, f x ≠ 0 := (hf_cont.continuousAt hnhds_Ω).eventually_ne hfr₀
  have hHev : H =ᶠ[𝓝 r₀] 0 := by
    filter_upwards [hnhds_Ω, hnhds_f] with x hxΩ hfx
    rcases mul_eq_zero.mp (hprod x hxΩ) with hhH | hfx0
    · exact (mul_eq_zero.mp hhH).resolve_left hh
    · exact absurd hfx0 hfx
  obtain ⟨r₁, hr₁, hHr₁⟩ := hH_ne
  exact hHr₁ (hH_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_conn hr₀ hHev hr₁)

/-- Specialization of `pointwise_scaled_eq_zero_iff_of_analyticOnNhd` to elements `y : ↥Ω →ᵇ ℝ`:
pointwise vanishing `∀ r : ↥Ω, h * H r * y r = 0` against a nonzero real-analytic function `H` on
a preconnected open domain `Ω` holds if and only if `y = 0`, even when `H` has zeros in `Ω`. -/
theorem bcf_scaled_eq_zero_iff_of_analyticOnNhd {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {h : ℝ} (hh : h ≠ 0) {H : EuclideanSpace ℝ (Fin n) → ℝ} (hH_ana : AnalyticOnNhd ℝ H Ω)
    (hH_ne : ∃ r ∈ Ω, H r ≠ 0) (y : ↥Ω →ᵇ ℝ) :
    (∀ r : ↥Ω, h * H r.1 * y r = 0) ↔ y = 0 := by
  classical
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if hx : x ∈ Ω then y ⟨x, hx⟩ else 0
  have hrestrict : Ω.domRestrict f = y := by ext r; simp [f]
  have hf_cont : ContinuousOn f Ω := by
    rw [continuousOn_iff_continuous_domRestrict, hrestrict]; exact y.continuous
  calc
    (∀ r : ↥Ω, h * H r.1 * y r = 0) ↔ ∀ r ∈ Ω, h * H r * f r = 0 :=
      ⟨fun hy r hr ↦ by simpa [f, hr] using hy ⟨r, hr⟩, fun hf r ↦ by simpa [f] using hf r.1 r.2⟩
    _ ↔ ∀ r ∈ Ω, f r = 0 :=
      pointwise_scaled_eq_zero_iff_of_analyticOnNhd hΩ_open hΩ_conn hh hH_ana hH_ne hf_cont
    _ ↔ y = 0 :=
      ⟨fun hf ↦ by ext r; simpa [f] using hf r.1 r.2, by rintro rfl r _; simp [f]⟩

/-- Sharpness of real-analyticity for multiplier zero-locus equivalence: there exist `C^∞`-smooth
functions `H, f : ℝ → ℝ`, both nonzero on `Set.Ioo (-1) 1`, whose pointwise product vanishes
identically on `Set.Ioo (-1) 1`. -/
theorem exists_smooth_nonzero_mul_eq_zero_on_Ioo :
    ∃ H f : ℝ → ℝ, ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ f ∧
      (∃ x ∈ Set.Ioo (-1 : ℝ) 1, H x ≠ 0) ∧ (∃ x ∈ Set.Ioo (-1 : ℝ) 1, f x ≠ 0) ∧
      ∀ x ∈ Set.Ioo (-1 : ℝ) 1, H x * f x = 0 := by
  refine ⟨expNegInvGlue, fun x ↦ expNegInvGlue (-x), expNegInvGlue.contDiff,
    expNegInvGlue.contDiff.comp contDiff_neg,
    ⟨1 / 2, by norm_num, (expNegInvGlue.pos_of_pos (by norm_num)).ne'⟩,
    ⟨-(1 / 2), by norm_num, by simp⟩, ?_⟩
  intro x _; dsimp only
  rcases le_or_gt x 0 with hx | hx
  · rw [expNegInvGlue.zero_of_nonpos hx, zero_mul]
  · rw [expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr hx.le), mul_zero]

end AnalyticIdentityEquivalence

/-! ### Weak-Nonlinear Perturbation Equations, Homotopy Operator, and Algebraic Invariance -/

section PerturbationAndHomotopy

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Module (↥Ω →ᵇ ℝ) Y]

/-- Adding and subtracting the scaled linear reference term `h • (H • L_opt u)` leaves the scaled
nonlinear operator `h • (H • F u)` unchanged. -/
theorem add_sub_scaled_linear (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u : X) :
    h • (H • L_opt u) - h • (H • L_opt u) + h • (H • F u) = h • (H • F u) := by
  rw [sub_self, zero_add]

/-- Weak-nonlinear perturbation operator `L_opt u + ε • (h • (H • F u) - L_opt u)` decomposing the
system into an auxiliary linear core `L_opt u` and an `ε`-weighted nonlinear residual. -/
def weakPerturbOp (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) (ε : ℝ) (u : X) : Y :=
  L_opt u + ε • (h • (H • F u) - L_opt u)

/-- Functional characterization of `weakPerturbOp`. -/
theorem weakPerturbOp_def (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) :
    weakPerturbOp L_opt h H F = fun ε u ↦ L_opt u + ε • (h • (H • F u) - L_opt u) := by rfl

@[simp, grind =]
theorem weakPerturbOp_apply (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y)
    (ε : ℝ) (u : X) :
    weakPerturbOp L_opt h H F ε u = L_opt u + ε • (h • (H • F u) - L_opt u) := by rfl

/-- At `ε = 0`, `weakPerturbOp` reduces to the linear core `L_opt u`. -/
theorem weakPerturbOp_zero_left (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u : X) :
    weakPerturbOp L_opt h H F 0 u = L_opt u := by simp

/-- At `ε = 1`, `weakPerturbOp` reduces to the scaled nonlinear operator `h • (H • F u)`. -/
theorem weakPerturbOp_one_left (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u : X) :
    weakPerturbOp L_opt h H F 1 u = h • (H • F u) := by simp

/-- When `u₀` solves the homogeneous reference equation `L_opt u₀ = 0`, `L_opt u` depends only on
the deviation `v = u - u₀`. -/
theorem linear_apply_eq_sub_of_map_eq_zero (L_opt : X →L[ℝ] Y) {u₀ : X} (hu₀ : L_opt u₀ = 0)
    (u : X) : L_opt u = L_opt (u - u₀) := by
  rw [map_sub, hu₀, sub_zero]

/-- Under `L_opt u₀ = 0`, `weakPerturbOp` rewrites in terms of the deviation `u - u₀` inside both
linear occurrences. -/
theorem weakPerturbOp_eq_of_map_eq_zero (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y)
    {u₀ : X} (hu₀ : L_opt u₀ = 0) (ε : ℝ) (u : X) :
    weakPerturbOp L_opt h H F ε u =
      L_opt (u - u₀) + ε • (h • (H • F u) - L_opt (u - u₀)) := by
  rw [weakPerturbOp_apply, linear_apply_eq_sub_of_map_eq_zero L_opt hu₀ u]

/-- Parameterized homotopy operator `(ε, u) ↦ (1 - ε) • L_opt (u - u₀) + (ε * h) • (H • F u)`
interpolating between the linear reference equation `L_opt (u - u₀) = 0` at `ε = 0` and the scaled
nonlinear equation `h • (H • F u) = 0` at `ε = 1`. -/
def homotopyOp (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u₀ : X)
    (p : ℝ × X) : Y :=
  (1 - p.1) • L_opt (p.2 - u₀) + (p.1 * h) • (H • F p.2)

/-- Functional characterization of `homotopyOp`. -/
theorem homotopyOp_def (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u₀ : X) :
    homotopyOp L_opt h H F u₀ =
      fun p ↦ (1 - p.1) • L_opt (p.2 - u₀) + (p.1 * h) • (H • F p.2) := by rfl

@[simp, grind =]
theorem homotopyOp_apply (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u₀ : X)
    (p : ℝ × X) :
    homotopyOp L_opt h H F u₀ p =
      (1 - p.1) • L_opt (p.2 - u₀) + (p.1 * h) • (H • F p.2) := by rfl

/-- At the initial parameter `ε = 0`, `homotopyOp` evaluates to `L_opt (u - u₀)`. -/
theorem homotopyOp_zero_left (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y)
    (u₀ u : X) : homotopyOp L_opt h H F u₀ (0, u) = L_opt (u - u₀) := by simp

/-- At the target parameter `ε = 1`, `homotopyOp` evaluates to `h • (H • F u)`. -/
theorem homotopyOp_one_left (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y)
    (u₀ u : X) : homotopyOp L_opt h H F u₀ (1, u) = h • (H • F u) := by simp

/-- The linear reference pair `(0, u₀)` is an exact root of `homotopyOp`. -/
theorem homotopyOp_zero_u0 (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u₀ : X) :
    homotopyOp L_opt h H F u₀ (0, u₀) = 0 := by simp

/-- Linear-in-`ε` decomposition of `homotopyOp` into reference core plus `ε`-scaled residual. -/
theorem homotopyOp_eq_linear_eps (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y)
    (u₀ : X) (ε : ℝ) (u : X) :
    homotopyOp L_opt h H F u₀ (ε, u) =
      L_opt (u - u₀) + ε • (h • (H • F u) - L_opt (u - u₀)) := by
  rw [homotopyOp_apply, sub_smul, one_smul, smul_sub, mul_smul]; abel

/-- Whenever `L_opt u₀ = 0`, `homotopyOp L_opt h H F u₀ (ε, u)` coincides identically with
`weakPerturbOp L_opt h H F ε u` for all `ε : ℝ` and `u : X`. -/
theorem homotopyOp_eq_weakPerturbOp_of_map_eq_zero (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ)
    (F : X → Y) {u₀ : X} (hu₀ : L_opt u₀ = 0) (ε : ℝ) (u : X) :
    homotopyOp L_opt h H F u₀ (ε, u) = weakPerturbOp L_opt h H F ε u := by
  rw [homotopyOp_eq_linear_eps, weakPerturbOp_eq_of_map_eq_zero L_opt h H F hu₀]

/-- Equivalence between `homotopyOp L_opt h H F u₀ (ε, u) = 0` and the balanced deformation form
`(1 - ε) • L_opt (u - u₀) = -(ε * h) • (H • F u)`. -/
theorem homotopyOp_eq_zero_iff_eq_neg (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y)
    (u₀ : X) (ε : ℝ) (u : X) :
    homotopyOp L_opt h H F u₀ (ε, u) = 0 ↔
      (1 - ε) • L_opt (u - u₀) = -(ε * h) • (H • F u) := by
  rw [homotopyOp_apply, add_eq_zero_iff_eq_neg, neg_smul]

/-- Under `L_opt u₀ = 0`, vanishing of `weakPerturbOp` is equivalent for every `ε : ℝ` to the
balanced deformation equation `(1 - ε) • L_opt (u - u₀) = -(ε * h) • (H • F u)`. -/
theorem weakPerturbOp_eq_zero_iff_of_map_eq_zero (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ)
    (F : X → Y) {u₀ : X} (hu₀ : L_opt u₀ = 0) (ε : ℝ) (u : X) :
    weakPerturbOp L_opt h H F ε u = 0 ↔
      (1 - ε) • L_opt (u - u₀) = -(ε * h) • (H • F u) := by
  rw [← homotopyOp_eq_weakPerturbOp_of_map_eq_zero L_opt h H F hu₀,
    homotopyOp_eq_zero_iff_eq_neg]

end PerturbationAndHomotopy

section AlgebraicInvariance

/-- Two `ε`-parameterized operator equations `P, Q : ℝ → X → Prop` are algebraically invariant if
they have identical solution sets for every parameter value `ε : ℝ` and state `u : X`. -/
def IsAlgebraicallyInvariant {X : Type*} (P Q : ℝ → X → Prop) : Prop :=
  ∀ ε u, P ε u ↔ Q ε u

/-- Unfolding characterization of `IsAlgebraicallyInvariant`. -/
theorem isAlgebraicallyInvariant_def {X : Type*} (P Q : ℝ → X → Prop) :
    IsAlgebraicallyInvariant P Q = (∀ ε u, P ε u ↔ Q ε u) := by rfl

@[simp, grind =]
theorem isAlgebraicallyInvariant_iff {X : Type*} {P Q : ℝ → X → Prop} :
    IsAlgebraicallyInvariant P Q ↔ ∀ ε u, P ε u ↔ Q ε u := by rfl

/-- Reflexivity of `IsAlgebraicallyInvariant`. -/
theorem IsAlgebraicallyInvariant.refl {X : Type*} (P : ℝ → X → Prop) :
    IsAlgebraicallyInvariant P P := fun _ _ ↦ Iff.rfl

/-- Symmetry of `IsAlgebraicallyInvariant`. -/
theorem IsAlgebraicallyInvariant.symm {X : Type*} {P Q : ℝ → X → Prop}
    (h : IsAlgebraicallyInvariant P Q) : IsAlgebraicallyInvariant Q P :=
  fun ε u ↦ (h ε u).symm

/-- Transitivity of `IsAlgebraicallyInvariant`. -/
theorem IsAlgebraicallyInvariant.trans {X : Type*} {P Q R : ℝ → X → Prop}
    (h₁ : IsAlgebraicallyInvariant P Q) (h₂ : IsAlgebraicallyInvariant Q R) :
    IsAlgebraicallyInvariant P R :=
  fun ε u ↦ (h₁ ε u).trans (h₂ ε u)

section InvarianceCertificates

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Module (↥Ω →ᵇ ℝ) Y]

/-- Algebraic invariance across all `ε : ℝ` between `weakPerturbOp = 0` and its deviation form
when `L_opt u₀ = 0`. -/
theorem isAlgebraicallyInvariant_weakPerturbOp_deviation (L_opt : X →L[ℝ] Y) (h : ℝ)
    (H : ↥Ω →ᵇ ℝ) (F : X → Y) {u₀ : X} (hu₀ : L_opt u₀ = 0) :
    IsAlgebraicallyInvariant (fun ε u ↦ weakPerturbOp L_opt h H F ε u = 0)
      (fun ε u ↦ L_opt (u - u₀) + ε • (h • (H • F u) - L_opt (u - u₀)) = 0) :=
  fun ε u ↦ by dsimp only; rw [weakPerturbOp_eq_of_map_eq_zero L_opt h H F hu₀ ε u]

/-- Algebraic invariance across all `ε : ℝ` between `weakPerturbOp = 0` and `homotopyOp = 0` when
`L_opt u₀ = 0`. -/
theorem isAlgebraicallyInvariant_weakPerturbOp_homotopyOp (L_opt : X →L[ℝ] Y) (h : ℝ)
    (H : ↥Ω →ᵇ ℝ) (F : X → Y) {u₀ : X} (hu₀ : L_opt u₀ = 0) :
    IsAlgebraicallyInvariant (fun ε u ↦ weakPerturbOp L_opt h H F ε u = 0)
      (fun ε u ↦ homotopyOp L_opt h H F u₀ (ε, u) = 0) :=
  fun ε u ↦ by dsimp only; rw [homotopyOp_eq_weakPerturbOp_of_map_eq_zero L_opt h H F hu₀ ε u]

/-- Algebraic invariance across all `ε : ℝ` between `homotopyOp = 0` and the balanced deformation
equation `(1 - ε) • L_opt (u - u₀) = -(ε * h) • (H • F u)`. -/
theorem isAlgebraicallyInvariant_homotopyOp_eq_neg (L_opt : X →L[ℝ] Y) (h : ℝ)
    (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u₀ : X) :
    IsAlgebraicallyInvariant (fun ε u ↦ homotopyOp L_opt h H F u₀ (ε, u) = 0)
      (fun ε u ↦ (1 - ε) • L_opt (u - u₀) = -(ε * h) • (H • F u)) :=
  fun ε u ↦ homotopyOp_eq_zero_iff_eq_neg L_opt h H F u₀ ε u

/-- Algebraic invariance across all `ε : ℝ` between `weakPerturbOp = 0` and the balanced
deformation equation `(1 - ε) • L_opt (u - u₀) = -(ε * h) • (H • F u)` when `L_opt u₀ = 0`. -/
theorem isAlgebraicallyInvariant_weakPerturbOp_eq_neg (L_opt : X →L[ℝ] Y) (h : ℝ)
    (H : ↥Ω →ᵇ ℝ) (F : X → Y) {u₀ : X} (hu₀ : L_opt u₀ = 0) :
    IsAlgebraicallyInvariant (fun ε u ↦ weakPerturbOp L_opt h H F ε u = 0)
      (fun ε u ↦ (1 - ε) • L_opt (u - u₀) = -(ε * h) • (H • F u)) :=
  (isAlgebraicallyInvariant_weakPerturbOp_homotopyOp L_opt h H F hu₀).trans
    (isAlgebraicallyInvariant_homotopyOp_eq_neg L_opt h H F u₀)

/-- Unlike the rearrangements for `ε`-dependent perturbation equations, `homotopyOp = 0` is not
equivalent for all `ε : ℝ` to the unparameterized scaled equation `h • (H • F u) = 0` whenever a
solution `F u = 0` differs from the linear reference state in the sense `L_opt (u - u₀) ≠ 0`:
evaluating at `ε = 0` yields `L_opt (u - u₀) = 0`, a contradiction. -/
theorem not_forall_homotopyOp_eq_zero_iff_scaled_eq_zero (L_opt : X →L[ℝ] Y) (h : ℝ)
    (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u₀ u : X) (hL : L_opt (u - u₀) ≠ 0) (hF : F u = 0) :
    ¬ ∀ ε : ℝ, (homotopyOp L_opt h H F u₀ (ε, u) = 0 ↔ h • (H • F u) = 0) := by
  intro hall
  exact hL (homotopyOp_zero_left L_opt h H F u₀ u ▸ (hall 0).mpr (by simp [hF]))

end InvarianceCertificates

end AlgebraicInvariance

/-! ### Validity Conditions for Weak Nonlinearity -/

section ValidityConditions

section SmallParameter

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Module (↥Ω →ᵇ ℝ) Y]

/-- At an exact solution `F u = 0`, the norm of the perturbation term
`ε • (h • (H • F u) - L_opt u)` simplifies to `|ε| * ‖L_opt u‖`. -/
theorem norm_perturbation_of_eq_zero (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ)
    {F : X → Y} {u : X} (hF : F u = 0) (ε : ℝ) :
    ‖ε • (h • (H • F u) - L_opt u)‖ = |ε| * ‖L_opt u‖ := by
  rw [hF, smul_zero, smul_zero, zero_sub, smul_neg, norm_neg, norm_smul, Real.norm_eq_abs]

/-- At an exact solution `F u = 0` with nonnegative parameter `0 ≤ ε`, the norm of the
perturbation term equals `ε * ‖L_opt u‖`. -/
theorem norm_perturbation_of_eq_zero_of_nonneg (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ)
    {F : X → Y} {u : X} (hF : F u = 0) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖ε • (h • (H • F u) - L_opt u)‖ = ε * ‖L_opt u‖ := by
  rw [norm_perturbation_of_eq_zero L_opt h H hF ε, abs_of_nonneg hε]

/-- At an exact solution `F u = 0` with `0 ≤ ε < 1` and `L_opt u ≠ 0`, the perturbation term has
strictly smaller norm than the linear core `L_opt u`. -/
theorem norm_perturbation_lt_norm_linear (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ)
    {F : X → Y} {u : X} (hF : F u = 0) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hL : L_opt u ≠ 0) :
    ‖ε • (h • (H • F u) - L_opt u)‖ < ‖L_opt u‖ := by
  rw [norm_perturbation_of_eq_zero_of_nonneg L_opt h H hF hε₀]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hL) hε₁

end SmallParameter

section BoundedNonlinearity

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [Module (↥Ω →ᵇ ℝ) Y] [IsBoundedSMul (↥Ω →ᵇ ℝ) Y]

/-- If `0 ≤ r` and `F` is bounded by `M` on the open ball `Metric.ball u₀ r`, then for every
`u ∈ Metric.ball u₀ r` the unscaled perturbation core `h • (H • F u) - L_opt u` satisfies
`‖h • (H • F u) - L_opt u‖ ≤ |h| * ‖H‖ * M + ‖L_opt‖ * (‖u₀‖ + r)`. -/
theorem norm_perturbation_core_le_on_ball (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ)
    {F : X → Y} {u₀ : X} {r M : ℝ} (hr : 0 ≤ r) (hF : ∀ u ∈ Metric.ball u₀ r, ‖F u‖ ≤ M) :
    ∀ u ∈ Metric.ball u₀ r,
      ‖h • (H • F u) - L_opt u‖ ≤ |h| * ‖H‖ * M + ‖L_opt‖ * (‖u₀‖ + r) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · intro u hu
    have hu_norm : ‖u‖ ≤ ‖u₀‖ + r := by
      have hdist : ‖u - u₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hu
      calc
        ‖u‖ = ‖u₀ + (u - u₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖u₀‖ + ‖u - u₀‖ := norm_add_le u₀ (u - u₀)
        _ ≤ ‖u₀‖ + r := add_le_add_right hdist.le ‖u₀‖
    have h1 : ‖h • (H • F u)‖ ≤ |h| * ‖H‖ * M := by
      calc
        ‖h • (H • F u)‖ = |h| * ‖H • F u‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |h| * (‖H‖ * ‖F u‖) := mul_le_mul_of_nonneg_left (norm_smul_le H (F u)) (abs_nonneg h)
        _ ≤ |h| * (‖H‖ * M) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hF u hu) (norm_nonneg H)) (abs_nonneg h)
        _ = |h| * ‖H‖ * M := (mul_assoc |h| ‖H‖ M).symm
    have h2 : ‖L_opt u‖ ≤ ‖L_opt‖ * (‖u₀‖ + r) :=
      (L_opt.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu_norm (norm_nonneg L_opt))
    exact (norm_sub_le (h • (H • F u)) (L_opt u)).trans (add_le_add h1 h2)

end BoundedNonlinearity

section OptimalLinearApproximation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- When the auxiliary linear operator is chosen as the Fréchet derivative `L_opt = fderiv ℝ F u₀`,
its action on the deviation `u - u₀` equals `fderiv ℝ F u₀ (u - u₀)`. -/
theorem optimalLinear_apply_sub {F : X → Y} {u₀ : X} {L_opt : X →L[ℝ] Y}
    (hL : L_opt = fderiv ℝ F u₀) (u : X) :
    L_opt (u - u₀) = fderiv ℝ F u₀ (u - u₀) := by
  rw [hL]

/-- First-order Taylor remainder estimate with quadratic error: if `F : X → Y` is `C²` at `u₀`,
then the full linearization residual `F u - F u₀ - fderiv ℝ F u₀ (u - u₀)` is `O(‖u - u₀‖ ^ 2)` as
`u → u₀`. -/
theorem taylor_residual_isBigO_sq {F : X → Y} {u₀ : X} (hf : ContDiffAt ℝ 2 F u₀) :
    (fun u ↦ F u - F u₀ - fderiv ℝ F u₀ (u - u₀)) =O[𝓝 u₀] (fun u ↦ ‖u - u₀‖ ^ 2) := by
  have hev : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ 2 F u := hf.eventually (by simp)
  have hf'_lip : (fun u ↦ fderiv ℝ F u - fderiv ℝ F u₀) =O[𝓝 u₀] (fun u ↦ u - u₀) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).isBigO_sub
  let g : X → Y := fun u ↦ F u - F u₀ - fderiv ℝ F u₀ (u - u₀)
  have hg' : ∀ᶠ u in 𝓝 u₀, HasFDerivAt g (fderiv ℝ F u - fderiv ℝ F u₀) u := by
    filter_upwards [hev] with u hu
    have hF_u : HasFDerivAt (fun v ↦ F v - F u₀) (fderiv ℝ F u) u :=
      ((hu.differentiableAt (by norm_num)).hasFDerivAt).sub_const (F u₀)
    have hL_u : HasFDerivAt (fun v ↦ fderiv ℝ F u₀ (v - u₀)) (fderiv ℝ F u₀) u :=
      ((fderiv ℝ F u₀).hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const u₀)).congr_fderiv
        (ContinuousLinearMap.comp_id _)
    exact hF_u.sub hL_u
  have hg_rpow : g =O[𝓝 u₀] (fun u ↦ ‖u - u₀‖ ^ ((1 : ℝ) + 1)) := by
    refine isBigO_norm_rpow_add_one_of_fderiv_of_apply_eq_zero zero_le_one
      (hg'.mono fun u hu ↦ hu.differentiableAt) ?_ (by simp [g])
    refine (hf'_lip.congr' (hg'.mono fun u hu ↦ hu.fderiv.symm) EventuallyEq.rfl).trans ?_
    simpa using (isBigO_refl (fun u : X ↦ u - u₀) (𝓝 u₀)).norm_right
  exact hg_rpow.congr' EventuallyEq.rfl (.of_forall fun u ↦ by norm_num)

/-- For `F` of class `C²` at `u₀`, the unsubtracted difference `F u - fderiv ℝ F u₀ (u - u₀)` is
`O(‖u - u₀‖ ^ 2)` near `u₀` if and only if `u₀` is itself a root `F u₀ = 0`. -/
theorem unsubtracted_residual_isBigO_sq_iff {F : X → Y} {u₀ : X} (hf : ContDiffAt ℝ 2 F u₀) :
    ((fun u ↦ F u - fderiv ℝ F u₀ (u - u₀)) =O[𝓝 u₀] (fun u ↦ ‖u - u₀‖ ^ 2)) ↔ F u₀ = 0 := by
  constructor
  · intro hO
    obtain ⟨C, hC⟩ := hO.bound
    have hself := hC.self_of_nhds
    simp only [sub_self, map_zero, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero] at hself
    exact norm_le_zero_iff.mp hself
  · intro hF₀
    simpa [hF₀] using taylor_residual_isBigO_sq hf

end OptimalLinearApproximation

end ValidityConditions

end Papers.arxiv_2604_13063
