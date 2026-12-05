module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleonora Agostinelli, Keith L. Chambers,
   Helen M. Byrne, Mohit P. Dalwadi, "A multiscale discrete-to-continuum framework for
   structured population models", arXiv:2603.15217 (v3), https://arxiv.org/abs/2603.15217.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.OuterMultiscale
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicAdvection
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2603_15217.LinearStructuredModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 4 (Part I): Outer Two-Scale Asymptotics, Endpoint Boundary Layers & Stagnation Point

Formalization of the outer multiple-scales analysis, discrete endpoint boundary layers, effective
Dirichlet boundary conditions, and interior stagnation-point uniqueness from Section 3 and
Subsections 4.1–4.5 of Agostinelli, Chambers, Byrne, and Dalwadi (`arXiv:2603.15217v3`):

1. **Outer regions (`\label{sec:outer regions}`)**: defines the outer advection velocity
   `outerAdvectionVel` (`K(s, t) = k^+(s, t) - k^-(s, t)`) and the hyperbolic outer advection PDE
   predicate `IsOuterAdvectionSol` governing outer regions `O1` (`0 < s < ℓ(t)`), `O2`
   (`ℓ(t) < s < r(t)`), and `O3` (`r(t) < s < 1`) (Fig. 4a), establishes the literal flux-form
   equivalence `isOuterAdvectionSol_iff_vel` (`∂_t u + ∂_s(K u) = -β u`), bridges the interior
   discrete structured population field to `NumericalAnalysis.fluxAdvDiffOp`
   (`structuredPopField_interior_eq_fluxAdvDiffOp`), proves leading-order short-scale independence
   under boundedness (`outer_leading_order_discrete_independence`), establishes the periodic
   solvability equivalence for the `O(ε)` corrector (`outer_order_eps_solvability_iff_pde`), proves
   the `O(ε)` discrete flux residual bound (`outer_twoScale_discrete_residual_le`), and derives
   transport along outer characteristic curves (`outer_characteristic_transport`).
2. **Endpoint boundary layers, effective boundary conditions, and stagnation point
   (`\label{sec:left_BL}`–`\label{sec:effective BCs}`)**: proves asymptotic smallness `o(1)` of
   sampled transition rates near their vanishing endpoints (`tendsto_endpoint_rate_zero_left`,
   `tendsto_endpoint_rate_zero_right`), defines effective Dirichlet boundary values
   `leftBoundaryValue` and `rightBoundaryValue`, proves leading-order discrete boundary-layer
   constancy (`left_boundary_layer_leading_order`, `right_boundary_layer_leading_order`) and `O(ε)`
   endpoint discrete flux residuals (`left_boundary_layer_residual_le`,
   `right_boundary_layer_residual_le`), defines initial-boundary discontinuity predicates
   (`HasEndpointDiscontinuity`, `HasRightEndpointDiscontinuity`) together with their `ε⁻¹`
   discrete initial-data rescaling equivalences (`hasEndpointDiscontinuity_iff_scaled`,
   `hasRightEndpointDiscontinuity_iff_scaled`), proves strict monotonicity of `outerAdvectionVel`
   under `∂K / ∂s < 0` (`outerAdvectionVel_strictAnti_of_deriv_neg`), and proves existence and
   uniqueness of the interior stagnation point (`existsUnique_stagnationPoint`,
   `existsUnique_stagnationPoint_vel`).

## Main declarations

* Outer region: `outerAdvectionVel`, `outerAdvectionVel_def`, `outerAdvectionVel_apply`,
  `IsOuterAdvectionSol`, `isOuterAdvectionSol_def`, `isOuterAdvectionSol_iff`,
  `isOuterAdvectionSol_iff_vel`, `structuredPopField_interior_eq_fluxAdvDiffOp`,
  `outer_leading_order_discrete_independence`, `outer_order_eps_solvability_iff_pde`,
  `outer_twoScale_discrete_residual_le`, `outer_characteristic_transport`.
* Endpoint boundary layers and stagnation point: `tendsto_endpoint_rate_zero_left`,
  `tendsto_endpoint_rate_zero_right`, `leftBoundaryValue`, `leftBoundaryValue_def`,
  `leftBoundaryValue_apply`, `rightBoundaryValue`, `rightBoundaryValue_def`,
  `rightBoundaryValue_apply`, `left_boundary_layer_leading_order`,
  `left_boundary_layer_residual_le`, `right_boundary_layer_leading_order`,
  `right_boundary_layer_residual_le`, `HasEndpointDiscontinuity`, `hasEndpointDiscontinuity_def`,
  `hasEndpointDiscontinuity_iff`, `hasEndpointDiscontinuity_iff_scaled`,
  `HasRightEndpointDiscontinuity`, `hasRightEndpointDiscontinuity_def`,
  `hasRightEndpointDiscontinuity_iff`, `hasRightEndpointDiscontinuity_iff_scaled`,
  `outerAdvectionVel_strictAnti_of_deriv_neg`, `existsUnique_stagnationPoint`,
  `existsUnique_stagnationPoint_vel`.

## Source correspondence

* `main.tex` (`arXiv:2603.15217v3`, Sections 3–4.5):
  - `\label{eq:continuous ks=0}`, `\label{eq:k+-small}`, `\label{eq:K definition}`:
    `tendsto_endpoint_rate_zero_left`, `tendsto_endpoint_rate_zero_right`, `outerAdvectionVel`,
    `outerAdvectionVel_def`, `outerAdvectionVel_apply`.
  - `\label{fig:initial_asymptotic_structure}`, `\label{sec:outer regions}`
    (`\label{eq:multiple_scales_only_expansion}`–`\label{eq:secularity_condition_outer}`):
    `IsOuterAdvectionSol`, `isOuterAdvectionSol_iff_vel`,
    `structuredPopField_interior_eq_fluxAdvDiffOp`, `outer_leading_order_discrete_independence`,
    `outer_order_eps_solvability_iff_pde`, `outer_twoScale_discrete_residual_le`,
    `outer_characteristic_transport`.
  - `\label{fig:k+- sketch}`: `outerAdvectionVel_strictAnti_of_deriv_neg`,
    `existsUnique_stagnationPoint`, `existsUnique_stagnationPoint_vel`.
  - `\label{sec:left_BL}`, `\label{sec:right_BL}`, `\label{sec:effective BCs}`
    (`\label{eq:left BL solution}`, `\label{eq:matching condition}`, `\label{eq:left_BC}`,
    `\label{eq:m_lmax_expression}`, `\label{eq:right_BC}`, `\label{eq:left discontinuity}`):
    `leftBoundaryValue`, `rightBoundaryValue`, `left_boundary_layer_leading_order`,
    `left_boundary_layer_residual_le`, `right_boundary_layer_leading_order`,
    `right_boundary_layer_residual_le`, `HasEndpointDiscontinuity`,
    `hasEndpointDiscontinuity_iff_scaled`, `HasRightEndpointDiscontinuity`,
    `hasRightEndpointDiscontinuity_iff_scaled`.
-/

public section

namespace Papers.arxiv_2603_15217

open Filter Metric Real Set
open scoped Nat Topology

noncomputable section

/-! ## 1. Outer Regions: Two-Scale Expansion and Hyperbolic Advection PDE -/

section OuterRegions

/-- Outer advection velocity `K(s, t) = k^+(s, t) - k^-(s, t)` formed from the continuum
forward and backward transition rates. -/
def outerAdvectionVel (kPlus kMinus : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  kPlus s t - kMinus s t

/-- Definitional expansion of `outerAdvectionVel`. -/
theorem outerAdvectionVel_def (kPlus kMinus : ℝ → ℝ → ℝ) (s t : ℝ) :
    outerAdvectionVel kPlus kMinus s t = kPlus s t - kMinus s t := by rfl

/-- Evaluation of `outerAdvectionVel`. -/
@[simp, grind =]
theorem outerAdvectionVel_apply (kPlus kMinus : ℝ → ℝ → ℝ) (s t : ℝ) :
    outerAdvectionVel kPlus kMinus s t = kPlus s t - kMinus s t := by rfl

/-- Solution predicate for the outer hyperbolic advection-removal PDE
`∂_t u = ∂_s((kMinus - kPlus) * u) - beta * u` on time set `I` and structure set `Ω`. -/
def IsOuterAdvectionSol (kPlus kMinus beta : ℝ → ℝ → ℝ) (I Ω : Set ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ s ∈ Ω, ∀ t ∈ I,
    DifferentiableAt ℝ (u s) t ∧
    DifferentiableAt ℝ (fun y ↦ (kMinus y t - kPlus y t) * u y t) s ∧
    deriv (u s) t =
      deriv (fun y ↦ (kMinus y t - kPlus y t) * u y t) s - beta s t * u s t

/-- Definitional expansion of `IsOuterAdvectionSol`. -/
theorem isOuterAdvectionSol_def (kPlus kMinus beta : ℝ → ℝ → ℝ) (I Ω : Set ℝ)
    (u : ℝ → ℝ → ℝ) :
    IsOuterAdvectionSol kPlus kMinus beta I Ω u =
      (∀ s ∈ Ω, ∀ t ∈ I,
        DifferentiableAt ℝ (u s) t ∧
        DifferentiableAt ℝ (fun y ↦ (kMinus y t - kPlus y t) * u y t) s ∧
        deriv (u s) t =
          deriv (fun y ↦ (kMinus y t - kPlus y t) * u y t) s - beta s t * u s t) := by rfl

/-- Characterization of `IsOuterAdvectionSol`. -/
@[simp, grind =]
theorem isOuterAdvectionSol_iff (kPlus kMinus beta : ℝ → ℝ → ℝ) (I Ω : Set ℝ)
    (u : ℝ → ℝ → ℝ) :
    IsOuterAdvectionSol kPlus kMinus beta I Ω u ↔
      ∀ s ∈ Ω, ∀ t ∈ I,
        DifferentiableAt ℝ (u s) t ∧
        DifferentiableAt ℝ (fun y ↦ (kMinus y t - kPlus y t) * u y t) s ∧
        deriv (u s) t =
          deriv (fun y ↦ (kMinus y t - kPlus y t) * u y t) s - beta s t * u s t := by rfl

/-- Literal flux-conservation form `∂_t u + ∂_s(K u) = -β u` of `IsOuterAdvectionSol` using the
outer advection velocity `K = outerAdvectionVel kPlus kMinus`. -/
theorem isOuterAdvectionSol_iff_vel (kPlus kMinus beta : ℝ → ℝ → ℝ) (I Ω : Set ℝ)
    (u : ℝ → ℝ → ℝ) :
    IsOuterAdvectionSol kPlus kMinus beta I Ω u ↔
      ∀ s ∈ Ω, ∀ t ∈ I,
        DifferentiableAt ℝ (u s) t ∧
        DifferentiableAt ℝ (fun y ↦ outerAdvectionVel kPlus kMinus y t * u y t) s ∧
        deriv (u s) t +
          deriv (fun y ↦ outerAdvectionVel kPlus kMinus y t * u y t) s =
          -(beta s t * u s t) := by
  rw [isOuterAdvectionSol_iff]
  have hpt (s t : ℝ) :
      (DifferentiableAt ℝ (u s) t ∧
        DifferentiableAt ℝ (fun y ↦ (kMinus y t - kPlus y t) * u y t) s ∧
        deriv (u s) t =
          deriv (fun y ↦ (kMinus y t - kPlus y t) * u y t) s - beta s t * u s t) ↔
      (DifferentiableAt ℝ (u s) t ∧
        DifferentiableAt ℝ (fun y ↦ outerAdvectionVel kPlus kMinus y t * u y t) s ∧
        deriv (u s) t +
          deriv (fun y ↦ outerAdvectionVel kPlus kMinus y t * u y t) s =
          -(beta s t * u s t)) := by
    have hfun :
        (fun y ↦ (kMinus y t - kPlus y t) * u y t) =
          fun y ↦ -(outerAdvectionVel kPlus kMinus y t * u y t) := by
      ext y; simp only [outerAdvectionVel_apply]; ring
    have hneg :
        deriv (fun y ↦ -(outerAdvectionVel kPlus kMinus y t * u y t)) s =
          -deriv (fun y ↦ outerAdvectionVel kPlus kMinus y t * u y t) s :=
      deriv.neg (f := fun y ↦ outerAdvectionVel kPlus kMinus y t * u y t) (x := s)
    rw [hfun, differentiableAt_fun_neg_iff, hneg]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun heq ↦ by linarith, fun heq ↦ by linarith⟩
  exact ⟨fun h s hs t ht ↦ (hpt s t).mp (h s hs t ht),
    fun h s hs t ht ↦ (hpt s t).mpr (h s hs t ht)⟩

/-- Coordinate bridge equating the interior discrete vector field `structuredPopField` evaluated
on slowly varying rates at `gridCoord N m` with `NumericalAnalysis.fluxAdvDiffOp` at mesh step
`ε = (N : ℝ)⁻¹` and continuum coordinate `s = gridCoord N n.val`. -/
theorem structuredPopField_interior_eq_fluxAdvDiffOp
    {N : ℕ} {n : Fin (N + 1)} (h0 : 0 < n.val) (hN_lt : n.val < N)
    (kPlus kMinus beta : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin (N + 1))) (uCont : ℝ → ℝ)
    (huPrev : uCont (gridCoord N (n.val - 1)) = u ⟨n.val - 1, by omega⟩)
    (huCurr : uCont (gridCoord N n.val) = u n)
    (huNext : uCont (gridCoord N (n.val + 1)) = u ⟨n.val + 1, by omega⟩) :
    structuredPopField N
        (fun m τ ↦ kPlus (gridCoord N m) τ)
        (fun m τ ↦ kMinus (gridCoord N m) τ)
        (fun m τ ↦ beta (gridCoord N m) τ) f g t u n =
      NumericalAnalysis.fluxAdvDiffOp
        (fun y ↦ kPlus y t) (fun y ↦ kMinus y t) (fun y ↦ beta y t)
        uCont uCont uCont (N : ℝ)⁻¹ (gridCoord N n.val) := by
  have hprev : gridCoord N n.val - (N : ℝ)⁻¹ = gridCoord N (n.val - 1) := by
    rw [gridCoord_def, gridCoord_def, Nat.cast_sub (Nat.succ_le_of_lt h0), Nat.cast_one]
    ring
  have hnext : gridCoord N n.val + (N : ℝ)⁻¹ = gridCoord N (n.val + 1) := by
    rw [gridCoord_def, gridCoord_def, Nat.cast_add, Nat.cast_one]
    ring
  rw [structuredPopField_interior h0 hN_lt, NumericalAnalysis.fluxAdvDiffOp_def,
    inv_inv, hprev, hnext, huPrev, huCurr, huNext]

/-- Leading-order discrete independence in the outer region: for positive distinct transition
rates `kPlus s t ≠ kMinus s t`, any two-sided sequence `u₀ : ℤ → ℝ` annihilated by
`NumericalAnalysis.seqAdvDiffOp (kPlus s t) (kMinus s t)` has the closed-form representation
`A + B * (kPlus s t / kMinus s t) ^ n`, and any bounded solution is independent of `n`. -/
theorem outer_leading_order_discrete_independence
    {kPlus kMinus : ℝ → ℝ → ℝ} {s t : ℝ}
    (hkPlus : 0 < kPlus s t) (hkMinus : 0 < kMinus s t) (hne : kPlus s t ≠ kMinus s t)
    {u₀ : ℤ → ℝ}
    (hu₀ : ∀ n : ℤ, NumericalAnalysis.seqAdvDiffOp (kPlus s t) (kMinus s t) u₀ n = 0) :
    (∃ A B : ℝ, ∀ n : ℤ, u₀ n = A + B * (kPlus s t / kMinus s t) ^ n) ∧
    ((∃ M : ℝ, ∀ n : ℤ, |u₀ n| ≤ M) → ∀ n : ℤ, u₀ n = u₀ 0) := by
  refine ⟨(NumericalAnalysis.seqAdvDiffOp_eq_zero_iff_zpow
    hkPlus.ne' hkMinus.ne' hne u₀).mp hu₀, fun hbdd n ↦ ?_⟩
  obtain ⟨A, hA⟩ :=
    NumericalAnalysis.eq_const_of_seqAdvDiffOp_eq_zero_of_bdd hkPlus hkMinus hne hu₀ hbdd
  exact (hA n).trans (hA 0).symm

/-- Order-`ε` periodic solvability equivalence in the outer region: for `p ≥ 1` and positive
distinct rates `kPlus s t ≠ kMinus s t`, the `p`-periodic balance equation holds for `u₁` if and
only if `u₁` is constant in the short-scale index and `u` satisfies the outer advection PDE at
`(s, t)`. -/
theorem outer_order_eps_solvability_iff_pde
    (p : ℕ) [NeZero p] {kPlus kMinus beta u : ℝ → ℝ → ℝ} {s t : ℝ}
    (hkPlus : 0 < kPlus s t) (hkMinus : 0 < kMinus s t) (hne : kPlus s t ≠ kMinus s t)
    (u₁ : EuclideanSpace ℝ (Fin p)) :
    (∀ i : Fin p,
      deriv (u s) t =
        NumericalAnalysis.periodicAdvDiffOp (p := p) (kPlus s t) (kMinus s t) u₁ i +
          deriv (fun y ↦ (kMinus y t - kPlus y t) * u y t) s - beta s t * u s t) ↔
    ((∃ c : ℝ, u₁ = NumericalAnalysis.periodicConst ℝ p c) ∧
      deriv (u s) t =
        deriv (fun y ↦ (kMinus y t - kPlus y t) * u y t) s - beta s t * u s t) := by
  refine ⟨fun hbal ↦ ?_, ?_⟩
  · set h : ℝ :=
      deriv (u s) t - (deriv (fun y ↦ (kMinus y t - kPlus y t) * u y t) s - beta s t * u s t)
    have hop :
        NumericalAnalysis.periodicAdvDiffOp (p := p) (kPlus s t) (kMinus s t) u₁ =
          NumericalAnalysis.periodicConst ℝ p h := by
      ext i
      rw [NumericalAnalysis.periodicConst_apply]
      linarith [hbal i]
    have hh0 : h = 0 :=
      (NumericalAnalysis.periodicConst_mem_range_periodicAdvDiffOp_real_iff
        p hkPlus hkMinus hne h).mp ⟨u₁, hop⟩
    have hpde :
        deriv (u s) t =
          deriv (fun y ↦ (kMinus y t - kPlus y t) * u y t) s - beta s t * u s t := by
      linarith
    have hker :
        ContinuousLinearMap.adjoint
            (NumericalAnalysis.periodicAdvDiffOp (p := p) (kMinus s t) (kPlus s t)) u₁ = 0 := by
      ext i
      rw [NumericalAnalysis.adjoint_periodicAdvDiffOp_apply, PiLp.zero_apply]
      have hi :
          NumericalAnalysis.periodicAdvDiffOp (p := p) (kPlus s t) (kMinus s t) u₁ i = 0 := by
        rw [hop, hh0, NumericalAnalysis.periodicConst_zero, PiLp.zero_apply]
      rw [NumericalAnalysis.periodicAdvDiffOp_apply] at hi
      simp only [star_trivial]
      linarith
    have hpow : (star (kPlus s t) / star (kMinus s t)) ^ p ≠ 1 := by
      simp only [star_trivial]
      have hr_pos : 0 < kPlus s t / kMinus s t := div_pos hkPlus hkMinus
      have hr_ne : kPlus s t / kMinus s t ≠ 1 :=
        fun hdiv ↦ hne ((div_eq_one_iff_eq hkMinus.ne').mp hdiv)
      exact fun hp ↦ hr_ne
        ((pow_left_inj₀ hr_pos.le zero_le_one (NeZero.ne p)).mp (hp.trans (one_pow p).symm))
    have hconst :=
      NumericalAnalysis.mem_ker_adjoint_periodicAdvDiffOp_iff_const
        (K := ℝ) (p := p) hkMinus.ne' hkPlus.ne' hpow u₁
        (by rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; exact hker)
    exact ⟨hconst, hpde⟩
  · rintro ⟨⟨c, rfl⟩, hpde⟩ i
    have hzero :
        NumericalAnalysis.periodicAdvDiffOp (p := p) (kPlus s t) (kMinus s t)
          (NumericalAnalysis.periodicConst ℝ p c) i = 0 := by
      rw [NumericalAnalysis.periodicAdvDiffOp_periodicConst_eq_zero, PiLp.zero_apply]
    linarith

/-- Outer two-scale discrete flux residual bound: when `u` solves the outer advection PDE on
`I × Ω` and `u₁` is independent of the short-scale integer index `m`, the rescaled discrete flux
operator evaluated on `NumericalAnalysis.outerMultiscaleAnsatz` approximates `deriv (u s) t` up to
`9 * M ^ 2 * ε`. -/
theorem outer_twoScale_discrete_residual_le
    {kPlus kMinus beta u : ℝ → ℝ → ℝ} {u₁ : ℤ → ℝ → ℝ → ℝ} {I Ω : Set ℝ}
    {n : ℤ} {s t r M ε : ℝ} (hs : s ∈ Ω) (ht : t ∈ I)
    (hsol : IsOuterAdvectionSol kPlus kMinus beta I Ω u)
    (hu₁_per : ∀ m : ℤ, ∀ y : ℝ, u₁ m y t = u₁ 0 y t)
    (hM : 0 ≤ M) (hr : 0 < r) (hε₀ : 0 < ε) (hεr : ε ≤ r)
    (hkPlus : ContDiff ℝ 2 (fun y ↦ kPlus y t))
    (hkPlus_bd : ∀ j ≤ 2, ∀ y ∈ Set.Icc (s - r) (s + r), |deriv^[j] (fun z ↦ kPlus z t) y| ≤ M)
    (hkMinus : ContDiff ℝ 2 (fun y ↦ kMinus y t))
    (hkMinus_bd : ∀ j ≤ 2, ∀ y ∈ Set.Icc (s - r) (s + r), |deriv^[j] (fun z ↦ kMinus z t) y| ≤ M)
    (hu : ContDiff ℝ 2 (fun y ↦ u y t))
    (hu_bd : ∀ j ≤ 2, ∀ y ∈ Set.Icc (s - r) (s + r), |deriv^[j] (fun z ↦ u z t) y| ≤ M)
    (hu₁ : ContDiff ℝ 1 (fun y ↦ u₁ 0 y t))
    (hu₁_bd : ∀ j ≤ 1, ∀ y ∈ Set.Icc (s - r) (s + r), |deriv^[j] (fun z ↦ u₁ 0 z t) y| ≤ M)
    (hbeta : |beta s t| ≤ M) :
    |ε⁻¹ * NumericalAnalysis.fluxAdvDiffOp
        (fun y ↦ kPlus y t) (fun y ↦ kMinus y t) (fun y ↦ beta y t)
        (NumericalAnalysis.outerMultiscaleAnsatz (fun y ↦ u y t) (fun m y ↦ u₁ m y t) (n - 1) ε)
        (NumericalAnalysis.outerMultiscaleAnsatz (fun y ↦ u y t) (fun m y ↦ u₁ m y t) n ε)
        (NumericalAnalysis.outerMultiscaleAnsatz (fun y ↦ u y t) (fun m y ↦ u₁ m y t) (n + 1) ε)
        ε s - deriv (u s) t| ≤ 9 * M ^ 2 * ε := by
  have hrem := NumericalAnalysis.inv_mul_fluxAdvDiffOp_outer_remainder_le
    (kPlus := fun y ↦ kPlus y t) (kMinus := fun y ↦ kMinus y t) (beta := fun y ↦ beta y t)
    (u := fun y ↦ u y t) (u₁ := fun m y ↦ u₁ m y t) (n := n) (s := s) (r := r) (M := M) (ε := ε)
    hM hr hε₀ hεr hkPlus hkPlus_bd hkMinus hkMinus_bd hu hu_bd
    (fun m _ ↦ by simpa only [funext (hu₁_per m)] using hu₁)
    (fun m _ j hj y hy ↦ by simpa only [funext (hu₁_per m)] using hu₁_bd j hj y hy) hbeta
  have hper_cancel :
      kMinus s t * u₁ (n + 1) s t - (kPlus s t + kMinus s t) * u₁ n s t +
        kPlus s t * u₁ (n - 1) s t = 0 := by
    rw [hu₁_per (n + 1) s, hu₁_per n s, hu₁_per (n - 1) s]; ring
  have hrhs :
      (kMinus s t * u₁ (n + 1) s t - (kPlus s t + kMinus s t) * u₁ n s t +
        kPlus s t * u₁ (n - 1) s t) +
        deriv (fun y ↦ (kMinus y t - kPlus y t) * u y t) s - beta s t * u s t =
        deriv (u s) t := by rw [hper_cancel, zero_add, (hsol s hs t ht).2.2]
  simpa only [hrhs] using hrem

/-- Characteristic transport along outer characteristic curves: if `u` is jointly `ContDiff ℝ 1`
and solves `IsOuterAdvectionSol kPlus kMinus beta I Ω u`, and `sCurve` has velocity
`kPlus (sCurve t) t - kMinus (sCurve t) t` at `t ∈ I` with `sCurve t ∈ Ω`, then along `sCurve` the
total derivative satisfies `d/dt [u (sCurve t) t] =`
`(∂_s (kMinus - kPlus) (sCurve t, t) - beta (sCurve t, t)) * u (sCurve t) t`. -/
theorem outer_characteristic_transport
    {kPlus kMinus beta u : ℝ → ℝ → ℝ} {I Ω : Set ℝ} {sCurve : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ I) (hs : sCurve t ∈ Ω) (hu_cd : ContDiff ℝ 1 (Function.uncurry u))
    (hkPlus_diff : DifferentiableAt ℝ (fun y ↦ kPlus y t) (sCurve t))
    (hkMinus_diff : DifferentiableAt ℝ (fun y ↦ kMinus y t) (sCurve t))
    (hsol : IsOuterAdvectionSol kPlus kMinus beta I Ω u)
    (hsCurve : HasDerivAt sCurve (kPlus (sCurve t) t - kMinus (sCurve t) t) t) :
    HasDerivAt (fun τ ↦ u (sCurve τ) τ)
      ((deriv (fun y ↦ kMinus y t - kPlus y t) (sCurve t) - beta (sCurve t) t) *
        u (sCurve t) t) t := by
  let F : ℝ × ℝ → ℝ := fun p ↦ u p.1 p.2
  have hF_fderiv : HasFDerivAt F (fderiv ℝ F (sCurve t, t)) (sCurve t, t) :=
    (hu_cd.differentiable one_ne_zero (sCurve t, t)).hasFDerivAt
  have hcomp : HasDerivAt (fun τ ↦ u (sCurve τ) τ)
      (fderiv ℝ F (sCurve t, t) (kPlus (sCurve t) t - kMinus (sCurve t) t, (1 : ℝ))) t :=
    hF_fderiv.comp_hasDerivAt (f := fun τ : ℝ ↦ (sCurve τ, τ)) t (hsCurve.prodMk (hasDerivAt_id t))
  have hds_has : HasDerivAt (fun y ↦ u y t) (fderiv ℝ F (sCurve t, t) (1, (0 : ℝ))) (sCurve t) :=
    hF_fderiv.comp_hasDerivAt (f := fun y : ℝ ↦ (y, t)) (sCurve t)
      ((hasDerivAt_id (sCurve t)).prodMk (hasDerivAt_const (sCurve t) t))
  have hdt : deriv (u (sCurve t)) t = fderiv ℝ F (sCurve t, t) ((0 : ℝ), 1) :=
    (hF_fderiv.comp_hasDerivAt (f := fun τ : ℝ ↦ (sCurve t, τ)) t
      ((hasDerivAt_const t (sCurve t)).prodMk (hasDerivAt_id t))).deriv
  have hvec : (kPlus (sCurve t) t - kMinus (sCurve t) t, (1 : ℝ)) =
      (kPlus (sCurve t) t - kMinus (sCurve t) t) • (1, (0 : ℝ)) + (1 : ℝ) • ((0 : ℝ), 1) := by
    ext <;> simp
  have hfderiv_split :
      fderiv ℝ F (sCurve t, t) (kPlus (sCurve t) t - kMinus (sCurve t) t, (1 : ℝ)) =
        (kPlus (sCurve t) t - kMinus (sCurve t) t) * deriv (fun y ↦ u y t) (sCurve t) +
          deriv (u (sCurve t)) t := by
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul, hds_has.deriv, hdt]
  have hprod :
      deriv (fun y ↦ (kMinus y t - kPlus y t) * u y t) (sCurve t) =
        deriv (fun y ↦ kMinus y t - kPlus y t) (sCurve t) * u (sCurve t) t +
          (kMinus (sCurve t) t - kPlus (sCurve t) t) * deriv (fun y ↦ u y t) (sCurve t) :=
    deriv_mul (hkMinus_diff.sub hkPlus_diff) hds_has.differentiableAt
  have hval :
      fderiv ℝ F (sCurve t, t) (kPlus (sCurve t) t - kMinus (sCurve t) t, (1 : ℝ)) =
        (deriv (fun y ↦ kMinus y t - kPlus y t) (sCurve t) - beta (sCurve t) t) *
          u (sCurve t) t := by
    rw [hfderiv_split, (hsol (sCurve t) hs t ht).2.2, hprod]; ring
  rwa [hval] at hcomp

end OuterRegions

/-! ## 2. Endpoint Boundary Layers, Effective BCs, and Stagnation Point -/

section EndpointBoundaryLayers

/-- Asymptotic smallness `k^-(n / N, t) = o(1)` near the left endpoint (`n = O(1)` as `N → ∞`)
whenever `k^-(0, t) = 0` and `s ↦ k^-(s, t)` is continuous at `0`. -/
theorem tendsto_endpoint_rate_zero_left {kMinus : ℝ → ℝ → ℝ} {t : ℝ}
    (hkMinus_cont : ContinuousAt (fun s ↦ kMinus s t) 0)
    (hkMinus0 : kMinus 0 t = 0) (n : ℕ) :
    Tendsto (fun N : ℕ ↦ kMinus (gridCoord N n) t) atTop (𝓝 0) := by
  have hgrid : Tendsto (fun N : ℕ ↦ gridCoord N n) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [gridCoord_def, mul_zero] using hinv.const_mul (n : ℝ)
  simpa only [hkMinus0, Function.comp_def] using hkMinus_cont.tendsto.comp hgrid

/-- Asymptotic smallness `k^+((N - m) / N, t) = o(1)` near the right endpoint
(`N - n = m = O(1)` as `N → ∞`) whenever `k^+(1, t) = 0` and `s ↦ k^+(s, t)` is continuous at
`1`. -/
theorem tendsto_endpoint_rate_zero_right {kPlus : ℝ → ℝ → ℝ} {t : ℝ}
    (hkPlus_cont : ContinuousAt (fun s ↦ kPlus s t) 1)
    (hkPlus1 : kPlus 1 t = 0) (m : ℕ) :
    Tendsto (fun N : ℕ ↦ kPlus (gridCoord N (N - m)) t) atTop (𝓝 0) := by
  have hgrid : Tendsto (fun N : ℕ ↦ gridCoord N (N - m)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun N : ℕ ↦ 1 - (m : ℝ) * (N : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hinv.const_mul (m : ℝ))
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (m + 1)] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [gridCoord_def, Nat.cast_sub (by omega : m ≤ N), sub_mul, mul_inv_cancel₀ hN_ne]
  simpa only [hkPlus1, Function.comp_def] using hkPlus_cont.tendsto.comp hgrid

/-- Effective continuum Dirichlet boundary value `f t / kPlus0 t` at the left endpoint `s = 0`
derived by matching with the discrete boundary layer at `n = 0`. -/
def leftBoundaryValue (f kPlus0 : ℝ → ℝ) (t : ℝ) : ℝ := f t / kPlus0 t

/-- Definitional expansion of `leftBoundaryValue`. -/
theorem leftBoundaryValue_def (f kPlus0 : ℝ → ℝ) (t : ℝ) :
    leftBoundaryValue f kPlus0 t = f t / kPlus0 t := by rfl

/-- Evaluation of `leftBoundaryValue`. -/
@[simp, grind =]
theorem leftBoundaryValue_apply (f kPlus0 : ℝ → ℝ) (t : ℝ) :
    leftBoundaryValue f kPlus0 t = f t / kPlus0 t := by rfl

/-- Effective continuum Dirichlet boundary value `g t / kMinusN t` at the right endpoint `s = 1`
derived by matching with the discrete boundary layer at `n = N`. -/
def rightBoundaryValue (g kMinusN : ℝ → ℝ) (t : ℝ) : ℝ := g t / kMinusN t

/-- Definitional expansion of `rightBoundaryValue`. -/
theorem rightBoundaryValue_def (g kMinusN : ℝ → ℝ) (t : ℝ) :
    rightBoundaryValue g kMinusN t = g t / kMinusN t := by rfl

/-- Evaluation of `rightBoundaryValue`. -/
@[simp, grind =]
theorem rightBoundaryValue_apply (g kMinusN : ℝ → ℝ) (t : ℝ) :
    rightBoundaryValue g kMinusN t = g t / kMinusN t := by rfl

/-- Leading-order discrete constancy in the left boundary layer: when `kPlus0 t ≠ 0`, any
leading-order boundary-layer sequence `u₀ : ℕ → ℝ` satisfying the `O(1)` interior recurrence
`kPlus0 t * (u₀ (n - 1) - u₀ n) = 0` for `n ≥ 1` and the `n = 0` recruitment balance
`f t - kPlus0 t * u₀ 0 = 0` is identically equal to `leftBoundaryValue f kPlus0 t`. -/
theorem left_boundary_layer_leading_order
    {f kPlus0 : ℝ → ℝ} {t : ℝ} (hkPlus0 : kPlus0 t ≠ 0) {u₀ : ℕ → ℝ}
    (hrec : ∀ n ≥ 1, kPlus0 t * (u₀ (n - 1) - u₀ n) = 0)
    (hbc : f t - kPlus0 t * u₀ 0 = 0) :
    ∀ n : ℕ, u₀ n = leftBoundaryValue f kPlus0 t := by
  have hu0 : u₀ 0 = leftBoundaryValue f kPlus0 t := by
    rw [leftBoundaryValue_apply, eq_div_iff hkPlus0]
    linarith
  intro n
  induction n with
  | zero => exact hu0
  | succ m ih =>
    have hm : kPlus0 t * (u₀ m - u₀ (m + 1)) = 0 := hrec (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    have hdiff : u₀ m - u₀ (m + 1) = 0 := (mul_eq_zero.mp hm).resolve_left hkPlus0
    linarith

private lemma endpoint_flux_residual_bound
    {kMain kCross betaVal recruit uBnd u1Main u1Cross M ε : ℝ}
    (hM : 0 ≤ M) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hkMain_bd : |kMain| ≤ M)
    (hkCross_bd : |kCross| ≤ M * ε)
    (hbeta : |betaVal| ≤ M)
    (huBnd_bd : |uBnd| ≤ M)
    (hu1Main_bd : |u1Main| ≤ M) (hu1Cross_bd : |u1Cross| ≤ M)
    (hrec_eq : recruit = kMain * uBnd) :
    |recruit - ε⁻¹ * kMain * (ε * uBnd + ε ^ 2 * u1Main) +
        ε⁻¹ * kCross * (ε * uBnd + ε ^ 2 * u1Cross) -
        betaVal * (ε * uBnd + ε ^ 2 * u1Main)| ≤
      5 * M ^ 2 * ε := by
  have hε_ne : ε ≠ 0 := hε₀.ne'
  have h1 : recruit - ε⁻¹ * kMain * (ε * uBnd + ε ^ 2 * u1Main) = -ε * (kMain * u1Main) := by
    rw [hrec_eq]; field_simp; ring
  have h2 : ε⁻¹ * kCross * (ε * uBnd + ε ^ 2 * u1Cross) = kCross * (uBnd + ε * u1Cross) := by
    field_simp
  have h3 : betaVal * (ε * uBnd + ε ^ 2 * u1Main) = ε * (betaVal * (uBnd + ε * u1Main)) := by ring
  have hbd : ∀ x : ℝ, |x| ≤ M → |uBnd + ε * x| ≤ 2 * M := fun x hx ↦ by
    calc |uBnd + ε * x| ≤ |uBnd| + |ε * x| := abs_add_le _ _
      _ = |uBnd| + ε * |x| := by rw [abs_mul, abs_of_pos hε₀]
      _ ≤ M + 1 * M := by gcongr
      _ = 2 * M := by ring
  have hb1 : |-ε * (kMain * u1Main)| ≤ M ^ 2 * ε := by
    rw [abs_mul, abs_neg, abs_of_pos hε₀, abs_mul]
    calc ε * (|kMain| * |u1Main|) ≤ ε * (M * M) := by gcongr
      _ = M ^ 2 * ε := by ring
  have hb2 : |kCross * (uBnd + ε * u1Cross)| ≤ 2 * M ^ 2 * ε := by
    rw [abs_mul]
    calc |kCross| * |uBnd + ε * u1Cross| ≤ (M * ε) * (2 * M) := by
          gcongr; exact hbd u1Cross hu1Cross_bd
      _ = 2 * M ^ 2 * ε := by ring
  have hb3 : |ε * (betaVal * (uBnd + ε * u1Main))| ≤ 2 * M ^ 2 * ε := by
    rw [abs_mul, abs_of_pos hε₀, abs_mul]
    calc ε * (|betaVal| * |uBnd + ε * u1Main|) ≤ ε * (M * (2 * M)) := by
          gcongr; exact hbd u1Main hu1Main_bd
      _ = 2 * M ^ 2 * ε := by ring
  rw [h1, h2, h3]
  calc |-ε * (kMain * u1Main) + kCross * (uBnd + ε * u1Cross) -
          ε * (betaVal * (uBnd + ε * u1Main))|
      ≤ |-ε * (kMain * u1Main) + kCross * (uBnd + ε * u1Cross)| +
          |ε * (betaVal * (uBnd + ε * u1Main))| := abs_sub _ _
    _ ≤ (|-ε * (kMain * u1Main)| + |kCross * (uBnd + ε * u1Cross)|) +
          |ε * (betaVal * (uBnd + ε * u1Main))| := by gcongr; exact abs_add_le _ _
    _ ≤ 5 * M ^ 2 * ε := by linarith

/-- Left-endpoint `n = 0` discrete flux residual bound: under `ContDiff ℝ 1` derivative bounds
`M` on `kMinus (·, t)` with `kMinus 0 t = 0`, the two-scale boundary-layer ansatz
`u_n(t) = ε * leftBoundaryValue f (kPlus 0) t + ε ^ 2 * u₁ n t` satisfies the `n = 0` discrete
balance up to `5 * M ^ 2 * ε`. -/
theorem left_boundary_layer_residual_le
    {kPlus kMinus beta : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {u₁ : ℕ → ℝ → ℝ} {t r M ε : ℝ}
    (hM : 0 ≤ M) (hr : 0 < r) (hε₀ : 0 < ε) (hεr : ε ≤ r) (hε₁ : ε ≤ 1)
    (hkPlus0_ne : kPlus 0 t ≠ 0) (hkPlus0_bd : |kPlus 0 t| ≤ M)
    (hkMinus_cd : ContDiff ℝ 1 (fun y ↦ kMinus y t)) (hkMinus0 : kMinus 0 t = 0)
    (hkMinus_bd : ∀ y ∈ Set.Icc 0 r, |deriv (fun z ↦ kMinus z t) y| ≤ M)
    (hbeta : |beta 0 t| ≤ M) (hleft_bd : |leftBoundaryValue f (kPlus 0) t| ≤ M)
    (hu₁0_bd : |u₁ 0 t| ≤ M) (hu₁1_bd : |u₁ 1 t| ≤ M) :
    let uLeft := leftBoundaryValue f (kPlus 0) t
    let u₀ := ε * uLeft + ε ^ 2 * u₁ 0 t
    let u₁Val := ε * uLeft + ε ^ 2 * u₁ 1 t
    |f t - ε⁻¹ * kPlus 0 t * u₀ + ε⁻¹ * kMinus ε t * u₁Val - beta 0 t * u₀| ≤
      5 * M ^ 2 * ε := by
  have hkMinus_eps : |kMinus ε t| ≤ M * ε := by
    have hmvt := (convex_Icc (0 : ℝ) r).norm_image_sub_le_of_norm_deriv_le
      (f := fun y ↦ kMinus y t) (fun y _ ↦ hkMinus_cd.differentiable one_ne_zero y)
      (fun y hy ↦ by simpa only [Real.norm_eq_abs] using hkMinus_bd y hy)
      ⟨le_rfl, hr.le⟩ ⟨hε₀.le, hεr⟩
    simpa only [hkMinus0, sub_zero, Real.norm_eq_abs, abs_of_pos hε₀] using hmvt
  have hrec : f t = kPlus 0 t * leftBoundaryValue f (kPlus 0) t := by
    rw [leftBoundaryValue_apply, mul_div_cancel₀ _ hkPlus0_ne]
  exact endpoint_flux_residual_bound hM hε₀ hε₁ hkPlus0_bd hkMinus_eps
    hbeta hleft_bd hu₁0_bd hu₁1_bd hrec

/-- Leading-order discrete constancy in the right boundary layer: when `kMinusN t ≠ 0`, any
leading-order boundary-layer sequence `u₀ : ℕ → ℝ` satisfying `kMinusN t * (u₀ (n + 1) - u₀ n) = 0`
for `n < N` and `g t - kMinusN t * u₀ N = 0` equals `rightBoundaryValue g kMinusN t` for all
`n ≤ N`. -/
theorem right_boundary_layer_leading_order (N : ℕ)
    {g kMinusN : ℝ → ℝ} {t : ℝ} (hkMinusN : kMinusN t ≠ 0) {u₀ : ℕ → ℝ}
    (hrec : ∀ n < N, kMinusN t * (u₀ (n + 1) - u₀ n) = 0)
    (hbc : g t - kMinusN t * u₀ N = 0) :
    ∀ n ≤ N, u₀ n = rightBoundaryValue g kMinusN t := by
  have huN : u₀ N = rightBoundaryValue g kMinusN t := by
    rw [rightBoundaryValue_apply, eq_div_iff hkMinusN]; linarith
  have hsub : ∀ d : ℕ, u₀ (N - d) = rightBoundaryValue g kMinusN t := by
    intro d
    induction d with
    | zero => simpa using huN
    | succ k ih =>
      by_cases hkN : k < N
      · have hk_eq := hrec (N - (k + 1)) (by omega)
        rw [show N - (k + 1) + 1 = N - k by omega] at hk_eq
        have hdiff : u₀ (N - k) - u₀ (N - (k + 1)) = 0 :=
          (mul_eq_zero.mp hk_eq).resolve_left hkMinusN
        linarith
      · rw [show N - (k + 1) = N - k by omega]; exact ih
  intro n hn
  rw [← Nat.sub_sub_self hn]
  exact hsub (N - n)

/-- Right-endpoint `n = N` discrete flux residual bound: under `ContDiff ℝ 1` derivative bounds
`M` on `kPlus (·, t)` with `kPlus 1 t = 0`, the two-scale boundary-layer ansatz
`u_n(t) = ε * rightBoundaryValue g (kMinus 1) t + ε ^ 2 * u₁ n t` satisfies the `n = N` discrete
balance up to `5 * M ^ 2 * ε`. -/
theorem right_boundary_layer_residual_le
    {kPlus kMinus beta : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {u₁ : ℕ → ℝ → ℝ} {N : ℕ} {t r M ε : ℝ}
    (hM : 0 ≤ M) (hr : 0 < r) (hε₀ : 0 < ε) (hεr : ε ≤ r) (hε₁ : ε ≤ 1)
    (hkMinus1_ne : kMinus 1 t ≠ 0) (hkMinus1_bd : |kMinus 1 t| ≤ M)
    (hkPlus_cd : ContDiff ℝ 1 (fun y ↦ kPlus y t)) (hkPlus1 : kPlus 1 t = 0)
    (hkPlus_bd : ∀ y ∈ Set.Icc (1 - r) 1, |deriv (fun z ↦ kPlus z t) y| ≤ M)
    (hbeta : |beta 1 t| ≤ M) (hright_bd : |rightBoundaryValue g (kMinus 1) t| ≤ M)
    (hu₁Prev_bd : |u₁ (N - 1) t| ≤ M) (hu₁N_bd : |u₁ N t| ≤ M) :
    let uRight := rightBoundaryValue g (kMinus 1) t
    let uPrev := ε * uRight + ε ^ 2 * u₁ (N - 1) t
    let uN := ε * uRight + ε ^ 2 * u₁ N t
    |g t + ε⁻¹ * kPlus (1 - ε) t * uPrev - ε⁻¹ * kMinus 1 t * uN - beta 1 t * uN| ≤
      5 * M ^ 2 * ε := by
  have hkPlus_eps : |kPlus (1 - ε) t| ≤ M * ε := by
    have hmvt := (convex_Icc (1 - r) 1).norm_image_sub_le_of_norm_deriv_le
      (f := fun y ↦ kPlus y t) (x := 1) (y := 1 - ε)
      (fun y _ ↦ hkPlus_cd.differentiable one_ne_zero y)
      (fun y hy ↦ by simpa only [Real.norm_eq_abs] using hkPlus_bd y hy)
      ⟨by linarith, le_rfl⟩ ⟨by linarith, by linarith⟩
    simpa only [hkPlus1, sub_zero, Real.norm_eq_abs, show (1 - ε - 1 : ℝ) = -ε by ring,
      abs_neg, abs_of_pos hε₀] using hmvt
  have hrec : g t = kMinus 1 t * rightBoundaryValue g (kMinus 1) t := by
    rw [rightBoundaryValue_apply, mul_div_cancel₀ _ hkMinus1_ne]
  have hcomm :
      g t + ε⁻¹ * kPlus (1 - ε) t * (ε * rightBoundaryValue g (kMinus 1) t + ε ^ 2 * u₁ (N - 1) t) -
          ε⁻¹ * kMinus 1 t * (ε * rightBoundaryValue g (kMinus 1) t + ε ^ 2 * u₁ N t) -
          beta 1 t * (ε * rightBoundaryValue g (kMinus 1) t + ε ^ 2 * u₁ N t) =
        g t - ε⁻¹ * kMinus 1 t * (ε * rightBoundaryValue g (kMinus 1) t + ε ^ 2 * u₁ N t) +
          ε⁻¹ * kPlus (1 - ε) t * (ε * rightBoundaryValue g (kMinus 1) t + ε ^ 2 * u₁ (N - 1) t) -
          beta 1 t * (ε * rightBoundaryValue g (kMinus 1) t + ε ^ 2 * u₁ N t) := by ring
  dsimp only; rw [hcomm]
  exact endpoint_flux_residual_bound hM hε₀ hε₁ hkMinus1_bd hkPlus_eps
    hbeta hright_bd hu₁N_bd hu₁Prev_bd hrec

/-- Initial-boundary discontinuity predicate at the left endpoint `s = 0`: the effective
Dirichlet boundary value `f 0 / kPlus0 0` differs from the rescaled continuum initial value
`U₀ = U(0) = ε⁻¹ U_0^{disc}`. -/
def HasEndpointDiscontinuity (f kPlus0 : ℝ → ℝ) (U₀ : ℝ) : Prop :=
  leftBoundaryValue f kPlus0 0 ≠ U₀

/-- Definitional expansion of `HasEndpointDiscontinuity`. -/
theorem hasEndpointDiscontinuity_def (f kPlus0 : ℝ → ℝ) (U₀ : ℝ) :
    HasEndpointDiscontinuity f kPlus0 U₀ = (leftBoundaryValue f kPlus0 0 ≠ U₀) := by rfl

/-- Characterization of `HasEndpointDiscontinuity`. -/
@[simp, grind =]
theorem hasEndpointDiscontinuity_iff (f kPlus0 : ℝ → ℝ) (U₀ : ℝ) :
    HasEndpointDiscontinuity f kPlus0 U₀ ↔ leftBoundaryValue f kPlus0 0 ≠ U₀ := by rfl

/-- Equivalence relating `HasEndpointDiscontinuity` in continuum initial value `U₀ = U(0)` to
the `ε⁻¹`-rescaled discrete initial condition `U_disc = U_0^{disc} = ε * U₀` (`ε ≠ 0`). -/
theorem hasEndpointDiscontinuity_iff_scaled
    {f kPlus0 : ℝ → ℝ} {U₀ U_disc ε : ℝ} (hε : ε ≠ 0) (hscale : U_disc = ε * U₀) :
    leftBoundaryValue f kPlus0 0 ≠ ε⁻¹ * U_disc ↔
      HasEndpointDiscontinuity f kPlus0 U₀ := by
  rw [hscale, inv_mul_cancel_left₀ hε, hasEndpointDiscontinuity_iff]

/-- Initial-boundary discontinuity predicate at the right endpoint `s = 1`: the effective
Dirichlet boundary value `g 0 / kMinusN 0` differs from the rescaled continuum initial value
`U_N = U(1) = ε⁻¹ U_N^{disc}`. -/
def HasRightEndpointDiscontinuity (g kMinusN : ℝ → ℝ) (U_N : ℝ) : Prop :=
  rightBoundaryValue g kMinusN 0 ≠ U_N

/-- Definitional expansion of `HasRightEndpointDiscontinuity`. -/
theorem hasRightEndpointDiscontinuity_def (g kMinusN : ℝ → ℝ) (U_N : ℝ) :
    HasRightEndpointDiscontinuity g kMinusN U_N = (rightBoundaryValue g kMinusN 0 ≠ U_N) := by rfl

/-- Characterization of `HasRightEndpointDiscontinuity`. -/
@[simp, grind =]
theorem hasRightEndpointDiscontinuity_iff (g kMinusN : ℝ → ℝ) (U_N : ℝ) :
    HasRightEndpointDiscontinuity g kMinusN U_N ↔ rightBoundaryValue g kMinusN 0 ≠ U_N := by rfl

/-- Equivalence relating `HasRightEndpointDiscontinuity` in continuum initial value `U_N = U(1)`
to the `ε⁻¹`-rescaled discrete initial condition `U_disc = U_N^{disc} = ε * U_N` (`ε ≠ 0`). -/
theorem hasRightEndpointDiscontinuity_iff_scaled
    {g kMinusN : ℝ → ℝ} {U_N U_disc ε : ℝ} (hε : ε ≠ 0) (hscale : U_disc = ε * U_N) :
    rightBoundaryValue g kMinusN 0 ≠ ε⁻¹ * U_disc ↔
      HasRightEndpointDiscontinuity g kMinusN U_N := by
  rw [hscale, inv_mul_cancel_left₀ hε, hasRightEndpointDiscontinuity_iff]

/-- Existence and uniqueness of an interior stagnation point `c ∈ (0, 1)` where `kMinus c = kPlus c`
when `kPlus` is continuous and strictly decreasing on `[0, 1]` with `kPlus 0 > 0, kPlus 1 = 0`,
and `kMinus` is continuous and strictly increasing on `[0, 1]` with `kMinus 0 = 0, kMinus 1 > 0`. -/
theorem existsUnique_stagnationPoint {kPlus kMinus : ℝ → ℝ}
    (hkPlus_cont : ContinuousOn kPlus (Set.Icc 0 1))
    (hkMinus_cont : ContinuousOn kMinus (Set.Icc 0 1))
    (hkPlus_anti : StrictAntiOn kPlus (Set.Icc 0 1))
    (hkMinus_mono : StrictMonoOn kMinus (Set.Icc 0 1))
    (hkPlus0 : 0 < kPlus 0) (hkPlus1 : kPlus 1 = 0)
    (hkMinus0 : kMinus 0 = 0) (hkMinus1 : 0 < kMinus 1) :
    ∃! c ∈ Set.Ioo (0 : ℝ) 1, kMinus c = kPlus c := by
  let h : ℝ → ℝ := fun s ↦ kMinus s - kPlus s
  have hh_cont : ContinuousOn h (Set.Icc 0 1) := hkMinus_cont.sub hkPlus_cont
  have hh0 : h 0 < 0 := by simp [h, hkMinus0, hkPlus0]
  have hh1 : 0 < h 1 := by simp [h, hkPlus1, hkMinus1]
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    intermediate_value_Icc (zero_le_one' ℝ) hh_cont ⟨hh0.le, hh1.le⟩
  have hc_ne0 : c ≠ 0 := fun h0 ↦ by rw [h0] at hc_eq; linarith
  have hc_ne1 : c ≠ 1 := fun h1 ↦ by rw [h1] at hc_eq; linarith
  have hc_ioo : c ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hc_mem.1 hc_ne0.symm, lt_of_le_of_ne hc_mem.2 hc_ne1⟩
  have hh_mono : StrictMonoOn h (Set.Icc 0 1) := by
    intro x hx y hy hxy
    have h1 : kMinus x < kMinus y := hkMinus_mono hx hy hxy
    have h2 : kPlus y < kPlus x := hkPlus_anti hx hy hxy
    dsimp [h]
    linarith
  refine ⟨c, ⟨hc_ioo, sub_eq_zero.mp hc_eq⟩, fun c' ⟨hc'_ioo, hc'_eq⟩ ↦ ?_⟩
  have hc'_icc : c' ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hc'_ioo
  have hcc' : h c' = h c := by simp [h, hc'_eq, hc_eq]
  exact hh_mono.injOn hc'_icc hc_mem hcc'

/-- Stagnation-point existence and uniqueness restated in terms of the outer advection velocity
`outerAdvectionVel`: under the hypotheses of `existsUnique_stagnationPoint`, there is a unique
`c ∈ (0, 1)` where `outerAdvectionVel (fun s _ ↦ kPlus s) (fun s _ ↦ kMinus s) c 0 = 0`. -/
theorem existsUnique_stagnationPoint_vel {kPlus kMinus : ℝ → ℝ}
    (hkPlus_cont : ContinuousOn kPlus (Set.Icc 0 1))
    (hkMinus_cont : ContinuousOn kMinus (Set.Icc 0 1))
    (hkPlus_anti : StrictAntiOn kPlus (Set.Icc 0 1))
    (hkMinus_mono : StrictMonoOn kMinus (Set.Icc 0 1))
    (hkPlus0 : 0 < kPlus 0) (hkPlus1 : kPlus 1 = 0)
    (hkMinus0 : kMinus 0 = 0) (hkMinus1 : 0 < kMinus 1) :
    ∃! c ∈ Set.Ioo (0 : ℝ) 1,
      outerAdvectionVel (fun s _ ↦ kPlus s) (fun s _ ↦ kMinus s) c 0 = 0 := by
  obtain ⟨c, ⟨hc_ioo, hc_eq⟩, hc_uniq⟩ :=
    existsUnique_stagnationPoint hkPlus_cont hkMinus_cont hkPlus_anti hkMinus_mono
      hkPlus0 hkPlus1 hkMinus0 hkMinus1
  refine ⟨c, ⟨hc_ioo, ?_⟩, fun c' ⟨hc'_ioo, hc'_eq⟩ ↦ hc_uniq c' ⟨hc'_ioo, ?_⟩⟩
  · simp only [outerAdvectionVel_apply, sub_eq_zero]
    exact hc_eq.symm
  · simp only [outerAdvectionVel_apply, sub_eq_zero] at hc'_eq
    exact hc'_eq.symm

/-- Under `∂K / ∂s < 0` on `(0, 1)` and continuity on `[0, 1]`, the outer advection velocity
`s ↦ outerAdvectionVel kPlus kMinus s t` is strictly decreasing on `[0, 1]`. -/
theorem outerAdvectionVel_strictAnti_of_deriv_neg
    {kPlus kMinus : ℝ → ℝ → ℝ} {t : ℝ}
    (hcont : ContinuousOn (fun s ↦ outerAdvectionVel kPlus kMinus s t) (Set.Icc 0 1))
    (hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun y ↦ outerAdvectionVel kPlus kMinus y t) s < 0) :
    StrictAntiOn (fun s ↦ outerAdvectionVel kPlus kMinus s t) (Set.Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) 1) hcont ?_
  rwa [interior_Icc]

end EndpointBoundaryLayers

end

end Papers.arxiv_2603_15217
