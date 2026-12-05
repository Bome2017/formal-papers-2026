module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Syver Døving Agdestein, "Time integration as
filtering: a space–time discretization-aware LES formulation", arXiv:2606.17759 (v1),
https://arxiv.org/abs/2606.17759v1. Original paper copyright (c) 2026 Syver Døving Agdestein,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv_2606_17759/README.md.
-/
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fully Discrete Space–Time Filter-Swap, Periodic Grid Calculus, and Burgers LES Fluxes

Formalizes the fully discrete multi-scale coarse-graining identities, periodic finite-volume grid
calculus, discrete kinetic-energy and resolved-scale dissipation balances, energy-conserving central
versus first-order upwind Burgers numerical fluxes, and a-priori diagnostic quantities (coarse CFL
number and four-term residual flux shares) from Section 4 (with discrete counterparts of Sections
2–3) of Syver Døving Agdestein, *"Time integration as filtering: a space–time discretization-aware
LES formulation"*, `arXiv:2606.17759v1`.

1. **Multi-scale fine-to-coarse discrete filter-swap and exact DNS reproduction**:
   Coarse cells of width $h = K\,\Delta x$ aggregate $K \ge 1$ fine cells (with coarse and fine
   centers coinciding for odd $K = 2 m + 1$, e.g. $K = 45$), and coarse steps $\tau = M\,\Delta t$
   aggregate $M \ge 1$ fine forward-Euler steps. Both discrete box filters telescope interior
   differences, so coarse forward Euler driven by `recordedCoarseTargetFlux` reproduces the
   spatially box-filtered fine DNS `fineFVRollout` identically at every step $n$ and multiplier $M$.
2. **Periodic finite-volume grid calculus, kinetic energy, and resolved-scale dissipation**:
   On `ZMod N → ℝ`, defines `periodicGridMean`, `periodicFaceGrad`, `periodicFluxDiv`,
   `periodicFVStep`, `periodicKineticEnergy`, and `periodicDissipationRate`
   ($D_k := -\langle r_k\,\partial_x^h v\rangle$), proving periodic mass conservation, summation by
   parts, and the forward-Euler kinetic-energy balance with non-negative time-step energy injection.
3. **Energy-conserving central versus first-order upwind Burgers fluxes**:
   Proves exact zero convective dissipation for `burgersCentralConvFlux` (hence forward-Euler
   energy growth on non-equilibrium inviscid profiles) and unconditional non-negative convective
   dissipation for `burgersUpwindConvFlux` when $h > 0$, with a strict positivity witness on
   `ZMod 3`.
4. **Coarse CFL number and residual share fractions**:
   Formalizes `coarseCFLNumber` ($\tau \max_i |v_i| / h$) and `residualTermShare`
   ($\langle |r_k| \rangle / \sum_l \langle |r_l| \rangle$), proving step scaling, pointwise speed
   bounds, unit-interval bounds, and exact partition of unity.

## Main declarations

* **Multi-scale discrete filter-swap (`ℤ → ℝ`)**: `fineCellCenter`, `coarseCellMidpoint`,
  `coarseCellMidpoint_odd_eq_fineCellCenter`, `coarseCellMidpoint_fortyFive_eq_fineCellCenter`,
  `fineFVStep`, `fineFVRollout`, `discreteSpatialBoxFilter`, `discreteSpatialBoxFilter_periodic`,
  `discreteSpatialBoxFilter_flux_diff`, `discreteTemporalBoxFilter`,
  `discreteTemporalBoxFilter_forwardDiff`, `recordedCoarseTargetFlux`,
  `discreteSpatialBoxFilter_fineFVRollout_step`,
  `coarseFVRollout_recordedTargetFlux_eq_filtered_fineDNS`.
* **Periodic grid calculus and dissipation (`ZMod N → ℝ`)**: `periodicGridMean`, `periodicFaceGrad`,
  `periodicFluxDiv`, `periodicFVStep`, `periodicKineticEnergy`,
  `periodicGridMean_periodicFluxDiv_eq_zero`, `periodicGridMean_periodicFVStep`,
  `periodicGridMean_mul_periodicFluxDiv`, `periodicDissipationRate`,
  `periodicKineticEnergy_periodicFVStep`, `periodicEulerEnergyInjection_nonneg`.
* **Burgers fluxes and diagnostics (`ZMod N → ℝ`)**: `burgersCentralConvFlux`,
  `burgersCentralViscFlux`, `periodicDissipationRate_burgersCentralConvFlux`,
  `periodicDissipationRate_burgersCentralViscFlux`,
  `periodicKineticEnergy_le_periodicFVStep_burgersCentralConvFlux`,
  `periodicKineticEnergy_lt_periodicFVStep_burgersCentralConvFlux`, `burgersUpwindConvFlux`,
  `burgersUpwindViscFlux`, `periodicDissipationRate_burgersUpwindConvFlux_nonneg`,
  `periodicDissipationRate_burgersUpwindConvFlux_zmod3_pos`, `coarseCFLNumber`,
  `coarseCFLNumber_nonneg`, `coarseCFLNumber_mul_step`, `abs_mul_div_le_coarseCFLNumber`,
  `residualTermShare`, `residualTermShare_nonneg`, `residualTermShare_le_one`,
  `sum_residualTermShare_eq_one`.

## Source correspondence

* `agdestein.tex`:
  * Section 2 (`\label{ag:sec:theory}`, `\label{ag:eq:space-rst}`, `\label{ag:eq:time-swap}`,
    `\label{ag:eq:st-filtered}`, lines 98–148) & Section 4 (`\label{ag:sec:experiment}`, lines
    221–232): multi-scale discrete filter-swap and exact forward-Euler DNS reproduction.
  * Section 4 (`\label{ag:sec:experiment}`, `\label{ag:fig:fractions}`, `\label{ag:fig:error}`,
    lines 227–275, 304–327): periodic grid calculus, dissipation rates, central vs upwind Burgers
    fluxes, coarse CFL number, and four-term residual flux shares.
-/

@[expose] public section

namespace Papers.arxiv_2606_17759

/-! ### 1. Multi-Scale Fine-to-Coarse Discrete Filter-Swap and Exact DNS Reproduction -/

section DiscreteMultiScale

/-- Center $x_0 + (j + \tfrac{1}{2})\,\Delta x$ of fine cell
$[x_0 + j\,\Delta x, x_0 + (j + 1)\,\Delta x]$. -/
noncomputable def fineCellCenter (x₀ dx : ℝ) (j : ℤ) : ℝ := x₀ + ((j : ℝ) + 1 / 2) * dx
theorem fineCellCenter_def (x₀ dx : ℝ) :
    fineCellCenter x₀ dx = fun j : ℤ ↦ x₀ + ((j : ℝ) + 1 / 2) * dx := rfl
@[simp, grind =] theorem fineCellCenter_apply (x₀ dx : ℝ) (j : ℤ) :
    fineCellCenter x₀ dx j = x₀ + ((j : ℝ) + 1 / 2) * dx := rfl

/-- Midpoint of coarse cell $[x_0 + K I\,\Delta x, x_0 + K (I + 1)\,\Delta x]$ aggregating $K$ fine
cells of width $\Delta x$. -/
noncomputable def coarseCellMidpoint (x₀ dx : ℝ) (K : ℕ) (I : ℤ) : ℝ :=
  ((x₀ + K * I * dx) + (x₀ + K * (I + 1) * dx)) / 2
theorem coarseCellMidpoint_def (x₀ dx : ℝ) (K : ℕ) :
    coarseCellMidpoint x₀ dx K =
      fun I : ℤ ↦ ((x₀ + K * I * dx) + (x₀ + K * (I + 1) * dx)) / 2 := rfl
@[simp, grind =] theorem coarseCellMidpoint_apply (x₀ dx : ℝ) (K : ℕ) (I : ℤ) :
    coarseCellMidpoint x₀ dx K I = ((x₀ + K * I * dx) + (x₀ + K * (I + 1) * dx)) / 2 := rfl

/-- For odd refinement ratio $K = 2 m + 1$, coarse cell $I$ shares its midpoint with fine cell
$(2 m + 1) I + m$. -/
theorem coarseCellMidpoint_odd_eq_fineCellCenter (x₀ dx : ℝ) (m : ℕ) (I : ℤ) :
    coarseCellMidpoint x₀ dx (2 * m + 1) I =
      fineCellCenter x₀ dx ((2 * m + 1) * I + (m : ℤ)) := by
  simp only [coarseCellMidpoint_apply, fineCellCenter_apply]; push_cast; ring

/-- Specialization to the Burgers experiment ratio $K = 45 = 2 \cdot 22 + 1$ ($13\,500 \to 300$). -/
theorem coarseCellMidpoint_fortyFive_eq_fineCellCenter (x₀ dx : ℝ) (I : ℤ) :
    coarseCellMidpoint x₀ dx 45 I = fineCellCenter x₀ dx (45 * I + 22) := by
  simpa using coarseCellMidpoint_odd_eq_fineCellCenter x₀ dx 22 I

/-- Parity sharpness: for even ratio $K = 2 m$ and $\Delta x \ne 0$, no fine cell center coincides
with `coarseCellMidpoint x₀ dx (2 * m) I`. -/
theorem coarseCellMidpoint_even_ne_fineCellCenter {dx : ℝ} (hdx : dx ≠ 0)
    (x₀ : ℝ) (m : ℕ) (I j : ℤ) :
    coarseCellMidpoint x₀ dx (2 * m) I ≠ fineCellCenter x₀ dx j := by
  intro hEq
  simp only [coarseCellMidpoint_apply, fineCellCenter_apply] at hEq
  have hsub : (((x₀ + ↑(2 * m) * (I : ℝ) * dx + (x₀ + ↑(2 * m) * ((I : ℝ) + 1) * dx)) / 2) -
      (x₀ + ((j : ℝ) + 1 / 2) * dx)) * 2 = 0 := by rw [hEq, sub_self, zero_mul]
  push_cast at hsub
  have hfac : ((2 * (2 * (m : ℝ) * (I : ℝ) + (m : ℝ) - (j : ℝ)) - 1)) * dx = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hpar | hdx0
  · have hint : ((2 * (2 * (m : ℤ) * I + (m : ℤ) - j) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast; linarith
    have hintZ : 2 * (2 * (m : ℤ) * I + (m : ℤ) - j) = 1 := Int.cast_injective hint
    omega
  · exact hdx hdx0

/-- Forward-Euler finite-volume step on `ℤ → ℝ`, with `fineFlux j` at right face $x_{j + 1/2}$. -/
noncomputable def fineFVStep (dx dt : ℝ) (fineFlux : ℤ → ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  u j - (dt / dx) * (fineFlux j - fineFlux (j - 1))
theorem fineFVStep_def (dx dt : ℝ) (fineFlux u : ℤ → ℝ) :
    fineFVStep dx dt fineFlux u = fun j ↦ u j - (dt / dx) * (fineFlux j - fineFlux (j - 1)) := rfl
@[simp, grind =] theorem fineFVStep_apply (dx dt : ℝ) (fineFlux u : ℤ → ℝ) (j : ℤ) :
    fineFVStep dx dt fineFlux u j = u j - (dt / dx) * (fineFlux j - fineFlux (j - 1)) := rfl
/-- Zero time step leaves a fine-grid profile unchanged. -/
theorem fineFVStep_zero_dt (dx : ℝ) (fineFlux u : ℤ → ℝ) (j : ℤ) :
    fineFVStep dx 0 fineFlux u j = u j := by simp
/-- A spatially constant flux leaves any fine-grid profile unchanged under `fineFVStep`. -/
theorem fineFVStep_const_flux (dx dt c : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    fineFVStep dx dt (fun _ ↦ c) u j = u j := by simp
/-- Periodicity of both the state and the interface flux is preserved by `fineFVStep`. -/
theorem fineFVStep_periodic {dx dt : ℝ} {fineFlux u : ℤ → ℝ} {P : ℤ}
    (hFlux : Function.Periodic fineFlux P) (hu : Function.Periodic u P) :
    Function.Periodic (fineFVStep dx dt fineFlux u) P := fun j ↦ by
  simp only [fineFVStep_apply, hu j, hFlux j, show j + P - 1 = (j - 1) + P by ring, hFlux (j - 1)]

/-- Multi-step forward-Euler rollout on `ℤ → ℝ` driven by interface fluxes `fineFluxSeq`. -/
noncomputable def fineFVRollout (dx dt : ℝ) (fineFluxSeq : ℕ → ℤ → ℝ) (u₀ : ℤ → ℝ) :
    ℕ → ℤ → ℝ
  | 0 => u₀
  | k + 1 => fineFVStep dx dt (fineFluxSeq k) (fineFVRollout dx dt fineFluxSeq u₀ k)
@[simp, grind =] theorem fineFVRollout_zero (dx dt : ℝ) (fineFluxSeq : ℕ → ℤ → ℝ) (u₀ : ℤ → ℝ) :
    fineFVRollout dx dt fineFluxSeq u₀ 0 = u₀ := rfl
@[simp, grind =] theorem fineFVRollout_succ (dx dt : ℝ) (fineFluxSeq : ℕ → ℤ → ℝ) (u₀ : ℤ → ℝ)
    (k : ℕ) : fineFVRollout dx dt fineFluxSeq u₀ (k + 1) =
      fineFVStep dx dt (fineFluxSeq k) (fineFVRollout dx dt fineFluxSeq u₀ k) := rfl
/-- Semigroup rollout law: `k₁ + k₂` steps split into `k₁` steps followed by `k₂` shifted steps. -/
theorem fineFVRollout_add (dx dt : ℝ) (fineFluxSeq : ℕ → ℤ → ℝ) (u₀ : ℤ → ℝ) (k₁ k₂ : ℕ) :
    fineFVRollout dx dt fineFluxSeq u₀ (k₁ + k₂) =
      fineFVRollout dx dt (fun m ↦ fineFluxSeq (k₁ + m))
        (fineFVRollout dx dt fineFluxSeq u₀ k₁) k₂ := by
  induction k₂ with
  | zero => rfl
  | succ k₂ ih => rw [Nat.add_succ, fineFVRollout_succ, fineFVRollout_succ, ih]
/-- Spatial periodicity of the initial state and flux sequence is preserved at every step. -/
theorem fineFVRollout_periodic {dx dt : ℝ} {fineFluxSeq : ℕ → ℤ → ℝ} {u₀ : ℤ → ℝ} {P : ℤ}
    (hFlux : ∀ k, Function.Periodic (fineFluxSeq k) P) (hu₀ : Function.Periodic u₀ P) (k : ℕ) :
    Function.Periodic (fineFVRollout dx dt fineFluxSeq u₀ k) P := by
  induction k with
  | zero => exact hu₀
  | succ k ih => exact fineFVStep_periodic (hFlux k) ih

/-- Discrete spatial top-hat filter averaging $K$ fine cells $\{K I, \dots, K I + K - 1\}$. -/
noncomputable def discreteSpatialBoxFilter (K : ℕ) (u : ℤ → ℝ) (I : ℤ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ r ∈ Finset.range K, u (K * I + (r : ℤ))
theorem discreteSpatialBoxFilter_def (K : ℕ) (u : ℤ → ℝ) :
    discreteSpatialBoxFilter K u =
      fun I ↦ (K : ℝ)⁻¹ * ∑ r ∈ Finset.range K, u (K * I + (r : ℤ)) := rfl
@[simp, grind =] theorem discreteSpatialBoxFilter_apply (K : ℕ) (u : ℤ → ℝ) (I : ℤ) :
    discreteSpatialBoxFilter K u I = (K : ℝ)⁻¹ * ∑ r ∈ Finset.range K, u (K * I + (r : ℤ)) := rfl
/-- Additivity of `discreteSpatialBoxFilter`. -/
theorem discreteSpatialBoxFilter_add (K : ℕ) (u v : ℤ → ℝ) (I : ℤ) :
    discreteSpatialBoxFilter K (fun j ↦ u j + v j) I =
      discreteSpatialBoxFilter K u I + discreteSpatialBoxFilter K v I := by
  simp only [discreteSpatialBoxFilter_apply, Finset.sum_add_distrib, mul_add]
/-- Subtraction linearity of `discreteSpatialBoxFilter`. -/
theorem discreteSpatialBoxFilter_sub (K : ℕ) (u v : ℤ → ℝ) (I : ℤ) :
    discreteSpatialBoxFilter K (fun j ↦ u j - v j) I =
      discreteSpatialBoxFilter K u I - discreteSpatialBoxFilter K v I := by
  simp only [discreteSpatialBoxFilter_apply, Finset.sum_sub_distrib, mul_sub]
/-- Scalar-multiplication linearity of `discreteSpatialBoxFilter`. -/
theorem discreteSpatialBoxFilter_const_mul (K : ℕ) (c : ℝ) (u : ℤ → ℝ) (I : ℤ) :
    discreteSpatialBoxFilter K (fun j ↦ c * u j) I = c * discreteSpatialBoxFilter K u I := by
  simp only [discreteSpatialBoxFilter_apply, ← Finset.mul_sum]; ring
/-- For $K > 0$, `discreteSpatialBoxFilter K` preserves constant profiles. -/
theorem discreteSpatialBoxFilter_const {K : ℕ} (hK : 0 < K) (c : ℝ) (I : ℤ) :
    discreteSpatialBoxFilter K (fun _ ↦ c) I = c := by
  simp only [discreteSpatialBoxFilter_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), one_mul]
/-- At unit refinement ratio $K = 1$, `discreteSpatialBoxFilter 1` is the identity on `ℤ → ℝ`. -/
theorem discreteSpatialBoxFilter_one (u : ℤ → ℝ) (I : ℤ) :
    discreteSpatialBoxFilter 1 u I = u I := by simp
/-- Coarse-graining a `(K * N)`-periodic fine profile yields an `N`-periodic coarse profile. -/
theorem discreteSpatialBoxFilter_periodic {K N : ℕ} {u : ℤ → ℝ}
    (hu : Function.Periodic u (K * N : ℤ)) :
    Function.Periodic (discreteSpatialBoxFilter K u) (N : ℤ) := fun I ↦ by
  simp only [discreteSpatialBoxFilter_apply]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show (K : ℤ) * (I + (N : ℤ)) + (r : ℤ) = ((K : ℤ) * I + (r : ℤ)) + (K * N : ℤ) by ring,
    hu ((K : ℤ) * I + (r : ℤ))]

private lemma sum_range_int_sub_pred (f : ℤ → ℝ) (a : ℤ) (K : ℕ) :
    ∑ r ∈ Finset.range K, (f (a + (r : ℤ)) - f (a + (r : ℤ) - 1)) =
      f (a + (K : ℤ) - 1) - f (a - 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, show a + ↑(K + 1) - 1 = a + (K : ℤ) by omega]; ring

/-- **Discrete spatial filter-swap**: for $K > 0$ and $\Delta x \ne 0$, box-filtering fine flux
differences telescopes interior fine faces into the coarse boundary flux difference across
$h = K\,\Delta x$. -/
theorem discreteSpatialBoxFilter_flux_diff {K : ℕ} {dx : ℝ} (hK : 0 < K) (hdx : dx ≠ 0)
    (fineFlux : ℤ → ℝ) (I : ℤ) :
    discreteSpatialBoxFilter K (fun j ↦ (fineFlux j - fineFlux (j - 1)) / dx) I =
      (fineFlux (K * (I + 1) - 1) - fineFlux (K * I - 1)) / ((K : ℝ) * dx) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [discreteSpatialBoxFilter_apply, ← Finset.sum_div,
    sum_range_int_sub_pred fineFlux ((K : ℤ) * I) K,
    show (K : ℤ) * I + (K : ℤ) - 1 = (K : ℤ) * (I + 1) - 1 by ring,
    eq_div_iff (mul_ne_zero hKne hdx)]
  have h1 : (K : ℝ)⁻¹ * ((fineFlux (K * (I + 1) - 1) - fineFlux (K * I - 1)) / dx) * (K * dx) =
      ((K : ℝ)⁻¹ * K) * (((fineFlux (K * (I + 1) - 1) - fineFlux (K * I - 1)) / dx) * dx) := by
    ring
  rw [h1, inv_mul_cancel₀ hKne, one_mul, div_mul_cancel₀ _ hdx]

/-- Discrete temporal top-hat filter averaging $M$ fine steps $\{k_0, \dots, k_0 + M - 1\}$. -/
noncomputable def discreteTemporalBoxFilter (M : ℕ) (g : ℕ → ℝ) (k₀ : ℕ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, g (k₀ + m)
theorem discreteTemporalBoxFilter_def (M : ℕ) (g : ℕ → ℝ) :
    discreteTemporalBoxFilter M g = fun k₀ ↦ (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, g (k₀ + m) := rfl
@[simp, grind =] theorem discreteTemporalBoxFilter_apply (M : ℕ) (g : ℕ → ℝ) (k₀ : ℕ) :
    discreteTemporalBoxFilter M g k₀ = (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, g (k₀ + m) := rfl
/-- Additivity of `discreteTemporalBoxFilter`. -/
theorem discreteTemporalBoxFilter_add (M : ℕ) (g₁ g₂ : ℕ → ℝ) (k₀ : ℕ) :
    discreteTemporalBoxFilter M (fun k ↦ g₁ k + g₂ k) k₀ =
      discreteTemporalBoxFilter M g₁ k₀ + discreteTemporalBoxFilter M g₂ k₀ := by
  simp only [discreteTemporalBoxFilter_apply, Finset.sum_add_distrib, mul_add]
/-- Subtraction linearity of `discreteTemporalBoxFilter`. -/
theorem discreteTemporalBoxFilter_sub (M : ℕ) (g₁ g₂ : ℕ → ℝ) (k₀ : ℕ) :
    discreteTemporalBoxFilter M (fun k ↦ g₁ k - g₂ k) k₀ =
      discreteTemporalBoxFilter M g₁ k₀ - discreteTemporalBoxFilter M g₂ k₀ := by
  simp only [discreteTemporalBoxFilter_apply, Finset.sum_sub_distrib, mul_sub]
/-- Scalar-multiplication linearity of `discreteTemporalBoxFilter`. -/
theorem discreteTemporalBoxFilter_const_mul (M : ℕ) (c : ℝ) (g : ℕ → ℝ) (k₀ : ℕ) :
    discreteTemporalBoxFilter M (fun k ↦ c * g k) k₀ = c * discreteTemporalBoxFilter M g k₀ := by
  simp only [discreteTemporalBoxFilter_apply, ← Finset.mul_sum]; ring
/-- For $M > 0$, `discreteTemporalBoxFilter M` preserves constant sequences. -/
theorem discreteTemporalBoxFilter_const {M : ℕ} (hM : 0 < M) (c : ℝ) (k₀ : ℕ) :
    discreteTemporalBoxFilter M (fun _ ↦ c) k₀ = c := by
  simp only [discreteTemporalBoxFilter_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), one_mul]
/-- At unit step ratio $M = 1$, `discreteTemporalBoxFilter 1` is the identity on `ℕ → ℝ`. -/
theorem discreteTemporalBoxFilter_one (g : ℕ → ℝ) (k₀ : ℕ) :
    discreteTemporalBoxFilter 1 g k₀ = g k₀ := by simp

private lemma sum_range_nat_forward_sub (g : ℕ → ℝ) (k₀ M : ℕ) :
    ∑ m ∈ Finset.range M, (g (k₀ + m + 1) - g (k₀ + m)) = g (k₀ + M) - g k₀ := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]; ring

/-- **Discrete temporal filter-swap**: for $M > 0$ and $\Delta t \ne 0$, time-averaging fine forward
differences over $M$ steps yields the coarse forward time difference over $\tau = M\,\Delta t$. -/
theorem discreteTemporalBoxFilter_forwardDiff {M : ℕ} {dt : ℝ} (hM : 0 < M) (hdt : dt ≠ 0)
    (g : ℕ → ℝ) (k₀ : ℕ) :
    discreteTemporalBoxFilter M (fun k ↦ (g (k + 1) - g k) / dt) k₀ =
      (g (k₀ + M) - g k₀) / ((M : ℝ) * dt) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [discreteTemporalBoxFilter_apply, ← Finset.sum_div, sum_range_nat_forward_sub g k₀ M,
    eq_div_iff (mul_ne_zero hMne hdt)]
  have h1 : (M : ℝ)⁻¹ * ((g (k₀ + M) - g k₀) / dt) * ((M : ℝ) * dt) =
      ((M : ℝ)⁻¹ * M) * (((g (k₀ + M) - g k₀) / dt) * dt) := by ring
  rw [h1, inv_mul_cancel₀ hMne, one_mul, div_mul_cancel₀ _ hdt]

/-- Recorded target coarse face flux across right face $x_{K(I + 1) - 1/2}$ of coarse cell $I$ on
coarse step $n$, averaging `fineFluxSeq` over $\{n M, \dots, n M + M - 1\}$. -/
noncomputable def recordedCoarseTargetFlux (K M : ℕ) (fineFluxSeq : ℕ → ℤ → ℝ)
    (n : ℕ) (I : ℤ) : ℝ :=
  discreteTemporalBoxFilter M (fun k ↦ fineFluxSeq k (K * (I + 1) - 1)) (n * M)
theorem recordedCoarseTargetFlux_def (K M : ℕ) (fineFluxSeq : ℕ → ℤ → ℝ) (n : ℕ) :
    recordedCoarseTargetFlux K M fineFluxSeq n =
      fun I ↦ discreteTemporalBoxFilter M (fun k ↦ fineFluxSeq k (K * (I + 1) - 1)) (n * M) := rfl
@[simp, grind =] theorem recordedCoarseTargetFlux_apply (K M : ℕ) (fineFluxSeq : ℕ → ℤ → ℝ)
    (n : ℕ) (I : ℤ) : recordedCoarseTargetFlux K M fineFluxSeq n I =
      discreteTemporalBoxFilter M (fun k ↦ fineFluxSeq k (K * (I + 1) - 1)) (n * M) := rfl

private lemma discreteSpatialBoxFilter_fineFVRollout_fineDiff
    {K : ℕ} {dx dt : ℝ} (hK : 0 < K) (hdx : dx ≠ 0) (hdt : dt ≠ 0)
    (fineFluxSeq : ℕ → ℤ → ℝ) (u₀ : ℤ → ℝ) (k : ℕ) (I : ℤ) :
    (discreteSpatialBoxFilter K (fineFVRollout dx dt fineFluxSeq u₀ (k + 1)) I -
        discreteSpatialBoxFilter K (fineFVRollout dx dt fineFluxSeq u₀ k) I) / dt =
      -(fineFluxSeq k (K * (I + 1) - 1) - fineFluxSeq k (K * I - 1)) / ((K : ℝ) * dx) := by
  let u := fineFVRollout dx dt fineFluxSeq u₀ k
  have hpt : (fun j ↦ (fineFVStep dx dt (fineFluxSeq k) u j - u j) / dt) =
      fun j ↦ (-1 : ℝ) * ((fineFluxSeq k j - fineFluxSeq k (j - 1)) / dx) := funext fun j ↦ by
    simp only [fineFVStep_apply]
    rw [show u j - dt / dx * (fineFluxSeq k j - fineFluxSeq k (j - 1)) - u j =
        -(dt * ((fineFluxSeq k j - fineFluxSeq k (j - 1)) / dx)) by ring,
      neg_div, mul_div_cancel_left₀ _ hdt, neg_one_mul]
  have hdiv : (discreteSpatialBoxFilter K (fineFVRollout dx dt fineFluxSeq u₀ (k + 1)) I -
      discreteSpatialBoxFilter K u I) / dt =
      discreteSpatialBoxFilter K (fun j ↦ (fineFVStep dx dt (fineFluxSeq k) u j - u j) / dt) I := by
    rw [fineFVRollout_succ, ← discreteSpatialBoxFilter_sub]
    simp only [discreteSpatialBoxFilter_apply, ← Finset.sum_div]; ring
  rw [hdiv, hpt, discreteSpatialBoxFilter_const_mul, discreteSpatialBoxFilter_flux_diff hK hdx]
  ring

/-- **Single-coarse-step exact reproduction**: for $K > 0$, $M > 0$, $\Delta x \ne 0$, and
$\Delta t \ne 0$, one coarse forward-Euler step with `recordedCoarseTargetFlux` advances the
spatially filtered fine DNS from $n M$ to $(n + 1) M$ with zero residual. -/
theorem discreteSpatialBoxFilter_fineFVRollout_step
    {K M : ℕ} {dx dt : ℝ} (hK : 0 < K) (hM : 0 < M) (hdx : dx ≠ 0) (hdt : dt ≠ 0)
    (fineFluxSeq : ℕ → ℤ → ℝ) (u₀ : ℤ → ℝ) (n : ℕ) (I : ℤ) :
    fineFVStep ((K : ℝ) * dx) ((M : ℝ) * dt)
        (recordedCoarseTargetFlux K M fineFluxSeq n)
        (discreteSpatialBoxFilter K (fineFVRollout dx dt fineFluxSeq u₀ (n * M))) I =
      discreteSpatialBoxFilter K (fineFVRollout dx dt fineFluxSeq u₀ ((n + 1) * M)) I := by
  let g : ℕ → ℝ := fun k ↦ discreteSpatialBoxFilter K (fineFVRollout dx dt fineFluxSeq u₀ k) I
  have hMdt : (M : ℝ) * dt ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne') hdt
  have htime := discreteTemporalBoxFilter_forwardDiff hM hdt g (n * M)
  have hfun : (fun k ↦ (g (k + 1) - g k) / dt) = fun k ↦ (-(1 / ((K : ℝ) * dx))) *
      (fineFluxSeq k (K * (I + 1) - 1) - fineFluxSeq k (K * I - 1)) := funext fun k ↦ by
    rw [discreteSpatialBoxFilter_fineFVRollout_fineDiff hK hdx hdt]; ring
  rw [hfun, discreteTemporalBoxFilter_const_mul, discreteTemporalBoxFilter_sub,
    show discreteTemporalBoxFilter M (fun k ↦ fineFluxSeq k (K * I - 1)) (n * M) =
      recordedCoarseTargetFlux K M fineFluxSeq n (I - 1) by
      simp only [recordedCoarseTargetFlux_apply, sub_add_cancel]] at htime
  have h1 := congr_arg (· * ((M : ℝ) * dt)) htime
  rw [div_mul_cancel₀ _ hMdt] at h1
  rw [Nat.succ_mul n M, fineFVStep_apply]
  change g (n * M) - ((M : ℝ) * dt / ((K : ℝ) * dx)) *
      (recordedCoarseTargetFlux K M fineFluxSeq n I -
        recordedCoarseTargetFlux K M fineFluxSeq n (I - 1)) = g (n * M + M)
  rw [show g (n * M + M) = g (n * M) + (g (n * M + M) - g (n * M)) by ring, ← h1]
  dsimp only [recordedCoarseTargetFlux]; ring

/-- **Exact fully discrete space–time reproduction**: for $K > 0$, $M > 0$, $\Delta x \ne 0$, and
$\Delta t \ne 0$, coarse forward Euler on width $h = K\,\Delta x$ and step $\tau = M\,\Delta t$
driven by `recordedCoarseTargetFlux` reproduces the spatially box-filtered fine DNS at every coarse
step $n \in \mathbb{N}$ and coarse cell $I \in \mathbb{Z}$. -/
theorem coarseFVRollout_recordedTargetFlux_eq_filtered_fineDNS
    {K M : ℕ} {dx dt : ℝ} (hK : 0 < K) (hM : 0 < M) (hdx : dx ≠ 0) (hdt : dt ≠ 0)
    (fineFluxSeq : ℕ → ℤ → ℝ) (u₀ : ℤ → ℝ) (n : ℕ) (I : ℤ) :
    fineFVRollout ((K : ℝ) * dx) ((M : ℝ) * dt)
        (recordedCoarseTargetFlux K M fineFluxSeq)
        (discreteSpatialBoxFilter K u₀) n I =
      discreteSpatialBoxFilter K (fineFVRollout dx dt fineFluxSeq u₀ (n * M)) I := by
  induction n generalizing I with
  | zero => simp
  | succ n ih =>
    rw [fineFVRollout_succ, funext ih,
      discreteSpatialBoxFilter_fineFVRollout_step hK hM hdx hdt fineFluxSeq u₀ n I]

end DiscreteMultiScale

/-! ### 2. Periodic Finite-Volume Grid Calculus, Kinetic Energy, and Dissipation -/

section PeriodicOperators
variable {N : ℕ}

/-- Periodic forward face difference $(\partial_x^h v)_{i + 1/2} := (v_{i + 1} - v_i) / h$. -/
noncomputable def periodicFaceGrad (h : ℝ) (v : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  (v (i + 1) - v i) / h
theorem periodicFaceGrad_def (h : ℝ) (v : ZMod N → ℝ) :
    periodicFaceGrad h v = fun i ↦ (v (i + 1) - v i) / h := rfl
@[simp, grind =] theorem periodicFaceGrad_apply (h : ℝ) (v : ZMod N → ℝ) (i : ZMod N) :
    periodicFaceGrad h v i = (v (i + 1) - v i) / h := rfl
/-- Constant periodic profiles have zero face gradient. -/
theorem periodicFaceGrad_const (h c : ℝ) (i : ZMod N) :
    periodicFaceGrad h (fun _ : ZMod N ↦ c) i = 0 := by simp

/-- Cell-centered periodic flux divergence $(F_i - F_{i - 1}) / h$ on `ZMod N`. -/
noncomputable def periodicFluxDiv (h : ℝ) (F : ZMod N → ℝ) (i : ZMod N) : ℝ := (F i - F (i - 1)) / h
theorem periodicFluxDiv_def (h : ℝ) (F : ZMod N → ℝ) :
    periodicFluxDiv h F = fun i ↦ (F i - F (i - 1)) / h := rfl
@[simp, grind =] theorem periodicFluxDiv_apply (h : ℝ) (F : ZMod N → ℝ) (i : ZMod N) :
    periodicFluxDiv h F i = (F i - F (i - 1)) / h := rfl
/-- Constant periodic fluxes have zero discrete divergence. -/
theorem periodicFluxDiv_const (h c : ℝ) (i : ZMod N) :
    periodicFluxDiv h (fun _ : ZMod N ↦ c) i = 0 := by simp
/-- Index-shift duality between `periodicFluxDiv` and `periodicFaceGrad`. -/
theorem periodicFluxDiv_add_one (h : ℝ) (F : ZMod N → ℝ) (i : ZMod N) :
    periodicFluxDiv h F (i + 1) = periodicFaceGrad h F i := by simp

/-- Explicit forward-Euler step $v_i^{n+1} := v_i^n - \tau\,(\partial_x^h F)_i$ on `ZMod N`. -/
noncomputable def periodicFVStep (h τ : ℝ) (F v : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  v i - τ * periodicFluxDiv h F i
theorem periodicFVStep_def (h τ : ℝ) (F v : ZMod N → ℝ) :
    periodicFVStep h τ F v = fun i ↦ v i - τ * periodicFluxDiv h F i := rfl
@[simp, grind =] theorem periodicFVStep_apply (h τ : ℝ) (F v : ZMod N → ℝ) (i : ZMod N) :
    periodicFVStep h τ F v i = v i - τ * periodicFluxDiv h F i := rfl
/-- Compatibility between `periodicFVStep` on `ZMod N` and `fineFVStep` on the lift to `ℤ`. -/
theorem periodicFVStep_lift_eq_fineFVStep (h τ : ℝ) (F v : ZMod N → ℝ) (I : ℤ) :
    periodicFVStep h τ F v (I : ZMod N) =
      fineFVStep h τ (fun J : ℤ ↦ F (J : ZMod N)) (fun J : ℤ ↦ v (J : ZMod N)) I := by
  simp only [periodicFVStep_apply, periodicFluxDiv_apply, fineFVStep_apply, Int.cast_sub,
    Int.cast_one]; ring
end PeriodicOperators

section PeriodicGridCalculus

variable {N : ℕ} [NeZero N]

/-- Discrete spatial grid average $\langle w \rangle := N^{-1} \sum_i w_i$ on `ZMod N`. -/
noncomputable def periodicGridMean (w : ZMod N → ℝ) : ℝ := (N : ℝ)⁻¹ * ∑ i : ZMod N, w i
theorem periodicGridMean_def (w : ZMod N → ℝ) :
    periodicGridMean w = (N : ℝ)⁻¹ * ∑ i : ZMod N, w i := rfl
@[simp, grind =] theorem periodicGridMean_zero :
    periodicGridMean (0 : ZMod N → ℝ) = 0 := by simp [periodicGridMean_def]
/-- The grid average of a constant periodic profile equals that constant. -/
@[simp] theorem periodicGridMean_const (c : ℝ) : periodicGridMean (fun _ : ZMod N ↦ c) = c := by
  simp only [periodicGridMean_def, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_mul]
/-- Additivity of `periodicGridMean`. -/
theorem periodicGridMean_add (w₁ w₂ : ZMod N → ℝ) :
    periodicGridMean (fun i ↦ w₁ i + w₂ i) = periodicGridMean w₁ + periodicGridMean w₂ := by
  simp only [periodicGridMean_def, Finset.sum_add_distrib, mul_add]
/-- Subtraction linearity of `periodicGridMean`. -/
theorem periodicGridMean_sub (w₁ w₂ : ZMod N → ℝ) :
    periodicGridMean (fun i ↦ w₁ i - w₂ i) = periodicGridMean w₁ - periodicGridMean w₂ := by
  simp only [periodicGridMean_def, Finset.sum_sub_distrib, mul_sub]
/-- Negation linearity of `periodicGridMean`. -/
theorem periodicGridMean_neg (w : ZMod N → ℝ) :
    periodicGridMean (fun i ↦ -w i) = -periodicGridMean w := by
  simp only [periodicGridMean_def, Finset.sum_neg_distrib, mul_neg]
/-- Scalar-multiplication linearity of `periodicGridMean`. -/
theorem periodicGridMean_const_mul (c : ℝ) (w : ZMod N → ℝ) :
    periodicGridMean (fun i ↦ c * w i) = c * periodicGridMean w := by
  simp only [periodicGridMean_def, ← Finset.mul_sum]; ring
/-- Non-negativity of `periodicGridMean` for pointwise non-negative grid functions. -/
theorem periodicGridMean_nonneg {w : ZMod N → ℝ} (hw : ∀ i, 0 ≤ w i) : 0 ≤ periodicGridMean w :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun i _ ↦ hw i)
/-- Strict positivity of `periodicGridMean` when `0 ≤ w i` everywhere and `0 < w i₀` somewhere. -/
theorem periodicGridMean_pos_of_nonneg {w : ZMod N → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hpos : ∃ i, 0 < w i) : 0 < periodicGridMean w := by
  rcases hpos with ⟨i₀, hi₀⟩
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))))
    (Finset.sum_pos' (fun i _ ↦ hw i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩)
/-- Translation invariance of `periodicGridMean` under `i ↦ i + k`. -/
theorem periodicGridMean_shift_add (w : ZMod N → ℝ) (k : ZMod N) :
    periodicGridMean (fun i ↦ w (i + k)) = periodicGridMean w :=
  congr_arg ((N : ℝ)⁻¹ * ·) (Equiv.sum_comp (Equiv.addRight k) w)
/-- Translation invariance of `periodicGridMean` under `i ↦ i - k`. -/
theorem periodicGridMean_shift_sub (w : ZMod N → ℝ) (k : ZMod N) :
    periodicGridMean (fun i ↦ w (i - k)) = periodicGridMean w :=
  congr_arg ((N : ℝ)⁻¹ * ·) (Equiv.sum_comp (Equiv.subRight k) w)

private lemma sum_zmod_add_one (f : ZMod N → ℝ) : (∑ i : ZMod N, f (i + 1)) = ∑ i : ZMod N, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) f
private lemma sum_zmod_sub_one (f : ZMod N → ℝ) : (∑ i : ZMod N, f (i - 1)) = ∑ i : ZMod N, f i :=
  Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) f

/-- Periodic telescoping: the spatial average of any discrete flux divergence vanishes. -/
@[simp, grind =] theorem periodicGridMean_periodicFluxDiv_eq_zero (h : ℝ) (F : ZMod N → ℝ) :
    periodicGridMean (periodicFluxDiv h F) = 0 := by
  simp only [periodicGridMean_def, periodicFluxDiv_apply, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [sum_zmod_sub_one F, sub_self, zero_div, mul_zero]
/-- Periodic telescoping: the spatial average of any discrete face gradient vanishes. -/
@[simp, grind =] theorem periodicGridMean_periodicFaceGrad_eq_zero (h : ℝ) (v : ZMod N → ℝ) :
    periodicGridMean (periodicFaceGrad h v) = 0 := by
  simp only [periodicGridMean_def, periodicFaceGrad_apply, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [sum_zmod_add_one v, sub_self, zero_div, mul_zero]
/-- **Exact periodic mass conservation**: `periodicFVStep` preserves the spatial mean. -/
@[simp, grind =] theorem periodicGridMean_periodicFVStep (h τ : ℝ) (F v : ZMod N → ℝ) :
    periodicGridMean (periodicFVStep h τ F v) = periodicGridMean v := by
  change periodicGridMean (fun i ↦ v i - τ * periodicFluxDiv h F i) = periodicGridMean v
  rw [periodicGridMean_sub, periodicGridMean_const_mul, periodicGridMean_periodicFluxDiv_eq_zero,
    mul_zero, sub_zero]

/-- **Discrete summation by parts on `ZMod N`**:
$\langle v \cdot \partial_x^h F \rangle = -\langle F \cdot \partial_x^h v \rangle$. -/
theorem periodicGridMean_mul_periodicFluxDiv (h : ℝ) (v F : ZMod N → ℝ) :
    periodicGridMean (fun i ↦ v i * periodicFluxDiv h F i) =
      -periodicGridMean (fun i ↦ F i * periodicFaceGrad h v i) := by
  simp only [periodicGridMean_def, periodicFluxDiv_apply, periodicFaceGrad_apply]
  have hptL : ∀ i : ZMod N,
      v i * ((F i - F (i - 1)) / h) = (v i * F i - v i * F (i - 1)) / h := fun i ↦ by ring
  have hptR : ∀ i : ZMod N,
      F i * ((v (i + 1) - v i) / h) = (v (i + 1) * F i - v i * F i) / h := fun i ↦ by ring
  have hshift : (∑ i : ZMod N, v i * F (i - 1)) = ∑ i : ZMod N, v (i + 1) * F i := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun j ↦ v j * F (j - 1))]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  simp_rw [hptL, hptR, ← Finset.sum_div, Finset.sum_sub_distrib, hshift]; ring

/-- Discrete kinetic energy $\frac{1}{2}\langle v^2 \rangle$ on the periodic grid `ZMod N`. -/
noncomputable def periodicKineticEnergy (v : ZMod N → ℝ) : ℝ :=
  (1 / 2) * periodicGridMean (fun i ↦ (v i) ^ 2)
theorem periodicKineticEnergy_def (v : ZMod N → ℝ) :
    periodicKineticEnergy v = (1 / 2) * periodicGridMean (fun i ↦ (v i) ^ 2) := rfl
@[simp, grind =] theorem periodicKineticEnergy_zero :
    periodicKineticEnergy (0 : ZMod N → ℝ) = 0 := by simp [periodicKineticEnergy_def]
/-- Non-negativity of discrete kinetic energy. -/
theorem periodicKineticEnergy_nonneg (v : ZMod N → ℝ) : 0 ≤ periodicKineticEnergy v :=
  mul_nonneg (by norm_num) (periodicGridMean_nonneg fun i ↦ sq_nonneg (v i))

/-- Resolved-scale dissipation rate $D(r, v) := -\langle r \cdot \partial_x^h v \rangle$. -/
noncomputable def periodicDissipationRate (h : ℝ) (r v : ZMod N → ℝ) : ℝ :=
  -periodicGridMean (fun i ↦ r i * periodicFaceGrad h v i)
theorem periodicDissipationRate_def (h : ℝ) (r v : ZMod N → ℝ) :
    periodicDissipationRate h r v = -periodicGridMean (fun i ↦ r i * periodicFaceGrad h v i) := rfl
@[simp, grind =] theorem periodicDissipationRate_zero_left (h : ℝ) (v : ZMod N → ℝ) :
    periodicDissipationRate h 0 v = 0 := by simp [periodicDissipationRate_def]
@[simp, grind =] theorem periodicDissipationRate_zero_right (h : ℝ) (r : ZMod N → ℝ) :
    periodicDissipationRate h r 0 = 0 := by simp [periodicDissipationRate_def]
/-- Summation-by-parts representation $D(F, v) = \langle v \cdot \partial_x^h F \rangle$. -/
theorem periodicDissipationRate_eq_periodicGridMean_mul_periodicFluxDiv
    (h : ℝ) (F v : ZMod N → ℝ) :
    periodicDissipationRate h F v = periodicGridMean (fun i ↦ v i * periodicFluxDiv h F i) := by
  rw [periodicDissipationRate_def, periodicGridMean_mul_periodicFluxDiv]
/-- A spatially constant flux exerts zero resolved-scale dissipation on any periodic profile. -/
theorem periodicDissipationRate_const_left (h c : ℝ) (v : ZMod N → ℝ) :
    periodicDissipationRate h (fun _ ↦ c) v = 0 := by
  rw [periodicDissipationRate_def, periodicGridMean_const_mul,
    periodicGridMean_periodicFaceGrad_eq_zero, mul_zero, neg_zero]
/-- Additivity of `periodicDissipationRate` in the flux argument. -/
theorem periodicDissipationRate_add (h : ℝ) (r₁ r₂ v : ZMod N → ℝ) :
    periodicDissipationRate h (fun i ↦ r₁ i + r₂ i) v =
      periodicDissipationRate h r₁ v + periodicDissipationRate h r₂ v := by
  simp only [periodicDissipationRate_def, add_mul, periodicGridMean_add]; ring
/-- Subtraction linearity of `periodicDissipationRate` in the flux argument. -/
theorem periodicDissipationRate_sub (h : ℝ) (r₁ r₂ v : ZMod N → ℝ) :
    periodicDissipationRate h (fun i ↦ r₁ i - r₂ i) v =
      periodicDissipationRate h r₁ v - periodicDissipationRate h r₂ v := by
  simp only [periodicDissipationRate_def, sub_mul, periodicGridMean_sub]; ring
/-- Scalar-multiplication linearity of `periodicDissipationRate` in the flux argument. -/
theorem periodicDissipationRate_smul (h c : ℝ) (r v : ZMod N → ℝ) :
    periodicDissipationRate h (fun i ↦ c * r i) v = c * periodicDissipationRate h r v := by
  rw [periodicDissipationRate_def, periodicDissipationRate_def,
    show (fun i ↦ c * r i * periodicFaceGrad h v i) =
      fun i ↦ c * (r i * periodicFaceGrad h v i) from funext fun _ ↦ by ring,
    periodicGridMean_const_mul]; ring

/-- **Forward-Euler discrete kinetic-energy balance**: separates semi-discrete flux dissipation
$-\tau\,D(F, v)$ from the quadratic Euler injection
$\frac{\tau^2}{2}\langle (\partial_x^h F)^2 \rangle$. -/
theorem periodicKineticEnergy_periodicFVStep (h τ : ℝ) (F v : ZMod N → ℝ) :
    periodicKineticEnergy (periodicFVStep h τ F v) - periodicKineticEnergy v =
      -τ * periodicDissipationRate h F v +
        (τ ^ 2 / 2) * periodicGridMean (fun i ↦ (periodicFluxDiv h F i) ^ 2) := by
  have hexp : (fun i ↦ (periodicFVStep h τ F v i) ^ 2 - (v i) ^ 2) =
      fun i ↦ (-2 * τ) * (v i * periodicFluxDiv h F i) +
        τ ^ 2 * (periodicFluxDiv h F i) ^ 2 := funext fun i ↦ by
    simp only [periodicFVStep_apply]; ring
  rw [periodicKineticEnergy_def, periodicKineticEnergy_def, ← mul_sub, ← periodicGridMean_sub, hexp,
    periodicGridMean_add, periodicGridMean_const_mul, periodicGridMean_const_mul,
    ← periodicDissipationRate_eq_periodicGridMean_mul_periodicFluxDiv]; ring

/-- Forward Euler always injects non-negative discrete kinetic energy relative to semi-discrete
dissipation. -/
theorem periodicEulerEnergyInjection_nonneg (h τ : ℝ) (F : ZMod N → ℝ) :
    0 ≤ (τ ^ 2 / 2) * periodicGridMean (fun i ↦ (periodicFluxDiv h F i) ^ 2) :=
  mul_nonneg (div_nonneg (sq_nonneg τ) (by norm_num))
    (periodicGridMean_nonneg fun i ↦ sq_nonneg (periodicFluxDiv h F i))
/-- Strict positivity of Euler energy injection when $\tau \ne 0$ and $\partial_x^h F \ne 0$. -/
theorem periodicEulerEnergyInjection_pos {h τ : ℝ} {F : ZMod N → ℝ} (hτ : τ ≠ 0)
    (hdiv : ∃ i, periodicFluxDiv h F i ≠ 0) :
    0 < (τ ^ 2 / 2) * periodicGridMean (fun i ↦ (periodicFluxDiv h F i) ^ 2) := by
  rcases hdiv with ⟨i₀, hi₀⟩
  exact mul_pos (div_pos (sq_pos_of_ne_zero hτ) (by norm_num))
    (periodicGridMean_pos_of_nonneg (fun i ↦ sq_nonneg (periodicFluxDiv h F i))
      ⟨i₀, sq_pos_of_ne_zero hi₀⟩)

end PeriodicGridCalculus

/-! ### 3. Energy-Conserving Central vs First-Order Upwind Burgers Numerical Fluxes -/

section BurgersFluxDefs
variable {N : ℕ}

/-- Central Burgers convective flux $(v_i^2 + v_i v_{i + 1} + v_{i + 1}^2) / 6$ on `ZMod N`. -/
noncomputable def burgersCentralConvFlux (v : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  ((v i) ^ 2 + v i * v (i + 1) + (v (i + 1)) ^ 2) / 6
theorem burgersCentralConvFlux_def (v : ZMod N → ℝ) :
    burgersCentralConvFlux v =
      fun i ↦ ((v i) ^ 2 + v i * v (i + 1) + (v (i + 1)) ^ 2) / 6 := rfl
@[simp, grind =] theorem burgersCentralConvFlux_apply (v : ZMod N → ℝ) (i : ZMod N) :
    burgersCentralConvFlux v i = ((v i) ^ 2 + v i * v (i + 1) + (v (i + 1)) ^ 2) / 6 := rfl
/-- Consistency of `burgersCentralConvFlux` with $c^2 / 2$ on constant states. -/
theorem burgersCentralConvFlux_const (c : ℝ) (i : ZMod N) :
    burgersCentralConvFlux (fun _ : ZMod N ↦ c) i = c ^ 2 / 2 := by
  simp only [burgersCentralConvFlux_apply]; ring

/-- Viscous Burgers numerical flux with energy-conserving central convection. -/
noncomputable def burgersCentralViscFlux (ν h : ℝ) (v : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  burgersCentralConvFlux v i - ν * periodicFaceGrad h v i
theorem burgersCentralViscFlux_def (ν h : ℝ) (v : ZMod N → ℝ) :
    burgersCentralViscFlux ν h v =
      fun i ↦ burgersCentralConvFlux v i - ν * periodicFaceGrad h v i := rfl
@[simp, grind =] theorem burgersCentralViscFlux_apply (ν h : ℝ) (v : ZMod N → ℝ) (i : ZMod N) :
    burgersCentralViscFlux ν h v i = burgersCentralConvFlux v i - ν * periodicFaceGrad h v i := rfl
/-- Consistency of `burgersCentralViscFlux` on constant states. -/
theorem burgersCentralViscFlux_const (ν h c : ℝ) (i : ZMod N) :
    burgersCentralViscFlux ν h (fun _ : ZMod N ↦ c) i = c ^ 2 / 2 := by
  simp only [burgersCentralViscFlux_apply, burgersCentralConvFlux_const, periodicFaceGrad_const,
    mul_zero, sub_zero]

/-- Engquist–Osher / Godunov first-order upwind Burgers convective flux on `ZMod N`. -/
noncomputable def burgersUpwindConvFlux (v : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  (max (v i) 0) ^ 2 / 2 + (min (v (i + 1)) 0) ^ 2 / 2
theorem burgersUpwindConvFlux_def (v : ZMod N → ℝ) :
    burgersUpwindConvFlux v = fun i ↦ (max (v i) 0) ^ 2 / 2 + (min (v (i + 1)) 0) ^ 2 / 2 := rfl
@[simp, grind =] theorem burgersUpwindConvFlux_apply (v : ZMod N → ℝ) (i : ZMod N) :
    burgersUpwindConvFlux v i = (max (v i) 0) ^ 2 / 2 + (min (v (i + 1)) 0) ^ 2 / 2 := rfl
/-- Consistency of `burgersUpwindConvFlux` with $c^2 / 2$ on constant states of arbitrary sign. -/
theorem burgersUpwindConvFlux_const (c : ℝ) (i : ZMod N) :
    burgersUpwindConvFlux (fun _ : ZMod N ↦ c) i = c ^ 2 / 2 := by
  rcases le_total 0 c with hc | hc <;>
    simp only [burgersUpwindConvFlux_apply, max_eq_left, max_eq_right, min_eq_left, min_eq_right,
      hc] <;> ring
/-- On right-going states ($0 \le v_i, v_{i + 1}$), `burgersUpwindConvFlux` equals $v_i^2 / 2$. -/
theorem burgersUpwindConvFlux_of_nonneg {v : ZMod N → ℝ} {i : ZMod N}
    (hi : 0 ≤ v i) (hi1 : 0 ≤ v (i + 1)) : burgersUpwindConvFlux v i = (v i) ^ 2 / 2 := by
  simp only [burgersUpwindConvFlux_apply, max_eq_left hi, min_eq_right hi1]; ring
/-- On left-going states ($v_i, v_{i+1} \le 0$), `burgersUpwindConvFlux` equals $v_{i+1}^2 / 2$. -/
theorem burgersUpwindConvFlux_of_nonpos {v : ZMod N → ℝ} {i : ZMod N}
    (hi : v i ≤ 0) (hi1 : v (i + 1) ≤ 0) : burgersUpwindConvFlux v i = (v (i + 1)) ^ 2 / 2 := by
  simp only [burgersUpwindConvFlux_apply, max_eq_right hi, min_eq_left hi1]; ring

/-- Viscous Burgers numerical flux with first-order upwind convection. -/
noncomputable def burgersUpwindViscFlux (ν h : ℝ) (v : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  burgersUpwindConvFlux v i - ν * periodicFaceGrad h v i
theorem burgersUpwindViscFlux_def (ν h : ℝ) (v : ZMod N → ℝ) :
    burgersUpwindViscFlux ν h v =
      fun i ↦ burgersUpwindConvFlux v i - ν * periodicFaceGrad h v i := rfl
@[simp, grind =] theorem burgersUpwindViscFlux_apply (ν h : ℝ) (v : ZMod N → ℝ) (i : ZMod N) :
    burgersUpwindViscFlux ν h v i = burgersUpwindConvFlux v i - ν * periodicFaceGrad h v i := rfl
/-- Consistency of `burgersUpwindViscFlux` on constant states. -/
theorem burgersUpwindViscFlux_const (ν h c : ℝ) (i : ZMod N) :
    burgersUpwindViscFlux ν h (fun _ : ZMod N ↦ c) i = c ^ 2 / 2 := by
  simp only [burgersUpwindViscFlux_apply, burgersUpwindConvFlux_const, periodicFaceGrad_const,
    mul_zero, sub_zero]
end BurgersFluxDefs

section BurgersDissipation
variable {N : ℕ} [NeZero N]

/-- **Exact zero convective dissipation** for `burgersCentralConvFlux` on every periodic profile. -/
@[simp, grind =] theorem periodicDissipationRate_burgersCentralConvFlux (h : ℝ) (v : ZMod N → ℝ) :
    periodicDissipationRate h (burgersCentralConvFlux v) v = 0 := by
  rw [periodicDissipationRate_def, periodicGridMean_def]
  have hprod : ∀ i : ZMod N, burgersCentralConvFlux v i * periodicFaceGrad h v i =
      ((v (i + 1)) ^ 3 - (v i) ^ 3) / (6 * h) := fun i ↦ by
    simp only [burgersCentralConvFlux_apply, periodicFaceGrad_apply]; ring
  simp_rw [hprod, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [sum_zmod_add_one (fun j ↦ (v j) ^ 3), sub_self, zero_div, mul_zero, neg_zero]

/-- **Pure molecular viscous dissipation**: `burgersCentralViscFlux` dissipates energy at rate
$\nu\,\langle (\partial_x^h v)^2 \rangle$. -/
theorem periodicDissipationRate_burgersCentralViscFlux (ν h : ℝ) (v : ZMod N → ℝ) :
    periodicDissipationRate h (burgersCentralViscFlux ν h v) v =
      ν * periodicGridMean (fun i ↦ (periodicFaceGrad h v i) ^ 2) := by
  change periodicDissipationRate h (fun i ↦ burgersCentralConvFlux v i - ν * periodicFaceGrad h v i)
    v = _
  rw [periodicDissipationRate_sub, periodicDissipationRate_burgersCentralConvFlux, zero_sub,
    periodicDissipationRate_smul, periodicDissipationRate_def]; simp only [sq]; ring

/-- Non-negativity of `periodicDissipationRate` for `burgersCentralViscFlux` when $\nu \ge 0$. -/
theorem periodicDissipationRate_burgersCentralViscFlux_nonneg {ν : ℝ} (hν : 0 ≤ ν) (h : ℝ)
    (v : ZMod N → ℝ) : 0 ≤ periodicDissipationRate h (burgersCentralViscFlux ν h v) v := by
  rw [periodicDissipationRate_burgersCentralViscFlux]
  exact mul_nonneg hν (periodicGridMean_nonneg fun i ↦ sq_nonneg (periodicFaceGrad h v i))

/-- **Inviscid no-model forward-Euler energy growth** with `burgersCentralConvFlux`. -/
theorem periodicKineticEnergy_le_periodicFVStep_burgersCentralConvFlux
    (h τ : ℝ) (v : ZMod N → ℝ) :
    periodicKineticEnergy v ≤
      periodicKineticEnergy (periodicFVStep h τ (burgersCentralConvFlux v) v) := by
  have hbal := periodicKineticEnergy_periodicFVStep h τ (burgersCentralConvFlux v) v
  rw [periodicDissipationRate_burgersCentralConvFlux, mul_zero, zero_add] at hbal
  linarith [periodicEulerEnergyInjection_nonneg h τ (burgersCentralConvFlux v)]

/-- **Strict inviscid forward-Euler energy injection** when $\tau \ne 0$ and the discrete central
flux divergence is nonzero somewhere. -/
theorem periodicKineticEnergy_lt_periodicFVStep_burgersCentralConvFlux
    {h τ : ℝ} {v : ZMod N → ℝ} (hτ : τ ≠ 0)
    (hdiv : ∃ i, periodicFluxDiv h (burgersCentralConvFlux v) i ≠ 0) :
    periodicKineticEnergy v <
      periodicKineticEnergy (periodicFVStep h τ (burgersCentralConvFlux v) v) := by
  have hbal := periodicKineticEnergy_periodicFVStep h τ (burgersCentralConvFlux v) v
  rw [periodicDissipationRate_burgersCentralConvFlux, mul_zero, zero_add] at hbal
  linarith [periodicEulerEnergyInjection_pos hτ hdiv]

private lemma burgersUpwind_interface_entropy_nonneg (a b : ℝ) :
    0 ≤ (b ^ 3 - a ^ 3) / 6 - (b - a) * ((max a 0) ^ 2 / 2 + (min b 0) ^ 2 / 2) := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_left ha, min_eq_right hb,
      show (b ^ 3 - a ^ 3) / 6 - (b - a) * (a ^ 2 / 2 + 0 ^ 2 / 2) =
        (b - a) ^ 2 * (b + 2 * a) / 6 by ring]; positivity
  · have hnb : 0 ≤ -b := by linarith
    rw [max_eq_left ha, min_eq_left hb,
      show (b ^ 3 - a ^ 3) / 6 - (b - a) * (a ^ 2 / 2 + b ^ 2 / 2) =
        (2 * a ^ 3 + 3 * a ^ 2 * (-b) + 3 * a * b ^ 2 + 2 * (-b) ^ 3) / 6 by ring]; positivity
  · have hna : 0 ≤ -a := by linarith
    rw [max_eq_right ha, min_eq_right hb,
      show (b ^ 3 - a ^ 3) / 6 - (b - a) * (0 ^ 2 / 2 + 0 ^ 2 / 2) =
        (b ^ 3 + (-a) ^ 3) / 6 by ring]; positivity
  · have hnb : 0 ≤ -2 * b - a := by linarith
    rw [max_eq_right ha, min_eq_left hb,
      show (b ^ 3 - a ^ 3) / 6 - (b - a) * (0 ^ 2 / 2 + b ^ 2 / 2) =
        (b - a) ^ 2 * (-2 * b - a) / 6 by ring]; positivity

/-- **Unconditional non-negative upwind convective dissipation**: for $h > 0$ and every
`v : ZMod N → ℝ`, `burgersUpwindConvFlux` has non-negative resolved-scale dissipation rate. -/
theorem periodicDissipationRate_burgersUpwindConvFlux_nonneg {h : ℝ} (hh : 0 < h)
    (v : ZMod N → ℝ) : 0 ≤ periodicDissipationRate h (burgersUpwindConvFlux v) v := by
  have hcubic : ∑ i : ZMod N, ((v (i + 1)) ^ 3 - (v i) ^ 3) / 6 = 0 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_zmod_add_one (fun j ↦ (v j) ^ 3),
      sub_self, zero_div]
  have hpt : ∀ i : ZMod N, burgersUpwindConvFlux v i * periodicFaceGrad h v i =
      ((v (i + 1) - v i) * burgersUpwindConvFlux v i) / h := fun i ↦ by
    simp only [periodicFaceGrad_apply]; ring
  have hrew : periodicDissipationRate h (burgersUpwindConvFlux v) v =
      (N : ℝ)⁻¹ * ((∑ i : ZMod N, (((v (i + 1)) ^ 3 - (v i) ^ 3) / 6 -
        (v (i + 1) - v i) * burgersUpwindConvFlux v i)) / h) := by
    rw [periodicDissipationRate_def, periodicGridMean_def]
    simp_rw [hpt, ← Finset.sum_div, Finset.sum_sub_distrib, hcubic, zero_sub]; ring
  rw [hrew]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (div_nonneg
    (Finset.sum_nonneg fun i _ ↦ burgersUpwind_interface_entropy_nonneg (v i) (v (i + 1))) hh.le)

/-- `burgersUpwindViscFlux` dissipates at least as much kinetic energy as `burgersCentralViscFlux`
for $h > 0$. -/
theorem periodicDissipationRate_burgersCentralViscFlux_le_burgersUpwindViscFlux
    (ν : ℝ) {h : ℝ} (hh : 0 < h) (v : ZMod N → ℝ) :
    periodicDissipationRate h (burgersCentralViscFlux ν h v) v ≤
      periodicDissipationRate h (burgersUpwindViscFlux ν h v) v := by
  have hdiff : (fun i ↦ burgersUpwindViscFlux ν h v i - burgersCentralViscFlux ν h v i) =
      fun i ↦ burgersUpwindConvFlux v i - burgersCentralConvFlux v i := funext fun i ↦ by
    simp only [burgersUpwindViscFlux_apply, burgersCentralViscFlux_apply]; ring
  have hsub := periodicDissipationRate_sub h (burgersUpwindViscFlux ν h v)
    (burgersCentralViscFlux ν h v) v
  rw [hdiff, periodicDissipationRate_sub, periodicDissipationRate_burgersCentralConvFlux,
    sub_zero] at hsub
  linarith [periodicDissipationRate_burgersUpwindConvFlux_nonneg hh v]

/-- Non-constant pulse profile on `ZMod 3` witnessing strict upwind dissipation and Euler growth. -/
def burgersPulseZMod3 (i : ZMod 3) : ℝ := if i = 0 then 1 else 0
theorem burgersPulseZMod3_def :
    burgersPulseZMod3 = fun i : ZMod 3 ↦ if i = 0 then 1 else 0 := rfl
@[simp, grind =] theorem burgersPulseZMod3_apply (i : ZMod 3) :
    burgersPulseZMod3 i = if i = 0 then 1 else 0 := rfl

/-- Exact upwind convective dissipation rate $1 / (6 h)$ of `burgersPulseZMod3` on `ZMod 3`. -/
theorem periodicDissipationRate_burgersUpwindConvFlux_zmod3_eq (h : ℝ) :
    periodicDissipationRate h (burgersUpwindConvFlux burgersPulseZMod3) burgersPulseZMod3 =
      1 / (6 * h) := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have h012 : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
  have h12 : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
  rw [periodicDissipationRate_def, periodicGridMean_def, huniv,
    Finset.sum_insert h012, Finset.sum_insert h12, Finset.sum_singleton]
  simp only [burgersUpwindConvFlux_apply, periodicFaceGrad_apply, burgersPulseZMod3_apply,
    zero_add, show (1 : ZMod 3) + 1 = 2 from rfl, show (2 : ZMod 3) + 1 = 0 by decide, ite_true,
    show ((1 : ZMod 3) = 0) ↔ False by decide, show ((2 : ZMod 3) = 0) ↔ False by decide, ite_false]
  norm_num; ring

/-- Concrete witness on `ZMod 3`: for $h > 0$, `burgersUpwindConvFlux` has strictly positive
convective dissipation on `burgersPulseZMod3`. -/
theorem periodicDissipationRate_burgersUpwindConvFlux_zmod3_pos {h : ℝ} (hh : 0 < h) :
    0 < periodicDissipationRate h (burgersUpwindConvFlux burgersPulseZMod3) burgersPulseZMod3 := by
  rw [periodicDissipationRate_burgersUpwindConvFlux_zmod3_eq]; positivity

/-- Concrete witness on `ZMod 3`: for $h > 0$ and $\tau \ne 0$, inviscid forward Euler with
`burgersCentralConvFlux` strictly increases kinetic energy on `burgersPulseZMod3`. -/
theorem periodicKineticEnergy_lt_periodicFVStep_burgersCentralConvFlux_zmod3
    {h τ : ℝ} (hh : 0 < h) (hτ : τ ≠ 0) :
    periodicKineticEnergy burgersPulseZMod3 <
      periodicKineticEnergy
        (periodicFVStep h τ (burgersCentralConvFlux burgersPulseZMod3) burgersPulseZMod3) := by
  refine periodicKineticEnergy_lt_periodicFVStep_burgersCentralConvFlux hτ ⟨1, ?_⟩
  simp only [periodicFluxDiv_apply, burgersCentralConvFlux_apply, burgersPulseZMod3_apply, sub_self,
    show (1 : ZMod 3) + 1 = 2 from rfl, zero_add, ite_true,
    show ((1 : ZMod 3) = 0) ↔ False by decide, show ((2 : ZMod 3) = 0) ↔ False by decide, ite_false,
    show ((0 ^ 2 + 0 * 0 + 0 ^ 2) / 6 - (1 ^ 2 + 1 * 0 + 0 ^ 2) / 6) / h = -1 / (6 * h) by ring]
  exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hh.ne')

end BurgersDissipation

/-! ### 4. Coarse CFL Number and Four-Term Residual Flux Shares -/

section Diagnostics

variable {N : ℕ} [NeZero N]

/-- Coarse CFL number $\tau \max_{i \in \mathbb{Z}/N\mathbb{Z}} |v_i| / h$ on `ZMod N`. -/
noncomputable def coarseCFLNumber (h τ : ℝ) (v : ZMod N → ℝ) : ℝ :=
  τ * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |v i|) / h
theorem coarseCFLNumber_def (h τ : ℝ) (v : ZMod N → ℝ) :
    coarseCFLNumber h τ v =
      τ * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |v i|) / h := rfl
@[simp, grind =] theorem coarseCFLNumber_zero_step (h : ℝ) (v : ZMod N → ℝ) :
    coarseCFLNumber h 0 v = 0 := by simp [coarseCFLNumber_def]
@[simp, grind =] theorem coarseCFLNumber_zero_field (h τ : ℝ) :
    coarseCFLNumber h τ (0 : ZMod N → ℝ) = 0 := by simp [coarseCFLNumber_def]
/-- Linear scaling of `coarseCFLNumber` in the coarse time step $\tau$. -/
theorem coarseCFLNumber_mul_step (h c τ : ℝ) (v : ZMod N → ℝ) :
    coarseCFLNumber h (c * τ) v = c * coarseCFLNumber h τ v := by
  simp only [coarseCFLNumber_def]; ring
/-- Evaluation of `coarseCFLNumber` on a constant velocity field `c`. -/
theorem coarseCFLNumber_const (h τ c : ℝ) :
    coarseCFLNumber h τ (fun _ : ZMod N ↦ c) = τ * |c| / h := by simp [coarseCFLNumber_def]
/-- Pointwise Courant bound $|v_i|\,\tau / h \le \mathrm{coarseCFLNumber}(h, \tau, v)$ for
$\tau \ge 0$ and $h > 0$. -/
theorem abs_mul_div_le_coarseCFLNumber {h τ : ℝ} (hh : 0 < h) (hτ : 0 ≤ τ)
    (v : ZMod N → ℝ) (i : ZMod N) : |v i| * τ / h ≤ coarseCFLNumber h τ v := by
  rw [coarseCFLNumber_def, mul_comm (|v i|) τ]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_univ i)) hτ) hh.le
/-- Non-negativity of `coarseCFLNumber` for $\tau \ge 0$ and $h > 0$. -/
theorem coarseCFLNumber_nonneg {h τ : ℝ} (hh : 0 < h) (hτ : 0 ≤ τ) (v : ZMod N → ℝ) :
    0 ≤ coarseCFLNumber h τ v :=
  (div_nonneg (mul_nonneg (abs_nonneg (v 0)) hτ) hh.le).trans
    (abs_mul_div_le_coarseCFLNumber hh hτ v 0)

/-- Relative share $\langle |r_k| \rangle / \sum_{l = 0}^{3} \langle |r_l| \rangle$ of the $k$-th
term in the four-part space–time residual flux decomposition. -/
noncomputable def residualTermShare (rTerms : Fin 4 → ZMod N → ℝ) (k : Fin 4) : ℝ :=
  periodicGridMean (fun i ↦ |rTerms k i|) / ∑ l : Fin 4, periodicGridMean (fun i ↦ |rTerms l i|)
theorem residualTermShare_def (rTerms : Fin 4 → ZMod N → ℝ) (k : Fin 4) :
    residualTermShare rTerms k = periodicGridMean (fun i ↦ |rTerms k i|) /
      ∑ l : Fin 4, periodicGridMean (fun i ↦ |rTerms l i|) := rfl
/-- The denominator of `residualTermShare` is positive iff some residual entry is nonzero. -/
theorem sum_periodicGridMean_abs_pos_iff (rTerms : Fin 4 → ZMod N → ℝ) :
    (0 < ∑ l : Fin 4, periodicGridMean (fun i ↦ |rTerms l i|)) ↔ ∃ l i, rTerms l i ≠ 0 := by
  refine ⟨fun hpos ↦ ?_, fun ⟨l₀, i₀, hne⟩ ↦ Finset.sum_pos'
    (fun l _ ↦ periodicGridMean_nonneg fun i ↦ abs_nonneg (rTerms l i))
    ⟨l₀, Finset.mem_univ l₀, periodicGridMean_pos_of_nonneg
      (fun i ↦ abs_nonneg (rTerms l₀ i)) ⟨i₀, abs_pos.mpr hne⟩⟩⟩
  by_contra hzero; push Not at hzero
  simp [fun l ↦ show periodicGridMean (fun i ↦ |rTerms l i|) = 0 by simp [hzero l]] at hpos
/-- Non-negativity of `residualTermShare rTerms k` when total residual magnitude is positive. -/
theorem residualTermShare_nonneg {rTerms : Fin 4 → ZMod N → ℝ}
    (hpos : 0 < ∑ l : Fin 4, periodicGridMean (fun i ↦ |rTerms l i|)) (k : Fin 4) :
    0 ≤ residualTermShare rTerms k :=
  div_nonneg (periodicGridMean_nonneg fun i ↦ abs_nonneg (rTerms k i)) hpos.le
/-- Upper bound `residualTermShare rTerms k ≤ 1` when total residual magnitude is positive. -/
theorem residualTermShare_le_one {rTerms : Fin 4 → ZMod N → ℝ}
    (hpos : 0 < ∑ l : Fin 4, periodicGridMean (fun i ↦ |rTerms l i|)) (k : Fin 4) :
    residualTermShare rTerms k ≤ 1 :=
  (div_le_one hpos).mpr (Finset.single_le_sum
    (fun l _ ↦ periodicGridMean_nonneg fun i ↦ abs_nonneg (rTerms l i)) (Finset.mem_univ k))
/-- **Partition of unity**: the four residual shares sum to $1$ whenever total residual magnitude is
strictly positive. -/
theorem sum_residualTermShare_eq_one {rTerms : Fin 4 → ZMod N → ℝ}
    (hpos : 0 < ∑ l : Fin 4, periodicGridMean (fun i ↦ |rTerms l i|)) :
    ∑ k : Fin 4, residualTermShare rTerms k = 1 := by
  simp only [residualTermShare_def, ← Finset.sum_div]; exact div_self hpos.ne'
/-- Scale invariance of `residualTermShare` under nonzero rescaling of all four residual terms. -/
theorem residualTermShare_const_mul {c : ℝ} (hc : c ≠ 0)
    (rTerms : Fin 4 → ZMod N → ℝ) (k : Fin 4) :
    residualTermShare (fun l i ↦ c * rTerms l i) k = residualTermShare rTerms k := by
  simp only [residualTermShare_def, abs_mul, periodicGridMean_const_mul, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr hc)

end Diagnostics

end Papers.arxiv_2606_17759
