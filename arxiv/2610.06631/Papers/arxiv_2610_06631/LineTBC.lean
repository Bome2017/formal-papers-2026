module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anis Bel Hadj Hassin and Matthias Ehrhardt, "Transparent Boundary Conditions for the
Time-Fractional Heat Equation on Metric Graphs", arXiv:2610.06631 (2026-10-05),
https://arxiv.org/abs/2610.06631. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2610.06631/README.md. -/

public import Papers.arxiv_2610_06631.Preliminaries

/-!
# Transparent Boundary Conditions for the Time-Fractional Heat Equation on a Line

Formalizes Section 3 (`\label{sec:line}`) of Anis Bel Hadj Hassin and Matthias Ehrhardt,
"Transparent Boundary Conditions for the Time-Fractional Heat Equation on Metric Graphs"
(`arXiv:2610.06631`, 2026-10-05):

- **Time-fractional heat equation**: `Papers.«arxiv-2610.06631».IsFractionalHeatSolOn`, together
with
  monotonicity, spatial reflection (`x ↦ -x`), and subtraction closure.
- **Standing Laplace-regularity predicates**:
`Papers.«arxiv-2610.06631».IsRightHalfLineLaplaceRegular`
  and `Papers.«arxiv-2610.06631».IsLeftHalfLineLaplaceRegular`, together with subtraction closure,
  time-continuity and measurability bridges, spatial derivative measurability/integrability,
  parametric differentiation of `PaleyWiener.oneSidedLaplace` on `[0, ∞)`, `(0, ∞)`, `(-∞, 0]`,
  and `(-∞, 0)`, and asymptotic boundedness as `x → ±∞`.
- **Laplace-domain exterior and interior branch formulas**:
  `Papers.«arxiv-2610.06631».oneSidedLaplace_exterior_sol_eq`,
  `Papers.«arxiv-2610.06631».oneSidedLaplace_exterior_flux_eq`,
  `Papers.«arxiv-2610.06631».oneSidedLaplace_interior_sol_eq`, and
  `Papers.«arxiv-2610.06631».oneSidedLaplace_interior_flux_eq`.
- **Exterior and interior transparent boundary conditions**:
  `Papers.«arxiv-2610.06631».exterior_fractional_tbc`,
  `Papers.«arxiv-2610.06631».exterior_fractional_tbc_caputo`,
  `Papers.«arxiv-2610.06631».interior_fractional_tbc`, and
  `Papers.«arxiv-2610.06631».interior_fractional_tbc_caputo`.
- **Kernel integrability and exterior uniqueness**:
  `Papers.«arxiv-2610.06631».intervalIntegrable_sub_rpow_half_order`,
  `Papers.«arxiv-2610.06631».integral_sub_rpow_half_order`,
  `Papers.«arxiv-2610.06631».riemannLiouvilleIntegrable_half_order_of_contDiffOn`,
  `Papers.«arxiv-2610.06631».intervalIntegrable_sub_rpow_half_order_mul_deriv_of_contDiffOn`, and
  `Papers.«arxiv-2610.06631».exterior_fractional_heat_unique`.

## Main declarations

- `Papers.«arxiv-2610.06631».IsFractionalHeatSolOn`,
`Papers.«arxiv-2610.06631».isFractionalHeatSolOn_def`,
  `Papers.«arxiv-2610.06631».isFractionalHeatSolOn_iff`,
  `Papers.«arxiv-2610.06631».IsFractionalHeatSolOn.mono`,
  `Papers.«arxiv-2610.06631».IsFractionalHeatSolOn.reflect`,
  `Papers.«arxiv-2610.06631».IsFractionalHeatSolOn.sub`.
- `Papers.«arxiv-2610.06631».IsRightHalfLineLaplaceRegular`,
  `Papers.«arxiv-2610.06631».isRightHalfLineLaplaceRegular_def`,
  `Papers.«arxiv-2610.06631».isRightHalfLineLaplaceRegular_iff`,
  `Papers.«arxiv-2610.06631».IsRightHalfLineLaplaceRegular.absolutelyContinuousOnInterval`,
  `Papers.«arxiv-2610.06631».IsRightHalfLineLaplaceRegular.continuousOn_time`,
  `Papers.«arxiv-2610.06631».IsRightHalfLineLaplaceRegular.aestronglyMeasurable_time`,
  `Papers.«arxiv-2610.06631».IsRightHalfLineLaplaceRegular.integrableOn_laplace`,
  `Papers.«arxiv-2610.06631».IsRightHalfLineLaplaceRegular.integrableOn_laplace_deriv`,
  `Papers.«arxiv-2610.06631».IsRightHalfLineLaplaceRegular.hasDerivWithinAt_Ici`,
  `Papers.«arxiv-2610.06631».IsRightHalfLineLaplaceRegular.hasDerivWithinAt_derivWithin_Ioi`,
  `Papers.«arxiv-2610.06631».IsRightHalfLineLaplaceRegular.isBoundedUnder_atTop`,
  `Papers.«arxiv-2610.06631».IsRightHalfLineLaplaceRegular.aestronglyMeasurable_spatialDerivWithin`,
  `Papers.«arxiv-2610.06631».IsRightHalfLineLaplaceRegular.integrableOn_laplace_spatialDerivWithin`,
  `Papers.«arxiv-2610.06631».IsRightHalfLineLaplaceRegular.aestronglyMeasurable_iteratedDeriv2`,
  `Papers.«arxiv-2610.06631».IsRightHalfLineLaplaceRegular.hasDerivWithinAt_oneSidedLaplace_Ici`,
  `IsRightHalfLineLaplaceRegular.hasDerivWithinAt_oneSidedLaplace_deriv_Ioi`, and
  `Papers.«arxiv-2610.06631».IsRightHalfLineLaplaceRegular.sub`.
- `Papers.«arxiv-2610.06631».IsLeftHalfLineLaplaceRegular`,
  `Papers.«arxiv-2610.06631».isLeftHalfLineLaplaceRegular_def`,
  `Papers.«arxiv-2610.06631».isLeftHalfLineLaplaceRegular_iff`,
  `Papers.«arxiv-2610.06631».IsLeftHalfLineLaplaceRegular.sub`,
  `Papers.«arxiv-2610.06631».IsLeftHalfLineLaplaceRegular.absolutelyContinuousOnInterval`,
  `Papers.«arxiv-2610.06631».IsLeftHalfLineLaplaceRegular.continuousOn_time`,
  `Papers.«arxiv-2610.06631».IsLeftHalfLineLaplaceRegular.integrableOn_laplace`,
  `Papers.«arxiv-2610.06631».IsLeftHalfLineLaplaceRegular.integrableOn_laplace_deriv`,
  `Papers.«arxiv-2610.06631».IsLeftHalfLineLaplaceRegular.derivWithin_Ici_reflect`,
  `Papers.«arxiv-2610.06631».IsLeftHalfLineLaplaceRegular.hasDerivWithinAt_Iic`,
  `Papers.«arxiv-2610.06631».IsLeftHalfLineLaplaceRegular.hasDerivWithinAt_derivWithin_Iio`,
  `Papers.«arxiv-2610.06631».IsLeftHalfLineLaplaceRegular.hasDerivWithinAt_oneSidedLaplace_Iic`,
  `IsLeftHalfLineLaplaceRegular.hasDerivWithinAt_oneSidedLaplace_deriv_Iio`, and
  `Papers.«arxiv-2610.06631».IsLeftHalfLineLaplaceRegular.isBoundedUnder_atBot`.
- `Papers.«arxiv-2610.06631».oneSidedLaplace_exterior_sol_eq`,
  `Papers.«arxiv-2610.06631».oneSidedLaplace_exterior_flux_eq`,
  `Papers.«arxiv-2610.06631».oneSidedLaplace_interior_sol_eq`,
  `Papers.«arxiv-2610.06631».oneSidedLaplace_interior_flux_eq`.
- `Papers.«arxiv-2610.06631».exterior_fractional_tbc`,
  `Papers.«arxiv-2610.06631».exterior_fractional_tbc_caputo`.
- `Papers.«arxiv-2610.06631».intervalIntegrable_sub_rpow_half_order`,
  `Papers.«arxiv-2610.06631».integral_sub_rpow_half_order`,
  `Papers.«arxiv-2610.06631».riemannLiouvilleIntegrable_half_order_of_contDiffOn`,
  `Papers.«arxiv-2610.06631».intervalIntegrable_sub_rpow_half_order_mul_deriv_of_contDiffOn`.
- `Papers.«arxiv-2610.06631».exterior_fractional_heat_unique`.
- `Papers.«arxiv-2610.06631».interior_fractional_tbc`,
  `Papers.«arxiv-2610.06631».interior_fractional_tbc_caputo`.
-
`Papers.«arxiv-2610.06631».exists_isRightHalfLineLaplaceRegular_and_isFractionalHeatSolOn_ne_zero`.

## Source correspondence

* `paper-6.tex`, Section 3 (`\label{sec:line}`):
  - `\eqref{eq:fracheat}`: `Papers.«arxiv-2610.06631».IsFractionalHeatSolOn`,
    `Papers.«arxiv-2610.06631».IsFractionalHeatSolOn.reflect`,
    `Papers.«arxiv-2610.06631».IsFractionalHeatSolOn.sub`.
  - `\label{ass:regularity}` (with Section 2, lines 277--282):
    `Papers.«arxiv-2610.06631».IsRightHalfLineLaplaceRegular`,
    `Papers.«arxiv-2610.06631».IsLeftHalfLineLaplaceRegular`.
  - `\eqref{eq:LTflux}` and Laplace-domain exterior branch formula:
    `Papers.«arxiv-2610.06631».oneSidedLaplace_exterior_sol_eq`,
    `Papers.«arxiv-2610.06631».oneSidedLaplace_exterior_flux_eq`.
  - `\label{thm:exterior}` (`\eqref{eq:TBCext}`):
    `Papers.«arxiv-2610.06631».exterior_fractional_tbc`,
    `Papers.«arxiv-2610.06631».exterior_fractional_tbc_caputo`.
  - `\label{rem:integrable}`:
    `Papers.«arxiv-2610.06631».intervalIntegrable_sub_rpow_half_order`,
    `Papers.«arxiv-2610.06631».integral_sub_rpow_half_order`,
    `Papers.«arxiv-2610.06631».riemannLiouvilleIntegrable_half_order_of_contDiffOn`,
    `Papers.«arxiv-2610.06631».intervalIntegrable_sub_rpow_half_order_mul_deriv_of_contDiffOn`.
  - `\label{prop:uniqueness}`: `Papers.«arxiv-2610.06631».exterior_fractional_heat_unique`.
  - `\label{thm:interior}` (`\eqref{eq:TBCint}`):
    `Papers.«arxiv-2610.06631».interior_fractional_tbc`,
    `Papers.«arxiv-2610.06631».interior_fractional_tbc_caputo`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2610_06631

/-! ### Time-Fractional Heat Equation Predicate -/

private lemma deriv_comp_neg_eq (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ f (-y)) x = -deriv f (-x) := by
  by_cases hf : DifferentiableAt ℝ f (-x)
  · exact (hf.hasDerivAt.comp x (hasDerivAt_neg x)).deriv.trans (by ring)
  · have hnf : ¬ DifferentiableAt ℝ (fun y ↦ f (-y)) x := by
      intro h
      have h' : DifferentiableAt ℝ (fun y ↦ f (-y)) (-(-x)) := (neg_neg x).symm ▸ h
      have h1 : DifferentiableAt ℝ (fun y ↦ f (-(-y))) (-x) :=
        h'.comp (-x) (hasDerivAt_neg (-x)).differentiableAt
      have hcongr : (fun y ↦ f (-(-y))) = f := funext fun y ↦ by simp
      rw [hcongr] at h1
      exact hf h1
    rw [deriv_zero_of_not_differentiableAt hnf, deriv_zero_of_not_differentiableAt hf, neg_zero]

private lemma iteratedDeriv_two_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 (fun y ↦ f (-y)) x = iteratedDeriv 2 f (-x) := by
  rw [iteratedDeriv_succ', iteratedDeriv_one, iteratedDeriv_succ', iteratedDeriv_one]
  have hd : deriv (fun y ↦ f (-y)) = fun y ↦ -deriv f (-y) := funext (deriv_comp_neg_eq f)
  rw [hd]
  change deriv (-(fun y ↦ deriv f (-y))) x = deriv (deriv f) (-x)
  rw [deriv.neg, deriv_comp_neg_eq, neg_neg]

/-- Solution predicate for the time-fractional heat equation
$D_t^\beta u(x, t) = \kappa^2 \partial_x^2 u(x, t)$ for all $x \in S$ and $t > 0$. -/
def IsFractionalHeatSolOn (S : Set ℝ) (β κ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ S, ∀ t > 0, caputoTimeDeriv β (u x) t = κ ^ 2 * iteratedDeriv 2 (fun y ↦ u y t) x

/-- Definitional unfolding of `Papers.«arxiv-2610.06631».IsFractionalHeatSolOn`. -/
lemma isFractionalHeatSolOn_def (S : Set ℝ) (β κ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsFractionalHeatSolOn S β κ u =
      ∀ x ∈ S, ∀ t > 0,
        caputoTimeDeriv β (u x) t = κ ^ 2 * iteratedDeriv 2 (fun y ↦ u y t) x :=
  rfl

/-- Characterization of `Papers.«arxiv-2610.06631».IsFractionalHeatSolOn`. -/
@[simp, grind =] theorem isFractionalHeatSolOn_iff {S : Set ℝ} {β κ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsFractionalHeatSolOn S β κ u ↔
      ∀ x ∈ S, ∀ t > 0,
        caputoTimeDeriv β (u x) t = κ ^ 2 * iteratedDeriv 2 (fun y ↦ u y t) x :=
  Iff.rfl

/-- Restriction of `IsFractionalHeatSolOn` to a subset. -/
theorem IsFractionalHeatSolOn.mono {S T : Set ℝ} {β κ : ℝ} {u : ℝ → ℝ → ℝ}
    (hST : T ⊆ S) (hu : IsFractionalHeatSolOn S β κ u) :
    IsFractionalHeatSolOn T β κ u :=
  fun x hx t ht ↦ hu x (hST hx) t ht

/-- Spatial reflection $v(x, t) := u(-x, t)$ preserves solutions from $(-\infty, 0)$ to
$(0, \infty)$. -/
theorem IsFractionalHeatSolOn.reflect {β κ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsFractionalHeatSolOn (Iio 0) β κ u) :
    IsFractionalHeatSolOn (Ioi 0) β κ (fun x t ↦ u (-x) t) := by
  intro x hx t ht
  rw [iteratedDeriv_two_comp_neg (fun y ↦ u y t) x]
  exact hu (-x) (neg_lt_zero.mpr hx) t ht

/-- Linearity under subtraction for `IsFractionalHeatSolOn` on an open spatial set $S$, assuming
time differentiability, Riemann–Liouville integrability of $\partial_t u_i$ for $\beta \neq 1$,
and twice spatial differentiability on $S$. -/
theorem IsFractionalHeatSolOn.sub {S : Set ℝ} {β κ : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hS : IsOpen S)
    (hu₁ : IsFractionalHeatSolOn S β κ u₁) (hu₂ : IsFractionalHeatSolOn S β κ u₂)
    (ht₁ : ∀ x ∈ S, ∀ t > 0, DifferentiableAt ℝ (u₁ x) t)
    (ht₂ : ∀ x ∈ S, ∀ t > 0, DifferentiableAt ℝ (u₂ x) t)
    (hrl₁ : β ≠ 1 → ∀ x ∈ S, ∀ t > 0,
      MeasureTheory.RiemannLiouvilleIntegrable (1 - β) 0 (deriv (u₁ x)) t)
    (hrl₂ : β ≠ 1 → ∀ x ∈ S, ∀ t > 0,
      MeasureTheory.RiemannLiouvilleIntegrable (1 - β) 0 (deriv (u₂ x)) t)
    (hx₁ : ∀ t > 0, ∀ x ∈ S,
      DifferentiableAt ℝ (fun y ↦ u₁ y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u₁ y t)) x)
    (hx₂ : ∀ t > 0, ∀ x ∈ S,
      DifferentiableAt ℝ (fun y ↦ u₂ y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u₂ y t)) x) :
    IsFractionalHeatSolOn S β κ (u₁ - u₂) := by
  intro x hx t ht
  have hcap : caputoTimeDeriv β ((u₁ - u₂) x) t =
      caputoTimeDeriv β (u₁ x) t - caputoTimeDeriv β (u₂ x) t :=
    caputoTimeDeriv_sub
      (fun τ hτ ↦ ht₁ x hx τ hτ.1) (fun τ hτ ↦ ht₂ x hx τ hτ.1)
      (fun _ ↦ ht₁ x hx t ht) (fun _ ↦ ht₂ x hx t ht)
      (fun hβ ↦ hrl₁ hβ x hx t ht) (fun hβ ↦ hrl₂ hβ x hx t ht)
  have hderiv_ev :
      deriv (fun y ↦ (u₁ - u₂) y t) =ᶠ[𝓝 x]
        fun y ↦ deriv (fun z ↦ u₁ z t) y - deriv (fun z ↦ u₂ z t) y := by
    filter_upwards [hS.mem_nhds hx] with y hy
    exact deriv_sub (hx₁ t ht y hy).1 (hx₂ t ht y hy).1
  have hiter : iteratedDeriv 2 (fun y ↦ (u₁ - u₂) y t) x =
      iteratedDeriv 2 (fun y ↦ u₁ y t) x - iteratedDeriv 2 (fun y ↦ u₂ y t) x := by
    have hdsub :
        HasDerivAt (fun y ↦ deriv (fun z ↦ u₁ z t) y - deriv (fun z ↦ u₂ z t) y)
          (deriv (deriv (fun y ↦ u₁ y t)) x - deriv (deriv (fun y ↦ u₂ y t)) x) x :=
      (hx₁ t ht x hx).2.hasDerivAt.sub (hx₂ t ht x hx).2.hasDerivAt
    rw [iteratedDeriv_succ', iteratedDeriv_one, iteratedDeriv_succ', iteratedDeriv_one,
      iteratedDeriv_succ', iteratedDeriv_one, hderiv_ev.deriv_eq, hdsub.deriv]
  rw [hcap, hiter, hu₁ x hx t ht, hu₂ x hx t ht]
  ring

/-! ### Standing Laplace-Regularity Predicates -/

/-- Standing Laplace-transform and spatial/temporal regularity predicate on the right half-line
$[0, \infty)$:
1. $t \mapsto u(x, t)$ is locally absolutely continuous on $[0, T]$ for all $x \ge 0$ and $T > 0$;
2. $t \mapsto \mathrm{e}^{-s t} u(x, t)$ and $t \mapsto \mathrm{e}^{-s t} \partial_t u(x, t)$ are
   integrable on $(0, \infty)$ for all $x \ge 0$ and $\mathrm{Re}(s) > 0$;
3. $x \mapsto u(x, t)$ is differentiable within $[0, \infty)$ at every $x \ge 0$ for $t > 0$;
4. $x \mapsto \partial_x|_{[0, \infty)} u(x, t)$ is differentiable within $(0, \infty)$ at every
   $x > 0$ with derivative `iteratedDeriv 2 (fun y ↦ u y t) x` for $t > 0$;
5. $\partial_x|_{[0, \infty)} u$ is locally uniformly dominated under $\mathrm{e}^{-s t}$ on
   $[0, \infty)$ for every $\mathrm{Re}(s) > 0$;
6. $\partial_x^2 u$ is locally uniformly dominated under $\mathrm{e}^{-s t}$ on $(0, \infty)$ for
   every $\mathrm{Re}(s) > 0$;
7. $x \mapsto \|(\mathcal{L} u(x, \cdot))(s)\|$ is bounded as $x \to +\infty$ for
   $\mathrm{Re}(s) > 0$. -/
def IsRightHalfLineLaplaceRegular (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ≥ 0, ∀ T > 0, AbsolutelyContinuousOnInterval (u x) 0 T) ∧
  (∀ x ≥ 0, ∀ s : ℂ, 0 < s.re →
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (u x t : ℂ)) (Ioi 0) ∧
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((deriv (u x) t : ℝ) : ℂ)) (Ioi 0)) ∧
  (∀ t > 0, ∀ x ≥ 0,
    HasDerivWithinAt (fun y ↦ u y t) (derivWithin (fun y ↦ u y t) (Ici 0) x) (Ici 0) x) ∧
  (∀ t > 0, ∀ x > 0,
    HasDerivWithinAt (fun y ↦ derivWithin (fun z ↦ u z t) (Ici 0) y)
      (iteratedDeriv 2 (fun y ↦ u y t) x) (Ioi 0) x) ∧
  (∀ s : ℂ, 0 < s.re → ∀ x₀ ≥ (0 : ℝ), ∃ U ∈ 𝓝[Ici (0 : ℝ)] x₀, ∃ bound : ℝ → ℝ,
    IntegrableOn bound (Ioi 0) ∧
    ∀ x ∈ U, ∀ t > (0 : ℝ),
      ‖Complex.exp (-s * (t : ℂ)) * ((derivWithin (fun y ↦ u y t) (Ici 0) x : ℝ) : ℂ)‖ ≤
        bound t) ∧
  (∀ s : ℂ, 0 < s.re → ∀ x₀ > (0 : ℝ), ∃ U ∈ 𝓝[Ioi (0 : ℝ)] x₀, ∃ bound : ℝ → ℝ,
    IntegrableOn bound (Ioi 0) ∧
    ∀ x ∈ U, ∀ t > (0 : ℝ),
      ‖Complex.exp (-s * (t : ℂ)) * ((iteratedDeriv 2 (fun y ↦ u y t) x : ℝ) : ℂ)‖ ≤
        bound t) ∧
  (∀ s : ℂ, 0 < s.re →
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun x ↦ ‖PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u x t : ℂ)) s‖))

/-- Definitional unfolding of `Papers.«arxiv-2610.06631».IsRightHalfLineLaplaceRegular`. -/
lemma isRightHalfLineLaplaceRegular_def (u : ℝ → ℝ → ℝ) :
    IsRightHalfLineLaplaceRegular u =
      ((∀ x ≥ 0, ∀ T > 0, AbsolutelyContinuousOnInterval (u x) 0 T) ∧
      (∀ x ≥ 0, ∀ s : ℂ, 0 < s.re →
        IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (u x t : ℂ)) (Ioi 0) ∧
        IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((deriv (u x) t : ℝ) : ℂ))
          (Ioi 0)) ∧
      (∀ t > 0, ∀ x ≥ 0,
        HasDerivWithinAt (fun y ↦ u y t) (derivWithin (fun y ↦ u y t) (Ici 0) x) (Ici 0) x) ∧
      (∀ t > 0, ∀ x > 0,
        HasDerivWithinAt (fun y ↦ derivWithin (fun z ↦ u z t) (Ici 0) y)
          (iteratedDeriv 2 (fun y ↦ u y t) x) (Ioi 0) x) ∧
      (∀ s : ℂ, 0 < s.re → ∀ x₀ ≥ (0 : ℝ), ∃ U ∈ 𝓝[Ici (0 : ℝ)] x₀, ∃ bound : ℝ → ℝ,
        IntegrableOn bound (Ioi 0) ∧
        ∀ x ∈ U, ∀ t > (0 : ℝ),
          ‖Complex.exp (-s * (t : ℂ)) * ((derivWithin (fun y ↦ u y t) (Ici 0) x : ℝ) : ℂ)‖ ≤
            bound t) ∧
      (∀ s : ℂ, 0 < s.re → ∀ x₀ > (0 : ℝ), ∃ U ∈ 𝓝[Ioi (0 : ℝ)] x₀, ∃ bound : ℝ → ℝ,
        IntegrableOn bound (Ioi 0) ∧
        ∀ x ∈ U, ∀ t > (0 : ℝ),
          ‖Complex.exp (-s * (t : ℂ)) * ((iteratedDeriv 2 (fun y ↦ u y t) x : ℝ) : ℂ)‖ ≤
            bound t) ∧
      (∀ s : ℂ, 0 < s.re →
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
          (fun x ↦ ‖PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u x t : ℂ)) s‖))) :=
  rfl

/-- Characterization of `Papers.«arxiv-2610.06631».IsRightHalfLineLaplaceRegular`. -/
@[simp, grind =] theorem isRightHalfLineLaplaceRegular_iff {u : ℝ → ℝ → ℝ} :
    IsRightHalfLineLaplaceRegular u ↔
      (∀ x ≥ 0, ∀ T > 0, AbsolutelyContinuousOnInterval (u x) 0 T) ∧
      (∀ x ≥ 0, ∀ s : ℂ, 0 < s.re →
        IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (u x t : ℂ)) (Ioi 0) ∧
        IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((deriv (u x) t : ℝ) : ℂ))
          (Ioi 0)) ∧
      (∀ t > 0, ∀ x ≥ 0,
        HasDerivWithinAt (fun y ↦ u y t) (derivWithin (fun y ↦ u y t) (Ici 0) x) (Ici 0) x) ∧
      (∀ t > 0, ∀ x > 0,
        HasDerivWithinAt (fun y ↦ derivWithin (fun z ↦ u z t) (Ici 0) y)
          (iteratedDeriv 2 (fun y ↦ u y t) x) (Ioi 0) x) ∧
      (∀ s : ℂ, 0 < s.re → ∀ x₀ ≥ (0 : ℝ), ∃ U ∈ 𝓝[Ici (0 : ℝ)] x₀, ∃ bound : ℝ → ℝ,
        IntegrableOn bound (Ioi 0) ∧
        ∀ x ∈ U, ∀ t > (0 : ℝ),
          ‖Complex.exp (-s * (t : ℂ)) * ((derivWithin (fun y ↦ u y t) (Ici 0) x : ℝ) : ℂ)‖ ≤
            bound t) ∧
      (∀ s : ℂ, 0 < s.re → ∀ x₀ > (0 : ℝ), ∃ U ∈ 𝓝[Ioi (0 : ℝ)] x₀, ∃ bound : ℝ → ℝ,
        IntegrableOn bound (Ioi 0) ∧
        ∀ x ∈ U, ∀ t > (0 : ℝ),
          ‖Complex.exp (-s * (t : ℂ)) * ((iteratedDeriv 2 (fun y ↦ u y t) x : ℝ) : ℂ)‖ ≤
            bound t) ∧
      (∀ s : ℂ, 0 < s.re →
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
          (fun x ↦ ‖PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u x t : ℂ)) s‖)) :=
  Iff.rfl

section RightRegularAPI

/-- Local absolute continuity in $t$ on $[0, T]$ for every $x \ge 0$ and $T > 0$. -/
theorem IsRightHalfLineLaplaceRegular.absolutelyContinuousOnInterval {u : ℝ → ℝ → ℝ}
    (hreg : IsRightHalfLineLaplaceRegular u) {x T : ℝ} (hx : 0 ≤ x) (hT : 0 < T) :
    AbsolutelyContinuousOnInterval (u x) 0 T :=
  (isRightHalfLineLaplaceRegular_iff.mp hreg).1 x hx T hT

/-- Continuity of $t \mapsto u(x, t)$ on $[0, \infty)$ for every $x \ge 0$. -/
theorem IsRightHalfLineLaplaceRegular.continuousOn_time {u : ℝ → ℝ → ℝ}
    (hreg : IsRightHalfLineLaplaceRegular u) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousOn (u x) (Ici 0) := by
  intro t (ht : 0 ≤ t)
  have ht1 : 0 ≤ t + 1 := by linarith
  have hac := hreg.absolutelyContinuousOnInterval hx (show 0 < t + 1 by linarith)
  have hac_cont : ContinuousOn (u x) (Icc 0 (t + 1)) := by
    simpa [uIcc_of_le ht1] using hac.continuousOn
  have hcont : ContinuousWithinAt (u x) (Icc 0 (t + 1)) t :=
    hac_cont.continuousWithinAt ⟨ht, by linarith⟩
  have hnhds : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici 0] t := by
    rw [mem_nhdsWithin]
    refine ⟨Iio (t + 1), isOpen_Iio, by simp, fun τ hτ ↦ ⟨hτ.2, hτ.1.le⟩⟩
  exact hcont.mono_of_mem_nhdsWithin hnhds

/-- Measurability of $t \mapsto u(x, t)$ on $(0, \infty)$ for every $x \ge 0$. -/
theorem IsRightHalfLineLaplaceRegular.aestronglyMeasurable_time {u : ℝ → ℝ → ℝ}
    (hreg : IsRightHalfLineLaplaceRegular u) {x : ℝ} (hx : 0 ≤ x) :
    AEStronglyMeasurable (u x) (volume.restrict (Ioi (0 : ℝ))) :=
  ((hreg.continuousOn_time hx).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi

/-- Laplace integrability of $t \mapsto u(x, t)$ on $(0, \infty)$ for $x \ge 0$ and
$\mathrm{Re}(s) > 0$. -/
theorem IsRightHalfLineLaplaceRegular.integrableOn_laplace {u : ℝ → ℝ → ℝ}
    (hreg : IsRightHalfLineLaplaceRegular u) {x : ℝ} (hx : 0 ≤ x) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (u x t : ℂ)) (Ioi 0) :=
  ((isRightHalfLineLaplaceRegular_iff.mp hreg).2.1 x hx s hs).1

/-- Laplace integrability of $t \mapsto \partial_t u(x, t)$ on $(0, \infty)$ for $x \ge 0$ and
$\mathrm{Re}(s) > 0$. -/
theorem IsRightHalfLineLaplaceRegular.integrableOn_laplace_deriv {u : ℝ → ℝ → ℝ}
    (hreg : IsRightHalfLineLaplaceRegular u) {x : ℝ} (hx : 0 ≤ x) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((deriv (u x) t : ℝ) : ℂ)) (Ioi 0) :=
  ((isRightHalfLineLaplaceRegular_iff.mp hreg).2.1 x hx s hs).2

/-- Spatial differentiability within $[0, \infty)$ at every $x \ge 0$ and $t > 0$. -/
theorem IsRightHalfLineLaplaceRegular.hasDerivWithinAt_Ici {u : ℝ → ℝ → ℝ}
    (hreg : IsRightHalfLineLaplaceRegular u) {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    HasDerivWithinAt (fun y ↦ u y t) (derivWithin (fun y ↦ u y t) (Ici 0) x) (Ici 0) x :=
  (isRightHalfLineLaplaceRegular_iff.mp hreg).2.2.1 t ht x hx

/-- Spatial second differentiability within $(0, \infty)$ at every $x > 0$ and $t > 0$. -/
theorem IsRightHalfLineLaplaceRegular.hasDerivWithinAt_derivWithin_Ioi {u : ℝ → ℝ → ℝ}
    (hreg : IsRightHalfLineLaplaceRegular u) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    HasDerivWithinAt (fun y ↦ derivWithin (fun z ↦ u z t) (Ici 0) y)
      (iteratedDeriv 2 (fun y ↦ u y t) x) (Ioi 0) x :=
  (isRightHalfLineLaplaceRegular_iff.mp hreg).2.2.2.1 t ht x hx

/-- Asymptotic boundedness of $\|(\mathcal{L} u(x, \cdot))(s)\|$ as $x \to +\infty$ for
$\mathrm{Re}(s) > 0$. -/
theorem IsRightHalfLineLaplaceRegular.isBoundedUnder_atTop {u : ℝ → ℝ → ℝ}
    (hreg : IsRightHalfLineLaplaceRegular u) {s : ℂ} (hs : 0 < s.re) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun x ↦ ‖PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u x t : ℂ)) s‖) :=
  (isRightHalfLineLaplaceRegular_iff.mp hreg).2.2.2.2.2.2 s hs

private lemma aestronglyMeasurable_right_derivWithin {f : ℝ → ℝ → ℝ} {f' : ℝ → ℝ}
    {S : Set ℝ} {x₀ : ℝ}
    (hf_meas : ∀ n : ℕ,
      AEStronglyMeasurable (f (x₀ + ((n : ℝ) + 1)⁻¹)) (volume.restrict (Ioi (0 : ℝ))))
    (hf₀_meas : AEStronglyMeasurable (f x₀) (volume.restrict (Ioi (0 : ℝ))))
    (hmem : ∀ n : ℕ, x₀ + ((n : ℝ) + 1)⁻¹ ∈ S)
    (hderiv : ∀ t : ℝ, 0 < t → HasDerivWithinAt (fun y ↦ f y t) (f' t) S x₀) :
    AEStronglyMeasurable f' (volume.restrict (Ioi (0 : ℝ))) := by
  let F : ℕ → ℝ → ℝ := fun n t ↦ ((n : ℝ) + 1) * (f (x₀ + ((n : ℝ) + 1)⁻¹) t - f x₀ t)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioi (0 : ℝ))) := fun n ↦
    ((hf_meas n).sub hf₀_meas).const_mul ((n : ℝ) + 1)
  have hseq : Tendsto (fun n : ℕ ↦ x₀ + ((n : ℝ) + 1)⁻¹) atTop (𝓝[S \ {x₀}] x₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have ht : Tendsto (fun n : ℕ ↦ x₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 (x₀ + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [one_div, add_zero] using ht
    · refine Eventually.of_forall fun n ↦ ⟨hmem n, ?_⟩
      intro h
      rw [mem_singleton_iff, add_eq_left] at h
      exact absurd h (by positivity)
  refine aestronglyMeasurable_of_tendsto_ae atTop hF_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp (hderiv t ht)).comp hseq
  refine hslope.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_apply, F]
  rw [slope_def_field, add_sub_cancel_left, div_inv_eq_mul, mul_comm]

/-- Measurability of $t \mapsto \partial_x|_{[0, \infty)} u(x_0, t)$ on $(0, \infty)$ for
$x_0 \ge 0$. -/
theorem IsRightHalfLineLaplaceRegular.aestronglyMeasurable_spatialDerivWithin {u : ℝ → ℝ → ℝ}
    (hreg : IsRightHalfLineLaplaceRegular u) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    AEStronglyMeasurable (fun t : ℝ ↦ derivWithin (fun y ↦ u y t) (Ici 0) x₀)
      (volume.restrict (Ioi (0 : ℝ))) :=
  aestronglyMeasurable_right_derivWithin
    (fun n ↦ hreg.aestronglyMeasurable_time (by positivity : 0 ≤ x₀ + ((n : ℝ) + 1)⁻¹))
    (hreg.aestronglyMeasurable_time hx₀)
    (fun n ↦ mem_Ici.mpr (add_nonneg hx₀ (by positivity)))
    (fun _ ht ↦ hreg.hasDerivWithinAt_Ici ht hx₀)

/-- Laplace integrability of $t \mapsto \partial_x|_{[0, \infty)} u(x_0, t)$ on $(0, \infty)$ for
$x_0 \ge 0$ and $\mathrm{Re}(s) > 0$. -/
theorem IsRightHalfLineLaplaceRegular.integrableOn_laplace_spatialDerivWithin {u : ℝ → ℝ → ℝ}
    (hreg : IsRightHalfLineLaplaceRegular u) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn
      (fun t : ℝ ↦
        Complex.exp (-s * (t : ℂ)) * ((derivWithin (fun y ↦ u y t) (Ici 0) x₀ : ℝ) : ℂ))
      (Ioi 0) := by
  obtain ⟨U, hU, bound, hbound_int, hbound⟩ :=
    (isRightHalfLineLaplaceRegular_iff.mp hreg).2.2.2.2.1 s hs x₀ hx₀
  have hx₀_U : x₀ ∈ U := mem_of_mem_nhdsWithin hx₀ hU
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦
        Complex.exp (-s * (t : ℂ)) * ((derivWithin (fun y ↦ u y t) (Ici 0) x₀ : ℝ) : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hreg.aestronglyMeasurable_spatialDerivWithin hx₀))
  refine hbound_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  exact hbound x₀ hx₀_U t ht

/-- Measurability of $t \mapsto \partial_x^2 u(x_0, t)$ on $(0, \infty)$ for $x_0 > 0$. -/
theorem IsRightHalfLineLaplaceRegular.aestronglyMeasurable_iteratedDeriv2 {u : ℝ → ℝ → ℝ}
    (hreg : IsRightHalfLineLaplaceRegular u) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    AEStronglyMeasurable (fun t : ℝ ↦ iteratedDeriv 2 (fun y ↦ u y t) x₀)
      (volume.restrict (Ioi (0 : ℝ))) :=
  aestronglyMeasurable_right_derivWithin
    (f := fun x t ↦ derivWithin (fun y ↦ u y t) (Ici 0) x)
    (fun _ ↦ hreg.aestronglyMeasurable_spatialDerivWithin (by positivity))
    (hreg.aestronglyMeasurable_spatialDerivWithin hx₀.le)
    (fun _ ↦ mem_Ioi.mpr (add_pos hx₀ (by positivity)))
    (fun _ ht ↦ hreg.hasDerivWithinAt_derivWithin_Ioi ht hx₀)

/-- Spatial differentiation under `PaleyWiener.oneSidedLaplace` within $[0, \infty)$ at
$x_0 \ge 0$. -/
theorem IsRightHalfLineLaplaceRegular.hasDerivWithinAt_oneSidedLaplace_Ici {u : ℝ → ℝ → ℝ}
    (hreg : IsRightHalfLineLaplaceRegular u) {s : ℂ} (hs : 0 < s.re) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    HasDerivWithinAt (fun x ↦ PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u x t : ℂ)) s)
      (PaleyWiener.oneSidedLaplace
        (fun t : ℝ ↦ ((derivWithin (fun y ↦ u y t) (Ici 0) x₀ : ℝ) : ℂ)) s)
      (Ici 0) x₀ := by
  obtain ⟨U, hU, bound, hbound_int, hbound⟩ :=
    (isRightHalfLineLaplaceRegular_iff.mp hreg).2.2.2.2.1 s hs x₀ hx₀
  let V : Set ℝ := U ∩ Ici 0
  have hV : V ∈ 𝓝[Ici (0 : ℝ)] x₀ := inter_mem hU self_mem_nhdsWithin
  exact hasDerivWithinAt_oneSidedLaplace_param (convex_Ici 0) hx₀ hV
    (fun x hx ↦ hreg.aestronglyMeasurable_time hx.2)
    (hreg.integrableOn_laplace hx₀ hs)
    (hreg.aestronglyMeasurable_spatialDerivWithin hx₀)
    hbound_int
    (fun x hx t ht ↦ hbound x hx.1 t ht)
    (fun t ht x hx ↦ hreg.hasDerivWithinAt_Ici ht hx.2)

/-- Spatial differentiation of the transformed flux under `PaleyWiener.oneSidedLaplace` within
$(0, \infty)$ at $x_0 > 0$. -/
theorem IsRightHalfLineLaplaceRegular.hasDerivWithinAt_oneSidedLaplace_deriv_Ioi
    {u : ℝ → ℝ → ℝ} (hreg : IsRightHalfLineLaplaceRegular u) {s : ℂ} (hs : 0 < s.re)
    {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivWithinAt
      (fun x ↦ PaleyWiener.oneSidedLaplace
        (fun t : ℝ ↦ ((derivWithin (fun y ↦ u y t) (Ici 0) x : ℝ) : ℂ)) s)
      (PaleyWiener.oneSidedLaplace
        (fun t : ℝ ↦ ((iteratedDeriv 2 (fun y ↦ u y t) x₀ : ℝ) : ℂ)) s)
      (Ioi 0) x₀ := by
  obtain ⟨U, hU, bound, hbound_int, hbound⟩ :=
    (isRightHalfLineLaplaceRegular_iff.mp hreg).2.2.2.2.2.1 s hs x₀ hx₀
  let V : Set ℝ := U ∩ Ioi 0
  have hV : V ∈ 𝓝[Ioi (0 : ℝ)] x₀ := inter_mem hU self_mem_nhdsWithin
  exact hasDerivWithinAt_oneSidedLaplace_param (convex_Ioi 0) hx₀ hV
    (fun x hx ↦ hreg.aestronglyMeasurable_spatialDerivWithin hx.2.le)
    (hreg.integrableOn_laplace_spatialDerivWithin hx₀.le hs)
    (hreg.aestronglyMeasurable_iteratedDeriv2 hx₀)
    hbound_int
    (fun x hx t ht ↦ hbound x hx.1 t ht)
    (fun t ht x hx ↦ hreg.hasDerivWithinAt_derivWithin_Ioi ht hx.2)

private lemma ae_deriv_sub_eq_of_ac {f₁ f₂ : ℝ → ℝ}
    (h₁ : ∀ T > 0, AbsolutelyContinuousOnInterval f₁ 0 T)
    (h₂ : ∀ T > 0, AbsolutelyContinuousOnInterval f₂ 0 T) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), deriv (f₁ - f₂) t = deriv f₁ t - deriv f₂ t := by
  have hdiff₁ : ∀ᵐ t, ∀ n : ℕ, t ∈ uIcc 0 ((n : ℝ) + 1) → DifferentiableAt ℝ f₁ t :=
    ae_all_iff.mpr fun n ↦
      (h₁ ((n : ℝ) + 1) (by positivity)).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  have hdiff₂ : ∀ᵐ t, ∀ n : ℕ, t ∈ uIcc 0 ((n : ℝ) + 1) → DifferentiableAt ℝ f₂ t :=
    ae_all_iff.mpr fun n ↦
      (h₂ ((n : ℝ) + 1) (by positivity)).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hdiff₁, hdiff₂] with t hd₁ hd₂ (ht : 0 < t)
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have hmem : t ∈ uIcc (0 : ℝ) ((n : ℝ) + 1) := by
    rw [uIcc_of_le (by positivity)]
    exact ⟨ht.le, by linarith⟩
  exact deriv_sub (hd₁ n hmem) (hd₂ n hmem)

private lemma derivWithin_sub_Ici {u₁ u₂ : ℝ → ℝ → ℝ}
    (hreg₁ : IsRightHalfLineLaplaceRegular u₁) (hreg₂ : IsRightHalfLineLaplaceRegular u₂)
    {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    HasDerivWithinAt (fun y ↦ (u₁ - u₂) y t)
      (derivWithin (fun y ↦ u₁ y t) (Ici 0) x - derivWithin (fun y ↦ u₂ y t) (Ici 0) x)
      (Ici 0) x ∧
    derivWithin (fun y ↦ (u₁ - u₂) y t) (Ici 0) x =
      derivWithin (fun y ↦ u₁ y t) (Ici 0) x - derivWithin (fun y ↦ u₂ y t) (Ici 0) x := by
  have hd : HasDerivWithinAt (fun y ↦ (u₁ - u₂) y t)
      (derivWithin (fun y ↦ u₁ y t) (Ici 0) x - derivWithin (fun y ↦ u₂ y t) (Ici 0) x)
      (Ici 0) x :=
    (hreg₁.hasDerivWithinAt_Ici ht hx).sub (hreg₂.hasDerivWithinAt_Ici ht hx)
  exact ⟨hd, hd.derivWithin (uniqueDiffOn_Ici 0 x hx)⟩

private lemma deriv_eq_derivWithin_Ici_of_pos {u : ℝ → ℝ → ℝ}
    (hreg : IsRightHalfLineLaplaceRegular u) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    deriv (fun y ↦ u y t) x = derivWithin (fun y ↦ u y t) (Ici 0) x := by
  have hd : HasDerivAt (fun y ↦ u y t) (derivWithin (fun y ↦ u y t) (Ici 0) x) x :=
    (hreg.hasDerivWithinAt_Ici ht hx.le).hasDerivAt (Ici_mem_nhds hx)
  exact hd.deriv

private lemma iteratedDeriv_two_sub_of_pos {u₁ u₂ : ℝ → ℝ → ℝ}
    (hreg₁ : IsRightHalfLineLaplaceRegular u₁) (hreg₂ : IsRightHalfLineLaplaceRegular u₂)
    {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    iteratedDeriv 2 (fun y ↦ (u₁ - u₂) y t) x =
      iteratedDeriv 2 (fun y ↦ u₁ y t) x - iteratedDeriv 2 (fun y ↦ u₂ y t) x := by
  have h1 : ∀ y ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (fun z ↦ u₁ z t) y := fun y hy ↦
    ((hreg₁.hasDerivWithinAt_Ici ht hy.le).hasDerivAt (Ici_mem_nhds hy)).differentiableAt
  have h2 : ∀ y ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (fun z ↦ u₂ z t) y := fun y hy ↦
    ((hreg₂.hasDerivWithinAt_Ici ht hy.le).hasDerivAt (Ici_mem_nhds hy)).differentiableAt
  have hderiv_ev : deriv (fun y ↦ (u₁ - u₂) y t) =ᶠ[𝓝 x]
      fun y ↦ deriv (fun z ↦ u₁ z t) y - deriv (fun z ↦ u₂ z t) y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact deriv_sub (h1 y hy) (h2 y hy)
  have hd1 : HasDerivAt (deriv (fun z ↦ u₁ z t)) (iteratedDeriv 2 (fun y ↦ u₁ y t) x) x := by
    have hcongr : derivWithin (fun z ↦ u₁ z t) (Ici 0) =ᶠ[𝓝 x] deriv (fun z ↦ u₁ z t) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (deriv_eq_derivWithin_Ici_of_pos hreg₁ ht hy).symm
    exact ((hreg₁.hasDerivWithinAt_derivWithin_Ioi ht hx).hasDerivAt
      (Ioi_mem_nhds hx)).congr_of_eventuallyEq hcongr.symm
  have hd2 : HasDerivAt (deriv (fun z ↦ u₂ z t)) (iteratedDeriv 2 (fun y ↦ u₂ y t) x) x := by
    have hcongr : derivWithin (fun z ↦ u₂ z t) (Ici 0) =ᶠ[𝓝 x] deriv (fun z ↦ u₂ z t) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (deriv_eq_derivWithin_Ici_of_pos hreg₂ ht hy).symm
    exact ((hreg₂.hasDerivWithinAt_derivWithin_Ioi ht hx).hasDerivAt
      (Ioi_mem_nhds hx)).congr_of_eventuallyEq hcongr.symm
  have hdsub :
      HasDerivAt (fun y ↦ deriv (fun z ↦ u₁ z t) y - deriv (fun z ↦ u₂ z t) y)
        (iteratedDeriv 2 (fun y ↦ u₁ y t) x - iteratedDeriv 2 (fun y ↦ u₂ y t) x) x :=
    hd1.sub hd2
  rw [iteratedDeriv_succ', iteratedDeriv_one, hderiv_ev.deriv_eq, hdsub.deriv]

/-- Closure of `IsRightHalfLineLaplaceRegular` under subtraction. -/
theorem IsRightHalfLineLaplaceRegular.sub {u₁ u₂ : ℝ → ℝ → ℝ}
    (hreg₁ : IsRightHalfLineLaplaceRegular u₁) (hreg₂ : IsRightHalfLineLaplaceRegular u₂) :
    IsRightHalfLineLaplaceRegular (u₁ - u₂) := by
  rw [isRightHalfLineLaplaceRegular_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx T hT
    exact (hreg₁.absolutelyContinuousOnInterval hx hT).sub
      (hreg₂.absolutelyContinuousOnInterval hx hT)
  · intro x hx s hs
    refine ⟨?_, ?_⟩
    · have hsub := (hreg₁.integrableOn_laplace hx hs).sub (hreg₂.integrableOn_laplace hx hs)
      refine hsub.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only [Pi.sub_apply]
      push_cast
      ring
    · have hsub := (hreg₁.integrableOn_laplace_deriv hx hs).sub
        (hreg₂.integrableOn_laplace_deriv hx hs)
      have hae := ae_deriv_sub_eq_of_ac
        (fun T hT ↦ hreg₁.absolutelyContinuousOnInterval hx hT)
        (fun T hT ↦ hreg₂.absolutelyContinuousOnInterval hx hT)
      refine hsub.congr (by
        filter_upwards [hae] with t ht
        dsimp only [Pi.sub_apply]
        rw [ht]
        push_cast
        ring)
  · intro t ht x hx
    obtain ⟨hd, heq⟩ := derivWithin_sub_Ici hreg₁ hreg₂ ht hx
    rwa [heq]
  · intro t ht x hx
    have hd := (hreg₁.hasDerivWithinAt_derivWithin_Ioi ht hx).sub
      (hreg₂.hasDerivWithinAt_derivWithin_Ioi ht hx)
    have hcongr : ∀ y ∈ Ioi (0 : ℝ),
        derivWithin (fun z ↦ (u₁ - u₂) z t) (Ici 0) y =
          derivWithin (fun z ↦ u₁ z t) (Ici 0) y - derivWithin (fun z ↦ u₂ z t) (Ici 0) y :=
      fun y hy ↦ (derivWithin_sub_Ici hreg₁ hreg₂ ht hy.le).2
    rw [iteratedDeriv_two_sub_of_pos hreg₁ hreg₂ ht hx]
    exact hd.congr hcongr (hcongr x hx)
  · intro s hs x₀ hx₀
    obtain ⟨U₁, hU₁, b₁, hb₁_int, hb₁⟩ :=
      (isRightHalfLineLaplaceRegular_iff.mp hreg₁).2.2.2.2.1 s hs x₀ hx₀
    obtain ⟨U₂, hU₂, b₂, hb₂_int, hb₂⟩ :=
      (isRightHalfLineLaplaceRegular_iff.mp hreg₂).2.2.2.2.1 s hs x₀ hx₀
    refine ⟨(U₁ ∩ U₂) ∩ Ici 0, inter_mem (inter_mem hU₁ hU₂) self_mem_nhdsWithin, b₁ + b₂,
      hb₁_int.add hb₂_int, fun x hx t ht ↦ ?_⟩
    rw [(derivWithin_sub_Ici hreg₁ hreg₂ ht hx.2).2]
    have hsplit : Complex.exp (-s * (t : ℂ)) *
        ((derivWithin (fun y ↦ u₁ y t) (Ici 0) x - derivWithin (fun y ↦ u₂ y t) (Ici 0) x : ℝ) :
          ℂ) =
        Complex.exp (-s * (t : ℂ)) * ((derivWithin (fun y ↦ u₁ y t) (Ici 0) x : ℝ) : ℂ) -
        Complex.exp (-s * (t : ℂ)) * ((derivWithin (fun y ↦ u₂ y t) (Ici 0) x : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add (hb₁ x hx.1.1 t ht) (hb₂ x hx.1.2 t ht))
  · intro s hs x₀ hx₀
    obtain ⟨U₁, hU₁, b₁, hb₁_int, hb₁⟩ :=
      (isRightHalfLineLaplaceRegular_iff.mp hreg₁).2.2.2.2.2.1 s hs x₀ hx₀
    obtain ⟨U₂, hU₂, b₂, hb₂_int, hb₂⟩ :=
      (isRightHalfLineLaplaceRegular_iff.mp hreg₂).2.2.2.2.2.1 s hs x₀ hx₀
    refine ⟨(U₁ ∩ U₂) ∩ Ioi 0, inter_mem (inter_mem hU₁ hU₂) self_mem_nhdsWithin, b₁ + b₂,
      hb₁_int.add hb₂_int, fun x hx t ht ↦ ?_⟩
    rw [iteratedDeriv_two_sub_of_pos hreg₁ hreg₂ ht hx.2]
    have hsplit : Complex.exp (-s * (t : ℂ)) *
        ((iteratedDeriv 2 (fun y ↦ u₁ y t) x - iteratedDeriv 2 (fun y ↦ u₂ y t) x : ℝ) : ℂ) =
        Complex.exp (-s * (t : ℂ)) * ((iteratedDeriv 2 (fun y ↦ u₁ y t) x : ℝ) : ℂ) -
        Complex.exp (-s * (t : ℂ)) * ((iteratedDeriv 2 (fun y ↦ u₂ y t) x : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add (hb₁ x hx.1.1 t ht) (hb₂ x hx.1.2 t ht))
  · intro s hs
    obtain ⟨M₁, hM₁⟩ := hreg₁.isBoundedUnder_atTop hs
    obtain ⟨M₂, hM₂⟩ := hreg₂.isBoundedUnder_atTop hs
    rw [Filter.eventually_map, Filter.eventually_atTop] at hM₁ hM₂
    obtain ⟨a₁, ha₁⟩ := hM₁
    obtain ⟨a₂, ha₂⟩ := hM₂
    refine ⟨M₁ + M₂, Filter.eventually_map.mpr
      (Filter.eventually_atTop.mpr ⟨max (max a₁ a₂) 0, fun x hx ↦ ?_⟩)⟩
    have hx0 : 0 ≤ x := (le_max_right _ _).trans hx
    have hxa₁ : a₁ ≤ x := (le_max_left a₁ a₂).trans ((le_max_left _ _).trans hx)
    have hxa₂ : a₂ ≤ x := (le_max_right a₁ a₂).trans ((le_max_left _ _).trans hx)
    have hlap : PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ ((u₁ - u₂) x t : ℂ)) s =
        PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u₁ x t : ℂ)) s -
        PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u₂ x t : ℂ)) s := by
      rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def,
        PaleyWiener.oneSidedLaplace_def,
        ← integral_sub (hreg₁.integrableOn_laplace hx0 hs) (hreg₂.integrableOn_laplace hx0 hs)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [Pi.sub_apply]
      push_cast
      ring
    rw [hlap]
    exact (norm_sub_le _ _).trans (add_le_add (ha₁ x hxa₁) (ha₂ x hxa₂))

end RightRegularAPI

/-- Standing Laplace-transform and spatial/temporal regularity predicate on the left half-line
$(-\infty, 0]$, defined via spatial reflection $x \mapsto -x$ from
`Papers.«arxiv-2610.06631».IsRightHalfLineLaplaceRegular`. -/
def IsLeftHalfLineLaplaceRegular (u : ℝ → ℝ → ℝ) : Prop :=
  IsRightHalfLineLaplaceRegular (fun x t ↦ u (-x) t)

/-- Definitional unfolding of `Papers.«arxiv-2610.06631».IsLeftHalfLineLaplaceRegular`. -/
lemma isLeftHalfLineLaplaceRegular_def (u : ℝ → ℝ → ℝ) :
    IsLeftHalfLineLaplaceRegular u = IsRightHalfLineLaplaceRegular (fun x t ↦ u (-x) t) :=
  rfl

/-- Characterization of `Papers.«arxiv-2610.06631».IsLeftHalfLineLaplaceRegular` by reflection. -/
@[simp, grind =] theorem isLeftHalfLineLaplaceRegular_iff {u : ℝ → ℝ → ℝ} :
    IsLeftHalfLineLaplaceRegular u ↔ IsRightHalfLineLaplaceRegular (fun x t ↦ u (-x) t) :=
  Iff.rfl

section LeftRegularAPI

/-- Closure of `IsLeftHalfLineLaplaceRegular` under subtraction. -/
theorem IsLeftHalfLineLaplaceRegular.sub {u₁ u₂ : ℝ → ℝ → ℝ}
    (hreg₁ : IsLeftHalfLineLaplaceRegular u₁) (hreg₂ : IsLeftHalfLineLaplaceRegular u₂) :
    IsLeftHalfLineLaplaceRegular (u₁ - u₂) := by
  rw [isLeftHalfLineLaplaceRegular_iff] at hreg₁ hreg₂ ⊢
  exact hreg₁.sub hreg₂

/-- Local absolute continuity in $t$ on $[0, T]$ for every $x \le 0$ and $T > 0$. -/
theorem IsLeftHalfLineLaplaceRegular.absolutelyContinuousOnInterval {u : ℝ → ℝ → ℝ}
    (hreg : IsLeftHalfLineLaplaceRegular u) {x T : ℝ} (hx : x ≤ 0) (hT : 0 < T) :
    AbsolutelyContinuousOnInterval (u x) 0 T := by
  simpa using (isLeftHalfLineLaplaceRegular_iff.mp hreg).absolutelyContinuousOnInterval
    (neg_nonneg.mpr hx) hT

/-- Continuity of $t \mapsto u(x, t)$ on $[0, \infty)$ for every $x \le 0$. -/
theorem IsLeftHalfLineLaplaceRegular.continuousOn_time {u : ℝ → ℝ → ℝ}
    (hreg : IsLeftHalfLineLaplaceRegular u) {x : ℝ} (hx : x ≤ 0) :
    ContinuousOn (u x) (Ici 0) := by
  simpa using (isLeftHalfLineLaplaceRegular_iff.mp hreg).continuousOn_time (neg_nonneg.mpr hx)

/-- Laplace integrability of $t \mapsto u(x, t)$ on $(0, \infty)$ for $x \le 0$ and
$\mathrm{Re}(s) > 0$. -/
theorem IsLeftHalfLineLaplaceRegular.integrableOn_laplace {u : ℝ → ℝ → ℝ}
    (hreg : IsLeftHalfLineLaplaceRegular u) {x : ℝ} (hx : x ≤ 0) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (u x t : ℂ)) (Ioi 0) := by
  simpa using (isLeftHalfLineLaplaceRegular_iff.mp hreg).integrableOn_laplace (neg_nonneg.mpr hx) hs

/-- Laplace integrability of $t \mapsto \partial_t u(x, t)$ on $(0, \infty)$ for $x \le 0$ and
$\mathrm{Re}(s) > 0$. -/
theorem IsLeftHalfLineLaplaceRegular.integrableOn_laplace_deriv {u : ℝ → ℝ → ℝ}
    (hreg : IsLeftHalfLineLaplaceRegular u) {x : ℝ} (hx : x ≤ 0) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((deriv (u x) t : ℝ) : ℂ)) (Ioi 0) := by
  simpa using
    (isLeftHalfLineLaplaceRegular_iff.mp hreg).integrableOn_laplace_deriv (neg_nonneg.mpr hx) hs

/-- Reflection identity relating the right-hand derivative of $x \mapsto u(-x, t)$ at $-x \ge 0$
to the left-hand derivative of $u(\cdot, t)$ at $x \le 0$. -/
theorem IsLeftHalfLineLaplaceRegular.derivWithin_Ici_reflect {u : ℝ → ℝ → ℝ}
    (hreg : IsLeftHalfLineLaplaceRegular u) {t x : ℝ} (ht : 0 < t) (hx : x ≤ 0) :
    derivWithin (fun y ↦ u (-y) t) (Ici 0) (-x) = -derivWithin (fun y ↦ u y t) (Iic 0) x ∧
    HasDerivWithinAt (fun y ↦ u y t) (derivWithin (fun y ↦ u y t) (Iic 0) x) (Iic 0) x := by
  let v : ℝ → ℝ → ℝ := fun y τ ↦ u (-y) τ
  have hv_reg : IsRightHalfLineLaplaceRegular v := isLeftHalfLineLaplaceRegular_iff.mp hreg
  have hd_v := hv_reg.hasDerivWithinAt_Ici ht (neg_nonneg.mpr hx)
  have hneg : HasDerivWithinAt (fun y : ℝ ↦ -y) (-1) (Iic 0) x :=
    (hasDerivAt_neg x).hasDerivWithinAt
  have hmap : MapsTo (fun y : ℝ ↦ -y) (Iic (0 : ℝ)) (Ici (0 : ℝ)) := fun y hy ↦ neg_nonneg.mpr hy
  have hcomp : HasDerivWithinAt (fun y ↦ v (-y) t)
      (-derivWithin (fun y ↦ v y t) (Ici 0) (-x)) (Iic 0) x :=
    (hd_v.comp x hneg hmap).congr_deriv (by simp)
  have hcongr : (fun y ↦ v (-y) t) = fun y ↦ u y t := by ext y; simp [v]
  rw [hcongr] at hcomp
  have huniq : derivWithin (fun y ↦ u y t) (Iic 0) x = -derivWithin (fun y ↦ v y t) (Ici 0) (-x) :=
    hcomp.derivWithin (uniqueDiffOn_Iic 0 x hx)
  refine ⟨by linarith, ?_⟩
  rwa [← huniq] at hcomp

/-- Spatial differentiability within $(-\infty, 0]$ at every $x \le 0$ (in particular at $x = 0$)
for $t > 0$. -/
theorem IsLeftHalfLineLaplaceRegular.hasDerivWithinAt_Iic {u : ℝ → ℝ → ℝ}
    (hreg : IsLeftHalfLineLaplaceRegular u) {t x : ℝ} (ht : 0 < t) (hx : x ≤ 0) :
    HasDerivWithinAt (fun y ↦ u y t) (derivWithin (fun y ↦ u y t) (Iic 0) x) (Iic 0) x :=
  (hreg.derivWithin_Ici_reflect ht hx).2

/-- Spatial second differentiability within $(-\infty, 0)$ at every $x < 0$ for $t > 0$. -/
theorem IsLeftHalfLineLaplaceRegular.hasDerivWithinAt_derivWithin_Iio {u : ℝ → ℝ → ℝ}
    (hreg : IsLeftHalfLineLaplaceRegular u) {t x : ℝ} (ht : 0 < t) (hx : x < 0) :
    HasDerivWithinAt (fun y ↦ derivWithin (fun z ↦ u z t) (Iic 0) y)
      (iteratedDeriv 2 (fun y ↦ u y t) x) (Iio 0) x := by
  let v : ℝ → ℝ → ℝ := fun y τ ↦ u (-y) τ
  have hv_reg : IsRightHalfLineLaplaceRegular v := isLeftHalfLineLaplaceRegular_iff.mp hreg
  have hd2_v := hv_reg.hasDerivWithinAt_derivWithin_Ioi ht (neg_pos.mpr hx)
  have hneg : HasDerivWithinAt (fun y : ℝ ↦ -y) (-1) (Iio 0) x :=
    (hasDerivAt_neg x).hasDerivWithinAt
  have hmap : MapsTo (fun y : ℝ ↦ -y) (Iio (0 : ℝ)) (Ioi (0 : ℝ)) := fun y hy ↦ neg_pos.mpr hy
  have hcomp : HasDerivWithinAt (fun y ↦ -derivWithin (fun z ↦ v z t) (Ici 0) (-y))
      (iteratedDeriv 2 (fun y ↦ u y t) x) (Iio 0) x := by
    have hc := (hd2_v.comp x hneg hmap).neg
    refine hc.congr_deriv ?_
    rw [iteratedDeriv_two_comp_neg (fun y ↦ u y t) (-x), neg_neg]
    simp
  have hcongr : ∀ y ∈ Iio (0 : ℝ),
      derivWithin (fun z ↦ u z t) (Iic 0) y = -derivWithin (fun z ↦ v z t) (Ici 0) (-y) :=
    fun y hy ↦ by rw [(hreg.derivWithin_Ici_reflect ht hy.le).1, neg_neg]
  exact hcomp.congr hcongr (hcongr x hx)

/-- Spatial differentiation under `PaleyWiener.oneSidedLaplace` within $(-\infty, 0]$ at any
$x_0 \le 0$ (and in particular at $x_0 = 0$). -/
theorem IsLeftHalfLineLaplaceRegular.hasDerivWithinAt_oneSidedLaplace_Iic {u : ℝ → ℝ → ℝ}
    (hreg : IsLeftHalfLineLaplaceRegular u) {s : ℂ} (hs : 0 < s.re) {x₀ : ℝ} (hx₀ : x₀ ≤ 0) :
    HasDerivWithinAt (fun x ↦ PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u x t : ℂ)) s)
      (PaleyWiener.oneSidedLaplace
        (fun t : ℝ ↦ ((derivWithin (fun y ↦ u y t) (Iic 0) x₀ : ℝ) : ℂ)) s)
      (Iic 0) x₀ := by
  let v : ℝ → ℝ → ℝ := fun y τ ↦ u (-y) τ
  have hv_reg : IsRightHalfLineLaplaceRegular v := isLeftHalfLineLaplaceRegular_iff.mp hreg
  have hd_v := hv_reg.hasDerivWithinAt_oneSidedLaplace_Ici hs (neg_nonneg.mpr hx₀)
  have hneg : HasDerivWithinAt (fun y : ℝ ↦ -y) (-1) (Iic 0) x₀ :=
    (hasDerivAt_neg x₀).hasDerivWithinAt
  have hmap : MapsTo (fun y : ℝ ↦ -y) (Iic (0 : ℝ)) (Ici (0 : ℝ)) := fun y hy ↦ neg_nonneg.mpr hy
  have hcomp :
      HasDerivWithinAt (fun x ↦ PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (v (-x) t : ℂ)) s)
        (PaleyWiener.oneSidedLaplace
          (fun t : ℝ ↦ ((derivWithin (fun y ↦ u y t) (Iic 0) x₀ : ℝ) : ℂ)) s)
        (Iic 0) x₀ := by
    refine (hd_v.scomp x₀ hneg hmap).congr_deriv ?_
    rw [neg_smul, one_smul, PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def,
      ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [(hreg.derivWithin_Ici_reflect ht hx₀).1]
    push_cast
    ring
  have hfun : (fun x ↦ PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (v (-x) t : ℂ)) s) =
      fun x ↦ PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u x t : ℂ)) s := by
    ext x
    simp [v]
  rwa [hfun] at hcomp

/-- Spatial differentiation of the transformed flux under `PaleyWiener.oneSidedLaplace` within
$(-\infty, 0)$ at $x_0 < 0$. -/
theorem IsLeftHalfLineLaplaceRegular.hasDerivWithinAt_oneSidedLaplace_deriv_Iio
    {u : ℝ → ℝ → ℝ} (hreg : IsLeftHalfLineLaplaceRegular u) {s : ℂ} (hs : 0 < s.re)
    {x₀ : ℝ} (hx₀ : x₀ < 0) :
    HasDerivWithinAt
      (fun x ↦ PaleyWiener.oneSidedLaplace
        (fun t : ℝ ↦ ((derivWithin (fun y ↦ u y t) (Iic 0) x : ℝ) : ℂ)) s)
      (PaleyWiener.oneSidedLaplace
        (fun t : ℝ ↦ ((iteratedDeriv 2 (fun y ↦ u y t) x₀ : ℝ) : ℂ)) s)
      (Iio 0) x₀ := by
  let v : ℝ → ℝ → ℝ := fun y τ ↦ u (-y) τ
  have hv_reg : IsRightHalfLineLaplaceRegular v := isLeftHalfLineLaplaceRegular_iff.mp hreg
  have hd2_v := hv_reg.hasDerivWithinAt_oneSidedLaplace_deriv_Ioi hs (neg_pos.mpr hx₀)
  have hneg : HasDerivWithinAt (fun y : ℝ ↦ -y) (-1) (Iio 0) x₀ :=
    (hasDerivAt_neg x₀).hasDerivWithinAt
  have hmap : MapsTo (fun y : ℝ ↦ -y) (Iio (0 : ℝ)) (Ioi (0 : ℝ)) := fun y hy ↦ neg_pos.mpr hy
  have hcomp :
      HasDerivWithinAt
        (fun x ↦ -PaleyWiener.oneSidedLaplace
          (fun t : ℝ ↦ ((derivWithin (fun y ↦ v y t) (Ici 0) (-x) : ℝ) : ℂ)) s)
        (PaleyWiener.oneSidedLaplace
          (fun t : ℝ ↦ ((iteratedDeriv 2 (fun y ↦ u y t) x₀ : ℝ) : ℂ)) s)
        (Iio 0) x₀ := by
    refine ((hd2_v.scomp x₀ hneg hmap).neg).congr_deriv ?_
    rw [neg_smul, one_smul, neg_neg, PaleyWiener.oneSidedLaplace_def,
      PaleyWiener.oneSidedLaplace_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [iteratedDeriv_two_comp_neg (fun y ↦ u y t) (-x₀), neg_neg]
  have hcongr' : ∀ x ∈ Iio (0 : ℝ),
      PaleyWiener.oneSidedLaplace
        (fun t : ℝ ↦ ((derivWithin (fun y ↦ u y t) (Iic 0) x : ℝ) : ℂ)) s =
      -PaleyWiener.oneSidedLaplace
        (fun t : ℝ ↦ ((derivWithin (fun y ↦ v y t) (Ici 0) (-x) : ℝ) : ℂ)) s := by
    intro x hx
    rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [(hreg.derivWithin_Ici_reflect ht hx.le).1]
    push_cast
    ring
  exact hcomp.congr hcongr' (hcongr' x₀ hx₀)

/-- Asymptotic boundedness of $\|(\mathcal{L} u(x, \cdot))(s)\|$ as $x \to -\infty$ for
$\mathrm{Re}(s) > 0$. -/
theorem IsLeftHalfLineLaplaceRegular.isBoundedUnder_atBot {u : ℝ → ℝ → ℝ}
    (hreg : IsLeftHalfLineLaplaceRegular u) {s : ℂ} (hs : 0 < s.re) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atBot
      (fun x ↦ ‖PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u x t : ℂ)) s‖) := by
  obtain ⟨M, hM⟩ := (isLeftHalfLineLaplaceRegular_iff.mp hreg).isBoundedUnder_atTop hs
  rw [Filter.eventually_map, Filter.eventually_atTop] at hM
  obtain ⟨a, ha⟩ := hM
  refine ⟨M, Filter.eventually_map.mpr
    (Filter.eventually_atBot.mpr ⟨-a, fun x hx ↦ ?_⟩)⟩
  simpa using ha (-x) (le_neg.mp hx)

end LeftRegularAPI

/-! ### Laplace-Domain Exterior and Interior Branch Formulas -/

/-- Laplace-domain solution on the right half-line $x \ge 0$ for quiescent initial data
$u(x, 0) = 0$ ($x > 0$):
$$\widehat{u}(x, s) = \widehat{u}(0, s)\, \mathrm{e}^{-x s^{\beta / 2} / \kappa}, \qquad
\mathrm{Re}(s) > 0.$$ -/
theorem oneSidedLaplace_exterior_sol_eq {β κ : ℝ} {u : ℝ → ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hκ : 0 < κ)
    (hsol : IsFractionalHeatSolOn (Ioi 0) β κ u)
    (hu0 : ∀ x > 0, u x 0 = 0)
    (hreg : IsRightHalfLineLaplaceRegular u)
    {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u x t : ℂ)) s =
      PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u 0 t : ℂ)) s *
        Complex.exp (-(s ^ ((β / 2 : ℝ) : ℂ) / (κ : ℂ)) * (x : ℂ)) := by
  let y : ℝ → ℂ := fun z ↦ PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u z t : ℂ)) s
  let y' : ℝ → ℂ :=
    fun z ↦ PaleyWiener.oneSidedLaplace
      (fun t : ℝ ↦ ((derivWithin (fun w ↦ u w t) (Ici 0) z : ℝ) : ℂ)) s
  let lam : ℂ := s ^ ((β / 2 : ℝ) : ℂ) / (κ : ℂ)
  have hlam_re : 0 < lam.re := by
    have hre : 0 < (s ^ ((β / 2 : ℝ) : ℂ)).re :=
      cpow_re_pos_of_re_pos (half_pos hβ0) (by linarith) hs
    simpa [lam, Complex.div_ofReal_re] using div_pos hre hκ
  have hcont : ContinuousWithinAt y (Ici 0) 0 :=
    (hreg.hasDerivWithinAt_oneSidedLaplace_Ici hs le_rfl).continuousWithinAt
  have hy : ∀ z ∈ Ioi (0 : ℝ), HasDerivWithinAt y (y' z) (Ioi 0) z := fun z hz ↦
    (hreg.hasDerivWithinAt_oneSidedLaplace_Ici hs hz.le).mono Ioi_subset_Ici_self
  have hy' : ∀ z ∈ Ioi (0 : ℝ), HasDerivWithinAt y' (lam ^ 2 * y z) (Ioi 0) z := by
    intro z hz
    have hd := hreg.hasDerivWithinAt_oneSidedLaplace_deriv_Ioi hs hz
    have hode :
        PaleyWiener.oneSidedLaplace
            (fun t : ℝ ↦ ((iteratedDeriv 2 (fun w ↦ u w t) z : ℝ) : ℂ)) s =
          lam ^ 2 * y z := by
      have hκ_ne : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
      have hcongr :
          PaleyWiener.oneSidedLaplace
              (fun t : ℝ ↦ ((iteratedDeriv 2 (fun w ↦ u w t) z : ℝ) : ℂ)) s =
            ((κ : ℂ) ^ 2)⁻¹ *
              PaleyWiener.oneSidedLaplace
                (fun t : ℝ ↦ ((caputoTimeDeriv β (u z) t : ℝ) : ℂ)) s := by
        rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have hpde := hsol z hz t ht
        have hpde_c : ((caputoTimeDeriv β (u z) t : ℝ) : ℂ) =
            (κ : ℂ) ^ 2 * ((iteratedDeriv 2 (fun w ↦ u w t) z : ℝ) : ℂ) := by
          exact_mod_cast hpde
        rw [hpde_c]
        field_simp [hκ_ne]
      rw [hcongr,
        oneSidedLaplace_ofReal_caputoTimeDeriv_of_zero hβ1 hs (hu0 z hz)
          (fun T hT ↦ hreg.absolutelyContinuousOnInterval hz.le hT)
          (hreg.integrableOn_laplace hz.le hs)
          (hreg.integrableOn_laplace_deriv hz.le hs)]
      dsimp only [lam, y]
      rw [div_pow, cpow_half_sq_of_re_pos hs]
      ring
    rwa [hode] at hd
  exact eq_mul_exp_neg_of_Ioi_of_bounded_atTop hlam_re hcont hy hy'
    (hreg.isBoundedUnder_atTop hs) x hx

/-- Laplace-domain Dirichlet-to-Neumann (flux) map on the right half-line $x \ge 0$:
$$\widehat{u}'(0, s) = -\frac{s^{\beta / 2}}{\kappa} \widehat{u}(0, s), \qquad
\mathrm{Re}(s) > 0.$$ -/
theorem oneSidedLaplace_exterior_flux_eq {β κ : ℝ} {u : ℝ → ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hκ : 0 < κ)
    (hsol : IsFractionalHeatSolOn (Ioi 0) β κ u)
    (hu0 : ∀ x > 0, u x 0 = 0)
    (hreg : IsRightHalfLineLaplaceRegular u)
    {s : ℂ} (hs : 0 < s.re) :
    PaleyWiener.oneSidedLaplace
        (fun t : ℝ ↦ ((derivWithin (fun x ↦ u x t) (Ici 0) 0 : ℝ) : ℂ)) s =
      -(s ^ ((β / 2 : ℝ) : ℂ) / (κ : ℂ)) *
        PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u 0 t : ℂ)) s := by
  let y : ℝ → ℂ := fun x ↦ PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u x t : ℂ)) s
  let lam : ℂ := s ^ ((β / 2 : ℝ) : ℂ) / (κ : ℂ)
  have hy0 : HasDerivWithinAt y
      (PaleyWiener.oneSidedLaplace
        (fun t : ℝ ↦ ((derivWithin (fun x ↦ u x t) (Ici 0) 0 : ℝ) : ℂ)) s)
      (Ici 0) 0 :=
    hreg.hasDerivWithinAt_oneSidedLaplace_Ici hs le_rfl
  have hexp : HasDerivWithinAt (fun x : ℝ ↦ y 0 * Complex.exp (-lam * (x : ℂ)))
      (-lam * y 0) (Ici 0) 0 := by
    have hd : HasDerivAt (fun x : ℝ ↦ y 0 * Complex.exp (-lam * (x : ℂ)))
        (y 0 * ((-lam) * Complex.exp (-lam * (0 : ℂ)))) 0 := by
      have hlin : HasDerivAt (fun x : ℝ ↦ -lam * (x : ℂ)) (-lam) 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (-lam)
      have hcexp := hlin.cexp
      simpa [mul_comm] using hcexp.const_mul (y 0)
    have hsimp : y 0 * ((-lam) * Complex.exp (-lam * (0 : ℂ))) = -lam * y 0 := by
      simp [mul_comm]
    exact hsimp ▸ hd.hasDerivWithinAt
  have heq : EqOn y (fun x : ℝ ↦ y 0 * Complex.exp (-lam * (x : ℂ))) (Ici 0) :=
    fun x hx ↦ oneSidedLaplace_exterior_sol_eq hβ0 hβ1 hκ hsol hu0 hreg hs hx
  have hd1 := hy0.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)
  have hd2 := (hexp.congr heq (heq self_mem_Ici)).derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)
  exact hd1.symm.trans hd2

/-- Mirrored Laplace-domain solution on the left half-line $x \le 0$ for quiescent initial data
$u(x, 0) = 0$ ($x < 0$):
$$\widehat{u}(x, s) = \widehat{u}(0, s)\, \mathrm{e}^{x s^{\beta / 2} / \kappa}, \qquad
\mathrm{Re}(s) > 0.$$ -/
theorem oneSidedLaplace_interior_sol_eq {β κ : ℝ} {u : ℝ → ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hκ : 0 < κ)
    (hsol : IsFractionalHeatSolOn (Iio 0) β κ u)
    (hu0 : ∀ x < 0, u x 0 = 0)
    (hreg : IsLeftHalfLineLaplaceRegular u)
    {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : x ≤ 0) :
    PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u x t : ℂ)) s =
      PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u 0 t : ℂ)) s *
        Complex.exp ((s ^ ((β / 2 : ℝ) : ℂ) / (κ : ℂ)) * (x : ℂ)) := by
  have h := oneSidedLaplace_exterior_sol_eq hβ0 hβ1 hκ hsol.reflect
    (fun z hz ↦ hu0 (-z) (neg_lt_zero.mpr hz))
    (isLeftHalfLineLaplaceRegular_iff.mp hreg) hs (neg_nonneg.mpr hx)
  simpa using h

/-- Mirrored Laplace-domain Dirichlet-to-Neumann (flux) map on the left half-line $x \le 0$:
$$\widehat{u}'(0, s) = +\frac{s^{\beta / 2}}{\kappa} \widehat{u}(0, s), \qquad
\mathrm{Re}(s) > 0.$$ -/
theorem oneSidedLaplace_interior_flux_eq {β κ : ℝ} {u : ℝ → ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hκ : 0 < κ)
    (hsol : IsFractionalHeatSolOn (Iio 0) β κ u)
    (hu0 : ∀ x < 0, u x 0 = 0)
    (hreg : IsLeftHalfLineLaplaceRegular u)
    {s : ℂ} (hs : 0 < s.re) :
    PaleyWiener.oneSidedLaplace
        (fun t : ℝ ↦ ((derivWithin (fun x ↦ u x t) (Iic 0) 0 : ℝ) : ℂ)) s =
      (s ^ ((β / 2 : ℝ) : ℂ) / (κ : ℂ)) *
        PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u 0 t : ℂ)) s := by
  have h := oneSidedLaplace_exterior_flux_eq hβ0 hβ1 hκ hsol.reflect
    (fun z hz ↦ hu0 (-z) (neg_lt_zero.mpr hz))
    (isLeftHalfLineLaplaceRegular_iff.mp hreg) hs
  have hlhs :
      PaleyWiener.oneSidedLaplace
          (fun t : ℝ ↦ ((derivWithin (fun x ↦ u (-x) t) (Ici 0) 0 : ℝ) : ℂ)) s =
        -PaleyWiener.oneSidedLaplace
          (fun t : ℝ ↦ ((derivWithin (fun x ↦ u x t) (Iic 0) 0 : ℝ) : ℂ)) s := by
    rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have href := (hreg.derivWithin_Ici_reflect ht le_rfl).1
    rw [neg_zero] at href
    rw [href]
    push_cast
    ring
  simp only [neg_zero] at h
  rw [hlhs] at h
  linear_combination -h

/-! ### Exterior Transparent Boundary Condition -/

/-- **Exterior fractional transparent boundary condition** (Caputo form): if $u$ solves the
time-fractional heat equation of order $\beta \in (0, 1]$ on $x > 0, t > 0$ with quiescent initial
data $u(x, 0) = 0$ ($x > 0$) and $u(0, 0) = 0$, satisfies right-half-line Laplace regularity, has
$C^1[0, T]$ boundary trace $u(0, \cdot)$ for every $T > 0$, and has continuous boundary flux
$t \mapsto \partial_x|_{[0, \infty)} u(0, t)$ on $(0, \infty)$, then for every $t > 0$,
$$\frac{\partial u}{\partial x}\bigg|_{x=0^+} = -\frac{1}{\kappa}\, D_t^{\beta / 2} u(0, t).$$ -/
theorem exterior_fractional_tbc_caputo {β κ : ℝ} {u : ℝ → ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hκ : 0 < κ)
    (hsol : IsFractionalHeatSolOn (Ioi 0) β κ u)
    (hu0 : ∀ x > 0, u x 0 = 0)
    (hu00 : u 0 0 = 0)
    (hreg : IsRightHalfLineLaplaceRegular u)
    (hcd : ∀ T > 0, ContDiffOn ℝ 1 (u 0) (Icc 0 T))
    (hflux_cont : ContinuousOn (fun t ↦ derivWithin (fun x ↦ u x t) (Ici 0) 0) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    derivWithin (fun x ↦ u x t) (Ici 0) 0 = -(1 / κ) * caputoTimeDeriv (β / 2) (u 0) t := by
  let f₀ : ℝ → ℝ := fun τ ↦ derivWithin (fun x ↦ u x τ) (Ici 0) 0
  let g₀ : ℝ → ℝ := fun τ ↦ -(1 / κ) * caputoTimeDeriv (β / 2) (u 0) τ
  have hg₀_cont : ContinuousOn g₀ (Ioi 0) := by
    refine ContinuousOn.mul continuousOn_const ?_
    intro τ (hτ : 0 < τ)
    have hc : ContinuousOn (caputoTimeDeriv (β / 2) (u 0)) (Icc 0 (τ + 1)) :=
      continuousOn_caputoTimeDeriv_of_lt_one (by linarith) (by linarith) (hcd (τ + 1) (by linarith))
    exact (hc.continuousAt (Icc_mem_nhds hτ (by linarith))).continuousWithinAt
  have hf₀_int : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * (f₀ τ : ℂ)) (Ioi 0) :=
    fun s hs ↦ hreg.integrableOn_laplace_spatialDerivWithin le_rfl hs
  have hg₀_int : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * (g₀ τ : ℂ)) (Ioi 0) := by
    intro s hs
    have hcap_int := integrableOn_cexp_neg_mul_ofReal_caputoTimeDeriv (α := β / 2)
      (by linarith) hs (hreg.integrableOn_laplace_deriv le_rfl hs)
    have hsmul : IntegrableOn
        (fun τ : ℝ ↦ -(1 / (κ : ℂ)) *
          (Complex.exp (-s * (τ : ℂ)) * ((caputoTimeDeriv (β / 2) (u 0) τ : ℝ) : ℂ)))
        (Ioi 0) :=
      hcap_int.const_mul (-(1 / (κ : ℂ)))
    refine hsmul.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
    dsimp only [g₀]
    push_cast
    ring
  have hlap : ∀ s : ℂ, 0 < s.re →
      PaleyWiener.oneSidedLaplace (fun τ : ℝ ↦ (f₀ τ : ℂ)) s =
        PaleyWiener.oneSidedLaplace (fun τ : ℝ ↦ (g₀ τ : ℂ)) s := by
    intro s hs
    have hL1 := oneSidedLaplace_exterior_flux_eq hβ0 hβ1 hκ hsol hu0 hreg hs
    have hL2 := oneSidedLaplace_ofReal_caputoTimeDeriv_of_zero (α := β / 2) (by linarith) hs hu00
      (fun T hT ↦ hreg.absolutelyContinuousOnInterval le_rfl hT)
      (hreg.integrableOn_laplace le_rfl hs)
      (hreg.integrableOn_laplace_deriv le_rfl hs)
    have hg_lap : PaleyWiener.oneSidedLaplace (fun τ : ℝ ↦ (g₀ τ : ℂ)) s =
        -(1 / (κ : ℂ)) *
          PaleyWiener.oneSidedLaplace
            (fun τ : ℝ ↦ ((caputoTimeDeriv (β / 2) (u 0) τ : ℝ) : ℂ)) s := by
      rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
      dsimp only [g₀]
      push_cast
      ring
    change PaleyWiener.oneSidedLaplace
        (fun τ : ℝ ↦ ((derivWithin (fun x ↦ u x τ) (Ici 0) 0 : ℝ) : ℂ)) s = _
    rw [hL1, hg_lap, hL2]
    ring
  exact eqOn_Ioi_of_oneSidedLaplace_eq_of_re_pos hflux_cont hg₀_cont hf₀_int hg₀_int hlap ht

/-- **Exterior fractional transparent boundary condition** (Abel convolution form): under the
hypotheses of `Papers.«arxiv-2610.06631».exterior_fractional_tbc_caputo`, for every $t > 0$,
$$\frac{\partial u}{\partial x}\bigg|_{x=0^+} =
  -\frac{1}{\kappa\,\Gamma(1 - \beta/2)}
  \int_0^t (t - \tau)^{-\beta/2} \frac{\partial u(0, \tau)}{\partial \tau}\,\mathrm{d}\tau.$$ -/
theorem exterior_fractional_tbc {β κ : ℝ} {u : ℝ → ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hκ : 0 < κ)
    (hsol : IsFractionalHeatSolOn (Ioi 0) β κ u)
    (hu0 : ∀ x > 0, u x 0 = 0)
    (hu00 : u 0 0 = 0)
    (hreg : IsRightHalfLineLaplaceRegular u)
    (hcd : ∀ T > 0, ContDiffOn ℝ 1 (u 0) (Icc 0 T))
    (hflux_cont : ContinuousOn (fun t ↦ derivWithin (fun x ↦ u x t) (Ici 0) 0) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    derivWithin (fun x ↦ u x t) (Ici 0) 0 =
      -(1 / (κ * Real.Gamma (1 - β / 2))) *
        ∫ τ in (0 : ℝ)..t, (t - τ) ^ (-(β / 2)) * deriv (u 0) τ := by
  rw [exterior_fractional_tbc_caputo hβ0 hβ1 hκ hsol hu0 hu00 hreg hcd hflux_cont ht,
    caputoTimeDeriv_eq_integral (by linarith) ht.le (u 0)]
  simp only [smul_eq_mul, one_div, mul_inv_rev]
  ring

/-! ### Kernel Integrability -/

/-- The Abel kernel $\tau \mapsto (t - \tau)^{-\beta / 2}$ is interval integrable on $[0, t]$
(or $[t, 0]$) whenever $\beta \le 1$. -/
theorem intervalIntegrable_sub_rpow_half_order {β : ℝ} (hβ1 : β ≤ 1) (t : ℝ) :
    IntervalIntegrable (fun τ : ℝ ↦ (t - τ) ^ (-(β / 2))) volume 0 t := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(β / 2))) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  simpa [sub_self] using (h0.comp_sub_left t).symm

/-- Exact evaluation of the Abel kernel integral for $\beta \le 1$:
$$\int_0^t (t - \tau)^{-\beta/2}\,\mathrm{d}\tau = \frac{t^{1 - \beta/2}}{1 - \beta/2}.$$ -/
theorem integral_sub_rpow_half_order {β : ℝ} (hβ1 : β ≤ 1) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, (t - τ) ^ (-(β / 2)) = t ^ (1 - β / 2) / (1 - β / 2) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-(β / 2))) t, sub_self, sub_zero,
    integral_rpow (Or.inl (by linarith)), show -(β / 2) + 1 = 1 - β / 2 by ring,
    Real.zero_rpow (by linarith), sub_zero]

/-- For $\beta \le 1$ and $g \in C^1([0, T]; \mathbb{R})$, the derivative $g'$ is
Riemann–Liouville integrable of order $1 - \beta / 2$ at every $t \in [0, T]$. -/
theorem riemannLiouvilleIntegrable_half_order_of_contDiffOn {β T t : ℝ} {g : ℝ → ℝ}
    (hβ1 : β ≤ 1) (hg : ContDiffOn ℝ 1 g (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    MeasureTheory.RiemannLiouvilleIntegrable (1 - β / 2) 0 (deriv g) t :=
  riemannLiouvilleIntegrable_deriv_of_contDiffOn (by linarith) hg ht

/-- For $\beta \le 1$, $g \in C^1([0, T]; \mathbb{R})$, and $t \in [0, T]$, the convolution
integrand $\tau \mapsto (t - \tau)^{-\beta / 2} g'(\tau)$ is interval integrable on $[0, t]$. -/
theorem intervalIntegrable_sub_rpow_half_order_mul_deriv_of_contDiffOn {β T t : ℝ} {g : ℝ → ℝ}
    (hβ1 : β ≤ 1) (hg : ContDiffOn ℝ 1 g (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun τ : ℝ ↦ (t - τ) ^ (-(β / 2)) * deriv g τ) volume 0 t := by
  have hrl : IntegrableOn
      (fun τ : ℝ ↦ ((t - τ) ^ ((1 - β / 2) - 1) / Real.Gamma (1 - β / 2)) • deriv g τ)
      (Ioo 0 t) :=
    (MeasureTheory.riemannLiouvilleIntegrable_iff.mp
      (riemannLiouvilleIntegrable_half_order_of_contDiffOn hβ1 hg ht))
  have hrl' : IntegrableOn
      (fun τ : ℝ ↦ Real.Gamma (1 - β / 2) *
        (((t - τ) ^ ((1 - β / 2) - 1) / Real.Gamma (1 - β / 2)) • deriv g τ))
      (Ioo 0 t) :=
    hrl.const_mul (Real.Gamma (1 - β / 2))
  have hGamma : Real.Gamma (1 - β / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
  refine hrl'.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [smul_eq_mul, show (1 - β / 2) - 1 = -(β / 2) by ring, ← mul_assoc,
    mul_div_cancel₀ _ hGamma]

/-! ### Uniqueness for the Exterior Problem -/

/-- **Uniqueness for the exterior half-line problem**: if $u_1, u_2$ both solve the time-fractional
heat equation of order $\beta \in (0, 1]$ on $x > 0, t > 0$ with quiescent initial data
$u_1(x, 0) = u_2(x, 0) = 0$ ($x > 0$), common boundary trace $u_1(0, t) = u_2(0, t) = g(t)$ for
$t \ge 0$, and right-half-line Laplace regularity, then $u_1(x, t) = u_2(x, t)$ for all
$x \ge 0$ and $t \ge 0$. -/
theorem exterior_fractional_heat_unique {β κ : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hκ : 0 < κ)
    (hsol₁ : IsFractionalHeatSolOn (Ioi 0) β κ u₁)
    (hsol₂ : IsFractionalHeatSolOn (Ioi 0) β κ u₂)
    (hu₁0 : ∀ x > 0, u₁ x 0 = 0)
    (hu₂0 : ∀ x > 0, u₂ x 0 = 0)
    (hg₁ : ∀ t ≥ 0, u₁ 0 t = g t)
    (hg₂ : ∀ t ≥ 0, u₂ 0 t = g t)
    (hreg₁ : IsRightHalfLineLaplaceRegular u₁)
    (hreg₂ : IsRightHalfLineLaplaceRegular u₂) :
    ∀ x ≥ 0, ∀ t ≥ 0, u₁ x t = u₂ x t := by
  let w : ℝ → ℝ → ℝ := u₁ - u₂
  have hreg_w : IsRightHalfLineLaplaceRegular w := hreg₁.sub hreg₂
  intro x hx t ht
  have hlap : ∀ s : ℂ, 0 < s.re →
      PaleyWiener.oneSidedLaplace (fun τ : ℝ ↦ (w x τ : ℂ)) s =
        PaleyWiener.oneSidedLaplace (fun _ : ℝ ↦ ((0 : ℝ) : ℂ)) s := by
    intro s hs
    have hsplit : PaleyWiener.oneSidedLaplace (fun τ : ℝ ↦ (w x τ : ℂ)) s =
        PaleyWiener.oneSidedLaplace (fun τ : ℝ ↦ (u₁ x τ : ℂ)) s -
          PaleyWiener.oneSidedLaplace (fun τ : ℝ ↦ (u₂ x τ : ℂ)) s := by
      rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def,
        PaleyWiener.oneSidedLaplace_def,
        ← integral_sub (hreg₁.integrableOn_laplace hx hs) (hreg₂.integrableOn_laplace hx hs)]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
      dsimp only [w, Pi.sub_apply]
      push_cast
      ring
    have h0_eq :
        PaleyWiener.oneSidedLaplace (fun τ : ℝ ↦ (u₁ 0 τ : ℂ)) s =
          PaleyWiener.oneSidedLaplace (fun τ : ℝ ↦ (u₂ 0 τ : ℂ)) s := by
      rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
      rw [hg₁ τ hτ.le, hg₂ τ hτ.le]
    rw [hsplit,
      oneSidedLaplace_exterior_sol_eq hβ0 hβ1 hκ hsol₁ hu₁0 hreg₁ hs hx,
      oneSidedLaplace_exterior_sol_eq hβ0 hβ1 hκ hsol₂ hu₂0 hreg₂ hs hx,
      h0_eq, sub_self]
    exact (PaleyWiener.oneSidedLaplace_zero_left s).symm
  have hw0 : w x t = 0 :=
    eqOn_Ici_of_oneSidedLaplace_eq_of_re_pos (hreg_w.continuousOn_time hx) continuousOn_const
      (fun s hs ↦ hreg_w.integrableOn_laplace hx hs)
      (fun s _ ↦ by simp)
      hlap ht
  exact sub_eq_zero.mp hw0

/-! ### Interior Transparent Boundary Condition -/

/-- **Interior fractional transparent boundary condition** (Caputo form): if $u$ solves the
time-fractional heat equation of order $\beta \in (0, 1]$ on $x < 0, t > 0$ with quiescent initial
data $u(x, 0) = 0$ ($x < 0$) and $u(0, 0) = 0$, satisfies left-half-line Laplace regularity, has
$C^1[0, T]$ boundary trace $u(0, \cdot)$ for every $T > 0$, and has continuous boundary flux
$t \mapsto \partial_x|_{(-\infty, 0]} u(0, t)$ on $(0, \infty)$, then for every $t > 0$,
$$\frac{\partial u}{\partial x}\bigg|_{x=0^-} = +\frac{1}{\kappa}\, D_t^{\beta / 2} u(0, t).$$ -/
theorem interior_fractional_tbc_caputo {β κ : ℝ} {u : ℝ → ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hκ : 0 < κ)
    (hsol : IsFractionalHeatSolOn (Iio 0) β κ u)
    (hu0 : ∀ x < 0, u x 0 = 0)
    (hu00 : u 0 0 = 0)
    (hreg : IsLeftHalfLineLaplaceRegular u)
    (hcd : ∀ T > 0, ContDiffOn ℝ 1 (u 0) (Icc 0 T))
    (hflux_cont : ContinuousOn (fun t ↦ derivWithin (fun x ↦ u x t) (Iic 0) 0) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    derivWithin (fun x ↦ u x t) (Iic 0) 0 = (1 / κ) * caputoTimeDeriv (β / 2) (u 0) t := by
  let v : ℝ → ℝ → ℝ := fun x τ ↦ u (-x) τ
  have hv_flux_cont : ContinuousOn (fun τ ↦ derivWithin (fun x ↦ v x τ) (Ici 0) 0) (Ioi 0) := by
    refine hflux_cont.neg.congr fun τ (hτ : 0 < τ) ↦ ?_
    have href := (hreg.derivWithin_Ici_reflect hτ le_rfl).1
    simpa [v] using href
  have hv0 : v 0 = u 0 := by ext τ; simp [v]
  have hv00 : v 0 0 = 0 := by rw [hv0]; exact hu00
  have hv_cd : ∀ T > 0, ContDiffOn ℝ 1 (v 0) (Icc 0 T) := by
    intro T hT
    rw [hv0]
    exact hcd T hT
  have hv_tbc := exterior_fractional_tbc_caputo hβ0 hβ1 hκ hsol.reflect
    (fun x hx ↦ hu0 (-x) (neg_lt_zero.mpr hx))
    hv00
    (isLeftHalfLineLaplaceRegular_iff.mp hreg)
    hv_cd
    hv_flux_cont ht
  have href := (hreg.derivWithin_Ici_reflect ht le_rfl).1
  rw [neg_zero] at href
  change derivWithin (fun x ↦ v x t) (Ici 0) 0 = -(1 / κ) * caputoTimeDeriv (β / 2) (v 0) t
    at hv_tbc
  rw [href, hv0] at hv_tbc
  linear_combination -hv_tbc

/-- **Interior fractional transparent boundary condition** (Abel convolution form): under the
hypotheses of `Papers.«arxiv-2610.06631».interior_fractional_tbc_caputo`, for every $t > 0$,
$$\frac{\partial u}{\partial x}\bigg|_{x=0^-} =
  \frac{1}{\kappa\,\Gamma(1 - \beta/2)}
  \int_0^t (t - \tau)^{-\beta/2} \frac{\partial u(0, \tau)}{\partial \tau}\,\mathrm{d}\tau.$$ -/
theorem interior_fractional_tbc {β κ : ℝ} {u : ℝ → ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hκ : 0 < κ)
    (hsol : IsFractionalHeatSolOn (Iio 0) β κ u)
    (hu0 : ∀ x < 0, u x 0 = 0)
    (hu00 : u 0 0 = 0)
    (hreg : IsLeftHalfLineLaplaceRegular u)
    (hcd : ∀ T > 0, ContDiffOn ℝ 1 (u 0) (Icc 0 T))
    (hflux_cont : ContinuousOn (fun t ↦ derivWithin (fun x ↦ u x t) (Iic 0) 0) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    derivWithin (fun x ↦ u x t) (Iic 0) 0 =
      (1 / (κ * Real.Gamma (1 - β / 2))) *
        ∫ τ in (0 : ℝ)..t, (t - τ) ^ (-(β / 2)) * deriv (u 0) τ := by
  rw [interior_fractional_tbc_caputo hβ0 hβ1 hκ hsol hu0 hu00 hreg hcd hflux_cont ht,
    caputoTimeDeriv_eq_integral (by linarith) ht.le (u 0)]
  simp only [smul_eq_mul, one_div, mul_inv_rev]
  ring

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness: $u(x, t) = \sin(x)\,\mathrm{e}^{-t}$ is a nonzero classical solution of
the order-$1$ heat equation ($\kappa = 1$) satisfying both right- and left-half-line Laplace
regularity. -/
theorem exists_isRightHalfLineLaplaceRegular_and_isFractionalHeatSolOn_ne_zero :
    ∃ u : ℝ → ℝ → ℝ, u ≠ 0 ∧
      IsFractionalHeatSolOn univ 1 1 u ∧
      IsRightHalfLineLaplaceRegular u ∧
      IsLeftHalfLineLaplaceRegular u := by
  let u : ℝ → ℝ → ℝ := fun x t ↦ Real.sin x * Real.exp (-t)
  have hu_ne : u ≠ 0 := by
    intro h
    have hval := congrFun (congrFun h (Real.pi / 2)) 0
    simp [u] at hval
  have hdt : ∀ x t : ℝ, deriv (u x) t = -Real.sin x * Real.exp (-t) := fun x t ↦ by
    simpa [u, mul_comm, mul_assoc] using (((hasDerivAt_neg t).exp).const_mul (Real.sin x)).deriv
  have hdx_has : ∀ t x : ℝ,
      HasDerivAt (fun y ↦ u y t) (Real.cos x * Real.exp (-t)) x := fun t x ↦
    (Real.hasDerivAt_sin x).mul_const (Real.exp (-t))
  have hdw_x : ∀ t x : ℝ, 0 ≤ x →
      derivWithin (fun y ↦ u y t) (Ici 0) x = Real.cos x * Real.exp (-t) := fun t x hx ↦
    (hdx_has t x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)
  have hd2_has : ∀ t x : ℝ,
      HasDerivAt (deriv (fun z ↦ u z t)) (-Real.sin x * Real.exp (-t)) x := fun t x ↦ by
    have hfun : deriv (fun z ↦ u z t) = fun y ↦ Real.cos y * Real.exp (-t) :=
      funext fun y ↦ (hdx_has t y).deriv
    rw [hfun]
    simpa using (Real.hasDerivAt_cos x).mul_const (Real.exp (-t))
  have hd2_eq : ∀ t x : ℝ,
      iteratedDeriv 2 (fun y ↦ u y t) x = -Real.sin x * Real.exp (-t) := fun t x ↦ by
    rw [iteratedDeriv_succ', iteratedDeriv_one, (hd2_has t x).deriv]
  have hsol : IsFractionalHeatSolOn univ 1 1 u := fun x _ t _ ↦ by
    rw [caputoTimeDeriv_one, hdt, hd2_eq]; ring
  have hsin_exp : ∀ x t : ℝ, 0 ≤ t → |Real.sin x * Real.exp (-t)| ≤ 1 := fun x t ht ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |Real.sin x| * Real.exp (-t) ≤ 1 * 1 :=
          mul_le_mul (Real.abs_sin_le_one x) (Real.exp_le_one_iff.mpr (by linarith))
            (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  have hcos_exp : ∀ x t : ℝ, 0 ≤ t → |Real.cos x * Real.exp (-t)| ≤ 1 := fun x t ht ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |Real.cos x| * Real.exp (-t) ≤ 1 * 1 :=
          mul_le_mul (Real.abs_cos_le_one x) (Real.exp_le_one_iff.mpr (by linarith))
            (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  have hreg_u : IsRightHalfLineLaplaceRegular u := by
    rw [isRightHalfLineLaplaceRegular_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _ T _
      have hcd : ContDiff ℝ 1 (u x) := contDiff_const.mul (contDiff_neg.exp)
      exact hcd.contDiffOn.absolutelyContinuousOnInterval
    · intro x _ s hs
      have hmu : AEStronglyMeasurable (u x) (volume.restrict (Ioi (0 : ℝ))) :=
        Continuous.aestronglyMeasurable (by fun_prop)
      have hmdu : AEStronglyMeasurable (deriv (u x)) (volume.restrict (Ioi (0 : ℝ))) := by
        rw [show deriv (u x) = fun t ↦ -Real.sin x * Real.exp (-t) from funext (hdt x)]
        exact Continuous.aestronglyMeasurable (by fun_prop)
      refine ⟨integrableOn_cexp_neg_mul_ofReal_of_expOrder hmu (M := 1) (c := 0)
          (fun t ht ↦ by simpa [u] using hsin_exp x t ht.le) hs,
        integrableOn_cexp_neg_mul_ofReal_of_expOrder hmdu (M := 1) (c := 0)
          (fun t ht ↦ ?_) hs⟩
      rw [hdt, show -Real.sin x * Real.exp (-t) = -(Real.sin x * Real.exp (-t)) by ring, abs_neg]
      simpa using hsin_exp x t ht.le
    · intro t _ x hx
      rw [hdw_x t x hx]
      exact (hdx_has t x).hasDerivWithinAt
    · intro t _ x hx
      rw [hd2_eq t x]
      exact ((Real.hasDerivAt_cos x).mul_const (Real.exp (-t))).hasDerivWithinAt.congr
        (fun y hy ↦ hdw_x t y hy.le) (hdw_x t x hx.le)
    · intro s hs x₀ _
      refine ⟨Ici 0, self_mem_nhdsWithin, fun t ↦ Real.exp (-s.re * t),
        integrableOn_exp_mul_Ioi (by linarith) 0, fun x hx t ht ↦ ?_⟩
      rw [hdw_x t x hx, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
      rw [hre]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (hcos_exp x t ht.le)
    · intro s hs x₀ _
      refine ⟨Ioi 0, self_mem_nhdsWithin, fun t ↦ Real.exp (-s.re * t),
        integrableOn_exp_mul_Ioi (by linarith) 0, fun x _ t ht ↦ ?_⟩
      rw [hd2_eq t x, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
      rw [hre, show -Real.sin x * Real.exp (-t) = -(Real.sin x * Real.exp (-t)) by ring, abs_neg]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (hsin_exp x t ht.le)
    · intro s hs
      refine ⟨∫ t in Ioi (0 : ℝ), Real.exp (-s.re * t),
        Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨0, fun x _ ↦ ?_⟩)⟩
      rw [PaleyWiener.oneSidedLaplace_def]
      have hmu : AEStronglyMeasurable (u x) (volume.restrict (Ioi (0 : ℝ))) :=
        Continuous.aestronglyMeasurable (by fun_prop)
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
        (integrableOn_cexp_neg_mul_ofReal_of_expOrder hmu (M := 1) (c := 0)
          (fun t ht ↦ by simpa [u] using hsin_exp x t ht.le) hs).norm
        (integrableOn_exp_mul_Ioi (by linarith) 0) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
      rw [hre]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (hsin_exp x t ht.le)
  have hreg_l : IsLeftHalfLineLaplaceRegular u := by
    rw [isLeftHalfLineLaplaceRegular_iff,
      show (fun x t ↦ u (-x) t) = -u from funext fun x ↦ funext fun t ↦ by simp [u, Real.sin_neg]]
    have hzero : IsRightHalfLineLaplaceRegular (0 : ℝ → ℝ → ℝ) := by
      rw [isRightHalfLineLaplaceRegular_iff]
      refine ⟨fun _ _ _ _ ↦
          (contDiff_const (c := (0 : ℝ))).contDiffOn.absolutelyContinuousOnInterval,
        fun _ _ _ _ ↦ ⟨by simp, by simp⟩,
        fun _ _ x _ ↦ by simpa using (hasDerivWithinAt_const x (Ici 0) (0 : ℝ)),
        fun _ _ x _ ↦ by simp [hasDerivWithinAt_const],
        fun _ _ _ _ ↦ ⟨Ici 0, self_mem_nhdsWithin, 0, integrableOn_zero, fun _ _ _ _ ↦ by simp⟩,
        fun _ _ _ _ ↦ ⟨Ioi 0, self_mem_nhdsWithin, 0, integrableOn_zero, fun _ _ _ _ ↦ by simp⟩,
        fun _ _ ↦ ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun _ ↦ by
          simp [PaleyWiener.oneSidedLaplace_def])⟩⟩
    simpa [zero_sub] using hzero.sub hreg_u
  exact ⟨u, hu_ne, hsol, hreg_u, hreg_l⟩

end Papers.arxiv_2610_06631
