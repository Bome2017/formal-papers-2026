module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmed, Heather Cihak, Gregory Handy,
   "Stability and Wandering of Bumps in Neural Fields with Interneuron Subtypes",
   arXiv:2609.13074, https://arxiv.org/abs/2609.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2609_13074.Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Stationary Bump Solutions and Piecewise Interface Threshold Equations

This module formalizes the stationary localized activity ("bump") solutions of the deterministic
three-population neural field model with excitatory (`exc`), parvalbumin-expressing (`pv`), and
somatostatin-expressing (`sst`) subpopulations under standard Lean axioms.

In the high-gain Heaviside firing-rate regime, time-independent equilibria satisfy coupled spatial
convolution equations on either the periodic `360`-degree orientation ring or the infinite real
line, both invariant under continuous spatial translations. Pinning a symmetric single-active-region
bump to the origin with superthreshold half-widths `a : SubtypePop → ℝ` reduces the convolution
integrals to active intervals `[-a_n, a_n]`. Evaluating the exponential weight kernel over an active
interval yields a three-branch closed-form expression in terms of `Real.sinh` and `Real.cosh`, and
matching firing thresholds `θ_m = U_m(a_m)` across all ordering regimes of `(a_e, a_p, a_s)` yields
twelve piecewise threshold equations. Every stationary bump profile is proved to be continuously
differentiable (`C^1`) across all of `ℝ` — including across the active-region interfaces `x = ±a_n`
— with explicit spatial derivative formulas needed for interface linearization and stochastic
wandering analysis.

## Main declarations

* `Papers.arxiv_2609_13074.IsStationaryRingSolution`,
  `Papers.arxiv_2609_13074.IsStationaryLineSolution`,
  `Papers.arxiv_2609_13074.IsStationaryRingSolution.shift`,
  `Papers.arxiv_2609_13074.IsStationaryLineSolution.shift` — stationary equilibrium predicates on
  the orientation ring and full real line, equivalence to time-constant deterministic solutions, and
  continuous translational invariance.
* `Papers.arxiv_2609_13074.stationaryRingProfile`,
  `Papers.arxiv_2609_13074.stationaryBumpProfile`,
  `Papers.arxiv_2609_13074.IsSymmetricLineBump`,
  `Papers.arxiv_2609_13074.IsSymmetricRingBump` — active-interval convolution profiles, even
  symmetry, exact ring-to-line agreement for `|x| + a_n ≤ 180`, and two-way equivalence with
  single-active-region symmetric bump solutions.
* `Papers.arxiv_2609_13074.expActiveConv`,
  `Papers.arxiv_2609_13074.intervalIntegral_expWeightKernel_eq_expActiveConv` — closed-form
  piecewise evaluation of exponential weight convolutions over `[-c, c]`.
* `Papers.arxiv_2609_13074.interfaceSinhTerm`,
  `Papers.arxiv_2609_13074.interfaceCoshTerm`,
  `Papers.arxiv_2609_13074.piecewiseThresholdExc`,
  `Papers.arxiv_2609_13074.piecewiseThresholdPv`,
  `Papers.arxiv_2609_13074.piecewiseThresholdSst`,
  `Papers.arxiv_2609_13074.piecewiseThreshold`,
  `Papers.arxiv_2609_13074.stationaryBumpProfile_at_halfwidth_eq_piecewiseThreshold` — interface
  hyperbolic building blocks, four-branch piecewise threshold formulas for all three populations,
  exhaustiveness and pairwise disjointness of the half-width ordering regimes, and exact derivation
  of `U_m(a_m) = piecewiseThreshold P a m`.
* `Papers.arxiv_2609_13074.hasDerivAt_stationaryBumpProfile`,
  `Papers.arxiv_2609_13074.deriv_stationaryBumpProfile`,
  `Papers.arxiv_2609_13074.contDiff_one_stationaryBumpProfile`,
  `Papers.arxiv_2609_13074.deriv_stationaryBumpProfile_at_halfwidth`,
  `Papers.arxiv_2609_13074.IsSymmetricLineBump.deriv_at_halfwidth_nonpos` — global `C^1`
  regularity, oddness of the spatial derivative, interface derivative formula, and nonpositive slope
  at the right threshold crossing.
* `Papers.arxiv_2609_13074.benchmarkHalfwidths`,
  `Papers.arxiv_2609_13074.benchmarkThresholds` — reference half-widths `(7/4, 5/4, 3/2)` and
  associated firing thresholds under `tableOneParams`.

## Source correspondence

* Section 3, lines 148–161, Eq. (3.1):
  `IsStationaryRingSolution`, `IsStationaryLineSolution`,
  `isDeterministicRingSolution_const_iff_isStationaryRingSolution`,
  `IsStationaryRingSolution.shift`, `IsStationaryLineSolution.shift`.
* Section 3, lines 154–164, Eq. (3.2): `stationaryRingProfile`, `stationaryBumpProfile`,
  `stationaryRingProfile_eq_stationaryBumpProfile`, `IsSymmetricLineBump`, `IsSymmetricRingBump`,
  `IsSymmetricLineBump.eq_stationaryBumpProfile`, `isSymmetricLineBump_stationaryBumpProfile`,
  `IsSymmetricRingBump.eq_stationaryRingProfile`, `isSymmetricRingBump_stationaryRingProfile`.
* Section 3, lines 165–172, Eq. (3.3): `expActiveConv`,
  `intervalIntegral_expWeightKernel_eq_expActiveConv`,
  `intervalIntegral_expWeightKernel_of_gt`, `intervalIntegral_expWeightKernel_of_abs_lt`,
  `intervalIntegral_expWeightKernel_of_lt_neg`,
  `intervalIntegral_ringWeightKernel_eq_expActiveConv`.
* Section 3, lines 174–210, Eqs. (3.4a)–(3.4c):
  `interfaceSinhTerm`, `interfaceCoshTerm`, `piecewiseThresholdExc`, `piecewiseThresholdPv`,
  `piecewiseThresholdSst`, `piecewiseThreshold`,
  `stationaryBumpProfile_at_halfwidth_eq_piecewiseThreshold`.
* Sections 3, 4, and 6 (interface linearization regularity):
  `hasDerivAt_stationaryBumpProfile`, `contDiff_one_stationaryBumpProfile`,
  `deriv_stationaryBumpProfile_at_halfwidth`, `IsSymmetricLineBump.deriv_at_halfwidth_nonpos`.
* Section 2, Figure 1C caption (line 103) and Section 4–5 benchmark half-widths:
  `benchmarkHalfwidths`, `benchmarkThresholds`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2609_13074

/-! ### Stationary neural field equations and continuous translation invariance -/

/-- Time-independent equilibrium of the deterministic three-population Heaviside neural field on
the `360`-degree orientation ring. -/
def IsStationaryRingSolution (P : NeuralFieldParams) (θ : SubtypePop → ℝ)
    (U : SubtypePop → ℝ → ℝ) : Prop :=
  ∀ m x, U m x = ∑ n : SubtypePop, popSign n * ringConv (ringWeightKernel P m n)
    (fun y ↦ heavisideRate (θ n) (U n y)) x

/-- Unfolds `IsStationaryRingSolution`. -/
theorem isStationaryRingSolution_def (P : NeuralFieldParams) (θ : SubtypePop → ℝ)
    (U : SubtypePop → ℝ → ℝ) :
    IsStationaryRingSolution P θ U = ∀ m x, U m x = ∑ n : SubtypePop,
      popSign n * ringConv (ringWeightKernel P m n) (fun y ↦ heavisideRate (θ n) (U n y)) x := by
  rfl

/-- Pointwise characterization of `IsStationaryRingSolution`. -/
@[simp, grind =]
theorem isStationaryRingSolution_iff {P : NeuralFieldParams} {θ : SubtypePop → ℝ}
    {U : SubtypePop → ℝ → ℝ} :
    IsStationaryRingSolution P θ U ↔ ∀ m x, U m x = ∑ n : SubtypePop,
      popSign n * ringConv (ringWeightKernel P m n) (fun y ↦ heavisideRate (θ n) (U n y)) x := by
  rfl

/-- Time-independent equilibrium of the deterministic three-population Heaviside neural field on
the full real line. -/
def IsStationaryLineSolution (P : NeuralFieldParams) (θ : SubtypePop → ℝ)
    (U : SubtypePop → ℝ → ℝ) : Prop :=
  ∀ m x, U m x = ∑ n : SubtypePop, popSign n * lineConv (expWeightKernel P m n)
    (fun y ↦ heavisideRate (θ n) (U n y)) x

/-- Unfolds `IsStationaryLineSolution`. -/
theorem isStationaryLineSolution_def (P : NeuralFieldParams) (θ : SubtypePop → ℝ)
    (U : SubtypePop → ℝ → ℝ) :
    IsStationaryLineSolution P θ U = ∀ m x, U m x = ∑ n : SubtypePop,
      popSign n * lineConv (expWeightKernel P m n) (fun y ↦ heavisideRate (θ n) (U n y)) x := by
  rfl

/-- Pointwise characterization of `IsStationaryLineSolution`. -/
@[simp, grind =]
theorem isStationaryLineSolution_iff {P : NeuralFieldParams} {θ : SubtypePop → ℝ}
    {U : SubtypePop → ℝ → ℝ} :
    IsStationaryLineSolution P θ U ↔ ∀ m x, U m x = ∑ n : SubtypePop,
      popSign n * lineConv (expWeightKernel P m n) (fun y ↦ heavisideRate (θ n) (U n y)) x := by
  rfl

/-- Explicit three-population expansion of a stationary ring solution into excitatory convolution
minus PV and SST inhibitory convolutions. -/
theorem IsStationaryRingSolution.eq_three_terms {P : NeuralFieldParams} {θ : SubtypePop → ℝ}
    {U : SubtypePop → ℝ → ℝ} (hU : IsStationaryRingSolution P θ U) (m : SubtypePop) (x : ℝ) :
    U m x =
      ringConv (ringWeightKernel P m .exc) (fun y ↦ heavisideRate (θ .exc) (U .exc y)) x -
        ringConv (ringWeightKernel P m .pv) (fun y ↦ heavisideRate (θ .pv) (U .pv y)) x -
        ringConv (ringWeightKernel P m .sst) (fun y ↦ heavisideRate (θ .sst) (U .sst y)) x := by
  rw [isStationaryRingSolution_iff.mp hU m x, sum_subtypePop]
  simp only [popSign_exc, popSign_pv, popSign_sst]; ring

/-- Characterization of `IsStationaryRingSolution` by its explicit three-population equations. -/
theorem isStationaryRingSolution_iff_three_terms {P : NeuralFieldParams} {θ : SubtypePop → ℝ}
    {U : SubtypePop → ℝ → ℝ} :
    IsStationaryRingSolution P θ U ↔ ∀ m x, U m x =
      ringConv (ringWeightKernel P m .exc) (fun y ↦ heavisideRate (θ .exc) (U .exc y)) x -
        ringConv (ringWeightKernel P m .pv) (fun y ↦ heavisideRate (θ .pv) (U .pv y)) x -
        ringConv (ringWeightKernel P m .sst) (fun y ↦ heavisideRate (θ .sst) (U .sst y)) x := by
  refine ⟨fun h m x ↦ h.eq_three_terms m x, fun h ↦ isStationaryRingSolution_iff.mpr fun m x ↦ ?_⟩
  rw [h m x, sum_subtypePop]; simp only [popSign_exc, popSign_pv, popSign_sst]; ring

/-- Explicit three-population expansion of a stationary full-line solution into excitatory
convolution minus PV and SST inhibitory convolutions. -/
theorem IsStationaryLineSolution.eq_three_terms {P : NeuralFieldParams} {θ : SubtypePop → ℝ}
    {U : SubtypePop → ℝ → ℝ} (hU : IsStationaryLineSolution P θ U) (m : SubtypePop) (x : ℝ) :
    U m x =
      lineConv (expWeightKernel P m .exc) (fun y ↦ heavisideRate (θ .exc) (U .exc y)) x -
        lineConv (expWeightKernel P m .pv) (fun y ↦ heavisideRate (θ .pv) (U .pv y)) x -
        lineConv (expWeightKernel P m .sst) (fun y ↦ heavisideRate (θ .sst) (U .sst y)) x := by
  rw [isStationaryLineSolution_iff.mp hU m x, sum_subtypePop]
  simp only [popSign_exc, popSign_pv, popSign_sst]; ring

/-- Characterization of `IsStationaryLineSolution` by its explicit three-population equations. -/
theorem isStationaryLineSolution_iff_three_terms {P : NeuralFieldParams} {θ : SubtypePop → ℝ}
    {U : SubtypePop → ℝ → ℝ} :
    IsStationaryLineSolution P θ U ↔ ∀ m x, U m x =
      lineConv (expWeightKernel P m .exc) (fun y ↦ heavisideRate (θ .exc) (U .exc y)) x -
        lineConv (expWeightKernel P m .pv) (fun y ↦ heavisideRate (θ .pv) (U .pv y)) x -
        lineConv (expWeightKernel P m .sst) (fun y ↦ heavisideRate (θ .sst) (U .sst y)) x := by
  refine ⟨fun h m x ↦ h.eq_three_terms m x, fun h ↦ isStationaryLineSolution_iff.mpr fun m x ↦ ?_⟩
  rw [h m x, sum_subtypePop]; simp only [popSign_exc, popSign_pv, popSign_sst]; ring

/-- `U` is a stationary ring solution if and only if its Heaviside `ringFieldDrift` vanishes. -/
theorem isStationaryRingSolution_iff_ringFieldDrift_eq_zero {P : NeuralFieldParams}
    {θ : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} :
    IsStationaryRingSolution P θ U ↔
      ∀ m x, ringFieldDrift P (fun n u ↦ heavisideRate (θ n) u) U m x = 0 := by
  simp_rw [isStationaryRingSolution_iff, ringFieldDrift_def]
  exact ⟨fun h m x ↦ by linarith [h m x], fun h m x ↦ by linarith [h m x]⟩

/-- `U` is a stationary line solution if and only if its Heaviside `lineFieldDrift` vanishes. -/
theorem isStationaryLineSolution_iff_lineFieldDrift_eq_zero {P : NeuralFieldParams}
    {θ : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} :
    IsStationaryLineSolution P θ U ↔
      ∀ m x, lineFieldDrift P (fun n u ↦ heavisideRate (θ n) u) U m x = 0 := by
  simp_rw [isStationaryLineSolution_iff, lineFieldDrift_def]
  exact ⟨fun h m x ↦ by linarith [h m x], fun h m x ↦ by linarith [h m x]⟩

/-- Every stationary ring profile defines a time-constant deterministic ring solution. -/
theorem IsStationaryRingSolution.isDeterministicRingSolution_const {P : NeuralFieldParams}
    {θ : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} (hU : IsStationaryRingSolution P θ U) :
    IsDeterministicRingSolution P (fun n u ↦ heavisideRate (θ n) u) (fun m x _ ↦ U m x) := by
  rw [isDeterministicRingSolution_iff]; intro m x t
  rw [isStationaryRingSolution_iff_ringFieldDrift_eq_zero.mp hU m x, mul_zero]
  exact hasDerivAt_const t (U m x)

/-- When all membrane time constants are nonzero, a time-independent profile `U` solves the
deterministic Heaviside ring evolution if and only if `IsStationaryRingSolution P θ U`. -/
theorem isDeterministicRingSolution_const_iff_isStationaryRingSolution {P : NeuralFieldParams}
    (hτ : ∀ m, P.tau m ≠ 0) {θ : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} :
    IsDeterministicRingSolution P (fun n u ↦ heavisideRate (θ n) u) (fun m x _ ↦ U m x) ↔
      IsStationaryRingSolution P θ U := by
  rw [isDeterministicRingSolution_const_iff hτ,
    isStationaryRingSolution_iff_ringFieldDrift_eq_zero]

private theorem ringConv_shift_of_periodic {a b : ℝ → ℝ} (ha : Function.Periodic a 360)
    (hb : Function.Periodic b 360) (Δ x : ℝ) :
    ringConv a (fun y ↦ b (y - Δ)) x = ringConv a b (x - Δ) := by
  rw [ringConv_def, ringConv_def]
  let g : ℝ → ℝ := fun u ↦ a (x - Δ - u) * b u
  have hcongr : ∀ y : ℝ, a (x - y) * b (y - Δ) = g (y - Δ) := fun y ↦ by
    dsimp [g]; rw [show x - Δ - (y - Δ) = x - y by ring]
  simp_rw [hcongr]
  rw [intervalIntegral.integral_comp_sub_right g Δ]
  have hper : Function.Periodic g 360 := fun u ↦ by
    dsimp [g]; rw [show x - Δ - (u + 360) = x - Δ - u - 360 by ring, ha.sub_eq, hb u]
  rw [show (180 : ℝ) - Δ = (-180 - Δ) + 360 by ring,
    hper.intervalIntegral_add_eq (-180 - Δ) (-180), show (-180 : ℝ) + 360 = 180 by norm_num]

private theorem lineConv_shift (a b : ℝ → ℝ) (Δ x : ℝ) :
    lineConv a (fun y ↦ b (y - Δ)) x = lineConv a b (x - Δ) := by
  rw [lineConv_def, lineConv_def]
  let g : ℝ → ℝ := fun u ↦ a (x - Δ - u) * b u
  have hcongr : (fun y : ℝ ↦ a (x - y) * b (y - Δ)) = fun y ↦ g (y + -Δ) := by
    ext y; dsimp [g]; rw [show x - Δ - (y + -Δ) = x - y by ring, show y + -Δ = y - Δ by ring]
  rw [hcongr, integral_add_right_eq_self g (-Δ)]

/-- Continuous spatial translation invariance of stationary ring solutions: shifting a
`360`-periodic stationary ring profile by `Δ` yields another stationary ring solution. -/
theorem IsStationaryRingSolution.shift {P : NeuralFieldParams} {θ : SubtypePop → ℝ}
    {U : SubtypePop → ℝ → ℝ} (hU : IsStationaryRingSolution P θ U)
    (hper : ∀ n, Function.Periodic (U n) 360) (Δ : ℝ) :
    IsStationaryRingSolution P θ (fun n x ↦ U n (x - Δ)) := by
  rw [isStationaryRingSolution_iff]; intro m x
  have hshift (n : SubtypePop) :
      ringConv (ringWeightKernel P m n) (fun y ↦ heavisideRate (θ n) (U n (y - Δ))) x =
        ringConv (ringWeightKernel P m n) (fun y ↦ heavisideRate (θ n) (U n y)) (x - Δ) :=
    ringConv_shift_of_periodic (periodic_ringWeightKernel P m n)
      (b := fun y ↦ heavisideRate (θ n) (U n y)) (fun y ↦ by simp only [hper n y]) Δ x
  simp_rw [hshift]
  exact isStationaryRingSolution_iff.mp hU m (x - Δ)

/-- Continuous spatial translation invariance of stationary full-line solutions: shifting any
stationary line profile by `Δ` yields another stationary line solution. -/
theorem IsStationaryLineSolution.shift {P : NeuralFieldParams} {θ : SubtypePop → ℝ}
    {U : SubtypePop → ℝ → ℝ} (hU : IsStationaryLineSolution P θ U) (Δ : ℝ) :
    IsStationaryLineSolution P θ (fun n x ↦ U n (x - Δ)) := by
  rw [isStationaryLineSolution_iff]; intro m x
  have hshift (n : SubtypePop) :
      lineConv (expWeightKernel P m n) (fun y ↦ heavisideRate (θ n) (U n (y - Δ))) x =
        lineConv (expWeightKernel P m n) (fun y ↦ heavisideRate (θ n) (U n y)) (x - Δ) :=
    lineConv_shift (expWeightKernel P m n) (fun y ↦ heavisideRate (θ n) (U n y)) Δ x
  simp_rw [hshift]
  exact isStationaryLineSolution_iff.mp hU m (x - Δ)

/-! ### Single-active-region symmetric bump profiles and reduction to active intervals -/

/-- Candidate symmetric stationary bump profile on the orientation ring generated by superthreshold
active intervals `[-a_n, a_n]`. -/
def stationaryRingProfile (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m : SubtypePop)
    (x : ℝ) : ℝ :=
  ∑ n : SubtypePop, popSign n * ∫ y in (-a n)..(a n), ringWeightKernel P m n (x - y)

/-- Unfolds `stationaryRingProfile`. -/
theorem stationaryRingProfile_def (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) (x : ℝ) :
    stationaryRingProfile P a m x =
      ∑ n : SubtypePop, popSign n * ∫ y in (-a n)..(a n), ringWeightKernel P m n (x - y) := by rfl

/-- Explicit three-integral expansion of `stationaryRingProfile` into excitatory minus PV and SST
active-region integrals. -/
theorem stationaryRingProfile_eq_three_terms (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) (x : ℝ) :
    stationaryRingProfile P a m x =
      (∫ y in (-a .exc)..(a .exc), ringWeightKernel P m .exc (x - y)) -
        (∫ y in (-a .pv)..(a .pv), ringWeightKernel P m .pv (x - y)) -
        (∫ y in (-a .sst)..(a .sst), ringWeightKernel P m .sst (x - y)) := by
  rw [stationaryRingProfile_def, sum_subtypePop]
  simp only [popSign_exc, popSign_pv, popSign_sst]; ring

/-- Candidate symmetric stationary bump profile on the full real line generated by superthreshold
active intervals `[-a_n, a_n]`. -/
def stationaryBumpProfile (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m : SubtypePop)
    (x : ℝ) : ℝ :=
  ∑ n : SubtypePop, popSign n * ∫ y in (-a n)..(a n), expWeightKernel P m n (x - y)

/-- Unfolds `stationaryBumpProfile`. -/
theorem stationaryBumpProfile_def (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) (x : ℝ) :
    stationaryBumpProfile P a m x =
      ∑ n : SubtypePop, popSign n * ∫ y in (-a n)..(a n), expWeightKernel P m n (x - y) := by rfl

/-- Explicit three-integral expansion of `stationaryBumpProfile` into excitatory minus PV and SST
active-region integrals. -/
theorem stationaryBumpProfile_eq_three_terms (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) (x : ℝ) :
    stationaryBumpProfile P a m x =
      (∫ y in (-a .exc)..(a .exc), expWeightKernel P m .exc (x - y)) -
        (∫ y in (-a .pv)..(a .pv), expWeightKernel P m .pv (x - y)) -
        (∫ y in (-a .sst)..(a .sst), expWeightKernel P m .sst (x - y)) := by
  rw [stationaryBumpProfile_def, sum_subtypePop]
  simp only [popSign_exc, popSign_pv, popSign_sst]; ring

private theorem intervalIntegral_even_sub_neg {w : ℝ → ℝ} (hw : ∀ z, w (-z) = w z) (c x : ℝ) :
    (∫ y in (-c)..c, w (-x - y)) = ∫ y in (-c)..c, w (x - y) := by
  have hcongr : (fun y : ℝ ↦ w (-x - y)) = fun y ↦ w (x - (-y)) := by
    ext y; rw [show -x - y = -(x - (-y)) by ring, hw]
  rw [hcongr, intervalIntegral.integral_comp_neg (fun y ↦ w (x - y)), neg_neg]

/-- `stationaryRingProfile P a m` is an even function of position `x`. -/
@[simp, grind =]
theorem stationaryRingProfile_neg (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) (x : ℝ) :
    stationaryRingProfile P a m (-x) = stationaryRingProfile P a m x := by
  rw [stationaryRingProfile_def, stationaryRingProfile_def]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [intervalIntegral_even_sub_neg (ringWeightKernel_neg P m n)]

/-- `stationaryBumpProfile P a m` is an even function of position `x`. -/
@[simp, grind =]
theorem stationaryBumpProfile_neg (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) (x : ℝ) :
    stationaryBumpProfile P a m (-x) = stationaryBumpProfile P a m x := by
  rw [stationaryBumpProfile_def, stationaryBumpProfile_def]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [intervalIntegral_even_sub_neg (expWeightKernel_neg P m n)]

/-- `stationaryRingProfile P a m` is periodic with period `360`. -/
theorem periodic_stationaryRingProfile (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) : Function.Periodic (stationaryRingProfile P a m) 360 := by
  intro x; rw [stationaryRingProfile_def, stationaryRingProfile_def]
  refine Finset.sum_congr rfl fun n _ ↦ congrArg _ (intervalIntegral.integral_congr fun y _ ↦ ?_)
  rw [show x + 360 - y = x - y + 360 by ring, periodic_ringWeightKernel P m n (x - y)]

/-- When `0 ≤ c` and `|x| + c ≤ 180`, no wrap-around occurs across `[-c, c]` and the ring weight
integral coincides identically with the Euclidean exponential weight integral. -/
theorem intervalIntegral_ringWeightKernel_eq_expWeightKernel {P : NeuralFieldParams}
    {c x : ℝ} (hc : 0 ≤ c) (hx : |x| + c ≤ 180) (m n : SubtypePop) :
    (∫ y in (-c)..c, ringWeightKernel P m n (x - y)) =
      ∫ y in (-c)..c, expWeightKernel P m n (x - y) := by
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le (by linarith)] at hy
  have hy_abs : |y| ≤ c := abs_le.mpr hy
  exact ringWeightKernel_eq_expWeightKernel_of_abs_le ((abs_sub x y).trans (by linarith)) P m n

/-- Exact ring-to-line profile equivalence: whenever `0 ≤ a_n` and `|x| + a_n ≤ 180` for all `n`,
`stationaryRingProfile` equals `stationaryBumpProfile` without wrap-around error. -/
theorem stationaryRingProfile_eq_stationaryBumpProfile {P : NeuralFieldParams}
    {a : SubtypePop → ℝ} {x : ℝ} (ha : ∀ n, 0 ≤ a n) (hx : ∀ n, |x| + a n ≤ 180)
    (m : SubtypePop) : stationaryRingProfile P a m x = stationaryBumpProfile P a m x := by
  rw [stationaryRingProfile_def, stationaryBumpProfile_def]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [intervalIntegral_ringWeightKernel_eq_expWeightKernel (ha n) (hx n) m n]

/-- Single-contiguous-active-region symmetric stationary bump solution on the full real line,
pinned at `x = 0` with active half-widths `a : SubtypePop → ℝ` and thresholds `θ`. -/
structure IsSymmetricLineBump (P : NeuralFieldParams) (θ a : SubtypePop → ℝ)
    (U : SubtypePop → ℝ → ℝ) : Prop where
  /-- Each population has a strictly positive active half-width `0 < a_n`. -/
  halfwidth_pos : ∀ n, 0 < a n
  /-- `U` solves the stationary Heaviside neural field equations on `ℝ`. -/
  isStationary : IsStationaryLineSolution P θ U
  /-- Each population profile is symmetric about the bump center `x = 0`. -/
  even : ∀ n x, U n (-x) = U n x
  /-- Each population is strictly superthreshold throughout `(-a_n, a_n)`. -/
  gt_on_active : ∀ n x, x ∈ Ioo (-a n) (a n) → θ n < U n x
  /-- Each population crosses its firing threshold at the right interface `x = a_n`. -/
  eq_at_right : ∀ n, U n (a n) = θ n
  /-- Each population remains strictly subthreshold everywhere outside `[-a_n, a_n]`. -/
  lt_outside : ∀ n x, a n < |x| → U n x < θ n

/-- Active half-widths of a symmetric line bump are nonnegative. -/
theorem IsSymmetricLineBump.halfwidth_nonneg {P : NeuralFieldParams} {θ a : SubtypePop → ℝ}
    {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricLineBump P θ a U) (n : SubtypePop) : 0 ≤ a n :=
  (hU.halfwidth_pos n).le

/-- By even symmetry, a symmetric line bump also matches its firing threshold at `x = -a_n`. -/
theorem IsSymmetricLineBump.eq_at_left {P : NeuralFieldParams} {θ a : SubtypePop → ℝ}
    {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricLineBump P θ a U) (n : SubtypePop) :
    U n (-a n) = θ n := by
  rw [hU.even n (a n), hU.eq_at_right n]

/-- On the closed active interval `[-a_n, a_n]`, `θ_n ≤ U_n(x)`. -/
theorem IsSymmetricLineBump.ge_on_Icc {P : NeuralFieldParams} {θ a : SubtypePop → ℝ}
    {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricLineBump P θ a U) (n : SubtypePop) {x : ℝ}
    (hx : x ∈ Icc (-a n) (a n)) : θ n ≤ U n x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · exact (hU.eq_at_left n).ge
  · rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact (hU.eq_at_right n).ge
    · exact (hU.gt_on_active n x ⟨hgt, hlt⟩).le

/-- Pointwise identity between `heavisideRate (θ_n) (U_n y)` and the indicator of `[-a_n, a_n]` for
any symmetric line bump. -/
theorem IsSymmetricLineBump.heavisideRate_eq_indicator {P : NeuralFieldParams}
    {θ a : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricLineBump P θ a U)
    (n : SubtypePop) (y : ℝ) :
    heavisideRate (θ n) (U n y) = (Icc (-a n) (a n)).indicator 1 y := by
  by_cases hy : y ∈ Icc (-a n) (a n)
  · rw [indicator_of_mem hy, Pi.one_apply, heavisideRate_of_le (hU.ge_on_Icc n hy)]
  · have habs : a n < |y| := by rwa [mem_Icc, ← abs_le, not_le] at hy
    rw [indicator_of_notMem hy, heavisideRate_of_lt (hU.lt_outside n y habs)]

private theorem lineConv_indicator_Icc (w : ℝ → ℝ) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    lineConv w ((Icc (-c) c).indicator 1) x = ∫ y in (-c)..c, w (x - y) := by
  rw [lineConv_def]
  have hcongr : (fun y : ℝ ↦ w (x - y) * (Icc (-c) c).indicator 1 y) =
      (Icc (-c) c).indicator (fun y ↦ w (x - y)) := by
    ext y; by_cases hy : y ∈ Icc (-c) c <;> simp [hy]
  rw [hcongr, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]

/-- Every single-active-region symmetric line bump `U` coincides identically with
`stationaryBumpProfile P a`. -/
theorem IsSymmetricLineBump.eq_stationaryBumpProfile {P : NeuralFieldParams}
    {θ a : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricLineBump P θ a U)
    (m : SubtypePop) (x : ℝ) : U m x = stationaryBumpProfile P a m x := by
  rw [isStationaryLineSolution_iff.mp hU.isStationary m x, stationaryBumpProfile_def]
  refine Finset.sum_congr rfl fun n _ ↦ congrArg _ ?_
  rw [funext (hU.heavisideRate_eq_indicator n), lineConv_indicator_Icc _ (hU.halfwidth_nonneg n) x]

/-- Self-consistency threshold equation for any symmetric line bump:
`θ_m = stationaryBumpProfile P a m (a_m)`. -/
theorem IsSymmetricLineBump.threshold_eq_stationaryBumpProfile {P : NeuralFieldParams}
    {θ a : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricLineBump P θ a U)
    (m : SubtypePop) : θ m = stationaryBumpProfile P a m (a m) := by
  rw [← hU.eq_at_right m, hU.eq_stationaryBumpProfile m (a m)]

/-- Converse construction of a symmetric line bump from `stationaryBumpProfile P a`. -/
theorem isSymmetricLineBump_stationaryBumpProfile {P : NeuralFieldParams} {θ a : SubtypePop → ℝ}
    (ha : ∀ n, 0 < a n) (hθ : ∀ n, θ n = stationaryBumpProfile P a n (a n))
    (hgt : ∀ n x, x ∈ Ioo (-a n) (a n) → θ n < stationaryBumpProfile P a n x)
    (hlt : ∀ n x, a n < |x| → stationaryBumpProfile P a n x < θ n) :
    IsSymmetricLineBump P θ a (stationaryBumpProfile P a) where
  halfwidth_pos := ha
  isStationary := isStationaryLineSolution_iff.mpr fun m x ↦ by
    rw [stationaryBumpProfile_def]
    refine Finset.sum_congr rfl fun n _ ↦ congrArg _ ?_
    have hind : (fun y ↦ heavisideRate (θ n) (stationaryBumpProfile P a n y)) =
        (Icc (-a n) (a n)).indicator 1 := by
      ext y
      by_cases hy : y ∈ Icc (-a n) (a n)
      · rw [indicator_of_mem hy, Pi.one_apply, heavisideRate_of_le]
        rcases eq_or_lt_of_le hy.1 with rfl | hy1
        · rw [stationaryBumpProfile_neg, ← hθ n]
        · rcases eq_or_lt_of_le hy.2 with rfl | hy2
          · exact (hθ n).le
          · exact (hgt n y ⟨hy1, hy2⟩).le
      · have habs : a n < |y| := by rwa [mem_Icc, ← abs_le, not_le] at hy
        rw [indicator_of_notMem hy, heavisideRate_of_lt (hlt n y habs)]
    rw [hind, lineConv_indicator_Icc _ (ha n).le x]
  even n x := stationaryBumpProfile_neg P a n x
  gt_on_active := hgt
  eq_at_right n := (hθ n).symm
  lt_outside := hlt

/-- Exact two-way characterization of `IsSymmetricLineBump` for `stationaryBumpProfile P a`. -/
theorem isSymmetricLineBump_stationaryBumpProfile_iff {P : NeuralFieldParams}
    {θ a : SubtypePop → ℝ} :
    IsSymmetricLineBump P θ a (stationaryBumpProfile P a) ↔
      (∀ n, 0 < a n) ∧ (∀ n, θ n = stationaryBumpProfile P a n (a n)) ∧
        (∀ n x, x ∈ Ioo (-a n) (a n) → θ n < stationaryBumpProfile P a n x) ∧
        (∀ n x, a n < |x| → stationaryBumpProfile P a n x < θ n) :=
  ⟨fun h ↦ ⟨h.halfwidth_pos, h.threshold_eq_stationaryBumpProfile, h.gt_on_active, h.lt_outside⟩,
    fun ⟨ha, hθ, hgt, hlt⟩ ↦ isSymmetricLineBump_stationaryBumpProfile ha hθ hgt hlt⟩

/-- Single-contiguous-active-region symmetric stationary bump solution on the `360`-degree
orientation ring `[-180, 180]`, pinned at `x = 0` with half-widths `a_n ∈ (0, 180)`. -/
structure IsSymmetricRingBump (P : NeuralFieldParams) (θ a : SubtypePop → ℝ)
    (U : SubtypePop → ℝ → ℝ) : Prop where
  /-- Each population has a strictly positive active half-width `0 < a_n`. -/
  halfwidth_pos : ∀ n, 0 < a n
  /-- Each active half-width is strictly smaller than the half-period `180`. -/
  halfwidth_lt_180 : ∀ n, a n < 180
  /-- Each population profile is `360`-periodic on the orientation ring. -/
  periodic : ∀ n, Function.Periodic (U n) 360
  /-- `U` solves the stationary Heaviside neural field equations on the ring. -/
  isStationary : IsStationaryRingSolution P θ U
  /-- Each population profile is symmetric about `x = 0`. -/
  even : ∀ n x, U n (-x) = U n x
  /-- Each population is strictly superthreshold throughout `(-a_n, a_n)`. -/
  gt_on_active : ∀ n x, x ∈ Ioo (-a n) (a n) → θ n < U n x
  /-- Each population crosses its firing threshold at the right interface `x = a_n`. -/
  eq_at_right : ∀ n, U n (a n) = θ n
  /-- On `[-180, 180]`, each population is strictly subthreshold outside `[-a_n, a_n]`. -/
  lt_outside : ∀ n x, x ∈ Icc (-180 : ℝ) 180 → a n < |x| → U n x < θ n

/-- Active half-widths of a symmetric ring bump are nonnegative. -/
theorem IsSymmetricRingBump.halfwidth_nonneg {P : NeuralFieldParams} {θ a : SubtypePop → ℝ}
    {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricRingBump P θ a U) (n : SubtypePop) : 0 ≤ a n :=
  (hU.halfwidth_pos n).le

/-- By even symmetry, a symmetric ring bump also matches its firing threshold at `x = -a_n`. -/
theorem IsSymmetricRingBump.eq_at_left {P : NeuralFieldParams} {θ a : SubtypePop → ℝ}
    {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricRingBump P θ a U) (n : SubtypePop) :
    U n (-a n) = θ n := by
  rw [hU.even n (a n), hU.eq_at_right n]

/-- On the closed active interval `[-a_n, a_n]`, `θ_n ≤ U_n(x)` for a symmetric ring bump. -/
theorem IsSymmetricRingBump.ge_on_Icc {P : NeuralFieldParams} {θ a : SubtypePop → ℝ}
    {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricRingBump P θ a U) (n : SubtypePop) {x : ℝ}
    (hx : x ∈ Icc (-a n) (a n)) : θ n ≤ U n x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · exact (hU.eq_at_left n).ge
  · rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact (hU.eq_at_right n).ge
    · exact (hU.gt_on_active n x ⟨hgt, hlt⟩).le

private theorem ringConv_eq_intervalIntegral_of_indicator_on_Icc (w g : ℝ → ℝ) {c : ℝ}
    (hc_nonneg : 0 ≤ c) (hc_lt : c < 180)
    (hg : ∀ y ∈ Icc (-180 : ℝ) 180, g y = (Icc (-c) c).indicator 1 y) (x : ℝ) :
    ringConv w g x = ∫ y in (-c)..c, w (x - y) := by
  rw [ringConv_def]
  have hcongr : ∀ y ∈ uIcc (-180 : ℝ) 180,
      w (x - y) * g y = (Icc (-c) c).indicator (fun z ↦ w (x - z)) y := by
    intro y hy; rw [uIcc_of_le (by norm_num : (-180 : ℝ) ≤ 180)] at hy; rw [hg y hy]
    by_cases hyc : y ∈ Icc (-c) c <;> simp [hyc]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_of_le (by norm_num : (-180 : ℝ) ≤ 180),
    integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
  have hsub : Icc (-c) c ⊆ Ioc (-180 : ℝ) 180 := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [inter_eq_left.mpr hsub, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]

/-- Every single-active-region symmetric ring bump `U` coincides identically with
`stationaryRingProfile P a`. -/
theorem IsSymmetricRingBump.eq_stationaryRingProfile {P : NeuralFieldParams}
    {θ a : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricRingBump P θ a U)
    (m : SubtypePop) (x : ℝ) : U m x = stationaryRingProfile P a m x := by
  rw [isStationaryRingSolution_iff.mp hU.isStationary m x, stationaryRingProfile_def]
  refine Finset.sum_congr rfl fun n _ ↦ congrArg _ ?_
  refine ringConv_eq_intervalIntegral_of_indicator_on_Icc _ _
    (hU.halfwidth_nonneg n) (hU.halfwidth_lt_180 n) (fun y hy ↦ ?_) x
  by_cases hyc : y ∈ Icc (-a n) (a n)
  · rw [indicator_of_mem hyc, Pi.one_apply, heavisideRate_of_le (hU.ge_on_Icc n hyc)]
  · have habs : a n < |y| := by rwa [mem_Icc, ← abs_le, not_le] at hyc
    rw [indicator_of_notMem hyc, heavisideRate_of_lt (hU.lt_outside n y hy habs)]

/-- Self-consistency threshold equation for any symmetric ring bump:
`θ_m = stationaryRingProfile P a m (a_m)`. -/
theorem IsSymmetricRingBump.threshold_eq_stationaryRingProfile {P : NeuralFieldParams}
    {θ a : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricRingBump P θ a U)
    (m : SubtypePop) : θ m = stationaryRingProfile P a m (a m) := by
  rw [← hU.eq_at_right m, hU.eq_stationaryRingProfile m (a m)]

/-- Converse construction of a symmetric ring bump from `stationaryRingProfile P a`. -/
theorem isSymmetricRingBump_stationaryRingProfile {P : NeuralFieldParams} {θ a : SubtypePop → ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_lt : ∀ n, a n < 180)
    (hθ : ∀ n, θ n = stationaryRingProfile P a n (a n))
    (hgt : ∀ n x, x ∈ Ioo (-a n) (a n) → θ n < stationaryRingProfile P a n x)
    (hlt : ∀ n x, x ∈ Icc (-180 : ℝ) 180 → a n < |x| → stationaryRingProfile P a n x < θ n) :
    IsSymmetricRingBump P θ a (stationaryRingProfile P a) where
  halfwidth_pos := ha_pos
  halfwidth_lt_180 := ha_lt
  periodic n := periodic_stationaryRingProfile P a n
  isStationary := isStationaryRingSolution_iff.mpr fun m x ↦ by
    rw [stationaryRingProfile_def]
    refine Finset.sum_congr rfl fun n _ ↦ congrArg _ ?_
    refine (ringConv_eq_intervalIntegral_of_indicator_on_Icc _ _ (ha_pos n).le (ha_lt n)
      (fun y hy ↦ ?_) x).symm
    by_cases hyc : y ∈ Icc (-a n) (a n)
    · rw [indicator_of_mem hyc, Pi.one_apply, heavisideRate_of_le]
      rcases eq_or_lt_of_le hyc.1 with rfl | hy1
      · rw [stationaryRingProfile_neg, ← hθ n]
      · rcases eq_or_lt_of_le hyc.2 with rfl | hy2
        · exact (hθ n).le
        · exact (hgt n y ⟨hy1, hy2⟩).le
    · have habs : a n < |y| := by rwa [mem_Icc, ← abs_le, not_le] at hyc
      rw [indicator_of_notMem hyc, heavisideRate_of_lt (hlt n y hy habs)]
  even n x := stationaryRingProfile_neg P a n x
  gt_on_active := hgt
  eq_at_right n := (hθ n).symm
  lt_outside := hlt

/-- Exact two-way characterization of `IsSymmetricRingBump` for `stationaryRingProfile P a`. -/
theorem isSymmetricRingBump_stationaryRingProfile_iff {P : NeuralFieldParams}
    {θ a : SubtypePop → ℝ} :
    IsSymmetricRingBump P θ a (stationaryRingProfile P a) ↔
      (∀ n, 0 < a n) ∧ (∀ n, a n < 180) ∧
        (∀ n, θ n = stationaryRingProfile P a n (a n)) ∧
        (∀ n x, x ∈ Ioo (-a n) (a n) → θ n < stationaryRingProfile P a n x) ∧
        (∀ n x, x ∈ Icc (-180 : ℝ) 180 → a n < |x| → stationaryRingProfile P a n x < θ n) :=
  ⟨fun h ↦ ⟨h.halfwidth_pos, h.halfwidth_lt_180, h.threshold_eq_stationaryRingProfile,
    h.gt_on_active, h.lt_outside⟩,
    fun ⟨ha_pos, ha_lt, hθ, hgt, hlt⟩ ↦
      isSymmetricRingBump_stationaryRingProfile ha_pos ha_lt hθ hgt hlt⟩

/-! ### Explicit exponential convolution over an active interval -/

/-- Closed-form piecewise evaluation of `\int_{-c}^{c} A \exp(-|x - y| / \sigma) \, dy`. -/
def expActiveConv (A σ c x : ℝ) : ℝ :=
  if c < x then 2 * A * σ * Real.exp (-x / σ) * Real.sinh (c / σ)
  else if x < -c then 2 * A * σ * Real.exp (x / σ) * Real.sinh (c / σ)
  else 2 * A * σ * (1 - Real.exp (-c / σ) * Real.cosh (x / σ))

/-- Unfolds `expActiveConv`. -/
theorem expActiveConv_def (A σ c x : ℝ) :
    expActiveConv A σ c x =
      if c < x then 2 * A * σ * Real.exp (-x / σ) * Real.sinh (c / σ)
      else if x < -c then 2 * A * σ * Real.exp (x / σ) * Real.sinh (c / σ)
      else 2 * A * σ * (1 - Real.exp (-c / σ) * Real.cosh (x / σ)) := by rfl

/-- Right-exterior branch (`c < x`) of `expActiveConv`. -/
@[simp, grind =]
theorem expActiveConv_of_gt {A σ c x : ℝ} (h : c < x) :
    expActiveConv A σ c x = 2 * A * σ * Real.exp (-x / σ) * Real.sinh (c / σ) :=
  ite_eq_left h

private theorem exp_neg_mul_sinh_eq_one_sub_exp_neg_mul_cosh (z : ℝ) :
    Real.exp (-z) * Real.sinh z = 1 - Real.exp (-z) * Real.cosh z := by
  have hexp : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Real.sinh_eq, Real.cosh_eq]
  linear_combination hexp

/-- Right-exterior formula of `expActiveConv` including the right interface `c ≤ x` when `0 ≤ c`. -/
theorem expActiveConv_of_ge {A σ c x : ℝ} (hc : 0 ≤ c) (h : c ≤ x) :
    expActiveConv A σ c x = 2 * A * σ * Real.exp (-x / σ) * Real.sinh (c / σ) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · rw [expActiveConv_def, ite_eq_right (lt_irrefl c), ite_eq_right (not_lt.mpr (by linarith)),
      neg_div, mul_assoc (2 * A * σ), exp_neg_mul_sinh_eq_one_sub_exp_neg_mul_cosh (c / σ)]
  · exact expActiveConv_of_gt hlt

/-- Left-exterior branch (`x < -c`, `0 ≤ c`) of `expActiveConv`. -/
@[simp, grind =]
theorem expActiveConv_of_lt_neg {A σ c x : ℝ} (hc : 0 ≤ c) (h : x < -c) :
    expActiveConv A σ c x = 2 * A * σ * Real.exp (x / σ) * Real.sinh (c / σ) := by
  rw [expActiveConv_def, ite_eq_right (not_lt.mpr (by linarith)), ite_eq_left h]

/-- Left-exterior formula of `expActiveConv` including the left interface `x ≤ -c` when `0 ≤ c`. -/
theorem expActiveConv_of_le_neg {A σ c x : ℝ} (hc : 0 ≤ c) (h : x ≤ -c) :
    expActiveConv A σ c x = 2 * A * σ * Real.exp (x / σ) * Real.sinh (c / σ) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · rw [expActiveConv_def, ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (lt_irrefl (-c)),
      neg_div, Real.cosh_neg, mul_assoc (2 * A * σ),
      exp_neg_mul_sinh_eq_one_sub_exp_neg_mul_cosh (c / σ)]
  · exact expActiveConv_of_lt_neg hc hlt

/-- Interior branch (`|x| ≤ c`) of `expActiveConv`, valid including both endpoints `x = ±c`. -/
theorem expActiveConv_of_abs_le {A σ c x : ℝ} (h : |x| ≤ c) :
    expActiveConv A σ c x = 2 * A * σ * (1 - Real.exp (-c / σ) * Real.cosh (x / σ)) := by
  rcases abs_le.mp h with ⟨hlo, hhi⟩
  rw [expActiveConv_def, ite_eq_right (not_lt.mpr hhi), ite_eq_right (not_lt.mpr hlo)]

/-- Strict interior branch (`|x| < c`) of `expActiveConv`. -/
@[simp, grind =]
theorem expActiveConv_of_abs_lt {A σ c x : ℝ} (h : |x| < c) :
    expActiveConv A σ c x = 2 * A * σ * (1 - Real.exp (-c / σ) * Real.cosh (x / σ)) :=
  expActiveConv_of_abs_le h.le

/-- For `0 ≤ c`, `expActiveConv A σ c` is an even function of `x`. -/
theorem expActiveConv_neg {A σ c x : ℝ} (hc : 0 ≤ c) :
    expActiveConv A σ c (-x) = expActiveConv A σ c x := by
  rcases lt_trichotomy c x with hgt | rfl | hlt
  · rw [expActiveConv_of_gt hgt, expActiveConv_of_lt_neg hc (by linarith)]
  · rw [expActiveConv_of_le_neg hc le_rfl, expActiveConv_of_ge hc le_rfl]
  · rcases lt_or_ge x (-c) with hneg | hge
    · rw [expActiveConv_of_lt_neg hc hneg, expActiveConv_of_gt (by linarith), neg_neg]
    · have habs : |x| ≤ c := abs_le.mpr ⟨hge, hlt.le⟩
      have habs_neg : |-x| ≤ c := by rwa [abs_neg]
      rw [expActiveConv_of_abs_le habs_neg, expActiveConv_of_abs_le habs, neg_div σ x,
        Real.cosh_neg]

private theorem intervalIntegral_exp_neg_div {σ : ℝ} (hσ : σ ≠ 0) (a b : ℝ) :
    (∫ u in a..b, Real.exp (-u / σ)) = σ * (Real.exp (-a / σ) - Real.exp (-b / σ)) := by
  have hd : ∀ u ∈ uIcc a b, HasDerivAt (fun z ↦ -σ * Real.exp (-z / σ)) (Real.exp (-u / σ)) u := by
    intro u _
    have hlin : HasDerivAt (fun z : ℝ ↦ -z / σ) (-1 / σ) u := by
      simpa [neg_div] using ((hasDerivAt_id u).neg).div_const σ
    exact (hlin.exp.const_mul (-σ)).congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u / σ)).intervalIntegrable a b)]
  ring

private theorem intervalIntegral_exp_div {σ : ℝ} (hσ : σ ≠ 0) (a b : ℝ) :
    (∫ u in a..b, Real.exp (u / σ)) = σ * (Real.exp (b / σ) - Real.exp (a / σ)) := by
  have hd : ∀ u ∈ uIcc a b, HasDerivAt (fun z ↦ σ * Real.exp (z / σ)) (Real.exp (u / σ)) u := by
    intro u _
    have hlin : HasDerivAt (fun z : ℝ ↦ z / σ) (1 / σ) u := (hasDerivAt_id u).div_const σ
    exact (hlin.exp.const_mul σ).congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (u / σ)).intervalIntegrable a b)]
  ring

/-- Closed-form evaluation of the exponential synaptic kernel integral over an active interval
`[-c, c]` for `0 < P.scale m n` and `0 ≤ c`. -/
theorem intervalIntegral_expWeightKernel_eq_expActiveConv {P : NeuralFieldParams}
    {m n : SubtypePop} (hσ : 0 < P.scale m n) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    (∫ y in (-c)..c, expWeightKernel P m n (x - y)) =
      expActiveConv (P.amp m n) (P.scale m n) c x := by
  set A := P.amp m n; set σ := P.scale m n
  have hσ_ne : σ ≠ 0 := hσ.ne'
  rw [intervalIntegral.integral_comp_sub_left (expWeightKernel P m n) x, sub_neg_eq_add]
  simp_rw [expWeightKernel_def, show P.amp m n = A from rfl, show P.scale m n = σ from rfl,
    intervalIntegral.integral_const_mul]
  rcases lt_or_ge c x with hgt | hle
  · rw [expActiveConv_of_gt hgt]
    have hcongr : ∀ u ∈ uIcc (x - c) (x + c), Real.exp (-|u| / σ) = Real.exp (-u / σ) := by
      intro u hu; rw [uIcc_of_le (by linarith)] at hu; rw [abs_of_nonneg (by linarith [hu.1])]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral_exp_neg_div hσ_ne, Real.sinh_eq,
      show -(x - c) / σ = -x / σ + c / σ by ring, show -(x + c) / σ = -x / σ + -(c / σ) by ring,
      Real.exp_add, Real.exp_add]
    ring
  · rcases lt_or_ge x (-c) with hlt | hge
    · rw [expActiveConv_of_lt_neg hc hlt]
      have hcongr : ∀ u ∈ uIcc (x - c) (x + c), Real.exp (-|u| / σ) = Real.exp (u / σ) := by
        intro u hu; rw [uIcc_of_le (by linarith)] at hu
        rw [abs_of_nonpos (by linarith [hu.2]), neg_neg]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral_exp_div hσ_ne, Real.sinh_eq,
        show (x + c) / σ = x / σ + c / σ by ring, show (x - c) / σ = x / σ + -(c / σ) by ring,
        Real.exp_add, Real.exp_add]
      ring
    · rw [expActiveConv_of_abs_le (abs_le.mpr ⟨hge, hle⟩)]
      have hcont : Continuous fun u : ℝ ↦ Real.exp (-|u| / σ) := by fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (x - c) 0) (hcont.intervalIntegrable 0 (x + c))]
      have hleft : ∀ u ∈ uIcc (x - c) 0, Real.exp (-|u| / σ) = Real.exp (u / σ) := by
        intro u hu; rw [uIcc_of_le (by linarith)] at hu; rw [abs_of_nonpos hu.2, neg_neg]
      have hright : ∀ u ∈ uIcc 0 (x + c), Real.exp (-|u| / σ) = Real.exp (-u / σ) := by
        intro u hu; rw [uIcc_of_le (by linarith)] at hu; rw [abs_of_nonneg hu.1]
      rw [intervalIntegral.integral_congr hleft, intervalIntegral.integral_congr hright,
        intervalIntegral_exp_div hσ_ne, intervalIntegral_exp_neg_div hσ_ne]
      simp only [zero_div, neg_zero, Real.exp_zero]
      rw [Real.cosh_eq, show (x - c) / σ = -c / σ + x / σ by ring,
        show -(x + c) / σ = -c / σ + -(x / σ) by ring, Real.exp_add, Real.exp_add]
      ring

/-- Explicit right-exterior (`c ≤ x`) active-interval integral of `expWeightKernel`. -/
theorem intervalIntegral_expWeightKernel_of_ge {P : NeuralFieldParams} {m n : SubtypePop}
    (hσ : 0 < P.scale m n) {c x : ℝ} (hc : 0 ≤ c) (hx : c ≤ x) :
    (∫ y in (-c)..c, expWeightKernel P m n (x - y)) =
      2 * P.amp m n * P.scale m n * Real.exp (-x / P.scale m n) * Real.sinh (c / P.scale m n) := by
  rw [intervalIntegral_expWeightKernel_eq_expActiveConv hσ hc x, expActiveConv_of_ge hc hx]

/-- Explicit strict right-exterior (`c < x`) active-interval integral of `expWeightKernel`. -/
theorem intervalIntegral_expWeightKernel_of_gt {P : NeuralFieldParams} {m n : SubtypePop}
    (hσ : 0 < P.scale m n) {c x : ℝ} (hc : 0 ≤ c) (hx : c < x) :
    (∫ y in (-c)..c, expWeightKernel P m n (x - y)) =
      2 * P.amp m n * P.scale m n * Real.exp (-x / P.scale m n) * Real.sinh (c / P.scale m n) :=
  intervalIntegral_expWeightKernel_of_ge hσ hc hx.le

/-- Explicit closed-interior (`|x| ≤ c`) active-interval integral of `expWeightKernel`. -/
theorem intervalIntegral_expWeightKernel_of_abs_le {P : NeuralFieldParams} {m n : SubtypePop}
    (hσ : 0 < P.scale m n) {c x : ℝ} (hx : |x| ≤ c) :
    (∫ y in (-c)..c, expWeightKernel P m n (x - y)) =
      2 * P.amp m n * P.scale m n *
        (1 - Real.exp (-c / P.scale m n) * Real.cosh (x / P.scale m n)) := by
  rw [intervalIntegral_expWeightKernel_eq_expActiveConv hσ ((abs_nonneg x).trans hx) x,
    expActiveConv_of_abs_le hx]

/-- Explicit strict-interior (`|x| < c`) active-interval integral of `expWeightKernel`. -/
theorem intervalIntegral_expWeightKernel_of_abs_lt {P : NeuralFieldParams} {m n : SubtypePop}
    (hσ : 0 < P.scale m n) {c x : ℝ} (hx : |x| < c) :
    (∫ y in (-c)..c, expWeightKernel P m n (x - y)) =
      2 * P.amp m n * P.scale m n *
        (1 - Real.exp (-c / P.scale m n) * Real.cosh (x / P.scale m n)) :=
  intervalIntegral_expWeightKernel_of_abs_le hσ hx.le

/-- Explicit left-exterior (`x ≤ -c`) active-interval integral of `expWeightKernel`. -/
theorem intervalIntegral_expWeightKernel_of_le_neg {P : NeuralFieldParams} {m n : SubtypePop}
    (hσ : 0 < P.scale m n) {c x : ℝ} (hc : 0 ≤ c) (hx : x ≤ -c) :
    (∫ y in (-c)..c, expWeightKernel P m n (x - y)) =
      2 * P.amp m n * P.scale m n * Real.exp (x / P.scale m n) * Real.sinh (c / P.scale m n) := by
  rw [intervalIntegral_expWeightKernel_eq_expActiveConv hσ hc x, expActiveConv_of_le_neg hc hx]

/-- Explicit strict left-exterior (`x < -c`) active-interval integral of `expWeightKernel`. -/
theorem intervalIntegral_expWeightKernel_of_lt_neg {P : NeuralFieldParams} {m n : SubtypePop}
    (hσ : 0 < P.scale m n) {c x : ℝ} (hc : 0 ≤ c) (hx : x < -c) :
    (∫ y in (-c)..c, expWeightKernel P m n (x - y)) =
      2 * P.amp m n * P.scale m n * Real.exp (x / P.scale m n) * Real.sinh (c / P.scale m n) :=
  intervalIntegral_expWeightKernel_of_le_neg hσ hc hx.le

/-- Ring active-interval bridge: for `0 < P.scale m n`, `0 ≤ c`, and `|x| + c ≤ 180`, the ring
weight integral over `[-c, c]` evaluates to `expActiveConv`. -/
theorem intervalIntegral_ringWeightKernel_eq_expActiveConv {P : NeuralFieldParams}
    {m n : SubtypePop} (hσ : 0 < P.scale m n) {c x : ℝ} (hc : 0 ≤ c) (hx : |x| + c ≤ 180) :
    (∫ y in (-c)..c, ringWeightKernel P m n (x - y)) =
      expActiveConv (P.amp m n) (P.scale m n) c x := by
  rw [intervalIntegral_ringWeightKernel_eq_expWeightKernel hc hx m n,
    intervalIntegral_expWeightKernel_eq_expActiveConv hσ hc x]

/-! ### Piecewise stationary threshold equations across half-width orderings -/

/-- Exterior interface hyperbolic factor
`\mathcal{S}_{mn} = \exp(-a_m / \sigma_{mn}) \sinh(a_n / \sigma_{mn})`. -/
def interfaceSinhTerm (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop) : ℝ :=
  Real.exp (-a m / P.scale m n) * Real.sinh (a n / P.scale m n)

/-- Unfolds `interfaceSinhTerm`. -/
theorem interfaceSinhTerm_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop) :
    interfaceSinhTerm P a m n =
      Real.exp (-a m / P.scale m n) * Real.sinh (a n / P.scale m n) := by rfl

/-- Interior interface hyperbolic factor
`\mathcal{C}_{mn} = 1 - \exp(-a_n / \sigma_{mn}) \cosh(a_m / \sigma_{mn})`. -/
def interfaceCoshTerm (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop) : ℝ :=
  1 - Real.exp (-a n / P.scale m n) * Real.cosh (a m / P.scale m n)

/-- Unfolds `interfaceCoshTerm`. -/
theorem interfaceCoshTerm_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop) :
    interfaceCoshTerm P a m n =
      1 - Real.exp (-a n / P.scale m n) * Real.cosh (a m / P.scale m n) := by rfl

/-- At equal half-widths `a_m = a_n`, `interfaceSinhTerm` and `interfaceCoshTerm` agree. -/
theorem interfaceSinhTerm_eq_interfaceCoshTerm_of_eq {P : NeuralFieldParams}
    {a : SubtypePop → ℝ} {m n : SubtypePop} (h : a m = a n) :
    interfaceSinhTerm P a m n = interfaceCoshTerm P a m n := by
  rw [interfaceSinhTerm_def, interfaceCoshTerm_def, h, neg_div,
    exp_neg_mul_sinh_eq_one_sub_exp_neg_mul_cosh (a n / P.scale m n)]

/-- On the diagonal `m = n`, `interfaceSinhTerm P a m m = interfaceCoshTerm P a m m`. -/
@[simp, grind =]
theorem interfaceSinhTerm_self_eq_interfaceCoshTerm (P : NeuralFieldParams)
    (a : SubtypePop → ℝ) (m : SubtypePop) :
    interfaceSinhTerm P a m m = interfaceCoshTerm P a m m :=
  interfaceSinhTerm_eq_interfaceCoshTerm_of_eq rfl

/-- Exhaustiveness of the four relative ordering regimes of `x` against `(y, z)`. -/
theorem halfwidth_ordering_exhaustive (x y z : ℝ) :
    max y z ≤ x ∨ (z ≤ x ∧ x < y) ∨ (y ≤ x ∧ x < z) ∨ x < min y z := by
  rcases le_or_gt y x with hy | hy <;> rcases le_or_gt z x with hz | hz
  · exact Or.inl (max_le hy hz)
  · exact Or.inr (Or.inr (Or.inl ⟨hy, hz⟩))
  · exact Or.inr (Or.inl ⟨hz, hy⟩)
  · exact Or.inr (Or.inr (Or.inr (lt_min hy hz)))

/-- Pairwise disjointness of the four relative ordering regimes of `x` against `(y, z)`. -/
theorem halfwidth_ordering_disjoint (x y z : ℝ) :
    ¬(max y z ≤ x ∧ (z ≤ x ∧ x < y)) ∧ ¬(max y z ≤ x ∧ (y ≤ x ∧ x < z)) ∧
      ¬(max y z ≤ x ∧ x < min y z) ∧ ¬((z ≤ x ∧ x < y) ∧ (y ≤ x ∧ x < z)) ∧
      ¬((z ≤ x ∧ x < y) ∧ x < min y z) ∧ ¬((y ≤ x ∧ x < z) ∧ x < min y z) :=
  ⟨fun ⟨h1, _, h2⟩ ↦ by linarith [le_max_left y z],
    fun ⟨h1, _, h2⟩ ↦ by linarith [le_max_right y z],
    fun ⟨h1, h2⟩ ↦ by linarith [le_max_left y z, min_le_left y z],
    fun ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ by linarith,
    fun ⟨⟨h1, _⟩, h2⟩ ↦ by linarith [min_le_right y z],
    fun ⟨⟨h1, _⟩, h2⟩ ↦ by linarith [min_le_left y z]⟩

/-- Four-branch piecewise firing threshold `\theta_e` of the excitatory population. -/
def piecewiseThresholdExc (P : NeuralFieldParams) (a : SubtypePop → ℝ) : ℝ :=
  2 * P.amp .exc .exc * P.scale .exc .exc * interfaceSinhTerm P a .exc .exc -
    if max (a .pv) (a .sst) ≤ a .exc then
      2 * P.amp .exc .pv * P.scale .exc .pv * interfaceSinhTerm P a .exc .pv +
        2 * P.amp .exc .sst * P.scale .exc .sst * interfaceSinhTerm P a .exc .sst
    else if a .sst ≤ a .exc ∧ a .exc < a .pv then
      2 * P.amp .exc .pv * P.scale .exc .pv * interfaceCoshTerm P a .exc .pv +
        2 * P.amp .exc .sst * P.scale .exc .sst * interfaceSinhTerm P a .exc .sst
    else if a .pv ≤ a .exc ∧ a .exc < a .sst then
      2 * P.amp .exc .pv * P.scale .exc .pv * interfaceSinhTerm P a .exc .pv +
        2 * P.amp .exc .sst * P.scale .exc .sst * interfaceCoshTerm P a .exc .sst
    else
      2 * P.amp .exc .pv * P.scale .exc .pv * interfaceCoshTerm P a .exc .pv +
        2 * P.amp .exc .sst * P.scale .exc .sst * interfaceCoshTerm P a .exc .sst

/-- Unfolds `piecewiseThresholdExc`. -/
theorem piecewiseThresholdExc_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    piecewiseThresholdExc P a =
      2 * P.amp .exc .exc * P.scale .exc .exc * interfaceSinhTerm P a .exc .exc -
        if max (a .pv) (a .sst) ≤ a .exc then
          2 * P.amp .exc .pv * P.scale .exc .pv * interfaceSinhTerm P a .exc .pv +
            2 * P.amp .exc .sst * P.scale .exc .sst * interfaceSinhTerm P a .exc .sst
        else if a .sst ≤ a .exc ∧ a .exc < a .pv then
          2 * P.amp .exc .pv * P.scale .exc .pv * interfaceCoshTerm P a .exc .pv +
            2 * P.amp .exc .sst * P.scale .exc .sst * interfaceSinhTerm P a .exc .sst
        else if a .pv ≤ a .exc ∧ a .exc < a .sst then
          2 * P.amp .exc .pv * P.scale .exc .pv * interfaceSinhTerm P a .exc .pv +
            2 * P.amp .exc .sst * P.scale .exc .sst * interfaceCoshTerm P a .exc .sst
        else
          2 * P.amp .exc .pv * P.scale .exc .pv * interfaceCoshTerm P a .exc .pv +
            2 * P.amp .exc .sst * P.scale .exc .sst * interfaceCoshTerm P a .exc .sst := by rfl

/-- First branch of `piecewiseThresholdExc` (`max a_p a_s ≤ a_e`). -/
theorem piecewiseThresholdExc_of_ge_max {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (h : max (a .pv) (a .sst) ≤ a .exc) :
    piecewiseThresholdExc P a =
      2 * P.amp .exc .exc * P.scale .exc .exc * interfaceSinhTerm P a .exc .exc -
        (2 * P.amp .exc .pv * P.scale .exc .pv * interfaceSinhTerm P a .exc .pv +
          2 * P.amp .exc .sst * P.scale .exc .sst * interfaceSinhTerm P a .exc .sst) := by
  rw [piecewiseThresholdExc_def, ite_eq_left h]

/-- Second branch of `piecewiseThresholdExc` (`a_s ≤ a_e < a_p`). -/
theorem piecewiseThresholdExc_of_sst_le_lt_pv {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (h : a .sst ≤ a .exc ∧ a .exc < a .pv) :
    piecewiseThresholdExc P a =
      2 * P.amp .exc .exc * P.scale .exc .exc * interfaceSinhTerm P a .exc .exc -
        (2 * P.amp .exc .pv * P.scale .exc .pv * interfaceCoshTerm P a .exc .pv +
          2 * P.amp .exc .sst * P.scale .exc .sst * interfaceSinhTerm P a .exc .sst) := by
  rw [piecewiseThresholdExc_def, ite_eq_right fun hmax ↦ by
    linarith [le_max_left (a .pv) (a .sst), h.2], ite_eq_left h]

/-- Third branch of `piecewiseThresholdExc` (`a_p ≤ a_e < a_s`). -/
theorem piecewiseThresholdExc_of_pv_le_lt_sst {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (h : a .pv ≤ a .exc ∧ a .exc < a .sst) :
    piecewiseThresholdExc P a =
      2 * P.amp .exc .exc * P.scale .exc .exc * interfaceSinhTerm P a .exc .exc -
        (2 * P.amp .exc .pv * P.scale .exc .pv * interfaceSinhTerm P a .exc .pv +
          2 * P.amp .exc .sst * P.scale .exc .sst * interfaceCoshTerm P a .exc .sst) := by
  rw [piecewiseThresholdExc_def,
    ite_eq_right fun hmax ↦ by linarith [le_max_right (a .pv) (a .sst), h.2],
    ite_eq_right fun ⟨hs, _⟩ ↦ by linarith [h.2], ite_eq_left h]

/-- Fourth branch of `piecewiseThresholdExc` (`a_e < min a_p a_s`). -/
theorem piecewiseThresholdExc_of_lt_min {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (h : a .exc < min (a .pv) (a .sst)) :
    piecewiseThresholdExc P a =
      2 * P.amp .exc .exc * P.scale .exc .exc * interfaceSinhTerm P a .exc .exc -
        (2 * P.amp .exc .pv * P.scale .exc .pv * interfaceCoshTerm P a .exc .pv +
          2 * P.amp .exc .sst * P.scale .exc .sst * interfaceCoshTerm P a .exc .sst) := by
  have hpv : a .exc < a .pv := lt_of_lt_of_le h (min_le_left _ _)
  have hsst : a .exc < a .sst := lt_of_lt_of_le h (min_le_right _ _)
  rw [piecewiseThresholdExc_def,
    ite_eq_right fun hmax ↦ by linarith [le_max_left (a .pv) (a .sst)],
    ite_eq_right fun ⟨hs, _⟩ ↦ by linarith, ite_eq_right fun ⟨hp, _⟩ ↦ by linarith]

/-- Four-branch piecewise firing threshold `\theta_p` of the PV interneuron population. -/
def piecewiseThresholdPv (P : NeuralFieldParams) (a : SubtypePop → ℝ) : ℝ :=
  -2 * P.amp .pv .pv * P.scale .pv .pv * interfaceSinhTerm P a .pv .pv +
    if max (a .exc) (a .sst) ≤ a .pv then
      2 * P.amp .pv .exc * P.scale .pv .exc * interfaceSinhTerm P a .pv .exc -
        2 * P.amp .pv .sst * P.scale .pv .sst * interfaceSinhTerm P a .pv .sst
    else if a .sst ≤ a .pv ∧ a .pv < a .exc then
      2 * P.amp .pv .exc * P.scale .pv .exc * interfaceCoshTerm P a .pv .exc -
        2 * P.amp .pv .sst * P.scale .pv .sst * interfaceSinhTerm P a .pv .sst
    else if a .exc ≤ a .pv ∧ a .pv < a .sst then
      2 * P.amp .pv .exc * P.scale .pv .exc * interfaceSinhTerm P a .pv .exc -
        2 * P.amp .pv .sst * P.scale .pv .sst * interfaceCoshTerm P a .pv .sst
    else
      2 * P.amp .pv .exc * P.scale .pv .exc * interfaceCoshTerm P a .pv .exc -
        2 * P.amp .pv .sst * P.scale .pv .sst * interfaceCoshTerm P a .pv .sst

/-- Unfolds `piecewiseThresholdPv`. -/
theorem piecewiseThresholdPv_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    piecewiseThresholdPv P a =
      -2 * P.amp .pv .pv * P.scale .pv .pv * interfaceSinhTerm P a .pv .pv +
        if max (a .exc) (a .sst) ≤ a .pv then
          2 * P.amp .pv .exc * P.scale .pv .exc * interfaceSinhTerm P a .pv .exc -
            2 * P.amp .pv .sst * P.scale .pv .sst * interfaceSinhTerm P a .pv .sst
        else if a .sst ≤ a .pv ∧ a .pv < a .exc then
          2 * P.amp .pv .exc * P.scale .pv .exc * interfaceCoshTerm P a .pv .exc -
            2 * P.amp .pv .sst * P.scale .pv .sst * interfaceSinhTerm P a .pv .sst
        else if a .exc ≤ a .pv ∧ a .pv < a .sst then
          2 * P.amp .pv .exc * P.scale .pv .exc * interfaceSinhTerm P a .pv .exc -
            2 * P.amp .pv .sst * P.scale .pv .sst * interfaceCoshTerm P a .pv .sst
        else
          2 * P.amp .pv .exc * P.scale .pv .exc * interfaceCoshTerm P a .pv .exc -
            2 * P.amp .pv .sst * P.scale .pv .sst * interfaceCoshTerm P a .pv .sst := by rfl

/-- First branch of `piecewiseThresholdPv` (`max a_e a_s ≤ a_p`). -/
theorem piecewiseThresholdPv_of_ge_max {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (h : max (a .exc) (a .sst) ≤ a .pv) :
    piecewiseThresholdPv P a =
      -2 * P.amp .pv .pv * P.scale .pv .pv * interfaceSinhTerm P a .pv .pv +
        (2 * P.amp .pv .exc * P.scale .pv .exc * interfaceSinhTerm P a .pv .exc -
          2 * P.amp .pv .sst * P.scale .pv .sst * interfaceSinhTerm P a .pv .sst) := by
  rw [piecewiseThresholdPv_def, ite_eq_left h]

/-- Second branch of `piecewiseThresholdPv` (`a_s ≤ a_p < a_e`). -/
theorem piecewiseThresholdPv_of_sst_le_lt_exc {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (h : a .sst ≤ a .pv ∧ a .pv < a .exc) :
    piecewiseThresholdPv P a =
      -2 * P.amp .pv .pv * P.scale .pv .pv * interfaceSinhTerm P a .pv .pv +
        (2 * P.amp .pv .exc * P.scale .pv .exc * interfaceCoshTerm P a .pv .exc -
          2 * P.amp .pv .sst * P.scale .pv .sst * interfaceSinhTerm P a .pv .sst) := by
  rw [piecewiseThresholdPv_def, ite_eq_right fun hmax ↦ by
    linarith [le_max_left (a .exc) (a .sst), h.2], ite_eq_left h]

/-- Third branch of `piecewiseThresholdPv` (`a_e ≤ a_p < a_s`). -/
theorem piecewiseThresholdPv_of_exc_le_lt_sst {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (h : a .exc ≤ a .pv ∧ a .pv < a .sst) :
    piecewiseThresholdPv P a =
      -2 * P.amp .pv .pv * P.scale .pv .pv * interfaceSinhTerm P a .pv .pv +
        (2 * P.amp .pv .exc * P.scale .pv .exc * interfaceSinhTerm P a .pv .exc -
          2 * P.amp .pv .sst * P.scale .pv .sst * interfaceCoshTerm P a .pv .sst) := by
  rw [piecewiseThresholdPv_def,
    ite_eq_right fun hmax ↦ by linarith [le_max_right (a .exc) (a .sst), h.2],
    ite_eq_right fun ⟨hs, _⟩ ↦ by linarith [h.2], ite_eq_left h]

/-- Fourth branch of `piecewiseThresholdPv` (`a_p < min a_e a_s`). -/
theorem piecewiseThresholdPv_of_lt_min {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (h : a .pv < min (a .exc) (a .sst)) :
    piecewiseThresholdPv P a =
      -2 * P.amp .pv .pv * P.scale .pv .pv * interfaceSinhTerm P a .pv .pv +
        (2 * P.amp .pv .exc * P.scale .pv .exc * interfaceCoshTerm P a .pv .exc -
          2 * P.amp .pv .sst * P.scale .pv .sst * interfaceCoshTerm P a .pv .sst) := by
  have hexc : a .pv < a .exc := lt_of_lt_of_le h (min_le_left _ _)
  have hsst : a .pv < a .sst := lt_of_lt_of_le h (min_le_right _ _)
  rw [piecewiseThresholdPv_def,
    ite_eq_right fun hmax ↦ by linarith [le_max_left (a .exc) (a .sst)],
    ite_eq_right fun ⟨hs, _⟩ ↦ by linarith, ite_eq_right fun ⟨he, _⟩ ↦ by linarith]

/-- Four-branch piecewise firing threshold `\theta_s` of the SST interneuron population. -/
def piecewiseThresholdSst (P : NeuralFieldParams) (a : SubtypePop → ℝ) : ℝ :=
  -2 * P.amp .sst .sst * P.scale .sst .sst * interfaceSinhTerm P a .sst .sst +
    if max (a .exc) (a .pv) ≤ a .sst then
      2 * P.amp .sst .exc * P.scale .sst .exc * interfaceSinhTerm P a .sst .exc -
        2 * P.amp .sst .pv * P.scale .sst .pv * interfaceSinhTerm P a .sst .pv
    else if a .pv ≤ a .sst ∧ a .sst < a .exc then
      2 * P.amp .sst .exc * P.scale .sst .exc * interfaceCoshTerm P a .sst .exc -
        2 * P.amp .sst .pv * P.scale .sst .pv * interfaceSinhTerm P a .sst .pv
    else if a .exc ≤ a .sst ∧ a .sst < a .pv then
      2 * P.amp .sst .exc * P.scale .sst .exc * interfaceSinhTerm P a .sst .exc -
        2 * P.amp .sst .pv * P.scale .sst .pv * interfaceCoshTerm P a .sst .pv
    else
      2 * P.amp .sst .exc * P.scale .sst .exc * interfaceCoshTerm P a .sst .exc -
        2 * P.amp .sst .pv * P.scale .sst .pv * interfaceCoshTerm P a .sst .pv

/-- Unfolds `piecewiseThresholdSst`. -/
theorem piecewiseThresholdSst_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    piecewiseThresholdSst P a =
      -2 * P.amp .sst .sst * P.scale .sst .sst * interfaceSinhTerm P a .sst .sst +
        if max (a .exc) (a .pv) ≤ a .sst then
          2 * P.amp .sst .exc * P.scale .sst .exc * interfaceSinhTerm P a .sst .exc -
            2 * P.amp .sst .pv * P.scale .sst .pv * interfaceSinhTerm P a .sst .pv
        else if a .pv ≤ a .sst ∧ a .sst < a .exc then
          2 * P.amp .sst .exc * P.scale .sst .exc * interfaceCoshTerm P a .sst .exc -
            2 * P.amp .sst .pv * P.scale .sst .pv * interfaceSinhTerm P a .sst .pv
        else if a .exc ≤ a .sst ∧ a .sst < a .pv then
          2 * P.amp .sst .exc * P.scale .sst .exc * interfaceSinhTerm P a .sst .exc -
            2 * P.amp .sst .pv * P.scale .sst .pv * interfaceCoshTerm P a .sst .pv
        else
          2 * P.amp .sst .exc * P.scale .sst .exc * interfaceCoshTerm P a .sst .exc -
            2 * P.amp .sst .pv * P.scale .sst .pv * interfaceCoshTerm P a .sst .pv := by rfl

/-- First branch of `piecewiseThresholdSst` (`max a_e a_p ≤ a_s`). -/
theorem piecewiseThresholdSst_of_ge_max {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (h : max (a .exc) (a .pv) ≤ a .sst) :
    piecewiseThresholdSst P a =
      -2 * P.amp .sst .sst * P.scale .sst .sst * interfaceSinhTerm P a .sst .sst +
        (2 * P.amp .sst .exc * P.scale .sst .exc * interfaceSinhTerm P a .sst .exc -
          2 * P.amp .sst .pv * P.scale .sst .pv * interfaceSinhTerm P a .sst .pv) := by
  rw [piecewiseThresholdSst_def, ite_eq_left h]

/-- Second branch of `piecewiseThresholdSst` (`a_p ≤ a_s < a_e`). -/
theorem piecewiseThresholdSst_of_pv_le_lt_exc {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (h : a .pv ≤ a .sst ∧ a .sst < a .exc) :
    piecewiseThresholdSst P a =
      -2 * P.amp .sst .sst * P.scale .sst .sst * interfaceSinhTerm P a .sst .sst +
        (2 * P.amp .sst .exc * P.scale .sst .exc * interfaceCoshTerm P a .sst .exc -
          2 * P.amp .sst .pv * P.scale .sst .pv * interfaceSinhTerm P a .sst .pv) := by
  rw [piecewiseThresholdSst_def, ite_eq_right fun hmax ↦ by
    linarith [le_max_left (a .exc) (a .pv), h.2], ite_eq_left h]

/-- Third branch of `piecewiseThresholdSst` (`a_e ≤ a_s < a_p`). -/
theorem piecewiseThresholdSst_of_exc_le_lt_pv {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (h : a .exc ≤ a .sst ∧ a .sst < a .pv) :
    piecewiseThresholdSst P a =
      -2 * P.amp .sst .sst * P.scale .sst .sst * interfaceSinhTerm P a .sst .sst +
        (2 * P.amp .sst .exc * P.scale .sst .exc * interfaceSinhTerm P a .sst .exc -
          2 * P.amp .sst .pv * P.scale .sst .pv * interfaceCoshTerm P a .sst .pv) := by
  rw [piecewiseThresholdSst_def,
    ite_eq_right fun hmax ↦ by linarith [le_max_right (a .exc) (a .pv), h.2],
    ite_eq_right fun ⟨hp, _⟩ ↦ by linarith [h.2], ite_eq_left h]

/-- Fourth branch of `piecewiseThresholdSst` (`a_s < min a_e a_p`). -/
theorem piecewiseThresholdSst_of_lt_min {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (h : a .sst < min (a .exc) (a .pv)) :
    piecewiseThresholdSst P a =
      -2 * P.amp .sst .sst * P.scale .sst .sst * interfaceSinhTerm P a .sst .sst +
        (2 * P.amp .sst .exc * P.scale .sst .exc * interfaceCoshTerm P a .sst .exc -
          2 * P.amp .sst .pv * P.scale .sst .pv * interfaceCoshTerm P a .sst .pv) := by
  have hexc : a .sst < a .exc := lt_of_lt_of_le h (min_le_left _ _)
  have hpv : a .sst < a .pv := lt_of_lt_of_le h (min_le_right _ _)
  rw [piecewiseThresholdSst_def,
    ite_eq_right fun hmax ↦ by linarith [le_max_left (a .exc) (a .pv)],
    ite_eq_right fun ⟨hp, _⟩ ↦ by linarith, ite_eq_right fun ⟨he, _⟩ ↦ by linarith]

/-- Unified population-indexed piecewise firing threshold map `m ↦ \theta_m(a_e, a_p, a_s)`. -/
def piecewiseThreshold (P : NeuralFieldParams) (a : SubtypePop → ℝ) : SubtypePop → ℝ
  | .exc => piecewiseThresholdExc P a
  | .pv => piecewiseThresholdPv P a
  | .sst => piecewiseThresholdSst P a

/-- Unfolds `piecewiseThreshold` by cases on `SubtypePop`. -/
theorem piecewiseThreshold_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m : SubtypePop) :
    piecewiseThreshold P a m = match m with
      | .exc => piecewiseThresholdExc P a
      | .pv => piecewiseThresholdPv P a
      | .sst => piecewiseThresholdSst P a := by rfl

/-- Excitatory component of `piecewiseThreshold`. -/
@[simp, grind =]
theorem piecewiseThreshold_exc (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    piecewiseThreshold P a .exc = piecewiseThresholdExc P a := by rfl

/-- PV component of `piecewiseThreshold`. -/
@[simp, grind =]
theorem piecewiseThreshold_pv (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    piecewiseThreshold P a .pv = piecewiseThresholdPv P a := by rfl

/-- SST component of `piecewiseThreshold`. -/
@[simp, grind =]
theorem piecewiseThreshold_sst (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    piecewiseThreshold P a .sst = piecewiseThresholdSst P a := by rfl

private theorem expActiveConv_at_halfwidth {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (ha : ∀ n, 0 ≤ a n) (m n : SubtypePop) :
    expActiveConv (P.amp m n) (P.scale m n) (a n) (a m) =
      2 * P.amp m n * P.scale m n *
        (if a n ≤ a m then interfaceSinhTerm P a m n else interfaceCoshTerm P a m n) := by
  by_cases h : a n ≤ a m
  · rw [expActiveConv_of_ge (ha n) h, ite_eq_left h, interfaceSinhTerm_def, mul_assoc]
  · have habs : |a m| < a n := by rwa [abs_of_nonneg (ha m), ← not_le]
    rw [expActiveConv_of_abs_lt habs, ite_eq_right h, interfaceCoshTerm_def]

/-- Master interface threshold identity: for positive spatial decay scales `0 < P.scale m n` and
nonnegative half-widths `0 ≤ a_n`, evaluating `stationaryBumpProfile P a m` at `a_m` yields
`piecewiseThreshold P a m` across all relative ordering regimes of `(a_e, a_p, a_s)`. -/
theorem stationaryBumpProfile_at_halfwidth_eq_piecewiseThreshold {P : NeuralFieldParams}
    (hσ : ∀ m n, 0 < P.scale m n) {a : SubtypePop → ℝ} (ha : ∀ n, 0 ≤ a n) (m : SubtypePop) :
    stationaryBumpProfile P a m (a m) = piecewiseThreshold P a m := by
  rw [stationaryBumpProfile_eq_three_terms]
  simp_rw [intervalIntegral_expWeightKernel_eq_expActiveConv (hσ _ _) (ha _) (a m),
    expActiveConv_at_halfwidth ha]
  cases m
  · rw [piecewiseThreshold_exc]; simp only [le_refl, ↓reduceIte]
    rcases halfwidth_ordering_exhaustive (a .exc) (a .pv) (a .sst) with
      h1 | ⟨hs, hp⟩ | ⟨hp, hs⟩ | h4
    · rw [piecewiseThresholdExc_of_ge_max h1, ite_eq_left ((le_max_left _ _).trans h1),
        ite_eq_left ((le_max_right _ _).trans h1)]; ring
    · rw [piecewiseThresholdExc_of_sst_le_lt_pv ⟨hs, hp⟩, ite_eq_right (not_le.mpr hp),
        ite_eq_left hs]; ring
    · rw [piecewiseThresholdExc_of_pv_le_lt_sst ⟨hp, hs⟩, ite_eq_left hp,
        ite_eq_right (not_le.mpr hs)]; ring
    · rw [piecewiseThresholdExc_of_lt_min h4,
        ite_eq_right (not_le.mpr (lt_of_lt_of_le h4 (min_le_left _ _))),
        ite_eq_right (not_le.mpr (lt_of_lt_of_le h4 (min_le_right _ _)))]; ring
  · rw [piecewiseThreshold_pv]
    simp only [le_refl, ↓reduceIte, interfaceSinhTerm_self_eq_interfaceCoshTerm]
    rcases halfwidth_ordering_exhaustive (a .pv) (a .exc) (a .sst) with
      h1 | ⟨hs, he⟩ | ⟨he, hs⟩ | h4
    · rw [piecewiseThresholdPv_of_ge_max h1, interfaceSinhTerm_self_eq_interfaceCoshTerm,
        ite_eq_left ((le_max_left _ _).trans h1),
        ite_eq_left ((le_max_right _ _).trans h1)]; ring
    · rw [piecewiseThresholdPv_of_sst_le_lt_exc ⟨hs, he⟩,
        interfaceSinhTerm_self_eq_interfaceCoshTerm, ite_eq_right (not_le.mpr he),
        ite_eq_left hs]; ring
    · rw [piecewiseThresholdPv_of_exc_le_lt_sst ⟨he, hs⟩,
        interfaceSinhTerm_self_eq_interfaceCoshTerm, ite_eq_left he,
        ite_eq_right (not_le.mpr hs)]; ring
    · rw [piecewiseThresholdPv_of_lt_min h4, interfaceSinhTerm_self_eq_interfaceCoshTerm,
        ite_eq_right (not_le.mpr (lt_of_lt_of_le h4 (min_le_left _ _))),
        ite_eq_right (not_le.mpr (lt_of_lt_of_le h4 (min_le_right _ _)))]; ring
  · rw [piecewiseThreshold_sst]
    simp only [le_refl, ↓reduceIte, interfaceSinhTerm_self_eq_interfaceCoshTerm]
    rcases halfwidth_ordering_exhaustive (a .sst) (a .exc) (a .pv) with
      h1 | ⟨hp, he⟩ | ⟨he, hp⟩ | h4
    · rw [piecewiseThresholdSst_of_ge_max h1, interfaceSinhTerm_self_eq_interfaceCoshTerm,
        ite_eq_left ((le_max_left _ _).trans h1),
        ite_eq_left ((le_max_right _ _).trans h1)]; ring
    · rw [piecewiseThresholdSst_of_pv_le_lt_exc ⟨hp, he⟩,
        interfaceSinhTerm_self_eq_interfaceCoshTerm, ite_eq_right (not_le.mpr he),
        ite_eq_left hp]; ring
    · rw [piecewiseThresholdSst_of_exc_le_lt_pv ⟨he, hp⟩,
        interfaceSinhTerm_self_eq_interfaceCoshTerm, ite_eq_left he,
        ite_eq_right (not_le.mpr hp)]; ring
    · rw [piecewiseThresholdSst_of_lt_min h4, interfaceSinhTerm_self_eq_interfaceCoshTerm,
        ite_eq_right (not_le.mpr (lt_of_lt_of_le h4 (min_le_left _ _))),
        ite_eq_right (not_le.mpr (lt_of_lt_of_le h4 (min_le_right _ _)))]; ring

/-- Admissible-parameter specialization of
`stationaryBumpProfile_at_halfwidth_eq_piecewiseThreshold`. -/
theorem IsAdmissibleParams.stationaryBumpProfile_at_halfwidth_eq_piecewiseThreshold
    {P : NeuralFieldParams} (hP : IsAdmissibleParams P) {a : SubtypePop → ℝ}
    (ha : ∀ n, 0 ≤ a n) (m : SubtypePop) :
    stationaryBumpProfile P a m (a m) = piecewiseThreshold P a m :=
  Papers.arxiv_2609_13074.stationaryBumpProfile_at_halfwidth_eq_piecewiseThreshold
    hP.scale_pos ha m

/-- For any symmetric line bump with positive spatial scales, `θ = piecewiseThreshold P a`. -/
theorem IsSymmetricLineBump.threshold_eq_piecewiseThreshold {P : NeuralFieldParams}
    {θ a : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricLineBump P θ a U)
    (hσ : ∀ m n, 0 < P.scale m n) (m : SubtypePop) : θ m = piecewiseThreshold P a m := by
  rw [hU.threshold_eq_stationaryBumpProfile m,
    stationaryBumpProfile_at_halfwidth_eq_piecewiseThreshold hσ hU.halfwidth_nonneg m]

/-- In the baseline motif (`A_{sp} = A_{ss} = 0`), `piecewiseThresholdSst` reduces to its purely
excitatory-to-SST feedback term. -/
theorem IsBaselineMotif.piecewiseThresholdSst_eq {P : NeuralFieldParams} (hP : IsBaselineMotif P)
    (a : SubtypePop → ℝ) :
    piecewiseThresholdSst P a = 2 * P.amp .sst .exc * P.scale .sst .exc *
      (if a .exc ≤ a .sst then interfaceSinhTerm P a .sst .exc
        else interfaceCoshTerm P a .sst .exc) := by
  rcases halfwidth_ordering_exhaustive (a .sst) (a .exc) (a .pv) with
    h1 | ⟨hp, he⟩ | ⟨he, hp⟩ | h4
  · rw [piecewiseThresholdSst_of_ge_max h1, hP.amp_sst_pv, hP.amp_sst_sst,
      ite_eq_left ((le_max_left _ _).trans h1)]; ring
  · rw [piecewiseThresholdSst_of_pv_le_lt_exc ⟨hp, he⟩, hP.amp_sst_pv, hP.amp_sst_sst,
      ite_eq_right (not_le.mpr he)]; ring
  · rw [piecewiseThresholdSst_of_exc_le_lt_pv ⟨he, hp⟩, hP.amp_sst_pv, hP.amp_sst_sst,
      ite_eq_left he]; ring
  · rw [piecewiseThresholdSst_of_lt_min h4, hP.amp_sst_pv, hP.amp_sst_sst,
      ite_eq_right (not_le.mpr (lt_of_lt_of_le h4 (min_le_left _ _)))]; ring

/-! ### Continuous differentiability and exact derivatives of stationary bump profiles -/

private theorem hasDerivAt_intervalIntegral_sub_of_continuous {w : ℝ → ℝ}
    (hw : Continuous w) (c x : ℝ) :
    HasDerivAt (fun z ↦ ∫ y in (-c)..c, w (z - y)) (w (x + c) - w (x - c)) x := by
  let F : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, w u
  have hF_eq : (fun z ↦ ∫ y in (-c)..c, w (z - y)) = fun z ↦ F (z + c) - F (z - c) := by
    ext z; dsimp [F]
    rw [intervalIntegral.integral_comp_sub_left w z, sub_neg_eq_add,
      intervalIntegral.integral_interval_sub_left (hw.intervalIntegrable 0 (z + c))
        (hw.intervalIntegrable 0 (z - c))]
  rw [hF_eq]
  have hd_add : HasDerivAt (fun z ↦ F (z + c)) (w (x + c)) x :=
    ((hw.integral_hasStrictDerivAt 0 (x + c)).hasDerivAt).comp_add_const x c
  have hd_sub : HasDerivAt (fun z ↦ F (z - c)) (w (x - c)) x :=
    ((hw.integral_hasStrictDerivAt 0 (x - c)).hasDerivAt).comp_sub_const x c
  exact hd_add.sub hd_sub

/-- Exact spatial derivative of `stationaryBumpProfile P a m` at every `x : ℝ`, including across
all active-region interfaces `x = ±a_n`. -/
theorem hasDerivAt_stationaryBumpProfile (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) (x : ℝ) :
    HasDerivAt (stationaryBumpProfile P a m)
      (∑ n : SubtypePop, popSign n *
        (expWeightKernel P m n (x + a n) - expWeightKernel P m n (x - a n))) x := by
  rw [funext (stationaryBumpProfile_def P a m)]
  exact HasDerivAt.fun_sum fun n _ ↦
    (hasDerivAt_intervalIntegral_sub_of_continuous
      (continuous_expWeightKernel P m n) (a n) x).const_mul (popSign n)

/-- Closed-form `deriv` of `stationaryBumpProfile P a m` at every `x : ℝ`. -/
@[simp, grind =]
theorem deriv_stationaryBumpProfile (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) (x : ℝ) :
    deriv (stationaryBumpProfile P a m) x =
      ∑ n : SubtypePop, popSign n *
        (expWeightKernel P m n (x + a n) - expWeightKernel P m n (x - a n)) :=
  (hasDerivAt_stationaryBumpProfile P a m x).deriv

/-- `stationaryBumpProfile P a m` is differentiable everywhere on `ℝ`. -/
theorem differentiable_stationaryBumpProfile (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) : Differentiable ℝ (stationaryBumpProfile P a m) :=
  fun x ↦ (hasDerivAt_stationaryBumpProfile P a m x).differentiableAt

/-- `stationaryBumpProfile P a m` is continuously differentiable (`C^1`) on all of `ℝ`. -/
theorem contDiff_one_stationaryBumpProfile (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) : ContDiff ℝ 1 (stationaryBumpProfile P a m) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_stationaryBumpProfile P a m, ?_⟩
  have hderiv : deriv (stationaryBumpProfile P a m) = fun x ↦
      popSign .exc * (expWeightKernel P m .exc (x + a .exc) -
        expWeightKernel P m .exc (x - a .exc)) +
      popSign .pv * (expWeightKernel P m .pv (x + a .pv) -
        expWeightKernel P m .pv (x - a .pv)) +
      popSign .sst * (expWeightKernel P m .sst (x + a .sst) -
        expWeightKernel P m .sst (x - a .sst)) := by
    ext x; rw [deriv_stationaryBumpProfile, sum_subtypePop]
  rw [hderiv]
  have hterm (n : SubtypePop) : Continuous fun x : ℝ ↦
      popSign n * (expWeightKernel P m n (x + a n) - expWeightKernel P m n (x - a n)) :=
    continuous_const.mul (((continuous_expWeightKernel P m n).comp
      (continuous_id.add continuous_const)).sub
      ((continuous_expWeightKernel P m n).comp (continuous_id.sub continuous_const)))
  exact ((hterm .exc).add (hterm .pv)).add (hterm .sst)

/-- Exact spatial derivative of `stationaryRingProfile P a m` at every `x : ℝ`. -/
theorem hasDerivAt_stationaryRingProfile (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) (x : ℝ) :
    HasDerivAt (stationaryRingProfile P a m)
      (∑ n : SubtypePop, popSign n *
        (ringWeightKernel P m n (x + a n) - ringWeightKernel P m n (x - a n))) x := by
  rw [funext (stationaryRingProfile_def P a m)]
  exact HasDerivAt.fun_sum fun n _ ↦
    (hasDerivAt_intervalIntegral_sub_of_continuous
      (continuous_ringWeightKernel P m n) (a n) x).const_mul (popSign n)

/-- Closed-form `deriv` of `stationaryRingProfile P a m` at every `x : ℝ`. -/
@[simp, grind =]
theorem deriv_stationaryRingProfile (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) (x : ℝ) :
    deriv (stationaryRingProfile P a m) x =
      ∑ n : SubtypePop, popSign n *
        (ringWeightKernel P m n (x + a n) - ringWeightKernel P m n (x - a n)) :=
  (hasDerivAt_stationaryRingProfile P a m x).deriv

/-- `stationaryRingProfile P a m` is differentiable everywhere on `ℝ`. -/
theorem differentiable_stationaryRingProfile (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) : Differentiable ℝ (stationaryRingProfile P a m) :=
  fun x ↦ (hasDerivAt_stationaryRingProfile P a m x).differentiableAt

/-- `stationaryRingProfile P a m` is continuously differentiable (`C^1`) on all of `ℝ`. -/
theorem contDiff_one_stationaryRingProfile (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) : ContDiff ℝ 1 (stationaryRingProfile P a m) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_stationaryRingProfile P a m, ?_⟩
  have hderiv : deriv (stationaryRingProfile P a m) = fun x ↦
      popSign .exc * (ringWeightKernel P m .exc (x + a .exc) -
        ringWeightKernel P m .exc (x - a .exc)) +
      popSign .pv * (ringWeightKernel P m .pv (x + a .pv) -
        ringWeightKernel P m .pv (x - a .pv)) +
      popSign .sst * (ringWeightKernel P m .sst (x + a .sst) -
        ringWeightKernel P m .sst (x - a .sst)) := by
    ext x; rw [deriv_stationaryRingProfile, sum_subtypePop]
  rw [hderiv]
  have hterm (n : SubtypePop) : Continuous fun x : ℝ ↦
      popSign n * (ringWeightKernel P m n (x + a n) - ringWeightKernel P m n (x - a n)) :=
    continuous_const.mul (((continuous_ringWeightKernel P m n).comp
      (continuous_id.add continuous_const)).sub
      ((continuous_ringWeightKernel P m n).comp (continuous_id.sub continuous_const)))
  exact ((hterm .exc).add (hterm .pv)).add (hterm .sst)

/-- Oddness of the spatial derivative of `stationaryBumpProfile`: `U_m'(-x) = -U_m'(x)`. -/
theorem deriv_stationaryBumpProfile_neg (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) (x : ℝ) :
    deriv (stationaryBumpProfile P a m) (-x) = -deriv (stationaryBumpProfile P a m) x := by
  rw [deriv_stationaryBumpProfile, deriv_stationaryBumpProfile, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show -x + a n = -(x - a n) by ring, show -x - a n = -(x + a n) by ring,
    expWeightKernel_neg, expWeightKernel_neg]; ring

/-- At the symmetry center `x = 0`, the derivative of `stationaryBumpProfile` vanishes. -/
theorem deriv_stationaryBumpProfile_zero (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) : deriv (stationaryBumpProfile P a m) 0 = 0 := by
  have h := deriv_stationaryBumpProfile_neg P a m 0
  rw [neg_zero] at h; linarith

/-- Interface derivative formula at `x = a_m` in terms of `w_{mn}(a_m - a_n)` and
`w_{mn}(a_m + a_n)`. -/
theorem deriv_stationaryBumpProfile_at_halfwidth (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) :
    deriv (stationaryBumpProfile P a m) (a m) =
      -∑ n : SubtypePop, popSign n *
        (expWeightKernel P m n (a m - a n) - expWeightKernel P m n (a m + a n)) := by
  rw [deriv_stationaryBumpProfile, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Along any symmetric line bump, the spatial derivative at `x = a_m` is nonpositive. -/
theorem IsSymmetricLineBump.deriv_at_halfwidth_nonpos {P : NeuralFieldParams}
    {θ a : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricLineBump P θ a U)
    (m : SubtypePop) : deriv (U m) (a m) ≤ 0 := by
  have hd : HasDerivAt (U m) (deriv (U m) (a m)) (a m) := by
    rw [funext (hU.eq_stationaryBumpProfile m)]
    exact (hasDerivAt_stationaryBumpProfile P a m (a m)).differentiableAt.hasDerivAt
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1 ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith [hU.halfwidth_pos m] : -a m < a m)] with y hy
  rw [slope_def_field, hU.eq_at_right m]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hU.gt_on_active m y hy).le)
    (sub_nonpos.mpr hy.2.le)

/-- Whenever a symmetric line bump crosses `x = a_m` transversely (`U_m'(a_m) ≠ 0`),
`U_m'(a_m) < 0`. -/
theorem IsSymmetricLineBump.deriv_at_halfwidth_lt_zero_of_ne_zero {P : NeuralFieldParams}
    {θ a : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricLineBump P θ a U)
    {m : SubtypePop} (hne : deriv (U m) (a m) ≠ 0) : deriv (U m) (a m) < 0 :=
  lt_of_le_of_ne (hU.deriv_at_halfwidth_nonpos m) hne

/-- For any symmetric line bump, `|U_m'(a_m)| = -U_m'(a_m)`. -/
theorem IsSymmetricLineBump.abs_deriv_at_halfwidth {P : NeuralFieldParams}
    {θ a : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricLineBump P θ a U)
    (m : SubtypePop) : |deriv (U m) (a m)| = -deriv (U m) (a m) :=
  abs_of_nonpos (hU.deriv_at_halfwidth_nonpos m)

/-- Explicit expression for `|U_m'(a_m)|` on any symmetric line bump in terms of `W_{mn}^±`. -/
theorem IsSymmetricLineBump.abs_deriv_at_halfwidth_eq_sum {P : NeuralFieldParams}
    {θ a : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricLineBump P θ a U)
    (m : SubtypePop) :
    |deriv (U m) (a m)| =
      ∑ n : SubtypePop, popSign n *
        (expWeightKernel P m n (a m - a n) - expWeightKernel P m n (a m + a n)) := by
  rw [hU.abs_deriv_at_halfwidth m, funext (hU.eq_stationaryBumpProfile m),
    deriv_stationaryBumpProfile_at_halfwidth, neg_neg]

/-- Along any symmetric ring bump, the spatial derivative at `x = a_m` is nonpositive. -/
theorem IsSymmetricRingBump.deriv_at_halfwidth_nonpos {P : NeuralFieldParams}
    {θ a : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricRingBump P θ a U)
    (m : SubtypePop) : deriv (U m) (a m) ≤ 0 := by
  have hd : HasDerivAt (U m) (deriv (U m) (a m)) (a m) := by
    rw [funext (hU.eq_stationaryRingProfile m)]
    exact (hasDerivAt_stationaryRingProfile P a m (a m)).differentiableAt.hasDerivAt
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1 ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith [hU.halfwidth_pos m] : -a m < a m)] with y hy
  rw [slope_def_field, hU.eq_at_right m]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hU.gt_on_active m y hy).le)
    (sub_nonpos.mpr hy.2.le)

/-- For any symmetric ring bump, `|U_m'(a_m)| = -U_m'(a_m)`. -/
theorem IsSymmetricRingBump.abs_deriv_at_halfwidth {P : NeuralFieldParams}
    {θ a : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricRingBump P θ a U)
    (m : SubtypePop) : |deriv (U m) (a m)| = -deriv (U m) (a m) :=
  abs_of_nonpos (hU.deriv_at_halfwidth_nonpos m)

/-! ### Benchmark half-widths and firing thresholds -/

/-- Reference active-region half-widths `(a_e, a_p, a_s) = (7 / 4, 5 / 4, 3 / 2)` for the
three-population bump attractor. -/
def benchmarkHalfwidths : SubtypePop → ℝ
  | .exc => 7 / 4
  | .pv => 5 / 4
  | .sst => 3 / 2

/-- Unfolds `benchmarkHalfwidths` by cases on `SubtypePop`. -/
theorem benchmarkHalfwidths_def (n : SubtypePop) :
    benchmarkHalfwidths n =
      match n with | .exc => 7 / 4 | .pv => 5 / 4 | .sst => 3 / 2 := by rfl

/-- Reference excitatory half-width `a_e = 7 / 4`. -/
@[simp, grind =]
theorem benchmarkHalfwidths_exc : benchmarkHalfwidths .exc = 7 / 4 := by rfl

/-- Reference PV half-width `a_p = 5 / 4`. -/
@[simp, grind =]
theorem benchmarkHalfwidths_pv : benchmarkHalfwidths .pv = 5 / 4 := by rfl

/-- Reference SST half-width `a_s = 3 / 2`. -/
@[simp, grind =]
theorem benchmarkHalfwidths_sst : benchmarkHalfwidths .sst = 3 / 2 := by rfl

/-- All three reference half-widths in `benchmarkHalfwidths` are strictly positive. -/
theorem benchmarkHalfwidths_pos (n : SubtypePop) : 0 < benchmarkHalfwidths n := by
  cases n <;> norm_num

/-- All three reference half-widths in `benchmarkHalfwidths` are nonnegative. -/
theorem benchmarkHalfwidths_nonneg (n : SubtypePop) : 0 ≤ benchmarkHalfwidths n :=
  (benchmarkHalfwidths_pos n).le

/-- All three reference half-widths in `benchmarkHalfwidths` lie strictly below `180`. -/
theorem benchmarkHalfwidths_lt_180 (n : SubtypePop) : benchmarkHalfwidths n < 180 := by
  cases n <;> norm_num

/-- Relative ordering `a_p < a_s < a_e` of `benchmarkHalfwidths`. -/
theorem benchmarkHalfwidths_ordering :
    benchmarkHalfwidths .pv < benchmarkHalfwidths .sst ∧
      benchmarkHalfwidths .sst < benchmarkHalfwidths .exc := by
  norm_num

/-- Reference firing thresholds `\theta = (\theta_e, \theta_p, \theta_s)` associated with
`benchmarkHalfwidths` under the default parameter set `tableOneParams`. -/
def benchmarkThresholds : SubtypePop → ℝ :=
  piecewiseThreshold tableOneParams benchmarkHalfwidths

/-- Unfolds `benchmarkThresholds`. -/
theorem benchmarkThresholds_def :
    benchmarkThresholds = piecewiseThreshold tableOneParams benchmarkHalfwidths := by rfl

/-- Pointwise evaluation of `benchmarkThresholds`. -/
@[simp, grind =]
theorem benchmarkThresholds_apply (m : SubtypePop) :
    benchmarkThresholds m = piecewiseThreshold tableOneParams benchmarkHalfwidths m := by rfl

/-- Evaluating `stationaryBumpProfile tableOneParams benchmarkHalfwidths m` at
`benchmarkHalfwidths m` yields `benchmarkThresholds m`. -/
theorem stationaryBumpProfile_benchmarkHalfwidths_at_halfwidth (m : SubtypePop) :
    stationaryBumpProfile tableOneParams benchmarkHalfwidths m (benchmarkHalfwidths m) =
      benchmarkThresholds m :=
  isAdmissibleParams_tableOneParams.stationaryBumpProfile_at_halfwidth_eq_piecewiseThreshold
    benchmarkHalfwidths_nonneg m

end Papers.arxiv_2609_13074
