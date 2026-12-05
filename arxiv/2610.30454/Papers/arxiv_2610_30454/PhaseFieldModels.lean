module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suki Shergill and JF Williams,
   "Energy-rate equidistribution for adaptive SSAV--BDF2 integration of gradient flows",
   arXiv:2610.30454 (v1), https://arxiv.org/abs/2610.30454v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Phase-Field Gradient Flow Models on Periodic Domains

Continuous free-energy functionals, periodic differential-operator calculus, Gateaux variational
derivatives, smooth mass-preserving $H^{-1}$ gradient-flow dissipation laws, and benchmark initial
profiles for the four phase-field models studied in Suki Shergill and JF Williams, *Energy-rate
equidistribution for adaptive SSAV--BDF2 integration of gradient flows* (`arXiv:2610.30454v1`).

## Main declarations

* Potentials (`doubleWellPotential`, `pfcPotential`): smoothness, derivatives up to third order,
  uniform bounds on `[-R, R]`, nonnegativity, and SAV positivity bounds.
* Periodic calculus (`spatialMean`, `spatialInner`, `spatialNormSq`): periodic integration by parts
  for `iteratedDeriv 2` and `iteratedDeriv 4`, zero-mean conservation, and self-adjointness.
* Cahn--Hilliard (`cahnHilliardLinearEnergy`, `cahnHilliardNlEnergy`, `cahnHilliardEnergy`,
  `cahnHilliardChemPot`, `cahnHilliardSpotCollapseIC`): SAV positivity, Gateaux derivative, PDE
  energy dissipation and mass conservation, and spot-collapse 2D initial condition bounds.
* Ohta--Kawasaki (`IsPeriodicPoissonPotential`, `ohtaKawasakiEnergy`, `ohtaKawasakiChemPot`):
  zero-mean solvability condition, nonlocal Gateaux derivative, PDE dissipation, mass conservation.
* Phase--Field Crystal (`swiftHohenbergOp`, `pfcEnergy`, `pfcChemPot`): SAV nonlinear positivity,
  fourth-order Gateaux derivative, smooth PDE energy dissipation, and mass conservation.
* Functionalized Cahn--Hilliard (`fchLinearEnergy`, `fchNonlinearEnergy`, `fchEnergy`,
  `fchNonlinearVarDeriv`, `fchChemPot`, `fchMeanderingIC`): nonlinear and total Gateaux derivatives,
  PDE energy dissipation, mass conservation, meandering-strip IC, and `cos` mode witness.

## Source correspondence

* Section 2.1: `doubleWellPotential`, `contDiff_doubleWellPotential`, `deriv_doubleWellPotential`,
  `iteratedDeriv_two_doubleWellPotential`, `iteratedDeriv_three_doubleWellPotential`,
  `abs_iteratedDeriv_two_doubleWellPotential_le`, `doubleWellPotential_add_quarter_ge`.
* Section 1 & Section 2.1: `spatialMean`, `spatialInner`,
  `spatialNormSq`, `spatialMean_iteratedDeriv_two_eq_zero`, `spatialInner_iteratedDeriv_two`,
  `spatialInner_iteratedDeriv_four`.
* Section 5.3: `cahnHilliardEnergy`, `cahnHilliardChemPot`,
  `hasDerivAt_cahnHilliardEnergy`, `hasDerivAt_cahnHilliardEnergy_along_pde`,
  `hasDerivAt_spatialMean_cahnHilliard_pde`, `cahnHilliardSpotCollapseIC_mem_Ioo`.
* Section 5.4: `IsPeriodicPoissonPotential`, `ohtaKawasakiEnergy`, `ohtaKawasakiChemPot`,
  `hasDerivAt_ohtaKawasakiEnergy`, `hasDerivAt_ohtaKawasakiEnergy_along_pde`.
* Section 5.5: `pfcPotential`, `swiftHohenbergOp`, `pfcEnergy`, `pfcChemPot`,
  `hasDerivAt_pfcEnergy`, `hasDerivAt_pfcEnergy_along_pde`, `hasDerivAt_spatialMean_pfc_pde`.
* Section 5.6: `fchEnergy`, `fchNonlinearVarDeriv`, `fchChemPot`, `hasDerivAt_fchNonlinearEnergy`,
  `hasDerivAt_fchEnergy`, `hasDerivAt_fchEnergy_along_pde`, `fchMeanderingIC`,
  `cahnHilliardChemPot_cos_ne_zero`, `pfcChemPot_cos_ne_zero`, `fchChemPot_cos_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2610_30454

/-! ### 1. Double-Well and Shifted Quartic Potentials -/

/-- Classical symmetric quartic double-well potential `F(s) = (1 / 4) * (s ^ 2 - 1) ^ 2`
with minima at `s = ±1`. -/
noncomputable def doubleWellPotential (s : ℝ) : ℝ := (1 / 4) * (s ^ 2 - 1) ^ 2

theorem doubleWellPotential_def (s : ℝ) : doubleWellPotential s = (1 / 4) * (s ^ 2 - 1) ^ 2 := rfl

@[simp, grind =]
theorem doubleWellPotential_zero : doubleWellPotential 0 = 1 / 4 := by
  norm_num [doubleWellPotential]

@[simp, grind =]
theorem doubleWellPotential_one : doubleWellPotential 1 = 0 := by norm_num [doubleWellPotential]

/-- Global minimum of `doubleWellPotential` at `-1`. -/
@[grind =]
theorem doubleWellPotential_neg_one : doubleWellPotential (-1) = 0 := by
  norm_num [doubleWellPotential]

@[simp, grind =]
theorem doubleWellPotential_neg (s : ℝ) : doubleWellPotential (-s) = doubleWellPotential s := by
  simp [doubleWellPotential]

/-- `doubleWellPotential` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_doubleWellPotential : ContDiff ℝ ∞ doubleWellPotential := by
  unfold doubleWellPotential; fun_prop

/-- Pointwise `HasDerivAt` for `doubleWellPotential`: `F'(s) = s ^ 3 - s`. -/
theorem hasDerivAt_doubleWellPotential (s : ℝ) : HasDerivAt doubleWellPotential (s ^ 3 - s) s := by
  unfold doubleWellPotential
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * s) s := by
    convert (hasDerivAt_pow 2 s).sub_const 1 using 1; ring
  have h2 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) (2 * (s ^ 2 - 1) * (2 * s)) s := by
    convert HasDerivAt.fun_pow h1 2 using 1; ring
  convert h2.const_mul (1 / 4 : ℝ) using 1; ring

/-- First derivative of `doubleWellPotential`: `F'(s) = s ^ 3 - s`. -/
@[simp, grind =]
theorem deriv_doubleWellPotential (s : ℝ) : deriv doubleWellPotential s = s ^ 3 - s :=
  (hasDerivAt_doubleWellPotential s).deriv

/-- Second derivative of `doubleWellPotential`: `F''(s) = 3 * s ^ 2 - 1`. -/
@[simp, grind =]
theorem iteratedDeriv_two_doubleWellPotential (s : ℝ) :
    iteratedDeriv 2 doubleWellPotential s = 3 * s ^ 2 - 1 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext deriv_doubleWellPotential]
  exact (show HasDerivAt (fun x : ℝ ↦ x ^ 3 - x) (3 * s ^ 2 - 1) s by
    simpa using HasDerivAt.fun_sub (hasDerivAt_pow 3 s) (hasDerivAt_id' s)).deriv

/-- Third derivative of `doubleWellPotential`: `F'''(s) = 6 * s`. -/
@[simp, grind =]
theorem iteratedDeriv_three_doubleWellPotential (s : ℝ) :
    iteratedDeriv 3 doubleWellPotential s = 6 * s := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
    funext iteratedDeriv_two_doubleWellPotential]
  exact (show HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 - 1) (6 * s) s by
    convert ((hasDerivAt_pow 2 s).const_mul 3).sub_const 1 using 1; ring).deriv

/-- Uniform bound `|F''(s)| ≤ 3 * R ^ 2 + 1` for `s ∈ [-R, R]` (`0 ≤ R`). -/
theorem abs_iteratedDeriv_two_doubleWellPotential_le {R s : ℝ} (hR : 0 ≤ R)
    (hs : s ∈ Icc (-R) R) : |iteratedDeriv 2 doubleWellPotential s| ≤ 3 * R ^ 2 + 1 := by
  rw [iteratedDeriv_two_doubleWellPotential, abs_le]
  have hsq : s ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hR]; exact abs_le.mpr hs)
  constructor <;> nlinarith [sq_nonneg s]

/-- Uniform bound `|F'''(s)| ≤ 6 * R` for `s ∈ [-R, R]`. -/
theorem abs_iteratedDeriv_three_doubleWellPotential_le {R s : ℝ} (hs : s ∈ Icc (-R) R) :
    |iteratedDeriv 3 doubleWellPotential s| ≤ 6 * R := by
  rw [iteratedDeriv_three_doubleWellPotential, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr hs) (by norm_num)

/-- Nonnegativity `0 ≤ doubleWellPotential s` for all `s : ℝ`. -/
theorem doubleWellPotential_nonneg (s : ℝ) : 0 ≤ doubleWellPotential s := by
  unfold doubleWellPotential; positivity

/-- Global SAV lower bound `doubleWellPotential s + 1 / 4 ≥ 1 / 4` (`C = 1 / 4`). -/
theorem doubleWellPotential_add_quarter_ge (s : ℝ) : doubleWellPotential s + 1 / 4 ≥ 1 / 4 := by
  linarith [doubleWellPotential_nonneg s]

/-- Shifted quartic potential `F_β(s) = (1 / 4) * (s ^ 2 - β) ^ 2` for the Phase--Field Crystal
free energy. -/
noncomputable def pfcPotential (β s : ℝ) : ℝ := (1 / 4) * (s ^ 2 - β) ^ 2

theorem pfcPotential_def (β s : ℝ) : pfcPotential β s = (1 / 4) * (s ^ 2 - β) ^ 2 := rfl

@[simp, grind =]
theorem pfcPotential_one_eq_doubleWell (s : ℝ) : pfcPotential 1 s = doubleWellPotential s := rfl

/-- `pfcPotential β` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_pfcPotential (β : ℝ) : ContDiff ℝ ∞ (pfcPotential β) := by
  unfold pfcPotential; fun_prop

/-- Pointwise `HasDerivAt` for `pfcPotential β`: `(F_β)'(s) = s ^ 3 - β * s`. -/
theorem hasDerivAt_pfcPotential (β s : ℝ) : HasDerivAt (pfcPotential β) (s ^ 3 - β * s) s := by
  unfold pfcPotential
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - β) (2 * s) s := by
    convert (hasDerivAt_pow 2 s).sub_const β using 1; ring
  have h2 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - β) ^ 2) (2 * (s ^ 2 - β) * (2 * s)) s := by
    convert HasDerivAt.fun_pow h1 2 using 1; ring
  convert h2.const_mul (1 / 4 : ℝ) using 1; ring

/-- First derivative of `pfcPotential β`: `(F_β)'(s) = s ^ 3 - β * s`. -/
@[simp, grind =]
theorem deriv_pfcPotential (β s : ℝ) : deriv (pfcPotential β) s = s ^ 3 - β * s :=
  (hasDerivAt_pfcPotential β s).deriv

/-- Nonnegativity `0 ≤ pfcPotential β s` for all `β, s : ℝ`. -/
theorem pfcPotential_nonneg (β s : ℝ) : 0 ≤ pfcPotential β s := by unfold pfcPotential; positivity

/-- Global SAV shift bound `pfcPotential β s + C ≥ C` for all `β, C, s : ℝ`. -/
theorem pfcPotential_add_ge (β C s : ℝ) : pfcPotential β s + C ≥ C := by
  linarith [pfcPotential_nonneg β s]

/-! ### 2. Periodic Spatial Domain Calculus on `[0, L]` -/

/-- Normalized spatial mean `L⁻¹ * ∫ x in 0..L, u x` on `[0, L]`. -/
noncomputable def spatialMean (L : ℝ) (u : ℝ → ℝ) : ℝ := L⁻¹ * ∫ x in 0..L, u x

theorem spatialMean_def (L : ℝ) (u : ℝ → ℝ) : spatialMean L u = L⁻¹ * ∫ x in 0..L, u x := rfl

@[simp, grind =]
theorem spatialMean_zero_fun (L : ℝ) : spatialMean L (fun _ ↦ 0) = 0 := by simp [spatialMean]

/-- Spatial mean of a constant profile `c` on `[0, L]` (`0 < L`) equals `c`. -/
theorem spatialMean_const {L : ℝ} (hL : 0 < L) (c : ℝ) : spatialMean L (fun _ ↦ c) = c := by
  simp [spatialMean, hL.ne']

/-- Normalized spatial `L²` inner product `L⁻¹ * ∫ x in 0..L, u x * v x` on `[0, L]`. -/
noncomputable def spatialInner (L : ℝ) (u v : ℝ → ℝ) : ℝ := L⁻¹ * ∫ x in 0..L, u x * v x

theorem spatialInner_def (L : ℝ) (u v : ℝ → ℝ) :
    spatialInner L u v = L⁻¹ * ∫ x in 0..L, u x * v x := rfl

/-- Symmetry of `spatialInner`. -/
theorem spatialInner_comm (L : ℝ) (u v : ℝ → ℝ) : spatialInner L u v = spatialInner L v u := by
  simp only [spatialInner, mul_comm]

@[simp, grind =]
theorem spatialInner_zero_left (L : ℝ) (v : ℝ → ℝ) : spatialInner L (fun _ ↦ 0) v = 0 := by
  simp [spatialInner]

@[simp, grind =]
theorem spatialInner_zero_right (L : ℝ) (u : ℝ → ℝ) : spatialInner L u (fun _ ↦ 0) = 0 := by
  simp [spatialInner]

/-- Normalized squared spatial `L²` norm `spatialInner L u u` on `[0, L]`. -/
noncomputable def spatialNormSq (L : ℝ) (u : ℝ → ℝ) : ℝ := spatialInner L u u

theorem spatialNormSq_def (L : ℝ) (u : ℝ → ℝ) : spatialNormSq L u = spatialInner L u u := rfl

@[simp, grind =]
theorem spatialNormSq_zero_fun (L : ℝ) : spatialNormSq L (fun _ ↦ 0) = 0 := by simp [spatialNormSq]

/-- Nonnegativity of `spatialNormSq` for `0 ≤ L`. -/
theorem spatialNormSq_nonneg {L : ℝ} (hL : 0 ≤ L) (u : ℝ → ℝ) : 0 ≤ spatialNormSq L u := by
  unfold spatialNormSq spatialInner
  exact mul_nonneg (inv_nonneg.mpr hL)
    (intervalIntegral.integral_nonneg hL fun x _ ↦ mul_self_nonneg (u x))

private lemma periodic_deriv {L : ℝ} {u : ℝ → ℝ} (hper : Function.Periodic u L) :
    Function.Periodic (deriv u) L := fun x ↦ by
  have hshift : (fun z ↦ u (z + L)) = u := funext fun z ↦ hper z
  simpa [hshift] using (congrFun (iteratedDeriv_comp_add_const 1 u L) x).symm

private lemma periodic_iteratedDeriv (n : ℕ) {L : ℝ} {u : ℝ → ℝ}
    (hper : Function.Periodic u L) : Function.Periodic (iteratedDeriv n u) L := fun x ↦ by
  have hshift : (fun z ↦ u (z + L)) = u := funext fun z ↦ hper z
  simpa [hshift] using (congrFun (iteratedDeriv_comp_add_const n u L) x).symm

private lemma contDiff_iteratedDeriv_of_add (m k : ℕ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ ((m + k : ℕ) : ℕ∞ω) u) : ContDiff ℝ (m : ℕ∞ω) (iteratedDeriv k u) := by
  rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv' m k hu

private lemma periodic_ibp_aux {L : ℝ} {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hu_per : Function.Periodic u L) (hv_per : Function.Periodic v L) :
    ∫ x in 0..L, u x * deriv v x = -(∫ x in 0..L, deriv u x * v x) := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ (hu.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦ (hv.differentiable one_ne_zero x).hasDerivAt)
    (hu.continuous_deriv_one.intervalIntegrable 0 L)
    (hv.continuous_deriv_one.intervalIntegrable 0 L)]
  have huL : u L = u 0 := by simpa using hu_per 0
  have hvL : v L = v 0 := by simpa using hv_per 0
  rw [huL, hvL]; ring

/-- The integral over `[0, L]` of the derivative of a `C¹` `L`-periodic function vanishes. -/
theorem integral_deriv_periodic_eq_zero {L : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hper : Function.Periodic u L) : ∫ x in 0..L, deriv u x = 0 := by
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hu.differentiable one_ne_zero x)
    (hu.continuous_deriv_one.intervalIntegrable 0 L)]
  have huL : u L = u 0 := by simpa using hper 0
  linarith

/-- Mass conservation principle for the periodic Laplacian: applying `iteratedDeriv 2` to a `C²`
`L`-periodic function produces zero spatial mean on `[0, L]`. -/
theorem spatialMean_iteratedDeriv_two_eq_zero {L : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hper : Function.Periodic u L) :
    spatialMean L (iteratedDeriv 2 u) = 0 := by
  unfold spatialMean
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    integral_deriv_periodic_eq_zero hu.deriv' (periodic_deriv hper), mul_zero]

/-- Periodic integration by parts for the Laplacian:
`⟨u, v_xx⟩ = -⟨u_x, v_x⟩` for `C²` `L`-periodic profiles `u, v`. -/
theorem spatialInner_iteratedDeriv_two {L : ℝ} {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu_per : Function.Periodic u L) (hv_per : Function.Periodic v L) :
    spatialInner L u (iteratedDeriv 2 v) = -spatialInner L (deriv u) (deriv v) := by
  unfold spatialInner
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    periodic_ibp_aux (hu.of_le (by norm_num)) hv.deriv' hu_per (periodic_deriv hv_per), mul_neg]

/-- Self-adjointness of the periodic Laplacian `iteratedDeriv 2` with respect to `spatialInner`. -/
theorem spatialInner_iteratedDeriv_two_symm {L : ℝ} {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu_per : Function.Periodic u L) (hv_per : Function.Periodic v L) :
    spatialInner L u (iteratedDeriv 2 v) = spatialInner L (iteratedDeriv 2 u) v := by
  rw [spatialInner_iteratedDeriv_two hu hv hu_per hv_per,
    spatialInner_comm L (iteratedDeriv 2 u) v,
    spatialInner_iteratedDeriv_two hv hu hv_per hu_per,
    spatialInner_comm L (deriv u) (deriv v)]

/-- Non-positivity identity for the periodic Laplacian:
`⟨μ, μ_xx⟩ = -‖μ_x‖²` for `C²` `L`-periodic chemical potentials `μ`. -/
theorem spatialInner_iteratedDeriv_two_self {L : ℝ} {μ : ℝ → ℝ}
    (hμ : ContDiff ℝ 2 μ) (hper : Function.Periodic μ L) :
    spatialInner L μ (iteratedDeriv 2 μ) = -spatialNormSq L (deriv μ) :=
  spatialInner_iteratedDeriv_two hμ hμ hper hper

/-- Non-positivity `⟨μ, μ_xx⟩ ≤ 0` of the periodic Laplacian on `[0, L]` (`0 ≤ L`). -/
theorem spatialInner_iteratedDeriv_two_self_nonpos {L : ℝ} (hL : 0 ≤ L) {μ : ℝ → ℝ}
    (hμ : ContDiff ℝ 2 μ) (hper : Function.Periodic μ L) :
    spatialInner L μ (iteratedDeriv 2 μ) ≤ 0 := by
  rw [spatialInner_iteratedDeriv_two_self hμ hper]
  exact neg_nonpos.mpr (spatialNormSq_nonneg hL (deriv μ))

/-- Periodic integration by parts for the fourth-order biharmonic operator:
`⟨u, v_xxxx⟩ = ⟨u_xx, v_xx⟩` for `C⁴` `L`-periodic profiles `u, v`. -/
theorem spatialInner_iteratedDeriv_four {L : ℝ} {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v)
    (hu_per : Function.Periodic u L) (hv_per : Function.Periodic v L) :
    spatialInner L u (iteratedDeriv 4 v) =
      spatialInner L (iteratedDeriv 2 u) (iteratedDeriv 2 v) := by
  have h4 : iteratedDeriv 4 v = iteratedDeriv 2 (iteratedDeriv 2 v) := by
    ext x; simp [iteratedDeriv_eq_iterate]
  rw [h4, spatialInner_iteratedDeriv_two_symm (hu.of_le (by norm_num))
    (contDiff_iteratedDeriv_of_add 2 2 hv) hu_per (periodic_iteratedDeriv 2 hv_per)]

/-- Self-adjointness of the periodic biharmonic operator `iteratedDeriv 4` with respect to
`spatialInner`. -/
theorem spatialInner_iteratedDeriv_four_symm {L : ℝ} {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v)
    (hu_per : Function.Periodic u L) (hv_per : Function.Periodic v L) :
    spatialInner L u (iteratedDeriv 4 v) = spatialInner L (iteratedDeriv 4 u) v := by
  rw [spatialInner_iteratedDeriv_four hu hv hu_per hv_per,
    spatialInner_comm L (iteratedDeriv 4 u) v,
    spatialInner_iteratedDeriv_four hv hu hv_per hu_per,
    spatialInner_comm L (iteratedDeriv 2 u) (iteratedDeriv 2 v)]

/-! ### Parametric Integral and Variational Jet Engine -/

private lemma spatialInner_add_left (L : ℝ) (f g h : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    spatialInner L (fun x ↦ f x + g x) h = spatialInner L f h + spatialInner L g h := by
  unfold spatialInner
  have hfg := intervalIntegral.integral_add (a := 0) (b := L) (μ := volume)
    ((hf.mul hh).intervalIntegrable 0 L) ((hg.mul hh).intervalIntegrable 0 L)
  have heq : (fun x ↦ (f x + g x) * h x) = fun x ↦ (f * h) x + (g * h) x := by
    ext x; simp [add_mul]
  rw [heq, hfg]; simp only [Pi.mul_apply, mul_add]

private lemma spatialInner_smul_left (L c : ℝ) (f h : ℝ → ℝ) :
    spatialInner L (fun x ↦ c * f x) h = c * spatialInner L f h := by
  unfold spatialInner
  have heq : (fun x ↦ c * f x * h x) = fun x ↦ c * (f x * h x) := by ext x; ring
  rw [heq, intervalIntegral.integral_const_mul]; ring

private lemma spatialInner_neg_right (L : ℝ) (f h : ℝ → ℝ) :
    spatialInner L f (fun x ↦ -h x) = -spatialInner L f h := by
  unfold spatialInner
  have heq : (fun x ↦ f x * -h x) = fun x ↦ -(f x * h x) := by ext x; ring
  rw [heq, intervalIntegral.integral_neg, mul_neg]

private lemma hasDerivAt_spatialMean_curve (L s₀ : ℝ) {Φ Φ' : ℝ → ℝ → ℝ}
    (hΦ_cont : ∀ s, Continuous (Φ s))
    (hΦ'_cont : Continuous (Function.uncurry Φ'))
    (h_deriv : ∀ s x, HasDerivAt (fun r ↦ Φ r x) (Φ' s x) s) :
    HasDerivAt (fun s ↦ L⁻¹ * ∫ x in 0..L, Φ s x) (L⁻¹ * ∫ x in 0..L, Φ' s₀ x) s₀ := by
  let K : Set (ℝ × ℝ) := Icc (s₀ - 1) (s₀ + 1) ×ˢ uIcc 0 L
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_uIcc
  have hK_ne : K.Nonempty := ⟨(s₀, 0), ⟨⟨by linarith, by linarith⟩, left_mem_uIcc⟩⟩
  obtain ⟨pmax, _, hpmax⟩ := hK_comp.exists_isMaxOn hK_ne hΦ'_cont.norm.continuousOn
  have hs_nhds : Icc (s₀ - 1) (s₀ + 1) ∈ 𝓝 s₀ := Icc_mem_nhds (by linarith) (by linarith)
  have h_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (Φ s) (volume.restrict (uIoc 0 L)) :=
    Filter.Eventually.of_forall fun s ↦ (hΦ_cont s).aestronglyMeasurable
  have h_int : IntervalIntegrable (Φ s₀) volume 0 L := (hΦ_cont s₀).intervalIntegrable 0 L
  have h_f'_meas : AEStronglyMeasurable (Φ' s₀) (volume.restrict (uIoc 0 L)) :=
    (hΦ'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, x ∈ uIoc 0 L → ∀ s ∈ Icc (s₀ - 1) (s₀ + 1),
      ‖Φ' s x‖ ≤ ‖Φ' pmax.1 pmax.2‖ :=
    Filter.Eventually.of_forall fun x hx s hs ↦
      isMaxOn_iff.mp hpmax (s, x) ⟨hs, uIoc_subset_uIcc hx⟩
  have h_diff : ∀ᵐ x ∂volume, x ∈ uIoc 0 L → ∀ s ∈ Icc (s₀ - 1) (s₀ + 1),
      HasDerivAt (fun r ↦ Φ r x) (Φ' s x) s :=
    Filter.Eventually.of_forall fun x _ s _ ↦ h_deriv s x
  exact ((intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    h_meas h_int h_f'_meas h_bound intervalIntegrable_const h_diff).2).const_mul L⁻¹

private lemma hasDerivAt_spatialNormSq_curve (L s₀ : ℝ) {W W' : ℝ → ℝ → ℝ}
    (hW : Continuous (Function.uncurry W)) (hW' : Continuous (Function.uncurry W'))
    (hd : ∀ s x, HasDerivAt (fun r ↦ W r x) (W' s x) s) :
    HasDerivAt (fun s ↦ spatialNormSq L (W s)) (2 * spatialInner L (W s₀) (W' s₀)) s₀ := by
  have hW_slice : ∀ s, Continuous (W s) := fun s ↦ hW.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_spatialMean_curve L s₀
    (Φ := fun s x ↦ W s x * W s x) (Φ' := fun s x ↦ 2 * (W s x * W' s x))
    (fun s ↦ (hW_slice s).mul (hW_slice s))
    (Continuous.fun_mul continuous_const (Continuous.fun_mul hW hW'))
    (fun s x ↦ by convert HasDerivAt.fun_mul (hd s x) (hd s x) using 1; ring)).congr_deriv ?_
  unfold spatialInner; rw [intervalIntegral.integral_const_mul]; ring

private lemma hasDerivAt_spatialMean_comp_curve (L s₀ : ℝ) {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    {U U' : ℝ → ℝ → ℝ} (hU : Continuous (Function.uncurry U))
    (hU' : Continuous (Function.uncurry U')) (hd : ∀ s x, HasDerivAt (fun r ↦ U r x) (U' s x) s) :
    HasDerivAt (fun s ↦ spatialMean L (fun x ↦ G (U s x)))
      (spatialInner L (fun x ↦ deriv G (U s₀ x)) (U' s₀)) s₀ :=
  hasDerivAt_spatialMean_curve L s₀
    (Φ := fun s x ↦ G (U s x)) (Φ' := fun s x ↦ deriv G (U s x) * U' s x)
    (fun s ↦ hG.continuous.comp (hU.comp (Continuous.prodMk (f := fun _ : ℝ ↦ s)
      continuous_const continuous_id)))
    (Continuous.fun_mul (Continuous.comp (f := Function.uncurry U) hG.continuous_deriv_one hU) hU')
    (fun s x ↦ HasDerivAt.comp (h₂ := G) s
      (hG.differentiable one_ne_zero (U s x)).hasDerivAt (hd s x))

private lemma hasDerivAt_fst_path (t x : ℝ) : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t x)

private lemma hasDerivAt_snd_path (t x : ℝ) : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
  (hasDerivAt_const x t).prodMk (hasDerivAt_id x)

private lemma contDiff_uncurry_deriv_fst {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (Function.uncurry fun t x ↦ deriv (fun s ↦ u s x) t) := by
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q ((1 : ℝ), (0 : ℝ))) :=
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have heq : (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q ((1 : ℝ), (0 : ℝ))) =
      Function.uncurry fun t x ↦ deriv (fun s ↦ u s x) t := funext fun ⟨t, x⟩ ↦
    (((hu.differentiable (by simp) (t, x)).hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_fst_path t x)).deriv.symm
  exact heq ▸ h1

private lemma contDiff_uncurry_deriv_snd {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (Function.uncurry fun t x ↦ deriv (u t) x) := by
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q ((0 : ℝ), (1 : ℝ))) :=
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have heq : (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q ((0 : ℝ), (1 : ℝ))) =
      Function.uncurry fun t x ↦ deriv (u t) x := funext fun ⟨t, x⟩ ↦
    (((hu.differentiable (by simp) (t, x)).hasFDerivAt).comp_hasDerivAt x
      (hasDerivAt_snd_path t x)).deriv.symm
  exact heq ▸ h1

private lemma contDiff_uncurry_iteratedDeriv_snd :
    ∀ (k : ℕ) {u : ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (Function.uncurry u) →
      ContDiff ℝ ∞ (Function.uncurry fun t x ↦ iteratedDeriv k (u t) x)
  | 0, _, hu => by simpa using hu
  | k + 1, _, hu => by
    simpa [iteratedDeriv_succ] using
      contDiff_uncurry_deriv_snd (contDiff_uncurry_iteratedDeriv_snd k hu)

private lemma contDiff_slice_of_uncurry {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (t : ℝ) : ContDiff ℝ ∞ (u t) :=
  hu.comp (contDiff_const.prodMk contDiff_id)

private lemma hasDerivAt_time_slice {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (t x : ℝ) :
    HasDerivAt (fun s ↦ u s x) (deriv (fun s ↦ u s x) t) t :=
  ((hu.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t).hasDerivAt

private lemma deriv_time_deriv_space_comm {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (t x : ℝ) :
    deriv (fun s ↦ deriv (u s) x) t = deriv (fun y ↦ deriv (fun s ↦ u s y) t) x := by
  let F := Function.uncurry u
  have hF1 : ∀ p, HasFDerivAt F (fderiv ℝ F p) p :=
    fun p ↦ (hu.differentiable (by simp) p).hasFDerivAt
  have hF2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (t, x)) (t, x) :=
    ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (t, x)).hasFDerivAt
  have hsymm := second_derivative_symmetric hF1 hF2 ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  have hux : ∀ s, deriv (u s) x = fderiv ℝ F (s, x) (0, 1) :=
    fun s ↦ ((hF1 (s, x)).comp_hasDerivAt x (hasDerivAt_snd_path s x)).deriv
  have hut : ∀ y, deriv (fun s ↦ u s y) t = fderiv ℝ F (t, y) (1, 0) := fun y ↦ by
    change deriv (F ∘ fun s ↦ (s, y)) t = _
    exact ((hF1 (t, y)).comp_hasDerivAt t (hasDerivAt_fst_path t y)).deriv
  have hd_lhs : HasDerivAt (fun s ↦ fderiv ℝ F (s, x) (0, 1))
      (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, 1)) t :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t
      (hF2.comp_hasDerivAt t (hasDerivAt_fst_path t x))
  have hd_rhs : HasDerivAt (fun y ↦ fderiv ℝ F (t, y) (1, 0))
      (fderiv ℝ (fderiv ℝ F) (t, x) (0, 1) (1, 0)) x :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt x
      (hF2.comp_hasDerivAt x (hasDerivAt_snd_path t x))
  rw [funext hux, funext hut, hd_lhs.deriv, hd_rhs.deriv, hsymm]

private lemma deriv_time_iteratedDeriv_space_comm :
    ∀ (k : ℕ) {u : ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (Function.uncurry u) → ∀ t x : ℝ,
      deriv (fun s ↦ iteratedDeriv k (u s) x) t =
        iteratedDeriv k (fun y ↦ deriv (fun s ↦ u s y) t) x
  | 0, _, _, _, _ => rfl
  | k + 1, u, hu, t, x => by
    simpa only [iteratedDeriv_succ, funext fun y ↦ deriv_time_iteratedDeriv_space_comm k hu t y]
      using deriv_time_deriv_space_comm (contDiff_uncurry_iteratedDeriv_snd k hu) t x

private lemma hasDerivAt_iteratedDeriv_time_slice (k : ℕ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (t x : ℝ) :
    HasDerivAt (fun s ↦ iteratedDeriv k (u s) x)
      (iteratedDeriv k (fun y ↦ deriv (fun s ↦ u s y) t) x) t := by
  rw [← deriv_time_iteratedDeriv_space_comm k hu t x]
  exact hasDerivAt_time_slice (contDiff_uncurry_iteratedDeriv_snd k hu) t x

private lemma periodic_deriv_time {L : ℝ} {u : ℝ → ℝ → ℝ}
    (hper : ∀ t, Function.Periodic (u t) L) (t : ℝ) :
    Function.Periodic (fun x ↦ deriv (fun s ↦ u s x) t) L := fun x ↦ by
  simp only [show (fun s ↦ u s (x + L)) = fun s ↦ u s x from funext fun s ↦ hper s x]

private lemma hasDerivAt_spatialMean_along_periodic_laplacian (L : ℝ) {u μ : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hμ_reg : ∀ t, ContDiff ℝ 2 (μ t)) (hμ_per : ∀ t, Function.Periodic (μ t) L)
    (hpde : ∀ t x, deriv (fun s ↦ u s x) t = iteratedDeriv 2 (μ t) x) (t : ℝ) :
    HasDerivAt (fun s ↦ spatialMean L (u s)) 0 t := by
  have hd := hasDerivAt_spatialMean_curve L t
    (fun s ↦ (contDiff_slice_of_uncurry hu s).continuous)
    (contDiff_uncurry_deriv_fst hu).continuous (hasDerivAt_time_slice hu)
  change HasDerivAt (fun s ↦ spatialMean L (u s))
    (spatialMean L (fun x ↦ deriv (fun s ↦ u s x) t)) t at hd
  rwa [funext (hpde t), spatialMean_iteratedDeriv_two_eq_zero (hμ_reg t) (hμ_per t)] at hd

private lemma hasDerivAt_affine_pt (a b s : ℝ) : HasDerivAt (fun r : ℝ ↦ a + r * b) b s := by
  simpa using ((hasDerivAt_id' s).mul_const b).const_add a

private lemma deriv_add_smul_profile {u φ : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ)
    (s x : ℝ) : deriv (fun y ↦ u y + s * φ y) x = deriv u x + s * deriv φ x :=
  ((hu.differentiable one_ne_zero x).hasDerivAt.add
    (((hφ.differentiable one_ne_zero x).hasDerivAt).const_mul s)).deriv

private lemma iteratedDeriv_two_add_smul_profile {u φ : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ) (s x : ℝ) :
    iteratedDeriv 2 (fun y ↦ u y + s * φ y) x =
      iteratedDeriv 2 u x + s * iteratedDeriv 2 φ x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_one,
    funext fun y ↦ deriv_add_smul_profile (hu.of_le (by norm_num)) (hφ.of_le (by norm_num)) s y]
  exact deriv_add_smul_profile hu.deriv' hφ.deriv' s x

private lemma cont_uncurry_affine {u φ : ℝ → ℝ} (hu : Continuous u) (hφ : Continuous φ) :
    Continuous (Function.uncurry fun s x : ℝ ↦ u x + s * φ x) :=
  Continuous.fun_add (hu.comp continuous_snd)
    (Continuous.fun_mul continuous_fst (hφ.comp continuous_snd))

private structure VariationalJet1 (L : ℝ) (U U' Ux' : ℝ → ℝ → ℝ) (s₀ : ℝ) : Prop where
  (cont_U : Continuous (Function.uncurry U)) (cont_U' : Continuous (Function.uncurry U'))
  (cont_Ux : Continuous (Function.uncurry fun s x ↦ deriv (U s) x))
  (cont_Ux' : Continuous (Function.uncurry Ux'))
  (deriv_U : ∀ s x, HasDerivAt (fun r ↦ U r x) (U' s x) s)
  (deriv_Ux : ∀ s x, HasDerivAt (fun r ↦ deriv (U r) x) (Ux' s x) s)
  (ux'_eq : Ux' s₀ = deriv (U' s₀))
  (reg_u0 : ContDiff ℝ 2 (U s₀)) (reg_φ0 : ContDiff ℝ 2 (U' s₀))
  (per_u0 : Function.Periodic (U s₀) L) (per_φ0 : Function.Periodic (U' s₀) L)

private lemma VariationalJet1.affine {L : ℝ} {u φ : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ)
    (hu_per : Function.Periodic u L) (hφ_per : Function.Periodic φ L) :
    VariationalJet1 L (fun s x ↦ u x + s * φ x) (fun _ x ↦ φ x) (fun _ x ↦ deriv φ x) 0 := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  refine ⟨cont_uncurry_affine hu.continuous hφ.continuous, hφ.continuous.comp continuous_snd, ?_,
    hφ1.continuous_deriv_one.comp continuous_snd, fun s x ↦ hasDerivAt_affine_pt (u x) (φ x) s,
    fun s x ↦ ?_, rfl, by simpa using hu, hφ, by simpa using hu_per, hφ_per⟩
  · rw [show (Function.uncurry fun s x : ℝ ↦ deriv (fun y ↦ u y + s * φ y) x) =
      Function.uncurry fun s x : ℝ ↦ deriv u x + s * deriv φ x from
      funext fun ⟨s, x⟩ ↦ deriv_add_smul_profile hu1 hφ1 s x]
    exact cont_uncurry_affine hu1.continuous_deriv_one hφ1.continuous_deriv_one
  · simp_rw [deriv_add_smul_profile hu1 hφ1 _ x]
    exact hasDerivAt_affine_pt (deriv u x) (deriv φ x) s

private lemma VariationalJet1.time {L : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (hper : ∀ t, Function.Periodic (u t) L) (t : ℝ) :
    VariationalJet1 L u (fun s x ↦ deriv (fun r ↦ u r x) s)
      (fun s x ↦ deriv (fun y ↦ deriv (fun r ↦ u r y) s) x) t := by
  have hut := contDiff_uncurry_deriv_fst hu
  exact ⟨hu.continuous, hut.continuous, (contDiff_uncurry_deriv_snd hu).continuous,
    (contDiff_uncurry_deriv_snd hut).continuous, hasDerivAt_time_slice hu,
    fun s x ↦ by simpa using hasDerivAt_iteratedDeriv_time_slice 1 hu s x,
    rfl, (contDiff_slice_of_uncurry hu t).of_le (by simp),
    (contDiff_slice_of_uncurry hut t).of_le (by simp), hper t, periodic_deriv_time hper t⟩

private structure VariationalJet2 (L : ℝ) (U U' Ux' U2x' : ℝ → ℝ → ℝ) (s₀ : ℝ) : Prop where
  (jet1 : VariationalJet1 L U U' Ux' s₀)
  (cont_U2x : Continuous (Function.uncurry fun s x ↦ iteratedDeriv 2 (U s) x))
  (cont_U2x' : Continuous (Function.uncurry U2x'))
  (deriv_U2x : ∀ s x, HasDerivAt (fun r ↦ iteratedDeriv 2 (U r) x) (U2x' s x) s)
  (u2x'_eq : U2x' s₀ = iteratedDeriv 2 (U' s₀))
  (reg4_u0 : ContDiff ℝ 4 (U s₀)) (reg4_φ0 : ContDiff ℝ 4 (U' s₀))

private lemma VariationalJet2.affine {L : ℝ} {u φ : ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hφ : ContDiff ℝ 4 φ)
    (hu_per : Function.Periodic u L) (hφ_per : Function.Periodic φ L) :
    VariationalJet2 L (fun s x ↦ u x + s * φ x) (fun _ x ↦ φ x)
      (fun _ x ↦ deriv φ x) (fun _ x ↦ iteratedDeriv 2 φ x) 0 := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  refine ⟨VariationalJet1.affine hu2 hφ2 hu_per hφ_per, ?_,
    (hφ2.continuous_iteratedDeriv 2 le_rfl).comp continuous_snd, fun s x ↦ ?_,
    rfl, by simpa using hu, hφ⟩
  · rw [show (Function.uncurry fun s x : ℝ ↦ iteratedDeriv 2 (fun y ↦ u y + s * φ y) x) =
      Function.uncurry fun s x : ℝ ↦ iteratedDeriv 2 u x + s * iteratedDeriv 2 φ x from
      funext fun ⟨s, x⟩ ↦ iteratedDeriv_two_add_smul_profile hu2 hφ2 s x]
    exact cont_uncurry_affine (hu2.continuous_iteratedDeriv 2 le_rfl)
      (hφ2.continuous_iteratedDeriv 2 le_rfl)
  · simp_rw [iteratedDeriv_two_add_smul_profile hu2 hφ2 _ x]
    exact hasDerivAt_affine_pt (iteratedDeriv 2 u x) (iteratedDeriv 2 φ x) s

private lemma VariationalJet2.time {L : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (hper : ∀ t, Function.Periodic (u t) L) (t : ℝ) :
    VariationalJet2 L u (fun s x ↦ deriv (fun r ↦ u r x) s)
      (fun s x ↦ deriv (fun y ↦ deriv (fun r ↦ u r y) s) x)
      (fun s x ↦ iteratedDeriv 2 (fun y ↦ deriv (fun r ↦ u r y) s) x) t := by
  have hut := contDiff_uncurry_deriv_fst hu
  exact ⟨VariationalJet1.time hu hper t,
    (contDiff_uncurry_iteratedDeriv_snd 2 hu).continuous,
    (contDiff_uncurry_iteratedDeriv_snd 2 hut).continuous,
    hasDerivAt_iteratedDeriv_time_slice 2 hu, rfl,
    (contDiff_slice_of_uncurry hu t).of_le (by simp),
    (contDiff_slice_of_uncurry hut t).of_le (by simp)⟩

/-! ### 3. Model 1 — Cahn--Hilliard Equation -/

/-- Linear Dirichlet interface energy `(ε ^ 2 / 2) * spatialNormSq L (deriv u)` of the
Cahn--Hilliard model. -/
noncomputable def cahnHilliardLinearEnergy (L ε : ℝ) (u : ℝ → ℝ) : ℝ :=
  (ε ^ 2 / 2) * spatialNormSq L (deriv u)

theorem cahnHilliardLinearEnergy_def (L ε : ℝ) (u : ℝ → ℝ) :
    cahnHilliardLinearEnergy L ε u = (ε ^ 2 / 2) * spatialNormSq L (deriv u) := rfl

/-- Nonlinear double-well bulk energy `spatialMean L (fun x ↦ doubleWellPotential (u x))` of the
Cahn--Hilliard model. -/
noncomputable def cahnHilliardNlEnergy (L : ℝ) (u : ℝ → ℝ) : ℝ :=
  spatialMean L (fun x ↦ doubleWellPotential (u x))

theorem cahnHilliardNlEnergy_def (L : ℝ) (u : ℝ → ℝ) :
    cahnHilliardNlEnergy L u = spatialMean L (fun x ↦ doubleWellPotential (u x)) := rfl

/-- Total Cahn--Hilliard free energy `cahnHilliardLinearEnergy L ε u + cahnHilliardNlEnergy L u`. -/
noncomputable def cahnHilliardEnergy (L ε : ℝ) (u : ℝ → ℝ) : ℝ :=
  cahnHilliardLinearEnergy L ε u + cahnHilliardNlEnergy L u

theorem cahnHilliardEnergy_def (L ε : ℝ) (u : ℝ → ℝ) :
    cahnHilliardEnergy L ε u = cahnHilliardLinearEnergy L ε u + cahnHilliardNlEnergy L u := rfl

/-- Chemical potential `μ = -ε ^ 2 * u_xx + (u ^ 3 - u)` of the Cahn--Hilliard free energy. -/
noncomputable def cahnHilliardChemPot (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -ε ^ 2 * iteratedDeriv 2 u x + ((u x) ^ 3 - u x)

theorem cahnHilliardChemPot_def (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    cahnHilliardChemPot ε u x = -ε ^ 2 * iteratedDeriv 2 u x + ((u x) ^ 3 - u x) := rfl

@[simp, grind =]
theorem cahnHilliardChemPot_zero_fun (ε x : ℝ) : cahnHilliardChemPot ε (fun _ ↦ 0) x = 0 := by
  simp [cahnHilliardChemPot]

/-- Nonnegativity of `cahnHilliardNlEnergy L u` for `0 ≤ L`. -/
theorem cahnHilliardNlEnergy_nonneg {L : ℝ} (hL : 0 ≤ L) (u : ℝ → ℝ) :
    0 ≤ cahnHilliardNlEnergy L u := by
  unfold cahnHilliardNlEnergy spatialMean
  exact mul_nonneg (inv_nonneg.mpr hL)
    (intervalIntegral.integral_nonneg hL fun x _ ↦ doubleWellPotential_nonneg (u x))

/-- SAV shift lower bound `cahnHilliardNlEnergy L u + C ≥ C` for `0 ≤ L`. -/
theorem cahnHilliardNlEnergy_add_ge {L : ℝ} (hL : 0 ≤ L) (C : ℝ) (u : ℝ → ℝ) :
    cahnHilliardNlEnergy L u + C ≥ C := by linarith [cahnHilliardNlEnergy_nonneg hL u]

/-- Strict SAV positivity `0 < cahnHilliardNlEnergy L u + C` for `0 < L` and `0 < C`. -/
theorem cahnHilliardNlEnergy_add_pos {L C : ℝ} (hL : 0 < L) (hC : 0 < C) (u : ℝ → ℝ) :
    0 < cahnHilliardNlEnergy L u + C := by linarith [cahnHilliardNlEnergy_nonneg hL.le u]

private lemma hasDerivAt_cahnHilliardEnergy_jet {L ε s₀ : ℝ} {U U' Ux' : ℝ → ℝ → ℝ}
    (hj : VariationalJet1 L U U' Ux' s₀) :
    HasDerivAt (fun s ↦ cahnHilliardEnergy L ε (U s))
      (spatialInner L (cahnHilliardChemPot ε (U s₀)) (U' s₀)) s₀ := by
  have hd_lin := (hasDerivAt_spatialNormSq_curve L s₀ hj.cont_Ux hj.cont_Ux' hj.deriv_Ux).const_mul
    (ε ^ 2 / 2)
  have hd_nl := hasDerivAt_spatialMean_comp_curve L s₀
    (contDiff_doubleWellPotential.of_le (by simp)) hj.cont_U hj.cont_U' hj.deriv_U
  refine (HasDerivAt.fun_add hd_lin hd_nl).congr_deriv ?_
  have hibp := spatialInner_iteratedDeriv_two hj.reg_u0 hj.reg_φ0 hj.per_u0 hj.per_φ0
  have hsym := spatialInner_iteratedDeriv_two_symm hj.reg_u0 hj.reg_φ0 hj.per_u0 hj.per_φ0
  have hc1 : Continuous (fun x ↦ -ε ^ 2 * iteratedDeriv 2 (U s₀) x) :=
    continuous_const.mul (hj.reg_u0.continuous_iteratedDeriv 2 le_rfl)
  have hc2 : Continuous (fun x ↦ (U s₀ x) ^ 3 - U s₀ x) := by
    have hu_c := hj.reg_u0.continuous; fun_prop
  have hdw : (fun x ↦ deriv doubleWellPotential (U s₀ x)) = fun x ↦ (U s₀ x) ^ 3 - U s₀ x :=
    funext fun x ↦ deriv_doubleWellPotential (U s₀ x)
  unfold cahnHilliardChemPot
  rw [hj.ux'_eq, hdw, spatialInner_add_left L (fun x ↦ -ε ^ 2 * iteratedDeriv 2 (U s₀) x)
    (fun x ↦ (U s₀ x) ^ 3 - U s₀ x) (U' s₀) hc1 hc2 hj.reg_φ0.continuous, spatialInner_smul_left]
  change (ε ^ 2 / 2) * (2 * spatialInner L (deriv (U s₀)) (deriv (U' s₀))) +
      spatialInner L (fun x ↦ (U s₀ x) ^ 3 - U s₀ x) (U' s₀) = _
  rw [← hsym, hibp]; ring

/-- Exact Gateaux variational derivative of the Cahn--Hilliard free energy:
for `C²` `L`-periodic profiles `u, φ` on `[0, L]`, the directional derivative at `0` equals
`spatialInner L (cahnHilliardChemPot ε u) φ`. -/
theorem hasDerivAt_cahnHilliardEnergy {L ε : ℝ} {u φ : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ)
    (hu_per : Function.Periodic u L) (hφ_per : Function.Periodic φ L) :
    HasDerivAt (fun s : ℝ ↦ cahnHilliardEnergy L ε (fun x ↦ u x + s * φ x))
      (spatialInner L (cahnHilliardChemPot ε u) φ) 0 := by
  simpa using hasDerivAt_cahnHilliardEnergy_jet (ε := ε)
    (VariationalJet1.affine hu hφ hu_per hφ_per)

private lemma contDiff_cahnHilliardChemPot {ε : ℝ} {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ 2 (cahnHilliardChemPot ε w) := by
  have htop : ContDiff ℝ ∞ (cahnHilliardChemPot ε w) := by
    unfold cahnHilliardChemPot
    have h2 : ContDiff ℝ ∞ (iteratedDeriv 2 w) := by
      rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv 2 hw
    fun_prop
  exact htop.of_le (by simp)

private lemma periodic_cahnHilliardChemPot {L ε : ℝ} {w : ℝ → ℝ}
    (hper : Function.Periodic w L) : Function.Periodic (cahnHilliardChemPot ε w) L := fun x ↦ by
  simp only [cahnHilliardChemPot, hper x, periodic_iteratedDeriv 2 hper x]

/-- Smooth periodic solutions of the Cahn--Hilliard equation dissipate free energy at the exact rate
`-spatialNormSq L (deriv (cahnHilliardChemPot ε (u t)))`. -/
theorem hasDerivAt_cahnHilliardEnergy_along_pde {L ε : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (hper : ∀ t, Function.Periodic (u t) L)
    (hpde : ∀ t x, deriv (fun s ↦ u s x) t = iteratedDeriv 2 (cahnHilliardChemPot ε (u t)) x)
    (t : ℝ) : HasDerivAt (fun s ↦ cahnHilliardEnergy L ε (u s))
      (-spatialNormSq L (deriv (cahnHilliardChemPot ε (u t)))) t := by
  have hd := hasDerivAt_cahnHilliardEnergy_jet (ε := ε) (VariationalJet1.time hu hper t)
  rw [funext (hpde t), spatialInner_iteratedDeriv_two_self
    (contDiff_cahnHilliardChemPot (contDiff_slice_of_uncurry hu t))
    (periodic_cahnHilliardChemPot (hper t))] at hd
  exact hd

/-- Non-positivity `deriv (E ∘ u) t ≤ 0` of the Cahn--Hilliard energy dissipation rate on `[0, L]`
(`0 ≤ L`). -/
theorem deriv_cahnHilliardEnergy_along_pde_nonpos {L ε : ℝ} (hL : 0 ≤ L) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (hper : ∀ t, Function.Periodic (u t) L)
    (hpde : ∀ t x, deriv (fun s ↦ u s x) t = iteratedDeriv 2 (cahnHilliardChemPot ε (u t)) x)
    (t : ℝ) : deriv (fun s ↦ cahnHilliardEnergy L ε (u s)) t ≤ 0 := by
  rw [(hasDerivAt_cahnHilliardEnergy_along_pde hu hper hpde t).deriv]
  exact neg_nonpos.mpr (spatialNormSq_nonneg hL _)

/-- Exact mass conservation `d/dt spatialMean L (u t) = 0` along smooth periodic solutions of the
Cahn--Hilliard equation. -/
theorem hasDerivAt_spatialMean_cahnHilliard_pde {L ε : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (hper : ∀ t, Function.Periodic (u t) L)
    (hpde : ∀ t x, deriv (fun s ↦ u s x) t = iteratedDeriv 2 (cahnHilliardChemPot ε (u t)) x)
    (t : ℝ) : HasDerivAt (fun s ↦ spatialMean L (u s)) 0 t :=
  hasDerivAt_spatialMean_along_periodic_laplacian L hu
    (fun s ↦ contDiff_cahnHilliardChemPot (contDiff_slice_of_uncurry hu s))
    (fun s ↦ periodic_cahnHilliardChemPot (hper s)) hpde t

/-- Two-spot collapse 2D initial profile (`\eqref{eq:CH-IC}`) for the Cahn--Hilliard benchmark:
two circular spots centered at `(-4/5, 0)` (radius `7/5`) and `(17/10, 0)` (radius `1/2`). -/
noncomputable def cahnHilliardSpotCollapseIC (ε x y : ℝ) : ℝ :=
  -(Real.tanh ((Real.sqrt ((x + 4 / 5) ^ 2 + y ^ 2) - 7 / 5) / ((3 / 2) * ε)) +
    Real.tanh ((Real.sqrt ((x - 17 / 10) ^ 2 + y ^ 2) - 1 / 2) / ((3 / 2) * ε))) + 1

theorem cahnHilliardSpotCollapseIC_def (ε x y : ℝ) :
    cahnHilliardSpotCollapseIC ε x y =
      -(Real.tanh ((Real.sqrt ((x + 4 / 5) ^ 2 + y ^ 2) - 7 / 5) / ((3 / 2) * ε)) +
        Real.tanh ((Real.sqrt ((x - 17 / 10) ^ 2 + y ^ 2) - 1 / 2) / ((3 / 2) * ε))) + 1 := rfl

private lemma tanh_pos_of_pos {z : ℝ} (hz : 0 < z) : 0 < Real.tanh z := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hexp : Real.exp (-z) < Real.exp z := Real.exp_lt_exp.mpr (by linarith)
  exact div_pos (by rw [Real.sinh_eq]; linarith) (Real.cosh_pos z)

private lemma tanh_neg_of_neg {z : ℝ} (hz : z < 0) : Real.tanh z < 0 := by
  have h := tanh_pos_of_pos (neg_pos.mpr hz)
  rwa [Real.tanh_neg, Left.neg_pos_iff] at h

/-- Global pointwise range bound `cahnHilliardSpotCollapseIC ε x y ∈ Set.Ioo (-1) 3`. -/
theorem cahnHilliardSpotCollapseIC_mem_Ioo (ε x y : ℝ) :
    cahnHilliardSpotCollapseIC ε x y ∈ Ioo (-1) 3 := by
  unfold cahnHilliardSpotCollapseIC
  have h1 := Real.neg_one_lt_tanh ((Real.sqrt ((x + 4 / 5) ^ 2 + y ^ 2) - 7 / 5) / ((3 / 2) * ε))
  have h2 := Real.tanh_lt_one ((Real.sqrt ((x + 4 / 5) ^ 2 + y ^ 2) - 7 / 5) / ((3 / 2) * ε))
  have h3 := Real.neg_one_lt_tanh ((Real.sqrt ((x - 17 / 10) ^ 2 + y ^ 2) - 1 / 2) / ((3 / 2) * ε))
  have h4 := Real.tanh_lt_one ((Real.sqrt ((x - 17 / 10) ^ 2 + y ^ 2) - 1 / 2) / ((3 / 2) * ε))
  exact ⟨by linarith, by linarith⟩

/-- At the far-field point `(4, 0)` outside both spots (`0 < ε`), both `tanh` arguments are
positive so `cahnHilliardSpotCollapseIC ε 4 0 < 1`. -/
theorem cahnHilliardSpotCollapseIC_far_field_lt_one {ε : ℝ} (hε : 0 < ε) :
    cahnHilliardSpotCollapseIC ε 4 0 < 1 := by
  unfold cahnHilliardSpotCollapseIC
  have hs1 : Real.sqrt ((4 + 4 / 5 : ℝ) ^ 2 + 0 ^ 2) = 24 / 5 := by
    rw [show ((4 + 4 / 5 : ℝ) ^ 2 + 0 ^ 2) = (24 / 5 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hs2 : Real.sqrt ((4 - 17 / 10 : ℝ) ^ 2 + 0 ^ 2) = 23 / 10 := by
    rw [show ((4 - 17 / 10 : ℝ) ^ 2 + 0 ^ 2) = (23 / 10 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hs1, hs2]
  have ht1 := tanh_pos_of_pos (show 0 < ((24 / 5 : ℝ) - 7 / 5) / ((3 / 2) * ε) from
    div_pos (by norm_num) (by positivity))
  have ht2 := tanh_pos_of_pos (show 0 < ((23 / 10 : ℝ) - 1 / 2) / ((3 / 2) * ε) from
    div_pos (by norm_num) (by positivity))
  linarith

/-- Inside the larger spot at `(-4 / 5, 0)` (`0 < ε`),
`0 < cahnHilliardSpotCollapseIC ε (-4 / 5) 0`. -/
theorem cahnHilliardSpotCollapseIC_center_pos {ε : ℝ} (hε : 0 < ε) :
    0 < cahnHilliardSpotCollapseIC ε (-4 / 5) 0 := by
  unfold cahnHilliardSpotCollapseIC
  rw [show Real.sqrt ((-4 / 5 + 4 / 5 : ℝ) ^ 2 + 0 ^ 2) = 0 by norm_num]
  have ht1 := tanh_neg_of_neg (show ((0 : ℝ) - 7 / 5) / ((3 / 2) * ε) < 0 from
    div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have ht2 := Real.tanh_lt_one
    ((Real.sqrt ((-4 / 5 - 17 / 10 : ℝ) ^ 2 + 0 ^ 2) - 1 / 2) / ((3 / 2) * ε))
  linarith

/-! ### 4. Model 2 — Ohta--Kawasaki Nonlocal Equation -/

/-- Periodic Poisson potential relation `-v_xx = u - m` for `C²` `L`-periodic `v`. -/
def IsPeriodicPoissonPotential (L m : ℝ) (u v : ℝ → ℝ) : Prop :=
  Function.Periodic v L ∧ ContDiff ℝ 2 v ∧ ∀ x, -iteratedDeriv 2 v x = u x - m

@[simp, grind =]
theorem isPeriodicPoissonPotential_iff (L m : ℝ) (u v : ℝ → ℝ) :
    IsPeriodicPoissonPotential L m u v ↔
      Function.Periodic v L ∧ ContDiff ℝ 2 v ∧ ∀ x, -iteratedDeriv 2 v x = u x - m := Iff.rfl

/-- Zero-mean solvability condition for the periodic Poisson problem `-v_xx = u - m` on `[0, L]`
(`0 < L`): `spatialMean L u = m`. -/
theorem IsPeriodicPoissonPotential.spatialMean_eq {L m : ℝ} (hL : 0 < L) {u v : ℝ → ℝ}
    (hu : Continuous u) (h : IsPeriodicPoissonPotential L m u v) : spatialMean L u = m := by
  rcases h with ⟨hv_per, hv_c2, hpde⟩
  have heq : (fun x ↦ u x - m) = fun x ↦ -iteratedDeriv 2 v x := funext fun x ↦ (hpde x).symm
  have hmean0 : spatialMean L (fun x ↦ -iteratedDeriv 2 v x) = 0 := by
    unfold spatialMean; rw [intervalIntegral.integral_neg, mul_neg, neg_eq_zero]
    exact spatialMean_iteratedDeriv_two_eq_zero hv_c2 hv_per
  have hsub : spatialMean L (fun x ↦ u x - m) = spatialMean L u - m := by
    unfold spatialMean
    rw [intervalIntegral.integral_sub (hu.intervalIntegrable 0 L) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_sub, inv_mul_cancel_left₀ hL.ne']
  linarith [heq ▸ hsub]

/-- Ohta--Kawasaki nonlocal free energy combining gradient, double-well, and nonlocal Poisson
Dirichlet terms. -/
noncomputable def ohtaKawasakiEnergy (L γ : ℝ) (u v : ℝ → ℝ) : ℝ :=
  (1 / (2 * γ ^ 2)) * spatialNormSq L (deriv u) + cahnHilliardNlEnergy L u +
    (1 / 2) * spatialNormSq L (deriv v)

theorem ohtaKawasakiEnergy_def (L γ : ℝ) (u v : ℝ → ℝ) :
    ohtaKawasakiEnergy L γ u v =
      (1 / (2 * γ ^ 2)) * spatialNormSq L (deriv u) + cahnHilliardNlEnergy L u +
        (1 / 2) * spatialNormSq L (deriv v) := rfl

/-- Ohta--Kawasaki chemical potential `μ = -(1 / γ ^ 2) * u_xx + (u ^ 3 - u) + v`. -/
noncomputable def ohtaKawasakiChemPot (γ : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(1 / γ ^ 2) * iteratedDeriv 2 u x + ((u x) ^ 3 - u x) + v x

theorem ohtaKawasakiChemPot_def (γ : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    ohtaKawasakiChemPot γ u v x =
      -(1 / γ ^ 2) * iteratedDeriv 2 u x + ((u x) ^ 3 - u x) + v x := rfl

private lemma hasDerivAt_ohtaKawasakiEnergy_jet {L γ s₀ : ℝ}
    {U U' Ux' V V' Vx' : ℝ → ℝ → ℝ}
    (hju : VariationalJet1 L U U' Ux' s₀) (hjv : VariationalJet1 L V V' Vx' s₀)
    (hpoiss : ∀ x, -iteratedDeriv 2 (V' s₀) x = U' s₀ x) :
    HasDerivAt (fun s ↦ ohtaKawasakiEnergy L γ (U s) (V s))
      (spatialInner L (ohtaKawasakiChemPot γ (U s₀) (V s₀)) (U' s₀)) s₀ := by
  have hd_u := (hasDerivAt_spatialNormSq_curve L s₀ hju.cont_Ux hju.cont_Ux' hju.deriv_Ux).const_mul
    (1 / (2 * γ ^ 2))
  have hd_nl := hasDerivAt_spatialMean_comp_curve L s₀
    (contDiff_doubleWellPotential.of_le (by simp)) hju.cont_U hju.cont_U' hju.deriv_U
  have hd_v := (hasDerivAt_spatialNormSq_curve L s₀ hjv.cont_Ux hjv.cont_Ux' hjv.deriv_Ux).const_mul
    (1 / 2)
  refine (HasDerivAt.fun_add (HasDerivAt.fun_add hd_u hd_nl) hd_v).congr_deriv ?_
  have hibp_u := spatialInner_iteratedDeriv_two hju.reg_u0 hju.reg_φ0 hju.per_u0 hju.per_φ0
  have hsym_u := spatialInner_iteratedDeriv_two_symm hju.reg_u0 hju.reg_φ0 hju.per_u0 hju.per_φ0
  have hibp_v := spatialInner_iteratedDeriv_two hjv.reg_u0 hjv.reg_φ0 hjv.per_u0 hjv.per_φ0
  have hvφ : spatialInner L (V s₀) (U' s₀) = spatialInner L (deriv (V s₀)) (deriv (V' s₀)) := by
    rw [show U' s₀ = fun x ↦ -iteratedDeriv 2 (V' s₀) x from funext fun x ↦ (hpoiss x).symm,
      spatialInner_neg_right, hibp_v, neg_neg]
  have hc1 : Continuous (fun x ↦ -(1 / γ ^ 2) * iteratedDeriv 2 (U s₀) x) :=
    continuous_const.mul (hju.reg_u0.continuous_iteratedDeriv 2 le_rfl)
  have hc2 : Continuous (fun x ↦ (U s₀ x) ^ 3 - U s₀ x) := by
    have hu_c := hju.reg_u0.continuous; fun_prop
  unfold ohtaKawasakiChemPot
  rw [hju.ux'_eq, hjv.ux'_eq, funext fun x ↦ deriv_doubleWellPotential (U s₀ x),
    spatialInner_add_left L
      (fun x ↦ -(1 / γ ^ 2) * iteratedDeriv 2 (U s₀) x + ((U s₀ x) ^ 3 - U s₀ x))
      (V s₀) (U' s₀) (hc1.add hc2) hjv.reg_u0.continuous hju.reg_φ0.continuous,
    spatialInner_add_left L (fun x ↦ -(1 / γ ^ 2) * iteratedDeriv 2 (U s₀) x)
      (fun x ↦ (U s₀ x) ^ 3 - U s₀ x) (U' s₀) hc1 hc2 hju.reg_φ0.continuous, spatialInner_smul_left]
  change (1 / (2 * γ ^ 2)) * (2 * spatialInner L (deriv (U s₀)) (deriv (U' s₀))) +
      spatialInner L (fun x ↦ (U s₀ x) ^ 3 - U s₀ x) (U' s₀) +
      (1 / 2) * (2 * spatialInner L (deriv (V s₀)) (deriv (V' s₀))) = _
  rw [← hsym_u, hibp_u, hvφ]; ring

/-- Exact nonlocal Gateaux variational derivative of the Ohta--Kawasaki free energy:
when `u, φ, v, ψ` are `C²` and `L`-periodic with `-ψ_xx = φ`, the directional derivative at `0`
equals `spatialInner L (ohtaKawasakiChemPot γ u v) φ`. -/
theorem hasDerivAt_ohtaKawasakiEnergy {L γ : ℝ} {u φ v ψ : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ) (hv : ContDiff ℝ 2 v) (hψ : ContDiff ℝ 2 ψ)
    (hu_per : Function.Periodic u L) (hφ_per : Function.Periodic φ L)
    (hv_per : Function.Periodic v L) (hψ_per : Function.Periodic ψ L)
    (hpoiss : ∀ x, -iteratedDeriv 2 ψ x = φ x) :
    HasDerivAt
      (fun s : ℝ ↦ ohtaKawasakiEnergy L γ (fun x ↦ u x + s * φ x) (fun x ↦ v x + s * ψ x))
      (spatialInner L (ohtaKawasakiChemPot γ u v) φ) 0 := by
  simpa using hasDerivAt_ohtaKawasakiEnergy_jet (γ := γ)
    (VariationalJet1.affine hu hφ hu_per hφ_per)
    (VariationalJet1.affine hv hψ hv_per hψ_per) hpoiss

private lemma contDiff_ohtaKawasakiChemPot {γ : ℝ} {u v : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) : ContDiff ℝ 2 (ohtaKawasakiChemPot γ u v) := by
  have htop : ContDiff ℝ ∞ (ohtaKawasakiChemPot γ u v) := by
    unfold ohtaKawasakiChemPot
    have h2 : ContDiff ℝ ∞ (iteratedDeriv 2 u) := by
      rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv 2 hu
    fun_prop
  exact htop.of_le (by simp)

private lemma periodic_ohtaKawasakiChemPot {L γ : ℝ} {u v : ℝ → ℝ}
    (hu_per : Function.Periodic u L) (hv_per : Function.Periodic v L) :
    Function.Periodic (ohtaKawasakiChemPot γ u v) L := fun x ↦ by
  simp only [ohtaKawasakiChemPot, hu_per x, hv_per x, periodic_iteratedDeriv 2 hu_per x]

/-- Smooth periodic solutions of the Ohta--Kawasaki system (`u_t = μ_xx`, `-v_xx = u - m`)
dissipate free energy at the exact rate
`-spatialNormSq L (deriv (ohtaKawasakiChemPot γ (u t) (v t)))`. -/
theorem hasDerivAt_ohtaKawasakiEnergy_along_pde {L γ m : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (hv : ContDiff ℝ ∞ (Function.uncurry v))
    (hu_per : ∀ t, Function.Periodic (u t) L) (hv_per : ∀ t, Function.Periodic (v t) L)
    (hpoiss : ∀ t x, -iteratedDeriv 2 (v t) x = u t x - m)
    (hpde : ∀ t x, deriv (fun s ↦ u s x) t =
      iteratedDeriv 2 (ohtaKawasakiChemPot γ (u t) (v t)) x) (t : ℝ) :
    HasDerivAt (fun s ↦ ohtaKawasakiEnergy L γ (u s) (v s))
      (-spatialNormSq L (deriv (ohtaKawasakiChemPot γ (u t) (v t)))) t := by
  have hvt_poiss : ∀ x, -iteratedDeriv 2 (fun y ↦ deriv (fun s ↦ v s y) t) x =
      deriv (fun s ↦ u s x) t := fun x ↦ by
    have hd_lhs := HasDerivAt.fun_neg (hasDerivAt_iteratedDeriv_time_slice 2 hv t x)
    rw [funext fun s ↦ hpoiss s x] at hd_lhs
    exact hd_lhs.unique ((hasDerivAt_time_slice hu t x).sub_const m)
  have hd := hasDerivAt_ohtaKawasakiEnergy_jet (γ := γ)
    (VariationalJet1.time hu hu_per t) (VariationalJet1.time hv hv_per t) hvt_poiss
  rw [funext (hpde t), spatialInner_iteratedDeriv_two_self
    (contDiff_ohtaKawasakiChemPot (contDiff_slice_of_uncurry hu t) (contDiff_slice_of_uncurry hv t))
    (periodic_ohtaKawasakiChemPot (hu_per t) (hv_per t))] at hd
  exact hd

/-- Non-positivity `deriv (E ∘ u) t ≤ 0` of the Ohta--Kawasaki energy dissipation rate (`0 ≤ L`). -/
theorem deriv_ohtaKawasakiEnergy_along_pde_nonpos {L γ m : ℝ} (hL : 0 ≤ L) {u v : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (hv : ContDiff ℝ ∞ (Function.uncurry v))
    (hu_per : ∀ t, Function.Periodic (u t) L) (hv_per : ∀ t, Function.Periodic (v t) L)
    (hpoiss : ∀ t x, -iteratedDeriv 2 (v t) x = u t x - m)
    (hpde : ∀ t x, deriv (fun s ↦ u s x) t =
      iteratedDeriv 2 (ohtaKawasakiChemPot γ (u t) (v t)) x) (t : ℝ) :
    deriv (fun s ↦ ohtaKawasakiEnergy L γ (u s) (v s)) t ≤ 0 := by
  rw [(hasDerivAt_ohtaKawasakiEnergy_along_pde hu hv hu_per hv_per hpoiss hpde t).deriv]
  exact neg_nonpos.mpr (spatialNormSq_nonneg hL _)

/-- Exact mass conservation `d/dt spatialMean L (u t) = 0` along smooth periodic solutions of the
Ohta--Kawasaki equation. -/
theorem hasDerivAt_spatialMean_ohtaKawasaki_pde {L γ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (hv : ContDiff ℝ ∞ (Function.uncurry v))
    (hu_per : ∀ t, Function.Periodic (u t) L) (hv_per : ∀ t, Function.Periodic (v t) L)
    (hpde : ∀ t x, deriv (fun s ↦ u s x) t =
      iteratedDeriv 2 (ohtaKawasakiChemPot γ (u t) (v t)) x) (t : ℝ) :
    HasDerivAt (fun s ↦ spatialMean L (u s)) 0 t :=
  hasDerivAt_spatialMean_along_periodic_laplacian L hu
    (fun s ↦ contDiff_ohtaKawasakiChemPot (contDiff_slice_of_uncurry hu s)
      (contDiff_slice_of_uncurry hv s))
    (fun s ↦ periodic_ohtaKawasakiChemPot (hu_per s) (hv_per s)) hpde t

/-! ### 5. Model 3 — Phase--Field Crystal Equation -/

/-- Swift--Hohenberg pattern-forming operator `(Δ + 1) u = u_xx + u`. -/
noncomputable def swiftHohenbergOp (u : ℝ → ℝ) (x : ℝ) : ℝ := iteratedDeriv 2 u x + u x

theorem swiftHohenbergOp_def (u : ℝ → ℝ) (x : ℝ) :
    swiftHohenbergOp u x = iteratedDeriv 2 u x + u x := rfl

@[simp, grind =]
theorem swiftHohenbergOp_zero_fun (x : ℝ) : swiftHohenbergOp (fun _ ↦ 0) x = 0 := by
  simp [swiftHohenbergOp]

/-- Phase--Field Crystal free energy
`(1 / 2) * spatialNormSq L (swiftHohenbergOp u) + spatialMean L (fun x ↦ pfcPotential β (u x))`. -/
noncomputable def pfcEnergy (L β : ℝ) (u : ℝ → ℝ) : ℝ :=
  (1 / 2) * spatialNormSq L (swiftHohenbergOp u) + spatialMean L (fun x ↦ pfcPotential β (u x))

theorem pfcEnergy_def (L β : ℝ) (u : ℝ → ℝ) :
    pfcEnergy L β u =
      (1 / 2) * spatialNormSq L (swiftHohenbergOp u) +
        spatialMean L (fun x ↦ pfcPotential β (u x)) := rfl

/-- Phase--Field Crystal chemical potential `μ = u_xxxx + 2 * u_xx + u + (u ^ 3 - β * u)`. -/
noncomputable def pfcChemPot (β : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 4 u x + 2 * iteratedDeriv 2 u x + u x + ((u x) ^ 3 - β * u x)

theorem pfcChemPot_def (β : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    pfcChemPot β u x =
      iteratedDeriv 4 u x + 2 * iteratedDeriv 2 u x + u x + ((u x) ^ 3 - β * u x) := rfl

/-- SAV nonlinear positivity `0 < spatialMean L (fun x ↦ pfcPotential β (u x)) + C` for `0 ≤ L`
and `0 < C`. -/
theorem pfcNonlinearEnergy_add_pos {L C : ℝ} (hL : 0 ≤ L) (hC : 0 < C) (β : ℝ) (u : ℝ → ℝ) :
    0 < spatialMean L (fun x ↦ pfcPotential β (u x)) + C := by
  have hnn : 0 ≤ spatialMean L (fun x ↦ pfcPotential β (u x)) :=
    mul_nonneg (inv_nonneg.mpr hL)
      (intervalIntegral.integral_nonneg hL fun x _ ↦ pfcPotential_nonneg β (u x))
  linarith

private lemma spatialInner_swiftHohenbergOp {L : ℝ} {u φ : ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hφ : ContDiff ℝ 4 φ)
    (hu_per : Function.Periodic u L) (hφ_per : Function.Periodic φ L) :
    spatialInner L (swiftHohenbergOp u) (swiftHohenbergOp φ) =
      spatialInner L (fun x ↦ iteratedDeriv 4 u x + 2 * iteratedDeriv 2 u x + u x) φ := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have hu2_c := hu2.continuous_iteratedDeriv 2 le_rfl
  have hφ2_c := hφ2.continuous_iteratedDeriv 2 le_rfl
  have hu4_c := hu.continuous_iteratedDeriv 4 le_rfl
  have h1 := spatialInner_add_left L (iteratedDeriv 2 u) u (swiftHohenbergOp φ)
    hu2_c hu.continuous (hφ2_c.add hφ.continuous)
  have h2 : spatialInner L (iteratedDeriv 2 u) (swiftHohenbergOp φ) =
      spatialInner L (iteratedDeriv 2 u) (iteratedDeriv 2 φ) +
        spatialInner L (iteratedDeriv 2 u) φ := by
    rw [spatialInner_comm L (iteratedDeriv 2 u) (swiftHohenbergOp φ)]
    change spatialInner L (fun x ↦ iteratedDeriv 2 φ x + φ x) (iteratedDeriv 2 u) = _
    rw [spatialInner_add_left L (iteratedDeriv 2 φ) φ (iteratedDeriv 2 u) hφ2_c hφ.continuous hu2_c,
      spatialInner_comm L (iteratedDeriv 2 φ), spatialInner_comm L φ]
  have h3 : spatialInner L u (swiftHohenbergOp φ) =
      spatialInner L u (iteratedDeriv 2 φ) + spatialInner L u φ := by
    rw [spatialInner_comm L u (swiftHohenbergOp φ)]
    change spatialInner L (fun x ↦ iteratedDeriv 2 φ x + φ x) u = _
    rw [spatialInner_add_left L (iteratedDeriv 2 φ) φ u hφ2_c hφ.continuous hu.continuous,
      spatialInner_comm L (iteratedDeriv 2 φ), spatialInner_comm L φ]
  have h4 := spatialInner_iteratedDeriv_four hu hφ hu_per hφ_per
  have h4s := spatialInner_iteratedDeriv_four_symm hu hφ hu_per hφ_per
  have h2s := spatialInner_iteratedDeriv_two_symm hu2 hφ2 hu_per hφ_per
  change spatialInner L (fun x ↦ iteratedDeriv 2 u x + u x) (swiftHohenbergOp φ) = _
  rw [h1, h2, h3,
    spatialInner_add_left L (fun x ↦ iteratedDeriv 4 u x + 2 * iteratedDeriv 2 u x) u φ
      (hu4_c.add (continuous_const.mul hu2_c)) hu.continuous hφ.continuous,
    spatialInner_add_left L (iteratedDeriv 4 u) (fun x ↦ 2 * iteratedDeriv 2 u x) φ
      hu4_c (continuous_const.mul hu2_c) hφ.continuous,
    spatialInner_smul_left, ← h4s, h4, h2s]; ring

private lemma hasDerivAt_pfcEnergy_jet {L β s₀ : ℝ} {U U' Ux' U2x' : ℝ → ℝ → ℝ}
    (hj : VariationalJet2 L U U' Ux' U2x' s₀) :
    HasDerivAt (fun s ↦ pfcEnergy L β (U s))
      (spatialInner L (pfcChemPot β (U s₀)) (U' s₀)) s₀ := by
  have hd_sh := (hasDerivAt_spatialNormSq_curve L s₀
    (W := fun s x ↦ swiftHohenbergOp (U s) x) (W' := fun s x ↦ U2x' s x + U' s x)
    (Continuous.fun_add hj.cont_U2x hj.jet1.cont_U)
    (Continuous.fun_add hj.cont_U2x' hj.jet1.cont_U')
    (fun s x ↦ HasDerivAt.fun_add (hj.deriv_U2x s x) (hj.jet1.deriv_U s x))).const_mul (1 / 2)
  have hd_nl := hasDerivAt_spatialMean_comp_curve L s₀
    ((contDiff_pfcPotential β).of_le (by simp)) hj.jet1.cont_U hj.jet1.cont_U' hj.jet1.deriv_U
  refine (HasDerivAt.fun_add hd_sh hd_nl).congr_deriv ?_
  have hsh_eq : (fun x ↦ U2x' s₀ x + U' s₀ x) = swiftHohenbergOp (U' s₀) := by
    ext x; simp [swiftHohenbergOp, hj.u2x'_eq]
  have hc_lin : Continuous (fun x ↦ iteratedDeriv 4 (U s₀) x +
      2 * iteratedDeriv 2 (U s₀) x + U s₀ x) := by
    have h4c := hj.reg4_u0.continuous_iteratedDeriv 4 le_rfl
    have h2c := hj.jet1.reg_u0.continuous_iteratedDeriv 2 le_rfl
    have h0c := hj.jet1.reg_u0.continuous
    fun_prop
  have hc_nl : Continuous (fun x ↦ (U s₀ x) ^ 3 - β * U s₀ x) := by
    have h0c := hj.jet1.reg_u0.continuous; fun_prop
  unfold pfcChemPot
  rw [hsh_eq, funext fun x ↦ deriv_pfcPotential β (U s₀ x),
    spatialInner_swiftHohenbergOp hj.reg4_u0 hj.reg4_φ0 hj.jet1.per_u0 hj.jet1.per_φ0,
    spatialInner_add_left L
      (fun x ↦ iteratedDeriv 4 (U s₀) x + 2 * iteratedDeriv 2 (U s₀) x + U s₀ x)
      (fun x ↦ (U s₀ x) ^ 3 - β * U s₀ x) (U' s₀) hc_lin hc_nl hj.jet1.reg_φ0.continuous]; ring

/-- Exact Gateaux variational derivative of the Phase--Field Crystal free energy:
for `C⁴` `L`-periodic profiles `u, φ`, the directional derivative at `0` equals
`spatialInner L (pfcChemPot β u) φ`. -/
theorem hasDerivAt_pfcEnergy {L β : ℝ} {u φ : ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hφ : ContDiff ℝ 4 φ)
    (hu_per : Function.Periodic u L) (hφ_per : Function.Periodic φ L) :
    HasDerivAt (fun s : ℝ ↦ pfcEnergy L β (fun x ↦ u x + s * φ x))
      (spatialInner L (pfcChemPot β u) φ) 0 := by
  simpa using hasDerivAt_pfcEnergy_jet (β := β) (VariationalJet2.affine hu hφ hu_per hφ_per)

private lemma contDiff_pfcChemPot {β : ℝ} {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ 2 (pfcChemPot β w) := by
  have htop : ContDiff ℝ ∞ (pfcChemPot β w) := by
    unfold pfcChemPot
    have h4 : ContDiff ℝ ∞ (iteratedDeriv 4 w) := by
      rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv 4 hw
    have h2 : ContDiff ℝ ∞ (iteratedDeriv 2 w) := by
      rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv 2 hw
    fun_prop
  exact htop.of_le (by simp)

private lemma periodic_pfcChemPot {L β : ℝ} {w : ℝ → ℝ}
    (hper : Function.Periodic w L) : Function.Periodic (pfcChemPot β w) L := fun x ↦ by
  simp only [pfcChemPot, hper x, periodic_iteratedDeriv 2 hper x, periodic_iteratedDeriv 4 hper x]

/-- Smooth periodic solutions of the Phase--Field Crystal equation (`u_t = (pfcChemPot β u)_xx`)
dissipate free energy at the exact rate `-spatialNormSq L (deriv (pfcChemPot β (u t)))`. -/
theorem hasDerivAt_pfcEnergy_along_pde {L β : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (hper : ∀ t, Function.Periodic (u t) L)
    (hpde : ∀ t x, deriv (fun s ↦ u s x) t = iteratedDeriv 2 (pfcChemPot β (u t)) x)
    (t : ℝ) : HasDerivAt (fun s ↦ pfcEnergy L β (u s))
      (-spatialNormSq L (deriv (pfcChemPot β (u t)))) t := by
  have hd := hasDerivAt_pfcEnergy_jet (β := β) (VariationalJet2.time hu hper t)
  rw [funext (hpde t), spatialInner_iteratedDeriv_two_self
    (contDiff_pfcChemPot (contDiff_slice_of_uncurry hu t))
    (periodic_pfcChemPot (hper t))] at hd
  exact hd

/-- Non-positivity `deriv (E ∘ u) t ≤ 0` of the Phase--Field Crystal energy dissipation rate
(`0 ≤ L`). -/
theorem deriv_pfcEnergy_along_pde_nonpos {L β : ℝ} (hL : 0 ≤ L) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (hper : ∀ t, Function.Periodic (u t) L)
    (hpde : ∀ t x, deriv (fun s ↦ u s x) t = iteratedDeriv 2 (pfcChemPot β (u t)) x)
    (t : ℝ) : deriv (fun s ↦ pfcEnergy L β (u s)) t ≤ 0 := by
  rw [(hasDerivAt_pfcEnergy_along_pde hu hper hpde t).deriv]
  exact neg_nonpos.mpr (spatialNormSq_nonneg hL _)

/-- Exact mass conservation `d/dt spatialMean L (u t) = 0` along smooth periodic solutions of the
Phase--Field Crystal equation. -/
theorem hasDerivAt_spatialMean_pfc_pde {L β : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (hper : ∀ t, Function.Periodic (u t) L)
    (hpde : ∀ t x, deriv (fun s ↦ u s x) t = iteratedDeriv 2 (pfcChemPot β (u t)) x)
    (t : ℝ) : HasDerivAt (fun s ↦ spatialMean L (u s)) 0 t :=
  hasDerivAt_spatialMean_along_periodic_laplacian L hu
    (fun s ↦ contDiff_pfcChemPot (contDiff_slice_of_uncurry hu s))
    (fun s ↦ periodic_pfcChemPot (hper s)) hpde t

/-! ### 6. Model 4 — Functionalized Cahn--Hilliard Equation -/

/-- Linear biharmonic/gradient free energy of the Functionalized Cahn--Hilliard model:
`(1 / 2) * spatialNormSq L (fun x ↦ ε ^ 2 * u_xx) - (1 + η / 2) * ε ^ 2 * spatialNormSq L u_x`. -/
noncomputable def fchLinearEnergy (L ε η : ℝ) (u : ℝ → ℝ) : ℝ :=
  (1 / 2) * spatialNormSq L (fun x ↦ ε ^ 2 * iteratedDeriv 2 u x) -
    (1 + η / 2) * ε ^ 2 * spatialNormSq L (deriv u)

theorem fchLinearEnergy_def (L ε η : ℝ) (u : ℝ → ℝ) :
    fchLinearEnergy L ε η u =
      (1 / 2) * spatialNormSq L (fun x ↦ ε ^ 2 * iteratedDeriv 2 u x) -
        (1 + η / 2) * ε ^ 2 * spatialNormSq L (deriv u) := rfl

/-- Gradient-coupled nonlinear free energy `W(u)` of the Functionalized Cahn--Hilliard model:
`L⁻¹ * ∫ x in 0..L, (3 * ε ^ 2 * u ^ 2 * u_x ^ 2 + (1 / 2) * (F'(u)) ^ 2 - η * F(u))`. -/
noncomputable def fchNonlinearEnergy (L ε η : ℝ) (F u : ℝ → ℝ) : ℝ :=
  L⁻¹ * ∫ x in 0..L,
    (3 * ε ^ 2 * (u x) ^ 2 * (deriv u x) ^ 2 + (1 / 2) * (deriv F (u x)) ^ 2 - η * F (u x))

theorem fchNonlinearEnergy_def (L ε η : ℝ) (F u : ℝ → ℝ) :
    fchNonlinearEnergy L ε η F u =
      L⁻¹ * ∫ x in 0..L,
        (3 * ε ^ 2 * (u x) ^ 2 * (deriv u x) ^ 2 + (1 / 2) * (deriv F (u x)) ^ 2 -
          η * F (u x)) := rfl

/-- Total Functionalized Cahn--Hilliard free energy
`fchLinearEnergy L ε η u + fchNonlinearEnergy L ε η F u`. -/
noncomputable def fchEnergy (L ε η : ℝ) (F u : ℝ → ℝ) : ℝ :=
  fchLinearEnergy L ε η u + fchNonlinearEnergy L ε η F u

theorem fchEnergy_def (L ε η : ℝ) (F u : ℝ → ℝ) :
    fchEnergy L ε η F u = fchLinearEnergy L ε η u + fchNonlinearEnergy L ε η F u := rfl

/-- Variational derivative `δW / δu` of `fchNonlinearEnergy`:
`-6 * ε ^ 2 * (u * u_x ^ 2 + u ^ 2 * u_xx) + F'(u) * F''(u) - η * F'(u)`. -/
noncomputable def fchNonlinearVarDeriv (ε η : ℝ) (F u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -6 * ε ^ 2 * (u x * (deriv u x) ^ 2 + (u x) ^ 2 * iteratedDeriv 2 u x) +
    deriv F (u x) * iteratedDeriv 2 F (u x) - η * deriv F (u x)

theorem fchNonlinearVarDeriv_def (ε η : ℝ) (F u : ℝ → ℝ) (x : ℝ) :
    fchNonlinearVarDeriv ε η F u x =
      -6 * ε ^ 2 * (u x * (deriv u x) ^ 2 + (u x) ^ 2 * iteratedDeriv 2 u x) +
        deriv F (u x) * iteratedDeriv 2 F (u x) - η * deriv F (u x) := rfl

/-- Chemical potential `μ = ε ^ 4 * u_xxxx + (2 + η) * ε ^ 2 * u_xx + fchNonlinearVarDeriv`
of the Functionalized Cahn--Hilliard free energy. -/
noncomputable def fchChemPot (ε η : ℝ) (F u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ε ^ 4 * iteratedDeriv 4 u x + (2 + η) * ε ^ 2 * iteratedDeriv 2 u x +
    fchNonlinearVarDeriv ε η F u x

theorem fchChemPot_def (ε η : ℝ) (F u : ℝ → ℝ) (x : ℝ) :
    fchChemPot ε η F u x =
      ε ^ 4 * iteratedDeriv 4 u x + (2 + η) * ε ^ 2 * iteratedDeriv 2 u x +
        fchNonlinearVarDeriv ε η F u x := rfl

private lemma fch_coupling_ibp {L : ℝ} {u φ : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 1 φ)
    (hu_per : Function.Periodic u L) (hφ_per : Function.Periodic φ L) :
    spatialInner L (fun x ↦ (u x) ^ 2 * deriv u x) (deriv φ) =
      -spatialInner L (fun x ↦ 2 * u x * (deriv u x) ^ 2 + (u x) ^ 2 * iteratedDeriv 2 u x) φ := by
  let g : ℝ → ℝ := fun x ↦ (u x) ^ 2 * deriv u x
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hdu1 : ContDiff ℝ 1 (deriv u) := hu.deriv'
  have hg_per : Function.Periodic g L :=
    (hu_per.comp fun z : ℝ ↦ z ^ 2).mul (periodic_deriv hu_per)
  have hibp := periodic_ibp_aux ((hu1.pow 2).mul hdu1) hφ hg_per hφ_per
  have hdg : deriv g = fun x ↦ 2 * u x * (deriv u x) ^ 2 + (u x) ^ 2 * iteratedDeriv 2 u x := by
    ext x
    have hdu_at := (hu1.differentiable one_ne_zero x).hasDerivAt
    have hd2u_at : HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hdu1.differentiable one_ne_zero x).hasDerivAt
    have hu_sq : HasDerivAt (fun y ↦ (u y) ^ 2) (2 * u x * deriv u x) x := by
      convert HasDerivAt.fun_pow hdu_at 2 using 1; ring
    convert (HasDerivAt.fun_mul hu_sq hd2u_at).deriv using 1; ring
  unfold spatialInner
  change L⁻¹ * ∫ x in 0..L, g x * deriv φ x = _
  rw [hibp, hdg, mul_neg]

private lemma hasDerivAt_fchNonlinearEnergy_jet {L ε η s₀ : ℝ} {F : ℝ → ℝ}
    {U U' Ux' : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 3 F) (hj : VariationalJet1 L U U' Ux' s₀) :
    HasDerivAt (fun s ↦ fchNonlinearEnergy L ε η F (U s))
      (spatialInner L (fchNonlinearVarDeriv ε η F (U s₀)) (U' s₀)) s₀ := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hdF1 : ContDiff ℝ 1 (deriv F) :=
    ((show ContDiff ℝ (2 + 1) F from hF).deriv').of_le (by norm_num)
  have hd2F_c : Continuous (iteratedDeriv 2 F) := hF.continuous_iteratedDeriv 2 (by norm_num)
  let Φ : ℝ → ℝ → ℝ := fun s x ↦
    3 * ε ^ 2 * (U s x) ^ 2 * (deriv (U s) x) ^ 2 +
      (1 / 2) * (deriv F (U s x)) ^ 2 - η * F (U s x)
  let Φ' : ℝ → ℝ → ℝ := fun s x ↦
    6 * ε ^ 2 * (U s x * (deriv (U s) x) ^ 2 * U' s x +
      (U s x) ^ 2 * deriv (U s) x * Ux' s x) +
      (deriv F (U s x) * iteratedDeriv 2 F (U s x) - η * deriv F (U s x)) * U' s x
  have hΦ_cont : ∀ s, Continuous (Φ s) := fun s ↦ by
    have hus : Continuous (U s) := hj.cont_U.comp (continuous_const.prodMk continuous_id)
    have huxs : Continuous (deriv (U s)) := hj.cont_Ux.comp (continuous_const.prodMk continuous_id)
    have hdFs := hdF1.continuous.comp hus; have hFs := hF1.continuous.comp hus
    fun_prop
  have hΦ'_cont : Continuous (Function.uncurry Φ') := by
    have hdF_u := hdF1.continuous.comp hj.cont_U; have hd2F_u := hd2F_c.comp hj.cont_U
    have hU := hj.cont_U; have hU' := hj.cont_U'; have hUx := hj.cont_Ux; have hUx' := hj.cont_Ux'
    change Continuous (fun p : ℝ × ℝ ↦
      6 * ε ^ 2 * (Function.uncurry U p * (Function.uncurry (fun s x ↦ deriv (U s) x) p) ^ 2 *
        Function.uncurry U' p + (Function.uncurry U p) ^ 2 *
        Function.uncurry (fun s x ↦ deriv (U s) x) p * Function.uncurry Ux' p) +
      ((deriv F ∘ Function.uncurry U) p * (iteratedDeriv 2 F ∘ Function.uncurry U) p -
        η * (deriv F ∘ Function.uncurry U) p) * Function.uncurry U' p)
    fun_prop
  have hdΦ : ∀ s x, HasDerivAt (fun r ↦ Φ r x) (Φ' s x) s := fun s x ↦ by
    have hu2_at : HasDerivAt (fun r ↦ (U r x) ^ 2) (2 * U s x * U' s x) s := by
      convert HasDerivAt.fun_pow (hj.deriv_U s x) 2 using 1; ring
    have hux2_at : HasDerivAt (fun r ↦ (deriv (U r) x) ^ 2)
        (2 * deriv (U s) x * Ux' s x) s := by
      convert HasDerivAt.fun_pow (hj.deriv_Ux s x) 2 using 1; ring
    have h1_at := HasDerivAt.fun_mul (hu2_at.const_mul (3 * ε ^ 2)) hux2_at
    have hdF_at : HasDerivAt (deriv F) (iteratedDeriv 2 F (U s x)) (U s x) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hdF1.differentiable one_ne_zero (U s x)).hasDerivAt
    have hdF_comp : HasDerivAt (fun r ↦ deriv F (U r x))
        (iteratedDeriv 2 F (U s x) * U' s x) s :=
      HasDerivAt.comp (h₂ := deriv F) s hdF_at (hj.deriv_U s x)
    have h2_at := (HasDerivAt.fun_pow hdF_comp 2).const_mul (1 / 2 : ℝ)
    have hF_comp : HasDerivAt (fun r ↦ F (U r x)) (deriv F (U s x) * U' s x) s :=
      HasDerivAt.comp (h₂ := F) s (hF1.differentiable one_ne_zero (U s x)).hasDerivAt
        (hj.deriv_U s x)
    refine (HasDerivAt.fun_sub (HasDerivAt.fun_add h1_at h2_at)
      (hF_comp.const_mul η)).congr_deriv ?_
    simp only [Φ']; ring
  refine (hasDerivAt_spatialMean_curve L s₀ hΦ_cont hΦ'_cont hdΦ).congr_deriv ?_
  let u0 := U s₀; let φ0 := U' s₀
  have hu0_1 : ContDiff ℝ 1 u0 := hj.reg_u0.of_le (by norm_num)
  have hφ0_1 : ContDiff ℝ 1 φ0 := hj.reg_φ0.of_le (by norm_num)
  have hc_a : Continuous (fun x ↦ u0 x * (deriv u0 x) ^ 2) :=
    hj.reg_u0.continuous.mul (hu0_1.continuous_deriv_one.pow 2)
  have hc_b : Continuous (fun x ↦ (u0 x) ^ 2 * deriv u0 x) :=
    (hj.reg_u0.continuous.pow 2).mul hu0_1.continuous_deriv_one
  have hc_pot : Continuous (fun x ↦
      deriv F (u0 x) * iteratedDeriv 2 F (u0 x) - η * deriv F (u0 x)) := by
    have hdF_c := hdF1.continuous.comp hj.reg_u0.continuous
    have hd2F_u := hd2F_c.comp hj.reg_u0.continuous
    fun_prop
  have hint_split : L⁻¹ * ∫ x in 0..L, Φ' s₀ x =
      6 * ε ^ 2 * spatialInner L (fun x ↦ u0 x * (deriv u0 x) ^ 2) φ0 +
        6 * ε ^ 2 * spatialInner L (fun x ↦ (u0 x) ^ 2 * deriv u0 x) (deriv φ0) +
        spatialInner L
          (fun x ↦ deriv F (u0 x) * iteratedDeriv 2 F (u0 x) - η * deriv F (u0 x)) φ0 := by
    have hs1 := spatialInner_add_left L
      (fun x ↦ 6 * ε ^ 2 * (u0 x * (deriv u0 x) ^ 2 * φ0 x) +
        6 * ε ^ 2 * ((u0 x) ^ 2 * deriv u0 x * deriv φ0 x))
      (fun x ↦ (deriv F (u0 x) * iteratedDeriv 2 F (u0 x) - η * deriv F (u0 x)) * φ0 x) (fun _ ↦ 1)
      ((continuous_const.mul (hc_a.mul hφ0_1.continuous)).add
        (continuous_const.mul (hc_b.mul hφ0_1.continuous_deriv_one)))
      (hc_pot.mul hφ0_1.continuous) continuous_const
    have hs2 := spatialInner_add_left L (fun x ↦ 6 * ε ^ 2 * (u0 x * (deriv u0 x) ^ 2 * φ0 x))
      (fun x ↦ 6 * ε ^ 2 * ((u0 x) ^ 2 * deriv u0 x * deriv φ0 x)) (fun _ ↦ 1)
      (continuous_const.mul (hc_a.mul hφ0_1.continuous))
      (continuous_const.mul (hc_b.mul hφ0_1.continuous_deriv_one)) continuous_const
    have hm1 := spatialInner_smul_left L (6 * ε ^ 2)
      (fun x ↦ u0 x * (deriv u0 x) ^ 2 * φ0 x) (fun _ ↦ 1)
    have hm2 := spatialInner_smul_left L (6 * ε ^ 2)
      (fun x ↦ (u0 x) ^ 2 * deriv u0 x * deriv φ0 x) (fun _ ↦ 1)
    unfold spatialInner at hs1 hs2 hm1 hm2 ⊢
    simp only [mul_one] at hs1 hs2 hm1 hm2
    rw [show Φ' s₀ = fun x ↦ (6 * ε ^ 2 * (u0 x * (deriv u0 x) ^ 2 * φ0 x) +
      6 * ε ^ 2 * ((u0 x) ^ 2 * deriv u0 x * deriv φ0 x)) +
      (deriv F (u0 x) * iteratedDeriv 2 F (u0 x) - η * deriv F (u0 x)) * φ0 x from
      funext fun x ↦ by simp only [Φ', u0, φ0, hj.ux'_eq]; ring]
    linarith
  have hvar_eq : fchNonlinearVarDeriv ε η F u0 = fun x ↦
      -6 * ε ^ 2 * (2 * u0 x * (deriv u0 x) ^ 2 + (u0 x) ^ 2 * iteratedDeriv 2 u0 x) +
        6 * ε ^ 2 * (u0 x * (deriv u0 x) ^ 2) +
        (deriv F (u0 x) * iteratedDeriv 2 F (u0 x) - η * deriv F (u0 x)) := by
    ext x; simp only [fchNonlinearVarDeriv]; ring
  have hc_ibp : Continuous (fun x ↦ 2 * u0 x * (deriv u0 x) ^ 2 +
      (u0 x) ^ 2 * iteratedDeriv 2 u0 x) := by
    have hu_c := hj.reg_u0.continuous; have hdu_c := hu0_1.continuous_deriv_one
    have hu2_c := hj.reg_u0.continuous_iteratedDeriv 2 le_rfl
    fun_prop
  change L⁻¹ * ∫ x in 0..L, Φ' s₀ x = spatialInner L (fchNonlinearVarDeriv ε η F u0) φ0
  rw [hint_split, fch_coupling_ibp hj.reg_u0 hφ0_1 hj.per_u0 hj.per_φ0, hvar_eq,
    spatialInner_add_left L
      (fun x ↦ -6 * ε ^ 2 * (2 * u0 x * (deriv u0 x) ^ 2 + (u0 x) ^ 2 * iteratedDeriv 2 u0 x) +
        6 * ε ^ 2 * (u0 x * (deriv u0 x) ^ 2))
      (fun x ↦ deriv F (u0 x) * iteratedDeriv 2 F (u0 x) - η * deriv F (u0 x)) φ0
      ((continuous_const.mul hc_ibp).add (continuous_const.mul hc_a)) hc_pot hφ0_1.continuous,
    spatialInner_add_left L
      (fun x ↦ -6 * ε ^ 2 * (2 * u0 x * (deriv u0 x) ^ 2 + (u0 x) ^ 2 * iteratedDeriv 2 u0 x))
      (fun x ↦ 6 * ε ^ 2 * (u0 x * (deriv u0 x) ^ 2)) φ0
      (continuous_const.mul hc_ibp) (continuous_const.mul hc_a) hφ0_1.continuous,
    spatialInner_smul_left, spatialInner_smul_left]
  ring

private lemma hasDerivAt_fchEnergy_jet {L ε η s₀ : ℝ} {F : ℝ → ℝ}
    {U U' Ux' U2x' : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 3 F)
    (hj : VariationalJet2 L U U' Ux' U2x' s₀) :
    HasDerivAt (fun s ↦ fchEnergy L ε η F (U s))
      (spatialInner L (fchChemPot ε η F (U s₀)) (U' s₀)) s₀ := by
  have hd_b := (hasDerivAt_spatialNormSq_curve L s₀
    (W := fun s x ↦ ε ^ 2 * iteratedDeriv 2 (U s) x) (W' := fun s x ↦ ε ^ 2 * U2x' s x)
    (Continuous.fun_mul continuous_const hj.cont_U2x)
    (Continuous.fun_mul continuous_const hj.cont_U2x')
    (fun s x ↦ (hj.deriv_U2x s x).const_mul (ε ^ 2))).const_mul (1 / 2)
  have hd_g := (hasDerivAt_spatialNormSq_curve L s₀
    hj.jet1.cont_Ux hj.jet1.cont_Ux' hj.jet1.deriv_Ux).const_mul ((1 + η / 2) * ε ^ 2)
  have hd_nl := hasDerivAt_fchNonlinearEnergy_jet (ε := ε) (η := η) hF hj.jet1
  refine (HasDerivAt.fun_add (HasDerivAt.fun_sub hd_b hd_g) hd_nl).congr_deriv ?_
  have h4 := spatialInner_iteratedDeriv_four hj.reg4_u0 hj.reg4_φ0 hj.jet1.per_u0 hj.jet1.per_φ0
  have h4s := spatialInner_iteratedDeriv_four_symm hj.reg4_u0 hj.reg4_φ0
    hj.jet1.per_u0 hj.jet1.per_φ0
  have h2 := spatialInner_iteratedDeriv_two hj.jet1.reg_u0 hj.jet1.reg_φ0
    hj.jet1.per_u0 hj.jet1.per_φ0
  have h2s := spatialInner_iteratedDeriv_two_symm hj.jet1.reg_u0 hj.jet1.reg_φ0
    hj.jet1.per_u0 hj.jet1.per_φ0
  have h_eps : spatialInner L (fun x ↦ ε ^ 2 * iteratedDeriv 2 (U s₀) x)
      (fun x ↦ ε ^ 2 * iteratedDeriv 2 (U' s₀) x) =
      ε ^ 4 * spatialInner L (iteratedDeriv 2 (U s₀)) (iteratedDeriv 2 (U' s₀)) := by
    rw [spatialInner_smul_left, spatialInner_comm L (iteratedDeriv 2 (U s₀)),
      spatialInner_smul_left, spatialInner_comm L (iteratedDeriv 2 (U' s₀))]; ring
  have hc_l1 : Continuous (fun x ↦ ε ^ 4 * iteratedDeriv 4 (U s₀) x) :=
    continuous_const.mul (hj.reg4_u0.continuous_iteratedDeriv 4 le_rfl)
  have hc_l2 : Continuous (fun x ↦ (2 + η) * ε ^ 2 * iteratedDeriv 2 (U s₀) x) :=
    continuous_const.mul (hj.jet1.reg_u0.continuous_iteratedDeriv 2 le_rfl)
  have hc_nl : Continuous (fchNonlinearVarDeriv ε η F (U s₀)) := by
    unfold fchNonlinearVarDeriv
    have hu_c := hj.jet1.reg_u0.continuous
    have hdu_c := (hj.jet1.reg_u0.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).continuous_deriv_one
    have hu2_c := hj.jet1.reg_u0.continuous_iteratedDeriv 2 le_rfl
    have hdF_c := (hF.continuous_deriv (by norm_num)).comp hu_c
    have hd2F_c := (hF.continuous_iteratedDeriv 2 (by norm_num)).comp hu_c
    fun_prop
  unfold fchChemPot
  rw [hj.jet1.ux'_eq, hj.u2x'_eq, h_eps,
    spatialInner_add_left L
      (fun x ↦ ε ^ 4 * iteratedDeriv 4 (U s₀) x + (2 + η) * ε ^ 2 * iteratedDeriv 2 (U s₀) x)
      (fchNonlinearVarDeriv ε η F (U s₀)) (U' s₀) (hc_l1.add hc_l2) hc_nl hj.jet1.reg_φ0.continuous,
    spatialInner_add_left L (fun x ↦ ε ^ 4 * iteratedDeriv 4 (U s₀) x)
      (fun x ↦ (2 + η) * ε ^ 2 * iteratedDeriv 2 (U s₀) x) (U' s₀)
      hc_l1 hc_l2 hj.jet1.reg_φ0.continuous, spatialInner_smul_left, spatialInner_smul_left]
  change (1 / 2) * (2 * (ε ^ 4 * spatialInner L (iteratedDeriv 2 (U s₀))
      (iteratedDeriv 2 (U' s₀)))) -
      (1 + η / 2) * ε ^ 2 * (2 * spatialInner L (deriv (U s₀)) (deriv (U' s₀))) +
      spatialInner L (fchNonlinearVarDeriv ε η F (U s₀)) (U' s₀) = _
  rw [← h4s, h4, ← h2s, h2]; ring

/-- Exact Gateaux variational derivative of `fchNonlinearEnergy` on `[0, L]`. -/
theorem hasDerivAt_fchNonlinearEnergy {L ε η : ℝ} {F u φ : ℝ → ℝ}
    (hF : ContDiff ℝ 3 F) (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ)
    (hu_per : Function.Periodic u L) (hφ_per : Function.Periodic φ L) :
    HasDerivAt (fun s : ℝ ↦ fchNonlinearEnergy L ε η F (fun x ↦ u x + s * φ x))
      (spatialInner L (fchNonlinearVarDeriv ε η F u) φ) 0 := by
  simpa using hasDerivAt_fchNonlinearEnergy_jet (ε := ε) (η := η) hF
    (VariationalJet1.affine hu hφ hu_per hφ_per)

/-- Exact Gateaux variational derivative of the full Functionalized Cahn--Hilliard free energy. -/
theorem hasDerivAt_fchEnergy {L ε η : ℝ} {F u φ : ℝ → ℝ}
    (hF : ContDiff ℝ 3 F) (hu : ContDiff ℝ 4 u) (hφ : ContDiff ℝ 4 φ)
    (hu_per : Function.Periodic u L) (hφ_per : Function.Periodic φ L) :
    HasDerivAt (fun s : ℝ ↦ fchEnergy L ε η F (fun x ↦ u x + s * φ x))
      (spatialInner L (fchChemPot ε η F u) φ) 0 := by
  simpa using hasDerivAt_fchEnergy_jet (ε := ε) (η := η) hF
    (VariationalJet2.affine hu hφ hu_per hφ_per)

private lemma contDiff_fchChemPot {ε η : ℝ} {F w : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hw : ContDiff ℝ ∞ w) : ContDiff ℝ 2 (fchChemPot ε η F w) := by
  have htop : ContDiff ℝ ∞ (fchChemPot ε η F w) := by
    unfold fchChemPot fchNonlinearVarDeriv
    have h4 : ContDiff ℝ ∞ (iteratedDeriv 4 w) := by
      rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv 4 hw
    have h2 : ContDiff ℝ ∞ (iteratedDeriv 2 w) := by
      rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv 2 hw
    have hdw := ContDiff.iterate_deriv 1 hw; have hdF := ContDiff.iterate_deriv 1 hF
    have hd2F : ContDiff ℝ ∞ (iteratedDeriv 2 F) := by
      rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv 2 hF
    fun_prop
  exact htop.of_le (by simp)

private lemma periodic_fchChemPot {L ε η : ℝ} {F w : ℝ → ℝ}
    (hper : Function.Periodic w L) : Function.Periodic (fchChemPot ε η F w) L := fun x ↦ by
  simp only [fchChemPot, fchNonlinearVarDeriv, hper x, periodic_deriv hper x,
    periodic_iteratedDeriv 2 hper x, periodic_iteratedDeriv 4 hper x]

/-- Smooth periodic solutions of the Functionalized Cahn--Hilliard equation dissipate free energy
at the exact rate `-spatialNormSq L (deriv (fchChemPot ε η F (u t)))`. -/
theorem hasDerivAt_fchEnergy_along_pde {L ε η : ℝ} {F : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hper : ∀ t, Function.Periodic (u t) L)
    (hpde : ∀ t x, deriv (fun s ↦ u s x) t = iteratedDeriv 2 (fchChemPot ε η F (u t)) x)
    (t : ℝ) : HasDerivAt (fun s ↦ fchEnergy L ε η F (u s))
      (-spatialNormSq L (deriv (fchChemPot ε η F (u t)))) t := by
  have hd := hasDerivAt_fchEnergy_jet (ε := ε) (η := η) (hF.of_le (by simp))
    (VariationalJet2.time hu hper t)
  rwa [funext (hpde t), spatialInner_iteratedDeriv_two_self
    (contDiff_fchChemPot hF (contDiff_slice_of_uncurry hu t))
    (periodic_fchChemPot (hper t))] at hd

/-- Non-positivity `deriv (E ∘ u) t ≤ 0` of the Functionalized Cahn--Hilliard dissipation rate. -/
theorem deriv_fchEnergy_along_pde_nonpos {L ε η : ℝ} (hL : 0 ≤ L) {F : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hper : ∀ t, Function.Periodic (u t) L)
    (hpde : ∀ t x, deriv (fun s ↦ u s x) t = iteratedDeriv 2 (fchChemPot ε η F (u t)) x)
    (t : ℝ) : deriv (fun s ↦ fchEnergy L ε η F (u s)) t ≤ 0 := by
  rw [(hasDerivAt_fchEnergy_along_pde hF hu hper hpde t).deriv]
  exact neg_nonpos.mpr (spatialNormSq_nonneg hL _)

/-- Exact mass conservation `d/dt spatialMean L (u t) = 0` along smooth periodic FCH solutions. -/
theorem hasDerivAt_spatialMean_fch_pde {L ε η : ℝ} {F : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hper : ∀ t, Function.Periodic (u t) L)
    (hpde : ∀ t x, deriv (fun s ↦ u s x) t = iteratedDeriv 2 (fchChemPot ε η F (u t)) x)
    (t : ℝ) : HasDerivAt (fun s ↦ spatialMean L (u s)) 0 t :=
  hasDerivAt_spatialMean_along_periodic_laplacian L hu
    (fun s ↦ contDiff_fchChemPot hF (contDiff_slice_of_uncurry hu s))
    (fun s ↦ periodic_fchChemPot (hper s)) hpde t

/-- Sharp-interface meandering-strip initial condition (`main.tex:1259–1263`). -/
noncomputable def fchMeanderingIC (x y : ℝ) : ℝ :=
  if x > Real.sin y + 34 / 100 then -1 else if x < Real.sin y - 34 / 100 then -1 else 1

theorem fchMeanderingIC_def (x y : ℝ) :
    fchMeanderingIC x y =
      if x > Real.sin y + 34 / 100 then -1 else if x < Real.sin y - 34 / 100 then -1 else 1 := rfl

/-- Pointwise unit-magnitude identity `|fchMeanderingIC x y| = 1`. -/
@[simp, grind =]
theorem abs_fchMeanderingIC (x y : ℝ) : |fchMeanderingIC x y| = 1 := by
  unfold fchMeanderingIC; split_ifs <;> norm_num

/-- Along the centerline `x = sin y` of the strip, `fchMeanderingIC (Real.sin y) y = 1`. -/
@[simp, grind =]
theorem fchMeanderingIC_centerline (y : ℝ) : fchMeanderingIC (Real.sin y) y = 1 := by
  unfold fchMeanderingIC; split_ifs with h1 h2 <;> linarith

/-- Outside the strip at `x = sin y + 1`, `fchMeanderingIC (Real.sin y + 1) y = -1`. -/
@[simp, grind =]
theorem fchMeanderingIC_exterior (y : ℝ) : fchMeanderingIC (Real.sin y + 1) y = -1 := by
  unfold fchMeanderingIC; split_ifs with h1 <;> linarith

/-! ### 7. Concrete Non-Constant `2π`-Periodic Mode Witness (`u(x) = cos x`) -/

/-- The smooth `2π`-periodic mode `Real.cos` satisfies `0 < 2π`, `C^∞`, and `2π`-periodicity. -/
theorem contDiff_and_periodic_cos :
    0 < 2 * Real.pi ∧ ContDiff ℝ ∞ Real.cos ∧ Function.Periodic Real.cos (2 * Real.pi) :=
  ⟨by positivity, Real.contDiff_cos, Real.cos_periodic⟩

private lemma cos_iteratedDeriv_two_zero : iteratedDeriv 2 Real.cos 0 = -1 := by
  rw [show (2 : ℕ) = 2 * 1 from rfl, Real.iteratedDeriv_even_cos]; simp

private lemma cos_iteratedDeriv_four_zero : iteratedDeriv 4 Real.cos 0 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, Real.iteratedDeriv_even_cos]; simp

/-- `cahnHilliardChemPot ε Real.cos` is strictly non-zero whenever `ε ≠ 0`. -/
theorem cahnHilliardChemPot_cos_ne_zero {ε : ℝ} (hε : ε ≠ 0) :
    cahnHilliardChemPot ε Real.cos ≠ 0 := by
  intro hzero; have h0 := congrFun hzero 0
  simp only [cahnHilliardChemPot, cos_iteratedDeriv_two_zero, Real.cos_zero, Pi.zero_apply] at h0
  exact hε (sq_eq_zero_iff.mp (by linarith))

/-- `pfcChemPot β Real.cos` is strictly non-zero whenever `β ≠ 1`. -/
theorem pfcChemPot_cos_ne_zero {β : ℝ} (hβ : β ≠ 1) : pfcChemPot β Real.cos ≠ 0 := by
  intro hzero; have h0 := congrFun hzero 0
  simp only [pfcChemPot, cos_iteratedDeriv_two_zero, cos_iteratedDeriv_four_zero,
    Real.cos_zero, Pi.zero_apply] at h0
  apply hβ; linarith

/-- `fchChemPot ε η doubleWellPotential Real.cos` is strictly non-zero whenever `ε ≠ 0` and
`ε ^ 2 ≠ η - 4` (including the Section 5.6 regime `η = ε ^ 2`). -/
theorem fchChemPot_cos_ne_zero {ε η : ℝ} (hε : ε ≠ 0) (hpar : ε ^ 2 ≠ η - 4) :
    fchChemPot ε η doubleWellPotential Real.cos ≠ 0 := by
  intro hzero; have h0 := congrFun hzero 0
  have hc1 : deriv Real.cos 0 = 0 := by simp
  simp only [fchChemPot, fchNonlinearVarDeriv, hc1, cos_iteratedDeriv_two_zero,
    cos_iteratedDeriv_four_zero, Real.cos_zero, deriv_doubleWellPotential,
    iteratedDeriv_two_doubleWellPotential, Pi.zero_apply] at h0
  rcases mul_eq_zero.mp (show ε ^ 2 * (ε ^ 2 - (η - 4)) = 0 by linarith) with h1 | h2
  · exact hε (sq_eq_zero_iff.mp h1)
  · exact hpar (sub_eq_zero.mp h2)

end Papers.arxiv_2610_30454
