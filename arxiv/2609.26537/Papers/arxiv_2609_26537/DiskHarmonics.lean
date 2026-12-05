module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Venturotti, Georgios Exarchakis,
   "Notes on Fourier-Bessel wavelets", arXiv:2609.26537 (v1), https://arxiv.org/abs/2609.26537.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselZero
public import PaperLib.Analysis.SpecialFunctions.BesselNeumann.Bernstein
public import PaperLib.Analysis.SpecialFunctions.BesselNeumann.DerivativeZeros
public import PaperLib.Analysis.SpecialFunctions.BesselNeumann.Phase
public import PaperLib.Analysis.SpecialFunctions.BesselNeumann.PhaseBound
public import PaperLib.Analysis.SpecialFunctions.BesselNeumann.SoninLimit
public import PaperLib.Analysis.Fourier.HankelTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Fourier-Bessel Disk Harmonics

Formalization of the Fourier-Bessel disk harmonics, positive Neumann eigenvalues, $L^2$
orthonormality on the unit disk, and McMahon eigenvalue asymptotics from Section 3 of
Marcel Venturotti and Georgios Exarchakis, *Notes on Fourier-Bessel Wavelets*
(`arXiv:2609.26537v1`):

1. **Unit disk and Helmholtz equation**: the open and closed unit disks `unitDisk` and
   `closedUnitDisk` in `ℝ² = EuclideanSpace ℝ (Fin 2)`, integer-order polar and Cartesian
   Helmholtz eigenmode equations (`polarLaplacian_besselJ_mul_cos`,
   `polarLaplacian_besselJ_mul_sin`, `Real.laplacian_unitDiskBesselCosMode`,
   `Real.laplacian_unitDiskBesselSinMode`), and the radial Bessel ODE `radialBessel_ode`.
2. **Positive Neumann eigenvalues**: the 1-indexed increasing enumeration
   `neumannEigenvalue m k = Real.besselJDerivNatZero m.natAbs (k - 1)` (`k ≥ 1`) of positive
   roots of `deriv (Real.besselJ m)`, order-reflection invariance `neumannEigenvalue_neg_order`,
   strict positivity, strict monotonicity on `Set.Ici 1`, divergence to `∞`, exhaustion of
   positive roots of `J_m'`, non-vanishing `J_m(λ_{m,k}) ≠ 0`, and positivity of
   `1 - m^2 / λ_{m,k}^2`.
3. **Fourier-Bessel disk harmonics and $L^2(\mathbb{D})$ orthonormality**: normalization constants
   `diskOrthoNorm m k`, globally `C^∞`-smooth complex Cartesian Bessel modes `complexBesselMode`,
   disk harmonics `diskHarmonic m k N`, Cartesian Helmholtz equations for the real and imaginary
   parts, the radial Neumann boundary condition at `ρ = 1`, Sturm-Liouville radial orthogonality
   `integral_mul_besselJ_mul_besselJ_eq_zero`, and full 2D unit-disk orthonormality
   `integral_diskHarmonic_mul_conj_diskHarmonic`.
4. **McMahon eigenvalue asymptotics**: the reference phase
   `mcmahonBeta m k = (k + m / 2 - 3 / 4) * π`, asymptotic convergence
   `neumannEigenvalue m k - mcmahonBeta m.natAbs k → 0` for `m ≠ 0`, and the order-`0`
   index-shift behavior `neumannEigenvalue 0 k - mcmahonBeta 0 (k + 1) → 0` and
   `neumannEigenvalue 0 k - mcmahonBeta 0 k → π`.

## Main declarations

* `unitDisk`, `closedUnitDisk`, `polarLaplacian_besselJ_mul_cos`, `polarLaplacian_besselJ_mul_sin`,
  `radialBessel_ode`.
* `neumannEigenvalue`, `neumannEigenvalue_def`, `neumannEigenvalue_neg_order`,
  `neumannEigenvalue_pos`, `deriv_besselJ_neumannEigenvalue`, `strictMonoOn_neumannEigenvalue`,
  `tendsto_neumannEigenvalue_atTop`, `deriv_besselJ_eq_zero_iff_exists_neumannEigenvalue`,
  `besselJ_neumannEigenvalue_ne_zero`, `one_sub_sq_div_neumannEigenvalue_sq_pos`.
* `diskOrthoNorm`, `diskOrthoNorm_def`, `diskOrthoNorm_ne_zero`, `diskOrthoNorm_sq`,
  `complexBesselMode`, `complexBesselMode_def`, `contDiff_complexBesselMode`,
  `complexBesselMode_polar`, `diskHarmonic`, `diskHarmonic_def`, `contDiff_diskHarmonic`,
  `diskHarmonic_polar`, `laplacian_re_diskHarmonic`, `laplacian_im_diskHarmonic`,
  `deriv_radial_diskHarmonic_one`, `integral_mul_besselJ_mul_besselJ_eq_zero`,
  `integral_diskHarmonic_mul_conj_diskHarmonic`.
* `mcmahonBeta`, `mcmahonBeta_def`, `tendsto_neumannEigenvalue_sub_mcmahonBeta`,
  `tendsto_neumannEigenvalue_zero_sub_mcmahonBeta_succ`,
  `tendsto_neumannEigenvalue_zero_sub_mcmahonBeta`,
  `not_tendsto_neumannEigenvalue_zero_sub_mcmahonBeta`.

## Source correspondence

* `fourer-bessel-wavelets.tex`:
  - `\label{eq:helm}`, `\label{eq:radial-bessel}`: `unitDisk`, `closedUnitDisk`,
    `polarLaplacian_besselJ_mul_cos`, `polarLaplacian_besselJ_mul_sin`, `radialBessel_ode`.
  - `\label{prop:neumann-eigenvalues}`, `\label{eq:neumann-condition}`: `neumannEigenvalue`,
    `neumannEigenvalue_pos`, `deriv_besselJ_neumannEigenvalue`, `strictMonoOn_neumannEigenvalue`,
    `tendsto_neumannEigenvalue_atTop`, `deriv_besselJ_eq_zero_iff_exists_neumannEigenvalue`,
    `besselJ_neumannEigenvalue_ne_zero`, `one_sub_sq_div_neumannEigenvalue_sq_pos`.
  - `\label{def:disk-harmonic}`, `\label{eq:norm_ortho}`:
    `diskOrthoNorm`, `diskOrthoNorm_ne_zero`, `diskOrthoNorm_sq`, `complexBesselMode`,
    `diskHarmonic`, `contDiff_diskHarmonic`, `diskHarmonic_polar`, `laplacian_re_diskHarmonic`,
    `laplacian_im_diskHarmonic`, `deriv_radial_diskHarmonic_one`,
    `integral_mul_besselJ_mul_besselJ_eq_zero`, `integral_diskHarmonic_mul_conj_diskHarmonic`.
  - `\label{eq:mcmahon}`, `\label{eq:beta}`: `mcmahonBeta`,
    `tendsto_neumannEigenvalue_sub_mcmahonBeta`,
    `tendsto_neumannEigenvalue_zero_sub_mcmahonBeta_succ`,
    `tendsto_neumannEigenvalue_zero_sub_mcmahonBeta`,
    `not_tendsto_neumannEigenvalue_zero_sub_mcmahonBeta`.

## Formalization Notes

* In `fourer-bessel-wavelets.tex` (`arXiv:2609.26537v1`),
  `\label{eq:mcmahon}`–`\label{eq:beta}` writes the McMahon reference phase uniformly as
  `\beta_{m,k} = (k + m / 2 - 3 / 4) \pi` for `k = 1, 2, \dots`. While
  `\lambda_{m,k} - \beta_{|m|,k} \to 0` as `k \to \infty` for every nonzero integer order `m`,
  at `m = 0` the trivial root `x = 0` of `J_0' = -J_1` is excluded from positive eigenvalues, so
  `\lambda_{0,k} = j_{1,k}` satisfies `\lambda_{0,k} - \beta_{0,k+1} \to 0` and
  `\lambda_{0,k} - \beta_{0,k} \to \pi`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open Complex (I)
open scoped ContDiff InnerProductSpace Laplacian Real Topology

namespace Papers.arxiv_2609_26537

/-! ### Unit Disk and Helmholtz Equation -/

/-- The open unit disk `\{p \in \mathbb{R}^2 : \|p\| < 1\}` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitDisk : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1

/-- Unfolding identity for `unitDisk`. -/
theorem unitDisk_def : unitDisk = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := rfl

/-- Membership characterization for `unitDisk`. -/
@[simp, grind =]
theorem mem_unitDisk {p : EuclideanSpace ℝ (Fin 2)} : p ∈ unitDisk ↔ ‖p‖ < 1 := by
  simp [unitDisk]

/-- The closed unit disk `\{p \in \mathbb{R}^2 : \|p\| \le 1\}` in `EuclideanSpace ℝ (Fin 2)`. -/
def closedUnitDisk : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1

/-- Unfolding identity for `closedUnitDisk`. -/
theorem closedUnitDisk_def : closedUnitDisk = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  rfl

/-- Membership characterization for `closedUnitDisk`. -/
@[simp, grind =]
theorem mem_closedUnitDisk {p : EuclideanSpace ℝ (Fin 2)} : p ∈ closedUnitDisk ↔ ‖p‖ ≤ 1 := by
  simp [closedUnitDisk]

/-- Inclusion of the open unit disk in the closed unit disk. -/
theorem unitDisk_subset_closedUnitDisk : unitDisk ⊆ closedUnitDisk :=
  Metric.ball_subset_closedBall

private def orderSign (m : ℤ) : ℝ :=
  if 0 ≤ m then 1 else (-1 : ℝ) ^ m.natAbs

private lemma orderSign_sq (m : ℤ) : orderSign m ^ 2 = 1 := by
  dsimp only [orderSign]
  split_ifs <;> simp [← pow_mul]

private lemma orderSign_ne_zero (m : ℤ) : orderSign m ≠ 0 := by
  dsimp only [orderSign]
  split_ifs <;> positivity

private lemma besselJ_int_eq_orderSign (m : ℤ) (x : ℝ) :
    Real.besselJ m x = orderSign m * Real.besselJ m.natAbs x := by
  dsimp only [orderSign]
  split_ifs with hm
  · have hcast : (m : ℝ) = (m.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hm]
    rw [one_mul, hcast]
  · have hneg : m = -(m.natAbs : ℤ) := Int.eq_neg_natAbs_of_nonpos (not_le.mp hm).le
    have h := Real.besselJ_neg_int (m.natAbs : ℤ) x
    rw [Int.cast_neg, Int.cast_natCast, zpow_natCast] at h
    have hcast : (m : ℝ) = -(m.natAbs : ℝ) := by exact_mod_cast hneg
    rw [hcast, h]

private lemma deriv_besselJ_int_eq_orderSign (m : ℤ) (x : ℝ) :
    deriv (Real.besselJ m) x = orderSign m * deriv (Real.besselJ m.natAbs) x := by
  rw [show Real.besselJ (m : ℝ) = fun y ↦ orderSign m * Real.besselJ m.natAbs y from
    funext (besselJ_int_eq_orderSign m), deriv_const_mul_field]

private lemma deriv_deriv_besselJ_int_eq_orderSign (m : ℤ) (x : ℝ) :
    deriv (deriv (Real.besselJ m)) x = orderSign m * deriv (deriv (Real.besselJ m.natAbs)) x := by
  rw [show deriv (Real.besselJ (m : ℝ)) = fun y ↦ orderSign m * deriv (Real.besselJ m.natAbs) y
    from funext (deriv_besselJ_int_eq_orderSign m), deriv_const_mul_field]

private lemma hasDerivAt_besselJ_int_mul (m : ℤ) (s ρ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.besselJ m (s * y)) (s * deriv (Real.besselJ m) (s * ρ)) ρ := by
  have hfun : (fun y : ℝ ↦ Real.besselJ m (s * y)) =
      fun y : ℝ ↦ orderSign m * Real.besselJ m.natAbs (s * y) :=
    funext fun y ↦ besselJ_int_eq_orderSign m (s * y)
  rw [hfun, deriv_besselJ_int_eq_orderSign]
  exact ((Real.hasDerivAt_besselJ_natCast_mul m.natAbs s ρ).const_mul (orderSign m)).congr_deriv
    (by ring)

private lemma hasDerivAt_deriv_besselJ_int_mul (m : ℤ) (s ρ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ deriv (fun t : ℝ ↦ Real.besselJ m (s * t)) y)
      (s ^ 2 * deriv (deriv (Real.besselJ m)) (s * ρ)) ρ := by
  have hfun : deriv (fun t : ℝ ↦ Real.besselJ m (s * t)) =
      fun y : ℝ ↦ orderSign m * deriv (fun t : ℝ ↦ Real.besselJ m.natAbs (s * t)) y :=
    funext fun y ↦ by
      rw [show (fun t : ℝ ↦ Real.besselJ m (s * t)) =
          fun t : ℝ ↦ orderSign m * Real.besselJ m.natAbs (s * t) from
        funext fun t ↦ besselJ_int_eq_orderSign m (s * t), deriv_const_mul_field]
  rw [hfun, deriv_deriv_besselJ_int_eq_orderSign]
  exact ((Real.hasDerivAt_deriv_besselJ_natCast_mul m.natAbs s ρ).const_mul
    (orderSign m)).congr_deriv (by ring)

private lemma polarLaplacian_besselJ_mul_aux (m : ℤ) (s : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (g : ℝ → ℝ) (φ : ℝ) (hg1 : ∀ ψ, DifferentiableAt ℝ g ψ)
    (hg2 : HasDerivAt (deriv g) (-((m : ℝ) ^ 2) * g φ) φ) :
    deriv (deriv (fun y : ℝ ↦ Real.besselJ m (s * y) * g φ)) ρ +
      deriv (fun y : ℝ ↦ Real.besselJ m (s * y) * g φ) ρ / ρ +
      deriv (deriv (fun ψ : ℝ ↦ Real.besselJ m (s * ρ) * g ψ)) φ / ρ ^ 2 =
      -s ^ 2 * (Real.besselJ m (s * ρ) * g φ) := by
  have hdR (y : ℝ) : deriv (fun z : ℝ ↦ Real.besselJ m (s * z) * g φ) y =
      deriv (fun z : ℝ ↦ Real.besselJ m (s * z)) y * g φ :=
    ((hasDerivAt_besselJ_int_mul m s y).mul_const (g φ)).deriv.trans
      (by rw [(hasDerivAt_besselJ_int_mul m s y).deriv])
  have hdR2 : deriv (deriv (fun z : ℝ ↦ Real.besselJ m (s * z) * g φ)) ρ =
      deriv (deriv (fun z : ℝ ↦ Real.besselJ m (s * z))) ρ * g φ :=
    funext hdR ▸ ((hasDerivAt_deriv_besselJ_int_mul m s ρ).mul_const (g φ)).deriv.trans
      (by rw [(hasDerivAt_deriv_besselJ_int_mul m s ρ).deriv])
  have hdφ2 : deriv (deriv (fun ψ : ℝ ↦ Real.besselJ m (s * ρ) * g ψ)) φ =
      Real.besselJ m (s * ρ) * (-((m : ℝ) ^ 2) * g φ) :=
    (show deriv (fun ψ : ℝ ↦ Real.besselJ m (s * ρ) * g ψ) = fun ϕ ↦ Real.besselJ m (s * ρ) *
      deriv g ϕ from funext fun ϕ ↦ ((hg1 ϕ).hasDerivAt.const_mul _).deriv) ▸
      (hg2.const_mul _).deriv
  have ho := Real.sq_mul_deriv_deriv_besselJ_int_add m (s * ρ)
  rw [hdR2, hdR ρ, hdφ2, (hasDerivAt_deriv_besselJ_int_mul m s ρ).deriv,
    (hasDerivAt_besselJ_int_mul m s ρ).deriv]
  field_simp [hρ.ne']
  linear_combination g φ * ho

/-- Polar Helmholtz equation for `(\rho, \varphi) \mapsto J_m(s \rho) \cos(m \varphi)` on
`\rho > 0` for any integer order `m : \mathbb{Z}`. -/
theorem polarLaplacian_besselJ_mul_cos (m : ℤ) (s : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    deriv (deriv (fun y : ℝ ↦ Real.besselJ m (s * y) * Real.cos (m * φ))) ρ +
      deriv (fun y : ℝ ↦ Real.besselJ m (s * y) * Real.cos (m * φ)) ρ / ρ +
      deriv (deriv (fun ψ : ℝ ↦ Real.besselJ m (s * ρ) * Real.cos (m * ψ))) φ / ρ ^ 2 =
      -s ^ 2 * (Real.besselJ m (s * ρ) * Real.cos (m * φ)) := by
  refine polarLaplacian_besselJ_mul_aux m s hρ (fun ψ ↦ Real.cos ((m : ℝ) * ψ)) φ
    (fun ψ ↦ (Real.hasDerivAt_cos _).comp ψ
      ((hasDerivAt_id' ψ).const_mul (m : ℝ)) |>.differentiableAt) ?_
  have hd : (deriv fun ψ : ℝ ↦ Real.cos ((m : ℝ) * ψ)) =
      fun ψ : ℝ ↦ -(m : ℝ) * Real.sin ((m : ℝ) * ψ) := by
    ext ψ
    exact (((Real.hasDerivAt_cos ((m : ℝ) * ψ)).comp ψ
      ((hasDerivAt_id' ψ).const_mul (m : ℝ))).congr_deriv (by ring)).deriv
  rw [hd]
  exact (((Real.hasDerivAt_sin ((m : ℝ) * φ)).comp φ
    ((hasDerivAt_id' φ).const_mul (m : ℝ))).const_mul (-(m : ℝ))).congr_deriv (by ring)

/-- Polar Helmholtz equation for `(\rho, \varphi) \mapsto J_m(s \rho) \sin(m \varphi)` on
`\rho > 0` for any integer order `m : \mathbb{Z}`. -/
theorem polarLaplacian_besselJ_mul_sin (m : ℤ) (s : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    deriv (deriv (fun y : ℝ ↦ Real.besselJ m (s * y) * Real.sin (m * φ))) ρ +
      deriv (fun y : ℝ ↦ Real.besselJ m (s * y) * Real.sin (m * φ)) ρ / ρ +
      deriv (deriv (fun ψ : ℝ ↦ Real.besselJ m (s * ρ) * Real.sin (m * ψ))) φ / ρ ^ 2 =
      -s ^ 2 * (Real.besselJ m (s * ρ) * Real.sin (m * φ)) := by
  refine polarLaplacian_besselJ_mul_aux m s hρ (fun ψ ↦ Real.sin ((m : ℝ) * ψ)) φ
    (fun ψ ↦ (Real.hasDerivAt_sin _).comp ψ
      ((hasDerivAt_id' ψ).const_mul (m : ℝ)) |>.differentiableAt) ?_
  have hd : (deriv fun ψ : ℝ ↦ Real.sin ((m : ℝ) * ψ)) =
      fun ψ : ℝ ↦ (m : ℝ) * Real.cos ((m : ℝ) * ψ) := by
    ext ψ
    exact (((Real.hasDerivAt_sin ((m : ℝ) * ψ)).comp ψ
      ((hasDerivAt_id' ψ).const_mul (m : ℝ))).congr_deriv (by ring)).deriv
  rw [hd]
  exact (((Real.hasDerivAt_cos ((m : ℝ) * φ)).comp φ
    ((hasDerivAt_id' φ).const_mul (m : ℝ))).const_mul (m : ℝ)).congr_deriv (by ring)

/-- Radial Bessel differential equation
`\rho^2 R''(\rho) + \rho R'(\rho) + (s^2 \rho^2 - m^2) R(\rho) = 0` for
`R(\rho) = J_m(s \rho)`. -/
theorem radialBessel_ode (m : ℤ) (s ρ : ℝ) :
    ρ ^ 2 * deriv (deriv (fun y : ℝ ↦ Real.besselJ m (s * y))) ρ +
      ρ * deriv (fun y : ℝ ↦ Real.besselJ m (s * y)) ρ +
      (s ^ 2 * ρ ^ 2 - (m : ℝ) ^ 2) * Real.besselJ m (s * ρ) = 0 := by
  rw [(hasDerivAt_deriv_besselJ_int_mul m s ρ).deriv, (hasDerivAt_besselJ_int_mul m s ρ).deriv]
  have ho := Real.sq_mul_deriv_deriv_besselJ_int_add m (s * ρ)
  linear_combination ho

/-! ### Positive Neumann Eigenvalues -/

/-- The `k`-th positive Neumann eigenvalue `\lambda_{m,k}` (`k \ge 1`) for angular order
`m : \mathbb{Z}`, defined as the `(k - 1)`-st 0-indexed positive root of `J_{|m|}'`. -/
def neumannEigenvalue (m : ℤ) (k : ℕ) : ℝ :=
  Real.besselJDerivNatZero m.natAbs (k - 1)

/-- Unfolding identity for `neumannEigenvalue`. -/
theorem neumannEigenvalue_def (m : ℤ) (k : ℕ) :
    neumannEigenvalue m k = Real.besselJDerivNatZero m.natAbs (k - 1) := rfl

/-- Order-reflection invariance `\lambda_{-m, k} = \lambda_{m, k}`. -/
@[simp, grind =]
theorem neumannEigenvalue_neg_order (m : ℤ) (k : ℕ) :
    neumannEigenvalue (-m) k = neumannEigenvalue m k := by
  simp [neumannEigenvalue, Int.natAbs_neg]

/-- Strict positivity `0 < \lambda_{m, k}` for every integer order `m` and `k \ge 1`. -/
theorem neumannEigenvalue_pos (m : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    0 < neumannEigenvalue m k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact Real.besselJDerivNatZero_pos m.natAbs j

/-- Neumann critical-point condition `J_m'(\lambda_{m, k}) = 0` for every `m : \mathbb{Z}`
and `k \ge 1`. -/
@[simp, grind =]
theorem deriv_besselJ_neumannEigenvalue (m : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    deriv (Real.besselJ m) (neumannEigenvalue m k) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [deriv_besselJ_int_eq_orderSign, neumannEigenvalue_def, Nat.succ_sub_one,
    Real.deriv_besselJ_besselJDerivNatZero, mul_zero]

/-- Strict monotonicity of `k \mapsto \lambda_{m, k}` on `k \ge 1` for every `m : \mathbb{Z}`. -/
theorem strictMonoOn_neumannEigenvalue (m : ℤ) :
    StrictMonoOn (neumannEigenvalue m) (Set.Ici 1) := by
  intro a ha b hb hab
  exact Real.strictMono_besselJDerivNatZero m.natAbs (Nat.sub_lt_sub_right ha hab)

/-- Divergence `\lim_{k \to \infty} \lambda_{m, k} = \infty` for every `m : \mathbb{Z}`. -/
theorem tendsto_neumannEigenvalue_atTop (m : ℤ) :
    Tendsto (neumannEigenvalue m) atTop atTop :=
  (Real.tendsto_besselJDerivNatZero_atTop m.natAbs).comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun k hk ↦ by omega⟩)

/-- Exhaustion of positive roots of `J_m'`: for `r > 0`, `J_m'(r) = 0` if and only if
`r = \lambda_{m, k}` for some `k \ge 1`. -/
theorem deriv_besselJ_eq_zero_iff_exists_neumannEigenvalue (m : ℤ) {r : ℝ} (hr : 0 < r) :
    deriv (Real.besselJ m) r = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ r = neumannEigenvalue m k := by
  rw [deriv_besselJ_int_eq_orderSign, mul_eq_zero, or_iff_right (orderSign_ne_zero m),
    Real.deriv_besselJ_natCast_eq_zero_iff_exists_besselJDerivNatZero m.natAbs hr]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨j + 1, by omega, by simpa [neumannEigenvalue] using hj⟩, ?_⟩
  rintro ⟨k, hk, rfl⟩
  exact ⟨k - 1, rfl⟩

/-- Non-vanishing `J_m(\lambda_{m, k}) \ne 0` at every positive Neumann eigenvalue. -/
theorem besselJ_neumannEigenvalue_ne_zero (m : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    Real.besselJ m (neumannEigenvalue m k) ≠ 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [besselJ_int_eq_orderSign, neumannEigenvalue_def, Nat.succ_sub_one]
  refine mul_ne_zero (orderSign_ne_zero m) fun h0 ↦ ?_
  exact Real.deriv_besselJ_natCast_ne_zero_of_eq_zero m.natAbs
    (Real.besselJDerivNatZero_pos m.natAbs j) h0
    (Real.deriv_besselJ_besselJDerivNatZero m.natAbs j)

/-- Positivity `0 < 1 - m^2 / \lambda_{m, k}^2` for every `m : \mathbb{Z}` and `k \ge 1`. -/
theorem one_sub_sq_div_neumannEigenvalue_sq_pos (m : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    0 < 1 - (m : ℝ) ^ 2 / neumannEigenvalue m k ^ 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · norm_num
  · have hm1 : 1 ≤ m.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hm)
    have hlt := Real.natCast_lt_besselJDerivNatZero hm1 (k - 1)
    have hlam : 0 < neumannEigenvalue m k := neumannEigenvalue_pos m hk
    have hsq_cast : (m : ℝ) ^ 2 = (m.natAbs : ℝ) ^ 2 := by
      rw [← sq_abs (m : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hsq_cast, sub_pos, div_lt_one (sq_pos_of_pos hlam)]
    exact sq_lt_sq' (by linarith [Nat.cast_nonneg (α := ℝ) m.natAbs]) hlt

/-! ### Fourier-Bessel Disk Harmonics and $L^2(\mathbb{D})$ Orthonormality -/

/-- Orthonormal normalization constant
`N_{m,k} = J_m(\lambda_{m,k})^{-1} / \sqrt{\pi (1 - m^2 / \lambda_{m,k}^2)}`
for the Fourier-Bessel disk harmonic of order `m` and radial index `k`. -/
def diskOrthoNorm (m : ℤ) (k : ℕ) : ℝ :=
  (Real.besselJ m (neumannEigenvalue m k))⁻¹ /
    √(π * (1 - (m : ℝ) ^ 2 / neumannEigenvalue m k ^ 2))

/-- Unfolding identity for `diskOrthoNorm`. -/
theorem diskOrthoNorm_def (m : ℤ) (k : ℕ) :
    diskOrthoNorm m k =
      (Real.besselJ m (neumannEigenvalue m k))⁻¹ /
        √(π * (1 - (m : ℝ) ^ 2 / neumannEigenvalue m k ^ 2)) := rfl

/-- Non-vanishing of `diskOrthoNorm m k` for every `m : \mathbb{Z}` and `k \ge 1`. -/
theorem diskOrthoNorm_ne_zero (m : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    diskOrthoNorm m k ≠ 0 := by
  rw [diskOrthoNorm_def]
  have h1 : (Real.besselJ m (neumannEigenvalue m k))⁻¹ ≠ 0 :=
    inv_ne_zero (besselJ_neumannEigenvalue_ne_zero m hk)
  have h2 : √(π * (1 - (m : ℝ) ^ 2 / neumannEigenvalue m k ^ 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (one_sub_sq_div_neumannEigenvalue_sq_pos m hk))).ne'
  exact div_ne_zero h1 h2

/-- Squared normalization identity
`N_{m,k}^2 = \bigl(\pi (1 - m^2 / \lambda_{m,k}^2) J_m(\lambda_{m,k})^2\bigr)^{-1}`. -/
theorem diskOrthoNorm_sq (m : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    diskOrthoNorm m k ^ 2 =
      (π * (1 - (m : ℝ) ^ 2 / neumannEigenvalue m k ^ 2) *
        Real.besselJ m (neumannEigenvalue m k) ^ 2)⁻¹ := by
  rw [diskOrthoNorm_def, div_pow, inv_pow,
    Real.sq_sqrt (mul_pos Real.pi_pos (one_sub_sq_div_neumannEigenvalue_sq_pos m hk)).le,
    div_eq_mul_inv, ← mul_inv, mul_comm]

/-- Globally smooth Cartesian complex Bessel mode on `\mathbb{R}^2 = EuclideanSpace ℝ (Fin 2)`
agreeing with `J_m(s \rho) e^{i m \varphi}` in polar coordinates. -/
def complexBesselMode (m : ℤ) (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (if 0 ≤ m then (1 : ℂ) else (-1 : ℂ) ^ m.natAbs) *
    ((Real.unitDiskBesselCosMode m.natAbs s p : ℂ) +
      (if 0 ≤ m then I else -I) * (Real.unitDiskBesselSinMode m.natAbs s p : ℂ))

/-- Unfolding identity for `complexBesselMode`. -/
theorem complexBesselMode_def (m : ℤ) (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    complexBesselMode m s p =
      (if 0 ≤ m then (1 : ℂ) else (-1 : ℂ) ^ m.natAbs) *
        ((Real.unitDiskBesselCosMode m.natAbs s p : ℂ) +
          (if 0 ≤ m then I else -I) * (Real.unitDiskBesselSinMode m.natAbs s p : ℂ)) := rfl

/-- Smoothness (`C^\infty`) of `complexBesselMode m s` on all of `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop]
theorem contDiff_complexBesselMode (m : ℤ) (s : ℝ) :
    ContDiff ℝ ∞ (complexBesselMode m s) := by
  have hcos : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (Real.unitDiskBesselCosMode m.natAbs s p : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_unitDiskBesselCosMode m.natAbs s)
  have hsin : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (Real.unitDiskBesselSinMode m.natAbs s p : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_unitDiskBesselSinMode m.natAbs s)
  exact contDiff_const.mul (hcos.add (contDiff_const.mul hsin))

/-- Polar evaluation `complexBesselMode m s (polarVec2D \rho \varphi) = J_m(s \rho) e^{i m \varphi}`
for all `m : \mathbb{Z}` and `s, \rho, \varphi : \mathbb{R}`. -/
theorem complexBesselMode_polar (m : ℤ) (s ρ φ : ℝ) :
    complexBesselMode m s (polarVec2D ρ φ) =
      (Real.besselJ m (s * ρ) : ℂ) * Complex.exp (I * m * φ) := by
  rw [complexBesselMode_def, polarVec2D_def, Real.unitDiskBesselCosMode_polar,
    Real.unitDiskBesselSinMode_polar]
  split_ifs with hm
  · have hcastC : (m : ℂ) = (m.natAbs : ℂ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hm]
    have hcastR : (m : ℝ) = (m.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hm]
    rw [one_mul, hcastC, hcastR]
    have hexp : I * (m.natAbs : ℂ) * (φ : ℂ) =
        (((m.natAbs : ℝ) * φ : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [hexp, Complex.exp_mul_I]
    push_cast; ring
  · have hnegZ : m = -(m.natAbs : ℤ) := Int.eq_neg_natAbs_of_nonpos (not_le.mp hm).le
    have hnegC : (m : ℂ) = -(m.natAbs : ℂ) := by
      conv_lhs => rw [hnegZ]
      simp
    have hJ : Real.besselJ m (s * ρ) = (-1 : ℝ) ^ m.natAbs * Real.besselJ m.natAbs (s * ρ) := by
      rw [besselJ_int_eq_orderSign, orderSign, ite_eq_right hm]
    rw [hJ, hnegC]
    have hexp : I * -(m.natAbs : ℂ) * (φ : ℂ) =
        (((-(m.natAbs : ℝ) * φ : ℝ)) : ℂ) * I := by
      push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      neg_mul, neg_mul, Real.cos_neg, Real.sin_neg]
    push_cast; ring

private lemma complexBesselMode_re_eq (m : ℤ) (s : ℝ) :
    (fun p : EuclideanSpace ℝ (Fin 2) ↦ (complexBesselMode m s p).re) =
      orderSign m • Real.unitDiskBesselCosMode m.natAbs s := by
  ext p
  dsimp only [Pi.smul_apply, smul_eq_mul, complexBesselMode, orderSign]
  split_ifs
  · simp
  · rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, neg_mul, Complex.neg_re,
      Complex.I_mul_re, Complex.ofReal_im]
    ring

private lemma complexBesselMode_im_eq (m : ℤ) (s : ℝ) :
    (fun p : EuclideanSpace ℝ (Fin 2) ↦ (complexBesselMode m s p).im) =
      (orderSign m * (if 0 ≤ m then (1 : ℝ) else -1)) •
        Real.unitDiskBesselSinMode m.natAbs s := by
  ext p
  dsimp only [Pi.smul_apply, smul_eq_mul, complexBesselMode, orderSign]
  split_ifs
  · simp
  · rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
      Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im, neg_mul, Complex.neg_im,
      Complex.I_mul_im, Complex.ofReal_re, zero_add]
    ring

/-- The Fourier-Bessel disk harmonic
`D_{m,k}(\rho, \varphi) = N J_m(\lambda_{m,k} \rho) e^{i m \varphi}` on
`EuclideanSpace ℝ (Fin 2)`. -/
def diskHarmonic (m : ℤ) (k : ℕ) (N : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (N : ℂ) * complexBesselMode m (neumannEigenvalue m k) p

/-- Unfolding identity for `diskHarmonic`. -/
theorem diskHarmonic_def (m : ℤ) (k : ℕ) (N : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    diskHarmonic m k N p = (N : ℂ) * complexBesselMode m (neumannEigenvalue m k) p := rfl

/-- Smoothness (`C^\infty`) of `diskHarmonic m k N` on all of `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop]
theorem contDiff_diskHarmonic (m : ℤ) (k : ℕ) (N : ℝ) :
    ContDiff ℝ ∞ (diskHarmonic m k N) :=
  contDiff_const.mul (contDiff_complexBesselMode m (neumannEigenvalue m k))

/-- Polar evaluation
`diskHarmonic m k N (polarVec2D \rho \varphi) = N J_m(\lambda_{m,k} \rho) e^{i m \varphi}`. -/
theorem diskHarmonic_polar (m : ℤ) (k : ℕ) (N ρ φ : ℝ) :
    diskHarmonic m k N (polarVec2D ρ φ) =
      (N : ℂ) * (Real.besselJ m (neumannEigenvalue m k * ρ) : ℂ) *
        Complex.exp (I * m * φ) := by
  rw [diskHarmonic_def, complexBesselMode_polar]; ring

/-- Cartesian Helmholtz eigenfunction equation for the real part of `diskHarmonic m k N`. -/
theorem laplacian_re_diskHarmonic (m : ℤ) (k : ℕ) (N : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun q ↦ (diskHarmonic m k N q).re) p =
      -neumannEigenvalue m k ^ 2 * (diskHarmonic m k N p).re := by
  have hre : (fun q : EuclideanSpace ℝ (Fin 2) ↦ (diskHarmonic m k N q).re) =
      (N * orderSign m) • Real.unitDiskBesselCosMode m.natAbs (neumannEigenvalue m k) := by
    ext q
    rw [diskHarmonic_def, Complex.re_ofReal_mul]
    have h := congrFun (complexBesselMode_re_eq m (neumannEigenvalue m k)) q
    dsimp only [Pi.smul_apply, smul_eq_mul] at h ⊢
    rw [h, mul_assoc]
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by norm_num
  rw [hre, InnerProductSpace.laplacian_smul _
      ((Real.contDiff_unitDiskBesselCosMode m.natAbs (neumannEigenvalue m k)).contDiffAt.of_le h2),
    Real.laplacian_unitDiskBesselCosMode]
  have hp := congrFun hre p
  dsimp only [Pi.smul_apply, smul_eq_mul] at hp ⊢
  rw [hp]
  ring

/-- Cartesian Helmholtz eigenfunction equation for the imaginary part of `diskHarmonic m k N`. -/
theorem laplacian_im_diskHarmonic (m : ℤ) (k : ℕ) (N : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun q ↦ (diskHarmonic m k N q).im) p =
      -neumannEigenvalue m k ^ 2 * (diskHarmonic m k N p).im := by
  let τ : ℝ := if 0 ≤ m then 1 else -1
  have him : (fun q : EuclideanSpace ℝ (Fin 2) ↦ (diskHarmonic m k N q).im) =
      (N * (orderSign m * τ)) • Real.unitDiskBesselSinMode m.natAbs (neumannEigenvalue m k) := by
    ext q
    rw [diskHarmonic_def, Complex.im_ofReal_mul]
    have h := congrFun (complexBesselMode_im_eq m (neumannEigenvalue m k)) q
    dsimp only [Pi.smul_apply, smul_eq_mul, τ] at h ⊢
    rw [h]
    ring
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by norm_num
  rw [him, InnerProductSpace.laplacian_smul _
      ((Real.contDiff_unitDiskBesselSinMode m.natAbs (neumannEigenvalue m k)).contDiffAt.of_le h2),
    Real.laplacian_unitDiskBesselSinMode]
  have hp := congrFun him p
  dsimp only [Pi.smul_apply, smul_eq_mul, τ] at hp ⊢
  rw [hp]
  ring

/-- Radial Neumann boundary condition at `\rho = 1` for `diskHarmonic m k N` (`k \ge 1`). -/
theorem deriv_radial_diskHarmonic_one (m : ℤ) {k : ℕ} (hk : 1 ≤ k) (N φ : ℝ) :
    deriv (fun ρ : ℝ ↦ diskHarmonic m k N (polarVec2D ρ φ)) 1 = 0 := by
  have hfun : (fun ρ : ℝ ↦ diskHarmonic m k N (polarVec2D ρ φ)) =
      fun ρ : ℝ ↦ ((N : ℂ) * Complex.exp (I * m * φ)) *
        (Real.besselJ m (neumannEigenvalue m k * ρ) : ℂ) := by
    ext ρ
    rw [diskHarmonic_polar]
    ring
  rw [hfun, deriv_const_mul_field]
  have hd : HasDerivAt (fun ρ : ℝ ↦ (Real.besselJ m (neumannEigenvalue m k * ρ) : ℂ)) 0 1 := by
    have hreal := hasDerivAt_besselJ_int_mul m (neumannEigenvalue m k) 1
    rw [mul_one, deriv_besselJ_neumannEigenvalue m hk, mul_zero] at hreal
    simpa using hreal.ofReal_comp
  rw [hd.deriv, mul_zero]

private lemma besselJ_zero_mul_deriv_zero (m : ℤ) :
    Real.besselJ m 0 * deriv (Real.besselJ m) 0 = 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Real.deriv_besselJ_int_eq_sub_div 0 0]
    simp [Real.besselJ_zero]
  · rw [Real.besselJ_zero, ite_eq_right (Int.cast_ne_zero.mpr hm), zero_mul]

/-- **Sturm-Liouville radial orthogonality**: for any integer order `m : \mathbb{Z}` and distinct
positive radial indices `k_1 \ne k_2` (`1 \le k_1, k_2`),
`\int_0^1 \rho J_m(\lambda_{m,k_1} \rho) J_m(\lambda_{m,k_2} \rho)\, \mathrm{d}\rho = 0`. -/
theorem integral_mul_besselJ_mul_besselJ_eq_zero (m : ℤ) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne : k₁ ≠ k₂) :
    ∫ ρ in (0 : ℝ)..1,
      ρ * Real.besselJ m (neumannEigenvalue m k₁ * ρ) *
        Real.besselJ m (neumannEigenvalue m k₂ * ρ) = 0 := by
  set a : ℝ := neumannEigenvalue m k₁
  set b : ℝ := neumannEigenvalue m k₂
  have ha : 0 < a := neumannEigenvalue_pos m hk₁
  have hb : 0 < b := neumannEigenvalue_pos m hk₂
  have hab : a ≠ b := (strictMonoOn_neumannEigenvalue m).injOn.ne hk₁ hk₂ hne
  have hab_sq : a ^ 2 - b ^ 2 ≠ 0 := by
    have : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
    rw [this]
    exact mul_ne_zero (sub_ne_zero.mpr hab) (by linarith)
  have hda : deriv (Real.besselJ m) a = 0 := deriv_besselJ_neumannEigenvalue m hk₁
  have hdb : deriv (Real.besselJ m) b = 0 := deriv_besselJ_neumannEigenvalue m hk₂
  let F : ℝ → ℝ := fun r ↦
    r * (Real.besselJ m (a * r) * deriv (fun s ↦ Real.besselJ m (b * s)) r -
      deriv (fun s ↦ Real.besselJ m (a * s)) r * Real.besselJ m (b * r)) / (a ^ 2 - b ^ 2)
  have hF_deriv : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (r * Real.besselJ m (a * r) * Real.besselJ m (b * r)) r := fun r _ ↦ by
    have hu := hasDerivAt_besselJ_int_mul m a r
    have hu' := hasDerivAt_deriv_besselJ_int_mul m a r
    have hv := hasDerivAt_besselJ_int_mul m b r
    have hv' := hasDerivAt_deriv_besselJ_int_mul m b r
    have huv : HasDerivAt (fun t : ℝ ↦
        Real.besselJ m (a * t) * deriv (fun s ↦ Real.besselJ m (b * s)) t -
          deriv (fun s ↦ Real.besselJ m (a * s)) t * Real.besselJ m (b * t))
        (Real.besselJ m (a * r) * (b ^ 2 * deriv (deriv (Real.besselJ m)) (b * r)) -
          a ^ 2 * deriv (deriv (Real.besselJ m)) (a * r) * Real.besselJ m (b * r)) r := by
      refine ((hu.mul hv').sub (hu'.mul hv)).congr_deriv ?_
      rw [hu.deriv, hv.deriv]
      ring
    have hnum : HasDerivAt (fun t : ℝ ↦
        t * (Real.besselJ m (a * t) * deriv (fun s ↦ Real.besselJ m (b * s)) t -
          deriv (fun s ↦ Real.besselJ m (a * s)) t * Real.besselJ m (b * t)))
        (1 * (Real.besselJ m (a * r) * deriv (fun s ↦ Real.besselJ m (b * s)) r -
            deriv (fun s ↦ Real.besselJ m (a * s)) r * Real.besselJ m (b * r)) +
          r * (Real.besselJ m (a * r) * (b ^ 2 * deriv (deriv (Real.besselJ m)) (b * r)) -
            a ^ 2 * deriv (deriv (Real.besselJ m)) (a * r) * Real.besselJ m (b * r))) r :=
      (hasDerivAt_id' r).mul huv
    refine (hnum.div_const (a ^ 2 - b ^ 2)).congr_deriv ?_
    rw [div_eq_iff hab_sq, hu.deriv, hv.deriv]
    rcases eq_or_ne r 0 with rfl | hr0
    · have h0 := besselJ_zero_mul_deriv_zero m
      simp only [mul_zero, zero_mul]
      linear_combination (b - a) * h0
    · have hoa := Real.sq_mul_deriv_deriv_besselJ_int_add m (a * r)
      have hob := Real.sq_mul_deriv_deriv_besselJ_int_add m (b * r)
      have hmul : r * (1 * (Real.besselJ m (a * r) * (b * deriv (Real.besselJ m) (b * r)) -
            a * deriv (Real.besselJ m) (a * r) * Real.besselJ m (b * r)) +
          r * (Real.besselJ m (a * r) * (b ^ 2 * deriv (deriv (Real.besselJ m)) (b * r)) -
            a ^ 2 * deriv (deriv (Real.besselJ m)) (a * r) * Real.besselJ m (b * r))) =
          r * (r * Real.besselJ m (a * r) * Real.besselJ m (b * r) * (a ^ 2 - b ^ 2)) := by
        linear_combination Real.besselJ m (a * r) * hob - Real.besselJ m (b * r) * hoa
      exact mul_left_cancel₀ hr0 hmul
  have hcont : Continuous fun r : ℝ ↦ r * Real.besselJ m (a * r) * Real.besselJ m (b * r) :=
    (continuous_id.mul
      ((Real.continuous_besselJ_int m).comp (continuous_const.mul continuous_id))).mul
      ((Real.continuous_besselJ_int m).comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont.intervalIntegrable 0 1)]
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = 0 := by
    dsimp only [F]
    rw [(hasDerivAt_besselJ_int_mul m a 1).deriv, (hasDerivAt_besselJ_int_mul m b 1).deriv]
    simp only [mul_one, hda, hdb]
    ring
  rw [hF1, hF0, sub_zero]

/-- Rescaled Lommel radial $L^2$ identity at `neumannEigenvalue m k` for any `m : \mathbb{Z}`
and `k \ge 1`. -/
theorem integral_mul_besselJ_sq_neumannEigenvalue (m : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ρ in (0 : ℝ)..1, ρ * Real.besselJ m (neumannEigenvalue m k * ρ) ^ 2 =
      (1 / 2) * (1 - (m : ℝ) ^ 2 / neumannEigenvalue m k ^ 2) *
        Real.besselJ m (neumannEigenvalue m k) ^ 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hsq : ∀ x : ℝ, Real.besselJ m x ^ 2 = Real.besselJ m.natAbs x ^ 2 := fun x ↦ by
    rw [besselJ_int_eq_orderSign, mul_pow, orderSign_sq, one_mul]
  have hsq_cast : (m : ℝ) ^ 2 = (m.natAbs : ℝ) ^ 2 := by
    rw [← sq_abs (m : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  simp_rw [hsq]
  rw [hsq_cast, neumannEigenvalue_def, Nat.succ_sub_one]
  exact Real.integral_mul_besselJ_sq_of_deriv_eq_zero m.natAbs
    (Real.besselJDerivNatZero_pos m.natAbs j)
    (Real.deriv_besselJ_besselJDerivNatZero m.natAbs j)

private lemma integral_exp_angular_zero_two_pi (n : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * π), Complex.exp (I * (n : ℂ) * (φ : ℂ)) =
      if n = 0 then 2 * (π : ℂ) else 0 := by
  have h := Complex.integral_exp_angular_besselJ_zero_two_pi n 0
  simp only [zero_mul, sub_zero] at h
  rw [show (fun φ : ℝ ↦ Complex.exp (I * (n : ℂ) * (φ : ℂ))) =
      fun φ : ℝ ↦ Complex.exp (I * ((n : ℂ) * (φ : ℂ))) from
    funext fun φ ↦ congrArg Complex.exp (mul_assoc _ _ _),
    h, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, ← Real.ofReal_besselJ_intCast, Real.besselJ_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, Int.cast_ne_zero.mpr hn]

/-- **Full $L^2(\mathbb{D})$ orthonormality** of the normalized Fourier-Bessel disk harmonics:
`\int_{\mathbb{D}} D_{m_1, k_1}(p) \overline{D_{m_2, k_2}(p)}\, \mathrm{d}p` equals `1` if
`m_1 = m_2` and `k_1 = k_2`, and `0` otherwise. -/
theorem integral_diskHarmonic_mul_conj_diskHarmonic (m₁ m₂ : ℤ) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    ∫ p in unitDisk,
      diskHarmonic m₁ k₁ (diskOrthoNorm m₁ k₁) p *
        starRingEnd ℂ (diskHarmonic m₂ k₂ (diskOrthoNorm m₂ k₂) p) =
      if m₁ = m₂ ∧ k₁ = k₂ then 1 else 0 := by
  let N₁ : ℝ := diskOrthoNorm m₁ k₁
  let N₂ : ℝ := diskOrthoNorm m₂ k₂
  let F : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦
    diskHarmonic m₁ k₁ N₁ p * starRingEnd ℂ (diskHarmonic m₂ k₂ N₂ p)
  have hF_cont : Continuous F :=
    (contDiff_diskHarmonic m₁ k₁ N₁).continuous.mul
      (Complex.continuous_conj.comp (contDiff_diskHarmonic m₂ k₂ N₂).continuous)
  have hF_int : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator F) volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact (hF_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  change ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, F p = _
  rw [← integral_indicator measurableSet_ball,
    integral_eq_polar_euclideanFinTwo_zero_two_pi hF_int]
  have hpolar_eval : ∀ ρ φ : ℝ,
      F (polarVec2D ρ φ) =
        ((N₁ * N₂ * Real.besselJ m₁ (neumannEigenvalue m₁ k₁ * ρ) *
          Real.besselJ m₂ (neumannEigenvalue m₂ k₂ * ρ) : ℝ) : ℂ) *
          Complex.exp (I * ((m₁ - m₂ : ℤ) : ℂ) * (φ : ℂ)) := fun ρ φ ↦ by
    dsimp only [F]
    rw [diskHarmonic_polar, diskHarmonic_polar, map_mul, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (I * (m₂ : ℂ) * (φ : ℂ)) = -I * (m₂ : ℂ) * (φ : ℂ) := by
      simp
    rw [hconj]
    calc (N₁ : ℂ) * (Real.besselJ m₁ (neumannEigenvalue m₁ k₁ * ρ) : ℂ) *
          Complex.exp (I * (m₁ : ℂ) * (φ : ℂ)) *
          ((N₂ : ℂ) * (Real.besselJ m₂ (neumannEigenvalue m₂ k₂ * ρ) : ℂ) *
            Complex.exp (-I * (m₂ : ℂ) * (φ : ℂ)))
        = ((N₁ : ℂ) * (N₂ : ℂ) * (Real.besselJ m₁ (neumannEigenvalue m₁ k₁ * ρ) : ℂ) *
            (Real.besselJ m₂ (neumannEigenvalue m₂ k₂ * ρ) : ℂ)) *
            (Complex.exp (I * (m₁ : ℂ) * (φ : ℂ)) *
              Complex.exp (-I * (m₂ : ℂ) * (φ : ℂ))) := by ring
      _ = _ := by
          rw [← Complex.exp_add]
          have hexp : I * (m₁ : ℂ) * (φ : ℂ) + -I * (m₂ : ℂ) * (φ : ℂ) =
              I * ((m₁ - m₂ : ℤ) : ℂ) * (φ : ℂ) := by
            push_cast; ring
          rw [hexp]
          push_cast; ring
  have hradial : (∫ ρ in Ioi (0 : ℝ), ρ • ∫ φ in (0 : ℝ)..(2 * π),
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator F (polarVec2D ρ φ)) =
      ∫ ρ in Ioi (0 : ℝ), if ρ < 1 then
        ((N₁ * N₂ * (ρ * Real.besselJ m₁ (neumannEigenvalue m₁ k₁ * ρ) *
          Real.besselJ m₂ (neumannEigenvalue m₂ k₂ * ρ)) : ℝ) : ℂ) *
          (if m₁ - m₂ = 0 then 2 * (π : ℂ) else 0) else 0 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_
    by_cases hρ1 : ρ < 1
    · have hmem : ∀ φ : ℝ, polarVec2D ρ φ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        fun φ ↦ by
          rw [Metric.mem_ball, dist_zero_right, norm_polarVec2D_of_nonneg hρ.le]
          exact hρ1
      simp only [hρ1, ↓reduceIte, indicator_of_mem (hmem _), hpolar_eval,
        intervalIntegral.integral_const_mul, integral_exp_angular_zero_two_pi, Complex.real_smul]
      push_cast; ring
    · have hnmem : ∀ φ : ℝ, polarVec2D ρ φ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        fun φ ↦ by
          rw [Metric.mem_ball, dist_zero_right, norm_polarVec2D_of_nonneg hρ.le]
          exact hρ1
      simp [hρ1, indicator_of_notMem (hnmem _)]
  rw [hradial]
  by_cases hm : m₁ = m₂
  · subst hm
    simp only [sub_self, ↓reduceIte, true_and]
    have hrew : (fun ρ : ℝ ↦ if ρ < 1 then
        ((N₁ * N₂ * (ρ * Real.besselJ m₁ (neumannEigenvalue m₁ k₁ * ρ) *
          Real.besselJ m₁ (neumannEigenvalue m₁ k₂ * ρ)) : ℝ) : ℂ) * (2 * (π : ℂ)) else 0) =
        (Iio (1 : ℝ)).indicator fun ρ : ℝ ↦ Complex.ofRealCLM
          ((2 * π * N₁ * N₂) * (ρ * Real.besselJ m₁ (neumannEigenvalue m₁ k₁ * ρ) *
            Real.besselJ m₁ (neumannEigenvalue m₁ k₂ * ρ))) := by
      ext ρ
      by_cases hρ1 : ρ < 1
      · simp only [hρ1, ↓reduceIte, indicator_of_mem (mem_Iio.mpr hρ1), Complex.ofRealCLM_apply]
        push_cast; ring
      · rw [indicator_of_notMem (mt mem_Iio.mp hρ1)]
        simp [hρ1]
    rw [hrew, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hint_rad : IntegrableOn (fun ρ : ℝ ↦
        (2 * π * N₁ * N₂) * (ρ * Real.besselJ m₁ (neumannEigenvalue m₁ k₁ * ρ) *
          Real.besselJ m₁ (neumannEigenvalue m₁ k₂ * ρ))) (Ioc 0 1) volume := by
      have hc : Continuous fun ρ : ℝ ↦
          (2 * π * N₁ * N₂) * (ρ * Real.besselJ m₁ (neumannEigenvalue m₁ k₁ * ρ) *
            Real.besselJ m₁ (neumannEigenvalue m₁ k₂ * ρ)) := by
        fun_prop
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (hc.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one,
      Complex.ofRealCLM.integral_comp_comm hint_rad,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      Complex.ofRealCLM_apply]
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [↓reduceIte]
      have hsq : (fun ρ : ℝ ↦ ρ * Real.besselJ m₁ (neumannEigenvalue m₁ k₁ * ρ) *
          Real.besselJ m₁ (neumannEigenvalue m₁ k₁ * ρ)) =
          fun ρ : ℝ ↦ ρ * Real.besselJ m₁ (neumannEigenvalue m₁ k₁ * ρ) ^ 2 := by
        ext ρ; ring
      rw [hsq, integral_mul_besselJ_sq_neumannEigenvalue m₁ hk₁]
      have hnorm : (2 * π * N₁ * N₁) * ((1 / 2) *
          (1 - (m₁ : ℝ) ^ 2 / neumannEigenvalue m₁ k₁ ^ 2) *
          Real.besselJ m₁ (neumannEigenvalue m₁ k₁) ^ 2) = 1 := by
        have hN : N₁ ^ 2 = (π * (1 - (m₁ : ℝ) ^ 2 / neumannEigenvalue m₁ k₁ ^ 2) *
            Real.besselJ m₁ (neumannEigenvalue m₁ k₁) ^ 2)⁻¹ :=
          diskOrthoNorm_sq m₁ hk₁
        have hden : π * (1 - (m₁ : ℝ) ^ 2 / neumannEigenvalue m₁ k₁ ^ 2) *
            Real.besselJ m₁ (neumannEigenvalue m₁ k₁) ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero Real.pi_ne_zero
            (one_sub_sq_div_neumannEigenvalue_sq_pos m₁ hk₁).ne')
            (pow_ne_zero 2 (besselJ_neumannEigenvalue_ne_zero m₁ hk₁))
        calc (2 * π * N₁ * N₁) * ((1 / 2) *
              (1 - (m₁ : ℝ) ^ 2 / neumannEigenvalue m₁ k₁ ^ 2) *
              Real.besselJ m₁ (neumannEigenvalue m₁ k₁) ^ 2)
            = N₁ ^ 2 * (π * (1 - (m₁ : ℝ) ^ 2 / neumannEigenvalue m₁ k₁ ^ 2) *
                Real.besselJ m₁ (neumannEigenvalue m₁ k₁) ^ 2) := by ring
          _ = 1 := by rw [hN, inv_mul_cancel₀ hden]
      rw [hnorm, Complex.ofReal_one]
    · simp only [hk, ↓reduceIte]
      rw [integral_mul_besselJ_mul_besselJ_eq_zero m₁ hk₁ hk₂ hk, mul_zero, Complex.ofReal_zero]
  · have hsub : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hm
    simp [hm, hsub]

/-! ### McMahon Eigenvalue Asymptotics -/

/-- McMahon asymptotic reference phase `\beta_{m,k} = (k + m / 2 - 3 / 4) \pi`. -/
def mcmahonBeta (m : ℤ) (k : ℕ) : ℝ :=
  ((k : ℝ) + (m : ℝ) / 2 - 3 / 4) * π

/-- Unfolding identity for `mcmahonBeta`. -/
theorem mcmahonBeta_def (m : ℤ) (k : ℕ) :
    mcmahonBeta m k = ((k : ℝ) + (m : ℝ) / 2 - 3 / 4) * π := rfl

private lemma tendsto_besselPhase_sub_hankel_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x : ℝ ↦ Real.besselPhase n x - (x - (n : ℝ) * π / 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ √(x ^ 2 - (n : ℝ) ^ 2) - x) atTop (𝓝 0) := by
    have hev : (fun x : ℝ ↦ √(x ^ 2 - (n : ℝ) ^ 2) - x) =ᶠ[atTop]
        fun x : ℝ ↦ -((n : ℝ) ^ 2) / (√(x ^ 2 - (n : ℝ) ^ 2) + x) := by
      filter_upwards [eventually_gt_atTop (n : ℝ)] with x hx
      have hx0 : 0 < x := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))).trans hx
      rw [eq_div_iff (by positivity : √(x ^ 2 - (n : ℝ) ^ 2) + x ≠ 0)]
      linear_combination Real.sq_sqrt (by nlinarith : 0 ≤ x ^ 2 - (n : ℝ) ^ 2)
    rw [tendsto_congr' hev]
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ (n : ℝ) ^ 2 / x) ?_
      (by simpa using tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (n : ℝ)] with x hx
    have hx0 : 0 < x := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))).trans hx
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (by positivity : 0 < √(x ^ 2 - (n : ℝ) ^ 2) + x)]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hx0
      (by linarith [Real.sqrt_nonneg (x ^ 2 - (n : ℝ) ^ 2)])
  have h2 : Tendsto (fun x : ℝ ↦ (n : ℝ) * Real.arcsin ((n : ℝ) / x)) atTop (𝓝 0) := by
    simpa using ((Real.continuous_arcsin.tendsto 0).comp
      (tendsto_const_nhds.div_atTop tendsto_id)).const_mul (n : ℝ)
  refine (by simpa using h1.add h2 : Tendsto (fun x : ℝ ↦ (√(x ^ 2 - (n : ℝ) ^ 2) - x) +
    (n : ℝ) * Real.arcsin ((n : ℝ) / x)) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ge_atTop (n : ℝ)] with x hx
  rw [Real.besselPhase_of_ge hx, Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

/-- **McMahon asymptotic formula for nonzero angular orders**: for every `m \ne 0`,
`\lambda_{m,k} - \beta_{|m|,k} \to 0` as `k \to \infty`. -/
theorem tendsto_neumannEigenvalue_sub_mcmahonBeta {m : ℤ} (hm : m ≠ 0) :
    Tendsto (fun k : ℕ ↦ neumannEigenvalue m k - mcmahonBeta m.natAbs k) atTop (𝓝 0) := by
  set n : ℕ := m.natAbs
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hm)
  have h1 : Tendsto (fun j : ℕ ↦ Real.besselPhase n (Real.besselJDerivNatZero n j) -
      (Real.besselJDerivNatZero n j - (n : ℝ) * π / 2)) atTop (𝓝 0) :=
    (tendsto_besselPhase_sub_hankel_atTop hn).comp (Real.tendsto_besselJDerivNatZero_atTop n)
  have h2 : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1 / 4) * π -
      Real.besselPhase n (Real.besselJDerivNatZero n j)) atTop (𝓝 0) :=
    Real.tendsto_besselPhase_besselJDerivNatZero_sub hn
  have hsum : Tendsto (fun j : ℕ ↦ Real.besselJDerivNatZero n j -
      (((j : ℝ) + 1) + (n : ℝ) / 2 - 3 / 4) * π) atTop (𝓝 0) := by
    have hneg := (h1.add h2).neg
    rw [add_zero, neg_zero] at hneg
    refine hneg.congr fun j ↦ ?_
    ring
  have hshift : Tendsto (fun k : ℕ ↦ Real.besselJDerivNatZero n (k - 1) -
      (((k - 1 : ℕ) : ℝ) + 1 + (n : ℝ) / 2 - 3 / 4) * π) atTop (𝓝 0) :=
    hsum.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun k hk ↦ by omega⟩)
  refine hshift.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hk]
  rw [neumannEigenvalue_def, mcmahonBeta_def, hcast]
  simp [n]

private lemma eq_of_le_of_deriv_besselJ_one_eq_zero {a b x₁ x₂ : ℝ} (ha0 : 0 ≤ a)
    (hne : ∀ x ∈ Ioo a b, Real.besselJ 1 x ≠ 0) (hx₁_mem : x₁ ∈ Ioo a b)
    (hx₂_mem : x₂ ∈ Ioo a b) (hx₁_deriv : deriv (Real.besselJ 1) x₁ = 0)
    (hx₂_deriv : deriv (Real.besselJ 1) x₂ = 0) (hle : x₁ ≤ x₂) : x₁ = x₂ := by
  by_contra hne_x
  have hx₁₂ : x₁ < x₂ := lt_of_le_of_ne hle hne_x
  let mid : ℝ := (a + b) / 2
  have hab : a < b := hx₁_mem.1.trans (hx₁₂.trans hx₂_mem.2)
  have hmid_mem : mid ∈ Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hmid_ne : Real.besselJ 1 mid ≠ 0 := hne mid hmid_mem
  let σ : ℝ := if 0 < Real.besselJ 1 mid then 1 else -1
  have hσ_ne : σ ≠ 0 := by dsimp only [σ]; split_ifs <;> norm_num
  have hmid_pos : 0 < σ * Real.besselJ 1 mid := by
    dsimp only [σ]; split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.mp h) hmid_ne]
  have hcontJ : Continuous (Real.besselJ 1) := by
    simpa using Real.continuous_besselJ_int 1
  have hdiffJ : Differentiable ℝ (Real.besselJ 1) := by
    simpa using (Real.contDiff_besselJ_int 1).differentiable (by simp)
  let g : ℝ → ℝ := fun x ↦ σ * Real.besselJ 1 x
  have hg_cont : Continuous g := continuous_const.mul hcontJ
  have hg_pos : ∀ x ∈ Ioo a b, 0 < g x := fun x hx ↦ by
    by_contra! hx_le
    obtain ⟨y, hy, hy0⟩ := isPreconnected_Ioo.intermediate_value hx hmid_mem hg_cont.continuousOn
      ⟨hx_le, hmid_pos.le⟩
    exact hne y hy ((mul_eq_zero.mp hy0).resolve_left hσ_ne)
  have hg_d2_neg : ∀ c ∈ Ioo a b, deriv g c = 0 → deriv (deriv g) c < 0 := by
    intro c hc hdc
    have hc_pos : 0 < c := ha0.trans_lt hc.1
    have hdc1 : deriv (Real.besselJ 1) c = 0 := by
      have h1 : deriv g c = σ * deriv (Real.besselJ 1) c := by
        simp only [g, deriv_const_mul_field]
      exact (mul_eq_zero.mp (h1.symm.trans hdc)).resolve_left hσ_ne
    have hc_gt1 : 1 < c := lt_of_lt_of_le
      (by simpa using Real.natCast_lt_besselJDerivNatZero le_rfl 0)
      (Real.besselJDerivNatZero_zero_le_of_deriv_eq_zero 1 hc_pos (by simpa using hdc1))
    have ho := Real.sq_mul_deriv_deriv_besselJ_int_add 1 c
    simp only [Int.cast_one, one_pow] at ho
    have hf : deriv g = fun y ↦ σ * deriv (Real.besselJ 1) y :=
      funext fun y ↦ by simp only [g, deriv_const_mul_field]
    have hd2 : deriv (deriv g) c = σ * deriv (deriv (Real.besselJ 1)) c := by
      rw [hf, deriv_const_mul_field]
    have hmul : c ^ 2 * deriv (deriv g) c = -((c ^ 2 - 1) * g c) := by
      rw [hd2]
      dsimp only [g]
      linear_combination σ * ho - (σ * c) * hdc1
    have hrhs_neg : -((c ^ 2 - 1) * g c) < 0 := by
      have h1 : 0 < c ^ 2 - 1 := by nlinarith
      have h2 : 0 < g c := hg_pos c hc
      nlinarith
    nlinarith [sq_pos_of_pos hc_pos]
  obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨x₁, left_mem_Icc.mpr hx₁₂.le⟩ hg_cont.continuousOn
  have hc_oo : c ∈ Ioo a b := ⟨hx₁_mem.1.trans_le hc_mem.1, hc_mem.2.trans_lt hx₂_mem.2⟩
  have hc_deriv : deriv g c = 0 := by
    rcases eq_or_lt_of_le hc_mem.1 with rfl | hc1
    · simp [g, deriv_const_mul_field, hx₁_deriv]
    · rcases eq_or_lt_of_le hc_mem.2 with rfl | hc2
      · simp [g, deriv_const_mul_field, hx₂_deriv]
      · exact (hc_min.isLocalMin (Icc_mem_nhds hc1 hc2)).deriv_eq_zero
  have hc_d2 : deriv (deriv g) c < 0 := hg_d2_neg c hc_oo hc_deriv
  have hd2_at : HasDerivAt (deriv g) (deriv (deriv g) c) c := by
    have hf : deriv g = fun y ↦ σ * deriv (Real.besselJ 1) y :=
      funext fun y ↦ by simp only [g, deriv_const_mul_field]
    have hdiff1 : DifferentiableAt ℝ (deriv (Real.besselJ 1)) c := by
      simpa using (Real.analyticAt_besselJ_natCast 1 c).deriv.differentiableAt
    rw [hf, deriv_const_mul_field]
    exact hdiff1.hasDerivAt.const_mul σ
  rcases eq_or_lt_of_le hc_mem.2 with rfl | hc2
  · have hslope := Metric.tendsto_nhds.mp
      (hasDerivAt_iff_tendsto_slope_left_right.mp hd2_at).1 _ (sub_pos.mpr hc_d2)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hslope
    let y : ℝ := max x₁ (c - δ / 2)
    have hyc : y < c := max_lt hx₁₂ (by linarith)
    have hx₁y : x₁ ≤ y := le_max_left _ _
    obtain ⟨ξ, hξ, hslope_eq⟩ := exists_deriv_eq_slope g hyc hg_cont.continuousOn
      (fun t _ ↦ (hdiffJ.differentiableAt.const_mul σ).differentiableWithinAt)
    have hξ_mem : ξ ∈ Metric.ball c δ ∩ Iio c :=
      ⟨Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2)]
        linarith [le_max_right x₁ (c - δ / 2), hξ.1]), hξ.2⟩
    have hdist : slope (deriv g) c ξ - deriv (deriv g) c < -deriv (deriv g) c :=
      (abs_lt.mp (by simpa [Real.dist_eq] using hball hξ_mem)).2
    have hsl_neg : deriv g ξ / (ξ - c) < 0 := by
      rw [slope_def_field, hc_deriv, sub_zero] at hdist
      linarith
    have hdξ_pos : 0 < deriv g ξ := by
      by_contra! hle
      exact hsl_neg.not_ge (div_nonneg_of_nonpos hle (sub_neg.mpr hξ.2).le)
    have hgy_lt : g y < g c := by
      rw [eq_div_iff (sub_pos.mpr hyc).ne'] at hslope_eq
      nlinarith [sub_pos.mpr hyc]
    exact hgy_lt.not_ge (hc_min ⟨hx₁y, hyc.le⟩)
  · have hslope := Metric.tendsto_nhds.mp
      (hasDerivAt_iff_tendsto_slope_left_right.mp hd2_at).2 _ (sub_pos.mpr hc_d2)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hslope
    let y : ℝ := min x₂ (c + δ / 2)
    have hcy : c < y := lt_min hc2 (by linarith)
    have hyx₂ : y ≤ x₂ := min_le_left _ _
    obtain ⟨ξ, hξ, hslope_eq⟩ := exists_deriv_eq_slope g hcy hg_cont.continuousOn
      (fun t _ ↦ (hdiffJ.differentiableAt.const_mul σ).differentiableWithinAt)
    have hξ_mem : ξ ∈ Metric.ball c δ ∩ Ioi c :=
      ⟨Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
        linarith [min_le_right x₂ (c + δ / 2), hξ.2]), hξ.1⟩
    have hdist : slope (deriv g) c ξ - deriv (deriv g) c < -deriv (deriv g) c :=
      (abs_lt.mp (by simpa [Real.dist_eq] using hball hξ_mem)).2
    have hsl_neg : deriv g ξ / (ξ - c) < 0 := by
      rw [slope_def_field, hc_deriv, sub_zero] at hdist
      linarith
    have hdξ_neg : deriv g ξ < 0 := by
      by_contra! hge
      exact hsl_neg.not_ge (div_nonneg hge (sub_pos.mpr hξ.1).le)
    have hgy_lt : g y < g c := by
      rw [eq_div_iff (sub_pos.mpr hcy).ne'] at hslope_eq
      nlinarith [sub_pos.mpr hcy]
    exact hgy_lt.not_ge (hc_min ⟨hc_mem.1.trans hcy.le, hyx₂⟩)

private lemma unique_deriv_zero_besselJ_one_Ioo {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hza : Real.besselJ 1 a = 0) (hzb : Real.besselJ 1 b = 0)
    (hne : ∀ x ∈ Ioo a b, Real.besselJ 1 x ≠ 0) :
    ∃! c : ℝ, c ∈ Ioo a b ∧ deriv (Real.besselJ 1) c = 0 := by
  obtain ⟨c₀, hc₀_mem, hc₀_deriv⟩ := exists_deriv_eq_zero hab
    (Real.continuous_besselJ_natCast 1).continuousOn
    (by rw [show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num, hza, hzb])
  have hc₀_d : deriv (Real.besselJ 1) c₀ = 0 := by simpa using hc₀_deriv
  refine ⟨c₀, ⟨hc₀_mem, hc₀_d⟩, fun c₁ ⟨hc₁_mem, hc₁_deriv⟩ ↦ ?_⟩
  rcases le_total c₁ c₀ with hle | hle
  · exact eq_of_le_of_deriv_besselJ_one_eq_zero ha0 hne hc₁_mem hc₀_mem hc₁_deriv hc₀_d hle
  · exact (eq_of_le_of_deriv_besselJ_one_eq_zero ha0 hne hc₀_mem hc₁_mem hc₀_d hc₁_deriv hle).symm

private lemma besselJDerivNatZero_one_mem_Ioo_besselJNatZero (n : ℕ) :
    Real.besselJDerivNatZero 1 n ∈
      Ioo (Real.besselJNatZero 1 n) (Real.besselJNatZero 1 (n + 1)) := by
  have hinterval : ∀ m : ℕ, ∃! c : ℝ,
      c ∈ Ioo (Real.besselJNatZero 1 m) (Real.besselJNatZero 1 (m + 1)) ∧
        deriv (Real.besselJ 1) c = 0 := fun m ↦ by
    refine unique_deriv_zero_besselJ_one_Ioo ?_
      (Real.strictMono_besselJNatZero 1 (Nat.lt_succ_self m)) ?_
      (by simpa using Real.besselJ_besselJNatZero 1 (Nat.succ_pos m)) fun x hx hx0 ↦ ?_
    · cases m with
      | zero => simp
      | succ k => exact (Real.besselJNatZero_pos 1 (Nat.succ_pos k)).le
    · cases m with
      | zero => simp [Real.besselJ_zero]
      | succ k => simpa using Real.besselJ_besselJNatZero 1 (Nat.succ_pos k)
    · have hle : Real.besselJNatZero 1 (m + 1) ≤ x := by
        rw [Real.besselJNatZero_succ]
        exact csInf_le ⟨Real.besselJNatZero 1 m, fun _ hy ↦ hy.1.le⟩
          ⟨hx.1, by simpa using hx0⟩
      linarith [hx.2]
  induction n with
  | zero =>
    obtain ⟨c₀, ⟨hc₀_mem, hc₀_d⟩, _⟩ := hinterval 0
    have hw0_pos : 0 < Real.besselJDerivNatZero 1 0 := Real.besselJDerivNatZero_pos 1 0
    have hw0_le : Real.besselJDerivNatZero 1 0 ≤ c₀ := by
      rw [Real.besselJDerivNatZero_zero]
      exact csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩
        ⟨(Real.besselJNatZero_zero 1 ▸ hc₀_mem.1), by simpa using hc₀_d⟩
    exact ⟨by simpa using hw0_pos, lt_of_le_of_lt hw0_le hc₀_mem.2⟩
  | succ n ih =>
    obtain ⟨c₁, ⟨hc₁_mem, hc₁_d⟩, _⟩ := hinterval (n + 1)
    have hwn_lt_c₁ : Real.besselJDerivNatZero 1 n < c₁ := ih.2.trans hc₁_mem.1
    have hsucc_le : Real.besselJDerivNatZero 1 (n + 1) ≤ c₁ := by
      rw [Real.besselJDerivNatZero_succ]
      exact csInf_le ⟨Real.besselJDerivNatZero 1 n, fun _ hy ↦ hy.1.le⟩
        ⟨hwn_lt_c₁, by simpa using hc₁_d⟩
    have hsucc_lt_top : Real.besselJDerivNatZero 1 (n + 1) < Real.besselJNatZero 1 (n + 2) :=
      lt_of_le_of_lt hsucc_le hc₁_mem.2
    have hsucc_ne : Real.besselJDerivNatZero 1 (n + 1) ≠ Real.besselJNatZero 1 (n + 1) :=
      fun heq ↦ Real.deriv_besselJ_besselJNatZero_ne_zero 1 (Nat.succ_pos n)
        (by rw [← heq]; exact Real.deriv_besselJ_besselJDerivNatZero 1 (n + 1))
    have hsucc_gt : Real.besselJNatZero 1 (n + 1) < Real.besselJDerivNatZero 1 (n + 1) := by
      by_contra! hle
      have hlt_prev : Real.besselJDerivNatZero 1 (n + 1) < Real.besselJNatZero 1 (n + 1) :=
        lt_of_le_of_ne hle hsucc_ne
      have hmem_prev : Real.besselJDerivNatZero 1 (n + 1) ∈
          Ioo (Real.besselJNatZero 1 n) (Real.besselJNatZero 1 (n + 1)) :=
        ⟨ih.1.trans (Real.strictMono_besselJDerivNatZero 1 (Nat.lt_succ_self n)), hlt_prev⟩
      obtain ⟨_, _, huniq⟩ := hinterval n
      have heq1 := huniq (Real.besselJDerivNatZero 1 (n + 1))
        ⟨hmem_prev, by simpa using Real.deriv_besselJ_besselJDerivNatZero 1 (n + 1)⟩
      have heq2 := huniq (Real.besselJDerivNatZero 1 n)
        ⟨ih, by simpa using Real.deriv_besselJ_besselJDerivNatZero 1 n⟩
      exact (Real.strictMono_besselJDerivNatZero 1 (Nat.lt_succ_self n)).ne
        (heq2.trans heq1.symm)
    exact ⟨hsucc_gt, hsucc_lt_top⟩

private lemma abs_le_three_pi_div_two_mul_abs_sin {θ : ℝ} (hθ : |θ| ≤ 3 * π / 4) :
    |θ| ≤ (3 * π / 2) * |Real.sin θ| := by
  by_cases hhalf : |θ| ≤ π / 2
  · have h1 := Real.mul_abs_le_abs_sin hhalf
    have hpi : (π / 2) * (2 / π) = 1 := by field_simp [Real.pi_ne_zero]
    have h2 : |θ| ≤ (π / 2) * |Real.sin θ| := by
      calc |θ| = ((π / 2) * (2 / π)) * |θ| := by rw [hpi, one_mul]
        _ = (π / 2) * (2 / π * |θ|) := by ring
        _ ≤ (π / 2) * |Real.sin θ| := mul_le_mul_of_nonneg_left h1 (by positivity)
    exact h2.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) (abs_nonneg _))
  · push Not at hhalf
    set u : ℝ := |θ| - π / 2
    have hu0 : 0 ≤ u := sub_nonneg.mpr hhalf.le
    have hu_le : u ≤ π / 4 := by dsimp only [u]; linarith
    have hcos := Real.one_sub_mul_le_cos hu0 (hu_le.trans (by linarith [Real.pi_pos]))
    have h12 : (1 / 2 : ℝ) ≤ Real.cos u := by
      have hmul : 2 / π * u ≤ 1 / 2 := by
        calc 2 / π * u ≤ 2 / π * (π / 4) := mul_le_mul_of_nonneg_left hu_le (by positivity)
          _ = 1 / 2 := by field_simp [Real.pi_ne_zero]; ring
      linarith
    have hsin_eq : Real.cos u = Real.sin |θ| := by
      rw [show |θ| = u + π / 2 by dsimp only [u]; ring, Real.sin_add_pi_div_two]
    have habs_sin : (1 / 2 : ℝ) ≤ |Real.sin θ| := by
      have hθ_bd : -θ ≤ 3 * π / 4 ∧ θ ≤ 3 * π / 4 := by
        have hab := abs_le.mp hθ
        exact ⟨by linarith [hab.1], hab.2⟩
      have hsin_abs : Real.sin |θ| = |Real.sin θ| := by
        rcases le_total 0 θ with h0 | h0
        · rw [abs_of_nonneg h0,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
              (by linarith [Real.pi_pos, hθ_bd.2]))]
        · have h1 : 0 ≤ Real.sin (-θ) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
              (by linarith [Real.pi_pos, hθ_bd.1])
          calc Real.sin |θ| = Real.sin (-θ) := by rw [abs_of_nonpos h0]
            _ = |Real.sin (-θ)| := (abs_of_nonneg h1).symm
            _ = |-Real.sin θ| := by rw [Real.sin_neg]
            _ = |Real.sin θ| := abs_neg _
      exact h12.trans_eq (hsin_eq.trans hsin_abs)
    calc |θ| ≤ 3 * π / 4 := hθ
      _ = (3 * π / 2) * (1 / 2) := by ring
      _ ≤ (3 * π / 2) * |Real.sin θ| := mul_le_mul_of_nonneg_left habs_sin (by positivity)

/-- **McMahon asymptotic formula for `m = 0` (shifted index)**:
`\lambda_{0,k} - \beta_{0, k+1} \to 0` as `k \to \infty`, because `x = 0` is excluded from
positive roots of `J_0' = -J_1` and `\lambda_{0,k} = j_{1,k}`. -/
theorem tendsto_neumannEigenvalue_zero_sub_mcmahonBeta_succ :
    Tendsto (fun k : ℕ ↦ neumannEigenvalue 0 k - mcmahonBeta 0 (k + 1)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  let x : ℕ → ℝ := fun n ↦ Real.besselJNatZero 1 (n + 1)
  let θ : ℕ → ℝ := fun n ↦ x n - ((n : ℝ) + 5 / 4) * π
  have heq : (fun n : ℕ ↦ neumannEigenvalue 0 (n + 1) - mcmahonBeta 0 (n + 1 + 1)) = θ := by
    ext n
    rw [neumannEigenvalue_def, Int.natAbs_zero, Nat.add_sub_cancel,
      Real.besselJDerivNatZero_zero_eq_besselJNatZero, mcmahonBeta_def]
    simp only [Int.cast_zero, zero_div, add_zero, Nat.cast_add]
    dsimp only [θ, x]
    ring
  rw [heq]
  have h1 := tendsto_neumannEigenvalue_sub_mcmahonBeta (m := 1) one_ne_zero
  have hlow_lim : Tendsto (fun n : ℕ ↦
      Real.besselJDerivNatZero 1 n - ((n : ℝ) + 5 / 4) * π) atTop (𝓝 (-(π / 2))) := by
    have hshift := (h1.comp (tendsto_add_atTop_nat 1)).sub_const (π / 2)
    rw [zero_sub] at hshift
    refine hshift.congr fun n ↦ ?_
    simp only [Function.comp_apply, neumannEigenvalue_def, Int.natAbs_one, Nat.add_sub_cancel,
      mcmahonBeta_def, Nat.cast_add, Nat.cast_one]
    ring
  have hhigh_lim : Tendsto (fun n : ℕ ↦
      Real.besselJDerivNatZero 1 (n + 1) - ((n : ℝ) + 5 / 4) * π) atTop (𝓝 (π / 2)) := by
    have hshift := (h1.comp (tendsto_add_atTop_nat 2)).add_const (π / 2)
    rw [zero_add] at hshift
    refine hshift.congr fun n ↦ ?_
    simp only [Function.comp_apply, neumannEigenvalue_def, Int.natAbs_one, mcmahonBeta_def,
      Nat.cast_add, Nat.cast_ofNat, show n + 2 - 1 = n + 1 by omega]
    ring
  have hθ_bd : ∀ᶠ n in atTop, |θ n| ≤ 3 * π / 4 := by
    filter_upwards [hlow_lim.eventually (Ioi_mem_nhds (by linarith [Real.pi_pos] :
        -3 * π / 4 < -(π / 2))),
      hhigh_lim.eventually (Iio_mem_nhds (by linarith [Real.pi_pos] :
        π / 2 < 3 * π / 4))] with n hlo hhi
    have hinter := besselJDerivNatZero_one_mem_Ioo_besselJNatZero n
    have hinter1 := besselJDerivNatZero_one_mem_Ioo_besselJNatZero (n + 1)
    rw [abs_le]
    dsimp only [θ, x]
    constructor <;> linarith [hinter.2, hinter1.1]
  obtain ⟨C, hC, hbd⟩ := Real.exists_abs_besselJ_sub_hankelCosApprox_le
    (ν := 1) (by norm_num) 1
  set c₁ : ℝ := Real.hankelCoeff 1 1
  have hsin_eq : ∀ n : ℕ, |Real.sin (θ n)| = |Real.cos (Real.hankelPhase 1 (x n))| := fun n ↦ by
    rw [Real.hankelPhase_def, show x n - 1 * π / 2 - π / 4 =
        (θ n + π / 2) + (n : ℝ) * π by dsimp only [θ]; ring,
      Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, mul_zero, sub_zero,
      Real.cos_add_pi_div_two, abs_mul, abs_neg, abs_neg_one_pow, mul_one]
  have hsin_le : ∀ n : ℕ, |Real.sin (θ n)| ≤
      √(π / 2) * C * x n ^ (-2 : ℝ) + |c₁| * (x n)⁻¹ := fun n ↦ by
    have hx_gt1 : 1 < x n := by
      dsimp only [x]
      rw [← Real.besselJDerivNatZero_zero_eq_besselJNatZero]
      exact Real.one_lt_besselJDerivNatZero_zero n
    have hx_pos : 0 < x n := zero_lt_one.trans hx_gt1
    have hJ0 : Real.besselJ 1 (x n) = 0 := by
      dsimp only [x]
      simpa using Real.besselJ_besselJNatZero 1 (Nat.succ_pos n)
    have herr := hbd (x n) hx_gt1.le
    rw [hJ0, zero_sub, abs_neg] at herr
    have happrox : Real.hankelCosApprox 1 1 (x n) =
        √(2 / (π * x n)) * (Real.cos (Real.hankelPhase 1 (x n)) -
          Real.sin (Real.hankelPhase 1 (x n)) * (c₁ * (x n)⁻¹)) := by
      rw [Real.hankelCosApprox_def,
        show Real.hankelEvenPoly 1 1 (x n) = 1 by
          rw [Real.hankelEvenPoly_succ, Real.hankelEvenPoly_zero]; simp,
        show Real.hankelOddPoly 1 1 (x n) = c₁ * (x n)⁻¹ by
          rw [Real.hankelOddPoly_succ, Real.hankelOddPoly_zero]; simp [c₁],
        mul_one]
    have hpref_pos : 0 < √(2 / (π * x n)) := Real.sqrt_pos.mpr (by positivity)
    have hcos_tri : √(2 / (π * x n)) * |Real.cos (Real.hankelPhase 1 (x n))| ≤
        |Real.hankelCosApprox 1 1 (x n)| +
          √(2 / (π * x n)) * |Real.sin (Real.hankelPhase 1 (x n)) * (c₁ * (x n)⁻¹)| := by
      rw [happrox, abs_mul, abs_of_pos hpref_pos, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hpref_pos.le
      calc |Real.cos (Real.hankelPhase 1 (x n))|
          = |(Real.cos (Real.hankelPhase 1 (x n)) -
              Real.sin (Real.hankelPhase 1 (x n)) * (c₁ * (x n)⁻¹)) +
              Real.sin (Real.hankelPhase 1 (x n)) * (c₁ * (x n)⁻¹)| := by ring_nf
        _ ≤ |Real.cos (Real.hankelPhase 1 (x n)) -
              Real.sin (Real.hankelPhase 1 (x n)) * (c₁ * (x n)⁻¹)| +
              |Real.sin (Real.hankelPhase 1 (x n)) * (c₁ * (x n)⁻¹)| := abs_add_le _ _
    have hrem_le : √(2 / (π * x n)) * |Real.sin (Real.hankelPhase 1 (x n)) * (c₁ * (x n)⁻¹)| ≤
        √(2 / (π * x n)) * (|c₁| * (x n)⁻¹) := by
      calc √(2 / (π * x n)) * |Real.sin (Real.hankelPhase 1 (x n)) * (c₁ * (x n)⁻¹)|
          = √(2 / (π * x n)) * (|Real.sin (Real.hankelPhase 1 (x n))| * (|c₁| * (x n)⁻¹)) := by
              rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hx_pos)]
        _ ≤ √(2 / (π * x n)) * (1 * (|c₁| * (x n)⁻¹)) := by
              gcongr
              exact Real.abs_sin_le_one _
        _ = √(2 / (π * x n)) * (|c₁| * (x n)⁻¹) := by rw [one_mul]
    have hcomb : √(2 / (π * x n)) * |Real.cos (Real.hankelPhase 1 (x n))| ≤
        C * x n ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2)) + √(2 / (π * x n)) * (|c₁| * (x n)⁻¹) :=
      hcos_tri.trans (add_le_add herr hrem_le)
    have hinv_pos : 0 < √(π * x n / 2) := Real.sqrt_pos.mpr (by positivity)
    have hinv_mul : √(π * x n / 2) * √(2 / (π * x n)) = 1 := by
      rw [← Real.sqrt_mul (by positivity),
        show (π * x n / 2) * (2 / (π * x n)) = 1 by field_simp [Real.pi_ne_zero, hx_pos.ne'],
        Real.sqrt_one]
    have hmul := mul_le_mul_of_nonneg_left hcomb hinv_pos.le
    rw [← mul_assoc, hinv_mul, one_mul, mul_add, ← mul_assoc, ← mul_assoc, hinv_mul, one_mul,
      ← hsin_eq n] at hmul
    have hrpow : √(π * x n / 2) * (C * x n ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2))) =
        √(π / 2) * C * x n ^ (-2 : ℝ) := by
      have hrt : √(π * x n / 2) = √(π / 2) * x n ^ (1 / 2 : ℝ) := by
        rw [show π * x n / 2 = (π / 2) * x n by ring, Real.sqrt_mul (by positivity)]
        conv_lhs => rhs; rw [Real.sqrt_eq_rpow]
      rw [hrt]
      calc √(π / 2) * x n ^ (1 / 2 : ℝ) * (C * x n ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2)))
          = √(π / 2) * C * (x n ^ (1 / 2 : ℝ) * x n ^ (-(5 / 2 : ℝ))) := by norm_num; ring
        _ = √(π / 2) * C * x n ^ (-2 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
    linarith
  have hx_top : Tendsto x atTop atTop :=
    (Real.tendsto_besselJNatZero_atTop 1).comp (tendsto_add_atTop_nat 1)
  have hsin_lim : Tendsto (fun n : ℕ ↦ |Real.sin (θ n)|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) hsin_le ?_
    have ht1 : Tendsto (fun n : ℕ ↦ √(π / 2) * C * x n ^ (-2 : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp hx_top
        |>.const_mul (√(π / 2) * C)
    have ht2 : Tendsto (fun n : ℕ ↦ |c₁| * (x n)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hx_top).const_mul |c₁|
    simpa using ht1.add ht2
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ (3 * π / 2) * |Real.sin (θ n)|) ?_
    (by simpa using hsin_lim.const_mul (3 * π / 2))
  filter_upwards [hθ_bd] with n hn_bd
  rw [Real.norm_eq_abs]
  exact abs_le_three_pi_div_two_mul_abs_sin hn_bd

/-- **Order-`0` McMahon offset limit**: `\lambda_{0,k} - \beta_{0,k} \to \pi` as `k \to \infty`. -/
theorem tendsto_neumannEigenvalue_zero_sub_mcmahonBeta :
    Tendsto (fun k : ℕ ↦ neumannEigenvalue 0 k - mcmahonBeta 0 k) atTop (𝓝 π) := by
  have h := tendsto_neumannEigenvalue_zero_sub_mcmahonBeta_succ.add_const π
  rw [zero_add] at h
  refine h.congr fun k ↦ ?_
  simp only [mcmahonBeta_def, Int.cast_zero, zero_div, add_zero, Nat.cast_add, Nat.cast_one]
  ring

/-- **Failure of the unshifted `m = 0` McMahon phase**: `\lambda_{0,k} - \beta_{0,k}` does not
converge to `0` as `k \to \infty`. -/
theorem not_tendsto_neumannEigenvalue_zero_sub_mcmahonBeta :
    ¬ Tendsto (fun k : ℕ ↦ neumannEigenvalue 0 k - mcmahonBeta 0 k) atTop (𝓝 0) := by
  intro h0
  exact Real.pi_ne_zero (tendsto_nhds_unique tendsto_neumannEigenvalue_zero_sub_mcmahonBeta h0)

/-- **Asymptotic eigenvalue spacing**: consecutive Neumann eigenvalues satisfy
`\lambda_{m, k+1} - \lambda_{m, k} \to \pi` as `k \to \infty` for every integer order `m`. -/
theorem tendsto_neumannEigenvalue_succ_sub (m : ℤ) :
    Tendsto (fun k : ℕ ↦ neumannEigenvalue m (k + 1) - neumannEigenvalue m k) atTop (𝓝 π) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have h := ((tendsto_neumannEigenvalue_zero_sub_mcmahonBeta_succ.comp
        (tendsto_add_atTop_nat 1)).sub
        tendsto_neumannEigenvalue_zero_sub_mcmahonBeta_succ).add_const π
    rw [sub_self, zero_add] at h
    refine h.congr fun k ↦ ?_
    simp only [Function.comp_apply, mcmahonBeta_def, Int.cast_zero, zero_div, add_zero,
      Nat.cast_add, Nat.cast_one]
    ring
  · have h := (((tendsto_neumannEigenvalue_sub_mcmahonBeta hm).comp
        (tendsto_add_atTop_nat 1)).sub
        (tendsto_neumannEigenvalue_sub_mcmahonBeta hm)).add_const π
    rw [sub_self, zero_add] at h
    refine h.congr fun k ↦ ?_
    simp only [Function.comp_apply, mcmahonBeta_def, Nat.cast_add, Nat.cast_one]
    ring

end Papers.arxiv_2609_26537

end
