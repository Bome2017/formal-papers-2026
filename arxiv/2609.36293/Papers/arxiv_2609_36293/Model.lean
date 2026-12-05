module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rommel Tchinda Djeudjo, Timoteo Carletti,
   Kevin P. O'Keeffe, "Delay-induced multistability in one-dimensional swarmalators with common
   intrinsic frequency", arXiv:2609.36293 (v1), https://arxiv.org/abs/2609.36293. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Delayed One-Dimensional Swarmalator Model with Common Intrinsic Frequency

This module formalizes Section II (`Model`) of Rommel Tchinda Djeudjo, Timoteo Carletti, and
K. P. O'Keeffe, *Delay-induced multistability in one-dimensional swarmalators with common
intrinsic frequency* (`arXiv:2609.36293v1`).

## Main declarations

* `sumCoupling`, `diffCoupling`, `origSpatialCoupling`, `origPhaseCoupling`: linear change of
  coupling parameters $K = (J' + K') / 2$, $J = (J' - K') / 2$ between original $(x, \theta)$
  coordinates and sum/difference $(\xi, \eta)$ coordinates.
* `sumMeanField`, `diffMeanField`, `sumOrderParam`, `diffOrderParam`: complex and scalar Kuramoto
  order parameters $r e^{i\phi} = \langle e^{i\xi}\rangle$ and
  $s e^{i\psi} = \langle e^{i\eta}\rangle$ built on `Dynamics.kuramotoMeanField` and
  `Dynamics.kuramotoOrderParam`.
* `IsOrigDelayedSwarmalatorSol`, `IsTransformedDelayedSwarmalatorSol`: exact delayed differential
  equation systems in original $(x_i, \theta_i)$ and transformed $(\xi_i, \eta_i)$ coordinates,
  together with `isTransformedDelayedSwarmalatorSol_iff_orig`.
* `rotating_frame_invariance_of_mul_two_pi`: exact elimination of $\omega$ via a co-rotating frame
  when $\omega \tau \in 2\pi \mathbb{Z}$.
* `time_rescaling_invariance`: exact dimensionless time rescaling $\tilde{t} = J t$ for $J > 0$.
* `uniformLattice`, `asyncTrajSum`, `asyncTrajDiff`, `syncTrajSum`, `syncTrajDiff`,
  `phaseWaveTrajSum`, `phaseWaveTrajDiff`: canonical collective state trajectories.

## Source correspondence

* Section II (`Model`, Eqs. (1)–(6)), `OKeeffeEtAl.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_36293

open Complex Real

/-! ### Coupling and Coordinate Transformations -/

/-- Same-coordinate coupling $K = (J' + K') / 2$ in the $(\xi, \eta)$ decomposition. -/
@[expose] noncomputable def sumCoupling (J' K' : ℝ) : ℝ := (J' + K') / 2

/-- Cross-coordinate coupling $J = (J' - K') / 2$ in the $(\xi, \eta)$ decomposition. -/
@[expose] noncomputable def diffCoupling (J' K' : ℝ) : ℝ := (J' - K') / 2

/-- Original spatial coupling $J' = K + J$ recovered from transformed couplings $(J, K)$. -/
@[expose] def origSpatialCoupling (J K : ℝ) : ℝ := K + J

/-- Original phase coupling $K' = K - J$ recovered from transformed couplings $(J, K)$. -/
@[expose] def origPhaseCoupling (J K : ℝ) : ℝ := K - J

theorem sumCoupling_def (J' K' : ℝ) : sumCoupling J' K' = (J' + K') / 2 := rfl

theorem diffCoupling_def (J' K' : ℝ) : diffCoupling J' K' = (J' - K') / 2 := rfl

theorem origSpatialCoupling_def (J K : ℝ) : origSpatialCoupling J K = K + J := rfl

theorem origPhaseCoupling_def (J K : ℝ) : origPhaseCoupling J K = K - J := rfl

@[simp]
theorem origSpatialCoupling_sumCoupling_diffCoupling (J' K' : ℝ) :
    origSpatialCoupling (diffCoupling J' K') (sumCoupling J' K') = J' := by
  simp [origSpatialCoupling, sumCoupling, diffCoupling]
  ring

@[simp]
theorem origPhaseCoupling_sumCoupling_diffCoupling (J' K' : ℝ) :
    origPhaseCoupling (diffCoupling J' K') (sumCoupling J' K') = K' := by
  simp [origPhaseCoupling, sumCoupling, diffCoupling]
  ring

@[simp]
theorem sumCoupling_orig (J K : ℝ) :
    sumCoupling (origSpatialCoupling J K) (origPhaseCoupling J K) = K := by
  simp [sumCoupling, origSpatialCoupling, origPhaseCoupling]

@[simp]
theorem diffCoupling_orig (J K : ℝ) :
    diffCoupling (origSpatialCoupling J K) (origPhaseCoupling J K) = J := by
  simp [diffCoupling, origSpatialCoupling, origPhaseCoupling]

/-- Sum coordinate $\xi = x + \theta$. -/
@[expose] def sumCoord (x θ : ℝ) : ℝ := x + θ

/-- Difference coordinate $\eta = x - \theta$. -/
@[expose] def diffCoord (x θ : ℝ) : ℝ := x - θ

theorem sumCoord_def (x θ : ℝ) : sumCoord x θ = x + θ := rfl

theorem diffCoord_def (x θ : ℝ) : diffCoord x θ = x - θ := rfl

@[simp]
theorem sumCoord_add_diffCoord (x θ : ℝ) : sumCoord x θ + diffCoord x θ = 2 * x := by
  simp [sumCoord, diffCoord]
  ring

@[simp]
theorem sumCoord_sub_diffCoord (x θ : ℝ) : sumCoord x θ - diffCoord x θ = 2 * θ := by
  simp [sumCoord, diffCoord]
  ring

/-! ### Complex and Scalar Order Parameters -/

/-- Complex order parameter $r e^{i\phi} = N^{-1} \sum_{j=0}^{N-1} e^{i\xi_j}$. -/
@[expose] noncomputable def sumMeanField (N : ℕ) (ξ : Fin N → ℝ) : ℂ :=
  Dynamics.kuramotoMeanField N ξ

/-- Complex order parameter $s e^{i\psi} = N^{-1} \sum_{j=0}^{N-1} e^{i\eta_j}$. -/
@[expose] noncomputable def diffMeanField (N : ℕ) (η : Fin N → ℝ) : ℂ :=
  Dynamics.kuramotoMeanField N η

/-- Scalar order parameter $r = \lvert N^{-1} \sum_{j=0}^{N-1} e^{i\xi_j}\rvert \in [0, 1]$. -/
@[expose] noncomputable def sumOrderParam (N : ℕ) (ξ : Fin N → ℝ) : ℝ :=
  Dynamics.kuramotoOrderParam N ξ

/-- Scalar order parameter $s = \lvert N^{-1} \sum_{j=0}^{N-1} e^{i\eta_j}\rvert \in [0, 1]$. -/
@[expose] noncomputable def diffOrderParam (N : ℕ) (η : Fin N → ℝ) : ℝ :=
  Dynamics.kuramotoOrderParam N η

theorem sumMeanField_def (N : ℕ) (ξ : Fin N → ℝ) :
    sumMeanField N ξ = Dynamics.kuramotoMeanField N ξ := rfl

theorem diffMeanField_def (N : ℕ) (η : Fin N → ℝ) :
    diffMeanField N η = Dynamics.kuramotoMeanField N η := rfl

theorem sumOrderParam_def (N : ℕ) (ξ : Fin N → ℝ) :
    sumOrderParam N ξ = Dynamics.kuramotoOrderParam N ξ := rfl

theorem diffOrderParam_def (N : ℕ) (η : Fin N → ℝ) :
    diffOrderParam N η = Dynamics.kuramotoOrderParam N η := rfl

/-- Rotating the complex Kuramoto mean field by $e^{-i\alpha}$ and taking the imaginary part
recovers $N^{-1} \sum_{j=0}^{N-1} \sin(\phi_j - \alpha)$ without polar-angle singularities at
zero order parameter. -/
theorem im_exp_neg_mul_kuramotoMeanField (N : ℕ) (ϕ : Fin N → ℝ) (α : ℝ) :
    (Complex.exp (-Complex.I * (α : ℂ)) * Dynamics.kuramotoMeanField N ϕ).im =
      ((N : ℝ)⁻¹) * ∑ j : Fin N, Real.sin (ϕ j - α) := by
  rw [Dynamics.kuramotoMeanField_def]
  have hmul :
      Complex.exp (-Complex.I * (α : ℂ)) *
        (((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N, Complex.exp (Complex.I * (ϕ j : ℂ))) =
      ((((N : ℝ)⁻¹ : ℝ) : ℂ)) * ∑ j : Fin N, Complex.exp (((ϕ j - α : ℝ) : ℂ) * Complex.I) := by
    rw [mul_left_comm, Finset.mul_sum, Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_add (-Complex.I * (α : ℂ)) (Complex.I * (ϕ j : ℂ))]
    congr 2
    simp only [Complex.ofReal_sub]
    ring
  rw [hmul, Complex.im_ofReal_mul, Complex.im_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.exp_ofReal_mul_I_im]

/-- Whenever $r e^{i\phi} = \langle e^{i\phi_{\bullet}}\rangle$, the mean-field sine coupling
$r \sin(\phi - \alpha)$ equals $N^{-1} \sum_{j=0}^{N-1} \sin(\phi_j - \alpha)$. -/
theorem mul_sin_sub_eq_mean_sin {N : ℕ} {ϕ : Fin N → ℝ} {r φ : ℝ}
    (hpolar : (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) = Dynamics.kuramotoMeanField N ϕ)
    (α : ℝ) :
    r * Real.sin (φ - α) = ((N : ℝ)⁻¹) * ∑ j : Fin N, Real.sin (ϕ j - α) := by
  rw [← im_exp_neg_mul_kuramotoMeanField, ← hpolar]
  have hrot :
      Complex.exp (-Complex.I * (α : ℂ)) * ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
        (r : ℂ) * Complex.exp (((φ - α : ℝ) : ℂ) * Complex.I) := by
    rw [mul_left_comm, ← Complex.exp_add (-Complex.I * (α : ℂ)) (Complex.I * (φ : ℂ))]
    congr 2
    simp only [Complex.ofReal_sub]
    ring
  rw [hrot, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-! ### Delayed One-Dimensional Swarmalator Dynamics -/

/-- Right-hand side of the spatial velocity equation (Eq. (1)) with $\nu'_i = 0$. -/
noncomputable def origSpatialRHS (N : ℕ) (J' τ : ℝ) (x θ : ℝ → Fin N → ℝ)
    (t : ℝ) (i : Fin N) : ℝ :=
  (J' / (N : ℝ)) *
    ∑ j : Fin N, Real.sin (x (t - τ) j - x t i) * Real.cos (θ (t - τ) j - θ t i)

/-- Right-hand side of the phase velocity equation (Eq. (2)) with common intrinsic frequency
$\omega'_i = \omega$. -/
noncomputable def origPhaseRHS (N : ℕ) (K' ω τ : ℝ) (x θ : ℝ → Fin N → ℝ)
    (t : ℝ) (i : Fin N) : ℝ :=
  ω + (K' / (N : ℝ)) *
    ∑ j : Fin N, Real.sin (θ (t - τ) j - θ t i) * Real.cos (x (t - τ) j - x t i)

/-- A global classical solution $(x(t), \theta(t))$ of the delayed one-dimensional swarmalator
system (Eqs. (1)–(2)) with zero spatial drift and common intrinsic frequency $\omega$. -/
def IsOrigDelayedSwarmalatorSol (N : ℕ) (J' K' ω τ : ℝ) (x θ : ℝ → Fin N → ℝ) : Prop :=
  ∀ (t : ℝ) (i : Fin N),
    HasDerivAt (fun s ↦ x s i) (origSpatialRHS N J' τ x θ t i) t ∧
      HasDerivAt (fun s ↦ θ s i) (origPhaseRHS N K' ω τ x θ t i) t

theorem isOrigDelayedSwarmalatorSol_iff (N : ℕ) (J' K' ω τ : ℝ) (x θ : ℝ → Fin N → ℝ) :
    IsOrigDelayedSwarmalatorSol N J' K' ω τ x θ ↔
      ∀ (t : ℝ) (i : Fin N),
        HasDerivAt (fun s ↦ x s i) (origSpatialRHS N J' τ x θ t i) t ∧
          HasDerivAt (fun s ↦ θ s i) (origPhaseRHS N K' ω τ x θ t i) t :=
  Iff.rfl

/-- Right-hand side of the transformed $\xi_i$ equation (Eq. (5)). -/
noncomputable def sumCoordRHS (N : ℕ) (J K ω τ : ℝ) (ξ η : ℝ → Fin N → ℝ)
    (t : ℝ) (i : Fin N) : ℝ :=
  ω + K * (Complex.exp (-Complex.I * (ξ t i : ℂ)) * sumMeanField N (ξ (t - τ))).im +
    J * (Complex.exp (-Complex.I * (η t i : ℂ)) * diffMeanField N (η (t - τ))).im

/-- Right-hand side of the transformed $\eta_i$ equation (Eq. (6)). -/
noncomputable def diffCoordRHS (N : ℕ) (J K ω τ : ℝ) (ξ η : ℝ → Fin N → ℝ)
    (t : ℝ) (i : Fin N) : ℝ :=
  -ω + J * (Complex.exp (-Complex.I * (ξ t i : ℂ)) * sumMeanField N (ξ (t - τ))).im +
    K * (Complex.exp (-Complex.I * (η t i : ℂ)) * diffMeanField N (η (t - τ))).im

theorem sumCoordRHS_eq_sum (N : ℕ) (J K ω τ : ℝ) (ξ η : ℝ → Fin N → ℝ)
    (t : ℝ) (i : Fin N) :
    sumCoordRHS N J K ω τ ξ η t i =
      ω + (K / (N : ℝ)) * ∑ j : Fin N, Real.sin (ξ (t - τ) j - ξ t i) +
        (J / (N : ℝ)) * ∑ j : Fin N, Real.sin (η (t - τ) j - η t i) := by
  simp only [sumCoordRHS, sumMeanField_def, diffMeanField_def,
    im_exp_neg_mul_kuramotoMeanField, div_eq_mul_inv]
  ring

theorem diffCoordRHS_eq_sum (N : ℕ) (J K ω τ : ℝ) (ξ η : ℝ → Fin N → ℝ)
    (t : ℝ) (i : Fin N) :
    diffCoordRHS N J K ω τ ξ η t i =
      -ω + (J / (N : ℝ)) * ∑ j : Fin N, Real.sin (ξ (t - τ) j - ξ t i) +
        (K / (N : ℝ)) * ∑ j : Fin N, Real.sin (η (t - τ) j - η t i) := by
  simp only [diffCoordRHS, sumMeanField_def, diffMeanField_def,
    im_exp_neg_mul_kuramotoMeanField, div_eq_mul_inv]
  ring

/-- A global classical solution $(\xi(t), \eta(t))$ of the transformed delayed swarmalator
system (Eqs. (5)–(6)). -/
def IsTransformedDelayedSwarmalatorSol (N : ℕ) (J K ω τ : ℝ) (ξ η : ℝ → Fin N → ℝ) : Prop :=
  ∀ (t : ℝ) (i : Fin N),
    HasDerivAt (fun s ↦ ξ s i) (sumCoordRHS N J K ω τ ξ η t i) t ∧
      HasDerivAt (fun s ↦ η s i) (diffCoordRHS N J K ω τ ξ η t i) t

theorem isTransformedDelayedSwarmalatorSol_iff (N : ℕ) (J K ω τ : ℝ) (ξ η : ℝ → Fin N → ℝ) :
    IsTransformedDelayedSwarmalatorSol N J K ω τ ξ η ↔
      ∀ (t : ℝ) (i : Fin N),
        HasDerivAt (fun s ↦ ξ s i) (sumCoordRHS N J K ω τ ξ η t i) t ∧
          HasDerivAt (fun s ↦ η s i) (diffCoordRHS N J K ω τ ξ η t i) t :=
  Iff.rfl

private lemma orig_add_phase_rhs_eq_sumCoordRHS (N : ℕ) (J' K' ω τ : ℝ)
    (x θ : ℝ → Fin N → ℝ) (t : ℝ) (i : Fin N) :
    origSpatialRHS N J' τ x θ t i + origPhaseRHS N K' ω τ x θ t i =
      sumCoordRHS N (diffCoupling J' K') (sumCoupling J' K') ω τ
        (fun s j ↦ sumCoord (x s j) (θ s j)) (fun s j ↦ diffCoord (x s j) (θ s j)) t i := by
  rw [sumCoordRHS_eq_sum]
  simp only [origSpatialRHS, origPhaseRHS, sumCoupling, diffCoupling, sumCoord, diffCoord]
  have hsum :
      J' * ∑ j : Fin N, Real.sin (x (t - τ) j - x t i) * Real.cos (θ (t - τ) j - θ t i) +
        K' * ∑ j : Fin N, Real.sin (θ (t - τ) j - θ t i) * Real.cos (x (t - τ) j - x t i) =
      ((J' + K') / 2) *
          ∑ j : Fin N, Real.sin (x (t - τ) j + θ (t - τ) j - (x t i + θ t i)) +
        ((J' - K') / 2) *
          ∑ j : Fin N, Real.sin (x (t - τ) j - θ (t - τ) j - (x t i - θ t i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : x (t - τ) j + θ (t - τ) j - (x t i + θ t i) =
        (x (t - τ) j - x t i) + (θ (t - τ) j - θ t i) := by ring
    have h2 : x (t - τ) j - θ (t - τ) j - (x t i - θ t i) =
        (x (t - τ) j - x t i) - (θ (t - τ) j - θ t i) := by ring
    simp only [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  calc
    (J' / (N : ℝ)) *
        ∑ j : Fin N, Real.sin (x (t - τ) j - x t i) * Real.cos (θ (t - τ) j - θ t i) +
      (ω + (K' / (N : ℝ)) *
        ∑ j : Fin N, Real.sin (θ (t - τ) j - θ t i) * Real.cos (x (t - τ) j - x t i))
      = ω + ((N : ℝ)⁻¹) *
          (J' * ∑ j : Fin N, Real.sin (x (t - τ) j - x t i) * Real.cos (θ (t - τ) j - θ t i) +
            K' * ∑ j : Fin N, Real.sin (θ (t - τ) j - θ t i) * Real.cos (x (t - τ) j - x t i)) := by
          ring
    _ = ω + ((N : ℝ)⁻¹) *
          (((J' + K') / 2) *
              ∑ j : Fin N, Real.sin (x (t - τ) j + θ (t - τ) j - (x t i + θ t i)) +
            ((J' - K') / 2) *
              ∑ j : Fin N, Real.sin (x (t - τ) j - θ (t - τ) j - (x t i - θ t i))) := by
          rw [hsum]
    _ = ω + (J' + K') / 2 / (N : ℝ) *
          ∑ j : Fin N, Real.sin (x (t - τ) j + θ (t - τ) j - (x t i + θ t i)) +
        (J' - K') / 2 / (N : ℝ) *
          ∑ j : Fin N, Real.sin (x (t - τ) j - θ (t - τ) j - (x t i - θ t i)) := by
          ring

private lemma orig_sub_phase_rhs_eq_diffCoordRHS (N : ℕ) (J' K' ω τ : ℝ)
    (x θ : ℝ → Fin N → ℝ) (t : ℝ) (i : Fin N) :
    origSpatialRHS N J' τ x θ t i - origPhaseRHS N K' ω τ x θ t i =
      diffCoordRHS N (diffCoupling J' K') (sumCoupling J' K') ω τ
        (fun s j ↦ sumCoord (x s j) (θ s j)) (fun s j ↦ diffCoord (x s j) (θ s j)) t i := by
  rw [diffCoordRHS_eq_sum]
  simp only [origSpatialRHS, origPhaseRHS, sumCoupling, diffCoupling, sumCoord, diffCoord]
  have hdiff :
      J' * ∑ j : Fin N, Real.sin (x (t - τ) j - x t i) * Real.cos (θ (t - τ) j - θ t i) -
        K' * ∑ j : Fin N, Real.sin (θ (t - τ) j - θ t i) * Real.cos (x (t - τ) j - x t i) =
      ((J' - K') / 2) *
          ∑ j : Fin N, Real.sin (x (t - τ) j + θ (t - τ) j - (x t i + θ t i)) +
        ((J' + K') / 2) *
          ∑ j : Fin N, Real.sin (x (t - τ) j - θ (t - τ) j - (x t i - θ t i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : x (t - τ) j + θ (t - τ) j - (x t i + θ t i) =
        (x (t - τ) j - x t i) + (θ (t - τ) j - θ t i) := by ring
    have h2 : x (t - τ) j - θ (t - τ) j - (x t i - θ t i) =
        (x (t - τ) j - x t i) - (θ (t - τ) j - θ t i) := by ring
    simp only [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  calc
    (J' / (N : ℝ)) *
        ∑ j : Fin N, Real.sin (x (t - τ) j - x t i) * Real.cos (θ (t - τ) j - θ t i) -
      (ω + (K' / (N : ℝ)) *
        ∑ j : Fin N, Real.sin (θ (t - τ) j - θ t i) * Real.cos (x (t - τ) j - x t i))
      = -ω + ((N : ℝ)⁻¹) *
          (J' * ∑ j : Fin N, Real.sin (x (t - τ) j - x t i) * Real.cos (θ (t - τ) j - θ t i) -
            K' * ∑ j : Fin N, Real.sin (θ (t - τ) j - θ t i) * Real.cos (x (t - τ) j - x t i)) := by
          ring
    _ = -ω + ((N : ℝ)⁻¹) *
          (((J' - K') / 2) *
              ∑ j : Fin N, Real.sin (x (t - τ) j + θ (t - τ) j - (x t i + θ t i)) +
            ((J' + K') / 2) *
              ∑ j : Fin N, Real.sin (x (t - τ) j - θ (t - τ) j - (x t i - θ t i))) := by
          rw [hdiff]
    _ = -ω + (J' - K') / 2 / (N : ℝ) *
          ∑ j : Fin N, Real.sin (x (t - τ) j + θ (t - τ) j - (x t i + θ t i)) +
        (J' + K') / 2 / (N : ℝ) *
          ∑ j : Fin N, Real.sin (x (t - τ) j - θ (t - τ) j - (x t i - θ t i)) := by
          ring

/-- Exact equivalence between the original $(x, \theta)$ delayed swarmalator system (Eqs. (1)–(2))
and the transformed $(\xi, \eta)$ mean-field system (Eqs. (5)–(6)) under $\xi_i = x_i + \theta_i$,
$\eta_i = x_i - \theta_i$, $K = (J' + K') / 2$, and $J = (J' - K') / 2$. -/
theorem isTransformedDelayedSwarmalatorSol_iff_orig (N : ℕ) (J' K' ω τ : ℝ)
    (x θ : ℝ → Fin N → ℝ) :
    IsTransformedDelayedSwarmalatorSol N (diffCoupling J' K') (sumCoupling J' K') ω τ
      (fun t i ↦ sumCoord (x t i) (θ t i)) (fun t i ↦ diffCoord (x t i) (θ t i)) ↔
      IsOrigDelayedSwarmalatorSol N J' K' ω τ x θ := by
  constructor
  · intro h t i
    obtain ⟨hξ, hη⟩ := h t i
    have hx_sum : HasDerivAt (fun s ↦ sumCoord (x s i) (θ s i) + diffCoord (x s i) (θ s i))
        (sumCoordRHS N (diffCoupling J' K') (sumCoupling J' K') ω τ
          (fun s j ↦ sumCoord (x s j) (θ s j)) (fun s j ↦ diffCoord (x s j) (θ s j)) t i +
        diffCoordRHS N (diffCoupling J' K') (sumCoupling J' K') ω τ
          (fun s j ↦ sumCoord (x s j) (θ s j)) (fun s j ↦ diffCoord (x s j) (θ s j)) t i) t :=
      hξ.add hη
    have hθ_sub : HasDerivAt (fun s ↦ sumCoord (x s i) (θ s i) - diffCoord (x s i) (θ s i))
        (sumCoordRHS N (diffCoupling J' K') (sumCoupling J' K') ω τ
          (fun s j ↦ sumCoord (x s j) (θ s j)) (fun s j ↦ diffCoord (x s j) (θ s j)) t i -
        diffCoordRHS N (diffCoupling J' K') (sumCoupling J' K') ω τ
          (fun s j ↦ sumCoord (x s j) (θ s j)) (fun s j ↦ diffCoord (x s j) (θ s j)) t i) t :=
      hξ.sub hη
    rw [← orig_add_phase_rhs_eq_sumCoordRHS, ← orig_sub_phase_rhs_eq_diffCoordRHS] at hx_sum hθ_sub
    have hx_fn : (fun s ↦ x s i) =
        fun s ↦ (sumCoord (x s i) (θ s i) + diffCoord (x s i) (θ s i)) / 2 := by
      ext s
      simp [sumCoord, diffCoord]
    have hθ_fn : (fun s ↦ θ s i) =
        fun s ↦ (sumCoord (x s i) (θ s i) - diffCoord (x s i) (θ s i)) / 2 := by
      ext s
      simp [sumCoord, diffCoord]
    refine ⟨?_, ?_⟩
    · rw [hx_fn]
      convert hx_sum.div_const 2 using 1
      ring
    · rw [hθ_fn]
      convert hθ_sub.div_const 2 using 1
      ring
  · intro h t i
    obtain ⟨hx, hθ⟩ := h t i
    refine ⟨?_, ?_⟩
    · rw [← orig_add_phase_rhs_eq_sumCoordRHS]
      exact hx.add hθ
    · rw [← orig_sub_phase_rhs_eq_diffCoordRHS]
      exact hx.sub hθ

/-! ### Rotating-Frame Invariance and Dimensionless Rescaling -/

/-- When $\omega \tau = 2\pi k$ ($k \in \mathbb{Z}$), passing to the rotating phase coordinate
$\tilde{\theta}_i(t) = \theta_i(t) - \omega t$ eliminates the common intrinsic frequency $\omega$
completely, reducing Eqs. (1)–(2) to the zero-frequency delayed swarmalator model. -/
theorem rotating_frame_invariance_of_mul_two_pi {N : ℕ} {J' K' ω τ : ℝ} {k : ℤ}
    (hωτ : ω * τ = 2 * Real.pi * (k : ℝ)) (x θ : ℝ → Fin N → ℝ) :
    IsOrigDelayedSwarmalatorSol N J' K' ω τ x θ ↔
      IsOrigDelayedSwarmalatorSol N J' K' 0 τ x (fun t i ↦ θ t i - ω * t) := by
  have hshift : ∀ (t : ℝ) (i j : Fin N),
      (θ (t - τ) j - ω * (t - τ)) - (θ t i - ω * t) =
        (θ (t - τ) j - θ t i) + (k : ℝ) * (2 * Real.pi) := by
    intro t i j
    calc
      (θ (t - τ) j - ω * (t - τ)) - (θ t i - ω * t)
          = (θ (t - τ) j - θ t i) + ω * τ := by ring
      _ = (θ (t - τ) j - θ t i) + (k : ℝ) * (2 * Real.pi) := by linarith
  have hrhs_x : ∀ (t : ℝ) (i : Fin N),
      origSpatialRHS N J' τ x (fun s j ↦ θ s j - ω * s) t i =
        origSpatialRHS N J' τ x θ t i := by
    intro t i
    simp only [origSpatialRHS]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hshift t i j, Real.cos_add_int_mul_two_pi]
  have hrhs_θ : ∀ (t : ℝ) (i : Fin N),
      origPhaseRHS N K' 0 τ x (fun s j ↦ θ s j - ω * s) t i =
        origPhaseRHS N K' ω τ x θ t i - ω := by
    intro t i
    simp only [origPhaseRHS, zero_add]
    have hsum :
        (∑ j : Fin N,
          Real.sin ((θ (t - τ) j - ω * (t - τ)) - (θ t i - ω * t)) *
            Real.cos (x (t - τ) j - x t i)) =
        ∑ j : Fin N,
          Real.sin (θ (t - τ) j - θ t i) * Real.cos (x (t - τ) j - x t i) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hshift t i j, Real.sin_add_int_mul_two_pi]
    rw [hsum]
    ring
  constructor
  · intro h t i
    obtain ⟨hx, hθ⟩ := h t i
    refine ⟨?_, ?_⟩
    · rw [hrhs_x]; exact hx
    · rw [hrhs_θ]
      have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      exact hθ.sub hlin
  · intro h t i
    obtain ⟨hx, hθ⟩ := h t i
    rw [hrhs_x] at hx
    rw [hrhs_θ] at hθ
    dsimp only at hθ
    refine ⟨hx, ?_⟩
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hsum_d := hθ.add hlin
    have hfn : ((fun s ↦ θ s i - ω * s) + fun s ↦ ω * s) = fun s ↦ θ s i := by
      ext s
      simp
    rw [hfn] at hsum_d
    convert hsum_d using 1
    ring

/-- For $J > 0$, rescaling time by $\tilde{t} = J t$ reduces the transformed system (Eqs. (5)–(6))
with parameters $(J, K, \omega, \tau)$ to the unit-$J$ system with parameters
$(1, K/J, \omega/J, J\tau)$. -/
theorem time_rescaling_invariance {N : ℕ} {J K ω τ : ℝ} (hJ : 0 < J)
    {ξ η : ℝ → Fin N → ℝ}
    (hsol : IsTransformedDelayedSwarmalatorSol N J K ω τ ξ η) :
    IsTransformedDelayedSwarmalatorSol N 1 (K / J) (ω / J) (J * τ)
      (fun s i ↦ ξ (s / J) i) (fun s i ↦ η (s / J) i) := by
  have hJne : J ≠ 0 := hJ.ne'
  intro s i
  obtain ⟨hξ, hη⟩ := hsol (s / J) i
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / J) J⁻¹ s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const J⁻¹
  have hcomp_ξ : HasDerivAt (fun u : ℝ ↦ ξ (u / J) i)
      (sumCoordRHS N J K ω τ ξ η (s / J) i * J⁻¹) s :=
    HasDerivAt.comp (h₂ := fun u ↦ ξ u i) s hξ hdiv
  have hcomp_η : HasDerivAt (fun u : ℝ ↦ η (u / J) i)
      (diffCoordRHS N J K ω τ ξ η (s / J) i * J⁻¹) s :=
    HasDerivAt.comp (h₂ := fun u ↦ η u i) s hη hdiv
  have harg : (s - J * τ) / J = s / J - τ := by
    field_simp
  refine ⟨?_, ?_⟩
  · convert hcomp_ξ using 1
    rw [sumCoordRHS_eq_sum, sumCoordRHS_eq_sum, harg]
    field_simp
  · convert hcomp_η using 1
    rw [diffCoordRHS_eq_sum, diffCoordRHS_eq_sum, harg]
    field_simp

/-! ### Canonical Collective States and Uniform Lattice -/

/-- Uniformly spaced $N$-point lattice $a_j = 2\pi j / N$ on $S^1$. -/
@[expose] noncomputable def uniformLattice (N : ℕ) (j : Fin N) : ℝ :=
  2 * Real.pi * (j : ℝ) / (N : ℝ)

theorem uniformLattice_def (N : ℕ) (j : Fin N) :
    uniformLattice N j = 2 * Real.pi * (j : ℝ) / (N : ℝ) := rfl

/-- The complex Kuramoto mean field of the uniform $N$-point lattice vanishes for all $N \ge 2$. -/
theorem kuramotoMeanField_uniformLattice {N : ℕ} (hN : 2 ≤ N) :
    Dynamics.kuramotoMeanField N (uniformLattice N) = 0 := by
  rw [Dynamics.kuramotoMeanField_def]
  have hNpos : 0 < N := by omega
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi / (N : ℝ) : ℝ))
  have hterm : ∀ j : Fin N,
      Complex.exp (Complex.I * (uniformLattice N j : ℂ)) = ζ ^ (j : ℕ) := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [uniformLattice, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast]
    ring
  have hζ_pow : ζ ^ N = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (N : ℂ) * (Complex.I * (2 * Real.pi / (N : ℝ) : ℝ)) =
        (2 : ℂ) * (Real.pi : ℂ) * Complex.I := by
      push_cast
      field_simp
    rw [harg, Complex.exp_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have him : 2 * Real.pi / (N : ℝ) = (m : ℝ) * (2 * Real.pi) := by
      have h := congr_arg Complex.im hm
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add,
        Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at h
      linarith
    have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hm_eq : (m : ℝ) = 1 / (N : ℝ) := by
      field_simp at him ⊢
      linarith [Real.pi_pos]
    have hgt : (0 : ℝ) < (m : ℝ) := by rw [hm_eq]; positivity
    have hlt : (m : ℝ) < 1 := by
      rw [hm_eq, div_lt_one hNreal]
      exact_mod_cast (show 1 < N by omega)
    have hm_pos : (0 : ℤ) < m := by exact_mod_cast hgt
    have hm_lt : m < 1 := by exact_mod_cast hlt
    omega
  have hsum_geom : (∑ j : Fin N, ζ ^ (j : ℕ)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k), geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]
  have hsum : (∑ j : Fin N, Complex.exp (Complex.I * (uniformLattice N j : ℂ))) = 0 := by
    simp_rw [hterm]
    exact hsum_geom
  rw [hsum, mul_zero]

/-- The scalar Kuramoto order parameter of the uniform $N$-point lattice is $0$ for $N \ge 2$. -/
@[simp]
theorem kuramotoOrderParam_uniformLattice {N : ℕ} (hN : 2 ≤ N) :
    Dynamics.kuramotoOrderParam N (uniformLattice N) = 0 := by
  rw [Dynamics.kuramotoOrderParam_def, kuramotoMeanField_uniformLattice hN, norm_zero]

/-- Co-moving uniform asynchronous trajectory $\xi_i(t) = \omega t + 2\pi i / N$. -/
@[expose] noncomputable def asyncTrajSum (N : ℕ) (ω t : ℝ) (i : Fin N) : ℝ :=
  ω * t + uniformLattice N i

/-- Co-moving uniform asynchronous trajectory $\eta_i(t) = -\omega t + 2\pi i / N$. -/
@[expose] noncomputable def asyncTrajDiff (N : ℕ) (ω t : ℝ) (i : Fin N) : ℝ :=
  -ω * t + uniformLattice N i

/-- Rotating synchronized trajectory $\xi_i(t) = \Omega t + \xi_0$. -/
@[expose] def syncTrajSum (Ω ξ₀ t : ℝ) : ℝ := Ω * t + ξ₀

/-- Rotating synchronized trajectory $\eta_i(t) = -\Omega t + \eta_0$. -/
@[expose] def syncTrajDiff (Ω η₀ t : ℝ) : ℝ := -Ω * t + η₀

/-- Phase-wave trajectory $\xi_i(t) = \Omega_\xi t + 2\pi i / N$ in the uniform coordinate. -/
@[expose] noncomputable def phaseWaveTrajSum (N : ℕ) (Ω_ξ t : ℝ) (i : Fin N) : ℝ :=
  Ω_ξ * t + uniformLattice N i

/-- Phase-wave trajectory $\eta_i(t) = \Omega_\eta t + \eta_0$ in the locked coordinate. -/
@[expose] def phaseWaveTrajDiff (Ω_η η₀ t : ℝ) : ℝ := Ω_η * t + η₀

@[simp]
theorem asyncTrajSum_apply (N : ℕ) (ω t : ℝ) (i : Fin N) :
    asyncTrajSum N ω t i = ω * t + uniformLattice N i := rfl

@[simp]
theorem asyncTrajDiff_apply (N : ℕ) (ω t : ℝ) (i : Fin N) :
    asyncTrajDiff N ω t i = -ω * t + uniformLattice N i := rfl

@[simp]
theorem syncTrajSum_apply (Ω ξ₀ t : ℝ) :
    syncTrajSum Ω ξ₀ t = Ω * t + ξ₀ := rfl

@[simp]
theorem syncTrajDiff_apply (Ω η₀ t : ℝ) :
    syncTrajDiff Ω η₀ t = -Ω * t + η₀ := rfl

@[simp]
theorem phaseWaveTrajSum_apply (N : ℕ) (Ω_ξ t : ℝ) (i : Fin N) :
    phaseWaveTrajSum N Ω_ξ t i = Ω_ξ * t + uniformLattice N i := rfl

@[simp]
theorem phaseWaveTrajDiff_apply (Ω_η η₀ t : ℝ) :
    phaseWaveTrajDiff Ω_η η₀ t = Ω_η * t + η₀ := rfl

end Papers.arxiv_2609_36293
