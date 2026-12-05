module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael W. Brown, Jehanzeb Chaudhry, John
   N. Shadid, "A Weighted Upwind Vector Kinetic Lattice Boltzmann Method For Hyperbolic
   Conservation Laws", arXiv:2608.04283 (v1), https://arxiv.org/abs/2608.04283v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04283.KineticFramework
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredStencil

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivalent Finite Difference and Finite Volume Formulations of WU-VKLB

Formalization of Section 4.1 of `Rough_Draft_Weighted_Upwinding.tex` (`arXiv:2608.04283v1`),
establishing the step-varying and autonomous discrete trajectory finite-difference expansions, the
$\omega = 1$ D1Q3 weighted upwind finite-difference equivalence, the $\mathcal{O}(\Delta x^2)$
diffusive stencil Taylor expansion and $\mathcal{O}(\Delta x)$ PDE local truncation consistency, and
the conservative finite-volume and local Lax--Friedrichs flux equivalences.

## Main declarations

* `IsStepVaryingLatticeTrajectory`, `IsLatticeTrajectory`, `vklbStep_cellCenter`,
  `isStepVaryingLatticeTrajectory_iff_vklbStep`, `isLatticeTrajectory_iff_vklbStep`: discrete 1D
  lattice Boltzmann trajectory predicates (both step-varying $\xi^n, f^{\mathrm{eq}, n}$ and
  autonomous) and their equivalence with `vklbStep` on `NumericalAnalysis.FiniteVolume.cellCenter`.
* `vklb_stepVarying_equivalent_fd_formulation`, `isStepVaryingLatticeTrajectory_iff_fd_formulation`,
  `vklb_equivalent_fd_formulation`, `isLatticeTrajectory_iff_fd_formulation`: macroscopic
  finite-difference expansion over $N$ steps and full bidirectional equivalence with the lattice
  Boltzmann recurrence.
* `vklb_stepVarying_omega_one_fd_formulation`, `vklb_omega_one_fd_formulation`,
  `weightedUpwind_stepVarying_fd_equivalence`, `weightedUpwind_fd_equivalence`,
  `diffusive_stencil_eq_centeredDiffOp`: specialization at $\omega = 1$, equivalent three-point
  finite-difference scheme for `weightedUpwindEq1D`, and identification of the diffusive stencil
  with `NumericalAnalysis.centeredDiffOp 2 1`.
* `diffusive_stencil_taylor_isBigO_pow_four`, `diffusive_stencil_taylor_isBigO_pow_three`,
  `diffusive_stencil_isBigO_pow_two`, `weightedUpwindFDStep`,
  `weightedUpwind_fd_consistency_isBigO`, `weightedUpwind_fd_truncation_isBigO_of_sol`:
  quantitative Taylor consistency of the diffusive stencil and $\mathcal{O}(\Delta x)$ PDE local
  truncation consistency of the $\omega = 1$ WU-VKLB finite-difference operator.
* `weightedUpwindNumFlux`, `diffusive_stencil_eq_sub`, `weightedUpwind_fv_equivalence`,
  `weightedUpwind_vklb_eq_conservativeUpdate`, `sum_Icc_weightedUpwind_conservation`,
  `sum_Icc_weightedUpwind_conservation_periodic`, `weightedUpwindNumFlux_half_eq_laxFriedrichs`:
  conservative finite-volume equivalence, discrete telescoping mass conservation, and recovery of
  `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux` in the zero-eigenvalue limit.

## Source correspondence

* Section `\label{sec:equivalence_fd_fv}` (`Rough_Draft_Weighted_Upwinding.tex`,
  `arXiv:2608.04283v1`, lines 787--886):
  * Theorem 4.1 (`\label{thrm: fd_formulation}`, `\eqref{general_LBM}` $\leftrightarrow$
    `\eqref{eq: general_equivalent_fd_formulation}`): `IsStepVaryingLatticeTrajectory`,
    `isStepVaryingLatticeTrajectory_iff_vklbStep`, `vklb_stepVarying_equivalent_fd_formulation`,
    `isStepVaryingLatticeTrajectory_iff_fd_formulation`, `IsLatticeTrajectory`,
    `vklb_equivalent_fd_formulation`, `isLatticeTrajectory_iff_fd_formulation`.
  * Theorem 4.2 (`\label{thm:equiv_fd_omega_1}`,
    `\eqref{eq: weighted-upwinding_fd-equivalence}`): `vklb_stepVarying_omega_one_fd_formulation`,
    `vklb_omega_one_fd_formulation`, `weightedUpwind_stepVarying_fd_equivalence`,
    `weightedUpwind_fd_equivalence`, `diffusive_stencil_eq_centeredDiffOp`.
  * Taylor diffusive consistency and $\mathcal{O}(\Delta x)$ PDE consistency (lines 836--851):
    `diffusive_stencil_taylor_isBigO_pow_four`, `diffusive_stencil_taylor_isBigO_pow_three`,
    `diffusive_stencil_isBigO_pow_two`, `weightedUpwindFDStep`,
    `weightedUpwind_fd_consistency_isBigO`, `weightedUpwind_fd_truncation_isBigO_of_sol`.
  * Theorem 4.3 (`\label{lem: FV}`, `\eqref{eq: flux_description}`,
    `\eqref{eq: LLF-numerical-flux}`): `weightedUpwindNumFlux`, `diffusive_stencil_eq_sub`,
    `weightedUpwind_fv_equivalence`, `weightedUpwind_vklb_eq_conservativeUpdate`,
    `sum_Icc_weightedUpwind_conservation`, `sum_Icc_weightedUpwind_conservation_periodic`,
    `weightedUpwindNumFlux_half_eq_laxFriedrichs`.

## Formalization Notes

* In the proof of `\label{thm:equiv_fd_omega_1}` (`\eqref{eq: k_equals_zero_fd_formulation}` and
  `\eqref{eq: k_equals_zero_discrete formulation}`, lines 822 and 828), `f_{q, i - m_q}^{eq, n-1}`
  is a typo for `f_{q, i - m_q}^{eq, n}` (matching $k = 0$ in
  `\eqref{eq: general_equivalent_fd_formulation}`; witnessed by `omega_one_step_not_prev_time`).
* In the proof of `\label{lem: FV}` (line 871), the diffusive split prints
  `c(U_{i+1}^n - U_i^n) - c(U_i^n - c U_{i-1}^n)` with a spurious inner `c` instead of
  `c(U_{i+1}^n - U_i^n) - c(U_i^n - U_{i-1}^n)` (witnessed by `diffusive_stencil_typo_not_eq`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_04283

open Filter
open scoped Asymptotics Topology

/-! ### Discrete 1D Lattice Trajectory and Macroscopic Finite-Difference Form -/

section LatticeTrajectory

/-- Step-varying discrete 1D lattice Boltzmann trajectory starting from equilibrium at time `t₀`
and evolving for every `t ≥ t₀` by `(1 - ω) • f q t (i - m q) + ω • fEq t (U t (i - m q)) q`,
allowing step-indexed equilibrium operators `fEq t` (e.g. via adaptive CFL streaming speeds
`ξ t`). -/
def IsStepVaryingLatticeTrajectory {Q : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℝ) (m : Fin Q → ℤ) (fEq : ℕ → E → Fin Q → E) (U : ℕ → ℤ → E)
    (f : Fin Q → ℕ → ℤ → E) (t₀ : ℕ) : Prop :=
  (∀ q i, f q t₀ i = fEq t₀ (U t₀ i) q) ∧
    ∀ t ≥ t₀, ∀ q i,
      f q (t + 1) i = (1 - ω) • f q t (i - m q) + ω • fEq t (U t (i - m q)) q

/-- Definitional characterization of `IsStepVaryingLatticeTrajectory`. -/
theorem isStepVaryingLatticeTrajectory_def {Q : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℝ) (m : Fin Q → ℤ) (fEq : ℕ → E → Fin Q → E) (U : ℕ → ℤ → E)
    (f : Fin Q → ℕ → ℤ → E) (t₀ : ℕ) :
    IsStepVaryingLatticeTrajectory ω m fEq U f t₀ ↔
      (∀ q i, f q t₀ i = fEq t₀ (U t₀ i) q) ∧
        ∀ t ≥ t₀, ∀ q i,
          f q (t + 1) i = (1 - ω) • f q t (i - m q) + ω • fEq t (U t (i - m q)) q :=
  Iff.rfl

/-- Simp characterization of `IsStepVaryingLatticeTrajectory`. -/
@[simp]
theorem isStepVaryingLatticeTrajectory_iff {Q : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℝ) (m : Fin Q → ℤ) (fEq : ℕ → E → Fin Q → E) (U : ℕ → ℤ → E)
    (f : Fin Q → ℕ → ℤ → E) (t₀ : ℕ) :
    IsStepVaryingLatticeTrajectory ω m fEq U f t₀ ↔
      (∀ q i, f q t₀ i = fEq t₀ (U t₀ i) q) ∧
        ∀ t ≥ t₀, ∀ q i,
          f q (t + 1) i = (1 - ω) • f q t (i - m q) + ω • fEq t (U t (i - m q)) q :=
  Iff.rfl

/-- Autonomous discrete 1D lattice Boltzmann trajectory starting from equilibrium at time `t₀` and
evolving for every `t ≥ t₀` by `(1 - ω) • f q t (i - m q) + ω • fEq (U t (i - m q)) q`. -/
def IsLatticeTrajectory {Q : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℝ) (m : Fin Q → ℤ) (fEq : E → Fin Q → E) (U : ℕ → ℤ → E)
    (f : Fin Q → ℕ → ℤ → E) (t₀ : ℕ) : Prop :=
  (∀ q i, f q t₀ i = fEq (U t₀ i) q) ∧
    ∀ t ≥ t₀, ∀ q i, f q (t + 1) i = (1 - ω) • f q t (i - m q) + ω • fEq (U t (i - m q)) q

/-- Definitional characterization of `IsLatticeTrajectory`. -/
theorem isLatticeTrajectory_def {Q : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℝ) (m : Fin Q → ℤ) (fEq : E → Fin Q → E) (U : ℕ → ℤ → E)
    (f : Fin Q → ℕ → ℤ → E) (t₀ : ℕ) :
    IsLatticeTrajectory ω m fEq U f t₀ ↔
      (∀ q i, f q t₀ i = fEq (U t₀ i) q) ∧
        ∀ t ≥ t₀, ∀ q i,
          f q (t + 1) i = (1 - ω) • f q t (i - m q) + ω • fEq (U t (i - m q)) q :=
  Iff.rfl

/-- Simp characterization of `IsLatticeTrajectory`. -/
@[simp]
theorem isLatticeTrajectory_iff {Q : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℝ) (m : Fin Q → ℤ) (fEq : E → Fin Q → E) (U : ℕ → ℤ → E)
    (f : Fin Q → ℕ → ℤ → E) (t₀ : ℕ) :
    IsLatticeTrajectory ω m fEq U f t₀ ↔
      (∀ q i, f q t₀ i = fEq (U t₀ i) q) ∧
        ∀ t ≥ t₀, ∀ q i,
          f q (t + 1) i = (1 - ω) • f q t (i - m q) + ω • fEq (U t (i - m q)) q :=
  Iff.rfl

/-- `IsLatticeTrajectory` is `IsStepVaryingLatticeTrajectory` with constant equilibrium operator. -/
theorem isLatticeTrajectory_iff_stepVarying {Q : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℝ) (m : Fin Q → ℤ) (fEq : E → Fin Q → E) (U : ℕ → ℤ → E)
    (f : Fin Q → ℕ → ℤ → E) (t₀ : ℕ) :
    IsLatticeTrajectory ω m fEq U f t₀ ↔
      IsStepVaryingLatticeTrajectory ω m (fun _ ↦ fEq) U f t₀ :=
  Iff.rfl

private theorem cellCenter_sub_vel_step (Δx : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) (m : ℤ) (i : ℤ) :
    ![NumericalAnalysis.FiniteVolume.cellCenter Δx i] - (Δx / ξ) • ![(m : ℝ) * ξ] =
      ![NumericalAnalysis.FiniteVolume.cellCenter Δx (i - m)] := by
  ext d
  fin_cases d
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    NumericalAnalysis.FiniteVolume.cellCenter_def, Int.cast_sub]
  dsimp
  field_simp [hξ]

/-- On uniform 1D lattice nodes `cellCenter Δx i` with time step `Δt = Δx / ξ` (`ξ ≠ 0`) and
velocities `v q = ![m q * ξ]`, `vklbStep` specializes to the integer-offset lattice update. -/
theorem vklbStep_cellCenter {Q : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω Δx : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) (m : Fin Q → ℤ) (fEq : E → Fin Q → E)
    (f : Fin Q → (Fin 1 → ℝ) → E) (U : (Fin 1 → ℝ) → E) (q : Fin Q) (i : ℤ) :
    vklbStep ω (Δx / ξ) (fun q ↦ ![(m q : ℝ) * ξ]) fEq f U q
        ![NumericalAnalysis.FiniteVolume.cellCenter Δx i] =
      (1 - ω) • f q ![NumericalAnalysis.FiniteVolume.cellCenter Δx (i - m q)] +
        ω • fEq (U ![NumericalAnalysis.FiniteVolume.cellCenter Δx (i - m q)]) q := by
  rw [vklbStep_apply, cellCenter_sub_vel_step Δx hξ (m q) i]

/-- Step-varying equivalence between `IsStepVaryingLatticeTrajectory` on sampled uniform lattice
nodes and iterated application of `vklbStep` with step-dependent streaming speeds `ξ t ≠ 0`,
velocities `v_q^t = ![m_q * ξ^t]`, time steps `Δt^t = Δx / ξ^t`, and equilibria `fEq t`. -/
theorem isStepVaryingLatticeTrajectory_iff_vklbStep {Q : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (ω Δx : ℝ) {ξ : ℕ → ℝ} {t₀ : ℕ} (hξ : ∀ t ≥ t₀, ξ t ≠ 0)
    (m : Fin Q → ℤ) (fEq : ℕ → E → Fin Q → E)
    (U : ℕ → (Fin 1 → ℝ) → E) (f : Fin Q → ℕ → (Fin 1 → ℝ) → E) :
    IsStepVaryingLatticeTrajectory ω m fEq
        (fun t i ↦ U t ![NumericalAnalysis.FiniteVolume.cellCenter Δx i])
        (fun q t i ↦ f q t ![NumericalAnalysis.FiniteVolume.cellCenter Δx i]) t₀ ↔
      (∀ q i, f q t₀ ![NumericalAnalysis.FiniteVolume.cellCenter Δx i] =
        fEq t₀ (U t₀ ![NumericalAnalysis.FiniteVolume.cellCenter Δx i]) q) ∧
      ∀ t ≥ t₀, ∀ q i,
        f q (t + 1) ![NumericalAnalysis.FiniteVolume.cellCenter Δx i] =
          vklbStep ω (Δx / ξ t) (fun q ↦ ![(m q : ℝ) * ξ t]) (fEq t) (fun q ↦ f q t) (U t) q
            ![NumericalAnalysis.FiniteVolume.cellCenter Δx i] := by
  rw [isStepVaryingLatticeTrajectory_def]
  refine and_congr_right' (forall_congr' fun t ↦ imp_congr_right fun ht ↦ ?_)
  simp only [vklbStep_cellCenter ω Δx (hξ t ht)]

/-- Equivalence between `IsLatticeTrajectory` on sampled uniform lattice nodes and iterated
application of `vklbStep` starting from equilibrium at `t₀`. -/
theorem isLatticeTrajectory_iff_vklbStep {Q : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω Δx : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) (m : Fin Q → ℤ) (fEq : E → Fin Q → E)
    (U : ℕ → (Fin 1 → ℝ) → E) (f : Fin Q → ℕ → (Fin 1 → ℝ) → E) (t₀ : ℕ) :
    IsLatticeTrajectory ω m fEq
        (fun t i ↦ U t ![NumericalAnalysis.FiniteVolume.cellCenter Δx i])
        (fun q t i ↦ f q t ![NumericalAnalysis.FiniteVolume.cellCenter Δx i]) t₀ ↔
      (∀ q i, f q t₀ ![NumericalAnalysis.FiniteVolume.cellCenter Δx i] =
        fEq (U t₀ ![NumericalAnalysis.FiniteVolume.cellCenter Δx i]) q) ∧
      ∀ t ≥ t₀, ∀ q i,
        f q (t + 1) ![NumericalAnalysis.FiniteVolume.cellCenter Δx i] =
          vklbStep ω (Δx / ξ) (fun q ↦ ![(m q : ℝ) * ξ]) fEq (fun q ↦ f q t) (U t) q
            ![NumericalAnalysis.FiniteVolume.cellCenter Δx i] :=
  isStepVaryingLatticeTrajectory_iff_vklbStep ω Δx (fun _ _ ↦ hξ) m (fun _ ↦ fEq) U f

private theorem fd_stepVarying_of_prev {Q : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℝ) (m : Fin Q → ℤ) (fEq : ℕ → E → Fin Q → E) (U : ℕ → ℤ → E) (t₀ N : ℕ) (q : Fin Q)
    (i : ℤ) (fPrev : E)
    (hfPrev : fPrev =
      ω • ∑ k ∈ Finset.range N,
        (1 - ω) ^ k • fEq (t₀ + N - k) (U (t₀ + N - k) ((i - m q) - ((k : ℤ) + 1) * m q)) q +
      (1 - ω) ^ N • fEq t₀ (U t₀ ((i - m q) - ((N : ℤ) + 1) * m q)) q) :
    (1 - ω) • fPrev + ω • fEq (t₀ + N + 1) (U (t₀ + N + 1) (i - m q)) q =
      ω • ∑ k ∈ Finset.range (N + 1),
        (1 - ω) ^ k •
          fEq (t₀ + (N + 1) - k) (U (t₀ + (N + 1) - k) (i - ((k : ℤ) + 1) * m q)) q +
      (1 - ω) ^ (N + 1) • fEq t₀ (U t₀ (i - (((N + 1 : ℕ) : ℤ) + 1) * m q)) q := by
  rw [hfPrev, smul_add, smul_smul, smul_smul, ← pow_succ']
  have hsum :
      ((1 - ω) * ω) • ∑ k ∈ Finset.range N,
        (1 - ω) ^ k • fEq (t₀ + N - k) (U (t₀ + N - k) ((i - m q) - ((k : ℤ) + 1) * m q)) q +
        ω • fEq (t₀ + N + 1) (U (t₀ + N + 1) (i - m q)) q =
      ω • ∑ k ∈ Finset.range (N + 1),
        (1 - ω) ^ k •
          fEq (t₀ + (N + 1) - k) (U (t₀ + (N + 1) - k) (i - ((k : ℤ) + 1) * m q)) q := by
    rw [mul_comm (1 - ω) ω, ← smul_smul, ← smul_add]
    congr 1
    rw [Finset.sum_range_succ', Finset.smul_sum]
    simp only [pow_zero, one_smul, Nat.sub_zero, Nat.cast_zero, zero_add, one_mul]
    have hhead : t₀ + N + 1 = t₀ + (N + 1) := by omega
    rw [hhead]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [smul_smul, ← pow_succ']
    have hsub : t₀ + N - k = t₀ + (N + 1) - (k + 1) := by omega
    have hidx : (i - m q) - ((k : ℤ) + 1) * m q = i - (((k + 1 : ℕ) : ℤ) + 1) * m q := by
      push_cast; ring
    rw [hsub, hidx]
  have hrem :
      (1 - ω) ^ (N + 1) • fEq t₀ (U t₀ ((i - m q) - ((N : ℤ) + 1) * m q)) q =
        (1 - ω) ^ (N + 1) • fEq t₀ (U t₀ (i - (((N + 1 : ℕ) : ℤ) + 1) * m q)) q := by
    have hidx : (i - m q) - ((N : ℤ) + 1) * m q = i - (((N + 1 : ℕ) : ℤ) + 1) * m q := by
      push_cast; ring
    rw [hidx]
  rw [add_assoc, add_comm ((1 - ω) ^ (N + 1) • _), ← add_assoc, hsum, hrem]

private theorem fd_stepVarying_of_add {Q : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ω : ℝ} {m : Fin Q → ℤ} {fEq : ℕ → E → Fin Q → E} {U : ℕ → ℤ → E}
    {f : Fin Q → ℕ → ℤ → E} {t₀ : ℕ}
    (htraj : IsStepVaryingLatticeTrajectory ω m fEq U f t₀)
    (N : ℕ) (q : Fin Q) : ∀ i : ℤ,
    f q (t₀ + N + 1) i =
      ω • ∑ k ∈ Finset.range N,
        (1 - ω) ^ k • fEq (t₀ + N - k) (U (t₀ + N - k) (i - ((k : ℤ) + 1) * m q)) q +
      (1 - ω) ^ N • fEq t₀ (U t₀ (i - ((N : ℤ) + 1) * m q)) q := by
  induction N with
  | zero =>
    intro i
    have hstep := (isStepVaryingLatticeTrajectory_def _ _ _ _ _ _).mp htraj |>.2 t₀ le_rfl q i
    have hinit := (isStepVaryingLatticeTrajectory_def _ _ _ _ _ _).mp htraj |>.1 q (i - m q)
    simp only [Nat.add_zero, Finset.range_zero, Finset.sum_empty, smul_zero, zero_add,
      pow_zero, one_smul, Nat.cast_zero, one_mul]
    rw [hstep, hinit, ← add_smul]
    norm_num
  | succ N ih =>
    intro i
    have hge : t₀ ≤ t₀ + N + 1 := by omega
    have hstep :=
      (isStepVaryingLatticeTrajectory_def _ _ _ _ _ _).mp htraj |>.2 (t₀ + N + 1) hge q i
    change f q (t₀ + (N + 1) + 1) i = _
    have hadd : t₀ + (N + 1) + 1 = t₀ + N + 1 + 1 := by omega
    rw [hadd, hstep]
    exact fd_stepVarying_of_prev ω m fEq U t₀ N q i (f q (t₀ + N + 1) (i - m q)) (ih (i - m q))

/-- Macroscopic finite-difference expansion of a step-varying discrete 1D lattice Boltzmann
trajectory over `N` steps backwards from time `n` (`N ≤ n`) to initial time `n - N`, allowing
step-dependent equilibria `fEq` (including adaptive-CFL streaming speeds `ξ^n`). -/
theorem vklb_stepVarying_equivalent_fd_formulation {Q : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] {ω : ℝ} {m : Fin Q → ℤ} {fEq : ℕ → E → Fin Q → E} {U : ℕ → ℤ → E}
    {f : Fin Q → ℕ → ℤ → E} {n N : ℕ} (hN : N ≤ n)
    (htraj : IsStepVaryingLatticeTrajectory ω m fEq U f (n - N)) (q : Fin Q) (i : ℤ) :
    f q (n + 1) i =
      ω • ∑ k ∈ Finset.range N,
        (1 - ω) ^ k • fEq (n - k) (U (n - k) (i - ((k : ℤ) + 1) * m q)) q +
      (1 - ω) ^ N • fEq (n - N) (U (n - N) (i - ((N : ℤ) + 1) * m q)) q := by
  have h := fd_stepVarying_of_add htraj N q i
  have hadd : n - N + N = n := Nat.sub_add_cancel hN
  simpa only [hadd] using h

/-- Full bidirectional equivalence between a step-varying discrete 1D lattice Boltzmann trajectory
starting at `t₀` and the macroscopic finite-difference expansion for every step count `N : ℕ`. -/
theorem isStepVaryingLatticeTrajectory_iff_fd_formulation {Q : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (ω : ℝ) (m : Fin Q → ℤ) (fEq : ℕ → E → Fin Q → E) (U : ℕ → ℤ → E)
    (f : Fin Q → ℕ → ℤ → E) (t₀ : ℕ) :
    IsStepVaryingLatticeTrajectory ω m fEq U f t₀ ↔
      (∀ q i, f q t₀ i = fEq t₀ (U t₀ i) q) ∧
        ∀ N : ℕ, ∀ q i,
          f q (t₀ + N + 1) i =
            ω • ∑ k ∈ Finset.range N,
              (1 - ω) ^ k •
                fEq (t₀ + N - k) (U (t₀ + N - k) (i - ((k : ℤ) + 1) * m q)) q +
            (1 - ω) ^ N • fEq t₀ (U t₀ (i - ((N : ℤ) + 1) * m q)) q := by
  constructor
  · intro htraj
    exact ⟨(isStepVaryingLatticeTrajectory_def _ _ _ _ _ _).mp htraj |>.1,
      fun N q i ↦ fd_stepVarying_of_add htraj N q i⟩
  · rintro ⟨hinit, hfd⟩
    rw [isStepVaryingLatticeTrajectory_def]
    refine ⟨hinit, fun t ht q i ↦ ?_⟩
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le ht
    rcases N with _ | N
    · have h0 := hfd 0 q i
      simp only [Nat.add_zero, Finset.range_zero, Finset.sum_empty, smul_zero, zero_add,
        pow_zero, one_smul, Nat.cast_zero, one_mul] at h0
      simp only [Nat.add_zero, h0, hinit q (i - m q), ← add_smul]
      norm_num
    · have h1 := hfd (N + 1) q i
      have hprev := hfd N q (i - m q)
      have hadd : t₀ + (N + 1) = t₀ + N + 1 := by omega
      rw [hadd]
      rw [hadd] at h1
      exact h1.trans (fd_stepVarying_of_prev ω m fEq U t₀ N q i _ hprev).symm

/-- Macroscopic finite-difference expansion of an autonomous discrete 1D lattice Boltzmann
trajectory over `N` steps backwards from time `n` (`N ≤ n`) to initial time `n - N`. -/
theorem vklb_equivalent_fd_formulation {Q : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ω : ℝ} {m : Fin Q → ℤ} {fEq : E → Fin Q → E} {U : ℕ → ℤ → E}
    {f : Fin Q → ℕ → ℤ → E} {n N : ℕ} (hN : N ≤ n)
    (htraj : IsLatticeTrajectory ω m fEq U f (n - N)) (q : Fin Q) (i : ℤ) :
    f q (n + 1) i =
      ω • ∑ k ∈ Finset.range N,
        (1 - ω) ^ k • fEq (U (n - k) (i - ((k : ℤ) + 1) * m q)) q +
      (1 - ω) ^ N • fEq (U (n - N) (i - ((N : ℤ) + 1) * m q)) q :=
  vklb_stepVarying_equivalent_fd_formulation (fEq := fun _ ↦ fEq) hN
    ((isLatticeTrajectory_iff_stepVarying ω m fEq U f (n - N)).mp htraj) q i

/-- Full bidirectional equivalence between an autonomous discrete 1D lattice Boltzmann trajectory
starting at `t₀` and the macroscopic finite-difference expansion for every step count `N : ℕ`. -/
theorem isLatticeTrajectory_iff_fd_formulation {Q : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (ω : ℝ) (m : Fin Q → ℤ) (fEq : E → Fin Q → E) (U : ℕ → ℤ → E)
    (f : Fin Q → ℕ → ℤ → E) (t₀ : ℕ) :
    IsLatticeTrajectory ω m fEq U f t₀ ↔
      (∀ q i, f q t₀ i = fEq (U t₀ i) q) ∧
        ∀ N : ℕ, ∀ q i,
          f q (t₀ + N + 1) i =
            ω • ∑ k ∈ Finset.range N,
              (1 - ω) ^ k • fEq (U (t₀ + N - k) (i - ((k : ℤ) + 1) * m q)) q +
            (1 - ω) ^ N • fEq (U t₀ (i - ((N : ℤ) + 1) * m q)) q := by
  rw [isLatticeTrajectory_iff_stepVarying]
  exact isStepVaryingLatticeTrajectory_iff_fd_formulation ω m (fun _ ↦ fEq) U f t₀

end LatticeTrajectory

/-! ### Relaxation $\omega = 1$ D1Q3 Weighted Upwind Finite-Difference Equivalence -/

section OmegaOneEquivalence

/-- Specialization of `vklb_stepVarying_equivalent_fd_formulation` at $\omega = 1$ for $N \ge 1$:
only the $k = 0$ term survives, yielding $f_q^{n+1}(x_i) = f_q^{\mathrm{eq}, n}(U^n(x_{i - m_q}))$
(evaluated at time level `n`, not `n - 1`). -/
theorem vklb_stepVarying_omega_one_fd_formulation {Q : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] {m : Fin Q → ℤ} {fEq : ℕ → E → Fin Q → E} {U : ℕ → ℤ → E}
    {f : Fin Q → ℕ → ℤ → E} {n N : ℕ} (hN1 : 1 ≤ N) (hNn : N ≤ n)
    (htraj : IsStepVaryingLatticeTrajectory 1 m fEq U f (n - N)) (q : Fin Q) (i : ℤ) :
    f q (n + 1) i = fEq n (U n (i - m q)) q := by
  rw [vklb_stepVarying_equivalent_fd_formulation hNn htraj q i, sub_self]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN1
  rw [Finset.sum_range_succ', pow_zero, one_smul, Nat.sub_zero, Nat.cast_zero, zero_add, one_mul]
  have hzero :
      ∑ k ∈ Finset.range M,
        (0 : ℝ) ^ (k + 1) •
          fEq (n - (k + 1)) (U (n - (k + 1)) (i - (((k + 1 : ℕ) : ℤ) + 1) * m q)) q = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [pow_succ]
  rw [hzero, zero_add, one_smul, zero_pow (Nat.succ_ne_zero M), zero_smul, add_zero]

/-- Specialization of `vklb_equivalent_fd_formulation` at $\omega = 1$ for $N \ge 1$: only the
$k = 0$ term survives, yielding $f_q^{n+1}(x_i) = f_q^{\mathrm{eq}}(U^n(x_{i - m_q}))$ (evaluated
at time level `n`, not `n - 1`). -/
theorem vklb_omega_one_fd_formulation {Q : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : Fin Q → ℤ} {fEq : E → Fin Q → E} {U : ℕ → ℤ → E} {f : Fin Q → ℕ → ℤ → E}
    {n N : ℕ} (hN1 : 1 ≤ N) (hNn : N ≤ n)
    (htraj : IsLatticeTrajectory 1 m fEq U f (n - N)) (q : Fin Q) (i : ℤ) :
    f q (n + 1) i = fEq (U n (i - m q)) q :=
  vklb_stepVarying_omega_one_fd_formulation (fEq := fun _ ↦ fEq) hN1 hNn
    ((isLatticeTrajectory_iff_stepVarying 1 m fEq U f (n - N)).mp htraj) q i

/-- Counterexample on a D1Q3 weighted upwind linear-advection trajectory (`ω = 1`, `c = 0`,
`ξ = 1`, `FPos = id`, `FNeg = 0`, `n = 1`, `N = 1`) showing that `f q (n + 1) i` equals
`fEq (U n (i - m q)) q` at step `n` rather than `fEq (U (n - 1) (i - m q)) q` at step `n - 1`. -/
theorem omega_one_step_not_prev_time :
    let fEq : ℝ → Fin 3 → ℝ := weightedUpwindEq1D 0 1 id 0
    ∃ (U : ℕ → ℤ → ℝ) (f : Fin 3 → ℕ → ℤ → ℝ),
      IsLatticeTrajectory 1 d1q3Offsets fEq U f (1 - 1) ∧
      (∀ t i, ∑ q : Fin 3, f q t i = U t i) ∧
      f 0 (1 + 1) 0 ≠ fEq (U (1 - 1) (0 - d1q3Offsets 0)) 0 ∧
      U (1 + 1) 0 ≠
        fEq (U (1 - 1) (0 - 1)) 0 + fEq (U (1 - 1) 0) 1 + fEq (U (1 - 1) (0 + 1)) 2 := by
  intro fEq
  let U : ℕ → ℤ → ℝ := fun t i ↦ (i : ℝ) - (t : ℝ)
  let f : Fin 3 → ℕ → ℤ → ℝ := fun q t i ↦ fEq (U t i) q
  refine ⟨U, f, ?_, ?_, ?_, ?_⟩
  · rw [isLatticeTrajectory_iff]
    refine ⟨fun _ _ ↦ rfl, fun t _ q i ↦ ?_⟩
    rcases (by fin_cases q <;> decide : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
    · simp only [f, fEq, U, d1q3Offsets_zero, weightedUpwindEq1D_zero, zero_smul, zero_add,
        inv_one, one_smul, id_eq, sub_self, Int.cast_sub, Int.cast_one, Nat.cast_add, Nat.cast_one]
      ring
    · simp [f, fEq]
    · simp [f, fEq]
  · intro t i
    exact (hasFirstMoment_iff _).mp (weightedUpwindEq1D_firstMoment 0 1 id 0) (U t i)
  · simp [f, fEq, U, weightedUpwindEq1D_zero]
  · simp [fEq, U, weightedUpwindEq1D_zero, weightedUpwindEq1D_one, weightedUpwindEq1D_two]

/-- Pure algebraic sum of shifted D1Q3 weighted upwind equilibrium distributions over offsets
`d1q3Offsets = ![1, 0, -1]`. -/
theorem sum_weightedUpwindEq1D_shift {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c ξ : ℝ) (FPos FNeg : E → E) (U : ℤ → E) (i : ℤ) :
    (∑ q : Fin 3, weightedUpwindEq1D c ξ FPos FNeg (U (i - d1q3Offsets q)) q) =
      U i + c • (U (i - 1) - (2 : ℝ) • U i + U (i + 1)) -
        ξ⁻¹ • (FPos (U i) - FPos (U (i - 1))) -
        ξ⁻¹ • (FNeg (U (i + 1)) - FNeg (U i)) := by
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, d1q3Offsets_zero, d1q3Offsets_one, d1q3Offsets_two,
    weightedUpwindEq1D_zero, weightedUpwindEq1D_one, weightedUpwindEq1D_two,
    sub_zero, sub_neg_eq_add]
  module

/-- Step-varying explicit finite-difference scheme for D1Q3 weighted upwind VKLB at $\omega = 1$
with step-indexed streaming speed `ξ n` and flux splittings `(FPos n, FNeg n)`. -/
theorem weightedUpwind_stepVarying_fd_equivalence {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c : ℝ} {ξ : ℕ → ℝ} {FPos FNeg : ℕ → E → E} {U : ℕ → ℤ → E} {f : Fin 3 → ℕ → ℤ → E}
    {t₀ n : ℕ} (ht : t₀ ≤ n)
    (htraj : IsStepVaryingLatticeTrajectory 1 d1q3Offsets
      (fun t ↦ weightedUpwindEq1D c (ξ t) (FPos t) (FNeg t)) U f t₀)
    {i : ℤ} (hU : U (n + 1) i = ∑ q : Fin 3, f q (n + 1) i) :
    U (n + 1) i =
      U n i + c • (U n (i - 1) - (2 : ℝ) • U n i + U n (i + 1)) -
        (ξ n)⁻¹ • (FPos n (U n i) - FPos n (U n (i - 1))) -
        (ξ n)⁻¹ • (FNeg n (U n (i + 1)) - FNeg n (U n i)) := by
  have hstep : ∀ q : Fin 3,
      f q (n + 1) i =
        weightedUpwindEq1D c (ξ n) (FPos n) (FNeg n) (U n (i - d1q3Offsets q)) q := by
    intro q
    have hs := (isStepVaryingLatticeTrajectory_def _ _ _ _ _ _).mp htraj |>.2 n ht q i
    simpa only [sub_self, zero_smul, zero_add, one_smul] using hs
  rw [hU]
  simp_rw [hstep]
  exact sum_weightedUpwindEq1D_shift c (ξ n) (FPos n) (FNeg n) (U n) i

/-- Equivalent explicit finite-difference scheme for D1Q3 weighted upwind VKLB at $\omega = 1$
and macroscopic recovery $U_i^{n+1} = \sum_{q=0}^2 f_q^{n+1}(x_i)$. -/
theorem weightedUpwind_fd_equivalence {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c ξ : ℝ} {FPos FNeg : E → E} {U : ℕ → ℤ → E} {f : Fin 3 → ℕ → ℤ → E}
    {t₀ n : ℕ} (ht : t₀ ≤ n)
    (htraj : IsLatticeTrajectory 1 d1q3Offsets (weightedUpwindEq1D c ξ FPos FNeg) U f t₀)
    {i : ℤ} (hU : U (n + 1) i = ∑ q : Fin 3, f q (n + 1) i) :
    U (n + 1) i =
      U n i + c • (U n (i - 1) - (2 : ℝ) • U n i + U n (i + 1)) -
        ξ⁻¹ • (FPos (U n i) - FPos (U n (i - 1))) -
        ξ⁻¹ • (FNeg (U n (i + 1)) - FNeg (U n i)) :=
  weightedUpwind_stepVarying_fd_equivalence (ξ := fun _ ↦ ξ) (FPos := fun _ ↦ FPos)
    (FNeg := fun _ ↦ FNeg) ht
    ((isLatticeTrajectory_iff_stepVarying 1 d1q3Offsets _ U f t₀).mp htraj) hU

/-- Identifying the 1D velocity vector `![(d1q3Offsets q : ℝ) * ξ]` with `d1q3Velocities ξ q`
from `KineticFramework`. -/
theorem d1q3Offsets_vel_eq_d1q3Velocities (ξ : ℝ) (q : Fin 3) :
    ![(d1q3Offsets q : ℝ) * ξ] = fun (_ : Fin 1) ↦ d1q3Velocities ξ q := by
  ext d
  fin_cases d
  fin_cases q <;> simp

/-- Direct `vklbStep` version of the $\omega = 1$ finite-difference equivalence on uniform lattice
nodes `cellCenter Δx i` with `Δt = Δx / ξ` (`ξ ≠ 0`). -/
theorem weightedUpwind_fd_equivalence_of_vklbStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c Δx : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) (FPos FNeg : E → E)
    (f : Fin 3 → (Fin 1 → ℝ) → E) (U : (Fin 1 → ℝ) → E) (i : ℤ) :
    (∑ q : Fin 3,
      vklbStep 1 (Δx / ξ) (fun q (_ : Fin 1) ↦ d1q3Velocities ξ q)
        (weightedUpwindEq1D c ξ FPos FNeg) f U q
        ![NumericalAnalysis.FiniteVolume.cellCenter Δx i]) =
      U ![NumericalAnalysis.FiniteVolume.cellCenter Δx i] +
        c • (U ![NumericalAnalysis.FiniteVolume.cellCenter Δx (i - 1)] -
          (2 : ℝ) • U ![NumericalAnalysis.FiniteVolume.cellCenter Δx i] +
          U ![NumericalAnalysis.FiniteVolume.cellCenter Δx (i + 1)]) -
        ξ⁻¹ • (FPos (U ![NumericalAnalysis.FiniteVolume.cellCenter Δx i]) -
          FPos (U ![NumericalAnalysis.FiniteVolume.cellCenter Δx (i - 1)])) -
        ξ⁻¹ • (FNeg (U ![NumericalAnalysis.FiniteVolume.cellCenter Δx (i + 1)]) -
          FNeg (U ![NumericalAnalysis.FiniteVolume.cellCenter Δx i])) := by
  have hv : (fun q (_ : Fin 1) ↦ d1q3Velocities ξ q) = fun q ↦ ![(d1q3Offsets q : ℝ) * ξ] := by
    funext q; exact (d1q3Offsets_vel_eq_d1q3Velocities ξ q).symm
  rw [hv]
  simp_rw [vklbStep_cellCenter 1 Δx hξ, sub_self, zero_smul, zero_add, one_smul]
  exact sum_weightedUpwindEq1D_shift c ξ FPos FNeg
    (fun j ↦ U ![NumericalAnalysis.FiniteVolume.cellCenter Δx j]) i

/-- Bridge identifying the three-point diffusive stencil `c • (U_{i-1} - 2 U_i + U_{i+1})` with
`(c * Δx ^ 2) • NumericalAnalysis.centeredDiffOp 2 1 Δx (fun k ↦ U (i + k))` for `Δx ≠ 0`. -/
theorem diffusive_stencil_eq_centeredDiffOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) (U : ℤ → E) (i : ℤ) :
    c • (U (i - 1) - (2 : ℝ) • U i + U (i + 1)) =
      (c * Δx ^ 2) • NumericalAnalysis.centeredDiffOp 2 1 Δx (fun k ↦ U (i + k)) := by
  rw [NumericalAnalysis.centeredDiffOp_two_one, smul_smul]
  have hcoeff : (c * Δx ^ 2) * (Δx ^ 2)⁻¹ = c := by
    rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hΔx), mul_one]
  rw [hcoeff]
  congr 1
  simp only [add_zero]
  rw [← sub_eq_add_neg i 1]
  abel

end OmegaOneEquivalence

/-! ### Taylor Consistency of the Diffusive Stencil -/

section TaylorConsistency

private theorem pow_isBigO_pow_of_le_nhdsWithin_zero {m n : ℕ} (hmn : m ≤ n) :
    (fun dx : ℝ ↦ dx ^ n) =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ m) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos)
  filter_upwards [hball] with dx hdx
  simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hdx
  simp only [Real.norm_eq_abs, norm_pow, one_mul]
  exact pow_le_pow_of_le_one (abs_nonneg dx) hdx.le hmn

/-- Sharp $\mathcal{O}(\Delta x^4)$ Taylor remainder for the symmetric diffusive stencil
$c(u(x - \Delta x) - 2 u(x) + u(x + \Delta x)) - c \Delta x^2 u''(x)$ when `u` is $C^4$ at `x`. -/
theorem diffusive_stencil_taylor_isBigO_pow_four {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) {u : ℝ → E} {x : ℝ} (hu : ContDiffAt ℝ 4 u x) :
    (fun dx : ℝ ↦
        c • (u (x - dx) - (2 : ℝ) • u x + u (x + dx)) - (c * dx ^ 2) • iteratedDeriv 2 u x)
      =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ 4) := by
  have hu' : ContDiffAt ℝ (2 + 2 * 1 : ℕ) u x := by
    simpa only [Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat] using hu
  have hO := NumericalAnalysis.centeredDiffOp_gridSample_sub_isBigO (u := u) (p := 2) (q := 1)
    (by decide) le_rfl hu'
  have hcoeff : (fun dx : ℝ ↦ c * dx ^ 2) =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ 2) :=
    (Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx ^ 2) (𝓝[≠] 0)).const_mul_left c
  have hprod :
      (fun dx : ℝ ↦ (c * dx ^ 2) •
        (NumericalAnalysis.centeredDiffOp 2 1 dx (NumericalAnalysis.gridSample x dx u) -
          iteratedDeriv 2 u x)) =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ 4) := by
    have hsmul := hcoeff.smul hO
    have hpow4 : (fun dx : ℝ ↦ dx ^ 2 • dx ^ (2 * 1)) = fun dx : ℝ ↦ dx ^ 4 := by
      funext dx; simp only [smul_eq_mul]; ring
    simpa only [hpow4] using hsmul
  refine hprod.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : dx ≠ 0)
  rw [smul_sub, NumericalAnalysis.centeredDiffOp_two_one]
  simp only [NumericalAnalysis.gridSample_apply, Int.cast_one, one_mul, Int.cast_zero, zero_mul,
    add_zero, Int.cast_neg, neg_mul]
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hdx), mul_one, ← sub_eq_add_neg]
  congr 2
  abel

/-- Third-order $\mathcal{O}(\Delta x^3)$ Taylor remainder for the diffusive stencil, matching the
leading truncation order in the conservation-law consistency estimate. -/
theorem diffusive_stencil_taylor_isBigO_pow_three {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) {u : ℝ → E} {x : ℝ} (hu : ContDiffAt ℝ 4 u x) :
    (fun dx : ℝ ↦
        c • (u (x - dx) - (2 : ℝ) • u x + u (x + dx)) - (c * dx ^ 2) • iteratedDeriv 2 u x)
      =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ 3) :=
  (diffusive_stencil_taylor_isBigO_pow_four c hu).trans
    (pow_isBigO_pow_of_le_nhdsWithin_zero (by decide))

/-- The diffusive stencil $c(u(x - \Delta x) - 2 u(x) + u(x + \Delta x))$ is
$\mathcal{O}(\Delta x^2)$ for `ContDiffAt ℝ 4 u x`. -/
theorem diffusive_stencil_isBigO_pow_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) {u : ℝ → E} {x : ℝ} (hu : ContDiffAt ℝ 4 u x) :
    (fun dx : ℝ ↦ c • (u (x - dx) - (2 : ℝ) • u x + u (x + dx)))
      =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ 2) := by
  have hrem :
      (fun dx : ℝ ↦
        c • (u (x - dx) - (2 : ℝ) • u x + u (x + dx)) - (c * dx ^ 2) • iteratedDeriv 2 u x)
      =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ 2) :=
    (diffusive_stencil_taylor_isBigO_pow_four c hu).trans
      (pow_isBigO_pow_of_le_nhdsWithin_zero (by decide))
  have hlead :
      (fun dx : ℝ ↦ (c * dx ^ 2) • iteratedDeriv 2 u x) =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨|c| * ‖iteratedDeriv 2 u x‖, Filter.Eventually.of_forall fun dx ↦ ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_mul, norm_pow, Real.norm_eq_abs, abs_pow]
    ring_nf
    exact le_rfl
  simpa only [sub_add_cancel] using hrem.add hlead

private theorem exists_norm_sub_sub_deriv_le_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ h : ℝ, ‖h‖ < δ →
      ‖f (x + h) - f x - h • deriv f x‖ ≤ C * ‖h‖ ^ 2 := by
  have hdf : DifferentiableAt ℝ (deriv f) x :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.mp hdf.hasFDerivAt.isBigO_sub
  have hdiff_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hdiff_ev.and hC_ev)
  let M : ℝ := max C 0
  refine ⟨M, le_max_right C 0, δ, hδ_pos, fun h hh ↦ ?_⟩
  let g : ℝ → E := fun y ↦ f y - y • deriv f x
  have hx_ball : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ_pos
  have hxh_ball : x + h ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_self_add_left]
    exact hh
  have hseg_ball : segment ℝ x (x + h) ⊆ Metric.ball x δ :=
    (convex_ball x δ).segment_subset hx_ball hxh_ball
  have hseg_cball : segment ℝ x (x + h) ⊆ Metric.closedBall x ‖h‖ :=
    (convex_closedBall x ‖h‖).segment_subset (Metric.mem_closedBall_self (norm_nonneg h))
      (by rw [Metric.mem_closedBall, dist_self_add_left])
  have hderiv_seg : ∀ y ∈ segment ℝ x (x + h),
      HasDerivWithinAt g (deriv f y - deriv f x) (segment ℝ x (x + h)) y := by
    intro y hy
    have hg_at : HasDerivAt g (deriv f y - (1 : ℝ) • deriv f x) y :=
      (hδ (hseg_ball hy)).1.hasDerivAt.sub ((hasDerivAt_id y).smul_const (deriv f x))
    rw [one_smul] at hg_at
    exact hg_at.hasDerivWithinAt
  have hbound_seg : ∀ y ∈ segment ℝ x (x + h), ‖deriv f y - deriv f x‖ ≤ M * ‖h‖ := by
    intro y hy
    have hyx : ‖y - x‖ ≤ ‖h‖ := by
      simpa only [dist_eq_norm] using Metric.mem_closedBall.mp (hseg_cball hy)
    calc
      ‖deriv f y - deriv f x‖ ≤ C * ‖y - x‖ := (hδ (hseg_ball hy)).2
      _ ≤ M * ‖y - x‖ := mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)
      _ ≤ M * ‖h‖ := mul_le_mul_of_nonneg_left hyx (le_max_right C 0)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_seg hbound_seg
    (convex_segment x (x + h)) (left_mem_segment ℝ x (x + h)) (right_mem_segment ℝ x (x + h))
  have hgsub : g (x + h) - g x = f (x + h) - f x - h • deriv f x := by
    dsimp [g]; module
  rw [hgsub, add_sub_cancel_left] at hmv
  exact hmv.trans_eq (by ring)

private theorem scaled_diff_sub_deriv_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : a ≠ 0) {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    (fun dx : ℝ ↦ (a * dx)⁻¹ • (f (x + a * dx) - f x) - deriv f x) =O[𝓝[≠] 0]
      (fun dx : ℝ ↦ dx) := by
  obtain ⟨C, _, δ, hδ_pos, hbound⟩ := exists_norm_sub_sub_deriv_le_sq hf
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  rw [Asymptotics.isBigO_iff]
  refine ⟨C * |a|, ?_⟩
  have hball : Metric.ball (0 : ℝ) (δ / |a|) ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (div_pos hδ_pos ha_pos))
  filter_upwards [self_mem_nhdsWithin, hball] with dx (hdx : dx ≠ 0) hdx_ball
  have hs_ne : a * dx ≠ 0 := mul_ne_zero ha hdx
  have hs_lt : ‖a * dx‖ < δ := by
    rw [norm_mul, Real.norm_eq_abs, ← lt_div_iff₀' ha_pos]
    simpa only [Metric.mem_ball, dist_zero_right] using hdx_ball
  have hrew : (a * dx)⁻¹ • (f (x + a * dx) - f x) - deriv f x =
      (a * dx)⁻¹ • (f (x + a * dx) - f x - (a * dx) • deriv f x) := by
    conv_rhs => rw [smul_sub, smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
  rw [hrew, norm_smul, norm_inv]
  have hs_pos : 0 < ‖a * dx‖ := norm_pos_iff.mpr hs_ne
  calc
    ‖a * dx‖⁻¹ * ‖f (x + a * dx) - f x - (a * dx) • deriv f x‖
        ≤ ‖a * dx‖⁻¹ * (C * ‖a * dx‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hbound (a * dx) hs_lt) (inv_nonneg.mpr hs_pos.le)
    _ = C * ‖a * dx‖ := by
      rw [sq, ← mul_assoc, mul_comm ‖a * dx‖⁻¹ C, mul_assoc, inv_mul_cancel_left₀ hs_pos.ne']
    _ = C * |a| * ‖dx‖ := by
      rw [norm_mul, Real.norm_eq_abs, mul_assoc]

private theorem scaled_diffusive_stencil_isBigO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c ξ : ℝ) {u : ℝ → E} {x : ℝ} (hu : ContDiffAt ℝ 2 u x) :
    (fun dx : ℝ ↦ ((dx / ξ)⁻¹ * c) • (u (x - dx) - (2 : ℝ) • u x + u (x + dx))) =O[𝓝[≠] 0]
      (fun dx : ℝ ↦ dx) := by
  obtain ⟨C, _, δ, hδ_pos, hbound⟩ := exists_norm_sub_sub_deriv_le_sq hu
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * C * |ξ| * |c|, ?_⟩
  have hball : Metric.ball (0 : ℝ) δ ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ_pos)
  filter_upwards [self_mem_nhdsWithin, hball] with dx (hdx : dx ≠ 0) hdx_ball
  have hdx_lt : ‖dx‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hdx_ball
  have hndx_lt : ‖-dx‖ < δ := by simpa only [norm_neg] using hdx_lt
  have hsplit_stencil :
      u (x - dx) - (2 : ℝ) • u x + u (x + dx) =
        (u (x + dx) - u x - dx • deriv u x) +
          (u (x + -dx) - u x - (-dx) • deriv u x) := by
    rw [← sub_eq_add_neg x dx]
    module
  have hnorm_stencil : ‖u (x - dx) - (2 : ℝ) • u x + u (x + dx)‖ ≤ 2 * C * ‖dx‖ ^ 2 := by
    rw [hsplit_stencil]
    calc
      ‖(u (x + dx) - u x - dx • deriv u x) + (u (x + -dx) - u x - (-dx) • deriv u x)‖
          ≤ ‖u (x + dx) - u x - dx • deriv u x‖ + ‖u (x + -dx) - u x - (-dx) • deriv u x‖ :=
        norm_add_le _ _
      _ ≤ C * ‖dx‖ ^ 2 + C * ‖-dx‖ ^ 2 := add_le_add (hbound dx hdx_lt) (hbound (-dx) hndx_lt)
      _ = 2 * C * ‖dx‖ ^ 2 := by rw [norm_neg]; ring
  have hdx_pos : 0 < ‖dx‖ := norm_pos_iff.mpr hdx
  have hcoeff : ‖(dx / ξ)⁻¹ * c‖ ≤ |ξ| * |c| * ‖dx‖⁻¹ := by
    rw [inv_div, norm_mul, norm_div, Real.norm_eq_abs ξ, Real.norm_eq_abs c]
    exact le_of_eq (by ring)
  rw [norm_smul]
  calc
    ‖(dx / ξ)⁻¹ * c‖ * ‖u (x - dx) - (2 : ℝ) • u x + u (x + dx)‖
        ≤ (|ξ| * |c| * ‖dx‖⁻¹) * (2 * C * ‖dx‖ ^ 2) :=
      mul_le_mul hcoeff hnorm_stencil (norm_nonneg _) (by positivity)
    _ = 2 * C * |ξ| * |c| * ‖dx‖ := by
      have hcancel : ‖dx‖⁻¹ * ‖dx‖ ^ 2 = ‖dx‖ := by
        rw [sq, inv_mul_cancel_left₀ hdx_pos.ne']
      calc
        (|ξ| * |c| * ‖dx‖⁻¹) * (2 * C * ‖dx‖ ^ 2) =
            2 * C * |ξ| * |c| * (‖dx‖⁻¹ * ‖dx‖ ^ 2) := by ring
        _ = 2 * C * |ξ| * |c| * ‖dx‖ := by rw [hcancel]

/-- Continuous-space sampling of the explicit $\omega = 1$ D1Q3 weighted upwind finite-difference
step at spatial grid spacing `dx`:
$u(x) + c(u(x - \Delta x) - 2 u(x) + u(x + \Delta x)) - \xi^{-1}(\mathcal{F}^{(+)}(u(x)) -
\mathcal{F}^{(+)}(u(x - \Delta x))) - \xi^{-1}(\mathcal{F}^{(-)}(u(x + \Delta x)) -
\mathcal{F}^{(-)}(u(x)))$. -/
noncomputable def weightedUpwindFDStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c ξ dx : ℝ) (FPos FNeg : E → E) (u : ℝ → E) (x : ℝ) : E :=
  u x + c • (u (x - dx) - (2 : ℝ) • u x + u (x + dx)) -
    ξ⁻¹ • (FPos (u x) - FPos (u (x - dx))) -
    ξ⁻¹ • (FNeg (u (x + dx)) - FNeg (u x))

/-- Definitional characterization of `weightedUpwindFDStep`. -/
theorem weightedUpwindFDStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c ξ dx : ℝ) (FPos FNeg : E → E) (u : ℝ → E) (x : ℝ) :
    weightedUpwindFDStep c ξ dx FPos FNeg u x =
      u x + c • (u (x - dx) - (2 : ℝ) • u x + u (x + dx)) -
        ξ⁻¹ • (FPos (u x) - FPos (u (x - dx))) -
        ξ⁻¹ • (FNeg (u (x + dx)) - FNeg (u x)) := by
  rfl

/-- Simp evaluation of `weightedUpwindFDStep`. -/
@[simp]
theorem weightedUpwindFDStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c ξ dx : ℝ) (FPos FNeg : E → E) (u : ℝ → E) (x : ℝ) :
    weightedUpwindFDStep c ξ dx FPos FNeg u x =
      u x + c • (u (x - dx) - (2 : ℝ) • u x + u (x + dx)) -
        ξ⁻¹ • (FPos (u x) - FPos (u (x - dx))) -
        ξ⁻¹ • (FNeg (u (x + dx)) - FNeg (u x)) := by
  rfl

/-- First-order $\mathcal{O}(\Delta x)$ local truncation consistency of the $\omega = 1$ D1Q3
weighted upwind finite-difference operator `weightedUpwindFDStep` with the 1D hyperbolic
conservation law $\partial_t U + \partial_x F(U) = 0$ along $\Delta t = \Delta x / \xi$
($\xi \neq 0$) for $C^2$ profiles. -/
theorem weightedUpwind_fd_consistency_isBigO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) {F FPos FNeg : E → E}
    (hsplit : IsFluxSplitting F FPos FNeg) {U : ℝ → ℝ → E} {x t : ℝ}
    (hUt : ContDiffAt ℝ 2 (U x) t)
    (hUx : ContDiffAt ℝ 2 (fun y ↦ U y t) x)
    (hFPos : ContDiffAt ℝ 2 (fun y ↦ FPos (U y t)) x)
    (hFNeg : ContDiffAt ℝ 2 (fun y ↦ FNeg (U y t)) x) :
    (fun dx : ℝ ↦
        (dx / ξ)⁻¹ •
          (U x (t + dx / ξ) - weightedUpwindFDStep c ξ dx FPos FNeg (fun y ↦ U y t) x) -
        (deriv (U x) t + deriv (fun y ↦ F (U y t)) x))
      =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx) := by
  let gPos : ℝ → E := fun y ↦ FPos (U y t)
  let gNeg : ℝ → E := fun y ↦ FNeg (U y t)
  have hF_eq : (fun y ↦ F (U y t)) = gPos + gNeg :=
    funext fun y ↦ ((isFluxSplitting_iff F FPos FNeg).mp hsplit (U y t)).symm
  have hderivF : deriv (fun y ↦ F (U y t)) x = deriv gPos x + deriv gNeg x := by
    rw [hF_eq]
    exact deriv_add (hFPos.differentiableAt (by simp)) (hFNeg.differentiableAt (by simp))
  have h1 := scaled_diff_sub_deriv_isBigO (inv_ne_zero hξ) hUt
  have h2 := scaled_diffusive_stencil_isBigO c ξ hUx
  have h3 := scaled_diff_sub_deriv_isBigO (neg_ne_zero.mpr one_ne_zero) hFPos
  have h4 := scaled_diff_sub_deriv_isBigO one_ne_zero hFNeg
  refine (((h1.sub h2).add h3).add h4).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : dx ≠ 0)
  rw [weightedUpwindFDStep_apply, hderivF]
  dsimp only [gPos, gNeg]
  have hdiv_eq : dx / ξ = ξ⁻¹ * dx := div_eq_inv_mul dx ξ
  have hc1 : (dx / ξ)⁻¹ * ξ⁻¹ = dx⁻¹ := by field_simp [hξ, hdx]
  have hc2 : ((-1 : ℝ) * dx)⁻¹ = -dx⁻¹ := by field_simp [hdx]
  have hxneg : x + (-1 : ℝ) * dx = x - dx := by ring
  have hxpos : x + (1 : ℝ) * dx = x + dx := by ring
  have hc4 : ((1 : ℝ) * dx)⁻¹ = dx⁻¹ := by rw [one_mul]
  rw [hc2, hxneg, hc4, hxpos]
  conv_lhs => rw [← hdiv_eq]
  simp only [smul_add, smul_sub, smul_smul, hc1]
  module

/-- When `U` satisfies the 1D conservation law $\partial_t U(x, t) + \partial_x F(U(x, t)) = 0$,
the divided local truncation error of `weightedUpwindFDStep` is $\mathcal{O}(\Delta x)$ as
$\Delta x \to 0$. -/
theorem weightedUpwind_fd_truncation_isBigO_of_sol {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) {F FPos FNeg : E → E}
    (hsplit : IsFluxSplitting F FPos FNeg) {U : ℝ → ℝ → E} {x t : ℝ}
    (hUt : ContDiffAt ℝ 2 (U x) t)
    (hUx : ContDiffAt ℝ 2 (fun y ↦ U y t) x)
    (hFPos : ContDiffAt ℝ 2 (fun y ↦ FPos (U y t)) x)
    (hFNeg : ContDiffAt ℝ 2 (fun y ↦ FNeg (U y t)) x)
    (hsol : deriv (U x) t + deriv (fun y ↦ F (U y t)) x = 0) :
    (fun dx : ℝ ↦
        (dx / ξ)⁻¹ •
          (U x (t + dx / ξ) - weightedUpwindFDStep c ξ dx FPos FNeg (fun y ↦ U y t) x))
      =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx) := by
  simpa only [hsol, sub_zero] using
    weightedUpwind_fd_consistency_isBigO c hξ hsplit hUt hUx hFPos hFNeg

end TaylorConsistency

/-! ### Conservative Finite-Volume and Local Lax--Friedrichs Equivalence -/

section FiniteVolumeEquivalence

/-- Interface numerical flux for the $\omega = 1$ weighted upwind VKLB scheme:
$\mathscr{F}_{i + 1/2} = (\mathcal{F}^{(+)}(u_L) + \mathcal{F}^{(-)}(u_R)) - c\xi(u_R - u_L)$. -/
@[expose]
def weightedUpwindNumFlux {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c ξ : ℝ) (FPos FNeg : E → E) (uL uR : E) : E :=
  (FPos uL + FNeg uR) - (c * ξ) • (uR - uL)

/-- Definitional characterization of `weightedUpwindNumFlux`. -/
theorem weightedUpwindNumFlux_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c ξ : ℝ) (FPos FNeg : E → E) :
    weightedUpwindNumFlux c ξ FPos FNeg =
      fun uL uR ↦ (FPos uL + FNeg uR) - (c * ξ) • (uR - uL) :=
  rfl

/-- Simp evaluation of `weightedUpwindNumFlux`. -/
@[simp]
theorem weightedUpwindNumFlux_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c ξ : ℝ) (FPos FNeg : E → E) (uL uR : E) :
    weightedUpwindNumFlux c ξ FPos FNeg uL uR =
      (FPos uL + FNeg uR) - (c * ξ) • (uR - uL) :=
  rfl

/-- Consistency of `weightedUpwindNumFlux` on identical states whenever `FPos + FNeg = F`. -/
theorem weightedUpwindNumFlux_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c ξ : ℝ) {F FPos FNeg : E → E} (hsplit : IsFluxSplitting F FPos FNeg) (u : E) :
    weightedUpwindNumFlux c ξ FPos FNeg u u = F u := by
  simp only [weightedUpwindNumFlux_apply, sub_self, smul_zero, sub_zero]
  exact (isFluxSplitting_iff F FPos FNeg).mp hsplit u

/-- Algebraic conservation split of the symmetric diffusive stencil (correcting the misprinted
inner `c` in `c(U_{i+1} - U_i) - c(U_i - c U_{i-1})`). -/
theorem diffusive_stencil_eq_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) (U : ℤ → E) (i : ℤ) :
    c • (U (i - 1) - (2 : ℝ) • U i + U (i + 1)) =
      c • (U (i + 1) - U i) - c • (U i - U (i - 1)) := by
  module

/-- Witness that the source proof's misprinted RHS `c(U_{i+1} - U_i) - c(U_i - c U_{i-1})` does
not equal the diffusive stencil in general (`c = 2`, constant `U = 1`). -/
theorem diffusive_stencil_typo_not_eq :
    ∃ (c : ℝ) (U : ℤ → ℝ) (i : ℤ),
      c • (U (i - 1) - (2 : ℝ) • U i + U (i + 1)) ≠
        c • (U (i + 1) - U i) - c • (U i - c • U (i - 1)) := by
  refine ⟨2, fun _ ↦ 1, 0, ?_⟩
  norm_num

/-- Equivalence between `NumericalAnalysis.FiniteVolume.conservativeUpdate` with
`weightedUpwindNumFlux` and the $\omega = 1$ weighted upwind finite-difference scheme when
`Δx = ξ * Δt`, `ξ ≠ 0`, `Δt ≠ 0` (`Δt / Δx = ξ⁻¹`). -/
theorem weightedUpwind_fv_equivalence {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c Δt Δx : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) (hΔt : Δt ≠ 0) (hΔx : Δx = ξ * Δt)
    (FPos FNeg : E → E) (U : ℤ → E) (i : ℤ) :
    NumericalAnalysis.FiniteVolume.conservativeUpdate Δt Δx U
        (fun j ↦ weightedUpwindNumFlux c ξ FPos FNeg (U j) (U (j + 1))) i =
      U i + c • (U (i - 1) - (2 : ℝ) • U i + U (i + 1)) -
        ξ⁻¹ • (FPos (U i) - FPos (U (i - 1))) -
        ξ⁻¹ • (FNeg (U (i + 1)) - FNeg (U i)) := by
  rw [NumericalAnalysis.FiniteVolume.conservativeUpdate_def]
  have hratio : Δt / Δx = ξ⁻¹ := by
    rw [hΔx]
    field_simp [hξ, hΔt]
  have hpred : i - 1 + 1 = i := sub_add_cancel i 1
  rw [hratio]
  simp only [weightedUpwindNumFlux_apply, hpred]
  have hflux_diff :
      ((FPos (U i) + FNeg (U (i + 1))) - (c * ξ) • (U (i + 1) - U i)) -
        ((FPos (U (i - 1)) + FNeg (U i)) - (c * ξ) • (U i - U (i - 1))) =
      (FPos (U i) - FPos (U (i - 1))) + (FNeg (U (i + 1)) - FNeg (U i)) -
        (c * ξ) • (U (i - 1) - (2 : ℝ) • U i + U (i + 1)) := by
    rw [diffusive_stencil_eq_sub (c * ξ) U i]
    module
  have hcancel : ξ⁻¹ * (c * ξ) = c := by field_simp [hξ]
  rw [hflux_diff, smul_sub, smul_add, smul_smul, hcancel]
  module

/-- Direct equivalence between the $\omega = 1$ D1Q3 weighted upwind VKLB macroscopic update and
`NumericalAnalysis.FiniteVolume.conservativeUpdate` with `weightedUpwindNumFlux`. -/
theorem weightedUpwind_vklb_eq_conservativeUpdate {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c Δt Δx ξ : ℝ} (hξ : ξ ≠ 0) (hΔt : Δt ≠ 0) (hΔx : Δx = ξ * Δt)
    {FPos FNeg : E → E} {U : ℕ → ℤ → E} {f : Fin 3 → ℕ → ℤ → E}
    {t₀ n : ℕ} (ht : t₀ ≤ n)
    (htraj : IsLatticeTrajectory 1 d1q3Offsets (weightedUpwindEq1D c ξ FPos FNeg) U f t₀)
    {i : ℤ} (hU : U (n + 1) i = ∑ q : Fin 3, f q (n + 1) i) :
    U (n + 1) i =
      NumericalAnalysis.FiniteVolume.conservativeUpdate Δt Δx (U n)
        (fun j ↦ weightedUpwindNumFlux c ξ FPos FNeg (U n j) (U n (j + 1))) i :=
  (weightedUpwind_fd_equivalence ht htraj hU).trans
    (weightedUpwind_fv_equivalence c Δt Δx hξ hΔt hΔx FPos FNeg (U n) i).symm

/-- Exact discrete conservation over a finite integer cell interval `[jMin, jMax]` for the
weighted upwind finite-volume update. -/
theorem sum_Icc_weightedUpwind_conservation {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c Δt Δx ξ : ℝ) (FPos FNeg : E → E) (U : ℤ → E) {jMin jMax : ℤ} (h : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax,
        NumericalAnalysis.FiniteVolume.conservativeUpdate Δt Δx U
          (fun k ↦ weightedUpwindNumFlux c ξ FPos FNeg (U k) (U (k + 1))) j =
      (∑ j ∈ Finset.Icc jMin jMax, U j) -
        (Δt / Δx) •
          (weightedUpwindNumFlux c ξ FPos FNeg (U jMax) (U (jMax + 1)) -
            weightedUpwindNumFlux c ξ FPos FNeg (U (jMin - 1)) (U jMin)) := by
  have hsum := NumericalAnalysis.FiniteVolume.sum_Icc_conservativeUpdate Δt Δx U
    (fun k ↦ weightedUpwindNumFlux c ξ FPos FNeg (U k) (U (k + 1))) h
  simpa only [sub_add_cancel] using hsum

/-- Exact periodic discrete mass conservation on `[jMin, jMax]` for the weighted upwind
finite-volume update when boundary states match (`U jMax = U (jMin - 1)` and
`U (jMax + 1) = U jMin`). -/
theorem sum_Icc_weightedUpwind_conservation_periodic {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c Δt Δx ξ : ℝ) (FPos FNeg : E → E) (U : ℤ → E) {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hL : U jMax = U (jMin - 1)) (hR : U (jMax + 1) = U jMin) :
    ∑ j ∈ Finset.Icc jMin jMax,
        NumericalAnalysis.FiniteVolume.conservativeUpdate Δt Δx U
          (fun k ↦ weightedUpwindNumFlux c ξ FPos FNeg (U k) (U (k + 1))) j =
      ∑ j ∈ Finset.Icc jMin jMax, U j := by
  refine NumericalAnalysis.FiniteVolume.sum_Icc_conservativeUpdate_eq_of_flux_eq Δt Δx U
    (fun k ↦ weightedUpwindNumFlux c ξ FPos FNeg (U k) (U (k + 1))) h ?_
  have hpred : jMin - 1 + 1 = jMin := sub_add_cancel jMin 1
  rw [hpred, hL, hR]

/-- Total discrete mass conservation on `[jMin, jMax]` for the $\omega = 1$ D1Q3 weighted upwind
VKLB update under periodic boundary matching. -/
theorem sum_Icc_weightedUpwind_vklb_conservation_periodic {E : Type*} [AddCommGroup E]
    [Module ℝ E] {c Δt Δx ξ : ℝ} (hξ : ξ ≠ 0) (hΔt : Δt ≠ 0) (hΔx : Δx = ξ * Δt)
    {FPos FNeg : E → E} {U : ℕ → ℤ → E} {f : Fin 3 → ℕ → ℤ → E}
    {t₀ n : ℕ} (ht : t₀ ≤ n)
    (htraj : IsLatticeTrajectory 1 d1q3Offsets (weightedUpwindEq1D c ξ FPos FNeg) U f t₀)
    (hU : ∀ j, U (n + 1) j = ∑ q : Fin 3, f q (n + 1) j)
    {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hL : U n jMax = U n (jMin - 1)) (hR : U n (jMax + 1) = U n jMin) :
    ∑ j ∈ Finset.Icc jMin jMax, U (n + 1) j = ∑ j ∈ Finset.Icc jMin jMax, U n j := by
  have hcongr :
      ∑ j ∈ Finset.Icc jMin jMax, U (n + 1) j =
        ∑ j ∈ Finset.Icc jMin jMax,
          NumericalAnalysis.FiniteVolume.conservativeUpdate Δt Δx (U n)
            (fun k ↦ weightedUpwindNumFlux c ξ FPos FNeg (U n k) (U n (k + 1))) j :=
    Finset.sum_congr rfl fun j _ ↦
      weightedUpwind_vklb_eq_conservativeUpdate hξ hΔt hΔx ht htraj (hU j)
  rw [hcongr]
  exact sum_Icc_weightedUpwind_conservation_periodic c Δt Δx ξ FPos FNeg (U n) h hL hR

/-- In the zero-eigenvalue limit $\mathcal{F}^{(\pm)}(U) = \frac{1}{2} F(U)$,
`weightedUpwindNumFlux` coincides with `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux` with
dissipation coefficient `2 * c * ξ`. -/
theorem weightedUpwindNumFlux_half_eq_laxFriedrichs {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c ξ : ℝ) (F : E → E) (uL uR : E) :
    weightedUpwindNumFlux c ξ (fun u ↦ (1 / 2 : ℝ) • F u) (fun u ↦ (1 / 2 : ℝ) • F u) uL uR =
      NumericalAnalysis.FiniteVolume.laxFriedrichsFlux F (2 * c * ξ) uL uR := by
  have hhalf : (1 / 2 : ℝ) * (2 * c * ξ) = c * ξ := by ring
  rw [weightedUpwindNumFlux_apply, NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def]
  simp only [smul_sub, smul_add, smul_smul, hhalf]

/-- At $c = \nu / 2$, the zero-eigenvalue weighted upwind numerical flux recovers
`laxFriedrichsFlux F (ν * ξ)`. -/
theorem weightedUpwindNumFlux_half_cfl_eq_laxFriedrichs {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ν ξ : ℝ) (F : E → E) (uL uR : E) :
    weightedUpwindNumFlux (ν / 2) ξ
        (fun u ↦ (1 / 2 : ℝ) • F u) (fun u ↦ (1 / 2 : ℝ) • F u) uL uR =
      NumericalAnalysis.FiniteVolume.laxFriedrichsFlux F (ν * ξ) uL uR := by
  rw [weightedUpwindNumFlux_half_eq_laxFriedrichs]
  have hcoeff : 2 * (ν / 2) * ξ = ν * ξ := by ring
  rw [hcoeff]

/-- At $c = \nu / 2$ and $\xi = L / \nu$ ($\nu \neq 0$), the zero-eigenvalue weighted upwind
numerical flux coincides with the standard global Lax--Friedrichs flux `laxFriedrichsFlux F L`. -/
theorem weightedUpwindNumFlux_half_cfl_eq_laxFriedrichs_waveSpeed {E : Type*} [AddCommGroup E]
    [Module ℝ E] {ν : ℝ} (hν : ν ≠ 0) (L : ℝ) (F : E → E) (uL uR : E) :
    weightedUpwindNumFlux (ν / 2) (L / ν)
        (fun u ↦ (1 / 2 : ℝ) • F u) (fun u ↦ (1 / 2 : ℝ) • F u) uL uR =
      NumericalAnalysis.FiniteVolume.laxFriedrichsFlux F L uL uR := by
  rw [weightedUpwindNumFlux_half_cfl_eq_laxFriedrichs, mul_div_cancel₀ L hν]

end FiniteVolumeEquivalence

end Papers.arxiv_2608_04283
