module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nail Baloul, Amaury Hayat, Thibault Liard,
   Pierre Lissy, "Traffic Flow Reconstruction from Limited Collected Data", arXiv:2602.11336 (v1),
   https://arxiv.org/abs/2602.11336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ConservationLaw
public import PaperLib.Analysis.PDE.FollowTheLeader.Basic
public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Microscopic Follow-the-Leader, Macroscopic LWR, and Parametrized Probe Models

Formalization of Sections 2 and 3 of `article.tex`
(N. Baloul, A. Hayat, T. Liard, P. Lissy, "Traffic Flow Reconstruction from Limited Collected Data",
`arXiv:2602.11336v1`).

## Main declarations

* Section 2.1 (Microscopic Follow-the-Leader model): `ftlWeights`, `IsMicroscopicFtLSolution`,
  `microscopicFtLTraj`, `isMicroscopicFtLSolution_iff_isFtLSolutionGlobal`,
  `microscopicFtLTraj_isMicroscopicFtLSolution`, and
  `eq_microscopicFtLTraj_of_isMicroscopicFtLSolution`.
* Section 2.2 (Macroscopic LWR conservation law): `lwrFlux`, `IsLWRSolution`,
  `IsClassicalLWRSolution`, `lwrSolution_uniqueness_ae`, and `isClassicalLWRSolution_const`.
* Section 3.1 (Parametrized probe ODE system and feasible parameter set): `probeWeights`,
  `IsProbeFtLSolutionOn`, `probeTraj`, `feasibleUpperBound`, `feasibleAlphaSet`,
  `feasibleAlphaSet_nonempty_iff`, `feasibleAlphaSet_nonempty_of_probe`,
  `mem_feasibleAlphaSet_of_probeTraj`, `feasibleAlphaSet_nonempty_witness`, and
  `zero_notMem_feasibleAlphaSet`.
* Section 3.2 (Velocity admissibility, global existence/uniqueness, and discrete maximum principle):
  `IsVelocityAdmissible`, `probeTraj_isProbeFtLSolutionOn`, `eq_probeTraj_of_isProbeFtLSolutionOn`,
  `maxInitialDiscreteDensity`, `lemma1_discrete_max_principle`, and
  `probeTraj_nondegenerate_witness`.
* Section 3.3 (Discrete and Eulerian traffic densities): `discreteDensity`, `eulerianDensity`,
  `discreteDensity_probeTraj_pos`, `discreteDensity_probeTraj_le`, `hasDerivAt_discreteDensity`,
  `hasDerivAt_discreteDensity_of_isProbeFtLSolutionOn`, `integral_eulerianDensity_eq_L`, and
  `integral_eulerianDensity_probeTraj_eq_L`.

## Source correspondence

* `\eqref{2b}` (`article.tex`, Section 2.1): `ftlWeights`, `IsMicroscopicFtLSolution`,
  `microscopicFtLTraj`, `isMicroscopicFtLSolution_iff_isFtLSolutionGlobal`.
* `\eqref{1}` (`article.tex`, Section 2.2): `lwrFlux`, `IsLWRSolution`, `IsClassicalLWRSolution`.
* `\eqref{3b}` (`article.tex`, Section 3.1): `probeWeights`, `IsProbeFtLSolutionOn`, `probeTraj`.
* `\eqref{alpha_constraints}`, `\eqref{alpha_set}` (`article.tex`, Section 3.1):
  `feasibleUpperBound`, `feasibleAlphaSet`, `feasibleAlphaSet_nonempty_of_probe`.
* Hypotheses `(v1)`–`(v3)` (`article.tex`, Section 3.2): `IsVelocityAdmissible`.
* Global well-posedness (`article.tex`, Section 3.2): `probeTraj_isProbeFtLSolutionOn`,
  `eq_probeTraj_of_isProbeFtLSolutionOn`.
* Lemma 1 (`\label{lemma1}`, `article.tex`, Section 3.2): `maxInitialDiscreteDensity`,
  `lemma1_discrete_max_principle`.
* `\eqref{4}` (`article.tex`, Section 3.3): `discreteDensity`, `hasDerivAt_discreteDensity`.
* `\eqref{9a}` (`article.tex`, Section 3.3): `eulerianDensity` (summing over the `n` probe cells
  `i = 0, ..., n - 1`, corresponding to the source's `N - 1` upper index typo in `\eqref{9a}`),
  `integral_eulerianDensity_eq_L`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_11336

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### Section 2.1: Microscopic Follow-the-Leader Model -/

section MicroscopicFtL

/-- Uniform cell weights `L / N` associated to total bumper-to-bumper length `L` and total
vehicle count `N`. -/
@[expose]
def ftlWeights (L : ℝ) (N : ℕ) : Fin N → ℝ :=
  fun _ ↦ L / (N : ℝ)

/-- Definitional formula for `ftlWeights`. -/
theorem ftlWeights_def (L : ℝ) (N : ℕ) :
    ftlWeights L N = fun _ ↦ L / (N : ℝ) := rfl

@[simp, grind =]
theorem ftlWeights_apply (L : ℝ) (N : ℕ) (i : Fin N) :
    ftlWeights L N i = L / (N : ℝ) := rfl

/-- Positivity of uniform cell weights when `0 < L`. -/
theorem ftlWeights_pos {L : ℝ} (hL : 0 < L) {N : ℕ} (i : Fin N) :
    0 < ftlWeights L N i :=
  div_pos hL (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt))

/-- A trajectory `x : ℝ → Fin (N + 1) → ℝ` is a global classical solution of the microscopic
Follow-the-Leader ODE system on `[0, ∞)` with velocity map `v`, free-flow speed `vMax`, total
bumper-to-bumper length `L`, and initial positions `x₀`. -/
@[expose]
def IsMicroscopicFtLSolution {N : ℕ} (v : ℝ → ℝ) (vMax L : ℝ)
    (x₀ : Fin (N + 1) → ℝ) (x : ℝ → Fin (N + 1) → ℝ) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧ x 0 = x₀ ∧ (∀ t ∈ Set.Ici 0, StrictMono (x t)) ∧
    ∀ t ∈ Set.Ioi 0,
      HasDerivAt (fun τ ↦ x τ ⟨N, Nat.lt_succ_self N⟩) vMax t ∧
      ∀ i : Fin N,
        HasDerivAt (fun τ ↦ x τ i.castSucc)
          (v (L / ((N : ℝ) * (x t i.succ - x t i.castSucc)))) t

/-- Definitional formula for `IsMicroscopicFtLSolution`. -/
theorem isMicroscopicFtLSolution_def {N : ℕ} (v : ℝ → ℝ) (vMax L : ℝ)
    (x₀ : Fin (N + 1) → ℝ) (x : ℝ → Fin (N + 1) → ℝ) :
    IsMicroscopicFtLSolution v vMax L x₀ x =
      (ContinuousOn x (Set.Ici 0) ∧ x 0 = x₀ ∧ (∀ t ∈ Set.Ici 0, StrictMono (x t)) ∧
        ∀ t ∈ Set.Ioi 0,
          HasDerivAt (fun τ ↦ x τ ⟨N, Nat.lt_succ_self N⟩) vMax t ∧
          ∀ i : Fin N,
            HasDerivAt (fun τ ↦ x τ i.castSucc)
              (v (L / ((N : ℝ) * (x t i.succ - x t i.castSucc)))) t) := rfl

@[simp, grind =]
theorem isMicroscopicFtLSolution_iff {N : ℕ} (v : ℝ → ℝ) (vMax L : ℝ)
    (x₀ : Fin (N + 1) → ℝ) (x : ℝ → Fin (N + 1) → ℝ) :
    IsMicroscopicFtLSolution v vMax L x₀ x ↔
      ContinuousOn x (Set.Ici 0) ∧ x 0 = x₀ ∧ (∀ t ∈ Set.Ici 0, StrictMono (x t)) ∧
        ∀ t ∈ Set.Ioi 0,
          HasDerivAt (fun τ ↦ x τ ⟨N, Nat.lt_succ_self N⟩) vMax t ∧
          ∀ i : Fin N,
            HasDerivAt (fun τ ↦ x τ i.castSucc)
              (v (L / ((N : ℝ) * (x t i.succ - x t i.castSucc)))) t := Iff.rfl

/-- Equivalence between `IsMicroscopicFtLSolution` and `FollowTheLeader.IsFtLSolutionGlobal` with
uniform cell weights `ftlWeights L N`. -/
theorem isMicroscopicFtLSolution_iff_isFtLSolutionGlobal {N : ℕ} (v : ℝ → ℝ) (vMax L : ℝ)
    (x₀ : Fin (N + 1) → ℝ) (x : ℝ → Fin (N + 1) → ℝ) :
    IsMicroscopicFtLSolution v vMax L x₀ x ↔
      FollowTheLeader.IsFtLSolutionGlobal v vMax (ftlWeights L N) x₀ x := by
  simp only [isMicroscopicFtLSolution_iff, FollowTheLeader.isFtLSolutionGlobal_iff,
    ftlWeights_apply, div_div]

/-- Canonical global trajectory of the microscopic Follow-the-Leader system with uniform weights
`L / N`. -/
@[expose]
def microscopicFtLTraj {N : ℕ} (v : ℝ → ℝ) (vMax L : ℝ)
    (x₀ : Fin (N + 1) → ℝ) (t : ℝ) : Fin (N + 1) → ℝ :=
  FollowTheLeader.ftlTraj v vMax (ftlWeights L N) x₀ t

/-- Definitional formula for `microscopicFtLTraj`. -/
theorem microscopicFtLTraj_def {N : ℕ} (v : ℝ → ℝ) (vMax L : ℝ)
    (x₀ : Fin (N + 1) → ℝ) (t : ℝ) :
    microscopicFtLTraj v vMax L x₀ t =
      FollowTheLeader.ftlTraj v vMax (ftlWeights L N) x₀ t := rfl

@[simp, grind =]
theorem microscopicFtLTraj_zero {N : ℕ} (v : ℝ → ℝ) (vMax L : ℝ) (x₀ : Fin (N + 1) → ℝ) :
    microscopicFtLTraj v vMax L x₀ 0 = x₀ :=
  FollowTheLeader.ftlTraj_zero v vMax (ftlWeights L N) x₀

/-- Leader position along `microscopicFtLTraj`. -/
theorem microscopicFtLTraj_leader_eq {N : ℕ} (v : ℝ → ℝ) (vMax L : ℝ)
    (x₀ : Fin (N + 1) → ℝ) (t : ℝ) :
    microscopicFtLTraj v vMax L x₀ t ⟨N, Nat.lt_succ_self N⟩ =
      x₀ ⟨N, Nat.lt_succ_self N⟩ + vMax * t :=
  FollowTheLeader.ftlTraj_leader_eq v vMax (ftlWeights L N) x₀ t

/-- Global existence: `microscopicFtLTraj` is a global microscopic Follow-the-Leader solution on
`[0, ∞)` whenever `v` is an admissible velocity profile, `0 < L`, and `x₀` is strictly ordered. -/
theorem microscopicFtLTraj_isMicroscopicFtLSolution {N : ℕ} {v : ℝ → ℝ} {vMax L : ℝ}
    {x₀ : Fin (N + 1) → ℝ} (hv : FollowTheLeader.IsFtLVelocity v vMax) (hL : 0 < L)
    (hx₀ : StrictMono x₀) :
    IsMicroscopicFtLSolution v vMax L x₀ (microscopicFtLTraj v vMax L x₀) :=
  (isMicroscopicFtLSolution_iff_isFtLSolutionGlobal v vMax L x₀ _).mpr
    (FollowTheLeader.isFtLSolutionGlobal_ftlTraj hv (ftlWeights_pos hL) hx₀)

/-- Global uniqueness: every global microscopic Follow-the-Leader solution coincides with
`microscopicFtLTraj` for all `t ≥ 0`. -/
theorem eq_microscopicFtLTraj_of_isMicroscopicFtLSolution {N : ℕ} {v : ℝ → ℝ} {vMax L : ℝ}
    {x₀ : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hv : FollowTheLeader.IsFtLVelocity v vMax) (hL : 0 < L) (hx₀ : StrictMono x₀)
    (hx : IsMicroscopicFtLSolution v vMax L x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    x t = microscopicFtLTraj v vMax L x₀ t :=
  FollowTheLeader.eq_ftlTraj_of_isFtLSolutionGlobal hv (ftlWeights_pos hL) hx₀
    ((isMicroscopicFtLSolution_iff_isFtLSolutionGlobal v vMax L x₀ x).mp hx) ht

end MicroscopicFtL

/-! ### Section 2.2: Macroscopic LWR Model -/

section MacroscopicLWR

/-- The Lighthill–Whitham–Richards (LWR) macroscopic traffic flux `f(ρ) = ρ * v(ρ)`. -/
@[expose]
def lwrFlux (v : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ρ * v ρ

/-- Definitional formula for `lwrFlux`. -/
theorem lwrFlux_def (v : ℝ → ℝ) (ρ : ℝ) :
    lwrFlux v ρ = ρ * v ρ := rfl

@[simp, grind =]
theorem lwrFlux_apply (v : ℝ → ℝ) (ρ : ℝ) :
    lwrFlux v ρ = ρ * v ρ := rfl

/-- Regularity transfer: if `v` is `C¹` on `ℝ`, then `lwrFlux v` is `C¹` on `ℝ`. -/
theorem contDiff_lwrFlux {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (lwrFlux v) := by
  change ContDiff ℝ 1 fun ρ ↦ ρ * v ρ
  exact contDiff_id.mul hv

/-- A function `ρ : ℝ → ℝ → ℝ` is a global Kružkov entropy solution of the LWR scalar
conservation law `∂ₜ ρ + ∂ₓ (ρ * v(ρ)) = 0` on `[0, ∞) × ℝ` with initial density `ρ₀`. -/
@[expose]
def IsLWRSolution (v : ℝ → ℝ) (ρ₀ : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  TauCeti.PDE.IsKruzkovEntropySolution1D (lwrFlux v) ρ₀ ρ

/-- Definitional formula for `IsLWRSolution`. -/
theorem isLWRSolution_def (v : ℝ → ℝ) (ρ₀ : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) :
    IsLWRSolution v ρ₀ ρ =
      TauCeti.PDE.IsKruzkovEntropySolution1D (lwrFlux v) ρ₀ ρ := rfl

/-- Characterization of `IsLWRSolution` as a 1D Kružkov entropy solution with LWR flux
`ρ ↦ ρ * v ρ`. -/
@[simp, grind =]
theorem isLWRSolution_iff (v : ℝ → ℝ) (ρ₀ : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) :
    IsLWRSolution v ρ₀ ρ ↔
      TauCeti.PDE.IsKruzkovEntropySolution1D (lwrFlux v) ρ₀ ρ := Iff.rfl

/-- Unfolded characterization of `IsLWRSolution` in terms of `L^∞` bounds, local integrability,
initial trace, `L¹_loc` time continuity, and Kružkov entropy inequalities. -/
theorem isLWRSolution_iff_expanded (v : ℝ → ℝ) (ρ₀ : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) :
    IsLWRSolution v ρ₀ ρ ↔
      MemLp (Function.uncurry ρ) ∞ (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) ∧
        (∀ t ≥ 0, LocallyIntegrable (ρ t) volume) ∧
        ρ 0 =ᵐ[volume] ρ₀ ∧
        (∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ 0,
          Tendsto (fun t ↦ eLpNorm (fun x ↦ ρ t x - ρ t₀ x) 1 (volume.restrict K))
            (𝓝[Set.Ici 0] t₀) (𝓝 0)) ∧
        TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) (lwrFlux v)
          (Function.uncurry ρ) :=
  TauCeti.PDE.isKruzkovEntropySolution1D_iff

/-- Uniqueness of LWR entropy solutions: for a `C¹` velocity profile `v` and an `L^∞` initial
density `ρ₀`, any two global LWR entropy solutions agree almost everywhere at every `t ≥ 0`. -/
theorem lwrSolution_uniqueness_ae {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) {ρ₀ : ℝ → ℝ}
    (hρ₀ : MemLp ρ₀ ∞ volume) {ρ₁ ρ₂ : ℝ → ℝ → ℝ}
    (h₁ : IsLWRSolution v ρ₀ ρ₁) (h₂ : IsLWRSolution v ρ₀ ρ₂) {t : ℝ} (ht : 0 ≤ t) :
    ρ₂ t =ᵐ[volume] ρ₁ t :=
  TauCeti.PDE.kruzkov1D_uniqueness_ae (contDiff_lwrFlux hv) hρ₀ h₁ h₂ ht

/-- A function `ρ : ℝ → ℝ → ℝ` is a classical solution of the LWR initial value problem on
`(0, ∞) × ℝ` with initial datum `ρ₀` if it satisfies the classical scalar conservation law
`∂ₜ ρ + ∂ₓ (ρ * v(ρ)) = 0` pointwise on `(0, ∞) × ℝ` and matches `ρ₀` at `t = 0`. -/
@[expose]
def IsClassicalLWRSolution (v : ℝ → ℝ) (ρ₀ : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  TauCeti.PDE.IsClassicalConservationSolution (lwrFlux v) (Set.Ioi 0) Set.univ
    (Function.uncurry ρ) ∧ (∀ x : ℝ, ρ 0 x = ρ₀ x)

/-- Definitional formula for `IsClassicalLWRSolution`. -/
theorem isClassicalLWRSolution_def (v : ℝ → ℝ) (ρ₀ : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) :
    IsClassicalLWRSolution v ρ₀ ρ =
      (TauCeti.PDE.IsClassicalConservationSolution (lwrFlux v) (Set.Ioi 0) Set.univ
        (Function.uncurry ρ) ∧ (∀ x : ℝ, ρ 0 x = ρ₀ x)) := rfl

/-- Pointwise unfolding of `IsClassicalLWRSolution`. -/
@[simp, grind =]
theorem isClassicalLWRSolution_iff (v : ℝ → ℝ) (ρ₀ : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) :
    IsClassicalLWRSolution v ρ₀ ρ ↔
      TauCeti.PDE.IsClassicalConservationSolution (lwrFlux v) (Set.Ioi 0) Set.univ
        (Function.uncurry ρ) ∧ (∀ x : ℝ, ρ 0 x = ρ₀ x) := Iff.rfl

/-- Active witness: every constant traffic density `c` is both a classical and a Kružkov entropy
LWR solution for any velocity function `v`. -/
theorem isClassicalLWRSolution_const (v : ℝ → ℝ) (c : ℝ) :
    IsClassicalLWRSolution v (fun _ ↦ c) (fun _ _ ↦ c) ∧
      IsLWRSolution v (fun _ ↦ c) (fun _ _ ↦ c) := by
  refine ⟨?_, TauCeti.PDE.isKruzkovEntropySolution1D_const (lwrFlux v) c⟩
  rw [isClassicalLWRSolution_iff, TauCeti.PDE.isClassicalConservationSolution_iff]
  refine ⟨fun t _ x _ ↦ ?_, fun _ ↦ rfl⟩
  dsimp only [Function.uncurry]
  have ht : HasDerivAt (fun _ : ℝ ↦ c) 0 t := hasDerivAt_const t c
  have hx : HasDerivAt (fun _ : ℝ ↦ lwrFlux v c) 0 x := hasDerivAt_const x (lwrFlux v c)
  exact ⟨ht.differentiableAt, hx.differentiableAt, by rw [ht.deriv, hx.deriv, add_zero]⟩

end MacroscopicLWR

/-! ### Section 3.1: Parametrized Probe ODE System and Feasible Parameter Set -/

section ParametrizedODE

/-- Probe cell weights `α_i * L / N` representing the road length share of unobserved vehicles
between consecutive probe vehicles `i` and `i + 1`. -/
@[expose]
def probeWeights {n : ℕ} (L : ℝ) (N : ℕ) (α : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ α i * L / (N : ℝ)

/-- Definitional formula for `probeWeights`. -/
theorem probeWeights_def {n : ℕ} (L : ℝ) (N : ℕ) (α : Fin n → ℝ) :
    probeWeights L N α = fun i ↦ α i * L / (N : ℝ) := rfl

@[simp, grind =]
theorem probeWeights_apply {n : ℕ} (L : ℝ) (N : ℕ) (α : Fin n → ℝ) (i : Fin n) :
    probeWeights L N α i = α i * L / (N : ℝ) := rfl

/-- Positivity of probe cell weights when `0 < L`, `0 < N`, and `∀ i, 0 < α i`. -/
theorem probeWeights_pos {n : ℕ} {L : ℝ} {N : ℕ} {α : Fin n → ℝ}
    (hL : 0 < L) (hN : 0 < N) (hα : ∀ i, 0 < α i) (i : Fin n) :
    0 < probeWeights L N α i :=
  div_pos (mul_pos (hα i) hL) (Nat.cast_pos.mpr hN)

/-- A trajectory `x : ℝ → Fin (n + 1) → ℝ` is a solution on `[0, T]` of the parametrized
probe-vehicle Follow-the-Leader ODE system with velocity `v`, leader speed `vMax`, total
length `L`, total fleet size `N`, allocation vector `α`, and initial positions `x₀`. -/
@[expose]
def IsProbeFtLSolutionOn {n : ℕ} (v : ℝ → ℝ) (vMax L T : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) (x : ℝ → Fin (n + 1) → ℝ) : Prop :=
  ContinuousOn x (Set.Icc 0 T) ∧ x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, StrictMono (x t)) ∧
    ∀ t ∈ Set.Ioc 0 T,
      HasDerivAt (fun τ ↦ x τ ⟨n, Nat.lt_succ_self n⟩) vMax t ∧
      ∀ i : Fin n,
        HasDerivAt (fun τ ↦ x τ i.castSucc)
          (v (α i * L / ((N : ℝ) * (x t i.succ - x t i.castSucc)))) t

/-- Definitional formula for `IsProbeFtLSolutionOn`. -/
theorem isProbeFtLSolutionOn_def {n : ℕ} (v : ℝ → ℝ) (vMax L T : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) (x : ℝ → Fin (n + 1) → ℝ) :
    IsProbeFtLSolutionOn v vMax L T N α x₀ x =
      (ContinuousOn x (Set.Icc 0 T) ∧ x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, StrictMono (x t)) ∧
        ∀ t ∈ Set.Ioc 0 T,
          HasDerivAt (fun τ ↦ x τ ⟨n, Nat.lt_succ_self n⟩) vMax t ∧
          ∀ i : Fin n,
            HasDerivAt (fun τ ↦ x τ i.castSucc)
              (v (α i * L / ((N : ℝ) * (x t i.succ - x t i.castSucc)))) t) := rfl

@[simp, grind =]
theorem isProbeFtLSolutionOn_iff {n : ℕ} (v : ℝ → ℝ) (vMax L T : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) (x : ℝ → Fin (n + 1) → ℝ) :
    IsProbeFtLSolutionOn v vMax L T N α x₀ x ↔
      ContinuousOn x (Set.Icc 0 T) ∧ x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, StrictMono (x t)) ∧
        ∀ t ∈ Set.Ioc 0 T,
          HasDerivAt (fun τ ↦ x τ ⟨n, Nat.lt_succ_self n⟩) vMax t ∧
          ∀ i : Fin n,
            HasDerivAt (fun τ ↦ x τ i.castSucc)
              (v (α i * L / ((N : ℝ) * (x t i.succ - x t i.castSucc)))) t := Iff.rfl

/-- Exact equivalence between `IsProbeFtLSolutionOn` and `FollowTheLeader.IsFtLSolutionOn` with
weights `probeWeights L N α`. -/
theorem isProbeFtLSolutionOn_iff_isFtLSolutionOn {n : ℕ} (v : ℝ → ℝ) (vMax L T : ℝ) (N : ℕ)
    (α : Fin n → ℝ) (x₀ : Fin (n + 1) → ℝ) (x : ℝ → Fin (n + 1) → ℝ) :
    IsProbeFtLSolutionOn v vMax L T N α x₀ x ↔
      FollowTheLeader.IsFtLSolutionOn v vMax (probeWeights L N α) x₀ T x := by
  simp only [isProbeFtLSolutionOn_iff, FollowTheLeader.isFtLSolutionOn_iff, probeWeights_apply,
    div_div]

/-- Canonical global trajectory of the parametrized probe-vehicle ODE system. -/
@[expose]
def probeTraj {n : ℕ} (v : ℝ → ℝ) (vMax L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) (t : ℝ) : Fin (n + 1) → ℝ :=
  FollowTheLeader.ftlTraj v vMax (probeWeights L N α) x₀ t

/-- Definitional formula for `probeTraj`. -/
theorem probeTraj_def {n : ℕ} (v : ℝ → ℝ) (vMax L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) (t : ℝ) :
    probeTraj v vMax L N α x₀ t =
      FollowTheLeader.ftlTraj v vMax (probeWeights L N α) x₀ t := rfl

@[simp, grind =]
theorem probeTraj_zero {n : ℕ} (v : ℝ → ℝ) (vMax L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) :
    probeTraj v vMax L N α x₀ 0 = x₀ :=
  FollowTheLeader.ftlTraj_zero v vMax (probeWeights L N α) x₀

/-- Continuity of `probeTraj` in time `t`. -/
theorem continuous_probeTraj {n : ℕ} (v : ℝ → ℝ) (vMax L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) :
    Continuous (probeTraj v vMax L N α x₀) :=
  FollowTheLeader.continuous_ftlTraj v vMax (probeWeights L N α) x₀

/-- Leader position along `probeTraj`. -/
theorem probeTraj_leader_eq {n : ℕ} (v : ℝ → ℝ) (vMax L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) (t : ℝ) :
    probeTraj v vMax L N α x₀ t ⟨n, Nat.lt_succ_self n⟩ =
      x₀ ⟨n, Nat.lt_succ_self n⟩ + vMax * t :=
  FollowTheLeader.ftlTraj_leader_eq v vMax (probeWeights L N α) x₀ t

/-- Upper capacity bound `min (N * (x₀ (i + 1) - x₀ i) / L) (N * (y₀ (i + 1) - y₀ i) / L)` on
the number of vehicles admissible in the `i`-th probe segment given initial and final probe
positions `x₀` and `y₀`. -/
@[expose]
def feasibleUpperBound {n : ℕ} (L : ℝ) (N : ℕ) (x₀ y₀ : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  min ((N : ℝ) * (x₀ i.succ - x₀ i.castSucc) / L)
    ((N : ℝ) * (y₀ i.succ - y₀ i.castSucc) / L)

/-- Definitional formula for `feasibleUpperBound`. -/
theorem feasibleUpperBound_def {n : ℕ} (L : ℝ) (N : ℕ) (x₀ y₀ : Fin (n + 1) → ℝ) (i : Fin n) :
    feasibleUpperBound L N x₀ y₀ i =
      min ((N : ℝ) * (x₀ i.succ - x₀ i.castSucc) / L)
        ((N : ℝ) * (y₀ i.succ - y₀ i.castSucc) / L) := rfl

@[simp, grind =]
theorem feasibleUpperBound_apply {n : ℕ} (L : ℝ) (N : ℕ) (x₀ y₀ : Fin (n + 1) → ℝ) (i : Fin n) :
    feasibleUpperBound L N x₀ y₀ i =
      min ((N : ℝ) * (x₀ i.succ - x₀ i.castSucc) / L)
        ((N : ℝ) * (y₀ i.succ - y₀ i.castSucc) / L) := rfl

/-- The admissible parameter set `𝒜_N` of probe-interval vehicle allocations `α : Fin n → ℝ`
satisfying `α i ∈ [1, z̄ i]` for every `i` and total fleet conservation `∑ j, α j = N`. -/
@[expose]
def feasibleAlphaSet {n : ℕ} (L : ℝ) (N : ℕ) (x₀ y₀ : Fin (n + 1) → ℝ) : Set (Fin n → ℝ) :=
  {α | (∀ i, α i ∈ Set.Icc 1 (feasibleUpperBound L N x₀ y₀ i)) ∧ ∑ j : Fin n, α j = (N : ℝ)}

/-- Definitional formula for `feasibleAlphaSet`. -/
theorem feasibleAlphaSet_def {n : ℕ} (L : ℝ) (N : ℕ) (x₀ y₀ : Fin (n + 1) → ℝ) :
    feasibleAlphaSet L N x₀ y₀ =
      {α | (∀ i, α i ∈ Set.Icc 1 (feasibleUpperBound L N x₀ y₀ i)) ∧
        ∑ j : Fin n, α j = (N : ℝ)} := rfl

@[simp, grind =]
theorem mem_feasibleAlphaSet_iff {n : ℕ} (L : ℝ) (N : ℕ) (x₀ y₀ : Fin (n + 1) → ℝ)
    (α : Fin n → ℝ) :
    α ∈ feasibleAlphaSet L N x₀ y₀ ↔
      (∀ i, α i ∈ Set.Icc 1 (feasibleUpperBound L N x₀ y₀ i)) ∧
        ∑ j : Fin n, α j = (N : ℝ) := Iff.rfl

/-- Every component of a parameter vector in `feasibleAlphaSet` is at least `1` and hence
strictly positive. -/
theorem pos_of_mem_feasibleAlphaSet {n : ℕ} {L : ℝ} {N : ℕ} {x₀ y₀ : Fin (n + 1) → ℝ}
    {α : Fin n → ℝ} (hα : α ∈ feasibleAlphaSet L N x₀ y₀) (i : Fin n) :
    0 < α i :=
  lt_of_lt_of_le zero_lt_one (hα.1 i).1

/-- Total cell weight conservation: for any `α ∈ feasibleAlphaSet L N x₀ y₀` with `0 < N`, the
probe weights sum to the total bumper-to-bumper length `L`. -/
theorem sum_probeWeights_eq_L {n : ℕ} {L : ℝ} {N : ℕ} {x₀ y₀ : Fin (n + 1) → ℝ}
    {α : Fin n → ℝ} (hN : 0 < N) (hα : α ∈ feasibleAlphaSet L N x₀ y₀) :
    ∑ i : Fin n, probeWeights L N α i = L := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  calc ∑ i : Fin n, probeWeights L N α i
      = ∑ i : Fin n, α i * (L / (N : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [probeWeights_apply, mul_div_assoc]
    _ = (∑ i : Fin n, α i) * (L / (N : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ = (N : ℝ) * (L / (N : ℝ)) := by rw [hα.2]
    _ = L := mul_div_cancel₀ L hN_ne

/-- Exact necessary and sufficient condition for nonemptiness of `feasibleAlphaSet L N x₀ y₀`:
every upper bound is at least `1` and `n ≤ N ≤ ∑ i, feasibleUpperBound L N x₀ y₀ i`. -/
theorem feasibleAlphaSet_nonempty_iff {n : ℕ} (L : ℝ) (N : ℕ) (x₀ y₀ : Fin (n + 1) → ℝ) :
    (feasibleAlphaSet L N x₀ y₀).Nonempty ↔
      (∀ i : Fin n, 1 ≤ feasibleUpperBound L N x₀ y₀ i) ∧
        (n : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ ∑ i : Fin n, feasibleUpperBound L N x₀ y₀ i := by
  constructor
  · rintro ⟨α, hbox, hsum⟩
    refine ⟨fun i ↦ (hbox i).1.trans (hbox i).2, ?_, ?_⟩
    · calc (n : ℝ) = ∑ _ : Fin n, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin n, α i := Finset.sum_le_sum fun i _ ↦ (hbox i).1
        _ = (N : ℝ) := hsum
    · calc (N : ℝ) = ∑ i : Fin n, α i := hsum.symm
        _ ≤ ∑ i : Fin n, feasibleUpperBound L N x₀ y₀ i :=
            Finset.sum_le_sum fun i _ ↦ (hbox i).2
  · rintro ⟨hz, hnN, hsum⟩
    set z : Fin n → ℝ := feasibleUpperBound L N x₀ y₀
    set S : ℝ := ∑ i : Fin n, z i
    have hn_le_S : (n : ℝ) ≤ S := by
      calc (n : ℝ) = ∑ _ : Fin n, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin n, z i := Finset.sum_le_sum fun i _ ↦ hz i
    rcases eq_or_lt_of_le hn_le_S with hEq | hLt
    · have hNeq : (N : ℝ) = (n : ℝ) := le_antisymm (hsum.trans_eq hEq.symm) hnN
      refine ⟨fun _ ↦ 1, fun i ↦ ⟨le_rfl, hz i⟩, ?_⟩
      simp [hNeq]
    · have hSpos : 0 < S - (n : ℝ) := sub_pos.mpr hLt
      set θ : ℝ := ((N : ℝ) - (n : ℝ)) / (S - (n : ℝ))
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hnN) hSpos.le
      have hθ1 : θ ≤ 1 := (div_le_one hSpos).mpr (sub_le_sub_right hsum (n : ℝ))
      refine ⟨fun i ↦ (1 - θ) + θ * z i, fun i ↦ ?_, ?_⟩
      · constructor
        · have h1 : (1 - θ) + θ * 1 ≤ (1 - θ) + θ * z i :=
            add_le_add_right (mul_le_mul_of_nonneg_left (hz i) hθ0) _
          linarith
        · have h2 : (1 - θ) + θ * z i ≤ (1 - θ) * z i + θ * z i :=
            add_le_add_left (le_mul_of_one_le_right (sub_nonneg.mpr hθ1) (hz i)) _
          linarith
      · calc ∑ i : Fin n, ((1 - θ) + θ * z i)
            = ∑ _ : Fin n, (1 - θ) + ∑ i : Fin n, θ * z i := Finset.sum_add_distrib
          _ = (n : ℝ) * (1 - θ) + θ * S := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          _ = (n : ℝ) + θ * (S - (n : ℝ)) := by ring
          _ = (n : ℝ) + ((N : ℝ) - (n : ℝ)) := by rw [div_mul_cancel₀ _ hSpos.ne']
          _ = (N : ℝ) := by ring

/-- Nonemptiness of `feasibleAlphaSet L N x₀ y₀` from valid capacity bounds `1 ≤ z̄ i`,
`n ≤ N`, and `N ≤ ∑ i, z̄ i`. -/
theorem feasibleAlphaSet_nonempty_of_probe {n : ℕ} {L : ℝ} {N : ℕ} {x₀ y₀ : Fin (n + 1) → ℝ}
    (hz : ∀ i : Fin n, 1 ≤ feasibleUpperBound L N x₀ y₀ i)
    (hnN : n ≤ N) (hsum : (N : ℝ) ≤ ∑ i : Fin n, feasibleUpperBound L N x₀ y₀ i) :
    (feasibleAlphaSet L N x₀ y₀).Nonempty :=
  (feasibleAlphaSet_nonempty_iff L N x₀ y₀).mpr ⟨hz, Nat.cast_le.mpr hnN, hsum⟩

/-- Concrete non-vacuity witness for `feasibleAlphaSet` with `n = 2`, `N = 4`, `L = 2`,
initial probe positions `![0, 1, 3]`, terminal positions `![1, 2, 4]`, and non-uniform
feasible allocation `![3 / 2, 5 / 2]`. -/
theorem feasibleAlphaSet_nonempty_witness :
    let x₀ : Fin 3 → ℝ := ![0, 1, 3]
    let y₀ : Fin 3 → ℝ := ![1, 2, 4]
    let α : Fin 2 → ℝ := ![3 / 2, 5 / 2]
    α ∈ feasibleAlphaSet (n := 2) 2 4 x₀ y₀ ∧
      (feasibleAlphaSet (n := 2) 2 4 x₀ y₀).Nonempty := by
  intro x₀ y₀ α
  have hmem : α ∈ feasibleAlphaSet (n := 2) 2 4 x₀ y₀ := by
    rw [mem_feasibleAlphaSet_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;>
        norm_num [feasibleUpperBound_apply, x₀, y₀, α, Fin.succ, Fin.castSucc]
    · norm_num [α, Fin.sum_univ_two]
  exact ⟨hmem, ⟨α, hmem⟩⟩

/-- Negative witness: when `0 < n`, the zero parameter vector never lies in `feasibleAlphaSet`. -/
theorem zero_notMem_feasibleAlphaSet {n : ℕ} (hn : 0 < n) (L : ℝ) (N : ℕ)
    (x₀ y₀ : Fin (n + 1) → ℝ) :
    (0 : Fin n → ℝ) ∉ feasibleAlphaSet L N x₀ y₀ := by
  intro h
  have h1 : (1 : ℝ) ≤ 0 := (h.1 ⟨0, hn⟩).1
  norm_num at h1

end ParametrizedODE

/-! ### Section 3.2: Velocity Admissibility, Well-Posedness, and Discrete Maximum Principle -/

section WellPosednessAndLemma1

/-- Velocity profile admissibility: `v ∈ C¹([0, ∞))`, `v` is antitone on `[0, ∞)`, and
`v(0) = vMax`. -/
@[expose]
def IsVelocityAdmissible (v : ℝ → ℝ) (vMax : ℝ) : Prop :=
  FollowTheLeader.IsFtLVelocity v vMax

/-- Definitional formula for `IsVelocityAdmissible`. -/
theorem isVelocityAdmissible_def (v : ℝ → ℝ) (vMax : ℝ) :
    IsVelocityAdmissible v vMax = FollowTheLeader.IsFtLVelocity v vMax := rfl

@[simp, grind =]
theorem isVelocityAdmissible_iff (v : ℝ → ℝ) (vMax : ℝ) :
    IsVelocityAdmissible v vMax ↔
      ContDiffOn ℝ 1 v (Set.Ici 0) ∧ AntitoneOn v (Set.Ici 0) ∧ v 0 = vMax :=
  FollowTheLeader.isFtLVelocity_iff v vMax

/-- Global existence on `[0, T]` for any `T : ℝ`: `probeTraj` solves the parametrized probe-vehicle
Follow-the-Leader ODE system on `[0, T]`. -/
theorem probeTraj_isProbeFtLSolutionOn {n : ℕ} {v : ℝ → ℝ} {vMax L : ℝ} (T : ℝ) {N : ℕ}
    {α : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsVelocityAdmissible v vMax) (hL : 0 < L) (hN : 0 < N)
    (hα : ∀ i, 0 < α i) (hx₀ : StrictMono x₀) :
    IsProbeFtLSolutionOn v vMax L T N α x₀ (probeTraj v vMax L N α x₀) :=
  (isProbeFtLSolutionOn_iff_isFtLSolutionOn v vMax L T N α x₀ _).mpr
    (FollowTheLeader.isFtLSolutionOn_ftlTraj hv (probeWeights_pos hL hN hα) hx₀ T)

/-- Global existence on `[0, T]` when `α ∈ feasibleAlphaSet L N x₀ y₀`. -/
theorem probeTraj_isProbeFtLSolutionOn_of_mem_feasibleAlphaSet {n : ℕ} {v : ℝ → ℝ}
    {vMax L : ℝ} (T : ℝ) {N : ℕ} {α : Fin n → ℝ} {x₀ y₀ : Fin (n + 1) → ℝ}
    (hv : IsVelocityAdmissible v vMax) (hL : 0 < L) (hN : 0 < N)
    (hα : α ∈ feasibleAlphaSet L N x₀ y₀) (hx₀ : StrictMono x₀) :
    IsProbeFtLSolutionOn v vMax L T N α x₀ (probeTraj v vMax L N α x₀) :=
  probeTraj_isProbeFtLSolutionOn T hv hL hN (pos_of_mem_feasibleAlphaSet hα) hx₀

/-- Uniqueness on `[0, T]`: every solution `x` of the parametrized probe-vehicle ODE system on
`[0, T]` coincides with `probeTraj` on `[0, T]`. -/
theorem eq_probeTraj_of_isProbeFtLSolutionOn {n : ℕ} {v : ℝ → ℝ} {vMax L T : ℝ} {N : ℕ}
    {α : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ} {x : ℝ → Fin (n + 1) → ℝ}
    (hv : IsVelocityAdmissible v vMax) (hL : 0 < L) (hN : 0 < N)
    (hα : ∀ i, 0 < α i) (hx₀ : StrictMono x₀)
    (hx : IsProbeFtLSolutionOn v vMax L T N α x₀ x) :
    ∀ t ∈ Set.Icc 0 T, x t = probeTraj v vMax L N α x₀ t :=
  FollowTheLeader.eq_ftlTraj_of_isFtLSolutionOn hv (probeWeights_pos hL hN hα) hx₀
    ((isProbeFtLSolutionOn_iff_isFtLSolutionOn v vMax L T N α x₀ x).mp hx)

/-- Strict monotonicity of probe vehicle positions along `probeTraj` for all `t ≥ 0`. -/
theorem strictMono_probeTraj {n : ℕ} {v : ℝ → ℝ} {vMax L : ℝ} {N : ℕ}
    {α : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsVelocityAdmissible v vMax) (hL : 0 < L) (hN : 0 < N)
    (hα : ∀ i, 0 < α i) (hx₀ : StrictMono x₀) {t : ℝ} (ht : 0 ≤ t) :
    StrictMono (probeTraj v vMax L N α x₀ t) :=
  FollowTheLeader.strictMono_ftlTraj hv (probeWeights_pos hL hN hα) hx₀ ht

/-- Maximum initial discrete density `M := max_{i} α_i * L / (N * (x₀ (i + 1) - x₀ i))`
across the `n` probe intervals (`0 < n`). -/
@[expose]
def maxInitialDiscreteDensity {n : ℕ} (hn : 0 < n) (L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) : ℝ :=
  FollowTheLeader.ftlMaxInitialDensity hn (probeWeights L N α) x₀

/-- Definitional formula for `maxInitialDiscreteDensity`. -/
theorem maxInitialDiscreteDensity_def {n : ℕ} (hn : 0 < n) (L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) :
    maxInitialDiscreteDensity hn L N α x₀ =
      FollowTheLeader.ftlMaxInitialDensity hn (probeWeights L N α) x₀ := rfl

/-- Explicit supremum formula for `maxInitialDiscreteDensity`. -/
theorem maxInitialDiscreteDensity_eq_sup' {n : ℕ} (hn : 0 < n) (L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) :
    maxInitialDiscreteDensity hn L N α x₀ =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        fun i ↦ α i * L / ((N : ℝ) * (x₀ i.succ - x₀ i.castSucc)) := by
  rw [maxInitialDiscreteDensity_def, FollowTheLeader.ftlMaxInitialDensity_def]
  congr 1
  ext i
  rw [probeWeights_apply, div_div]

/-- Positivity of `maxInitialDiscreteDensity` under positive weights and strictly ordered
initial probe positions. -/
theorem maxInitialDiscreteDensity_pos {n : ℕ} (hn : 0 < n) {L : ℝ} {N : ℕ}
    {α : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hL : 0 < L) (hN : 0 < N) (hα : ∀ i, 0 < α i) (hx₀ : StrictMono x₀) :
    0 < maxInitialDiscreteDensity hn L N α x₀ :=
  FollowTheLeader.ftlMaxInitialDensity_pos hn (probeWeights_pos hL hN hα) hx₀

/-- Discrete maximum principle for any solution `x` of the parametrized probe-vehicle ODE system
on `[0, T]`: every inter-probe spacing remains bounded below by `α_i * L / (N * M)` and above
by `(x₀ n - x₀ 0) + (vMax - v M) * t`, where `M` is the maximum initial discrete density. -/
theorem lemma1_discrete_max_principle {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ} {vMax L T : ℝ}
    {N : ℕ} {α : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ} {x : ℝ → Fin (n + 1) → ℝ}
    (hv : IsVelocityAdmissible v vMax) (hL : 0 < L) (hN : 0 < N) (hα : ∀ i, 0 < α i)
    (hx₀ : StrictMono x₀) (hx : IsProbeFtLSolutionOn v vMax L T N α x₀ x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : Fin n) :
    let M := maxInitialDiscreteDensity hn L N α x₀
    (α i * L) / ((N : ℝ) * M) ≤ x t i.succ - x t i.castSucc ∧
      x t i.succ - x t i.castSucc ≤ x₀ ⟨n, Nat.lt_succ_self n⟩ - x₀ 0 + (vMax - v M) * t := by
  intro M
  have hxeq := eq_probeTraj_of_isProbeFtLSolutionOn hv hL hN hα hx₀ hx t ht
  have hdmp := FollowTheLeader.ftlTraj_discrete_max_principle hn hv (probeWeights_pos hL hN hα)
    hx₀ ht.1 i
  dsimp only at hdmp
  rw [probeWeights_apply, div_div] at hdmp
  rw [hxeq]
  exact hdmp

/-- Discrete maximum principle specialized to parameters `α ∈ feasibleAlphaSet L N x₀ y₀`. -/
theorem lemma1_discrete_max_principle_of_mem_feasibleAlphaSet {n : ℕ} (hn : 0 < n)
    {v : ℝ → ℝ} {vMax L T : ℝ} {N : ℕ} {α : Fin n → ℝ} {x₀ y₀ : Fin (n + 1) → ℝ}
    {x : ℝ → Fin (n + 1) → ℝ}
    (hv : IsVelocityAdmissible v vMax) (hL : 0 < L) (hN : 0 < N)
    (hα : α ∈ feasibleAlphaSet L N x₀ y₀) (hx₀ : StrictMono x₀)
    (hx : IsProbeFtLSolutionOn v vMax L T N α x₀ x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : Fin n) :
    let M := maxInitialDiscreteDensity hn L N α x₀
    (α i * L) / ((N : ℝ) * M) ≤ x t i.succ - x t i.castSucc ∧
      x t i.succ - x t i.castSucc ≤ x₀ ⟨n, Nat.lt_succ_self n⟩ - x₀ 0 + (vMax - v M) * t :=
  lemma1_discrete_max_principle hn hv hL hN (pos_of_mem_feasibleAlphaSet hα) hx₀ hx ht i

/-- Any parameter vector `α` satisfying `1 ≤ α i`, `∑ i, α i = N`, and initial maximum density
`M ≤ 1` lies in `feasibleAlphaSet L N x₀ (probeTraj v vMax L N α x₀ T)` for all `T ≥ 0`. -/
theorem mem_feasibleAlphaSet_of_probeTraj {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ} {vMax L T : ℝ}
    {N : ℕ} {α : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsVelocityAdmissible v vMax) (hL : 0 < L) (hN : 0 < N) (hx₀ : StrictMono x₀)
    (hT : 0 ≤ T) (hα_ge : ∀ i, 1 ≤ α i) (hα_sum : ∑ i : Fin n, α i = (N : ℝ))
    (hM_le : maxInitialDiscreteDensity hn L N α x₀ ≤ 1) :
    α ∈ feasibleAlphaSet L N x₀ (probeTraj v vMax L N α x₀ T) := by
  have hα_pos : ∀ i, 0 < α i := fun i ↦ lt_of_lt_of_le zero_lt_one (hα_ge i)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hM_pos : 0 < maxInitialDiscreteDensity hn L N α x₀ :=
    maxInitialDiscreteDensity_pos hn hL hN hα_pos hx₀
  have hsol := probeTraj_isProbeFtLSolutionOn T hv hL hN hα_pos hx₀
  refine ⟨fun i ↦ ⟨hα_ge i, le_min ?_ ?_⟩, hα_sum⟩
  · have hgap₀ : 0 < x₀ i.succ - x₀ i.castSucc := sub_pos.mpr (hx₀ i.castSucc_lt_succ)
    have hle : probeWeights L N α i / (x₀ i.succ - x₀ i.castSucc) ≤ 1 :=
      (FollowTheLeader.div_le_ftlMaxInitialDensity hn (probeWeights L N α) x₀ i).trans hM_le
    rw [probeWeights_apply, div_div, div_le_one (mul_pos hNpos hgap₀)] at hle
    exact (le_div_iff₀ hL).mpr hle
  · have hdmp := (lemma1_discrete_max_principle hn hv hL hN hα_pos hx₀ hsol
      ⟨hT, le_rfl⟩ i).1
    have hlow : (α i * L) / (N : ℝ) ≤
        probeTraj v vMax L N α x₀ T i.succ - probeTraj v vMax L N α x₀ T i.castSucc := by
      have hdiv : (α i * L) / (N : ℝ) ≤
          (α i * L) / ((N : ℝ) * maxInitialDiscreteDensity hn L N α x₀) := by
        refine div_le_div_of_nonneg_left (mul_nonneg (hα_pos i).le hL.le)
          (mul_pos hNpos hM_pos) ?_
        simpa using mul_le_mul_of_nonneg_left hM_le hNpos.le
      exact hdiv.trans hdmp
    rw [div_le_iff₀ hNpos] at hlow
    exact (le_div_iff₀ hL).mpr (by linarith)

end WellPosednessAndLemma1

/-! ### Section 3.3: Discrete and Eulerian Densities -/

section DiscreteAndEulerianDensities

/-- Discrete traffic density `ρ_i^N = α_i * L / (N * (x_{i + 1} - x_i))` on probe segment `i`. -/
@[expose]
def discreteDensity {n : ℕ} (L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  FollowTheLeader.ftlDiscreteDensity (probeWeights L N α) x i

/-- Definitional formula relating `discreteDensity` to `FollowTheLeader.ftlDiscreteDensity`. -/
theorem discreteDensity_def {n : ℕ} (L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x : Fin (n + 1) → ℝ) (i : Fin n) :
    discreteDensity L N α x i =
      FollowTheLeader.ftlDiscreteDensity (probeWeights L N α) x i := rfl

@[simp, grind =]
theorem discreteDensity_apply {n : ℕ} (L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x : Fin (n + 1) → ℝ) (i : Fin n) :
    discreteDensity L N α x i = α i * L / ((N : ℝ) * (x i.succ - x i.castSucc)) := by
  rw [discreteDensity_def, FollowTheLeader.ftlDiscreteDensity_apply, probeWeights_apply, div_div]

/-- Positivity of `discreteDensity` on strictly ordered probe positions. -/
theorem discreteDensity_pos {n : ℕ} {L : ℝ} {N : ℕ} {α : Fin n → ℝ}
    {x : Fin (n + 1) → ℝ} {i : Fin n}
    (hL : 0 < L) (hN : 0 < N) (hα : 0 < α i) (hgap : x i.castSucc < x i.succ) :
    0 < discreteDensity L N α x i :=
  FollowTheLeader.ftlDiscreteDensity_pos
    (div_pos (mul_pos hα hL) (Nat.cast_pos.mpr hN)) hgap

/-- Positivity of `discreteDensity` along `probeTraj` for all `t ≥ 0`. -/
theorem discreteDensity_probeTraj_pos {n : ℕ} {v : ℝ → ℝ} {vMax L : ℝ} {N : ℕ}
    {α : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsVelocityAdmissible v vMax) (hL : 0 < L) (hN : 0 < N)
    (hα : ∀ j, 0 < α j) (hx₀ : StrictMono x₀) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    0 < discreteDensity L N α (probeTraj v vMax L N α x₀ t) i :=
  FollowTheLeader.ftlDiscreteDensity_ftlTraj_pos hv (probeWeights_pos hL hN hα) hx₀ ht i

/-- Uniform upper bound of `discreteDensity` along `probeTraj` by `maxInitialDiscreteDensity`. -/
theorem discreteDensity_probeTraj_le {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ} {vMax L : ℝ}
    {N : ℕ} {α : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsVelocityAdmissible v vMax) (hL : 0 < L) (hN : 0 < N)
    (hα : ∀ j, 0 < α j) (hx₀ : StrictMono x₀) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    discreteDensity L N α (probeTraj v vMax L N α x₀ t) i ≤
      maxInitialDiscreteDensity hn L N α x₀ :=
  FollowTheLeader.ftlDiscreteDensity_le_ftlMaxInitialDensity hn hv (probeWeights_pos hL hN hα)
    hx₀ ht i

/-- Positivity and `maxInitialDiscreteDensity` upper bound for `discreteDensity` along any
solution `x` of the parametrized probe ODE system on `[0, T]`. -/
theorem discreteDensity_bounds_of_isProbeFtLSolutionOn {n : ℕ} (hn : 0 < n)
    {v : ℝ → ℝ} {vMax L T : ℝ} {N : ℕ} {α : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    {x : ℝ → Fin (n + 1) → ℝ}
    (hv : IsVelocityAdmissible v vMax) (hL : 0 < L) (hN : 0 < N)
    (hα : ∀ j, 0 < α j) (hx₀ : StrictMono x₀)
    (hx : IsProbeFtLSolutionOn v vMax L T N α x₀ x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : Fin n) :
    0 < discreteDensity L N α (x t) i ∧
      discreteDensity L N α (x t) i ≤ maxInitialDiscreteDensity hn L N α x₀ := by
  have hxeq := eq_probeTraj_of_isProbeFtLSolutionOn hv hL hN hα hx₀ hx t ht
  rw [hxeq]
  exact ⟨discreteDensity_probeTraj_pos hv hL hN hα hx₀ ht.1 i,
    discreteDensity_probeTraj_le hn hv hL hN hα hx₀ ht.1 i⟩

/-- Time derivative of the discrete density along `probeTraj` for all `t ≥ 0`. -/
theorem hasDerivAt_discreteDensity {n : ℕ} {v : ℝ → ℝ} {vMax L : ℝ} {N : ℕ}
    {α : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsVelocityAdmissible v vMax) (hL : 0 < L) (hN : 0 < N)
    (hα : ∀ j, 0 < α j) (hx₀ : StrictMono x₀) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    let x := probeTraj v vMax L N α x₀
    let vNext := if h : i.val + 1 < n then
      v (discreteDensity L N α (x t) ⟨i.val + 1, h⟩) else vMax
    HasDerivAt (fun τ ↦ discreteDensity L N α (x τ) i)
      (-(N : ℝ) / (α i * L) * (discreteDensity L N α (x t) i) ^ 2 *
        (vNext - v (discreteDensity L N α (x t) i))) t := by
  intro x vNext
  have hd := FollowTheLeader.hasDerivAt_ftlDiscreteDensity hv (probeWeights_pos hL hN hα) hx₀ ht i
  dsimp only at hd
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hαL_ne : α i * L ≠ 0 := (mul_pos (hα i) hL).ne'
  have hcoef : -(discreteDensity L N α (x t) i) ^ 2 / probeWeights L N α i =
      -(N : ℝ) / (α i * L) * (discreteDensity L N α (x t) i) ^ 2 := by
    rw [probeWeights_apply]
    field_simp [hN_ne, hαL_ne]
  refine hd.congr_deriv ?_
  dsimp only [vNext]
  change -(discreteDensity L N α (x t) i) ^ 2 / probeWeights L N α i *
      ((if h : i.val + 1 < n then v (discreteDensity L N α (x t) ⟨i.val + 1, h⟩) else vMax) -
        v (discreteDensity L N α (x t) i)) =
    -(N : ℝ) / (α i * L) * (discreteDensity L N α (x t) i) ^ 2 *
      ((if h : i.val + 1 < n then v (discreteDensity L N α (x t) ⟨i.val + 1, h⟩) else vMax) -
        v (discreteDensity L N α (x t) i))
  rw [hcoef]

/-- Time derivative of the discrete density along any solution `x` of the parametrized probe
ODE system on `(0, T]`. -/
theorem hasDerivAt_discreteDensity_of_isProbeFtLSolutionOn {n : ℕ} {v : ℝ → ℝ} {vMax L T : ℝ}
    {N : ℕ} {α : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ} {x : ℝ → Fin (n + 1) → ℝ}
    (hx : IsProbeFtLSolutionOn v vMax L T N α x₀ x)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) (i : Fin n) :
    let vNext := if h : i.val + 1 < n then
      v (discreteDensity L N α (x t) ⟨i.val + 1, h⟩) else vMax
    HasDerivAt (fun τ ↦ discreteDensity L N α (x τ) i)
      (-(N : ℝ) / (α i * L) * (discreteDensity L N α (x t) i) ^ 2 *
        (vNext - v (discreteDensity L N α (x t) i))) t := by
  intro vNext
  have hstrict : StrictMono (x t) := hx.2.2.1 t ⟨ht.1.le, ht.2⟩
  have hgap_pos : 0 < x t i.succ - x t i.castSucc := sub_pos.mpr (hstrict i.castSucc_lt_succ)
  have hder := hx.2.2.2 t ht
  have hdi : HasDerivAt (fun τ ↦ x τ i.castSucc) (v (discreteDensity L N α (x t) i)) t := by
    simpa only [discreteDensity_apply] using hder.2 i
  have hdsucc : HasDerivAt (fun τ ↦ x τ i.succ) vNext t := by
    by_cases hlt : i.val + 1 < n
    · let j : Fin n := ⟨i.val + 1, hlt⟩
      have hisucc : i.succ = j.castSucc := Fin.ext (by simp [j])
      have hvnext : vNext = v (discreteDensity L N α (x t) j) := dite_eq_left hlt
      rw [hvnext, hisucc]
      simpa only [discreteDensity_apply] using hder.2 j
    · have hisucc : i.succ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by
        have hi := i.isLt
        dsimp only [Fin.val_succ]
        omega)
      have hvnext : vNext = vMax := dite_eq_right hlt
      rw [hvnext, hisucc]
      exact hder.1
  have hd_gap : HasDerivAt (fun τ ↦ x τ i.succ - x τ i.castSucc)
      (vNext - v (discreteDensity L N α (x t) i)) t := hdsucc.sub hdi
  have hd_inv : HasDerivAt (fun τ ↦ (x τ i.succ - x τ i.castSucc)⁻¹)
      (-(vNext - v (discreteDensity L N α (x t) i)) / (x t i.succ - x t i.castSucc) ^ 2) t :=
    hd_gap.inv hgap_pos.ne'
  have hd_mul := hd_inv.const_mul (α i * L / (N : ℝ))
  refine (hd_mul.congr_of_eventuallyEq (.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · rw [discreteDensity_apply, ← div_div, div_eq_mul_inv]
  · simp only [discreteDensity_apply]
    by_cases hN : (N : ℝ) = 0
    · simp [hN]
    · by_cases hαL : α i * L = 0
      · simp [hαL]
      · field_simp [hN, hαL, hgap_pos.ne']

/-- Piecewise-constant Eulerian discrete density `ρ^N(t, z)` supported on the probe vehicle
intervals `[x_i(t), x_{i + 1}(t))` (`i = 0, ..., n - 1`). -/
@[expose]
def eulerianDensity {n : ℕ} (L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x : Fin (n + 1) → ℝ) (z : ℝ) : ℝ :=
  FollowTheLeader.ftlEulerianDensity (probeWeights L N α) x z

/-- Definitional formula relating `eulerianDensity` to `FollowTheLeader.ftlEulerianDensity`. -/
theorem eulerianDensity_def {n : ℕ} (L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x : Fin (n + 1) → ℝ) (z : ℝ) :
    eulerianDensity L N α x z =
      FollowTheLeader.ftlEulerianDensity (probeWeights L N α) x z := rfl

@[simp, grind =]
theorem eulerianDensity_apply {n : ℕ} (L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x : Fin (n + 1) → ℝ) (z : ℝ) :
    eulerianDensity L N α x z =
      ∑ i : Fin n,
        if z ∈ Set.Ico (x i.castSucc) (x i.succ) then discreteDensity L N α x i else 0 := by
  rw [eulerianDensity_def, FollowTheLeader.ftlEulerianDensity_apply]
  rfl

/-- Nonnegativity of `eulerianDensity` for nonnegative parameters `α` and monotone `x`. -/
theorem eulerianDensity_nonneg {n : ℕ} {L : ℝ} {N : ℕ} {α : Fin n → ℝ}
    {x : Fin (n + 1) → ℝ} (hL : 0 ≤ L) (hα : ∀ i, 0 ≤ α i) (hx : Monotone x) (z : ℝ) :
    0 ≤ eulerianDensity L N α x z :=
  FollowTheLeader.ftlEulerianDensity_nonneg
    (fun i ↦ div_nonneg (mul_nonneg (hα i) hL) (Nat.cast_nonneg N)) hx z

/-- Strict positivity of `eulerianDensity` inside the spanned road interval `[x 0, x n)`. -/
theorem eulerianDensity_pos_of_mem_Ico {n : ℕ} {L : ℝ} {N : ℕ} {α : Fin n → ℝ}
    {x : Fin (n + 1) → ℝ} (hL : 0 < L) (hN : 0 < N) (hα : ∀ i, 0 < α i)
    (hx : StrictMono x) {z : ℝ} (hz : z ∈ Set.Ico (x 0) (x ⟨n, Nat.lt_succ_self n⟩)) :
    0 < eulerianDensity L N α x z :=
  FollowTheLeader.ftlEulerianDensity_pos_of_mem_Ico (probeWeights_pos hL hN hα) hx hz

/-- Uniform `maxInitialDiscreteDensity` bound on `eulerianDensity` along `probeTraj`. -/
theorem eulerianDensity_probeTraj_le {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ} {vMax L : ℝ}
    {N : ℕ} {α : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsVelocityAdmissible v vMax) (hL : 0 < L) (hN : 0 < N)
    (hα : ∀ j, 0 < α j) (hx₀ : StrictMono x₀) {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    eulerianDensity L N α (probeTraj v vMax L N α x₀ t) z ≤
      maxInitialDiscreteDensity hn L N α x₀ :=
  FollowTheLeader.ftlEulerianDensity_ftlTraj_le hn hv (probeWeights_pos hL hN hα) hx₀ ht z

/-- Uniform `maxInitialDiscreteDensity` bound on `eulerianDensity` along any solution `x` of the
parametrized probe ODE system on `[0, T]`. -/
theorem eulerianDensity_le_of_isProbeFtLSolutionOn {n : ℕ} (hn : 0 < n)
    {v : ℝ → ℝ} {vMax L T : ℝ} {N : ℕ} {α : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    {x : ℝ → Fin (n + 1) → ℝ}
    (hv : IsVelocityAdmissible v vMax) (hL : 0 < L) (hN : 0 < N)
    (hα : ∀ j, 0 < α j) (hx₀ : StrictMono x₀)
    (hx : IsProbeFtLSolutionOn v vMax L T N α x₀ x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (z : ℝ) :
    eulerianDensity L N α (x t) z ≤ maxInitialDiscreteDensity hn L N α x₀ := by
  rw [eq_probeTraj_of_isProbeFtLSolutionOn hv hL hN hα hx₀ hx t ht]
  exact eulerianDensity_probeTraj_le hn hv hL hN hα hx₀ ht.1 z

/-- Compact support of `eulerianDensity`. -/
theorem hasCompactSupport_eulerianDensity {n : ℕ} (L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x : Fin (n + 1) → ℝ) :
    HasCompactSupport (eulerianDensity L N α x) :=
  FollowTheLeader.hasCompactSupport_ftlEulerianDensity (probeWeights L N α) x

/-- Lebesgue integrability of `eulerianDensity`. -/
theorem integrable_eulerianDensity {n : ℕ} (L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x : Fin (n + 1) → ℝ) :
    Integrable (eulerianDensity L N α x) volume :=
  FollowTheLeader.integrable_ftlEulerianDensity (probeWeights L N α) x

/-- Total mass conservation for strictly ordered positions `x` when `α ∈ feasibleAlphaSet` and
`0 < N`. -/
theorem integral_eulerianDensity_eq_L_of_strictMono {n : ℕ} {L : ℝ} {N : ℕ}
    {α : Fin n → ℝ} {x₀ y₀ x : Fin (n + 1) → ℝ}
    (hN : 0 < N) (hα : α ∈ feasibleAlphaSet L N x₀ y₀) (hx : StrictMono x) :
    ∫ z, eulerianDensity L N α x z = L := by
  simp_rw [eulerianDensity_def]
  rw [FollowTheLeader.integral_ftlEulerianDensity_eq_sum hx]
  exact sum_probeWeights_eq_L hN hα

/-- Total mass conservation along any solution `x` of the parametrized probe ODE system on
`[0, T]` when `α ∈ feasibleAlphaSet L N x₀ y₀` and `0 < N`. -/
theorem integral_eulerianDensity_eq_L {n : ℕ} {v : ℝ → ℝ} {vMax L T : ℝ} {N : ℕ}
    {α : Fin n → ℝ} {x₀ y₀ : Fin (n + 1) → ℝ} {x : ℝ → Fin (n + 1) → ℝ}
    (hN : 0 < N) (hα : α ∈ feasibleAlphaSet L N x₀ y₀)
    (hx : IsProbeFtLSolutionOn v vMax L T N α x₀ x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫ z, eulerianDensity L N α (x t) z = L :=
  integral_eulerianDensity_eq_L_of_strictMono hN hα (hx.2.2.1 t ht)

/-- Total mass conservation along `probeTraj` for all `t ≥ 0` when `α ∈ feasibleAlphaSet` and
`0 < N`. -/
theorem integral_eulerianDensity_probeTraj_eq_L {n : ℕ} {v : ℝ → ℝ} {vMax L : ℝ} {N : ℕ}
    {α : Fin n → ℝ} {x₀ y₀ : Fin (n + 1) → ℝ}
    (hv : IsVelocityAdmissible v vMax) (hL : 0 < L) (hN : 0 < N)
    (hα : α ∈ feasibleAlphaSet L N x₀ y₀) (hx₀ : StrictMono x₀) {t : ℝ} (ht : 0 ≤ t) :
    ∫ z, eulerianDensity L N α (probeTraj v vMax L N α x₀ t) z = L :=
  integral_eulerianDensity_eq_L_of_strictMono hN hα
    (strictMono_probeTraj hv hL hN (pos_of_mem_feasibleAlphaSet hα) hx₀ ht)

end DiscreteAndEulerianDensities

/-! ### Active Intended-Domain Witness -/

section Witness

/-- Concrete active non-degenerate witness (`n = 2`, `N = 4`, `L = 2`, `x₀ = ![0, 1, 3]`,
`α = ![3 / 2, 5 / 2]`, `v r = 1 - r`, `vMax = 1`, `T = 1`): verifies admissibility,
membership in `feasibleAlphaSet` at terminal time `T = 1`, exact maximum initial density
`3 / 4`, discrete maximum principle bounds on `[0, 1]`, and exact mass conservation
`∫ z, ρ^N(t, z) dz = 2`. -/
theorem probeTraj_nondegenerate_witness {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    let v : ℝ → ℝ := fun r ↦ 1 - r
    let x₀ : Fin 3 → ℝ := ![0, 1, 3]
    let α : Fin 2 → ℝ := ![3 / 2, 5 / 2]
    let x := probeTraj v 1 2 4 α x₀
    IsVelocityAdmissible v 1 ∧
      maxInitialDiscreteDensity (n := 2) (by decide) 2 4 α x₀ = 3 / 4 ∧
      α ∈ feasibleAlphaSet (n := 2) 2 4 x₀ (x 1) ∧
      (α i * 2) / (4 * (3 / 4 : ℝ)) ≤ x t i.succ - x t i.castSucc ∧
      x t i.succ - x t i.castSucc ≤ 3 + (1 - v (3 / 4)) * t ∧
      ∫ z, eulerianDensity 2 4 α (x t) z = 2 := by
  intro v x₀ α x
  have hv : IsVelocityAdmissible v 1 := FollowTheLeader.isFtLVelocity_one_sub
  have hx₀ : StrictMono x₀ := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    fin_cases j <;> norm_num [x₀]
  have hα_ge : ∀ j : Fin 2, 1 ≤ α j := fun j ↦ by fin_cases j <;> norm_num [α]
  have hα_pos : ∀ j : Fin 2, 0 < α j := fun j ↦ lt_of_lt_of_le zero_lt_one (hα_ge j)
  have hα_sum : ∑ j : Fin 2, α j = (4 : ℝ) := by norm_num [α, Fin.sum_univ_two]
  have hM : maxInitialDiscreteDensity (n := 2) (by decide) 2 4 α x₀ = 3 / 4 := by
    rw [maxInitialDiscreteDensity_eq_sup']
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      fin_cases j <;> norm_num [α, x₀, Fin.succ, Fin.castSucc]
    · have hle := Finset.le_sup'
        (fun j : Fin 2 ↦ α j * 2 / ((4 : ℝ) * (x₀ j.succ - x₀ j.castSucc)))
        (Finset.mem_univ (0 : Fin 2))
      simpa [α, x₀] using hle
  have hM_le : maxInitialDiscreteDensity (n := 2) (by decide) 2 4 α x₀ ≤ 1 := by
    rw [hM]; norm_num
  have hfeas : α ∈ feasibleAlphaSet (n := 2) 2 4 x₀ (x 1) :=
    mem_feasibleAlphaSet_of_probeTraj (n := 2) (by decide) hv (by norm_num) (by decide)
      hx₀ zero_le_one hα_ge hα_sum hM_le
  have hsol := probeTraj_isProbeFtLSolutionOn (n := 2) (vMax := 1) (L := 2) (N := 4)
    1 hv (by norm_num) (by decide) hα_pos hx₀
  have hdmp := lemma1_discrete_max_principle (n := 2) (by decide) hv (by norm_num) (by decide)
    hα_pos hx₀ hsol ht i
  dsimp only at hdmp
  rw [hM] at hdmp
  have hupper : x₀ ⟨2, Nat.lt_succ_self 2⟩ - x₀ 0 = 3 := by norm_num [x₀]
  have hmass : ∫ z, eulerianDensity 2 4 α (x t) z = 2 :=
    integral_eulerianDensity_eq_L (by decide) hfeas hsol ht
  refine ⟨hv, hM, hfeas, ?_, ?_, hmass⟩
  · simpa only [Nat.cast_ofNat] using hdmp.1
  · simpa only [hupper] using hdmp.2

end Witness

end Papers.arxiv_2602_11336
