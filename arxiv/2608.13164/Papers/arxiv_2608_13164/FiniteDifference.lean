module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mátyás Szücs, Tamás Fülöp, "Exact
   analytical solution for the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat
   conduction with heat-transfer boundary condition", arXiv:2608.13164 (v1),
   https://arxiv.org/abs/2608.13164v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Staggered Finite-Difference Scheme for MCV Heat Conduction

This module formalizes the spatially staggered, `φ`-weighted implicit one-step finite-difference
scheme for the dimensionless Maxwell--Cattaneo--Vernotte initial-boundary value problem in
Mátyás Szücs and Tamás Fülöp, *Exact analytical solution for the non-selfadjoint problem of
Maxwell--Cattaneo--Vernotte heat conduction with heat-transfer boundary condition*
(`arXiv:2608.13164v1`, Appendix C `sec:num-meth`, lines 2286–2373), under standard Lean axioms:

* Staggered grid coordinates (`fdTimeCoord`, `fdFluxCoord`, `fdTempCoord`), difference equations
  (`StaggeredEnergyStep`, `StaggeredFluxStep`), ghost-node Robin boundary elimination
  (`ghostFluxValue`, `ghostFlux_iff_avg_eq_robin`, `rightBoundaryEnergyStep_iff`), and `O(Δx²)`
  midpoint accuracy (`midpointAvg_quadratic_error`, `abs_midpointAvg_sub_le_of_contDiff_two`).
* Interleaved state vector `Y^j ∈ ℝ^{2N - 1}` (`packFDState`, `unpackTemp`, `unpackFlux`), matrix
  `fdMatrix`, dimension check `2N - 1 ≠ 2N` (`fdSystemDim_ne_two_mul`,
  `fdSystemDim_two_counterexample`), step equivalence (`staggeredStep_iff_matrixEq`), and
  `\check{τ}`-vs-`\hat{τ}` matrix discrepancy (`fdMatrix_ctau_mismatch_counterexample`).
* Discrete weighted energy (`fdWeight`, `fdWeightedInner`, `fdWeightedEnergy`), exact telescoping
  dissipativity (`fdWeightedInner_fdMatrix_mulVec`, `fdMatrix_dissipative`), invertibility of
  `1 - φ • fdMatrix` (`isUnit_one_sub_smul_fdMatrix`), explicit update
  (`matrixStep_iff_explicit_update`), and Crank--Nicolson vs. implicit Euler energy decay.

## Source correspondence and errata

* `mcv-dual.tex`, Appendix C (`sec:num-meth`), lines 2289–2373.
* At lines 2351, 2353, 2355, and 2357 (`arXiv:2608.13164v1`), the odd rows of `A` in eq.
  2348–2359 print the short-pulse dimensionless relaxation time `\check{τ} = τ / t_p` (from
  Appendix B, line 2155) instead of the main dimensionless relaxation time `\hat{τ} = τ / (X² / a)`
  used in `eq:MCV-disc-2` (line 2305). `fdMatrix` uses `\hat{τ}`, and
  `fdMatrix_ctau_mismatch_counterexample` / `fdMatrix_ctau_mismatch_explicit` prove that replacing
  `\hat{τ}` by any `\check{τ} ≠ \hat{τ}` violates the matrix-step equivalence `line 2363`.
* At line 2369 (`arXiv:2608.13164v1`), `1` is described as the `2N × 2N` identity matrix, whereas
  eliminating `χ_0^j = 0` and `χ_N^j = 2 Bi ϑ_{N - 1/2}^j - χ_{N - 1}^j` leaves `N` temperature
  nodes and `N - 1` internal flux nodes in `Y^j` (eq. 2347) and `A` (eqs. 2348–2359), so the
  system dimension is `(2N - 1) × (2N - 1)` for all `N ≥ 1` (`fdSystemDim_ne_two_mul`).
-/

public section

namespace Papers.arxiv_2608_13164

open Set
open scoped Matrix

/-! ### Staggered grid coordinates and difference equations -/

/-- Discrete dimensionless time coordinate `\hat{t}^j = j Δ\hat{t}` (`mcv-dual.tex`, line 2289). -/
@[nolint defsWithUnderscore]
def fdTimeCoord (Δt : ℝ) (j : ℕ) : ℝ := j * Δt

@[simp] theorem fdTimeCoord_apply (Δt : ℝ) (j : ℕ) : fdTimeCoord Δt j = j * Δt := by rfl

/-- Discrete dimensionless flux node coordinate `\hat{x}_n = n Δ\hat{x}` (`mcv-dual.tex`,
line 2289). -/
@[nolint defsWithUnderscore]
def fdFluxCoord (Δx : ℝ) (n : ℕ) : ℝ := n * Δx

@[simp] theorem fdFluxCoord_apply (Δx : ℝ) (n : ℕ) : fdFluxCoord Δx n = n * Δx := by rfl

/-- Staggered dimensionless temperature coordinate `\hat{x}_{n + 1/2} = (n + 1/2) Δ\hat{x}`
(`mcv-dual.tex`, lines 2292–2294). -/
@[nolint defsWithUnderscore]
noncomputable def fdTempCoord (Δx : ℝ) (n : ℕ) : ℝ := (n + 1 / 2 : ℝ) * Δx

@[simp]
theorem fdTempCoord_apply (Δx : ℝ) (n : ℕ) : fdTempCoord Δx n = (n + 1 / 2 : ℝ) * Δx := by rfl

/-- Alignment of the last temperature node `n = N - 1` with `(N - 1 / 2) Δ\hat{x}` so `[0, 1]`
spans `N - 1 / 2` grid cells (`mcv-dual.tex`, lines 2317–2318). -/
theorem fdTempCoord_last_eq {N : ℕ} (hN : 1 ≤ N) (Δx : ℝ) :
    fdTempCoord Δx (N - 1) = ((N : ℝ) - 1 / 2) * Δx := by
  simp only [fdTempCoord_apply, Nat.cast_sub hN, Nat.cast_one]; ring

/-- Discretized dimensionless energy balance on cell `n` (`\hat{x}_{n + 1/2}`), where `ϑPrev n`
and `ϑNext n` denote `ϑ_{n + 1/2}^j` and `ϑ_{n + 1/2}^{j+1}` (`mcv-dual.tex`, eq. `eq:MCV-disc-1`,
line 2303). -/
@[nolint defsWithUnderscore]
def StaggeredEnergyStep (Δt Δx φ : ℝ) (ϑPrev ϑNext χPrev χNext : ℕ → ℝ) (n : ℕ) : Prop :=
  (ϑNext n - ϑPrev n) / Δt =
    (1 - φ) * ((χPrev n - χPrev (n + 1)) / Δx) + φ * ((χNext n - χNext (n + 1)) / Δx)

@[simp]
theorem staggeredEnergyStep_iff (Δt Δx φ : ℝ) (ϑPrev ϑNext χPrev χNext : ℕ → ℝ) (n : ℕ) :
    StaggeredEnergyStep Δt Δx φ ϑPrev ϑNext χPrev χNext n ↔
      (ϑNext n - ϑPrev n) / Δt =
        (1 - φ) * ((χPrev n - χPrev (n + 1)) / Δx) + φ * ((χNext n - χNext (n + 1)) / Δx) := by
  rfl

/-- Discretized dimensionless MCV constitutive equation at internal flux node `n ≥ 1`, where
`ϑ (n - 1)` and `ϑ n` denote `ϑ_{n - 1/2}` and `ϑ_{n + 1/2}` (`mcv-dual.tex`, eq. `eq:MCV-disc-2`,
line 2305). -/
@[nolint defsWithUnderscore]
def StaggeredFluxStep (Δt Δx τHat φ : ℝ) (ϑPrev ϑNext χPrev χNext : ℕ → ℝ) (n : ℕ) : Prop :=
  1 ≤ n ∧
    τHat * ((χNext n - χPrev n) / Δt) + ((1 - φ) * χPrev n + φ * χNext n) =
      (1 - φ) * ((ϑPrev (n - 1) - ϑPrev n) / Δx) + φ * ((ϑNext (n - 1) - ϑNext n) / Δx)

@[simp]
theorem staggeredFluxStep_iff (Δt Δx τHat φ : ℝ) (ϑPrev ϑNext χPrev χNext : ℕ → ℝ) (n : ℕ) :
    StaggeredFluxStep Δt Δx τHat φ ϑPrev ϑNext χPrev χNext n ↔
      1 ≤ n ∧
        τHat * ((χNext n - χPrev n) / Δt) + ((1 - φ) * χPrev n + φ * χNext n) =
          (1 - φ) * ((ϑPrev (n - 1) - ϑPrev n) / Δx) +
            φ * ((ϑNext (n - 1) - ϑNext n) / Δx) := by
  rfl

/-! ### Right-boundary ghost-node elimination and second-order midpoint accuracy -/

/-- Fictitious right-boundary ghost flux `χ_N^j = 2 Bi ϑ_{N - 1/2}^j - χ_{N - 1}^j`
(`mcv-dual.tex`, line 2337). -/
@[nolint defsWithUnderscore]
def ghostFluxValue (Bi ϑBdry χLastInt : ℝ) : ℝ := 2 * Bi * ϑBdry - χLastInt

@[simp]
theorem ghostFluxValue_apply (Bi ϑBdry χLastInt : ℝ) :
    ghostFluxValue Bi ϑBdry χLastInt = 2 * Bi * ϑBdry - χLastInt := by rfl

/-- Equivalence between matching the staggered flux average `(χ_{N - 1}^j + χ_N^j) / 2` to the
Robin boundary condition `Bi ϑ_{N - 1/2}^j` and the explicit ghost-node formula (`mcv-dual.tex`,
eqs. `eq:BC-x=1-disc`–`eq:BC-x=1-ave` and line 2337). -/
theorem ghostFlux_iff_avg_eq_robin (Bi ϑBdry χLastInt χGhost : ℝ) :
    (χLastInt + χGhost) / 2 = Bi * ϑBdry ↔ χGhost = ghostFluxValue Bi ϑBdry χLastInt := by
  rw [ghostFluxValue_apply]; constructor <;> intro h <;> linarith

/-- Substituting the ghost-node flux relation into `StaggeredEnergyStep` at `n = N - 1` yields the
closed right-boundary difference equation (`mcv-dual.tex`, line 2342). -/
theorem rightBoundaryEnergyStep_iff {N : ℕ} (hN : 1 ≤ N) (Δt Δx φ Bi : ℝ)
    (ϑPrev ϑNext χPrev χNext : ℕ → ℝ)
    (hPrev : χPrev N = ghostFluxValue Bi (ϑPrev (N - 1)) (χPrev (N - 1)))
    (hNext : χNext N = ghostFluxValue Bi (ϑNext (N - 1)) (χNext (N - 1))) :
    StaggeredEnergyStep Δt Δx φ ϑPrev ϑNext χPrev χNext (N - 1) ↔
      (ϑNext (N - 1) - ϑPrev (N - 1)) / Δt =
        (1 - φ) * (2 * (χPrev (N - 1) - Bi * ϑPrev (N - 1)) / Δx) +
          φ * (2 * (χNext (N - 1) - Bi * ϑNext (N - 1)) / Δx) := by
  simp only [staggeredEnergyStep_iff, Nat.sub_add_cancel hN, hPrev, hNext, ghostFluxValue_apply]
  have h1 : χPrev (N - 1) - (2 * Bi * ϑPrev (N - 1) - χPrev (N - 1)) =
      2 * (χPrev (N - 1) - Bi * ϑPrev (N - 1)) := by ring
  have h2 : χNext (N - 1) - (2 * Bi * ϑNext (N - 1) - χNext (N - 1)) =
      2 * (χNext (N - 1) - Bi * ϑNext (N - 1)) := by ring
  rw [h1, h2]

/-- Exact quadratic midpoint-averaging truncation identity for `(p(x₀ - Δx/2) + p(x₀ + Δx/2)) / 2`,
confirming exactness on affine functions and `O(Δx²)` error on quadratics (`mcv-dual.tex`,
lines 2317, 2328–2334). -/
theorem midpointAvg_quadratic_error (a b c x₀ Δx : ℝ) :
    let p := fun x ↦ a + b * (x - x₀) + c * (x - x₀) ^ 2
    (p (x₀ - Δx / 2) + p (x₀ + Δx / 2)) / 2 - p x₀ = c * (Δx / 2) ^ 2 := by
  dsimp only; ring

/-- Second-order `O(Δx²)` midpoint-averaging error bound for general `C²` flux profiles around the
right boundary `x₀` (`mcv-dual.tex`, lines 2317, 2328–2334). -/
theorem abs_midpointAvg_sub_le_of_contDiff_two {f : ℝ → ℝ} {x₀ Δx M : ℝ} (hΔx : 0 ≤ Δx)
    (hf : ∀ t ∈ Icc (x₀ - Δx / 2) (x₀ + Δx / 2), ContDiffAt ℝ 2 f t)
    (hM : ∀ t ∈ Icc (x₀ - Δx / 2) (x₀ + Δx / 2), |iteratedDeriv 2 f t| ≤ M) :
    |(f (x₀ - Δx / 2) + f (x₀ + Δx / 2)) / 2 - f x₀| ≤ M / 8 * Δx ^ 2 := by
  have htaylor : ∀ y, taylorWithinEval f 1 univ x₀ y = f x₀ + deriv f x₀ * (y - x₀) := fun y ↦ by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_zero, zero_add,
      one_mul, pow_one, smul_eq_mul]; ring
  have hsubL : uIcc x₀ (x₀ - Δx / 2) ⊆ Icc (x₀ - Δx / 2) (x₀ + Δx / 2) := by
    rw [uIcc_of_ge (by linarith)]; exact fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
  have hsubR : uIcc x₀ (x₀ + Δx / 2) ⊆ Icc (x₀ - Δx / 2) (x₀ + Δx / 2) := by
    rw [uIcc_of_le (by linarith)]; exact fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hL := TauCeti.abs_sub_taylorWithinEval_le (n := 1)
    (fun t ht ↦ hf t (hsubL ht)) (fun t ht ↦ hM t (hsubL (Ioo_subset_Icc_self ht)))
  have hR := TauCeti.abs_sub_taylorWithinEval_le (n := 1)
    (fun t ht ↦ hf t (hsubR ht)) (fun t ht ↦ hM t (hsubR (Ioo_subset_Icc_self ht)))
  rw [htaylor] at hL hR
  have hsplit : (f (x₀ - Δx / 2) + f (x₀ + Δx / 2)) / 2 - f x₀ =
      ((f (x₀ - Δx / 2) - (f x₀ + deriv f x₀ * (x₀ - Δx / 2 - x₀))) +
        (f (x₀ + Δx / 2) - (f x₀ + deriv f x₀ * (x₀ + Δx / 2 - x₀)))) / 2 := by ring
  have hhalfL : |x₀ - Δx / 2 - x₀| = Δx / 2 := by
    rw [show x₀ - Δx / 2 - x₀ = -(Δx / 2) by ring, abs_neg, abs_of_nonneg (by linarith)]
  have hhalfR : |x₀ + Δx / 2 - x₀| = Δx / 2 := by
    rw [show x₀ + Δx / 2 - x₀ = Δx / 2 by ring, abs_of_nonneg (by linarith)]
  rw [hhalfL, Nat.factorial_two, Nat.cast_ofNat] at hL
  rw [hhalfR, Nat.factorial_two, Nat.cast_ofNat] at hR
  rw [hsplit, abs_div, Nat.abs_ofNat]
  linarith [abs_add_le (f (x₀ - Δx / 2) - (f x₀ + deriv f x₀ * (x₀ - Δx / 2 - x₀)))
    (f (x₀ + Δx / 2) - (f x₀ + deriv f x₀ * (x₀ + Δx / 2 - x₀)))]

/-! ### Interleaved state vector `Y^j ∈ ℝ^{2N - 1}` and tridiagonal matrix `A` -/

/-- For every positive grid count `N ≥ 1`, the interleaved state dimension `2 * N - 1` (comprising
`N` temperature nodes and `N - 1` internal flux nodes) differs from `2 * N` (`mcv-dual.tex`,
eq. 2347 vs. line 2369). -/
theorem fdSystemDim_ne_two_mul (N : ℕ) (hN : 1 ≤ N) : 2 * N - 1 ≠ 2 * N := by omega

/-- Interleaved state vector `Y^j ∈ ℝ^{2N - 1}` placing `ϑ_{k + 1/2}^j` (`ϑ k`) at even index `2k`
and internal flux `χ_{k + 1}^j` (`χ (k + 1)`) at odd index `2k + 1` (`mcv-dual.tex`, line 2347). -/
@[nolint defsWithUnderscore]
def packFDState (N : ℕ) (ϑ χ : ℕ → ℝ) : Fin (2 * N - 1) → ℝ :=
  fun i ↦ if i.1 % 2 = 0 then ϑ (i.1 / 2) else χ (i.1 / 2 + 1)

theorem packFDState_apply (N : ℕ) (ϑ χ : ℕ → ℝ) (i : Fin (2 * N - 1)) :
    packFDState N ϑ χ i = if i.1 % 2 = 0 then ϑ (i.1 / 2) else χ (i.1 / 2 + 1) := by rfl

@[simp]
theorem packFDState_even {N k : ℕ} (hk : 2 * k < 2 * N - 1) (ϑ χ : ℕ → ℝ) :
    packFDState N ϑ χ ⟨2 * k, hk⟩ = ϑ k := by simp [packFDState]

@[simp]
theorem packFDState_odd {N k : ℕ} (hk : 2 * k + 1 < 2 * N - 1) (ϑ χ : ℕ → ℝ) :
    packFDState N ϑ χ ⟨2 * k + 1, hk⟩ = χ (k + 1) := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [packFDState, hmod, hdiv]

/-- Concrete `N = 2` check illustrating that `Y^j = (ϑ_{1/2}^j, χ_1^j, ϑ_{3/2}^j)ᵀ` has `3`
components rather than `2 * 2 = 4` (`mcv-dual.tex`, eq. 2347 vs. line 2369). -/
theorem fdSystemDim_two_counterexample :
    Fintype.card (Fin (2 * 2 - 1)) = 3 ∧ 2 * 2 - 1 ≠ 2 * 2 ∧
      ∀ ϑ χ : ℕ → ℝ,
        packFDState 2 ϑ χ ⟨0, by decide⟩ = ϑ 0 ∧
        packFDState 2 ϑ χ ⟨1, by decide⟩ = χ 1 ∧
        packFDState 2 ϑ χ ⟨2, by decide⟩ = ϑ 1 :=
  ⟨by simp, by decide, fun ϑ χ ↦ ⟨packFDState_even (k := 0) (by decide) ϑ χ,
    packFDState_odd (k := 0) (by decide) ϑ χ, packFDState_even (k := 1) (by decide) ϑ χ⟩⟩

/-- Unpack temperature nodes `ϑ_{n + 1/2}` (`0 ≤ n < N`) from `Y ∈ ℝ^{2N - 1}`. -/
@[nolint defsWithUnderscore]
def unpackTemp (N : ℕ) (Y : Fin (2 * N - 1) → ℝ) (n : ℕ) : ℝ :=
  if hn : n < N then Y ⟨2 * n, by omega⟩ else 0

theorem unpackTemp_apply (N : ℕ) (Y : Fin (2 * N - 1) → ℝ) (n : ℕ) :
    unpackTemp N Y n = if hn : n < N then Y ⟨2 * n, by omega⟩ else 0 := by rfl

@[simp]
theorem unpackTemp_of_lt {N n : ℕ} (hn : n < N) (Y : Fin (2 * N - 1) → ℝ) :
    unpackTemp N Y n = Y ⟨2 * n, by omega⟩ := by simp [unpackTemp, hn]

/-- Unpacking temperature from `packFDState N ϑ χ` recovers `ϑ n` for `n < N`. -/
theorem unpackTemp_packFDState {N n : ℕ} (hn : n < N) (ϑ χ : ℕ → ℝ) :
    unpackTemp N (packFDState N ϑ χ) n = ϑ n := by simp [hn]

/-- Unpack all flux nodes `χ_m` (`0 ≤ m ≤ N`) from `Y ∈ ℝ^{2N - 1}`, imposing the adiabatic left
boundary `χ_0 = 0` and right ghost-node relation `χ_N = 2 Bi ϑ_{N - 1/2} - χ_{N - 1}`. -/
@[nolint defsWithUnderscore]
def unpackFlux (N : ℕ) (Bi : ℝ) (Y : Fin (2 * N - 1) → ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0
  else if hm : m < N then Y ⟨2 * m - 1, by omega⟩
  else if m = N then
    ghostFluxValue Bi (unpackTemp N Y (N - 1))
      (if h2 : 2 ≤ N then Y ⟨2 * N - 3, by omega⟩ else 0)
  else 0

@[simp]
theorem unpackFlux_zero (N : ℕ) (Bi : ℝ) (Y : Fin (2 * N - 1) → ℝ) :
    unpackFlux N Bi Y 0 = 0 := by simp [unpackFlux]

theorem unpackFlux_of_lt {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) (Bi : ℝ)
    (Y : Fin (2 * N - 1) → ℝ) :
    unpackFlux N Bi Y m = Y ⟨2 * m - 1, by omega⟩ := by
  have hm0 : m ≠ 0 := by omega
  simp [unpackFlux, hm0, hmN]

/-- The unpacked flux sequence satisfies the ghost-node boundary relation at `m = N`. -/
theorem unpackFlux_last {N : ℕ} (hN : 1 ≤ N) (Bi : ℝ) (Y : Fin (2 * N - 1) → ℝ) :
    unpackFlux N Bi Y N =
      ghostFluxValue Bi (unpackTemp N Y (N - 1)) (unpackFlux N Bi Y (N - 1)) := by
  rcases eq_or_lt_of_le hN with rfl | h2
  · simp [unpackFlux]
  · rw [unpackFlux_of_lt (m := N - 1) (by omega) (by omega)]
    simp [unpackFlux, (Nat.zero_lt_of_lt h2).ne', Nat.succ_le_of_lt h2,
      show 2 * (N - 1) - 1 = 2 * N - 3 by omega]

/-- Round-trip identity recovering `χ m` (`0 ≤ m ≤ N`) from `packFDState N ϑ χ` when the left
adiabatic and right ghost-node boundary relations hold. -/
theorem unpackFlux_packFDState {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) (Bi : ℝ) (ϑ χ : ℕ → ℝ)
    (hχ0 : χ 0 = 0) (hχN : χ N = ghostFluxValue Bi (ϑ (N - 1)) (χ (N - 1))) :
    unpackFlux N Bi (packFDState N ϑ χ) m = χ m := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
  · simp [hχ0]
  · rcases lt_or_eq_of_le hm with hmlt | hmN
    · rw [unpackFlux_of_lt hmpos hmlt, show (⟨2 * m - 1, by omega⟩ : Fin (2 * N - 1)) =
        ⟨2 * (m - 1) + 1, by omega⟩ from Fin.ext (by simp; omega), packFDState_odd,
        show m - 1 + 1 = m by omega]
    · subst hmN
      rw [unpackFlux_last hN, unpackTemp_packFDState (by omega), hχN]
      rcases eq_or_lt_of_le hN with rfl | h2
      · simp [hχ0]
      · rw [unpackFlux_of_lt (m := m - 1) (by omega) (by omega),
          show (⟨2 * (m - 1) - 1, by omega⟩ : Fin (2 * m - 1)) = ⟨2 * (m - 2) + 1, by omega⟩ from
            Fin.ext (by simp; omega), packFDState_odd, show m - 2 + 1 = m - 1 by omega]

@[simp]
theorem packFDState_unpack (N : ℕ) (Bi : ℝ) (Y : Fin (2 * N - 1) → ℝ) :
    packFDState N (unpackTemp N Y) (unpackFlux N Bi Y) = Y := by
  ext i; rw [packFDState_apply]; split_ifs with hpar
  · rw [unpackTemp_of_lt (by omega)]; exact congrArg Y (Fin.ext (by simp; omega))
  · rw [unpackFlux_of_lt (by omega) (by omega)]; exact congrArg Y (Fin.ext (by simp; omega))

/-- Tridiagonal `(2N - 1) × (2N - 1)` finite-difference spatial operator matrix `A`
(`mcv-dual.tex`, lines 2348–2359, with `\hat{τ}` matching `eq:MCV-disc-2` at line 2305). -/
@[nolint defsWithUnderscore]
noncomputable def fdMatrix (N : ℕ) (Δt Δx τHat Bi : ℝ) :
    Matrix (Fin (2 * N - 1)) (Fin (2 * N - 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 % 2 = 0 then
      if i.1 = 2 * N - 2 then
        if j.1 = i.1 then -2 * Bi * (Δt / Δx) else if j.1 + 1 = i.1 then 2 * (Δt / Δx) else 0
      else if j.1 + 1 = i.1 then Δt / Δx else if j.1 = i.1 + 1 then -(Δt / Δx) else 0
    else if j.1 + 1 = i.1 then Δt / (τHat * Δx)
      else if j.1 = i.1 then -(Δt / τHat) else if j.1 = i.1 + 1 then -(Δt / (τHat * Δx)) else 0

theorem fdMatrix_apply (N : ℕ) (Δt Δx τHat Bi : ℝ) (i j : Fin (2 * N - 1)) :
    fdMatrix N Δt Δx τHat Bi i j =
      if i.1 % 2 = 0 then
        if i.1 = 2 * N - 2 then
          if j.1 = i.1 then -2 * Bi * (Δt / Δx) else if j.1 + 1 = i.1 then 2 * (Δt / Δx) else 0
        else if j.1 + 1 = i.1 then Δt / Δx else if j.1 = i.1 + 1 then -(Δt / Δx) else 0
      else if j.1 + 1 = i.1 then Δt / (τHat * Δx)
        else if j.1 = i.1 then -(Δt / τHat)
        else if j.1 = i.1 + 1 then -(Δt / (τHat * Δx)) else 0 := by rfl

private theorem fdMatrix_mulVec_even {N n : ℕ} (hN : 1 ≤ N) (hn : n < N) (Δt Δx τHat Bi : ℝ)
    (z : Fin (2 * N - 1) → ℝ) :
    (fdMatrix N Δt Δx τHat Bi *ᵥ z) ⟨2 * n, by omega⟩ =
      (Δt / Δx) * (unpackFlux N Bi z n - unpackFlux N Bi z (n + 1)) := by
  rcases eq_or_lt_of_le hN with rfl | h2
  · obtain rfl : n = 0 := by omega
    have huniv : (Finset.univ : Finset (Fin (2 * 1 - 1))) = {⟨0, by decide⟩} := rfl
    have hidx : (⟨2 * 0, by omega⟩ : Fin (2 * 1 - 1)) = ⟨0, by decide⟩ := rfl
    rw [hidx, unpackFlux_zero, unpackFlux_last le_rfl, unpackFlux_zero, unpackTemp_of_lt (by omega)]
    simp only [Matrix.mulVec, dotProduct, huniv, Finset.sum_singleton, fdMatrix_apply, ↓reduceIte,
      ghostFluxValue_apply, Nat.sub_self]; ring
  · rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn0
    · let jR : Fin (2 * N - 1) := ⟨1, by omega⟩
      have hrow : ∀ j : Fin (2 * N - 1),
          fdMatrix N Δt Δx τHat Bi ⟨0, by omega⟩ j * z j =
            if j = jR then -(Δt / Δx) * z jR else 0 := fun j ↦ by
        have h0ne : (0 : ℕ) ≠ 2 * N - 2 := by omega
        have hj10 : j.1 + 1 ≠ 0 := Nat.succ_ne_zero j.1
        rw [fdMatrix_apply]
        dsimp only
        simp only [Nat.zero_mod, zero_add, h0ne, hj10, ↓reduceIte, Fin.ext_iff, jR]
        by_cases hj : j.1 = 1
        · rw [show j = jR from Fin.ext hj]; simp [jR]
        · simp [hj]
      have hidx : (⟨2 * 0, by omega⟩ : Fin (2 * N - 1)) = ⟨0, by omega⟩ := rfl
      rw [hidx, unpackFlux_zero, unpackFlux_of_lt le_rfl h2]
      simp only [Matrix.mulVec, dotProduct, hrow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        jR]; ring
    · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hn) with hnlt | hneq
      · let jL : Fin (2 * N - 1) := ⟨2 * n - 1, by omega⟩
        let jR : Fin (2 * N - 1) := ⟨2 * n + 1, by omega⟩
        have hrow : ∀ j : Fin (2 * N - 1),
            fdMatrix N Δt Δx τHat Bi ⟨2 * n, by omega⟩ j * z j =
              (if j = jL then (Δt / Δx) * z jL else 0) +
                (if j = jR then -(Δt / Δx) * z jR else 0) := fun j ↦ by
          rw [fdMatrix_apply]; simp only [Fin.ext_iff, jL, jR]
          split_ifs <;> try omega
          · rw [show j = jL from Fin.ext (by dsimp [jL]; omega)]; ring
          · rw [show j = jR from Fin.ext (by dsimp [jR]; omega)]; ring
          · ring
        rw [unpackFlux_of_lt hn0 hn, unpackFlux_of_lt (by omega) hnlt]
        have hR : (⟨2 * (n + 1) - 1, by omega⟩ : Fin (2 * N - 1)) = jR :=
          Fin.ext (by simp [jR]; omega)
        simp only [Matrix.mulVec, dotProduct, hrow, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, hR, jL, jR]; ring
      · obtain rfl : n = N - 1 := by omega
        let jL : Fin (2 * N - 1) := ⟨2 * N - 3, by omega⟩
        let jD : Fin (2 * N - 1) := ⟨2 * N - 2, by omega⟩
        have hrow : ∀ j : Fin (2 * N - 1),
            fdMatrix N Δt Δx τHat Bi jD j * z j =
              (if j = jD then -2 * Bi * (Δt / Δx) * z jD else 0) +
                (if j = jL then 2 * (Δt / Δx) * z jL else 0) := fun j ↦ by
          rw [fdMatrix_apply]; simp only [Fin.ext_iff, jL, jD]
          split_ifs <;> try omega
          · rw [show j = jD from Fin.ext (by dsimp [jD]; omega)]; ring
          · rw [show j = jL from Fin.ext (by dsimp [jL]; omega)]; ring
          · ring
        have hidx : (⟨2 * (N - 1), by omega⟩ : Fin (2 * N - 1)) = jD :=
          Fin.ext (by simp [jD]; omega)
        have hL : (⟨2 * (N - 1) - 1, by omega⟩ : Fin (2 * N - 1)) = jL :=
          Fin.ext (by simp [jL]; omega)
        rw [hidx, show N - 1 + 1 = N by omega, unpackFlux_last hN,
          unpackFlux_of_lt (m := N - 1) (by omega) (by omega), unpackTemp_of_lt (by omega)]
        simp only [Matrix.mulVec, dotProduct, hrow, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, ghostFluxValue_apply, hL, hidx]; ring

private theorem fdMatrix_mulVec_odd {N k : ℕ} (hk : k + 1 < N) (Δt Δx τHat Bi : ℝ)
    (z : Fin (2 * N - 1) → ℝ) :
    (fdMatrix N Δt Δx τHat Bi *ᵥ z) ⟨2 * k + 1, by omega⟩ =
      (Δt / (τHat * Δx)) * (z ⟨2 * k, by omega⟩ - z ⟨2 * k + 2, by omega⟩) -
        (Δt / τHat) * z ⟨2 * k + 1, by omega⟩ := by
  let jL : Fin (2 * N - 1) := ⟨2 * k, by omega⟩
  let jD : Fin (2 * N - 1) := ⟨2 * k + 1, by omega⟩
  let jR : Fin (2 * N - 1) := ⟨2 * k + 2, by omega⟩
  have hrow : ∀ j : Fin (2 * N - 1),
      fdMatrix N Δt Δx τHat Bi jD j * z j =
        (if j = jL then (Δt / (τHat * Δx)) * z jL else 0) +
          (if j = jD then -(Δt / τHat) * z jD else 0) +
          (if j = jR then -(Δt / (τHat * Δx)) * z jR else 0) := fun j ↦ by
    rw [fdMatrix_apply]; simp only [Fin.ext_iff, jL, jD, jR]
    split_ifs <;> try omega
    · rw [show j = jL from Fin.ext (by dsimp [jL]; omega)]; ring
    · rw [show j = jD from Fin.ext (by dsimp [jD]; omega)]; ring
    · rw [show j = jR from Fin.ext (by dsimp [jR]; omega)]; ring
    · ring
  simp only [Matrix.mulVec, dotProduct, hrow, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, jL, jD, jR]; ring

private theorem forall_fin_two_mul_sub_one_iff {N : ℕ} (P : Fin (2 * N - 1) → Prop) :
    (∀ i : Fin (2 * N - 1), P i) ↔
      (∀ n (hn : n < N), P ⟨2 * n, by omega⟩) ∧
        (∀ k (hk : k + 1 < N), P ⟨2 * k + 1, by omega⟩) := by
  refine ⟨fun h ↦ ⟨fun n hn ↦ h _, fun k hk ↦ h _⟩, fun ⟨heven, hodd⟩ i ↦ ?_⟩
  rcases Nat.mod_two_eq_zero_or_one i.1 with h0 | h1
  · rw [show i = ⟨2 * (i.1 / 2), by omega⟩ from Fin.ext (by simp; omega)]
    exact heven _ (by omega)
  · rw [show i = ⟨2 * (i.1 / 2) + 1, by omega⟩ from Fin.ext (by simp; omega)]
    exact hodd _ (by omega)

/-- Exact equivalence between the componentwise staggered difference equations with adiabatic left
boundary (`χ_0 = 0`) and ghost-eliminated Robin right boundary (`χ_N = 2 Bi ϑ_{N - 1/2} - χ_{N-1}`)
and the matrix equation `Y^{j+1} = Y^j + A [(1 - φ) Y^j + φ Y^{j+1}]` (`mcv-dual.tex`,
eqs. `eq:MCV-disc-1`–`eq:MCV-disc-2` and line 2363). -/
theorem staggeredStep_iff_matrixEq {N : ℕ} (hN : 1 ≤ N) {Δt Δx τHat φ Bi : ℝ}
    (hΔt : Δt ≠ 0) (hΔx : Δx ≠ 0) (hτ : τHat ≠ 0) (ϑPrev ϑNext χPrev χNext : ℕ → ℝ)
    (hχPrev0 : χPrev 0 = 0) (hχNext0 : χNext 0 = 0)
    (hχPrevN : χPrev N = ghostFluxValue Bi (ϑPrev (N - 1)) (χPrev (N - 1)))
    (hχNextN : χNext N = ghostFluxValue Bi (ϑNext (N - 1)) (χNext (N - 1))) :
    ((∀ n < N, StaggeredEnergyStep Δt Δx φ ϑPrev ϑNext χPrev χNext n) ∧
      (∀ m, 1 ≤ m → m < N → StaggeredFluxStep Δt Δx τHat φ ϑPrev ϑNext χPrev χNext m)) ↔
    packFDState N ϑNext χNext =
      packFDState N ϑPrev χPrev +
        fdMatrix N Δt Δx τHat Bi *ᵥ
          ((1 - φ) • packFDState N ϑPrev χPrev + φ • packFDState N ϑNext χNext) := by
  let ϑBar : ℕ → ℝ := fun n ↦ (1 - φ) * ϑPrev n + φ * ϑNext n
  let χBar : ℕ → ℝ := fun m ↦ (1 - φ) * χPrev m + φ * χNext m
  have hYBar : (1 - φ) • packFDState N ϑPrev χPrev + φ • packFDState N ϑNext χNext =
      packFDState N ϑBar χBar := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, packFDState_apply, ϑBar, χBar]
    split_ifs <;> rfl
  have hχBar0 : χBar 0 = 0 := by simp [χBar, hχPrev0, hχNext0]
  have hχBarN : χBar N = ghostFluxValue Bi (ϑBar (N - 1)) (χBar (N - 1)) := by
    simp only [χBar, ϑBar, hχPrevN, hχNextN, ghostFluxValue_apply]; ring
  rw [hYBar, funext_iff, forall_fin_two_mul_sub_one_iff]
  refine and_congr ?_ ?_
  · refine forall_congr' fun n ↦ forall_congr' fun hn ↦ ?_
    rw [staggeredEnergyStep_iff, Pi.add_apply, packFDState_even, packFDState_even,
      fdMatrix_mulVec_even hN hn,
      unpackFlux_packFDState hN (by omega) Bi ϑBar χBar hχBar0 hχBarN,
      unpackFlux_packFDState hN (by omega) Bi ϑBar χBar hχBar0 hχBarN]
    dsimp only [χBar]; field_simp; constructor <;> intro h <;> linarith
  · have hshift :
        (∀ m, 1 ≤ m → m < N → StaggeredFluxStep Δt Δx τHat φ ϑPrev ϑNext χPrev χNext m) ↔
          ∀ k, k + 1 < N → StaggeredFluxStep Δt Δx τHat φ ϑPrev ϑNext χPrev χNext (k + 1) :=
      ⟨fun h k hk ↦ h (k + 1) (by omega) hk, fun h m hm1 hmN ↦ by
        simpa [show m - 1 + 1 = m by omega] using h (m - 1) (by omega)⟩
    rw [hshift]
    refine forall_congr' fun k ↦ forall_congr' fun hk ↦ ?_
    have hidxR : (⟨2 * k + 2, by omega⟩ : Fin (2 * N - 1)) = ⟨2 * (k + 1), by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [staggeredFluxStep_iff, Pi.add_apply, packFDState_odd, packFDState_odd,
      fdMatrix_mulVec_odd hk, hidxR, packFDState_even, packFDState_even, packFDState_odd]
    simp only [show 1 ≤ k + 1 by omega, true_and, Nat.add_sub_cancel, ϑBar, χBar]
    field_simp; constructor <;> intro h <;> linarith

/-! ### Discrete weighted energy dissipativity, nonsingularity, and explicit update -/

/-- Positive staggered-cell quadrature weights on `ℝ^{2N - 1}`: weight `1` on interior temperature
cells, `1 / 2` on the half-width right-boundary cell `2N - 2`, and `\hat{τ}` on internal flux nodes
(`mcv-dual.tex`, lines 2317–2318, 2348–2359). -/
@[nolint defsWithUnderscore]
noncomputable def fdWeight (N : ℕ) (τHat : ℝ) (i : Fin (2 * N - 1)) : ℝ :=
  if i.1 % 2 = 0 then if i.1 = 2 * N - 2 then 1 / 2 else 1 else τHat

theorem fdWeight_apply (N : ℕ) (τHat : ℝ) (i : Fin (2 * N - 1)) :
    fdWeight N τHat i =
      if i.1 % 2 = 0 then if i.1 = 2 * N - 2 then 1 / 2 else 1 else τHat := by rfl

/-- Strict positivity of every discrete energy weight for `\hat{τ} > 0`. -/
theorem fdWeight_pos {N : ℕ} {τHat : ℝ} (hτ : 0 < τHat) (i : Fin (2 * N - 1)) :
    0 < fdWeight N τHat i := by rw [fdWeight_apply]; split_ifs <;> linarith

/-- Nonnegativity of every discrete energy weight for `\hat{τ} ≥ 0`. -/
theorem fdWeight_nonneg {N : ℕ} {τHat : ℝ} (hτ : 0 ≤ τHat) (i : Fin (2 * N - 1)) :
    0 ≤ fdWeight N τHat i := by rw [fdWeight_apply]; split_ifs <;> linarith

/-- Discrete weighted inner product on `ℝ^{2N - 1}` associated with the MCV energy balance. -/
@[nolint defsWithUnderscore]
noncomputable def fdWeightedInner (N : ℕ) (τHat : ℝ) (u v : Fin (2 * N - 1) → ℝ) : ℝ :=
  ∑ i : Fin (2 * N - 1), fdWeight N τHat i * u i * v i

@[simp]
theorem fdWeightedInner_apply (N : ℕ) (τHat : ℝ) (u v : Fin (2 * N - 1) → ℝ) :
    fdWeightedInner N τHat u v = ∑ i : Fin (2 * N - 1), fdWeight N τHat i * u i * v i := by rfl

/-- Discrete weighted MCV energy quadratic form `∑_i w_i u_i²` on `ℝ^{2N - 1}`. -/
@[nolint defsWithUnderscore]
noncomputable def fdWeightedEnergy (N : ℕ) (τHat : ℝ) (u : Fin (2 * N - 1) → ℝ) : ℝ :=
  fdWeightedInner N τHat u u

@[simp]
theorem fdWeightedEnergy_apply (N : ℕ) (τHat : ℝ) (u : Fin (2 * N - 1) → ℝ) :
    fdWeightedEnergy N τHat u = fdWeightedInner N τHat u u := by rfl

/-- Nonnegativity of the discrete weighted MCV energy for `\hat{τ} ≥ 0`. -/
theorem fdWeightedEnergy_nonneg {N : ℕ} {τHat : ℝ} (hτ : 0 ≤ τHat) (u : Fin (2 * N - 1) → ℝ) :
    0 ≤ fdWeightedEnergy N τHat u := by
  rw [fdWeightedEnergy_apply, fdWeightedInner_apply]
  exact Finset.sum_nonneg fun i _ ↦ by nlinarith [fdWeight_nonneg hτ i, sq_nonneg (u i)]

/-- Positive-definiteness of the discrete weighted MCV energy for `\hat{τ} > 0`. -/
theorem fdWeightedEnergy_eq_zero_iff {N : ℕ} {τHat : ℝ} (hτ : 0 < τHat)
    (u : Fin (2 * N - 1) → ℝ) :
    fdWeightedEnergy N τHat u = 0 ↔ u = 0 := by
  rw [fdWeightedEnergy_apply, fdWeightedInner_apply]
  refine ⟨fun hsum ↦ ?_, fun h ↦ by simp [h]⟩
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
    nlinarith [(fdWeight_pos hτ i).le, sq_nonneg (u i)]).mp hsum
  ext i
  rcases mul_eq_zero.mp (hall i (Finset.mem_univ i)) with hwu | hu
  · exact (mul_eq_zero.mp hwu).resolve_left (fdWeight_pos hτ i).ne'
  · exact hu

private theorem sum_fin_two_mul_sub_one : ∀ {N : ℕ} (hN : 1 ≤ N) (f : Fin (2 * N - 1) → ℝ),
    (∑ i : Fin (2 * N - 1), f i) =
      (∑ n : Fin N, f ⟨2 * n.1, by omega⟩) + (∑ k : Fin (N - 1), f ⟨2 * k.1 + 1, by omega⟩)
  | 0, hN, _ => by omega
  | 1, _, _ => by simp
  | M + 2, _, f => by
    let g : Fin ((2 * (M + 1) - 1) + 2) → ℝ := fun i ↦ f ⟨i.1, by omega⟩
    have hcast : (∑ i : Fin (2 * (M + 2) - 1), f i) = ∑ i : Fin ((2 * (M + 1) - 1) + 2), g i :=
      Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hcast, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, g]
    have ih : (∑ x : Fin (2 * (M + 1) - 1), f ⟨x.1, by omega⟩) =
        (∑ n : Fin (M + 1), f ⟨2 * n.1, by omega⟩) +
          (∑ k : Fin M, f ⟨2 * k.1 + 1, by omega⟩) :=
      sum_fin_two_mul_sub_one (N := M + 1) (by omega) (fun i ↦ f ⟨i.1, by omega⟩)
    rw [ih]
    have h1 := Fin.sum_univ_castSucc (f := fun n : Fin (M + 2) ↦ f ⟨2 * n.1, by omega⟩)
    have h2 := Fin.sum_univ_castSucc (f := fun k : Fin (M + 1) ↦ f ⟨2 * k.1 + 1, by omega⟩)
    simp only [Fin.val_castSucc, Fin.val_last] at h1 h2
    change _ = (∑ n : Fin (M + 2), f ⟨2 * n.1, by omega⟩) +
      (∑ k : Fin (M + 1), f ⟨2 * k.1 + 1, by omega⟩)
    rw [h1, h2]
    simp only [show (⟨2 * (M + 1) - 1, by omega⟩ : Fin (2 * (M + 2) - 1)) = ⟨2 * M + 1, by omega⟩
      from Fin.ext (by simp; omega),
      show (⟨2 * (M + 1) - 1 + 1, by omega⟩ : Fin (2 * (M + 2) - 1)) = ⟨2 * (M + 1), by omega⟩
      from Fin.ext (by simp; omega)]
    ring

private theorem sum_staggered_ibp (T F : ℕ → ℝ) : ∀ {N : ℕ}, 1 ≤ N →
    (∑ n : Fin N, T n.1 * (F n.1 - F (n.1 + 1))) +
      (∑ k : Fin (N - 1), F (k.1 + 1) * (T k.1 - T (k.1 + 1))) = T 0 * F 0 - T (N - 1) * F N
  | 0, hN => by omega
  | 1, _ => by simp; ring
  | M + 2, _ => by
    have h1 := Fin.sum_univ_castSucc (f := fun n : Fin (M + 2) ↦ T n.1 * (F n.1 - F (n.1 + 1)))
    have h2 := Fin.sum_univ_castSucc
      (f := fun k : Fin (M + 1) ↦ F (k.1 + 1) * (T k.1 - T (k.1 + 1)))
    simp only [Fin.val_castSucc, Fin.val_last] at h1 h2
    have ih : (∑ n : Fin (M + 1), T n.1 * (F n.1 - F (n.1 + 1))) +
        (∑ k : Fin M, F (k.1 + 1) * (T k.1 - T (k.1 + 1))) = T 0 * F 0 - T M * F (M + 1) :=
      sum_staggered_ibp T F (N := M + 1) (by omega)
    change (∑ n : Fin (M + 2), T n.1 * (F n.1 - F (n.1 + 1))) +
      (∑ k : Fin (M + 1), F (k.1 + 1) * (T k.1 - T (k.1 + 1))) = T 0 * F 0 - T (M + 1) * F (M + 2)
    rw [h1, h2]
    linear_combination ih

/-- Exact telescoping quadratic-form identity for `fdMatrix`: discrete integration by parts cancels
all internal spatial difference terms against the staggered flux weights, leaving bulk Joule-type
relaxation dissipation `-Δt ∑_{m=1}^{N-1} χ_m²` and convective right-boundary dissipation
`-Bi (Δt / Δx) ϑ_{N - 1/2}²` (`mcv-dual.tex`, lines 2348–2359). -/
theorem fdWeightedInner_fdMatrix_mulVec {N : ℕ} (hN : 1 ≤ N) {Δt Δx τHat Bi : ℝ}
    (hΔx : Δx ≠ 0) (hτ : τHat ≠ 0) (z : Fin (2 * N - 1) → ℝ) :
    fdWeightedInner N τHat z (fdMatrix N Δt Δx τHat Bi *ᵥ z) =
      -Δt * (∑ m : Fin (N - 1), z ⟨2 * m.1 + 1, by omega⟩ ^ 2) -
        Bi * (Δt / Δx) * z ⟨2 * N - 2, by omega⟩ ^ 2 := by
  rw [fdWeightedInner_apply, sum_fin_two_mul_sub_one hN]
  let T : ℕ → ℝ := unpackTemp N z
  let F₀ : ℕ → ℝ := fun m ↦ if m < N then unpackFlux N Bi z m else 0
  have heven : ∀ n : Fin N,
      fdWeight N τHat ⟨2 * n.1, by omega⟩ * z ⟨2 * n.1, by omega⟩ *
          (fdMatrix N Δt Δx τHat Bi *ᵥ z) ⟨2 * n.1, by omega⟩ =
        (Δt / Δx) * (T n.1 * (F₀ n.1 - F₀ (n.1 + 1))) -
          (if n = ⟨N - 1, by omega⟩ then Bi * (Δt / Δx) * z ⟨2 * N - 2, by omega⟩ ^ 2 else 0) := by
    intro n
    have hnN : n.1 < N := n.2
    have hTn : T n.1 = z ⟨2 * n.1, by omega⟩ := unpackTemp_of_lt hnN z
    have hF0n : F₀ n.1 = unpackFlux N Bi z n.1 := by simp [F₀, hnN]
    rw [fdMatrix_mulVec_even hN hnN]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hnN) with hnlt | hneq
    · have hne : n ≠ ⟨N - 1, by omega⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      have hw : fdWeight N τHat ⟨2 * n.1, by omega⟩ = 1 := by
        rw [fdWeight_apply]; dsimp only; split_ifs <;> first | rfl | omega
      have hF0n1 : F₀ (n.1 + 1) = unpackFlux N Bi z (n.1 + 1) := by simp [F₀, hnlt]
      rw [hw, ← hTn, ← hF0n, ← hF0n1]; simp only [hne, ↓reduceIte]; ring
    · have hnval : n.1 = N - 1 := by omega
      have hneq' : n.1 + 1 = N := by omega
      have hfinlast : n = ⟨N - 1, by omega⟩ := Fin.ext (by simp [hnval])
      have hidx : (⟨2 * n.1, by omega⟩ : Fin (2 * N - 1)) = ⟨2 * N - 2, by omega⟩ :=
        Fin.ext (by simp [hnval]; omega)
      have hw : fdWeight N τHat ⟨2 * n.1, by omega⟩ = 1 / 2 := by
        rw [fdWeight_apply]; dsimp only; split_ifs <;> first | rfl | omega
      have hF0n1 : F₀ (n.1 + 1) = 0 := by simp [F₀, hneq']
      have hFlast : unpackFlux N Bi z (n.1 + 1) =
          2 * Bi * z ⟨2 * N - 2, by omega⟩ - unpackFlux N Bi z n.1 := by
        rw [hneq', unpackFlux_last hN, ← hnval, show unpackTemp N z n.1 = T n.1 from rfl, hTn,
          hidx, ghostFluxValue_apply]
      rw [hw, hFlast, ← hF0n, hF0n1, hTn, hidx]; simp only [hfinlast, ↓reduceIte]; ring
  have hodd : ∀ k : Fin (N - 1),
      fdWeight N τHat ⟨2 * k.1 + 1, by omega⟩ * z ⟨2 * k.1 + 1, by omega⟩ *
          (fdMatrix N Δt Δx τHat Bi *ᵥ z) ⟨2 * k.1 + 1, by omega⟩ =
        (Δt / Δx) * (F₀ (k.1 + 1) * (T k.1 - T (k.1 + 1))) -
          Δt * z ⟨2 * k.1 + 1, by omega⟩ ^ 2 := fun k ↦ by
    have hk1 : k.1 + 1 < N := by omega
    have hw : fdWeight N τHat ⟨2 * k.1 + 1, by omega⟩ = τHat := by
      rw [fdWeight_apply]; dsimp only; split_ifs <;> first | rfl | omega
    have hFk : F₀ (k.1 + 1) = z ⟨2 * k.1 + 1, by omega⟩ := by
      simp only [F₀, hk1, ↓reduceIte, unpackFlux_of_lt (by omega) hk1]
      exact congrArg z (Fin.ext (by simp; omega))
    have hTk : T k.1 = z ⟨2 * k.1, by omega⟩ := unpackTemp_of_lt (by omega) z
    have hTk1 : T (k.1 + 1) = z ⟨2 * k.1 + 2, by omega⟩ := by
      rw [show T (k.1 + 1) = z ⟨2 * (k.1 + 1), by omega⟩ from unpackTemp_of_lt hk1 z]
      exact congrArg z (Fin.ext (by simp; omega))
    rw [hw, fdMatrix_mulVec_odd hk1, hFk, hTk, hTk1]; field_simp
  simp only [heven, hodd, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have hibp := sum_staggered_ibp T F₀ hN
  rw [show F₀ 0 = 0 by simp [F₀], show F₀ N = 0 by simp [F₀], mul_zero, mul_zero, sub_self] at hibp
  have hcancel : (Δt / Δx) * (∑ x : Fin N, T x.1 * (F₀ x.1 - F₀ (x.1 + 1))) +
      (Δt / Δx) * (∑ x : Fin (N - 1), F₀ (x.1 + 1) * (T x.1 - T (x.1 + 1))) = 0 := by
    rw [← mul_add, hibp, mul_zero]
  linarith

/-- Nonpositivity (dissipativity) of `fdMatrix` with respect to the weighted MCV inner product for
nonnegative time step and Biot number and positive spatial step and relaxation time. -/
theorem fdMatrix_dissipative {N : ℕ} (hN : 1 ≤ N) {Δt Δx τHat Bi : ℝ}
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hτ : 0 < τHat) (hBi : 0 ≤ Bi) (z : Fin (2 * N - 1) → ℝ) :
    fdWeightedInner N τHat z (fdMatrix N Δt Δx τHat Bi *ᵥ z) ≤ 0 := by
  rw [fdWeightedInner_fdMatrix_mulVec hN hΔx.ne' hτ.ne']
  have hsum : 0 ≤ ∑ m : Fin (N - 1), z ⟨2 * m.1 + 1, by omega⟩ ^ 2 :=
    Finset.sum_nonneg fun m _ ↦ sq_nonneg _
  have hbnd : 0 ≤ Bi * (Δt / Δx) * z ⟨2 * N - 2, by omega⟩ ^ 2 :=
    mul_nonneg (mul_nonneg hBi (div_nonneg hΔt hΔx.le)) (sq_nonneg _)
  nlinarith

/-- Unconditional nonsingularity of `1 - φ • fdMatrix N Δt Δx τHat Bi` for all `N ≥ 1`, `Δt ≥ 0`,
`Δx > 0`, `\hat{τ} > 0`, `Bi ≥ 0`, and `φ ≥ 0` (`mcv-dual.tex`, line 2367). -/
theorem isUnit_one_sub_smul_fdMatrix {N : ℕ} (hN : 1 ≤ N) {Δt Δx τHat Bi φ : ℝ}
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hτ : 0 < τHat) (hBi : 0 ≤ Bi) (hφ : 0 ≤ φ) :
    IsUnit (1 - φ • fdMatrix N Δt Δx τHat Bi) := by
  let A := fdMatrix N Δt Δx τHat Bi
  let M := (1 : Matrix (Fin (2 * N - 1)) (Fin (2 * N - 1)) ℝ) - φ • A
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have hzero : M *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hexpand : fdWeightedInner N τHat (u - v) (M *ᵥ (u - v)) =
      fdWeightedEnergy N τHat (u - v) -
        φ * fdWeightedInner N τHat (u - v) (A *ᵥ (u - v)) := by
    simp only [M, fdWeightedEnergy_apply, fdWeightedInner_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hinner0 : fdWeightedInner N τHat (u - v) (M *ᵥ (u - v)) = 0 := by simp [hzero]
  have hdiss := fdMatrix_dissipative hN hΔt hΔx hτ hBi (u - v)
  have henergy0 : fdWeightedEnergy N τHat (u - v) = 0 :=
    le_antisymm (by nlinarith [hexpand, hinner0, hdiss]) (fdWeightedEnergy_nonneg hτ.le (u - v))
  exact sub_eq_zero.mp ((fdWeightedEnergy_eq_zero_iff hτ (u - v)).mp henergy0)

/-- Equivalence between the implicit matrix step equation (line 2363) and the explicit inverse
update formula `Y^{j+1} = (1 - φ A)⁻¹ (1 + (1 - φ) A) Y^j` (`mcv-dual.tex`, lines 2363, 2367). -/
theorem matrixStep_iff_explicit_update {N : ℕ} (hN : 1 ≤ N) {Δt Δx τHat Bi φ : ℝ}
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hτ : 0 < τHat) (hBi : 0 ≤ Bi) (hφ : 0 ≤ φ)
    (YPrev YNext : Fin (2 * N - 1) → ℝ) :
    let A := fdMatrix N Δt Δx τHat Bi
    YNext = YPrev + A *ᵥ ((1 - φ) • YPrev + φ • YNext) ↔
      YNext = ((1 - φ • A)⁻¹ * (1 + (1 - φ) • A)) *ᵥ YPrev := by
  intro A
  let M := (1 : Matrix (Fin (2 * N - 1)) (Fin (2 * N - 1)) ℝ) - φ • A
  let B := (1 : Matrix (Fin (2 * N - 1)) (Fin (2 * N - 1)) ℝ) + (1 - φ) • A
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_one_sub_smul_fdMatrix hN hΔt hΔx hτ hBi hφ)
  have hlin : YNext = YPrev + A *ᵥ ((1 - φ) • YPrev + φ • YNext) ↔ M *ᵥ YNext = B *ᵥ YPrev := by
    simp only [M, B, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, funext_iff, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hlin]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg (M⁻¹ *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_mulVec] at hmul
  · rw [h, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Exact one-step discrete weighted energy balance decomposing energy change into physical
relaxation/Robin dissipation `2 ⟨YBar, A YBar⟩_W` and scheme-dependent numerical dissipation
`-(2φ - 1) ‖Y^{j+1} - Y^j‖_W²` (`mcv-dual.tex`, lines 2363, 2371–2372). -/
theorem fdWeightedEnergy_step_sub {N : ℕ} (τHat φ : ℝ)
    (A : Matrix (Fin (2 * N - 1)) (Fin (2 * N - 1)) ℝ) (YPrev YNext : Fin (2 * N - 1) → ℝ)
    (hstep : YNext = YPrev + A *ᵥ ((1 - φ) • YPrev + φ • YNext)) :
    let YBar := (1 - φ) • YPrev + φ • YNext
    fdWeightedEnergy N τHat YNext - fdWeightedEnergy N τHat YPrev =
      2 * fdWeightedInner N τHat YBar (A *ᵥ YBar) -
        (2 * φ - 1) * fdWeightedEnergy N τHat (YNext - YPrev) := by
  intro YBar
  have hAY : A *ᵥ YBar = YNext - YPrev := eq_sub_of_add_eq' hstep.symm
  simp only [fdWeightedEnergy_apply, fdWeightedInner_apply, hAY, YBar, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Unconditional one-step discrete energy decay for `φ ≥ 1 / 2`, covering both Crank--Nicolson
(`φ = 1 / 2`) and implicit Euler (`φ = 1`) (`mcv-dual.tex`, lines 2371–2372). -/
theorem fdWeightedEnergy_step_le {N : ℕ} (hN : 1 ≤ N) {Δt Δx τHat Bi φ : ℝ}
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hτ : 0 < τHat) (hBi : 0 ≤ Bi) (hφ : 1 / 2 ≤ φ)
    {YPrev YNext : Fin (2 * N - 1) → ℝ}
    (hstep : YNext = YPrev +
      fdMatrix N Δt Δx τHat Bi *ᵥ ((1 - φ) • YPrev + φ • YNext)) :
    fdWeightedEnergy N τHat YNext ≤ fdWeightedEnergy N τHat YPrev := by
  have hbal := fdWeightedEnergy_step_sub τHat φ (fdMatrix N Δt Δx τHat Bi) YPrev YNext hstep
  dsimp only at hbal
  have hdiss := fdMatrix_dissipative hN hΔt hΔx hτ hBi ((1 - φ) • YPrev + φ • YNext)
  have hnum : 0 ≤ (2 * φ - 1) * fdWeightedEnergy N τHat (YNext - YPrev) :=
    mul_nonneg (by linarith) (fdWeightedEnergy_nonneg hτ.le (YNext - YPrev))
  linarith

/-- Crank--Nicolson (`φ = 1 / 2`) has zero numerical-dissipation term, leaving only physical
relaxation and boundary dissipation (`mcv-dual.tex`, line 2371). -/
theorem fdWeightedEnergy_crankNicolson_sub {N : ℕ} (τHat : ℝ)
    (A : Matrix (Fin (2 * N - 1)) (Fin (2 * N - 1)) ℝ) (YPrev YNext : Fin (2 * N - 1) → ℝ)
    (hstep : YNext = YPrev + A *ᵥ ((1 - (1 / 2 : ℝ)) • YPrev + (1 / 2 : ℝ) • YNext)) :
    let YBar := (1 - (1 / 2 : ℝ)) • YPrev + (1 / 2 : ℝ) • YNext
    fdWeightedEnergy N τHat YNext - fdWeightedEnergy N τHat YPrev =
      2 * fdWeightedInner N τHat YBar (A *ᵥ YBar) := by
  have hbal := fdWeightedEnergy_step_sub τHat (1 / 2 : ℝ) A YPrev YNext hstep
  dsimp only at hbal ⊢; linarith

/-- Implicit Euler (`φ = 1`) contributes strictly negative extra numerical dissipation
`-‖Y^{j+1} - Y^j‖_W²` on every nontrivial step `Y^{j+1} ≠ Y^j`, damping dispersive oscillations
(`mcv-dual.tex`, lines 2371–2372). -/
theorem fdWeightedEnergy_implicitEuler_sub {N : ℕ} (hN : 1 ≤ N) {Δt Δx τHat Bi : ℝ}
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hτ : 0 < τHat) (hBi : 0 ≤ Bi)
    {YPrev YNext : Fin (2 * N - 1) → ℝ}
    (hstep : YNext = YPrev +
      fdMatrix N Δt Δx τHat Bi *ᵥ ((1 - (1 : ℝ)) • YPrev + (1 : ℝ) • YNext)) :
    fdWeightedEnergy N τHat YNext - fdWeightedEnergy N τHat YPrev =
      2 * fdWeightedInner N τHat YNext (fdMatrix N Δt Δx τHat Bi *ᵥ YNext) -
        fdWeightedEnergy N τHat (YNext - YPrev) ∧
      (YNext ≠ YPrev → fdWeightedEnergy N τHat YNext < fdWeightedEnergy N τHat YPrev) := by
  have hbal := fdWeightedEnergy_step_sub τHat (1 : ℝ) (fdMatrix N Δt Δx τHat Bi) YPrev YNext hstep
  dsimp only at hbal
  rw [show (1 - (1 : ℝ)) • YPrev + (1 : ℝ) • YNext = YNext by simp] at hbal
  refine ⟨by linarith, fun hne ↦ ?_⟩
  have hdiss := fdMatrix_dissipative hN hΔt hΔx hτ hBi YNext
  have hpos_ne : fdWeightedEnergy N τHat (YNext - YPrev) ≠ 0 :=
    fun h0 ↦ hne (sub_eq_zero.mp ((fdWeightedEnergy_eq_zero_iff hτ (YNext - YPrev)).mp h0))
  have hpos := lt_of_le_of_ne (fdWeightedEnergy_nonneg hτ.le (YNext - YPrev)) hpos_ne.symm
  linarith

/-- Explicit counterexample to the odd-row `\check{τ}` typo in `mcv-dual.tex`, lines 2348–2359
(rows at lines 2351, 2353, 2355, and 2357): for any `2 ≤ N`, nonzero `Δt`, `Δx`, `τHat`, `τCheck`
with `τCheck ≠ τHat`, and any `φ`, `Bi`, there exist boundary-compatible staggered grid states
`(ϑPrev, ϑNext, χPrev, χNext)` satisfying `eq:MCV-disc-1` and `eq:MCV-disc-2` (`τHat`) whose
packed vectors violate the literal matrix equation when `fdMatrix` uses `τCheck` instead of
`τHat`, and whose weighted inner product fails the physical dissipation law
`fdWeightedInner_fdMatrix_mulVec` under `fdWeight N τHat`. -/
theorem fdMatrix_ctau_mismatch_counterexample {N : ℕ} (hN : 2 ≤ N) {Δt Δx τHat τCheck : ℝ}
    (hΔt : Δt ≠ 0) (hΔx : Δx ≠ 0) (hτHat : τHat ≠ 0) (hτCheck : τCheck ≠ 0)
    (hne : τCheck ≠ τHat) (φ Bi : ℝ) :
    ∃ ϑPrev ϑNext χPrev χNext : ℕ → ℝ,
      χPrev 0 = 0 ∧ χNext 0 = 0 ∧
      χPrev N = ghostFluxValue Bi (ϑPrev (N - 1)) (χPrev (N - 1)) ∧
      χNext N = ghostFluxValue Bi (ϑNext (N - 1)) (χNext (N - 1)) ∧
      (∀ n < N, StaggeredEnergyStep Δt Δx φ ϑPrev ϑNext χPrev χNext n) ∧
      (∀ m, 1 ≤ m → m < N →
        StaggeredFluxStep Δt Δx τHat φ ϑPrev ϑNext χPrev χNext m) ∧
      packFDState N ϑNext χNext =
        packFDState N ϑPrev χPrev +
          fdMatrix N Δt Δx τHat Bi *ᵥ
            ((1 - φ) • packFDState N ϑPrev χPrev + φ • packFDState N ϑNext χNext) ∧
      packFDState N ϑNext χNext ≠
        packFDState N ϑPrev χPrev +
          fdMatrix N Δt Δx τCheck Bi *ᵥ
            ((1 - φ) • packFDState N ϑPrev χPrev + φ • packFDState N ϑNext χNext) ∧
      ∃ z : Fin (2 * N - 1) → ℝ,
        fdWeightedInner N τHat z (fdMatrix N Δt Δx τCheck Bi *ᵥ z) ≠
          -Δt * (∑ m : Fin (N - 1), z ⟨2 * m.1 + 1, by omega⟩ ^ 2) -
            Bi * (Δt / Δx) * z ⟨2 * N - 2, by omega⟩ ^ 2 := by
  let idx1 : Fin (2 * N - 1) := ⟨1, by omega⟩
  let z : Fin (2 * N - 1) → ℝ := fun i ↦ if i = idx1 then 1 else 0
  let step : Fin (2 * N - 1) → ℝ := fdMatrix N Δt Δx τHat Bi *ᵥ z
  let YPrev : Fin (2 * N - 1) → ℝ := z - φ • step
  let YNext : Fin (2 * N - 1) → ℝ := z + (1 - φ) • step
  have hYBar : (1 - φ) • YPrev + φ • YNext = z := by
    ext i
    simp only [YPrev, YNext, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hYStep : YNext = YPrev + fdMatrix N Δt Δx τHat Bi *ᵥ ((1 - φ) • YPrev + φ • YNext) := by
    rw [hYBar]
    ext i
    simp only [YPrev, YNext, step, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hodd_eval : ∀ t : ℝ, (fdMatrix N Δt Δx t Bi *ᵥ z) idx1 = -(Δt / t) := fun t ↦ by
    have hk : 0 + 1 < N := by omega
    have h1 := fdMatrix_mulVec_odd (N := N) (k := 0) hk Δt Δx t Bi z
    have hz0 : z ⟨2 * 0, by omega⟩ = 0 := by simp [z, idx1, Fin.ext_iff]
    have hz2 : z ⟨2 * 0 + 2, by omega⟩ = 0 := by simp [z, idx1, Fin.ext_iff]
    have hz1 : z ⟨2 * 0 + 1, by omega⟩ = 1 := by simp [z, idx1, Fin.ext_iff]
    change (fdMatrix N Δt Δx t Bi *ᵥ z) ⟨2 * 0 + 1, by omega⟩ = -(Δt / t)
    rw [h1, hz0, hz2, hz1]
    ring
  have hdiv_ne : -(Δt / τHat) ≠ -(Δt / τCheck) := by
    intro h
    have hdiv : Δt / τHat = Δt / τCheck := by linarith
    have hmul : Δt * τCheck = Δt * τHat := by
      calc Δt * τCheck = (Δt / τHat) * τHat * τCheck := by field_simp
        _ = (Δt / τCheck) * τHat * τCheck := by rw [hdiv]
        _ = Δt * τHat := by field_simp
    exact hne (mul_left_cancel₀ hΔt hmul)
  have hYNe : YNext ≠
      YPrev + fdMatrix N Δt Δx τCheck Bi *ᵥ ((1 - φ) • YPrev + φ • YNext) := by
    intro h
    have hidx := congrArg (fun v : Fin (2 * N - 1) → ℝ ↦ v idx1) h
    have hidx_eq := congrArg (fun v : Fin (2 * N - 1) → ℝ ↦ v idx1) hYStep
    rw [hYBar] at hidx hidx_eq
    have hleft :
        (fdMatrix N Δt Δx τHat Bi *ᵥ z) idx1 = (fdMatrix N Δt Δx τCheck Bi *ᵥ z) idx1 := by
      have hi1 := hidx_eq.symm.trans hidx
      simp only [Pi.add_apply] at hi1
      linarith
    rw [hodd_eval τHat, hodd_eval τCheck] at hleft
    exact hdiv_ne hleft
  have hinner_lhs : fdWeightedInner N τHat z (fdMatrix N Δt Δx τCheck Bi *ᵥ z) =
      -(τHat * (Δt / τCheck)) := by
    rw [fdWeightedInner_apply]
    have hterm : ∀ i : Fin (2 * N - 1),
        fdWeight N τHat i * z i * (fdMatrix N Δt Δx τCheck Bi *ᵥ z) i =
          if i = idx1 then fdWeight N τHat idx1 * (fdMatrix N Δt Δx τCheck Bi *ᵥ z) idx1
          else 0 := fun i ↦ by
      by_cases hi : i = idx1
      · subst hi; simp [z]
      · simp [z, hi]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hw : fdWeight N τHat idx1 = τHat := by simp [fdWeight_apply, idx1]
    rw [hw, hodd_eval τCheck]
    ring
  have hinner_rhs :
      -Δt * (∑ m : Fin (N - 1), z ⟨2 * m.1 + 1, by omega⟩ ^ 2) -
        Bi * (Δt / Δx) * z ⟨2 * N - 2, by omega⟩ ^ 2 = -Δt := by
    have hsum : ∑ m : Fin (N - 1), z ⟨2 * m.1 + 1, by omega⟩ ^ 2 = 1 := by
      let m0 : Fin (N - 1) := ⟨0, by omega⟩
      have hterm : ∀ m : Fin (N - 1), z ⟨2 * m.1 + 1, by omega⟩ ^ 2 =
          if m = m0 then 1 else 0 := fun m ↦ by
        by_cases hm : m = m0
        · subst hm; simp [z, idx1, m0]
        · have hne_idx : (⟨2 * m.1 + 1, by omega⟩ : Fin (2 * N - 1)) ≠ idx1 := by
            intro heq
            have hv := congrArg Fin.val heq
            dsimp [idx1] at hv
            exact hm (Fin.ext (by dsimp [m0]; omega))
          simp [z, hne_idx, hm]
      simp [hterm]
    have hbnd : (⟨2 * N - 2, by omega⟩ : Fin (2 * N - 1)) ≠ idx1 := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp [idx1] at hv
      omega
    have hzb : z ⟨2 * N - 2, by omega⟩ = 0 := by simp [z, hbnd]
    rw [hsum, hzb]
    ring
  have hinner_ne : fdWeightedInner N τHat z (fdMatrix N Δt Δx τCheck Bi *ᵥ z) ≠
      -Δt * (∑ m : Fin (N - 1), z ⟨2 * m.1 + 1, by omega⟩ ^ 2) -
        Bi * (Δt / Δx) * z ⟨2 * N - 2, by omega⟩ ^ 2 := by
    rw [hinner_lhs, hinner_rhs]
    intro heq
    have hmul : τHat * Δt = Δt * τCheck := by
      calc τHat * Δt = (-(τHat * (Δt / τCheck))) * (-τCheck) := by field_simp
        _ = (-Δt) * (-τCheck) := by rw [heq]
        _ = Δt * τCheck := by ring
    exact hne (mul_left_cancel₀ hΔt (by linarith)).symm
  let ϑPrev : ℕ → ℝ := unpackTemp N YPrev
  let ϑNext : ℕ → ℝ := unpackTemp N YNext
  let χPrev : ℕ → ℝ := unpackFlux N Bi YPrev
  let χNext : ℕ → ℝ := unpackFlux N Bi YNext
  have hχPrev0 : χPrev 0 = 0 := unpackFlux_zero N Bi YPrev
  have hχNext0 : χNext 0 = 0 := unpackFlux_zero N Bi YNext
  have hχPrevN : χPrev N = ghostFluxValue Bi (ϑPrev (N - 1)) (χPrev (N - 1)) :=
    unpackFlux_last (by omega) Bi YPrev
  have hχNextN : χNext N = ghostFluxValue Bi (ϑNext (N - 1)) (χNext (N - 1)) :=
    unpackFlux_last (by omega) Bi YNext
  have hpackPrev : packFDState N ϑPrev χPrev = YPrev := packFDState_unpack N Bi YPrev
  have hpackNext : packFDState N ϑNext χNext = YNext := packFDState_unpack N Bi YNext
  have hpackedEq : packFDState N ϑNext χNext =
      packFDState N ϑPrev χPrev +
        fdMatrix N Δt Δx τHat Bi *ᵥ
          ((1 - φ) • packFDState N ϑPrev χPrev + φ • packFDState N ϑNext χNext) := by
    simpa only [hpackPrev, hpackNext] using hYStep
  have hpackedNe : packFDState N ϑNext χNext ≠
      packFDState N ϑPrev χPrev +
        fdMatrix N Δt Δx τCheck Bi *ᵥ
          ((1 - φ) • packFDState N ϑPrev χPrev + φ • packFDState N ϑNext χNext) := by
    simpa only [hpackPrev, hpackNext] using hYNe
  have hsteps :=
    (staggeredStep_iff_matrixEq (by omega) hΔt hΔx hτHat ϑPrev ϑNext χPrev χNext
      hχPrev0 hχNext0 hχPrevN hχNextN).mpr hpackedEq
  exact ⟨ϑPrev, ϑNext, χPrev, χNext, hχPrev0, hχNext0, hχPrevN, hχNextN,
    hsteps.1, hsteps.2, hpackedEq, hpackedNe, z, hinner_ne⟩

/-- Parameter-free explicit counterexample to the odd-row `\check{τ}` typo at `mcv-dual.tex`,
lines 2351, 2353, 2355, and 2357: `N = 2`, `Δt = 1`, `Δx = 1`, `τHat = 1`, `τCheck = 10`
(reflecting `t_p ≪ X² / a`, i.e., `\check{τ} = τ / t_p ≠ \hat{τ}`), `φ = 1`, `Bi = 1 / 5`. -/
theorem fdMatrix_ctau_mismatch_explicit :
    ∃ ϑPrev ϑNext χPrev χNext : ℕ → ℝ,
      χPrev 0 = 0 ∧ χNext 0 = 0 ∧
      χPrev 2 = ghostFluxValue (1 / 5) (ϑPrev 1) (χPrev 1) ∧
      χNext 2 = ghostFluxValue (1 / 5) (ϑNext 1) (χNext 1) ∧
      (∀ n < 2, StaggeredEnergyStep 1 1 1 ϑPrev ϑNext χPrev χNext n) ∧
      (∀ m, 1 ≤ m → m < 2 →
        StaggeredFluxStep 1 1 1 1 ϑPrev ϑNext χPrev χNext m) ∧
      packFDState 2 ϑNext χNext =
        packFDState 2 ϑPrev χPrev +
          fdMatrix 2 1 1 1 (1 / 5) *ᵥ
            ((1 - (1 : ℝ)) • packFDState 2 ϑPrev χPrev +
              (1 : ℝ) • packFDState 2 ϑNext χNext) ∧
      packFDState 2 ϑNext χNext ≠
        packFDState 2 ϑPrev χPrev +
          fdMatrix 2 1 1 10 (1 / 5) *ᵥ
            ((1 - (1 : ℝ)) • packFDState 2 ϑPrev χPrev +
              (1 : ℝ) • packFDState 2 ϑNext χNext) ∧
      ∃ z : Fin (2 * 2 - 1) → ℝ,
        fdWeightedInner 2 1 z (fdMatrix 2 1 1 10 (1 / 5) *ᵥ z) ≠
          -(1 : ℝ) * (∑ m : Fin (2 - 1), z ⟨2 * m.1 + 1, by omega⟩ ^ 2) -
            (1 / 5 : ℝ) * ((1 : ℝ) / 1) * z ⟨2 * 2 - 2, by omega⟩ ^ 2 := by
  simpa using fdMatrix_ctau_mismatch_counterexample (N := 2) le_rfl (Δt := 1) (Δx := 1)
    (τHat := 1) (τCheck := 10) one_ne_zero one_ne_zero one_ne_zero (by linarith) (by linarith)
    1 (1 / 5)

end Papers.arxiv_2608_13164

end
