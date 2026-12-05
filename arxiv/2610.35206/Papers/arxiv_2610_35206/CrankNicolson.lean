module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Molinari, Brian Block, Stephanie
   Stockar, Simona Sacone, "A PDE-Based Model of Runner Flow in Mass Participation Events",
   arXiv:2610.35206, https://arxiv.org/abs/2610.35206. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Matrix.Basic

import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Crank–Nicolson Discretization of the 1D Convection–Diffusion Runner Flow Model

Formalization of Section 2 (`\label{sec:model}`, lines 133–182, equations (12)–(18) and the
assembled tridiagonal linear system) of Molinari, Block, Stockar, and Sacone,
"A PDE-Based Model of Runner Flow in Mass Participation Events" (`arXiv:2610.35206`).

## Main declarations

- **Grid & interior Crank–Nicolson operators**: `spatialStep`, `gridNode`, `cnMidpoint`,
  `cnInteriorFirstDiff`, `cnInteriorSecondDiff`, `IsCrankNicolsonInteriorAt`, and
  `cnInterior_truncation_bound`.
- **Boundary Taylor approximations & updates**: `inletGhostFirstDeriv`, `inletGhostSecondDeriv`,
  `inletGhostSecondDeriv_taylor_bound`, `IsCrankNicolsonInlet`,
  `isCrankNicolsonInlet_iff_ghost_pde`, `outletGhostSecondDeriv`,
  `outletGhostSecondDeriv_taylor_bound`, `IsCrankNicolsonOutlet`,
  `isCrankNicolsonOutlet_iff_ghost_pde`, and `IsCrankNicolsonStep`.
- **Tridiagonal matrix system & well-posedness**: `cnLhsMatrix`, `cnRhsMatrix`, `cnLoadVec`,
  `cnLhsMatrix_isTridiagonal`, `isCrankNicolsonStep_iff_mulVec`, `cnLhsMatrix_strictDiagDominant`,
  `isUnit_of_strictDiagDominant`, `isUnit_cnLhsMatrix`, `existsUnique_cnStep`,
  `cnStep_const_steady`, `cnStep_nonneg_of_cfl`, and the concrete `N = 2` witness
  `cnStep_two_witness`.

## Source correspondence

- Lines 133–149, Eq (12)–(14): `spatialStep`, `gridNode`, `cnMidpoint`, `cnInteriorFirstDiff`,
  `cnInteriorSecondDiff`, `IsCrankNicolsonInteriorAt`, `cnInterior_truncation_bound`.
- Lines 151–171, Eq (15)–(17): `inletGhostFirstDeriv`, `inletGhostSecondDeriv`,
  `inletGhostSecondDeriv_taylor_bound`, `IsCrankNicolsonInlet`,
  `isCrankNicolsonInlet_iff_ghost_pde`.
- Lines 172–179, Eq (18): `outletGhostSecondDeriv`, `outletGhostSecondDeriv_taylor_bound`,
  `IsCrankNicolsonOutlet`, `isCrankNicolsonOutlet_iff_ghost_pde`.
- Line 181 (tridiagonal system & solution): `IsCrankNicolsonStep`, `cnLhsMatrix`, `cnRhsMatrix`,
  `cnLoadVec`, `cnLhsMatrix_isTridiagonal`, `isCrankNicolsonStep_iff_mulVec`,
  `cnLhsMatrix_strictDiagDominant`, `isUnit_of_strictDiagDominant`, `isUnit_cnLhsMatrix`,
  `existsUnique_cnStep`, `cnStep_const_steady`, `cnStep_nonneg_of_cfl`.

## Formalization Notes

In `root.tex` (Section 2, lines 151–180):
1. **Eq (16)** (lines 157–161) prints `\varrho(1, \tau)` instead of `\varrho(\Delta\chi, \tau)` in
   the second term and `2 / \Delta\chi^2` instead of `2 / (\Delta\chi \delta(0))` multiplying
   `\zeta(\tau)`. Verified by `inletGhostSecondDeriv_taylor_bound` and
   `source_eq16_counterexample`.
2. **Eq (17)** (lines 163–171) omits the minus sign on the spatial operator in the explicit
   `\varrho(0, \tau)` coefficient, negates the explicit `\varrho(\Delta\chi, \tau)` term, uses
   `\delta(\Delta\chi)` instead of `\delta(0)` on the superdiagonal (and writes `t` for `\tau` on
   the explicit `\varrho(\Delta\chi, \tau)` and `\zeta(\tau)` arguments), and uses `\zeta(\tau)`
   with incorrect coefficient `2\delta(0)/\Delta\chi^2 + \omega(0)/\delta(0)` instead of
   `\frac{1}{2}(\zeta(\tau) + \zeta(\tau + \Delta\tau))` with
   `1/\Delta\chi + \omega(0)/(2\delta(0))`. Verified by `isCrankNicolsonInlet_iff_ghost_pde` and
   `source_eq17_counterexample`.
3. **Eq (18)** (lines 173–179) writes `-\delta(1)/\Delta\chi^2` instead of `+\delta(1)/\Delta\chi^2`
   on the explicit `\varrho(1 - \Delta\chi, \tau)` term on the right-hand side. Verified by
   `isCrankNicolsonOutlet_iff_ghost_pde` and `source_eq18_counterexample`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2610_35206

/-! ### 1. Spatial Grid and Crank–Nicolson Interior Operators -/

section GridAndInterior

/-- Uniform spatial mesh size `1 / N` on the dimensionless course `[0, 1]`. -/
noncomputable def spatialStep (N : ℕ) : ℝ := 1 / (N : ℝ)

lemma spatialStep_def (N : ℕ) : spatialStep N = 1 / (N : ℝ) := rfl

/-- Positivity of the spatial step `spatialStep N` for `0 < N`. -/
lemma spatialStep_pos {N : ℕ} (hN : 0 < N) : 0 < spatialStep N := by
  rw [spatialStep_def]; positivity

/-- Nonvanishing of the spatial step `spatialStep N` for `0 < N`. -/
lemma spatialStep_ne_zero {N : ℕ} (hN : 0 < N) : spatialStep N ≠ 0 :=
  (spatialStep_pos hN).ne'

/-- Spatial grid node `i / N` on `[0, 1]` for `i : Fin (N + 1)`. -/
noncomputable def gridNode (N : ℕ) (i : Fin (N + 1)) : ℝ := (i : ℝ) / (N : ℝ)

lemma gridNode_def (N : ℕ) (i : Fin (N + 1)) : gridNode N i = (i : ℝ) / (N : ℝ) := rfl

@[simp, grind =]
lemma gridNode_zero (N : ℕ) : gridNode N 0 = 0 := by simp [gridNode_def]

@[simp, grind =]
lemma gridNode_last {N : ℕ} (hN : 0 < N) : gridNode N ⟨N, Nat.lt_succ_self N⟩ = 1 := by
  rw [gridNode_def]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [hN0]

/-- Every grid node `gridNode N i` lies in `[0, 1]` when `0 < N`. -/
lemma gridNode_mem_Icc {N : ℕ} (hN : 0 < N) (i : Fin (N + 1)) :
    gridNode N i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [gridNode_def, Set.mem_Icc]
  have hi : (i : ℝ) ≤ N := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact ⟨by positivity, (div_le_one hN_pos).mpr hi⟩

/-- Stepping forward by one grid index adds `spatialStep N`. -/
lemma gridNode_add_step {N i : ℕ} (hi : i + 1 ≤ N) :
    gridNode N ⟨i + 1, by omega⟩ = gridNode N ⟨i, by omega⟩ + spatialStep N := by
  simp only [gridNode_def, spatialStep_def, Nat.cast_add, Nat.cast_one]; ring

/-- Stepping backward by one grid index subtracts `spatialStep N`. -/
lemma gridNode_sub_step {N i : ℕ} (hi₁ : 0 < i) (hi₂ : i ≤ N) :
    gridNode N ⟨i - 1, by omega⟩ = gridNode N ⟨i, by omega⟩ - spatialStep N := by
  simp only [gridNode_def, spatialStep_def, Nat.cast_sub hi₁, Nat.cast_one]; ring

/-- Crank–Nicolson temporal midpoint average `(1 / 2) * (uCurr + uNext)` evaluated via
`NumericalAnalysis.thetaWeight 0`. -/
noncomputable def cnMidpoint {N : ℕ} (uCurr uNext : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun i ↦ NumericalAnalysis.thetaWeight 0 uCurr uNext i

lemma cnMidpoint_def {N : ℕ} (uCurr uNext : Fin (N + 1) → ℝ) :
    cnMidpoint uCurr uNext = fun i ↦ NumericalAnalysis.thetaWeight 0 uCurr uNext i := rfl

@[simp, grind =]
lemma cnMidpoint_apply {N : ℕ} (uCurr uNext : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    cnMidpoint uCurr uNext i = (1 / 2 : ℝ) * (uCurr i + uNext i) := by simp [cnMidpoint]

/-- Centered first-order spatial difference `(u_{i+1} - u_{i-1}) / (2 dx)` at an interior node. -/
noncomputable def cnInteriorFirstDiff {N : ℕ} (dx : ℝ) (u : Fin (N + 1) → ℝ) (i : ℕ)
    (hi₁ : 0 < i) (hi₂ : i < N) : ℝ :=
  (u ⟨i + 1, Nat.succ_lt_succ hi₂⟩ -
      u ⟨i - 1, Nat.lt_succ_of_lt ((Nat.sub_lt hi₁ Nat.one_pos).trans hi₂)⟩) /
    (2 * dx)

lemma cnInteriorFirstDiff_def {N : ℕ} (dx : ℝ) (u : Fin (N + 1) → ℝ) (i : ℕ)
    (hi₁ : 0 < i) (hi₂ : i < N) :
    cnInteriorFirstDiff dx u i hi₁ hi₂ =
      (u ⟨i + 1, by omega⟩ - u ⟨i - 1, by omega⟩) / (2 * dx) := rfl

/-- Centered second-order spatial difference `(u_{i+1} - 2 u_i + u_{i-1}) / dx ^ 2` at an
interior node. -/
noncomputable def cnInteriorSecondDiff {N : ℕ} (dx : ℝ) (u : Fin (N + 1) → ℝ) (i : ℕ)
    (hi₁ : 0 < i) (hi₂ : i < N) : ℝ :=
  (u ⟨i + 1, Nat.succ_lt_succ hi₂⟩ - 2 * u ⟨i, Nat.lt_succ_of_lt hi₂⟩ +
      u ⟨i - 1, Nat.lt_succ_of_lt ((Nat.sub_lt hi₁ Nat.one_pos).trans hi₂)⟩) /
    dx ^ 2

lemma cnInteriorSecondDiff_def {N : ℕ} (dx : ℝ) (u : Fin (N + 1) → ℝ) (i : ℕ)
    (hi₁ : 0 < i) (hi₂ : i < N) :
    cnInteriorSecondDiff dx u i hi₁ hi₂ =
      (u ⟨i + 1, by omega⟩ - 2 * u ⟨i, by omega⟩ + u ⟨i - 1, by omega⟩) / dx ^ 2 := rfl

/-- Linearity of `cnInteriorFirstDiff` under the Crank–Nicolson midpoint average `cnMidpoint`. -/
lemma cnInteriorFirstDiff_cnMidpoint {N : ℕ} (dx : ℝ) (uCurr uNext : Fin (N + 1) → ℝ) (i : ℕ)
    (hi₁ : 0 < i) (hi₂ : i < N) :
    cnInteriorFirstDiff dx (cnMidpoint uCurr uNext) i hi₁ hi₂ =
      (1 / 2 : ℝ) * (cnInteriorFirstDiff dx uCurr i hi₁ hi₂ +
        cnInteriorFirstDiff dx uNext i hi₁ hi₂) := by
  simp only [cnInteriorFirstDiff_def, cnMidpoint_apply]; ring

/-- Linearity of `cnInteriorSecondDiff` under the Crank–Nicolson midpoint average `cnMidpoint`. -/
lemma cnInteriorSecondDiff_cnMidpoint {N : ℕ} (dx : ℝ) (uCurr uNext : Fin (N + 1) → ℝ) (i : ℕ)
    (hi₁ : 0 < i) (hi₂ : i < N) :
    cnInteriorSecondDiff dx (cnMidpoint uCurr uNext) i hi₁ hi₂ =
      (1 / 2 : ℝ) * (cnInteriorSecondDiff dx uCurr i hi₁ hi₂ +
        cnInteriorSecondDiff dx uNext i hi₁ hi₂) := by
  simp only [cnInteriorSecondDiff_def, cnMidpoint_apply]; ring

/-- Crank–Nicolson interior discretization equation at interior spatial index `i` (`0 < i < N`).
-/
def IsCrankNicolsonInteriorAt (N : ℕ) (dt : ℝ) (δ ω : Fin (N + 1) → ℝ)
    (uCurr uNext : Fin (N + 1) → ℝ) (i : ℕ) (hi₁ : 0 < i) (hi₂ : i < N) : Prop :=
  (uNext ⟨i, by omega⟩ - uCurr ⟨i, by omega⟩) / dt =
    δ ⟨i, by omega⟩ * cnInteriorSecondDiff (spatialStep N) (cnMidpoint uCurr uNext) i hi₁ hi₂ -
      ω ⟨i, by omega⟩ * cnInteriorFirstDiff (spatialStep N) (cnMidpoint uCurr uNext) i hi₁ hi₂

lemma isCrankNicolsonInteriorAt_def (N : ℕ) (dt : ℝ) (δ ω : Fin (N + 1) → ℝ)
    (uCurr uNext : Fin (N + 1) → ℝ) (i : ℕ) (hi₁ : 0 < i) (hi₂ : i < N) :
    IsCrankNicolsonInteriorAt N dt δ ω uCurr uNext i hi₁ hi₂ ↔
      (uNext ⟨i, by omega⟩ - uCurr ⟨i, by omega⟩) / dt =
        δ ⟨i, by omega⟩ *
            cnInteriorSecondDiff (spatialStep N) (cnMidpoint uCurr uNext) i hi₁ hi₂ -
          ω ⟨i, by omega⟩ *
            cnInteriorFirstDiff (spatialStep N) (cnMidpoint uCurr uNext) i hi₁ hi₂ :=
  Iff.rfl

private lemma taylorWithinEval_two_at_center {f : ℝ → ℝ} {a x : ℝ} (hx : a ≠ x)
    (hf : ContDiffAt ℝ 3 f a) :
    taylorWithinEval f 2 (Set.uIcc a x) a x =
      f a + deriv f a * (x - a) + (1 / 2 : ℝ) * iteratedDeriv 2 f a * (x - a) ^ 2 := by
  have hu : UniqueDiffOn ℝ (Set.uIcc a x) := uniqueDiffOn_uIcc hx
  have hmem : a ∈ Set.uIcc a x := Set.left_mem_uIcc
  have hid : ∀ k ≤ 2, iteratedDerivWithin k f (Set.uIcc a x) a = iteratedDeriv k f a := by
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv hu (hf.of_le (by exact_mod_cast Nat.le_succ_of_le hk))
        hmem]
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  simp only [smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, inv_one, mul_one,
    hid 0 (by omega), hid 1 (by omega), hid 2 (by omega), iteratedDeriv_zero, iteratedDeriv_one]
  norm_num [Nat.factorial]
  ring

private lemma centeredFirstDiff_sub_deriv_le {f : ℝ → ℝ} {a h M₃ : ℝ} (hh : 0 < h)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (a - h) (a + h)))
    (hM : ∀ t ∈ Set.Icc (a - h) (a + h), |iteratedDeriv 3 f t| ≤ M₃) :
    |(f (a + h) - f (a - h)) / (2 * h) - deriv f a| ≤ (M₃ / 6) * h ^ 2 := by
  have hfa : ContDiffAt ℝ 3 f a :=
    hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have hsub_p : Set.uIcc a (a + h) ⊆ Set.Icc (a - h) (a + h) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc (by linarith) le_rfl
  have hsub_m : Set.uIcc a (a - h) ⊆ Set.Icc (a - h) (a + h) := by
    rw [Set.uIcc_of_ge (by linarith)]
    exact Set.Icc_subset_Icc le_rfl (by linarith)
  have hne_p : a ≠ a + h := by linarith
  have hne_m : a ≠ a - h := by linarith
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne_p (hf.mono hsub_p)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne_m (hf.mono hsub_m)
  rw [taylorWithinEval_two_at_center hne_p hfa] at hξ₁
  rw [taylorWithinEval_two_at_center hne_m hfa] at hξ₂
  have hξ₁_bound : |iteratedDeriv 3 f ξ₁| ≤ M₃ :=
    hM ξ₁ (hsub_p (Set.Ioo_subset_Icc_self hξ₁_mem))
  have hξ₂_bound : |iteratedDeriv 3 f ξ₂| ≤ M₃ :=
    hM ξ₂ (hsub_m (Set.Ioo_subset_Icc_self hξ₂_mem))
  have hfac : ((2 + 1 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  have hrem1 :
      f (a + h) - (f a + deriv f a * h + (1 / 2 : ℝ) * iteratedDeriv 2 f a * h ^ 2) =
        iteratedDeriv 3 f ξ₁ * h ^ 3 / 6 := by
    simpa only [add_sub_cancel_left, hfac] using hξ₁
  have hrem2 :
      f (a - h) - (f a - deriv f a * h + (1 / 2 : ℝ) * iteratedDeriv 2 f a * h ^ 2) =
        -(iteratedDeriv 3 f ξ₂ * h ^ 3 / 6) := by
    have hsub : (a - h) - a = -h := by ring
    rw [hsub] at hξ₂
    calc f (a - h) - (f a - deriv f a * h + (1 / 2 : ℝ) * iteratedDeriv 2 f a * h ^ 2)
        = f (a - h) -
            (f a + deriv f a * (-h) + (1 / 2 : ℝ) * iteratedDeriv 2 f a * (-h) ^ 2) := by ring
      _ = iteratedDeriv 3 f ξ₂ * (-h) ^ (2 + 1) / ((2 + 1 : ℕ).factorial : ℝ) := hξ₂
      _ = -(iteratedDeriv 3 f ξ₂ * h ^ 3 / 6) := by rw [hfac]; ring
  have hdiff_eq :
      (f (a + h) - f (a - h)) / (2 * h) - deriv f a =
        (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) * h ^ 2 / 12 := by
    have hsub : f (a + h) - f (a - h) - 2 * h * deriv f a =
        (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) * h ^ 3 / 6 := by
      linarith
    have hh_ne : h ≠ 0 := hh.ne'
    field_simp
    linarith
  rw [hdiff_eq, abs_div, abs_mul, abs_pow, abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  calc |iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂| * h ^ 2 / 12
      ≤ (|iteratedDeriv 3 f ξ₁| + |iteratedDeriv 3 f ξ₂|) * h ^ 2 / 12 := by
        gcongr
        exact abs_add_le _ _
    _ ≤ (M₃ + M₃) * h ^ 2 / 12 := by gcongr
    _ = (M₃ / 6) * h ^ 2 := by ring

private lemma midpoint_error_combine {d₀ d₁ a₀ a₁ am εx εt : ℝ}
    (h₀ : |d₀ - a₀| ≤ εx) (h₁ : |d₁ - a₁| ≤ εx)
    (ht : |(1 / 2 : ℝ) * (a₀ + a₁) - am| ≤ εt) :
    |(1 / 2 : ℝ) * (d₀ + d₁) - am| ≤ εt + εx := by
  have h1 := abs_add_le ((1 / 2 : ℝ) * ((d₀ - a₀) + (d₁ - a₁))) ((1 / 2 : ℝ) * (a₀ + a₁) - am)
  have h2 : |(1 / 2 : ℝ) * ((d₀ - a₀) + (d₁ - a₁))| ≤ εx := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h3 := abs_add_le (d₀ - a₀) (d₁ - a₁)
    linarith
  have heq : (1 / 2 : ℝ) * (d₀ + d₁) - am =
      (1 / 2 : ℝ) * ((d₀ - a₀) + (d₁ - a₁)) + ((1 / 2 : ℝ) * (a₀ + a₁) - am) := by ring
  rw [heq]; linarith

/-- **Second-order space–time truncation error bound for the Crank–Nicolson interior stencil**:
for a smooth space–time profile `ϱ χ τ` satisfying `C³` temporal regularity at `x = gridNode N i`
on `[τ, τ + dt]`, `C⁴` spatial regularity on `[x - dx, x + dx]` at `τ` and `τ + dt`, and `C²`
temporal regularity of `∂_χ ϱ(x, ·)` and `∂_χ² ϱ(x, ·)` on `[τ, τ + dt]`, the discrete
Crank–Nicolson residual approximates the continuous PDE residual at `(x, τ + dt / 2)` with explicit
`O(dt ^ 2 + dx ^ 2)` bound. -/
theorem cnInterior_truncation_bound {N : ℕ} (i : ℕ) (hi₁ : 0 < i) (hi₂ : i < N)
    {τ dt Mt Mx3 Mx4 Mxtt Mxxtt : ℝ} (hdt : 0 < dt)
    (δ ω : Fin (N + 1) → ℝ) (ϱ : ℝ → ℝ → ℝ)
    (ht_x : ContDiffOn ℝ 3 (fun s ↦ ϱ (gridNode N ⟨i, by omega⟩) s) (Set.Icc τ (τ + dt)))
    (hMt : ∀ s ∈ Set.Icc τ (τ + dt),
      |iteratedDeriv 3 (fun s' ↦ ϱ (gridNode N ⟨i, by omega⟩) s') s| ≤ Mt)
    (hx_t0 : ContDiffOn ℝ 4 (fun y ↦ ϱ y τ)
      (Set.Icc (gridNode N ⟨i, by omega⟩ - spatialStep N)
        (gridNode N ⟨i, by omega⟩ + spatialStep N)))
    (hx_t1 : ContDiffOn ℝ 4 (fun y ↦ ϱ y (τ + dt))
      (Set.Icc (gridNode N ⟨i, by omega⟩ - spatialStep N)
        (gridNode N ⟨i, by omega⟩ + spatialStep N)))
    (hMx3 : ∀ t ∈ ({τ, τ + dt} : Set ℝ),
      ∀ y ∈ Set.Icc (gridNode N ⟨i, by omega⟩ - spatialStep N)
        (gridNode N ⟨i, by omega⟩ + spatialStep N),
      |iteratedDeriv 3 (fun y' ↦ ϱ y' t) y| ≤ Mx3)
    (hMx4 : ∀ t ∈ ({τ, τ + dt} : Set ℝ),
      ∀ y ∈ Set.Icc (gridNode N ⟨i, by omega⟩ - spatialStep N)
        (gridNode N ⟨i, by omega⟩ + spatialStep N),
      |iteratedDeriv 4 (fun y' ↦ ϱ y' t) y| ≤ Mx4)
    (ht_dx : ContDiffOn ℝ 2 (fun s ↦ deriv (fun y ↦ ϱ y s) (gridNode N ⟨i, by omega⟩))
      (Set.Icc τ (τ + dt)))
    (hMxtt : ∀ s ∈ Set.Icc τ (τ + dt),
      |iteratedDeriv 2 (fun s' ↦ deriv (fun y ↦ ϱ y s') (gridNode N ⟨i, by omega⟩)) s| ≤ Mxtt)
    (ht_dxx : ContDiffOn ℝ 2
      (fun s ↦ iteratedDeriv 2 (fun y ↦ ϱ y s) (gridNode N ⟨i, by omega⟩)) (Set.Icc τ (τ + dt)))
    (hMxxtt : ∀ s ∈ Set.Icc τ (τ + dt),
      |iteratedDeriv 2
        (fun s' ↦ iteratedDeriv 2 (fun y ↦ ϱ y s') (gridNode N ⟨i, by omega⟩)) s| ≤ Mxxtt) :
    let dx := spatialStep N
    let x := gridNode N ⟨i, by omega⟩
    let tMid := τ + dt / 2
    let uCurr : Fin (N + 1) → ℝ := fun j ↦ ϱ (gridNode N j) τ
    let uNext : Fin (N + 1) → ℝ := fun j ↦ ϱ (gridNode N j) (τ + dt)
    |((uNext ⟨i, by omega⟩ - uCurr ⟨i, by omega⟩) / dt -
        (δ ⟨i, by omega⟩ * cnInteriorSecondDiff dx (cnMidpoint uCurr uNext) i hi₁ hi₂ -
          ω ⟨i, by omega⟩ * cnInteriorFirstDiff dx (cnMidpoint uCurr uNext) i hi₁ hi₂)) -
        (deriv (fun s ↦ ϱ x s) tMid -
          (δ ⟨i, by omega⟩ * iteratedDeriv 2 (fun y ↦ ϱ y tMid) x -
            ω ⟨i, by omega⟩ * deriv (fun y ↦ ϱ y tMid) x))| ≤
      ((1 / 24 : ℝ) * Mt + |δ ⟨i, by omega⟩| * (Mxxtt / 8) +
          |ω ⟨i, by omega⟩| * (Mxtt / 8)) * dt ^ 2 +
        (|δ ⟨i, by omega⟩| * (Mx4 / 12) + |ω ⟨i, by omega⟩| * (Mx3 / 6)) * dx ^ 2 := by
  intro dx x tMid uCurr uNext
  have hN : 0 < N := by omega
  have hdx : 0 < dx := spatialStep_pos hN
  have hxp : gridNode N ⟨i + 1, by omega⟩ = x + dx := gridNode_add_step (by omega)
  have hxm : gridNode N ⟨i - 1, by omega⟩ = x - dx := gridNode_sub_step hi₁ (by omega)
  have hDt :
      |(uNext ⟨i, by omega⟩ - uCurr ⟨i, by omega⟩) / dt - deriv (fun s ↦ ϱ x s) tMid| ≤
        (1 / 24 : ℝ) * Mt * dt ^ 2 := by
    simpa [uCurr, uNext, tMid] using
      NumericalAnalysis.abs_diffQuot_sub_deriv_crankNicolson_le hdt ht_x hMt
  have hDxx0 :
      |cnInteriorSecondDiff dx uCurr i hi₁ hi₂ - iteratedDeriv 2 (fun y ↦ ϱ y τ) x| ≤
        (Mx4 / 12) * dx ^ 2 := by
    rw [cnInteriorSecondDiff_def]; simp only [uCurr, hxp, hxm]
    exact NumericalAnalysis.centeredSecondDiff_sub_iteratedDeriv_two_le hdx hx_t0
      (hMx4 τ (Set.mem_insert _ _))
  have hDxx1 :
      |cnInteriorSecondDiff dx uNext i hi₁ hi₂ - iteratedDeriv 2 (fun y ↦ ϱ y (τ + dt)) x| ≤
        (Mx4 / 12) * dx ^ 2 := by
    rw [cnInteriorSecondDiff_def]; simp only [uNext, hxp, hxm]
    exact NumericalAnalysis.centeredSecondDiff_sub_iteratedDeriv_two_le hdx hx_t1
      (hMx4 (τ + dt) (Set.mem_insert_of_mem _ rfl))
  have hDxx_time :
      |(1 / 2 : ℝ) * (iteratedDeriv 2 (fun y ↦ ϱ y τ) x +
          iteratedDeriv 2 (fun y ↦ ϱ y (τ + dt)) x) -
          iteratedDeriv 2 (fun y ↦ ϱ y tMid) x| ≤
        (Mxxtt / 8) * dt ^ 2 := by
    have htw := NumericalAnalysis.abs_thetaWeight_sub_eval_le (n := 0)
      (θ := (0 : ℝ)) ⟨by norm_num, by norm_num⟩ hdt.le
      (by simpa [x] using ht_dxx) (by simpa [x] using hMxxtt)
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul,
      NumericalAnalysis.thetaWeight_zero, NumericalAnalysis.thetaTime_zero, smul_eq_mul,
      sq, zero_mul, sub_zero] at htw
    linarith [htw]
  have hDxx :
      |cnInteriorSecondDiff dx (cnMidpoint uCurr uNext) i hi₁ hi₂ -
          iteratedDeriv 2 (fun y ↦ ϱ y tMid) x| ≤
        (Mxxtt / 8) * dt ^ 2 + (Mx4 / 12) * dx ^ 2 := by
    rw [cnInteriorSecondDiff_cnMidpoint]
    exact midpoint_error_combine hDxx0 hDxx1 hDxx_time
  have hDx0 :
      |cnInteriorFirstDiff dx uCurr i hi₁ hi₂ - deriv (fun y ↦ ϱ y τ) x| ≤
        (Mx3 / 6) * dx ^ 2 := by
    rw [cnInteriorFirstDiff_def]; simp only [uCurr, hxp, hxm]
    exact centeredFirstDiff_sub_deriv_le hdx (hx_t0.of_le (by norm_num))
      (hMx3 τ (Set.mem_insert _ _))
  have hDx1 :
      |cnInteriorFirstDiff dx uNext i hi₁ hi₂ - deriv (fun y ↦ ϱ y (τ + dt)) x| ≤
        (Mx3 / 6) * dx ^ 2 := by
    rw [cnInteriorFirstDiff_def]; simp only [uNext, hxp, hxm]
    exact centeredFirstDiff_sub_deriv_le hdx (hx_t1.of_le (by norm_num))
      (hMx3 (τ + dt) (Set.mem_insert_of_mem _ rfl))
  have hDx_time :
      |(1 / 2 : ℝ) * (deriv (fun y ↦ ϱ y τ) x + deriv (fun y ↦ ϱ y (τ + dt)) x) -
          deriv (fun y ↦ ϱ y tMid) x| ≤
        (Mxtt / 8) * dt ^ 2 := by
    have htw := NumericalAnalysis.abs_thetaWeight_sub_eval_le (n := 0)
      (θ := (0 : ℝ)) ⟨by norm_num, by norm_num⟩ hdt.le
      (by simpa [x] using ht_dx) (by simpa [x] using hMxtt)
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul,
      NumericalAnalysis.thetaWeight_zero, NumericalAnalysis.thetaTime_zero, smul_eq_mul,
      sq, zero_mul, sub_zero] at htw
    linarith [htw]
  have hDx :
      |cnInteriorFirstDiff dx (cnMidpoint uCurr uNext) i hi₁ hi₂ -
          deriv (fun y ↦ ϱ y tMid) x| ≤
        (Mxtt / 8) * dt ^ 2 + (Mx3 / 6) * dx ^ 2 := by
    rw [cnInteriorFirstDiff_cnMidpoint]
    exact midpoint_error_combine hDx0 hDx1 hDx_time
  have hrearrange :
      ((uNext ⟨i, by omega⟩ - uCurr ⟨i, by omega⟩) / dt -
          (δ ⟨i, by omega⟩ * cnInteriorSecondDiff dx (cnMidpoint uCurr uNext) i hi₁ hi₂ -
            ω ⟨i, by omega⟩ * cnInteriorFirstDiff dx (cnMidpoint uCurr uNext) i hi₁ hi₂)) -
        (deriv (fun s ↦ ϱ x s) tMid -
          (δ ⟨i, by omega⟩ * iteratedDeriv 2 (fun y ↦ ϱ y tMid) x -
            ω ⟨i, by omega⟩ * deriv (fun y ↦ ϱ y tMid) x)) =
      ((uNext ⟨i, by omega⟩ - uCurr ⟨i, by omega⟩) / dt - deriv (fun s ↦ ϱ x s) tMid) +
        (-δ ⟨i, by omega⟩ * (cnInteriorSecondDiff dx (cnMidpoint uCurr uNext) i hi₁ hi₂ -
            iteratedDeriv 2 (fun y ↦ ϱ y tMid) x) +
          ω ⟨i, by omega⟩ * (cnInteriorFirstDiff dx (cnMidpoint uCurr uNext) i hi₁ hi₂ -
            deriv (fun y ↦ ϱ y tMid) x)) := by ring
  rw [hrearrange]
  have htri1 := abs_add_le
    ((uNext ⟨i, by omega⟩ - uCurr ⟨i, by omega⟩) / dt - deriv (fun s ↦ ϱ x s) tMid)
    (-δ ⟨i, by omega⟩ * (cnInteriorSecondDiff dx (cnMidpoint uCurr uNext) i hi₁ hi₂ -
        iteratedDeriv 2 (fun y ↦ ϱ y tMid) x) +
      ω ⟨i, by omega⟩ * (cnInteriorFirstDiff dx (cnMidpoint uCurr uNext) i hi₁ hi₂ -
        deriv (fun y ↦ ϱ y tMid) x))
  have htri2 := abs_add_le
    (-δ ⟨i, by omega⟩ * (cnInteriorSecondDiff dx (cnMidpoint uCurr uNext) i hi₁ hi₂ -
        iteratedDeriv 2 (fun y ↦ ϱ y tMid) x))
    (ω ⟨i, by omega⟩ * (cnInteriorFirstDiff dx (cnMidpoint uCurr uNext) i hi₁ hi₂ -
        deriv (fun y ↦ ϱ y tMid) x))
  rw [abs_mul, abs_neg, abs_mul] at htri2
  have hmul1 := mul_le_mul_of_nonneg_left hDxx (abs_nonneg (δ ⟨i, by omega⟩))
  have hmul2 := mul_le_mul_of_nonneg_left hDx (abs_nonneg (ω ⟨i, by omega⟩))
  linarith

end GridAndInterior

/-! ### 2. Repaired Boundary Taylor Expansions and Crank–Nicolson Updates -/

section BoundaryUpdates

/-- Inlet boundary first spatial derivative recovered from the Robin flux condition
`-\delta_0 \partial_\chi \varrho(0, \tau) + \omega_0 \varrho(0, \tau) = \zeta`. -/
noncomputable def inletGhostFirstDeriv (δ₀ ω₀ ζ u₀ : ℝ) : ℝ :=
  (ω₀ * u₀ - ζ) / δ₀

lemma inletGhostFirstDeriv_def (δ₀ ω₀ ζ u₀ : ℝ) :
    inletGhostFirstDeriv δ₀ ω₀ ζ u₀ = (ω₀ * u₀ - ζ) / δ₀ :=
  rfl

/-- Repaired inlet boundary second spatial derivative from the forward second-order Taylor
expansion at `\chi = 0` combined with `inletGhostFirstDeriv`. -/
noncomputable def inletGhostSecondDeriv (δ₀ ω₀ dx ζ u₀ u₁ : ℝ) : ℝ :=
  -(2 / dx ^ 2) * (1 + ω₀ * dx / δ₀) * u₀ + (2 / dx ^ 2) * u₁ + (2 / (dx * δ₀)) * ζ

lemma inletGhostSecondDeriv_def (δ₀ ω₀ dx ζ u₀ u₁ : ℝ) :
    inletGhostSecondDeriv δ₀ ω₀ dx ζ u₀ u₁ =
      -(2 / dx ^ 2) * (1 + ω₀ * dx / δ₀) * u₀ + (2 / dx ^ 2) * u₁ + (2 / (dx * δ₀)) * ζ :=
  rfl

private lemma taylorWithinEval_two_Icc {f : ℝ → ℝ} {a b x₀ x : ℝ}
    (hs : Set.uIcc x₀ x = Set.Icc a b) :
    taylorWithinEval f 2 (Set.uIcc x₀ x) x₀ x =
      f x₀ + derivWithin f (Set.Icc a b) x₀ * (x - x₀) +
        (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Icc a b) x₀ * (x - x₀) ^ 2 := by
  rw [hs, taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, inv_one, mul_one,
    iteratedDerivWithin_zero, iteratedDerivWithin_one]
  norm_num [Nat.factorial]
  ring

/-- One-sided (`derivWithin`) first-order Taylor accuracy of `inletGhostSecondDeriv` on `[0, dx]`
requiring no regularity outside `[0, dx]`. -/
theorem inletGhostSecondDeriv_taylor_bound_within {f : ℝ → ℝ} {δ₀ ω₀ dx ζ M₃ : ℝ}
    (hdx : 0 < dx) (hδ₀ : δ₀ ≠ 0) (hf : ContDiffOn ℝ 3 f (Set.Icc 0 dx))
    (hbc : -δ₀ * derivWithin f (Set.Icc 0 dx) 0 + ω₀ * f 0 = ζ)
    (hM₃ : ∀ s ∈ Set.Icc 0 dx, |iteratedDeriv 3 f s| ≤ M₃) :
    |inletGhostSecondDeriv δ₀ ω₀ dx ζ (f 0) (f dx) -
        iteratedDerivWithin 2 f (Set.Icc 0 dx) 0| ≤
      (M₃ / 3) * dx := by
  have hne : (0 : ℝ) ≠ dx := hdx.ne
  have hu : Set.uIcc (0 : ℝ) dx = Set.Icc 0 dx := Set.uIcc_of_le hdx.le
  obtain ⟨ξ, hξ_mem, hξ⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne
    (by rwa [hu])
  rw [taylorWithinEval_two_Icc hu] at hξ
  have hξ_icc : ξ ∈ Set.Icc 0 dx := by
    rw [Set.uIoo_of_le hdx.le] at hξ_mem
    exact Set.Ioo_subset_Icc_self hξ_mem
  have hd_eq : derivWithin f (Set.Icc 0 dx) 0 = (ω₀ * f 0 - ζ) / δ₀ := by
    have h1 : δ₀ * derivWithin f (Set.Icc 0 dx) 0 = ω₀ * f 0 - ζ := by linarith
    exact (eq_div_iff hδ₀).mpr (by linarith)
  have hfac : ((2 + 1 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  have hrem : f dx - (f 0 + ((ω₀ * f 0 - ζ) / δ₀) * dx +
      (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Icc 0 dx) 0 * dx ^ 2) =
      iteratedDeriv 3 f ξ * dx ^ 3 / 6 := by
    rw [hd_eq, sub_zero] at hξ
    simpa only [hfac] using hξ
  have hdiff : inletGhostSecondDeriv δ₀ ω₀ dx ζ (f 0) (f dx) -
      iteratedDerivWithin 2 f (Set.Icc 0 dx) 0 =
      iteratedDeriv 3 f ξ * dx / 3 := by
    rw [inletGhostSecondDeriv_def]
    have hdx_ne : dx ≠ 0 := hdx.ne'
    have hfx : f dx = f 0 + ((ω₀ * f 0 - ζ) / δ₀) * dx +
        (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Icc 0 dx) 0 * dx ^ 2 +
        iteratedDeriv 3 f ξ * dx ^ 3 / 6 := by linarith [hrem]
    rw [hfx]
    field_simp
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos hdx, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hbound : |iteratedDeriv 3 f ξ| ≤ M₃ := hM₃ ξ hξ_icc
  linarith [mul_le_mul_of_nonneg_right hbound hdx.le]

/-- First-order Taylor accuracy of the repaired inlet second-derivative formula at `\chi = 0`,
guarded by `ContDiffAt ℝ 2 f 0` so `deriv f 0` and `iteratedDeriv 2 f 0` agree with their
right-hand restrictions on `[0, dx]`. -/
theorem inletGhostSecondDeriv_taylor_bound {f : ℝ → ℝ} {δ₀ ω₀ dx ζ M₃ : ℝ}
    (hdx : 0 < dx) (hδ₀ : δ₀ ≠ 0) (hf : ContDiffOn ℝ 3 f (Set.Icc 0 dx))
    (hf0 : ContDiffAt ℝ 2 f 0)
    (hbc : -δ₀ * deriv f 0 + ω₀ * f 0 = ζ)
    (hM₃ : ∀ s ∈ Set.Icc 0 dx, |iteratedDeriv 3 f s| ≤ M₃) :
    |inletGhostSecondDeriv δ₀ ω₀ dx ζ (f 0) (f dx) - iteratedDeriv 2 f 0| ≤
      (M₃ / 3) * dx := by
  have hu : UniqueDiffOn ℝ (Set.Icc 0 dx) := uniqueDiffOn_Icc hdx
  have hmem : (0 : ℝ) ∈ Set.Icc 0 dx := Set.left_mem_Icc.mpr hdx.le
  have hd1 : derivWithin f (Set.Icc 0 dx) 0 = deriv f 0 := by
    rw [← iteratedDerivWithin_one, ← iteratedDeriv_one, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv hu (hf0.of_le (by norm_num)) hmem]
  have hd2 : iteratedDerivWithin 2 f (Set.Icc 0 dx) 0 = iteratedDeriv 2 f 0 := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv hu hf0 hmem]
  rw [← hd2]
  exact inletGhostSecondDeriv_taylor_bound_within hdx hδ₀ hf (by rwa [hd1]) hM₃

/-- Repaired Crank–Nicolson update equation at the inlet boundary `\chi = 0`. -/
def IsCrankNicolsonInlet (N : ℕ) (dt : ℝ) (δ₀ ω₀ ζCurr ζNext : ℝ)
    (uCurr uNext : Fin (N + 1) → ℝ) (hN : 0 < N) : Prop :=
  (1 / dt + δ₀ / spatialStep N ^ 2 + ω₀ / spatialStep N + ω₀ ^ 2 / (2 * δ₀)) * uNext 0 -
      (δ₀ / spatialStep N ^ 2) * uNext ⟨1, Nat.succ_lt_succ hN⟩ =
    (1 / dt - δ₀ / spatialStep N ^ 2 - ω₀ / spatialStep N - ω₀ ^ 2 / (2 * δ₀)) * uCurr 0 +
      (δ₀ / spatialStep N ^ 2) * uCurr ⟨1, Nat.succ_lt_succ hN⟩ +
      (1 / spatialStep N + ω₀ / (2 * δ₀)) * (ζCurr + ζNext)

lemma isCrankNicolsonInlet_def (N : ℕ) (dt : ℝ) (δ₀ ω₀ ζCurr ζNext : ℝ)
    (uCurr uNext : Fin (N + 1) → ℝ) (hN : 0 < N) :
    IsCrankNicolsonInlet N dt δ₀ ω₀ ζCurr ζNext uCurr uNext hN ↔
      (1 / dt + δ₀ / spatialStep N ^ 2 + ω₀ / spatialStep N + ω₀ ^ 2 / (2 * δ₀)) * uNext 0 -
          (δ₀ / spatialStep N ^ 2) * uNext ⟨1, by omega⟩ =
        (1 / dt - δ₀ / spatialStep N ^ 2 - ω₀ / spatialStep N - ω₀ ^ 2 / (2 * δ₀)) * uCurr 0 +
          (δ₀ / spatialStep N ^ 2) * uCurr ⟨1, by omega⟩ +
          (1 / spatialStep N + ω₀ / (2 * δ₀)) * (ζCurr + ζNext) :=
  Iff.rfl

/-- Exact equivalence between `IsCrankNicolsonInlet` and the Crank–Nicolson semi-discretization
using the ghost boundary derivatives `inletGhostFirstDeriv` and `inletGhostSecondDeriv`. -/
theorem isCrankNicolsonInlet_iff_ghost_pde (N : ℕ) (dt : ℝ) (δ₀ ω₀ ζCurr ζNext : ℝ)
    (uCurr uNext : Fin (N + 1) → ℝ) (hN : 0 < N) (hδ₀ : δ₀ ≠ 0) :
    IsCrankNicolsonInlet N dt δ₀ ω₀ ζCurr ζNext uCurr uNext hN ↔
      (uNext 0 - uCurr 0) / dt =
        (1 / 2 : ℝ) *
          ((δ₀ * inletGhostSecondDeriv δ₀ ω₀ (spatialStep N) ζNext (uNext 0)
              (uNext ⟨1, by omega⟩) -
            ω₀ * inletGhostFirstDeriv δ₀ ω₀ ζNext (uNext 0)) +
          (δ₀ * inletGhostSecondDeriv δ₀ ω₀ (spatialStep N) ζCurr (uCurr 0)
              (uCurr ⟨1, by omega⟩) -
            ω₀ * inletGhostFirstDeriv δ₀ ω₀ ζCurr (uCurr 0))) := by
  have hdx : spatialStep N ≠ 0 := spatialStep_ne_zero hN
  rw [isCrankNicolsonInlet_def, inletGhostSecondDeriv_def, inletGhostSecondDeriv_def,
    inletGhostFirstDeriv_def, inletGhostFirstDeriv_def]
  have hid :
      (1 / dt + δ₀ / spatialStep N ^ 2 + ω₀ / spatialStep N + ω₀ ^ 2 / (2 * δ₀)) * uNext 0 -
          (δ₀ / spatialStep N ^ 2) * uNext ⟨1, by omega⟩ -
        ((1 / dt - δ₀ / spatialStep N ^ 2 - ω₀ / spatialStep N - ω₀ ^ 2 / (2 * δ₀)) * uCurr 0 +
          (δ₀ / spatialStep N ^ 2) * uCurr ⟨1, by omega⟩ +
          (1 / spatialStep N + ω₀ / (2 * δ₀)) * (ζCurr + ζNext)) =
      (uNext 0 - uCurr 0) / dt -
        (1 / 2 : ℝ) *
          ((δ₀ * (-(2 / spatialStep N ^ 2) * (1 + ω₀ * spatialStep N / δ₀) * uNext 0 +
              (2 / spatialStep N ^ 2) * uNext ⟨1, by omega⟩ +
              (2 / (spatialStep N * δ₀)) * ζNext) -
            ω₀ * ((ω₀ * uNext 0 - ζNext) / δ₀)) +
          (δ₀ * (-(2 / spatialStep N ^ 2) * (1 + ω₀ * spatialStep N / δ₀) * uCurr 0 +
              (2 / spatialStep N ^ 2) * uCurr ⟨1, by omega⟩ +
              (2 / (spatialStep N * δ₀)) * ζCurr) -
            ω₀ * ((ω₀ * uCurr 0 - ζCurr) / δ₀))) := by
    field_simp
    ring
  rw [← sub_eq_zero, hid, sub_eq_zero]

/-- Outlet boundary second spatial derivative from the backward second-order Taylor expansion at
`\chi = 1` combined with the homogeneous Neumann condition `\partial_\chi \varrho(1, \tau) = 0`. -/
noncomputable def outletGhostSecondDeriv (dx uPrev uLast : ℝ) : ℝ :=
  (2 / dx ^ 2) * (uPrev - uLast)

lemma outletGhostSecondDeriv_def (dx uPrev uLast : ℝ) :
    outletGhostSecondDeriv dx uPrev uLast = (2 / dx ^ 2) * (uPrev - uLast) :=
  rfl

/-- One-sided (`derivWithin`) first-order Taylor accuracy of `outletGhostSecondDeriv` on
`[1 - dx, 1]` requiring no regularity outside `[1 - dx, 1]`. -/
theorem outletGhostSecondDeriv_taylor_bound_within {f : ℝ → ℝ} {dx M₃ : ℝ} (hdx : 0 < dx)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (1 - dx) 1))
    (hbc : derivWithin f (Set.Icc (1 - dx) 1) 1 = 0)
    (hM₃ : ∀ s ∈ Set.Icc (1 - dx) 1, |iteratedDeriv 3 f s| ≤ M₃) :
    |outletGhostSecondDeriv dx (f (1 - dx)) (f 1) -
        iteratedDerivWithin 2 f (Set.Icc (1 - dx) 1) 1| ≤
      (M₃ / 3) * dx := by
  have hne : (1 : ℝ) ≠ 1 - dx := by linarith
  have hu : Set.uIcc (1 : ℝ) (1 - dx) = Set.Icc (1 - dx) 1 := Set.uIcc_of_ge (by linarith)
  obtain ⟨ξ, hξ_mem, hξ⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne
    (by rwa [hu])
  rw [taylorWithinEval_two_Icc hu] at hξ
  have hξ_icc : ξ ∈ Set.Icc (1 - dx) 1 := by
    rw [Set.uIoo_of_ge (by linarith)] at hξ_mem
    exact Set.Ioo_subset_Icc_self hξ_mem
  have hfac : ((2 + 1 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  have hrem : f (1 - dx) - (f 1 + (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Icc (1 - dx) 1) 1 *
      dx ^ 2) = -(iteratedDeriv 3 f ξ * dx ^ 3 / 6) := by
    have hsub : (1 - dx) - 1 = -dx := by ring
    rw [hbc, hsub] at hξ
    rw [hfac] at hξ
    linarith
  have hdiff : outletGhostSecondDeriv dx (f (1 - dx)) (f 1) -
      iteratedDerivWithin 2 f (Set.Icc (1 - dx) 1) 1 =
      -(iteratedDeriv 3 f ξ * dx / 3) := by
    rw [outletGhostSecondDeriv_def]
    have hdx_ne : dx ≠ 0 := hdx.ne'
    have hfx : f (1 - dx) = f 1 + (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Icc (1 - dx) 1) 1 *
        dx ^ 2 - iteratedDeriv 3 f ξ * dx ^ 3 / 6 := by linarith [hrem]
    rw [hfx]
    field_simp
    ring
  rw [hdiff, abs_neg, abs_div, abs_mul, abs_of_pos hdx, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hbound : |iteratedDeriv 3 f ξ| ≤ M₃ := hM₃ ξ hξ_icc
  linarith [mul_le_mul_of_nonneg_right hbound hdx.le]

/-- First-order Taylor accuracy of `outletGhostSecondDeriv` at `\chi = 1`, guarded by
`ContDiffAt ℝ 2 f 1` so `deriv f 1` and `iteratedDeriv 2 f 1` agree with their left-hand
restrictions on `[1 - dx, 1]`. -/
theorem outletGhostSecondDeriv_taylor_bound {f : ℝ → ℝ} {dx M₃ : ℝ} (hdx : 0 < dx)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (1 - dx) 1)) (hf1 : ContDiffAt ℝ 2 f 1)
    (hbc : deriv f 1 = 0)
    (hM₃ : ∀ s ∈ Set.Icc (1 - dx) 1, |iteratedDeriv 3 f s| ≤ M₃) :
    |outletGhostSecondDeriv dx (f (1 - dx)) (f 1) - iteratedDeriv 2 f 1| ≤
      (M₃ / 3) * dx := by
  have hu : UniqueDiffOn ℝ (Set.Icc (1 - dx) 1) := uniqueDiffOn_Icc (by linarith)
  have hmem : (1 : ℝ) ∈ Set.Icc (1 - dx) 1 := ⟨by linarith, le_rfl⟩
  have hd1 : derivWithin f (Set.Icc (1 - dx) 1) 1 = deriv f 1 := by
    rw [← iteratedDerivWithin_one, ← iteratedDeriv_one, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv hu (hf1.of_le (by norm_num)) hmem]
  have hd2 : iteratedDerivWithin 2 f (Set.Icc (1 - dx) 1) 1 = iteratedDeriv 2 f 1 := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv hu hf1 hmem]
  rw [← hd2]
  exact outletGhostSecondDeriv_taylor_bound_within hdx hf (by rwa [hd1]) hM₃

/-- Repaired Crank–Nicolson update equation at the outlet boundary `\chi = 1`. -/
def IsCrankNicolsonOutlet (N : ℕ) (dt δN : ℝ) (uCurr uNext : Fin (N + 1) → ℝ)
    (hN : 0 < N) : Prop :=
  (1 / dt + δN / spatialStep N ^ 2) * uNext ⟨N, Nat.lt_succ_self N⟩ -
      (δN / spatialStep N ^ 2) * uNext ⟨N - 1, Nat.lt_succ_of_lt (Nat.sub_lt hN Nat.one_pos)⟩ =
    (1 / dt - δN / spatialStep N ^ 2) * uCurr ⟨N, Nat.lt_succ_self N⟩ +
      (δN / spatialStep N ^ 2) * uCurr ⟨N - 1, Nat.lt_succ_of_lt (Nat.sub_lt hN Nat.one_pos)⟩

lemma isCrankNicolsonOutlet_def (N : ℕ) (dt δN : ℝ) (uCurr uNext : Fin (N + 1) → ℝ)
    (hN : 0 < N) :
    IsCrankNicolsonOutlet N dt δN uCurr uNext hN ↔
      (1 / dt + δN / spatialStep N ^ 2) * uNext ⟨N, Nat.lt_succ_self N⟩ -
          (δN / spatialStep N ^ 2) * uNext ⟨N - 1, by omega⟩ =
        (1 / dt - δN / spatialStep N ^ 2) * uCurr ⟨N, Nat.lt_succ_self N⟩ +
          (δN / spatialStep N ^ 2) * uCurr ⟨N - 1, by omega⟩ :=
  Iff.rfl

/-- Exact equivalence between `IsCrankNicolsonOutlet` and the Crank–Nicolson semi-discretization
using `outletGhostSecondDeriv` and `\partial_\chi \varrho(1, \tau) = 0`. -/
theorem isCrankNicolsonOutlet_iff_ghost_pde (N : ℕ) (dt δN : ℝ) (uCurr uNext : Fin (N + 1) → ℝ)
    (hN : 0 < N) :
    IsCrankNicolsonOutlet N dt δN uCurr uNext hN ↔
      (uNext ⟨N, Nat.lt_succ_self N⟩ - uCurr ⟨N, Nat.lt_succ_self N⟩) / dt =
        (1 / 2 : ℝ) *
          (δN * outletGhostSecondDeriv (spatialStep N)
              (uNext ⟨N - 1, by omega⟩) (uNext ⟨N, Nat.lt_succ_self N⟩) +
           δN * outletGhostSecondDeriv (spatialStep N)
              (uCurr ⟨N - 1, by omega⟩) (uCurr ⟨N, Nat.lt_succ_self N⟩)) := by
  rw [isCrankNicolsonOutlet_def, outletGhostSecondDeriv_def, outletGhostSecondDeriv_def]
  have hid :
      (1 / dt + δN / spatialStep N ^ 2) * uNext ⟨N, Nat.lt_succ_self N⟩ -
          (δN / spatialStep N ^ 2) * uNext ⟨N - 1, by omega⟩ -
        ((1 / dt - δN / spatialStep N ^ 2) * uCurr ⟨N, Nat.lt_succ_self N⟩ +
          (δN / spatialStep N ^ 2) * uCurr ⟨N - 1, by omega⟩) =
      (uNext ⟨N, Nat.lt_succ_self N⟩ - uCurr ⟨N, Nat.lt_succ_self N⟩) / dt -
        (1 / 2 : ℝ) *
          (δN * ((2 / spatialStep N ^ 2) *
              (uNext ⟨N - 1, by omega⟩ - uNext ⟨N, Nat.lt_succ_self N⟩)) +
           δN * ((2 / spatialStep N ^ 2) *
              (uCurr ⟨N - 1, by omega⟩ - uCurr ⟨N, Nat.lt_succ_self N⟩))) := by
    ring
  rw [← sub_eq_zero, hid, sub_eq_zero]

/-- Complete one-step Crank–Nicolson discretization on an `(N + 1)`-node grid (`2 ≤ N`),
combining the inlet Robin condition at `0`, all interior nodes `0 < i < N`, and the outlet Neumann
condition at `N`. -/
def IsCrankNicolsonStep (N : ℕ) (hN : 2 ≤ N) (dt : ℝ) (δ ω : Fin (N + 1) → ℝ)
    (ζCurr ζNext : ℝ) (uCurr uNext : Fin (N + 1) → ℝ) : Prop :=
  IsCrankNicolsonInlet N dt (δ 0) (ω 0) ζCurr ζNext uCurr uNext (by omega) ∧
    (∀ i : ℕ, (hi₁ : 0 < i) → (hi₂ : i < N) →
      IsCrankNicolsonInteriorAt N dt δ ω uCurr uNext i hi₁ hi₂) ∧
    IsCrankNicolsonOutlet N dt (δ ⟨N, Nat.lt_succ_self N⟩) uCurr uNext (by omega)

lemma isCrankNicolsonStep_def (N : ℕ) (hN : 2 ≤ N) (dt : ℝ) (δ ω : Fin (N + 1) → ℝ)
    (ζCurr ζNext : ℝ) (uCurr uNext : Fin (N + 1) → ℝ) :
    IsCrankNicolsonStep N hN dt δ ω ζCurr ζNext uCurr uNext ↔
      IsCrankNicolsonInlet N dt (δ 0) (ω 0) ζCurr ζNext uCurr uNext (by omega) ∧
        (∀ i : ℕ, (hi₁ : 0 < i) → (hi₂ : i < N) →
          IsCrankNicolsonInteriorAt N dt δ ω uCurr uNext i hi₁ hi₂) ∧
        IsCrankNicolsonOutlet N dt (δ ⟨N, Nat.lt_succ_self N⟩) uCurr uNext (by omega) :=
  Iff.rfl

/-! ### Source Discrepancy Counterexamples -/

/-- Counterexample showing that the un-repaired second-derivative formula in Eq (16) fails both
on `f(x) = x ^ 2` (`ζ = 0`, exhibiting `f 1` in place of `f dx`) and on the nonnegative profile
`f(x) = (1 - x) ^ 2` (`δ₀ = 1, ω₀ = 0, ζ = 2, dx = 1 / 2`, satisfying `f'(1) = 0` and exhibiting
the `2 / dx ^ 2` vs `2 / (dx * δ₀)` error even if `f 1` is corrected to `f dx`), whereas
`inletGhostSecondDeriv` recovers `f''(0) = 2` in both cases. -/
theorem source_eq16_counterexample :
    let f₁ : ℝ → ℝ := fun x ↦ x ^ 2
    let f₂ : ℝ → ℝ := fun x ↦ (1 - x) ^ 2
    let dx : ℝ := 1 / 2
    inletGhostSecondDeriv 1 0 dx 0 (f₁ 0) (f₁ dx) = 2 ∧
      -(2 / dx ^ 2) * (1 + 0 * dx / 1) * f₁ 0 + (2 / dx ^ 2) * f₁ 1 +
        (2 / dx ^ 2) * 0 ≠ 2 ∧
      inletGhostSecondDeriv 1 0 dx 2 (f₂ 0) (f₂ dx) = 2 ∧
      -(2 / dx ^ 2) * (1 + 0 * dx / 1) * f₂ 0 + (2 / dx ^ 2) * f₂ 1 +
        (2 / dx ^ 2) * 2 ≠ 2 ∧
      -(2 / dx ^ 2) * (1 + 0 * dx / 1) * f₂ 0 + (2 / dx ^ 2) * f₂ dx +
        (2 / dx ^ 2) * 2 ≠ 2 := by
  norm_num [inletGhostSecondDeriv_def]

/-- Counterexample showing that the un-repaired inlet update Eq (17) fails to preserve the exact
steady-state constant solution `u \equiv 1` with `N = 2, dt = 1, \delta \equiv 1, \omega \equiv 1,
\zeta = 1`, whereas `IsCrankNicolsonInlet` holds. -/
theorem source_eq17_counterexample :
    let dx : ℝ := spatialStep 2
    let u : Fin 3 → ℝ := fun _ ↦ 1
    IsCrankNicolsonInlet 2 1 1 1 1 1 u u (by omega) ∧
      u 0 * (1 / 1 + (1 + 1 * dx / 1) * (1 / dx ^ 2) + 1 ^ 2 / (2 * 1)) +
          u 1 * (-1 / dx ^ 2) ≠
        u 0 * (1 / 1 + (1 + 1 * dx / 1) * (1 / dx ^ 2) + 1 ^ 2 / (2 * 1)) +
          u 1 * (-1 / dx ^ 2) + 1 * (2 * 1 / dx ^ 2 + 1 / 1) := by
  norm_num [IsCrankNicolsonInlet, spatialStep_def]

/-- Counterexample showing that the un-repaired outlet update Eq (18) fails to preserve the steady
constant solution `u \equiv 1` with `N = 2, dt = 1, \delta_2 = 1`, whereas `IsCrankNicolsonOutlet`
holds. -/
theorem source_eq18_counterexample :
    let dx : ℝ := spatialStep 2
    let u : Fin 3 → ℝ := fun _ ↦ 1
    IsCrankNicolsonOutlet 2 1 1 u u (by omega) ∧
      (1 / 1 + 1 / dx ^ 2) * u 2 + (-1 / dx ^ 2) * u 1 ≠
        (1 / 1 - 1 / dx ^ 2) * u 2 + (-1 / dx ^ 2) * u 1 := by
  norm_num [IsCrankNicolsonOutlet, spatialStep_def]

end BoundaryUpdates

/-! ### 3. Tridiagonal Matrix Assembly, Diagonal Dominance, Unique Solvability, and Positivity -/

section TridiagonalSystem

/-- Implicit-side `(N + 1) × (N + 1)` Crank–Nicolson system matrix `A` acting on `uNext`. -/
noncomputable def cnLhsMatrix (N : ℕ) (dt : ℝ) (δ ω : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun (i j : Fin (N + 1)) ↦
    let dx := spatialStep N
    if (i : ℕ) = 0 then
      if (j : ℕ) = 0 then 1 / dt + δ 0 / dx ^ 2 + ω 0 / dx + ω 0 ^ 2 / (2 * δ 0)
      else if (j : ℕ) = 1 then -(δ 0 / dx ^ 2)
      else 0
    else if (i : ℕ) = N then
      if (j : ℕ) = N then 1 / dt + δ i / dx ^ 2
      else if (j : ℕ) + 1 = N then -(δ i / dx ^ 2)
      else 0
    else
      if (j : ℕ) = (i : ℕ) then 1 / dt + δ i / dx ^ 2
      else if (j : ℕ) + 1 = (i : ℕ) then -(δ i / (2 * dx ^ 2) + ω i / (4 * dx))
      else if (i : ℕ) + 1 = (j : ℕ) then -(δ i / (2 * dx ^ 2) - ω i / (4 * dx))
      else 0

@[simp, grind =]
lemma cnLhsMatrix_apply (N : ℕ) (dt : ℝ) (δ ω : Fin (N + 1) → ℝ) (i j : Fin (N + 1)) :
    cnLhsMatrix N dt δ ω i j =
      let dx := spatialStep N
      if (i : ℕ) = 0 then
        if (j : ℕ) = 0 then 1 / dt + δ 0 / dx ^ 2 + ω 0 / dx + ω 0 ^ 2 / (2 * δ 0)
        else if (j : ℕ) = 1 then -(δ 0 / dx ^ 2)
        else 0
      else if (i : ℕ) = N then
        if (j : ℕ) = N then 1 / dt + δ i / dx ^ 2
        else if (j : ℕ) + 1 = N then -(δ i / dx ^ 2)
        else 0
      else
        if (j : ℕ) = (i : ℕ) then 1 / dt + δ i / dx ^ 2
        else if (j : ℕ) + 1 = (i : ℕ) then -(δ i / (2 * dx ^ 2) + ω i / (4 * dx))
        else if (i : ℕ) + 1 = (j : ℕ) then -(δ i / (2 * dx ^ 2) - ω i / (4 * dx))
        else 0 :=
  rfl

lemma cnLhsMatrix_def (N : ℕ) (dt : ℝ) (δ ω : Fin (N + 1) → ℝ) :
    cnLhsMatrix N dt δ ω =
      Matrix.of fun (i j : Fin (N + 1)) ↦ cnLhsMatrix N dt δ ω i j :=
  rfl

/-- Explicit-side `(N + 1) × (N + 1)` Crank–Nicolson system matrix `B` acting on `uCurr`. -/
noncomputable def cnRhsMatrix (N : ℕ) (dt : ℝ) (δ ω : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun (i j : Fin (N + 1)) ↦
    let dx := spatialStep N
    if (i : ℕ) = 0 then
      if (j : ℕ) = 0 then 1 / dt - δ 0 / dx ^ 2 - ω 0 / dx - ω 0 ^ 2 / (2 * δ 0)
      else if (j : ℕ) = 1 then δ 0 / dx ^ 2
      else 0
    else if (i : ℕ) = N then
      if (j : ℕ) = N then 1 / dt - δ i / dx ^ 2
      else if (j : ℕ) + 1 = N then δ i / dx ^ 2
      else 0
    else
      if (j : ℕ) = (i : ℕ) then 1 / dt - δ i / dx ^ 2
      else if (j : ℕ) + 1 = (i : ℕ) then δ i / (2 * dx ^ 2) + ω i / (4 * dx)
      else if (i : ℕ) + 1 = (j : ℕ) then δ i / (2 * dx ^ 2) - ω i / (4 * dx)
      else 0

@[simp, grind =]
lemma cnRhsMatrix_apply (N : ℕ) (dt : ℝ) (δ ω : Fin (N + 1) → ℝ) (i j : Fin (N + 1)) :
    cnRhsMatrix N dt δ ω i j =
      let dx := spatialStep N
      if (i : ℕ) = 0 then
        if (j : ℕ) = 0 then 1 / dt - δ 0 / dx ^ 2 - ω 0 / dx - ω 0 ^ 2 / (2 * δ 0)
        else if (j : ℕ) = 1 then δ 0 / dx ^ 2
        else 0
      else if (i : ℕ) = N then
        if (j : ℕ) = N then 1 / dt - δ i / dx ^ 2
        else if (j : ℕ) + 1 = N then δ i / dx ^ 2
        else 0
      else
        if (j : ℕ) = (i : ℕ) then 1 / dt - δ i / dx ^ 2
        else if (j : ℕ) + 1 = (i : ℕ) then δ i / (2 * dx ^ 2) + ω i / (4 * dx)
        else if (i : ℕ) + 1 = (j : ℕ) then δ i / (2 * dx ^ 2) - ω i / (4 * dx)
        else 0 :=
  rfl

lemma cnRhsMatrix_def (N : ℕ) (dt : ℝ) (δ ω : Fin (N + 1) → ℝ) :
    cnRhsMatrix N dt δ ω =
      Matrix.of fun (i j : Fin (N + 1)) ↦ cnRhsMatrix N dt δ ω i j :=
  rfl

/-- Boundary inlet feed-rate load vector `b : Fin (N + 1) → ℝ` supported at node `0`. -/
noncomputable def cnLoadVec (N : ℕ) (δ₀ ω₀ ζCurr ζNext : ℝ) : Fin (N + 1) → ℝ :=
  fun i ↦ if (i : ℕ) = 0 then (1 / spatialStep N + ω₀ / (2 * δ₀)) * (ζCurr + ζNext) else 0

lemma cnLoadVec_def (N : ℕ) (δ₀ ω₀ ζCurr ζNext : ℝ) :
    cnLoadVec N δ₀ ω₀ ζCurr ζNext =
      fun i : Fin (N + 1) ↦
        if (i : ℕ) = 0 then (1 / spatialStep N + ω₀ / (2 * δ₀)) * (ζCurr + ζNext) else 0 :=
  rfl

@[simp, grind =]
lemma cnLoadVec_zero (N : ℕ) (δ₀ ω₀ ζCurr ζNext : ℝ) :
    cnLoadVec N δ₀ ω₀ ζCurr ζNext 0 =
      (1 / spatialStep N + ω₀ / (2 * δ₀)) * (ζCurr + ζNext) :=
  rfl

@[simp, grind =]
lemma cnLoadVec_of_ne_zero {N : ℕ} (δ₀ ω₀ ζCurr ζNext : ℝ) {i : Fin (N + 1)} (hi : i ≠ 0) :
    cnLoadVec N δ₀ ω₀ ζCurr ζNext i = 0 := by
  have hi_val : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
  change (if (i : ℕ) = 0 then (1 / spatialStep N + ω₀ / (2 * δ₀)) * (ζCurr + ζNext) else 0) = 0
  rw [ite_eq_right_iff]
  exact fun h ↦ (hi_val h).elim

/-- `cnLhsMatrix N dt δ ω` is tridiagonal (`1 ≤ N`): every entry with `|(i : ℤ) - (j : ℤ)| > 1`
vanishes. -/
theorem cnLhsMatrix_isTridiagonal {N : ℕ} (hN : 1 ≤ N) (dt : ℝ) (δ ω : Fin (N + 1) → ℝ)
    (i j : Fin (N + 1)) (hij : 1 < Int.natAbs ((i : ℤ) - (j : ℤ))) :
    cnLhsMatrix N dt δ ω i j = 0 := by
  have hdiff : ((i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ)) := by omega
  simp only [cnLhsMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- `cnRhsMatrix N dt δ ω` is also tridiagonal (`1 ≤ N`). -/
theorem cnRhsMatrix_isTridiagonal {N : ℕ} (hN : 1 ≤ N) (dt : ℝ) (δ ω : Fin (N + 1) → ℝ)
    (i j : Fin (N + 1)) (hij : 1 < Int.natAbs ((i : ℤ) - (j : ℤ))) :
    cnRhsMatrix N dt δ ω i j = 0 := by
  have hdiff : ((i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ)) := by omega
  simp only [cnRhsMatrix_apply]
  split_ifs <;> first | rfl | omega

private lemma tridiag_mulVec_row_zero {N : ℕ} (hN : 0 < N) (a b : ℝ) (M : Matrix (Fin (N + 1))
    (Fin (N + 1)) ℝ) (h0 : M 0 0 = a) (h1 : M 0 ⟨1, by omega⟩ = b)
    (hother : ∀ j : Fin (N + 1), (j : ℕ) ≠ 0 → (j : ℕ) ≠ 1 → M 0 j = 0)
    (u : Fin (N + 1) → ℝ) :
    (M *ᵥ u) 0 = a * u 0 + b * u ⟨1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  let j1 : Fin (N + 1) := ⟨1, by omega⟩
  have h01 : (0 : Fin (N + 1)) ≠ j1 := by simp [Fin.ext_iff, j1]
  have hs1 := Finset.add_sum_erase Finset.univ (fun j ↦ M 0 j * u j)
    (Finset.mem_univ (0 : Fin (N + 1)))
  have hs2 := Finset.add_sum_erase (Finset.univ.erase (0 : Fin (N + 1)))
    (fun j ↦ M 0 j * u j) (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ j1⟩)
  have hrest : ∑ j ∈ (Finset.univ.erase (0 : Fin (N + 1))).erase j1, M 0 j * u j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    rw [hother j (fun h ↦ hj0 (Fin.ext h)) (fun h ↦ hj1 (Fin.ext (by simp [j1, h]))), zero_mul]
  rw [← hs1, ← hs2, hrest, add_zero, h0, h1]

private lemma tridiag_mulVec_row_last {N : ℕ} (hN : 0 < N) (a b : ℝ) (M : Matrix (Fin (N + 1))
    (Fin (N + 1)) ℝ) (hlast : M ⟨N, Nat.lt_succ_self N⟩ ⟨N, Nat.lt_succ_self N⟩ = a)
    (hprev : M ⟨N, Nat.lt_succ_self N⟩ ⟨N - 1, by omega⟩ = b)
    (hother : ∀ j : Fin (N + 1), (j : ℕ) ≠ N → (j : ℕ) + 1 ≠ N →
      M ⟨N, Nat.lt_succ_self N⟩ j = 0)
    (u : Fin (N + 1) → ℝ) :
    (M *ᵥ u) ⟨N, Nat.lt_succ_self N⟩ =
      a * u ⟨N, Nat.lt_succ_self N⟩ + b * u ⟨N - 1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  let iN : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
  let jP : Fin (N + 1) := ⟨N - 1, by omega⟩
  have hne : iN ≠ jP := by simp [Fin.ext_iff, iN, jP]; omega
  have hs1 := Finset.add_sum_erase Finset.univ (fun j ↦ M iN j * u j) (Finset.mem_univ iN)
  have hs2 := Finset.add_sum_erase (Finset.univ.erase iN) (fun j ↦ M iN j * u j)
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ jP⟩)
  have hrest : ∑ j ∈ (Finset.univ.erase iN).erase jP, M iN j * u j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjP : j ≠ jP := (Finset.mem_erase.mp hj).1
    have hjN : j ≠ iN := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    rw [hother j (fun h ↦ hjN (Fin.ext (by simp [iN, h])))
      (fun h ↦ hjP (Fin.ext (by simp [jP]; omega))), zero_mul]
  rw [← hs1, ← hs2, hrest, add_zero, hlast, hprev]

private lemma tridiag_mulVec_row_interior {N i : ℕ} (hi₁ : 0 < i) (hi₂ : i < N)
    (a b c : ℝ) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hdiag : M ⟨i, by omega⟩ ⟨i, by omega⟩ = a)
    (hsub : M ⟨i, by omega⟩ ⟨i - 1, by omega⟩ = b)
    (hsup : M ⟨i, by omega⟩ ⟨i + 1, by omega⟩ = c)
    (hother : ∀ j : Fin (N + 1), (j : ℕ) ≠ i → (j : ℕ) + 1 ≠ i → i + 1 ≠ (j : ℕ) →
      M ⟨i, by omega⟩ j = 0)
    (u : Fin (N + 1) → ℝ) :
    (M *ᵥ u) ⟨i, by omega⟩ =
      a * u ⟨i, by omega⟩ + b * u ⟨i - 1, by omega⟩ + c * u ⟨i + 1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  let iF : Fin (N + 1) := ⟨i, by omega⟩
  let jL : Fin (N + 1) := ⟨i - 1, by omega⟩
  let jR : Fin (N + 1) := ⟨i + 1, by omega⟩
  have hneL : jL ≠ iF := by simp [Fin.ext_iff, iF, jL]; omega
  have hneR_i : jR ≠ iF := by simp [Fin.ext_iff, iF, jR]
  have hneR_L : jR ≠ jL := by simp [Fin.ext_iff, jL, jR]; omega
  have hs1 := Finset.add_sum_erase Finset.univ (fun j ↦ M iF j * u j) (Finset.mem_univ iF)
  have hs2 := Finset.add_sum_erase (Finset.univ.erase iF) (fun j ↦ M iF j * u j)
    (Finset.mem_erase.mpr ⟨hneL, Finset.mem_univ jL⟩)
  have hs3 := Finset.add_sum_erase ((Finset.univ.erase iF).erase jL) (fun j ↦ M iF j * u j)
    (Finset.mem_erase.mpr ⟨hneR_L, Finset.mem_erase.mpr ⟨hneR_i, Finset.mem_univ jR⟩⟩)
  have hrest : ∑ j ∈ ((Finset.univ.erase iF).erase jL).erase jR, M iF j * u j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjR : j ≠ jR := (Finset.mem_erase.mp hj).1
    have hjL : j ≠ jL := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hjF : j ≠ iF := (Finset.mem_erase.mp (Finset.mem_erase.mp
      (Finset.mem_erase.mp hj).2).2).1
    rw [hother j (fun h ↦ hjF (Fin.ext (by simp [iF, h])))
      (fun h ↦ hjL (Fin.ext (by simp [jL]; omega)))
      (fun h ↦ hjR (Fin.ext (by simp [jR]; omega))), zero_mul]
  rw [← hs1, ← hs2, ← hs3, hrest, add_zero, hdiag, hsub, hsup]; ring

private lemma cnLhsMatrix_mulVec_zero {N : ℕ} (hN : 0 < N) (dt : ℝ) (δ ω : Fin (N + 1) → ℝ)
    (u : Fin (N + 1) → ℝ) :
    (cnLhsMatrix N dt δ ω *ᵥ u) 0 =
      (1 / dt + δ 0 / spatialStep N ^ 2 + ω 0 / spatialStep N + ω 0 ^ 2 / (2 * δ 0)) * u 0 -
        (δ 0 / spatialStep N ^ 2) * u ⟨1, by omega⟩ := by
  have h := tridiag_mulVec_row_zero hN
    (1 / dt + δ 0 / spatialStep N ^ 2 + ω 0 / spatialStep N + ω 0 ^ 2 / (2 * δ 0))
    (-(δ 0 / spatialStep N ^ 2)) (cnLhsMatrix N dt δ ω)
    (by simp) (by simp) (fun j h0 h1 ↦ by simp [h0, h1]) u
  linarith

private lemma cnRhsMatrix_mulVec_zero {N : ℕ} (hN : 0 < N) (dt : ℝ) (δ ω : Fin (N + 1) → ℝ)
    (u : Fin (N + 1) → ℝ) :
    (cnRhsMatrix N dt δ ω *ᵥ u) 0 =
      (1 / dt - δ 0 / spatialStep N ^ 2 - ω 0 / spatialStep N - ω 0 ^ 2 / (2 * δ 0)) * u 0 +
        (δ 0 / spatialStep N ^ 2) * u ⟨1, by omega⟩ :=
  tridiag_mulVec_row_zero hN
    (1 / dt - δ 0 / spatialStep N ^ 2 - ω 0 / spatialStep N - ω 0 ^ 2 / (2 * δ 0))
    (δ 0 / spatialStep N ^ 2) (cnRhsMatrix N dt δ ω)
    (by simp) (by simp) (fun j h0 h1 ↦ by simp [h0, h1]) u

private lemma cnLhsMatrix_mulVec_last {N : ℕ} (hN : 0 < N) (dt : ℝ) (δ ω : Fin (N + 1) → ℝ)
    (u : Fin (N + 1) → ℝ) :
    (cnLhsMatrix N dt δ ω *ᵥ u) ⟨N, Nat.lt_succ_self N⟩ =
      (1 / dt + δ ⟨N, Nat.lt_succ_self N⟩ / spatialStep N ^ 2) * u ⟨N, Nat.lt_succ_self N⟩ -
        (δ ⟨N, Nat.lt_succ_self N⟩ / spatialStep N ^ 2) * u ⟨N - 1, by omega⟩ := by
  have hN1 : N - 1 ≠ N := by omega
  have h := tridiag_mulVec_row_last hN
    (1 / dt + δ ⟨N, Nat.lt_succ_self N⟩ / spatialStep N ^ 2)
    (-(δ ⟨N, Nat.lt_succ_self N⟩ / spatialStep N ^ 2)) (cnLhsMatrix N dt δ ω)
    (by simp [hN.ne']) (by simp [hN.ne', hN1, Nat.sub_add_cancel hN])
    (fun j hjN hjp ↦ by simp [hN.ne', hjN, hjp]) u
  linarith

private lemma cnRhsMatrix_mulVec_last {N : ℕ} (hN : 0 < N) (dt : ℝ) (δ ω : Fin (N + 1) → ℝ)
    (u : Fin (N + 1) → ℝ) :
    (cnRhsMatrix N dt δ ω *ᵥ u) ⟨N, Nat.lt_succ_self N⟩ =
      (1 / dt - δ ⟨N, Nat.lt_succ_self N⟩ / spatialStep N ^ 2) * u ⟨N, Nat.lt_succ_self N⟩ +
        (δ ⟨N, Nat.lt_succ_self N⟩ / spatialStep N ^ 2) * u ⟨N - 1, by omega⟩ :=
  tridiag_mulVec_row_last hN
    (1 / dt - δ ⟨N, Nat.lt_succ_self N⟩ / spatialStep N ^ 2)
    (δ ⟨N, Nat.lt_succ_self N⟩ / spatialStep N ^ 2) (cnRhsMatrix N dt δ ω)
    (by simp [hN.ne']) (by simp [hN.ne', show N - 1 ≠ N by omega, Nat.sub_add_cancel hN])
    (fun j hjN hjp ↦ by simp [hN.ne', hjN, hjp]) u

private lemma cnLhsMatrix_mulVec_interior {N i : ℕ} (hi₁ : 0 < i) (hi₂ : i < N)
    (dt : ℝ) (δ ω : Fin (N + 1) → ℝ) (u : Fin (N + 1) → ℝ) :
    (cnLhsMatrix N dt δ ω *ᵥ u) ⟨i, by omega⟩ =
      (1 / dt + δ ⟨i, by omega⟩ / spatialStep N ^ 2) * u ⟨i, by omega⟩ -
        (δ ⟨i, by omega⟩ / (2 * spatialStep N ^ 2) + ω ⟨i, by omega⟩ / (4 * spatialStep N)) *
          u ⟨i - 1, by omega⟩ -
        (δ ⟨i, by omega⟩ / (2 * spatialStep N ^ 2) - ω ⟨i, by omega⟩ / (4 * spatialStep N)) *
          u ⟨i + 1, by omega⟩ := by
  have h := tridiag_mulVec_row_interior hi₁ hi₂
    (1 / dt + δ ⟨i, by omega⟩ / spatialStep N ^ 2)
    (-(δ ⟨i, by omega⟩ / (2 * spatialStep N ^ 2) + ω ⟨i, by omega⟩ / (4 * spatialStep N)))
    (-(δ ⟨i, by omega⟩ / (2 * spatialStep N ^ 2) - ω ⟨i, by omega⟩ / (4 * spatialStep N)))
    (cnLhsMatrix N dt δ ω)
    (by simp [hi₁.ne', hi₂.ne])
    (by simp [hi₁.ne', hi₂.ne, Nat.sub_add_cancel hi₁, show i - 1 ≠ i by omega])
    (by simp [hi₁.ne', hi₂.ne, show i + 1 + 1 ≠ i by omega])
    (fun j h1 h2 h3 ↦ by simp [hi₁.ne', hi₂.ne, h1, h2, h3]) u
  linarith

private lemma cnRhsMatrix_mulVec_interior {N i : ℕ} (hi₁ : 0 < i) (hi₂ : i < N)
    (dt : ℝ) (δ ω : Fin (N + 1) → ℝ) (u : Fin (N + 1) → ℝ) :
    (cnRhsMatrix N dt δ ω *ᵥ u) ⟨i, by omega⟩ =
      (1 / dt - δ ⟨i, by omega⟩ / spatialStep N ^ 2) * u ⟨i, by omega⟩ +
        (δ ⟨i, by omega⟩ / (2 * spatialStep N ^ 2) + ω ⟨i, by omega⟩ / (4 * spatialStep N)) *
          u ⟨i - 1, by omega⟩ +
        (δ ⟨i, by omega⟩ / (2 * spatialStep N ^ 2) - ω ⟨i, by omega⟩ / (4 * spatialStep N)) *
          u ⟨i + 1, by omega⟩ :=
  tridiag_mulVec_row_interior hi₁ hi₂
    (1 / dt - δ ⟨i, by omega⟩ / spatialStep N ^ 2)
    (δ ⟨i, by omega⟩ / (2 * spatialStep N ^ 2) + ω ⟨i, by omega⟩ / (4 * spatialStep N))
    (δ ⟨i, by omega⟩ / (2 * spatialStep N ^ 2) - ω ⟨i, by omega⟩ / (4 * spatialStep N))
    (cnRhsMatrix N dt δ ω)
    (by simp [hi₁.ne', hi₂.ne])
    (by simp [hi₁.ne', hi₂.ne, Nat.sub_add_cancel hi₁, show i - 1 ≠ i by omega])
    (by simp [hi₁.ne', hi₂.ne, show i + 1 + 1 ≠ i by omega])
    (fun j h1 h2 h3 ↦ by simp [hi₁.ne', hi₂.ne, h1, h2, h3]) u

/-- **Tridiagonal matrix equivalence**: for `2 ≤ N`, the full Crank–Nicolson step
`IsCrankNicolsonStep` holds if and only if `uNext` solves the linear system
`(cnLhsMatrix N dt δ ω).mulVec uNext = (cnRhsMatrix N dt δ ω).mulVec uCurr + cnLoadVec ...`. -/
theorem isCrankNicolsonStep_iff_mulVec (N : ℕ) (hN : 2 ≤ N) (dt : ℝ) (δ ω : Fin (N + 1) → ℝ)
    (ζCurr ζNext : ℝ) (uCurr uNext : Fin (N + 1) → ℝ) :
    IsCrankNicolsonStep N hN dt δ ω ζCurr ζNext uCurr uNext ↔
      (cnLhsMatrix N dt δ ω).mulVec uNext =
        (cnRhsMatrix N dt δ ω).mulVec uCurr + cnLoadVec N (δ 0) (ω 0) ζCurr ζNext := by
  have hN_pos : 0 < N := by omega
  have hinlet :
      IsCrankNicolsonInlet N dt (δ 0) (ω 0) ζCurr ζNext uCurr uNext hN_pos ↔
        (cnLhsMatrix N dt δ ω *ᵥ uNext) 0 =
          (cnRhsMatrix N dt δ ω *ᵥ uCurr + cnLoadVec N (δ 0) (ω 0) ζCurr ζNext) 0 := by
    rw [isCrankNicolsonInlet_def, Pi.add_apply, cnLoadVec_zero,
      cnLhsMatrix_mulVec_zero hN_pos, cnRhsMatrix_mulVec_zero hN_pos]
  have hlast :
      IsCrankNicolsonOutlet N dt (δ ⟨N, Nat.lt_succ_self N⟩) uCurr uNext hN_pos ↔
        (cnLhsMatrix N dt δ ω *ᵥ uNext) ⟨N, Nat.lt_succ_self N⟩ =
          (cnRhsMatrix N dt δ ω *ᵥ uCurr + cnLoadVec N (δ 0) (ω 0) ζCurr ζNext)
            ⟨N, Nat.lt_succ_self N⟩ := by
    rw [isCrankNicolsonOutlet_def, Pi.add_apply,
      cnLoadVec_of_ne_zero _ _ _ _ (by simp [Fin.ext_iff, hN_pos.ne']),
      cnLhsMatrix_mulVec_last hN_pos, cnRhsMatrix_mulVec_last hN_pos, add_zero]
  have hinterior : ∀ (i : ℕ) (hi₁ : 0 < i) (hi₂ : i < N),
      IsCrankNicolsonInteriorAt N dt δ ω uCurr uNext i hi₁ hi₂ ↔
        (cnLhsMatrix N dt δ ω *ᵥ uNext) ⟨i, by omega⟩ =
          (cnRhsMatrix N dt δ ω *ᵥ uCurr + cnLoadVec N (δ 0) (ω 0) ζCurr ζNext) ⟨i, by omega⟩ := by
    intro i hi₁ hi₂
    rw [isCrankNicolsonInteriorAt_def, cnInteriorSecondDiff_cnMidpoint,
      cnInteriorFirstDiff_cnMidpoint, cnInteriorSecondDiff_def, cnInteriorSecondDiff_def,
      cnInteriorFirstDiff_def, cnInteriorFirstDiff_def, Pi.add_apply,
      cnLoadVec_of_ne_zero _ _ _ _ (by simp [Fin.ext_iff, hi₁.ne']),
      cnLhsMatrix_mulVec_interior hi₁ hi₂, cnRhsMatrix_mulVec_interior hi₁ hi₂, add_zero]
    have hdiff :
        (uNext ⟨i, by omega⟩ - uCurr ⟨i, by omega⟩) / dt -
            (δ ⟨i, by omega⟩ * ((1 / 2 : ℝ) *
                ((uCurr ⟨i + 1, by omega⟩ - 2 * uCurr ⟨i, by omega⟩ + uCurr ⟨i - 1, by omega⟩) /
                    spatialStep N ^ 2 +
                  (uNext ⟨i + 1, by omega⟩ - 2 * uNext ⟨i, by omega⟩ + uNext ⟨i - 1, by omega⟩) /
                    spatialStep N ^ 2)) -
              ω ⟨i, by omega⟩ * ((1 / 2 : ℝ) *
                ((uCurr ⟨i + 1, by omega⟩ - uCurr ⟨i - 1, by omega⟩) / (2 * spatialStep N) +
                  (uNext ⟨i + 1, by omega⟩ - uNext ⟨i - 1, by omega⟩) / (2 * spatialStep N)))) =
          ((1 / dt + δ ⟨i, by omega⟩ / spatialStep N ^ 2) * uNext ⟨i, by omega⟩ -
              (δ ⟨i, by omega⟩ / (2 * spatialStep N ^ 2) +
                ω ⟨i, by omega⟩ / (4 * spatialStep N)) * uNext ⟨i - 1, by omega⟩ -
              (δ ⟨i, by omega⟩ / (2 * spatialStep N ^ 2) -
                ω ⟨i, by omega⟩ / (4 * spatialStep N)) * uNext ⟨i + 1, by omega⟩) -
            ((1 / dt - δ ⟨i, by omega⟩ / spatialStep N ^ 2) * uCurr ⟨i, by omega⟩ +
              (δ ⟨i, by omega⟩ / (2 * spatialStep N ^ 2) +
                ω ⟨i, by omega⟩ / (4 * spatialStep N)) * uCurr ⟨i - 1, by omega⟩ +
              (δ ⟨i, by omega⟩ / (2 * spatialStep N ^ 2) -
                ω ⟨i, by omega⟩ / (4 * spatialStep N)) * uCurr ⟨i + 1, by omega⟩) := by
      ring
    rw [← sub_eq_zero, hdiff, sub_eq_zero]
  rw [isCrankNicolsonStep_def]
  constructor
  · rintro ⟨h0, hint, hlast_eq⟩
    ext ⟨i, hi⟩
    by_cases hi0 : i = 0
    · subst hi0; exact hinlet.mp h0
    · by_cases hiN : i = N
      · subst hiN; exact hlast.mp hlast_eq
      · exact (hinterior i (by omega) (by omega)).mp (hint i (by omega) (by omega))
  · intro hvec
    refine ⟨hinlet.mpr (congr_fun hvec 0), fun i hi₁ hi₂ ↦ ?_,
      hlast.mpr (congr_fun hvec ⟨N, Nat.lt_succ_self N⟩)⟩
    exact (hinterior i hi₁ hi₂).mpr (congr_fun hvec ⟨i, by omega⟩)

/-- **Strict row diagonal dominance of `cnLhsMatrix`**: under `2 ≤ N`, positive time step
`0 < dt`, strictly positive diffusivity `∀ i, 0 < δ i`, nonnegative speed `∀ i, 0 ≤ ω i`, and the
cell Peclet condition `∀ i, ω i * spatialStep N ≤ 2 * δ i`, every row of `cnLhsMatrix N dt δ ω`
is strictly diagonally dominant. -/
theorem cnLhsMatrix_strictDiagDominant {N : ℕ} (hN : 2 ≤ N) {dt : ℝ} (hdt : 0 < dt)
    {δ ω : Fin (N + 1) → ℝ} (hδ : ∀ i, 0 < δ i) (hω : ∀ i, 0 ≤ ω i)
    (hpec : ∀ i, ω i * spatialStep N ≤ 2 * δ i) (i : Fin (N + 1)) :
    ∑ j ∈ Finset.univ.erase i, |cnLhsMatrix N dt δ ω i j| < |cnLhsMatrix N dt δ ω i i| := by
  have hN_pos : 0 < N := by omega
  have hdx : 0 < spatialStep N := spatialStep_pos hN_pos
  have hdt_pos : 0 < 1 / dt := one_div_pos.mpr hdt
  by_cases hi0 : (i : ℕ) = 0
  · obtain rfl : i = 0 := Fin.ext hi0
    let j1 : Fin (N + 1) := ⟨1, by omega⟩
    have h01 : (0 : Fin (N + 1)) ≠ j1 := by simp [Fin.ext_iff, j1]
    have hmem1 : j1 ∈ Finset.univ.erase (0 : Fin (N + 1)) :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ j1⟩
    have hsplit := Finset.add_sum_erase (Finset.univ.erase (0 : Fin (N + 1)))
      (fun j ↦ |cnLhsMatrix N dt δ ω 0 j|) hmem1
    have hrest : ∑ j ∈ (Finset.univ.erase (0 : Fin (N + 1))).erase j1,
        |cnLhsMatrix N dt δ ω 0 j| = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hj0' : (j : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have hj1' : (j : ℕ) ≠ 1 := fun h ↦ hj1 (Fin.ext (by simp [j1, h]))
      simp [cnLhsMatrix_apply, hj0', hj1']
    rw [← hsplit, hrest, add_zero]
    have hδ0 : 0 < δ 0 := hδ 0
    have hω0 : 0 ≤ ω 0 := hω 0
    have hdiag_val : cnLhsMatrix N dt δ ω 0 0 =
        1 / dt + δ 0 / spatialStep N ^ 2 + ω 0 / spatialStep N + ω 0 ^ 2 / (2 * δ 0) := by simp
    have hdiag_pos : 0 < cnLhsMatrix N dt δ ω 0 0 := by rw [hdiag_val]; positivity
    have hj1_val : cnLhsMatrix N dt δ ω 0 j1 = -(δ 0 / spatialStep N ^ 2) := by simp [j1]
    rw [hj1_val, abs_neg, abs_of_nonneg (by positivity), abs_of_pos hdiag_pos, hdiag_val]
    have ht1 : 0 ≤ ω 0 / spatialStep N := div_nonneg hω0 hdx.le
    have ht2 : 0 ≤ ω 0 ^ 2 / (2 * δ 0) := by positivity
    linarith
  · by_cases hiN : (i : ℕ) = N
    · obtain rfl : i = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hiN
      let jP : Fin (N + 1) := ⟨N - 1, by omega⟩
      have hne : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) ≠ jP := by
        simp [Fin.ext_iff, jP]; omega
      have hmemP : jP ∈ Finset.univ.erase (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ jP⟩
      have hsplit := Finset.add_sum_erase
        (Finset.univ.erase (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)))
        (fun j ↦ |cnLhsMatrix N dt δ ω ⟨N, Nat.lt_succ_self N⟩ j|) hmemP
      have hrest : ∑ j ∈ (Finset.univ.erase (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1))).erase jP,
          |cnLhsMatrix N dt δ ω ⟨N, Nat.lt_succ_self N⟩ j| = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjP : j ≠ jP := (Finset.mem_erase.mp hj).1
        have hjN : j ≠ ⟨N, Nat.lt_succ_self N⟩ :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hjN' : (j : ℕ) ≠ N := fun h ↦ hjN (Fin.ext h)
        have hjP' : (j : ℕ) + 1 ≠ N := fun h ↦ hjP (Fin.ext (by simp [jP]; omega))
        simp [cnLhsMatrix_apply, hN_pos.ne', hjN', hjP']
      rw [← hsplit, hrest, add_zero]
      have hN1 : N - 1 ≠ N := by omega
      have hδN : 0 < δ ⟨N, Nat.lt_succ_self N⟩ := hδ ⟨N, Nat.lt_succ_self N⟩
      have hdiag_val : cnLhsMatrix N dt δ ω ⟨N, Nat.lt_succ_self N⟩ ⟨N, Nat.lt_succ_self N⟩ =
          1 / dt + δ ⟨N, Nat.lt_succ_self N⟩ / spatialStep N ^ 2 := by simp [hN_pos.ne']
      have hdiag_pos : 0 < cnLhsMatrix N dt δ ω ⟨N, Nat.lt_succ_self N⟩
          ⟨N, Nat.lt_succ_self N⟩ := by rw [hdiag_val]; positivity
      have hjP_val : cnLhsMatrix N dt δ ω ⟨N, Nat.lt_succ_self N⟩ jP =
          -(δ ⟨N, Nat.lt_succ_self N⟩ / spatialStep N ^ 2) := by
        simp [jP, hN_pos.ne', hN1, Nat.sub_add_cancel hN_pos]
      rw [hjP_val, abs_neg, abs_of_nonneg (by positivity), abs_of_pos hdiag_pos, hdiag_val]
      linarith
    · have hi₁ : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
      have hi₂ : (i : ℕ) < N := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hiN
      let jL : Fin (N + 1) := ⟨(i : ℕ) - 1, by omega⟩
      let jR : Fin (N + 1) := ⟨(i : ℕ) + 1, by omega⟩
      have hneL : jL ≠ i := by simp [Fin.ext_iff, jL]; omega
      have hneR : jR ≠ i := by simp [Fin.ext_iff, jR]
      have hneRL : jR ≠ jL := by simp [Fin.ext_iff, jL, jR]; omega
      have hmemL : jL ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hneL, Finset.mem_univ jL⟩
      have hs1 := Finset.add_sum_erase (Finset.univ.erase i)
        (fun j ↦ |cnLhsMatrix N dt δ ω i j|) hmemL
      have hmemR : jR ∈ (Finset.univ.erase i).erase jL :=
        Finset.mem_erase.mpr ⟨hneRL, Finset.mem_erase.mpr ⟨hneR, Finset.mem_univ jR⟩⟩
      have hs2 := Finset.add_sum_erase ((Finset.univ.erase i).erase jL)
        (fun j ↦ |cnLhsMatrix N dt δ ω i j|) hmemR
      have hrest : ∑ j ∈ ((Finset.univ.erase i).erase jL).erase jR,
          |cnLhsMatrix N dt δ ω i j| = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjR : j ≠ jR := (Finset.mem_erase.mp hj).1
        have hjL : j ≠ jL := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hjI : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp hj).2).2).1
        have h1 : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hjI (Fin.ext h)
        have h2 : (j : ℕ) + 1 ≠ (i : ℕ) := fun h ↦ hjL (Fin.ext (by simp [jL]; omega))
        have h3 : (i : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hjR (Fin.ext (by simp [jR]; omega))
        simp [cnLhsMatrix_apply, hi0, hiN, h1, h2, h3]
      rw [← hs1, ← hs2, hrest, add_zero]
      have hjL_val : cnLhsMatrix N dt δ ω i jL =
          -(δ i / (2 * spatialStep N ^ 2) + ω i / (4 * spatialStep N)) := by
        simp [jL, hi0, hiN, Nat.sub_add_cancel hi₁, show (i : ℕ) - 1 ≠ i by omega]
      have hjR_val : cnLhsMatrix N dt δ ω i jR =
          -(δ i / (2 * spatialStep N ^ 2) - ω i / (4 * spatialStep N)) := by
        simp [jR, hi0, hiN, show (i : ℕ) + 1 + 1 ≠ i by omega]
      have hdiag_val : cnLhsMatrix N dt δ ω i i = 1 / dt + δ i / spatialStep N ^ 2 := by
        simp [hi0, hiN]
      have hδi : 0 < δ i := hδ i
      have hωi : 0 ≤ ω i := hω i
      have hL_nn : 0 ≤ δ i / (2 * spatialStep N ^ 2) + ω i / (4 * spatialStep N) := by positivity
      have hR_nn : 0 ≤ δ i / (2 * spatialStep N ^ 2) - ω i / (4 * spatialStep N) := by
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hpec i, hdx]
      have hdiag_pos : 0 < cnLhsMatrix N dt δ ω i i := by rw [hdiag_val]; positivity
      rw [hjL_val, hjR_val, abs_neg, abs_neg, abs_of_nonneg hL_nn, abs_of_nonneg hR_nn,
        abs_of_pos hdiag_pos, hdiag_val]
      have hsum_off :
          (δ i / (2 * spatialStep N ^ 2) + ω i / (4 * spatialStep N)) +
            (δ i / (2 * spatialStep N ^ 2) - ω i / (4 * spatialStep N)) =
          δ i / spatialStep N ^ 2 := by ring
      linarith

/-- **Levy–Desplanques theorem** (strict row diagonal dominance implies invertibility): any square
real matrix `M : Matrix (Fin n) (Fin n) ℝ` with `∑ j ≠ i, |M i j| < |M i i|` for every row `i`
has injective `mulVec` and is therefore a unit (`IsUnit M`). -/
theorem isUnit_of_strictDiagDominant {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hdom : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |M i j| < |M i i|) : IsUnit M := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  by_contra hne
  let d : Fin n → ℝ := fun i ↦ x i - y i
  have hd_mul : M *ᵥ d = 0 := by
    have hsub : d = x - y := rfl
    rw [hsub, Matrix.mulVec_sub, hxy, sub_self]
  have hd_ne : ∃ i, d i ≠ 0 := by
    by_contra hall; push Not at hall; apply hne; ext i; exact sub_eq_zero.mp (hall i)
  obtain ⟨i₁, hi₁⟩ := hd_ne
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun i ↦ |d i|) ⟨i₁, Finset.mem_univ i₁⟩
  have hmax_pos : 0 < |d i₀| := lt_of_lt_of_le (abs_pos.mpr hi₁) (hi₀_max i₁ (Finset.mem_univ i₁))
  have hrow : M i₀ i₀ * d i₀ = -(∑ j ∈ Finset.univ.erase i₀, M i₀ j * d j) := by
    have hsum : ∑ j : Fin n, M i₀ j * d j = 0 := congr_fun hd_mul i₀
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ M i₀ j * d j) (Finset.mem_univ i₀)] at hsum
    linarith
  have hle : |M i₀ i₀| * |d i₀| ≤ (∑ j ∈ Finset.univ.erase i₀, |M i₀ j|) * |d i₀| := by
    calc |M i₀ i₀| * |d i₀|
        = |M i₀ i₀ * d i₀| := (abs_mul _ _).symm
      _ = |∑ j ∈ Finset.univ.erase i₀, M i₀ j * d j| := by rw [hrow, abs_neg]
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, |M i₀ j * d j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase i₀, |M i₀ j| * |d j| := by simp_rw [abs_mul]
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, |M i₀ j| * |d i₀| :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i₀, |M i₀ j|) * |d i₀| := (Finset.sum_mul _ _ _).symm
  have hlt : (∑ j ∈ Finset.univ.erase i₀, |M i₀ j|) * |d i₀| < |M i₀ i₀| * |d i₀| :=
    mul_lt_mul_of_pos_right (hdom i₀) hmax_pos
  linarith

/-- Invertibility of `cnLhsMatrix N dt δ ω` under `2 ≤ N`, `0 < dt`, `0 < δ`, `0 ≤ ω`, and the
cell Peclet bound `ω i * spatialStep N ≤ 2 * δ i`. -/
theorem isUnit_cnLhsMatrix {N : ℕ} (hN : 2 ≤ N) {dt : ℝ} (hdt : 0 < dt)
    {δ ω : Fin (N + 1) → ℝ} (hδ : ∀ i, 0 < δ i) (hω : ∀ i, 0 ≤ ω i)
    (hpec : ∀ i, ω i * spatialStep N ≤ 2 * δ i) :
    IsUnit (cnLhsMatrix N dt δ ω) :=
  isUnit_of_strictDiagDominant (cnLhsMatrix N dt δ ω)
    (cnLhsMatrix_strictDiagDominant hN hdt hδ hω hpec)

/-- **Existence and uniqueness of the Crank–Nicolson step**: under `2 ≤ N`, `0 < dt`, `0 < δ`,
`0 ≤ ω`, and the cell Peclet condition `ω i * spatialStep N ≤ 2 * δ i`, for every current state
`uCurr` and inlet feed rates `ζCurr, ζNext`, there exists a unique next state `uNext` satisfying
`IsCrankNicolsonStep`. -/
theorem existsUnique_cnStep {N : ℕ} (hN : 2 ≤ N) {dt : ℝ} (hdt : 0 < dt)
    {δ ω : Fin (N + 1) → ℝ} (hδ : ∀ i, 0 < δ i) (hω : ∀ i, 0 ≤ ω i)
    (hpec : ∀ i, ω i * spatialStep N ≤ 2 * δ i) (ζCurr ζNext : ℝ) (uCurr : Fin (N + 1) → ℝ) :
    ∃! uNext : Fin (N + 1) → ℝ, IsCrankNicolsonStep N hN dt δ ω ζCurr ζNext uCurr uNext := by
  have hu : IsUnit (cnLhsMatrix N dt δ ω) := isUnit_cnLhsMatrix hN hdt hδ hω hpec
  have hdet : IsUnit (cnLhsMatrix N dt δ ω).det :=
    (Matrix.isUnit_iff_isUnit_det (cnLhsMatrix N dt δ ω)).mp hu
  let rhs := (cnRhsMatrix N dt δ ω).mulVec uCurr + cnLoadVec N (δ 0) (ω 0) ζCurr ζNext
  refine ⟨(cnLhsMatrix N dt δ ω)⁻¹ *ᵥ rhs, ?_, fun uNext huNext ↦ ?_⟩
  · dsimp only
    rw [isCrankNicolsonStep_iff_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv (cnLhsMatrix N dt δ ω) hdet, Matrix.one_mulVec]
  · dsimp only at huNext
    rw [isCrankNicolsonStep_iff_mulVec] at huNext
    calc uNext
        = ((cnLhsMatrix N dt δ ω)⁻¹ * cnLhsMatrix N dt δ ω) *ᵥ uNext := by
          rw [Matrix.nonsing_inv_mul (cnLhsMatrix N dt δ ω) hdet, Matrix.one_mulVec]
      _ = (cnLhsMatrix N dt δ ω)⁻¹ *ᵥ (cnLhsMatrix N dt δ ω *ᵥ uNext) := by
          rw [Matrix.mulVec_mulVec]
      _ = (cnLhsMatrix N dt δ ω)⁻¹ *ᵥ rhs := by rw [huNext]

/-- **Steady-state preservation for constant density profiles**: when velocity and inlet feed rate
vanish (`ω = 0` and `ζCurr = ζNext = 0`), every constant nodal vector `fun _ ↦ c` satisfies
`IsCrankNicolsonStep`. -/
theorem cnStep_const_steady {N : ℕ} (hN : 2 ≤ N) (dt : ℝ) (δ : Fin (N + 1) → ℝ) (c : ℝ) :
    IsCrankNicolsonStep N hN dt δ 0 0 0 (fun _ ↦ c) (fun _ ↦ c) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isCrankNicolsonInlet_def]
    simp only [Pi.zero_apply, zero_div, add_zero, sub_zero]
    ring
  · intro i hi₁ hi₂
    rw [isCrankNicolsonInteriorAt_def, cnInteriorSecondDiff_def, cnInteriorFirstDiff_def]
    simp only [cnMidpoint_apply, Pi.zero_apply, zero_mul, sub_zero]
    ring
  · rw [isCrankNicolsonOutlet_def]
    ring

private lemma mulVec_nonneg_of_strictDiagDominant_zmatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i, 0 < M i i) (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |M i j| < |M i i|)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ (M *ᵥ x) i) : ∀ i, 0 ≤ x i := by
  by_contra hneg
  push Not at hneg
  obtain ⟨i₁, hi₁⟩ := hneg
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) x
    ⟨i₁, Finset.mem_univ i₁⟩
  have hx0_neg : x i₀ < 0 := lt_of_le_of_lt (hi₀_min i₁ (Finset.mem_univ i₁)) hi₁
  have hrow_sum_pos : 0 < M i₀ i₀ + ∑ j ∈ Finset.univ.erase i₀, M i₀ j := by
    have hdom0 := hdom i₀
    rw [abs_of_pos (hdiag i₀)] at hdom0
    have habs : ∑ j ∈ Finset.univ.erase i₀, |M i₀ j| =
        -(∑ j ∈ Finset.univ.erase i₀, M i₀ j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj ↦
        abs_of_nonpos (hoff i₀ j (Finset.mem_erase.mp hj).1.symm)
    linarith
  have hmul_le : (M *ᵥ x) i₀ ≤ (M i₀ i₀ + ∑ j ∈ Finset.univ.erase i₀, M i₀ j) * x i₀ := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ (fun j ↦ M i₀ j * x j)
      (Finset.mem_univ i₀), add_mul, Finset.sum_mul]
    have hoff_le : ∑ j ∈ Finset.univ.erase i₀, M i₀ j * x j ≤
        ∑ j ∈ Finset.univ.erase i₀, M i₀ j * x i₀ :=
      Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonpos_left (hi₀_min j (Finset.mem_univ j))
          (hoff i₀ j (Finset.mem_erase.mp hj).1.symm)
    linarith
  have hmul_neg : (M i₀ i₀ + ∑ j ∈ Finset.univ.erase i₀, M i₀ j) * x i₀ < 0 :=
    mul_neg_of_pos_of_neg hrow_sum_pos hx0_neg
  linarith [hx i₀]

/-- **Discrete positivity preservation (M-matrix / CFL maximum principle)**: under `2 ≤ N`,
`0 < dt`, `0 < δ`, `0 ≤ ω`, cell Peclet bound `ω i * spatialStep N ≤ 2 * δ i`, and the
explicit-step CFL condition making the diagonal entries of `cnRhsMatrix` nonnegative, nonnegative
initial density `uCurr ≥ 0` and nonnegative inlet feed rates `ζCurr, ζNext ≥ 0` yield
`uNext ≥ 0`. -/
theorem cnStep_nonneg_of_cfl {N : ℕ} (hN : 2 ≤ N) {dt : ℝ} (hdt : 0 < dt)
    {δ ω : Fin (N + 1) → ℝ} (hδ : ∀ i, 0 < δ i) (hω : ∀ i, 0 ≤ ω i)
    (hpec : ∀ i, ω i * spatialStep N ≤ 2 * δ i)
    (hcfl₀ : δ 0 / spatialStep N ^ 2 + ω 0 / spatialStep N + ω 0 ^ 2 / (2 * δ 0) ≤ 1 / dt)
    (hcfl_int : ∀ i : Fin (N + 1), i ≠ 0 → δ i / spatialStep N ^ 2 ≤ 1 / dt)
    {ζCurr ζNext : ℝ} (hζCurr : 0 ≤ ζCurr) (hζNext : 0 ≤ ζNext)
    {uCurr uNext : Fin (N + 1) → ℝ} (huCurr : ∀ i, 0 ≤ uCurr i)
    (hstep : IsCrankNicolsonStep N hN dt δ ω ζCurr ζNext uCurr uNext) :
    ∀ i, 0 ≤ uNext i := by
  have hN_pos : 0 < N := by omega
  have hdx : 0 < spatialStep N := spatialStep_pos hN_pos
  have hdt_pos : 0 < 1 / dt := one_div_pos.mpr hdt
  have hsys := (isCrankNicolsonStep_iff_mulVec N hN dt δ ω ζCurr ζNext uCurr uNext).mp hstep
  have hdiag : ∀ i : Fin (N + 1), 0 < cnLhsMatrix N dt δ ω i i := fun i ↦ by
    have hδ0 : 0 < δ 0 := hδ 0; have hω0 : 0 ≤ ω 0 := hω 0; have hδi : 0 < δ i := hδ i
    simp only [cnLhsMatrix_apply]
    split_ifs <;> positivity
  have hoff : ∀ i j : Fin (N + 1), i ≠ j → cnLhsMatrix N dt δ ω i j ≤ 0 := fun i j hij ↦ by
    have hδ0 : 0 < δ 0 := hδ 0; have hδi : 0 < δ i := hδ i; have hωi : 0 ≤ ω i := hω i
    have hij_val : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hij (Fin.ext h.symm)
    simp only [cnLhsMatrix_apply]
    by_cases hi0 : (i : ℕ) = 0
    · by_cases hj0 : (j : ℕ) = 0
      · exact absurd hj0 (by simpa [hi0] using hij_val)
      · simp only [hi0, ↓reduceIte, hj0]; split_ifs
        · rw [neg_nonpos]; positivity
        · exact le_rfl
    · by_cases hiN : (i : ℕ) = N
      · by_cases hjN : (j : ℕ) = N
        · exact absurd hjN (by simpa [hiN] using hij_val)
        · simp only [↓reduceIte, hiN, hN_pos.ne', hjN]; split_ifs
          · rw [neg_nonpos]; positivity
          · exact le_rfl
      · simp only [hi0, ↓reduceIte, hiN, hij_val]; split_ifs
        · rw [neg_nonpos]; positivity
        · rw [neg_nonpos, sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hpec i, hdx]
        · exact le_rfl
  have hrhs_nn : ∀ i j : Fin (N + 1), 0 ≤ cnRhsMatrix N dt δ ω i j := fun i j ↦ by
    have hδ0 : 0 < δ 0 := hδ 0; have hδi : 0 < δ i := hδ i; have hωi : 0 ≤ ω i := hω i
    simp only [cnRhsMatrix_apply]
    by_cases hi0 : (i : ℕ) = 0
    · simp only [hi0, ↓reduceIte]; split_ifs
      · linarith
      · positivity
      · exact le_rfl
    · have hi_ne : i ≠ 0 := fun h ↦ hi0 (by simp [h])
      by_cases hiN : (i : ℕ) = N
      · simp only [↓reduceIte, hiN, hN_pos.ne']; split_ifs
        · linarith [hcfl_int i hi_ne]
        · positivity
        · exact le_rfl
      · simp only [hi0, ↓reduceIte, hiN]; split_ifs
        · linarith [hcfl_int i hi_ne]
        · positivity
        · rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hpec i, hdx]
        · exact le_rfl
  have hload_nn : ∀ i : Fin (N + 1), 0 ≤ cnLoadVec N (δ 0) (ω 0) ζCurr ζNext i := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; rw [cnLoadVec_zero]
      have hδ0 : 0 < δ 0 := hδ 0; have hω0 : 0 ≤ ω 0 := hω 0
      exact mul_nonneg (by positivity) (add_nonneg hζCurr hζNext)
    · rw [cnLoadVec_of_ne_zero _ _ _ _ hi]
  have hrhs_mul_nn : ∀ i : Fin (N + 1), 0 ≤ (cnLhsMatrix N dt δ ω *ᵥ uNext) i := fun i ↦ by
    rw [hsys, Pi.add_apply]
    refine add_nonneg ?_ (hload_nn i)
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hrhs_nn i j) (huCurr j)
  exact mulVec_nonneg_of_strictDiagDominant_zmatrix (cnLhsMatrix N dt δ ω) hdiag hoff
    (cnLhsMatrix_strictDiagDominant hN hdt hδ hω hpec) hrhs_mul_nn

/-- **Concrete `N = 2` non-vacuity witness** on the 3-node spatial grid (`dx = 1 / 2`) with
`dt = 1 / 16`, `δ ≡ 1`, `ω ≡ 1`, `uCurr ≡ 1`, `ζCurr = ζNext = 1`: verifies strict diagonal
dominance, invertibility of `cnLhsMatrix`, existence and uniqueness of `uNext`, nonnegativity
`0 ≤ uNext i`, and exact steady-state agreement `uNext ≡ 1`. -/
theorem cnStep_two_witness :
    let δ : Fin 3 → ℝ := fun _ ↦ 1
    let ω : Fin 3 → ℝ := fun _ ↦ 1
    let uCurr : Fin 3 → ℝ := fun _ ↦ 1
    IsUnit (cnLhsMatrix 2 (1 / 16) δ ω) ∧
      (∃! uNext : Fin 3 → ℝ, IsCrankNicolsonStep 2 (le_refl 2) (1 / 16) δ ω 1 1 uCurr uNext) ∧
      (∀ uNext : Fin 3 → ℝ,
        IsCrankNicolsonStep 2 (le_refl 2) (1 / 16) δ ω 1 1 uCurr uNext →
        uNext = uCurr ∧ ∀ i, 0 ≤ uNext i) := by
  intro δ ω uCurr
  have hdt : (0 : ℝ) < 1 / 16 := by norm_num
  have hδ : ∀ i : Fin 3, 0 < δ i := fun _ ↦ by norm_num
  have hω : ∀ i : Fin 3, 0 ≤ ω i := fun _ ↦ by norm_num
  have hpec : ∀ i : Fin 3, ω i * spatialStep 2 ≤ 2 * δ i := fun _ ↦ by
    norm_num [δ, ω, spatialStep_def]
  have hcfl₀ : δ 0 / spatialStep 2 ^ 2 + ω 0 / spatialStep 2 + ω 0 ^ 2 / (2 * δ 0) ≤
      1 / (1 / 16 : ℝ) := by
    norm_num [δ, ω, spatialStep_def]
  have hcfl_int : ∀ i : Fin 3, i ≠ 0 → δ i / spatialStep 2 ^ 2 ≤ 1 / (1 / 16 : ℝ) :=
    fun _ _ ↦ by norm_num [δ, spatialStep_def]
  have huniq := existsUnique_cnStep (le_refl 2) hdt hδ hω hpec 1 1 uCurr
  have hsteady : IsCrankNicolsonStep 2 (le_refl 2) (1 / 16) δ ω 1 1 uCurr uCurr := by
    refine ⟨?_, ?_, ?_⟩
    · norm_num [IsCrankNicolsonInlet, δ, ω, uCurr, spatialStep_def]
    · intro i hi₁ hi₂
      have hi_eq : i = 1 := by omega
      subst hi_eq
      norm_num [IsCrankNicolsonInteriorAt, cnInteriorSecondDiff_def, cnInteriorFirstDiff_def,
        cnMidpoint_apply, δ, ω, uCurr, spatialStep_def]
    · norm_num [IsCrankNicolsonOutlet, δ, uCurr, spatialStep_def]
  refine ⟨isUnit_cnLhsMatrix (le_refl 2) hdt hδ hω hpec, huniq, fun uNext huNext ↦ ?_⟩
  have heq : uNext = uCurr := huniq.unique huNext hsteady
  have hnn : ∀ i, 0 ≤ uNext i := cnStep_nonneg_of_cfl (le_refl 2) hdt hδ hω hpec hcfl₀ hcfl_int
    (by norm_num) (by norm_num) (fun _ ↦ by norm_num) huNext
  exact ⟨heq, hnn⟩

end TridiagonalSystem

end Papers.arxiv_2610_35206
