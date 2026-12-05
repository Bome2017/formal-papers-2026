module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pezzella Mario, "Stable Positive Integral
   Deferred Correction Methods for Positive Dynamical Systems", arXiv:2606.29523,
   https://arxiv.org/abs/2606.29523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29523.QuadratureAndEquilibria

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Linear and Nonlinear Stability Analysis of SPIDeC Methods

This module formalizes Section 5 of `arXiv:2606.29523v1` (under standard Lean axioms):

1. **Linear stability and exact semigroup preservation**: exact solution reproduction for the
   complex scalar Dahlquist problem, `A`-stability and `L`-stability of the exponential
   amplification factor `exp(z)`, real specialization, and exact semigroup preservation for
   diagonal linear systems.
2. **Nonlinear stability and logarithmic contractivity**: equivalence of the SPIDeC collocation
   system with an implicit Runge--Kutta collocation method in logarithmic coordinates,
   compact log-Euclidean / Euclidean metric equivalence, continuous logarithmic contractivity,
   unconditional contractivity (and strict contractivity for `ν < 0`) of algebraically stable
   collocation maps (specialized to right Gauss--Radau nodes), and conditional contractivity of
   the predictor step. The `N_k`-sweep contractivity analysis is formalized in `SweepContractivity`.

## Main declarations

* `Papers.arxiv_2606_29523.dahlquistSpidecStage`,
  `Papers.arxiv_2606_29523.dahlquistSpidecTrajectory`,
  `Papers.arxiv_2606_29523.dahlquistSpidecStage_eq`,
  `Papers.arxiv_2606_29523.dahlquistSpidecTrajectory_eq`,
  `Papers.arxiv_2606_29523.isAStableAmplification_exp`,
  `Papers.arxiv_2606_29523.tendsto_norm_exp_re_atBot`: Dahlquist exact integration and
  `A`/`L`-stability.
* `Papers.arxiv_2606_29523.diagLinearField`, `Papers.arxiv_2606_29523.diagLinearSol`,
  `Papers.arxiv_2606_29523.isODESolutionOn_diagLinearSol`,
  `Papers.arxiv_2606_29523.isPositiveInvariant_diagLinearField`,
  `Papers.arxiv_2606_29523.spidecStage_diagLinear_eq`,
  `Papers.arxiv_2606_29523.spidecTrajectory_diagLinear_eq`: diagonal linear semigroups.
* `Papers.arxiv_2606_29523.isStageSolution_vecLog_collocationStages`,
  `Papers.arxiv_2606_29523.vecLog_collocationMap_eq_stageOut`: logarithmic RK formulation.
* `Papers.arxiv_2606_29523.logMetric_equiv_euclidean_on_compact`,
  `Papers.arxiv_2606_29523.logMetric_continuous_contractivity`: metric equivalence and
  continuous logarithmic contractivity.
* `Papers.arxiv_2606_29523.collocationMap_logMetric_le`,
  `Papers.arxiv_2606_29523.collocationMap_logMetric_lt`,
  `Papers.arxiv_2606_29523.collocationMap_radauRight_logMetric_le`,
  `Papers.arxiv_2606_29523.collocationMap_radauRight_logMetric_lt`: collocation contractivity.
* `Papers.arxiv_2606_29523.spidecStep_zero_logMetric_le`,
  `Papers.arxiv_2606_29523.spidecStep_zero_nonexpansive`,
  `Papers.arxiv_2606_29523.spidecStep_zero_strict_contractive`: predictor contractivity.

## Source correspondence

* `Preprint.tex` (`arXiv:2606.29523v1`), Sections 5.1--5.2.4:
  - `\label{eq:Dal_Problem}`, `\label{Thm:Linear_Stability}`: `dahlquistSol`,
    `dahlquistAmplification`, `dahlquistSpidecStage`, `dahlquistSpidecTrajectory`,
    `dahlquistSpidecStage_eq`, `dahlquistSpidecTrajectory_eq`, `isAStableAmplification_exp`,
    `tendsto_norm_exp_re_atBot`.
  - `\label{eq:Diag_Lin_Sys}`: `diagLinearField`, `diagLinearSol`,
    `isODESolutionOn_diagLinearSol`, `isPositiveInvariant_diagLinearField`,
    `spidecStage_diagLinear_eq`, `spidecTrajectory_diagLinear_eq`.
  - `\label{prop:RK_Log}`, `\label{eq:RK_Log}`: `isStageSolution_vecLog_collocationStages`,
    `vecLog_collocationMap_eq_stageOut`.
  - `\label{eq:distance}`, `\label{eq:ContContractivity}`: `logMetric_equiv_euclidean_on_compact`,
    `logMetric_continuous_contractivity`.
  - `\label{thm:NonlinContr}`, `\label{eq:ContractColloc}`: `collocationMap_logMetric_le`,
    `collocationMap_logMetric_lt`, `collocationMap_radauRight_logMetric_le`,
    `collocationMap_radauRight_logMetric_lt`.
  - `\label{thm:PredContr}`, `\label{eq:PredContract}`: `spidecStep_zero_logMetric_le`,
    `spidecStep_zero_nonexpansive`, `spidecStep_zero_strict_contractive`.

## Formalization Notes

None in Sections 5.1--5.2.4 (see `Papers.arxiv_2606_29523.SweepContractivity` for Section 5.2.5
`\label{thm:NkContract}`).
-/

public section

namespace Papers.arxiv_2606_29523

open Finset
open scoped Matrix

private lemma hasDerivAt_pi_of {ι : Type*} {f : ℝ → ι → ℝ} {f' : ι → ℝ} {t : ℝ}
    (hf : ∀ i : ι, HasDerivAt (fun s ↦ f s i) (f' i) t) :
    HasDerivAt f f' t := by
  have h : HasFDerivAt (fun s i ↦ f s i)
      (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (f' i)) t :=
    hasFDerivAt_pi.mpr fun i ↦ (hf i).hasFDerivAt
  simpa [ContinuousLinearMap.pi_apply, ContinuousLinearMap.smulRight_apply] using h.hasDerivAt

private lemma hasDerivWithinAt_pi_of {ι : Type*} {f : ℝ → ι → ℝ} {f' : ι → ℝ}
    {s : Set ℝ} {t : ℝ}
    (hf : ∀ i : ι, HasDerivWithinAt (fun x ↦ f x i) (f' i) s t) :
    HasDerivWithinAt f f' s t := by
  have h : HasFDerivWithinAt (fun x i ↦ f x i)
      (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (f' i)) s t :=
    hasFDerivWithinAt_pi.mpr fun i ↦ (hf i).hasFDerivWithinAt
  simpa [ContinuousLinearMap.pi_apply, ContinuousLinearMap.smulRight_apply] using
    h.hasDerivWithinAt

private lemma icc_mem_nhdsWithin_ici {s T : ℝ} (hs : s ∈ Set.Ico 0 T) :
    Set.Icc (0 : ℝ) T ∈ nhdsWithin s (Set.Ici s) :=
  mem_nhdsWithin.mpr ⟨Set.Iio T, isOpen_Iio, hs.2, fun _ hx ↦ ⟨hs.1.trans hx.2, hx.1.le⟩⟩

/-! ### 5.1 Linear Stability and Exact Semigroup Preservation -/

/-- Exact solution `y(t) = exp(t * λ)` of the complex scalar Dahlquist problem `y' = λ y`,
`y(0) = 1`. -/
noncomputable def dahlquistSol (lam : ℂ) (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * lam)

theorem dahlquistSol_def (lam : ℂ) (t : ℝ) :
    dahlquistSol lam t = Complex.exp ((t : ℂ) * lam) := by rfl

@[simp, grind =]
theorem dahlquistSol_apply (lam : ℂ) (t : ℝ) :
    dahlquistSol lam t = Complex.exp ((t : ℂ) * lam) := by rfl

theorem dahlquistSol_zero (lam : ℂ) : dahlquistSol lam 0 = 1 := by
  simp

/-- `dahlquistSol lam` solves `y'(t) = λ * y(t)`. -/
theorem hasDerivAt_dahlquistSol (lam : ℂ) (t : ℝ) :
    HasDerivAt (dahlquistSol lam) (lam * dahlquistSol lam t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * lam) (1 * lam) t :=
    (Complex.ofRealCLM.hasDerivAt).mul_const lam
  have hcomp : HasDerivAt (dahlquistSol lam) (Complex.exp ((t : ℂ) * lam) * (1 * lam)) t :=
    (Complex.hasDerivAt_exp ((t : ℂ) * lam)).comp t hlin
  refine hcomp.congr_deriv ?_
  rw [dahlquistSol_apply]
  ring

/-- Stability amplification function `R(z) = exp(z)` of the SPIDeC scheme. -/
noncomputable def dahlquistAmplification : ℂ → ℂ :=
  Complex.exp

theorem dahlquistAmplification_def : dahlquistAmplification = Complex.exp := by rfl

@[simp, grind =]
theorem dahlquistAmplification_apply (z : ℂ) : dahlquistAmplification z = Complex.exp z := by rfl

/-- Complex SPIDeC stages `y_{λ(k)}^{n,m}` applied to the scalar Dahlquist ODE `y' = λ y`. -/
noncomputable def dahlquistSpidecStage {M : ℕ} (lam : ℂ) (τ : Fin (M + 1) → ℝ) (h : ℝ) :
    ℕ → ℂ → Fin (M + 1) → ℂ
  | 0, y => fun m ↦ y * Complex.exp ((h : ℂ) * (τ m : ℂ) * ((lam * y) / y))
  | k + 1, y => fun m ↦
      y * Complex.exp ((h : ℂ) * ∑ j : Fin (M + 1),
        (quadMatrix τ m j : ℂ) *
          ((lam * dahlquistSpidecStage lam τ h k y j) /
            dahlquistSpidecStage lam τ h k y j))

@[simp, grind =]
theorem dahlquistSpidecStage_zero {M : ℕ} (lam : ℂ) (τ : Fin (M + 1) → ℝ) (h : ℝ) (y : ℂ) :
    dahlquistSpidecStage lam τ h 0 y =
      fun m ↦ y * Complex.exp ((h : ℂ) * (τ m : ℂ) * ((lam * y) / y)) := by rfl

@[simp, grind =]
theorem dahlquistSpidecStage_succ {M : ℕ} (lam : ℂ) (τ : Fin (M + 1) → ℝ) (h : ℝ) (k : ℕ)
    (y : ℂ) :
    dahlquistSpidecStage lam τ h (k + 1) y = fun m ↦
      y * Complex.exp ((h : ℂ) * ∑ j : Fin (M + 1),
        (quadMatrix τ m j : ℂ) *
          ((lam * dahlquistSpidecStage lam τ h k y j) /
            dahlquistSpidecStage lam τ h k y j)) := by rfl

/-- Multi-step SPIDeC numerical trajectory `{y_λ^n}` on the complex Dahlquist test problem. -/
noncomputable def dahlquistSpidecTrajectory {M : ℕ} (lam : ℂ) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (Nk : ℕ) (y₀ : ℂ) : ℕ → ℂ
  | 0 => y₀
  | n + 1 =>
      dahlquistSpidecStage lam τ h Nk (dahlquistSpidecTrajectory lam τ h Nk y₀ n) (Fin.last M)

@[simp, grind =]
theorem dahlquistSpidecTrajectory_zero {M : ℕ} (lam : ℂ) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (Nk : ℕ) (y₀ : ℂ) :
    dahlquistSpidecTrajectory lam τ h Nk y₀ 0 = y₀ := by rfl

@[simp, grind =]
theorem dahlquistSpidecTrajectory_succ {M : ℕ} (lam : ℂ) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (Nk : ℕ) (y₀ : ℂ) (n : ℕ) :
    dahlquistSpidecTrajectory lam τ h Nk y₀ (n + 1) =
      dahlquistSpidecStage lam τ h Nk (dahlquistSpidecTrajectory lam τ h Nk y₀ n)
        (Fin.last M) := by rfl

/-- Exact stage invariance on the complex Dahlquist equation: for distinct nodes `τ`, every sweep
`k` and stage `m` satisfies `y_{λ(k)}^{n,m} = y_λ^n * exp(h * τ_m * λ)`. -/
theorem dahlquistSpidecStage_eq {M : ℕ} {τ : Fin (M + 1) → ℝ} (hτ : Function.Injective τ)
    (lam : ℂ) (h : ℝ) (k : ℕ) (y₀ : ℂ) (m : Fin (M + 1)) :
    dahlquistSpidecStage lam τ h k y₀ m = y₀ * Complex.exp ((h : ℂ) * (τ m : ℂ) * lam) := by
  by_cases hy₀ : y₀ = 0
  · subst hy₀
    cases k with
    | zero => simp
    | succ k => simp
  · induction k generalizing m with
    | zero =>
      rw [dahlquistSpidecStage_zero]
      simp [mul_div_cancel_right₀ lam hy₀]
    | succ k ih =>
      rw [dahlquistSpidecStage_succ]
      have hne : ∀ j : Fin (M + 1), dahlquistSpidecStage lam τ h k y₀ j ≠ 0 := fun j ↦ by
        rw [ih j]
        exact mul_ne_zero hy₀ (Complex.exp_ne_zero _)
      have hterm : ∀ j : Fin (M + 1),
          (quadMatrix τ m j : ℂ) *
            ((lam * dahlquistSpidecStage lam τ h k y₀ j) /
              dahlquistSpidecStage lam τ h k y₀ j) =
            (quadMatrix τ m j : ℂ) * lam := fun j ↦ by
        rw [mul_div_cancel_right₀ lam (hne j)]
      simp_rw [hterm, ← Finset.sum_mul]
      have hsum : (∑ j : Fin (M + 1), (quadMatrix τ m j : ℂ)) = (τ m : ℂ) := by
        exact_mod_cast sum_quadMatrix_eq_node hτ m
      rw [hsum, mul_assoc]

/-- Exact trajectory reproduction for general initial value `y₀ : ℂ` when `τ (Fin.last M) = 1`. -/
theorem dahlquistSpidecTrajectory_eq_mul {M : ℕ} {τ : Fin (M + 1) → ℝ}
    (hτ : Function.Injective τ) (hτM : τ (Fin.last M) = 1) (lam : ℂ) (h : ℝ) (Nk : ℕ)
    (y₀ : ℂ) (n : ℕ) :
    dahlquistSpidecTrajectory lam τ h Nk y₀ n =
      y₀ * Complex.exp ((n : ℂ) * (h : ℂ) * lam) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dahlquistSpidecTrajectory_succ, dahlquistSpidecStage_eq hτ, hτM, ih, mul_assoc,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- Exact Dahlquist semigroup reproduction: for injective `τ`
with `τ_M = 1`, `y_λ^n = exp(n h λ)` for all `h`, `M`, `N_k`, and `n`. -/
theorem dahlquistSpidecTrajectory_eq {M : ℕ} {τ : Fin (M + 1) → ℝ}
    (hτ : Function.Injective τ) (hτM : τ (Fin.last M) = 1) (lam : ℂ) (h : ℝ) (Nk n : ℕ) :
    dahlquistSpidecTrajectory lam τ h Nk 1 n = Complex.exp ((n : ℂ) * (h : ℂ) * lam) := by
  simpa using dahlquistSpidecTrajectory_eq_mul hτ hτM lam h Nk 1 n

/-- Connection between `dahlquistSpidecTrajectory` and `dahlquistSol` at `t_n = n h`. -/
theorem dahlquistSpidecTrajectory_eq_dahlquistSol {M : ℕ} {τ : Fin (M + 1) → ℝ}
    (hτ : Function.Injective τ) (hτM : τ (Fin.last M) = 1) (lam : ℂ) (h : ℝ) (Nk n : ℕ) :
    dahlquistSpidecTrajectory lam τ h Nk 1 n = dahlquistSol lam (n * h) := by
  rw [dahlquistSpidecTrajectory_eq hτ hτM, dahlquistSol_def]
  push_cast
  ring_nf

/-- Real specialization connecting `spidecStage` on `N = 1`, `f(y) = λ • y` with
`dahlquistSpidecStage`. -/
theorem spidecStage_real_dahlquist_coe {M : ℕ} (lam : ℝ) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (k : ℕ) (y₀ : EuclideanSpace ℝ (Fin 1)) (m : Fin (M + 1)) :
    (spidecStage (fun y : EuclideanSpace ℝ (Fin 1) ↦ lam • y) τ h k y₀ m 0 : ℂ) =
      dahlquistSpidecStage (lam : ℂ) τ h k (y₀ 0 : ℂ) m := by
  induction k generalizing m with
  | zero =>
    rw [spidecStage_zero, spidecPredictor_apply, growthRate_apply, dahlquistSpidecStage_zero]
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_div]
  | succ k ih =>
    rw [spidecStage_succ, spidecSweepStep_apply, dahlquistSpidecStage_succ]
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sum,
      Complex.ofReal_div, growthRate_apply, PiLp.smul_apply, smul_eq_mul, ih]

/-- Real specialization connecting `spidecTrajectory` on `N = 1`, `f(y) = λ • y` with
`dahlquistSpidecTrajectory`. -/
theorem spidecTrajectory_real_dahlquist_coe {M : ℕ} (lam : ℝ) (τ : Fin (M + 1) → ℝ) (h : ℝ)
    (Nk : ℕ) (y₀ : EuclideanSpace ℝ (Fin 1)) (n : ℕ) :
    (spidecTrajectory (fun y : EuclideanSpace ℝ (Fin 1) ↦ lam • y) τ h Nk y₀ n 0 : ℂ) =
      dahlquistSpidecTrajectory (lam : ℂ) τ h Nk (y₀ 0 : ℂ) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [spidecTrajectory_succ, spidecStep_apply, dahlquistSpidecTrajectory_succ,
      spidecStage_real_dahlquist_coe, ih]

/-- In the open left half-plane `Re(z) < 0`, `‖R(z)‖ < 1`. -/
theorem norm_dahlquistAmplification_lt_one {z : ℂ} (hz : z.re < 0) :
    ‖dahlquistAmplification z‖ < 1 := by
  rw [dahlquistAmplification_apply, Complex.norm_exp]
  exact Real.exp_lt_one_iff.mpr hz

/-- The exponential stability function `Complex.exp` is `A`-stable. -/
theorem isAStableAmplification_exp : Dahlquist.IsAStableAmplification Complex.exp := by
  rw [Dahlquist.isAStableAmplification_iff]
  intro z hz
  rw [Complex.norm_exp]
  exact Real.exp_le_one_iff.mpr hz

/-- `L`-stability of the exponential stability function: `‖exp(z)‖ → 0` as `Re(z) → -∞`. -/
theorem tendsto_norm_exp_re_atBot :
    Filter.Tendsto (fun z : ℂ ↦ ‖Complex.exp z‖) (Filter.comap Complex.re Filter.atBot)
      (nhds 0) := by
  simp_rw [Complex.norm_exp]
  exact Real.tendsto_exp_atBot.comp Filter.tendsto_comap

/-- Diagonal linear vector field `f(y) = Λ y` on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def diagLinearField {N : ℕ} (Λ : Fin N → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ Λ i * y i)

theorem diagLinearField_def {N : ℕ} (Λ : Fin N → ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    diagLinearField Λ y = WithLp.toLp 2 (fun i ↦ Λ i * y i) := by rfl

@[simp, grind =]
theorem diagLinearField_apply {N : ℕ} (Λ : Fin N → ℝ) (y : EuclideanSpace ℝ (Fin N))
    (i : Fin N) : diagLinearField Λ y i = Λ i * y i := by rfl

/-- Exact diagonal linear semigroup trajectory `y(t) = exp(t Λ) y₀`. -/
noncomputable def diagLinearSol {N : ℕ} (Λ : Fin N → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ y₀ i * Real.exp (t * Λ i))

theorem diagLinearSol_def {N : ℕ} (Λ : Fin N → ℝ) (y₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    diagLinearSol Λ y₀ t = WithLp.toLp 2 (fun i ↦ y₀ i * Real.exp (t * Λ i)) := by rfl

@[simp, grind =]
theorem diagLinearSol_apply {N : ℕ} (Λ : Fin N → ℝ) (y₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (i : Fin N) : diagLinearSol Λ y₀ t i = y₀ i * Real.exp (t * Λ i) := by rfl

@[simp]
theorem diagLinearSol_zero {N : ℕ} (Λ : Fin N → ℝ) (y₀ : EuclideanSpace ℝ (Fin N)) :
    diagLinearSol Λ y₀ 0 = y₀ := by
  ext i; simp

/-- `diagLinearSol Λ y₀` solves the diagonal linear system `y' = diagLinearField Λ y` on
`[0, T]`. -/
theorem isODESolutionOn_diagLinearSol {N : ℕ} (Λ : Fin N → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    IsODESolutionOn (diagLinearField Λ) (diagLinearSol Λ y₀) T := by
  have hderiv : ∀ t : ℝ, HasDerivAt (diagLinearSol Λ y₀)
      (diagLinearField Λ (diagLinearSol Λ y₀ t)) t := fun t ↦ by
    have hpi : HasDerivAt (fun s : ℝ ↦ fun i : Fin N ↦ y₀ i * Real.exp (s * Λ i))
        (fun i : Fin N ↦ Λ i * (y₀ i * Real.exp (t * Λ i))) t := by
      refine hasDerivAt_pi_of fun i ↦ ?_
      have harg : HasDerivAt (fun s : ℝ ↦ s * Λ i) (1 * Λ i) t :=
        (hasDerivAt_id t).mul_const (Λ i)
      simpa [mul_left_comm, mul_comm, mul_assoc] using
        ((Real.hasDerivAt_exp (t * Λ i)).comp t harg).const_mul (y₀ i)
    have hcomp := (EuclideanSpace.equiv (Fin N) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi
    have heq_fun : ((EuclideanSpace.equiv (Fin N) ℝ).symm ∘
        fun s i ↦ y₀ i * Real.exp (s * Λ i)) = diagLinearSol Λ y₀ := by
      ext s i; rfl
    have heq_val : ((EuclideanSpace.equiv (Fin N) ℝ).symm
        (fun i ↦ Λ i * (y₀ i * Real.exp (t * Λ i)))) =
        diagLinearField Λ (diagLinearSol Λ y₀ t) := by
      ext i; simp [diagLinearField_apply, diagLinearSol_apply, mul_comm]
    exact heq_val ▸ heq_fun ▸ hcomp
  rw [isODESolutionOn_iff]
  exact ⟨(continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn,
    fun t _ ↦ (hderiv t).hasDerivWithinAt⟩

private lemma lipschitzWith_diagLinearField {N : ℕ} (Λ : Fin N → ℝ) :
    LipschitzWith (Finset.univ.sup fun i : Fin N ↦ ‖Λ i‖₊) (diagLinearField Λ) := by
  let L : NNReal := Finset.univ.sup fun i : Fin N ↦ ‖Λ i‖₊
  refine lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖diagLinearField Λ u - diagLinearField Λ v‖ ^ 2 ≤ ((L : ℝ) * ‖u - v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    change (diagLinearField Λ u i - diagLinearField Λ v i) ^ 2 ≤ (L : ℝ) ^ 2 * (u i - v i) ^ 2
    rw [diagLinearField_apply, diagLinearField_apply, ← mul_sub, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hle : |Λ i| ≤ (L : ℝ) := by
      exact_mod_cast (Finset.le_sup (f := fun j : Fin N ↦ ‖Λ j‖₊) (Finset.mem_univ i))
    have hmul := mul_self_le_mul_self (abs_nonneg (Λ i)) hle
    nlinarith [sq_abs (Λ i)]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- `strictPosOrthant N` is forward invariant for `diagLinearField Λ`. -/
theorem isPositiveInvariant_diagLinearField {N : ℕ} (Λ : Fin N → ℝ) (T : ℝ) :
    IsPositiveInvariant (diagLinearField Λ) T := by
  rw [isPositiveInvariant_def]
  intro y₀ hy₀ y hy0 hy_ode t ht
  have hL : ODE.IsOneSidedLipschitzOn (diagLinearField Λ)
      (Finset.univ.sup fun i : Fin N ↦ ‖Λ i‖₊ : NNReal) Set.univ :=
    (lipschitzWith_diagLinearField Λ).isOneSidedLipschitzOn Set.univ
  have hy_sol := isODESolutionOn_diagLinearSol Λ y₀ T
  have heq : Set.EqOn y (diagLinearSol Λ y₀) (Set.Icc 0 T) :=
    ODE.solution_unique_of_isOneSidedLipschitzOn (v := fun _ ↦ diagLinearField Λ)
      (s := fun _ ↦ Set.univ) (fun _ _ ↦ hL)
      (isODESolutionOn_iff.mp hy_ode).1
      (fun s hs ↦ ((isODESolutionOn_iff.mp hy_ode).2 s
        ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (icc_mem_nhdsWithin_ici hs))
      (fun _ _ ↦ Set.mem_univ _)
      (isODESolutionOn_iff.mp hy_sol).1
      (fun s hs ↦ ((isODESolutionOn_iff.mp hy_sol).2 s
        ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (icc_mem_nhdsWithin_ici hs))
      (fun _ _ ↦ Set.mem_univ _)
      (by simp [hy0])
  rw [heq ht, mem_strictPosOrthant_iff]
  intro i
  rw [diagLinearSol_apply]
  exact mul_pos (mem_strictPosOrthant_iff.mp hy₀ i) (Real.exp_pos _)

/-- One-step SPIDeC stage formula on a diagonal linear system. -/
theorem spidecStage_diagLinear_oneStep_eq {N M : ℕ} {τ : Fin (M + 1) → ℝ}
    (hτ : Function.Injective τ) (Λ : Fin N → ℝ) (h : ℝ) (k : ℕ)
    (y₀ : EuclideanSpace ℝ (Fin N)) (m : Fin (M + 1)) :
    spidecStage (diagLinearField Λ) τ h k y₀ m = diagLinearSol Λ y₀ (h * τ m) := by
  ext i
  rw [diagLinearSol_apply]
  by_cases hy₀ : y₀ i = 0
  · cases k with
    | zero => simp [hy₀]
    | succ k => simp [hy₀]
  · induction k generalizing m with
    | zero =>
      rw [spidecStage_zero, spidecPredictor_apply, growthRate_apply, diagLinearField_apply,
        mul_div_cancel_right₀ _ hy₀]
    | succ k ih =>
      rw [spidecStage_succ, spidecSweepStep_apply]
      have hne : ∀ j : Fin (M + 1), spidecStage (diagLinearField Λ) τ h k y₀ j i ≠ 0 :=
        fun j ↦ by
          rw [ih j]
          exact mul_ne_zero hy₀ (Real.exp_ne_zero _)
      have hterm : ∀ j : Fin (M + 1),
          quadMatrix τ m j * growthRate (diagLinearField Λ)
            (spidecStage (diagLinearField Λ) τ h k y₀ j) i =
            quadMatrix τ m j * Λ i := fun j ↦ by
        rw [growthRate_apply, diagLinearField_apply, mul_div_cancel_right₀ _ (hne j)]
      simp_rw [hterm, ← Finset.sum_mul, sum_quadMatrix_eq_node hτ m, mul_assoc]

/-- Exact trajectory reproduction for diagonal linear systems: `y^n = diagLinearSol Λ y₀ (n h)`. -/
theorem spidecTrajectory_diagLinear_eq {N M : ℕ} {τ : Fin (M + 1) → ℝ}
    (hτ : Function.Injective τ) (hτM : τ (Fin.last M) = 1) (Λ : Fin N → ℝ) (h : ℝ)
    (Nk : ℕ) (y₀ : EuclideanSpace ℝ (Fin N)) (n : ℕ) :
    spidecTrajectory (diagLinearField Λ) τ h Nk y₀ n = diagLinearSol Λ y₀ (n * h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [spidecTrajectory_succ, spidecStep_def, ih, spidecStage_diagLinear_oneStep_eq hτ, hτM]
    ext i
    simp only [diagLinearSol_apply, mul_one, mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

/-- Exact stage reproduction along a diagonal linear trajectory:
`y_{(k)}^{n,m} = diagLinearSol Λ y₀ (n h + h τ_m)`. -/
theorem spidecStage_diagLinear_eq {N M : ℕ} {τ : Fin (M + 1) → ℝ} (hτ : Function.Injective τ)
    (hτM : τ (Fin.last M) = 1) (Λ : Fin N → ℝ) (h : ℝ) (k Nk : ℕ)
    (y₀ : EuclideanSpace ℝ (Fin N)) (n : ℕ) (m : Fin (M + 1)) :
    spidecStage (diagLinearField Λ) τ h k
        (spidecTrajectory (diagLinearField Λ) τ h Nk y₀ n) m =
      diagLinearSol Λ y₀ (n * h + h * τ m) := by
  rw [spidecTrajectory_diagLinear_eq hτ hτM, spidecStage_diagLinear_oneStep_eq hτ]
  ext i
  simp only [diagLinearSol_apply, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-! ### 5.2 Nonlinear Stability and Logarithmic Contractivity -/

/-! #### 5.2.1 Logarithmic Runge--Kutta Formulation -/

/-- Logarithmic RK stage equivalence: in log
coordinates, `collocationStages hSol h y` solves the implicit Runge--Kutta stage equations of
`ButcherTableau.collocation τ` applied to `logVectorField f`. -/
theorem isStageSolution_vecLog_collocationStages {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (hSol : HasGlobalCollocationSolvability f τ) {h : ℝ} (hh : 0 < h)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N) :
    (ButcherTableau.collocation τ).IsStageSolution (logVectorField f) h (vecLog y)
      (fun m ↦ vecLog (collocationStages hSol h y m)) := by
  rw [ButcherTableau.isStageSolution_iff_forall]
  intro m
  have hspec := collocationStages_spec hSol hh hy
  have hlog := (decHighOp_eq_zero_iff_log_collocation f τ h hy hspec.1).mp hspec.2
  ext i
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, vecLog_apply]
  rw [hlog m i]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [quadMatrix_def]
  exact congrArg ((ButcherTableau.collocation τ).matrix m j * ·)
    (logVectorField_vecLog f (isPositiveStageFamily_iff.mp hspec.1 j) i)

/-- Output formula of the logarithmic RK formulation: when `τ_M = 1`,
`vecLog (collocationMap hSol h y)` equals `stageOut` of `ButcherTableau.collocation τ` on
`logVectorField f`. -/
theorem vecLog_collocationMap_eq_stageOut {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (hτM : τ (Fin.last M) = 1) (hSol : HasGlobalCollocationSolvability f τ)
    {h : ℝ} (hh : 0 < h) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N) :
    vecLog (collocationMap hSol h y) =
      (ButcherTableau.collocation τ).stageOut (logVectorField f) h (vecLog y)
        (fun m ↦ vecLog (collocationStages hSol h y m)) := by
  have hstage := (ButcherTableau.isStageSolution_iff_forall.mp
    (isStageSolution_vecLog_collocationStages hSol hh hy)) (Fin.last M)
  rw [collocationMap_def, ← hstage, ButcherTableau.stageOut_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ButcherTableau.collocation_matrix_eq_weights_of_node_one hτM j]

/-! #### 5.2.2 Log-Euclidean Metric Equivalence and Continuous Contractivity -/

private lemma abs_log_sub_log_bounds {a b u v : ℝ} (ha : 0 < a) (hu : u ∈ Set.Icc a b)
    (hv : v ∈ Set.Icc a b) :
    b⁻¹ * |u - v| ≤ |Real.log u - Real.log v| ∧ |Real.log u - Real.log v| ≤ a⁻¹ * |u - v| := by
  suffices h : ∀ x y : ℝ, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      b⁻¹ * (y - x) ≤ Real.log y - Real.log x ∧ Real.log y - Real.log x ≤ a⁻¹ * (y - x) by
    rcases le_total u v with huv | hvu
    · obtain ⟨h1, h2⟩ := h u v hu hv huv
      have hlog : 0 ≤ Real.log v - Real.log u :=
        sub_nonneg.mpr (Real.log_le_log (ha.trans_le hu.1) huv)
      rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv), abs_sub_comm (Real.log u),
        abs_of_nonneg hlog]
      exact ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := h v u hv hu hvu
      have hlog : 0 ≤ Real.log u - Real.log v :=
        sub_nonneg.mpr (Real.log_le_log (ha.trans_le hv.1) hvu)
      rw [abs_of_nonneg (sub_nonneg.mpr hvu), abs_of_nonneg hlog]
      exact ⟨h1, h2⟩
  intro x y hx hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · have hx_pos : 0 < x := ha.trans_le hx.1
    have hcont : ContinuousOn Real.log (Set.Icc x y) :=
      Real.continuousOn_log.mono fun z hz ↦ (hx_pos.trans_le hz.1).ne'
    have hderiv : ∀ z ∈ Set.Ioo x y, HasDerivAt Real.log z⁻¹ z := fun z hz ↦
      Real.hasDerivAt_log (hx_pos.trans hz.1).ne'
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope Real.log (fun z ↦ z⁻¹) hlt hcont hderiv
    have hca : a ≤ c := hx.1.trans hc.1.le
    have hcb : c ≤ b := hc.2.le.trans hy.2
    have hdiff_pos : 0 < y - x := sub_pos.mpr hlt
    have hslope : Real.log y - Real.log x = c⁻¹ * (y - x) := by
      rw [hc_eq, div_mul_cancel₀ _ hdiff_pos.ne']
    rw [hslope]
    exact ⟨mul_le_mul_of_nonneg_right (inv_anti₀ (ha.trans_le hca) hcb) hdiff_pos.le,
      mul_le_mul_of_nonneg_right (inv_anti₀ ha hca) hdiff_pos.le⟩

/-- On any compact subset `K ⊆ strictPosOrthant N`, `logMetric` is bi-Lipschitz equivalent to
the Euclidean metric. -/
theorem logMetric_equiv_euclidean_on_compact {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hK_sub : K ⊆ strictPosOrthant N) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ y ∈ K, ∀ z ∈ K,
      c₁ * ‖y - z‖ ≤ logMetric y z ∧ logMetric y z ≤ c₂ * ‖y - z‖ := by
  by_cases hNe : K.Nonempty ∧ 0 < N
  · rcases hNe with ⟨hK_ne, hN_pos⟩
    have hfin_ne : (Finset.univ : Finset (Fin N)).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      exact ⟨⟨0, hN_pos⟩⟩
    have hcoord : ∀ i : Fin N, ∃ a > 0, ∃ b > 0, ∀ y ∈ K, y i ∈ Set.Icc a b := fun i ↦ by
      have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin N) ↦ y i) K :=
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).continuousOn
      obtain ⟨ymin, hymin, hmin⟩ := hK.exists_isMinOn hK_ne hcont
      obtain ⟨ymax, hymax, hmax⟩ := hK.exists_isMaxOn hK_ne hcont
      have hamin : 0 < ymin i := mem_strictPosOrthant_iff.mp (hK_sub hymin) i
      have hamax : 0 < ymax i := mem_strictPosOrthant_iff.mp (hK_sub hymax) i
      exact ⟨ymin i, hamin, ymax i, hamax, fun y hy ↦ ⟨hmin hy, hmax hy⟩⟩
    choose a_fn ha_pos b_fn hb_pos hcoord_mem using hcoord
    let a : ℝ := Finset.univ.inf' hfin_ne a_fn
    let b : ℝ := Finset.univ.sup' hfin_ne b_fn
    have ha_pos' : 0 < a := (Finset.lt_inf'_iff hfin_ne).mpr fun i _ ↦ ha_pos i
    have hb_pos' : 0 < b := lt_of_lt_of_le (hb_pos ⟨0, hN_pos⟩)
      (Finset.le_sup' b_fn (Finset.mem_univ _))
    refine ⟨b⁻¹, inv_pos.mpr hb_pos', a⁻¹, inv_pos.mpr ha_pos', fun y hy z hz ↦ ?_⟩
    have hy_mem : ∀ i : Fin N, y i ∈ Set.Icc a b := fun i ↦
      ⟨(Finset.inf'_le a_fn (Finset.mem_univ i)).trans (hcoord_mem i y hy).1,
       (hcoord_mem i y hy).2.trans (Finset.le_sup' b_fn (Finset.mem_univ i))⟩
    have hz_mem : ∀ i : Fin N, z i ∈ Set.Icc a b := fun i ↦
      ⟨(Finset.inf'_le a_fn (Finset.mem_univ i)).trans (hcoord_mem i z hz).1,
       (hcoord_mem i z hz).2.trans (Finset.le_sup' b_fn (Finset.mem_univ i))⟩
    have hlow : (b⁻¹ * ‖y - z‖) ^ 2 ≤ logMetric y z ^ 2 := by
      rw [logMetric_def, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [WithLp.ofLp_sub, Pi.sub_apply, vecLog_apply, Real.norm_eq_abs, sq_abs]
      have hbnd : b⁻¹ * |y.ofLp i - z.ofLp i| ≤ |Real.log (y.ofLp i) - Real.log (z.ofLp i)| :=
        (abs_log_sub_log_bounds ha_pos' (hy_mem i) (hz_mem i)).1
      have hsq := mul_self_le_mul_self (by positivity) hbnd
      nlinarith [sq_abs (y.ofLp i - z.ofLp i), sq_abs (Real.log (y.ofLp i) - Real.log (z.ofLp i))]
    have hupp : logMetric y z ^ 2 ≤ (a⁻¹ * ‖y - z‖) ^ 2 := by
      rw [logMetric_def, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [WithLp.ofLp_sub, Pi.sub_apply, vecLog_apply, Real.norm_eq_abs, sq_abs]
      have hbnd : |Real.log (y.ofLp i) - Real.log (z.ofLp i)| ≤ a⁻¹ * |y.ofLp i - z.ofLp i| :=
        (abs_log_sub_log_bounds ha_pos' (hy_mem i) (hz_mem i)).2
      have hsq := mul_self_le_mul_self (abs_nonneg _) hbnd
      nlinarith [sq_abs (y.ofLp i - z.ofLp i), sq_abs (Real.log (y.ofLp i) - Real.log (z.ofLp i))]
    exact ⟨(abs_le_of_sq_le_sq' hlow (logMetric_nonneg _ _)).2,
      (abs_le_of_sq_le_sq' hupp (by positivity)).2⟩
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun y hy z _ ↦ ?_⟩
    rcases not_and_or.mp hNe with hEmpty | hN0
    · exact absurd ⟨y, hy⟩ hEmpty
    · have hN0' : N = 0 := Nat.eq_zero_of_not_pos hN0
      subst hN0'
      have h01 : y - z = 0 := Subsingleton.elim _ _
      have h02 : vecLog y - vecLog z = 0 := Subsingleton.elim _ _
      simp [logMetric_def, h01, h02]

/-- Continuous logarithmic contractivity: two strictly positive
ODE solutions satisfy `d(y(t), z(t)) ≤ exp(ν t) d(y(0), z(0))` under `IsLogDissipative f ν`. -/
theorem logMetric_continuous_contractivity {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ν T : ℝ}
    (hdiss : IsLogDissipative f ν) {y z : ℝ → EuclideanSpace ℝ (Fin N)}
    (hy : IsODESolutionOn f y T) (hz : IsODESolutionOn f z T)
    (hy_pos : ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N)
    (hz_pos : ∀ t ∈ Set.Icc 0 T, z t ∈ strictPosOrthant N)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    logMetric (y t) (z t) ≤ Real.exp (ν * t) * logMetric (y 0) (z 0) := by
  rw [isLogDissipative_def] at hdiss
  have hlog_deriv : ∀ w : ℝ → EuclideanSpace ℝ (Fin N), IsODESolutionOn f w T →
      (∀ s ∈ Set.Icc 0 T, w s ∈ strictPosOrthant N) →
      ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt (fun τ ↦ vecLog (w τ))
        (logVectorField f (vecLog (w s))) (Set.Ici s) s := by
    intro w hw hw_pos s hs
    have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le⟩
    have hw_ici : HasDerivWithinAt w (f (w s)) (Set.Ici s) s :=
      ((isODESolutionOn_iff.mp hw).2 s hs_mem).mono_of_mem_nhdsWithin (icc_mem_nhdsWithin_ici hs)
    have hpi : HasDerivWithinAt (fun τ i ↦ Real.log (w τ i))
        (fun i ↦ growthRate f (w s) i) (Set.Ici s) s := by
      refine hasDerivWithinAt_pi_of fun i ↦ ?_
      have hwi : HasDerivWithinAt (fun τ ↦ w τ i) (f (w s) i) (Set.Ici s) s :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt
          s hw_ici
      simpa [growthRate_apply] using
        hwi.log (mem_strictPosOrthant_iff.mp (hw_pos s hs_mem) i).ne'
    have hcomp :=
      (EuclideanSpace.equiv (Fin N) ℝ).symm.hasFDerivAt.comp_hasDerivWithinAt s hpi
    have hfun : ((EuclideanSpace.equiv (Fin N) ℝ).symm ∘ fun τ i ↦ Real.log (w τ i)) =
        fun τ ↦ vecLog (w τ) := by
      ext τ i
      simp [PiLp.continuousLinearEquiv_symm_apply, vecLog_apply]
    have hval : ((EuclideanSpace.equiv (Fin N) ℝ).symm
        (fun i ↦ growthRate f (w s) i)) = logVectorField f (vecLog (w s)) := by
      ext i
      simpa [PiLp.continuousLinearEquiv_symm_apply] using
        (logVectorField_vecLog f (hw_pos s hs_mem) i).symm
    exact hval ▸ hfun ▸ hcomp
  have hbound := ODE.norm_sub_le_mul_exp_of_isOneSidedLipschitzOn (v := fun _ ↦ logVectorField f)
    (s := fun _ ↦ Set.univ) (fun _ _ ↦ hdiss)
    ((continuousOn_vecLog N).comp (isODESolutionOn_iff.mp hy).1 hy_pos)
    (hlog_deriv y hy hy_pos) (fun _ _ ↦ Set.mem_univ _)
    ((continuousOn_vecLog N).comp (isODESolutionOn_iff.mp hz).1 hz_pos)
    (hlog_deriv z hz hz_pos) (fun _ _ ↦ Set.mem_univ _) t ht
  simpa [logMetric_def, sub_zero, mul_comm (Real.exp (ν * t))] using hbound

/-- For `ν ≤ 0`, `logMetric (y t) (z t) ≤ logMetric (y 0) (z 0)` along positive solutions. -/
theorem logMetric_continuous_contractivity_nonpos {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ν T : ℝ}
    (hdiss : IsLogDissipative f ν) (hν : ν ≤ 0) {y z : ℝ → EuclideanSpace ℝ (Fin N)}
    (hy : IsODESolutionOn f y T) (hz : IsODESolutionOn f z T)
    (hy_pos : ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N)
    (hz_pos : ∀ t ∈ Set.Icc 0 T, z t ∈ strictPosOrthant N)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    logMetric (y t) (z t) ≤ logMetric (y 0) (z 0) := by
  have hexp : Real.exp (ν * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hν ht.1)
  calc logMetric (y t) (z t)
      ≤ Real.exp (ν * t) * logMetric (y 0) (z 0) :=
        logMetric_continuous_contractivity hdiss hy hz hy_pos hz_pos ht
    _ ≤ 1 * logMetric (y 0) (z 0) :=
        mul_le_mul_of_nonneg_right hexp (logMetric_nonneg _ _)
    _ = logMetric (y 0) (z 0) := one_mul _

/-! #### 5.2.3 Contractivity of the Collocation Map -/

private lemma posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero {s : ℕ}
    {M : Matrix (Fin s) (Fin s) ℝ} (hM : M.PosSemidef) {x : Fin s → ℝ}
    (hx : dotProduct x (M *ᵥ x) = 0) : M *ᵥ x = 0 := by
  have hsymm : Mᵀ = M := hM.isHermitian.eq
  have hcross : ∀ y : Fin s → ℝ, dotProduct y (M *ᵥ x) = 0 := fun y ↦ by
    let a : ℝ := dotProduct y (M *ᵥ x)
    let b : ℝ := dotProduct y (M *ᵥ y)
    have hb : 0 ≤ b := hM.dotProduct_mulVec_nonneg y
    let t : ℝ := -a / (b + 1)
    have hnonneg : 0 ≤ dotProduct (x + t • y) (M *ᵥ (x + t • y)) :=
      hM.dotProduct_mulVec_nonneg (x + t • y)
    have hxy : dotProduct x (M *ᵥ y) = a := by
      calc dotProduct x (M *ᵥ y) = dotProduct (Matrix.vecMul x M) y :=
            Matrix.dotProduct_mulVec x M y
        _ = dotProduct (Mᵀ *ᵥ x) y := by rw [← Matrix.mulVec_transpose]
        _ = dotProduct (M *ᵥ x) y := by rw [hsymm]
        _ = a := dotProduct_comm _ _
    have hexpand : dotProduct (x + t • y) (M *ᵥ (x + t • y)) = 2 * t * a + t ^ 2 * b := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
        dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hx, hxy]
      ring
    have hquad : 0 ≤ 2 * t * a + t ^ 2 * b := hexpand ▸ hnonneg
    have hscaled : 0 ≤ (b + 1) ^ 2 * (2 * t * a + t ^ 2 * b) :=
      mul_nonneg (sq_nonneg _) hquad
    have hident : (b + 1) ^ 2 * (2 * t * a + t ^ 2 * b) = -(a ^ 2 * (b + 2)) := by
      dsimp [t]; field_simp [(by linarith : b + 1 ≠ 0)]; ring
    rw [hident] at hscaled
    have hneg : a ^ 2 * (b + 2) ≤ 0 := by linarith
    have ha2 : a ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hneg (by linarith)
    exact sq_eq_zero_iff.mp (le_antisymm ha2 (sq_nonneg a))
  have hnorm : dotProduct (M *ᵥ x) (M *ᵥ x) = 0 := hcross (M *ᵥ x)
  ext i
  have hsum : ∑ j : Fin s, (M *ᵥ x) j ^ 2 = 0 := by
    simpa [dotProduct, sq] using hnorm
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum i
    (Finset.mem_univ i))

/-- Non-expansiveness of the collocation map: for admissible nodes with algebraically stable
collocation tableau,
`ν ≤ 0`, and `h > 0`, `d(Ψ^h(y), Ψ^h(z)) ≤ d(y, z)`. -/
theorem collocationMap_logMetric_le {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (hτ : IsSPIDeCNodes τ) (hSol : HasGlobalCollocationSolvability f τ) {ν : ℝ}
    (hdiss : IsLogDissipative f ν) (hν : ν ≤ 0)
    (hStab : (ButcherTableau.collocation τ).IsAlgebraicallyStable) {h : ℝ} (hh : 0 < h)
    {y z : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N)
    (hz : z ∈ strictPosOrthant N) :
    logMetric (collocationMap hSol h y) (collocationMap hSol h z) ≤ logMetric y z := by
  have hτM : τ (Fin.last M) = 1 := (isSPIDeCNodes_iff.mp hτ).2.2
  have hy_out := vecLog_collocationMap_eq_stageOut hτM hSol hh hy
  have hz_out := vecLog_collocationMap_eq_stageOut hτM hSol hh hz
  have hy_stage := isStageSolution_vecLog_collocationStages hSol hh hy
  have hz_stage := isStageSolution_vecLog_collocationStages hSol hh hz
  have hdiss_zero : ∀ u v : EuclideanSpace ℝ (Fin N),
      inner ℝ (logVectorField f u - logVectorField f v) (u - v) ≤ 0 := fun u v ↦
    (isLogDissipative_iff.mp hdiss u v).trans (mul_nonpos_of_nonpos_of_nonneg hν (sq_nonneg _))
  rw [logMetric_def, logMetric_def, hy_out, hz_out]
  exact (ButcherTableau.collocation τ).norm_stageOut_sub_le_of_dissipative hStab hh.le hdiss_zero
    hy_stage hz_stage

/-- Strict contractivity of the collocation map when `ν < 0`:
for `y ≠ z`, `d(Ψ^h(y), Ψ^h(z)) < d(y, z)`. -/
theorem collocationMap_logMetric_lt {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (hτ : IsSPIDeCNodes τ) (hSol : HasGlobalCollocationSolvability f τ) {ν : ℝ}
    (hdiss : IsLogDissipative f ν) (hν_lt : ν < 0)
    (hStab : (ButcherTableau.collocation τ).IsAlgebraicallyStable) {h : ℝ} (hh : 0 < h)
    {y z : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N)
    (hz : z ∈ strictPosOrthant N) (hyz : y ≠ z) :
    logMetric (collocationMap hSol h y) (collocationMap hSol h z) < logMetric y z := by
  refine lt_of_le_of_ne
    (collocationMap_logMetric_le hτ hSol hdiss hν_lt.le hStab hh hy hz) ?_
  intro heq
  have hτM : τ (Fin.last M) = 1 := (isSPIDeCNodes_iff.mp hτ).2.2
  let T := ButcherTableau.collocation τ
  let u₀ := vecLog y
  let v₀ := vecLog z
  let U : Fin (M + 1) → EuclideanSpace ℝ (Fin N) := fun j ↦ vecLog (collocationStages hSol h y j)
  let V : Fin (M + 1) → EuclideanSpace ℝ (Fin N) := fun j ↦ vecLog (collocationStages hSol h z j)
  let γ : Fin (M + 1) → EuclideanSpace ℝ (Fin N) := fun j ↦ U j - V j
  let κ : Fin (M + 1) → EuclideanSpace ℝ (Fin N) :=
    fun j ↦ logVectorField f (U j) - logVectorField f (V j)
  have hy_stage := isStageSolution_vecLog_collocationStages hSol hh hy
  have hz_stage := isStageSolution_vecLog_collocationStages hSol hh hz
  have hpol := T.norm_stageOut_sub_sq hy_stage hz_stage
  rw [← vecLog_collocationMap_eq_stageOut hτM hSol hh hy,
    ← vecLog_collocationMap_eq_stageOut hτM hSol hh hz] at hpol
  have hsq_eq : ‖vecLog (collocationMap hSol h y) - vecLog (collocationMap hSol h z)‖ ^ 2 =
      ‖u₀ - v₀‖ ^ 2 := by
    simpa only [logMetric_def] using congrArg (fun r : ℝ ↦ r ^ 2) heq
  rw [hsq_eq] at hpol
  have h1_term : ∀ j : Fin (M + 1),
      0 ≤ -(T.weights j * inner ℝ (κ j) (γ j)) := fun j ↦ by
    have hinner := (isLogDissipative_iff.mp hdiss (U j) (V j)).trans
      (mul_nonpos_of_nonpos_of_nonneg hν_lt.le (sq_nonneg _))
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hStab.1 j) hinner)
  have h1 : 2 * h * (∑ j : Fin (M + 1), T.weights j * inner ℝ (κ j) (γ j)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Finset.sum_nonpos fun j _ ↦ by linarith [h1_term j])
  have h2 : 0 ≤ h ^ 2 * ∑ j : Fin (M + 1), ∑ l : Fin (M + 1),
      T.burrageButcherMatrix j l * inner ℝ (κ j) (κ l) :=
    mul_nonneg (sq_nonneg h) (hStab.2.sum_inner_nonneg κ)
  have h1_zero : ∑ j : Fin (M + 1), T.weights j * inner ℝ (κ j) (γ j) = 0 := by
    have hlin : 2 * h * (∑ j : Fin (M + 1), T.weights j * inner ℝ (κ j) (γ j)) = 0 := by
      linarith
    exact (mul_eq_zero.mp hlin).resolve_left (by positivity)
  have h2_zero : ∑ j : Fin (M + 1), ∑ l : Fin (M + 1),
      T.burrageButcherMatrix j l * inner ℝ (κ j) (κ l) = 0 := by
    have hlin : h ^ 2 * ∑ j : Fin (M + 1), ∑ l : Fin (M + 1),
        T.burrageButcherMatrix j l * inner ℝ (κ j) (κ l) = 0 := by
      linarith
    exact (mul_eq_zero.mp hlin).resolve_left (pow_ne_zero 2 hh.ne')
  have hκ_zero_of_b_pos : ∀ j : Fin (M + 1), 0 < T.weights j → γ j = 0 ∧ κ j = 0 := by
    intro j hbj
    have hterm_zero : -(T.weights j * inner ℝ (κ j) (γ j)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ h1_term l)).mp (by simp [h1_zero]) j
        (Finset.mem_univ j)
    have hinner_zero : inner ℝ (κ j) (γ j) = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp hterm_zero)).resolve_left hbj.ne'
    have hle : 0 ≤ ν * ‖γ j‖ ^ 2 := hinner_zero ▸ isLogDissipative_iff.mp hdiss (U j) (V j)
    have hnorm0 : ‖γ j‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonneg_right hle hν_lt) (sq_nonneg _)
    have hγj : γ j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    have hUV : U j = V j := sub_eq_zero.mp hγj
    exact ⟨hγj, by simp [κ, hUV]⟩
  have hM_mulVec : ∀ i : Fin N, T.burrageButcherMatrix *ᵥ (fun j ↦ κ j i) = 0 := fun i ↦ by
    have hswap : (∑ i' : Fin N, dotProduct (fun j ↦ κ j i')
        (T.burrageButcherMatrix *ᵥ (fun j ↦ κ j i'))) = 0 := by
      calc (∑ i' : Fin N, dotProduct (fun j ↦ κ j i')
              (T.burrageButcherMatrix *ᵥ (fun j ↦ κ j i')))
          = ∑ j : Fin (M + 1), ∑ l : Fin (M + 1),
              T.burrageButcherMatrix j l * (∑ i' : Fin N, κ j i' * κ l i') := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i' _ ↦ by ring
        _ = ∑ j : Fin (M + 1), ∑ l : Fin (M + 1),
              T.burrageButcherMatrix j l * inner ℝ (κ j) (κ l) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            rw [PiLp.inner_apply]
            congr 1
            refine Finset.sum_congr rfl fun i' _ ↦ ?_
            simp [mul_comm]
        _ = 0 := h2_zero
    have hdot0 : dotProduct (fun j ↦ κ j i) (T.burrageButcherMatrix *ᵥ (fun j ↦ κ j i)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i' _ ↦ hStab.2.dotProduct_mulVec_nonneg (fun j ↦ κ j i'))).mp hswap i
        (Finset.mem_univ i)
    exact posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hStab.2 hdot0
  have hord1 : (∑ j : Fin (M + 1), T.weights j) = 1 :=
    ButcherTableau.isOrderOne_iff.mp (ButcherTableau.collocation_isOrderOne hτ.injective)
  have hm_ex : ∃ m : Fin (M + 1), 0 < T.weights m := by
    by_contra! hle0
    have hsum_le : (∑ j : Fin (M + 1), T.weights j) ≤ 0 := Finset.sum_nonpos fun j _ ↦ hle0 j
    linarith
  obtain ⟨m, hbm_pos⟩ := hm_ex
  have hγm0 : γ m = 0 := (hκ_zero_of_b_pos m hbm_pos).1
  have hrow_zero : ∑ l : Fin (M + 1), T.matrix m l • κ l = 0 := by
    ext i
    have hMi := congrFun (hM_mulVec i) m
    have hcollapse : (T.burrageButcherMatrix *ᵥ (fun j ↦ κ j i)) m =
        T.weights m * ∑ l : Fin (M + 1), T.matrix m l * κ l i := by
      simp only [Matrix.mulVec, dotProduct, ButcherTableau.burrageButcherMatrix_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rcases (hStab.1 l).eq_or_lt with hbl0 | hbl_pos
      · rw [← hbl0]; ring
      · have hκl0 : κ l = 0 := (hκ_zero_of_b_pos l hbl_pos).2
        simp [hκl0]
    simp only [Pi.zero_apply] at hMi
    rw [hcollapse, mul_eq_zero] at hMi
    have hsum0 : ∑ l : Fin (M + 1), T.matrix m l * (κ l).ofLp i = 0 := hMi.resolve_left hbm_pos.ne'
    simp only [WithLp.ofLp_sum, WithLp.ofLp_zero, Pi.zero_apply]
    rw [Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact hsum0
  have hstage_m := congrArg (· m) hy_stage
  have hstage_m' := congrArg (· m) hz_stage
  simp only [ButcherTableau.stageMap_apply] at hstage_m hstage_m'
  have hθ0 : u₀ - v₀ = 0 := by
    have hsub : γ m = (u₀ - v₀) + h • ∑ l : Fin (M + 1), T.matrix m l • κ l := by
      dsimp only [γ, U, V, κ]
      nth_rw 1 [← hstage_m, ← hstage_m']
      rw [add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib]
      simp_rw [← smul_sub]
      rfl
    rw [hrow_zero, smul_zero, add_zero, hγm0] at hsub
    exact hsub.symm
  exact hyz (vecLog_injOn N hy hz (sub_eq_zero.mp hθ0))

/-- Non-expansiveness of the collocation map specialized to right Gauss--Radau nodes
`Quadrature.radauRightUnitNodes M`. -/
theorem collocationMap_radauRight_logMetric_le {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hSol : HasGlobalCollocationSolvability f (Quadrature.radauRightUnitNodes M)) {ν : ℝ}
    (hdiss : IsLogDissipative f ν) (hν : ν ≤ 0) {h : ℝ} (hh : 0 < h)
    {y z : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N)
    (hz : z ∈ strictPosOrthant N) :
    logMetric (collocationMap hSol h y) (collocationMap hSol h z) ≤ logMetric y z :=
  collocationMap_logMetric_le (isSPIDeCNodes_radauRightUnitNodes M) hSol hdiss hν
    (by rw [← ButcherTableau.radauCollocation_def]
        exact ButcherTableau.radauCollocation_isAlgebraicallyStable M)
    hh hy hz

/-- Strict contractivity of the collocation map specialized to right Gauss--Radau nodes
`Quadrature.radauRightUnitNodes M` when `ν < 0`. -/
theorem collocationMap_radauRight_logMetric_lt {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hSol : HasGlobalCollocationSolvability f (Quadrature.radauRightUnitNodes M)) {ν : ℝ}
    (hdiss : IsLogDissipative f ν) (hν_lt : ν < 0) {h : ℝ} (hh : 0 < h)
    {y z : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N)
    (hz : z ∈ strictPosOrthant N) (hyz : y ≠ z) :
    logMetric (collocationMap hSol h y) (collocationMap hSol h z) < logMetric y z :=
  collocationMap_logMetric_lt (isSPIDeCNodes_radauRightUnitNodes M) hSol hdiss hν_lt
    (by rw [← ButcherTableau.radauCollocation_def]
        exact ButcherTableau.radauCollocation_isAlgebraicallyStable M)
    hh hy hz hyz

/-! #### 5.2.4 Contractivity of the Predictor -/

private lemma vecLog_spidecStep_zero {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (hτM : τ (Fin.last M) = 1) (h : ℝ) {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ strictPosOrthant N) :
    vecLog (spidecStep f τ h 0 y) = vecLog y + h • logVectorField f (vecLog y) := by
  ext i
  rw [vecLog_apply, spidecStep_apply, spidecStage_zero, spidecPredictor_apply, hτM, mul_one,
    Real.log_mul (mem_strictPosOrthant_iff.mp hy i).ne' (Real.exp_ne_zero _), Real.log_exp,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecLog_apply, logVectorField_vecLog f hy i]

/-- Predictor logarithmic contractivity bound:
`d(Φ^{h,0}(y), Φ^{h,0}(z)) ≤ sqrt(1 + 2 h ν + h^2 L^2) * d(y, z)`. -/
theorem spidecStep_zero_logMetric_le {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (hτM : τ (Fin.last M) = 1) {ν : ℝ} (hdiss : IsLogDissipative f ν) {L : NNReal}
    (hLip : LipschitzWith L (logVectorField f)) {h : ℝ} (hh : 0 ≤ h)
    {y z : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N)
    (hz : z ∈ strictPosOrthant N) :
    logMetric (spidecStep f τ h 0 y) (spidecStep f τ h 0 z) ≤
      Real.sqrt (1 + 2 * h * ν + h ^ 2 * (L : ℝ) ^ 2) * logMetric y z := by
  let γ := vecLog y - vecLog z
  let κ := logVectorField f (vecLog y) - logVectorField f (vecLog z)
  have hdiff : vecLog (spidecStep f τ h 0 y) - vecLog (spidecStep f τ h 0 z) = γ + h • κ := by
    rw [vecLog_spidecStep_zero hτM h hy, vecLog_spidecStep_zero hτM h hz]
    dsimp [γ, κ]
    rw [add_sub_add_comm, ← smul_sub]
  have hinner : inner ℝ γ κ ≤ ν * ‖γ‖ ^ 2 := by
    rw [real_inner_comm]
    exact isLogDissipative_iff.mp hdiss (vecLog y) (vecLog z)
  have hnorm_κ : ‖κ‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖γ‖ ^ 2 := by
    have hle : ‖κ‖ ≤ (L : ℝ) * ‖γ‖ := by
      simpa [κ, γ, dist_eq_norm] using hLip.dist_le_mul (vecLog y) (vecLog z)
    have hsq := sq_le_sq' (by linarith [norm_nonneg κ, mul_nonneg L.coe_nonneg (norm_nonneg γ)])
      hle
    simpa [mul_pow] using hsq
  have hsq : ‖γ + h • κ‖ ^ 2 ≤ (1 + 2 * h * ν + h ^ 2 * (L : ℝ) ^ 2) * ‖γ‖ ^ 2 := by
    rw [@norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hh, mul_pow]
    nlinarith [sq_nonneg h]
  have hsqrt : ‖γ + h • κ‖ ≤
      Real.sqrt (1 + 2 * h * ν + h ^ 2 * (L : ℝ) ^ 2) * ‖γ‖ := by
    calc ‖γ + h • κ‖ = Real.sqrt (‖γ + h • κ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((1 + 2 * h * ν + h ^ 2 * (L : ℝ) ^ 2) * ‖γ‖ ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (1 + 2 * h * ν + h ^ 2 * (L : ℝ) ^ 2) * Real.sqrt (‖γ‖ ^ 2) :=
          Real.sqrt_mul' _ (sq_nonneg _)
      _ = Real.sqrt (1 + 2 * h * ν + h ^ 2 * (L : ℝ) ^ 2) * ‖γ‖ := by
          rw [Real.sqrt_sq (norm_nonneg _)]
  simpa only [logMetric_def, hdiff] using hsqrt

/-- Non-expansiveness of the predictor step when `h L^2 ≤ 2 (-ν)`. -/
theorem spidecStep_zero_nonexpansive {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (hτM : τ (Fin.last M) = 1) {ν : ℝ} (hdiss : IsLogDissipative f ν) {L : NNReal}
    (hLip : LipschitzWith L (logVectorField f)) {h : ℝ} (hh : 0 ≤ h)
    (hstep : h * (L : ℝ) ^ 2 ≤ 2 * (-ν)) {y z : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ strictPosOrthant N) (hz : z ∈ strictPosOrthant N) :
    logMetric (spidecStep f τ h 0 y) (spidecStep f τ h 0 z) ≤ logMetric y z := by
  have hrad : 1 + 2 * h * ν + h ^ 2 * (L : ℝ) ^ 2 ≤ 1 := by nlinarith
  calc logMetric (spidecStep f τ h 0 y) (spidecStep f τ h 0 z)
      ≤ Real.sqrt (1 + 2 * h * ν + h ^ 2 * (L : ℝ) ^ 2) * logMetric y z :=
        spidecStep_zero_logMetric_le hτM hdiss hLip hh hy hz
    _ ≤ Real.sqrt 1 * logMetric y z :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrad) (logMetric_nonneg _ _)
    _ = logMetric y z := by simp

/-- Strict contractivity of the predictor step when `ν < 0`, `0 < h`, `h L^2 < 2 (-ν)`, and
`y ≠ z`. -/
theorem spidecStep_zero_strict_contractive {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (hτM : τ (Fin.last M) = 1) {ν : ℝ} (hdiss : IsLogDissipative f ν) {L : NNReal}
    (hLip : LipschitzWith L (logVectorField f)) {h : ℝ} (hh : 0 < h)
    (hstep : h * (L : ℝ) ^ 2 < 2 * (-ν)) {y z : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ strictPosOrthant N) (hz : z ∈ strictPosOrthant N) (hyz : y ≠ z) :
    logMetric (spidecStep f τ h 0 y) (spidecStep f τ h 0 z) < logMetric y z := by
  have hd_pos : 0 < logMetric y z := by
    rw [logMetric_def, norm_pos_iff, sub_ne_zero]
    exact fun hlog ↦ hyz (vecLog_injOn N hy hz hlog)
  have hrad : 1 + 2 * h * ν + h ^ 2 * (L : ℝ) ^ 2 < 1 := by nlinarith
  have hsqrt_lt : Real.sqrt (1 + 2 * h * ν + h ^ 2 * (L : ℝ) ^ 2) < 1 := by
    simpa using (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr (by simpa using hrad)
  calc logMetric (spidecStep f τ h 0 y) (spidecStep f τ h 0 z)
      ≤ Real.sqrt (1 + 2 * h * ν + h ^ 2 * (L : ℝ) ^ 2) * logMetric y z :=
        spidecStep_zero_logMetric_le hτM hdiss hLip hh.le hy hz
    _ < 1 * logMetric y z := mul_lt_mul_of_pos_right hsqrt_lt hd_pos
    _ = logMetric y z := one_mul _

end Papers.arxiv_2606_29523
