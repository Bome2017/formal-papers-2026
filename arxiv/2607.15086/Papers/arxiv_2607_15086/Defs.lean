module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddy de Leon, Caroline Lasser,
   "Residual-Based Time Discretization on Nonlinear Approximation Manifolds: Analysis and
   Gaussian Applications", arXiv:2607.15086 (v1), https://arxiv.org/abs/2607.15086v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Residual-Based Parametric Time Discretization Definitions and Initialization Cost

Formalization of the abstract parametrized dynamical approximation framework and residual cost
formulations on nonlinear approximation manifolds in general Hilbert spaces, covering uniform
time grids, step-wise residual minimization, discretize-then vs. parametrize-then $\zeta$-method
residuals, the continuous-time Dirac--Frenkel limit, Wirtinger derivatives of Hilbert-space inner
products, and initialization cost with its Wirtinger gradient.

## Main declarations

* **Time grids and step counts**: `Papers.arxiv_2607_15086.timeGrid`,
  `Papers.arxiv_2607_15086.numSteps`, `Papers.arxiv_2607_15086.le_timeGrid_numSteps`,
  `Papers.arxiv_2607_15086.lt_numSteps_iff`.
* **Residual cost and minimization**: `Papers.arxiv_2607_15086.residualCost`,
  `Papers.arxiv_2607_15086.maxResidualNorm`, `Papers.arxiv_2607_15086.norm_le_maxResidualNorm`,
  `Papers.arxiv_2607_15086.IsResidualMinStep`,
  `Papers.arxiv_2607_15086.isResidualMinStep_iff_residualCost`.
* **$\zeta$-method and Dirac--Frenkel residuals**: `Papers.arxiv_2607_15086.discrOptResidual`,
  `Papers.arxiv_2607_15086.optDiscrResidual`, `Papers.arxiv_2607_15086.optDiscrResidual_one`,
  `Papers.arxiv_2607_15086.optDiscrResidual_zero`,
  `Papers.arxiv_2607_15086.diracFrenkelResidual`,
  `Papers.arxiv_2607_15086.tendsto_inv_smul_optDiscrResidual`,
  `Papers.arxiv_2607_15086.tendsto_inv_smul_optDiscrResidual_complex`.
* **Initialization cost and Wirtinger calculus**: `Papers.arxiv_2607_15086.wirtingerDeriv_inner`,
  `Papers.arxiv_2607_15086.wirtingerDeriv_inner_of_differentiableAt`,
  `Papers.arxiv_2607_15086.wirtingerDeriv_norm_sq_of_differentiableAt`,
  `Papers.arxiv_2607_15086.initCost`, `Papers.arxiv_2607_15086.initCost_eq_inner`,
  `Papers.arxiv_2607_15086.coe_initCost_eq_inner`,
  `Papers.arxiv_2607_15086.wirtingerDeriv_initCost`.

## Source correspondence

Corresponds to Sections 2 and 3.1--3.2 of `main.tex`
(`arXiv:2607.15086v1`), under standard Lean axioms:
* `\label{sec:pda}`:
  `timeGrid`, `numSteps`, `residualCost`, `maxResidualNorm`, `IsResidualMinStep`.
* `\label{sec:initial}`:
  `initCost`, `initCost_eq_inner`, `coe_initCost_eq_inner`, `wirtingerDeriv_initCost`.
* `\label{sec:residual_fn}`:
  `discrOptResidual`, `optDiscrResidual`, `diracFrenkelResidual`,
  `tendsto_inv_smul_optDiscrResidual`, `tendsto_inv_smul_optDiscrResidual_complex`.
-/

public section

namespace Papers.arxiv_2607_15086

open Complex
open scoped ComplexConjugate InnerProductSpace Topology

/-! ### Time Grid and Step Count -/

section TimeGrid

/-- Uniform time grid node `t_k = k * h` for step size `h` and step index `k`. -/
def timeGrid (h : ℝ) (k : ℕ) : ℝ := (k : ℝ) * h

lemma timeGrid_def (h : ℝ) (k : ℕ) : timeGrid h k = (k : ℝ) * h := by rfl

@[simp, grind =] lemma timeGrid_zero (h : ℝ) : timeGrid h 0 = 0 := by simp [timeGrid_def]

@[simp, grind =] lemma timeGrid_succ (h : ℝ) (k : ℕ) :
    timeGrid h (k + 1) = timeGrid h k + h := by simp [timeGrid_def, add_mul]

lemma timeGrid_add (h : ℝ) (k m : ℕ) : timeGrid h (k + m) = timeGrid h k + timeGrid h m := by
  simp [timeGrid_def, add_mul]

lemma timeGrid_nonneg {h : ℝ} (hh : 0 ≤ h) (k : ℕ) : 0 ≤ timeGrid h k := by
  rw [timeGrid_def]; exact mul_nonneg (Nat.cast_nonneg k) hh

lemma timeGrid_mono {h : ℝ} (hh : 0 ≤ h) : Monotone (timeGrid h) := fun _ _ hmn ↦ by
  rw [timeGrid_def, timeGrid_def]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hh

lemma timeGrid_strictMono {h : ℝ} (hh : 0 < h) : StrictMono (timeGrid h) := fun _ _ hmn ↦ by
  rw [timeGrid_def, timeGrid_def]; exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) hh

/-- Number of uniform time steps `⌈T / h⌉` covering `[0, T]` at step size `h`. -/
noncomputable def numSteps (T h : ℝ) : ℕ := Nat.ceil (T / h)

lemma numSteps_def (T h : ℝ) : numSteps T h = Nat.ceil (T / h) := by rfl

@[simp, grind =] lemma numSteps_zero_left (h : ℝ) : numSteps 0 h = 0 := by simp [numSteps_def]

lemma numSteps_pos {T h : ℝ} (hT : 0 < T) (hh : 0 < h) : 0 < numSteps T h := by
  rw [numSteps_def, Nat.ceil_pos]; exact div_pos hT hh

lemma le_timeGrid_numSteps {T h : ℝ} (hh : 0 < h) : T ≤ timeGrid h (numSteps T h) := by
  rw [timeGrid_def, numSteps_def, ← div_le_iff₀ hh]; exact Nat.le_ceil (T / h)

lemma lt_numSteps_iff {T h : ℝ} (hh : 0 < h) {k : ℕ} : k < numSteps T h ↔ timeGrid h k < T := by
  rw [numSteps_def, timeGrid_def, Nat.lt_ceil, lt_div_iff₀ hh]

lemma timeGrid_lt_of_lt_numSteps {T h : ℝ} (hh : 0 < h) {k : ℕ} (hk : k < numSteps T h) :
    timeGrid h k < T := (lt_numSteps_iff hh).mp hk

end TimeGrid

/-! ### Residual Cost, Maximal Residual Norm, and Optimization Step -/

section ResidualCost

variable {P H : Type*} [SeminormedAddCommGroup H]

/-- Squared residual norm cost `F(θ) = ‖r θ‖ ^ 2`. -/
def residualCost (r : P → H) (θ : P) : ℝ := ‖r θ‖ ^ 2

lemma residualCost_def (r : P → H) (θ : P) : residualCost r θ = ‖r θ‖ ^ 2 := by rfl

@[simp, grind =] lemma residualCost_apply (r : P → H) (θ : P) :
    residualCost r θ = ‖r θ‖ ^ 2 := by rfl

lemma residualCost_nonneg (r : P → H) (θ : P) : 0 ≤ residualCost r θ := by
  rw [residualCost_def]; exact sq_nonneg ‖r θ‖

lemma residualCost_le_iff (r : P → H) (θ₁ θ₂ : P) :
    residualCost r θ₁ ≤ residualCost r θ₂ ↔ ‖r θ₁‖ ≤ ‖r θ₂‖ := by
  rw [residualCost_apply, residualCost_apply]; exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

/-- Maximal step residual norm `max_{k < N} ‖r k (θ (k + 1))‖` (equal to `0` when `N = 0`). -/
noncomputable def maxResidualNorm (r : ℕ → P → H) (θ : ℕ → P) (N : ℕ) : ℝ :=
  if hN : N = 0 then 0
  else (Finset.range N).sup' (Finset.nonempty_range_iff.mpr hN) (fun k ↦ ‖r k (θ (k + 1))‖)

lemma maxResidualNorm_def (r : ℕ → P → H) (θ : ℕ → P) (N : ℕ) :
    maxResidualNorm r θ N =
      if hN : N = 0 then 0
      else (Finset.range N).sup' (Finset.nonempty_range_iff.mpr hN) (fun k ↦ ‖r k (θ (k + 1))‖) :=
  by rfl

@[simp, grind =] lemma maxResidualNorm_zero (r : ℕ → P → H) (θ : ℕ → P) :
    maxResidualNorm r θ 0 = 0 := by simp [maxResidualNorm_def]

lemma maxResidualNorm_of_ne_zero (r : ℕ → P → H) (θ : ℕ → P) {N : ℕ} (hN : N ≠ 0) :
    maxResidualNorm r θ N =
      (Finset.range N).sup' (Finset.nonempty_range_iff.mpr hN) (fun k ↦ ‖r k (θ (k + 1))‖) := by
  simp [maxResidualNorm_def, hN]

@[simp, grind =] lemma maxResidualNorm_succ (r : ℕ → P → H) (θ : ℕ → P) (N : ℕ) :
    maxResidualNorm r θ (N + 1) = max (maxResidualNorm r θ N) ‖r N (θ (N + 1))‖ := by
  rw [maxResidualNorm_of_ne_zero r θ (Nat.succ_ne_zero N)]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [maxResidualNorm_of_ne_zero r θ hN]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun k hk ↦ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hk) with hk' | rfl
      · exact le_max_of_le_left
          (Finset.le_sup' (fun j ↦ ‖r j (θ (j + 1))‖) (Finset.mem_range.mpr hk'))
      · exact le_max_right _ _
    · refine max_le (Finset.sup'_le _ _ fun k hk ↦ Finset.le_sup' (fun j ↦ ‖r j (θ (j + 1))‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))) ?_
      exact Finset.le_sup' (fun j ↦ ‖r j (θ (j + 1))‖) (Finset.mem_range.mpr (Nat.lt_succ_self N))

lemma maxResidualNorm_nonneg (r : ℕ → P → H) (θ : ℕ → P) (N : ℕ) :
    0 ≤ maxResidualNorm r θ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [maxResidualNorm_succ]; exact le_max_of_le_left ih

/-- Every step residual norm `‖r k (θ (k + 1))‖` for `k < N` is bounded by
`maxResidualNorm r θ N`. -/
theorem norm_le_maxResidualNorm (r : ℕ → P → H) (θ : ℕ → P) {N k : ℕ} (hk : k < N) :
    ‖r k (θ (k + 1))‖ ≤ maxResidualNorm r θ N := by
  rw [maxResidualNorm_of_ne_zero r θ (Nat.ne_of_gt (Nat.zero_lt_of_lt hk))]
  exact Finset.le_sup' (fun j ↦ ‖r j (θ (j + 1))‖) (Finset.mem_range.mpr hk)

/-- The maximal step residual norm is at most `ρ` (for `0 ≤ ρ`) iff every step residual norm
for `k < N` is at most `ρ`. -/
theorem maxResidualNorm_le_iff {r : ℕ → P → H} {θ : ℕ → P} {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    maxResidualNorm r θ N ≤ ρ ↔ ∀ k < N, ‖r k (θ (k + 1))‖ ≤ ρ := by
  refine ⟨fun h k hk ↦ (norm_le_maxResidualNorm r θ hk).trans h, fun h ↦ ?_⟩
  rcases eq_or_ne N 0 with rfl | hN
  · simpa using hρ
  · rw [maxResidualNorm_of_ne_zero r θ hN]
    exact Finset.sup'_le _ _ fun k hk ↦ h k (Finset.mem_range.mp hk)

lemma maxResidualNorm_mono (r : ℕ → P → H) (θ : ℕ → P) {M N : ℕ} (hMN : M ≤ N) :
    maxResidualNorm r θ M ≤ maxResidualNorm r θ N :=
  (maxResidualNorm_le_iff (maxResidualNorm_nonneg r θ N)).mpr fun _ hk ↦
    norm_le_maxResidualNorm r θ (hk.trans_le hMN)

/-- Step minimization predicate: `θ_next ∈ Θ` minimizes `ϑ ↦ ‖r ϑ‖` over `Θ`. -/
def IsResidualMinStep (r : P → H) (Θ : Set P) (θ_next : P) : Prop :=
  θ_next ∈ Θ ∧ IsMinOn (fun ϑ ↦ ‖r ϑ‖) Θ θ_next

lemma isResidualMinStep_def (r : P → H) (Θ : Set P) (θ_next : P) :
    IsResidualMinStep r Θ θ_next ↔ θ_next ∈ Θ ∧ IsMinOn (fun ϑ ↦ ‖r ϑ‖) Θ θ_next := Iff.rfl

/-- Unfolded characterization of `IsResidualMinStep` via pointwise norm bounds on `Θ`. -/
@[simp, grind =] theorem isResidualMinStep_iff (r : P → H) (Θ : Set P) (θ_next : P) :
    IsResidualMinStep r Θ θ_next ↔ θ_next ∈ Θ ∧ ∀ ϑ ∈ Θ, ‖r θ_next‖ ≤ ‖r ϑ‖ := Iff.rfl

lemma IsResidualMinStep.mem {r : P → H} {Θ : Set P} {θ_next : P}
    (h : IsResidualMinStep r Θ θ_next) : θ_next ∈ Θ :=
  ((isResidualMinStep_def r Θ θ_next).mp h).1

lemma IsResidualMinStep.norm_le {r : P → H} {Θ : Set P} {θ_next : P}
    (h : IsResidualMinStep r Θ θ_next) {ϑ : P} (hϑ : ϑ ∈ Θ) : ‖r θ_next‖ ≤ ‖r ϑ‖ :=
  ((isResidualMinStep_iff r Θ θ_next).mp h).2 ϑ hϑ

/-- Minimizing the residual norm over `Θ` is equivalent to minimizing the squared residual cost
`residualCost r` over `Θ`. -/
theorem isResidualMinStep_iff_residualCost (r : P → H) (Θ : Set P) (θ_next : P) :
    IsResidualMinStep r Θ θ_next ↔ θ_next ∈ Θ ∧ IsMinOn (residualCost r) Θ θ_next := by
  simp only [isResidualMinStep_iff, isMinOn_iff, residualCost_le_iff]

lemma IsResidualMinStep.residualCost_le {r : P → H} {Θ : Set P} {θ_next : P}
    (h : IsResidualMinStep r Θ θ_next) {ϑ : P} (hϑ : ϑ ∈ Θ) :
    residualCost r θ_next ≤ residualCost r ϑ :=
  (residualCost_le_iff r θ_next ϑ).mpr (h.norm_le hϑ)

lemma isResidualMinStep_of_eq_zero {r : P → H} {Θ : Set P} {θ_next : P}
    (hmem : θ_next ∈ Θ) (hr : r θ_next = 0) : IsResidualMinStep r Θ θ_next :=
  (isResidualMinStep_iff r Θ θ_next).mpr
    ⟨hmem, fun ϑ _ ↦ by rw [hr, norm_zero]; exact norm_nonneg (r ϑ)⟩

end ResidualCost

section ResidualCostNormed

variable {P H : Type*} [NormedAddCommGroup H]

lemma residualCost_eq_zero_iff (r : P → H) (θ : P) : residualCost r θ = 0 ↔ r θ = 0 := by
  simp [residualCost_apply]

end ResidualCostNormed

/-! ### Discretize-Then and Parametrize-Then Residuals -/

section DiscretizeThen

variable {P H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Discretize-then-parametrize $\zeta$-method residual:
`u θ - u θ_k - h • (ζ • f t_k (u θ_k) + (1 - ζ) • f (t_k + h) (u θ))`. -/
def discrOptResidual (u : P → H) (f : ℝ → H → H) (ζ h t_k : ℝ) (θ_k θ : P) : H :=
  u θ - u θ_k - h • (ζ • f t_k (u θ_k) + (1 - ζ) • f (t_k + h) (u θ))

lemma discrOptResidual_def (u : P → H) (f : ℝ → H → H) (ζ h t_k : ℝ) (θ_k θ : P) :
    discrOptResidual u f ζ h t_k θ_k θ =
      u θ - u θ_k - h • (ζ • f t_k (u θ_k) + (1 - ζ) • f (t_k + h) (u θ)) := by rfl

@[simp, grind =] lemma discrOptResidual_one (u : P → H) (f : ℝ → H → H) (h t_k : ℝ)
    (θ_k θ : P) : discrOptResidual u f 1 h t_k θ_k θ = u θ - u θ_k - h • f t_k (u θ_k) := by
  simp [discrOptResidual_def]

@[simp, grind =] lemma discrOptResidual_zero (u : P → H) (f : ℝ → H → H) (h t_k : ℝ)
    (θ_k θ : P) :
    discrOptResidual u f 0 h t_k θ_k θ = u θ - u θ_k - h • f (t_k + h) (u θ) := by
  simp [discrOptResidual_def]

@[simp, grind =] lemma discrOptResidual_zero_step (u : P → H) (f : ℝ → H → H) (ζ t_k : ℝ)
    (θ_k θ : P) : discrOptResidual u f ζ 0 t_k θ_k θ = u θ - u θ_k := by
  simp [discrOptResidual_def]

end DiscretizeThen

section ParametrizeThen

variable {𝕜 P H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- Parametrize-then-discretize $\zeta$-method residual using the `𝕜`-Fréchet derivative of the
parametrization `u`. -/
noncomputable def optDiscrResidual (u : P → H) (f : ℝ → H → H) (ζ h t_k : ℝ) (θ_k θ : P) : H :=
  ((ζ : 𝕜) • fderiv 𝕜 u θ_k + ((1 - ζ : ℝ) : 𝕜) • fderiv 𝕜 u θ) (θ - θ_k) -
    (h : 𝕜) • ((ζ : 𝕜) • f t_k (u θ_k) + ((1 - ζ : ℝ) : 𝕜) • f (t_k + h) (u θ))

lemma optDiscrResidual_def (u : P → H) (f : ℝ → H → H) (ζ h t_k : ℝ) (θ_k θ : P) :
    optDiscrResidual (𝕜 := 𝕜) u f ζ h t_k θ_k θ =
      ((ζ : 𝕜) • fderiv 𝕜 u θ_k + ((1 - ζ : ℝ) : 𝕜) • fderiv 𝕜 u θ) (θ - θ_k) -
        (h : 𝕜) • ((ζ : 𝕜) • f t_k (u θ_k) + ((1 - ζ : ℝ) : 𝕜) • f (t_k + h) (u θ)) := by rfl

/-- Explicit Euler (`ζ = 1`) specialization of `optDiscrResidual`. -/
@[simp, grind =] theorem optDiscrResidual_one (u : P → H) (f : ℝ → H → H) (h t_k : ℝ)
    (θ_k θ : P) : optDiscrResidual (𝕜 := 𝕜) u f 1 h t_k θ_k θ =
      fderiv 𝕜 u θ_k (θ - θ_k) - (h : 𝕜) • f t_k (u θ_k) := by
  simp [optDiscrResidual_def]

/-- Implicit Euler (`ζ = 0`) specialization of `optDiscrResidual`. -/
@[simp, grind =] theorem optDiscrResidual_zero (u : P → H) (f : ℝ → H → H) (h t_k : ℝ)
    (θ_k θ : P) : optDiscrResidual (𝕜 := 𝕜) u f 0 h t_k θ_k θ =
      fderiv 𝕜 u θ (θ - θ_k) - (h : 𝕜) • f (t_k + h) (u θ) := by
  simp [optDiscrResidual_def]

@[simp, grind =] lemma optDiscrResidual_zero_step (u : P → H) (f : ℝ → H → H) (ζ t_k : ℝ)
    (θ_k θ : P) : optDiscrResidual (𝕜 := 𝕜) u f ζ 0 t_k θ_k θ =
      ((ζ : 𝕜) • fderiv 𝕜 u θ_k + ((1 - ζ : ℝ) : 𝕜) • fderiv 𝕜 u θ) (θ - θ_k) := by
  simp [optDiscrResidual_def]

/-- Continuous-time Dirac--Frenkel residual `fderiv 𝕜 u θ η - f t (u θ)` along `η`. -/
noncomputable def diracFrenkelResidual (u : P → H) (f : ℝ → H → H) (t : ℝ) (θ η : P) : H :=
  fderiv 𝕜 u θ η - f t (u θ)

lemma diracFrenkelResidual_def (u : P → H) (f : ℝ → H → H) (t : ℝ) (θ η : P) :
    diracFrenkelResidual (𝕜 := 𝕜) u f t θ η = fderiv 𝕜 u θ η - f t (u θ) := by rfl

@[simp, grind =] lemma diracFrenkelResidual_apply (u : P → H) (f : ℝ → H → H) (t : ℝ)
    (θ η : P) : diracFrenkelResidual (𝕜 := 𝕜) u f t θ η = fderiv 𝕜 u θ η - f t (u θ) := by rfl

/-- As `h → 0` (`h ≠ 0`), `(h : 𝕜)⁻¹ • optDiscrResidual u f ζ h t_k θ_k (θ_k + (h : 𝕜) • η)`
converges to the Dirac--Frenkel residual `diracFrenkelResidual u f t_k θ_k η`. -/
theorem tendsto_inv_smul_optDiscrResidual
    {u : P → H} {f : ℝ → H → H} (ζ t_k : ℝ) {θ_k : P} (η : P)
    (hu : ContinuousAt u θ_k) (hDu : ContinuousAt (fderiv 𝕜 u) θ_k)
    (hf : ContinuousAt (Function.uncurry f) (t_k, u θ_k)) :
    Filter.Tendsto
      (fun h : ℝ ↦ (h : 𝕜)⁻¹ •
        optDiscrResidual (𝕜 := 𝕜) u f ζ h t_k θ_k (θ_k + (h : 𝕜) • η))
      (𝓝[≠] (0 : ℝ)) (𝓝 (diracFrenkelResidual (𝕜 := 𝕜) u f t_k θ_k η)) := by
  have hstep : Filter.Tendsto (fun h : ℝ ↦ θ_k + (h : 𝕜) • η) (𝓝[≠] (0 : ℝ)) (𝓝 θ_k) := by
    have hcont : Continuous (fun h : ℝ ↦ θ_k + (h : 𝕜) • η) :=
      continuous_const.add (RCLike.continuous_ofReal.smul continuous_const)
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hD_lim : Filter.Tendsto (fun h : ℝ ↦ fderiv 𝕜 u (θ_k + (h : 𝕜) • η) η)
      (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv 𝕜 u θ_k η)) :=
    (ContinuousLinearMap.apply 𝕜 H η).continuous.continuousAt.tendsto.comp
      (hDu.tendsto.comp hstep)
  have hf_lim : Filter.Tendsto (fun h : ℝ ↦ f (t_k + h) (u (θ_k + (h : 𝕜) • η)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (f t_k (u θ_k))) := by
    have ht : Filter.Tendsto (fun h : ℝ ↦ t_k + h) (𝓝[≠] (0 : ℝ)) (𝓝 t_k) := by
      simpa using ((continuous_const_add t_k).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    exact hf.tendsto.comp (ht.prodMk_nhds (hu.tendsto.comp hstep))
  have hcomb : Filter.Tendsto
      (fun h : ℝ ↦
        ((ζ : 𝕜) • fderiv 𝕜 u θ_k η +
          ((1 - ζ : ℝ) : 𝕜) • fderiv 𝕜 u (θ_k + (h : 𝕜) • η) η) -
        ((ζ : 𝕜) • f t_k (u θ_k) +
          ((1 - ζ : ℝ) : 𝕜) • f (t_k + h) (u (θ_k + (h : 𝕜) • η))))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (((ζ : 𝕜) • fderiv 𝕜 u θ_k η + ((1 - ζ : ℝ) : 𝕜) • fderiv 𝕜 u θ_k η) -
        ((ζ : 𝕜) • f t_k (u θ_k) + ((1 - ζ : ℝ) : 𝕜) • f t_k (u θ_k)))) :=
    (Filter.Tendsto.add tendsto_const_nhds (tendsto_const_nhds.smul hD_lim)).sub
      (Filter.Tendsto.add tendsto_const_nhds (tendsto_const_nhds.smul hf_lim))
  have hlim_eq :
      ((ζ : 𝕜) • fderiv 𝕜 u θ_k η + ((1 - ζ : ℝ) : 𝕜) • fderiv 𝕜 u θ_k η) -
        ((ζ : 𝕜) • f t_k (u θ_k) + ((1 - ζ : ℝ) : 𝕜) • f t_k (u θ_k)) =
      diracFrenkelResidual (𝕜 := 𝕜) u f t_k θ_k η := by
    rw [← add_smul, ← add_smul, RCLike.ofReal_sub, RCLike.ofReal_one, add_sub_cancel,
      one_smul, one_smul, diracFrenkelResidual_apply]
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hhK : (h : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hh
  rw [optDiscrResidual_def, add_sub_cancel_left]
  simp only [add_apply, smul_apply, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hhK, one_smul]

end ParametrizeThen

section ParametrizeThenComplex

variable {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Specialization of `optDiscrResidual` to `𝕜 = ℂ` using real scalar multiplication on `H`. -/
theorem optDiscrResidual_complex_apply (u : P → H) (f : ℝ → H → H)
    (ζ h t_k : ℝ) (θ_k θ : P) :
    optDiscrResidual (𝕜 := ℂ) u f ζ h t_k θ_k θ =
      ((ζ : ℂ) • fderiv ℂ u θ_k + ((1 - ζ : ℝ) : ℂ) • fderiv ℂ u θ) (θ - θ_k) -
        h • (ζ • f t_k (u θ_k) + (1 - ζ) • f (t_k + h) (u θ)) := by
  rw [optDiscrResidual_def]; congr 1

/-- Explicit Euler (`ζ = 1`) specialization of `optDiscrResidual` over `ℂ`. -/
theorem optDiscrResidual_one_complex (u : P → H) (f : ℝ → H → H) (h t_k : ℝ) (θ_k θ : P) :
    optDiscrResidual (𝕜 := ℂ) u f 1 h t_k θ_k θ =
      fderiv ℂ u θ_k (θ - θ_k) - h • f t_k (u θ_k) := by
  rw [optDiscrResidual_one, ← RCLike.real_smul_eq_coe_smul]

/-- Implicit Euler (`ζ = 0`) specialization of `optDiscrResidual` over `ℂ`. -/
theorem optDiscrResidual_zero_complex (u : P → H) (f : ℝ → H → H) (h t_k : ℝ) (θ_k θ : P) :
    optDiscrResidual (𝕜 := ℂ) u f 0 h t_k θ_k θ =
      fderiv ℂ u θ (θ - θ_k) - h • f (t_k + h) (u θ) := by
  rw [optDiscrResidual_zero, ← RCLike.real_smul_eq_coe_smul]

/-- Over `ℂ`, `h⁻¹ • optDiscrResidual u f ζ h t_k θ_k (θ_k + h • η)` converges to
`diracFrenkelResidual u f t_k θ_k η` as `h → 0` (`h ≠ 0`). -/
theorem tendsto_inv_smul_optDiscrResidual_complex
    {u : P → H} {f : ℝ → H → H} (ζ t_k : ℝ) {θ_k : P} (η : P)
    (hu : ContinuousAt u θ_k) (hDu : ContinuousAt (fderiv ℂ u) θ_k)
    (hf : ContinuousAt (Function.uncurry f) (t_k, u θ_k)) :
    Filter.Tendsto
      (fun h : ℝ ↦ h⁻¹ • optDiscrResidual (𝕜 := ℂ) u f ζ h t_k θ_k (θ_k + h • η))
      (𝓝[≠] (0 : ℝ)) (𝓝 (diracFrenkelResidual (𝕜 := ℂ) u f t_k θ_k η)) := by
  refine (tendsto_inv_smul_optDiscrResidual (𝕜 := ℂ) (u := u) (f := f) ζ t_k η hu hDu hf).congr
    fun h ↦ by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
        RCLike.ofReal_inv]

end ParametrizeThenComplex

/-! ### Wirtinger Derivative of Inner Products and Initialization Cost -/

section WirtingerInner

variable {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Wirtinger derivative `∂/∂x ⟪f₁ x, f₂ x⟫_ℂ` for real-differentiable maps `f₁, f₂ : P → H`. -/
theorem wirtingerDeriv_inner {f₁ f₂ : P → H} {x : P}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) (v : P) :
    TauCeti.wirtingerDeriv (fun y ↦ ⟪f₁ y, f₂ y⟫_ℂ) x v =
      ⟪TauCeti.conjWirtingerDeriv f₁ x v, f₂ x⟫_ℂ +
        ⟪f₁ x, TauCeti.wirtingerDeriv f₂ x v⟫_ℂ := by
  have hD : ∀ w : P, fderiv ℝ (fun y ↦ ⟪f₁ y, f₂ y⟫_ℂ) x w =
      ⟪f₁ x, fderiv ℝ f₂ x w⟫_ℂ + ⟪fderiv ℝ f₁ x w, f₂ x⟫_ℂ :=
    fderiv_inner_apply (𝕜 := ℂ) hf₁ hf₂
  rw [TauCeti.wirtingerDeriv_apply, hD v, hD (I • v),
    TauCeti.conjWirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply]
  simp only [smul_add, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_inv, map_ofNat, Complex.conj_I]
  ring

/-- For holomorphic maps `f₁, f₂ : P → H`, the Wirtinger derivative `∂/∂x ⟪f₁ x, f₂ x⟫_ℂ`
differentiates only the second slot: `⟪f₁ x, fderiv ℂ f₂ x v⟫_ℂ`. -/
theorem wirtingerDeriv_inner_of_differentiableAt {f₁ f₂ : P → H} {x : P}
    (hf₁ : DifferentiableAt ℂ f₁ x) (hf₂ : DifferentiableAt ℂ f₂ x) (v : P) :
    TauCeti.wirtingerDeriv (fun y ↦ ⟪f₁ y, f₂ y⟫_ℂ) x v = ⟪f₁ x, fderiv ℂ f₂ x v⟫_ℂ := by
  rw [wirtingerDeriv_inner (hf₁.restrictScalars ℝ) (hf₂.restrictScalars ℝ) v,
    hf₁.conjWirtingerDeriv_eq_zero, hf₂.wirtingerDeriv_eq_fderiv]
  simp

/-- For a holomorphic map `s : P → H`, the Wirtinger derivative of `(‖s y‖ ^ 2 : ℂ)` at `x` is
`⟪s x, fderiv ℂ s x v⟫_ℂ`. -/
theorem wirtingerDeriv_norm_sq_of_differentiableAt {s : P → H} {x : P}
    (hs : DifferentiableAt ℂ s x) (v : P) :
    TauCeti.wirtingerDeriv (fun y ↦ (‖s y‖ ^ 2 : ℂ)) x v = ⟪s x, fderiv ℂ s x v⟫_ℂ := by
  have heq : (fun y ↦ (‖s y‖ ^ 2 : ℂ)) = (fun y ↦ ⟪s y, s y⟫_ℂ) :=
    funext fun y ↦ (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (s y)).symm
  rw [heq, wirtingerDeriv_inner_of_differentiableAt hs hs v]

end WirtingerInner

section InitCost

variable {P H : Type*} [SeminormedAddCommGroup H]

/-- Initialization cost function `F(θ) = ‖ψ₀ - u θ‖ ^ 2`. -/
def initCost (ψ₀ : H) (u : P → H) (θ : P) : ℝ := ‖ψ₀ - u θ‖ ^ 2

lemma initCost_def (ψ₀ : H) (u : P → H) (θ : P) : initCost ψ₀ u θ = ‖ψ₀ - u θ‖ ^ 2 := by rfl

@[simp, grind =] lemma initCost_apply (ψ₀ : H) (u : P → H) (θ : P) :
    initCost ψ₀ u θ = ‖ψ₀ - u θ‖ ^ 2 := by rfl

lemma initCost_nonneg (ψ₀ : H) (u : P → H) (θ : P) : 0 ≤ initCost ψ₀ u θ := by
  rw [initCost_def]; exact sq_nonneg ‖ψ₀ - u θ‖

lemma initCost_eq_residualCost (ψ₀ : H) (u : P → H) (θ : P) :
    initCost ψ₀ u θ = residualCost (fun ϑ ↦ ψ₀ - u ϑ) θ := by
  rw [initCost_def, residualCost_def]

end InitCost

section InitCostNormed

variable {P H : Type*} [NormedAddCommGroup H]

lemma initCost_eq_zero_iff (ψ₀ : H) (u : P → H) (θ : P) : initCost ψ₀ u θ = 0 ↔ u θ = ψ₀ := by
  simp [initCost_apply, sub_eq_zero, eq_comm]

end InitCostNormed

section InitCostInner

variable {𝕜 P H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Inner-product expansion of `initCost`:
`‖ψ₀ - u θ‖ ^ 2 = RCLike.re ⟪ψ₀, ψ₀⟫_𝕜 - 2 * RCLike.re ⟪ψ₀, u θ⟫_𝕜 + RCLike.re ⟪u θ, u θ⟫_𝕜`. -/
theorem initCost_eq_inner (ψ₀ : H) (u : P → H) (θ : P) :
    initCost ψ₀ u θ =
      RCLike.re ⟪ψ₀, ψ₀⟫_𝕜 - 2 * RCLike.re ⟪ψ₀, u θ⟫_𝕜 + RCLike.re ⟪u θ, u θ⟫_𝕜 := by
  rw [initCost_apply, norm_sub_sq (𝕜 := 𝕜), inner_self_eq_norm_sq, inner_self_eq_norm_sq]

end InitCostInner

section InitCostComplexCoe

variable {P H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Complex-valued inner-product expansion of the initialization cost. -/
theorem coe_initCost_eq_inner (ψ₀ : H) (u : P → H) (θ : P) :
    (initCost ψ₀ u θ : ℂ) = ⟪ψ₀, ψ₀⟫_ℂ - 2 * ((⟪ψ₀, u θ⟫_ℂ).re : ℂ) + ⟪u θ, u θ⟫_ℂ := by
  have h := initCost_eq_inner (𝕜 := ℂ) ψ₀ u θ
  have h1 : (RCLike.re ⟪ψ₀, ψ₀⟫_ℂ : ℂ) = ⟪ψ₀, ψ₀⟫_ℂ := by
    rw [RCLike.re_to_complex, inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : (RCLike.re ⟪u θ, u θ⟫_ℂ : ℂ) = ⟪u θ, u θ⟫_ℂ := by
    rw [RCLike.re_to_complex, inner_self_eq_norm_sq_to_K]; norm_cast
  calc (initCost ψ₀ u θ : ℂ)
      = (RCLike.re ⟪ψ₀, ψ₀⟫_ℂ : ℂ) - 2 * (RCLike.re ⟪ψ₀, u θ⟫_ℂ : ℂ) +
          (RCLike.re ⟪u θ, u θ⟫_ℂ : ℂ) := by exact_mod_cast h
    _ = ⟪ψ₀, ψ₀⟫_ℂ - 2 * ((⟪ψ₀, u θ⟫_ℂ).re : ℂ) + ⟪u θ, u θ⟫_ℂ := by
        rw [h1, h2, RCLike.re_to_complex]

end InitCostComplexCoe

section InitCostComplex

variable {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Wirtinger gradient of the initialization cost along a holomorphic parametrization `u`:
`∂/∂θ (‖ψ₀ - u θ‖ ^ 2) v = -⟪ψ₀, fderiv ℂ u θ v⟫_ℂ + ⟪u θ, fderiv ℂ u θ v⟫_ℂ`. -/
theorem wirtingerDeriv_initCost (ψ₀ : H) {u : P → H} {θ : P}
    (hu : DifferentiableAt ℂ u θ) (v : P) :
    TauCeti.wirtingerDeriv (fun ϑ ↦ (initCost ψ₀ u ϑ : ℂ)) θ v =
      -⟪ψ₀, fderiv ℂ u θ v⟫_ℂ + ⟪u θ, fderiv ℂ u θ v⟫_ℂ := by
  have hs : DifferentiableAt ℂ (fun ϑ ↦ ψ₀ - u ϑ) θ := (differentiableAt_const ψ₀).sub hu
  have hfun : (fun ϑ ↦ ψ₀ - u ϑ) = (fun _ ↦ ψ₀) - u := rfl
  have hderiv : fderiv ℂ (fun ϑ ↦ ψ₀ - u ϑ) θ = -fderiv ℂ u θ := by
    rw [hfun, ((hasFDerivAt_const ψ₀ θ).sub hu.hasFDerivAt).fderiv, zero_sub]
  simp_rw [initCost_apply, Complex.ofReal_pow]
  rw [wirtingerDeriv_norm_sq_of_differentiableAt hs v, hderiv,
    neg_apply, inner_neg_right, inner_sub_left]
  ring

end InitCostComplex

end Papers.arxiv_2607_15086
