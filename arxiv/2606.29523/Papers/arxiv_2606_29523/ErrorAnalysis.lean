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

public import Papers.arxiv_2606_29523.Defs

import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Lipschitz
import Papers.arxiv_2606_29523.QuadratureAndEquilibria

/-!
# Local Error Analysis, Consistency, and Component-Wise Lipschitz Stability of SPIDeC

Trajectory coordinate bounds, local and global discretization errors, component-wise Lipschitz
continuity of the multiplicative exponential predictor and sweep maps, and high-order local
consistency for Stable Positive Integral Deferred Correction (SPIDeC) methods under standard Lean
axioms (`arXiv:2606.29523v1`).

## Main declarations

* `Papers.arxiv_2606_29523.trajMin`, `trajMax`, `trajCoordBox`, `isCompact_trajCoordBox`,
  `trajMin_pos`, `trajMin_le_trajMax`, `mem_trajCoordBox_of_mem_Icc`: trajectory coordinate
  extrema `α`, `β` and compact trajectory coordinate box `[α, β]^N`.
* `Papers.arxiv_2606_29523.localStageError`, `localTruncationError`,
  `localTruncationError_eq_localStageError_last`, `globalStageError`, `globalGridError`,
  `globalGridError_zero`, `globalGridError_succ_eq_globalStageError_last`: local and global stage
  and grid discretization errors.
* `Papers.arxiv_2606_29523.predictorComponentMap`, `sweepComponentMap`,
  `lipschitzOnWith_predictorComponentMap`, `lipschitzOnWith_sweepComponentMap`: multiplicative
  exponential predictor and sweep component maps and their Lipschitz continuity on compact sets.
* `Papers.arxiv_2606_29523.contDiffOn_odeSolution`, `contDiffOn_growthRate`,
  `contDiffOn_growthRate_comp`, `exists_iteratedDerivWithin_growthRate_bound`: smoothness
  propagation along positive autonomous ODE solutions and uniform bounds on iterated derivatives
  of per-capita growth rates.
* `Papers.arxiv_2606_29523.exists_step_bound_spidecStage_mem_interior`: uniform one-step stage
  containment inside `interior Ω` for small step sizes.
* `Papers.arxiv_2606_29523.spidec_stage_consistency_uniform`, `spidec_stage_consistency`,
  `spidec_consistency`, `spidec_consistency_of_isPositiveInvariant`: inductive local stage error
  estimate `O(h^{M+2} + h^{k+2})` and order-`min(M + 1, Nk + 1)` local consistency.

## Source correspondence

* `Preprint.tex` (`arXiv:2606.29523v1`):
  - `\label{eq:Local_error}`, `\label{eq:def_Omega}`:
    `trajMin`, `trajMax`, `trajCoordBox`, `localStageError`, `localTruncationError`,
    `globalStageError`, `globalGridError`.
  - `\label{eq:Induction_Objective}`, `\label{thm:Consistency}`:
    `contDiffOn_odeSolution`, `contDiffOn_growthRate_comp`,
    `exists_iteratedDerivWithin_growthRate_bound`, `exists_step_bound_spidecStage_mem_interior`,
    `spidec_stage_consistency_uniform`, `spidec_stage_consistency`, `spidec_consistency`,
    `spidec_consistency_of_isPositiveInvariant`.
  - `\label{lem:component-wise_lipschitz}`, `\label{eq:Psi_lem}`:
    `predictorComponentMap`, `sweepComponentMap`, `lipschitzOnWith_predictorComponentMap`,
    `lipschitzOnWith_sweepComponentMap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29523

open Finset Filter Set
open scoped NNReal Topology

/-! ### Trajectory Coordinate Box and Discretization Error Definitions -/

/-- Minimum absolute coordinate value `α = inf_{i, t ∈ [0, T]} |y_i(t)|` of a trajectory `y` on
`[0, T]`. -/
noncomputable def trajMin {N : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) : ℝ :=
  sInf (⋃ i : Fin N, (fun t ↦ |y t i|) '' Set.Icc 0 T)

theorem trajMin_def {N : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    trajMin y T = sInf (⋃ i : Fin N, (fun t ↦ |y t i|) '' Set.Icc 0 T) := by rfl

/-- Maximum absolute coordinate value `β = sup_{i, t ∈ [0, T]} |y_i(t)|` of a trajectory `y` on
`[0, T]`. -/
noncomputable def trajMax {N : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) : ℝ :=
  sSup (⋃ i : Fin N, (fun t ↦ |y t i|) '' Set.Icc 0 T)

theorem trajMax_def {N : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    trajMax y T = sSup (⋃ i : Fin N, (fun t ↦ |y t i|) '' Set.Icc 0 T) := by rfl

/-- Compact coordinate hyperrectangle `{z | ∀ i, trajMin y T ≤ z i ∧ z i ≤ trajMax y T}` enclosing
a positive trajectory `y` on `[0, T]`. -/
def trajCoordBox {N : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {z | ∀ i : Fin N, trajMin y T ≤ z i ∧ z i ≤ trajMax y T}

theorem trajCoordBox_def {N : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    trajCoordBox y T = {z | ∀ i : Fin N, trajMin y T ≤ z i ∧ z i ≤ trajMax y T} := by rfl

@[simp, grind =]
theorem mem_trajCoordBox_iff {N : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    {z : EuclideanSpace ℝ (Fin N)} :
    z ∈ trajCoordBox y T ↔ ∀ i : Fin N, trajMin y T ≤ z i ∧ z i ≤ trajMax y T := by rfl

private def coordBox {N : ℕ} (a b : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {z | ∀ i : Fin N, a ≤ z i ∧ z i ≤ b}

private lemma isCompact_coordBox {N : ℕ} (a b : ℝ) : IsCompact (coordBox (N := N) a b) := by
  have heq : coordBox (N := N) a b =
      (EuclideanSpace.equiv (Fin N) ℝ).symm '' (Set.univ.pi fun _ : Fin N ↦ Set.Icc a b) := by
    ext z
    constructor
    · intro hz
      exact ⟨EuclideanSpace.equiv (Fin N) ℝ z, fun i _ ↦ hz i, by simp⟩
    · rintro ⟨v, hv, rfl⟩ i
      exact hv i trivial
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous

private lemma coordBox_subset_strictPosOrthant {N : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ) :
    coordBox (N := N) a b ⊆ strictPosOrthant N :=
  fun _ hz ↦ mem_strictPosOrthant_iff.mpr fun i ↦ ha.trans_le (hz i).1

/-- For every trajectory `y` and horizon `T`, `trajCoordBox y T` is compact. -/
theorem isCompact_trajCoordBox {N : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    IsCompact (trajCoordBox y T) :=
  isCompact_coordBox (trajMin y T) (trajMax y T)

private lemma isCompact_trajAbsSet {N : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hy : ContinuousOn y (Set.Icc 0 T)) :
    IsCompact (⋃ i : Fin N, (fun t ↦ |y t i|) '' Set.Icc 0 T) :=
  isCompact_iUnion fun i ↦ isCompact_Icc.image_of_continuousOn
    (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hy).abs)

private lemma nonempty_trajAbsSet {N : ℕ} [NeZero N] (y : ℝ → EuclideanSpace ℝ (Fin N))
    {T : ℝ} (hT : 0 ≤ T) :
    (⋃ i : Fin N, (fun t ↦ |y t i|) '' Set.Icc 0 T).Nonempty :=
  ⟨|y 0 0|, Set.mem_iUnion.mpr ⟨0, 0, Set.left_mem_Icc.mpr hT, rfl⟩⟩

/-- For `N ≠ 0`, `0 ≤ T`, and a continuous positive trajectory `y` on `[0, T]`,
`0 < trajMin y T`. -/
theorem trajMin_pos {N : ℕ} [NeZero N] {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ} (hT : 0 ≤ T)
    (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hy_pos : ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N) :
    0 < trajMin y T := by
  have hmem := (isCompact_trajAbsSet hy_cont).sInf_mem (nonempty_trajAbsSet y hT)
  rw [← trajMin_def, Set.mem_iUnion] at hmem
  rcases hmem with ⟨i, t, ht, hval⟩
  rw [← hval]
  exact abs_pos.mpr (mem_strictPosOrthant_iff.mp (hy_pos t ht) i).ne'

/-- For `N ≠ 0`, `0 ≤ T`, and a continuous trajectory `y` on `[0, T]`,
`trajMin y T ≤ trajMax y T`. -/
theorem trajMin_le_trajMax {N : ℕ} [NeZero N] {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hT : 0 ≤ T) (hy_cont : ContinuousOn y (Set.Icc 0 T)) :
    trajMin y T ≤ trajMax y T := by
  have hK := isCompact_trajAbsSet hy_cont
  rcases nonempty_trajAbsSet y hT with ⟨x, hx⟩
  rw [trajMin_def, trajMax_def]
  exact (csInf_le hK.bddBelow hx).trans (le_csSup hK.bddAbove hx)

/-- Every point `y t` (`t ∈ [0, T]`) of a continuous positive trajectory lies in
`trajCoordBox y T`. -/
theorem mem_trajCoordBox_of_mem_Icc {N : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hy_pos : ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    y t ∈ trajCoordBox y T := by
  rw [mem_trajCoordBox_iff]
  intro i
  have hK := isCompact_trajAbsSet hy_cont
  have hmem : |y t i| ∈ ⋃ j : Fin N, (fun s ↦ |y s j|) '' Set.Icc 0 T :=
    Set.mem_iUnion.mpr ⟨i, t, ht, rfl⟩
  have hpos : |y t i| = y t i := abs_of_pos (mem_strictPosOrthant_iff.mp (hy_pos t ht) i)
  rw [trajMin_def, trajMax_def]
  exact ⟨hpos ▸ csInf_le hK.bddBelow hmem, hpos ▸ le_csSup hK.bddAbove hmem⟩

/-- Local stage discretization error
`δ_{(k)}^{n,m}(h) = y(t_n + h τ_m) - y_{(k)}(t_{n,m})` starting from the exact state `y(t_n)`. -/
noncomputable def localStageError {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin N))
    (tn : ℝ) (k : ℕ) (m : Fin (M + 1)) : EuclideanSpace ℝ (Fin N) :=
  y (tn + h * τ m) - spidecStage f τ h k (y tn) m

theorem localStageError_def {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin N))
    (tn : ℝ) (k : ℕ) (m : Fin (M + 1)) :
    localStageError f τ h y tn k m = y (tn + h * τ m) - spidecStage f τ h k (y tn) m := by rfl

@[simp, grind =]
theorem localStageError_apply {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin N))
    (tn : ℝ) (k : ℕ) (m : Fin (M + 1)) (i : Fin N) :
    localStageError f τ h y tn k m i = y (tn + h * τ m) i - spidecStage f τ h k (y tn) m i := by
  rfl

/-- One-step local truncation error `δ(h; t_{n+1}) = y(t_n + h) - Φ^{h, N_k}(y(t_n))`. -/
noncomputable def localTruncationError {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (Nk : ℕ) (y : ℝ → EuclideanSpace ℝ (Fin N))
    (tn : ℝ) : EuclideanSpace ℝ (Fin N) :=
  y (tn + h) - spidecStep f τ h Nk (y tn)

theorem localTruncationError_def {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (Nk : ℕ) (y : ℝ → EuclideanSpace ℝ (Fin N)) (tn : ℝ) :
    localTruncationError f τ h Nk y tn = y (tn + h) - spidecStep f τ h Nk (y tn) := by rfl

@[simp, grind =]
theorem localTruncationError_apply {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (Nk : ℕ) (y : ℝ → EuclideanSpace ℝ (Fin N))
    (tn : ℝ) (i : Fin N) :
    localTruncationError f τ h Nk y tn i = y (tn + h) i - spidecStep f τ h Nk (y tn) i := by rfl

/-- When `τ_M = 1`, the one-step local truncation error coincides with the final stage local error
at sweep `Nk`. -/
theorem localTruncationError_eq_localStageError_last {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {τ : Fin (M + 1) → ℝ} (hM : τ (Fin.last M) = 1) (h : ℝ) (Nk : ℕ)
    (y : ℝ → EuclideanSpace ℝ (Fin N)) (tn : ℝ) :
    localTruncationError f τ h Nk y tn = localStageError f τ h y tn Nk (Fin.last M) := by
  rw [localTruncationError_def, localStageError_def, spidecStep_def, hM, mul_one]

/-- Global stage discretization error
`e_{(k)}^{n,m}(h) = y(n h + h τ_m) - y_{(k)}^{n,m}` along the SPIDeC grid trajectory
initialized at `y 0`. -/
noncomputable def globalStageError {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (Nk : ℕ) (y : ℝ → EuclideanSpace ℝ (Fin N))
    (n k : ℕ) (m : Fin (M + 1)) : EuclideanSpace ℝ (Fin N) :=
  y (n * h + h * τ m) - spidecStage f τ h k (spidecTrajectory f τ h Nk (y 0) n) m

theorem globalStageError_def {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (Nk : ℕ) (y : ℝ → EuclideanSpace ℝ (Fin N))
    (n k : ℕ) (m : Fin (M + 1)) :
    globalStageError f τ h Nk y n k m =
      y (n * h + h * τ m) - spidecStage f τ h k (spidecTrajectory f τ h Nk (y 0) n) m := by rfl

@[simp, grind =]
theorem globalStageError_apply {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (Nk : ℕ) (y : ℝ → EuclideanSpace ℝ (Fin N))
    (n k : ℕ) (m : Fin (M + 1)) (i : Fin N) :
    globalStageError f τ h Nk y n k m i =
      y (n * h + h * τ m) i - spidecStage f τ h k (spidecTrajectory f τ h Nk (y 0) n) m i := by
  rfl

/-- Global grid discretization error `e(h; t_n) = y(n h) - y^n` along the SPIDeC trajectory
initialized at `y 0`. -/
noncomputable def globalGridError {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (Nk : ℕ) (y : ℝ → EuclideanSpace ℝ (Fin N))
    (n : ℕ) : EuclideanSpace ℝ (Fin N) :=
  y (n * h) - spidecTrajectory f τ h Nk (y 0) n

theorem globalGridError_def {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (Nk : ℕ) (y : ℝ → EuclideanSpace ℝ (Fin N)) (n : ℕ) :
    globalGridError f τ h Nk y n = y (n * h) - spidecTrajectory f τ h Nk (y 0) n := by rfl

@[simp, grind =]
theorem globalGridError_zero {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : Fin (M + 1) → ℝ) (h : ℝ) (Nk : ℕ) (y : ℝ → EuclideanSpace ℝ (Fin N)) :
    globalGridError f τ h Nk y 0 = 0 := by
  simp [globalGridError_def]

/-- When `τ_M = 1`, the global grid error at step `n + 1` equals the final stage global error at
step `n` and sweep `Nk`. -/
theorem globalGridError_succ_eq_globalStageError_last {N M : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {τ : Fin (M + 1) → ℝ} (hM : τ (Fin.last M) = 1) (h : ℝ) (Nk : ℕ)
    (y : ℝ → EuclideanSpace ℝ (Fin N)) (n : ℕ) :
    globalGridError f τ h Nk y (n + 1) = globalStageError f τ h Nk y n Nk (Fin.last M) := by
  rw [globalGridError_def, globalStageError_def, spidecTrajectory_succ, spidecStep_def, hM,
    mul_one]
  push_cast
  ring_nf

/-! ### Component-Wise and Stage-Wise Lipschitz Continuity -/

/-- Auxiliary multiplicative predictor component map `ψ_i(x) = x_i exp(h φ(x))`. -/
noncomputable def predictorComponentMap {N : ℕ} (h : ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (i : Fin N) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  x i * Real.exp (h * φ x)

theorem predictorComponentMap_def {N : ℕ} (h : ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (i : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    predictorComponentMap h φ i x = x i * Real.exp (h * φ x) := by rfl

@[simp, grind =]
theorem predictorComponentMap_apply {N : ℕ} (h : ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (i : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    predictorComponentMap h φ i x = x i * Real.exp (h * φ x) := by rfl

/-- Auxiliary multiplicative sweep component map
`Ψ_i(X) = X_0_i exp(h ∑_{j=0}^M q_j φ(X_{j+1}))` on `(M + 2)`-tuples of states. -/
noncomputable def sweepComponentMap {N M : ℕ} (h : ℝ) (q : Fin (M + 1) → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (i : Fin N)
    (X : Fin (M + 2) → EuclideanSpace ℝ (Fin N)) : ℝ :=
  X 0 i * Real.exp (h * ∑ j : Fin (M + 1), q j * φ (X j.succ))

theorem sweepComponentMap_def {N M : ℕ} (h : ℝ) (q : Fin (M + 1) → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (i : Fin N)
    (X : Fin (M + 2) → EuclideanSpace ℝ (Fin N)) :
    sweepComponentMap h q φ i X =
      X 0 i * Real.exp (h * ∑ j : Fin (M + 1), q j * φ (X j.succ)) := by rfl

@[simp, grind =]
theorem sweepComponentMap_apply {N M : ℕ} (h : ℝ) (q : Fin (M + 1) → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (i : Fin N)
    (X : Fin (M + 2) → EuclideanSpace ℝ (Fin N)) :
    sweepComponentMap h q φ i X =
      X 0 i * Real.exp (h * ∑ j : Fin (M + 1), q j * φ (X j.succ)) := by rfl

private lemma exists_lipschitzOnWith_of_isCompact_of_contDiffAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} (hΩ : IsCompact Ω)
    {g : E → F} (hg : ∀ x ∈ Ω, ContDiffAt ℝ 1 g x) :
    ∃ K : ℝ≥0, LipschitzOnWith K g Ω := by
  have hloc : LocallyLipschitzOn Ω g := by
    intro x hx
    rcases (hg x hx).exists_lipschitzOnWith with ⟨K, t, ht, hKt⟩
    exact ⟨K, Ω ∩ t, inter_mem_nhdsWithin Ω ht, hKt.mono Set.inter_subset_right⟩
  exact hloc.exists_lipschitzOnWith_of_compact hΩ

/-- On any compact set `Ω`, if `φ` is continuously differentiable at every point of `Ω`, then
`predictorComponentMap h φ i` is Lipschitz continuous on `Ω`. -/
theorem lipschitzOnWith_predictorComponentMap {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsCompact Ω) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 1 φ x) (h : ℝ) (i : Fin N) :
    ∃ K : ℝ≥0, LipschitzOnWith K (predictorComponentMap h φ i) Ω := by
  refine exists_lipschitzOnWith_of_isCompact_of_contDiffAt hΩ fun x hx ↦ ?_
  have hxi : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin N) ↦ z i) x :=
    contDiffAt_piLp_apply 2
  have hexp : ContDiffAt ℝ 1 (fun z ↦ Real.exp (h * φ z)) x :=
    Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul (hφ x hx))
  exact hxi.mul hexp

/-- On the compact `(M + 2)`-fold product `Ω^{M+2}`, if `φ` is continuously differentiable at
every point of `Ω`, then `sweepComponentMap h q φ i` is Lipschitz continuous. -/
theorem lipschitzOnWith_sweepComponentMap {N M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsCompact Ω) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 1 φ x) (h : ℝ) (q : Fin (M + 1) → ℝ) (i : Fin N) :
    ∃ K : ℝ≥0, LipschitzOnWith K (sweepComponentMap h q φ i)
      (Set.univ.pi fun _ : Fin (M + 2) ↦ Ω) := by
  have hΩ_pi : IsCompact (Set.univ.pi fun _ : Fin (M + 2) ↦ Ω) :=
    isCompact_univ_pi fun _ ↦ hΩ
  refine exists_lipschitzOnWith_of_isCompact_of_contDiffAt hΩ_pi fun X hX ↦ ?_
  have heval : ∀ r : Fin (M + 2),
      ContDiffAt ℝ 1 (fun Y : Fin (M + 2) → EuclideanSpace ℝ (Fin N) ↦ Y r) X :=
    contDiffAt_pi.mp contDiffAt_id
  have hX0 : ContDiffAt ℝ 1 (fun Y : Fin (M + 2) → EuclideanSpace ℝ (Fin N) ↦ Y 0 i) X :=
    (contDiffAt_piLp_apply 2).comp X (heval 0)
  have hsum : ContDiffAt ℝ 1
      (fun Y : Fin (M + 2) → EuclideanSpace ℝ (Fin N) ↦
        ∑ j : Fin (M + 1), q j * φ (Y j.succ)) X :=
    ContDiffAt.sum fun j _ ↦
      contDiffAt_const.mul ((hφ (X j.succ) (hX j.succ trivial)).comp X (heval j.succ))
  exact hX0.mul (Real.contDiff_exp.contDiffAt.comp X (contDiffAt_const.mul hsum))

private lemma abs_exp_sub_exp_le {a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |Real.exp a - Real.exp b| ≤ Real.exp B * |a - b| := by
  have ha' : a ∈ Set.Icc (-B) B := abs_le.mp ha
  have hb' : b ∈ Set.Icc (-B) B := abs_le.mp hb
  have hderiv : ∀ z ∈ Set.Icc (-B) B, ‖deriv Real.exp z‖ ≤ Real.exp B := fun z hz ↦ by
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
    exact Real.exp_le_exp.mpr hz.2
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    (convex_Icc (-B) B).norm_image_sub_le_of_norm_deriv_le
      (fun _ _ ↦ Real.differentiableAt_exp) hderiv hb' ha'

private lemma exp_le_one_add_mul {z B : ℝ} (hB : 0 ≤ B) (hz0 : 0 ≤ z) (hzB : z ≤ B) :
    Real.exp z ≤ 1 + Real.exp B * z := by
  have h := abs_exp_sub_exp_le (a := z) (b := 0) (B := B)
    (by rwa [abs_of_nonneg hz0]) (by rwa [abs_zero])
  rw [Real.exp_zero, sub_zero, abs_of_nonneg hz0] at h
  linarith [le_abs_self (Real.exp z - 1)]

private lemma norm_toLp_mul_le {N : ℕ} (c : Fin N → ℝ) (w : EuclideanSpace ℝ (Fin N))
    {K : ℝ} (hK : 0 ≤ K) (hc : ∀ i : Fin N, |c i| ≤ K) :
    ‖(WithLp.toLp 2 fun i ↦ c i * w i : EuclideanSpace ℝ (Fin N))‖ ≤ K * ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hK,
    ← Real.sqrt_mul (sq_nonneg K), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  have h1 : |c i * w i| ≤ K * |w i| := by
    rw [abs_mul]
    exact mul_le_mul (hc i) le_rfl (abs_nonneg _) hK
  have h2 := mul_self_le_mul_self (abs_nonneg _) h1
  nlinarith [sq_abs (c i * w i), sq_abs (w i)]

/-! ### Smoothness Propagation along Positive Autonomous ODE Solutions -/

private lemma mem_Ω_of_trajCoordBox_subset_interior {N : ℕ}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hy_pos : ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N)
    (hBox_sub : trajCoordBox y T ⊆ interior Ω) :
    ∀ t ∈ Set.Icc 0 T, y t ∈ Ω :=
  fun _ ht ↦ interior_subset (hBox_sub (mem_trajCoordBox_of_mem_Icc hy_cont hy_pos ht))

/-- Regularity bootstrap for autonomous ODE solutions on `[0, T]` (`0 < T`): if `y` solves
`y'(t) = f (y t)` on `[0, T]` while remaining in `Ω`, and `f` is `C^q` on `Ω` (`q : ℕ`), then `y`
is `C^{q + 1}` on `[0, T]`. -/
theorem contDiffOn_odeSolution {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {q : ℕ}
    (hT : 0 < T) (hy_ode : IsODESolutionOn f y T)
    (hy_mem : ∀ t ∈ Set.Icc 0 T, y t ∈ Ω) (hf : ContDiffOn ℝ q f Ω) :
    ContDiffOn ℝ (q + 1) y (Set.Icc 0 T) := by
  rcases isODESolutionOn_iff.mp hy_ode with ⟨hy_cont, hy_deriv⟩
  have hdiff : DifferentiableOn ℝ y (Set.Icc 0 T) :=
    fun t ht ↦ (hy_deriv t ht).differentiableWithinAt
  have hu : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
  have hdw : Set.EqOn (derivWithin y (Set.Icc 0 T)) (f ∘ y) (Set.Icc 0 T) :=
    fun t ht ↦ (hy_deriv t ht).derivWithin (hu t ht)
  induction q with
  | zero =>
    rw [Nat.cast_zero, zero_add, show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin hu]
    refine ⟨hdiff, fun h ↦ by simp at h, ?_⟩
    exact (contDiffOn_zero.mpr (hf.continuousOn.comp hy_cont hy_mem)).congr hdw
  | succ k ih =>
    have hyk : ContDiffOn ℝ (k + 1) y (Set.Icc 0 T) :=
      ih (hf.of_le (by exact_mod_cast Nat.le_succ k))
    have hfk : ContDiffOn ℝ (k + 1) f Ω := hf.of_le (by norm_cast)
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin hu]
    refine ⟨hdiff, fun h ↦ by simp at h, ?_⟩
    exact (hfk.comp hyk hy_mem).congr hdw

/-- If `f` is `C^q` on `Ω ⊆ strictPosOrthant N`, then each component per-capita growth rate
`z ↦ growthRate f z i` is `C^q` on `Ω`. -/
theorem contDiffOn_growthRate {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {q : WithTop ℕ∞}
    (hΩ : Ω ⊆ strictPosOrthant N) (hf : ContDiffOn ℝ q f Ω) (i : Fin N) :
    ContDiffOn ℝ q (fun z ↦ growthRate f z i) Ω := by
  have hfi : ContDiffOn ℝ q (fun z ↦ f z i) Ω :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.comp_contDiffOn hf
  have hzi : ContDiffOn ℝ q (fun z : EuclideanSpace ℝ (Fin N) ↦ z i) Ω :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.contDiffOn
  have hne : ∀ z ∈ Ω, z i ≠ 0 := fun z hz ↦ (mem_strictPosOrthant_iff.mp (hΩ hz) i).ne'
  simpa only [growthRate_apply] using hfi.fun_div hzi hne

/-- Along an ODE solution `y` staying in `Ω ⊆ strictPosOrthant N` on `[0, T]` (`0 < T`), if `f`
is `C^q` on `Ω`, then `t ↦ growthRate f (y t) i` is `C^q` on `[0, T]`. -/
theorem contDiffOn_growthRate_comp {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {q : ℕ}
    (hT : 0 < T) (hy_ode : IsODESolutionOn f y T)
    (hy_mem : ∀ t ∈ Set.Icc 0 T, y t ∈ Ω) (hΩ : Ω ⊆ strictPosOrthant N)
    (hf : ContDiffOn ℝ q f Ω) (i : Fin N) :
    ContDiffOn ℝ q (fun t ↦ growthRate f (y t) i) (Set.Icc 0 T) := by
  have hy_cd : ContDiffOn ℝ q y (Set.Icc 0 T) :=
    (contDiffOn_odeSolution hT hy_ode hy_mem hf).of_le (by norm_cast; exact Nat.le_succ q)
  exact (contDiffOn_growthRate hΩ hf i).comp hy_cd hy_mem

/-- Along an ODE solution `y` in `Ω ⊆ strictPosOrthant N` on `[0, T]` (`0 < T`), if `f` is
`C^{M + 1}` on `Ω`, then the `(M + 1)`-st iterated derivative of `t ↦ growthRate f (y t) i` on
`[0, T]` is uniformly bounded across all `i : Fin N` and `t ∈ [0, T]`. -/
theorem exists_iteratedDerivWithin_growthRate_bound {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hT : 0 < T) (hy_ode : IsODESolutionOn f y T)
    (hy_mem : ∀ t ∈ Set.Icc 0 T, y t ∈ Ω) (hΩ : Ω ⊆ strictPosOrthant N)
    (hf : ContDiffOn ℝ (M + 1) f Ω) :
    ∃ B ≥ 0, ∀ i : Fin N, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin (M + 1) (fun u ↦ growthRate f (y u) i) (Set.Icc 0 T) t| ≤ B := by
  have hf' : ContDiffOn ℝ ((M + 1 : ℕ) : WithTop ℕ∞) f Ω := by simpa [Nat.cast_add] using hf
  have hcont : ∀ i : Fin N, ∃ B_i : ℝ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin (M + 1) (fun u ↦ growthRate f (y u) i) (Set.Icc 0 T) t| ≤ B_i := by
    intro i
    have hg : ContDiffOn ℝ ((M + 1 : ℕ) : WithTop ℕ∞)
        (fun u ↦ growthRate f (y u) i) (Set.Icc 0 T) :=
      contDiffOn_growthRate_comp hT hy_ode hy_mem hΩ hf' i
    have hcont_i : ContinuousOn
        (iteratedDerivWithin (M + 1) (fun u ↦ growthRate f (y u) i) (Set.Icc 0 T))
        (Set.Icc 0 T) :=
      hg.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hT)
    simpa only [Real.norm_eq_abs] using isCompact_Icc.exists_bound_of_continuousOn hcont_i
  choose B_i hB_i using hcont
  refine ⟨∑ i : Fin N, max (B_i i) 0, Finset.sum_nonneg fun _ _ ↦ le_max_right _ _,
    fun i t ht ↦ ?_⟩
  exact (hB_i i t ht).trans ((le_max_left (B_i i) 0).trans
    (Finset.single_le_sum (fun j _ ↦ le_max_right (B_i j) 0) (Finset.mem_univ i)))

/-! ### Safety Margin Box and Uniform One-Step Stage Containment -/

private lemma exists_safety_coordBox {N : ℕ} [NeZero N]
    {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hT : 0 ≤ T) (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hy_pos : ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N)
    (hBox_sub : trajCoordBox y T ⊆ interior Ω) :
    ∃ δ > 0, δ < trajMin y T / 2 ∧
      coordBox (trajMin y T - δ) (trajMax y T + δ) ⊆ interior Ω := by
  have hα : 0 < trajMin y T := trajMin_pos hT hy_cont hy_pos
  have hαβ : trajMin y T ≤ trajMax y T := trajMin_le_trajMax hT hy_cont
  obtain ⟨r, hr_pos, hr_thick⟩ :=
    (isCompact_trajCoordBox y T).exists_thickening_subset_open isOpen_interior hBox_sub
  let δ : ℝ := min (trajMin y T / 3) (r / (2 * ((N : ℝ) + 1)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_half : δ < trajMin y T / 2 := by
    have h1 : δ ≤ trajMin y T / 3 := min_le_left _ _
    linarith
  refine ⟨δ, hδ_pos, hδ_half, fun z hz ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 (fun i ↦ max (trajMin y T) (min (z i) (trajMax y T)))
  have hw_mem : w ∈ trajCoordBox y T := by
    rw [mem_trajCoordBox_iff]
    intro i
    exact ⟨le_max_left _ _, max_le hαβ (min_le_right _ _)⟩
  have hcoord : ∀ i : Fin N, |z i - w i| ≤ δ := fun i ↦ by
    have hzi1 : trajMin y T - δ ≤ z i := (hz i).1
    have hzi2 : z i ≤ trajMax y T + δ := (hz i).2
    have hw_lo : min (z i) (trajMax y T) ≤ w i := le_max_right _ _
    have hw_hi : w i ≤ max (trajMin y T) (z i) := max_le_max_left _ (min_le_left _ _)
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have hmin : z i - δ ≤ min (z i) (trajMax y T) := le_min (by linarith) (by linarith)
      linarith
    · have hmax : max (trajMin y T) (z i) ≤ z i + δ := max_le (by linarith) (by linarith)
      linarith
  have hdist_sq : dist z w ^ 2 ≤ (N : ℝ) * δ ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin N, ‖(z - w).ofLp i‖ ^ 2
        = ∑ i : Fin N, |z i - w i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin N, δ ^ 2 := Finset.sum_le_sum fun i _ ↦
          sq_le_sq' (by linarith [abs_nonneg (z i - w i), hcoord i]) (hcoord i)
      _ = (N : ℝ) * δ ^ 2 := by simp
  have hδ_r : δ ≤ r / (2 * ((N : ℝ) + 1)) := min_le_right _ _
  have hr_sq : (N : ℝ) * δ ^ 2 < r ^ 2 := by
    have hN_le : (N : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
    have hsq : δ ^ 2 ≤ (r / (2 * ((N : ℝ) + 1))) ^ 2 := by
      have hden_nn : (0 : ℝ) ≤ 2 * ((N : ℝ) + 1) := by positivity
      exact sq_le_sq' (by linarith [hδ_pos, div_nonneg hr_pos.le hden_nn]) hδ_r
    calc (N : ℝ) * δ ^ 2
        ≤ ((N : ℝ) + 1) ^ 2 * (r / (2 * ((N : ℝ) + 1))) ^ 2 := by
          exact mul_le_mul hN_le hsq (sq_nonneg δ) (by positivity)
      _ = r ^ 2 / 4 := by
          have hNp : ((N : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hNp]
          ring
      _ < r ^ 2 := by nlinarith [sq_pos_of_pos hr_pos]
  have hdist : dist z w < r := by
    nlinarith [dist_nonneg (x := z) (y := w), hdist_sq, hr_sq]
  exact hr_thick (Metric.mem_thickening_iff.mpr ⟨w, hw_mem, hdist⟩)

private lemma exists_growthRate_abs_bound {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_cpt : IsCompact Ω) (hΩ_sub : Ω ⊆ strictPosOrthant N)
    (hf_cont : ContinuousOn f Ω) :
    ∃ Φ ≥ 0, ∀ z ∈ Ω, ∀ i : Fin N, |growthRate f z i| ≤ Φ := by
  have hbi : ∀ i : Fin N, ∃ B_i : ℝ, ∀ z ∈ Ω, |growthRate f z i| ≤ B_i := fun i ↦ by
    have hfi : ContinuousOn (fun z ↦ f z i) Ω :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hf_cont
    have hzi : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) ↦ z i) Ω :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).continuousOn
    have hgi : ContinuousOn (fun z ↦ growthRate f z i) Ω := by
      simp_rw [growthRate_apply]
      exact hfi.div hzi fun z hz ↦ (mem_strictPosOrthant_iff.mp (hΩ_sub hz) i).ne'
    simpa only [Real.norm_eq_abs] using hΩ_cpt.exists_bound_of_continuousOn hgi
  choose B_i hB_i using hbi
  refine ⟨∑ i : Fin N, max (B_i i) 0, Finset.sum_nonneg fun _ _ ↦ le_max_right _ _,
    fun z hz i ↦ ?_⟩
  exact (hB_i i z hz).trans ((le_max_left (B_i i) 0).trans
    (Finset.single_le_sum (fun j _ ↦ le_max_right (B_i j) 0) (Finset.mem_univ i)))

private lemma exists_stage_containment_coordBox {N M : ℕ} [NeZero N]
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hT : 0 ≤ T) (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hy_pos : ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N)
    (hτ : IsSPIDeCNodes τ) (hΩ_cpt : IsCompact Ω) (hΩ_sub : Ω ⊆ strictPosOrthant N)
    (hBox_sub : trajCoordBox y T ⊆ interior Ω) (hf_cont : ContinuousOn f Ω) :
    ∃ δ > 0, ∃ Φ ≥ 0, ∃ h₁ > 0,
      δ < trajMin y T / 2 ∧
      coordBox (trajMin y T - δ) (trajMax y T + δ) ⊆ interior Ω ∧
      (∀ z ∈ Ω, ∀ i : Fin N, |growthRate f z i| ≤ Φ) ∧
      ∀ h ∈ Set.Ioc 0 h₁, ∀ tn ∈ Set.Icc 0 T, ∀ k : ℕ, ∀ m : Fin (M + 1),
        spidecStage f τ h k (y tn) m ∈ coordBox (trajMin y T - δ) (trajMax y T + δ) := by
  obtain ⟨δ, hδ_pos, hδ_half, hK_sub⟩ :=
    exists_safety_coordBox hT hy_cont hy_pos hBox_sub
  obtain ⟨Φ, hΦ_nonneg, hΦ_bound⟩ := exists_growthRate_abs_bound hΩ_cpt hΩ_sub hf_cont
  have hα : 0 < trajMin y T := trajMin_pos hT hy_cont hy_pos
  have hαβ : trajMin y T ≤ trajMax y T := trajMin_le_trajMax hT hy_cont
  have hβ : 0 < trajMax y T := hα.trans_le hαβ
  have hαδ_pos : 0 < trajMin y T - δ := by linarith
  have hCQ : 1 ≤ quadRowNorm τ := one_le_quadRowNorm hτ
  let M_log : ℝ := min (Real.log (trajMin y T / (trajMin y T - δ)))
    (Real.log ((trajMax y T + δ) / trajMax y T))
  have hM_log_pos : 0 < M_log := by
    refine lt_min (Real.log_pos ?_) (Real.log_pos ?_)
    · rw [one_lt_div hαδ_pos]; linarith
    · rw [one_lt_div hβ]; linarith
  let h₁ : ℝ := M_log / (quadRowNorm τ * (Φ + 1))
  have hh₁_pos : 0 < h₁ := by positivity
  refine ⟨δ, hδ_pos, Φ, hΦ_nonneg, h₁, hh₁_pos, hδ_half, hK_sub, hΦ_bound,
    fun h hh tn htn k ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh_le : h ≤ h₁ := hh.2
  have htn_box : y tn ∈ trajCoordBox y T := mem_trajCoordBox_of_mem_Icc hy_cont hy_pos htn
  have h_coord_box : ∀ {g : Fin N → ℝ}, (∀ i, |g i| ≤ h₁ * quadRowNorm τ * Φ) →
      ∀ m_vec : EuclideanSpace ℝ (Fin N), (∀ i, m_vec i = y tn i * Real.exp (g i)) →
        m_vec ∈ coordBox (trajMin y T - δ) (trajMax y T + δ) := by
    intro g hg m_vec hm_eq
    have hexp_le_M : ∀ i, |g i| ≤ M_log := fun i ↦ by
      calc |g i| ≤ h₁ * quadRowNorm τ * Φ := hg i
        _ ≤ h₁ * quadRowNorm τ * (Φ + 1) := by gcongr; linarith
        _ = M_log := by
          have hden : quadRowNorm τ * (Φ + 1) ≠ 0 := by positivity
          simp only [h₁]
          field_simp [hden]
    intro i
    rw [hm_eq i]
    rcases (mem_trajCoordBox_iff.mp htn_box) i with ⟨hy_lo, hy_hi⟩
    have hexp_upper : Real.exp (g i) ≤ (trajMax y T + δ) / trajMax y T := by
      have h1 : g i ≤ Real.log ((trajMax y T + δ) / trajMax y T) :=
        (le_abs_self _).trans ((hexp_le_M i).trans (min_le_right _ _))
      calc Real.exp (g i) ≤ Real.exp (Real.log ((trajMax y T + δ) / trajMax y T)) :=
            Real.exp_le_exp.mpr h1
        _ = (trajMax y T + δ) / trajMax y T := Real.exp_log (by positivity)
    have hexp_lower : (trajMin y T - δ) / trajMin y T ≤ Real.exp (g i) := by
      have h1 : -Real.log (trajMin y T / (trajMin y T - δ)) ≤ g i := by
        have h2 : |g i| ≤ Real.log (trajMin y T / (trajMin y T - δ)) :=
          (hexp_le_M i).trans (min_le_left _ _)
        linarith [neg_abs_le (g i)]
      have hdiv : (trajMin y T - δ) / trajMin y T =
          (trajMin y T / (trajMin y T - δ))⁻¹ := by
        field_simp [hα.ne', hαδ_pos.ne']
      calc (trajMin y T - δ) / trajMin y T
          = (trajMin y T / (trajMin y T - δ))⁻¹ := hdiv
        _ = (Real.exp (Real.log (trajMin y T / (trajMin y T - δ))))⁻¹ := by
            rw [Real.exp_log (by positivity)]
        _ = Real.exp (-Real.log (trajMin y T / (trajMin y T - δ))) := (Real.exp_neg _).symm
        _ ≤ Real.exp (g i) := Real.exp_le_exp.mpr h1
    constructor
    · calc trajMin y T - δ
          = trajMin y T * ((trajMin y T - δ) / trajMin y T) := by field_simp [hα.ne']
        _ ≤ y tn i * Real.exp (g i) :=
          mul_le_mul hy_lo hexp_lower (by positivity) (hα.le.trans hy_lo)
    · calc y tn i * Real.exp (g i)
          ≤ trajMax y T * ((trajMax y T + δ) / trajMax y T) :=
            mul_le_mul hy_hi hexp_upper (Real.exp_pos _).le hβ.le
        _ = trajMax y T + δ := by field_simp [hβ.ne']
  induction k with
  | zero =>
    intro m
    refine h_coord_box (g := fun i ↦ h * τ m * growthRate f (y tn) i) (fun i ↦ ?_) _
      (fun i ↦ by rw [spidecStage_zero, spidecPredictor_apply])
    have hτm : |τ m| ≤ 1 := abs_le.mpr ⟨by linarith [(hτ.mem_Icc m).1], (hτ.mem_Icc m).2⟩
    have hgr : |growthRate f (y tn) i| ≤ Φ :=
      hΦ_bound (y tn) (interior_subset (hBox_sub htn_box)) i
    rw [abs_mul, abs_mul, abs_of_pos hh_pos]
    calc h * |τ m| * |growthRate f (y tn) i|
        ≤ h₁ * quadRowNorm τ * Φ := by
          exact mul_le_mul (mul_le_mul hh_le (hτm.trans hCQ) (abs_nonneg _) hh₁_pos.le)
            hgr (abs_nonneg _) (by positivity)
  | succ k ih =>
    intro m
    refine h_coord_box
      (g := fun i ↦ h * ∑ j : Fin (M + 1), quadMatrix τ m j *
        growthRate f (spidecStage f τ h k (y tn) j) i)
      (fun i ↦ ?_) _ (fun i ↦ by rw [spidecStage_succ, spidecSweepStep_apply])
    rw [abs_mul, abs_of_pos hh_pos]
    have hsum_le : |∑ j : Fin (M + 1), quadMatrix τ m j *
        growthRate f (spidecStage f τ h k (y tn) j) i| ≤ quadRowNorm τ * Φ := by
      calc |∑ j : Fin (M + 1), quadMatrix τ m j *
              growthRate f (spidecStage f τ h k (y tn) j) i|
          ≤ ∑ j : Fin (M + 1), |quadMatrix τ m j *
              growthRate f (spidecStage f τ h k (y tn) j) i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin (M + 1), |quadMatrix τ m j| *
              |growthRate f (spidecStage f τ h k (y tn) j) i| := by
            simp_rw [abs_mul]
        _ ≤ ∑ j : Fin (M + 1), |quadMatrix τ m j| * Φ := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact hΦ_bound _ (interior_subset (hK_sub (ih j))) i
        _ = (∑ j : Fin (M + 1), |quadMatrix τ m j|) * Φ := (Finset.sum_mul _ _ _).symm
        _ ≤ quadRowNorm τ * Φ :=
            mul_le_mul_of_nonneg_right (sum_abs_quadMatrix_le_quadRowNorm τ m) hΦ_nonneg
    calc h * |∑ j : Fin (M + 1), quadMatrix τ m j *
            growthRate f (spidecStage f τ h k (y tn) j) i|
        ≤ h₁ * (quadRowNorm τ * Φ) :=
          mul_le_mul hh_le hsum_le (abs_nonneg _) hh₁_pos.le
      _ = h₁ * quadRowNorm τ * Φ := by ring

/-- Uniform one-step stage containment: under `0 < T`, `ContinuousOn y [0, T]`, positivity on
`[0, T]`, admissible SPIDeC nodes `τ`, compact `Ω ⊆ strictPosOrthant N` with
`trajCoordBox y T ⊆ interior Ω`, and `ContinuousOn f Ω`, there exists `h₁ > 0` such that
`spidecStage f τ h k (y tn) m ∈ interior Ω` for all `h ∈ (0, h₁]`, `tn ∈ [0, T]`, `k : ℕ`, and
`m : Fin (M + 1)`. -/
theorem exists_step_bound_spidecStage_mem_interior {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hT : 0 < T) (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hy_pos : ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N)
    (hτ : IsSPIDeCNodes τ) (hΩ_cpt : IsCompact Ω) (hΩ_sub : Ω ⊆ strictPosOrthant N)
    (hBox_sub : trajCoordBox y T ⊆ interior Ω) (hf_cont : ContinuousOn f Ω) :
    ∃ h₁ > 0, ∀ h ∈ Set.Ioc 0 h₁, ∀ tn ∈ Set.Icc 0 T, ∀ k : ℕ, ∀ m : Fin (M + 1),
      spidecStage f τ h k (y tn) m ∈ interior Ω := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨1, zero_lt_one, fun h _ tn _ k m ↦ ?_⟩
    exact hBox_sub (mem_trajCoordBox_iff.mpr fun i ↦ Fin.elim0 i)
  · let _ : NeZero N := ⟨hN.ne'⟩
    obtain ⟨_, _, _, _, h₁, hh₁_pos, _, hK_sub, _, hmem⟩ :=
      exists_stage_containment_coordBox hT.le hy_cont hy_pos hτ hΩ_cpt hΩ_sub hBox_sub hf_cont
    exact ⟨h₁, hh₁_pos, fun h hh tn htn k m ↦ hK_sub (hmem h hh tn htn k m)⟩

/-! ### Inductive Stage Consistency and Order-`min (M + 1) (Nk + 1)` Local Consistency -/

private lemma norm_le_sqrt_card_mul_of_forall_abs_le {N : ℕ}
    {v : EuclideanSpace ℝ (Fin N)} {A : ℝ} (hA : 0 ≤ A)
    (hv : ∀ i : Fin N, |v i| ≤ A) :
    ‖v‖ ≤ Real.sqrt N * A := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hA, ← Real.sqrt_mul (Nat.cast_nonneg N)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin N, ‖v.ofLp i‖ ^ 2
      = ∑ i : Fin N, |v i| ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin N, A ^ 2 := Finset.sum_le_sum fun i _ ↦
        sq_le_sq' (by linarith [abs_nonneg (v i), hv i]) (hv i)
    _ = (N : ℝ) * A ^ 2 := by simp

private lemma exists_growthRate_lipschitzOn_coordBox {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {a b : ℝ}
    (hK_sub : coordBox (N := N) a b ⊆ interior Ω) (hΩ_sub : Ω ⊆ strictPosOrthant N)
    (hf1 : ContDiffOn ℝ 1 f Ω) :
    ∃ L : ℝ≥0, ∀ i : Fin N,
      LipschitzOnWith L (fun z ↦ growthRate f z i) (coordBox (N := N) a b) := by
  have hLi : ∀ i : Fin N, ∃ L_i : ℝ≥0,
      LipschitzOnWith L_i (fun z ↦ growthRate f z i) (coordBox (N := N) a b) := by
    intro i
    have hφ : ContDiffOn ℝ 1 (fun z ↦ growthRate f z i) (interior Ω) :=
      (contDiffOn_growthRate hΩ_sub hf1 i).mono interior_subset
    exact exists_lipschitzOnWith_of_isCompact_of_contDiffAt (isCompact_coordBox a b)
      fun x hx ↦ hφ.contDiffAt (isOpen_interior.mem_nhds (hK_sub hx))
  choose L_i hL_i using hLi
  refine ⟨Finset.univ.sup L_i, fun i ↦ ?_⟩
  exact (hL_i i).weaken (Finset.le_sup (Finset.mem_univ i))

private lemma exists_growthRate_comp_lipschitz_bound {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hT : 0 < T) (hy_ode : IsODESolutionOn f y T)
    (hy_mem : ∀ t ∈ Set.Icc 0 T, y t ∈ Ω) (hΩ_sub : Ω ⊆ strictPosOrthant N)
    (hf1 : ContDiffOn ℝ 1 f Ω) :
    ∃ D ≥ 0, ∀ i : Fin N, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      |growthRate f (y s) i - growthRate f (y t) i| ≤ D * |s - t| := by
  have hf1' : ContDiffOn ℝ (1 : ℕ) f Ω := by simpa using hf1
  have hdi : ∀ i : Fin N, ∃ D_i : ℝ, ∀ t ∈ Set.Icc 0 T,
      |derivWithin (fun u ↦ growthRate f (y u) i) (Set.Icc 0 T) t| ≤ D_i := fun i ↦ by
    have hg : ContDiffOn ℝ (1 : ℕ) (fun u ↦ growthRate f (y u) i) (Set.Icc 0 T) :=
      contDiffOn_growthRate_comp hT hy_ode hy_mem hΩ_sub hf1' i
    have hcont : ContinuousOn
        (derivWithin (fun u ↦ growthRate f (y u) i) (Set.Icc 0 T)) (Set.Icc 0 T) :=
      hg.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
    simpa only [Real.norm_eq_abs] using isCompact_Icc.exists_bound_of_continuousOn hcont
  choose D_i hD_i using hdi
  let D : ℝ := ∑ i : Fin N, max (D_i i) 0
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  refine ⟨D, hD_nonneg, fun i s hs t ht ↦ ?_⟩
  have hg : ContDiffOn ℝ (1 : ℕ) (fun u ↦ growthRate f (y u) i) (Set.Icc 0 T) :=
    contDiffOn_growthRate_comp hT hy_ode hy_mem hΩ_sub hf1' i
  have hdiff : DifferentiableOn ℝ (fun u ↦ growthRate f (y u) i) (Set.Icc 0 T) :=
    hg.differentiableOn (by simp)
  have hbound : ∀ u ∈ Set.Icc 0 T,
      ‖derivWithin (fun v ↦ growthRate f (y v) i) (Set.Icc 0 T) u‖ ≤ D := fun u hu ↦ by
    rw [Real.norm_eq_abs]
    exact (hD_i i u hu).trans ((le_max_left (D_i i) 0).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right (D_i j) 0) (Finset.mem_univ i)))
  simpa only [Real.norm_eq_abs] using
    (convex_Icc 0 T).norm_image_sub_le_of_norm_derivWithin_le hdiff hbound ht hs

private lemma integral_growthRate_sub_nodalReconstruct_le {M : ℕ}
    {τ : Fin (M + 1) → ℝ} {g : ℝ → ℝ} {T B h tn : ℝ}
    (hT : 0 < T) (hτ : IsSPIDeCNodes τ)
    (hg : ContDiffOn ℝ (M + 1) g (Set.Icc 0 T))
    (hB : ∀ t ∈ Set.Icc 0 T, |iteratedDerivWithin (M + 1) g (Set.Icc 0 T) t| ≤ B)
    (hh_pos : 0 < h) (htn0 : 0 ≤ tn) (htnh : tn + h ≤ T) (m : Fin (M + 1)) :
    |(∫ s in tn..(tn + h * τ m), g s) -
        h * ∑ j : Fin (M + 1), quadMatrix τ m j * g (tn + h * τ j)| ≤
      (B / ((M + 1).factorial : ℝ)) * h ^ (M + 2) := by
  have hτm_mem := hτ.mem_Icc m
  have hτm0 : 0 ≤ τ m := hτm_mem.1
  have hτm1 : τ m ≤ 1 := hτm_mem.2
  have h_change : ∫ s in tn..(tn + h * τ m), g s =
      h * ∫ s in (0 : ℝ)..τ m, g (tn + h * s) := by
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := τ m) g hh_pos.ne' tn
    simp only [mul_zero, zero_add, smul_eq_mul] at hcomp
    have hcomp' : ∫ s in (0 : ℝ)..τ m, g (tn + h * s) =
        h⁻¹ * ∫ s in tn..(tn + h * τ m), g s := by
      simpa only [add_comm tn, mul_comm (τ m) h] using hcomp
    rw [hcomp', ← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul]
  have h_quad : ∑ j : Fin (M + 1), quadMatrix τ m j * g (tn + h * τ j) =
      ∫ s in (0 : ℝ)..τ m, Lagrange.nodalReconstruct τ (fun j ↦ g (tn + h * τ j)) s := by
    have hterm : ∀ j : Fin (M + 1),
        quadMatrix τ m j * g (tn + h * τ j) =
          ∫ s in (0 : ℝ)..τ m, (Lagrange.basis Finset.univ τ j).eval s * g (tn + h * τ j) := by
      intro j
      rw [quadMatrix_apply, intervalIntegral.integral_mul_const]
    have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin (M + 1))),
        IntervalIntegrable
          (fun s ↦ (Lagrange.basis Finset.univ τ j).eval s * g (tn + h * τ j))
          MeasureTheory.volume 0 (τ m) := by
      intro j _
      have heval_eq : (fun s : ℝ ↦ (Lagrange.basis Finset.univ τ j).eval s) =
          fun s : ℝ ↦ Lagrange.nodalReconstruct τ (Pi.single j (1 : ℝ)) s := by
        ext s
        simp [Lagrange.nodalReconstruct_apply, Pi.single_apply]
      have hcont_b : Continuous (fun s : ℝ ↦ (Lagrange.basis Finset.univ τ j).eval s) := by
        rw [heval_eq]
        exact (Lagrange.contDiff_nodalReconstruct τ (Pi.single j (1 : ℝ)) 0).continuous
      exact (hcont_b.mul continuous_const).intervalIntegrable 0 (τ m)
    simp_rw [hterm]
    rw [← intervalIntegral.integral_finsetSum hint_j]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [Lagrange.nodalReconstruct_apply, smul_eq_mul]
  have hint_g : IntervalIntegrable (fun s ↦ g (tn + h * s)) MeasureTheory.volume 0 (τ m) := by
    have hcont_g : ContinuousOn (fun s ↦ g (tn + h * s)) (Set.uIcc 0 (τ m)) := by
      rw [Set.uIcc_of_le hτm0]
      have haff : Continuous (fun s : ℝ ↦ tn + h * s) :=
        continuous_const.add (continuous_const.mul continuous_id)
      refine hg.continuousOn.comp haff.continuousOn fun s hs ↦ ?_
      exact ⟨by nlinarith [hs.1], by nlinarith [hs.2, hτm1]⟩
    exact hcont_g.intervalIntegrable
  have hint_P : IntervalIntegrable
      (fun s ↦ Lagrange.nodalReconstruct τ (fun j ↦ g (tn + h * τ j)) s)
      MeasureTheory.volume 0 (τ m) :=
    (Lagrange.contDiff_nodalReconstruct τ
      (fun j ↦ g (tn + h * τ j)) 0).continuous.intervalIntegrable 0 (τ m)
  rw [h_change, h_quad, ← mul_sub, ← intervalIntegral.integral_sub hint_g hint_P, abs_mul,
    abs_of_pos hh_pos]
  have htn_lt : tn < tn + h := by linarith
  have hsub : Set.Icc tn (tn + h) ⊆ Set.Icc 0 T := Set.Icc_subset_Icc htn0 htnh
  have hξ_inj : Function.Injective (fun j ↦ tn + h * τ j) := fun j₁ j₂ hj ↦
    hτ.injective (mul_left_cancel₀ hh_pos.ne' (add_left_cancel hj))
  have hξ_mem : ∀ j : Fin (M + 1), tn + h * τ j ∈ Set.Icc tn (tn + h) := fun j ↦
    ⟨by nlinarith [(hτ.mem_Icc j).1], by nlinarith [(hτ.mem_Icc j).2]⟩
  have hg_sub : ContDiffOn ℝ (M + 1) g (Set.Icc tn (tn + h)) := hg.mono hsub
  have hB_sub : ∀ t ∈ Set.Icc tn (tn + h),
      ‖iteratedDerivWithin (M + 1) g (Set.Icc tn (tn + h)) t‖ ≤ B := fun t ht ↦ by
    have hg_cast : ContDiffOn ℝ ((M + 1 : ℕ) : WithTop ℕ∞) g (Set.Icc 0 T) := by
      simpa [Nat.cast_add] using hg
    have heq : iteratedDerivWithin (M + 1) g (Set.Icc tn (tn + h)) t =
        iteratedDerivWithin (M + 1) g (Set.Icc 0 T) t :=
      congrArg (fun m ↦ m (fun _ ↦ 1)) (iteratedFDerivWithin_subset hsub
        (uniqueDiffOn_Icc htn_lt) (uniqueDiffOn_Icc hT) hg_cast ht)
    rw [heq, Real.norm_eq_abs]
    exact hB t (hsub ht)
  have hpt : ∀ s ∈ Set.uIoc 0 (τ m),
      ‖g (tn + h * s) - Lagrange.nodalReconstruct τ (fun j ↦ g (tn + h * τ j)) s‖ ≤
        (B / ((M + 1).factorial : ℝ)) * h ^ (M + 1) := by
    intro s hs
    rw [Set.uIoc_of_le hτm0] at hs
    have hs0 : 0 ≤ s := hs.1.le
    have hs1 : s ≤ 1 := hs.2.trans hτm1
    have hts_mem : tn + h * s ∈ Set.Icc tn (tn + h) := ⟨by nlinarith, by nlinarith⟩
    have hrem := Lagrange.norm_sub_nodalReconstruct_le_pow htn_lt hξ_inj hξ_mem hg_sub hB_sub
      hts_mem
    rw [Lagrange.nodalReconstruct_affine hh_pos.ne' (fun j ↦ g (tn + h * τ j)) s,
      add_sub_cancel_left] at hrem
    exact hrem
  have hint_norm : ‖∫ s in (0 : ℝ)..τ m,
      (g (tn + h * s) - Lagrange.nodalReconstruct τ (fun j ↦ g (tn + h * τ j)) s)‖ ≤
      (B / ((M + 1).factorial : ℝ)) * h ^ (M + 1) * |τ m - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hτm0] at hint_norm
  have hB_nonneg : 0 ≤ B :=
    (abs_nonneg _).trans (hB 0 (Set.left_mem_Icc.mpr hT.le))
  have hint_le : |∫ s in (0 : ℝ)..τ m,
      (g (tn + h * s) - Lagrange.nodalReconstruct τ (fun j ↦ g (tn + h * τ j)) s)| ≤
      (B / ((M + 1).factorial : ℝ)) * h ^ (M + 1) := by
    calc |∫ s in (0 : ℝ)..τ m,
            (g (tn + h * s) - Lagrange.nodalReconstruct τ (fun j ↦ g (tn + h * τ j)) s)|
        ≤ (B / ((M + 1).factorial : ℝ)) * h ^ (M + 1) * τ m := hint_norm
      _ ≤ (B / ((M + 1).factorial : ℝ)) * h ^ (M + 1) * 1 :=
          mul_le_mul_of_nonneg_left hτm1 (by positivity)
      _ = (B / ((M + 1).factorial : ℝ)) * h ^ (M + 1) := mul_one _
  calc h * |∫ s in (0 : ℝ)..τ m,
          (g (tn + h * s) - Lagrange.nodalReconstruct τ (fun j ↦ g (tn + h * τ j)) s)|
      ≤ h * ((B / ((M + 1).factorial : ℝ)) * h ^ (M + 1)) :=
        mul_le_mul_of_nonneg_left hint_le hh_pos.le
    _ = (B / ((M + 1).factorial : ℝ)) * h ^ (M + 2) := by
        rw [show M + 2 = (M + 1) + 1 by omega, pow_succ]
        ring

private lemma spidec_stage_consistency_uniform_pos {N M Nk : ℕ} [NeZero N]
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hT : 0 < T) (hy_ode : IsODESolutionOn f y T)
    (hy_pos : ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N)
    (hτ : IsSPIDeCNodes τ)
    (hΩ_cpt : IsCompact Ω) (hΩ_sub : Ω ⊆ strictPosOrthant N)
    (hBox_sub : trajCoordBox y T ⊆ interior Ω)
    (hf_smooth : ContDiffOn ℝ (max (M + 1) (Nk + 1) : ℕ) f Ω) :
    ∃ h₀ > 0, ∀ k : ℕ, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
      ∀ h ∈ Set.Ioc 0 h₀, ∀ tn : ℝ, 0 ≤ tn → tn + h ≤ T → ∀ m : Fin (M + 1),
        ‖localStageError f τ h y tn k m‖ ≤ C₁ * h ^ (M + 2) + C₂ * h ^ (k + 2) := by
  have hy_cont : ContinuousOn y (Set.Icc 0 T) := (isODESolutionOn_iff.mp hy_ode).1
  have hy_mem : ∀ t ∈ Set.Icc 0 T, y t ∈ Ω :=
    mem_Ω_of_trajCoordBox_subset_interior hy_cont hy_pos hBox_sub
  have hf_cont : ContinuousOn f Ω := hf_smooth.continuousOn
  have hM1_le : ((M + 1 : ℕ) : WithTop ℕ∞) ≤ ((max (M + 1) (Nk + 1) : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast le_max_left (M + 1) (Nk + 1)
  have hf_M1 : ContDiffOn ℝ (M + 1) f Ω := by
    have h := hf_smooth.of_le hM1_le
    simpa [Nat.cast_add] using h
  have hf_1 : ContDiffOn ℝ 1 f Ω :=
    hf_M1.of_le (by exact_mod_cast Nat.le_add_left 1 M)
  obtain ⟨δ, hδ_pos, Φ, hΦ_nonneg, h₁, hh₁_pos, _, hK_sub, hΦ_bound, hstage_mem⟩ :=
    exists_stage_containment_coordBox hT.le hy_cont hy_pos hτ hΩ_cpt hΩ_sub hBox_sub hf_cont
  obtain ⟨L, hL_bound⟩ := exists_growthRate_lipschitzOn_coordBox hK_sub hΩ_sub hf_1
  obtain ⟨D, hD_nonneg, hD_bound⟩ :=
    exists_growthRate_comp_lipschitz_bound hT hy_ode hy_mem hΩ_sub hf_1
  obtain ⟨B, hB_nonneg, hB_bound⟩ :=
    exists_iteratedDerivWithin_growthRate_bound hT hy_ode hy_mem hΩ_sub hf_M1
  have hg_cd : ∀ i : Fin N, ContDiffOn ℝ (M + 1) (fun u ↦ growthRate f (y u) i) (Set.Icc 0 T) :=
    fun i ↦ by
      have h := contDiffOn_growthRate_comp hT hy_ode hy_mem hΩ_sub
        (by simpa [Nat.cast_add] using hf_M1 : ContDiffOn ℝ (M + 1 : ℕ) f Ω) i
      simpa [Nat.cast_add] using h
  have hβ_nonneg : 0 ≤ trajMax y T :=
    (trajMin_pos hT.le hy_cont hy_pos).le.trans (trajMin_le_trajMax hT.le hy_cont)
  let h₀ : ℝ := min h₁ 1
  have hh₀_pos : 0 < h₀ := lt_min hh₁_pos zero_lt_one
  let E_bound : ℝ := Real.exp (h₁ * quadRowNorm τ * Φ)
  have hE_pos : 0 < E_bound := Real.exp_pos _
  have hCQ : 1 ≤ quadRowNorm τ := one_le_quadRowNorm hτ
  have hvolterra : ∀ {h tn : ℝ}, 0 < h → 0 ≤ tn → tn + h ≤ T →
      ∀ (m : Fin (M + 1)) (i : Fin N),
      y (tn + h * τ m) i =
        y tn i * Real.exp (∫ s in tn..(tn + h * τ m), growthRate f (y s) i) := by
    intro h tn hh_pos htn0 htnh m i
    have hτm := hτ.mem_Icc m
    have htn_mem : tn ∈ Set.Icc 0 T := ⟨htn0, by linarith⟩
    have htm_mem : tn + h * τ m ∈ Set.Icc 0 T := ⟨by nlinarith [hτm.1], by nlinarith [hτm.2]⟩
    have hle : tn ≤ tn + h * τ m := by nlinarith [hτm.1]
    exact odeSolution_eq_volterra_exp hy_ode (hf_cont.comp hy_cont hy_mem) hy_pos
      htn_mem htm_mem hle i
  have hint_abs_le : ∀ {h tn : ℝ}, 0 < h → h ≤ h₁ → 0 ≤ tn → tn + h ≤ T →
      ∀ (m : Fin (M + 1)) (i : Fin N),
      |∫ s in tn..(tn + h * τ m), growthRate f (y s) i| ≤ h₁ * quadRowNorm τ * Φ := by
    intro h tn hh_pos hh_le htn0 htnh m i
    have hτm := hτ.mem_Icc m
    have hle : tn ≤ tn + h * τ m := by nlinarith [hτm.1]
    have hbound_s : ∀ s ∈ Set.uIoc tn (tn + h * τ m), ‖growthRate f (y s) i‖ ≤ Φ := fun s hs ↦ by
      rw [Set.uIoc_of_le hle] at hs
      rw [Real.norm_eq_abs]
      have hs_mem : s ∈ Set.Icc 0 T := ⟨by linarith [hs.1], by nlinarith [hs.2, hτm.2]⟩
      exact hΦ_bound (y s) (hy_mem s hs_mem) i
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound_s
    rw [Real.norm_eq_abs, add_sub_cancel_left,
      abs_of_nonneg (mul_nonneg hh_pos.le hτm.1)] at hnorm
    calc |∫ s in tn..(tn + h * τ m), growthRate f (y s) i|
        ≤ Φ * (h * τ m) := hnorm
      _ ≤ Φ * (h₁ * quadRowNorm τ) := by
          refine mul_le_mul_of_nonneg_left ?_ hΦ_nonneg
          calc h * τ m ≤ h₁ * 1 := mul_le_mul hh_le hτm.2 hτm.1 hh₁_pos.le
            _ ≤ h₁ * quadRowNorm τ := mul_le_mul_of_nonneg_left hCQ hh₁_pos.le
      _ = h₁ * quadRowNorm τ * Φ := by ring
  refine ⟨h₀, hh₀_pos, fun k ↦ ?_⟩
  induction k with
  | zero =>
    refine ⟨0, le_rfl, Real.sqrt N * (trajMax y T * E_bound * D), by positivity,
      fun h hh tn htn0 htnh m ↦ ?_⟩
    have hh_pos : 0 < h := hh.1
    have hh_le1 : h ≤ h₁ := hh.2.trans (min_le_left _ _)
    have htn_mem : tn ∈ Set.Icc 0 T := ⟨htn0, by linarith⟩
    have hτm := hτ.mem_Icc m
    have hcomp : ∀ i : Fin N,
        |localStageError f τ h y tn 0 m i| ≤ trajMax y T * E_bound * D * h ^ 2 := by
      intro i
      rw [localStageError_apply, spidecStage_zero, spidecPredictor_apply,
        hvolterra hh_pos htn0 htnh m i, ← mul_sub]
      have ha_le : |∫ s in tn..(tn + h * τ m), growthRate f (y s) i| ≤ h₁ * quadRowNorm τ * Φ :=
        hint_abs_le hh_pos hh_le1 htn0 htnh m i
      have hb_le : |h * τ m * growthRate f (y tn) i| ≤ h₁ * quadRowNorm τ * Φ := by
        rw [abs_mul, abs_mul, abs_of_pos hh_pos, abs_of_nonneg hτm.1]
        exact mul_le_mul (mul_le_mul hh_le1 (hτm.2.trans hCQ) hτm.1 hh₁_pos.le)
          (hΦ_bound _ (hy_mem tn htn_mem) i) (abs_nonneg _) (by positivity)
      have hexp := abs_exp_sub_exp_le ha_le hb_le
      have h_rect : |(∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
          h * τ m * growthRate f (y tn) i| ≤ D * h ^ 2 := by
        have hconst : h * τ m * growthRate f (y tn) i =
            ∫ _s in tn..(tn + h * τ m), growthRate f (y tn) i := by
          rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
        have hint1 : IntervalIntegrable (fun s ↦ growthRate f (y s) i)
            MeasureTheory.volume tn (tn + h * τ m) := by
          have hle : tn ≤ tn + h * τ m := by nlinarith [hτm.1]
          have hsub : Set.Icc tn (tn + h * τ m) ⊆ Set.Icc 0 T :=
            Set.Icc_subset_Icc htn0 (by nlinarith [hτm.2])
          exact ((hg_cd i).continuousOn.mono hsub).intervalIntegrable_of_Icc hle
        have hint2 : IntervalIntegrable (fun _s : ℝ ↦ growthRate f (y tn) i)
            MeasureTheory.volume tn (tn + h * τ m) := intervalIntegrable_const
        rw [hconst, ← intervalIntegral.integral_sub hint1 hint2]
        have hle : tn ≤ tn + h * τ m := by nlinarith [hτm.1]
        have hbd : ∀ s ∈ Set.uIoc tn (tn + h * τ m),
            ‖growthRate f (y s) i - growthRate f (y tn) i‖ ≤ D * h := fun s hs ↦ by
          rw [Set.uIoc_of_le hle] at hs
          rw [Real.norm_eq_abs]
          have hs_mem : s ∈ Set.Icc 0 T := ⟨by linarith [hs.1], by nlinarith [hs.2, hτm.2]⟩
          have hdiff_le : |s - tn| ≤ h := by
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
            nlinarith [hs.2, hτm.2]
          calc |growthRate f (y s) i - growthRate f (y tn) i|
              ≤ D * |s - tn| := hD_bound i s hs_mem tn htn_mem
            _ ≤ D * h := mul_le_mul_of_nonneg_left hdiff_le hD_nonneg
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        rw [Real.norm_eq_abs, add_sub_cancel_left] at hnorm
        rw [abs_of_nonneg (mul_nonneg hh_pos.le hτm.1)] at hnorm
        calc |∫ s in tn..(tn + h * τ m), (growthRate f (y s) i - growthRate f (y tn) i)|
            ≤ D * h * (h * τ m) := hnorm
          _ ≤ D * h * (h * 1) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hτm.2 hh_pos.le) (mul_nonneg hD_nonneg hh_pos.le)
          _ = D * h ^ 2 := by ring
      have hy_nonneg : 0 ≤ y tn i := (mem_strictPosOrthant_iff.mp (hy_pos tn htn_mem) i).le
      have hy_le_β : |y tn i| ≤ trajMax y T := by
        rw [abs_of_nonneg hy_nonneg]
        exact ((mem_trajCoordBox_iff.mp (mem_trajCoordBox_of_mem_Icc hy_cont hy_pos htn_mem)) i).2
      have h_mul_le : |y tn i| * |Real.exp (∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
            Real.exp (h * τ m * growthRate f (y tn) i)| ≤ trajMax y T * E_bound * D * h ^ 2 := by
        calc |y tn i| * |Real.exp (∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
                Real.exp (h * τ m * growthRate f (y tn) i)|
            ≤ trajMax y T * (E_bound * |(∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
                h * τ m * growthRate f (y tn) i|) :=
              mul_le_mul hy_le_β hexp (abs_nonneg _) hβ_nonneg
          _ ≤ trajMax y T * (E_bound * (D * h ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_rect hE_pos.le) hβ_nonneg
          _ = trajMax y T * E_bound * D * h ^ 2 := by ring
      exact (abs_mul _ _).trans_le h_mul_le
    simpa [zero_add] using
      (norm_le_sqrt_card_mul_of_forall_abs_le (by positivity) hcomp).trans_eq (by ring)
  | succ k ih =>
    rcases ih with ⟨C₁, hC₁_nonneg, C₂, hC₂_nonneg, ih_bound⟩
    let C₁' : ℝ := Real.sqrt N * (trajMax y T * E_bound *
      (B / ((M + 1).factorial : ℝ) + quadRowNorm τ * (L : ℝ) * C₁))
    let C₂' : ℝ := Real.sqrt N * (trajMax y T * E_bound * (quadRowNorm τ * (L : ℝ) * C₂))
    refine ⟨C₁', by positivity, C₂', by positivity, fun h hh tn htn0 htnh m ↦ ?_⟩
    have hh_pos : 0 < h := hh.1
    have hh_le1 : h ≤ h₁ := hh.2.trans (min_le_left _ _)
    have hh_le_one : h ≤ 1 := hh.2.trans (min_le_right _ _)
    have htn_mem : tn ∈ Set.Icc 0 T := ⟨htn0, by linarith⟩
    have hcomp : ∀ i : Fin N, |localStageError f τ h y tn (k + 1) m i| ≤
        trajMax y T * E_bound * (B / ((M + 1).factorial : ℝ) + quadRowNorm τ * (L : ℝ) * C₁) *
          h ^ (M + 2) +
        trajMax y T * E_bound * (quadRowNorm τ * (L : ℝ) * C₂) * h ^ (k + 1 + 2) := by
      intro i
      rw [localStageError_apply, spidecStage_succ, spidecSweepStep_apply,
        hvolterra hh_pos htn0 htnh m i, ← mul_sub]
      have ha_le : |∫ s in tn..(tn + h * τ m), growthRate f (y s) i| ≤ h₁ * quadRowNorm τ * Φ :=
        hint_abs_le hh_pos hh_le1 htn0 htnh m i
      have hb_le : |h * ∑ j : Fin (M + 1), quadMatrix τ m j *
          growthRate f (spidecStage f τ h k (y tn) j) i| ≤ h₁ * quadRowNorm τ * Φ := by
        rw [abs_mul, abs_of_pos hh_pos]
        have hsum_le : |∑ j : Fin (M + 1), quadMatrix τ m j *
            growthRate f (spidecStage f τ h k (y tn) j) i| ≤ quadRowNorm τ * Φ := by
          calc |∑ j : Fin (M + 1), quadMatrix τ m j *
                  growthRate f (spidecStage f τ h k (y tn) j) i|
              ≤ ∑ j : Fin (M + 1), |quadMatrix τ m j *
                  growthRate f (spidecStage f τ h k (y tn) j) i| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin (M + 1), |quadMatrix τ m j| *
                  |growthRate f (spidecStage f τ h k (y tn) j) i| := by simp_rw [abs_mul]
            _ ≤ ∑ j : Fin (M + 1), |quadMatrix τ m j| * Φ := by
                refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                exact hΦ_bound _ (interior_subset (hK_sub (hstage_mem h ⟨hh_pos, hh_le1⟩
                  tn htn_mem k j))) i
            _ = (∑ j : Fin (M + 1), |quadMatrix τ m j|) * Φ := (Finset.sum_mul _ _ _).symm
            _ ≤ quadRowNorm τ * Φ :=
                mul_le_mul_of_nonneg_right (sum_abs_quadMatrix_le_quadRowNorm τ m) hΦ_nonneg
        calc h * |∑ j : Fin (M + 1), quadMatrix τ m j *
                growthRate f (spidecStage f τ h k (y tn) j) i|
            ≤ h₁ * (quadRowNorm τ * Φ) := mul_le_mul hh_le1 hsum_le (abs_nonneg _) hh₁_pos.le
          _ = h₁ * quadRowNorm τ * Φ := by ring
      have hexp := abs_exp_sub_exp_le ha_le hb_le
      have h_quad_err : |(∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
          h * ∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (y (tn + h * τ j)) i| ≤
          (B / ((M + 1).factorial : ℝ)) * h ^ (M + 2) :=
        integral_growthRate_sub_nodalReconstruct_le hT hτ (hg_cd i) (hB_bound i) hh_pos
          htn0 htnh m
      have h_lip_err : |h * ∑ j : Fin (M + 1), quadMatrix τ m j *
          (growthRate f (y (tn + h * τ j)) i -
            growthRate f (spidecStage f τ h k (y tn) j) i)| ≤
          (quadRowNorm τ * (L : ℝ) * C₁) * h ^ (M + 2) +
            (quadRowNorm τ * (L : ℝ) * C₂) * h ^ (k + 1 + 2) := by
        rw [abs_mul, abs_of_pos hh_pos]
        have hstage_err : ∀ j : Fin (M + 1),
            |growthRate f (y (tn + h * τ j)) i -
              growthRate f (spidecStage f τ h k (y tn) j) i| ≤
              (L : ℝ) * (C₁ * h ^ (M + 2) + C₂ * h ^ (k + 2)) := fun j ↦ by
          have hτj := hτ.mem_Icc j
          have htj_mem : tn + h * τ j ∈ Set.Icc 0 T :=
            ⟨by nlinarith [hτj.1], by nlinarith [hτj.2]⟩
          have hyj_box : y (tn + h * τ j) ∈ coordBox (trajMin y T - δ) (trajMax y T + δ) := by
            have h1 := mem_trajCoordBox_of_mem_Icc hy_cont hy_pos htj_mem
            intro r
            rcases (mem_trajCoordBox_iff.mp h1) r with ⟨hr1, hr2⟩
            exact ⟨by linarith, by linarith⟩
          have hstj_box : spidecStage f τ h k (y tn) j ∈
              coordBox (trajMin y T - δ) (trajMax y T + δ) :=
            hstage_mem h ⟨hh_pos, hh_le1⟩ tn htn_mem k j
          have hLip := (hL_bound i).dist_le_mul _ hyj_box _ hstj_box
          rw [Real.dist_eq, dist_eq_norm] at hLip
          have hnorm_j := ih_bound h hh tn htn0 htnh j
          rw [localStageError_def] at hnorm_j
          exact hLip.trans (mul_le_mul_of_nonneg_left hnorm_j (NNReal.coe_nonneg L))
        have hsum_abs : |∑ j : Fin (M + 1), quadMatrix τ m j *
            (growthRate f (y (tn + h * τ j)) i -
              growthRate f (spidecStage f τ h k (y tn) j) i)| ≤
            quadRowNorm τ * ((L : ℝ) * (C₁ * h ^ (M + 2) + C₂ * h ^ (k + 2))) := by
          calc |∑ j : Fin (M + 1), quadMatrix τ m j *
                  (growthRate f (y (tn + h * τ j)) i -
                    growthRate f (spidecStage f τ h k (y tn) j) i)|
              ≤ ∑ j : Fin (M + 1), |quadMatrix τ m j *
                  (growthRate f (y (tn + h * τ j)) i -
                    growthRate f (spidecStage f τ h k (y tn) j) i)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin (M + 1), |quadMatrix τ m j| *
                  |growthRate f (y (tn + h * τ j)) i -
                    growthRate f (spidecStage f τ h k (y tn) j) i| := by simp_rw [abs_mul]
            _ ≤ ∑ j : Fin (M + 1), |quadMatrix τ m j| *
                  ((L : ℝ) * (C₁ * h ^ (M + 2) + C₂ * h ^ (k + 2))) :=
                Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_left (hstage_err j) (abs_nonneg _)
            _ = (∑ j : Fin (M + 1), |quadMatrix τ m j|) *
                  ((L : ℝ) * (C₁ * h ^ (M + 2) + C₂ * h ^ (k + 2))) := (Finset.sum_mul _ _ _).symm
            _ ≤ quadRowNorm τ * ((L : ℝ) * (C₁ * h ^ (M + 2) + C₂ * h ^ (k + 2))) :=
                mul_le_mul_of_nonneg_right (sum_abs_quadMatrix_le_quadRowNorm τ m) (by positivity)
        have hh_pow1 : h * h ^ (M + 2) ≤ h ^ (M + 2) := by
          calc h * h ^ (M + 2) ≤ 1 * h ^ (M + 2) :=
              mul_le_mul_of_nonneg_right hh_le_one (pow_nonneg hh_pos.le _)
            _ = h ^ (M + 2) := one_mul _
        have hh_pow2 : h * h ^ (k + 2) = h ^ (k + 1 + 2) := by
          rw [show k + 1 + 2 = (k + 2) + 1 by omega]
          exact (pow_succ' h (k + 2)).symm
        calc h * |∑ j : Fin (M + 1), quadMatrix τ m j *
                (growthRate f (y (tn + h * τ j)) i -
                  growthRate f (spidecStage f τ h k (y tn) j) i)|
            ≤ h * (quadRowNorm τ * ((L : ℝ) * (C₁ * h ^ (M + 2) + C₂ * h ^ (k + 2)))) :=
              mul_le_mul_of_nonneg_left hsum_abs hh_pos.le
          _ = quadRowNorm τ * (L : ℝ) * C₁ * (h * h ^ (M + 2)) +
                quadRowNorm τ * (L : ℝ) * C₂ * (h * h ^ (k + 2)) := by ring
          _ ≤ quadRowNorm τ * (L : ℝ) * C₁ * h ^ (M + 2) +
                quadRowNorm τ * (L : ℝ) * C₂ * h ^ (k + 1 + 2) := by
              rw [hh_pow2]
              exact add_le_add (mul_le_mul_of_nonneg_left hh_pow1 (by positivity)) le_rfl
      have hsplit : (∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
          h * ∑ j : Fin (M + 1), quadMatrix τ m j *
            growthRate f (spidecStage f τ h k (y tn) j) i =
          ((∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
            h * ∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (y (tn + h * τ j)) i) +
          h * ∑ j : Fin (M + 1), quadMatrix τ m j *
            (growthRate f (y (tn + h * τ j)) i -
              growthRate f (spidecStage f τ h k (y tn) j) i) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      have h_tot : |(∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
          h * ∑ j : Fin (M + 1), quadMatrix τ m j *
            growthRate f (spidecStage f τ h k (y tn) j) i| ≤
          (B / ((M + 1).factorial : ℝ) + quadRowNorm τ * (L : ℝ) * C₁) * h ^ (M + 2) +
            (quadRowNorm τ * (L : ℝ) * C₂) * h ^ (k + 1 + 2) := by
        rw [hsplit]
        calc |(∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
                h * ∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (y (tn + h * τ j)) i +
                h * ∑ j : Fin (M + 1), quadMatrix τ m j *
                  (growthRate f (y (tn + h * τ j)) i -
                    growthRate f (spidecStage f τ h k (y tn) j) i)|
            ≤ |(∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
                h * ∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (y (tn + h * τ j)) i| +
              |h * ∑ j : Fin (M + 1), quadMatrix τ m j *
                (growthRate f (y (tn + h * τ j)) i -
                  growthRate f (spidecStage f τ h k (y tn) j) i)| := abs_add_le _ _
          _ ≤ (B / ((M + 1).factorial : ℝ)) * h ^ (M + 2) +
                ((quadRowNorm τ * (L : ℝ) * C₁) * h ^ (M + 2) +
                  (quadRowNorm τ * (L : ℝ) * C₂) * h ^ (k + 1 + 2)) :=
              add_le_add h_quad_err h_lip_err
          _ = (B / ((M + 1).factorial : ℝ) + quadRowNorm τ * (L : ℝ) * C₁) * h ^ (M + 2) +
                (quadRowNorm τ * (L : ℝ) * C₂) * h ^ (k + 1 + 2) := by ring
      have hy_nonneg : 0 ≤ y tn i := (mem_strictPosOrthant_iff.mp (hy_pos tn htn_mem) i).le
      have hy_le_β : |y tn i| ≤ trajMax y T := by
        rw [abs_of_nonneg hy_nonneg]
        exact ((mem_trajCoordBox_iff.mp (mem_trajCoordBox_of_mem_Icc hy_cont hy_pos htn_mem)) i).2
      have h_mul_le : |y tn i| * |Real.exp (∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
            Real.exp (h * ∑ j : Fin (M + 1), quadMatrix τ m j *
              growthRate f (spidecStage f τ h k (y tn) j) i)| ≤
          trajMax y T * E_bound *
            (B / ((M + 1).factorial : ℝ) + quadRowNorm τ * (L : ℝ) * C₁) * h ^ (M + 2) +
          trajMax y T * E_bound * (quadRowNorm τ * (L : ℝ) * C₂) * h ^ (k + 1 + 2) := by
        calc |y tn i| * |Real.exp (∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
                Real.exp (h * ∑ j : Fin (M + 1), quadMatrix τ m j *
                  growthRate f (spidecStage f τ h k (y tn) j) i)|
            ≤ trajMax y T * (E_bound * |(∫ s in tn..(tn + h * τ m), growthRate f (y s) i) -
                h * ∑ j : Fin (M + 1), quadMatrix τ m j *
                  growthRate f (spidecStage f τ h k (y tn) j) i|) :=
              mul_le_mul hy_le_β hexp (abs_nonneg _) hβ_nonneg
          _ ≤ trajMax y T * (E_bound *
                ((B / ((M + 1).factorial : ℝ) + quadRowNorm τ * (L : ℝ) * C₁) * h ^ (M + 2) +
                  (quadRowNorm τ * (L : ℝ) * C₂) * h ^ (k + 1 + 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_tot hE_pos.le) hβ_nonneg
          _ = trajMax y T * E_bound *
                (B / ((M + 1).factorial : ℝ) + quadRowNorm τ * (L : ℝ) * C₁) * h ^ (M + 2) +
              trajMax y T * E_bound * (quadRowNorm τ * (L : ℝ) * C₂) * h ^ (k + 1 + 2) := by ring
      exact (abs_mul _ _).trans_le h_mul_le
    exact (norm_le_sqrt_card_mul_of_forall_abs_le (by positivity) hcomp).trans_eq (by
      simp only [C₁', C₂']
      ring)

/-- Uniform-step inductive local stage error estimate: there
exists a uniform step threshold `h₀ > 0` across all `k ≤ Nk` such that
`‖localStageError f τ h y tn k m‖ ≤ C₁ * h ^ (M + 2) + C₂ * h ^ (k + 2)` uniformly in
`h ∈ (0, h₀]`, `0 ≤ tn`, `tn + h ≤ T`, and `m : Fin (M + 1)`. -/
theorem spidec_stage_consistency_uniform {N M Nk : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hT : 0 < T) (hy_ode : IsODESolutionOn f y T)
    (hy_pos : ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N)
    (hτ : IsSPIDeCNodes τ)
    (hΩ_cpt : IsCompact Ω) (hΩ_sub : Ω ⊆ strictPosOrthant N)
    (hBox_sub : trajCoordBox y T ⊆ interior Ω)
    (hf_smooth : ContDiffOn ℝ (max (M + 1) (Nk + 1) : ℕ) f Ω) :
    ∃ h₀ > 0, ∀ k ≤ Nk, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
      ∀ h ∈ Set.Ioc 0 h₀, ∀ tn : ℝ, 0 ≤ tn → tn + h ≤ T → ∀ m : Fin (M + 1),
        ‖localStageError f τ h y tn k m‖ ≤ C₁ * h ^ (M + 2) + C₂ * h ^ (k + 2) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨1, zero_lt_one, fun k _ ↦ ⟨0, le_rfl, 0, le_rfl, fun h _ tn _ _ m ↦ ?_⟩⟩
    have h0 : localStageError f τ h y tn k m = 0 := Subsingleton.elim _ _
    simp [h0]
  · let _ : NeZero N := ⟨hN.ne'⟩
    obtain ⟨h₀, hh₀, hbound⟩ := spidec_stage_consistency_uniform_pos
      hT hy_ode hy_pos hτ hΩ_cpt hΩ_sub hBox_sub hf_smooth
    exact ⟨h₀, hh₀, fun k _ ↦ hbound k⟩

/-- Inductive local stage error estimate: for each correction
sweep `k ≤ Nk`, `‖localStageError f τ h y tn k m‖ ≤ C₁ * h ^ (M + 2) + C₂ * h ^ (k + 2)`
uniformly in `0 ≤ tn`, `tn + h ≤ T`, and `m : Fin (M + 1)` for sufficiently small `h > 0`. -/
theorem spidec_stage_consistency {N M Nk : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hT : 0 < T) (hy_ode : IsODESolutionOn f y T)
    (hy_pos : ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N)
    (hτ : IsSPIDeCNodes τ)
    (hΩ_cpt : IsCompact Ω) (hΩ_sub : Ω ⊆ strictPosOrthant N)
    (hBox_sub : trajCoordBox y T ⊆ interior Ω)
    (hf_smooth : ContDiffOn ℝ (max (M + 1) (Nk + 1) : ℕ) f Ω) :
    ∀ k ≤ Nk, ∃ h₀ > 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
      ∀ h ∈ Set.Ioc 0 h₀, ∀ tn : ℝ, 0 ≤ tn → tn + h ≤ T → ∀ m : Fin (M + 1),
        ‖localStageError f τ h y tn k m‖ ≤ C₁ * h ^ (M + 2) + C₂ * h ^ (k + 2) := by
  obtain ⟨h₀, hh₀, hbound⟩ :=
    spidec_stage_consistency_uniform hT hy_ode hy_pos hτ hΩ_cpt hΩ_sub hBox_sub hf_smooth
  intro k hk
  exact ⟨h₀, hh₀, hbound k hk⟩

/-- **SPIDeC Consistency**: the SPIDeC scheme with `M + 1` stages and
`Nk` correction sweeps is consistent with `y' = f(y)` of order `min (M + 1) (Nk + 1)`:
`‖localTruncationError f τ h Nk y tn‖ ≤ C * h ^ (min (M + 1) (Nk + 1) + 1)` uniformly in
`0 ≤ tn` and `tn + h ≤ T` for all sufficiently small `h > 0`. -/
theorem spidec_consistency {N M Nk : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hT : 0 < T) (hy_ode : IsODESolutionOn f y T)
    (hy_pos : ∀ t ∈ Set.Icc 0 T, y t ∈ strictPosOrthant N)
    (hτ : IsSPIDeCNodes τ)
    (hΩ_cpt : IsCompact Ω) (hΩ_sub : Ω ⊆ strictPosOrthant N)
    (hBox_sub : trajCoordBox y T ⊆ interior Ω)
    (hf_smooth : ContDiffOn ℝ (max (M + 1) (Nk + 1) : ℕ) f Ω) :
    ∃ h₀ > 0, ∃ C ≥ 0,
      ∀ h ∈ Set.Ioc 0 h₀, ∀ tn : ℝ, 0 ≤ tn → tn + h ≤ T →
        ‖localTruncationError f τ h Nk y tn‖ ≤ C * h ^ (min (M + 1) (Nk + 1) + 1) := by
  obtain ⟨h₀, hh₀, C₁, hC₁, C₂, hC₂, hbound⟩ :=
    spidec_stage_consistency hT hy_ode hy_pos hτ hΩ_cpt hΩ_sub hBox_sub hf_smooth Nk le_rfl
  refine ⟨min h₀ 1, lt_min hh₀ zero_lt_one, C₁ + C₂, add_nonneg hC₁ hC₂,
    fun h hh tn htn0 htnh ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh_h₀ : h ∈ Set.Ioc 0 h₀ := ⟨hh_pos, hh.2.trans (min_le_left _ _)⟩
  have hh_le_one : h ≤ 1 := hh.2.trans (min_le_right _ _)
  rw [localTruncationError_eq_localStageError_last f (isSPIDeCNodes_iff.mp hτ).2.2 h Nk y tn]
  have hst := hbound h hh_h₀ tn htn0 htnh (Fin.last M)
  have hp1 : min (M + 1) (Nk + 1) + 1 ≤ M + 2 := by omega
  have hp2 : min (M + 1) (Nk + 1) + 1 ≤ Nk + 2 := by omega
  calc ‖localStageError f τ h y tn Nk (Fin.last M)‖
      ≤ C₁ * h ^ (M + 2) + C₂ * h ^ (Nk + 2) := hst
    _ ≤ C₁ * h ^ (min (M + 1) (Nk + 1) + 1) + C₂ * h ^ (min (M + 1) (Nk + 1) + 1) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh_pos.le hh_le_one hp1) hC₁)
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh_pos.le hh_le_one hp2) hC₂)
    _ = (C₁ + C₂) * h ^ (min (M + 1) (Nk + 1) + 1) := by ring

/-- **SPIDeC Consistency under Positive Invariance**: specialization of `spidec_consistency` using
`IsPositiveInvariant f T` and `y 0 ∈ strictPosOrthant N` (`Assumption \ref{ass:Positivity}`). -/
theorem spidec_consistency_of_isPositiveInvariant {N M Nk : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {τ : Fin (M + 1) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hT : 0 < T) (hInv : IsPositiveInvariant f T)
    (hy_ode : IsODESolutionOn f y T) (hy₀ : y 0 ∈ strictPosOrthant N)
    (hτ : IsSPIDeCNodes τ)
    (hΩ_cpt : IsCompact Ω) (hΩ_sub : Ω ⊆ strictPosOrthant N)
    (hBox_sub : trajCoordBox y T ⊆ interior Ω)
    (hf_smooth : ContDiffOn ℝ (max (M + 1) (Nk + 1) : ℕ) f Ω) :
    ∃ h₀ > 0, ∃ C ≥ 0,
      ∀ h ∈ Set.Ioc 0 h₀, ∀ tn : ℝ, 0 ≤ tn → tn + h ≤ T →
        ‖localTruncationError f τ h Nk y tn‖ ≤ C * h ^ (min (M + 1) (Nk + 1) + 1) :=
  spidec_consistency hT hy_ode ((isPositiveInvariant_def f T).mp hInv (y 0) hy₀ y rfl hy_ode)
    hτ hΩ_cpt hΩ_sub hBox_sub hf_smooth

end Papers.arxiv_2606_29523
