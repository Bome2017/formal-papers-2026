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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Order.LeftRightLim
public import Papers.arxiv_2602_11336.MicroscopicModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Learning-Based Density Estimation and ODE-Constrained Optimization

Formalization of Section 4 of `article.tex`
(N. Baloul, A. Hayat, T. Liard, P. Lissy, "Traffic Flow Reconstruction from Limited Collected Data",
`arXiv:2602.11336v1`).

## Main declarations

* Section 4.1 (Matrix ODE formulation): `leaderTrajectory`, `interactionMatrix`,
  `rawInteractionMatrix`, `forcingVector`, `invVelocity`,
  `interactionMatrix_mulVec_add_forcingVector`, `rawInteractionMatrix_ode_not_equiv`,
  `isProbeFtLSolutionOn_iff_matrixODE`, and `isProbeFtLSolutionOn_snoc_iff_matrixODE`.
* Section 4.1 (ODE-constrained optimization): `finalPosObjective`,
  `isCompact_feasibleAlphaSet`, `lipschitzOnWith_probeTraj_alpha`,
  `continuousOn_probeTraj_alpha`, `continuousOn_finalPosObjective`, and
  `exists_minimizer_finalPosObjective`.
* Sections 4.2–4.4 (ResNet rollout, training loss, and test ODE): `resnetStep`, `resnetRollout`,
  `resnetRollout_leader_eq`, `trainLoss`, `rightLimitDensity`, `testRightLimitDensity`,
  `testRightLimitDensity_eq_discreteDensity`, `IsTestODESolutionOn`,
  `isTestODESolutionOn_probeTraj`, and `testLoss`.

## Source correspondence

* `\eqref{13}` (`article.tex`, Section 4.1): `leaderTrajectory`.
* `\eqref{15}` (`article.tex`, Section 4.1): `rawInteractionMatrix` (literal compiled index
  range) and `interactionMatrix` (repaired superdiagonal).
* `\eqref{16}` (`article.tex`, Section 4.1): `forcingVector`.
* `\eqref{8}` (`article.tex`, Section 4.1): `invVelocity`.
* `\eqref{17}` (`article.tex`, Section 4.1): `interactionMatrix_mulVec_add_forcingVector`,
  `isProbeFtLSolutionOn_iff_matrixODE`, `isProbeFtLSolutionOn_snoc_iff_matrixODE`.
* `\eqref{optim}` (`article.tex`, Section 4.1): `finalPosObjective`,
  `isCompact_feasibleAlphaSet`, `continuousOn_probeTraj_alpha`,
  `continuousOn_finalPosObjective`, `exists_minimizer_finalPosObjective`.
* `fig:learning-procedure` (`article.tex`, Section 4.2): `resnetStep`, `resnetRollout`,
  `resnetRollout_leader_eq`.
* `\mathcal{L}^{\mathrm{train}}` (`article.tex`, Section 4.3): `trainLoss`.
* `\eqref{ode_test}` and `\mathcal{L}^{\mathrm{test}}` (`article.tex`, Section 4.3):
  `rightLimitDensity`, `testRightLimitDensity`, `IsTestODESolutionOn`, `testLoss`.

## Formalization Notes

* In `arXiv:2602.11336v1` (`article.tex`, Section 4.1, `\eqref{15}`), the superdiagonal entries
  of `W_{\alpha^N}` are defined for `i = 1, ..., n - 2`, omitting row `i = 0`. For `n ≥ 2`, the
  missing `(0, 1)` entry breaks equivalence between literal `\eqref{17}` and `\eqref{3b}`, as
  witnessed by `rawInteractionMatrix_ode_not_equiv` (and
  `rawInteractionMatrix_probeTraj_not_equiv_Ioc`). Restoring the superdiagonal entry `(0, 1)`
  (`i = 0, ..., n - 2`) yields the exact equivalence `isProbeFtLSolutionOn_iff_matrixODE`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_11336

open Filter MeasureTheory Metric Set Topology
open scoped Matrix NNReal

/-! ### Section 4.1: Matrix ODE Formulation -/

section MatrixODE

/-- Exact trajectory `x_n(t) = vMax * t + xBarN` of the free-flowing leader vehicle. -/
@[expose]
def leaderTrajectory (vMax xBarN t : ℝ) : ℝ :=
  vMax * t + xBarN

/-- Definitional formula for `leaderTrajectory`. -/
theorem leaderTrajectory_def (vMax xBarN t : ℝ) :
    leaderTrajectory vMax xBarN t = vMax * t + xBarN := rfl

@[simp, grind =]
theorem leaderTrajectory_zero (vMax xBarN : ℝ) :
    leaderTrajectory vMax xBarN 0 = xBarN := by
  simp [leaderTrajectory_def]

/-- Time derivative of `leaderTrajectory`. -/
theorem hasDerivAt_leaderTrajectory (vMax xBarN t : ℝ) :
    HasDerivAt (leaderTrajectory vMax xBarN) vMax t := by
  have h : HasDerivAt (fun τ ↦ vMax * τ + xBarN) vMax t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul vMax).add_const xBarN
  exact h

/-- Repaired probe-vehicle interaction matrix `W_α`: entry `(i, i)` is `-N / (α i * L)` and
superdiagonal entry `(i, i + 1)` is `N / (α i * L)` for every `i` with `i + 1 < n`. -/
@[expose]
def interactionMatrix {n : ℕ} (L : ℝ) (N : ℕ) (α : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -(N : ℝ) / (α i * L)
    else if j.val = i.val + 1 then (N : ℝ) / (α i * L)
    else 0

/-- Definitional formula for `interactionMatrix`. -/
theorem interactionMatrix_def {n : ℕ} (L : ℝ) (N : ℕ) (α : Fin n → ℝ) :
    interactionMatrix L N α =
      Matrix.of fun i j ↦
        if i = j then -(N : ℝ) / (α i * L)
        else if j.val = i.val + 1 then (N : ℝ) / (α i * L)
        else 0 := rfl

@[simp, grind =]
theorem interactionMatrix_apply {n : ℕ} (L : ℝ) (N : ℕ) (α : Fin n → ℝ) (i j : Fin n) :
    interactionMatrix L N α i j =
      if i = j then -(N : ℝ) / (α i * L)
      else if j.val = i.val + 1 then (N : ℝ) / (α i * L)
      else 0 := rfl

/-- Literal compiled interaction matrix from the source display, whose superdiagonal range starts
at row `i = 1` (`1 ≤ i.val ∧ i.val ≤ n - 2 ∧ j.val = i.val + 1`) and omits row `i = 0`. -/
@[expose]
def rawInteractionMatrix {n : ℕ} (L : ℝ) (N : ℕ) (α : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -(N : ℝ) / (α i * L)
    else if 1 ≤ i.val ∧ i.val ≤ n - 2 ∧ j.val = i.val + 1 then (N : ℝ) / (α i * L)
    else 0

/-- Definitional formula for `rawInteractionMatrix`. -/
theorem rawInteractionMatrix_def {n : ℕ} (L : ℝ) (N : ℕ) (α : Fin n → ℝ) :
    rawInteractionMatrix L N α =
      Matrix.of fun i j ↦
        if i = j then -(N : ℝ) / (α i * L)
        else if 1 ≤ i.val ∧ i.val ≤ n - 2 ∧ j.val = i.val + 1 then (N : ℝ) / (α i * L)
        else 0 := rfl

@[simp, grind =]
theorem rawInteractionMatrix_apply {n : ℕ} (L : ℝ) (N : ℕ) (α : Fin n → ℝ) (i j : Fin n) :
    rawInteractionMatrix L N α i j =
      if i = j then -(N : ℝ) / (α i * L)
      else if 1 ≤ i.val ∧ i.val ≤ n - 2 ∧ j.val = i.val + 1 then (N : ℝ) / (α i * L)
      else 0 := rfl

/-- Leader forcing vector `b_α(t)`: `0` on indices `i.val + 1 < n` and
`(N / (α i * L)) * (vMax * t + xBarN)` at the last follower index `i.val + 1 = n`. -/
@[expose]
def forcingVector {n : ℕ} (vMax L : ℝ) (N : ℕ) (α : Fin n → ℝ) (xBarN t : ℝ) : Fin n → ℝ :=
  fun i ↦ if i.val + 1 < n then 0 else (N : ℝ) / (α i * L) * (vMax * t + xBarN)

/-- Definitional formula for `forcingVector`. -/
theorem forcingVector_def {n : ℕ} (vMax L : ℝ) (N : ℕ) (α : Fin n → ℝ) (xBarN t : ℝ) :
    forcingVector vMax L N α xBarN t =
      fun i ↦ if i.val + 1 < n then 0 else (N : ℝ) / (α i * L) * (vMax * t + xBarN) := rfl

@[simp, grind =]
theorem forcingVector_apply {n : ℕ} (vMax L : ℝ) (N : ℕ) (α : Fin n → ℝ) (xBarN t : ℝ)
    (i : Fin n) :
    forcingVector vMax L N α xBarN t i =
      if i.val + 1 < n then 0 else (N : ℝ) / (α i * L) * (vMax * t + xBarN) := rfl

/-- Inverse-headway velocity map `V(z) = v(z⁻¹)`. -/
@[expose]
def invVelocity (v : ℝ → ℝ) (z : ℝ) : ℝ :=
  v z⁻¹

/-- Definitional formula for `invVelocity`. -/
theorem invVelocity_def (v : ℝ → ℝ) (z : ℝ) :
    invVelocity v z = v z⁻¹ := rfl

@[simp, grind =]
theorem invVelocity_apply (v : ℝ → ℝ) (z : ℝ) :
    invVelocity v z = v z⁻¹ := rfl

/-- Exact componentwise evaluation of `interactionMatrix L N α *ᵥ x + forcingVector ... t`. -/
theorem interactionMatrix_mulVec_add_forcingVector {n : ℕ} (vMax L : ℝ) (N : ℕ)
    (α : Fin n → ℝ) (xBarN t : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (interactionMatrix L N α *ᵥ x + forcingVector vMax L N α xBarN t) i =
      (N : ℝ) / (α i * L) *
        ((if h : i.val + 1 < n then x ⟨i.val + 1, h⟩ else leaderTrajectory vMax xBarN t) -
          x i) := by
  dsimp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  by_cases hlt : i.val + 1 < n
  · let k : Fin n := ⟨i.val + 1, hlt⟩
    have hki : k ≠ i := fun h ↦ by
      have hv : k.val = i.val := congrArg Fin.val h
      dsimp only [k] at hv
      omega
    have hsum : (∑ j : Fin n, interactionMatrix L N α i j * x j) =
        -(N : ℝ) / (α i * L) * x i + (N : ℝ) / (α i * L) * x k := by
      have hsub : (∑ j ∈ ({i, k} : Finset (Fin n)), interactionMatrix L N α i j * x j) =
          ∑ j : Fin n, interactionMatrix L N α i j * x j := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hji : i ≠ j := fun h ↦ hj.1 h.symm
        have hjk : j.val ≠ i.val + 1 := fun h ↦ hj.2 (Fin.ext h)
        simp [interactionMatrix_apply, hji, hjk]
      rw [← hsub, Finset.sum_pair hki.symm]
      have hki_val : k.val = i.val + 1 := rfl
      simp [interactionMatrix_apply, hki.symm, hki_val]
    rw [hsum, forcingVector_apply, ite_eq_left hlt, dite_eq_left hlt]
    change -(N : ℝ) / (α i * L) * x i + (N : ℝ) / (α i * L) * x k + 0 =
      (N : ℝ) / (α i * L) * (x k - x i)
    ring
  · have hsum : (∑ j : Fin n, interactionMatrix L N α i j * x j) =
        -(N : ℝ) / (α i * L) * x i := by
      rw [Finset.sum_eq_single i]
      · simp [interactionMatrix_apply]
      · intro j _ hji
        have hjk : j.val ≠ i.val + 1 := fun h ↦ hlt (h ▸ j.isLt)
        simp [interactionMatrix_apply, hji.symm, hjk]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum, forcingVector_apply, ite_eq_right hlt, dite_eq_right hlt]
    dsimp only [leaderTrajectory]
    ring

private lemma inv_div_mul_eq {a b c : ℝ} : ((a / b) * c)⁻¹ = b / (a * c) := by
  rw [div_mul_eq_mul_div, inv_div, mul_comm a c]

/-- Evaluation of `invVelocity v` on `interactionMatrix *ᵥ x + forcingVector` along any vector
`x : Fin (n + 1) → ℝ` whose leader coordinate satisfies `x n = leaderTrajectory vMax xBarN t`. -/
theorem invVelocity_interactionMatrix_mulVec_add_forcingVector {n : ℕ} (v : ℝ → ℝ)
    (vMax L : ℝ) (N : ℕ) (α : Fin n → ℝ) (xBarN t : ℝ) (x : Fin (n + 1) → ℝ)
    (hxN : x ⟨n, Nat.lt_succ_self n⟩ = leaderTrajectory vMax xBarN t) (i : Fin n) :
    invVelocity v ((interactionMatrix L N α *ᵥ (fun j ↦ x j.castSucc) +
        forcingVector vMax L N α xBarN t) i) =
      v (α i * L / ((N : ℝ) * (x i.succ - x i.castSucc))) := by
  rw [invVelocity_apply, interactionMatrix_mulVec_add_forcingVector]
  by_cases hlt : i.val + 1 < n
  · rw [dite_eq_left hlt]
    have hidx : (⟨i.val + 1, hlt⟩ : Fin n).castSucc = i.succ :=
      Fin.ext (by simp)
    change v (((N : ℝ) / (α i * L) * (x (⟨i.val + 1, hlt⟩ : Fin n).castSucc - x i.castSucc))⁻¹) =
      v (α i * L / ((N : ℝ) * (x i.succ - x i.castSucc)))
    rw [hidx, inv_div_mul_eq]
  · rw [dite_eq_right hlt, ← hxN]
    have hidx : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i.succ := Fin.ext (by
      have hi := i.isLt
      dsimp only [Fin.val_succ]
      omega)
    change v (((N : ℝ) / (α i * L) * (x ⟨n, Nat.lt_succ_self n⟩ - x i.castSucc))⁻¹) =
      v (α i * L / ((N : ℝ) * (x i.succ - x i.castSucc)))
    rw [hidx, inv_div_mul_eq]

/-- Erratum counterexample for the literal compiled interaction matrix: for `n = 2`, `N = 2`,
`L = 1`, `α = ![1, 1]`, `x₀ = ![1, 2, 3]`, `v r = 1 - r`, `vMax = 1`, the `0`-th row of the
literal matrix ODE omits the `(0, 1)` superdiagonal entry, giving `3 / 2 ≠ 1 / 2`. -/
theorem rawInteractionMatrix_ode_not_equiv :
    let L : ℝ := 1
    let N : ℕ := 2
    let α : Fin 2 → ℝ := ![1, 1]
    let x₀ : Fin 3 → ℝ := ![1, 2, 3]
    let v : ℝ → ℝ := fun r ↦ 1 - r
    let vMax : ℝ := 1
    invVelocity v ((rawInteractionMatrix L N α *ᵥ (fun i : Fin 2 ↦ x₀ i.castSucc) +
      forcingVector vMax L N α (x₀ 2) 0) 0) ≠
      v (α 0 * L / ((N : ℝ) * (x₀ 1 - x₀ 0))) := by
  intro L N α x₀ v vMax
  have hraw : (rawInteractionMatrix L N α *ᵥ (fun i : Fin 2 ↦ x₀ i.castSucc) +
      forcingVector vMax L N α (x₀ 2) 0) 0 = -2 := by
    dsimp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_two]
    norm_num [rawInteractionMatrix_apply, forcingVector_apply, L, N, α, x₀]
  rw [hraw]
  norm_num [invVelocity_apply, v, α, L, N, x₀]

/-- Active trajectory failure for the literal compiled matrix ODE: under the same admissible,
strictly ordered initial datum `x₀ = ![1, 2, 3]` and feasible `α = ![1, 1]`, the canonical
Follow-the-Leader solution `probeTraj` fails the literal matrix ODE on `(0, 1]`. -/
theorem rawInteractionMatrix_probeTraj_not_equiv_Ioc :
    let L : ℝ := 1
    let N : ℕ := 2
    let α : Fin 2 → ℝ := ![1, 1]
    let x₀ : Fin 3 → ℝ := ![1, 2, 3]
    let v : ℝ → ℝ := fun r ↦ 1 - r
    let vMax : ℝ := 1
    let x := probeTraj v vMax L N α x₀
    IsVelocityAdmissible v vMax ∧
      α ∈ feasibleAlphaSet (n := 2) L N x₀ (x 1) ∧
      IsProbeFtLSolutionOn v vMax L 1 N α x₀ x ∧
      ¬ ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ i : Fin 2,
        HasDerivAt (fun τ ↦ x τ i.castSucc)
          (invVelocity v ((rawInteractionMatrix L N α *ᵥ (fun j : Fin 2 ↦ x t j.castSucc) +
            forcingVector vMax L N α (x₀ 2) t) i)) t := by
  intro L N α x₀ v vMax x
  have hv : IsVelocityAdmissible v vMax := FollowTheLeader.isFtLVelocity_one_sub
  have hx₀ : StrictMono x₀ := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    fin_cases j <;> norm_num [x₀]
  have hα_ge : ∀ j : Fin 2, 1 ≤ α j := fun j ↦ by fin_cases j <;> norm_num [α]
  have hα_pos : ∀ j : Fin 2, 0 < α j := fun j ↦ lt_of_lt_of_le zero_lt_one (hα_ge j)
  have hα_sum : ∑ j : Fin 2, α j = (N : ℝ) := by norm_num [α, N, Fin.sum_univ_two]
  have hM : maxInitialDiscreteDensity (n := 2) (by decide) L N α x₀ ≤ 1 := by
    rw [maxInitialDiscreteDensity_eq_sup']
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    fin_cases j <;> norm_num [α, L, N, x₀, Fin.succ, Fin.castSucc]
  have hfeas : α ∈ feasibleAlphaSet (n := 2) L N x₀ (x 1) :=
    mem_feasibleAlphaSet_of_probeTraj (n := 2) (by decide) hv (by norm_num [L]) (by decide)
      hx₀ zero_le_one hα_ge hα_sum hM
  have hsol : IsProbeFtLSolutionOn v vMax L 1 N α x₀ x :=
    probeTraj_isProbeFtLSolutionOn 1 hv (by norm_num [L]) (by decide) hα_pos hx₀
  refine ⟨hv, hfeas, hsol, fun hraw ↦ ?_⟩
  let lhs : ℝ → ℝ := fun t ↦ v (α 0 * L / ((N : ℝ) * (x t 1 - x t 0)))
  let rhs : ℝ → ℝ := fun t ↦
    invVelocity v ((rawInteractionMatrix L N α *ᵥ (fun j : Fin 2 ↦ x t j.castSucc) +
      forcingVector vMax L N α (x₀ 2) t) 0)
  have hcont_x : Continuous x := continuous_probeTraj v vMax L N α x₀
  have hcont_x0 : Continuous (fun t ↦ x t 0) := (continuous_apply 0).comp hcont_x
  have hcont_x1 : Continuous (fun t ↦ x t 1) := (continuous_apply 1).comp hcont_x
  have hcont_lhs : ContinuousAt lhs 0 := by
    have hv_cont : Continuous v := continuous_const.sub continuous_id
    refine hv_cont.continuousAt.comp ?_
    refine ContinuousAt.div continuousAt_const
      (continuousAt_const.mul (hcont_x1.continuousAt.sub hcont_x0.continuousAt)) ?_
    norm_num [N, x, x₀]
  have hcont_rhs : ContinuousAt rhs 0 := by
    have hv_cont : Continuous v := continuous_const.sub continuous_id
    have hinv_cont : ContinuousAt (fun z : ℝ ↦ z⁻¹) (-2) := continuousAt_inv₀ (by norm_num)
    have harg0 : (rawInteractionMatrix L N α *ᵥ (fun j : Fin 2 ↦ x 0 j.castSucc) +
        forcingVector vMax L N α (x₀ 2) 0) 0 = -2 := by
      dsimp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_two]
      norm_num [rawInteractionMatrix_apply, forcingVector_apply, x, L, N, α, x₀]
    have hcont_arg : Continuous (fun t ↦
        (rawInteractionMatrix L N α *ᵥ (fun j : Fin 2 ↦ x t j.castSucc) +
          forcingVector vMax L N α (x₀ 2) t) 0) := by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hf0 : Continuous (fun t ↦ x t (0 : Fin 2).castSucc) :=
        (continuous_apply (0 : Fin 2).castSucc).comp hcont_x
      have hf1 : Continuous (fun t ↦ x t (1 : Fin 2).castSucc) :=
        (continuous_apply (1 : Fin 2).castSucc).comp hcont_x
      have hfor : Continuous (fun t ↦ forcingVector vMax L N α (x₀ 2) t 0) := by
        have h0 : (fun t ↦ forcingVector vMax L N α (x₀ 2) t 0) = fun _ ↦ 0 :=
          funext fun _ ↦ ite_eq_left (by decide)
        rw [h0]
        exact continuous_const
      exact ((continuous_const.mul hf0).add (continuous_const.mul hf1)).add hfor
    refine hv_cont.continuousAt.comp ?_
    exact hinv_cont.comp_of_eq hcont_arg.continuousAt harg0
  have hneq0 : lhs 0 ≠ rhs 0 := by
    dsimp only [lhs, rhs, x]
    rw [probeTraj_zero]
    exact rawInteractionMatrix_ode_not_equiv.symm
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), lhs t ≠ rhs t := by
    have hdiff := (hcont_lhs.sub hcont_rhs).eventually_ne (sub_ne_zero.mpr hneq0)
    filter_upwards [hdiff] with t ht
    exact sub_ne_zero.mp ht
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let t₀ : ℝ := min (1 / 2) (δ / 2)
  have ht₀_mem : t₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min (by norm_num) (half_pos hδ_pos),
    (min_le_left _ _).trans (by norm_num)⟩
  have ht₀_dist : dist t₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_mem.1]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have ht₀_neq : lhs t₀ ≠ rhs t₀ := hδ ht₀_dist
  have hd1 := (hsol.2.2.2 t₀ ht₀_mem).2 0
  have hd2 := hraw t₀ ht₀_mem 0
  exact ht₀_neq (hd1.unique hd2)

/-- Exact equivalence between the parametrized probe Follow-the-Leader system and the matrix ODE
formulation with the repaired interaction matrix `interactionMatrix`. -/
theorem isProbeFtLSolutionOn_iff_matrixODE {n : ℕ} (v : ℝ → ℝ) (vMax L T : ℝ)
    (N : ℕ) (α : Fin n → ℝ) (x₀ : Fin (n + 1) → ℝ) (x : ℝ → Fin (n + 1) → ℝ) :
    IsProbeFtLSolutionOn v vMax L T N α x₀ x ↔
      x 0 = x₀ ∧ ContinuousOn x (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, StrictMono (x t)) ∧
        ∀ t ∈ Set.Ioc 0 T,
          HasDerivAt (fun τ ↦ x τ ⟨n, Nat.lt_succ_self n⟩) vMax t ∧
          ∀ i : Fin n,
            HasDerivAt (fun τ ↦ x τ i.castSucc)
              (invVelocity v ((interactionMatrix L N α *ᵥ (fun j ↦ x t j.castSucc) +
                forcingVector vMax L N α (x₀ ⟨n, Nat.lt_succ_self n⟩) t) i)) t := by
  constructor
  · intro hx
    have hlead : ∀ t ∈ Set.Icc 0 T,
        x t ⟨n, Nat.lt_succ_self n⟩ =
          leaderTrajectory vMax (x₀ ⟨n, Nat.lt_succ_self n⟩) t := by
      intro t ht
      have hle := ((isProbeFtLSolutionOn_iff_isFtLSolutionOn v vMax L T N α x₀ x).mp hx).leader_eq
        ht
      dsimp only [leaderTrajectory]
      linarith
    refine ⟨hx.2.1, hx.1, hx.2.2.1, fun t ht ↦ ⟨(hx.2.2.2 t ht).1, fun i ↦ ?_⟩⟩
    have hder := (hx.2.2.2 t ht).2 i
    rwa [← invVelocity_interactionMatrix_mulVec_add_forcingVector v vMax L N α
      (x₀ ⟨n, Nat.lt_succ_self n⟩) t (x t) (hlead t ⟨ht.1.le, ht.2⟩) i] at hder
  · rintro ⟨hx0, hcont, hstrict, hder⟩
    have hlead : ∀ t ∈ Set.Icc 0 T,
        x t ⟨n, Nat.lt_succ_self n⟩ =
          leaderTrajectory vMax (x₀ ⟨n, Nat.lt_succ_self n⟩) t := by
      intro t ht
      let g : ℝ → ℝ := fun τ ↦ x τ ⟨n, Nat.lt_succ_self n⟩ - vMax * τ
      have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
        ((continuous_apply (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))).comp_continuousOn hcont).sub
          (continuousOn_const.mul continuousOn_id)
      have hg_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivWithinAt g 0 (Set.Ioo 0 T) s := fun s hs ↦ by
        have h1 : HasDerivAt (fun τ ↦ x τ ⟨n, Nat.lt_succ_self n⟩) vMax s :=
          (hder s ⟨hs.1, hs.2.le⟩).1
        have h2 : HasDerivAt (fun τ : ℝ ↦ vMax * τ) vMax s := by
          simpa only [mul_one] using (hasDerivAt_id' s).const_mul vMax
        exact ((h1.fun_sub h2).congr_deriv (sub_self vMax)).hasDerivWithinAt
      have hmono : MonotoneOn g (Set.Icc 0 T) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun _ ↦ 0) (convex_Icc 0 T) hg_cont
          (by simpa only [interior_Icc] using hg_deriv) (fun _ _ ↦ le_rfl)
      have hanti : AntitoneOn g (Set.Icc 0 T) := fun a ha b hb hab ↦ by
        have hm : MonotoneOn (-g) (Set.Icc 0 T) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun _ ↦ 0)
            (convex_Icc 0 T) hg_cont.neg ?_ (fun _ _ ↦ le_rfl)
          intro s hs
          rw [interior_Icc] at hs
          simpa using (hg_deriv s hs).neg
        have hneg := hm ha hb hab
        dsimp only [Pi.neg_apply] at hneg
        linarith
      have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
      have hgt : g t = g 0 := le_antisymm (hanti h0T ht ht.1) (hmono h0T ht ht.1)
      have hx0_n : x 0 ⟨n, Nat.lt_succ_self n⟩ = x₀ ⟨n, Nat.lt_succ_self n⟩ :=
        congrFun hx0 ⟨n, Nat.lt_succ_self n⟩
      dsimp only [g] at hgt
      rw [hx0_n, mul_zero, sub_zero] at hgt
      dsimp only [leaderTrajectory]
      linarith
    refine ⟨hcont, hx0, hstrict, fun t ht ↦ ⟨(hder t ht).1, fun i ↦ ?_⟩⟩
    have hdi := (hder t ht).2 i
    rwa [invVelocity_interactionMatrix_mulVec_add_forcingVector v vMax L N α
      (x₀ ⟨n, Nat.lt_succ_self n⟩) t (x t) (hlead t ⟨ht.1.le, ht.2⟩) i] at hdi

/-- Forward implication from `IsProbeFtLSolutionOn` to the eliminated-leader matrix ODE
description with explicit leader trajectory `leaderTrajectory`. -/
theorem isProbeFtLSolutionOn_implies_matrixODE_leaderEq {n : ℕ} {v : ℝ → ℝ} {vMax L T : ℝ}
    {N : ℕ} {α : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ} {x : ℝ → Fin (n + 1) → ℝ}
    (hx : IsProbeFtLSolutionOn v vMax L T N α x₀ x) :
    x 0 = x₀ ∧ ContinuousOn x (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, StrictMono (x t)) ∧
      ∀ t ∈ Set.Ioc 0 T,
        x t ⟨n, Nat.lt_succ_self n⟩ = leaderTrajectory vMax (x₀ ⟨n, Nat.lt_succ_self n⟩) t ∧
        ∀ i : Fin n,
          HasDerivAt (fun τ ↦ x τ i.castSucc)
            (invVelocity v ((interactionMatrix L N α *ᵥ (fun j ↦ x t j.castSucc) +
              forcingVector vMax L N α (x₀ ⟨n, Nat.lt_succ_self n⟩) t) i)) t := by
  have hm := (isProbeFtLSolutionOn_iff_matrixODE v vMax L T N α x₀ x).mp hx
  have hlead : ∀ t ∈ Set.Icc 0 T,
      x t ⟨n, Nat.lt_succ_self n⟩ =
        leaderTrajectory vMax (x₀ ⟨n, Nat.lt_succ_self n⟩) t := fun t ht ↦ by
    have hle := ((isProbeFtLSolutionOn_iff_isFtLSolutionOn v vMax L T N α x₀ x).mp hx).leader_eq ht
    dsimp only [leaderTrajectory]
    linarith
  exact ⟨hm.1, hm.2.1, hm.2.2.1, fun t ht ↦ ⟨hlead t ⟨ht.1.le, ht.2⟩, (hm.2.2.2 t ht).2⟩⟩

/-- Exact equivalence between `IsProbeFtLSolutionOn` on the augmented curve
`t ↦ Fin.snoc (y t) (leaderTrajectory vMax (x₀ n) t)` and the reduced `n`-dimensional matrix ODE
system `y'(t) = V(W_α y(t) + b_α(t))`. -/
theorem isProbeFtLSolutionOn_snoc_iff_matrixODE {n : ℕ} (v : ℝ → ℝ) (vMax L T : ℝ)
    (N : ℕ) (α : Fin n → ℝ) (x₀ : Fin (n + 1) → ℝ) (y : ℝ → Fin n → ℝ) :
    IsProbeFtLSolutionOn v vMax L T N α x₀
        (fun t ↦ Fin.snoc (y t) (leaderTrajectory vMax (x₀ ⟨n, Nat.lt_succ_self n⟩) t)) ↔
      y 0 = (fun i ↦ x₀ i.castSucc) ∧ ContinuousOn y (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T,
          StrictMono (Fin.snoc (y t) (leaderTrajectory vMax (x₀ ⟨n, Nat.lt_succ_self n⟩) t))) ∧
        ∀ t ∈ Set.Ioc 0 T, ∀ i : Fin n,
          HasDerivAt (fun τ ↦ y τ i)
            (invVelocity v ((interactionMatrix L N α *ᵥ y t +
              forcingVector vMax L N α (x₀ ⟨n, Nat.lt_succ_self n⟩) t) i)) t := by
  let x : ℝ → Fin (n + 1) → ℝ :=
    fun t ↦ Fin.snoc (y t) (leaderTrajectory vMax (x₀ ⟨n, Nat.lt_succ_self n⟩) t)
  have hx_cast : ∀ t (i : Fin n), x t i.castSucc = y t i := fun t i ↦ Fin.snoc_castSucc _ _ i
  have hx_last : ∀ t, x t ⟨n, Nat.lt_succ_self n⟩ =
      leaderTrajectory vMax (x₀ ⟨n, Nat.lt_succ_self n⟩) t := fun t ↦ by
    have heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
    dsimp only [x]
    rw [heq, Fin.snoc_last]
  rw [isProbeFtLSolutionOn_iff_matrixODE]
  constructor
  · rintro ⟨hx0, hcont, hstrict, hder⟩
    refine ⟨funext fun i ↦ ?_, ?_, hstrict, fun t ht i ↦ ?_⟩
    · simpa [x, hx_cast] using congrFun hx0 i.castSucc
    · refine continuousOn_pi.mpr fun i ↦ ?_
      have heq : (fun t ↦ y t i) = (fun t ↦ x t i.castSucc) := funext fun t ↦ (hx_cast t i).symm
      rw [heq]
      exact (continuous_apply i.castSucc).comp_continuousOn hcont
    · have hdi := (hder t ht).2 i
      have heq_y : (fun j : Fin n ↦ x t j.castSucc) = y t := funext (hx_cast t)
      have heq_fn : (fun τ ↦ x τ i.castSucc) = (fun τ ↦ y τ i) := funext fun τ ↦ hx_cast τ i
      rwa [heq_y, heq_fn] at hdi
  · rintro ⟨hy0, hcont, hstrict, hder⟩
    refine ⟨funext fun j ↦ ?_, continuousOn_pi.mpr fun j ↦ ?_, hstrict, fun t ht ↦ ⟨?_, fun i ↦ ?_⟩⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa [x, Fin.last] using (hx_last 0).trans (by simp [leaderTrajectory])
      · simpa [x, hx_cast] using congrFun hy0 i
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · have heq : (fun τ ↦ x τ (Fin.last n)) =
            leaderTrajectory vMax (x₀ ⟨n, Nat.lt_succ_self n⟩) :=
          funext fun τ ↦ by simpa [Fin.last] using hx_last τ
        rw [heq]
        exact (continuous_const.mul continuous_id |>.add continuous_const).continuousOn
      · have heq : (fun τ ↦ x τ i.castSucc) = (fun τ ↦ y τ i) := funext fun τ ↦ hx_cast τ i
        rw [heq]
        exact (continuous_apply i).comp_continuousOn hcont
    · have heq : (fun τ ↦ x τ ⟨n, Nat.lt_succ_self n⟩) =
          leaderTrajectory vMax (x₀ ⟨n, Nat.lt_succ_self n⟩) := funext hx_last
      rw [heq]
      exact hasDerivAt_leaderTrajectory vMax (x₀ ⟨n, Nat.lt_succ_self n⟩) t
    · have heq_y : (fun j : Fin n ↦ x t j.castSucc) = y t := funext (hx_cast t)
      have heq_fn : (fun τ ↦ x τ i.castSucc) = (fun τ ↦ y τ i) := funext fun τ ↦ hx_cast τ i
      rw [heq_y, heq_fn]
      exact hder t ht i

end MatrixODE

/-! ### Section 4.1 (continued): ODE-Constrained Optimization Problem -/

section Optimization

/-- Final-position matching objective `(1 / 2) * ∑ i, (probeTraj ... T i - yBar i) ^ 2`
measuring the squared discrepancy between predicted and observed probe follower positions at
terminal time `T`. -/
@[expose]
def finalPosObjective {n : ℕ} (v : ℝ → ℝ) (vMax L T : ℝ) (N : ℕ)
    (x₀ : Fin (n + 1) → ℝ) (yBar : Fin n → ℝ) (α : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, (probeTraj v vMax L N α x₀ T i.castSucc - yBar i) ^ 2

/-- Definitional formula for `finalPosObjective`. -/
theorem finalPosObjective_def {n : ℕ} (v : ℝ → ℝ) (vMax L T : ℝ) (N : ℕ)
    (x₀ : Fin (n + 1) → ℝ) (yBar : Fin n → ℝ) (α : Fin n → ℝ) :
    finalPosObjective v vMax L T N x₀ yBar α =
      (1 / 2 : ℝ) * ∑ i : Fin n, (probeTraj v vMax L N α x₀ T i.castSucc - yBar i) ^ 2 := rfl

@[simp, grind =]
theorem finalPosObjective_apply {n : ℕ} (v : ℝ → ℝ) (vMax L T : ℝ) (N : ℕ)
    (x₀ : Fin (n + 1) → ℝ) (yBar : Fin n → ℝ) (α : Fin n → ℝ) :
    finalPosObjective v vMax L T N x₀ yBar α =
      (1 / 2 : ℝ) * ∑ i : Fin n, (probeTraj v vMax L N α x₀ T i.castSucc - yBar i) ^ 2 := rfl

/-- Nonnegativity of `finalPosObjective`. -/
theorem finalPosObjective_nonneg {n : ℕ} (v : ℝ → ℝ) (vMax L T : ℝ) (N : ℕ)
    (x₀ : Fin (n + 1) → ℝ) (yBar : Fin n → ℝ) (α : Fin n → ℝ) :
    0 ≤ finalPosObjective v vMax L T N x₀ yBar α := by
  rw [finalPosObjective_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Compactness of the feasible parameter set `𝒜_N = feasibleAlphaSet L N x₀ y₀` in `Fin n → ℝ`. -/
theorem isCompact_feasibleAlphaSet {n : ℕ} (L : ℝ) (N : ℕ) (x₀ y₀ : Fin (n + 1) → ℝ) :
    IsCompact (feasibleAlphaSet L N x₀ y₀) := by
  have hset : feasibleAlphaSet L N x₀ y₀ =
      (Set.pi Set.univ fun i : Fin n ↦ Set.Icc (1 : ℝ) (feasibleUpperBound L N x₀ y₀ i)) ∩
        {α : Fin n → ℝ | ∑ j : Fin n, α j = (N : ℝ)} := by
    ext α
    simp only [mem_feasibleAlphaSet_iff, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_ofPred_eq]
  rw [hset]
  have hbox : IsCompact
      (Set.pi Set.univ fun i : Fin n ↦ Set.Icc (1 : ℝ) (feasibleUpperBound L N x₀ y₀ i)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsum : IsClosed {α : Fin n → ℝ | ∑ j : Fin n, α j = (N : ℝ)} :=
    isClosed_singleton.preimage (continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j)
  exact hbox.inter_right hsum

/-- Uniform Lipschitz dependence of `probeTraj v vMax L N · x₀ t` on the allocation parameter `α`
over any positive compact box `{α | ∀ i, α i ∈ Set.Icc a b}` (`0 < a`, `0 ≤ t`), proved via
Grönwall comparison inside the discrete maximum principle region. -/
theorem lipschitzOnWith_probeTraj_alpha {n : ℕ} {v : ℝ → ℝ} {vMax L : ℝ} {N : ℕ}
    {x₀ : Fin (n + 1) → ℝ} {a b t : ℝ}
    (hv : IsVelocityAdmissible v vMax) (hL : 0 < L) (hN : 0 < N)
    (hx₀ : StrictMono x₀) (ha : 0 < a) (ht : 0 ≤ t) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun α : Fin n → ℝ ↦ probeTraj v vMax L N α x₀ t)
      {α | ∀ i, α i ∈ Set.Icc a b} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, LipschitzOnWith.of_dist_le_mul fun α _ β _ ↦ ?_⟩
    have hαβ : α = β := Subsingleton.elim α β
    simp [hαβ]
  · by_cases hab : b < a
    · refine ⟨0, fun α hα ↦ ?_⟩
      exfalso
      have h1 := hα ⟨0, hn⟩
      linarith [h1.1, h1.2]
    · push Not at hab
      have hb_pos : 0 < b := lt_of_lt_of_le ha hab
      let i₀ : Fin n := ⟨0, hn⟩
      let Mhi : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ _⟩
        fun i ↦ b * L / ((N : ℝ) * (x₀ i.succ - x₀ i.castSucc))
      have hMhi_pos : 0 < Mhi := by
        have hgap₀ : 0 < x₀ i₀.succ - x₀ i₀.castSucc := sub_pos.mpr (hx₀ i₀.castSucc_lt_succ)
        have h0 : 0 < b * L / ((N : ℝ) * (x₀ i₀.succ - x₀ i₀.castSucc)) :=
          div_pos (mul_pos hb_pos hL) (mul_pos (Nat.cast_pos.mpr hN) hgap₀)
        exact h0.trans_le (Finset.le_sup'
          (fun i : Fin n ↦ b * L / ((N : ℝ) * (x₀ i.succ - x₀ i.castSucc)))
          (Finset.mem_univ i₀))
      let δmin : ℝ := a * L / ((N : ℝ) * Mhi)
      have hδ_pos : 0 < δmin :=
        div_pos (mul_pos ha hL) (mul_pos (Nat.cast_pos.mpr hN) hMhi_pos)
      obtain ⟨Kv, hKv⟩ := hv.lipschitzOnWith_Icc (a := 0) (b := Mhi) le_rfl
      let Kx : ℝ := (Kv : ℝ) * (2 * b * L / ((N : ℝ) * δmin ^ 2))
      let Kα : ℝ := (Kv : ℝ) * (L / ((N : ℝ) * δmin))
      let Lip : ℝ := Kα * t * Real.exp (Kx * t)
      have hKx_nn : 0 ≤ Kx := mul_nonneg Kv.coe_nonneg
        (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hb_pos.le) hL.le)
          (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg δmin)))
      have hKα_nn : 0 ≤ Kα := mul_nonneg Kv.coe_nonneg
        (div_nonneg hL.le (mul_nonneg (Nat.cast_nonneg N) hδ_pos.le))
      have hLip_nn : 0 ≤ Lip := mul_nonneg (mul_nonneg hKα_nn ht) (Real.exp_pos _).le
      refine ⟨⟨Lip, hLip_nn⟩, LipschitzOnWith.of_dist_le_mul fun α hα β hβ ↦ ?_⟩
      have hbox_prop : ∀ γ : Fin n → ℝ, (∀ i, γ i ∈ Set.Icc a b) →
          (∀ i, 0 < γ i) ∧ maxInitialDiscreteDensity hn L N γ x₀ ≤ Mhi ∧
            ∀ τ : ℝ, 0 ≤ τ → ∀ i : Fin n,
              δmin ≤ probeTraj v vMax L N γ x₀ τ i.succ - probeTraj v vMax L N γ x₀ τ i.castSucc ∧
              discreteDensity L N γ (probeTraj v vMax L N γ x₀ τ) i ∈ Set.Icc 0 Mhi := by
        intro γ hγ
        have hγ_pos : ∀ i, 0 < γ i := fun i ↦ lt_of_lt_of_le ha (hγ i).1
        have hM_le : maxInitialDiscreteDensity hn L N γ x₀ ≤ Mhi := by
          rw [maxInitialDiscreteDensity_eq_sup']
          refine Finset.sup'_le _ _ fun i _ ↦ ?_
          have hgap : 0 < x₀ i.succ - x₀ i.castSucc := sub_pos.mpr (hx₀ i.castSucc_lt_succ)
          have hterm : γ i * L / ((N : ℝ) * (x₀ i.succ - x₀ i.castSucc)) ≤
              b * L / ((N : ℝ) * (x₀ i.succ - x₀ i.castSucc)) := by
            gcongr
            exact (hγ i).2
          exact hterm.trans (Finset.le_sup'
            (fun j : Fin n ↦ b * L / ((N : ℝ) * (x₀ j.succ - x₀ j.castSucc)))
            (Finset.mem_univ i))
        refine ⟨hγ_pos, hM_le, fun τ hτ i ↦ ?_⟩
        have hsol := probeTraj_isProbeFtLSolutionOn τ hv hL hN hγ_pos hx₀
        have hdmp := (lemma1_discrete_max_principle hn hv hL hN hγ_pos hx₀ hsol ⟨hτ, le_rfl⟩ i).1
        have hMγ_pos : 0 < maxInitialDiscreteDensity hn L N γ x₀ :=
          maxInitialDiscreteDensity_pos hn hL hN hγ_pos hx₀
        have hδ_le : δmin ≤ probeTraj v vMax L N γ x₀ τ i.succ -
            probeTraj v vMax L N γ x₀ τ i.castSucc := by
          have h1 : a * L / ((N : ℝ) * Mhi) ≤
              γ i * L / ((N : ℝ) * maxInitialDiscreteDensity hn L N γ x₀) := by
            refine div_le_div₀ (mul_nonneg (hγ_pos i).le hL.le) ?_
              (mul_pos (Nat.cast_pos.mpr hN) hMγ_pos) ?_
            · exact mul_le_mul_of_nonneg_right (hγ i).1 hL.le
            · exact mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg N)
          exact h1.trans hdmp
        have hρ_mem : discreteDensity L N γ (probeTraj v vMax L N γ x₀ τ) i ∈ Set.Icc 0 Mhi :=
          ⟨(discreteDensity_probeTraj_pos hv hL hN hγ_pos hx₀ hτ i).le,
            (discreteDensity_probeTraj_le hn hv hL hN hγ_pos hx₀ hτ i).trans hM_le⟩
        exact ⟨hδ_le, hρ_mem⟩
      obtain ⟨hα_pos, _, hα_bounds⟩ := hbox_prop α hα
      obtain ⟨hβ_pos, _, hβ_bounds⟩ := hbox_prop β hβ
      let x := probeTraj v vMax L N α x₀
      let y := probeTraj v vMax L N β x₀
      let f : ℝ → Fin (n + 1) → ℝ := fun τ ↦ x τ - y τ
      let field : (Fin n → ℝ) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun γ z j ↦
        if hj : j.val < n then
          let i : Fin n := ⟨j.val, hj⟩
          v (γ i * L / ((N : ℝ) * (z i.succ - z i.castSucc)))
        else vMax
      let f' : ℝ → Fin (n + 1) → ℝ := fun τ ↦ field α (x τ) - field β (y τ)
      have hderiv_traj : ∀ γ : Fin n → ℝ, (∀ i, 0 < γ i) → ∀ τ : ℝ, 0 ≤ τ →
          HasDerivAt (probeTraj v vMax L N γ x₀) (field γ (probeTraj v vMax L N γ x₀ τ)) τ := by
        intro γ hγ_pos τ hτ
        refine hasDerivAt_pi.mpr fun j ↦ ?_
        by_cases hj : j.val < n
        · let i : Fin n := ⟨j.val, hj⟩
          have hj_eq : j = i.castSucc := Fin.ext (by simp [i])
          dsimp only [field]
          rw [dite_eq_left hj]
          change HasDerivAt (fun s ↦ probeTraj v vMax L N γ x₀ s j)
            (v (γ i * L / ((N : ℝ) * (probeTraj v vMax L N γ x₀ τ i.succ -
              probeTraj v vMax L N γ x₀ τ i.castSucc)))) τ
          rw [hj_eq]
          simpa only [probeTraj_def, probeWeights_apply, div_div] using
            FollowTheLeader.hasDerivAt_ftlTraj_follower hv (probeWeights_pos hL hN hγ_pos) hx₀ hτ
              i
        · have hjlt : j.val < n + 1 := j.isLt
          have hj_eq : j = ⟨n, Nat.lt_succ_self n⟩ :=
            Fin.ext (Nat.eq_of_lt_succ_of_not_lt hjlt hj)
          dsimp only [field]
          rw [dite_eq_right hj, hj_eq]
          exact FollowTheLeader.hasDerivAt_ftlTraj_leader v vMax (probeWeights L N γ) x₀ τ
      have hf_cont : ContinuousOn f (Set.Icc 0 t) :=
        ((continuous_probeTraj v vMax L N α x₀).sub
          (continuous_probeTraj v vMax L N β x₀)).continuousOn
      have hf_deriv : ∀ τ ∈ Set.Ioo 0 t, HasDerivAt f (f' τ) τ := fun τ hτ ↦
        (hderiv_traj α hα_pos τ hτ.1.le).sub (hderiv_traj β hβ_pos τ hτ.1.le)
      have hf_init : ‖f 0‖ ≤ 0 := by
        simp [f, x, y, probeTraj_zero]
      have hf_bound : ∀ τ ∈ Set.Ioo 0 t,
          ‖f' τ‖ ≤ Kx * ‖f τ‖ + Kα * ‖α - β‖ := by
        intro τ hτ
        have hτ0 : 0 ≤ τ := hτ.1.le
        have hrhs_nn : 0 ≤ Kx * ‖f τ‖ + Kα * ‖α - β‖ :=
          add_nonneg (mul_nonneg hKx_nn (norm_nonneg _)) (mul_nonneg hKα_nn (norm_nonneg _))
        refine (pi_norm_le_iff_of_nonneg hrhs_nn).2 fun j ↦ ?_
        by_cases hj : j.val < n
        · let i : Fin n := ⟨j.val, hj⟩
          have hieq : (⟨j.val, hj⟩ : Fin n) = i := rfl
          change |field α (x τ) j - field β (y τ) j| ≤ Kx * ‖f τ‖ + Kα * ‖α - β‖
          dsimp only [field]
          rw [dite_eq_left hj, dite_eq_left hj, hieq]
          obtain ⟨hgx_ge, hrx_mem⟩ := hα_bounds τ hτ0 i
          obtain ⟨hgy_ge, hry_mem⟩ := hβ_bounds τ hτ0 i
          let gx : ℝ := x τ i.succ - x τ i.castSucc
          let gy : ℝ := y τ i.succ - y τ i.castSucc
          have hgx_pos : 0 < gx := hδ_pos.trans_le hgx_ge
          have hgy_pos : 0 < gy := hδ_pos.trans_le hgy_ge
          have hv_lip : |v (discreteDensity L N α (x τ) i) - v (discreteDensity L N β (y τ) i)| ≤
              (Kv : ℝ) * |discreteDensity L N α (x τ) i - discreteDensity L N β (y τ) i| := by
            simpa only [Real.dist_eq] using hKv.dist_le_mul _ hrx_mem _ hry_mem
          have hdiff_eq : discreteDensity L N α (x τ) i - discreteDensity L N β (y τ) i =
              (α i - β i) * L / ((N : ℝ) * gx) +
                β i * L * (gy - gx) / ((N : ℝ) * gx * gy) := by
            simp only [discreteDensity_apply]
            change α i * L / ((N : ℝ) * gx) - β i * L / ((N : ℝ) * gy) = _
            have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
            field_simp [hN_ne, hgx_pos.ne', hgy_pos.ne']
            ring
          have hterm1 : |(α i - β i) * L / ((N : ℝ) * gx)| ≤ ‖α - β‖ * (L / ((N : ℝ) * δmin)) := by
            rw [abs_div, abs_mul, abs_of_pos hL,
              abs_of_pos (mul_pos (Nat.cast_pos.mpr hN) hgx_pos)]
            have hpi : |α i - β i| ≤ ‖α - β‖ := norm_le_pi_norm (α - β) i
            have hden : (N : ℝ) * δmin ≤ (N : ℝ) * gx :=
              mul_le_mul_of_nonneg_left hgx_ge (Nat.cast_nonneg N)
            calc |α i - β i| * L / ((N : ℝ) * gx)
                ≤ ‖α - β‖ * L / ((N : ℝ) * δmin) :=
                  div_le_div₀ (mul_nonneg (norm_nonneg _) hL.le)
                    (mul_le_mul_of_nonneg_right hpi hL.le)
                    (mul_pos (Nat.cast_pos.mpr hN) hδ_pos) hden
              _ = ‖α - β‖ * (L / ((N : ℝ) * δmin)) := by ring
          have hgap_le : |gy - gx| ≤ 2 * ‖f τ‖ := by
            have hswap : gy - gx =
                -((x τ i.succ - y τ i.succ) - (x τ i.castSucc - y τ i.castSucc)) := by
              dsimp only [gx, gy]
              ring
            calc |gy - gx| = |(x τ i.succ - y τ i.succ) - (x τ i.castSucc - y τ i.castSucc)| := by
                  rw [hswap, abs_neg]
              _ ≤ |x τ i.succ - y τ i.succ| + |x τ i.castSucc - y τ i.castSucc| := abs_sub _ _
              _ ≤ ‖f τ‖ + ‖f τ‖ :=
                  add_le_add (norm_le_pi_norm (f τ) i.succ) (norm_le_pi_norm (f τ) i.castSucc)
              _ = 2 * ‖f τ‖ := by ring
          have hterm2 : |β i * L * (gy - gx) / ((N : ℝ) * gx * gy)| ≤
              (2 * b * L / ((N : ℝ) * δmin ^ 2)) * ‖f τ‖ := by
            rw [abs_div, abs_mul, abs_mul, abs_of_pos (hβ_pos i), abs_of_pos hL,
              abs_of_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hN) hgx_pos) hgy_pos)]
            have hsq : δmin ^ 2 ≤ gx * gy := by
              rw [sq]
              exact mul_le_mul hgx_ge hgy_ge hδ_pos.le hgx_pos.le
            have hden : (N : ℝ) * δmin ^ 2 ≤ (N : ℝ) * gx * gy := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg N)
            have hnum : β i * L * |gy - gx| ≤ b * L * (2 * ‖f τ‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hβ i).2 hL.le) hgap_le (abs_nonneg _)
                (mul_nonneg hb_pos.le hL.le)
            have hnum_nn : 0 ≤ b * L * (2 * ‖f τ‖) :=
              mul_nonneg (mul_nonneg hb_pos.le hL.le) (mul_nonneg zero_le_two (norm_nonneg _))
            calc β i * L * |gy - gx| / ((N : ℝ) * gx * gy)
                ≤ b * L * (2 * ‖f τ‖) / ((N : ℝ) * δmin ^ 2) :=
                  div_le_div₀ hnum_nn hnum
                    (mul_pos (Nat.cast_pos.mpr hN) (sq_pos_of_pos hδ_pos)) hden
              _ = (2 * b * L / ((N : ℝ) * δmin ^ 2)) * ‖f τ‖ := by ring
          have hnorm_diff : |discreteDensity L N α (x τ) i - discreteDensity L N β (y τ) i| ≤
              (2 * b * L / ((N : ℝ) * δmin ^ 2)) * ‖f τ‖ +
                ‖α - β‖ * (L / ((N : ℝ) * δmin)) := by
            rw [hdiff_eq]
            exact (abs_add_le _ _).trans (by linarith [hterm1, hterm2])
          have hv_eq : |v (α i * L / ((N : ℝ) * (x τ i.succ - x τ i.castSucc))) -
              v (β i * L / ((N : ℝ) * (y τ i.succ - y τ i.castSucc)))| =
              |v (discreteDensity L N α (x τ) i) - v (discreteDensity L N β (y τ) i)| := by
            simp only [discreteDensity_apply]
          calc |v (α i * L / ((N : ℝ) * (x τ i.succ - x τ i.castSucc))) -
                  v (β i * L / ((N : ℝ) * (y τ i.succ - y τ i.castSucc)))|
              = |v (discreteDensity L N α (x τ) i) - v (discreteDensity L N β (y τ) i)| := hv_eq
            _ ≤ (Kv : ℝ) * |discreteDensity L N α (x τ) i - discreteDensity L N β (y τ) i| := hv_lip
            _ ≤ (Kv : ℝ) * ((2 * b * L / ((N : ℝ) * δmin ^ 2)) * ‖f τ‖ +
                  ‖α - β‖ * (L / ((N : ℝ) * δmin))) :=
                mul_le_mul_of_nonneg_left hnorm_diff Kv.coe_nonneg
            _ = Kx * ‖f τ‖ + Kα * ‖α - β‖ := by
                dsimp only [Kx, Kα]
                ring
        · change |field α (x τ) j - field β (y τ) j| ≤ Kx * ‖f τ‖ + Kα * ‖α - β‖
          dsimp only [field]
          rw [dite_eq_right hj, dite_eq_right hj, sub_self, abs_zero]
          exact hrhs_nn
      have hgronwall := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (a := 0) (b := t) (t₀ := 0)
        (δ := 0) (K := Kx) (ε := Kα * ‖α - β‖) ⟨le_rfl, ht⟩ hf_cont hf_deriv hf_init hf_bound
        t ⟨ht, le_rfl⟩
      rw [sub_zero, abs_of_nonneg ht] at hgronwall
      have hgron_exp := TauCeti.gronwallBound_zero_le_mul_exp (x := t) hKx_nn
        (mul_nonneg hKα_nn (norm_nonneg (α - β)))
      have hdist : dist (x t) (y t) = ‖f t‖ := dist_eq_norm _ _
      rw [hdist]
      calc ‖f t‖ ≤ _root_.gronwallBound 0 Kx (Kα * ‖α - β‖) t := hgronwall
        _ ≤ Kα * ‖α - β‖ * t * Real.exp (Kx * t) := hgron_exp
        _ = Lip * dist α β := by
            rw [dist_eq_norm]
            dsimp only [Lip]
            ring

/-- Continuity of `probeTraj v vMax L N · x₀ t` in the parameter vector `α` on any positive
compact box `{α | ∀ i, α i ∈ Set.Icc a b}` (`0 < a`, `0 ≤ t`). -/
theorem continuousOn_probeTraj_alpha {n : ℕ} {v : ℝ → ℝ} {vMax L : ℝ} {N : ℕ}
    {x₀ : Fin (n + 1) → ℝ} {a b t : ℝ}
    (hv : IsVelocityAdmissible v vMax) (hL : 0 < L) (hN : 0 < N)
    (hx₀ : StrictMono x₀) (ha : 0 < a) (ht : 0 ≤ t) :
    ContinuousOn (fun α : Fin n → ℝ ↦ probeTraj v vMax L N α x₀ t)
      {α | ∀ i, α i ∈ Set.Icc a b} := by
  obtain ⟨K, hK⟩ := lipschitzOnWith_probeTraj_alpha hv hL hN hx₀ ha ht
  exact hK.continuousOn

/-- Continuity of the final-position matching objective `finalPosObjective` in `α` on any
positive compact box `{α | ∀ i, α i ∈ Set.Icc a b}` (`0 < a`, `0 ≤ T`). -/
theorem continuousOn_finalPosObjective {n : ℕ} {v : ℝ → ℝ} {vMax L T : ℝ} {N : ℕ}
    {x₀ : Fin (n + 1) → ℝ} {yBar : Fin n → ℝ} {a b : ℝ}
    (hv : IsVelocityAdmissible v vMax) (hL : 0 < L) (hN : 0 < N)
    (hx₀ : StrictMono x₀) (ha : 0 < a) (hT : 0 ≤ T) :
    ContinuousOn (finalPosObjective v vMax L T N x₀ yBar) {α | ∀ i, α i ∈ Set.Icc a b} := by
  have htraj := continuousOn_probeTraj_alpha (n := n) (x₀ := x₀) (a := a) (b := b)
    hv hL hN hx₀ ha hT
  refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦ ?_)
  exact (((continuous_apply i.castSucc).comp_continuousOn htraj).sub continuousOn_const).pow 2

/-- Existence of a global minimizer `αStar ∈ feasibleAlphaSet L N x₀ y₀` for the ODE-constrained
optimization problem minimizing `finalPosObjective v vMax L T N x₀ yBar` over
`feasibleAlphaSet L N x₀ y₀`. -/
theorem exists_minimizer_finalPosObjective {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ} {vMax L T : ℝ}
    {N : ℕ} {x₀ y₀ : Fin (n + 1) → ℝ} {yBar : Fin n → ℝ}
    (hv : IsVelocityAdmissible v vMax) (hL : 0 < L) (hN : 0 < N) (hT : 0 ≤ T)
    (hx₀ : StrictMono x₀) (hne : (feasibleAlphaSet L N x₀ y₀).Nonempty) :
    ∃ αStar ∈ feasibleAlphaSet L N x₀ y₀,
      ∀ α ∈ feasibleAlphaSet L N x₀ y₀,
        finalPosObjective v vMax L T N x₀ yBar αStar ≤
          finalPosObjective v vMax L T N x₀ yBar α := by
  let b : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (feasibleUpperBound L N x₀ y₀)
  have hsub : feasibleAlphaSet L N x₀ y₀ ⊆ {α : Fin n → ℝ | ∀ i, α i ∈ Set.Icc (1 : ℝ) b} := by
    intro α hα i
    exact ⟨(hα.1 i).1, (hα.1 i).2.trans (Finset.le_sup' (feasibleUpperBound L N x₀ y₀)
      (Finset.mem_univ i))⟩
  have hcont : ContinuousOn (finalPosObjective v vMax L T N x₀ yBar)
      (feasibleAlphaSet L N x₀ y₀) :=
    (continuousOn_finalPosObjective hv hL hN hx₀ zero_lt_one hT).mono hsub
  obtain ⟨αStar, hmem, hmin⟩ := (isCompact_feasibleAlphaSet L N x₀ y₀).exists_isMinOn hne hcont
  exact ⟨αStar, hmem, fun α hα ↦ hmin hα⟩

/-- Active non-degenerate witness for the ODE-constrained optimization problem (`n = 2`, `N = 4`,
`L = 2`, `x₀ = ![0, 1, 3]`, `v r = 1 - r`, `vMax = 1`, `T = 1`, `αStar = ![3 / 2, 5 / 2]`):
verifies feasibility, exact objective minimum `0`, and existence via
`exists_minimizer_finalPosObjective`. -/
theorem finalPosObjective_minimizer_witness :
    let v : ℝ → ℝ := fun r ↦ 1 - r
    let x₀ : Fin 3 → ℝ := ![0, 1, 3]
    let αStar : Fin 2 → ℝ := ![3 / 2, 5 / 2]
    let y₀ : Fin 3 → ℝ := probeTraj v 1 2 4 αStar x₀ 1
    let yBar : Fin 2 → ℝ := fun i ↦ y₀ i.castSucc
    αStar ∈ feasibleAlphaSet (n := 2) 2 4 x₀ y₀ ∧
      finalPosObjective v 1 2 1 4 x₀ yBar αStar = 0 ∧
      (∀ α ∈ feasibleAlphaSet (n := 2) 2 4 x₀ y₀,
        finalPosObjective v 1 2 1 4 x₀ yBar αStar ≤
          finalPosObjective v 1 2 1 4 x₀ yBar α) := by
  intro v x₀ αStar y₀ yBar
  have hfeas : αStar ∈ feasibleAlphaSet (n := 2) 2 4 x₀ y₀ :=
    (probeTraj_nondegenerate_witness (t := 1) ⟨zero_le_one, le_rfl⟩ 0).2.2.1
  have hobj : finalPosObjective v 1 2 1 4 x₀ yBar αStar = 0 := by
    simp [yBar, y₀]
  refine ⟨hfeas, hobj, fun α _ ↦ ?_⟩
  rw [hobj]
  exact finalPosObjective_nonneg v 1 2 1 4 x₀ yBar α

end Optimization

/-! ### Sections 4.2–4.4: ResNet Learning Architecture, Training Loss, and Test ODE -/

section LearningAndTestODE

/-- Single explicit-Euler residual network block at time `t` with step size `Δt`, updating the
probe follower coordinates via `invVelocity v (W_α * x + b_α(t))` and advancing the leader at
speed `vMax`. -/
@[expose]
def resnetStep {n : ℕ} (v : ℝ → ℝ) (vMax L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (xBarN Δt t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun j ↦
    if hj : j.val < n then
      let i : Fin n := ⟨j.val, hj⟩
      x j + Δt * invVelocity v
        ((interactionMatrix L N α *ᵥ (fun m : Fin n ↦ x m.castSucc) +
          forcingVector vMax L N α xBarN t) i)
    else
      x j + Δt * vMax

/-- Definitional formula for `resnetStep`. -/
theorem resnetStep_def {n : ℕ} (v : ℝ → ℝ) (vMax L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (xBarN Δt t : ℝ) (x : Fin (n + 1) → ℝ) :
    resnetStep v vMax L N α xBarN Δt t x =
      fun j ↦
        if hj : j.val < n then
          let i : Fin n := ⟨j.val, hj⟩
          x j + Δt * invVelocity v
            ((interactionMatrix L N α *ᵥ (fun m : Fin n ↦ x m.castSucc) +
              forcingVector vMax L N α xBarN t) i)
        else
          x j + Δt * vMax := rfl

/-- Leader coordinate update under `resnetStep`. -/
@[simp, grind =]
theorem resnetStep_last {n : ℕ} (v : ℝ → ℝ) (vMax L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (xBarN Δt t : ℝ) (x : Fin (n + 1) → ℝ) :
    resnetStep v vMax L N α xBarN Δt t x ⟨n, Nat.lt_succ_self n⟩ =
      x ⟨n, Nat.lt_succ_self n⟩ + Δt * vMax := by
  dsimp only [resnetStep]
  exact dite_eq_right (Nat.lt_irrefl n)

/-- Follower coordinate update under `resnetStep`. -/
@[simp, grind =]
theorem resnetStep_castSucc {n : ℕ} (v : ℝ → ℝ) (vMax L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (xBarN Δt t : ℝ) (x : Fin (n + 1) → ℝ) (i : Fin n) :
    resnetStep v vMax L N α xBarN Δt t x i.castSucc =
      x i.castSucc + Δt * invVelocity v
        ((interactionMatrix L N α *ᵥ (fun m : Fin n ↦ x m.castSucc) +
          forcingVector vMax L N α xBarN t) i) := by
  dsimp only [resnetStep]
  have hi : (i.castSucc : Fin (n + 1)).val < n := by simp [Fin.val_castSucc]
  rw [dite_eq_left hi]
  have hieq : (⟨(i.castSucc : Fin (n + 1)).val, hi⟩ : Fin n) = i :=
    Fin.ext (Fin.val_castSucc i)
  rw [hieq]

/-- When the leader coordinate of `x` equals `leaderTrajectory vMax xBarN t`, the follower update
in `resnetStep` agrees with the explicit Euler step of the discrete-density FtL ODE. -/
theorem resnetStep_castSucc_eq_discreteDensity {n : ℕ} (v : ℝ → ℝ) (vMax L : ℝ) (N : ℕ)
    (α : Fin n → ℝ) (xBarN Δt t : ℝ) (x : Fin (n + 1) → ℝ)
    (hxN : x ⟨n, Nat.lt_succ_self n⟩ = leaderTrajectory vMax xBarN t) (i : Fin n) :
    resnetStep v vMax L N α xBarN Δt t x i.castSucc =
      x i.castSucc + Δt * v (discreteDensity L N α x i) := by
  rw [resnetStep_castSucc, invVelocity_interactionMatrix_mulVec_add_forcingVector v vMax L N α
    xBarN t x hxN i, discreteDensity_apply]

/-- `k`-step residual network rollout starting from initial probe positions `x₀` with fixed
time step `Δt`. -/
@[expose]
def resnetRollout {n : ℕ} (v : ℝ → ℝ) (vMax L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) (Δt : ℝ) : ℕ → Fin (n + 1) → ℝ
  | 0 => x₀
  | k + 1 =>
    resnetStep v vMax L N α (x₀ ⟨n, Nat.lt_succ_self n⟩) Δt ((k : ℝ) * Δt)
      (resnetRollout v vMax L N α x₀ Δt k)

/-- Step-`0` identity for `resnetRollout`. -/
@[simp, grind =]
theorem resnetRollout_zero {n : ℕ} (v : ℝ → ℝ) (vMax L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) (Δt : ℝ) :
    resnetRollout v vMax L N α x₀ Δt 0 = x₀ := rfl

/-- Recursive step identity for `resnetRollout`. -/
@[simp, grind =]
theorem resnetRollout_succ {n : ℕ} (v : ℝ → ℝ) (vMax L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) (Δt : ℝ) (k : ℕ) :
    resnetRollout v vMax L N α x₀ Δt (k + 1) =
      resnetStep v vMax L N α (x₀ ⟨n, Nat.lt_succ_self n⟩) Δt ((k : ℝ) * Δt)
        (resnetRollout v vMax L N α x₀ Δt k) := rfl

/-- Exact leader position after `k` steps of `resnetRollout`: `x₀ n + k * Δt * vMax`. -/
theorem resnetRollout_leader_eq {n : ℕ} (v : ℝ → ℝ) (vMax L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) (Δt : ℝ) (k : ℕ) :
    resnetRollout v vMax L N α x₀ Δt k ⟨n, Nat.lt_succ_self n⟩ =
      x₀ ⟨n, Nat.lt_succ_self n⟩ + (k : ℝ) * Δt * vMax := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [resnetRollout_succ, resnetStep_last, ih]
    push_cast
    ring

/-- Explicit Euler follower step along `resnetRollout` expressed directly in terms of
`discreteDensity`. -/
theorem resnetRollout_succ_castSucc {n : ℕ} (v : ℝ → ℝ) (vMax L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) (Δt : ℝ) (k : ℕ) (i : Fin n) :
    let xk := resnetRollout v vMax L N α x₀ Δt k
    resnetRollout v vMax L N α x₀ Δt (k + 1) i.castSucc =
      xk i.castSucc + Δt * v (discreteDensity L N α xk i) := by
  intro xk
  have hxN : xk ⟨n, Nat.lt_succ_self n⟩ =
      leaderTrajectory vMax (x₀ ⟨n, Nat.lt_succ_self n⟩) ((k : ℝ) * Δt) := by
    change resnetRollout v vMax L N α x₀ Δt k ⟨n, Nat.lt_succ_self n⟩ = _
    rw [resnetRollout_leader_eq]
    dsimp only [leaderTrajectory]
    ring
  exact resnetStep_castSucc_eq_discreteDensity v vMax L N α
    (x₀ ⟨n, Nat.lt_succ_self n⟩) Δt ((k : ℝ) * Δt) xk hxN i

/-- Training loss `L^{train}(x_T, yBar) = (1 / n) * ∑_{j=0}^{n} (x_T j - yBar j)^2`. -/
@[expose]
def trainLoss {n : ℕ} (xT yBar : Fin (n + 1) → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j : Fin (n + 1), (xT j - yBar j) ^ 2

/-- Definitional formula for `trainLoss`. -/
theorem trainLoss_def {n : ℕ} (xT yBar : Fin (n + 1) → ℝ) :
    trainLoss xT yBar = (1 / (n : ℝ)) * ∑ j : Fin (n + 1), (xT j - yBar j) ^ 2 := rfl

@[simp, grind =]
theorem trainLoss_apply {n : ℕ} (xT yBar : Fin (n + 1) → ℝ) :
    trainLoss xT yBar = (1 / (n : ℝ)) * ∑ j : Fin (n + 1), (xT j - yBar j) ^ 2 := rfl

/-- Nonnegativity of `trainLoss`. -/
theorem trainLoss_nonneg {n : ℕ} (xT yBar : Fin (n + 1) → ℝ) :
    0 ≤ trainLoss xT yBar := by
  rw [trainLoss_def]
  exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `0 < n`, `trainLoss xT yBar = 0` if and only if `xT = yBar`. -/
theorem trainLoss_eq_zero_iff {n : ℕ} (hn : 0 < n) (xT yBar : Fin (n + 1) → ℝ) :
    trainLoss xT yBar = 0 ↔ xT = yBar := by
  have hn_pos : (0 : ℝ) < (1 / (n : ℝ)) := div_pos zero_lt_one (Nat.cast_pos.mpr hn)
  rw [trainLoss_def, mul_eq_zero, or_iff_right hn_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h
    ext j
    have hj := sq_eq_zero_iff.mp (h j (Finset.mem_univ j))
    exact sub_eq_zero.mp hj
  · intro h j _
    simp [h]

/-- Exact relationship between `trainLoss` of `probeTraj` and `finalPosObjective`. -/
theorem trainLoss_probeTraj_eq {n : ℕ} (hn : 0 < n) (v : ℝ → ℝ) (vMax L T : ℝ) (N : ℕ)
    (α : Fin n → ℝ) (x₀ yBar : Fin (n + 1) → ℝ) :
    (n : ℝ) * trainLoss (probeTraj v vMax L N α x₀ T) yBar =
      2 * finalPosObjective v vMax L T N x₀ (fun i ↦ yBar i.castSucc) α +
        (x₀ ⟨n, Nat.lt_succ_self n⟩ + vMax * T - yBar ⟨n, Nat.lt_succ_self n⟩) ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hlast : Fin.last n = ⟨n, Nat.lt_succ_self n⟩ := rfl
  rw [trainLoss_def, finalPosObjective_def, ← mul_assoc, mul_one_div_cancel hn_ne, one_mul,
    Fin.sum_univ_castSucc, hlast, probeTraj_leader_eq]
  have h2 : 2 * ((1 / 2 : ℝ) *
      ∑ i : Fin n, (probeTraj v vMax L N α x₀ T i.castSucc - yBar i.castSucc) ^ 2) =
      ∑ i : Fin n, (probeTraj v vMax L N α x₀ T i.castSucc - yBar i.castSucc) ^ 2 := by
    ring
  rw [h2]

/-- Right spatial limit `ρ(t, z⁺) = lim_{y → z, y > z} ρ(t, y)` of a spacetime density `ρ`. -/
@[expose]
def rightLimitDensity (ρ : ℝ → ℝ → ℝ) (t z : ℝ) : ℝ :=
  Function.rightLim (ρ t) z

/-- Definitional formula for `rightLimitDensity`. -/
theorem rightLimitDensity_def (ρ : ℝ → ℝ → ℝ) (t z : ℝ) :
    rightLimitDensity ρ t z = Function.rightLim (ρ t) z := rfl

/-- Right spatial limit `ρ^N(t, z⁺)` of the piecewise-constant Eulerian discrete density
associated to `α` and probe trajectory `x`. -/
@[expose]
def testRightLimitDensity {n : ℕ} (L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x : ℝ → Fin (n + 1) → ℝ) (t z : ℝ) : ℝ :=
  rightLimitDensity (fun s y ↦ eulerianDensity L N α (x s) y) t z

/-- Definitional formula for `testRightLimitDensity`. -/
theorem testRightLimitDensity_def {n : ℕ} (L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (x : ℝ → Fin (n + 1) → ℝ) (t z : ℝ) :
    testRightLimitDensity L N α x t z =
      Function.rightLim (eulerianDensity L N α (x t)) z := rfl

/-- Inside any probe segment `[x_i(t), x_{i+1}(t))` of a monotone configuration `x t`,
`testRightLimitDensity` equals `discreteDensity L N α (x t) i`. -/
theorem testRightLimitDensity_eq_discreteDensity {n : ℕ} {L : ℝ} {N : ℕ}
    {α : Fin n → ℝ} {x : ℝ → Fin (n + 1) → ℝ} {t z : ℝ} {i : Fin n}
    (hx : Monotone (x t)) (hz : z ∈ Set.Ico (x t i.castSucc) (x t i.succ)) :
    testRightLimitDensity L N α x t z = discreteDensity L N α (x t) i := by
  rw [testRightLimitDensity_def]
  refine rightLim_eq_of_tendsto ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hz.2] with y hy
  have hy_mem : y ∈ Set.Ico (x t i.castSucc) (x t i.succ) := ⟨hz.1.trans hy.1.le, hy.2⟩
  symm
  rw [eulerianDensity_def, discreteDensity_def]
  exact FollowTheLeader.ftlEulerianDensity_eq_of_mem_Ico hx hy_mem

/-- Outside `[x_0(t), x_n(t))` of a monotone configuration `x t`, `testRightLimitDensity`
vanishes. -/
theorem testRightLimitDensity_eq_zero_of_notMem_Ico {n : ℕ} {L : ℝ} {N : ℕ}
    {α : Fin n → ℝ} {x : ℝ → Fin (n + 1) → ℝ} {t z : ℝ}
    (hx : Monotone (x t)) (hz : z ∉ Set.Ico (x t 0) (x t ⟨n, Nat.lt_succ_self n⟩)) :
    testRightLimitDensity L N α x t z = 0 := by
  rw [testRightLimitDensity_def]
  refine rightLim_eq_of_tendsto ?_
  refine tendsto_const_nhds.congr' ?_
  have hcases : z < x t 0 ∨ x t ⟨n, Nat.lt_succ_self n⟩ ≤ z := by
    by_contra hnot
    push Not at hnot
    exact hz hnot
  rcases hcases with hlt | hge
  · filter_upwards [Ioo_mem_nhdsGT hlt] with y hy
    symm
    rw [eulerianDensity_def]
    exact FollowTheLeader.ftlEulerianDensity_eq_zero_of_notMem_Ico hx fun hm ↦
      hy.2.not_ge hm.1
  · filter_upwards [self_mem_nhdsWithin] with y hy
    symm
    rw [eulerianDensity_def]
    exact FollowTheLeader.ftlEulerianDensity_eq_zero_of_notMem_Ico hx fun hm ↦
      hm.2.not_gt (hge.trans_lt hy)

/-- Test ODE solution predicate on `[0, T]`: test trajectories `xTest : ℝ → Fin (nTest + 1) → ℝ`
starting at `xTest₀` evolve according to `x'_i(t) = v(ρ^N(t, x_i(t)^+))` in the reconstructed
Eulerian discrete density field generated by `(L, N, α, xTrain)`. -/
@[expose]
def IsTestODESolutionOn {n nTest : ℕ} (v : ℝ → ℝ) (L T : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (xTrain : ℝ → Fin (n + 1) → ℝ) (xTest₀ : Fin (nTest + 1) → ℝ)
    (xTest : ℝ → Fin (nTest + 1) → ℝ) : Prop :=
  ContinuousOn xTest (Set.Icc 0 T) ∧ xTest 0 = xTest₀ ∧
    ∀ t ∈ Set.Ioc 0 T, ∀ i : Fin (nTest + 1),
      HasDerivAt (fun τ ↦ xTest τ i)
        (v (testRightLimitDensity L N α xTrain t (xTest t i))) t

/-- Definitional formula for `IsTestODESolutionOn`. -/
theorem isTestODESolutionOn_def {n nTest : ℕ} (v : ℝ → ℝ) (L T : ℝ) (N : ℕ)
    (α : Fin n → ℝ) (xTrain : ℝ → Fin (n + 1) → ℝ) (xTest₀ : Fin (nTest + 1) → ℝ)
    (xTest : ℝ → Fin (nTest + 1) → ℝ) :
    IsTestODESolutionOn v L T N α xTrain xTest₀ xTest =
      (ContinuousOn xTest (Set.Icc 0 T) ∧ xTest 0 = xTest₀ ∧
        ∀ t ∈ Set.Ioc 0 T, ∀ i : Fin (nTest + 1),
          HasDerivAt (fun τ ↦ xTest τ i)
            (v (testRightLimitDensity L N α xTrain t (xTest t i))) t) := rfl

@[simp, grind =]
theorem isTestODESolutionOn_iff {n nTest : ℕ} (v : ℝ → ℝ) (L T : ℝ) (N : ℕ)
    (α : Fin n → ℝ) (xTrain : ℝ → Fin (n + 1) → ℝ) (xTest₀ : Fin (nTest + 1) → ℝ)
    (xTest : ℝ → Fin (nTest + 1) → ℝ) :
    IsTestODESolutionOn v L T N α xTrain xTest₀ xTest ↔
      ContinuousOn xTest (Set.Icc 0 T) ∧ xTest 0 = xTest₀ ∧
        ∀ t ∈ Set.Ioc 0 T, ∀ i : Fin (nTest + 1),
          HasDerivAt (fun τ ↦ xTest τ i)
            (v (testRightLimitDensity L N α xTrain t (xTest t i))) t := Iff.rfl

/-- Consistency with training dynamics: any selection `idx : Fin (nTest + 1) → Fin (n + 1)` of
probe trajectories along `probeTraj v vMax L N α x₀` solves the test ODE system in its own
reconstructed Eulerian density field `ρ^N`. -/
theorem isTestODESolutionOn_probeTraj_comp {n nTest : ℕ} {v : ℝ → ℝ} {vMax L : ℝ} (T : ℝ)
    {N : ℕ} {α : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsVelocityAdmissible v vMax) (hL : 0 < L) (hN : 0 < N)
    (hα : ∀ i, 0 < α i) (hx₀ : StrictMono x₀) (idx : Fin (nTest + 1) → Fin (n + 1)) :
    let xTrain := probeTraj v vMax L N α x₀
    IsTestODESolutionOn v L T N α xTrain (fun i ↦ x₀ (idx i)) (fun t i ↦ xTrain t (idx i)) := by
  intro xTrain
  have hsol := probeTraj_isProbeFtLSolutionOn T hv hL hN hα hx₀
  refine ⟨?_, ?_, fun t ht k ↦ ?_⟩
  · exact continuousOn_pi.mpr fun k ↦
      (continuous_apply (idx k)).comp_continuousOn hsol.1
  · ext k
    simp [xTrain, probeTraj_zero]
  · have hstrict : StrictMono (xTrain t) := hsol.2.2.1 t ⟨ht.1.le, ht.2⟩
    have hder := hsol.2.2.2 t ht
    have hval : ∀ m : Fin (n + 1),
        HasDerivAt (fun τ ↦ xTrain τ m)
          (v (testRightLimitDensity L N α xTrain t (xTrain t m))) t := by
      intro m
      refine Fin.lastCases ?_ (fun i ↦ ?_) m
      · have heq_last : Fin.last n = ⟨n, Nat.lt_succ_self n⟩ := rfl
        have hnot : xTrain t ⟨n, Nat.lt_succ_self n⟩ ∉
            Set.Ico (xTrain t 0) (xTrain t ⟨n, Nat.lt_succ_self n⟩) := fun h ↦ h.2.false
        have hrho : testRightLimitDensity L N α xTrain t (xTrain t ⟨n, Nat.lt_succ_self n⟩) =
            0 :=
          testRightLimitDensity_eq_zero_of_notMem_Ico hstrict.monotone hnot
        rw [heq_last, hrho, hv.2.2]
        exact hder.1
      · have hmem : xTrain t i.castSucc ∈ Set.Ico (xTrain t i.castSucc) (xTrain t i.succ) :=
          ⟨le_rfl, hstrict i.castSucc_lt_succ⟩
        have hrho : testRightLimitDensity L N α xTrain t (xTrain t i.castSucc) =
            discreteDensity L N α (xTrain t) i :=
          testRightLimitDensity_eq_discreteDensity hstrict.monotone hmem
        rw [hrho, discreteDensity_apply]
        exact hder.2 i
    exact hval (idx k)

/-- Special case `idx = id`: `probeTraj` itself solves the test ODE system `IsTestODESolutionOn`
with respect to its own reconstructed Eulerian density `ρ^N`. -/
theorem isTestODESolutionOn_probeTraj {n : ℕ} {v : ℝ → ℝ} {vMax L : ℝ} (T : ℝ)
    {N : ℕ} {α : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsVelocityAdmissible v vMax) (hL : 0 < L) (hN : 0 < N)
    (hα : ∀ i, 0 < α i) (hx₀ : StrictMono x₀) :
    let xTrain := probeTraj v vMax L N α x₀
    IsTestODESolutionOn v L T N α xTrain x₀ xTrain :=
  isTestODESolutionOn_probeTraj_comp T hv hL hN hα hx₀ id

/-- Testing loss `L^{test}(x_T, yBar) = (1 / nTest) * ∑_{j=0}^{nTest} (x_T j - yBar j)^2`. -/
@[expose]
def testLoss {nTest : ℕ} (xT yBar : Fin (nTest + 1) → ℝ) : ℝ :=
  (1 / (nTest : ℝ)) * ∑ j : Fin (nTest + 1), (xT j - yBar j) ^ 2

/-- Definitional formula for `testLoss`. -/
theorem testLoss_def {nTest : ℕ} (xT yBar : Fin (nTest + 1) → ℝ) :
    testLoss xT yBar = (1 / (nTest : ℝ)) * ∑ j : Fin (nTest + 1), (xT j - yBar j) ^ 2 := rfl

@[simp, grind =]
theorem testLoss_apply {nTest : ℕ} (xT yBar : Fin (nTest + 1) → ℝ) :
    testLoss xT yBar = (1 / (nTest : ℝ)) * ∑ j : Fin (nTest + 1), (xT j - yBar j) ^ 2 := rfl

/-- Nonnegativity of `testLoss`. -/
theorem testLoss_nonneg {nTest : ℕ} (xT yBar : Fin (nTest + 1) → ℝ) :
    0 ≤ testLoss xT yBar := by
  rw [testLoss_def]
  exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg nTest))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `0 < nTest`, `testLoss xT yBar = 0` if and only if `xT = yBar`. -/
theorem testLoss_eq_zero_iff {nTest : ℕ} (hn : 0 < nTest) (xT yBar : Fin (nTest + 1) → ℝ) :
    testLoss xT yBar = 0 ↔ xT = yBar := by
  have hn_pos : (0 : ℝ) < (1 / (nTest : ℝ)) := div_pos zero_lt_one (Nat.cast_pos.mpr hn)
  rw [testLoss_def, mul_eq_zero, or_iff_right hn_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h
    ext j
    have hj := sq_eq_zero_iff.mp (h j (Finset.mem_univ j))
    exact sub_eq_zero.mp hj
  · intro h j _
    simp [h]

/-- Active witness for the ResNet rollout, training loss, right-limit density, and test ODE
pipeline (`n = 2`, `nTest = 1`, `N = 4`, `L = 2`, `x₀ = ![0, 1, 3]`, `α = ![3 / 2, 5 / 2]`,
`v r = 1 - r`, `vMax = 1`): verifies exact leader tracking across `k = 4` ResNet steps with
`Δt = 1 / 4`, cell-wise right-limit density evaluation, `IsTestODESolutionOn` for a sub-sampled
test fleet `![x₀ 0, x₀ 2]`, and zero test loss against the true positions at `T = 1`. -/
theorem resnet_and_testODE_nondegenerate_witness :
    let v : ℝ → ℝ := fun r ↦ 1 - r
    let x₀ : Fin 3 → ℝ := ![0, 1, 3]
    let α : Fin 2 → ℝ := ![3 / 2, 5 / 2]
    let xTrain := probeTraj v 1 2 4 α x₀
    let idx : Fin 2 → Fin 3 := ![0, 2]
    resnetRollout v 1 2 4 α x₀ (1 / 4) 4 2 = 4 ∧
      testRightLimitDensity 2 4 α xTrain 0 (1 / 2) = 3 / 4 ∧
      IsTestODESolutionOn v 2 1 4 α xTrain (fun i ↦ x₀ (idx i)) (fun t i ↦ xTrain t (idx i)) ∧
      testLoss (fun i ↦ xTrain 1 (idx i)) (fun i ↦ xTrain 1 (idx i)) = 0 := by
  intro v x₀ α xTrain idx
  have hv : IsVelocityAdmissible v 1 := FollowTheLeader.isFtLVelocity_one_sub
  have hx₀ : StrictMono x₀ := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    fin_cases j <;> norm_num [x₀]
  have hα_pos : ∀ j : Fin 2, 0 < α j := fun j ↦ by fin_cases j <;> norm_num [α]
  have hlead : resnetRollout v 1 2 4 α x₀ (1 / 4) 4 2 = 4 := by
    change resnetRollout v 1 2 4 α x₀ (1 / 4) 4 ⟨2, Nat.lt_succ_self 2⟩ = 4
    rw [resnetRollout_leader_eq]
    norm_num [x₀]
  have hlim : testRightLimitDensity 2 4 α xTrain 0 (1 / 2) = 3 / 4 := by
    have hmem : (1 / 2 : ℝ) ∈ Set.Ico (xTrain 0 (0 : Fin 2).castSucc)
        (xTrain 0 (0 : Fin 2).succ) := by
      dsimp only [xTrain]
      rw [probeTraj_zero]
      norm_num [x₀]
    rw [testRightLimitDensity_eq_discreteDensity
      (strictMono_probeTraj hv (by norm_num) (by decide) hα_pos hx₀ le_rfl).monotone hmem]
    rw [probeTraj_zero]
    norm_num [discreteDensity_apply, α, x₀]
  have htest := isTestODESolutionOn_probeTraj_comp (n := 2) (nTest := 1) (vMax := 1)
    (L := 2) (N := 4) 1 hv (by norm_num) (by decide) hα_pos hx₀ idx
  have hloss : testLoss (fun i ↦ xTrain 1 (idx i)) (fun i ↦ xTrain 1 (idx i)) = 0 :=
    (testLoss_eq_zero_iff (nTest := 1) (by decide) _ _).mpr rfl
  exact ⟨hlead, hlim, htest, hloss⟩

end LearningAndTestODE

end Papers.arxiv_2602_11336
