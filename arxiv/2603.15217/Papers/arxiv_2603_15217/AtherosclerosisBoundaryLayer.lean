module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleonora Agostinelli, Keith L. Chambers,
   Helen M. Byrne, Mohit P. Dalwadi, "A multiscale discrete-to-continuum framework for
   structured population models", arXiv:2603.15217 (v3), https://arxiv.org/abs/2603.15217.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2603_15217.AtherosclerosisSteady

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Section 5.2: Inner Boundary-Layer Width Definitions & `O(ε^{1/2})` Scaling Law

Formalization of Subsection 5.2 ("Numerical validation" in `\label{sec:example}`) of Agostinelli,
Chambers, Byrne, and Dalwadi (`arXiv:2603.15217v3`), establishing the discrete inner boundary-layer
width diagnostics and their asymptotic `ε^{1/2}` (`N^{-1/2}`) scaling law:

1. **Discrete peak, `98%` start, `2%` end, and boundary-layer width**: defines `discreteMax`,
   `discretePeakIndex`, the domain predicates `HasDiscreteBLStart` (`n < n_*` with
   `u_n ≤ 0.98 u^{\max}_{n_*}`) and `HasDiscreteBLEnd` (`n > n_*` with
   `u_n ≤ 0.02 u^{\max}_{n_*}`), the rightmost pre-peak index `discreteBLStart`
   (`\label{eq:start of BL analytical definition}`), the leftmost post-peak index `discreteBLEnd`
   (`\label{eq:end of BL analytical definition}`), and the width `discreteBLWidth`
   (`\label{eq:BL width}`), proving extremality specifications and positivity under
   `HasDiscreteBLStart` and `HasDiscreteBLEnd`.
2. **Asymptotic `O(N^{-1/2})` width scaling for unimodal inner boundary layers**: proves
   `discreteBLWidth_div_sqrt_tendsto_of_unimodal_inner`, showing that for any interior layer center
   `c ∈ (0, 1)`, positive amplitude sequence `A : ℕ → ℝ`, and continuous unimodal inner profile
   `Φ : ℝ → ℝ` with `98%` pre-peak coordinate `ξStart < ξPeak` and `2%` post-peak coordinate
   `ξEnd > ξPeak`, the sampled discrete profiles `n ↦ A N * Φ ((gridCoord N n - c) / √(N⁻¹))`
   eventually satisfy `HasDiscreteBLStart` and `HasDiscreteBLEnd` and satisfy
   `discreteBLWidth N (u N) / √(N⁻¹) → ξEnd - ξStart` as `N → ∞` (`\label{fig:BL_width_vs_eps}`).
3. **Closed-form stationary inner PDE instantiation & plateau-threshold width**: defines the exact
   zero-removal (`γ = 0`) Gaussian stationary inner solution `atheroGaussianInnerSteady`, proves it
   solves Section 4's `IsWavefrontInnerSol` and `IsCharacteristicInnerSol` in the coalesced
   steady-state region IN4 around `s_c = kf / (kf + kb)`
   (`isWavefrontInnerSol_atheroGaussianInnerSteady`,
   `isCharacteristicInnerSol_atheroGaussianInnerSteady`), instantiates
   `discreteBLWidth_div_sqrt_tendsto_of_unimodal_inner`
   (`discreteBLWidth_div_sqrt_tendsto_gaussian`), and proves the exact `98%`-to-`2%` continuum
   plateau transition width `atheroContinuumBLWidth` for `atheroCompositeSteady`
   (`atheroCompositeSteady_threshold_positions`).

## Main declarations

* Discrete boundary-layer width diagnostics: `discreteMax`, `discretePeakIndex`,
  `discretePeakIndex_attains`, `HasDiscreteBLStart`, `discreteBLStart`, `discreteBLStart_spec`,
  `HasDiscreteBLEnd`, `discreteBLEnd`, `discreteBLEnd_spec`, `discreteBLWidth`,
  `discreteBLWidth_pos`.
* Asymptotic `N^{-1/2}` scaling theorems: `discreteBLWidth_div_sqrt_tendsto_of_unimodal_inner`,
  `atheroGaussianInnerSteady`, `isWavefrontInnerSol_atheroGaussianInnerSteady`,
  `isCharacteristicInnerSol_atheroGaussianInnerSteady`,
  `discreteBLWidth_div_sqrt_tendsto_gaussian`, `atheroContinuumBLWidth`,
  `atheroCompositeSteady_threshold_positions`.

## Source correspondence

* `main.tex` (`arXiv:2603.15217v3`, Subsection 5.2,
  `\label{sec:example}`):
  - `\label{eq:start of BL analytical definition}`: `HasDiscreteBLStart`, `discreteBLStart`,
    `discreteBLStart_spec`.
  - `\label{eq:end of BL analytical definition}`: `HasDiscreteBLEnd`, `discreteBLEnd`,
    `discreteBLEnd_spec`.
  - `\label{eq:BL width}`, `\label{fig:BL_width_vs_eps}`,
    `\label{fig:distribution_with_BL_position}`: `discreteBLWidth`, `discreteBLWidth_pos`,
    `discreteBLWidth_div_sqrt_tendsto_of_unimodal_inner`, `atheroGaussianInnerSteady`,
    `isWavefrontInnerSol_atheroGaussianInnerSteady`,
    `isCharacteristicInnerSol_atheroGaussianInnerSteady`,
    `discreteBLWidth_div_sqrt_tendsto_gaussian`, `atheroContinuumBLWidth`,
    `atheroCompositeSteady_threshold_positions`.
-/

public section

namespace Papers.arxiv_2603_15217

open Filter Metric Real Set
open scoped Nat Topology

noncomputable section

/-! ## 1. Discrete Peak, `98%` Start, `2%` End, and Boundary-Layer Width -/

section DiscreteWidthDefs

/-- Maximum compartment value `u^{\max}_{n_*} := max_{n ∈ {0, …, N}} u n`. -/
def discreteMax (N : ℕ) (u : Fin (N + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty u

/-- Definitional expansion of `discreteMax`. -/
theorem discreteMax_def (N : ℕ) (u : Fin (N + 1) → ℝ) :
    discreteMax N u = Finset.univ.sup' Finset.univ_nonempty u := by rfl

/-- Evaluation of `discreteMax`. -/
@[simp, grind =]
theorem discreteMax_apply (N : ℕ) (u : Fin (N + 1) → ℝ) :
    discreteMax N u = Finset.univ.sup' Finset.univ_nonempty u := by rfl

/-- Upper-bound property `u n ≤ discreteMax N u` for every compartment `n`. -/
theorem le_discreteMax (N : ℕ) (u : Fin (N + 1) → ℝ) (n : Fin (N + 1)) :
    u n ≤ discreteMax N u := by
  rw [discreteMax_apply]
  exact Finset.le_sup' u (Finset.mem_univ n)

/-- Smallest compartment index `n_* : Fin (N + 1)` attaining `discreteMax N u`. -/
def discretePeakIndex (N : ℕ) (u : Fin (N + 1) → ℝ) : Fin (N + 1) :=
  (@Finset.filter (Fin (N + 1)) (fun n ↦ u n = discreteMax N u)
    (Classical.decPred _) Finset.univ).min'
    (let ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
    ⟨n, (@Finset.mem_filter (Fin (N + 1)) _ (Classical.decPred _) Finset.univ n).mpr
      ⟨Finset.mem_univ n, hn.symm⟩⟩)

/-- Definitional expansion of `discretePeakIndex`. -/
theorem discretePeakIndex_def (N : ℕ) (u : Fin (N + 1) → ℝ) : discretePeakIndex N u =
    (@Finset.filter (Fin (N + 1)) (fun n ↦ u n = discreteMax N u)
      (Classical.decPred _) Finset.univ).min'
      (let ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
      ⟨n, (@Finset.mem_filter (Fin (N + 1)) _ (Classical.decPred _) Finset.univ n).mpr
        ⟨Finset.mem_univ n, hn.symm.trans (discreteMax_def N u).symm⟩⟩) := by rfl

/-- `discretePeakIndex N u` attains `discreteMax N u`. -/
theorem discretePeakIndex_attains (N : ℕ) (u : Fin (N + 1) → ℝ) :
    u (discretePeakIndex N u) = discreteMax N u := by
  classical
  let S := (@Finset.filter (Fin (N + 1)) (fun n ↦ u n = discreteMax N u)
    (Classical.decPred _) Finset.univ)
  have hne : S.Nonempty := by
    obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
    exact ⟨n, (@Finset.mem_filter (Fin (N + 1)) _ (Classical.decPred _) Finset.univ n).mpr
      ⟨Finset.mem_univ n, hn.symm⟩⟩
  have hmem := Finset.min'_mem S hne
  exact ((@Finset.mem_filter (Fin (N + 1)) _ (Classical.decPred _) Finset.univ _).mp hmem).2

/-- Domain condition ensuring a pre-peak compartment `n < n_*` satisfies
`u n ≤ (49 / 50) * discreteMax N u` (`0.98 u^{\max}_{n_*}`). -/
def HasDiscreteBLStart (N : ℕ) (u : Fin (N + 1) → ℝ) : Prop :=
  ∃ n : Fin (N + 1),
    n.val < (discretePeakIndex N u).val ∧ u n ≤ 49 / 50 * discreteMax N u

/-- Definitional expansion of `HasDiscreteBLStart`. -/
theorem hasDiscreteBLStart_def (N : ℕ) (u : Fin (N + 1) → ℝ) :
    HasDiscreteBLStart N u =
      (∃ n : Fin (N + 1),
        n.val < (discretePeakIndex N u).val ∧ u n ≤ 49 / 50 * discreteMax N u) := by rfl

/-- Characterization of `HasDiscreteBLStart`. -/
@[simp, grind =]
theorem hasDiscreteBLStart_iff (N : ℕ) (u : Fin (N + 1) → ℝ) :
    HasDiscreteBLStart N u ↔
      ∃ n : Fin (N + 1),
        n.val < (discretePeakIndex N u).val ∧ u n ≤ 49 / 50 * discreteMax N u := by rfl

/-- Rightmost pre-peak compartment index `n_start < n_*` satisfying
`u_{n_start} ≤ (49 / 50) * u^{\max}_{n_*}` (`\label{eq:start of BL analytical definition}`),
defaulting to `0` outside `HasDiscreteBLStart N u`. -/
def discreteBLStart (N : ℕ) (u : Fin (N + 1) → ℝ) : ℕ :=
  let pL := fun n : Fin (N + 1) ↦
    n.val < (discretePeakIndex N u).val ∧ u n ≤ 49 / 50 * discreteMax N u
  let sL := @Finset.filter (Fin (N + 1)) pL (Classical.decPred pL) Finset.univ
  if hL : sL.Nonempty then (sL.max' hL).val else 0

/-- Definitional expansion of `discreteBLStart`. -/
theorem discreteBLStart_def (N : ℕ) (u : Fin (N + 1) → ℝ) : discreteBLStart N u =
    let pL := fun n : Fin (N + 1) ↦
      n.val < (discretePeakIndex N u).val ∧ u n ≤ 49 / 50 * discreteMax N u
    let sL := @Finset.filter (Fin (N + 1)) pL (Classical.decPred pL) Finset.univ
    if hL : sL.Nonempty then (sL.max' hL).val else 0 := by rfl

/-- Extremal specification of `discreteBLStart N u` under `HasDiscreteBLStart N u`: it is the
largest compartment index strictly left of `discretePeakIndex N u` where `u` is at most `98%` of
`discreteMax N u`. -/
theorem discreteBLStart_spec {N : ℕ} {u : Fin (N + 1) → ℝ} (h : HasDiscreteBLStart N u) :
    ∃ nStart : Fin (N + 1),
      nStart.val = discreteBLStart N u ∧
      nStart.val < (discretePeakIndex N u).val ∧
      u nStart ≤ 49 / 50 * discreteMax N u ∧
      ∀ m : Fin (N + 1), m.val < (discretePeakIndex N u).val →
        u m ≤ 49 / 50 * discreteMax N u → m.val ≤ discreteBLStart N u := by
  let pL := fun n : Fin (N + 1) ↦
    n.val < (discretePeakIndex N u).val ∧ u n ≤ 49 / 50 * discreteMax N u
  let sL := @Finset.filter (Fin (N + 1)) pL (Classical.decPred pL) Finset.univ
  obtain ⟨n₀, hn₀⟩ := (hasDiscreteBLStart_iff N u).mp h
  have hne : sL.Nonempty := ⟨n₀, (@Finset.mem_filter (Fin (N + 1)) pL (Classical.decPred pL)
    Finset.univ n₀).mpr ⟨Finset.mem_univ n₀, hn₀⟩⟩
  have hval : discreteBLStart N u = (sL.max' hne).val := by
    rw [discreteBLStart_def]; exact dite_eq_left hne
  have hmem := (@Finset.mem_filter (Fin (N + 1)) pL (Classical.decPred pL) Finset.univ
    (sL.max' hne)).mp (Finset.max'_mem sL hne)
  refine ⟨sL.max' hne, hval.symm, hmem.2.1, hmem.2.2, fun m hm1 hm2 ↦ ?_⟩
  rw [hval]
  exact Finset.le_max' sL m ((@Finset.mem_filter (Fin (N + 1)) pL (Classical.decPred pL)
    Finset.univ m).mpr ⟨Finset.mem_univ m, hm1, hm2⟩)

/-- Domain condition ensuring a post-peak compartment `n > n_*` satisfies
`u n ≤ (1 / 50) * discreteMax N u` (`0.02 u^{\max}_{n_*}`). -/
def HasDiscreteBLEnd (N : ℕ) (u : Fin (N + 1) → ℝ) : Prop :=
  ∃ n : Fin (N + 1),
    (discretePeakIndex N u).val < n.val ∧ u n ≤ 1 / 50 * discreteMax N u

/-- Definitional expansion of `HasDiscreteBLEnd`. -/
theorem hasDiscreteBLEnd_def (N : ℕ) (u : Fin (N + 1) → ℝ) :
    HasDiscreteBLEnd N u =
      (∃ n : Fin (N + 1),
        (discretePeakIndex N u).val < n.val ∧ u n ≤ 1 / 50 * discreteMax N u) := by rfl

/-- Characterization of `HasDiscreteBLEnd`. -/
@[simp, grind =]
theorem hasDiscreteBLEnd_iff (N : ℕ) (u : Fin (N + 1) → ℝ) :
    HasDiscreteBLEnd N u ↔
      ∃ n : Fin (N + 1),
        (discretePeakIndex N u).val < n.val ∧ u n ≤ 1 / 50 * discreteMax N u := by rfl

/-- Leftmost post-peak compartment index `n_end > n_*` satisfying
`u_{n_end} ≤ (1 / 50) * u^{\max}_{n_*}` (`\label{eq:end of BL analytical definition}`),
defaulting to `N` outside `HasDiscreteBLEnd N u`. -/
def discreteBLEnd (N : ℕ) (u : Fin (N + 1) → ℝ) : ℕ :=
  let pE := fun n : Fin (N + 1) ↦
    (discretePeakIndex N u).val < n.val ∧ u n ≤ 1 / 50 * discreteMax N u
  let sE := @Finset.filter (Fin (N + 1)) pE (Classical.decPred pE) Finset.univ
  if hE : sE.Nonempty then (sE.min' hE).val else N

/-- Definitional expansion of `discreteBLEnd`. -/
theorem discreteBLEnd_def (N : ℕ) (u : Fin (N + 1) → ℝ) : discreteBLEnd N u =
    let pE := fun n : Fin (N + 1) ↦
      (discretePeakIndex N u).val < n.val ∧ u n ≤ 1 / 50 * discreteMax N u
    let sE := @Finset.filter (Fin (N + 1)) pE (Classical.decPred pE) Finset.univ
    if hE : sE.Nonempty then (sE.min' hE).val else N := by rfl

/-- Extremal specification of `discreteBLEnd N u` under `HasDiscreteBLEnd N u`: it is the smallest
compartment index strictly right of `discretePeakIndex N u` where `u` is at most `2%` of
`discreteMax N u`. -/
theorem discreteBLEnd_spec {N : ℕ} {u : Fin (N + 1) → ℝ} (h : HasDiscreteBLEnd N u) :
    ∃ nEnd : Fin (N + 1),
      nEnd.val = discreteBLEnd N u ∧
      (discretePeakIndex N u).val < nEnd.val ∧
      u nEnd ≤ 1 / 50 * discreteMax N u ∧
      ∀ m : Fin (N + 1), (discretePeakIndex N u).val < m.val →
        u m ≤ 1 / 50 * discreteMax N u → discreteBLEnd N u ≤ m.val := by
  let pE := fun n : Fin (N + 1) ↦
    (discretePeakIndex N u).val < n.val ∧ u n ≤ 1 / 50 * discreteMax N u
  let sE := @Finset.filter (Fin (N + 1)) pE (Classical.decPred pE) Finset.univ
  obtain ⟨n₀, hn₀⟩ := (hasDiscreteBLEnd_iff N u).mp h
  have hne : sE.Nonempty := ⟨n₀, (@Finset.mem_filter (Fin (N + 1)) pE (Classical.decPred pE)
    Finset.univ n₀).mpr ⟨Finset.mem_univ n₀, hn₀⟩⟩
  have hval : discreteBLEnd N u = (sE.min' hne).val := by
    rw [discreteBLEnd_def]; exact dite_eq_left hne
  have hmem := (@Finset.mem_filter (Fin (N + 1)) pE (Classical.decPred pE) Finset.univ
    (sE.min' hne)).mp (Finset.min'_mem sE hne)
  refine ⟨sE.min' hne, hval.symm, hmem.2.1, hmem.2.2, fun m hm1 hm2 ↦ ?_⟩
  rw [hval]
  exact Finset.min'_le sE m ((@Finset.mem_filter (Fin (N + 1)) pE (Classical.decPred pE)
    Finset.univ m).mpr ⟨Finset.mem_univ m, hm1, hm2⟩)

/-- Discrete inner boundary-layer width `w_ε := N⁻¹ * (n_end - n_start)` (`\label{eq:BL width}`). -/
def discreteBLWidth (N : ℕ) (u : Fin (N + 1) → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ((discreteBLEnd N u : ℝ) - (discreteBLStart N u : ℝ))

/-- Definitional expansion of `discreteBLWidth`. -/
theorem discreteBLWidth_def (N : ℕ) (u : Fin (N + 1) → ℝ) :
    discreteBLWidth N u = (N : ℝ)⁻¹ * ((discreteBLEnd N u : ℝ) - (discreteBLStart N u : ℝ)) := by
  rfl

/-- Evaluation of `discreteBLWidth`. -/
@[simp, grind =]
theorem discreteBLWidth_apply (N : ℕ) (u : Fin (N + 1) → ℝ) :
    discreteBLWidth N u = (N : ℝ)⁻¹ * ((discreteBLEnd N u : ℝ) - (discreteBLStart N u : ℝ)) := by
  rfl

/-- Strict positivity of `discreteBLWidth N u` when `N ≥ 1` and both `HasDiscreteBLStart N u` and
`HasDiscreteBLEnd N u` hold. -/
theorem discreteBLWidth_pos {N : ℕ} (hN : 1 ≤ N) {u : Fin (N + 1) → ℝ}
    (hS : HasDiscreteBLStart N u) (hE : HasDiscreteBLEnd N u) :
    0 < discreteBLWidth N u := by
  obtain ⟨nS, hnS_eq, hnS_lt, _, _⟩ := discreteBLStart_spec hS
  obtain ⟨nE, hnE_eq, hnE_gt, _, _⟩ := discreteBLEnd_spec hE
  have hlt : (discreteBLStart N u : ℝ) < (discreteBLEnd N u : ℝ) := by
    exact_mod_cast (hnS_eq ▸ hnS_lt).trans (hnE_eq ▸ hnE_gt)
  rw [discreteBLWidth_apply]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hN)) (sub_pos.mpr hlt)

end DiscreteWidthDefs

/-! ## 2. `O(N^{-1/2})` Boundary-Layer Width Scaling Law for Unimodal Inner Profiles -/

section UnimodalScaling

private lemma unimodal_le_peak {Φ : ℝ → ℝ} {ξPeak : ℝ}
    (hMono : StrictMonoOn Φ (Iic ξPeak)) (hAnti : StrictAntiOn Φ (Ici ξPeak)) (z : ℝ) :
    Φ z ≤ Φ ξPeak := by
  rcases le_total z ξPeak with hz | hz
  · exact hMono.monotoneOn hz le_rfl hz
  · exact hAnti.antitoneOn le_rfl hz hz

private lemma exists_grid_near_inner {N : ℕ} (hN : 1 ≤ N) {c ξ : ℝ}
    (hlo : -c / Real.sqrt (N : ℝ)⁻¹ < ξ)
    (hhi : ξ + Real.sqrt (N : ℝ)⁻¹ < (1 - c) / Real.sqrt (N : ℝ)⁻¹) :
    ∃ n₀ : Fin (N + 1),
      ξ ≤ (gridCoord N n₀.val - c) / Real.sqrt (N : ℝ)⁻¹ ∧
      (gridCoord N n₀.val - c) / Real.sqrt (N : ℝ)⁻¹ < ξ + Real.sqrt (N : ℝ)⁻¹ := by
  classical
  let δ : ℝ := Real.sqrt (N : ℝ)⁻¹
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (inv_pos.mpr hN_pos)
  have hδ_sq : δ ^ 2 = (N : ℝ)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hN_pos.le)
  let z : Fin (N + 1) → ℝ := fun n ↦ (gridCoord N n.val - c) / δ
  let S := Finset.univ.filter (fun n : Fin (N + 1) ↦ ξ ≤ z n)
  have hlast : z (Fin.last N) = (1 - c) / δ := by
    simp [z, gridCoord_self (by omega : N ≠ 0)]
  have hne : S.Nonempty := ⟨Fin.last N, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by linarith [hlast, hhi, hδ_pos]⟩⟩
  let n₀ := S.min' hne
  have hn₀_ge : ξ ≤ z n₀ := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  have hn₀_pos : 0 < n₀.val := by
    by_contra h0
    have hzero : n₀ = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
    have hz0 : z 0 = -c / δ := by simp [z, gridCoord_zero]
    linarith [hzero ▸ hn₀_ge, hz0, hlo]
  let m : Fin (N + 1) := ⟨n₀.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n₀.isLt⟩
  have hm_lt : z m < ξ := by
    by_contra hm_ge
    push Not at hm_ge
    have hm_le : n₀ ≤ m := Finset.min'_le S m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_ge⟩)
    exact Nat.not_le_of_gt (Nat.sub_lt hn₀_pos zero_lt_one) hm_le
  have hstep : z n₀ = z m + δ := by
    simp only [z, gridCoord_def, m]
    rw [Nat.cast_sub hn₀_pos, Nat.cast_one, ← hδ_sq]
    field_simp [hδ_pos.ne']
    ring
  exact ⟨n₀, hn₀_ge, by linarith⟩

/-- Asymptotic `N^{-1/2}` scaling law for the discrete `98%`-to-`2%` inner boundary-layer width
(`\label{eq:BL width}`, `\label{fig:BL_width_vs_eps}`): for any interior layer location
`c ∈ (0, 1)`, positive amplitude sequence `A : ℕ → ℝ`, and continuous unimodal inner profile
`Φ : ℝ → ℝ` with peak at `ξPeak`, `98%` pre-peak level at `ξStart < ξPeak`, and `2%` post-peak
level at `ξEnd > ξPeak`, the sampled discrete profiles
`u N n = A N * Φ ((gridCoord N n.val - c) / √(N⁻¹))` eventually admit both `discreteBLStart` and
`discreteBLEnd` and satisfy `discreteBLWidth N (u N) / √(N⁻¹) → ξEnd - ξStart` as `N → ∞`. -/
theorem discreteBLWidth_div_sqrt_tendsto_of_unimodal_inner
    {c ξStart ξPeak ξEnd : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {A : ℕ → ℝ} (hA : ∀ N : ℕ, 0 < A N)
    {Φ : ℝ → ℝ} (hCont : ContinuousAt Φ ξPeak)
    (hMono : StrictMonoOn Φ (Iic ξPeak)) (hAnti : StrictAntiOn Φ (Ici ξPeak))
    (hPeak_pos : 0 < Φ ξPeak)
    (hStart_lt : ξStart < ξPeak) (hStart_val : Φ ξStart = 49 / 50 * Φ ξPeak)
    (hEnd_gt : ξPeak < ξEnd) (hEnd_val : Φ ξEnd = 1 / 50 * Φ ξPeak) :
    (∀ᶠ N : ℕ in atTop,
      HasDiscreteBLStart N
        (fun n : Fin (N + 1) ↦ A N * Φ ((gridCoord N n.val - c) / Real.sqrt (N : ℝ)⁻¹)) ∧
      HasDiscreteBLEnd N
        (fun n : Fin (N + 1) ↦ A N * Φ ((gridCoord N n.val - c) / Real.sqrt (N : ℝ)⁻¹))) ∧
    Tendsto (fun N : ℕ ↦
        discreteBLWidth N
          (fun n : Fin (N + 1) ↦ A N * Φ ((gridCoord N n.val - c) / Real.sqrt (N : ℝ)⁻¹)) /
          Real.sqrt (N : ℝ)⁻¹)
      atTop (𝓝 (ξEnd - ξStart)) := by
  let uSeq : ∀ N : ℕ, Fin (N + 1) → ℝ :=
    fun N n ↦ A N * Φ ((gridCoord N n.val - c) / Real.sqrt (N : ℝ)⁻¹)
  have hsqrt_tend : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).sqrt
  have hleft_tend : Tendsto (fun N : ℕ ↦ -c / Real.sqrt (N : ℝ)⁻¹) atTop atBot := by
    have hpos_tend : Tendsto (fun N : ℕ ↦ c * (Real.sqrt (N : ℝ)⁻¹)⁻¹) atTop atTop :=
      ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc.1).congr
        fun N ↦ by simp only [Function.comp_apply, Real.sqrt_inv, inv_inv]
    exact (tendsto_neg_atTop_atBot.comp hpos_tend).congr fun N ↦ by
      simp only [Function.comp_apply, div_eq_mul_inv, neg_mul]
  have hright_tend : Tendsto (fun N : ℕ ↦ (1 - c) / Real.sqrt (N : ℝ)⁻¹) atTop atTop := by
    have hc1 : 0 < 1 - c := sub_pos.mpr hc.2
    refine ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc1).congr
      fun N ↦ ?_
    simp only [Function.comp_apply, Real.sqrt_inv, div_inv_eq_mul]
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_gt⟩ := Metric.continuousAt_iff.mp hCont ((1 / 100) * Φ ξPeak)
    (by positivity)
  have hρ_ball : ∀ z : ℝ, |z - ξPeak| < ρ₀ → 49 / 50 * Φ ξPeak < Φ z := fun z hz ↦ by
    have hdist : |Φ z - Φ ξPeak| < (1 / 100) * Φ ξPeak := by
      simpa [Real.dist_eq] using hρ₀_gt hz
    linarith [(abs_lt.mp hdist).1]
  have hcore : ∀ η : ℝ, 0 < η → η < min ρ₀ (min ((ξPeak - ξStart) / 3) ((ξEnd - ξPeak) / 3)) →
      ∀ᶠ N : ℕ in atTop,
        HasDiscreteBLStart N (uSeq N) ∧
        HasDiscreteBLEnd N (uSeq N) ∧
        |(discreteBLWidth N (uSeq N) / Real.sqrt (N : ℝ)⁻¹) - (ξEnd - ξStart)| < 4 * η := by
    intro η hη_pos hη_lt
    have hη_ρ : η < ρ₀ := lt_of_lt_of_le hη_lt (min_le_left _ _)
    have hη_S : 3 * η < ξPeak - ξStart := by
      linarith [lt_of_lt_of_le hη_lt ((min_le_right _ _).trans (min_le_left _ _))]
    have hη_E : 3 * η < ξEnd - ξPeak := by
      linarith [lt_of_lt_of_le hη_lt ((min_le_right _ _).trans (min_le_right _ _))]
    have hPeak_gap : max (Φ (ξPeak - η)) (Φ (ξPeak + η)) < Φ ξPeak :=
      max_lt (hMono (by linarith : ξPeak - η ≤ ξPeak) le_rfl (by linarith))
        (hAnti le_rfl (by linarith : ξPeak ≤ ξPeak + η) (by linarith))
    obtain ⟨δ_pk, hδ_pk_pos, hδ_pk⟩ := Metric.continuousAt_iff.mp hCont
      (Φ ξPeak - max (Φ (ξPeak - η)) (Φ (ξPeak + η))) (sub_pos.mpr hPeak_gap)
    have hS_lo_lt : Φ (ξStart - η) < 49 / 50 * Φ ξPeak := by
      rw [← hStart_val]
      exact hMono (by linarith : ξStart - η ≤ ξPeak) (by linarith : ξStart ≤ ξPeak) (by linarith)
    have hS_hi_gt : 49 / 50 * Φ ξPeak < Φ (ξStart + η) := by
      rw [← hStart_val]
      exact hMono (by linarith : ξStart ≤ ξPeak) (by linarith : ξStart + η ≤ ξPeak) (by linarith)
    have hE_hi_lt : Φ (ξEnd + η) < 1 / 50 * Φ ξPeak := by
      rw [← hEnd_val]
      exact hAnti (by linarith : ξPeak ≤ ξEnd) (by linarith : ξPeak ≤ ξEnd + η) (by linarith)
    have hE_lo_gt : 1 / 50 * Φ ξPeak < Φ (ξEnd - η) := by
      rw [← hEnd_val]
      exact hAnti (by linarith : ξPeak ≤ ξEnd - η) (by linarith : ξPeak ≤ ξEnd) (by linarith)
    let gap98 : ℝ := (49 / 50 * Φ ξPeak - Φ (ξStart - η)) / (49 / 50)
    let gap02 : ℝ := (1 / 50 * Φ ξPeak - Φ (ξEnd + η)) / (1 / 50)
    obtain ⟨δ_th, hδ_th_pos, hδ_th⟩ := Metric.continuousAt_iff.mp hCont (min gap98 gap02)
      (lt_min (div_pos (sub_pos.mpr hS_lo_lt) (by norm_num))
        (div_pos (sub_pos.mpr hE_hi_lt) (by norm_num)))
    let δ_req : ℝ := min η (min δ_pk δ_th)
    have hδ_req_pos : 0 < δ_req := lt_min hη_pos (lt_min hδ_pk_pos hδ_th_pos)
    filter_upwards [eventually_ge_atTop 1,
      hsqrt_tend.eventually (gt_mem_nhds hδ_req_pos),
      hleft_tend.eventually (eventually_lt_atBot (ξStart - η)),
      hright_tend.eventually (eventually_gt_atTop (ξEnd + 2 * η))]
      with N hN1 hδ_lt hleft_lt hright_gt
    let δ : ℝ := Real.sqrt (N : ℝ)⁻¹
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (inv_pos.mpr hN_pos)
    have hδ_sq : δ ^ 2 = (N : ℝ)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hN_pos.le)
    have hδ_lt' : δ < δ_req := hδ_lt
    have hδ_η : δ < η := lt_of_lt_of_le hδ_lt' (min_le_left _ _)
    have hδ_pk' : δ < δ_pk :=
      lt_of_lt_of_le hδ_lt' ((min_le_right _ _).trans (min_le_left _ _))
    have hδ_th' : δ < δ_th :=
      lt_of_lt_of_le hδ_lt' ((min_le_right _ _).trans (min_le_right _ _))
    let z : Fin (N + 1) → ℝ := fun n ↦ (gridCoord N n.val - c) / δ
    have hz_mono : StrictMono z := fun i j hij ↦ by
      simp only [z, gridCoord_def]
      exact div_lt_div_of_pos_right
        (sub_lt_sub_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (inv_pos.mpr hN_pos)) c)
        hδ_pos
    obtain ⟨n₀, hn₀_ge, hn₀_lt⟩ := exists_grid_near_inner hN1 (c := c) (ξ := ξPeak)
      (by
        change -c / δ < ξPeak
        have h1 : -c / δ < ξStart - η := hleft_lt
        linarith)
      (by
        change ξPeak + δ < (1 - c) / δ
        have h1 : ξEnd + 2 * η < (1 - c) / δ := hright_gt
        linarith)
    have hzn₀_lo : ξPeak ≤ z n₀ := hn₀_ge
    have hzn₀_hi : z n₀ < ξPeak + δ := hn₀_lt
    have hn₀_dist : |z n₀ - ξPeak| < min δ_pk δ_th := by
      have hmin_lt : δ < min δ_pk δ_th := lt_of_lt_of_le hδ_lt' (min_le_right _ _)
      rw [abs_lt]
      exact ⟨by linarith [hzn₀_lo, hδ_pk', hδ_th'], by linarith [hzn₀_hi, hmin_lt]⟩
    let nPeak := discretePeakIndex N (uSeq N)
    have hPeak_att : uSeq N nPeak = discreteMax N (uSeq N) :=
      discretePeakIndex_attains N (uSeq N)
    have hΦ_ge_n₀ : Φ (z n₀) ≤ Φ (z nPeak) := by
      have hmax : A N * Φ (z n₀) ≤ A N * Φ (z nPeak) := by
        simpa only [uSeq, δ, nPeak, ← hPeak_att] using le_discreteMax N (uSeq N) n₀
      exact le_of_mul_le_mul_left hmax (hA N)
    have hΦ_le_top : Φ (z nPeak) ≤ Φ ξPeak := unimodal_le_peak hMono hAnti (z nPeak)
    have hmax_le_top : discreteMax N (uSeq N) ≤ A N * Φ ξPeak :=
      hPeak_att ▸ mul_le_mul_of_nonneg_left hΦ_le_top (hA N).le
    have hΦ_n₀_gt_pk : max (Φ (ξPeak - η)) (Φ (ξPeak + η)) < Φ (z n₀) := by
      have hd := hδ_pk (lt_of_lt_of_le hn₀_dist (min_le_left _ _))
      rw [Real.dist_eq] at hd
      have hd1 := (abs_lt.mp hd).1
      linarith [hd1]
    have hzPeak_in : ξPeak - η < z nPeak ∧ z nPeak < ξPeak + η := by
      have hgt := hΦ_n₀_gt_pk.trans_le hΦ_ge_n₀
      refine ⟨?_, ?_⟩
      · by_contra hle; push Not at hle
        have h1 : Φ (z nPeak) ≤ Φ (ξPeak - η) :=
          hMono.monotoneOn (mem_Iic.mpr (hle.trans (by linarith [hη_pos])))
            (mem_Iic.mpr (by linarith [hη_pos])) hle
        have h2 := le_max_left (Φ (ξPeak - η)) (Φ (ξPeak + η))
        linarith [hgt, h1, h2]
      · by_contra hge; push Not at hge
        have h1 : Φ (z nPeak) ≤ Φ (ξPeak + η) :=
          hAnti.antitoneOn (mem_Ici.mpr (by linarith [hη_pos]))
            (mem_Ici.mpr ((by linarith [hη_pos] : ξPeak ≤ ξPeak + η).trans hge)) hge
        have h2 := le_max_right (Φ (ξPeak - η)) (Φ (ξPeak + η))
        linarith [hgt, h1, h2]
    have hzPeak_lo : ξPeak - η < z nPeak := hzPeak_in.1
    have hzPeak_hi : z nPeak < ξPeak + η := hzPeak_in.2
    have hΦ_n₀_th : Φ ξPeak - min gap98 gap02 < Φ (z n₀) := by
      have hd := hδ_th (lt_of_lt_of_le hn₀_dist (min_le_right _ _))
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    have hth98_gt : A N * Φ (ξStart - η) < 49 / 50 * discreteMax N (uSeq N) := by
      have h1 : Φ ξPeak - gap98 < Φ (z nPeak) :=
        (sub_le_sub_left (min_le_left gap98 gap02) _).trans_lt (hΦ_n₀_th.trans_le hΦ_ge_n₀)
      have h2 : Φ (ξStart - η) < 49 / 50 * Φ (z nPeak) := by
        dsimp [gap98] at h1; linarith
      calc A N * Φ (ξStart - η) < A N * (49 / 50 * Φ (z nPeak)) :=
            mul_lt_mul_of_pos_left h2 (hA N)
        _ = 49 / 50 * discreteMax N (uSeq N) := by rw [← hPeak_att]; ring
    have hth02_gt : A N * Φ (ξEnd + η) < 1 / 50 * discreteMax N (uSeq N) := by
      have h1 : Φ ξPeak - gap02 < Φ (z nPeak) :=
        (sub_le_sub_left (min_le_right gap98 gap02) _).trans_lt (hΦ_n₀_th.trans_le hΦ_ge_n₀)
      have h2 : Φ (ξEnd + η) < 1 / 50 * Φ (z nPeak) := by
        dsimp [gap02] at h1; linarith
      calc A N * Φ (ξEnd + η) < A N * (1 / 50 * Φ (z nPeak)) :=
            mul_lt_mul_of_pos_left h2 (hA N)
        _ = 1 / 50 * discreteMax N (uSeq N) := by rw [← hPeak_att]; ring
    have hz0 : z 0 = -c / δ := by simp [z, gridCoord_zero]
    have hzLast : z (Fin.last N) = (1 - c) / δ := by
      simp [z, gridCoord_self (by omega : N ≠ 0)]
    have hz0_lt : z 0 < ξStart - η := hz0.symm ▸ hleft_lt
    have hzLast_gt : ξEnd + 2 * η < z (Fin.last N) := hzLast.symm ▸ hright_gt
    have hHasS : HasDiscreteBLStart N (uSeq N) := by
      rw [hasDiscreteBLStart_iff]
      refine ⟨0, ?_, ?_⟩
      · exact hz_mono.lt_iff_lt.mp (by linarith [hz0_lt, hzPeak_lo, hη_S])
      · have hΦ0 : Φ (z 0) < Φ (ξStart - η) :=
          hMono (mem_Iic.mpr (hz0_lt.le.trans (by linarith [hStart_lt, hη_pos])))
            (mem_Iic.mpr (by linarith [hStart_lt, hη_pos])) hz0_lt
        exact (mul_lt_mul_of_pos_left hΦ0 (hA N)).le.trans hth98_gt.le
    have hHasE : HasDiscreteBLEnd N (uSeq N) := by
      rw [hasDiscreteBLEnd_iff]
      refine ⟨Fin.last N, ?_, ?_⟩
      · exact hz_mono.lt_iff_lt.mp (by linarith [hzLast_gt, hzPeak_hi, hη_E])
      · have hΦL : Φ (z (Fin.last N)) < Φ (ξEnd + η) :=
          hAnti (mem_Ici.mpr (by linarith [hEnd_gt, hη_pos]))
            (mem_Ici.mpr ((by linarith [hEnd_gt, hη_pos] : ξPeak ≤ ξEnd + η).trans
              (by linarith [hzLast_gt, hη_pos])))
            (by linarith [hzLast_gt, hη_pos])
        exact (mul_lt_mul_of_pos_left hΦL (hA N)).le.trans hth02_gt.le
    obtain ⟨nS, hnS_eq, hnS_lt, hnS_le, hnS_max⟩ := discreteBLStart_spec hHasS
    obtain ⟨nE, hnE_eq, hnE_gt, hnE_le, hnE_min⟩ := discreteBLEnd_spec hHasE
    have hΦ_nS_le : Φ (z nS) ≤ 49 / 50 * Φ ξPeak := by
      have hmul : A N * Φ (z nS) ≤ A N * (49 / 50 * Φ ξPeak) :=
        hnS_le.trans (by linarith [hmax_le_top])
      exact le_of_mul_le_mul_left hmul (hA N)
    have hzS_lt_peak : z nS < ξPeak := by
      have hlt_pk : z nS < z nPeak := hz_mono hnS_lt
      by_contra hge; push Not at hge
      have hball : |z nS - ξPeak| < ρ₀ := by
        rw [abs_lt]; exact ⟨by linarith, by linarith [hzPeak_hi, hη_ρ, hlt_pk]⟩
      have hgt98 := hρ_ball (z nS) hball
      linarith [hgt98, hΦ_nS_le]
    have hzS_hi : z nS < ξStart + η := by
      by_contra hge; push Not at hge
      have h1 : Φ (ξStart + η) ≤ Φ (z nS) :=
        hMono.monotoneOn (mem_Iic.mpr (by linarith [hη_S])) (mem_Iic.mpr hzS_lt_peak.le) hge
      linarith [hS_hi_gt, hΦ_nS_le, h1]
    have hnS_succ_lt : nS.val + 1 < nPeak.val := by
      have hlt_N : nS.val + 1 < N + 1 := Nat.lt_of_lt_of_le (Nat.succ_lt_succ hnS_lt) nPeak.isLt
      let m : Fin (N + 1) := ⟨nS.val + 1, hlt_N⟩
      have hzm : z m = z nS + δ := by
        simp only [z, gridCoord_def, m, Nat.cast_add, Nat.cast_one, ← hδ_sq]
        field_simp [hδ_pos.ne']; ring
      have hlt_m : z m < z nPeak := by linarith [hzm, hzS_hi, hδ_η, hzPeak_lo, hη_S]
      exact hz_mono.lt_iff_lt.mp hlt_m
    let mS : Fin (N + 1) := ⟨nS.val + 1, Nat.lt_trans hnS_succ_lt nPeak.isLt⟩
    have hzmS : z mS = z nS + δ := by
      simp only [z, gridCoord_def, mS, Nat.cast_add, Nat.cast_one, ← hδ_sq]
      field_simp [hδ_pos.ne']; ring
    have hmS_gt : 49 / 50 * discreteMax N (uSeq N) < uSeq N mS := by
      by_contra hle; push Not at hle
      have hmax_le := hnS_max mS hnS_succ_lt hle
      rw [← hnS_eq] at hmax_le
      have hmS_val : mS.val = nS.val + 1 := rfl
      omega
    have hzS_lo : ξStart - 2 * η < z nS := by
      have hΦ_gt : Φ (ξStart - η) < Φ (z mS) :=
        lt_of_mul_lt_mul_left (hth98_gt.trans hmS_gt) (hA N).le
      have hzmS_lt_pk : z mS ≤ ξPeak := by linarith [hzmS, hzS_hi, hδ_η, hη_S]
      have hgt : ξStart - η < z mS := by
        by_contra hle; push Not at hle
        have h1 : Φ (z mS) ≤ Φ (ξStart - η) :=
          hMono.monotoneOn (mem_Iic.mpr (hle.trans (by linarith [hStart_lt, hη_pos])))
            (mem_Iic.mpr (by linarith [hStart_lt, hη_pos])) hle
        linarith [hΦ_gt, h1]
      linarith [hzmS, hδ_η, hgt]
    have hΦ_nE_le : Φ (z nE) ≤ 1 / 50 * Φ ξPeak := by
      have hmul : A N * Φ (z nE) ≤ A N * (1 / 50 * Φ ξPeak) :=
        hnE_le.trans (by linarith [hmax_le_top])
      exact le_of_mul_le_mul_left hmul (hA N)
    have hzE_gt_peak : ξPeak < z nE := by
      have hgt_pk : z nPeak < z nE := hz_mono hnE_gt
      by_contra hle; push Not at hle
      have hball : |z nE - ξPeak| < ρ₀ := by
        rw [abs_lt]; exact ⟨by linarith [hzPeak_lo, hη_ρ, hgt_pk], by linarith⟩
      have hgt98 := hρ_ball (z nE) hball
      linarith [hPeak_pos, hΦ_nE_le, hgt98]
    have hzE_lo : ξEnd - η < z nE := by
      by_contra hle; push Not at hle
      have h1 : Φ (ξEnd - η) ≤ Φ (z nE) :=
        hAnti.antitoneOn (mem_Ici.mpr hzE_gt_peak.le) (mem_Ici.mpr (by linarith [hη_E])) hle
      linarith [hE_lo_gt, hΦ_nE_le, h1]
    have hnE_pos : 0 < nE.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hnE_gt
    have hnE_pred_gt : nPeak.val < nE.val - 1 := by
      let m : Fin (N + 1) := ⟨nE.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) nE.isLt⟩
      have hzm : z m = z nE - δ := by
        simp only [z, gridCoord_def, m, Nat.cast_sub hnE_pos, Nat.cast_one, ← hδ_sq]
        field_simp [hδ_pos.ne']; ring
      have hlt_m : z nPeak < z m := by linarith [hzm, hzE_lo, hδ_η, hzPeak_hi, hη_E]
      exact hz_mono.lt_iff_lt.mp hlt_m
    let mE : Fin (N + 1) := ⟨nE.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) nE.isLt⟩
    have hzmE : z mE = z nE - δ := by
      simp only [z, gridCoord_def, mE, Nat.cast_sub hnE_pos, Nat.cast_one, ← hδ_sq]
      field_simp [hδ_pos.ne']; ring
    have hmE_gt : 1 / 50 * discreteMax N (uSeq N) < uSeq N mE := by
      by_contra hle; push Not at hle
      have hmin_le := hnE_min mE hnE_pred_gt hle
      rw [← hnE_eq] at hmin_le
      have hmE_val : mE.val = nE.val - 1 := rfl
      omega
    have hzE_hi : z nE < ξEnd + 2 * η := by
      have hΦ_gt : Φ (ξEnd + η) < Φ (z mE) :=
        lt_of_mul_lt_mul_left (hth02_gt.trans hmE_gt) (hA N).le
      have hzmE_ge_pk : ξPeak ≤ z mE := by linarith [hzmE, hzE_lo, hδ_η, hη_E]
      have hlt : z mE < ξEnd + η := by
        by_contra hge; push Not at hge
        have h1 : Φ (z mE) ≤ Φ (ξEnd + η) :=
          hAnti.antitoneOn (mem_Ici.mpr (by linarith [hEnd_gt, hη_pos]))
            (mem_Ici.mpr ((by linarith [hEnd_gt, hη_pos] : ξPeak ≤ ξEnd + η).trans hge)) hge
        linarith [hΦ_gt, h1]
      linarith [hzmE, hδ_η, hlt]
    have hw_eq : discreteBLWidth N (uSeq N) / δ = z nE - z nS := by
      rw [discreteBLWidth_apply, ← hnE_eq, ← hnS_eq, ← hδ_sq]
      simp only [z, gridCoord_def, ← hδ_sq]
      field_simp [hδ_pos.ne']; ring
    refine ⟨hHasS, hHasE, ?_⟩
    rw [hw_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  let η₀ : ℝ := min ρ₀ (min ((ξPeak - ξStart) / 3) ((ξEnd - ξPeak) / 3)) / 2
  have hη₀_pos : 0 < η₀ := half_pos (lt_min hρ₀_pos
    (lt_min (by linarith) (by linarith)))
  have hη₀_lt : η₀ < min ρ₀ (min ((ξPeak - ξStart) / 3) ((ξEnd - ξPeak) / 3)) :=
    half_lt_self (lt_min hρ₀_pos (lt_min (by linarith) (by linarith)))
  refine ⟨(hcore η₀ hη₀_pos hη₀_lt).mono fun N hN ↦ ⟨hN.1, hN.2.1⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  let η : ℝ := min η₀ (ε₀ / 5)
  have hη_pos : 0 < η := lt_min hη₀_pos (by positivity)
  have hη_lt : η < min ρ₀ (min ((ξPeak - ξStart) / 3) ((ξEnd - ξPeak) / 3)) :=
    (min_le_left _ _).trans_lt hη₀_lt
  have hη_ε : 4 * η < ε₀ := by linarith [min_le_right η₀ (ε₀ / 5)]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hcore η hη_pos hη_lt)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq]
  exact (hN₀ N hN).2.2.trans hη_ε

end UnimodalScaling

/-! ## 3. Stationary Inner PDE Instantiation & Continuum Plateau-Threshold Width -/

section StationaryInstantiation

/-- Closed-form Gaussian stationary inner boundary-layer profile
`ξ ↦ exp (-(atheroInnerScale kf kb)^2 * ξ^2)` at zero removal (`γ = 0`). -/
def atheroGaussianInnerSteady (kf kb ξ : ℝ) : ℝ :=
  Real.exp (-(atheroInnerScale kf kb) ^ 2 * ξ ^ 2)

/-- Definitional expansion of `atheroGaussianInnerSteady`. -/
theorem atheroGaussianInnerSteady_def (kf kb ξ : ℝ) :
    atheroGaussianInnerSteady kf kb ξ =
      Real.exp (-(atheroInnerScale kf kb) ^ 2 * ξ ^ 2) := by rfl

/-- Evaluation of `atheroGaussianInnerSteady`. -/
@[simp, grind =]
theorem atheroGaussianInnerSteady_apply (kf kb ξ : ℝ) :
    atheroGaussianInnerSteady kf kb ξ =
      Real.exp (-(atheroInnerScale kf kb) ^ 2 * ξ ^ 2) := by rfl

/-- `(ξ, t) ↦ atheroGaussianInnerSteady kf kb ξ` solves Section 4's `IsWavefrontInnerSol`
globally in the coalesced steady-state stagnation layer (region IN4) for the atherosclerosis
transition rates at zero removal (`γ = 0`) when `kf > 0` and `kb > 0`. -/
theorem isWavefrontInnerSol_atheroGaussianInnerSteady {kf kb : ℝ}
    (hkf : 0 < kf) (hkb : 0 < kb) :
    IsWavefrontInnerSol (fun s _ ↦ atheroKPlus kf s) (fun s _ ↦ atheroKMinus kb s)
      (fun _ _ ↦ 0) (fun _ ↦ atheroStagnation kf kb) univ univ
      (fun ξ _ ↦ atheroGaussianInnerSteady kf kb ξ) := by
  set α := atheroInnerScale kf kb
  have hsq : (kf * (1 - atheroStagnation kf kb) + kb * atheroStagnation kf kb) * α ^ 2 =
      kf + kb := atheroInnerScale_sq hkf hkb
  have hd1 : ∀ z : ℝ, HasDerivAt (atheroGaussianInnerSteady kf kb)
      (-2 * α ^ 2 * z * Real.exp (-α ^ 2 * z ^ 2)) z := fun z ↦ by
    have harg : HasDerivAt (fun x : ℝ ↦ -α ^ 2 * x ^ 2) (-α ^ 2 * (2 * z)) z := by
      simpa using (hasDerivAt_pow 2 z).const_mul (-α ^ 2)
    exact harg.exp.congr_deriv (by ring)
  have hd1_eq : deriv (atheroGaussianInnerSteady kf kb) =
      fun z : ℝ ↦ -2 * α ^ 2 * z * Real.exp (-α ^ 2 * z ^ 2) :=
    funext fun z ↦ (hd1 z).deriv
  have hd2 : ∀ z : ℝ, HasDerivAt (deriv (atheroGaussianInnerSteady kf kb))
      ((-2 * α ^ 2 + 4 * α ^ 4 * z ^ 2) * Real.exp (-α ^ 2 * z ^ 2)) z := fun z ↦ by
    rw [hd1_eq]
    have hlin : HasDerivAt (fun x : ℝ ↦ -2 * α ^ 2 * x) (-(2 * α ^ 2)) z :=
      ((hasDerivAt_id z).const_mul (-2 * α ^ 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    have harg : HasDerivAt (fun x : ℝ ↦ -α ^ 2 * x ^ 2) (-α ^ 2 * (2 * z)) z := by
      simpa using (hasDerivAt_pow 2 z).const_mul (-α ^ 2)
    exact (hlin.mul harg.exp).congr_deriv (by ring)
  rw [isWavefrontInnerSol_athero_stagnation_iff]
  intro ξ _ t _
  refine ⟨differentiableAt_const _, (hd1 ξ).differentiableAt, (hd2 ξ).differentiableAt, ?_⟩
  rw [deriv_const]
  change 0 = ((kf * (1 - atheroStagnation kf kb) + kb * atheroStagnation kf kb) / 2) *
      deriv (deriv (atheroGaussianInnerSteady kf kb)) ξ +
    (kf + kb) * ξ * deriv (atheroGaussianInnerSteady kf kb) ξ +
    (kf + kb - 0) * atheroGaussianInnerSteady kf kb ξ
  rw [(hd2 ξ).deriv, (hd1 ξ).deriv, atheroGaussianInnerSteady_apply]
  linear_combination (1 - 2 * α ^ 2 * ξ ^ 2) * Real.exp (-α ^ 2 * ξ ^ 2) * hsq

/-- Stationary Gaussian inner profile `(ξ, t) ↦ atheroGaussianInnerSteady kf kb ξ` viewed via
Section 4's `IsCharacteristicInnerSol` predicate in region IN4 around
`s_c = kf / (kf + kb)` at zero removal (`γ = 0`). -/
theorem isCharacteristicInnerSol_atheroGaussianInnerSteady {kf kb : ℝ}
    (hkf : 0 < kf) (hkb : 0 < kb) :
    IsCharacteristicInnerSol (fun s _ ↦ atheroKPlus kf s) (fun s _ ↦ atheroKMinus kb s)
      (fun _ _ ↦ 0) (fun _ ↦ atheroStagnation kf kb) univ univ
      (fun ξ _ ↦ atheroGaussianInnerSteady kf kb ξ) :=
  isWavefrontInnerSol_atheroGaussianInnerSteady hkf hkb

/-- Joint non-vacuous instantiation of `discreteBLWidth_div_sqrt_tendsto_of_unimodal_inner` on the
stationary Gaussian inner solution `atheroGaussianInnerSteady kf kb` centered at
`atheroStagnation kf kb` (`kf > 0`, `kb > 0`). -/
theorem discreteBLWidth_div_sqrt_tendsto_gaussian {kf kb : ℝ} (hkf : 0 < kf) (hkb : 0 < kb) :
    let c := atheroStagnation kf kb
    let α := atheroInnerScale kf kb
    let wLim := (Real.sqrt (Real.log 50) + Real.sqrt (Real.log (50 / 49))) / α
    0 < wLim ∧
    (∀ᶠ N : ℕ in atTop,
      HasDiscreteBLStart N
        (fun n : Fin (N + 1) ↦
          atheroGaussianInnerSteady kf kb ((gridCoord N n.val - c) / Real.sqrt (N : ℝ)⁻¹)) ∧
      HasDiscreteBLEnd N
        (fun n : Fin (N + 1) ↦
          atheroGaussianInnerSteady kf kb ((gridCoord N n.val - c) / Real.sqrt (N : ℝ)⁻¹))) ∧
    Tendsto (fun N : ℕ ↦
        discreteBLWidth N
          (fun n : Fin (N + 1) ↦
            atheroGaussianInnerSteady kf kb ((gridCoord N n.val - c) / Real.sqrt (N : ℝ)⁻¹)) /
          Real.sqrt (N : ℝ)⁻¹)
      atTop (𝓝 wLim) := by
  intro c α wLim
  have hc : c ∈ Ioo (0 : ℝ) 1 := (atheroStagnation_unique hkf hkb).1
  have hα : 0 < α := atheroInnerScale_pos hkf hkb
  have hlog98 : 0 < Real.log (50 / 49) := Real.log_pos (by norm_num)
  have hlog02 : 0 < Real.log 50 := Real.log_pos (by norm_num)
  let ξStart : ℝ := -Real.sqrt (Real.log (50 / 49)) / α
  let ξEnd : ℝ := Real.sqrt (Real.log 50) / α
  have hcont : Continuous (atheroGaussianInnerSteady kf kb) := by
    change Continuous fun z : ℝ ↦ Real.exp (-α ^ 2 * z ^ 2); fun_prop
  have hmono : StrictMonoOn (atheroGaussianInnerSteady kf kb) (Iic 0) := by
    intro x hx y hy hxy
    rw [atheroGaussianInnerSteady_apply, atheroGaussianInnerSteady_apply]
    have hsq_gt : y ^ 2 < x ^ 2 := by nlinarith [mem_Iic.mp hx, mem_Iic.mp hy]
    exact Real.exp_lt_exp.mpr (by nlinarith [sq_pos_of_pos hα])
  have hanti : StrictAntiOn (atheroGaussianInnerSteady kf kb) (Ici 0) := by
    intro x hx y hy hxy
    rw [atheroGaussianInnerSteady_apply, atheroGaussianInnerSteady_apply]
    have hsq_lt : x ^ 2 < y ^ 2 := by nlinarith [mem_Ici.mp hx, mem_Ici.mp hy]
    exact Real.exp_lt_exp.mpr (by nlinarith [sq_pos_of_pos hα])
  have hval0 : atheroGaussianInnerSteady kf kb 0 = 1 := by simp
  have hvalS : atheroGaussianInnerSteady kf kb ξStart = 49 / 50 * 1 := by
    rw [atheroGaussianInnerSteady_apply]
    have harg : -α ^ 2 * ξStart ^ 2 = -Real.log (50 / 49) := by
      simp only [ξStart]
      field_simp [hα.ne']
      rw [Real.sq_sqrt hlog98.le]
    rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 50 / 49)]
    norm_num
  have hvalE : atheroGaussianInnerSteady kf kb ξEnd = 1 / 50 * 1 := by
    rw [atheroGaussianInnerSteady_apply]
    have harg : -α ^ 2 * ξEnd ^ 2 = -Real.log 50 := by
      simp only [ξEnd]
      field_simp [hα.ne']
      rw [Real.sq_sqrt hlog02.le]
    rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 50)]
    norm_num
  have hmain := discreteBLWidth_div_sqrt_tendsto_of_unimodal_inner
    hc (A := fun _ ↦ 1) (fun _ ↦ one_pos) hcont.continuousAt hmono hanti
    (by rw [hval0]; exact one_pos)
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sqrt_pos.mpr hlog98)) hα)
    (by rw [hval0]; exact hvalS)
    (div_pos (Real.sqrt_pos.mpr hlog02) hα)
    (by rw [hval0]; exact hvalE)
  simp only [one_mul] at hmain
  have hw_eq : ξEnd - ξStart = wLim := by simp only [ξEnd, ξStart, wLim]; ring
  rw [hw_eq] at hmain
  exact ⟨div_pos (add_pos (Real.sqrt_pos.mpr hlog02) (Real.sqrt_pos.mpr hlog98)) hα,
    hmain.1, hmain.2⟩

/-- Continuum `98%`-to-`2%` plateau transition width
`2 * sqrt (2 * kf * kb) / (kf + kb) * erfInv (24 / 25) * sqrt N⁻¹` for `atheroCompositeSteady`. -/
def atheroContinuumBLWidth (kf kb : ℝ) (N : ℕ) : ℝ :=
  2 * Real.sqrt (2 * kf * kb) / (kf + kb) * Real.erfInv (24 / 25) * Real.sqrt (N : ℝ)⁻¹

/-- Definitional expansion of `atheroContinuumBLWidth`. -/
theorem atheroContinuumBLWidth_def (kf kb : ℝ) (N : ℕ) : atheroContinuumBLWidth kf kb N =
    2 * Real.sqrt (2 * kf * kb) / (kf + kb) * Real.erfInv (24 / 25) * Real.sqrt (N : ℝ)⁻¹ := by
  rfl

/-- Evaluation of `atheroContinuumBLWidth`. -/
@[simp, grind =]
theorem atheroContinuumBLWidth_apply (kf kb : ℝ) (N : ℕ) : atheroContinuumBLWidth kf kb N =
    2 * Real.sqrt (2 * kf * kb) / (kf + kb) * Real.erfInv (24 / 25) * Real.sqrt (N : ℝ)⁻¹ := by
  rfl

private lemma athero_scale_prod {kf kb : ℝ} (hkf : 0 < kf) (hkb : 0 < kb)
    {N : ℕ} (hN : 1 ≤ N) :
    (Real.sqrt (2 * kf * kb) / (kf + kb) * Real.sqrt (N : ℝ)⁻¹) *
      ((1 + kb / kf) * Real.sqrt ((N : ℝ) / 2 * (kf / kb))) = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_ne : kf + kb ≠ 0 := (add_pos hkf hkb).ne'
  have h1 : (Real.sqrt (2 * kf * kb) / (kf + kb)) * (1 + kb / kf) =
      Real.sqrt (2 * kf * kb) / kf := by field_simp
  have h2 : Real.sqrt (N : ℝ)⁻¹ * Real.sqrt ((N : ℝ) / 2 * (kf / kb)) =
      Real.sqrt (kf / (2 * kb)) := by
    rw [← Real.sqrt_mul (inv_nonneg.mpr hN_pos.le)]; congr 1; field_simp
  calc (Real.sqrt (2 * kf * kb) / (kf + kb) * Real.sqrt (N : ℝ)⁻¹) *
        ((1 + kb / kf) * Real.sqrt ((N : ℝ) / 2 * (kf / kb)))
      = ((Real.sqrt (2 * kf * kb) / (kf + kb)) * (1 + kb / kf)) *
          (Real.sqrt (N : ℝ)⁻¹ * Real.sqrt ((N : ℝ) / 2 * (kf / kb))) := by ring
    _ = Real.sqrt ((2 * kf * kb) * (kf / (2 * kb))) / kf := by
        rw [h1, h2, div_mul_eq_mul_div, ← Real.sqrt_mul (by positivity)]
    _ = 1 := by
        rw [show (2 * kf * kb) * (kf / (2 * kb)) = kf ^ 2 by field_simp,
          Real.sqrt_sq hkf.le, div_self hkf.ne']

/-- Exact `98%` and `2%` plateau-threshold positions for `atheroCompositeSteady` (`γ = kf + kb`)
and `O(N^{-1/2})` continuum width scaling law. -/
theorem atheroCompositeSteady_threshold_positions {kf kb : ℝ} (hkf : 0 < kf)
    (hkb : 0 < kb) {N : ℕ} (hN : 1 ≤ N) :
    let sStart := atheroStagnation kf kb -
      Real.sqrt (2 * kf * kb) / (kf + kb) * Real.erfInv (24 / 25) * Real.sqrt (N : ℝ)⁻¹
    let sEnd := atheroStagnation kf kb +
      Real.sqrt (2 * kf * kb) / (kf + kb) * Real.erfInv (24 / 25) * Real.sqrt (N : ℝ)⁻¹
    atheroCompositeSteady kf kb N sStart = (49 / 50) * (1 / (2 * kf)) ∧
      atheroCompositeSteady kf kb N sEnd = (1 / 50) * (1 / (2 * kf)) ∧
      sEnd - sStart = atheroContinuumBLWidth kf kb N ∧
      atheroContinuumBLWidth kf kb N / Real.sqrt (N : ℝ)⁻¹ =
        2 * Real.sqrt (2 * kf * kb) / (kf + kb) * Real.erfInv (24 / 25) ∧
      0 < 2 * Real.sqrt (2 * kf * kb) / (kf + kb) * Real.erfInv (24 / 25) := by
  intro sStart sEnd
  have hprod := athero_scale_prod hkf hkb hN
  have herf_q : TauCeti.Real.erf (Real.erfInv (24 / 25)) = 24 / 25 := Real.erf_erfInv (by norm_num)
  have hsqrt_ne : Real.sqrt (N : ℝ)⁻¹ ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (inv_pos.mpr (Nat.cast_pos.mpr hN))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have harg : (sStart - atheroStagnation kf kb) * (1 + kb / kf) *
        Real.sqrt ((N : ℝ) / 2 * (kf / kb)) = -Real.erfInv (24 / 25) := by
      simp only [sStart]; linear_combination -Real.erfInv (24 / 25) * hprod
    rw [atheroCompositeSteady_apply, harg, TauCeti.Real.erfc_neg, TauCeti.Real.erfc_def, herf_q]
    ring
  · have harg : (sEnd - atheroStagnation kf kb) * (1 + kb / kf) *
        Real.sqrt ((N : ℝ) / 2 * (kf / kb)) = Real.erfInv (24 / 25) := by
      simp only [sEnd]; linear_combination Real.erfInv (24 / 25) * hprod
    rw [atheroCompositeSteady_apply, harg, TauCeti.Real.erfc_def, herf_q]; ring
  · simp only [sStart, sEnd, atheroContinuumBLWidth_apply]; ring
  · rw [atheroContinuumBLWidth_apply, mul_div_cancel_right₀ _ hsqrt_ne]
  · exact mul_pos (div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity)))
      (add_pos hkf hkb)) (Real.erfInv_pos_iff.mpr (by norm_num))

end StationaryInstantiation

end

end Papers.arxiv_2603_15217
