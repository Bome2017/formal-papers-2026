module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justo E. Karell, "Spectral Analysis and
   Redistribution Thresholds for Cut-Cell Finite-Volume Methods", arXiv:2607.28808,
   https://arxiv.org/abs/2607.28808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Order.Interval.Finset.Fin
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import Papers.arxiv_2607_28808.UpwindModel

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MUSCL--Minmod Crossing and SSPRK2 Amplification (`arXiv:2607.28808`, Section 9)

This module formalizes the second-order MUSCL--minmod eigenvalue-crossing analysis and its SSPRK2
consequence from Section 9 of Justo E. Karell, *"Spectral Analysis and Redistribution Thresholds
for Cut-Cell Finite-Volume Methods"* (`arXiv:2607.28808`), in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. Equivalent sign-magnitude characterization (`minmod_eq_sign_min_abs`) and full real-scalar
   homogeneity (`minmod_smul`) for the canonical `NumericalAnalysis.FiniteVolume.minmod` limiter.
2. One-cut periodic mesh geometry, MUSCL--minmod stage operators, and SSPRK2 maps.
3. Localized MUSCL--minmod crossing (`musclLocalThreshold`, `localMusclBranchMap_eq_neg_iff`,
   `localMusclEuler_crossing_consistent`, `musclLocalThreshold_asymptotics`,
   `hasDerivAt_musclLocalEigenvalue`, `isBigO_musclLocalEigenvalueDeriv_sub`, and
   `eventually_pos_musclLocalEigenvalueDeriv_at_threshold`).
4. SSPRK2 crossing (`ssprk2Amplification`, `localMusclSSPRK2_crossing_threshold`, and
   `localMusclSSPRK2_branch_crossing`).

## Source correspondence

* Section 9 (`\label{sec:muscl-theory}`, `\eqref{eq:sM-local}`,
  `\eqref{eq:muscl-upstream-component}`, `\eqref{eq:sM-expansion}`,
  `\eqref{eq:ssprk2-eigenvalue}`): `minmod_eq_sign_min_abs`, `minmod_smul`,
  `periodicMusclEuler`, `blendedPeriodicMusclEuler`, `localMusclEuler`, `localMusclBranchMap`,
  `musclLocalThreshold`, `localMusclBranchMap_eq_neg_iff`, `localMusclEuler_crossing_consistent`,
  `musclLocalThreshold_asymptotics`, `musclLocalEigenvalue`, `hasDerivAt_musclLocalEigenvalue`,
  `isBigO_musclLocalEigenvalueDeriv_sub`, `eventually_pos_musclLocalEigenvalueDeriv_at_threshold`,
  `ssprk2Amplification`, `localMusclSSPRK2_crossing_threshold`, `localMusclSSPRK2_branch_crossing`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_28808

open NumericalAnalysis.FiniteVolume
open scoped Topology

/-! ### 1. Minmod Sign-Magnitude Formula and Full Real-Scalar Homogeneity -/

section MinmodLimiter

/-- Equivalence of `NumericalAnalysis.FiniteVolume.minmod` with the sign-magnitude formula
`if 0 < r₁ * r₂ then Real.sign r₁ * min |r₁| |r₂| else 0`. -/
theorem minmod_eq_sign_min_abs (r₁ r₂ : ℝ) :
    minmod r₁ r₂ = if 0 < r₁ * r₂ then Real.sign r₁ * min |r₁| |r₂| else 0 := by
  rw [minmod_def]
  by_cases hp : 0 < r₁ ∧ 0 < r₂
  · have hmul : 0 < r₁ * r₂ := mul_pos hp.1 hp.2
    simp [hp, hmul, Real.sign_of_pos hp.1, abs_of_pos hp.1, abs_of_pos hp.2]
  · by_cases hn : r₁ < 0 ∧ r₂ < 0
    · have hmul : 0 < r₁ * r₂ := mul_pos_of_neg_of_neg hn.1 hn.2
      simp only [hp, ↓reduceIte, hn, and_self, hmul, Real.sign_of_neg hn.1, abs_of_neg hn.1,
        abs_of_neg hn.2]
      rcases le_total r₁ r₂ with hle | hle
      · rw [max_eq_right hle, min_eq_right (neg_le_neg hle)]; ring
      · rw [max_eq_left hle, min_eq_left (neg_le_neg hle)]; ring
    · have hle : r₁ * r₂ ≤ 0 := by
        rcases lt_trichotomy r₁ 0 with h₁ | rfl | h₁
        · have h₂ : 0 ≤ r₂ := not_lt.mp fun h₂ ↦ hn ⟨h₁, h₂⟩
          exact mul_nonpos_of_nonpos_of_nonneg h₁.le h₂
        · simp
        · have h₂ : r₂ ≤ 0 := not_lt.mp fun h₂ ↦ hp ⟨h₁, h₂⟩
          exact mul_nonpos_of_nonneg_of_nonpos h₁.le h₂
      simp [hp, hn, not_lt.mpr hle]

theorem minmod_eq_fst_of_pos_of_le {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    minmod r₁ r₂ = r₁ := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hle
  simp [minmod_def, hr₁, hr₂, min_eq_left hle]

theorem minmod_eq_snd_of_pos_of_le {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hle : r₂ ≤ r₁) :
    minmod r₁ r₂ = r₂ := by
  have hr₁ : 0 < r₁ := lt_of_lt_of_le hr₂ hle
  simp [minmod_def, hr₁, hr₂, min_eq_right hle]

/-- Global homogeneity of `minmod` under arbitrary real scalar multiplication. -/
theorem minmod_smul (γ r₁ r₂ : ℝ) : minmod (γ * r₁) (γ * r₂) = γ * minmod r₁ r₂ := by
  rcases le_or_gt 0 γ with hγ | hγ
  · exact minmod_mul_of_nonneg hγ r₁ r₂
  · have hpos : 0 ≤ -γ := by linarith
    have h1 := minmod_mul_of_nonneg hpos (-r₁) (-r₂)
    rw [neg_mul_neg, neg_mul_neg, minmod_neg] at h1
    linarith [h1]

end MinmodLimiter

/-! ### 2. One-Cut Periodic Mesh Geometry, MUSCL--Minmod Operators, and SSPRK2 -/

section PeriodicMeshAndOperators

/-- Periodic predecessor index $i - 1 \pmod N$ on `Fin N`. -/
def prevIdx {N : ℕ} (i : Fin N) : Fin N := ⟨(i.val + (N - 1)) % N, Nat.mod_lt _ (Fin.pos i)⟩

/-- Periodic successor index $i + 1 \pmod N$ on `Fin N`. -/
def nextIdx {N : ℕ} (i : Fin N) : Fin N := ⟨(i.val + 1) % N, Nat.mod_lt _ (Fin.pos i)⟩

@[simp, grind =]
theorem prevIdx_nextIdx {N : ℕ} (i : Fin N) : prevIdx (nextIdx i) = i := Fin.ext <| by
  have := Fin.pos i; simp [prevIdx, nextIdx, Nat.mod_add_mod,
    show i.val + 1 + (N - 1) = i.val + N by omega, Nat.mod_eq_of_lt i.isLt]

@[simp, grind =]
theorem nextIdx_prevIdx {N : ℕ} (i : Fin N) : nextIdx (prevIdx i) = i := Fin.ext <| by
  have := Fin.pos i; simp [prevIdx, nextIdx, Nat.mod_add_mod,
    show i.val + (N - 1) + 1 = i.val + N by omega, Nat.mod_eq_of_lt i.isLt]

theorem prevIdx_injective {N : ℕ} : Function.Injective (@prevIdx N) :=
  fun _ _ h ↦ by simpa using congrArg nextIdx h

theorem nextIdx_injective {N : ℕ} : Function.Injective (@nextIdx N) :=
  fun _ _ h ↦ by simpa using congrArg prevIdx h

theorem prevIdx_bijective {N : ℕ} : Function.Bijective (@prevIdx N) :=
  ⟨prevIdx_injective, fun i ↦ ⟨nextIdx i, prevIdx_nextIdx i⟩⟩

theorem nextIdx_bijective {N : ℕ} : Function.Bijective (@nextIdx N) :=
  ⟨nextIdx_injective, fun i ↦ ⟨prevIdx i, nextIdx_prevIdx i⟩⟩

theorem sum_comp_prevIdx {N : ℕ} (f : Fin N → ℝ) : ∑ i : Fin N, f (prevIdx i) = ∑ i : Fin N, f i :=
  Fintype.sum_bijective prevIdx prevIdx_bijective (fun i ↦ f (prevIdx i)) f (fun _ ↦ rfl)

theorem sum_comp_nextIdx {N : ℕ} (f : Fin N → ℝ) : ∑ i : Fin N, f (nextIdx i) = ∑ i : Fin N, f i :=
  Fintype.sum_bijective nextIdx nextIdx_bijective (fun i ↦ f (nextIdx i)) f (fun _ ↦ rfl)

theorem prevIdx_zero {N : ℕ} (hN : 2 ≤ N) : (prevIdx ⟨0, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ :=
  Fin.ext <| by simp [prevIdx, Nat.mod_eq_of_lt (by omega : N - 1 < N)]

theorem nextIdx_zero {N : ℕ} (hN : 2 ≤ N) : (nextIdx ⟨0, by omega⟩ : Fin N) = ⟨1, by omega⟩ :=
  Fin.ext <| by simp [nextIdx, Nat.mod_eq_of_lt (by omega : 1 < N)]

theorem nextIdx_last {N : ℕ} (hN : 2 ≤ N) : (nextIdx ⟨N - 1, by omega⟩ : Fin N) = ⟨0, by omega⟩ :=
  Fin.ext <| by simp [nextIdx, show N - 1 + 1 = N by omega]

theorem prevIdx_last {N : ℕ} (hN : 3 ≤ N) :
    (prevIdx ⟨N - 1, by omega⟩ : Fin N) = ⟨N - 2, by omega⟩ := Fin.ext <| by
  simp [prevIdx, show N - 1 + (N - 1) = (N - 2) + N by omega, Nat.add_mod_right]

theorem prevIdx_one {N : ℕ} (hN : 3 ≤ N) : (prevIdx ⟨1, by omega⟩ : Fin N) = ⟨0, by omega⟩ :=
  Fin.ext <| by simp [prevIdx, show 1 + (N - 1) = N by omega]

theorem prevIdx_ne_self {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : prevIdx i ≠ i := by
  intro h; have hv : (i.val + (N - 1)) % N = i.val := congrArg Fin.val h
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · rw [hi, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [show i.val + (N - 1) = (i.val - 1) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hv; omega

theorem nextIdx_ne_self {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : nextIdx i ≠ i :=
  fun h ↦ prevIdx_ne_self hN (nextIdx i) (by rw [prevIdx_nextIdx, h])

/-- Cell width $h_i$ on the one-cut periodic mesh with cut cell $c = 0$ of width $\alpha h$. -/
def oneCutCellWidth (N : ℕ) (alpha h : ℝ) (i : Fin N) : ℝ := if i.val = 0 then alpha * h else h

theorem oneCutCellWidth_def (N : ℕ) (alpha h : ℝ) (i : Fin N) :
    oneCutCellWidth N alpha h i = if i.val = 0 then alpha * h else h := rfl

/-- Forward cell-center distance $x_{i+1} - x_i$ on the one-cut periodic mesh with $c = 0$. -/
noncomputable def oneCutForwardDist (N : ℕ) (alpha h : ℝ) (i : Fin N) : ℝ :=
  if i.val = 0 ∨ i.val = N - 1 then (1 + alpha) * h / 2 else h

/-- Backward cell-center distance $x_i - x_{i-1}$ on the one-cut periodic mesh with $c = 0$. -/
noncomputable def oneCutBackwardDist (N : ℕ) (alpha h : ℝ) (i : Fin N) : ℝ :=
  oneCutForwardDist N alpha h (prevIdx i)

/-- Distance $x_{i+1/2} - x_i = h_i / 2$ from cell center $i$ to its right face. -/
noncomputable def oneCutRightHalfWidth (N : ℕ) (alpha h : ℝ) (i : Fin N) : ℝ :=
  oneCutCellWidth N alpha h i / 2

@[simp, grind =]
theorem oneCutCellWidth_zero {N : ℕ} (hN : 1 ≤ N) (alpha h : ℝ) :
    oneCutCellWidth N alpha h ⟨0, by omega⟩ = alpha * h := by simp [oneCutCellWidth]

theorem oneCutCellWidth_ne_zero {N : ℕ} {i : Fin N} (hi : i.val ≠ 0) (alpha h : ℝ) :
    oneCutCellWidth N alpha h i = h := by simp [oneCutCellWidth, hi]

@[simp, grind =]
theorem oneCutForwardDist_zero {N : ℕ} (hN : 1 ≤ N) (alpha h : ℝ) :
    oneCutForwardDist N alpha h ⟨0, by omega⟩ = (1 + alpha) * h / 2 := by simp [oneCutForwardDist]

@[simp, grind =]
theorem oneCutForwardDist_last {N : ℕ} (hN : 1 ≤ N) (alpha h : ℝ) :
    oneCutForwardDist N alpha h ⟨N - 1, by omega⟩ = (1 + alpha) * h / 2 := by
  simp [oneCutForwardDist]

theorem oneCutForwardDist_interior {N : ℕ} {i : Fin N} (hi0 : i.val ≠ 0) (hiN : i.val ≠ N - 1)
    (alpha h : ℝ) : oneCutForwardDist N alpha h i = h := by simp [oneCutForwardDist, hi0, hiN]

@[simp, grind =]
theorem oneCutBackwardDist_zero {N : ℕ} (hN : 2 ≤ N) (alpha h : ℝ) :
    oneCutBackwardDist N alpha h ⟨0, by omega⟩ = (1 + alpha) * h / 2 := by
  rw [oneCutBackwardDist, prevIdx_zero hN, oneCutForwardDist_last (by omega)]

@[simp, grind =]
theorem oneCutBackwardDist_one {N : ℕ} (hN : 3 ≤ N) (alpha h : ℝ) :
    oneCutBackwardDist N alpha h ⟨1, by omega⟩ = (1 + alpha) * h / 2 := by
  rw [oneCutBackwardDist, prevIdx_one hN, oneCutForwardDist_zero (by omega)]

@[simp, grind =]
theorem oneCutBackwardDist_last {N : ℕ} (hN : 3 ≤ N) (alpha h : ℝ) :
    oneCutBackwardDist N alpha h ⟨N - 1, by omega⟩ = h := by
  rw [oneCutBackwardDist, prevIdx_last hN]
  exact oneCutForwardDist_interior (by change N - 2 ≠ 0; omega)
    (by change N - 2 ≠ N - 1; omega) alpha h

@[simp, grind =]
theorem oneCutRightHalfWidth_zero {N : ℕ} (hN : 1 ≤ N) (alpha h : ℝ) :
    oneCutRightHalfWidth N alpha h ⟨0, by omega⟩ = alpha * h / 2 := by
  simp [oneCutRightHalfWidth, oneCutCellWidth]

theorem oneCutRightHalfWidth_ne_zero {N : ℕ} {i : Fin N} (hi : i.val ≠ 0) (alpha h : ℝ) :
    oneCutRightHalfWidth N alpha h i = h / 2 := by simp [oneCutRightHalfWidth, oneCutCellWidth, hi]

theorem oneCutCellWidth_pos {N : ℕ} {alpha h : ℝ} (hα : 0 < alpha) (hh : 0 < h) (i : Fin N) :
    0 < oneCutCellWidth N alpha h i := by unfold oneCutCellWidth; split_ifs <;> positivity

theorem oneCutForwardDist_pos {N : ℕ} {alpha h : ℝ} (hα : 0 < alpha) (hh : 0 < h) (i : Fin N) :
    0 < oneCutForwardDist N alpha h i := by unfold oneCutForwardDist; split_ifs <;> positivity

theorem oneCutBackwardDist_pos {N : ℕ} {alpha h : ℝ} (hα : 0 < alpha) (hh : 0 < h) (i : Fin N) :
    0 < oneCutBackwardDist N alpha h i := oneCutForwardDist_pos hα hh (prevIdx i)

/-- Total length of the one-cut periodic domain equals $(N - 1 + \alpha) h$. -/
theorem sum_oneCutCellWidth {N : ℕ} (hN : 1 ≤ N) (alpha h : ℝ) :
    ∑ i : Fin N, oneCutCellWidth N alpha h i = ((N : ℝ) - 1 + alpha) * h := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩), oneCutCellWidth_zero hN,
    Finset.sum_congr rfl (fun i hi ↦ oneCutCellWidth_ne_zero (Fin.val_ne_of_ne
      (Finset.mem_erase.mp hi).1) alpha h), Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]; ring

/-- Piecewise-linear MUSCL--minmod slope $\ell_i(U)$ on the one-cut periodic mesh. -/
noncomputable def periodicMusclSlope (N : ℕ) (alpha h : ℝ) (U : Fin N → ℝ) (i : Fin N) : ℝ :=
  minmod ((U i - U (prevIdx i)) / oneCutBackwardDist N alpha h i)
    ((U (nextIdx i) - U i) / oneCutForwardDist N alpha h i)

/-- Right-face numerical flux $F_{i+1/2}(U) = U_i + \ell_i(U)(x_{i+1/2} - x_i)$. -/
noncomputable def periodicMusclFlux (N : ℕ) (alpha h : ℝ) (U : Fin N → ℝ) (i : Fin N) : ℝ :=
  U i + periodicMusclSlope N alpha h U i * oneCutRightHalfWidth N alpha h i

/-- Full periodic forward Euler MUSCL--minmod update $\widehat U(U)$. -/
noncomputable def periodicMusclEuler (N : ℕ) (alpha h dt : ℝ) (U : Fin N → ℝ) (i : Fin N) : ℝ :=
  U i - (dt / oneCutCellWidth N alpha h i) *
    (periodicMusclFlux N alpha h U i - periodicMusclFlux N alpha h U (prevIdx i))

theorem periodicMusclEuler_def (N : ℕ) (alpha h dt : ℝ) (U : Fin N → ℝ) (i : Fin N) :
    periodicMusclEuler N alpha h dt U i =
      U i - (dt / oneCutCellWidth N alpha h i) *
        (periodicMusclFlux N alpha h U i - periodicMusclFlux N alpha h U (prevIdx i)) := rfl

/-- Conservative two-cell merging operator $\mathcal R$ on the one-cut periodic mesh ($c = 0$). -/
noncomputable def twoCellMerge (N : ℕ) (alpha : ℝ) (U : Fin N → ℝ) (i : Fin N) : ℝ :=
  if i.val = 0 ∨ i.val = N - 1 then
    (U ⟨N - 1, Nat.sub_lt (Fin.pos i) Nat.one_pos⟩ + alpha * U ⟨0, Fin.pos i⟩) / (1 + alpha)
  else U i

theorem twoCellMerge_def (N : ℕ) (alpha : ℝ) (U : Fin N → ℝ) (i : Fin N) :
    twoCellMerge N alpha U i =
      if i.val = 0 ∨ i.val = N - 1 then
        (U ⟨N - 1, Nat.sub_lt (Fin.pos i) Nat.one_pos⟩ + alpha * U ⟨0, Fin.pos i⟩) / (1 + alpha)
      else U i := rfl

/-- Blended periodic MUSCL--minmod Euler stage map
$\mathcal E_s(V) = (1 - s)\widehat U(V) + s\,\mathcal R(\widehat U(V))$. -/
noncomputable def blendedPeriodicMusclEuler (N : ℕ) (alpha h dt s : ℝ) (V : Fin N → ℝ) :
    Fin N → ℝ :=
  (1 - s) • periodicMusclEuler N alpha h dt V +
    s • twoCellMerge N alpha (periodicMusclEuler N alpha h dt V)

theorem blendedPeriodicMusclEuler_def (N : ℕ) (alpha h dt s : ℝ) (V : Fin N → ℝ) :
    blendedPeriodicMusclEuler N alpha h dt s V =
      (1 - s) • periodicMusclEuler N alpha h dt V +
        s • twoCellMerge N alpha (periodicMusclEuler N alpha h dt V) := rfl

/-- Second-order SSPRK2 step map
$\mathcal S(V) = \frac{1}{2} V + \frac{1}{2}\mathcal E(\mathcal E(V))$. -/
noncomputable def ssprk2Map {X : Type*} [AddCommMonoid X] [Module ℝ X] (E : X → X) (V : X) : X :=
  (1 / 2 : ℝ) • V + (1 / 2 : ℝ) • E (E V)

theorem ssprk2Map_def {X : Type*} [AddCommMonoid X] [Module ℝ X] (E : X → X) (V : X) :
    ssprk2Map E V = (1 / 2 : ℝ) • V + (1 / 2 : ℝ) • E (E V) := rfl

/-- Local-closure MUSCL--minmod Euler stage map $\mathcal E_s^{\mathrm{loc}}(V)$ around
$\{N - 1, 0\}$. -/
noncomputable def localMusclEuler (N : ℕ) (alpha L s : ℝ) (V : Fin N → ℝ) (i : Fin N) : ℝ :=
  let i0 : Fin N := ⟨0, Fin.pos i⟩; let iLast : Fin N := ⟨N - 1, Nat.sub_lt (Fin.pos i) Nat.one_pos⟩
  let fHalf := periodicMusclFlux N alpha 1 V i0
  let fPrevHalf := periodicMusclFlux N alpha 1 V iLast
  let vhatLast := V iLast - alpha * L * fPrevHalf; let vhat0 := V i0 - L * (fHalf - fPrevHalf)
  let q := (vhatLast + alpha * vhat0) / (1 + alpha); if i.val = 0 then (1 - s) * vhat0 + s * q
  else if i.val = N - 1 then (1 - s) * vhatLast + s * q else 0

/-- Linear action on the fixed active minmod branch under local closure. -/
noncomputable def localMusclBranchFun (N : ℕ) (alpha L s : ℝ) (V : Fin N → ℝ) (i : Fin N) : ℝ :=
  let i0 : Fin N := ⟨0, Fin.pos i⟩; let iLast : Fin N := ⟨N - 1, Nat.sub_lt (Fin.pos i) Nat.one_pos⟩
  let iPrev2 : Fin N := ⟨N - 2, by have := Fin.pos i; omega⟩
  let fHalf := V i0; let fPrevHalf := V iLast + (V iLast - V iPrev2) / 2
  let vhatLast := V iLast - alpha * L * fPrevHalf; let vhat0 := V i0 - L * (fHalf - fPrevHalf)
  let q := (vhatLast + alpha * vhat0) / (1 + alpha); if i.val = 0 then (1 - s) * vhat0 + s * q
  else if i.val = N - 1 then (1 - s) * vhatLast + s * q else 0

/-- Bundled $\mathbb{R}$-linear operator for the active minmod branch of `localMusclEuler`. -/
noncomputable def localMusclBranchMap (N : ℕ) (alpha L s : ℝ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun := localMusclBranchFun N alpha L s
  map_add' U V := by ext i; dsimp [localMusclBranchFun]; split_ifs <;> ring
  map_smul' γ V := by ext i; dsimp [localMusclBranchFun]; split_ifs <;> ring

/-- Local-closure SSPRK2 update built from `localMusclEuler`. -/
noncomputable def localMusclSSPRK2 (N : ℕ) (alpha L s : ℝ) (V : Fin N → ℝ) : Fin N → ℝ :=
  (1 / 2 : ℝ) • V + (1 / 2 : ℝ) • localMusclEuler N alpha L s (localMusclEuler N alpha L s V)

@[simp, grind =]
theorem localMusclBranchMap_apply (N : ℕ) (alpha L s : ℝ) (V : Fin N → ℝ) (i : Fin N) :
    localMusclBranchMap N alpha L s V i = localMusclBranchFun N alpha L s V i := rfl

theorem localMusclSSPRK2_eq_ssprk2Map (N : ℕ) (alpha L s : ℝ) (V : Fin N → ℝ) :
    localMusclSSPRK2 N alpha L s V = ssprk2Map (localMusclEuler N alpha L s) V := rfl

private lemma oneCutForwardDist_scale (N : ℕ) (alpha h : ℝ) (i : Fin N) :
    oneCutForwardDist N alpha h i = h * oneCutForwardDist N alpha 1 i := by
  unfold oneCutForwardDist; split_ifs <;> ring

private lemma oneCutRightHalfWidth_scale (N : ℕ) (alpha h : ℝ) (i : Fin N) :
    oneCutRightHalfWidth N alpha h i = h * oneCutRightHalfWidth N alpha 1 i := by
  unfold oneCutRightHalfWidth oneCutCellWidth; split_ifs <;> ring

theorem periodicMusclSlope_scale {N : ℕ} (alpha : ℝ) {h : ℝ} (hh : 0 < h)
    (U : Fin N → ℝ) (i : Fin N) :
    periodicMusclSlope N alpha h U i = h⁻¹ * periodicMusclSlope N alpha 1 U i := by
  have := hh.ne'; unfold periodicMusclSlope oneCutBackwardDist
  rw [oneCutForwardDist_scale N alpha h (prevIdx i), oneCutForwardDist_scale N alpha h i,
    show (U i - U (prevIdx i)) / (h * oneCutForwardDist N alpha 1 (prevIdx i)) = h⁻¹ *
      ((U i - U (prevIdx i)) / oneCutForwardDist N alpha 1 (prevIdx i)) by field_simp,
    show (U (nextIdx i) - U i) / (h * oneCutForwardDist N alpha 1 i) =
      h⁻¹ * ((U (nextIdx i) - U i) / oneCutForwardDist N alpha 1 i) by field_simp, minmod_smul]

theorem periodicMusclFlux_scale {N : ℕ} (alpha : ℝ) {h : ℝ} (hh : 0 < h)
    (U : Fin N → ℝ) (i : Fin N) :
    periodicMusclFlux N alpha h U i = periodicMusclFlux N alpha 1 U i := by
  have := hh.ne'; unfold periodicMusclFlux
  rw [periodicMusclSlope_scale alpha hh, oneCutRightHalfWidth_scale N alpha h i]; field_simp

theorem periodicMusclEuler_scale {N : ℕ} {alpha : ℝ} (hα : alpha ≠ 0) (L : ℝ) {h : ℝ}
    (hh : 0 < h) (U : Fin N → ℝ) : periodicMusclEuler N alpha h (alpha * L * h) U =
      periodicMusclEuler N alpha 1 (alpha * L) U := by
  have := hh.ne'; ext i; unfold periodicMusclEuler oneCutCellWidth
  rw [periodicMusclFlux_scale alpha hh U i, periodicMusclFlux_scale alpha hh U (prevIdx i)]
  split_ifs <;> field_simp

theorem periodicMusclSlope_smul (N : ℕ) (alpha h γ : ℝ) (U : Fin N → ℝ) (i : Fin N) :
    periodicMusclSlope N alpha h (γ • U) i = γ * periodicMusclSlope N alpha h U i := by
  unfold periodicMusclSlope; simp only [Pi.smul_apply, smul_eq_mul]
  rw [show (γ * U i - γ * U (prevIdx i)) / oneCutBackwardDist N alpha h i = γ * ((U i -
      U (prevIdx i)) / oneCutBackwardDist N alpha h i) by ring, show (γ * U (nextIdx i) - γ * U i) /
      oneCutForwardDist N alpha h i = γ * ((U (nextIdx i) - U i) / oneCutForwardDist N alpha h i)
      by ring, minmod_smul]

theorem periodicMusclFlux_smul (N : ℕ) (alpha h γ : ℝ) (U : Fin N → ℝ) (i : Fin N) :
    periodicMusclFlux N alpha h (γ • U) i = γ * periodicMusclFlux N alpha h U i := by
  simp only [Pi.smul_apply, smul_eq_mul, periodicMusclFlux, periodicMusclSlope_smul]; ring

theorem periodicMusclEuler_smul (N : ℕ) (alpha h dt γ : ℝ) (U : Fin N → ℝ) :
    periodicMusclEuler N alpha h dt (γ • U) = γ • periodicMusclEuler N alpha h dt U := by
  ext i; simp only [Pi.smul_apply, smul_eq_mul, periodicMusclEuler, periodicMusclFlux_smul]; ring

theorem twoCellMerge_smul (N : ℕ) (alpha γ : ℝ) (U : Fin N → ℝ) :
    twoCellMerge N alpha (γ • U) = γ • twoCellMerge N alpha U := by
  ext i; simp only [Pi.smul_apply, smul_eq_mul, twoCellMerge]; split_ifs <;> ring

/-- Global real-scalar homogeneity of the blended periodic MUSCL--minmod Euler stage map
$\mathcal E_s(\gamma V) = \gamma \mathcal E_s(V)$ for all $\gamma \in \mathbb{R}$. -/
theorem blendedPeriodicMusclEuler_smul (N : ℕ) (alpha h dt s γ : ℝ) (V : Fin N → ℝ) :
    blendedPeriodicMusclEuler N alpha h dt s (γ • V) =
      γ • blendedPeriodicMusclEuler N alpha h dt s V := by
  ext i; simp only [blendedPeriodicMusclEuler, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    periodicMusclEuler_smul, twoCellMerge_smul]; ring

theorem localMusclEuler_smul (N : ℕ) (alpha L s γ : ℝ) (V : Fin N → ℝ) :
    localMusclEuler N alpha L s (γ • V) = γ • localMusclEuler N alpha L s V := by
  ext i; simp only [Pi.smul_apply, smul_eq_mul, localMusclEuler, periodicMusclFlux_smul]
  split_ifs <;> ring

theorem ssprk2Map_smul {X : Type*} [AddCommMonoid X] [Module ℝ X] (E : X → X)
    (hE : ∀ (γ : ℝ) (x : X), E (γ • x) = γ • E x) (γ : ℝ) (V : X) :
    ssprk2Map E (γ • V) = γ • ssprk2Map E V := by
  unfold ssprk2Map; rw [hE, hE]; module

theorem ssprk2Map_eigenvalue {X : Type*} [AddCommMonoid X] [Module ℝ X] (E : X → X)
    {v : X} {ν : ℝ} (hHom : E (ν • v) = ν • E v) (hv : E v = ν • v) :
    ssprk2Map E v = ((1 + ν ^ 2) / 2) • v := by unfold ssprk2Map; rw [hv, hHom, hv]; module

theorem ssprk2Map_eigenvalue_of_homog {X : Type*} [AddCommMonoid X] [Module ℝ X] (E : X → X)
    (hE : ∀ (γ : ℝ) (x : X), E (γ • x) = γ • E x) {v : X} {ν : ℝ} (hv : E v = ν • v) :
    ssprk2Map E v = ((1 + ν ^ 2) / 2) • v := ssprk2Map_eigenvalue E (hE ν v) hv

end PeriodicMeshAndOperators

/-! ### 3. Localized MUSCL--Minmod Crossing on a Fixed Minmod Branch -/

section MusclCrossingTheorem

/-- Denominator polynomial of `musclLocalThreshold`. -/
def musclLocalDenom (alpha L : ℝ) : ℝ :=
  3 * L ^ 2 * alpha ^ 2 + 3 * L ^ 2 * alpha - 6 * L * alpha ^ 2 -
    8 * L * alpha - 4 * L + 4 * alpha + 4

theorem musclLocalDenom_def (alpha L : ℝ) :
    musclLocalDenom alpha L =
      3 * L ^ 2 * alpha ^ 2 + 3 * L ^ 2 * alpha - 6 * L * alpha ^ 2 -
        8 * L * alpha - 4 * L + 4 * alpha + 4 := rfl

/-- Localized MUSCL--minmod redistribution threshold $s_{\mathrm M}^{\mathrm{loc}}(\alpha, L)$. -/
noncomputable def musclLocalThreshold (alpha L : ℝ) : ℝ :=
  (L - 2) * (1 + alpha) * (3 * L * alpha - 4) / musclLocalDenom alpha L

theorem musclLocalThreshold_def (alpha L : ℝ) :
    musclLocalThreshold alpha L =
      (L - 2) * (1 + alpha) * (3 * L * alpha - 4) / musclLocalDenom alpha L := rfl

/-- Canonical localized cut-cell branch vector with $v_0 = 1$, $v_{N-1} = \alpha a$, and $v_i = 0$
for $1 \le i \le N - 2$. -/
def localizedBranchVec (N : ℕ) (alpha a : ℝ) (i : Fin N) : ℝ :=
  if i.val = 0 then 1 else if i.val = N - 1 then alpha * a else 0

@[simp, grind =]
theorem localizedBranchVec_zero {N : ℕ} (hN : 1 ≤ N) (alpha a : ℝ) :
    localizedBranchVec N alpha a ⟨0, by omega⟩ = 1 := by simp [localizedBranchVec]

@[simp, grind =]
theorem localizedBranchVec_last {N : ℕ} (hN : 2 ≤ N) (alpha a : ℝ) :
    localizedBranchVec N alpha a ⟨N - 1, by omega⟩ = alpha * a := by
  simp [localizedBranchVec, show N - 1 ≠ 0 by omega]

theorem localizedBranchVec_interior {N : ℕ} {alpha a : ℝ} {i : Fin N}
    (hi0 : i.val ≠ 0) (hiN : i.val ≠ N - 1) :
    localizedBranchVec N alpha a i = 0 := by simp [localizedBranchVec, hi0, hiN]

theorem localizedBranchVec_ne_zero {N : ℕ} (hN : 1 ≤ N) (alpha a : ℝ) :
    localizedBranchVec N alpha a ≠ 0 := by
  intro h; have h0 := congrFun h (⟨0, by omega⟩ : Fin N)
  rw [localizedBranchVec_zero hN] at h0; exact one_ne_zero h0

theorem musclLocalDenom_lt_neg {alpha L : ℝ} (hL : 2 < L) (hα0 : 0 < alpha)
    (hα1 : alpha < (L - 1) / (2 * L ^ 2)) : musclLocalDenom alpha L < -(L - 1) := by
  have h1 : alpha * (2 * L ^ 2) < L - 1 := (lt_div_iff₀ (by positivity)).mp hα1
  have hα_lt_one : alpha < 1 :=
    lt_of_lt_of_le hα1 (div_le_one_of_le₀ (by nlinarith) (by positivity))
  have hsq : alpha ^ 2 < alpha := by nlinarith
  have hdecomp : musclLocalDenom alpha L = -4 * (L - 1) + alpha * (3 * L ^ 2 - 8 * L + 4) +
      alpha ^ 2 * (3 * L ^ 2 - 6 * L) := by unfold musclLocalDenom; ring
  linarith [mul_lt_mul_of_pos_left (by linarith : 3 * L ^ 2 - 8 * L + 4 < 3 * L ^ 2) hα0,
    lt_trans (mul_lt_mul_of_pos_right hsq (by nlinarith : 0 < 3 * L ^ 2 - 6 * L))
      (mul_lt_mul_of_pos_left (by linarith : 3 * L ^ 2 - 6 * L < 3 * L ^ 2) hα0)]

theorem musclLocalDenom_ne_zero {alpha L : ℝ} (hL : 2 < L) (hα0 : 0 < alpha)
    (hα1 : alpha < (L - 1) / (2 * L ^ 2)) : musclLocalDenom alpha L ≠ 0 := by
  linarith [musclLocalDenom_lt_neg hL hα0 hα1]

theorem musclLocalThreshold_pos_and_lt_one {alpha L : ℝ} (hL : 2 < L) (hα0 : 0 < alpha)
    (hα1 : alpha < (L - 1) / (2 * L ^ 2)) :
    0 < musclLocalThreshold alpha L ∧ musclLocalThreshold alpha L < 1 := by
  have ⟨hD_neg, h1⟩ : musclLocalDenom alpha L < 0 ∧ alpha * (2 * L ^ 2) < L - 1 :=
    ⟨by linarith [musclLocalDenom_lt_neg hL hα0 hα1], (lt_div_iff₀ (by positivity)).mp hα1⟩
  have hLα : L * alpha < 1 / 2 := by nlinarith
  have hdiff : musclLocalDenom alpha L - (L - 2) * (1 + alpha) * (3 * L * alpha - 4) =
      2 * (L - 2) * alpha - 4 := by unfold musclLocalDenom; ring
  exact ⟨div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith))
    (by linarith)) hD_neg, (div_lt_one_of_neg hD_neg).mpr (by linarith)⟩

theorem localMusclBranchMap_localizedBranchVec {N : ℕ} (hN : 3 ≤ N) (alpha L s a : ℝ) :
    localMusclBranchMap N alpha L s (localizedBranchVec N alpha a) = fun i : Fin N ↦
      let vhatLast := alpha * a - (3 / 2 : ℝ) * alpha ^ 2 * L * a
      let vhat0 := 1 - L + (3 / 2 : ℝ) * alpha * L * a
      let q := (vhatLast + alpha * vhat0) / (1 + alpha); if i.val = 0 then (1 - s) * vhat0 + s * q
      else if i.val = N - 1 then (1 - s) * vhatLast + s * q else 0 := by
  ext i; rw [localMusclBranchMap_apply]; dsimp [localMusclBranchFun]
  rw [localizedBranchVec_zero (by omega), localizedBranchVec_last (by omega),
    localizedBranchVec_interior (by change N - 2 ≠ 0; omega) (by change N - 2 ≠ N - 1; omega)]
  split_ifs <;> ring

/-- Exact crossing and uniqueness equivalence on the active minmod branch. -/
theorem localMusclBranchMap_eq_neg_iff {N : ℕ} (hN : 3 ≤ N) {alpha L : ℝ}
    (hα : 0 < alpha) (hD : musclLocalDenom alpha L ≠ 0) (s a : ℝ) {v : Fin N → ℝ}
    (hv0 : v ⟨0, by omega⟩ = 1) (hvLast : v ⟨N - 1, by omega⟩ = alpha * a) :
    localMusclBranchMap N alpha L s v = -v ↔
      v = localizedBranchVec N alpha a ∧ a = (L - 2) / 2 ∧
        s = musclLocalThreshold alpha L := by
  have h1α : 1 + alpha ≠ 0 := by linarith
  constructor
  · intro heq
    have hv_eq : v = localizedBranchVec N alpha a := by
      ext i; unfold localizedBranchVec; split_ifs with h0 hLast
      · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, hv0]
      · rw [show i = ⟨N - 1, by omega⟩ from Fin.ext hLast, hvLast]
      · have hi := congrFun heq i; rw [localMusclBranchMap_apply] at hi
        dsimp [localMusclBranchFun] at hi; split_ifs at hi; linarith
    rw [hv_eq, localMusclBranchMap_localizedBranchVec hN] at heq
    set vhatLast := alpha * a - (3 / 2 : ℝ) * alpha ^ 2 * L * a
    set vhat0 := 1 - L + (3 / 2 : ℝ) * alpha * L * a
    set q := (vhatLast + alpha * vhat0) / (1 + alpha)
    have hrow0 : (1 - s) * vhat0 + s * q = -1 := by
      simpa [localizedBranchVec] using congrFun heq ⟨0, by omega⟩
    have hrowLast : (1 - s) * vhatLast + s * q = -(alpha * a) := by
      simpa [localizedBranchVec, show N - 1 ≠ 0 by omega] using congrFun heq ⟨N - 1, by omega⟩
    have hlhs : ((1 - s) * vhatLast + s * q) + alpha * ((1 - s) * vhat0 + s * q) =
        alpha * (a + 1 - L) := by dsimp [q, vhatLast, vhat0]; field_simp; ring
    have ha : a = (L - 2) / 2 := by
      rw [hrowLast, hrow0] at hlhs
      linarith [(mul_eq_zero.mp (by linarith : alpha * (2 * a - (L - 2)) = 0)).resolve_left hα.ne']
    refine ⟨hv_eq, ha, ?_⟩; dsimp [q, vhatLast, vhat0] at hrow0; rw [ha] at hrow0
    have hid : 4 * (1 + alpha) * ((1 - s) * (1 - L + 3 / 2 * alpha * L * ((L - 2) / 2)) +
        s * ((alpha * ((L - 2) / 2) - 3 / 2 * alpha ^ 2 * L * ((L - 2) / 2) +
          alpha * (1 - L + 3 / 2 * alpha * L * ((L - 2) / 2))) / (1 + alpha))) -
        4 * (1 + alpha) * (-1) = (L - 2) * (1 + alpha) * (3 * L * alpha - 4) -
        musclLocalDenom alpha L * s := by unfold musclLocalDenom; field_simp; ring
    unfold musclLocalThreshold; exact (eq_div_iff hD).mpr (by rw [mul_comm]; linarith [hrow0 ▸ hid])
  · rintro ⟨rfl, rfl, rfl⟩
    rw [localMusclBranchMap_localizedBranchVec hN]; set sM := musclLocalThreshold alpha L
    have hsD : sM * musclLocalDenom alpha L = (L - 2) * (1 + alpha) * (3 * L * alpha - 4) :=
      div_mul_cancel₀ _ hD
    set vhatLast := alpha * ((L - 2) / 2) - (3 / 2 : ℝ) * alpha ^ 2 * L * ((L - 2) / 2)
    set vhat0 := 1 - L + (3 / 2 : ℝ) * alpha * L * ((L - 2) / 2)
    set q := (vhatLast + alpha * vhat0) / (1 + alpha)
    have hdiv0 : ∀ x, x * musclLocalDenom alpha L = 0 → x = 0 :=
      fun x hx ↦ (mul_eq_zero.mp hx).resolve_right hD
    have hrow0 : (1 - sM) * vhat0 + sM * q = -1 := by
      linarith [hdiv0 _ (by
        rw [show ((1 - sM) * vhat0 + sM * q + 1) * musclLocalDenom alpha L =
          (musclLocalDenom alpha L - sM * musclLocalDenom alpha L) * vhat0 +
          (sM * musclLocalDenom alpha L) * q + musclLocalDenom alpha L by ring, hsD]
        dsimp [q, vhatLast, vhat0]; unfold musclLocalDenom; field_simp; ring)]
    have hrowLast : (1 - sM) * vhatLast + sM * q = -(alpha * ((L - 2) / 2)) := by
      linarith [hdiv0 _ (by
        rw [show ((1 - sM) * vhatLast + sM * q + alpha * ((L - 2) / 2)) * musclLocalDenom alpha L =
          (musclLocalDenom alpha L - sM * musclLocalDenom alpha L) * vhatLast +
          (sM * musclLocalDenom alpha L) * q + alpha * ((L - 2) / 2) * musclLocalDenom alpha L by
          ring, hsD]; dsimp [q, vhatLast, vhat0]; unfold musclLocalDenom; field_simp; ring)]
    ext i; simp only [Pi.neg_apply, localizedBranchVec]
    split_ifs <;> [exact hrow0; exact hrowLast; exact neg_zero.symm]

/-- Agreement of `localMusclEuler` with `localMusclBranchMap` on the active minmod branch. -/
theorem localMusclEuler_eq_localMusclBranchMap_on_branch {N : ℕ} (hN : 3 ≤ N)
    {alpha L : ℝ} (hα : 0 < alpha) (s : ℝ) {V : Fin N → ℝ}
    (hcut : (V ⟨0, by omega⟩ - V ⟨N - 1, by omega⟩) *
      (V ⟨1, by omega⟩ - V ⟨0, by omega⟩) ≤ 0)
    (hup_pos : 0 < V ⟨N - 1, by omega⟩ - V ⟨N - 2, by omega⟩)
    (hup_le : V ⟨N - 1, by omega⟩ - V ⟨N - 2, by omega⟩ ≤
      (V ⟨0, by omega⟩ - V ⟨N - 1, by omega⟩) / ((1 + alpha) / 2)) :
    localMusclEuler N alpha L s V = localMusclBranchMap N alpha L s V := by
  have h1α : 0 < (1 + alpha) / 2 := by positivity
  ext i; rw [localMusclBranchMap_apply]; dsimp [localMusclEuler, localMusclBranchFun]
  have hslope0 : periodicMusclSlope N alpha 1 V ⟨0, Fin.pos i⟩ = 0 := by
    unfold periodicMusclSlope
    rw [prevIdx_zero (by omega), nextIdx_zero (by omega), oneCutBackwardDist_zero (by omega)
      alpha 1, oneCutForwardDist_zero (by omega) alpha 1, mul_one]
    exact minmod_eq_zero_of_mul_nonpos (by
      rw [show ((V ⟨0, by omega⟩ - V ⟨N - 1, by omega⟩) / ((1 + alpha) / 2)) *
        ((V ⟨1, by omega⟩ - V ⟨0, by omega⟩) / ((1 + alpha) / 2)) =
        ((V ⟨0, by omega⟩ - V ⟨N - 1, by omega⟩) * (V ⟨1, by omega⟩ - V ⟨0, by omega⟩)) /
        ((1 + alpha) / 2) ^ 2 by field_simp]
      exact div_nonpos_of_nonpos_of_nonneg hcut (sq_nonneg _))
  have hslopeLast : periodicMusclSlope N alpha 1 V ⟨N - 1, Nat.sub_lt (Fin.pos i) Nat.one_pos⟩ =
      V ⟨N - 1, Nat.sub_lt (Fin.pos i) Nat.one_pos⟩ -
        V ⟨N - 2, by have := Fin.pos i; omega⟩ := by
    unfold periodicMusclSlope
    rw [prevIdx_last hN, nextIdx_last (by omega), oneCutBackwardDist_last hN alpha 1,
      oneCutForwardDist_last (by omega) alpha 1, div_one, mul_one]
    exact minmod_eq_fst_of_pos_of_le hup_pos hup_le
  unfold periodicMusclFlux; rw [hslope0, zero_mul, add_zero, hslopeLast,
    oneCutRightHalfWidth_ne_zero (by change N - 1 ≠ 0; omega) alpha 1, mul_one_div]

private lemma localMusclEuler_branch_of_bounds {N : ℕ} (hN : 3 ≤ N) {alpha L : ℝ}
    (hα : 0 < alpha) (hα1 : alpha < 1) (s a : ℝ) (ha_pos : 0 < a) (hva : alpha * a < 1 / 2) :
    localMusclEuler N alpha L s (localizedBranchVec N alpha a) =
      localMusclBranchMap N alpha L s (localizedBranchVec N alpha a) := by
  have h1 : localizedBranchVec N alpha a ⟨1, by omega⟩ = 0 :=
    localizedBranchVec_interior (by change 1 ≠ 0; omega) (by change 1 ≠ N - 1; omega)
  have hN2 : localizedBranchVec N alpha a ⟨N - 2, by omega⟩ = 0 :=
    localizedBranchVec_interior (by change N - 2 ≠ 0; omega) (by change N - 2 ≠ N - 1; omega)
  refine localMusclEuler_eq_localMusclBranchMap_on_branch hN hα s ?_ ?_ ?_
  · rw [localizedBranchVec_zero (by omega), localizedBranchVec_last (by omega), h1]; nlinarith
  · rw [localizedBranchVec_last (by omega), hN2, sub_zero]; exact mul_pos hα ha_pos
  · rw [localizedBranchVec_last (by omega), hN2, localizedBranchVec_zero (by omega), sub_zero,
      le_div_iff₀ (by positivity)]; nlinarith

/-- Consistency of the genuine nonlinear `localMusclEuler` operator with the active minmod
branch at the crossing vector $v$ and threshold $s_{\mathrm M}^{\mathrm{loc}}(\alpha, L)$. -/
theorem localMusclEuler_crossing_consistent {N : ℕ} (hN : 3 ≤ N) {alpha L : ℝ}
    (hL : 2 < L) (hα0 : 0 < alpha) (hα1 : alpha < (L - 1) / (2 * L ^ 2)) :
    let v := localizedBranchVec N alpha ((L - 2) / 2)
    let sM := musclLocalThreshold alpha L
    0 < sM ∧ sM < 1 ∧
      localMusclEuler N alpha L sM v = localMusclBranchMap N alpha L sM v ∧
      localMusclEuler N alpha L sM v = -v := by
  intro v sM
  obtain ⟨hs_pos, hs_lt⟩ := musclLocalThreshold_pos_and_lt_one hL hα0 hα1
  have ⟨hD, h1⟩ : musclLocalDenom alpha L ≠ 0 ∧ alpha * (2 * L ^ 2) < L - 1 :=
    ⟨musclLocalDenom_ne_zero hL hα0 hα1, (lt_div_iff₀ (by positivity)).mp hα1⟩
  have hbranch := localMusclEuler_branch_of_bounds hN (L := L) hα0
    (lt_of_lt_of_le hα1 (div_le_one_of_le₀ (by nlinarith) (by positivity)))
    sM ((L - 2) / 2) (by linarith) (by nlinarith)
  exact ⟨hs_pos, hs_lt, hbranch, hbranch.trans ((localMusclBranchMap_eq_neg_iff hN hα0 hD sM
    ((L - 2) / 2) (localizedBranchVec_zero (by omega) _ _)
    (localizedBranchVec_last (by omega) _ _)).mpr ⟨rfl, rfl, rfl⟩)⟩

theorem exists_localMusclEuler_crossing_consistent {N : ℕ} (hN : 3 ≤ N) {L : ℝ} (hL : 2 < L) :
    ∃ α₀ > 0, ∀ alpha, 0 < alpha → alpha < α₀ →
      let v := localizedBranchVec N alpha ((L - 2) / 2)
      let sM := musclLocalThreshold alpha L
      0 < sM ∧ sM < 1 ∧ localMusclEuler N alpha L sM v = -v :=
  ⟨(L - 1) / (2 * L ^ 2), div_pos (by linarith) (by positivity), fun alpha hα0 hα1 ↦
    let ⟨h1, h2, _, h4⟩ := localMusclEuler_crossing_consistent hN hL hα0 hα1; ⟨h1, h2, h4⟩⟩

private lemma abs_musclLocalThreshold_rem_le {alpha L : ℝ} (hL : 2 < L) (hα0 : 0 < alpha)
    (hα1 : alpha < (L - 1) / (2 * L ^ 2)) :
    |musclLocalThreshold alpha L -
      ((L - 2) / (L - 1) - (L * (L - 2) / (4 * (L - 1) ^ 2)) * alpha)| ≤
      ((L - 2) * (|12 * L * (L - 1) ^ 2 - 12 * L * (L - 1) * (L - 2) +
        L * (3 * L ^ 2 - 8 * L + 4)| + 3 * L ^ 2 * (L - 2)) / (4 * (L - 1) ^ 3)) * alpha ^ 2 := by
  have ⟨hL_pos, hL2_pos, hL1_pos⟩ : 0 < L ∧ 0 < L - 2 ∧ 0 < L - 1 :=
    ⟨by linarith, by linarith, by linarith⟩
  have hD_lt : musclLocalDenom alpha L < -(L - 1) := musclLocalDenom_lt_neg hL hα0 hα1
  have ⟨hD_ne, hL1_ne⟩ : musclLocalDenom alpha L ≠ 0 ∧ L - 1 ≠ 0 := ⟨by linarith, hL1_pos.ne'⟩
  have hα_lt_one : alpha < 1 :=
    lt_of_lt_of_le hα1 (div_le_one_of_le₀ (by nlinarith) (by positivity))
  set P₀ : ℝ := 12 * L * (L - 1) ^ 2 - 12 * L * (L - 1) * (L - 2) + L * (3 * L ^ 2 - 8 * L + 4)
  have hnum : ((L - 2) * (1 + alpha) * (3 * L * alpha - 4)) * (4 * (L - 1) ^ 2) -
      (4 * (L - 2) * (L - 1) - L * (L - 2) * alpha) * musclLocalDenom alpha L =
      (L - 2) * (P₀ + 3 * L ^ 2 * (L - 2) * alpha) * alpha ^ 2 := by
    unfold musclLocalDenom; dsimp [P₀]; ring
  rw [show musclLocalThreshold alpha L -
      ((L - 2) / (L - 1) - (L * (L - 2) / (4 * (L - 1) ^ 2)) * alpha) =
      ((L - 2) * (P₀ + 3 * L ^ 2 * (L - 2) * alpha) /
        (4 * (L - 1) ^ 2 * musclLocalDenom alpha L)) * alpha ^ 2 by
      unfold musclLocalThreshold
      rw [show (L - 2) * (1 + alpha) * (3 * L * alpha - 4) / musclLocalDenom alpha L -
          ((L - 2) / (L - 1) - (L * (L - 2) / (4 * (L - 1) ^ 2)) * alpha) =
          (((L - 2) * (1 + alpha) * (3 * L * alpha - 4)) * (4 * (L - 1) ^ 2) -
            (4 * (L - 2) * (L - 1) - L * (L - 2) * alpha) * musclLocalDenom alpha L) /
            (4 * (L - 1) ^ 2 * musclLocalDenom alpha L) by field_simp, hnum, mul_div_right_comm],
    abs_mul, abs_div, abs_mul, abs_of_pos hL2_pos, abs_sq]
  have hP_le : |P₀ + 3 * L ^ 2 * (L - 2) * alpha| ≤ |P₀| + 3 * L ^ 2 * (L - 2) :=
    le_trans (abs_add_le _ _) (by
      rw [abs_of_pos (by positivity : 0 < 3 * L ^ 2 * (L - 2) * alpha)]
      linarith [mul_le_of_le_one_right (by positivity : 0 ≤ 3 * L ^ 2 * (L - 2)) hα_lt_one.le])
  have hden_ge : 4 * (L - 1) ^ 3 ≤ |4 * (L - 1) ^ 2 * musclLocalDenom alpha L| := by
    rw [abs_mul, abs_of_pos (by positivity), abs_of_neg (by linarith)]; nlinarith
  exact mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left hP_le hL2_pos.le) (by positivity) hden_ge) (sq_nonneg alpha)

private lemma abs_musclLocalThreshold_sub_leading_le {alpha L : ℝ} (hL : 2 < L) (hα0 : 0 < alpha)
    (hα1 : alpha < (L - 1) / (2 * L ^ 2)) :
    |musclLocalThreshold alpha L - leadingThreshold L| ≤
      (L * (L - 2) / (4 * (L - 1) ^ 2) +
        (L - 2) * (|12 * L * (L - 1) ^ 2 - 12 * L * (L - 1) * (L - 2) +
          L * (3 * L ^ 2 - 8 * L + 4)| + 3 * L ^ 2 * (L - 2)) / (4 * (L - 1) ^ 3)) * alpha := by
  have ⟨hL_pos, hL2_pos, hL1_pos⟩ : 0 < L ∧ 0 < L - 2 ∧ 0 < L - 1 :=
    ⟨by linarith, by linarith, by linarith⟩
  have hα_lt_one : alpha < 1 :=
    lt_of_lt_of_le hα1 (div_le_one_of_le₀ (by nlinarith) (by positivity))
  set C₂ : ℝ := (L - 2) * (|12 * L * (L - 1) ^ 2 - 12 * L * (L - 1) * (L - 2) +
      L * (3 * L ^ 2 - 8 * L + 4)| + 3 * L ^ 2 * (L - 2)) / (4 * (L - 1) ^ 3)
  have hC2_le : C₂ * alpha ^ 2 ≤ C₂ * alpha :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by dsimp [C₂]; positivity)
  have htri := abs_sub (musclLocalThreshold alpha L - ((L - 2) / (L - 1) -
      (L * (L - 2) / (4 * (L - 1) ^ 2)) * alpha)) ((L * (L - 2) / (4 * (L - 1) ^ 2)) * alpha)
  rw [show musclLocalThreshold alpha L - ((L - 2) / (L - 1) - (L * (L - 2) /
      (4 * (L - 1) ^ 2)) * alpha) - (L * (L - 2) / (4 * (L - 1) ^ 2)) * alpha =
      musclLocalThreshold alpha L - leadingThreshold L by rw [leadingThreshold_def]; ring,
    abs_of_pos (by positivity : 0 < (L * (L - 2) / (4 * (L - 1) ^ 2)) * alpha)] at htri
  linarith [abs_musclLocalThreshold_rem_le hL hα0 hα1]

/-- Second-order asymptotic expansion of `musclLocalThreshold` as $\alpha \to 0^+$. -/
theorem musclLocalThreshold_asymptotics {L : ℝ} (hL : 2 < L) :
    (fun alpha : ℝ ↦ musclLocalThreshold alpha L -
      ((L - 2) / (L - 1) - (L * (L - 2) / (4 * (L - 1) ^ 2)) * alpha))
    =O[𝓝[>] 0] (fun alpha : ℝ ↦ alpha ^ 2) := by
  have ⟨hL_pos, hL2_pos, hL1_pos⟩ : 0 < L ∧ 0 < L - 2 ∧ 0 < L - 1 :=
    ⟨by linarith, by linarith, by linarith⟩
  refine Asymptotics.IsBigO.of_bound ((L - 2) * (|12 * L * (L - 1) ^ 2 -
      12 * L * (L - 1) * (L - 2) + L * (3 * L ^ 2 - 8 * L + 4)| + 3 * L ^ 2 * (L - 2)) /
      (4 * (L - 1) ^ 3)) ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < (L - 1) / (2 * L ^ 2))] with alpha hα
  simpa [Real.norm_eq_abs] using abs_musclLocalThreshold_rem_le hL hα.1 hα.2

/-- Trace $T(\alpha, s)$ of the $2 \times 2$ active-branch cut-cell block. -/
noncomputable def musclBranchTrace (alpha L s : ℝ) : ℝ :=
  ((1 - L) * (1 + alpha - s) + s) / (1 + alpha) + (1 - s) * (1 - (3 / 2 : ℝ) * alpha * L)

/-- Determinant $\Delta(\alpha, s)$ of the $2 \times 2$ active-branch cut-cell block. -/
noncomputable def musclBranchDet (alpha L s : ℝ) : ℝ :=
  (1 - L) * (1 - s) * (1 - (3 / 2 : ℝ) * alpha * L)

/-- Characteristic discriminant $T(\alpha, s)^2 - 4 \Delta(\alpha, s)$ of the active branch. -/
noncomputable def musclBranchDisc (alpha L s : ℝ) : ℝ :=
  musclBranchTrace alpha L s ^ 2 - 4 * musclBranchDet alpha L s

/-- Localized eigenvalue $\nu_{\mathrm M}(\alpha, s)$ on the active minmod branch. -/
noncomputable def musclLocalEigenvalue (alpha L s : ℝ) : ℝ :=
  (musclBranchTrace alpha L s - Real.sqrt (musclBranchDisc alpha L s)) / 2

/-- Partial derivative $\partial_s T(\alpha, s)$ of the active-branch trace with respect to $s$. -/
noncomputable def musclBranchTraceDeriv (alpha L : ℝ) : ℝ :=
  (L - (1 + alpha) * (1 - (3 / 2 : ℝ) * alpha * L)) / (1 + alpha)

/-- Partial derivative $\partial_s \Delta(\alpha, s)$ of the active-branch determinant. -/
noncomputable def musclBranchDetDeriv (alpha L : ℝ) : ℝ := (L - 1) * (1 - (3 / 2 : ℝ) * alpha * L)

/-- Derivative $\partial_s \nu_{\mathrm M}(\alpha, s)$ of the localized active-branch eigenvalue. -/
noncomputable def musclLocalEigenvalueDeriv (alpha L s : ℝ) : ℝ :=
  (musclBranchTraceDeriv alpha L -
    (musclBranchTrace alpha L s * musclBranchTraceDeriv alpha L - 2 * musclBranchDetDeriv alpha L) /
      Real.sqrt (musclBranchDisc alpha L s)) / 2

/-- Active-branch eigenvector $v_{\mathrm M}(\alpha, s)$ associated with
$\nu_{\mathrm M}(\alpha, s)$. -/
noncomputable def musclLocalEigenvector (N : ℕ) (alpha L s : ℝ) : Fin N → ℝ :=
  let m11 := (1 - s) * (1 - (3 / 2 : ℝ) * alpha * L) + s / (1 + alpha)
  let a := s * (L - 1) / ((1 + alpha) * (m11 - musclLocalEigenvalue alpha L s))
  localizedBranchVec N alpha a

theorem musclLocalEigenvector_ne_zero {N : ℕ} (hN : 1 ≤ N) (alpha L s : ℝ) :
    musclLocalEigenvector N alpha L s ≠ 0 := localizedBranchVec_ne_zero hN alpha _

/-- Eigenvector verification for `localMusclBranchMap` on `musclLocalEigenvector`. -/
theorem localMusclBranchMap_musclLocalEigenvector {N : ℕ} (hN : 3 ≤ N)
    {alpha L s : ℝ} (h1α : 1 + alpha ≠ 0) (hdisc : 0 ≤ musclBranchDisc alpha L s)
    (hm11 : (1 - s) * (1 - (3 / 2 : ℝ) * alpha * L) + s / (1 + alpha) -
      musclLocalEigenvalue alpha L s ≠ 0) :
    localMusclBranchMap N alpha L s (musclLocalEigenvector N alpha L s) =
      musclLocalEigenvalue alpha L s • musclLocalEigenvector N alpha L s := by
  set ν := musclLocalEigenvalue alpha L s
  set T := musclBranchTrace alpha L s; set Δ := musclBranchDet alpha L s
  set D₂ : ℝ := 2 * (1 + alpha) * (1 - s) - 3 * (1 + alpha) * (1 - s) * alpha * L + 2 * s -
    2 * (1 + alpha) * ν
  have hD2_eq : D₂ = 2 * (1 + alpha) * ((1 - s) * (1 - (3 / 2 : ℝ) * alpha * L) +
      s / (1 + alpha) - ν) := by dsimp [D₂]; field_simp
  have hD2_ne : D₂ ≠ 0 := by rw [hD2_eq]; exact mul_ne_zero (mul_ne_zero two_ne_zero h1α) hm11
  set a := 2 * s * (L - 1) / D₂; have haD : a * D₂ = 2 * s * (L - 1) := div_mul_cancel₀ _ hD2_ne
  have hchar : ν ^ 2 - T * ν + Δ = 0 := by
    rw [show ν = (T - Real.sqrt (musclBranchDisc alpha L s)) / 2 from rfl, show ((T - Real.sqrt
      (musclBranchDisc alpha L s)) / 2) ^ 2 - T * ((T - Real.sqrt (musclBranchDisc alpha L s)) / 2)
      + Δ = (Real.sqrt (musclBranchDisc alpha L s) ^ 2 - (T ^ 2 - 4 * Δ)) / 4 by ring,
      Real.sq_sqrt hdisc, show musclBranchDisc alpha L s = T ^ 2 - 4 * Δ from rfl,
      sub_self, zero_div]
  rw [show musclLocalEigenvector N alpha L s = localizedBranchVec N alpha a by
    unfold musclLocalEigenvector; dsimp [a]; rw [hD2_eq]; field_simp; ring,
    localMusclBranchMap_localizedBranchVec hN]
  ext i; simp only [Pi.smul_apply, smul_eq_mul, localizedBranchVec]; split_ifs with h0 hLast
  · set C₀ : ℝ := (1 - s) * (1 - L) + s * alpha * (1 - L) / (1 + alpha) - ν
    set C₁ : ℝ := alpha * (3 * L * (1 - s) * (1 + alpha) + 2 * s) / (2 * (1 + alpha))
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by rw [show (1 - s) * (1 - L + (3 / 2 : ℝ) * alpha * L *
      a) + s * ((alpha * a - (3 / 2 : ℝ) * alpha ^ 2 * L * a + alpha * (1 - L + (3 / 2 : ℝ) *
      alpha * L * a)) / (1 + alpha)) - ν * 1 = C₀ + C₁ * a by dsimp [C₀, C₁]; field_simp; ring,
      add_mul, mul_assoc C₁ a D₂, haD, show C₀ * D₂ + C₁ * (2 * s * (L - 1)) = 2 * (1 + alpha) *
      (ν ^ 2 - T * ν + Δ) by
        dsimp [C₀, C₁, D₂, T, Δ, musclBranchTrace, musclBranchDet]; field_simp; ring,
      hchar, mul_zero])).resolve_right hD2_ne)
  · refine sub_eq_zero.mp (by rw [show (1 - s) * (alpha * a - (3 / 2 : ℝ) * alpha ^ 2 * L * a) +
      s * ((alpha * a - (3 / 2 : ℝ) * alpha ^ 2 * L * a + alpha * (1 - L + (3 / 2 : ℝ) * alpha *
      L * a)) / (1 + alpha)) - ν * (alpha * a) = (a * D₂ - 2 * s * (L - 1)) * alpha /
      (2 * (1 + alpha)) by dsimp [D₂]; field_simp; ring, haD, sub_self, zero_mul, zero_div])
  · ring

/-- At $s = s_{\mathrm M}^{\mathrm{loc}}(\alpha, L)$, the active-branch eigenvalue equals $-1$. -/
theorem musclLocalEigenvalue_at_threshold {alpha L : ℝ} (hL : 2 < L) (hα0 : 0 < alpha)
    (hα1 : alpha < (L - 1) / (2 * L ^ 2)) :
    musclLocalEigenvalue alpha L (musclLocalThreshold alpha L) = -1 := by
  set s := musclLocalThreshold alpha L
  have ⟨hD, h1α⟩ : musclLocalDenom alpha L ≠ 0 ∧ 1 + alpha ≠ 0 :=
    ⟨musclLocalDenom_ne_zero hL hα0 hα1, by linarith⟩
  have hdet_eq : musclBranchDet alpha L s = -1 - musclBranchTrace alpha L s := by
    set num := (L - 2) * (1 + alpha) * (3 * L * alpha - 4); set den := musclLocalDenom alpha L
    have hpoly : (1 - L) * (den - num) * (1 - (3 / 2 : ℝ) * alpha * L) * (1 + alpha) +
        (1 + alpha) * den + ((1 - L) * ((1 + alpha) * den - num) + num + (den - num) *
        (1 - (3 / 2 : ℝ) * alpha * L) * (1 + alpha)) = 0 := by
      dsimp [num, den, musclLocalDenom]; ring
    linarith [show musclBranchDet alpha L s + 1 + musclBranchTrace alpha L s = 0 by
      unfold musclBranchDet musclBranchTrace
      rw [show s = num / den from rfl, show (1 - L) * (1 - num / den) *
        (1 - (3 / 2 : ℝ) * alpha * L) + 1 + (((1 - L) * (1 + alpha - num / den) + num / den) /
        (1 + alpha) + (1 - num / den) * (1 - (3 / 2 : ℝ) * alpha * L)) = ((1 - L) * (den - num) *
        (1 - (3 / 2 : ℝ) * alpha * L) * (1 + alpha) + (1 + alpha) * den + ((1 - L) *
        ((1 + alpha) * den - num) + num + (den - num) * (1 - (3 / 2 : ℝ) * alpha * L) *
        (1 + alpha))) / ((1 + alpha) * den) by field_simp, hpoly, zero_div]]
  have hT_gt : -2 < musclBranchTrace alpha L s := by
    obtain ⟨_, hs_lt⟩ := musclLocalThreshold_pos_and_lt_one hL hα0 hα1
    have hLα : L * alpha < 1 / 2 := by
      have : alpha * (2 * L ^ 2) < L - 1 := (lt_div_iff₀ (by positivity)).mp hα1; nlinarith
    linarith [show musclBranchDet alpha L s < 0 by
      unfold musclBranchDet
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)]
  unfold musclLocalEigenvalue
  rw [show musclBranchDisc alpha L s = (musclBranchTrace alpha L s + 2) ^ 2 by
    unfold musclBranchDisc; rw [hdet_eq]; ring, Real.sqrt_sq (by linarith)]; ring

/-- Differentiability and exact $s$-derivative of $\nu_{\mathrm M}(\alpha, s)$. -/
theorem hasDerivAt_musclLocalEigenvalue {alpha L s : ℝ} (h1α : 1 + alpha ≠ 0)
    (hdisc : 0 < musclBranchDisc alpha L s) :
    HasDerivAt (fun t ↦ musclLocalEigenvalue alpha L t)
      (musclLocalEigenvalueDeriv alpha L s) s := by
  have hdT : HasDerivAt (fun t ↦ musclBranchTrace alpha L t) (musclBranchTraceDeriv alpha L) s :=
    ((((hasDerivAt_id s).const_mul (musclBranchTraceDeriv alpha L)).const_add ((1 - L) +
      (1 - (3 / 2 : ℝ) * alpha * L))).congr_deriv (mul_one _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp; unfold musclBranchTrace musclBranchTraceDeriv; field_simp; ring)
  have hdΔ : HasDerivAt (fun t ↦ musclBranchDet alpha L t) (musclBranchDetDeriv alpha L) s :=
    ((((hasDerivAt_id s).const_mul (musclBranchDetDeriv alpha L)).const_add ((1 - L) *
      (1 - (3 / 2 : ℝ) * alpha * L))).congr_deriv (mul_one _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp; unfold musclBranchDet musclBranchDetDeriv; ring)
  have hdDisc : HasDerivAt (fun t ↦ musclBranchDisc alpha L t)
      (2 * musclBranchTrace alpha L s * musclBranchTraceDeriv alpha L -
        4 * musclBranchDetDeriv alpha L) s :=
    ((hdT.pow 2).sub (hdΔ.const_mul 4)).congr_deriv (by ring)
  have hdSqrt : HasDerivAt (fun t ↦ Real.sqrt (musclBranchDisc alpha L t))
      ((musclBranchTrace alpha L s * musclBranchTraceDeriv alpha L -
        2 * musclBranchDetDeriv alpha L) / Real.sqrt (musclBranchDisc alpha L s)) s :=
    (HasDerivAt.sqrt hdDisc hdisc.ne').congr_deriv (by
      have hne : Real.sqrt (musclBranchDisc alpha L s) ≠ 0 := Real.sqrt_ne_zero'.mpr hdisc
      field_simp; ring)
  unfold musclLocalEigenvalue musclLocalEigenvalueDeriv; exact (hdT.sub hdSqrt).div_const 2

private lemma abs_musclBranchDisc_sub_le {alpha L s : ℝ} (hL : 2 < L) (hα0 : 0 < alpha)
    (hα1 : alpha < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |musclBranchDisc alpha L s - (1 + (L - 1) * (1 - s)) ^ 2| ≤ 54 * L ^ 2 * alpha := by
  have ⟨h1α, hL2⟩ : 1 + alpha ≠ 0 ∧ 0 ≤ L ^ 2 := ⟨by linarith, sq_nonneg L⟩
  set A₀ : ℝ := 1 + (L - 1) * (1 - s)
  set T₀ : ℝ := 1 - (L - 1) * (1 - s)
  set P₁ : ℝ := -L * s - (3 / 2 : ℝ) * L * (1 - s) * (1 + alpha)
  have hdiff : musclBranchDisc alpha L s - A₀ ^ 2 =
      alpha * ((2 * T₀ * P₁ * (1 + alpha) + alpha * P₁ ^ 2) /
        (1 + alpha) ^ 2 - 6 * L * (L - 1) * (1 - s)) := by
    unfold musclBranchDisc musclBranchTrace musclBranchDet; dsimp [A₀, T₀, P₁]; field_simp; ring
  have ⟨hs1', h1α_le⟩ : 0 ≤ 1 - s ∧ 1 + alpha ≤ 2 := ⟨by linarith, by linarith⟩
  have hT0_abs : |T₀| ≤ L := by dsimp [T₀]; rw [abs_le]; constructor <;> nlinarith
  have hP1 : |P₁| ≤ 4 * L := by
    rw [show P₁ = -(L * s + (3 / 2 : ℝ) * L * (1 - s) * (1 + alpha)) by dsimp [P₁]; ring,
      abs_neg, abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left
      (by nlinarith : (3 / 2 : ℝ) * (1 - s) * (1 + alpha) ≤ 3) (by linarith : 0 ≤ L)]
  have hterm1 : |2 * T₀ * P₁ * (1 + alpha)| ≤ 32 * L ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (by linarith : 0 < 1 + alpha)]
    linarith [le_trans (mul_le_mul (mul_le_mul (by linarith : 2 * |T₀| ≤ 2 * L) hP1 (abs_nonneg _)
      (by positivity)) h1α_le (by positivity) (by positivity))
      (by ring_nf; rfl : 2 * L * (4 * L) * 2 ≤ 16 * L ^ 2)]
  have hterm2 : |alpha * P₁ ^ 2| ≤ 16 * L ^ 2 := by
    rw [abs_mul, abs_of_pos hα0, abs_sq]
    nlinarith [le_trans (sq_abs P₁).ge (pow_le_pow_left₀ (abs_nonneg _) hP1 2)]
  have hdiv : |(2 * T₀ * P₁ * (1 + alpha) + alpha * P₁ ^ 2) / (1 + alpha) ^ 2| ≤ 48 * L ^ 2 := by
    rw [abs_div, abs_of_pos (sq_pos_of_ne_zero h1α)]
    have hnum := le_trans (abs_add_le _ _) (add_le_add hterm1 hterm2)
    exact le_trans (div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one (by nlinarith))
      (by linarith)
  have hterm3 : |6 * L * (L - 1) * (1 - s)| ≤ 6 * L ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hs1')]; nlinarith
  rw [hdiff, abs_mul, abs_of_pos hα0]
  linarith [mul_le_mul_of_nonneg_left (le_trans (abs_sub _ _) (add_le_add hdiv hterm3)) hα0.le]

private lemma abs_musclBranchTrace_sub_le {alpha L s : ℝ} (hL : 2 < L) (hα0 : 0 < alpha)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |musclBranchTrace alpha L s - (1 - (L - 1) * (1 - s))| ≤ 4 * L * alpha := by
  have ⟨h1α, hs1'⟩ : 1 + alpha ≠ 0 ∧ 0 ≤ 1 - s := ⟨by linarith, by linarith⟩
  rw [show musclBranchTrace alpha L s - (1 - (L - 1) * (1 - s)) =
      alpha * (-L * s / (1 + alpha) - (3 / 2 : ℝ) * L * (1 - s)) by
        unfold musclBranchTrace; field_simp; ring, abs_mul, abs_of_pos hα0]
  have hbr : |-L * s / (1 + alpha) - (3 / 2 : ℝ) * L * (1 - s)| ≤ 4 * L := by
    rw [show -L * s / (1 + alpha) - (3 / 2 : ℝ) * L * (1 - s) =
        -(L * s / (1 + alpha) + (3 / 2 : ℝ) * L * (1 - s)) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
    have h1 : L * s ≤ L := by nlinarith
    have h2 : (3 / 2 : ℝ) * L * (1 - s) ≤ 3 / 2 * L := by nlinarith
    linarith [div_le_self (by positivity : 0 ≤ L * s) (by linarith : 1 ≤ 1 + alpha)]
  linarith [mul_le_mul_of_nonneg_left hbr hα0.le]

private lemma sqrt_musclBranchDisc_bounds {alpha L s : ℝ} (hL : 2 < L) (hα0 : 0 < alpha)
    (hα1 : alpha < 1 / (108 * L ^ 2)) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1 / 2 ≤ Real.sqrt (musclBranchDisc alpha L s) ∧
      |Real.sqrt (musclBranchDisc alpha L s) - (1 + (L - 1) * (1 - s))| ≤
        54 * L ^ 2 * alpha := by
  have hα_lt_one : alpha < 1 := lt_trans hα1 ((div_lt_one (by positivity)).mpr (by nlinarith))
  set A₀ : ℝ := 1 + (L - 1) * (1 - s)
  have ⟨hA_ge, h1⟩ : 1 ≤ A₀ ∧ alpha * (108 * L ^ 2) < 1 :=
    ⟨by dsimp [A₀]; nlinarith, (lt_div_iff₀ (by positivity)).mp hα1⟩
  have hlb := abs_musclBranchDisc_sub_le hL hα0 hα_lt_one hs0 hs1
  have hdisc_ge : (1 / 2 : ℝ) ≤ musclBranchDisc alpha L s := by
    have hA_sq : (1 : ℝ) ≤ (1 + (L - 1) * (1 - s)) ^ 2 := by nlinarith
    linarith [(abs_le.mp hlb).1]
  set R : ℝ := Real.sqrt (musclBranchDisc alpha L s)
  have hR_ge : 1 / 2 ≤ R := Real.le_sqrt_of_sq_le (by linarith)
  refine ⟨hR_ge, ?_⟩
  have hsq : (R - A₀) * (R + A₀) = musclBranchDisc alpha L s - A₀ ^ 2 := by
    rw [show (R - A₀) * (R + A₀) = R ^ 2 - A₀ ^ 2 by ring, Real.sq_sqrt (by linarith)]
  rw [eq_div_of_mul_eq (by linarith) hsq, abs_div, abs_of_pos (by linarith : 0 < R + A₀)]
  exact le_trans (div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one (by linarith)) (by linarith)

private lemma abs_musclLocalEigenvalue_sub_limit {alpha L s : ℝ} (hL : 2 < L) (hα0 : 0 < alpha)
    (hα1 : alpha < 1 / (108 * L ^ 2)) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |musclLocalEigenvalue alpha L s - (-(L - 1) * (1 - s))| ≤ 29 * L ^ 2 * alpha := by
  obtain ⟨_, hR_sub⟩ := sqrt_musclBranchDisc_bounds hL hα0 hα1 hs0 hs1
  have hT_sub := abs_musclBranchTrace_sub_le hL hα0 hs0 hs1
  set A₀ : ℝ := 1 + (L - 1) * (1 - s)
  set R : ℝ := Real.sqrt (musclBranchDisc alpha L s)
  rw [show musclLocalEigenvalue alpha L s - (-(L - 1) * (1 - s)) =
      ((musclBranchTrace alpha L s - (1 - (L - 1) * (1 - s))) - (R - A₀)) / 2 by
      unfold musclLocalEigenvalue; dsimp [R, A₀]; ring, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have hLL2 : L ≤ L ^ 2 := by nlinarith
  linarith [le_trans (abs_sub _ _) (by nlinarith :
    |musclBranchTrace alpha L s - (1 - (L - 1) * (1 - s))| + |R - A₀| ≤ 58 * L ^ 2 * alpha)]

private lemma abs_musclLocalEigenvalueDeriv_sub_le {alpha L s : ℝ} (hL : 2 < L)
    (hα0 : 0 < alpha) (hα1 : alpha < 1 / (108 * L ^ 2)) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |musclLocalEigenvalueDeriv alpha L s - (L - 1)| ≤ 72 * L ^ 3 * alpha := by
  have hα_lt_one : alpha < 1 := lt_trans hα1 ((div_lt_one (by positivity)).mpr (by nlinarith))
  have ⟨h1α, hL1_pos⟩ : 1 + alpha ≠ 0 ∧ 0 < L - 1 := ⟨by linarith, by linarith⟩
  obtain ⟨hR_ge, hR_sub⟩ := sqrt_musclBranchDisc_bounds hL hα0 hα1 hs0 hs1
  have hT_sub := abs_musclBranchTrace_sub_le hL hα0 hs0 hs1
  set A₀ : ℝ := 1 + (L - 1) * (1 - s)
  set R : ℝ := Real.sqrt (musclBranchDisc alpha L s)
  have hR_pos : 0 < R := by linarith
  have hT1_sub : |musclBranchTraceDeriv alpha L - (L - 1)| ≤ 2 * L * alpha := by
    rw [show musclBranchTraceDeriv alpha L - (L - 1) = alpha * (L * (1 + 3 * alpha) /
      (2 * (1 + alpha))) by unfold musclBranchTraceDeriv; field_simp; ring, abs_mul,
      abs_of_pos hα0, abs_of_pos (by positivity)]
    linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr
      (by nlinarith : L * (1 + 3 * alpha) ≤ 2 * L * (2 * (1 + alpha)))) hα0.le]
  have hT1_abs : |musclBranchTraceDeriv alpha L| ≤ 3 * L := by
    have htri := abs_add_le (musclBranchTraceDeriv alpha L - (L - 1)) (L - 1)
    rw [sub_add_cancel, abs_of_pos hL1_pos] at htri; nlinarith
  have hΔ1_sub : |musclBranchDetDeriv alpha L - (L - 1)| ≤ (3 / 2 : ℝ) * L ^ 2 * alpha := by
    rw [show musclBranchDetDeriv alpha L - (L - 1) = -((3 / 2 : ℝ) * alpha * L * (L - 1)) by
      unfold musclBranchDetDeriv; ring, abs_neg, abs_of_pos (by positivity)]; nlinarith
  set T₀ : ℝ := 1 - (L - 1) * (1 - s)
  have hT0_abs : |T₀| ≤ L := by dsimp [T₀]; rw [abs_le]; constructor <;> nlinarith
  set M : ℝ := musclBranchTrace alpha L s * musclBranchTraceDeriv alpha L -
      2 * musclBranchDetDeriv alpha L + (L - 1) * A₀
  have hM_abs : |M| ≤ 17 * L ^ 2 * alpha := by
    have h1 := mul_le_mul hT_sub hT1_abs (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul hT0_abs hT1_sub (abs_nonneg _) (by positivity)
    have h3 : |2 * (musclBranchDetDeriv alpha L - (L - 1))| ≤ 2 * (3 / 2 * L ^ 2 * alpha) := by
      rw [abs_mul, abs_of_pos two_pos]; exact mul_le_mul_of_nonneg_left hΔ1_sub two_pos.le
    rw [← abs_mul] at h1 h2
    rw [show M = (musclBranchTrace alpha L s - T₀) * musclBranchTraceDeriv alpha L +
      T₀ * (musclBranchTraceDeriv alpha L - (L - 1)) -
      2 * (musclBranchDetDeriv alpha L - (L - 1)) by dsimp [M, T₀, A₀]; ring]
    linarith [le_trans (abs_sub _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add h1 h2)) h3)]
  rw [show musclLocalEigenvalueDeriv alpha L s - (L - 1) =
      ((musclBranchTraceDeriv alpha L - (L - 1)) - (M + (L - 1) * (R - A₀)) / R) / 2 by
      have hR_ne : Real.sqrt (musclBranchDisc alpha L s) ≠ 0 := hR_pos.ne'
      unfold musclLocalEigenvalueDeriv; dsimp [M, R, A₀]; field_simp; ring,
    abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have hterm : |(L - 1) * (R - A₀)| ≤ L * (54 * L ^ 2 * alpha) := by
    rw [abs_mul, abs_of_pos hL1_pos]
    exact mul_le_mul (by linarith) hR_sub (abs_nonneg _) (by positivity)
  have hnumR : |M + (L - 1) * (R - A₀)| ≤ (17 * L ^ 2 + 54 * L ^ 3) * alpha :=
    le_trans (abs_add_le _ _) (by linarith)
  have hdivR : |(M + (L - 1) * (R - A₀)) / R| ≤ (34 * L ^ 2 + 108 * L ^ 3) * alpha := by
    rw [abs_div, abs_of_pos hR_pos]
    exact le_trans (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hR_ge) (by linarith)
  have ⟨hL_le, hL2_le⟩ : L ≤ L ^ 3 ∧ L ^ 2 ≤ L ^ 3 := ⟨by nlinarith, by nlinarith⟩
  linarith [le_trans (abs_sub _ _) (add_le_add hT1_sub hdivR), mul_le_mul_of_nonneg_right
    (by linarith : 2 * L + 34 * L ^ 2 + 108 * L ^ 3 ≤ 144 * L ^ 3) hα0.le]

/-- First-order asymptotic expansion $\partial_s \nu_{\mathrm M}(\alpha, s) = L - 1 + O(\alpha)$. -/
theorem isBigO_musclLocalEigenvalueDeriv_sub {L s : ℝ} (hL : 2 < L) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (fun alpha : ℝ ↦ musclLocalEigenvalueDeriv alpha L s - (L - 1)) =O[𝓝[>] 0] id := by
  refine Asymptotics.IsBigO.of_bound (72 * L ^ 3) ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (108 * L ^ 2))] with alpha hα
  simpa [Real.norm_eq_abs, abs_of_pos hα.1] using
    abs_musclLocalEigenvalueDeriv_sub_le hL hα.1 hα.2 hs0 hs1

/-- First-order asymptotic expansion along the localized crossing curve. -/
theorem isBigO_musclLocalEigenvalueDeriv_at_threshold_sub {L : ℝ} (hL : 2 < L) :
    (fun alpha : ℝ ↦ musclLocalEigenvalueDeriv alpha L (musclLocalThreshold alpha L) - (L - 1))
    =O[𝓝[>] 0] id := by
  refine Asymptotics.IsBigO.of_bound (72 * L ^ 3) ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (108 * L ^ 2))] with alpha hα
  obtain ⟨hs0, hs1⟩ := musclLocalThreshold_pos_and_lt_one hL hα.1 (by
    have h1 : alpha * (108 * L ^ 2) < 1 := (lt_div_iff₀ (by positivity)).mp hα.2
    rw [lt_div_iff₀ (by positivity)]; nlinarith)
  simpa [Real.norm_eq_abs, abs_of_pos hα.1] using
    abs_musclLocalEigenvalueDeriv_sub_le hL hα.1 hα.2 hs0.le hs1.le

/-- Transversality at the localized crossing:
$\partial_s \nu_{\mathrm M}(\alpha, s_{\mathrm M}^{\mathrm{loc}}) > 0$. -/
theorem eventually_pos_musclLocalEigenvalueDeriv_at_threshold {L : ℝ} (hL : 2 < L) :
    ∃ α₀ > 0, ∀ alpha, 0 < alpha → alpha < α₀ →
      0 < musclLocalEigenvalueDeriv alpha L (musclLocalThreshold alpha L) := by
  refine ⟨min (1 / (108 * L ^ 2)) ((L - 1) / (144 * L ^ 3)),
    lt_min (div_pos one_pos (by positivity)) (div_pos (by linarith) (by positivity)),
    fun alpha hα0 hα1 ↦ ?_⟩
  have hα_108 : alpha < 1 / (108 * L ^ 2) := lt_of_lt_of_le hα1 (min_le_left _ _)
  obtain ⟨hs0, hs1⟩ := musclLocalThreshold_pos_and_lt_one hL hα0 (by
    have h1_108 : alpha * (108 * L ^ 2) < 1 := (lt_div_iff₀ (by positivity)).mp hα_108
    rw [lt_div_iff₀ (by positivity)]; nlinarith)
  have h1_144 : alpha * (144 * L ^ 3) < L - 1 :=
    (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hα1 (min_le_right _ _))
  linarith [(abs_le.mp (abs_musclLocalEigenvalueDeriv_sub_le hL hα0 hα_108 hs0.le hs1.le)).1]

end MusclCrossingTheorem

/-! ### 4. SSPRK2 Crossing -/

section SSPRK2Crossing

/-- Real amplification factor $\frac{1 + \nu^2}{2}$ of the two-stage SSPRK2 method. -/
noncomputable def ssprk2Amplification (ν : ℝ) : ℝ := (1 + ν ^ 2) / 2

theorem ssprk2Amplification_le_one_iff (ν : ℝ) : ssprk2Amplification ν ≤ 1 ↔ |ν| ≤ 1 := by
  unfold ssprk2Amplification; rw [← sq_le_one_iff_abs_le_one]; constructor <;> intro h <;> linarith

@[simp, grind =]
theorem ssprk2Amplification_neg_one :
    ssprk2Amplification (-1) = 1 := by unfold ssprk2Amplification; norm_num

theorem one_lt_ssprk2Amplification_of_lt_neg_one {ν : ℝ} (hν : ν < -1) :
    1 < ssprk2Amplification ν := by unfold ssprk2Amplification; nlinarith

theorem localMusclSSPRK2_eigenvalue {N : ℕ} {alpha L s ν : ℝ} {v : Fin N → ℝ}
    (hv : localMusclEuler N alpha L s v = ν • v) :
    localMusclSSPRK2 N alpha L s v = ssprk2Amplification ν • v :=
  ssprk2Map_eigenvalue_of_homog (localMusclEuler N alpha L s) (localMusclEuler_smul N alpha L s) hv

theorem localMusclBranchMap_ssprk2_eigenvalue {N : ℕ} {alpha L s ν : ℝ} {v : Fin N → ℝ}
    (hv : localMusclBranchMap N alpha L s v = ν • v) :
    ssprk2Map (localMusclBranchMap N alpha L s) v = ssprk2Amplification ν • v :=
  ssprk2Map_eigenvalue_of_homog (localMusclBranchMap N alpha L s)
    (fun γ x ↦ (localMusclBranchMap N alpha L s).map_smul γ x) hv

theorem localMusclSSPRK2_crossing_threshold {N : ℕ} (hN : 3 ≤ N) {alpha L : ℝ}
    (hL : 2 < L) (hα0 : 0 < alpha) (hα1 : alpha < (L - 1) / (2 * L ^ 2)) :
    let v := localizedBranchVec N alpha ((L - 2) / 2)
    let sM := musclLocalThreshold alpha L
    localMusclSSPRK2 N alpha L sM v = v := by
  intro v sM
  obtain ⟨_, _, _, heig⟩ := localMusclEuler_crossing_consistent hN hL hα0 hα1
  have heig' : localMusclEuler N alpha L sM v = (-1 : ℝ) • v := by rw [heig]; ext i; simp [v]
  rw [localMusclSSPRK2_eigenvalue heig', ssprk2Amplification_neg_one, one_smul]

private lemma musclBranchDisc_pos_of_unit {alpha L t : ℝ} (hL : 2 < L) (hα0 : 0 < alpha)
    (hα1 : alpha < 1 / (144 * L ^ 3)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < musclBranchDisc alpha L t := by
  have hL3 : (8 : ℝ) < L ^ 3 := calc (8 : ℝ) = 2 ^ 3 := by norm_num
    _ < L ^ 3 := by gcongr
  have hα_one : alpha < 1 := lt_trans hα1 ((div_lt_one (by positivity)).mpr (by linarith))
  have hlb := abs_musclBranchDisc_sub_le hL hα0 hα_one ht0 ht1
  have hA_ge : 1 ≤ 1 + (L - 1) * (1 - t) := by nlinarith
  have hA_sq : (1 : ℝ) ≤ (1 + (L - 1) * (1 - t)) ^ 2 := by nlinarith
  have h1 : alpha * (144 * L ^ 3) < 1 := (lt_div_iff₀ (by positivity)).mp hα1
  have h54 : 54 * L ^ 2 * alpha < 1 := by nlinarith
  linarith [(abs_le.mp hlb).1]

private lemma localMusclEuler_musclLocalEigenvector_of_unit {N : ℕ} (hN : 3 ≤ N) {alpha L s : ℝ}
    (hL : 2 < L) (hα0 : 0 < alpha) (hα_144 : alpha < 1 / (144 * L ^ 3))
    (hα_4L1 : alpha < 1 / (4 * (L - 1))) (hs0 : 0 < s) (hs1 : s < 1) :
    localMusclEuler N alpha L s (musclLocalEigenvector N alpha L s) =
      musclLocalEigenvalue alpha L s • musclLocalEigenvector N alpha L s := by
  have ⟨hL_pos, hL1_pos, h1α⟩ : 0 < L ∧ 0 < L - 1 ∧ 1 + alpha ≠ 0 :=
    ⟨by linarith, by linarith, by linarith⟩
  have hL2_gt : (4 : ℝ) < L ^ 2 := by nlinarith
  have hα_one : alpha < 1 := lt_trans hα_144 ((div_lt_one (by positivity)).mpr (by nlinarith))
  have h1_144 : alpha * (144 * L ^ 3) < 1 := (lt_div_iff₀ (by positivity)).mp hα_144
  have hα_108 : alpha < 1 / (108 * L ^ 2) :=
    lt_of_lt_of_le hα_144 (div_le_div₀ zero_le_one le_rfl (by positivity) (by nlinarith))
  set m11 := (1 - s) * (1 - (3 / 2 : ℝ) * alpha * L) + s / (1 + alpha)
  set A₀ := 1 + (L - 1) * (1 - s)
  have hA_ge : 1 ≤ A₀ := by dsimp [A₀]; nlinarith
  have hm11_sub : |m11 - 1| ≤ (3 / 2 * L + 1) * alpha := by
    rw [show m11 - 1 = alpha * (-(3 / 2 : ℝ) * L * (1 - s) - s / (1 + alpha)) by
      dsimp [m11]; field_simp; ring, abs_mul, abs_of_pos hα0]
    have hbr : |-(3 / 2 : ℝ) * L * (1 - s) - s / (1 + alpha)| ≤ 3 / 2 * L + 1 := by
      rw [show -(3 / 2 : ℝ) * L * (1 - s) = -((3 / 2 : ℝ) * L * (1 - s)) by ring]
      refine le_trans (abs_sub _ _) ?_
      rw [abs_neg, abs_of_nonneg (by nlinarith), abs_of_nonneg (by positivity)]
      have hs_div : s / (1 + alpha) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); nlinarith
    nlinarith
  have hν_sub := abs_musclLocalEigenvalue_sub_limit hL hα0 hα_108 hs0.le hs1.le
  have htot : |(m11 - musclLocalEigenvalue alpha L s) - A₀| ≤ 32 * L ^ 2 * alpha := by
    rw [show (m11 - musclLocalEigenvalue alpha L s) - A₀ =
      (m11 - 1) - (musclLocalEigenvalue alpha L s - (-(L - 1) * (1 - s))) by dsimp [A₀]; ring]
    have : 3 / 2 * L + 1 ≤ 3 * L ^ 2 := by nlinarith
    exact le_trans (abs_sub _ _) (by nlinarith)
  have hm_ge : (1 / 2 : ℝ) ≤ m11 - musclLocalEigenvalue alpha L s := by
    linarith only [hA_ge, (abs_le.mp htot).1, show 32 * L ^ 2 * alpha < 1 / 2 by nlinarith]
  have hm11_pos : 0 < m11 - musclLocalEigenvalue alpha L s := by linarith only [hm_ge]
  have hdisc := musclBranchDisc_pos_of_unit hL hα0 hα_144 hs0.le hs1.le
  set a := s * (L - 1) / ((1 + alpha) * (m11 - musclLocalEigenvalue alpha L s))
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hva_lt : alpha * a < 1 / 2 := by
    have ha_le : a ≤ 2 * (L - 1) := le_trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (by nlinarith : 1 / 2 ≤ (1 + alpha) * (m11 - musclLocalEigenvalue alpha L s)))
      (by rw [div_le_iff₀ (by positivity)]; nlinarith)
    nlinarith [(lt_div_iff₀ (by positivity)).mp hα_4L1]
  exact (localMusclEuler_branch_of_bounds hN (L := L) hα0 hα_one s a ha_pos hva_lt).trans
    (localMusclBranchMap_musclLocalEigenvector hN h1α hdisc.le hm11_pos.ne')

private lemma strictMonoOn_musclLocalEigenvalue {alpha L : ℝ} (hL : 2 < L) (hα0 : 0 < alpha)
    (hα_144 : alpha < 1 / (144 * L ^ 3)) (hα_deriv : alpha < (L - 1) / (144 * L ^ 3)) :
    StrictMonoOn (fun t ↦ musclLocalEigenvalue alpha L t) (Set.Ioo 0 1) := by
  have h1_144 : alpha * (144 * L ^ 3) < 1 := (lt_div_iff₀ (by positivity)).mp hα_144
  have hα_108 : alpha < 1 / (108 * L ^ 2) := by rw [lt_div_iff₀ (by positivity)]; nlinarith
  have h1α : 1 + alpha ≠ 0 := by linarith
  have hd_all : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun u ↦ musclLocalEigenvalue alpha L u) (musclLocalEigenvalueDeriv alpha L t) t ∧
      0 < musclLocalEigenvalueDeriv alpha L t := fun t ht ↦
    ⟨hasDerivAt_musclLocalEigenvalue h1α
      (musclBranchDisc_pos_of_unit hL hα0 hα_144 ht.1.le ht.2.le),
      by have hd := abs_musclLocalEigenvalueDeriv_sub_le hL hα0 hα_108 ht.1.le ht.2.le
         have h1 : alpha * (144 * L ^ 3) < L - 1 := (lt_div_iff₀ (by positivity)).mp hα_deriv
         linarith [(abs_le.mp hd).1]⟩
  intro t₁ ht₁ t₂ ht₂ hlt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u ↦ musclLocalEigenvalue alpha L u)
    (musclLocalEigenvalueDeriv alpha L) hlt (fun u hu ↦ (hd_all u ⟨by linarith [ht₁.1, hu.1],
      by linarith [ht₂.2, hu.2]⟩).1.continuousAt.continuousWithinAt)
    (fun u hu ↦ (hd_all u ⟨by linarith [ht₁.1, hu.1], by linarith [ht₂.2, hu.2]⟩).1)
  have hc_pos : 0 < (musclLocalEigenvalue alpha L t₂ - musclLocalEigenvalue alpha L t₁) /
      (t₂ - t₁) := hslope ▸ (hd_all c ⟨by linarith [ht₁.1, hc.1], by linarith [ht₂.2, hc.2]⟩).2
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hc_pos)

/-- Complete local branch crossing for `localMusclSSPRK2` near $s_0(L)$. -/
theorem localMusclSSPRK2_branch_crossing {N : ℕ} (hN : 3 ≤ N) {L : ℝ} (hL : 2 < L) :
    ∃ α₀ > 0, ∃ δ > 0,
      ∀ alpha ∈ Set.Ioo 0 α₀, ∀ s ∈ Set.Ioo (leadingThreshold L - δ) (leadingThreshold L + δ),
        musclLocalThreshold alpha L ∈ Set.Ioo (leadingThreshold L - δ) (leadingThreshold L + δ) ∧
        localMusclEuler N alpha L s (musclLocalEigenvector N alpha L s) =
          musclLocalEigenvalue alpha L s • musclLocalEigenvector N alpha L s ∧
        localMusclSSPRK2 N alpha L s (musclLocalEigenvector N alpha L s) =
          ssprk2Amplification (musclLocalEigenvalue alpha L s) •
            musclLocalEigenvector N alpha L s ∧
        (ssprk2Amplification (musclLocalEigenvalue alpha L s) ≤ 1 ↔
          musclLocalThreshold alpha L ≤ s) := by
  have ⟨hL2_pos, hL1_pos⟩ : 0 < L - 2 ∧ 0 < L - 1 := ⟨by linarith, by linarith⟩
  set s₀ : ℝ := leadingThreshold L
  have ⟨hs0_pos, hs0_lt_one⟩ : 0 < s₀ ∧ s₀ < 1 := leadingThreshold_mem_Ioo hL
  set δ : ℝ := min (s₀ / 2) (min ((1 - s₀) / 2) (1 / (4 * (L - 1))))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by positivity))
  set Cthresh : ℝ := L * (L - 2) / (4 * (L - 1) ^ 2) + (L - 2) * (|12 * L * (L - 1) ^ 2 - 12 * L *
      (L - 1) * (L - 2) + L * (3 * L ^ 2 - 8 * L + 4)| + 3 * L ^ 2 * (L - 2)) / (4 * (L - 1) ^ 3)
  have hCthresh_pos : 0 < Cthresh := by dsimp [Cthresh]; positivity
  set α₀ : ℝ := min (min (1 / (144 * L ^ 3)) ((L - 1) / (144 * L ^ 3)))
      (min (δ / Cthresh) (1 / (4 * (L - 1))))
  refine ⟨α₀, lt_min (lt_min (by positivity) (by positivity))
    (lt_min (div_pos hδ_pos hCthresh_pos) (by positivity)), δ, hδ_pos, fun alpha hα s hs ↦ ?_⟩
  have hL2_gt : (4 : ℝ) < L ^ 2 := by nlinarith
  have hα_144L3 : alpha < 1 / (144 * L ^ 3) := lt_of_lt_of_le hα.2 (by simp [α₀])
  have h1_144 : alpha * (144 * L ^ 3) < 1 := (lt_div_iff₀ (by positivity)).mp hα_144L3
  have hα_108 : alpha < 1 / (108 * L ^ 2) :=
    lt_of_lt_of_le hα_144L3 (div_le_div₀ zero_le_one le_rfl (by positivity) (by nlinarith))
  have hα_2L2 : alpha < (L - 1) / (2 * L ^ 2) :=
    lt_of_lt_of_le hα_144L3 (div_le_div₀ hL1_pos.le (by linarith) (by positivity) (by nlinarith))
  set sM := musclLocalThreshold alpha L
  have hsM_mem : sM ∈ Set.Ioo (s₀ - δ) (s₀ + δ) :=
    have hlt : |sM - s₀| < δ := lt_of_le_of_lt (abs_musclLocalThreshold_sub_leading_le hL hα.1
      hα_2L2) ((mul_lt_mul_of_pos_left (lt_of_lt_of_le hα.2 (by simp [α₀]))
      hCthresh_pos).trans_eq (mul_div_cancel₀ δ hCthresh_pos.ne'))
    ⟨by linarith [(abs_sub_lt_iff.mp hlt).2], by linarith [(abs_sub_lt_iff.mp hlt).1]⟩
  have hunit : ∀ t ∈ Set.Ioo (s₀ - δ) (s₀ + δ), t ∈ Set.Ioo (0 : ℝ) 1 := fun t ht ↦
    ⟨by linarith [ht.1, (min_le_left _ _ : δ ≤ s₀ / 2)],
     by linarith [ht.2, (le_trans (min_le_right _ _) (min_le_left _ _) : δ ≤ (1 - s₀) / 2)]⟩
  have hs_unit := hunit s hs; have hsM_unit := hunit sM hsM_mem
  have heig_branch := localMusclEuler_musclLocalEigenvector_of_unit hN hL hα.1 hα_144L3
    (lt_of_lt_of_le hα.2 (by simp [α₀])) hs_unit.1 hs_unit.2
  have hmono := strictMonoOn_musclLocalEigenvalue hL hα.1 hα_144L3
    (lt_of_lt_of_le hα.2 (by simp [α₀]))
  have hν_neg : musclLocalEigenvalue alpha L s < 0 := by
    have hν_sub := abs_musclLocalEigenvalue_sub_limit hL hα.1 hα_108 hs_unit.1.le hs_unit.2.le
    have hs0_eq : -(L - 1) * (1 - s₀) = -1 := by
      dsimp [s₀]; rw [leadingThreshold_def]; field_simp; ring
    have hdiff_s : |s - s₀| < 1 / (4 * (L - 1)) := lt_of_lt_of_le (abs_sub_lt_iff.mpr
      ⟨by linarith [hs.2], by linarith [hs.1]⟩) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hmul : (L - 1) * |s - s₀| < 1 / 4 :=
      (mul_lt_mul_of_pos_left hdiff_s hL1_pos).trans_eq (by field_simp)
    have h29_le : 29 * L ^ 2 ≤ 36 * L ^ 3 := by nlinarith only [hL]
    linarith only [(abs_le.mp hν_sub).2, hs0_eq, hmul,
      mul_le_mul_of_nonneg_left (le_abs_self (s - s₀)) hL1_pos.le,
      show 29 * L ^ 2 * alpha < 1 / 4 by nlinarith only [hα.1, h1_144, h29_le]]
  have hν_sM := musclLocalEigenvalue_at_threshold hL hα.1 hα_2L2
  refine ⟨hsM_mem, heig_branch, localMusclSSPRK2_eigenvalue heig_branch,
    by rw [ssprk2Amplification_le_one_iff, abs_of_neg hν_neg]
       exact ⟨fun hle ↦ by by_contra hlt; push Not at hlt; linarith [hmono hs_unit hsM_unit hlt],
         fun hle ↦ (eq_or_lt_of_le hle).elim (fun h ↦ by rw [← h, hν_sM]; norm_num)
           (fun hlt ↦ by linarith [hmono hsM_unit hs_unit hlt])⟩⟩

end SSPRK2Crossing

end Papers.arxiv_2607_28808
