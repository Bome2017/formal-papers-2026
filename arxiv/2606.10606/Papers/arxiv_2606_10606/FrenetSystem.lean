module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Shapiro, "Frenet turns",
   arXiv:2606.10606, https://arxiv.org/abs/2606.10606v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Frenet Differential System and the Four-Dimensional Warning Example

Formalization of the non-autonomous tridiagonal Frenet ODE system `E'(t) = E(t) B(u(t))` via
Dyson series, closed Frenet trajectories and frame length, and the four-dimensional warning example
`γ_ε(t) = (cos t, sin t, ε cos(2t), ε sin(2t))` showing that `C^4`-smallness near the once-run
circle need not entail smallness of all Frenet curvatures (`κ₃(ε) → 2`).

## Main declarations

* `Papers.arxiv_2606_10606.frenetMatrix`, `Papers.arxiv_2606_10606.frenetFrame`,
  `Papers.arxiv_2606_10606.frameVec`, `Papers.arxiv_2606_10606.IsPositiveControl`,
  `Papers.arxiv_2606_10606.frenetBaseCurve`,
  `Papers.arxiv_2606_10606.IsClosedFrenetTrajectory`,
  `Papers.arxiv_2606_10606.frameLength`: tridiagonal skew-symmetric Frenet matrix, unitary
  Frenet frame via Dyson series, orthonormal frame vectors solving the Frenet ODE, positive
  controls, closed Frenet trajectories, and frame length.
* `Papers.arxiv_2606_10606.dimFourWarningCurve`,
  `Papers.arxiv_2606_10606.wronskian_dimFourWarningCurve`,
  `Papers.arxiv_2606_10606.dimFourWarningCurvature₁` (`dimFourWarningCurvature₁_def`),
  `Papers.arxiv_2606_10606.dimFourWarningCurvature₂` (`dimFourWarningCurvature₂_def`),
  `Papers.arxiv_2606_10606.dimFourWarningCurvature₃` (`dimFourWarningCurvature₃_def`),
  `Papers.arxiv_2606_10606.dimFourWarningFrameVec`: four-dimensional perturbation of the
  once-traversed circle with Wronskian `72 * ε ^ 2`, exact orthonormal Frenet frame and
  curvatures, and limits `(κ₁, κ₂, κ₃) → (1, 0, 2)` as `ε → 0`.

## Source correspondence

* `NumberOfTurnsFF_Checked.tex`:
  - Section 1, `\label{eq:Frenet-system}` and `\label{def:Frenet-control}`:
    `frenetMatrix`, `frenetFrame`, `frameVec`, `IsPositiveControl`, `frenetBaseCurve`,
    `IsClosedFrenetTrajectory`, `frameLength`.
  - Section 3, `\label{ex:dimension-four-warning}`:
    `dimFourWarningCurve`, `wronskian_dimFourWarningCurve`, `dimFourWarningCurvature₁`,
    `dimFourWarningCurvature₂`, `dimFourWarningCurvature₃`, `dimFourWarningFrameVec`,
    `tendsto_dimFourWarningCurvature₁`, `tendsto_dimFourWarningCurvature₂`,
    `tendsto_dimFourWarningCurvature₃`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2606_10606

/-! ### 1. Frenet Matrix, Frenet Frame ODE, Closed Trajectories, and Frame Length -/

section FrenetSystem

/-- Skew-symmetric tridiagonal Frenet control matrix `B(u)` in dimension `n` associated with
controls `u : Fin (n - 1) → ℝ`, satisfying `(frenetMatrix n u) (k + 1) k = u k` and
`(frenetMatrix n u) k (k + 1) = -u k`. -/
def frenetMatrix (n : ℕ) (u : Fin (n - 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if hi : i.val = j.val + 1 then u ⟨j.val, by omega⟩
    else if hj : j.val = i.val + 1 then -u ⟨i.val, by omega⟩
    else 0

/-- Definitional unfolding of `frenetMatrix`. -/
theorem frenetMatrix_def (n : ℕ) (u : Fin (n - 1) → ℝ) :
    frenetMatrix n u = Matrix.of fun i j : Fin n ↦
      if hi : i.val = j.val + 1 then u ⟨j.val, by omega⟩
      else if hj : j.val = i.val + 1 then -u ⟨i.val, by omega⟩
      else 0 :=
  rfl

/-- Entrywise evaluation of `frenetMatrix`. -/
@[simp, grind =]
theorem frenetMatrix_apply (n : ℕ) (u : Fin (n - 1) → ℝ) (i j : Fin n) :
    frenetMatrix n u i j =
      if hi : i.val = j.val + 1 then u ⟨j.val, by omega⟩
      else if hj : j.val = i.val + 1 then -u ⟨i.val, by omega⟩
      else 0 :=
  rfl

/-- Subdiagonal entry `(k + 1, k)` of `frenetMatrix n u`. -/
theorem frenetMatrix_apply_succ_left (n : ℕ) (u : Fin (n - 1) → ℝ) (k : Fin (n - 1)) :
    frenetMatrix n u ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩ = u k := by
  simp [frenetMatrix_apply]

/-- Superdiagonal entry `(k, k + 1)` of `frenetMatrix n u`. -/
theorem frenetMatrix_apply_succ_right (n : ℕ) (u : Fin (n - 1) → ℝ) (k : Fin (n - 1)) :
    frenetMatrix n u ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ = -u k := by
  have hne : ¬ (k.val = k.val + 1 + 1) := by omega
  simp [frenetMatrix_apply, hne]

/-- `frenetMatrix n u` is skew-symmetric: `(frenetMatrix n u)ᵀ = -frenetMatrix n u`. -/
theorem frenetMatrix_transpose (n : ℕ) (u : Fin (n - 1) → ℝ) :
    (frenetMatrix n u)ᵀ = -frenetMatrix n u := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, frenetMatrix_apply]
  split_ifs <;> first | omega | ring

/-- Continuity of `t ↦ frenetMatrix n (u t)` for a continuous control path `u`. -/
theorem continuous_frenetMatrix {n : ℕ} {u : ℝ → Fin (n - 1) → ℝ} (hu : Continuous u) :
    Continuous (fun s ↦ frenetMatrix n (u s)) := by
  let L : (Fin n → Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional L
  refine hL.comp (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  by_cases hi : i.val = j.val + 1
  · refine Continuous.congr ((continuous_apply ⟨j.val, by omega⟩).comp hu) (fun s ↦ ?_)
    symm
    exact dite_eq_left hi
  · by_cases hj : j.val = i.val + 1
    · refine Continuous.congr ((continuous_apply ⟨i.val, by omega⟩).comp hu).neg (fun s ↦ ?_)
      symm
      exact (dite_eq_right hi).trans (dite_eq_left hj)
    · refine Continuous.congr (continuous_const (y := (0 : ℝ))) (fun s ↦ ?_)
      symm
      exact (dite_eq_right hi).trans (dite_eq_right hj)

/-- The Frenet frame `E(t) ∈ Matrix (Fin n) (Fin n) ℝ` solving `E'(t) = E(t) B(u(t))` with
`E(0) = 1`, defined via `TauCeti.dysonSeries`. -/
noncomputable def frenetFrame (n : ℕ) (u : ℝ → Fin (n - 1) → ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  TauCeti.dysonSeries (fun s ↦ frenetMatrix n (u s)) t

/-- Definitional unfolding of `frenetFrame`. -/
theorem frenetFrame_def (n : ℕ) (u : ℝ → Fin (n - 1) → ℝ) (t : ℝ) :
    frenetFrame n u t = TauCeti.dysonSeries (fun s ↦ frenetMatrix n (u s)) t :=
  rfl

/-- Initial condition `frenetFrame n u 0 = 1`. -/
@[simp, grind =]
theorem frenetFrame_zero (n : ℕ) (u : ℝ → Fin (n - 1) → ℝ) :
    frenetFrame n u 0 = 1 :=
  TauCeti.dysonSeries_zero _

/-- The Frenet frame satisfies the matrix differential equation `E'(t) = E(t) B(u(t))`. -/
theorem hasDerivAt_frenetFrame {n : ℕ} {u : ℝ → Fin (n - 1) → ℝ} (hu : Continuous u) (t : ℝ) :
    HasDerivAt (frenetFrame n u) (frenetFrame n u t * frenetMatrix n (u t)) t :=
  TauCeti.hasDerivAt_dysonSeries (continuous_frenetMatrix hu) t

/-- Continuity of `frenetFrame n u` for continuous `u`. -/
theorem continuous_frenetFrame {n : ℕ} {u : ℝ → Fin (n - 1) → ℝ} (hu : Continuous u) :
    Continuous (frenetFrame n u) :=
  TauCeti.continuous_dysonSeries (continuous_frenetMatrix hu)

/-- For continuous `u`, `frenetFrame n u t` takes values in the orthogonal/unitary group. -/
theorem frenetFrame_mem_unitary {n : ℕ} {u : ℝ → Fin (n - 1) → ℝ} (hu : Continuous u) (t : ℝ) :
    frenetFrame n u t ∈ unitary (Matrix (Fin n) (Fin n) ℝ) := by
  refine TauCeti.dysonSeries_mem_unitary (continuous_frenetMatrix hu) (fun s ↦ ?_) t
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    frenetMatrix_transpose]

/-- Orthogonality of columns of `frenetFrame n u t`: `(E(t))ᵀ * E(t) = 1`. -/
theorem frenetFrame_transpose_mul_self {n : ℕ} {u : ℝ → Fin (n - 1) → ℝ} (hu : Continuous u)
    (t : ℝ) :
    (frenetFrame n u t)ᵀ * frenetFrame n u t = 1 := by
  have h := (Unitary.mem_iff.1 (frenetFrame_mem_unitary hu t)).1
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- The `i`-th column vector `e_i(t) ∈ EuclideanSpace ℝ (Fin n)` of `frenetFrame n u t`. -/
noncomputable def frameVec (n : ℕ) (u : ℝ → Fin (n - 1) → ℝ) (i : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun r ↦ frenetFrame n u t r i)

/-- Definitional unfolding of `frameVec`. -/
theorem frameVec_def (n : ℕ) (u : ℝ → Fin (n - 1) → ℝ) (i : Fin n) (t : ℝ) :
    frameVec n u i t = (WithLp.equiv 2 (Fin n → ℝ)).symm (fun r ↦ frenetFrame n u t r i) :=
  rfl

/-- Coordinate evaluation of `frameVec`. -/
@[simp, grind =]
theorem frameVec_apply (n : ℕ) (u : ℝ → Fin (n - 1) → ℝ) (i : Fin n) (t : ℝ) (r : Fin n) :
    frameVec n u i t r = frenetFrame n u t r i :=
  rfl

/-- Initial value of `frameVec` at `t = 0`. -/
theorem frameVec_zero (n : ℕ) (u : ℝ → Fin (n - 1) → ℝ) (i : Fin n) (r : Fin n) :
    frameVec n u i 0 r = if r = i then 1 else 0 := by
  simp [frameVec_apply, Matrix.one_apply]

private noncomputable def colCLM (n : ℕ) (i : Fin n) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun M ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm (fun r ↦ M r i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  L.toContinuousLinearMap

private lemma colCLM_apply (n : ℕ) (i : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    colCLM n i M = (WithLp.equiv 2 (Fin n → ℝ)).symm (fun r ↦ M r i) :=
  rfl

/-- Continuity of `frameVec n u i` for continuous `u`. -/
theorem continuous_frameVec {n : ℕ} {u : ℝ → Fin (n - 1) → ℝ} (hu : Continuous u) (i : Fin n) :
    Continuous (frameVec n u i) :=
  (colCLM n i).continuous.comp (continuous_frenetFrame hu)

/-- Orthonormality of the Frenet frame vectors `frameVec n u i t`. -/
theorem inner_frameVec {n : ℕ} {u : ℝ → Fin (n - 1) → ℝ} (hu : Continuous u)
    (i j : Fin n) (t : ℝ) :
    ⟪frameVec n u i t, frameVec n u j t⟫ = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (frenetFrame_transpose_mul_self hu t) i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [Matrix.transpose_apply] at h
  rw [PiLp.inner_apply]
  simpa [frameVec_apply, RCLike.inner_apply, conj_trivial, mul_comm] using h

/-- Unit norm of each Frenet frame vector `frameVec n u i t`. -/
theorem norm_frameVec {n : ℕ} {u : ℝ → Fin (n - 1) → ℝ} (hu : Continuous u)
    (i : Fin n) (t : ℝ) :
    ‖frameVec n u i t‖ = 1 := by
  have hsq : ‖frameVec n u i t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_frameVec hu i i t, ite_eq_left rfl]
  nlinarith [norm_nonneg (frameVec n u i t)]

/-- Frenet differential equation for `frameVec n u i`:
`e_i'(t) = u_i(t) e_{i+1}(t) - u_{i-1}(t) e_{i-1}(t)` (with boundary terms omitted at `i = 0` and
`i = n - 1`). -/
theorem hasDerivAt_frameVec {n : ℕ} {u : ℝ → Fin (n - 1) → ℝ} (hu : Continuous u)
    (i : Fin n) (t : ℝ) :
    HasDerivAt (frameVec n u i)
      ((if hi : i.val + 1 < n then u t ⟨i.val, by omega⟩ • frameVec n u ⟨i.val + 1, hi⟩ t else 0) -
       (if hj : 0 < i.val then u t ⟨i.val - 1, by omega⟩ • frameVec n u ⟨i.val - 1, by omega⟩ t
        else 0)) t := by
  have hd : HasDerivAt (fun s ↦ colCLM n i (frenetFrame n u s))
      (colCLM n i (frenetFrame n u t * frenetMatrix n (u t))) t :=
    (colCLM n i).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_frenetFrame hu t)
  refine hd.congr_deriv ?_
  ext r
  rw [colCLM_apply]
  change (frenetFrame n u t * frenetMatrix n (u t)) r i = _
  rw [Matrix.mul_apply]
  let f₁ : Fin n → ℝ := fun j ↦
    if hj : j.val = i.val + 1 then frenetFrame n u t r j * u t ⟨i.val, by omega⟩ else 0
  let f₂ : Fin n → ℝ := fun j ↦
    if hj : i.val = j.val + 1 then frenetFrame n u t r j * u t ⟨j.val, by omega⟩ else 0
  have hsum : (∑ j : Fin n, frenetFrame n u t r j * frenetMatrix n (u t) j i) =
      (∑ j : Fin n, f₁ j) - (∑ j : Fin n, f₂ j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f₁, f₂, frenetMatrix_apply]
    by_cases h1 : j.val = i.val + 1
    · have h2 : ¬ (i.val = j.val + 1) := by omega
      rw [dite_eq_left h1, dite_eq_left h1, dite_eq_right h2, sub_zero]
    · by_cases h2 : i.val = j.val + 1
      · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right h1, dite_eq_left h2, zero_sub,
          mul_neg]
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1, dite_eq_right h2, mul_zero,
          sub_zero]
  have hterm1 : (∑ j : Fin n, f₁ j) =
      if hi : i.val + 1 < n then u t ⟨i.val, by omega⟩ * frenetFrame n u t r ⟨i.val + 1, hi⟩
      else 0 := by
    by_cases hi : i.val + 1 < n
    · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i.val + 1, hi⟩]
      · simp only [f₁, dite_eq_left rfl, mul_comm]
      · intro j _ hj
        have hne : ¬ (j.val = i.val + 1) := fun h ↦ hj (Fin.ext h)
        simp only [f₁, dite_eq_right hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · rw [dite_eq_right hi, Finset.sum_eq_zero]
      intro j _
      have hne : ¬ (j.val = i.val + 1) := fun h ↦ hi (h ▸ j.isLt)
      simp only [f₁, dite_eq_right hne]
  have hterm2 : (∑ j : Fin n, f₂ j) =
      if hj : 0 < i.val then u t ⟨i.val - 1, by omega⟩ * frenetFrame n u t r ⟨i.val - 1, by omega⟩
      else 0 := by
    by_cases hj : 0 < i.val
    · rw [dite_eq_left hj, Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · have hval : i.val = (⟨i.val - 1, by omega⟩ : Fin n).val + 1 := by simp; omega
        simp only [f₂, dite_eq_left hval]
        ring
      · intro j _ hne
        have hval : ¬ (i.val = j.val + 1) := fun h ↦ hne (Fin.ext (by simp; omega))
        simp only [f₂, dite_eq_right hval]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · rw [dite_eq_right hj, Finset.sum_eq_zero]
      intro j _
      have hval : ¬ (i.val = j.val + 1) := by omega
      simp only [f₂, dite_eq_right hval]
  rw [hsum, hterm1, hterm2]
  simp only [PiLp.sub_apply]
  split_ifs <;> simp [frameVec_apply]

/-- Derivative of the last Frenet frame vector `e_{n-1}` (in 0-indexed coordinates) for `2 ≤ n`:
`e_{n-1}'(t) = -u_{n-2}(t) e_{n-2}(t)`. -/
theorem hasDerivAt_frameVec_last {n : ℕ} (hn : 2 ≤ n) {u : ℝ → Fin (n - 1) → ℝ}
    (hu : Continuous u) (t : ℝ) :
    HasDerivAt (frameVec n u ⟨n - 1, by omega⟩)
      (-(u t ⟨n - 2, by omega⟩ • frameVec n u ⟨n - 2, by omega⟩ t)) t := by
  have h := hasDerivAt_frameVec hu ⟨n - 1, by omega⟩ t
  have h1 : ¬ ((⟨n - 1, by omega⟩ : Fin n).val + 1 < n) := by simp; omega
  have h2 : 0 < (⟨n - 1, by omega⟩ : Fin n).val := by simp; omega
  rw [dite_eq_right h1, dite_eq_left h2, zero_sub] at h
  refine h.congr_deriv ?_
  ext r
  simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, frameVec_apply]
  have hfin1 : (⟨(⟨n - 1, by omega⟩ : Fin n).val - 1, by omega⟩ : Fin (n - 1)) =
      ⟨n - 2, by omega⟩ := Fin.ext (by simp; omega)
  have hfin2 : (⟨(⟨n - 1, by omega⟩ : Fin n).val - 1, by omega⟩ : Fin n) =
      ⟨n - 2, by omega⟩ := Fin.ext (by simp; omega)
  exact congrArg Neg.neg (congrArg₂ (· * ·) (congrArg (u t) hfin1)
    (congrArg (frenetFrame n u t r) hfin2))

/-- Derivative of the penultimate Frenet frame vector `e_{n-2}` (in 0-indexed coordinates) for
`3 ≤ n`: `e_{n-2}'(t) = u_{n-2}(t) e_{n-1}(t) - u_{n-3}(t) e_{n-3}(t)`. -/
theorem hasDerivAt_frameVec_penultimate {n : ℕ} (hn : 3 ≤ n) {u : ℝ → Fin (n - 1) → ℝ}
    (hu : Continuous u) (t : ℝ) :
    HasDerivAt (frameVec n u ⟨n - 2, by omega⟩)
      (u t ⟨n - 2, by omega⟩ • frameVec n u ⟨n - 1, by omega⟩ t -
       u t ⟨n - 3, by omega⟩ • frameVec n u ⟨n - 3, by omega⟩ t) t := by
  have h := hasDerivAt_frameVec hu ⟨n - 2, by omega⟩ t
  have h1 : (⟨n - 2, by omega⟩ : Fin n).val + 1 < n := by simp; omega
  have h2 : 0 < (⟨n - 2, by omega⟩ : Fin n).val := by simp; omega
  rw [dite_eq_left h1, dite_eq_left h2] at h
  refine h.congr_deriv ?_
  ext r
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, frameVec_apply]
  have hfin1 : (⟨(⟨n - 2, by omega⟩ : Fin n).val, by omega⟩ : Fin (n - 1)) =
      ⟨n - 2, by omega⟩ := Fin.ext rfl
  have hfin2 : (⟨(⟨n - 2, by omega⟩ : Fin n).val + 1, h1⟩ : Fin n) =
      ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
  have hfin3 : (⟨(⟨n - 2, by omega⟩ : Fin n).val - 1, by omega⟩ : Fin (n - 1)) =
      ⟨n - 3, by omega⟩ := Fin.ext (by simp; omega)
  have hfin4 : (⟨(⟨n - 2, by omega⟩ : Fin n).val - 1, by omega⟩ : Fin n) =
      ⟨n - 3, by omega⟩ := Fin.ext (by simp; omega)
  exact congrArg₂ (· - ·)
    (congrArg₂ (· * ·) (congrArg (u t) hfin1) (congrArg (frenetFrame n u t r) hfin2))
    (congrArg₂ (· * ·) (congrArg (u t) hfin3) (congrArg (frenetFrame n u t r) hfin4))

/-- Recovery of the `k`-th Frenet control via `⟪e_k'(t), e_{k+1}(t)⟫ = u_k(t)`. -/
theorem inner_deriv_frameVec_succ {n : ℕ} {u : ℝ → Fin (n - 1) → ℝ} (hu : Continuous u)
    (k : Fin (n - 1)) (t : ℝ) :
    ⟪deriv (frameVec n u ⟨k.val, by omega⟩) t, frameVec n u ⟨k.val + 1, by omega⟩ t⟫ = u t k := by
  have h := (hasDerivAt_frameVec hu ⟨k.val, by omega⟩ t).deriv
  have h1 : (⟨k.val, by omega⟩ : Fin n).val + 1 < n := by simp; omega
  rw [h, dite_eq_left h1, inner_sub_left, real_inner_smul_left]
  have hidx1 : (⟨(⟨k.val, by omega⟩ : Fin n).val + 1, h1⟩ : Fin n) = ⟨k.val + 1, by omega⟩ :=
    Fin.ext rfl
  have hidx0 : (⟨(⟨k.val, by omega⟩ : Fin n).val, by omega⟩ : Fin (n - 1)) = k := Fin.ext rfl
  rw [hidx1, hidx0, inner_frameVec hu ⟨k.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ t,
    ite_eq_left rfl, mul_one]
  by_cases hk : 0 < (⟨k.val, by omega⟩ : Fin n).val
  · rw [dite_eq_left hk, real_inner_smul_left,
      inner_frameVec hu ⟨(⟨k.val, by omega⟩ : Fin n).val - 1, by omega⟩ ⟨k.val + 1, by omega⟩ t,
      ite_eq_right (by intro heq; simp only [Fin.ext_iff] at heq; omega), mul_zero, sub_zero]
  · rw [dite_eq_right hk, inner_zero_left, sub_zero]

/-- Skew-symmetric recovery of the `k`-th Frenet control via
`-⟪e_{k+1}'(t), e_k(t)⟫ = u_k(t)`. -/
theorem neg_inner_deriv_succ_frameVec {n : ℕ} {u : ℝ → Fin (n - 1) → ℝ} (hu : Continuous u)
    (k : Fin (n - 1)) (t : ℝ) :
    -⟪deriv (frameVec n u ⟨k.val + 1, by omega⟩) t, frameVec n u ⟨k.val, by omega⟩ t⟫ = u t k := by
  have h := (hasDerivAt_frameVec hu ⟨k.val + 1, by omega⟩ t).deriv
  have hk2 : 0 < (⟨k.val + 1, by omega⟩ : Fin n).val := by simp
  rw [h, dite_eq_left hk2, inner_sub_left, real_inner_smul_left]
  have hidx1 : (⟨(⟨k.val + 1, by omega⟩ : Fin n).val - 1, by omega⟩ : Fin n) =
      ⟨k.val, by omega⟩ := Fin.ext (by simp)
  have hidx0 : (⟨(⟨k.val + 1, by omega⟩ : Fin n).val - 1, by omega⟩ : Fin (n - 1)) = k :=
    Fin.ext (by simp)
  rw [hidx1, hidx0, inner_frameVec hu ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ t,
    ite_eq_left rfl, mul_one]
  by_cases hk1 : (⟨k.val + 1, by omega⟩ : Fin n).val + 1 < n
  · rw [dite_eq_left hk1, real_inner_smul_left,
      inner_frameVec hu ⟨(⟨k.val + 1, by omega⟩ : Fin n).val + 1, hk1⟩ ⟨k.val, by omega⟩ t,
      ite_eq_right (by intro heq; simp only [Fin.ext_iff] at heq; omega),
      mul_zero, zero_sub, neg_neg]
  · rw [dite_eq_right hk1, inner_zero_left, zero_sub, neg_neg]

/-- A continuous control `u : ℝ → Fin (n - 1) → ℝ` is positive on `[0, T]` if every component
`u t i` is strictly positive for all `t ∈ Set.Icc 0 T`. -/
def IsPositiveControl (n : ℕ) (u : ℝ → Fin (n - 1) → ℝ) (T : ℝ) : Prop :=
  Continuous u ∧ ∀ t ∈ Set.Icc 0 T, ∀ i : Fin (n - 1), 0 < u t i

/-- Definitional unfolding of `IsPositiveControl`. -/
theorem isPositiveControl_def (n : ℕ) (u : ℝ → Fin (n - 1) → ℝ) (T : ℝ) :
    IsPositiveControl n u T ↔ Continuous u ∧ ∀ t ∈ Set.Icc 0 T, ∀ i : Fin (n - 1), 0 < u t i :=
  Iff.rfl

/-- Characterization of `IsPositiveControl`. -/
@[simp, grind =]
theorem isPositiveControl_iff (n : ℕ) (u : ℝ → Fin (n - 1) → ℝ) (T : ℝ) :
    IsPositiveControl n u T ↔ Continuous u ∧ ∀ t ∈ Set.Icc 0 T, ∀ i : Fin (n - 1), 0 < u t i :=
  Iff.rfl

/-- Base unit-speed curve `γ(t) = ∫₀ᵗ e_0(s) ds` determined by a Frenet control `u`. -/
noncomputable def frenetBaseCurve (n : ℕ) (hn : 0 < n) (u : ℝ → Fin (n - 1) → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  ∫ s in (0 : ℝ)..t, frameVec n u ⟨0, hn⟩ s

/-- Definitional unfolding of `frenetBaseCurve`. -/
theorem frenetBaseCurve_def (n : ℕ) (hn : 0 < n) (u : ℝ → Fin (n - 1) → ℝ) (t : ℝ) :
    frenetBaseCurve n hn u t = ∫ s in (0 : ℝ)..t, frameVec n u ⟨0, hn⟩ s :=
  rfl

/-- Initial position `frenetBaseCurve n hn u 0 = 0`. -/
@[simp]
theorem frenetBaseCurve_zero (n : ℕ) (hn : 0 < n) (u : ℝ → Fin (n - 1) → ℝ) :
    frenetBaseCurve n hn u 0 = 0 :=
  intervalIntegral.integral_same

/-- Velocity of the base curve: `γ'(t) = e_0(t)`. -/
theorem hasDerivAt_frenetBaseCurve (n : ℕ) (hn : 0 < n) {u : ℝ → Fin (n - 1) → ℝ}
    (hu : Continuous u) (t : ℝ) :
    HasDerivAt (frenetBaseCurve n hn u) (frameVec n u ⟨0, hn⟩ t) t :=
  ((continuous_frameVec hu ⟨0, hn⟩).integral_hasStrictDerivAt 0 t).hasDerivAt

/-- Unit speed of `frenetBaseCurve` for continuous `u`. -/
theorem norm_deriv_frenetBaseCurve (n : ℕ) (hn : 0 < n) {u : ℝ → Fin (n - 1) → ℝ}
    (hu : Continuous u) (t : ℝ) :
    ‖deriv (frenetBaseCurve n hn u) t‖ = 1 := by
  rw [(hasDerivAt_frenetBaseCurve n hn hu t).deriv, norm_frameVec hu ⟨0, hn⟩ t]

/-- A closed positive Frenet trajectory on `[0, T]` (`0 < T`): a positive control `u` whose
Frenet frame closes (`E(T) = 1`) and whose base curve closes (`γ(T) = 0`). -/
def IsClosedFrenetTrajectory (n : ℕ) (hn : 0 < n) (u : ℝ → Fin (n - 1) → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ IsPositiveControl n u T ∧ frenetFrame n u T = 1 ∧ frenetBaseCurve n hn u T = 0

/-- Definitional unfolding of `IsClosedFrenetTrajectory`. -/
theorem isClosedFrenetTrajectory_def (n : ℕ) (hn : 0 < n) (u : ℝ → Fin (n - 1) → ℝ) (T : ℝ) :
    IsClosedFrenetTrajectory n hn u T ↔
      0 < T ∧ IsPositiveControl n u T ∧ frenetFrame n u T = 1 ∧ frenetBaseCurve n hn u T = 0 :=
  Iff.rfl

/-- Characterization of `IsClosedFrenetTrajectory`. -/
@[simp, grind =]
theorem isClosedFrenetTrajectory_iff (n : ℕ) (hn : 0 < n) (u : ℝ → Fin (n - 1) → ℝ) (T : ℝ) :
    IsClosedFrenetTrajectory n hn u T ↔
      0 < T ∧ IsPositiveControl n u T ∧ frenetFrame n u T = 1 ∧ frenetBaseCurve n hn u T = 0 :=
  Iff.rfl

/-- Frenet frame length `L_F(γ) = ∫₀ᵀ √(u_0(t)² + ⋯ + u_{n-2}(t)²) dt` over `[0, T]`. -/
noncomputable def frameLength (n : ℕ) (u : ℝ → Fin (n - 1) → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, Real.sqrt (∑ i : Fin (n - 1), u t i ^ 2)

/-- Definitional unfolding of `frameLength`. -/
theorem frameLength_def (n : ℕ) (u : ℝ → Fin (n - 1) → ℝ) (T : ℝ) :
    frameLength n u T = ∫ t in (0 : ℝ)..T, Real.sqrt (∑ i : Fin (n - 1), u t i ^ 2) :=
  rfl

/-- Nonnegativity of `frameLength` for `0 ≤ T`. -/
theorem frameLength_nonneg (n : ℕ) (u : ℝ → Fin (n - 1) → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ frameLength n u T :=
  intervalIntegral.integral_nonneg hT fun _ _ ↦ Real.sqrt_nonneg _

end FrenetSystem

/-! ### 2. Four-Dimensional Warning Example -/

section DimensionFourWarning

private noncomputable def vec4CLM : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let L : (Fin 4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := (WithLp.equiv 2 (Fin 4 → ℝ)).symm
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  L.toContinuousLinearMap

private lemma vec4CLM_apply (f : Fin 4 → ℝ) (i : Fin 4) :
    vec4CLM f i = f i :=
  rfl

private lemma vec4_zero (a b c d : ℝ) : ![a, b, c, d] 0 = a := rfl
private lemma vec4_one (a b c d : ℝ) : ![a, b, c, d] 1 = b := rfl
private lemma vec4_two (a b c d : ℝ) : ![a, b, c, d] 2 = c := rfl
private lemma vec4_three (a b c d : ℝ) : ![a, b, c, d] 3 = d := rfl

private lemma hasDerivAt_vec4 {f f' : ℝ → Fin 4 → ℝ} {t : ℝ}
    (hf : ∀ i : Fin 4, HasDerivAt (fun s ↦ f s i) (f' t i) t) :
    HasDerivAt (fun s ↦ vec4CLM (f s)) (vec4CLM (f' t)) t :=
  vec4CLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 hf)

/-- Four-dimensional perturbation curve `γ_ε(t) = (cos t, sin t, ε cos(2t), ε sin(2t))`
exhibiting the separation between the `C⁴` curve topology and Frenet controls. -/
noncomputable def dimFourWarningCurve (ε t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm
    ![Real.cos t, Real.sin t, ε * Real.cos (2 * t), ε * Real.sin (2 * t)]

/-- Definitional unfolding of `dimFourWarningCurve`. -/
theorem dimFourWarningCurve_def (ε t : ℝ) :
    dimFourWarningCurve ε t = (WithLp.equiv 2 (Fin 4 → ℝ)).symm
      ![Real.cos t, Real.sin t, ε * Real.cos (2 * t), ε * Real.sin (2 * t)] :=
  rfl

/-- Coordinate evaluation of `dimFourWarningCurve`. -/
@[simp, grind =]
theorem dimFourWarningCurve_apply (ε t : ℝ) (i : Fin 4) :
    dimFourWarningCurve ε t i =
      ![Real.cos t, Real.sin t, ε * Real.cos (2 * t), ε * Real.sin (2 * t)] i :=
  rfl

private noncomputable def dimFourDeriv1 (ε t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  vec4CLM ![-Real.sin t, Real.cos t, -2 * ε * Real.sin (2 * t), 2 * ε * Real.cos (2 * t)]

private noncomputable def dimFourDeriv2 (ε t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  vec4CLM ![-Real.cos t, -Real.sin t, -4 * ε * Real.cos (2 * t), -4 * ε * Real.sin (2 * t)]

private noncomputable def dimFourDeriv3 (ε t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  vec4CLM ![Real.sin t, -Real.cos t, 8 * ε * Real.sin (2 * t), -8 * ε * Real.cos (2 * t)]

private noncomputable def dimFourDeriv4 (ε t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  vec4CLM ![Real.cos t, Real.sin t, 16 * ε * Real.cos (2 * t), 16 * ε * Real.sin (2 * t)]

private lemma hasDerivAt_const_mul_cos_two (a t : ℝ) :
    HasDerivAt (fun s ↦ a * Real.cos (2 * s)) (-2 * a * Real.sin (2 * t)) t := by
  simpa [mul_comm, mul_assoc] using
    ((Real.hasDerivAt_cos (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).const_mul a

private lemma hasDerivAt_const_mul_sin_two (a t : ℝ) :
    HasDerivAt (fun s ↦ a * Real.sin (2 * s)) (2 * a * Real.cos (2 * t)) t := by
  simpa [mul_comm, mul_assoc] using
    ((Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).const_mul a

private lemma hasDerivAt_neg_cos (t : ℝ) :
    HasDerivAt (fun s ↦ -Real.cos s) (Real.sin t) t :=
  (Real.hasDerivAt_cos t).neg.congr_deriv (neg_neg _)

private lemma hasDerivAt_neg_sin (t : ℝ) :
    HasDerivAt (fun s ↦ -Real.sin s) (-Real.cos t) t :=
  (Real.hasDerivAt_sin t).neg

private lemma hasDerivAt_mul_cos2 (a b t : ℝ) (h : b = -2 * a) :
    HasDerivAt (fun s ↦ a * Real.cos (2 * s)) (b * Real.sin (2 * t)) t := by
  subst h
  exact hasDerivAt_const_mul_cos_two a t

private lemma hasDerivAt_mul_sin2 (a b t : ℝ) (h : b = 2 * a) :
    HasDerivAt (fun s ↦ a * Real.sin (2 * s)) (b * Real.cos (2 * t)) t := by
  subst h
  exact hasDerivAt_const_mul_sin_two a t

private lemma hasDerivAt_dimFourWarningCurve (ε t : ℝ) :
    HasDerivAt (dimFourWarningCurve ε) (dimFourDeriv1 ε t) t := by
  refine hasDerivAt_vec4
    (f := fun s ↦ ![Real.cos s, Real.sin s, ε * Real.cos (2 * s), ε * Real.sin (2 * s)])
    (f' := fun t ↦ ![-Real.sin t, Real.cos t, -2 * ε * Real.sin (2 * t),
      2 * ε * Real.cos (2 * t)]) fun i ↦ ?_
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_const_mul_cos_two ε t
  · exact hasDerivAt_const_mul_sin_two ε t

private lemma hasDerivAt_dimFourDeriv1 (ε t : ℝ) :
    HasDerivAt (dimFourDeriv1 ε) (dimFourDeriv2 ε t) t := by
  refine hasDerivAt_vec4
    (f := fun s ↦ ![-Real.sin s, Real.cos s, -2 * ε * Real.sin (2 * s),
      2 * ε * Real.cos (2 * s)])
    (f' := fun t ↦ ![-Real.cos t, -Real.sin t, -4 * ε * Real.cos (2 * t),
      -4 * ε * Real.sin (2 * t)]) fun i ↦ ?_
  fin_cases i
  · exact hasDerivAt_neg_sin t
  · exact Real.hasDerivAt_cos t
  · exact hasDerivAt_mul_sin2 (-2 * ε) _ t (by ring)
  · exact hasDerivAt_mul_cos2 (2 * ε) _ t (by ring)

private lemma hasDerivAt_dimFourDeriv2 (ε t : ℝ) :
    HasDerivAt (dimFourDeriv2 ε) (dimFourDeriv3 ε t) t := by
  refine hasDerivAt_vec4
    (f := fun s ↦ ![-Real.cos s, -Real.sin s, -4 * ε * Real.cos (2 * s),
      -4 * ε * Real.sin (2 * s)])
    (f' := fun t ↦ ![Real.sin t, -Real.cos t, 8 * ε * Real.sin (2 * t),
      -8 * ε * Real.cos (2 * t)]) fun i ↦ ?_
  fin_cases i
  · exact hasDerivAt_neg_cos t
  · exact hasDerivAt_neg_sin t
  · exact hasDerivAt_mul_cos2 (-4 * ε) _ t (by ring)
  · exact hasDerivAt_mul_sin2 (-4 * ε) _ t (by ring)

private lemma hasDerivAt_dimFourDeriv3 (ε t : ℝ) :
    HasDerivAt (dimFourDeriv3 ε) (dimFourDeriv4 ε t) t := by
  refine hasDerivAt_vec4
    (f := fun s ↦ ![Real.sin s, -Real.cos s, 8 * ε * Real.sin (2 * s),
      -8 * ε * Real.cos (2 * s)])
    (f' := fun t ↦ ![Real.cos t, Real.sin t, 16 * ε * Real.cos (2 * t),
      16 * ε * Real.sin (2 * t)]) fun i ↦ ?_
  fin_cases i
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_neg_cos t
  · exact hasDerivAt_mul_sin2 (8 * ε) _ t (by ring)
  · exact hasDerivAt_mul_cos2 (-8 * ε) _ t (by ring)

private lemma iteratedDeriv_dimFourWarningCurve_eq (ε : ℝ) :
    iteratedDeriv 1 (dimFourWarningCurve ε) = dimFourDeriv1 ε ∧
    iteratedDeriv 2 (dimFourWarningCurve ε) = dimFourDeriv2 ε ∧
    iteratedDeriv 3 (dimFourWarningCurve ε) = dimFourDeriv3 ε ∧
    iteratedDeriv 4 (dimFourWarningCurve ε) = dimFourDeriv4 ε := by
  have h1 : iteratedDeriv 1 (dimFourWarningCurve ε) = dimFourDeriv1 ε := by
    ext t i
    rw [iteratedDeriv_one, (hasDerivAt_dimFourWarningCurve ε t).deriv]
  have h2 : iteratedDeriv 2 (dimFourWarningCurve ε) = dimFourDeriv2 ε := by
    ext t i
    rw [iteratedDeriv_succ, h1, (hasDerivAt_dimFourDeriv1 ε t).deriv]
  have h3 : iteratedDeriv 3 (dimFourWarningCurve ε) = dimFourDeriv3 ε := by
    ext t i
    rw [iteratedDeriv_succ, h2, (hasDerivAt_dimFourDeriv2 ε t).deriv]
  have h4 : iteratedDeriv 4 (dimFourWarningCurve ε) = dimFourDeriv4 ε := by
    ext t i
    rw [iteratedDeriv_succ, h3, (hasDerivAt_dimFourDeriv3 ε t).deriv]
  exact ⟨h1, h2, h3, h4⟩

/-- Constant speed `‖γ_ε'(t)‖ = √(1 + 4 ε²)` of `dimFourWarningCurve ε`. -/
theorem norm_deriv_dimFourWarningCurve (ε t : ℝ) :
    ‖deriv (dimFourWarningCurve ε) t‖ = Real.sqrt (1 + 4 * ε ^ 2) := by
  rw [(hasDerivAt_dimFourWarningCurve ε t).deriv]
  have hsq : ‖dimFourDeriv1 ε t‖ ^ 2 = 1 + 4 * ε ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four]
    simp only [dimFourDeriv1, vec4CLM_apply, RCLike.inner_apply, conj_trivial,
      vec4_zero, vec4_one, vec4_two, vec4_three]
    linear_combination
      Real.sin_sq_add_cos_sq t + 4 * ε ^ 2 * Real.sin_sq_add_cos_sq (2 * t)
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Wronskian determinant of `dimFourWarningCurve ε`:
`det(γ_ε', γ_ε'', γ_ε^{(3)}, γ_ε^{(4)}) = 72 * ε ^ 2`. -/
theorem wronskian_dimFourWarningCurve (ε t : ℝ) :
    Matrix.det (Matrix.of fun i j : Fin 4 ↦
      iteratedDeriv (j.val + 1) (dimFourWarningCurve ε) t i) = 72 * ε ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := iteratedDeriv_dimFourWarningCurve_eq ε
  have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have hsuc2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  have hs00 : Fin.succAbove (0 : Fin 4) 0 = 1 := rfl
  have hs01 : Fin.succAbove (0 : Fin 4) 1 = 2 := rfl
  have hs02 : Fin.succAbove (0 : Fin 4) 2 = 3 := rfl
  have hs10 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
  have hs11 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
  have hs12 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have hs20 : Fin.succAbove (2 : Fin 4) 0 = 0 := rfl
  have hs21 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
  have hs22 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have hs30 : Fin.succAbove (3 : Fin 4) 0 = 0 := rfl
  have hs31 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
  have hs32 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    hval3, h1, h2, h3, h4, Matrix.det_fin_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    hsuc2, hs00, hs01, hs02, hs10, hs11, hs12, hs20, hs21, hs22, hs30, hs31, hs32]
  simp only [dimFourDeriv1, dimFourDeriv2, dimFourDeriv3, dimFourDeriv4, vec4CLM_apply,
    vec4_zero, vec4_one, vec4_two, vec4_three]
  linear_combination
    72 * ε ^ 2 * (Real.sin (2 * t) ^ 2 + Real.cos (2 * t) ^ 2) * Real.sin_sq_add_cos_sq t +
      72 * ε ^ 2 * Real.sin_sq_add_cos_sq (2 * t)

/-- First Frenet curvature `κ₁(ε) = √(1 + 16 ε²) / (1 + 4 ε²)` of `dimFourWarningCurve ε`. -/
noncomputable def dimFourWarningCurvature₁ (ε : ℝ) : ℝ :=
  Real.sqrt (1 + 16 * ε ^ 2) / (1 + 4 * ε ^ 2)

/-- Definitional unfolding of `dimFourWarningCurvature₁`. -/
theorem dimFourWarningCurvature₁_def (ε : ℝ) :
    dimFourWarningCurvature₁ ε = Real.sqrt (1 + 16 * ε ^ 2) / (1 + 4 * ε ^ 2) :=
  rfl

/-- Second Frenet curvature (torsion) `κ₂(ε) = 6 |ε| / ((1 + 4 ε²) √(1 + 16 ε²))` of
`dimFourWarningCurve ε`. -/
noncomputable def dimFourWarningCurvature₂ (ε : ℝ) : ℝ :=
  6 * |ε| / ((1 + 4 * ε ^ 2) * Real.sqrt (1 + 16 * ε ^ 2))

/-- Definitional unfolding of `dimFourWarningCurvature₂`. -/
theorem dimFourWarningCurvature₂_def (ε : ℝ) :
    dimFourWarningCurvature₂ ε = 6 * |ε| / ((1 + 4 * ε ^ 2) * Real.sqrt (1 + 16 * ε ^ 2)) :=
  rfl

/-- Third Frenet curvature `κ₃(ε) = 2 / √(1 + 16 ε²)` of `dimFourWarningCurve ε`. -/
noncomputable def dimFourWarningCurvature₃ (ε : ℝ) : ℝ :=
  2 / Real.sqrt (1 + 16 * ε ^ 2)

/-- Definitional unfolding of `dimFourWarningCurvature₃`. -/
theorem dimFourWarningCurvature₃_def (ε : ℝ) :
    dimFourWarningCurvature₃ ε = 2 / Real.sqrt (1 + 16 * ε ^ 2) :=
  rfl

/-- Strict positivity of `dimFourWarningCurvature₁ ε`, `dimFourWarningCurvature₂ ε`, and
`dimFourWarningCurvature₃ ε` for `ε ≠ 0`. -/
theorem dimFourWarningCurvatures_pos {ε : ℝ} (hε : ε ≠ 0) :
    0 < dimFourWarningCurvature₁ ε ∧
    0 < dimFourWarningCurvature₂ ε ∧
    0 < dimFourWarningCurvature₃ ε := by
  have hA : 0 < 1 + 4 * ε ^ 2 := by positivity
  have hB : 0 < Real.sqrt (1 + 16 * ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  have habs : 0 < |ε| := abs_pos.2 hε
  refine ⟨div_pos hB hA, div_pos (by positivity) (mul_pos hA hB), div_pos zero_lt_two hB⟩

/-- Sign function taking value `1` for `0 ≤ ε` and `-1` for `ε < 0`. -/
noncomputable def signReal (ε : ℝ) : ℝ :=
  if 0 ≤ ε then 1 else -1

/-- Definitional unfolding of `signReal`. -/
theorem signReal_def (ε : ℝ) : signReal ε = if 0 ≤ ε then 1 else -1 :=
  rfl

private lemma signReal_mul_self_eq_abs (ε : ℝ) : signReal ε * ε = |ε| := by
  by_cases h : 0 ≤ ε
  · rw [signReal, ite_eq_left h, abs_of_nonneg h, one_mul]
  · rw [signReal, ite_eq_right h, abs_of_neg (lt_of_not_ge h)]
    ring

private lemma signReal_mul_abs (ε : ℝ) : signReal ε * |ε| = ε := by
  by_cases h : 0 ≤ ε
  · rw [signReal, ite_eq_left h, abs_of_nonneg h, one_mul]
  · rw [signReal, ite_eq_right h, abs_of_neg (lt_of_not_ge h)]
    ring

private lemma signReal_sq (ε : ℝ) : signReal ε ^ 2 = 1 := by
  by_cases h : 0 ≤ ε
  · rw [signReal, ite_eq_left h, one_pow]
  · rw [signReal, ite_eq_right h]
    norm_num

/-- Explicit orthonormal Frenet frame vectors `(e₀, e₁, e₂, e₃)` along `dimFourWarningCurve ε`. -/
noncomputable def dimFourWarningFrameVec (ε : ℝ) (i : Fin 4) (t : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  ![(1 / Real.sqrt (1 + 4 * ε ^ 2)) • (WithLp.equiv 2 (Fin 4 → ℝ)).symm
      ![-Real.sin t, Real.cos t, -2 * ε * Real.sin (2 * t), 2 * ε * Real.cos (2 * t)],
    (1 / Real.sqrt (1 + 16 * ε ^ 2)) • (WithLp.equiv 2 (Fin 4 → ℝ)).symm
      ![-Real.cos t, -Real.sin t, -4 * ε * Real.cos (2 * t), -4 * ε * Real.sin (2 * t)],
    (1 / Real.sqrt (1 + 4 * ε ^ 2)) • (WithLp.equiv 2 (Fin 4 → ℝ)).symm
      ![-2 * |ε| * Real.sin t, 2 * |ε| * Real.cos t,
        signReal ε * Real.sin (2 * t), -signReal ε * Real.cos (2 * t)],
    (1 / Real.sqrt (1 + 16 * ε ^ 2)) • (WithLp.equiv 2 (Fin 4 → ℝ)).symm
      ![-4 * |ε| * Real.cos t, -4 * |ε| * Real.sin t,
        signReal ε * Real.cos (2 * t), signReal ε * Real.sin (2 * t)]] i

private lemma dimFourWarningFrameVec_0 (ε t : ℝ) :
    dimFourWarningFrameVec ε 0 t = (1 / Real.sqrt (1 + 4 * ε ^ 2)) • vec4CLM
      ![-Real.sin t, Real.cos t, -2 * ε * Real.sin (2 * t), 2 * ε * Real.cos (2 * t)] :=
  rfl

private lemma dimFourWarningFrameVec_1 (ε t : ℝ) :
    dimFourWarningFrameVec ε 1 t = (1 / Real.sqrt (1 + 16 * ε ^ 2)) • vec4CLM
      ![-Real.cos t, -Real.sin t, -4 * ε * Real.cos (2 * t), -4 * ε * Real.sin (2 * t)] :=
  rfl

private lemma dimFourWarningFrameVec_2 (ε t : ℝ) :
    dimFourWarningFrameVec ε 2 t = (1 / Real.sqrt (1 + 4 * ε ^ 2)) • vec4CLM
      ![-2 * |ε| * Real.sin t, 2 * |ε| * Real.cos t,
        signReal ε * Real.sin (2 * t), -signReal ε * Real.cos (2 * t)] :=
  rfl

private lemma dimFourWarningFrameVec_3 (ε t : ℝ) :
    dimFourWarningFrameVec ε 3 t = (1 / Real.sqrt (1 + 16 * ε ^ 2)) • vec4CLM
      ![-4 * |ε| * Real.cos t, -4 * |ε| * Real.sin t,
        signReal ε * Real.cos (2 * t), signReal ε * Real.sin (2 * t)] :=
  rfl

/-- The zeroth frame vector `dimFourWarningFrameVec ε 0 t` is the unit tangent vector of
`dimFourWarningCurve ε`. -/
theorem dimFourWarningFrameVec_zero_eq_unitTangent (ε t : ℝ) :
    dimFourWarningFrameVec ε 0 t =
      (1 / Real.sqrt (1 + 4 * ε ^ 2)) • deriv (dimFourWarningCurve ε) t := by
  rw [(hasDerivAt_dimFourWarningCurve ε t).deriv]
  rfl

private lemma inner_vec4CLM (x y : Fin 4 → ℝ) :
    ⟪vec4CLM x, vec4CLM y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [vec4CLM_apply, RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_dimFour_00 (ε t : ℝ) :
    ⟪dimFourWarningFrameVec ε 0 t, dimFourWarningFrameVec ε 0 t⟫ = 1 := by
  have hAne : Real.sqrt (1 + 4 * ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [dimFourWarningFrameVec_0]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_vec4CLM,
    vec4_zero, vec4_one, vec4_two, vec4_three]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  linear_combination Real.sin_sq_add_cos_sq t + 4 * ε ^ 2 * Real.sin_sq_add_cos_sq (2 * t)

private lemma inner_dimFour_01 (ε t : ℝ) :
    ⟪dimFourWarningFrameVec ε 0 t, dimFourWarningFrameVec ε 1 t⟫ = 0 := by
  rw [dimFourWarningFrameVec_0, dimFourWarningFrameVec_1]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_vec4CLM,
    vec4_zero, vec4_one, vec4_two, vec4_three]
  ring

private lemma inner_dimFour_02 (ε t : ℝ) :
    ⟪dimFourWarningFrameVec ε 0 t, dimFourWarningFrameVec ε 2 t⟫ = 0 := by
  have hAne : Real.sqrt (1 + 4 * ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hs1 : signReal ε * ε = |ε| := signReal_mul_self_eq_abs ε
  rw [dimFourWarningFrameVec_0, dimFourWarningFrameVec_2]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_vec4CLM,
    vec4_zero, vec4_one, vec4_two, vec4_three]
  field_simp
  linear_combination (2 * |ε|) * Real.sin_sq_add_cos_sq t -
    2 * Real.sin (2 * t) ^ 2 * hs1 - 2 * Real.cos (2 * t) ^ 2 * hs1 -
    (2 * |ε|) * Real.sin_sq_add_cos_sq (2 * t)

private lemma inner_dimFour_03 (ε t : ℝ) :
    ⟪dimFourWarningFrameVec ε 0 t, dimFourWarningFrameVec ε 3 t⟫ = 0 := by
  rw [dimFourWarningFrameVec_0, dimFourWarningFrameVec_3]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_vec4CLM,
    vec4_zero, vec4_one, vec4_two, vec4_three]
  ring

private lemma inner_dimFour_11 (ε t : ℝ) :
    ⟪dimFourWarningFrameVec ε 1 t, dimFourWarningFrameVec ε 1 t⟫ = 1 := by
  have hBne : Real.sqrt (1 + 16 * ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [dimFourWarningFrameVec_1]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_vec4CLM,
    vec4_zero, vec4_one, vec4_two, vec4_three]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  linear_combination Real.sin_sq_add_cos_sq t + 16 * ε ^ 2 * Real.sin_sq_add_cos_sq (2 * t)

private lemma inner_dimFour_12 (ε t : ℝ) :
    ⟪dimFourWarningFrameVec ε 1 t, dimFourWarningFrameVec ε 2 t⟫ = 0 := by
  rw [dimFourWarningFrameVec_1, dimFourWarningFrameVec_2]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_vec4CLM,
    vec4_zero, vec4_one, vec4_two, vec4_three]
  ring

private lemma inner_dimFour_13 (ε t : ℝ) :
    ⟪dimFourWarningFrameVec ε 1 t, dimFourWarningFrameVec ε 3 t⟫ = 0 := by
  have hBne : Real.sqrt (1 + 16 * ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hs1 : signReal ε * ε = |ε| := signReal_mul_self_eq_abs ε
  rw [dimFourWarningFrameVec_1, dimFourWarningFrameVec_3]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_vec4CLM,
    vec4_zero, vec4_one, vec4_two, vec4_three]
  field_simp
  linear_combination (4 * |ε|) * Real.sin_sq_add_cos_sq t -
    4 * Real.cos (2 * t) ^ 2 * hs1 - 4 * Real.sin (2 * t) ^ 2 * hs1 -
    (4 * |ε|) * Real.sin_sq_add_cos_sq (2 * t)

private lemma inner_dimFour_22 (ε t : ℝ) :
    ⟪dimFourWarningFrameVec ε 2 t, dimFourWarningFrameVec ε 2 t⟫ = 1 := by
  have hAne : Real.sqrt (1 + 4 * ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hs2 : signReal ε ^ 2 = 1 := signReal_sq ε
  rw [dimFourWarningFrameVec_2]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_vec4CLM,
    vec4_zero, vec4_one, vec4_two, vec4_three]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  linear_combination 4 * (Real.sin t ^ 2 + Real.cos t ^ 2) * sq_abs ε +
    4 * ε ^ 2 * Real.sin_sq_add_cos_sq t +
    (Real.sin (2 * t) ^ 2 + Real.cos (2 * t) ^ 2) * hs2 +
    Real.sin_sq_add_cos_sq (2 * t)

private lemma inner_dimFour_23 (ε t : ℝ) :
    ⟪dimFourWarningFrameVec ε 2 t, dimFourWarningFrameVec ε 3 t⟫ = 0 := by
  rw [dimFourWarningFrameVec_2, dimFourWarningFrameVec_3]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_vec4CLM,
    vec4_zero, vec4_one, vec4_two, vec4_three]
  ring

private lemma inner_dimFour_33 (ε t : ℝ) :
    ⟪dimFourWarningFrameVec ε 3 t, dimFourWarningFrameVec ε 3 t⟫ = 1 := by
  have hBne : Real.sqrt (1 + 16 * ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hs2 : signReal ε ^ 2 = 1 := signReal_sq ε
  rw [dimFourWarningFrameVec_3]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_vec4CLM,
    vec4_zero, vec4_one, vec4_two, vec4_three]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  linear_combination 16 * (Real.sin t ^ 2 + Real.cos t ^ 2) * sq_abs ε +
    16 * ε ^ 2 * Real.sin_sq_add_cos_sq t +
    (Real.cos (2 * t) ^ 2 + Real.sin (2 * t) ^ 2) * hs2 +
    Real.sin_sq_add_cos_sq (2 * t)

private lemma inner_dimFourWarningFrameVec_le {ε : ℝ} {i j : Fin 4} (hij : i.val ≤ j.val)
    (t : ℝ) :
    ⟪dimFourWarningFrameVec ε i t, dimFourWarningFrameVec ε j t⟫ = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j
  · exact inner_dimFour_00 ε t
  · exact inner_dimFour_01 ε t
  · exact inner_dimFour_02 ε t
  · exact inner_dimFour_03 ε t
  · exact absurd hij (by decide)
  · exact inner_dimFour_11 ε t
  · exact inner_dimFour_12 ε t
  · exact inner_dimFour_13 ε t
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact inner_dimFour_22 ε t
  · exact inner_dimFour_23 ε t
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact inner_dimFour_33 ε t

/-- Orthonormality of the four frame vectors `dimFourWarningFrameVec ε i t` for all `ε` and `t`. -/
theorem inner_dimFourWarningFrameVec (ε : ℝ) (i j : Fin 4) (t : ℝ) :
    ⟪dimFourWarningFrameVec ε i t, dimFourWarningFrameVec ε j t⟫ = if i = j then 1 else 0 := by
  rcases le_total i.val j.val with hij | hij
  · exact inner_dimFourWarningFrameVec_le hij t
  · rw [real_inner_comm]
    simpa only [eq_comm] using inner_dimFourWarningFrameVec_le hij t

/-- Unit norm of each frame vector `dimFourWarningFrameVec ε i t`. -/
theorem norm_dimFourWarningFrameVec (ε : ℝ) (i : Fin 4) (t : ℝ) :
    ‖dimFourWarningFrameVec ε i t‖ = 1 := by
  have hsq : ‖dimFourWarningFrameVec ε i t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_dimFourWarningFrameVec ε i i t, ite_eq_left rfl]
  nlinarith [norm_nonneg (dimFourWarningFrameVec ε i t)]

private lemma eq_of_vec4_coord {x y : EuclideanSpace ℝ (Fin 4)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Exact Frenet differential equations satisfied by `dimFourWarningFrameVec ε` along
`dimFourWarningCurve ε` with speed `v = √(1 + 4 ε²)` and curvatures `κ₁, κ₂, κ₃`. -/
theorem hasDerivAt_dimFourWarningFrameVec (ε t : ℝ) :
    let v := Real.sqrt (1 + 4 * ε ^ 2)
    HasDerivAt (dimFourWarningFrameVec ε 0)
      ((v * dimFourWarningCurvature₁ ε) • dimFourWarningFrameVec ε 1 t) t ∧
    HasDerivAt (dimFourWarningFrameVec ε 1)
      ((v * dimFourWarningCurvature₂ ε) • dimFourWarningFrameVec ε 2 t -
       (v * dimFourWarningCurvature₁ ε) • dimFourWarningFrameVec ε 0 t) t ∧
    HasDerivAt (dimFourWarningFrameVec ε 2)
      ((v * dimFourWarningCurvature₃ ε) • dimFourWarningFrameVec ε 3 t -
       (v * dimFourWarningCurvature₂ ε) • dimFourWarningFrameVec ε 1 t) t ∧
    HasDerivAt (dimFourWarningFrameVec ε 3)
      (-(v * dimFourWarningCurvature₃ ε) • dimFourWarningFrameVec ε 2 t) t := by
  intro v
  have hAne : Real.sqrt (1 + 4 * ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hBne : Real.sqrt (1 + 16 * ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hs1 : signReal ε * |ε| = ε := signReal_mul_abs ε
  have hs2 : signReal ε * ε = |ε| := signReal_mul_self_eq_abs ε
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd : HasDerivAt (dimFourWarningFrameVec ε 0)
        ((1 / Real.sqrt (1 + 4 * ε ^ 2)) • vec4CLM
          ![-Real.cos t, -Real.sin t, -4 * ε * Real.cos (2 * t), -4 * ε * Real.sin (2 * t)]) t := by
      rw [funext (dimFourWarningFrameVec_0 ε)]
      refine (hasDerivAt_vec4
        (f := fun s ↦ ![-Real.sin s, Real.cos s, -2 * ε * Real.sin (2 * s),
          2 * ε * Real.cos (2 * s)])
        (f' := fun t ↦ ![-Real.cos t, -Real.sin t, -4 * ε * Real.cos (2 * t),
          -4 * ε * Real.sin (2 * t)]) fun i ↦ ?_).const_smul (1 / Real.sqrt (1 + 4 * ε ^ 2))
      fin_cases i
      · exact hasDerivAt_neg_sin t
      · exact Real.hasDerivAt_cos t
      · exact hasDerivAt_mul_sin2 (-2 * ε) _ t (by ring)
      · exact hasDerivAt_mul_cos2 (2 * ε) _ t (by ring)
    refine hd.congr_deriv (eq_of_vec4_coord ?_ ?_ ?_ ?_)
    · rw [dimFourWarningFrameVec_1]
      simp only [dimFourWarningCurvature₁, v, PiLp.smul_apply, smul_eq_mul, vec4CLM_apply,
        vec4_zero]
      field_simp; rw [Real.sq_sqrt (by positivity)]
    · rw [dimFourWarningFrameVec_1]
      simp only [dimFourWarningCurvature₁, v, PiLp.smul_apply, smul_eq_mul, vec4CLM_apply,
        vec4_one]
      field_simp; rw [Real.sq_sqrt (by positivity)]
    · rw [dimFourWarningFrameVec_1]
      simp only [dimFourWarningCurvature₁, v, PiLp.smul_apply, smul_eq_mul, vec4CLM_apply,
        vec4_two]
      field_simp; rw [Real.sq_sqrt (by positivity)]
    · rw [dimFourWarningFrameVec_1]
      simp only [dimFourWarningCurvature₁, v, PiLp.smul_apply, smul_eq_mul, vec4CLM_apply,
        vec4_three]
      field_simp; rw [Real.sq_sqrt (by positivity)]
  · have hd : HasDerivAt (dimFourWarningFrameVec ε 1)
        ((1 / Real.sqrt (1 + 16 * ε ^ 2)) • vec4CLM
          ![Real.sin t, -Real.cos t, 8 * ε * Real.sin (2 * t), -8 * ε * Real.cos (2 * t)]) t := by
      rw [funext (dimFourWarningFrameVec_1 ε)]
      refine (hasDerivAt_vec4
        (f := fun s ↦ ![-Real.cos s, -Real.sin s, -4 * ε * Real.cos (2 * s),
          -4 * ε * Real.sin (2 * s)])
        (f' := fun t ↦ ![Real.sin t, -Real.cos t, 8 * ε * Real.sin (2 * t),
          -8 * ε * Real.cos (2 * t)]) fun i ↦ ?_).const_smul (1 / Real.sqrt (1 + 16 * ε ^ 2))
      fin_cases i
      · exact hasDerivAt_neg_cos t
      · exact hasDerivAt_neg_sin t
      · exact hasDerivAt_mul_cos2 (-4 * ε) _ t (by ring)
      · exact hasDerivAt_mul_sin2 (-4 * ε) _ t (by ring)
    refine hd.congr_deriv (eq_of_vec4_coord ?_ ?_ ?_ ?_)
    · rw [dimFourWarningFrameVec_0, dimFourWarningFrameVec_2]
      simp only [dimFourWarningCurvature₁, dimFourWarningCurvature₂, v, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, vec4CLM_apply, vec4_zero]
      field_simp; repeat rw [Real.sq_sqrt (by positivity)]
      linear_combination 12 * Real.sin t * sq_abs ε
    · rw [dimFourWarningFrameVec_0, dimFourWarningFrameVec_2]
      simp only [dimFourWarningCurvature₁, dimFourWarningCurvature₂, v, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, vec4CLM_apply, vec4_one]
      field_simp; repeat rw [Real.sq_sqrt (by positivity)]
      linear_combination -12 * Real.cos t * sq_abs ε
    · rw [dimFourWarningFrameVec_0, dimFourWarningFrameVec_2]
      simp only [dimFourWarningCurvature₁, dimFourWarningCurvature₂, v, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, vec4CLM_apply, vec4_two]
      field_simp; repeat rw [Real.sq_sqrt (by positivity)]
      linear_combination -6 * Real.sin (2 * t) * hs1
    · rw [dimFourWarningFrameVec_0, dimFourWarningFrameVec_2]
      simp only [dimFourWarningCurvature₁, dimFourWarningCurvature₂, v, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, vec4CLM_apply, vec4_three]
      field_simp; repeat rw [Real.sq_sqrt (by positivity)]
      linear_combination 6 * Real.cos (2 * t) * hs1
  · have hd : HasDerivAt (dimFourWarningFrameVec ε 2)
        ((1 / Real.sqrt (1 + 4 * ε ^ 2)) • vec4CLM
          ![-2 * |ε| * Real.cos t, -2 * |ε| * Real.sin t,
            2 * signReal ε * Real.cos (2 * t), 2 * signReal ε * Real.sin (2 * t)]) t := by
      rw [funext (dimFourWarningFrameVec_2 ε)]
      refine (hasDerivAt_vec4
        (f := fun s ↦ ![-2 * |ε| * Real.sin s, 2 * |ε| * Real.cos s,
          signReal ε * Real.sin (2 * s), -signReal ε * Real.cos (2 * s)])
        (f' := fun t ↦ ![-2 * |ε| * Real.cos t, -2 * |ε| * Real.sin t,
          2 * signReal ε * Real.cos (2 * t), 2 * signReal ε * Real.sin (2 * t)])
        fun i ↦ ?_).const_smul (1 / Real.sqrt (1 + 4 * ε ^ 2))
      fin_cases i
      · simpa [mul_comm, mul_assoc] using (Real.hasDerivAt_sin t).const_mul (-2 * |ε|)
      · simpa [mul_comm, mul_assoc] using (Real.hasDerivAt_cos t).const_mul (2 * |ε|)
      · exact hasDerivAt_mul_sin2 (signReal ε) _ t (by ring)
      · exact hasDerivAt_mul_cos2 (-signReal ε) _ t (by ring)
    refine hd.congr_deriv (eq_of_vec4_coord ?_ ?_ ?_ ?_)
    · rw [dimFourWarningFrameVec_1, dimFourWarningFrameVec_3]
      simp only [dimFourWarningCurvature₂, dimFourWarningCurvature₃, v, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, vec4CLM_apply, vec4_zero]
      field_simp; ring_nf; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    · rw [dimFourWarningFrameVec_1, dimFourWarningFrameVec_3]
      simp only [dimFourWarningCurvature₂, dimFourWarningCurvature₃, v, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, vec4CLM_apply, vec4_one]
      field_simp; ring_nf; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    · rw [dimFourWarningFrameVec_1, dimFourWarningFrameVec_3]
      simp only [dimFourWarningCurvature₂, dimFourWarningCurvature₃, v, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, vec4CLM_apply, vec4_two]
      field_simp; repeat rw [Real.sq_sqrt (by positivity)]
      linear_combination (24 * ε + 96 * ε ^ 3) * Real.cos (2 * t) * hs2
    · rw [dimFourWarningFrameVec_1, dimFourWarningFrameVec_3]
      simp only [dimFourWarningCurvature₂, dimFourWarningCurvature₃, v, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, vec4CLM_apply, vec4_three]
      field_simp; repeat rw [Real.sq_sqrt (by positivity)]
      linear_combination (24 * ε + 96 * ε ^ 3) * Real.sin (2 * t) * hs2
  · have hd : HasDerivAt (dimFourWarningFrameVec ε 3)
        ((1 / Real.sqrt (1 + 16 * ε ^ 2)) • vec4CLM
          ![4 * |ε| * Real.sin t, -4 * |ε| * Real.cos t,
            -2 * signReal ε * Real.sin (2 * t), 2 * signReal ε * Real.cos (2 * t)]) t := by
      rw [funext (dimFourWarningFrameVec_3 ε)]
      refine (hasDerivAt_vec4
        (f := fun s ↦ ![-4 * |ε| * Real.cos s, -4 * |ε| * Real.sin s,
          signReal ε * Real.cos (2 * s), signReal ε * Real.sin (2 * s)])
        (f' := fun t ↦ ![4 * |ε| * Real.sin t, -4 * |ε| * Real.cos t,
          -2 * signReal ε * Real.sin (2 * t), 2 * signReal ε * Real.cos (2 * t)])
        fun i ↦ ?_).const_smul (1 / Real.sqrt (1 + 16 * ε ^ 2))
      fin_cases i
      · simpa [mul_comm, mul_assoc] using (Real.hasDerivAt_cos t).const_mul (-4 * |ε|)
      · simpa [mul_comm, mul_assoc] using (Real.hasDerivAt_sin t).const_mul (-4 * |ε|)
      · exact hasDerivAt_mul_cos2 (signReal ε) _ t (by ring)
      · exact hasDerivAt_mul_sin2 (signReal ε) _ t (by ring)
    refine hd.congr_deriv (eq_of_vec4_coord ?_ ?_ ?_ ?_)
    · rw [dimFourWarningFrameVec_2]
      simp only [dimFourWarningCurvature₃, v, PiLp.smul_apply, smul_eq_mul, vec4CLM_apply,
        vec4_zero]
      field_simp; ring
    · rw [dimFourWarningFrameVec_2]
      simp only [dimFourWarningCurvature₃, v, PiLp.smul_apply, smul_eq_mul, vec4CLM_apply,
        vec4_one]
      field_simp; ring
    · rw [dimFourWarningFrameVec_2]
      simp only [dimFourWarningCurvature₃, v, PiLp.smul_apply, smul_eq_mul, vec4CLM_apply,
        vec4_two]
      field_simp
    · rw [dimFourWarningFrameVec_2]
      simp only [dimFourWarningCurvature₃, v, PiLp.smul_apply, smul_eq_mul, vec4CLM_apply,
        vec4_three]
      field_simp

/-- Direct identification of `dimFourWarningCurvature₁ ε` with `‖T_ε'(t)‖ / speed`. -/
theorem norm_deriv_dimFourWarningTangent_div (ε t : ℝ) :
    ‖deriv (dimFourWarningFrameVec ε 0) t‖ / Real.sqrt (1 + 4 * ε ^ 2) =
      dimFourWarningCurvature₁ ε := by
  obtain ⟨h0, _, _, _⟩ := hasDerivAt_dimFourWarningFrameVec ε t
  rw [h0.deriv, norm_smul]
  dsimp only [dimFourWarningCurvature₁]
  rw [Real.norm_of_nonneg (by positivity), norm_dimFourWarningFrameVec ε 1 t, mul_one,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.2 (by positivity)).ne']

/-- Direct identification of `dimFourWarningCurvature₂ ε` with
`‖N_ε'(t) + (speed * κ₁(ε)) T_ε(t)‖ / speed`. -/
theorem norm_deriv_dimFourWarningNormal_div (ε t : ℝ) :
    ‖deriv (dimFourWarningFrameVec ε 1) t +
      (Real.sqrt (1 + 4 * ε ^ 2) * dimFourWarningCurvature₁ ε) •
        dimFourWarningFrameVec ε 0 t‖ / Real.sqrt (1 + 4 * ε ^ 2) =
      dimFourWarningCurvature₂ ε := by
  obtain ⟨_, h1, _, _⟩ := hasDerivAt_dimFourWarningFrameVec ε t
  rw [h1.deriv, sub_add_cancel, norm_smul]
  dsimp only [dimFourWarningCurvature₂]
  rw [Real.norm_of_nonneg (by positivity), norm_dimFourWarningFrameVec ε 2 t, mul_one,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.2 (by positivity)).ne']

/-- Direct identification of `dimFourWarningCurvature₃ ε` with
`‖B_ε'(t) + (speed * κ₂(ε)) N_ε(t)‖ / speed`. -/
theorem norm_deriv_dimFourWarningBinormal_div (ε t : ℝ) :
    ‖deriv (dimFourWarningFrameVec ε 2) t +
      (Real.sqrt (1 + 4 * ε ^ 2) * dimFourWarningCurvature₂ ε) •
        dimFourWarningFrameVec ε 1 t‖ / Real.sqrt (1 + 4 * ε ^ 2) =
      dimFourWarningCurvature₃ ε := by
  obtain ⟨_, _, h2, _⟩ := hasDerivAt_dimFourWarningFrameVec ε t
  rw [h2.deriv, sub_add_cancel, norm_smul]
  dsimp only [dimFourWarningCurvature₃]
  rw [Real.norm_of_nonneg (by positivity), norm_dimFourWarningFrameVec ε 3 t, mul_one,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.2 (by positivity)).ne']

/-- Limit of the first Frenet curvature `κ₁(ε) → 1` as `ε → 0`. -/
theorem tendsto_dimFourWarningCurvature₁ :
    Filter.Tendsto dimFourWarningCurvature₁ (𝓝 0) (𝓝 1) := by
  have hcont : Continuous dimFourWarningCurvature₁ := by
    refine Continuous.div ?_ (by fun_prop) (fun x ↦ by positivity)
    exact (by fun_prop : Continuous fun x : ℝ ↦ 1 + 16 * x ^ 2).sqrt
  simpa [dimFourWarningCurvature₁] using hcont.tendsto 0

/-- Limit of the second Frenet curvature (torsion) `κ₂(ε) → 0` as `ε → 0`. -/
theorem tendsto_dimFourWarningCurvature₂ :
    Filter.Tendsto dimFourWarningCurvature₂ (𝓝 0) (𝓝 0) := by
  have hcont : Continuous dimFourWarningCurvature₂ := by
    refine Continuous.div (continuous_const.mul continuous_abs) ?_ (fun x ↦ ?_)
    · exact (by fun_prop : Continuous fun x : ℝ ↦ 1 + 4 * x ^ 2).mul
        (by fun_prop : Continuous fun x : ℝ ↦ 1 + 16 * x ^ 2).sqrt
    · exact mul_ne_zero (by positivity) (Real.sqrt_pos.2 (by positivity)).ne'
  simpa [dimFourWarningCurvature₂] using hcont.tendsto 0

/-- Limit of the third Frenet curvature `κ₃(ε) → 2` as `ε → 0` (demonstrating that the highest
Frenet control fails to converge to `0` near the once-traversed plane circle). -/
theorem tendsto_dimFourWarningCurvature₃ :
    Filter.Tendsto dimFourWarningCurvature₃ (𝓝 0) (𝓝 2) := by
  have hcont : Continuous dimFourWarningCurvature₃ := by
    refine Continuous.div continuous_const ?_ (fun x ↦ (Real.sqrt_pos.2 (by positivity)).ne')
    exact (by fun_prop : Continuous fun x : ℝ ↦ 1 + 16 * x ^ 2).sqrt
  simpa [dimFourWarningCurvature₃] using hcont.tendsto 0

end DimensionFourWarning

end Papers.arxiv_2606_10606
