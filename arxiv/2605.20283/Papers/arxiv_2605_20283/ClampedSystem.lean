module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Kounchev, H. Render, G. Simeonov, Ts.
   Tsachev, "Fast algorithms for interpolation with clamped $L$-splines of order four",
   arXiv:2605.20283, https://arxiv.org/abs/2605.20283. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Papers.arxiv_2605_20283.HyperbolicBasis

/-!
# Clamped $L_\xi^2$-Spline System Matrices, Closed-Form Entries, and Diagonal Dominance

Tridiagonal system matrices $\widetilde{R}$ and $\widetilde{Q}$ and the main invertibility theorem
for clamped $L_\xi^2$-spline interpolation from Section 3 of
Kounchev--Render--Simeonov--Tsachev (arXiv:2605.20283):

1. **System matrices (`clampedR`, `clampedQ`, `clampedRHS`)**: explicit $(m + 2) \times (m + 2)$
   matrices and boundary slope vector valid for all $m \in \mathbb{N}$ (including $m = 0$), row
   characterizations, hyperbolic closed-form entry formulas in terms of `rhoFun`, `sigmaFun`,
   `Real.sinh`, and `Real.cosh`, and tridiagonality (`clampedR_isTridiagonal`,
   `clampedQ_isTridiagonal`).
2. **Strict row diagonal dominance and invertibility of `clampedR`**: proof that `clampedR xi t`
   is strictly row diagonally dominant (`clampedR_isStrictlyRowDiagDominant`), a matrix unit
   (`isUnit_clampedR`), has nonzero determinant (`det_clampedR_ne_zero`), and induces a bijective
   linear operator (`mulVec_clampedR_bijective`) whenever $0 < \xi$ and $t$ is strictly increasing.

## Main declarations

* `clampedR`, `clampedQ`, `clampedRHS`, `clampedR_isTridiagonal`, `clampedQ_isTridiagonal`
* `clampedR_zero_zero`, `clampedR_zero_one`, `clampedR_interior_sub`, `clampedR_interior_diag`,
  `clampedR_interior_sup`, `clampedR_last_sub`, `clampedR_last_last`
* `clampedQ_zero_zero`, `clampedQ_zero_one`, `clampedQ_interior_sub`, `clampedQ_interior_diag`,
  `clampedQ_interior_sup`, `clampedQ_last_sub`, `clampedQ_last_last`
* `clampedR_isStrictlyRowDiagDominant`, `isUnit_clampedR`, `det_clampedR_ne_zero`,
  `mulVec_clampedR_bijective`

## Source correspondence

* `CLAMPLED__SPLINES__v_17__OK___ARXIV__CORRECT.tex`, Section 3
  (lines 330--450): matrix system $\widetilde{R}\widetilde{\gamma}^T = \widetilde{Q}\mathbf{g}^T +
  \mathbf{d}^T$, tridiagonal structure of $\widetilde{R}$ and $\widetilde{Q}$, and Theorem 4
  (strict row diagonal dominance and invertibility of $\widetilde{R}$).

## Formalization Notes

* Section 3 (lines 370--372): the off-diagonal formula writes `\widetilde{Q}_{j-1,j}` and
  `\widetilde{Q}_{j+1,j}` (inherited from the transposed matrix `Q` in Section 2), whereas the
  matrix equation `\widetilde{R}\widetilde{\gamma}^T = \widetilde{Q}\mathbf{g}^T + \mathbf{d}^T`
  (lines 309--311, 334--335) and displayed matrix (lines 381--395) require row-major entries
  `Q̃_{j, j-1}` and `Q̃_{j, j+1}`; see `README.md#formalization-notes` and
  `clampedQLiteral_counterexample` in `ClampedSpline.lean`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2605_20283

/-! ### 1. Clamped System Matrices `clampedR`, `clampedQ`, and `clampedRHS` -/

section Matrices

/-- Tridiagonal `(m + 2) × (m + 2)` system matrix `R̃` for clamped `L_ξ²`-spline interpolation on
knots `t : Fin (m + 2) → ℝ`, built from endpoint first derivatives of `basisA1` and `basisB1`. -/
noncomputable def clampedR {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j ↦
    if _ : i.val = 0 then
      if j = 0 then deriv (basisA1 xi (t 0) (t (0 : Fin (m + 1)).succ)) (t 0)
      else if j = (0 : Fin (m + 1)).succ then
        deriv (basisB1 xi (t 0) (t (0 : Fin (m + 1)).succ)) (t 0)
      else 0
    else if _ : i.val = m + 1 then
      if j = (Fin.last m).castSucc then
        deriv (basisA1 xi (t (Fin.last m).castSucc) (t (Fin.last (m + 1)))) (t (Fin.last (m + 1)))
      else if j = Fin.last (m + 1) then
        deriv (basisB1 xi (t (Fin.last m).castSucc) (t (Fin.last (m + 1)))) (t (Fin.last (m + 1)))
      else 0
    else if j.val + 1 = i.val then deriv (basisA1 xi (t ⟨i.val - 1, by omega⟩) (t i)) (t i)
    else if j.val = i.val then
      deriv (basisB1 xi (t ⟨i.val - 1, by omega⟩) (t i)) (t i) -
        deriv (basisA1 xi (t i) (t ⟨i.val + 1, by omega⟩)) (t i)
    else if j.val = i.val + 1 then -deriv (basisB1 xi (t i) (t ⟨i.val + 1, by omega⟩)) (t i)
    else 0

/-- Definitional unfolding of `clampedR`. -/
theorem clampedR_def {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) :
    clampedR xi t = Matrix.of fun i j ↦
      if _ : i.val = 0 then
        if j = 0 then deriv (basisA1 xi (t 0) (t (0 : Fin (m + 1)).succ)) (t 0)
        else if j = (0 : Fin (m + 1)).succ then
          deriv (basisB1 xi (t 0) (t (0 : Fin (m + 1)).succ)) (t 0)
        else 0
      else if _ : i.val = m + 1 then
        if j = (Fin.last m).castSucc then
          deriv (basisA1 xi (t (Fin.last m).castSucc) (t (Fin.last (m + 1)))) (t (Fin.last (m + 1)))
        else if j = Fin.last (m + 1) then
          deriv (basisB1 xi (t (Fin.last m).castSucc) (t (Fin.last (m + 1)))) (t (Fin.last (m + 1)))
        else 0
      else if j.val + 1 = i.val then deriv (basisA1 xi (t ⟨i.val - 1, by omega⟩) (t i)) (t i)
      else if j.val = i.val then
        deriv (basisB1 xi (t ⟨i.val - 1, by omega⟩) (t i)) (t i) -
          deriv (basisA1 xi (t i) (t ⟨i.val + 1, by omega⟩)) (t i)
      else if j.val = i.val + 1 then -deriv (basisB1 xi (t i) (t ⟨i.val + 1, by omega⟩)) (t i)
      else 0 := by rfl

/-- Entrywise evaluation of `clampedR`. -/
theorem clampedR_apply {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (i j : Fin (m + 2)) :
    clampedR xi t i j =
      if _ : i.val = 0 then
        if j = 0 then deriv (basisA1 xi (t 0) (t (0 : Fin (m + 1)).succ)) (t 0)
        else if j = (0 : Fin (m + 1)).succ then
          deriv (basisB1 xi (t 0) (t (0 : Fin (m + 1)).succ)) (t 0)
        else 0
      else if _ : i.val = m + 1 then
        if j = (Fin.last m).castSucc then
          deriv (basisA1 xi (t (Fin.last m).castSucc) (t (Fin.last (m + 1)))) (t (Fin.last (m + 1)))
        else if j = Fin.last (m + 1) then
          deriv (basisB1 xi (t (Fin.last m).castSucc) (t (Fin.last (m + 1)))) (t (Fin.last (m + 1)))
        else 0
      else if j.val + 1 = i.val then deriv (basisA1 xi (t ⟨i.val - 1, by omega⟩) (t i)) (t i)
      else if j.val = i.val then
        deriv (basisB1 xi (t ⟨i.val - 1, by omega⟩) (t i)) (t i) -
          deriv (basisA1 xi (t i) (t ⟨i.val + 1, by omega⟩)) (t i)
      else if j.val = i.val + 1 then -deriv (basisB1 xi (t i) (t ⟨i.val + 1, by omega⟩)) (t i)
      else 0 := by rfl

/-- Row-major tridiagonal `(m + 2) × (m + 2)` nodal-data coupling matrix `Q̃` for the clamped
`L_ξ²`-spline linear system `R̃ γ̃ = Q̃ y + d`, built from endpoint derivatives of `basisA2` and
`basisB2`. -/
noncomputable def clampedQ {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j ↦
    if _ : i.val = 0 then
      if j = 0 then -deriv (basisA2 xi (t 0) (t (0 : Fin (m + 1)).succ)) (t 0)
      else if j = (0 : Fin (m + 1)).succ then
        -deriv (basisB2 xi (t 0) (t (0 : Fin (m + 1)).succ)) (t 0)
      else 0
    else if _ : i.val = m + 1 then
      if j = (Fin.last m).castSucc then
        -deriv (basisA2 xi (t (Fin.last m).castSucc) (t (Fin.last (m + 1)))) (t (Fin.last (m + 1)))
      else if j = Fin.last (m + 1) then
        -deriv (basisB2 xi (t (Fin.last m).castSucc) (t (Fin.last (m + 1)))) (t (Fin.last (m + 1)))
      else 0
    else if j.val + 1 = i.val then -deriv (basisA2 xi (t ⟨i.val - 1, by omega⟩) (t i)) (t i)
    else if j.val = i.val then
      deriv (basisA2 xi (t i) (t ⟨i.val + 1, by omega⟩)) (t i) -
        deriv (basisB2 xi (t ⟨i.val - 1, by omega⟩) (t i)) (t i)
    else if j.val = i.val + 1 then deriv (basisB2 xi (t i) (t ⟨i.val + 1, by omega⟩)) (t i)
    else 0

/-- Definitional unfolding of `clampedQ`. -/
theorem clampedQ_def {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) :
    clampedQ xi t = Matrix.of fun i j ↦
      if _ : i.val = 0 then
        if j = 0 then -deriv (basisA2 xi (t 0) (t (0 : Fin (m + 1)).succ)) (t 0)
        else if j = (0 : Fin (m + 1)).succ then
          -deriv (basisB2 xi (t 0) (t (0 : Fin (m + 1)).succ)) (t 0)
        else 0
      else if _ : i.val = m + 1 then
        if j = (Fin.last m).castSucc then
          -deriv (basisA2 xi (t (Fin.last m).castSucc) (t (Fin.last (m + 1))))
            (t (Fin.last (m + 1)))
        else if j = Fin.last (m + 1) then
          -deriv (basisB2 xi (t (Fin.last m).castSucc) (t (Fin.last (m + 1))))
            (t (Fin.last (m + 1)))
        else 0
      else if j.val + 1 = i.val then -deriv (basisA2 xi (t ⟨i.val - 1, by omega⟩) (t i)) (t i)
      else if j.val = i.val then
        deriv (basisA2 xi (t i) (t ⟨i.val + 1, by omega⟩)) (t i) -
          deriv (basisB2 xi (t ⟨i.val - 1, by omega⟩) (t i)) (t i)
      else if j.val = i.val + 1 then deriv (basisB2 xi (t i) (t ⟨i.val + 1, by omega⟩)) (t i)
      else 0 := by rfl

/-- Entrywise evaluation of `clampedQ`. -/
theorem clampedQ_apply {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (i j : Fin (m + 2)) :
    clampedQ xi t i j =
      if _ : i.val = 0 then
        if j = 0 then -deriv (basisA2 xi (t 0) (t (0 : Fin (m + 1)).succ)) (t 0)
        else if j = (0 : Fin (m + 1)).succ then
          -deriv (basisB2 xi (t 0) (t (0 : Fin (m + 1)).succ)) (t 0)
        else 0
      else if _ : i.val = m + 1 then
        if j = (Fin.last m).castSucc then
          -deriv (basisA2 xi (t (Fin.last m).castSucc) (t (Fin.last (m + 1))))
            (t (Fin.last (m + 1)))
        else if j = Fin.last (m + 1) then
          -deriv (basisB2 xi (t (Fin.last m).castSucc) (t (Fin.last (m + 1))))
            (t (Fin.last (m + 1)))
        else 0
      else if j.val + 1 = i.val then -deriv (basisA2 xi (t ⟨i.val - 1, by omega⟩) (t i)) (t i)
      else if j.val = i.val then
        deriv (basisA2 xi (t i) (t ⟨i.val + 1, by omega⟩)) (t i) -
          deriv (basisB2 xi (t ⟨i.val - 1, by omega⟩) (t i)) (t i)
      else if j.val = i.val + 1 then deriv (basisB2 xi (t i) (t ⟨i.val + 1, by omega⟩)) (t i)
      else 0 := by rfl

/-- Clamped boundary-derivative vector `d = (d1, 0, ..., 0, d2)`. -/
def clampedRHS {m : ℕ} (d1 d2 : ℝ) : Fin (m + 2) → ℝ :=
  fun i ↦ if i.val = 0 then d1 else if i.val = m + 1 then d2 else 0

/-- Definitional unfolding of `clampedRHS`. -/
theorem clampedRHS_def {m : ℕ} (d1 d2 : ℝ) :
    (clampedRHS d1 d2 : Fin (m + 2) → ℝ) =
      fun i ↦ if i.val = 0 then d1 else if i.val = m + 1 then d2 else 0 := by rfl

/-- Entrywise evaluation of `clampedRHS`. -/
theorem clampedRHS_apply {m : ℕ} (d1 d2 : ℝ) (i : Fin (m + 2)) :
    clampedRHS d1 d2 i = if i.val = 0 then d1 else if i.val = m + 1 then d2 else 0 := by rfl

@[simp] theorem clampedRHS_zero {m : ℕ} (d1 d2 : ℝ) : clampedRHS (m := m) d1 d2 0 = d1 := by
  rw [clampedRHS_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Fin.val_zero _) h]

@[simp] theorem clampedRHS_last {m : ℕ} (d1 d2 : ℝ) :
    clampedRHS (m := m) d1 d2 (Fin.last (m + 1)) = d2 := by
  rw [clampedRHS_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by simp),
    ite_eq_left_iff.mpr fun h ↦ absurd (Fin.val_last (m + 1)) h]

@[simp] theorem clampedRHS_interior {m : ℕ} (d1 d2 : ℝ) (r : Fin m) :
    clampedRHS d1 d2 r.castSucc.succ = 0 := by
  have h1 : (r.castSucc.succ : ℕ) ≠ 0 := by simp
  have h2 : (r.castSucc.succ : ℕ) ≠ m + 1 := by simp only [Fin.val_succ, Fin.val_castSucc]; omega
  rw [clampedRHS_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2]

/-- First row (`i = 0`) expansion of `clampedR`. -/
theorem clampedR_row_zero {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (j : Fin (m + 2)) :
    clampedR xi t 0 j =
      if j = 0 then deriv (basisA1 xi (t 0) (t (0 : Fin (m + 1)).succ)) (t 0)
      else if j = (0 : Fin (m + 1)).succ then
        deriv (basisB1 xi (t 0) (t (0 : Fin (m + 1)).succ)) (t 0) else 0 := by
  simp only [clampedR_apply, Fin.val_zero, ↓reduceDIte]

/-- Last row (`i = Fin.last (m + 1)`) expansion of `clampedR`. -/
theorem clampedR_row_last {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (j : Fin (m + 2)) :
    clampedR xi t (Fin.last (m + 1)) j =
      if j = (Fin.last m).castSucc then
        deriv (basisA1 xi (t (Fin.last m).castSucc) (t (Fin.last (m + 1)))) (t (Fin.last (m + 1)))
      else if j = Fin.last (m + 1) then
        deriv (basisB1 xi (t (Fin.last m).castSucc) (t (Fin.last (m + 1)))) (t (Fin.last (m + 1)))
      else 0 := by
  simp only [clampedR_apply, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte]

/-- Interior row (`i = r.castSucc.succ`) expansion of `clampedR`. -/
theorem clampedR_row_interior {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (r : Fin m)
    (j : Fin (m + 2)) :
    clampedR xi t r.castSucc.succ j =
      if j = r.castSucc.castSucc then
        deriv (basisA1 xi (t r.castSucc.castSucc) (t r.castSucc.succ)) (t r.succ.castSucc)
      else if j = r.castSucc.succ then
        deriv (basisB1 xi (t r.castSucc.castSucc) (t r.castSucc.succ)) (t r.succ.castSucc) -
          deriv (basisA1 xi (t r.succ.castSucc) (t r.succ.succ)) (t r.succ.castSucc)
      else if j = r.succ.succ then
        -deriv (basisB1 xi (t r.succ.castSucc) (t r.succ.succ)) (t r.succ.castSucc) else 0 := by
  rw [clampedR_apply]
  split_ifs <;> try (exfalso; simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at *; omega)
  · rw [show (⟨(r.castSucc.succ : ℕ) - 1, by omega⟩ : Fin (m + 2)) = r.castSucc.castSucc from
      Fin.ext (by simp), Fin.succ_castSucc]
  · rw [show (⟨(r.castSucc.succ : ℕ) - 1, by omega⟩ : Fin (m + 2)) = r.castSucc.castSucc from
      Fin.ext (by simp), show (⟨(r.castSucc.succ : ℕ) + 1, by omega⟩ : Fin (m + 2)) =
      r.succ.succ from Fin.ext (by simp), Fin.succ_castSucc]
  · rw [show (⟨(r.castSucc.succ : ℕ) + 1, by omega⟩ : Fin (m + 2)) = r.succ.succ from
      Fin.ext (by simp), Fin.succ_castSucc]
  · rfl

/-- First row (`i = 0`) expansion of `clampedQ`. -/
theorem clampedQ_row_zero {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (j : Fin (m + 2)) :
    clampedQ xi t 0 j =
      if j = 0 then -deriv (basisA2 xi (t 0) (t (0 : Fin (m + 1)).succ)) (t 0)
      else if j = (0 : Fin (m + 1)).succ then
        -deriv (basisB2 xi (t 0) (t (0 : Fin (m + 1)).succ)) (t 0) else 0 := by
  simp only [clampedQ_apply, Fin.val_zero, ↓reduceDIte]

/-- Last row (`i = Fin.last (m + 1)`) expansion of `clampedQ`. -/
theorem clampedQ_row_last {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (j : Fin (m + 2)) :
    clampedQ xi t (Fin.last (m + 1)) j =
      if j = (Fin.last m).castSucc then
        -deriv (basisA2 xi (t (Fin.last m).castSucc) (t (Fin.last (m + 1))))
          (t (Fin.last (m + 1)))
      else if j = Fin.last (m + 1) then
        -deriv (basisB2 xi (t (Fin.last m).castSucc) (t (Fin.last (m + 1))))
          (t (Fin.last (m + 1)))
      else 0 := by
  simp only [clampedQ_apply, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte]

/-- Interior row (`i = r.castSucc.succ`) expansion of `clampedQ`. -/
theorem clampedQ_row_interior {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (r : Fin m)
    (j : Fin (m + 2)) :
    clampedQ xi t r.castSucc.succ j =
      if j = r.castSucc.castSucc then
        -deriv (basisA2 xi (t r.castSucc.castSucc) (t r.castSucc.succ)) (t r.succ.castSucc)
      else if j = r.castSucc.succ then
        deriv (basisA2 xi (t r.succ.castSucc) (t r.succ.succ)) (t r.succ.castSucc) -
          deriv (basisB2 xi (t r.castSucc.castSucc) (t r.castSucc.succ)) (t r.succ.castSucc)
      else if j = r.succ.succ then
        deriv (basisB2 xi (t r.succ.castSucc) (t r.succ.succ)) (t r.succ.castSucc) else 0 := by
  rw [clampedQ_apply]
  split_ifs <;> try (exfalso; simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at *; omega)
  · rw [show (⟨(r.castSucc.succ : ℕ) - 1, by omega⟩ : Fin (m + 2)) = r.castSucc.castSucc from
      Fin.ext (by simp), Fin.succ_castSucc]
  · rw [show (⟨(r.castSucc.succ : ℕ) - 1, by omega⟩ : Fin (m + 2)) = r.castSucc.castSucc from
      Fin.ext (by simp), show (⟨(r.castSucc.succ : ℕ) + 1, by omega⟩ : Fin (m + 2)) =
      r.succ.succ from Fin.ext (by simp), Fin.succ_castSucc]
  · rw [show (⟨(r.castSucc.succ : ℕ) + 1, by omega⟩ : Fin (m + 2)) = r.succ.succ from
      Fin.ext (by simp), Fin.succ_castSucc]
  · rfl

/-- Closed form for entry `(0, 0)` of `clampedR`. -/
theorem clampedR_zero_zero {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0) (t : Fin (m + 2) → ℝ) :
    clampedR xi t 0 0 = -rhoFun xi (t (0 : Fin (m + 1)).succ - t 0) := by
  rw [clampedR_row_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, deriv_basisA1_left hxi]

/-- Closed form for entry `(0, 1)` of `clampedR`. -/
theorem clampedR_zero_one {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0) (t : Fin (m + 2) → ℝ) :
    clampedR xi t 0 (0 : Fin (m + 1)).succ = -sigmaFun xi (t (0 : Fin (m + 1)).succ - t 0) := by
  rw [clampedR_row_zero, ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero 0),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, deriv_basisB1_left hxi]

/-- Closed form for interior subdiagonal entry `(r + 1, r)` of `clampedR`. -/
theorem clampedR_interior_sub {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0) (t : Fin (m + 2) → ℝ)
    (r : Fin m) :
    clampedR xi t r.castSucc.succ r.castSucc.castSucc =
      sigmaFun xi (t r.castSucc.succ - t r.castSucc.castSucc) := by
  rw [clampedR_row_interior, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    Fin.succ_castSucc, deriv_basisA1_right hxi]

/-- Closed form for interior diagonal entry `(r + 1, r + 1)` of `clampedR`. -/
theorem clampedR_interior_diag {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0) (t : Fin (m + 2) → ℝ)
    (r : Fin m) :
    clampedR xi t r.castSucc.succ r.castSucc.succ =
      rhoFun xi (t r.castSucc.succ - t r.castSucc.castSucc) +
        rhoFun xi (t r.succ.succ - t r.succ.castSucc) := by
  rw [clampedR_row_interior, ite_eq_right_iff.mpr fun h ↦ by
      simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at h; omega,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Fin.succ_castSucc, deriv_basisB1_right hxi,
    deriv_basisA1_left hxi]
  ring

/-- Closed form for interior superdiagonal entry `(r + 1, r + 2)` of `clampedR`. -/
theorem clampedR_interior_sup {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0) (t : Fin (m + 2) → ℝ)
    (r : Fin m) :
    clampedR xi t r.castSucc.succ r.succ.succ =
      sigmaFun xi (t r.succ.succ - t r.succ.castSucc) := by
  rw [clampedR_row_interior, ite_eq_right_iff.mpr fun h ↦ by
      simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at h; omega,
    ite_eq_right_iff.mpr fun h ↦ by
      simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at h; omega,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, deriv_basisB1_left hxi]
  ring

/-- Closed form for last-row subdiagonal entry `(m + 1, m)` of `clampedR`. -/
theorem clampedR_last_sub {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0) (t : Fin (m + 2) → ℝ) :
    clampedR xi t (Fin.last (m + 1)) (Fin.last m).castSucc =
      sigmaFun xi (t (Fin.last (m + 1)) - t (Fin.last m).castSucc) := by
  rw [clampedR_row_last, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, deriv_basisA1_right hxi]

/-- Closed form for last-row diagonal entry `(m + 1, m + 1)` of `clampedR`. -/
theorem clampedR_last_last {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0) (t : Fin (m + 2) → ℝ) :
    clampedR xi t (Fin.last (m + 1)) (Fin.last (m + 1)) =
      rhoFun xi (t (Fin.last (m + 1)) - t (Fin.last m).castSucc) := by
  rw [clampedR_row_last, ite_eq_right_iff.mpr fun h ↦ by
      simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc] at h; omega,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, deriv_basisB1_right hxi]

/-- Closed form for entry `(0, 0)` of `clampedQ`. -/
theorem clampedQ_zero_zero {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) :
    clampedQ xi t 0 0 =
      xi * Real.cosh (xi * (t (0 : Fin (m + 1)).succ - t 0)) /
        Real.sinh (xi * (t (0 : Fin (m + 1)).succ - t 0)) := by
  rw [clampedQ_row_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, deriv_basisA2_left]; ring

/-- Closed form for entry `(0, 1)` of `clampedQ`. -/
theorem clampedQ_zero_one {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) :
    clampedQ xi t 0 (0 : Fin (m + 1)).succ =
      -xi / Real.sinh (xi * (t (0 : Fin (m + 1)).succ - t 0)) := by
  rw [clampedQ_row_zero, ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero 0),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, deriv_basisB2_left]; ring

/-- Closed form for interior subdiagonal entry `(r + 1, r)` of `clampedQ`. -/
theorem clampedQ_interior_sub {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (r : Fin m) :
    clampedQ xi t r.castSucc.succ r.castSucc.castSucc =
      xi / Real.sinh (xi * (t r.castSucc.succ - t r.castSucc.castSucc)) := by
  rw [clampedQ_row_interior, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    Fin.succ_castSucc, deriv_basisA2_right]; ring

/-- Closed form for interior diagonal entry `(r + 1, r + 1)` of `clampedQ`. -/
theorem clampedQ_interior_diag {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (r : Fin m) :
    clampedQ xi t r.castSucc.succ r.castSucc.succ =
      -xi * (Real.cosh (xi * (t r.succ.succ - t r.succ.castSucc)) /
          Real.sinh (xi * (t r.succ.succ - t r.succ.castSucc)) +
        Real.cosh (xi * (t r.castSucc.succ - t r.castSucc.castSucc)) /
          Real.sinh (xi * (t r.castSucc.succ - t r.castSucc.castSucc))) := by
  rw [clampedQ_row_interior, ite_eq_right_iff.mpr fun h ↦ by
      simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at h; omega,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Fin.succ_castSucc, deriv_basisA2_left,
    deriv_basisB2_right]; ring

/-- Closed form for interior superdiagonal entry `(r + 1, r + 2)` of `clampedQ`. -/
theorem clampedQ_interior_sup {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (r : Fin m) :
    clampedQ xi t r.castSucc.succ r.succ.succ =
      xi / Real.sinh (xi * (t r.succ.succ - t r.succ.castSucc)) := by
  rw [clampedQ_row_interior, ite_eq_right_iff.mpr fun h ↦ by
      simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at h; omega,
    ite_eq_right_iff.mpr fun h ↦ by
      simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at h; omega,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, deriv_basisB2_left]

/-- Closed form for last-row subdiagonal entry `(m + 1, m)` of `clampedQ`. -/
theorem clampedQ_last_sub {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) :
    clampedQ xi t (Fin.last (m + 1)) (Fin.last m).castSucc =
      xi / Real.sinh (xi * (t (Fin.last (m + 1)) - t (Fin.last m).castSucc)) := by
  rw [clampedQ_row_last, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, deriv_basisA2_right]; ring

/-- Closed form for last-row diagonal entry `(m + 1, m + 1)` of `clampedQ`. -/
theorem clampedQ_last_last {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) :
    clampedQ xi t (Fin.last (m + 1)) (Fin.last (m + 1)) =
      -xi * Real.cosh (xi * (t (Fin.last (m + 1)) - t (Fin.last m).castSucc)) /
        Real.sinh (xi * (t (Fin.last (m + 1)) - t (Fin.last m).castSucc)) := by
  rw [clampedQ_row_last, ite_eq_right_iff.mpr fun h ↦ by
      simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc] at h; omega,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, deriv_basisB2_right]; ring

/-- `clampedR xi t` is tridiagonal for every `m : ℕ`, `xi : ℝ`, and `t`. -/
theorem clampedR_isTridiagonal {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) :
    (clampedR xi t).IsTridiagonal := by
  intro i j hij
  rw [clampedR_apply]
  split_ifs <;>
    (try simp only [Fin.ext_iff, Fin.val_zero, Fin.val_succ,
      Fin.val_last, Fin.val_castSucc] at *) <;>
    omega

/-- `clampedQ xi t` is tridiagonal for every `m : ℕ`, `xi : ℝ`, and `t`. -/
theorem clampedQ_isTridiagonal {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) :
    (clampedQ xi t).IsTridiagonal := by
  intro i j hij
  rw [clampedQ_apply]
  split_ifs <;>
    (try simp only [Fin.ext_iff, Fin.val_zero, Fin.val_succ,
      Fin.val_last, Fin.val_castSucc] at *) <;>
    omega

end Matrices

/-! ### 2. Strict Row Diagonal Dominance and Invertibility of `clampedR` -/

section DiagDominance

/-- For every `0 < ξ` and strictly increasing knot sequence `t : Fin (m + 2) → ℝ`, the clamped
spline system matrix `clampedR xi t` is strictly row diagonally dominant. -/
theorem clampedR_isStrictlyRowDiagDominant {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) :
    (clampedR xi t).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  intro i
  by_cases hi0 : i.val = 0
  · obtain rfl : i = 0 := Fin.ext hi0
    have hsum : (clampedR xi t).offDiagRowSum 0 = ‖clampedR xi t 0 (0 : Fin (m + 1)).succ‖ := by
      rw [Matrix.offDiagRowSum_def]
      refine Finset.sum_eq_single_of_mem (0 : Fin (m + 1)).succ
        (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero 0, Finset.mem_univ _⟩) fun j hj hjne ↦ ?_
      have h0j : (0 : ℕ) + 1 < j.val := by
        have h1 : j.val ≠ 0 := fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hv)
        have h2 : j.val ≠ 1 := fun hv ↦ hjne (Fin.ext hv)
        omega
      rw [(clampedR_isTridiagonal xi t) 0 j (Or.inl h0j), norm_zero]
    have hlt : 0 < t (0 : Fin (m + 1)).succ - t 0 :=
      sub_pos.mpr (ht (0 : Fin (m + 1)).castSucc_lt_succ)
    rw [hsum, clampedR_zero_zero hxi.ne', clampedR_zero_one hxi.ne', Real.norm_of_nonpos
      (neg_nonpos.mpr (sigmaFun_pos hxi hlt).le), Real.norm_of_nonpos
      (neg_nonpos.mpr (rhoFun_pos hxi hlt).le)]
    linarith [sigmaFun_lt_half_rhoFun hxi hlt, rhoFun_pos hxi hlt]
  · by_cases him : i.val = m + 1
    · obtain rfl : i = Fin.last (m + 1) := Fin.ext him
      have hsum : (clampedR xi t).offDiagRowSum (Fin.last (m + 1)) =
          ‖clampedR xi t (Fin.last (m + 1)) (Fin.last m).castSucc‖ := by
        rw [Matrix.offDiagRowSum_def]
        refine Finset.sum_eq_single_of_mem (Fin.last m).castSucc
          (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩) fun j hj hjne ↦ ?_
        have hj_lt : (j : ℕ) + 1 < (Fin.last (m + 1) : ℕ) := by
          have h1 : j.val ≠ m + 1 :=
            fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext (by simpa using hv))
          have h2 : j.val ≠ m := fun hv ↦ hjne (Fin.ext hv)
          have := j.isLt; omega
        rw [(clampedR_isTridiagonal xi t) (Fin.last (m + 1)) j (Or.inr hj_lt), norm_zero]
      have hlt : 0 < t (Fin.last (m + 1)) - t (Fin.last m).castSucc :=
        sub_pos.mpr (ht (by rw [← Fin.succ_last]; exact (Fin.last m).castSucc_lt_succ))
      rw [hsum, clampedR_last_sub hxi.ne', clampedR_last_last hxi.ne',
        Real.norm_of_nonneg (sigmaFun_pos hxi hlt).le,
        Real.norm_of_nonneg (rhoFun_pos hxi hlt).le]
      linarith [sigmaFun_lt_half_rhoFun hxi hlt, rhoFun_pos hxi hlt]
    · obtain ⟨r, rfl⟩ : ∃ r : Fin m, i = r.castSucc.succ :=
        ⟨⟨i.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      have hsub : ({r.castSucc.castSucc, r.succ.succ} : Finset (Fin (m + 2))) ⊆
          Finset.univ.erase r.castSucc.succ := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
        · rw [Finset.mem_singleton.mp hx1]
          exact Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      have hsum : (clampedR xi t).offDiagRowSum r.castSucc.succ =
          ‖clampedR xi t r.castSucc.succ r.castSucc.castSucc‖ +
            ‖clampedR xi t r.castSucc.succ r.succ.succ‖ := by
        rw [Matrix.offDiagRowSum_def, ← Finset.sum_subset hsub, Finset.sum_pair
          (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)]
        intro j hj hjnot
        have hband : (r.castSucc.succ : ℕ) + 1 < j.val ∨ (j : ℕ) + 1 < r.castSucc.succ := by
          have hv1 : j.val ≠ r.val + 1 :=
            fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext (by simpa using hv))
          have hv2 : j.val ≠ r.val := fun hv ↦ hjnot (Finset.mem_insert.mpr (Or.inl
            (Fin.ext (by simpa using hv))))
          have hv3 : j.val ≠ r.val + 2 := fun hv ↦ hjnot (Finset.mem_insert_of_mem
            (Finset.mem_singleton.mpr (Fin.ext (by simpa using hv))))
          simp only [Fin.val_succ, Fin.val_castSucc]; omega
        rw [(clampedR_isTridiagonal xi t) r.castSucc.succ j hband, norm_zero]
      have hhL : 0 < t r.castSucc.succ - t r.castSucc.castSucc :=
        sub_pos.mpr (ht r.castSucc.castSucc_lt_succ)
      have hhR : 0 < t r.succ.succ - t r.succ.castSucc :=
        sub_pos.mpr (ht r.succ.castSucc_lt_succ)
      rw [hsum, clampedR_interior_sub hxi.ne', clampedR_interior_diag hxi.ne',
        clampedR_interior_sup hxi.ne', Real.norm_of_nonneg (sigmaFun_pos hxi hhL).le,
        Real.norm_of_nonneg (sigmaFun_pos hxi hhR).le,
        Real.norm_of_nonneg (add_pos (rhoFun_pos hxi hhL) (rhoFun_pos hxi hhR)).le]
      linarith [sigmaFun_lt_half_rhoFun hxi hhL, sigmaFun_lt_half_rhoFun hxi hhR,
        rhoFun_pos hxi hhL, rhoFun_pos hxi hhR]

/-- For `0 < ξ` and `StrictMono t`, `clampedR xi t` is invertible (`IsUnit`). -/
theorem isUnit_clampedR {m : ℕ} {xi : ℝ} (hxi : 0 < xi) {t : Fin (m + 2) → ℝ}
    (ht : StrictMono t) : IsUnit (clampedR xi t) :=
  (clampedR_isStrictlyRowDiagDominant hxi ht).isUnit

/-- For `0 < ξ` and `StrictMono t`, `det (clampedR xi t) ≠ 0`. -/
theorem det_clampedR_ne_zero {m : ℕ} {xi : ℝ} (hxi : 0 < xi) {t : Fin (m + 2) → ℝ}
    (ht : StrictMono t) : (clampedR xi t).det ≠ 0 :=
  (clampedR_isStrictlyRowDiagDominant hxi ht).det_ne_zero

/-- For `0 < ξ` and `StrictMono t`, `(clampedR xi t).mulVec` is bijective. -/
theorem mulVec_clampedR_bijective {m : ℕ} {xi : ℝ} (hxi : 0 < xi) {t : Fin (m + 2) → ℝ}
    (ht : StrictMono t) : Function.Bijective (clampedR xi t).mulVec :=
  (clampedR_isStrictlyRowDiagDominant hxi ht).mulVec_bijective

end DiagDominance

end Papers.arxiv_2605_20283
