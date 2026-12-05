module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Liu and Jianliang Qian, "High-order
   WENO-based semi-implicit Newton-type fast sweeping methods for static Hamilton-Jacobi equations",
   arXiv:2608.01304 (v1), https://arxiv.org/abs/2608.01304. Dedicated to the public domain
   (2026) under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.Weights
public import PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.Weno5
public import PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.Weno7
public import PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.Weno9
public import Papers.arxiv_2608_01304.SweepingAlgorithms

/-!
# High-Order WENO Reconstructions and Semi-Implicit Newton-Type Fast Sweeping

Formalization of Section 3.3 (`\label{w1}`–`\label{w8}` and WENO9 smoothness indicators) together
with the semi-implicit high-order WENO–Newton fast sweeping framework (Section 1 line 147, Section
3 lines 225–233, and Section 5 line 1635) of Yuan Liu and Jianliang Qian, *High-order WENO-based
semi-implicit Newton-type fast sweeping methods for static Hamilton-Jacobi equations*
(`arXiv:2608.01304v1`):

1. **Grid WENO5, WENO7, and WENO9 Stencils and Operators**: 2D grid divided-difference stencil
   extractors (`wenoGridStencilXMinus`/`Plus`, `wenoGridStencilYMinus`/`Plus`), left/right WENO5,
   WENO7, and WENO9 spatial derivative operators (`gridWeno{5,7,9}{X,Y}{Minus,Plus}`), exact
   bridges to `NumericalAnalysis.hjWeno{5,7,9}{Left,Right,PartialLeft,PartialRight}` on sampled
   smooth grids, constant reproduction, shift equivariance, and `transposeGrid` symmetries.
2. **High-Order Lax–Friedrichs Residuals and Semi-Implicit Sweeps**: 2D high-order Lax–Friedrichs
   residuals `\label{h5}` (`wenoGridResidual2D`, `weno5GridResidual2D`, `weno7GridResidual2D`,
   `weno9GridResidual2D`), equivalence to `lfCellStencilResidual` via reconstructed neighbor values
   `\label{h7}`, semi-implicit column-wise/row-wise Newton updates (`wenoColResidualVec`,
   `wenoUpdateSingleColumn`, `wenoUpdateSingleRow`, `wenoColForwardSweep`, `wenoColBackwardSweep`,
   `wenoAlg1ColSweepIter`, `wenoAlg2RowSweepIter`, `wenoAlg3ColRowSweepIter`) using the first-order
   tridiagonal Newton Jacobians `colNewtonJacobian`/`rowNewtonJacobian`, transpose duality, steady-
   state fixed-point characterization, Varah stability, and $O(M N)$ Thomas flop complexity.
3. **Non-Tridiagonal Exact Linear WENO5 Jacobian Witness**: exact Fréchet derivative of the
   fifth-order optimal linear WENO5 Lax–Friedrichs column residual on a `Fin 9` interior column,
   proving `¬ J.IsTridiagonal` (nonzero entries at `|r - c| = 2, 3`), substantiating why the
   semi-implicit solver retains the first-order tridiagonal Newton Jacobian.
4. **Intended-Domain `generalizedEikonal2D` Witnesses**: exact zero WENO5/7/9 residuals on
   smooth affine moving-fluid traveltime grids and steady-state invariance of the semi-implicit
   Newton–WENO sweeping algorithms.

## Main declarations (all in `namespace Papers.arxiv_2608_01304`)

* Grid stencils: `wenoGridStencilXMinus`, `wenoGridStencilXPlus`, `wenoGridStencilYMinus`,
  `wenoGridStencilYPlus`, `wenoGridStencilYMinus_eq_transpose`, `wenoGridStencilYPlus_eq_transpose`.
* Grid WENO5/7/9 operators & bridges: `gridWeno5XMinus`, `gridWeno5XPlus`, `gridWeno5YMinus`,
  `gridWeno5YPlus`, `gridWeno7XMinus`, `gridWeno7XPlus`, `gridWeno7YMinus`, `gridWeno7YPlus`,
  `gridWeno9XMinus`, `gridWeno9XPlus`, `gridWeno9YMinus`, `gridWeno9YPlus`,
  `gridWeno5XMinus_eq_partialLeft`, `gridWeno5XPlus_eq_partialRight`,
  `gridWeno7XMinus_eq_partialLeft`, `gridWeno7XPlus_eq_partialRight`,
  `gridWeno9XMinus_eq_partialLeft`, `gridWeno9XPlus_eq_partialRight`,
  `gridWeno5XMinus_const`, `gridWeno5XMinus_add_affine_x`, `gridWeno7XMinus_const`,
  `gridWeno9XMinus_const`.
* Residuals & directional bundles: `wenoGridResidual2D`, `weno5GridResidual2D`,
  `weno7GridResidual2D`, `weno9GridResidual2D`, `wenoGridResidual2D_transposeGrid`,
  `wenoGridResidual2D_eq_lfCellStencilResidual`, `weno5GridResidual2D_affine`,
  `weno7GridResidual2D_affine`, `weno9GridResidual2D_affine`, `WenoDerivDir`,
  `WenoDerivDir.transpose`, `weno5DerivDir`, `weno7DerivDir`, `weno9DerivDir`.
* Semi-implicit sweeps: `wenoColResidualVec`, `wenoRowResidualVec`, `wenoUpdateSingleColumn`,
  `wenoUpdateSingleRow`, `norm_extractColumn_wenoUpdateSingleColumn_sub_le`,
  `wenoColForwardSweep`, `wenoColBackwardSweep`, `wenoAlg1ColSweepIter`, `wenoRowForwardSweep`,
  `wenoRowBackwardSweep`, `wenoAlg2RowSweepIter`, `wenoAlg3ColRowSweepIter`,
  `wenoAlg2RowSweepIter_eq_transpose`, `IsWenoDiscreteSteadyState`,
  `IsWenoDiscreteSteadyState.wenoAlg1ColSweepIter_eq`,
  `IsWenoDiscreteSteadyState.wenoAlg2RowSweepIter_eq`,
  `IsWenoDiscreteSteadyState.wenoAlg3ColRowSweepIter_eq`, `wenoColForwardSweep_eq_self_iff`,
  `wenoAlg1FlopCount_le`, `wenoAlg3FlopCount_le`.
* Exact linear WENO5 Jacobian & witness: `extZero5`, `linearWeno5ColXMinus`, `linearWeno5ColXPlus`,
  `linearWeno5ColResidualVec`, `linearWeno5ColLM`, `linearWeno5ColJacobian`,
  `hasFDerivAt_linearWeno5ColResidualVec`, `not_isTridiagonal_linearWeno5ColJacobian`,
  `linearWeno5ColJacobian_two_not_tridiagonal`, `highOrderWenoSchemes_generalizedEikonal_witness`.

## Source correspondence (`report_staticHJ_arxiv.tex`)

* Section 3.3.1 (`\label{w1}`–`\label{w4}`, lines 434–456): `gridWeno5XMinus`, `gridWeno5XPlus`,
  `gridWeno5YMinus`, `gridWeno5YPlus`, `gridWeno5XMinus_eq_partialLeft`.
* Section 3.3.2 (`\label{w5}`–`\label{w6}`, lines 458–488): `gridWeno7XMinus`, `gridWeno7XPlus`,
  `gridWeno7YMinus`, `gridWeno7YPlus`, `gridWeno7XMinus_eq_partialLeft`.
* Section 3.3.3 (`\label{w7}`–`\label{w8}` and `\beta_0`–`\beta_4`, lines 489–545):
  `gridWeno9XMinus`, `gridWeno9XPlus`, `gridWeno9YMinus`, `gridWeno9YPlus`,
  `gridWeno9XMinus_eq_partialLeft`.
* Section 2 (`\label{h5}`, `\label{h7}`, lines 193–212) and Section 1/3/5 semi-implicit coupling
  (lines 147, 225–233, 1635): `wenoGridResidual2D`, `wenoAlg1ColSweepIter`, `wenoAlg2RowSweepIter`,
  `wenoAlg3ColRowSweepIter`, `IsWenoDiscreteSteadyState`,
  `not_isTridiagonal_linearWeno5ColJacobian`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2608_01304

/-! ### 1. 2D Grid Stencil Extractors and WENO5 / WENO7 / WENO9 Operators -/

section GridWenoStencils

variable {M N : ℕ} (T : Fin M → Fin N → ℝ)

/-- Centered-at-interior clamped 1D divided-difference extractor along the `x`-axis of width
`2 * r - 1`: given radius `r` (`3` for WENO5, `4` for WENO7, `5` for WENO9), mesh spacing `Δx`,
and grid indices `(i, j)`, extracts `(T (i + s + 1 - r, j) - T (i + s - r, j)) / Δx` for left-biased
reconstructions (`s : Fin (2 * r - 1)`), clamping out-of-range coordinates to `[0, M - 1]` so grid
operators remain total across `Fin M`. -/
noncomputable def wenoGridStencilXMinus (r : ℕ) (Δx : ℝ) (i : Fin M) (j : Fin N)
    (s : Fin (2 * r - 1)) : ℝ :=
  if hM : 0 < M then
    let iHi : ℕ := min (M - 1) (i.1 + s.1 + 1 - r)
    let iLo : ℕ := min (M - 1) (i.1 + s.1 - r)
    (T ⟨iHi, Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM zero_lt_one)⟩ j -
      T ⟨iLo, Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM zero_lt_one)⟩ j) / Δx
  else 0

/-- Right-biased (`∂⁺`) `x`-direction divided-difference stencil extractor of width `2 * r - 1`:
extracts `(T (i + s + 2 - r, j) - T (i + s + 1 - r, j)) / Δx` (clamped to `[0, M - 1]`). -/
noncomputable def wenoGridStencilXPlus (r : ℕ) (Δx : ℝ) (i : Fin M) (j : Fin N)
    (s : Fin (2 * r - 1)) : ℝ :=
  if hM : 0 < M then
    let iHi : ℕ := min (M - 1) (i.1 + s.1 + 2 - r)
    let iLo : ℕ := min (M - 1) (i.1 + s.1 + 1 - r)
    (T ⟨iHi, Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM zero_lt_one)⟩ j -
      T ⟨iLo, Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM zero_lt_one)⟩ j) / Δx
  else 0

/-- Left-biased (`∂⁻`) `y`-direction divided-difference stencil extractor of width `2 * r - 1`. -/
noncomputable def wenoGridStencilYMinus (r : ℕ) (Δy : ℝ) (i : Fin M) (j : Fin N) :
    Fin (2 * r - 1) → ℝ :=
  wenoGridStencilXMinus (transposeGrid T) r Δy j i

/-- Right-biased (`∂⁺`) `y`-direction divided-difference stencil extractor of width `2 * r - 1`. -/
noncomputable def wenoGridStencilYPlus (r : ℕ) (Δy : ℝ) (i : Fin M) (j : Fin N) :
    Fin (2 * r - 1) → ℝ :=
  wenoGridStencilXPlus (transposeGrid T) r Δy j i

/-- Transpose characterization of `wenoGridStencilYMinus` via `wenoGridStencilXMinus`. -/
lemma wenoGridStencilYMinus_eq_transpose (r : ℕ) (Δy : ℝ) (i : Fin M) (j : Fin N) :
    wenoGridStencilYMinus T r Δy i j = wenoGridStencilXMinus (transposeGrid T) r Δy j i := rfl

/-- Transpose characterization of `wenoGridStencilYPlus` via `wenoGridStencilXPlus`. -/
lemma wenoGridStencilYPlus_eq_transpose (r : ℕ) (Δy : ℝ) (i : Fin M) (j : Fin N) :
    wenoGridStencilYPlus T r Δy i j = wenoGridStencilXPlus (transposeGrid T) r Δy j i := rfl

@[simp] lemma wenoGridStencilXMinus_const (r : ℕ) (Δx c : ℝ) (i : Fin M) (j : Fin N) :
    wenoGridStencilXMinus (fun _ _ ↦ c) r Δx i j = fun _ ↦ 0 := by
  ext s; rw [wenoGridStencilXMinus]; split_ifs <;> simp

@[simp] lemma wenoGridStencilXPlus_const (r : ℕ) (Δx c : ℝ) (i : Fin M) (j : Fin N) :
    wenoGridStencilXPlus (fun _ _ ↦ c) r Δx i j = fun _ ↦ 0 := by
  ext s; rw [wenoGridStencilXPlus]; split_ifs <;> simp

private lemma wenoGridStencilXMinus_interior {r : ℕ} (hr : 1 ≤ r) (Δx : ℝ)
    (i : Fin M) (hi₀ : r ≤ i.1) (hi₁ : i.1 + r < M) (j : Fin N) (s : Fin (2 * r - 1)) :
    wenoGridStencilXMinus T r Δx i j s =
      (T ⟨i.1 + s.1 + 1 - r, by have := s.isLt; omega⟩ j -
        T ⟨i.1 + s.1 - r, by have := s.isLt; omega⟩ j) / Δx := by
  have hM : 0 < M := by omega
  have hlt := s.isLt
  have hm1 : min (M - 1) (i.1 + s.1 + 1 - r) = i.1 + s.1 + 1 - r := min_eq_right (by omega)
  have hm0 : min (M - 1) (i.1 + s.1 - r) = i.1 + s.1 - r := min_eq_right (by omega)
  simp only [wenoGridStencilXMinus, hM, ↓reduceDIte, hm1, hm0]

private lemma wenoGridStencilXPlus_interior {r : ℕ} (hr : 1 ≤ r) (Δx : ℝ)
    (i : Fin M) (_hi₀ : r - 1 ≤ i.1) (hi₁ : i.1 + r + 1 ≤ M) (j : Fin N)
    (s : Fin (2 * r - 1)) :
    wenoGridStencilXPlus T r Δx i j s =
      (T ⟨i.1 + s.1 + 2 - r, by have := s.isLt; omega⟩ j -
        T ⟨i.1 + s.1 + 1 - r, by have := s.isLt; omega⟩ j) / Δx := by
  have hM : 0 < M := by omega
  have hlt := s.isLt
  have hm2 : min (M - 1) (i.1 + s.1 + 2 - r) = i.1 + s.1 + 2 - r := min_eq_right (by omega)
  have hm1 : min (M - 1) (i.1 + s.1 + 1 - r) = i.1 + s.1 + 1 - r := min_eq_right (by omega)
  simp only [wenoGridStencilXPlus, hM, ↓reduceDIte, hm2, hm1]

/-- Evaluation of `wenoGridStencilXMinus` on a grid sampled from `u : ℝ → ℝ → ℝ` at
`x_i = x₀ + i Δx` matches `hjWeno5DivDiffLeft Δx (fun t ↦ u t y) x_i` when `r = 3` and
`3 ≤ i.1`, `i.1 + 3 < M`. -/
theorem wenoGridStencilXMinus_r3_sampled {Δx x₀ y₀ : ℝ} (u : ℝ → ℝ → ℝ)
    (i : Fin M) (hi₀ : 3 ≤ i.1) (hi₁ : i.1 + 3 < M) (j : Fin N) :
    wenoGridStencilXMinus (fun r c ↦ u (x₀ + (r.1 : ℝ) * Δx) (y₀ + (c.1 : ℝ) * Δx)) 3 Δx i j =
      NumericalAnalysis.hjWeno5DivDiffLeft Δx (fun t ↦ u t (y₀ + (j.1 : ℝ) * Δx))
        (x₀ + (i.1 : ℝ) * Δx) := by
  ext s; rw [wenoGridStencilXMinus_interior _ (by omega) Δx i hi₀ hi₁ j s,
    NumericalAnalysis.hjWeno5DivDiffLeft_def]
  have hs := s.isLt
  have h1 : x₀ + ((i.1 + s.1 + 1 - 3 : ℕ) : ℝ) * Δx =
      x₀ + (i.1 : ℝ) * Δx + ((s.1 : ℝ) - 2) * Δx := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h0 : x₀ + ((i.1 + s.1 - 3 : ℕ) : ℝ) * Δx =
      x₀ + (i.1 : ℝ) * Δx + ((s.1 : ℝ) - 3) * Δx := by
    have : 3 ≤ i.1 + s.1 := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  rw [h1, h0]

/-- Evaluation of `wenoGridStencilXPlus` on a sampled grid matches
`hjWeno5DivDiffRight Δx (fun t ↦ u t y) x_i` when `r = 3`, `2 ≤ i.1`, `i.1 + 4 ≤ M`. -/
theorem wenoGridStencilXPlus_r3_sampled {Δx x₀ y₀ : ℝ} (u : ℝ → ℝ → ℝ)
    (i : Fin M) (hi₀ : 2 ≤ i.1) (hi₁ : i.1 + 4 ≤ M) (j : Fin N) :
    wenoGridStencilXPlus (fun r c ↦ u (x₀ + (r.1 : ℝ) * Δx) (y₀ + (c.1 : ℝ) * Δx)) 3 Δx i j =
      NumericalAnalysis.hjWeno5DivDiffRight Δx (fun t ↦ u t (y₀ + (j.1 : ℝ) * Δx))
        (x₀ + (i.1 : ℝ) * Δx) := by
  ext s; rw [wenoGridStencilXPlus_interior _ (by omega) Δx i hi₀ hi₁ j s,
    NumericalAnalysis.hjWeno5DivDiffRight_def]
  have hs := s.isLt
  have h1 : x₀ + ((i.1 + s.1 + 2 - 3 : ℕ) : ℝ) * Δx =
      x₀ + (i.1 : ℝ) * Δx + ((s.1 : ℝ) - 1) * Δx := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h0 : x₀ + ((i.1 + s.1 + 1 - 3 : ℕ) : ℝ) * Δx =
      x₀ + (i.1 : ℝ) * Δx + ((s.1 : ℝ) - 2) * Δx := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h1, h0]

/-- Left-biased fifth-order WENO5 derivative `(T_x)^-_{i,j}` on a 2D grid. -/
noncomputable def gridWeno5XMinus (εWeno Δx : ℝ) (T : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N) :
    ℝ :=
  NumericalAnalysis.hjWeno5Left εWeno (wenoGridStencilXMinus T 3 Δx i j)

/-- Right-biased WENO5 derivative `(T_x)^+_{i,j}` on a 2D grid. -/
noncomputable def gridWeno5XPlus (εWeno Δx : ℝ) (T : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N) :
    ℝ :=
  NumericalAnalysis.hjWeno5Right εWeno (wenoGridStencilXPlus T 3 Δx i j)

/-- Left-biased WENO5 derivative `(T_y)^-_{i,j}` on a 2D grid (`transposeGrid` dual). -/
noncomputable def gridWeno5YMinus (εWeno Δy : ℝ) (T : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N) :
    ℝ :=
  gridWeno5XMinus εWeno Δy (transposeGrid T) j i

/-- Right-biased WENO5 derivative `(T_y)^+_{i,j}` on a 2D grid (`transposeGrid` dual). -/
noncomputable def gridWeno5YPlus (εWeno Δy : ℝ) (T : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N) :
    ℝ :=
  gridWeno5XPlus εWeno Δy (transposeGrid T) j i

/-- Left-biased seventh-order WENO7 derivative `(T_x)^-_{i,j}` on a 2D grid using `hjWeno7Beta`. -/
noncomputable def gridWeno7XMinus (εWeno Δx : ℝ) (T : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N) :
    ℝ :=
  NumericalAnalysis.hjWeno7Left εWeno (wenoGridStencilXMinus T 4 Δx i j)

/-- Right-biased WENO7 derivative `(T_x)^+_{i,j}` on a 2D grid. -/
noncomputable def gridWeno7XPlus (εWeno Δx : ℝ) (T : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N) :
    ℝ :=
  NumericalAnalysis.hjWeno7Right εWeno (wenoGridStencilXPlus T 4 Δx i j)

/-- Left-biased WENO7 derivative `(T_y)^-_{i,j}` on a 2D grid (`transposeGrid` dual). -/
noncomputable def gridWeno7YMinus (εWeno Δy : ℝ) (T : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N) :
    ℝ :=
  gridWeno7XMinus εWeno Δy (transposeGrid T) j i

/-- Right-biased WENO7 derivative `(T_y)^+_{i,j}` on a 2D grid (`transposeGrid` dual). -/
noncomputable def gridWeno7YPlus (εWeno Δy : ℝ) (T : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N) :
    ℝ :=
  gridWeno7XPlus εWeno Δy (transposeGrid T) j i

/-- Left-biased ninth-order WENO9 derivative `(T_x)^-_{i,j}` on a 2D grid. -/
noncomputable def gridWeno9XMinus (εWeno Δx : ℝ) (T : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N) :
    ℝ :=
  NumericalAnalysis.hjWeno9Left εWeno (wenoGridStencilXMinus T 5 Δx i j)

/-- Right-biased WENO9 derivative `(T_x)^+_{i,j}` on a 2D grid. -/
noncomputable def gridWeno9XPlus (εWeno Δx : ℝ) (T : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N) :
    ℝ :=
  NumericalAnalysis.hjWeno9Right εWeno (wenoGridStencilXPlus T 5 Δx i j)

/-- Left-biased WENO9 derivative `(T_y)^-_{i,j}` on a 2D grid (`transposeGrid` dual). -/
noncomputable def gridWeno9YMinus (εWeno Δy : ℝ) (T : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N) :
    ℝ :=
  gridWeno9XMinus εWeno Δy (transposeGrid T) j i

/-- Right-biased WENO9 derivative `(T_y)^+_{i,j}` on a 2D grid (`transposeGrid` dual). -/
noncomputable def gridWeno9YPlus (εWeno Δy : ℝ) (T : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N) :
    ℝ :=
  gridWeno9XPlus εWeno Δy (transposeGrid T) j i

section WenoGridApi
lemma gridWeno5XMinus_def (εWeno Δx : ℝ) (T : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N) :
    gridWeno5XMinus εWeno Δx T i j =
      NumericalAnalysis.hjWeno5Left εWeno (wenoGridStencilXMinus T 3 Δx i j) := rfl
lemma gridWeno5XPlus_def (εWeno Δx : ℝ) (T : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N) :
    gridWeno5XPlus εWeno Δx T i j =
      NumericalAnalysis.hjWeno5Right εWeno (wenoGridStencilXPlus T 3 Δx i j) := rfl
lemma gridWeno7XMinus_def (εWeno Δx : ℝ) (T : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N) :
    gridWeno7XMinus εWeno Δx T i j =
      NumericalAnalysis.hjWeno7Left εWeno (wenoGridStencilXMinus T 4 Δx i j) := rfl
lemma gridWeno7XPlus_def (εWeno Δx : ℝ) (T : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N) :
    gridWeno7XPlus εWeno Δx T i j =
      NumericalAnalysis.hjWeno7Right εWeno (wenoGridStencilXPlus T 4 Δx i j) := rfl
lemma gridWeno9XMinus_def (εWeno Δx : ℝ) (T : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N) :
    gridWeno9XMinus εWeno Δx T i j =
      NumericalAnalysis.hjWeno9Left εWeno (wenoGridStencilXMinus T 5 Δx i j) := rfl
lemma gridWeno9XPlus_def (εWeno Δx : ℝ) (T : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N) :
    gridWeno9XPlus εWeno Δx T i j =
      NumericalAnalysis.hjWeno9Right εWeno (wenoGridStencilXPlus T 5 Δx i j) := rfl

@[simp] theorem gridWeno5XMinus_const {εWeno : ℝ} (hε : 0 < εWeno) (Δx c : ℝ) (i : Fin M)
    (j : Fin N) : gridWeno5XMinus εWeno Δx (fun _ _ ↦ c) i j = 0 := by
  rw [gridWeno5XMinus_def, wenoGridStencilXMinus_const]
  exact NumericalAnalysis.hjWeno5Left_const hε 0
@[simp] theorem gridWeno5XPlus_const {εWeno : ℝ} (hε : 0 < εWeno) (Δx c : ℝ) (i : Fin M)
    (j : Fin N) : gridWeno5XPlus εWeno Δx (fun _ _ ↦ c) i j = 0 := by
  rw [gridWeno5XPlus_def, wenoGridStencilXPlus_const]
  exact NumericalAnalysis.hjWeno5Right_const hε 0
@[simp] theorem gridWeno7XMinus_const {εWeno : ℝ} (hε : 0 < εWeno) (Δx c : ℝ) (i : Fin M)
    (j : Fin N) : gridWeno7XMinus εWeno Δx (fun _ _ ↦ c) i j = 0 := by
  rw [gridWeno7XMinus_def, wenoGridStencilXMinus_const]
  exact NumericalAnalysis.hjWeno7Left_const hε 0
@[simp] theorem gridWeno7XPlus_const {εWeno : ℝ} (hε : 0 < εWeno) (Δx c : ℝ) (i : Fin M)
    (j : Fin N) : gridWeno7XPlus εWeno Δx (fun _ _ ↦ c) i j = 0 := by
  rw [gridWeno7XPlus_def, wenoGridStencilXPlus_const]
  exact NumericalAnalysis.hjWeno7Right_const hε 0
@[simp] theorem gridWeno9XMinus_const {εWeno : ℝ} (hε : 0 < εWeno) (Δx c : ℝ) (i : Fin M)
    (j : Fin N) : gridWeno9XMinus εWeno Δx (fun _ _ ↦ c) i j = 0 := by
  rw [gridWeno9XMinus_def, wenoGridStencilXMinus_const]
  exact NumericalAnalysis.hjWeno9Left_const hε 0
@[simp] theorem gridWeno9XPlus_const {εWeno : ℝ} (hε : 0 < εWeno) (Δx c : ℝ) (i : Fin M)
    (j : Fin N) : gridWeno9XPlus εWeno Δx (fun _ _ ↦ c) i j = 0 := by
  rw [gridWeno9XPlus_def, wenoGridStencilXPlus_const]
  exact NumericalAnalysis.hjWeno9Right_const hε 0

private lemma wenoGridStencilXMinus_affine {M N : ℕ} {r : ℕ} (hr : 1 ≤ r) {Δx : ℝ} (hΔx : Δx ≠ 0)
    (a b c : ℝ) (i : Fin M) (hi₀ : r ≤ i.1) (hi₁ : i.1 + r < M) (j : Fin N) :
    wenoGridStencilXMinus (fun row col ↦ a * (row.1 : ℝ) * Δx + b * (col.1 : ℝ) + c)
      r Δx i j = fun _ ↦ a := by
  ext s; rw [wenoGridStencilXMinus_interior _ hr Δx i hi₀ hi₁ j s]
  have hs := s.isLt
  have h1 : ((i.1 + s.1 + 1 - r : ℕ) : ℝ) = ((i.1 + s.1 - r : ℕ) : ℝ) + 1 := by
    have : r ≤ i.1 + s.1 := by omega
    rw [Nat.cast_sub (by omega), Nat.cast_sub this]; push_cast; ring
  dsimp only; rw [h1]; field_simp [hΔx]; ring

private lemma wenoGridStencilXPlus_affine {M N : ℕ} {r : ℕ} (hr : 1 ≤ r) {Δx : ℝ} (hΔx : Δx ≠ 0)
    (a b c : ℝ) (i : Fin M) (hi₀ : r - 1 ≤ i.1) (hi₁ : i.1 + r + 1 ≤ M) (j : Fin N) :
    wenoGridStencilXPlus (fun row col ↦ a * (row.1 : ℝ) * Δx + b * (col.1 : ℝ) + c)
      r Δx i j = fun _ ↦ a := by
  ext s; rw [wenoGridStencilXPlus_interior _ hr Δx i hi₀ hi₁ j s]
  have hs := s.isLt
  have h1 : ((i.1 + s.1 + 2 - r : ℕ) : ℝ) = ((i.1 + s.1 + 1 - r : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  dsimp only; rw [h1]; field_simp [hΔx]; ring

/-- Affine reproduction in `x` for `gridWeno5XMinus`. -/
theorem gridWeno5XMinus_add_affine_x {εWeno Δx : ℝ} (hε : 0 < εWeno) (hΔx : Δx ≠ 0)
    (a b c : ℝ) (i : Fin M) (hi₀ : 3 ≤ i.1) (hi₁ : i.1 + 3 < M) (j : Fin N) :
    gridWeno5XMinus εWeno Δx (fun row col ↦ a * (row.1 : ℝ) * Δx + b * (col.1 : ℝ) + c) i j =
      a := by
  rw [gridWeno5XMinus_def, wenoGridStencilXMinus_affine (by omega) hΔx a b c i hi₀ hi₁ j]
  exact NumericalAnalysis.hjWeno5Left_const hε a

/-- Affine reproduction in `x` for `gridWeno7XMinus`. -/
theorem gridWeno7XMinus_affine {εWeno Δx : ℝ} (hε : 0 < εWeno) (hΔx : Δx ≠ 0)
    (a b c : ℝ) (i : Fin M) (hi₀ : 4 ≤ i.1) (hi₁ : i.1 + 4 < M) (j : Fin N) :
    gridWeno7XMinus εWeno Δx (fun row col ↦ a * (row.1 : ℝ) * Δx + b * (col.1 : ℝ) + c) i j =
      a := by
  rw [gridWeno7XMinus_def, wenoGridStencilXMinus_affine (by omega) hΔx a b c i hi₀ hi₁ j]
  exact NumericalAnalysis.hjWeno7Left_const hε a

/-- Affine reproduction in `x` for `gridWeno9XMinus`. -/
theorem gridWeno9XMinus_affine {εWeno Δx : ℝ} (hε : 0 < εWeno) (hΔx : Δx ≠ 0)
    (a b c : ℝ) (i : Fin M) (hi₀ : 5 ≤ i.1) (hi₁ : i.1 + 5 < M) (j : Fin N) :
    gridWeno9XMinus εWeno Δx (fun row col ↦ a * (row.1 : ℝ) * Δx + b * (col.1 : ℝ) + c) i j =
      a := by
  rw [gridWeno9XMinus_def, wenoGridStencilXMinus_affine (by omega) hΔx a b c i hi₀ hi₁ j]
  exact NumericalAnalysis.hjWeno9Left_const hε a

private lemma toLp2_add_single0 (x₀ y₀ t : ℝ) :
    WithLp.toLp 2 ![x₀, y₀] + EuclideanSpace.single (0 : Fin 2) t =
      WithLp.toLp 2 ![x₀ + t, y₀] := by
  ext k; fin_cases k <;> simp [PiLp.add_apply]

/-- Exact bridge equating `gridWeno5XMinus` on a sampled smooth function `u : EuclideanSpace ℝ
(Fin 2) → ℝ` with `NumericalAnalysis.hjWeno5PartialLeft`. -/
theorem gridWeno5XMinus_eq_partialLeft {εWeno Δx x₀ y₀ : ℝ}
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin M) (hi₀ : 3 ≤ i.1) (hi₁ : i.1 + 3 < M)
    (j : Fin N) :
    gridWeno5XMinus εWeno Δx
        (fun r c ↦ u (WithLp.toLp 2 ![x₀ + (r.1 : ℝ) * Δx, y₀ + (c.1 : ℝ) * Δx])) i j =
      NumericalAnalysis.hjWeno5PartialLeft εWeno Δx 0 u
        (WithLp.toLp 2 ![x₀ + (i.1 : ℝ) * Δx, y₀ + (j.1 : ℝ) * Δx]) := by
  rw [gridWeno5XMinus_def, NumericalAnalysis.hjWeno5PartialLeft_def,
    NumericalAnalysis.hjWeno5DerivLeft_def]
  congr 1; ext s
  rw [wenoGridStencilXMinus_r3_sampled (fun x y ↦ u (WithLp.toLp 2 ![x, y])) i hi₀ hi₁ j,
    NumericalAnalysis.hjWeno5DivDiffLeft_def, NumericalAnalysis.hjWeno5DivDiffLeft_def]
  simp only [zero_add, toLp2_add_single0, add_assoc]

/-- Exact bridge equating `gridWeno5XPlus` on a sampled smooth function with
`NumericalAnalysis.hjWeno5PartialRight`. -/
theorem gridWeno5XPlus_eq_partialRight {εWeno Δx x₀ y₀ : ℝ}
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin M) (hi₀ : 2 ≤ i.1) (hi₁ : i.1 + 4 ≤ M)
    (j : Fin N) :
    gridWeno5XPlus εWeno Δx
        (fun r c ↦ u (WithLp.toLp 2 ![x₀ + (r.1 : ℝ) * Δx, y₀ + (c.1 : ℝ) * Δx])) i j =
      NumericalAnalysis.hjWeno5PartialRight εWeno Δx 0 u
        (WithLp.toLp 2 ![x₀ + (i.1 : ℝ) * Δx, y₀ + (j.1 : ℝ) * Δx]) := by
  rw [gridWeno5XPlus_def, NumericalAnalysis.hjWeno5PartialRight_def,
    NumericalAnalysis.hjWeno5DerivRight_def]
  congr 1; ext s
  rw [wenoGridStencilXPlus_r3_sampled (fun x y ↦ u (WithLp.toLp 2 ![x, y])) i hi₀ hi₁ j,
    NumericalAnalysis.hjWeno5DivDiffRight_def, NumericalAnalysis.hjWeno5DivDiffRight_def]
  simp only [zero_add, toLp2_add_single0, add_assoc]

/-- Exact bridge equating `gridWeno7XMinus` on a sampled smooth function with
`NumericalAnalysis.hjWeno7PartialLeft`. -/
theorem gridWeno7XMinus_eq_partialLeft {εWeno Δx x₀ y₀ : ℝ}
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin M) (hi₀ : 4 ≤ i.1) (hi₁ : i.1 + 4 < M)
    (j : Fin N) :
    gridWeno7XMinus εWeno Δx
        (fun r c ↦ u (WithLp.toLp 2 ![x₀ + (r.1 : ℝ) * Δx, y₀ + (c.1 : ℝ) * Δx])) i j =
      NumericalAnalysis.hjWeno7PartialLeft εWeno Δx 0 u
        (WithLp.toLp 2 ![x₀ + (i.1 : ℝ) * Δx, y₀ + (j.1 : ℝ) * Δx]) := by
  rw [gridWeno7XMinus_def, NumericalAnalysis.hjWeno7PartialLeft_def,
    NumericalAnalysis.hjWeno7DerivLeft_def]
  congr 1; ext s
  rw [wenoGridStencilXMinus_interior _ (by omega) Δx i hi₀ hi₁ j s,
    NumericalAnalysis.hjWeno7DiffLeft_def]
  have hs := s.isLt
  have h1 : x₀ + ((i.1 + s.1 + 1 - 4 : ℕ) : ℝ) * Δx =
      x₀ + (i.1 : ℝ) * Δx + ((s.1 : ℝ) - 3) * Δx := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h0 : x₀ + ((i.1 + s.1 - 4 : ℕ) : ℝ) * Δx =
      x₀ + (i.1 : ℝ) * Δx + ((s.1 : ℝ) - 4) * Δx := by
    have : 4 ≤ i.1 + s.1 := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  simp only [zero_add, h1, h0, toLp2_add_single0]

/-- Exact bridge equating `gridWeno7XPlus` on a sampled smooth function with
`NumericalAnalysis.hjWeno7PartialRight`. -/
theorem gridWeno7XPlus_eq_partialRight {εWeno Δx x₀ y₀ : ℝ}
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin M) (hi₀ : 3 ≤ i.1) (hi₁ : i.1 + 5 ≤ M)
    (j : Fin N) :
    gridWeno7XPlus εWeno Δx
        (fun r c ↦ u (WithLp.toLp 2 ![x₀ + (r.1 : ℝ) * Δx, y₀ + (c.1 : ℝ) * Δx])) i j =
      NumericalAnalysis.hjWeno7PartialRight εWeno Δx 0 u
        (WithLp.toLp 2 ![x₀ + (i.1 : ℝ) * Δx, y₀ + (j.1 : ℝ) * Δx]) := by
  rw [gridWeno7XPlus_def, NumericalAnalysis.hjWeno7PartialRight_def,
    NumericalAnalysis.hjWeno7DerivRight_def]
  congr 1; ext s
  rw [wenoGridStencilXPlus_interior _ (by omega) Δx i hi₀ hi₁ j s,
    NumericalAnalysis.hjWeno7DiffRight_def]
  have hs := s.isLt
  have h1 : x₀ + ((i.1 + s.1 + 2 - 4 : ℕ) : ℝ) * Δx =
      x₀ + (i.1 : ℝ) * Δx + ((s.1 : ℝ) - 2) * Δx := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h0 : x₀ + ((i.1 + s.1 + 1 - 4 : ℕ) : ℝ) * Δx =
      x₀ + (i.1 : ℝ) * Δx + ((s.1 : ℝ) - 3) * Δx := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  simp only [zero_add, h1, h0, toLp2_add_single0]

/-- Exact bridge equating `gridWeno9XMinus` on a sampled smooth function with
`NumericalAnalysis.hjWeno9PartialLeft`. -/
theorem gridWeno9XMinus_eq_partialLeft {εWeno Δx x₀ y₀ : ℝ}
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin M) (hi₀ : 5 ≤ i.1) (hi₁ : i.1 + 5 < M)
    (j : Fin N) :
    gridWeno9XMinus εWeno Δx
        (fun r c ↦ u (WithLp.toLp 2 ![x₀ + (r.1 : ℝ) * Δx, y₀ + (c.1 : ℝ) * Δx])) i j =
      NumericalAnalysis.hjWeno9PartialLeft εWeno Δx 0 u
        (WithLp.toLp 2 ![x₀ + (i.1 : ℝ) * Δx, y₀ + (j.1 : ℝ) * Δx]) := by
  rw [gridWeno9XMinus_def, NumericalAnalysis.hjWeno9PartialLeft_def,
    NumericalAnalysis.hjWeno9DerivLeft_def]
  congr 1; ext s
  rw [wenoGridStencilXMinus_interior _ (by omega) Δx i hi₀ hi₁ j s]
  have hs := s.isLt
  have h1 : x₀ + ((i.1 + s.1 + 1 - 5 : ℕ) : ℝ) * Δx =
      x₀ + (i.1 : ℝ) * Δx + ((s.1 : ℝ) - 4) * Δx := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h0 : x₀ + ((i.1 + s.1 - 5 : ℕ) : ℝ) * Δx =
      x₀ + (i.1 : ℝ) * Δx + ((s.1 : ℝ) - 5) * Δx := by
    have : 5 ≤ i.1 + s.1 := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  simp only [zero_add, h1, h0, toLp2_add_single0]

/-- Exact bridge equating `gridWeno9XPlus` on a sampled smooth function with
`NumericalAnalysis.hjWeno9PartialRight`. -/
theorem gridWeno9XPlus_eq_partialRight {εWeno Δx x₀ y₀ : ℝ}
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin M) (hi₀ : 4 ≤ i.1) (hi₁ : i.1 + 6 ≤ M)
    (j : Fin N) :
    gridWeno9XPlus εWeno Δx
        (fun r c ↦ u (WithLp.toLp 2 ![x₀ + (r.1 : ℝ) * Δx, y₀ + (c.1 : ℝ) * Δx])) i j =
      NumericalAnalysis.hjWeno9PartialRight εWeno Δx 0 u
        (WithLp.toLp 2 ![x₀ + (i.1 : ℝ) * Δx, y₀ + (j.1 : ℝ) * Δx]) := by
  rw [gridWeno9XPlus_def, NumericalAnalysis.hjWeno9PartialRight_def,
    NumericalAnalysis.hjWeno9DerivRight_def]
  congr 1; ext s
  rw [wenoGridStencilXPlus_interior _ (by omega) Δx i hi₀ hi₁ j s]
  have hs := s.isLt
  have h1 : x₀ + ((i.1 + s.1 + 2 - 5 : ℕ) : ℝ) * Δx =
      x₀ + (i.1 : ℝ) * Δx + ((s.1 : ℝ) - 3) * Δx := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h0 : x₀ + ((i.1 + s.1 + 1 - 5 : ℕ) : ℝ) * Δx =
      x₀ + (i.1 : ℝ) * Δx + ((s.1 : ℝ) - 4) * Δx := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  simp only [zero_add, h1, h0, toLp2_add_single0]

end WenoGridApi

end GridWenoStencils

/-! ### 2. High-Order Lax–Friedrichs Grid Residuals and Semi-Implicit Sweeps -/

section HighOrderSemiImplicit

/-- Bundle of four directional grid derivative reconstruction operators `(xMinus, xPlus, yMinus,
yPlus)` feeding the high-order Lax–Friedrichs residual in semi-implicit Newton sweeps. -/
@[ext]
structure WenoDerivDir (M N : ℕ) where
  /-- Left-biased derivative reconstruction `(T_x)^-_{i,j}`. -/
  xMinus : ℝ → (Fin M → Fin N → ℝ) → Fin M → Fin N → ℝ
  /-- Right-biased derivative reconstruction `(T_x)^+_{i,j}`. -/
  xPlus : ℝ → (Fin M → Fin N → ℝ) → Fin M → Fin N → ℝ
  /-- Left-biased derivative reconstruction `(T_y)^-_{i,j}`. -/
  yMinus : ℝ → (Fin M → Fin N → ℝ) → Fin M → Fin N → ℝ
  /-- Right-biased derivative reconstruction `(T_y)^+_{i,j}`. -/
  yPlus : ℝ → (Fin M → Fin N → ℝ) → Fin M → Fin N → ℝ

/-- Transpose duality on directional derivative reconstruction bundles, swapping `x ↔ y`. -/
@[simps]
def WenoDerivDir.transpose {M N : ℕ} (D : WenoDerivDir M N) : WenoDerivDir N M where
  xMinus dy T j i := D.yMinus dy (transposeGrid T) i j
  xPlus dy T j i := D.yPlus dy (transposeGrid T) i j
  yMinus dx T j i := D.xMinus dx (transposeGrid T) i j
  yPlus dx T j i := D.xPlus dx (transposeGrid T) i j

/-- Fifth-order WENO5 directional derivative bundle. -/
@[simps]
noncomputable def weno5DerivDir (M N : ℕ) (εWeno : ℝ) : WenoDerivDir M N where
  xMinus := gridWeno5XMinus εWeno
  xPlus := gridWeno5XPlus εWeno
  yMinus := gridWeno5YMinus εWeno
  yPlus := gridWeno5YPlus εWeno

/-- Seventh-order WENO7 directional derivative bundle. -/
@[simps]
noncomputable def weno7DerivDir (M N : ℕ) (εWeno : ℝ) : WenoDerivDir M N where
  xMinus := gridWeno7XMinus εWeno
  xPlus := gridWeno7XPlus εWeno
  yMinus := gridWeno7YMinus εWeno
  yPlus := gridWeno7YPlus εWeno

/-- Ninth-order WENO9 directional derivative bundle. -/
@[simps]
noncomputable def weno9DerivDir (M N : ℕ) (εWeno : ℝ) : WenoDerivDir M N where
  xMinus := gridWeno9XMinus εWeno
  xPlus := gridWeno9XPlus εWeno
  yMinus := gridWeno9YMinus εWeno
  yPlus := gridWeno9YPlus εWeno

@[simp] theorem WenoDerivDir.transpose_transpose {M N : ℕ} (D : WenoDerivDir M N) :
    D.transpose.transpose = D := by
  ext <;> simp [WenoDerivDir.transpose_xMinus, WenoDerivDir.transpose_xPlus,
    WenoDerivDir.transpose_yMinus, WenoDerivDir.transpose_yPlus]

@[simp] theorem weno5DerivDir_transpose (M N : ℕ) (εWeno : ℝ) :
    (weno5DerivDir M N εWeno).transpose = weno5DerivDir N M εWeno := rfl
@[simp] theorem weno7DerivDir_transpose (M N : ℕ) (εWeno : ℝ) :
    (weno7DerivDir M N εWeno).transpose = weno7DerivDir N M εWeno := rfl
@[simp] theorem weno9DerivDir_transpose (M N : ℕ) (εWeno : ℝ) :
    (weno9DerivDir M N εWeno).transpose = weno9DerivDir N M εWeno := rfl

section Residual2D
variable {M N : ℕ} (D : WenoDerivDir M N) (H : Fin M → Fin N → ℝ → ℝ → ℝ)
  (αx αy Δx Δy : ℝ) (T f : Fin M → Fin N → ℝ)

/-- High-order Lax–Friedrichs discrete grid residual using directional derivative
reconstructions `D`: $\hat{H}^{\mathrm{LF}}(u^+_{ij}, u^-_{ij}; v^+_{ij}, v^-_{ij}) - f_{ij}$. -/
noncomputable def wenoGridResidual2D (i : Fin M) (j : Fin N) : ℝ :=
  lfNumHam (H i j) αx αy
    (D.xPlus Δx T i j) (D.xMinus Δx T i j) (D.yPlus Δy T i j) (D.yMinus Δy T i j) - f i j

lemma wenoGridResidual2D_def (i : Fin M) (j : Fin N) :
    wenoGridResidual2D D H αx αy Δx Δy T f i j =
      lfNumHam (H i j) αx αy
        (D.xPlus Δx T i j) (D.xMinus Δx T i j) (D.yPlus Δy T i j) (D.yMinus Δy T i j) - f i j :=
  rfl

/-- Fifth-order Lax–Friedrichs discrete residual on an `M × N` grid. -/
noncomputable def weno5GridResidual2D (εWeno : ℝ) (i : Fin M) (j : Fin N) : ℝ :=
  wenoGridResidual2D (weno5DerivDir M N εWeno) H αx αy Δx Δy T f i j

/-- Seventh-order Lax–Friedrichs discrete residual on an `M × N` grid. -/
noncomputable def weno7GridResidual2D (εWeno : ℝ) (i : Fin M) (j : Fin N) : ℝ :=
  wenoGridResidual2D (weno7DerivDir M N εWeno) H αx αy Δx Δy T f i j

/-- Ninth-order Lax–Friedrichs discrete residual on an `M × N` grid. -/
noncomputable def weno9GridResidual2D (εWeno : ℝ) (i : Fin M) (j : Fin N) : ℝ :=
  wenoGridResidual2D (weno9DerivDir M N εWeno) H αx αy Δx Δy T f i j

lemma weno5GridResidual2D_def (εWeno : ℝ) (i : Fin M) (j : Fin N) :
    weno5GridResidual2D H αx αy Δx Δy T f εWeno i j =
      wenoGridResidual2D (weno5DerivDir M N εWeno) H αx αy Δx Δy T f i j := rfl
lemma weno7GridResidual2D_def (εWeno : ℝ) (i : Fin M) (j : Fin N) :
    weno7GridResidual2D H αx αy Δx Δy T f εWeno i j =
      wenoGridResidual2D (weno7DerivDir M N εWeno) H αx αy Δx Δy T f i j := rfl
lemma weno9GridResidual2D_def (εWeno : ℝ) (i : Fin M) (j : Fin N) :
    weno9GridResidual2D H αx αy Δx Δy T f εWeno i j =
      wenoGridResidual2D (weno9DerivDir M N εWeno) H αx αy Δx Δy T f i j := rfl

/-- Transpose duality for `wenoGridResidual2D`. -/
theorem wenoGridResidual2D_transposeGrid (i : Fin M) (j : Fin N) :
    wenoGridResidual2D D H αx αy Δx Δy T f i j =
      wenoGridResidual2D D.transpose (transposeHam H) αy αx Δy Δx
        (transposeGrid T) (transposeGrid f) j i := by
  simp only [wenoGridResidual2D_def, WenoDerivDir.transpose, transposeHam_apply,
    transposeGrid_transposeGrid, transposeGrid_apply, lfNumHam_apply]; ring

/-- Bridge between high-order Lax–Friedrichs residual `wenoGridResidual2D` and the 5-point
neighbor-form residual `lfCellStencilResidual` via the substitution relations
`tW = T i j - Δx * u⁻`, `tE = T i j + Δx * u⁺`, `tS = T i j - Δy * v⁻`,
`tN = T i j + Δy * v⁺`. -/
theorem wenoGridResidual2D_eq_lfCellStencilResidual {hΔx : Δx ≠ 0} {hΔy : Δy ≠ 0}
    (i : Fin M) (j : Fin N) :
    wenoGridResidual2D D H αx αy Δx Δy T f i j =
      lfCellStencilResidual (H i j) αx αy Δx Δy (f i j) (T i j)
        (T i j - Δx * D.xMinus Δx T i j) (T i j + Δx * D.xPlus Δx T i j)
        (T i j - Δy * D.yMinus Δy T i j) (T i j + Δy * D.yPlus Δy T i j) :=
  (lfCellStencilResidual_eq_lfNumHam (H i j) hΔx hΔy rfl rfl rfl rfl).symm
end Residual2D

section WenoResidualAffine
private lemma weno5679_grid_affine_derivs {M N : ℕ} {r : ℕ} (hr : 1 ≤ r)
    {Δx Δy : ℝ} (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0) (a b c : ℝ) (i : Fin M) (hi₀ : r ≤ i.1)
    (hi₁ : i.1 + r < M) (j : Fin N) (hj₀ : r ≤ j.1) (hj₁ : j.1 + r < N) :
    let T : Fin M → Fin N → ℝ := fun p q ↦ a * (p.1 : ℝ) * Δx + b * (q.1 : ℝ) * Δy + c
    wenoGridStencilXMinus T r Δx i j = (fun _ ↦ a) ∧
      wenoGridStencilXPlus T r Δx i j = (fun _ ↦ a) ∧
      wenoGridStencilYMinus T r Δy i j = (fun _ ↦ b) ∧
      wenoGridStencilYPlus T r Δy i j = (fun _ ↦ b) := by
  intro T
  have hTx : T = fun row col ↦ a * (row.1 : ℝ) * Δx + (b * Δy) * (col.1 : ℝ) + c := by
    ext p q; simp only [T]; ring
  have hTtr : transposeGrid T = fun row col ↦ b * (row.1 : ℝ) * Δy +
      (a * Δx) * (col.1 : ℝ) + c := by
    ext p q; simp only [T, transposeGrid_apply]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hTx]; exact wenoGridStencilXMinus_affine hr hΔx a (b * Δy) c i hi₀ hi₁ j
  · rw [hTx]; exact wenoGridStencilXPlus_affine hr hΔx a (b * Δy) c i (by omega) (by omega) j
  · rw [wenoGridStencilYMinus_eq_transpose, hTtr]
    exact wenoGridStencilXMinus_affine hr hΔy b (a * Δx) c j hj₀ hj₁ i
  · rw [wenoGridStencilYPlus_eq_transpose, hTtr]
    exact wenoGridStencilXPlus_affine hr hΔy b (a * Δx) c j (by omega) (by omega) i

/-- Exact evaluation of `weno5GridResidual2D` on an interior affine grid
`a * i * Δx + b * j * Δy + c`. -/
theorem weno5GridResidual2D_affine {M N : ℕ} (H : Fin M → Fin N → ℝ → ℝ → ℝ)
    {αx αy Δx Δy εWeno : ℝ} (hε : 0 < εWeno) (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0)
    (a b c : ℝ) (f : Fin M → Fin N → ℝ) (i : Fin M) (hi₀ : 3 ≤ i.1) (hi₁ : i.1 + 3 < M)
    (j : Fin N) (hj₀ : 3 ≤ j.1) (hj₁ : j.1 + 3 < N) :
    weno5GridResidual2D H αx αy Δx Δy
        (fun p q ↦ a * (p.1 : ℝ) * Δx + b * (q.1 : ℝ) * Δy + c) f εWeno i j =
      H i j a b - f i j := by
  obtain ⟨hxm, hxp, hym, hyp⟩ :=
    weno5679_grid_affine_derivs (by omega : 1 ≤ 3) hΔx hΔy a b c i hi₀ hi₁ j hj₀ hj₁
  rw [weno5GridResidual2D_def, wenoGridResidual2D_def, weno5DerivDir]
  dsimp only
  rw [gridWeno5XMinus_def, gridWeno5XPlus_def, gridWeno5YMinus, gridWeno5XMinus_def,
    gridWeno5YPlus, gridWeno5XPlus_def, ← wenoGridStencilYMinus_eq_transpose,
    ← wenoGridStencilYPlus_eq_transpose, hxm, hxp, hym, hyp,
    NumericalAnalysis.hjWeno5Left_const hε, NumericalAnalysis.hjWeno5Right_const hε,
    NumericalAnalysis.hjWeno5Left_const hε, NumericalAnalysis.hjWeno5Right_const hε,
    lfNumHam_consistent]

/-- Exact evaluation of `weno7GridResidual2D` on an interior affine grid
`a * i * Δx + b * j * Δy + c`. -/
theorem weno7GridResidual2D_affine {M N : ℕ} (H : Fin M → Fin N → ℝ → ℝ → ℝ)
    {αx αy Δx Δy εWeno : ℝ} (hε : 0 < εWeno) (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0)
    (a b c : ℝ) (f : Fin M → Fin N → ℝ) (i : Fin M) (hi₀ : 4 ≤ i.1) (hi₁ : i.1 + 4 < M)
    (j : Fin N) (hj₀ : 4 ≤ j.1) (hj₁ : j.1 + 4 < N) :
    weno7GridResidual2D H αx αy Δx Δy
        (fun p q ↦ a * (p.1 : ℝ) * Δx + b * (q.1 : ℝ) * Δy + c) f εWeno i j =
      H i j a b - f i j := by
  obtain ⟨hxm, hxp, hym, hyp⟩ :=
    weno5679_grid_affine_derivs (by omega : 1 ≤ 4) hΔx hΔy a b c i hi₀ hi₁ j hj₀ hj₁
  rw [weno7GridResidual2D_def, wenoGridResidual2D_def, weno7DerivDir]
  dsimp only
  rw [gridWeno7XMinus_def, gridWeno7XPlus_def, gridWeno7YMinus, gridWeno7XMinus_def,
    gridWeno7YPlus, gridWeno7XPlus_def, ← wenoGridStencilYMinus_eq_transpose,
    ← wenoGridStencilYPlus_eq_transpose, hxm, hxp, hym, hyp,
    NumericalAnalysis.hjWeno7Left_const hε, NumericalAnalysis.hjWeno7Right_const hε,
    NumericalAnalysis.hjWeno7Left_const hε, NumericalAnalysis.hjWeno7Right_const hε,
    lfNumHam_consistent]

/-- Exact evaluation of `weno9GridResidual2D` on an interior affine grid
`a * i * Δx + b * j * Δy + c`. -/
theorem weno9GridResidual2D_affine {M N : ℕ} (H : Fin M → Fin N → ℝ → ℝ → ℝ)
    {αx αy Δx Δy εWeno : ℝ} (hε : 0 < εWeno) (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0)
    (a b c : ℝ) (f : Fin M → Fin N → ℝ) (i : Fin M) (hi₀ : 5 ≤ i.1) (hi₁ : i.1 + 5 < M)
    (j : Fin N) (hj₀ : 5 ≤ j.1) (hj₁ : j.1 + 5 < N) :
    weno9GridResidual2D H αx αy Δx Δy
        (fun p q ↦ a * (p.1 : ℝ) * Δx + b * (q.1 : ℝ) * Δy + c) f εWeno i j =
      H i j a b - f i j := by
  obtain ⟨hxm, hxp, hym, hyp⟩ :=
    weno5679_grid_affine_derivs (by omega : 1 ≤ 5) hΔx hΔy a b c i hi₀ hi₁ j hj₀ hj₁
  rw [weno9GridResidual2D_def, wenoGridResidual2D_def, weno9DerivDir]
  dsimp only
  rw [gridWeno9XMinus_def, gridWeno9XPlus_def, gridWeno9YMinus, gridWeno9XMinus_def,
    gridWeno9YPlus, gridWeno9XPlus_def, ← wenoGridStencilYMinus_eq_transpose,
    ← wenoGridStencilYPlus_eq_transpose, hxm, hxp, hym, hyp,
    NumericalAnalysis.hjWeno9Left_const hε, NumericalAnalysis.hjWeno9Right_const hε,
    NumericalAnalysis.hjWeno9Left_const hε, NumericalAnalysis.hjWeno9Right_const hε,
    lfNumHam_consistent]
end WenoResidualAffine

section SemiImplicitSweeps
variable {M N : ℕ} (D : WenoDerivDir M N) (H HuGrid HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ)
  (αx αy Δx Δy : ℝ) (f : Fin M → Fin N → ℝ)

/-- Column-wise interior residual vector evaluated with high-order reconstruction `D` along column
`j = ⟨k.1 + 1, _⟩`. -/
noncomputable def wenoColResidualVec (hM : 3 ≤ M) (T : Fin M → Fin N → ℝ) (k : Fin (N - 2)) :
    Fin (M - 2) → ℝ :=
  fun r ↦ wenoGridResidual2D D H αx αy Δx Δy T f ⟨r.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩

/-- Row-wise interior residual vector evaluated with high-order reconstruction `D` along row
`i = ⟨k.1 + 1, _⟩`. -/
noncomputable def wenoRowResidualVec (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) (k : Fin (M - 2)) :
    Fin (N - 2) → ℝ :=
  fun c ↦ wenoGridResidual2D D H αx αy Δx Δy T f ⟨k.1 + 1, by omega⟩ ⟨c.1 + 1, by omega⟩

/-- Transpose duality equating `wenoRowResidualVec` with `wenoColResidualVec` on `D.transpose`. -/
theorem wenoRowResidualVec_eq_wenoColResidualVec (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ)
    (k : Fin (M - 2)) :
    wenoRowResidualVec D H αx αy Δx Δy f hN T k =
      wenoColResidualVec D.transpose (transposeHam H) αy αx Δy Δx (transposeGrid f) hN
        (transposeGrid T) k := by
  ext c; exact wenoGridResidual2D_transposeGrid D H αx αy Δx Δy T f _ _

/-- Semi-implicit single-column Newton update combining the explicit high-order WENO residual
`wenoColResidualVec` with the first-order tridiagonal Newton Jacobian `colNewtonJacobian`
solved in $O(M)$ by `Matrix.thomasSolve`, followed by outflow boundary extrapolation. -/
noncomputable def wenoUpdateSingleColumn (hM : 3 ≤ M) (T : Fin M → Fin N → ℝ)
    (k : Fin (N - 2)) : Fin M → Fin N → ℝ :=
  let j : Fin N := ⟨k.1 + 1, by omega⟩
  let TcolNew := colNewtonStep M αx αy Δx Δy (colSweepDerivU HuGrid Δx Δy T k)
    (extractColumn T j) (wenoColResidualVec D H αx αy Δx Δy f hM T k)
  applyColEndsExtrap hM (replaceColumn T j TcolNew) j

/-- Semi-implicit single-row Newton update combining `wenoRowResidualVec` with the first-order
tridiagonal Newton Jacobian `rowNewtonJacobian`, followed by outflow boundary extrapolation. -/
noncomputable def wenoUpdateSingleRow (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ)
    (k : Fin (M - 2)) : Fin M → Fin N → ℝ :=
  let i : Fin M := ⟨k.1 + 1, by omega⟩
  let TrowNew := rowNewtonStep N αx αy Δx Δy (rowSweepDerivV HvGrid Δx Δy T k)
    (extractRow T i) (wenoRowResidualVec D H αx αy Δx Δy f hN T k)
  applyRowEndsExtrap hN (replaceRow T i TrowNew) i

lemma wenoUpdateSingleColumn_def (hM : 3 ≤ M) (T : Fin M → Fin N → ℝ) (k : Fin (N - 2)) :
    wenoUpdateSingleColumn D H HuGrid αx αy Δx Δy f hM T k =
      applyColEndsExtrap hM (replaceColumn T ⟨k.1 + 1, by omega⟩
        (colNewtonStep M αx αy Δx Δy (colSweepDerivU HuGrid Δx Δy T k)
          (extractColumn T ⟨k.1 + 1, by omega⟩)
          (wenoColResidualVec D H αx αy Δx Δy f hM T k))) ⟨k.1 + 1, by omega⟩ := rfl

lemma wenoUpdateSingleRow_def (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) (k : Fin (M - 2)) :
    wenoUpdateSingleRow D H HvGrid αx αy Δx Δy f hN T k =
      applyRowEndsExtrap hN (replaceRow T ⟨k.1 + 1, by omega⟩
        (rowNewtonStep N αx αy Δx Δy (rowSweepDerivV HvGrid Δx Δy T k)
          (extractRow T ⟨k.1 + 1, by omega⟩)
          (wenoRowResidualVec D H αx αy Δx Δy f hN T k))) ⟨k.1 + 1, by omega⟩ := rfl

/-- Transpose duality expressing `wenoUpdateSingleRow` in terms of `wenoUpdateSingleColumn`. -/
theorem wenoUpdateSingleRow_eq_transpose (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) (k : Fin (M - 2)) :
    wenoUpdateSingleRow D H HvGrid αx αy Δx Δy f hN T k =
      transposeGrid (wenoUpdateSingleColumn D.transpose (transposeHam H) (transposeHam HvGrid)
        αy αx Δy Δx (transposeGrid f) hN (transposeGrid T) k) := by
  rw [wenoUpdateSingleRow_def, wenoUpdateSingleColumn_def, wenoRowResidualVec_eq_wenoColResidualVec,
    rowSweepDerivV_eq_colSweepDerivU, rowNewtonStep_def, colNewtonStep_def, extractRow_def,
    replaceRow_def, applyRowEndsExtrap_def, transposeGrid_transposeGrid]

/-- Updating column `k` leaves every other column `col ≠ ⟨k.1 + 1, _⟩` unchanged. -/
theorem wenoUpdateSingleColumn_apply_of_ne (hM : 3 ≤ M) (T : Fin M → Fin N → ℝ)
    (k : Fin (N - 2)) (i : Fin M) {col : Fin N} (hcol : col ≠ ⟨k.1 + 1, by omega⟩) :
    wenoUpdateSingleColumn D H HuGrid αx αy Δx Δy f hM T k i col = T i col := by
  rw [wenoUpdateSingleColumn_def, applyColEndsExtrap_def, replaceColumn_def]; simp [hcol]

@[simp] theorem extractColumn_wenoUpdateSingleColumn_self (hM : 3 ≤ M)
    (T : Fin M → Fin N → ℝ) (k : Fin (N - 2)) :
    extractColumn (wenoUpdateSingleColumn D H HuGrid αx αy Δx Δy f hM T k) ⟨k.1 + 1, by omega⟩ =
      colNewtonStep M αx αy Δx Δy (colSweepDerivU HuGrid Δx Δy T k)
        (extractColumn T ⟨k.1 + 1, by omega⟩) (wenoColResidualVec D H αx αy Δx Δy f hM T k) := by
  rw [wenoUpdateSingleColumn_def, extractColumn_applyColEndsExtrap, extractColumn_replaceColumn]

/-- Varah $\ell_\infty$ step bound for `wenoUpdateSingleColumn` along the updated interior column
when $3 \le M$, $\Delta x, \Delta y, \alpha^y > 0$, and $|H_u| \le \alpha^x$. -/
theorem norm_extractColumn_wenoUpdateSingleColumn_sub_le (hM : 3 ≤ M)
    {αx αy Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hαy : 0 < αy)
    (T : Fin M → Fin N → ℝ) (k : Fin (N - 2))
    (hHu : ∀ r, |colSweepDerivU HuGrid Δx Δy T k r| ≤ αx) :
    ‖extractColumn (wenoUpdateSingleColumn D H HuGrid αx αy Δx Δy f hM T k)
        ⟨k.1 + 1, by omega⟩ - extractColumn T ⟨k.1 + 1, by omega⟩‖ ≤
      (Δy / αy) * ‖wenoColResidualVec D H αx αy Δx Δy f hM T k‖ := by
  rw [extractColumn_wenoUpdateSingleColumn_self]
  exact norm_colNewtonStep_sub_le hM hΔx hΔy hαy hHu _ _

/-- Forward column-wise semi-implicit WENO–Newton sweep. -/
noncomputable def wenoColForwardSweep (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) :
    Fin M → Fin N → ℝ :=
  applyOuterColBoundaries hN
    ((List.finRange (N - 2)).foldl (wenoUpdateSingleColumn D H HuGrid αx αy Δx Δy f hM) T)

/-- Backward column-wise semi-implicit WENO–Newton sweep. -/
noncomputable def wenoColBackwardSweep (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) :
    Fin M → Fin N → ℝ :=
  applyOuterColBoundaries hN
    ((List.finRange (N - 2)).reverse.foldl
      (wenoUpdateSingleColumn D H HuGrid αx αy Δx Δy f hM) T)

/-- One full alternating column-wise semi-implicit WENO–Newton iteration with `D`. -/
noncomputable def wenoAlg1ColSweepIter (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) :
    Fin M → Fin N → ℝ :=
  wenoColBackwardSweep D H HuGrid αx αy Δx Δy f hM hN
    (wenoColForwardSweep D H HuGrid αx αy Δx Δy f hM hN T)

/-- Forward row-wise semi-implicit WENO–Newton sweep. -/
noncomputable def wenoRowForwardSweep (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) :
    Fin M → Fin N → ℝ :=
  applyOuterRowBoundaries hM
    ((List.finRange (M - 2)).foldl (wenoUpdateSingleRow D H HvGrid αx αy Δx Δy f hN) T)

/-- Backward row-wise semi-implicit WENO–Newton sweep. -/
noncomputable def wenoRowBackwardSweep (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) :
    Fin M → Fin N → ℝ :=
  applyOuterRowBoundaries hM
    ((List.finRange (M - 2)).reverse.foldl (wenoUpdateSingleRow D H HvGrid αx αy Δx Δy f hN) T)

/-- One full alternating row-wise semi-implicit WENO–Newton iteration with `D`. -/
noncomputable def wenoAlg2RowSweepIter (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) :
    Fin M → Fin N → ℝ :=
  wenoRowBackwardSweep D H HvGrid αx αy Δx Δy f hM hN
    (wenoRowForwardSweep D H HvGrid αx αy Δx Δy f hM hN T)

/-- One full alternating column-row-wise semi-implicit WENO–Newton iteration with `D`. -/
noncomputable def wenoAlg3ColRowSweepIter (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) :
    Fin M → Fin N → ℝ :=
  wenoAlg2RowSweepIter D H HvGrid αx αy Δx Δy f hM hN
    (wenoAlg1ColSweepIter D H HuGrid αx αy Δx Δy f hM hN T)

private lemma foldl_commute_weno {α β γ : Type*} (g : α → γ) (s₁ : γ → β → γ) (s₂ : α → β → α)
    (hs : ∀ x b, s₁ (g x) b = g (s₂ x b)) : ∀ (L : List β) (x : α),
      L.foldl s₁ (g x) = g (L.foldl s₂ x)
  | [], _ => rfl
  | b :: bs, x => by rw [List.foldl_cons, List.foldl_cons, hs, foldl_commute_weno g s₁ s₂ hs bs]

private lemma foldl_wenoUpdateSingleRow_eq_transpose (L : List (Fin (M - 2))) (hN : 3 ≤ N)
    (T : Fin M → Fin N → ℝ) :
    L.foldl (wenoUpdateSingleRow D H HvGrid αx αy Δx Δy f hN) T =
      transposeGrid (L.foldl (wenoUpdateSingleColumn D.transpose (transposeHam H)
        (transposeHam HvGrid) αy αx Δy Δx (transposeGrid f) hN) (transposeGrid T)) := by
  conv_lhs => rw [← transposeGrid_transposeGrid T]
  exact foldl_commute_weno transposeGrid _ _
    (fun x k ↦ by rw [wenoUpdateSingleRow_eq_transpose, transposeGrid_transposeGrid])
    L (transposeGrid T)

/-- Transpose duality between `wenoRowForwardSweep` and `wenoColForwardSweep`. -/
theorem wenoRowForwardSweep_eq_transpose (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) :
    wenoRowForwardSweep D H HvGrid αx αy Δx Δy f hM hN T =
      transposeGrid (wenoColForwardSweep D.transpose (transposeHam H) (transposeHam HvGrid)
        αy αx Δy Δx (transposeGrid f) hN hM (transposeGrid T)) := by
  rw [wenoRowForwardSweep, wenoColForwardSweep, foldl_wenoUpdateSingleRow_eq_transpose,
    applyOuterRowBoundaries_eq_transpose, transposeGrid_transposeGrid]

/-- Transpose duality between `wenoRowBackwardSweep` and `wenoColBackwardSweep`. -/
theorem wenoRowBackwardSweep_eq_transpose (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) :
    wenoRowBackwardSweep D H HvGrid αx αy Δx Δy f hM hN T =
      transposeGrid (wenoColBackwardSweep D.transpose (transposeHam H) (transposeHam HvGrid)
        αy αx Δy Δx (transposeGrid f) hN hM (transposeGrid T)) := by
  rw [wenoRowBackwardSweep, wenoColBackwardSweep, foldl_wenoUpdateSingleRow_eq_transpose,
    applyOuterRowBoundaries_eq_transpose, transposeGrid_transposeGrid]

/-- Transpose duality between `wenoAlg2RowSweepIter` and `wenoAlg1ColSweepIter`. -/
theorem wenoAlg2RowSweepIter_eq_transpose (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ) :
    wenoAlg2RowSweepIter D H HvGrid αx αy Δx Δy f hM hN T =
      transposeGrid (wenoAlg1ColSweepIter D.transpose (transposeHam H) (transposeHam HvGrid)
        αy αx Δy Δx (transposeGrid f) hN hM (transposeGrid T)) := by
  rw [wenoAlg2RowSweepIter, wenoAlg1ColSweepIter, wenoRowBackwardSweep_eq_transpose,
    wenoRowForwardSweep_eq_transpose, transposeGrid_transposeGrid]

/-- Linear $O(M N)$ Thomas solve flop bound for column-wise semi-implicit WENO–Newton sweeps. -/
theorem wenoAlg1FlopCount_le (M N : ℕ) : alg1FlopCount M N ≤ 16 * M * N := alg1FlopCount_le M N

/-- Linear $O(M N)$ Thomas solve flop bound for column-row semi-implicit WENO–Newton sweeps. -/
theorem wenoAlg3FlopCount_le (M N : ℕ) : alg3FlopCount M N ≤ 32 * M * N := alg3FlopCount_le M N

end SemiImplicitSweeps

section WenoSteadyState
variable {M N : ℕ} (D : WenoDerivDir M N) (H : Fin M → Fin N → ℝ → ℝ → ℝ)
  (αx αy Δx Δy : ℝ) (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M) (hN : 3 ≤ N) (T : Fin M → Fin N → ℝ)

/-- Discrete steady-state predicate for high-order WENO scheme: every interior node `(i, j)`
satisfies `wenoGridResidual2D D H αx αy Δx Δy T f i j = 0`, and all four boundaries satisfy
outflow extrapolation. -/
def IsWenoDiscreteSteadyState : Prop :=
  (∀ (i : Fin M) (j : Fin N), 0 < i.1 → i.1 + 1 < M → 0 < j.1 → j.1 + 1 < N →
      wenoGridResidual2D D H αx αy Δx Δy T f i j = 0) ∧
    applyAllColBoundaryExtrap hM T = T ∧ applyAllRowBoundaryExtrap hN T = T

@[simp, grind =] theorem isWenoDiscreteSteadyState_iff :
    IsWenoDiscreteSteadyState D H αx αy Δx Δy f hM hN T ↔
      (∀ (i : Fin M) (j : Fin N), 0 < i.1 → i.1 + 1 < M → 0 < j.1 → j.1 + 1 < N →
          wenoGridResidual2D D H αx αy Δx Δy T f i j = 0) ∧
        applyAllColBoundaryExtrap hM T = T ∧ applyAllRowBoundaryExtrap hN T = T := Iff.rfl

theorem isWenoDiscreteSteadyState_transposeGrid_iff :
    IsWenoDiscreteSteadyState D.transpose (transposeHam H) αy αx Δy Δx (transposeGrid f) hN hM
        (transposeGrid T) ↔ IsWenoDiscreteSteadyState D H αx αy Δx Δy f hM hN T := by
  simp only [isWenoDiscreteSteadyState_iff, applyAllRowBoundaryExtrap_def,
    applyAllColBoundaryExtrap_def]
  constructor
  · rintro ⟨hres, h1, h2⟩
    refine ⟨fun i j hi0 hi1 hj0 hj1 ↦
      (wenoGridResidual2D_transposeGrid D H αx αy Δx Δy T f i j).trans
        (hres j i hj0 hj1 hi0 hi1), ?_, ?_⟩
    · simpa [transposeGrid_transposeGrid] using congrArg transposeGrid h2
    · exact congrArg transposeGrid h1
  · rintro ⟨hres, h1, h2⟩
    refine ⟨fun j i hj0 hj1 hi0 hi1 ↦
      (wenoGridResidual2D_transposeGrid D H αx αy Δx Δy T f i j).symm.trans
        (hres i j hi0 hi1 hj0 hj1), congrArg transposeGrid h2, ?_⟩
    · simpa [transposeGrid_transposeGrid] using congrArg transposeGrid h1

end WenoSteadyState

section WenoSteadyStateFixedPoints
variable {M N : ℕ}

private lemma applyColEndsExtrap_of_allCol {hM : 3 ≤ M} {T : Fin M → Fin N → ℝ}
    (hcolB : applyAllColBoundaryExtrap hM T = T) (j : Fin N) :
    applyColEndsExtrap hM T j = T := by
  ext i c; rw [applyColEndsExtrap_def]; dsimp only; split_ifs with hcj h0 hm
  · subst hcj
    rw [show i = ⟨0, by omega⟩ from Fin.ext h0, ← applyAllColBoundaryExtrap_top T hM c, hcolB]
  · subst hcj
    rw [show i = ⟨M - 1, by omega⟩ from Fin.ext hm, ← applyAllColBoundaryExtrap_bot T hM c, hcolB]
  · rfl
  · rfl

private lemma foldl_weno_self {α β : Type*} (step : α → β → α) (x : α) (L : List β)
    (hs : ∀ b ∈ L, step x b = x) : L.foldl step x = x := by
  induction L with
  | nil => rfl
  | cons b bs ih => rw [List.foldl_cons, hs b List.mem_cons_self, ih fun c hc ↦ hs c (.tail _ hc)]

private lemma wenoColSweep_foldl_eq_self {D : WenoDerivDir M N}
    {H : Fin M → Fin N → ℝ → ℝ → ℝ} {αx αy Δx Δy : ℝ} {f : Fin M → Fin N → ℝ}
    {hM : 3 ≤ M} {hN : 3 ≤ N} {T : Fin M → Fin N → ℝ}
    (hT : IsWenoDiscreteSteadyState D H αx αy Δx Δy f hM hN T)
    (HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (L : List (Fin (N - 2))) :
    applyOuterColBoundaries hN
      (L.foldl (wenoUpdateSingleColumn D H HuGrid αx αy Δx Δy f hM) T) = T := by
  rcases hT with ⟨hres, hcolB, hrowB⟩
  rw [foldl_weno_self _ T L (fun k _ ↦ ?_), applyOuterColBoundaries_eq_applyAllRowBoundaryExtrap,
    hrowB]
  have hzero : wenoColResidualVec D H αx αy Δx Δy f hM T k = 0 := by
    ext r; exact hres _ _ (Nat.succ_pos _) (by have := r.isLt; dsimp; omega)
      (Nat.succ_pos _) (by have := k.isLt; dsimp; omega)
  rw [wenoUpdateSingleColumn_def, hzero, colNewtonStep_zero, replaceColumn_extractColumn]
  exact applyColEndsExtrap_of_allCol hcolB _

/-- Every WENO discrete steady state `T` is fixed by `wenoAlg1ColSweepIter`. -/
theorem IsWenoDiscreteSteadyState.wenoAlg1ColSweepIter_eq {D : WenoDerivDir M N}
    {H : Fin M → Fin N → ℝ → ℝ → ℝ} {αx αy Δx Δy : ℝ} {f : Fin M → Fin N → ℝ}
    {hM : 3 ≤ M} {hN : 3 ≤ N} {T : Fin M → Fin N → ℝ}
    (hT : IsWenoDiscreteSteadyState D H αx αy Δx Δy f hM hN T)
    (HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ) :
    wenoAlg1ColSweepIter D H HuGrid αx αy Δx Δy f hM hN T = T := by
  rw [wenoAlg1ColSweepIter, wenoColForwardSweep, wenoColSweep_foldl_eq_self hT HuGrid,
    wenoColBackwardSweep, wenoColSweep_foldl_eq_self hT HuGrid]

/-- Every WENO discrete steady state `T` is fixed by `wenoAlg2RowSweepIter`. -/
theorem IsWenoDiscreteSteadyState.wenoAlg2RowSweepIter_eq {D : WenoDerivDir M N}
    {H : Fin M → Fin N → ℝ → ℝ → ℝ} {αx αy Δx Δy : ℝ} {f : Fin M → Fin N → ℝ}
    {hM : 3 ≤ M} {hN : 3 ≤ N} {T : Fin M → Fin N → ℝ}
    (hT : IsWenoDiscreteSteadyState D H αx αy Δx Δy f hM hN T)
    (HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ) :
    wenoAlg2RowSweepIter D H HvGrid αx αy Δx Δy f hM hN T = T := by
  rw [wenoAlg2RowSweepIter_eq_transpose,
    ((isWenoDiscreteSteadyState_transposeGrid_iff D H αx αy Δx Δy f hM hN T).mpr
      hT).wenoAlg1ColSweepIter_eq (transposeHam HvGrid), transposeGrid_transposeGrid]

/-- Every WENO discrete steady state `T` is fixed by `wenoAlg3ColRowSweepIter`. -/
theorem IsWenoDiscreteSteadyState.wenoAlg3ColRowSweepIter_eq {D : WenoDerivDir M N}
    {H : Fin M → Fin N → ℝ → ℝ → ℝ} {αx αy Δx Δy : ℝ} {f : Fin M → Fin N → ℝ}
    {hM : 3 ≤ M} {hN : 3 ≤ N} {T : Fin M → Fin N → ℝ}
    (hT : IsWenoDiscreteSteadyState D H αx αy Δx Δy f hM hN T)
    (HuGrid HvGrid : Fin M → Fin N → ℝ → ℝ → ℝ) :
    wenoAlg3ColRowSweepIter D H HuGrid HvGrid αx αy Δx Δy f hM hN T = T := by
  rw [wenoAlg3ColRowSweepIter, hT.wenoAlg1ColSweepIter_eq HuGrid, hT.wenoAlg2RowSweepIter_eq HvGrid]

private lemma foldl_wenoUpdateSingleColumn_apply_of_not_mem (D : WenoDerivDir M N)
    (H : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ) (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M)
    (HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ) (L : List (Fin (N - 2))) (T : Fin M → Fin N → ℝ)
    (i : Fin M) (k : Fin (N - 2)) (hk : k ∉ L) :
    L.foldl (wenoUpdateSingleColumn D H HuGrid αx αy Δx Δy f hM) T i ⟨k.1 + 1, by omega⟩ =
      T i ⟨k.1 + 1, by omega⟩ := by
  induction L generalizing T with
  | nil => rfl
  | cons k₀ ks ih =>
      rw [List.foldl_cons, ih _ (fun h ↦ hk (List.mem_cons_of_mem k₀ h))]
      exact wenoUpdateSingleColumn_apply_of_ne D H HuGrid αx αy Δx Δy f hM T k₀ i
        (Fin.ne_of_val_ne (by
          dsimp; exact Nat.succ_ne_succ_iff.mpr (Fin.val_ne_of_ne (fun h ↦ hk (h ▸ .head _)))))

private lemma foldl_wenoUpdateSingleColumn_eq_self_of_col_match (D : WenoDerivDir M N)
    (H : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ) (f : Fin M → Fin N → ℝ) (hM : 3 ≤ M)
    (HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ) :
    ∀ (L : List (Fin (N - 2))), L.Nodup → ∀ (T : Fin M → Fin N → ℝ),
      (∀ (i : Fin M) (k : Fin (N - 2)), k ∈ L →
        L.foldl (wenoUpdateSingleColumn D H HuGrid αx αy Δx Δy f hM) T i ⟨k.1 + 1, by omega⟩ =
          T i ⟨k.1 + 1, by omega⟩) →
      ∀ k ∈ L, wenoUpdateSingleColumn D H HuGrid αx αy Δx Δy f hM T k = T
  | [], _, _, _, _, hk => absurd hk List.not_mem_nil
  | k₀ :: ks, hnodup, T, hmatch, k, hk => by
      obtain ⟨hk₀_not_mem, hks_nodup⟩ := List.nodup_cons.mp hnodup
      have hT₁ : wenoUpdateSingleColumn D H HuGrid αx αy Δx Δy f hM T k₀ = T := by
        ext i col
        by_cases hcol : col = ⟨k₀.1 + 1, by omega⟩
        · subst hcol
          have h1 := hmatch i k₀ List.mem_cons_self
          rwa [List.foldl_cons, foldl_wenoUpdateSingleColumn_apply_of_not_mem D H αx αy Δx Δy f hM
            HuGrid ks _ i k₀ hk₀_not_mem] at h1
        · exact wenoUpdateSingleColumn_apply_of_ne D H HuGrid αx αy Δx Δy f hM T k₀ i hcol
      rcases List.mem_cons.mp hk with rfl | hks
      · exact hT₁
      · refine foldl_wenoUpdateSingleColumn_eq_self_of_col_match D H αx αy Δx Δy f hM HuGrid
          ks hks_nodup T (fun i c hc ↦ ?_) k hks
        have h1 := hmatch i c (List.mem_cons_of_mem k₀ hc); rwa [List.foldl_cons, hT₁] at h1

/-- Converse fixed-point characterization of `wenoColForwardSweep` under strict row diagonal
dominance of the semi-implicit Newton Jacobian: `wenoColForwardSweep ... T = T` iff all interior
high-order WENO residuals vanish and all outflow boundary conditions hold. -/
theorem wenoColForwardSweep_eq_self_iff {D : WenoDerivDir M N}
    {H HuGrid : Fin M → Fin N → ℝ → ℝ → ℝ} {αx αy Δx Δy : ℝ} {f : Fin M → Fin N → ℝ}
    {hM : 3 ≤ M} {hN : 3 ≤ N} {T : Fin M → Fin N → ℝ}
    (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hαy : 0 < αy)
    (hHu : ∀ (k : Fin (N - 2)) (r : Fin (M - 2)), |colSweepDerivU HuGrid Δx Δy T k r| ≤ αx) :
    wenoColForwardSweep D H HuGrid αx αy Δx Δy f hM hN T = T ↔
      (∀ (i : Fin M) (j : Fin N), 0 < i.1 → i.1 + 1 < M → 0 < j.1 → j.1 + 1 < N →
          wenoGridResidual2D D H αx αy Δx Δy T f i j = 0) ∧
        (∀ k : Fin (N - 2),
          T ⟨0, by omega⟩ ⟨k.1 + 1, by omega⟩ =
            boundaryExtrap (T ⟨1, by omega⟩ ⟨k.1 + 1, by omega⟩)
              (T ⟨2, by omega⟩ ⟨k.1 + 1, by omega⟩) ∧
          T ⟨M - 1, by omega⟩ ⟨k.1 + 1, by omega⟩ =
            boundaryExtrap (T ⟨M - 2, by omega⟩ ⟨k.1 + 1, by omega⟩)
              (T ⟨M - 3, by omega⟩ ⟨k.1 + 1, by omega⟩)) ∧
        applyAllRowBoundaryExtrap hN T = T := by
  refine ⟨fun h ↦ ?_, fun ⟨hres, hcolEnds, hrowB⟩ ↦ ?_⟩
  · have h' := h
    rw [wenoColForwardSweep, applyOuterColBoundaries_eq_applyAllRowBoundaryExtrap] at h'
    set S := (List.finRange (N - 2)).foldl
      (wenoUpdateSingleColumn D H HuGrid αx αy Δx Δy f hM) T
    have hmatch : ∀ (i : Fin M) (k : Fin (N - 2)), k ∈ List.finRange (N - 2) →
        S i ⟨k.1 + 1, by omega⟩ = T i ⟨k.1 + 1, by omega⟩ := fun i k _ ↦ by
      have hextr : extractRow (applyAllRowBoundaryExtrap hN S) i k = extractRow T i k := by rw [h']
      rwa [extractRow_applyAllRowBoundaryExtrap, extractRow_apply, extractRow_apply] at hextr
    have hsingle : ∀ k : Fin (N - 2),
        wenoUpdateSingleColumn D H HuGrid αx αy Δx Δy f hM T k = T := fun k ↦
      foldl_wenoUpdateSingleColumn_eq_self_of_col_match D H αx αy Δx Δy f hM HuGrid
        (List.finRange (N - 2)) (List.nodup_finRange (N - 2)) T hmatch k (List.mem_finRange k)
    have hS : S = T := foldl_weno_self _ T (List.finRange (N - 2)) fun k _ ↦ hsingle k
    have hcolRes : ∀ k : Fin (N - 2), wenoColResidualVec D H αx αy Δx Δy f hM T k = 0 := fun k ↦ by
      have hcol : extractColumn (wenoUpdateSingleColumn D H HuGrid αx αy Δx Δy f hM T k)
          ⟨k.1 + 1, by omega⟩ = extractColumn T ⟨k.1 + 1, by omega⟩ := by rw [hsingle k]
      rw [extractColumn_wenoUpdateSingleColumn_self] at hcol
      exact (colNewtonStep_eq_self_iff hM hΔx hΔy hαy (hHu k) _ _).mp hcol
    have hEnds : ∀ k : Fin (N - 2),
        T ⟨0, by omega⟩ ⟨k.1 + 1, by omega⟩ =
          boundaryExtrap (T ⟨1, by omega⟩ ⟨k.1 + 1, by omega⟩)
            (T ⟨2, by omega⟩ ⟨k.1 + 1, by omega⟩) ∧
        T ⟨M - 1, by omega⟩ ⟨k.1 + 1, by omega⟩ =
          boundaryExtrap (T ⟨M - 2, by omega⟩ ⟨k.1 + 1, by omega⟩)
            (T ⟨M - 3, by omega⟩ ⟨k.1 + 1, by omega⟩) := fun k ↦ by
      have h'k := hsingle k
      rw [wenoUpdateSingleColumn_def, hcolRes k, colNewtonStep_zero, replaceColumn_extractColumn]
        at h'k
      exact ⟨by conv_lhs => rw [← h'k]; exact applyColEndsExtrap_top T hM _,
        by conv_lhs => rw [← h'k]; exact applyColEndsExtrap_bot T hM _⟩
    refine ⟨fun i j hi0 hi1 hj0 hj1 ↦ ?_, hEnds, by rw [hS] at h'; exact h'⟩
    let r : Fin (M - 2) := ⟨i.1 - 1, by omega⟩
    let k : Fin (N - 2) := ⟨j.1 - 1, by omega⟩
    have hr := congrFun (hcolRes k) r
    change wenoGridResidual2D D H αx αy Δx Δy T f ⟨r.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ = 0 at hr
    have hiEq : (⟨r.1 + 1, by omega⟩ : Fin M) = i := Fin.ext (by dsimp [r]; omega)
    have hjEq : (⟨k.1 + 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp [k]; omega)
    rwa [hiEq, hjEq] at hr
  · rw [wenoColForwardSweep, foldl_weno_self _ T (List.finRange (N - 2)) (fun k _ ↦ ?_),
      applyOuterColBoundaries_eq_applyAllRowBoundaryExtrap, hrowB]
    have hzero : wenoColResidualVec D H αx αy Δx Δy f hM T k = 0 := by
      ext r; exact hres _ _ (Nat.succ_pos _) (by have := r.isLt; dsimp; omega)
        (Nat.succ_pos _) (by have := k.isLt; dsimp; omega)
    rw [wenoUpdateSingleColumn_def, hzero, colNewtonStep_zero, replaceColumn_extractColumn]
    ext i col; rw [applyColEndsExtrap_def]; dsimp only; split_ifs with hc h0 hm
    · subst hc; rw [show i = ⟨0, by omega⟩ from Fin.ext h0, (hcolEnds k).1]
    · subst hc; rw [show i = ⟨M - 1, by omega⟩ from Fin.ext hm, (hcolEnds k).2]
    · rfl
    · rfl

end WenoSteadyStateFixedPoints

end HighOrderSemiImplicit

/-! ### 3. Exact Fréchet Jacobian of Fifth-Order WENO5 Is Not Tridiagonal -/

section NonTridiagonalExactWeno5Jacobian

/-- Zero-clamped integer extension of `T : Fin 5 → ℝ` for defining the `Fin 9` column WENO5
linearized difference stencils around interior nodes `2..6`. -/
def extZero5 (T : Fin 5 → ℝ) (idx : ℤ) : ℝ :=
  if h : 0 ≤ idx ∧ idx < 5 then T ⟨idx.toNat, by omega⟩ else 0
lemma extZero5_def (T : Fin 5 → ℝ) (idx : ℤ) :
    extZero5 T idx = if h : 0 ≤ idx ∧ idx < 5 then T ⟨idx.toNat, by omega⟩ else 0 := rfl

private lemma extZero5_add (x y : Fin 5 → ℝ) (idx : ℤ) :
    extZero5 (x + y) idx = extZero5 x idx + extZero5 y idx := by
  simp only [extZero5]; split_ifs with h
  · rfl
  · ring

private lemma extZero5_smul (c : ℝ) (x : Fin 5 → ℝ) (idx : ℤ) :
    extZero5 (c • x) idx = c * extZero5 x idx := by
  simp only [extZero5]; split_ifs with h
  · rfl
  · ring

/-- Optimal fifth-order linear left-biased WENO5 grid operator along a `Fin 9` column (`Fin 5`
interior unknowns indexed at `2..6` surrounded by two ghost cells on each side, zero-clamped outside
`[0, 8]`) for scalar difference extraction at `Δx = 1`: evaluates `hjWeno5Linear` on the 5
forward differences around `r + 2` (`{T_{r-1}, ..., T_{r+4}}`). -/
noncomputable def linearWeno5ColXMinus (T : Fin 5 → ℝ) (r : Fin 5) : ℝ :=
  let p : ℤ := (r.1 : ℤ)
  NumericalAnalysis.hjWeno5Linear (fun s : Fin 5 ↦
    extZero5 T (p + (s.1 : ℤ) - 2) - extZero5 T (p + (s.1 : ℤ) - 3))

/-- Optimal fifth-order linear right-biased WENO5 grid operator on a `Fin 5` interior column. -/
noncomputable def linearWeno5ColXPlus (T : Fin 5 → ℝ) (r : Fin 5) : ℝ :=
  let p : ℤ := (r.1 : ℤ)
  NumericalAnalysis.hjWeno5Linear (fun s : Fin 5 ↦
    extZero5 T (p + 3 - (s.1 : ℤ)) - extZero5 T (p + 2 - (s.1 : ℤ)))

/-- Optimal fifth-order linear WENO5 Lax–Friedrichs column residual on `Fin 5 → ℝ` for the smooth
linearized Hamiltonian $H(u, v) = u + v$ with $\alpha^x = 2$, $\alpha^y = 2$, $\Delta x = 1$,
$\Delta y = 1$, $v^+ = v^- = 0$, $f = 0$: since $H(u, v) = u + v$, the exact residual
$F(T) = \frac{1 - \alpha^x}{2} u^+ + \frac{1 + \alpha^x}{2} u^-$ is linear in `T`. -/
noncomputable def linearWeno5ColResidualVec (αx : ℝ) (T : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun r ↦ lfNumHam (fun u v ↦ u + v) αx 2 (linearWeno5ColXPlus T r) (linearWeno5ColXMinus T r) 0 0

/-- Linear map `linearWeno5ColLM αx` underlying `linearWeno5ColResidualVec αx`. -/
noncomputable def linearWeno5ColLM (αx : ℝ) : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun := linearWeno5ColResidualVec αx
  map_add' := fun x y ↦ by
    ext r
    simp only [linearWeno5ColResidualVec, linearWeno5ColXPlus, linearWeno5ColXMinus,
      lfNumHam_apply, NumericalAnalysis.hjWeno5Linear_eq, extZero5_add, Pi.add_apply]
    ring
  map_smul' := fun c x ↦ by
    ext r
    simp only [linearWeno5ColResidualVec, linearWeno5ColXPlus, linearWeno5ColXMinus,
      lfNumHam_apply, NumericalAnalysis.hjWeno5Linear_eq, extZero5_smul, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

private noncomputable def linearWeno5ColCLM (αx : ℝ) : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  LinearMap.toContinuousLinearMap (linearWeno5ColLM αx)

/-- Matrix representation of the exact Fréchet derivative of `linearWeno5ColResidualVec αx`. -/
noncomputable def linearWeno5ColJacobian (αx : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin 5)) (Pi.basisFun ℝ (Fin 5)) (linearWeno5ColLM αx)

/-- Exact Fréchet differentiability of `linearWeno5ColResidualVec αx` with Jacobian
`linearWeno5ColJacobian αx`. -/
theorem hasFDerivAt_linearWeno5ColResidualVec (αx : ℝ) (T : Fin 5 → ℝ) :
    HasFDerivAt (linearWeno5ColResidualVec αx)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (linearWeno5ColJacobian αx))) T := by
  have hlin : LinearMap.toContinuousLinearMap (Matrix.toLin' (linearWeno5ColJacobian αx)) =
      linearWeno5ColCLM αx := by
    ext v r
    change (linearWeno5ColJacobian αx *ᵥ v) r = (linearWeno5ColLM αx) v r
    have hbasis : v = ∑ j : Fin 5, v j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hbasis, _root_.map_sum]
    rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, linearWeno5ColJacobian,
      LinearMap.toMatrix_apply, Pi.basisFun_apply]
    rfl
  rw [hlin]
  exact (linearWeno5ColCLM αx).hasFDerivAt

private lemma linearWeno5ColJacobian_two_zero (αx : ℝ) :
    linearWeno5ColJacobian αx 2 0 = (2 * αx + 3) / 20 := by
  rw [linearWeno5ColJacobian, LinearMap.toMatrix_apply, Pi.basisFun_apply]
  change linearWeno5ColResidualVec αx (Pi.single 0 (1 : ℝ)) 2 = (2 * αx + 3) / 20
  rw [linearWeno5ColResidualVec, lfNumHam_apply, linearWeno5ColXPlus, linearWeno5ColXMinus,
    NumericalAnalysis.hjWeno5Linear_eq, NumericalAnalysis.hjWeno5Linear_eq]
  have hp : extZero5 (Pi.single (0 : Fin 5) (1 : ℝ)) 2 = 0 ∧
      extZero5 (Pi.single (0 : Fin 5) (1 : ℝ)) 3 = 0 ∧
      extZero5 (Pi.single (0 : Fin 5) (1 : ℝ)) 4 = 0 ∧
      extZero5 (Pi.single (0 : Fin 5) (1 : ℝ)) 5 = 0 ∧
      extZero5 (Pi.single (0 : Fin 5) (1 : ℝ)) (-1) = 0 ∧
      extZero5 (Pi.single (0 : Fin 5) (1 : ℝ)) 0 = 1 ∧
      extZero5 (Pi.single (0 : Fin 5) (1 : ℝ)) 1 = 0 := by
    simp [extZero5]
  dsimp only [Fin.val_two]
  norm_num [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2]
  ring

/-- **Bandwidth obstruction for the exact high-order WENO Jacobian**: for any viscosity parameter
`αx ≠ -3 / 2` (and in particular under valid Lax–Friedrichs domination `1 < αx` for
`H(u, v) = u + v`), the exact Fréchet Jacobian `linearWeno5ColJacobian αx` of the fifth-order
linear WENO5 Lax–Friedrichs residual has nonzero entry `(2 * αx + 3) / 20` at `(2, 0)`, so
`¬ (linearWeno5ColJacobian αx).IsTridiagonal`. This substantiates keeping the first-order
tridiagonal Jacobian in the semi-implicit Newton
solver. -/
theorem not_isTridiagonal_linearWeno5ColJacobian {αx : ℝ} (hα : αx ≠ -3 / 2) :
    ¬ (linearWeno5ColJacobian αx).IsTridiagonal := by
  intro htri
  have hzero : linearWeno5ColJacobian αx 2 0 = 0 :=
    (Matrix.isTridiagonal_iff.mp htri) 2 0 (by decide)
  rw [linearWeno5ColJacobian_two_zero] at hzero
  have : 2 * αx + 3 = 0 := by linarith
  exact hα (by linarith)

/-- Concrete specialization under strict Lax–Friedrichs viscosity `αx = 2 > 1 = |∂H/∂u|` confirming
`linearWeno5ColJacobian 2 2 0 = 7 / 20 ≠ 0` and `¬ (linearWeno5ColJacobian 2).IsTridiagonal`. -/
theorem linearWeno5ColJacobian_two_not_tridiagonal :
    linearWeno5ColJacobian 2 2 0 = 7 / 20 ∧
      ¬ (linearWeno5ColJacobian 2).IsTridiagonal := by
  refine ⟨?_, not_isTridiagonal_linearWeno5ColJacobian (by norm_num)⟩
  rw [linearWeno5ColJacobian_two_zero]; norm_num

end NonTridiagonalExactWeno5Jacobian

/-! ### 4. Intended-Domain `generalizedEikonal2D` Non-Vacuity Witnesses -/

section Witnesses

private noncomputable def vShape11 (i : Fin 11) : ℝ :=
  if i.1 = 0 then 2 else (i.1 : ℝ)

private lemma vShape11_ne_zero {i : Fin 11} (hi : i.1 ≠ 0) : vShape11 i = (i.1 : ℝ) := by
  simp [vShape11, hi]

private lemma vShape11_col_extrap {a b c : ℝ} (ha : 0 ≤ a) :
    let T : Fin 11 → Fin 11 → ℝ := fun i j ↦ a * vShape11 i + b * vShape11 j + c
    applyAllColBoundaryExtrap (by omega : 3 ≤ 11) T = T := by
  intro T; ext i j
  rw [applyAllColBoundaryExtrap_def]; dsimp only; split_ifs with h0 hm
  · have hi0 : (i : Fin 11) = 0 := Fin.ext h0
    rw [hi0]
    simp only [T, vShape11, boundaryExtrap_apply, Fin.val_zero, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, Nat.cast_one, mul_one,
      Nat.cast_ofNat]
    rw [max_eq_right (by linarith)]
  · have hi10 : (i : Fin 11) = ⟨10, by omega⟩ := Fin.ext hm
    rw [hi10]
    simp only [T, vShape11, boundaryExtrap_apply,
      show (9 : ℕ) ≠ 0 by omega, show (8 : ℕ) ≠ 0 by omega, show (10 : ℕ) ≠ 0 by omega, ↓reduceIte]
    norm_num
    rw [max_eq_left (by linarith)]; ring
  · rfl

private lemma vShape11_row_extrap {a b c : ℝ} (hb : 0 ≤ b) :
    let T : Fin 11 → Fin 11 → ℝ := fun i j ↦ a * vShape11 i + b * vShape11 j + c
    applyAllRowBoundaryExtrap (by omega : 3 ≤ 11) T = T := by
  intro T
  rw [applyAllRowBoundaryExtrap_def, ← transposeGrid_transposeGrid T]
  have hTtr : transposeGrid T = fun row col ↦ b * vShape11 row + a * vShape11 col + c := by
    ext p q; simp only [T, transposeGrid_apply]; ring
  rw [hTtr]
  exact congrArg transposeGrid (vShape11_col_extrap hb)

/-- Concrete `11 × 11` intended-domain generalized Eikonal witness (`v ≡ (1/2, 1/4)`, `F ≡ 2`)
verifying exact affine differentiation by `gridWeno5XMinus`, `gridWeno7XMinus`, and
`gridWeno9XMinus`, exact zero high-order Lax–Friedrichs residual `weno5GridResidual2D = 0`,
`weno7GridResidual2D = 0`, and `weno9GridResidual2D = 0` at the center `(5, 5)`, Varah stability of
the semi-implicit Newton step, global WENO5 steady state & invariance of `wenoAlg1ColSweepIter`,
`wenoAlg2RowSweepIter`, and `wenoAlg3ColRowSweepIter` on the outflow-monotone extension, and the
exact non-tridiagonal Jacobian separation `linearWeno5ColJacobian 2 2 0 = 7 / 20`. -/
theorem highOrderWenoSchemes_generalizedEikonal_witness :
    let H : Fin 11 → Fin 11 → ℝ → ℝ → ℝ := fun _ _ ↦ generalizedEikonal2D (1 / 2) (1 / 4) 2
    let HuGrid : Fin 11 → Fin 11 → ℝ → ℝ → ℝ :=
      fun _ _ ↦ regEikonalDerivU ((10 : ℝ) ^ (-12 : ℤ)) (1 / 2) (1 / 4) 2
    let HvGrid : Fin 11 → Fin 11 → ℝ → ℝ → ℝ :=
      fun _ _ ↦ regEikonalDerivV ((10 : ℝ) ^ (-12 : ℤ)) (1 / 2) (1 / 4) 2
    let αx : ℝ := lfViscosityParam 2 (1 / 4)
    let αy : ℝ := lfViscosityParam 2 (1 / 8)
    let εW : ℝ := (10 : ℝ) ^ (-9 : ℤ)
    let T : Fin 11 → Fin 11 → ℝ := fun i j ↦ (3 / 5 : ℝ) * (i.1 : ℝ) + (4 / 5 : ℝ) * (j.1 : ℝ) + 1
    let Tsteady : Fin 11 → Fin 11 → ℝ :=
      fun i j ↦ (3 / 5 : ℝ) * (if i.1 = 0 then 2 else (i.1 : ℝ)) +
        (4 / 5 : ℝ) * (if j.1 = 0 then 2 else (j.1 : ℝ)) + 1
    let f : Fin 11 → Fin 11 → ℝ := fun _ _ ↦ 3 / 4
    let fSteady : Fin 11 → Fin 11 → ℝ :=
      fun i j ↦ weno5GridResidual2D H αx αy 1 1 Tsteady (fun _ _ ↦ 0) εW i j
    gridWeno5XMinus εW 1 T 5 5 = 3 / 5 ∧
      gridWeno7XMinus εW 1 T 5 5 = 3 / 5 ∧
      gridWeno9XMinus εW 1 T 5 5 = 3 / 5 ∧
      weno5GridResidual2D H αx αy 1 1 T f εW 5 5 = 0 ∧
      weno7GridResidual2D H αx αy 1 1 T f εW 5 5 = 0 ∧
      weno9GridResidual2D H αx αy 1 1 T f εW 5 5 = 0 ∧
      ‖extractColumn (wenoUpdateSingleColumn (weno5DerivDir 11 11 εW) H HuGrid αx αy 1 1 f
          (by omega) T 4) 5 - extractColumn T 5‖ ≤
        (1 / αy) * ‖wenoColResidualVec (weno5DerivDir 11 11 εW) H αx αy 1 1 f (by omega) T 4‖ ∧
      fSteady 5 5 = 3 / 4 ∧
      IsWenoDiscreteSteadyState (weno5DerivDir 11 11 εW) H αx αy 1 1 fSteady
        (by omega) (by omega) Tsteady ∧
      wenoAlg1ColSweepIter (weno5DerivDir 11 11 εW) H HuGrid αx αy 1 1 fSteady
        (by omega) (by omega) Tsteady = Tsteady ∧
      wenoAlg2RowSweepIter (weno5DerivDir 11 11 εW) H HvGrid αx αy 1 1 fSteady
        (by omega) (by omega) Tsteady = Tsteady ∧
      wenoAlg3ColRowSweepIter (weno5DerivDir 11 11 εW) H HuGrid HvGrid αx αy 1 1 fSteady
        (by omega) (by omega) Tsteady = Tsteady ∧
      linearWeno5ColJacobian 2 2 0 = 7 / 20 := by
  intro H HuGrid HvGrid αx αy εW T Tsteady f fSteady
  have hε : 0 < εW := by positivity
  have h5xm : gridWeno5XMinus εW 1 T 5 5 = 3 / 5 := by
    simpa [T, mul_one] using gridWeno5XMinus_add_affine_x (M := 11) (N := 11)
      hε one_ne_zero (3 / 5) (4 / 5) 1 5 (by omega) (by omega) 5
  have h7xm : gridWeno7XMinus εW 1 T 5 5 = 3 / 5 := by
    simpa [T, mul_one] using gridWeno7XMinus_affine (M := 11) (N := 11)
      hε one_ne_zero (3 / 5) (4 / 5) 1 5 (by omega) (by omega) 5
  have h9xm : gridWeno9XMinus εW 1 T 5 5 = 3 / 5 := by
    simpa [T, mul_one] using gridWeno9XMinus_affine (M := 11) (N := 11)
      hε one_ne_zero (3 / 5) (4 / 5) 1 5 (by omega) (by omega) 5
  have h5xp : gridWeno5XPlus εW 1 T 5 5 = 3 / 5 := by
    rw [gridWeno5XPlus_def]
    have hs : wenoGridStencilXPlus T 3 1 5 5 = fun _ ↦ 3 / 5 := by
      simpa [T, mul_one] using wenoGridStencilXPlus_affine (M := 11) (N := 11)
        (by omega : 1 ≤ 3) one_ne_zero (3 / 5) (4 / 5) 1 5 (by omega) (by omega) 5
    rw [hs]; exact NumericalAnalysis.hjWeno5Right_const hε (3 / 5)
  have h7xp : gridWeno7XPlus εW 1 T 5 5 = 3 / 5 := by
    rw [gridWeno7XPlus_def]
    have hs : wenoGridStencilXPlus T 4 1 5 5 = fun _ ↦ 3 / 5 := by
      simpa [T, mul_one] using wenoGridStencilXPlus_affine (M := 11) (N := 11)
        (by omega : 1 ≤ 4) one_ne_zero (3 / 5) (4 / 5) 1 5 (by omega) (by omega) 5
    rw [hs]; exact NumericalAnalysis.hjWeno7Right_const hε (3 / 5)
  have h9xp : gridWeno9XPlus εW 1 T 5 5 = 3 / 5 := by
    rw [gridWeno9XPlus_def]
    have hs : wenoGridStencilXPlus T 5 1 5 5 = fun _ ↦ 3 / 5 := by
      simpa [T, mul_one] using wenoGridStencilXPlus_affine (M := 11) (N := 11)
        (by omega : 1 ≤ 5) one_ne_zero (3 / 5) (4 / 5) 1 5 (by omega) (by omega) 5
    rw [hs]; exact NumericalAnalysis.hjWeno9Right_const hε (3 / 5)
  have hTtr : transposeGrid T = fun row col ↦ (4 / 5 : ℝ) * (row.1 : ℝ) * 1 +
      (3 / 5 : ℝ) * (col.1 : ℝ) + 1 := by
    ext i j; simp [T, transposeGrid_apply]; ring
  have h5ym : gridWeno5YMinus εW 1 T 5 5 = 4 / 5 := by
    rw [gridWeno5YMinus, gridWeno5XMinus_def, hTtr,
      wenoGridStencilXMinus_affine (by omega : 1 ≤ 3) one_ne_zero (4 / 5) (3 / 5) 1 5
        (by omega) (by omega) 5]
    exact NumericalAnalysis.hjWeno5Left_const hε (4 / 5)
  have h5yp : gridWeno5YPlus εW 1 T 5 5 = 4 / 5 := by
    rw [gridWeno5YPlus, gridWeno5XPlus_def, hTtr,
      wenoGridStencilXPlus_affine (by omega : 1 ≤ 3) one_ne_zero (4 / 5) (3 / 5) 1 5
        (by omega) (by omega) 5]
    exact NumericalAnalysis.hjWeno5Right_const hε (4 / 5)
  have h7ym : gridWeno7YMinus εW 1 T 5 5 = 4 / 5 := by
    rw [gridWeno7YMinus, gridWeno7XMinus_def, hTtr,
      wenoGridStencilXMinus_affine (by omega : 1 ≤ 4) one_ne_zero (4 / 5) (3 / 5) 1 5
        (by omega) (by omega) 5]
    exact NumericalAnalysis.hjWeno7Left_const hε (4 / 5)
  have h7yp : gridWeno7YPlus εW 1 T 5 5 = 4 / 5 := by
    rw [gridWeno7YPlus, gridWeno7XPlus_def, hTtr,
      wenoGridStencilXPlus_affine (by omega : 1 ≤ 4) one_ne_zero (4 / 5) (3 / 5) 1 5
        (by omega) (by omega) 5]
    exact NumericalAnalysis.hjWeno7Right_const hε (4 / 5)
  have h9ym : gridWeno9YMinus εW 1 T 5 5 = 4 / 5 := by
    rw [gridWeno9YMinus, gridWeno9XMinus_def, hTtr,
      wenoGridStencilXMinus_affine (by omega : 1 ≤ 5) one_ne_zero (4 / 5) (3 / 5) 1 5
        (by omega) (by omega) 5]
    exact NumericalAnalysis.hjWeno9Left_const hε (4 / 5)
  have h9yp : gridWeno9YPlus εW 1 T 5 5 = 4 / 5 := by
    rw [gridWeno9YPlus, gridWeno9XPlus_def, hTtr,
      wenoGridStencilXPlus_affine (by omega : 1 ≤ 5) one_ne_zero (4 / 5) (3 / 5) 1 5
        (by omega) (by omega) 5]
    exact NumericalAnalysis.hjWeno9Right_const hε (4 / 5)
  have hEik : lfNumHam (H 5 5) αx αy (3 / 5) (3 / 5) (4 / 5) (4 / 5) - f 5 5 = 0 := by
    rw [lfNumHam_consistent]; simp only [H, generalizedEikonal2D_apply, f]; norm_num
  have hHu : ∀ r : Fin (11 - 2), |colSweepDerivU HuGrid 1 1 T 4 r| ≤ αx := fun r ↦
    (abs_regEikonalDerivU_lt_lfViscosityParam (by positivity) (by norm_num : (1 : ℝ) < 2)
      (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2)).le
  have hαy : 0 < αy := by norm_num [αy, lfViscosityParam_apply]
  have hTst_def : Tsteady = fun i j ↦ (3 / 5 : ℝ) * vShape11 i + (4 / 5 : ℝ) * vShape11 j + 1 := rfl
  have hTst_eq : ∀ {i j : Fin 11}, i.1 ≠ 0 → j.1 ≠ 0 → Tsteady i j = T i j := fun {i j} hi hj ↦ by
    dsimp only [Tsteady, T]
    change (3 / 5 : ℝ) * vShape11 i + (4 / 5 : ℝ) * vShape11 j + 1 = _
    rw [vShape11_ne_zero hi, vShape11_ne_zero hj]
  have hWeno5SteadyCenter :
      weno5GridResidual2D H αx αy 1 1 Tsteady (fun _ _ ↦ 0) εW 5 5 =
        weno5GridResidual2D H αx αy 1 1 T (fun _ _ ↦ 0) εW 5 5 := by
    have hxmSt : wenoGridStencilXMinus Tsteady 3 1 5 5 = wenoGridStencilXMinus T 3 1 5 5 := by
      ext s
      rw [wenoGridStencilXMinus_interior _ (by omega) 1 5 (by omega) (by omega) 5 s,
        wenoGridStencilXMinus_interior _ (by omega) 1 5 (by omega) (by omega) 5 s]
      have hs := s.isLt
      rw [hTst_eq (by dsimp; omega) (by dsimp; omega),
        hTst_eq (by dsimp; omega) (by dsimp; omega)]
    have hxpSt : wenoGridStencilXPlus Tsteady 3 1 5 5 = wenoGridStencilXPlus T 3 1 5 5 := by
      ext s
      rw [wenoGridStencilXPlus_interior _ (by omega) 1 5 (by omega) (by omega) 5 s,
        wenoGridStencilXPlus_interior _ (by omega) 1 5 (by omega) (by omega) 5 s]
      have hs := s.isLt
      rw [hTst_eq (by dsimp; omega) (by dsimp; omega),
        hTst_eq (by dsimp; omega) (by dsimp; omega)]
    have hymSt : wenoGridStencilYMinus Tsteady 3 1 5 5 = wenoGridStencilYMinus T 3 1 5 5 := by
      ext s
      rw [wenoGridStencilYMinus_eq_transpose, wenoGridStencilYMinus_eq_transpose,
        wenoGridStencilXMinus_interior _ (by omega) 1 5 (by omega) (by omega) 5 s,
        wenoGridStencilXMinus_interior _ (by omega) 1 5 (by omega) (by omega) 5 s,
        transposeGrid_apply, transposeGrid_apply, transposeGrid_apply, transposeGrid_apply]
      have hs := s.isLt
      rw [hTst_eq (by dsimp; omega) (by dsimp; omega),
        hTst_eq (by dsimp; omega) (by dsimp; omega)]
    have hypSt : wenoGridStencilYPlus Tsteady 3 1 5 5 = wenoGridStencilYPlus T 3 1 5 5 := by
      ext s
      rw [wenoGridStencilYPlus_eq_transpose, wenoGridStencilYPlus_eq_transpose,
        wenoGridStencilXPlus_interior _ (by omega) 1 5 (by omega) (by omega) 5 s,
        wenoGridStencilXPlus_interior _ (by omega) 1 5 (by omega) (by omega) 5 s,
        transposeGrid_apply, transposeGrid_apply, transposeGrid_apply, transposeGrid_apply]
      have hs := s.isLt
      rw [hTst_eq (by dsimp; omega) (by dsimp; omega),
        hTst_eq (by dsimp; omega) (by dsimp; omega)]
    simp only [weno5GridResidual2D_def, wenoGridResidual2D_def, weno5DerivDir,
      gridWeno5XMinus_def, gridWeno5XPlus_def, gridWeno5YMinus, gridWeno5YPlus,
      ← wenoGridStencilYMinus_eq_transpose, ← wenoGridStencilYPlus_eq_transpose,
      hxmSt, hxpSt, hymSt, hypSt]
  have hf55 : fSteady 5 5 = 3 / 4 := by
    change weno5GridResidual2D H αx αy 1 1 Tsteady (fun _ _ ↦ 0) εW 5 5 = 3 / 4
    rw [hWeno5SteadyCenter]
    simp only [weno5GridResidual2D_def, wenoGridResidual2D_def, weno5DerivDir,
      h5xm, h5xp, h5ym, h5yp, sub_zero]
    rw [lfNumHam_consistent]; simp only [H, generalizedEikonal2D_apply]; norm_num
  have hSteady : IsWenoDiscreteSteadyState (weno5DerivDir 11 11 εW) H αx αy 1 1 fSteady
      (by omega) (by omega) Tsteady := by
    refine ⟨fun i j _ _ _ _ ↦ ?_,
      hTst_def ▸ vShape11_col_extrap (a := 3 / 5) (b := 4 / 5) (c := 1) (by norm_num),
      hTst_def ▸ vShape11_row_extrap (a := 3 / 5) (b := 4 / 5) (c := 1) (by norm_num)⟩
    simp only [wenoGridResidual2D_def, fSteady, weno5GridResidual2D_def,
      sub_zero, sub_self]
  refine ⟨h5xm, h7xm, h9xm, ?_, ?_, ?_, ?_, hf55, hSteady,
    hSteady.wenoAlg1ColSweepIter_eq HuGrid,
    hSteady.wenoAlg2RowSweepIter_eq HvGrid,
    hSteady.wenoAlg3ColRowSweepIter_eq HuGrid HvGrid,
    linearWeno5ColJacobian_two_not_tridiagonal.1⟩
  · simpa [weno5GridResidual2D_def, wenoGridResidual2D_def, weno5DerivDir, h5xm, h5xp, h5ym, h5yp]
      using hEik
  · simpa [weno7GridResidual2D_def, wenoGridResidual2D_def, weno7DerivDir, h7xm, h7xp, h7ym, h7yp]
      using hEik
  · simpa [weno9GridResidual2D_def, wenoGridResidual2D_def, weno9DerivDir, h9xm, h9xp, h9ym, h9yp]
      using hEik
  · exact norm_extractColumn_wenoUpdateSingleColumn_sub_le (weno5DerivDir 11 11 εW) H HuGrid f
      (by omega) one_pos one_pos hαy T 4 hHu

end Witnesses

end Papers.arxiv_2608_01304
