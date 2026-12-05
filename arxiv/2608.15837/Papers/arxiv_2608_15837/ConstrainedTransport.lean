module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zefeng Chen, Riccardo Demattè, Walter
   Boscheri, Stephen Millmore, "A Structure- and Pressure-Positivity-Preserving Semi-implicit
   IMEX Finite Volume Scheme for Ideal MHD at All Acoustic Mach and Alfvén Mach Numbers with
   Generic Equation of State", arXiv:2608.15837, https://arxiv.org/abs/2608.15837. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15837.Defs
public import Papers.arxiv_2608_15837.FluxSplitting
public import Papers.arxiv_2608_15837.SchemeDefs
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Tactic

/-!
# Constrained Transport Divergence-Free Enforcement (§3.6)

Formalization of the two constrained transport (CT) divergence-free magnetic field projections in
Section 3.6 (`chp:divfree_CT`, lines 1909–2249) of Chen, Demattè, Boscheri, and Millmore
(`arXiv:2608.15837`):

1. **Staggered Constrained Transport (`sec:CT-staggered`, lines 1953–2095)**:
   - Electric-field duality (`eq:CT-duality`, `eq:CT-Ecell`): `ctCellEz`, `y`-direction magnetic
     flux `fluxMagneticY`, and duality identities linking `ctCellEz` to `fluxMagnetic`,
     `fluxMagneticY`, and `fluxMagneticConserved`.
   - Gardiner–Stone corner electric field (`eq:CT-Ebar`, `eq:CT-grad`, `eq:CT-corner-E`):
     `staggeredCornerEzAvg`, one-sided midpoint gradients `staggeredGradEzXLeft`,
     `staggeredGradEzXRight`, `staggeredGradEzYBot`, `staggeredGradEzYTop`, `staggeredCornerEz`,
     simplified identity `staggeredCornerEz_eq_face_sub_cell`, and `staggeredCornerEz_const`.
   - Discrete Faraday induction law (`eq:CT-faraday`) and face-based divergence
     (`eq:CT-div-staggered`): `staggeredFaradayBx`, `staggeredFaradayBy`, `staggeredFaceDiv`,
     exact preservation `staggeredFaceDiv_faraday_eq`, zero-divergence preservation
     `staggeredFaceDiv_faraday_eq_zero`, and global telescoping `sum_staggeredFaceDiv_eq_zero`.
   - Cell-centered recovery (`eq:CT-average`) and Tóth cell-centered divergence (`eq:CT-div-toth`):
     `staggeredRecoverBx`, `staggeredRecoverBy`, `tothCellDiv`, exact averaging identity
     `tothCellDiv_recover_eq`, vanishing `tothCellDiv_recover_eq_zero`, Faraday invariance
     `tothCellDiv_faraday_eq`, and global sum `sum_tothCellDiv_eq_zero`.

2. **Unstaggered Constrained Transport (`sec:CT-unstaggered`, lines 2097–2249)**:
   - Upwind speed splitting (`eq:CT-wp-fluct`): `posSpeed`, `negSpeed`, `posSpeed_eq_max`,
     `negSpeed_eq_min`, `posSpeed_add_negSpeed`, `posSpeed_sub_negSpeed`.
   - Wave-propagation potential update (`eq:CT-wp`, `eq:CT-wp-fluct`): `interfaceVelX`,
     `interfaceVelY`, `minmodLimitedDiffX`, `minmodLimitedDiffY`, `wavePropFluctXPlus`,
     `wavePropFluctXMinus`, `wavePropFluctYPlus`, `wavePropFluctYMinus`, `wavePropCorrFluxX`,
     `wavePropCorrFluxY`, `unstaggeredPotentialUpdate`, constant preservation, zero-CFL /
     zero-velocity invariance, and gauge shift equivariance.
   - Discrete curl (`eq:CT-curl`, `eq:CT-reinit`) and wide-stencil divergence
     (`eq:CT-div-unstaggered`): `discreteCurlBx`, `discreteCurlBy`, `wideStencilDiv`,
     `wideStencilDiv_discreteCurl_eq_zero`, global sums `sum_discreteCurlBx_eq_zero` /
     `sum_discreteCurlBy_eq_zero`, and `2×2` / `3×3` non-vacuity and non-tautology witnesses.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2608_15837`.
-/

public section

namespace Papers.arxiv_2608_15837

open NumericalAnalysis.FiniteVolume

private lemma sum_shiftSuccX_eq (G : Grid2D) (f : G.CellIdx → ℝ) :
    ∑ c : G.CellIdx, f (shiftSucc G.nx_pos c.1, c.2) = ∑ c : G.CellIdx, f c :=
  Fintype.sum_bijective (fun c : G.CellIdx ↦ (shiftSucc G.nx_pos c.1, c.2))
    ((shiftSucc_bijective G.nx_pos).prodMap Function.bijective_id) _ _ (fun _ ↦ rfl)

private lemma sum_shiftPredX_eq (G : Grid2D) (f : G.CellIdx → ℝ) :
    ∑ c : G.CellIdx, f (shiftPred G.nx_pos c.1, c.2) = ∑ c : G.CellIdx, f c :=
  Fintype.sum_bijective (fun c : G.CellIdx ↦ (shiftPred G.nx_pos c.1, c.2))
    ((shiftPred_bijective G.nx_pos).prodMap Function.bijective_id) _ _ (fun _ ↦ rfl)

private lemma sum_shiftSuccY_eq (G : Grid2D) (f : G.CellIdx → ℝ) :
    ∑ c : G.CellIdx, f (c.1, shiftSucc G.ny_pos c.2) = ∑ c : G.CellIdx, f c :=
  Fintype.sum_bijective (fun c : G.CellIdx ↦ (c.1, shiftSucc G.ny_pos c.2))
    (Function.bijective_id.prodMap (shiftSucc_bijective G.ny_pos)) _ _ (fun _ ↦ rfl)

private lemma sum_shiftPredY_eq (G : Grid2D) (f : G.CellIdx → ℝ) :
    ∑ c : G.CellIdx, f (c.1, shiftPred G.ny_pos c.2) = ∑ c : G.CellIdx, f c :=
  Fintype.sum_bijective (fun c : G.CellIdx ↦ (c.1, shiftPred G.ny_pos c.2))
    (Function.bijective_id.prodMap (shiftPred_bijective G.ny_pos)) _ _ (fun _ ↦ rfl)

/-! ## 1. Staggered Constrained Transport (`sec:CT-staggered`) -/

section StaggeredCT

/-- Out-of-plane electric field component `E_z = v * Bx - u * By` from ideal Ohm's law
`E = -u × B` (`eq:CT-Ecell`). -/
def ctCellEz (u v Bx By : ℝ) : ℝ := v * Bx - u * By

theorem ctCellEz_def : ctCellEz = fun u v Bx By ↦ v * Bx - u * By := (rfl)

@[simp, grind =] theorem ctCellEz_apply (u v Bx By : ℝ) :
    ctCellEz u v Bx By = v * Bx - u * By := (rfl)

/-- Magnetic sub-system flux `G^B` in the `y`-direction for ideal MHD (`equ:discreteofB`). -/
noncomputable def fluxMagneticY (u v w Bx By Bz : ℝ) : Fin 8 → ℝ :=
  let bsq := Bx ^ 2 + By ^ 2 + Bz ^ 2
  let udotB := u * Bx + v * By + w * Bz
  ![0, -(By * Bx), (1 / 2 : ℝ) * bsq - By ^ 2, -(By * Bz),
    bsq * v - By * udotB, v * Bx - u * By, 0, v * Bz - w * By]

theorem fluxMagneticY_def :
    fluxMagneticY = fun u v w Bx By Bz ↦
      let bsq := Bx ^ 2 + By ^ 2 + Bz ^ 2
      let udotB := u * Bx + v * By + w * Bz
      ![0, -(By * Bx), (1 / 2 : ℝ) * bsq - By ^ 2, -(By * Bz),
        bsq * v - By * udotB, v * Bx - u * By, 0, v * Bz - w * By] := (rfl)

@[simp, grind =] theorem fluxMagneticY_apply (u v w Bx By Bz : ℝ) :
    fluxMagneticY u v w Bx By Bz =
      let bsq := Bx ^ 2 + By ^ 2 + Bz ^ 2
      let udotB := u * Bx + v * By + w * Bz
      ![0, -(By * Bx), (1 / 2 : ℝ) * bsq - By ^ 2, -(By * Bz),
        bsq * v - By * udotB, v * Bx - u * By, 0, v * Bz - w * By] := (rfl)

/-- Electric-field / `x`-flux duality (`eq:CT-duality`): `E_z = -F^B_{[B_y]}`. -/
theorem ctCellEz_eq_neg_fluxMagnetic_By (u v w Bx By Bz : ℝ) :
    -(fluxMagnetic u v w Bx By Bz 6) = v * Bx - u * By := by
  have h6 : fluxMagnetic u v w Bx By Bz 6 = u * By - v * Bx := by
    rw [fluxMagnetic_apply]
    rfl
  rw [h6]
  ring

/-- `ctCellEz` equals the negated `B_y`-row of `fluxMagnetic`. -/
theorem neg_fluxMagnetic_By_eq_ctCellEz (u v w Bx By Bz : ℝ) :
    -(fluxMagnetic u v w Bx By Bz 6) = ctCellEz u v Bx By := by
  rw [ctCellEz_eq_neg_fluxMagnetic_By, ctCellEz_apply]

/-- Electric-field / `y`-flux duality (`eq:CT-duality`): `E_z = +G^B_{[B_x]}`. -/
theorem ctCellEz_eq_fluxMagneticY_Bx (u v w Bx By Bz : ℝ) :
    fluxMagneticY u v w Bx By Bz 5 = ctCellEz u v Bx By := by
  rw [fluxMagneticY_apply, ctCellEz_apply]
  rfl

/-- Directional swap duality linking `y`-flux `B_x` row directly to `fluxMagnetic`. -/
theorem ctCellEz_eq_fluxMagnetic_swap (u v w Bx By Bz : ℝ) :
    fluxMagnetic v u w By Bx Bz 6 = ctCellEz u v Bx By := by
  rw [fluxMagnetic_apply, ctCellEz_apply]
  rfl

/-- Negated `B_y`-row of `fluxMagneticConserved` on conserved vectors `U : Fin 8 → ℝ`. -/
theorem ctCellEz_eq_neg_fluxMagneticConserved_By (U : Fin 8 → ℝ) :
    -(fluxMagneticConserved U 6) = (U 2 * U 5 - U 1 * U 6) / U 0 := by
  have h6 : fluxMagneticConserved U 6 = (U 1 * U 6 - U 2 * U 5) / U 0 := by
    rw [fluxMagneticConserved_apply]
    rfl
  rw [h6]
  ring

/-- Conserved-variable duality between `fluxMagneticConserved` and `ctCellEz` for `U 0 ≠ 0`. -/
theorem ctCellEz_div_eq_neg_fluxMagneticConserved_By {U : Fin 8 → ℝ} (hρ : U 0 ≠ 0) :
    -(fluxMagneticConserved U 6) = ctCellEz (U 1 / U 0) (U 2 / U 0) (U 5) (U 6) := by
  rw [ctCellEz_eq_neg_fluxMagneticConserved_By, ctCellEz_apply]
  field_simp [hρ]

/-- Arithmetic corner average `(Ē_z)_{i+1/2,j+1/2}` of adjacent face values (`eq:CT-Ebar`). -/
noncomputable def staggeredCornerEzAvg (G : Grid2D)
    (ezFaceX ezFaceY : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  (1 / 4 : ℝ) * (ezFaceX c + ezFaceX (c.1, shiftSucc G.ny_pos c.2) +
    ezFaceY c + ezFaceY (shiftSucc G.nx_pos c.1, c.2))

theorem staggeredCornerEzAvg_def (G : Grid2D) (ezFaceX ezFaceY : G.CellIdx → ℝ) :
    staggeredCornerEzAvg G ezFaceX ezFaceY = fun c ↦
      (1 / 4 : ℝ) * (ezFaceX c + ezFaceX (c.1, shiftSucc G.ny_pos c.2) +
        ezFaceY c + ezFaceY (shiftSucc G.nx_pos c.1, c.2)) := (rfl)

@[simp, grind =] theorem staggeredCornerEzAvg_apply (G : Grid2D)
    (ezFaceX ezFaceY : G.CellIdx → ℝ) (c : G.CellIdx) :
    staggeredCornerEzAvg G ezFaceX ezFaceY c =
      (1 / 4 : ℝ) * (ezFaceX c + ezFaceX (c.1, shiftSucc G.ny_pos c.2) +
        ezFaceY c + ezFaceY (shiftSucc G.nx_pos c.1, c.2)) := (rfl)

/-- Left one-sided midpoint `x`-gradient `(∂E_z/∂x)_{i+1/4,j+1/2}` (`eq:CT-grad`). -/
noncomputable def staggeredGradEzXLeft (G : Grid2D)
    (ezFaceX ezCell : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  let j1 := shiftSucc G.ny_pos c.2
  (1 / 2 : ℝ) * ((ezFaceX c - ezCell c) / (G.dx / 2) +
    (ezFaceX (c.1, j1) - ezCell (c.1, j1)) / (G.dx / 2))

theorem staggeredGradEzXLeft_def (G : Grid2D) (ezFaceX ezCell : G.CellIdx → ℝ) :
    staggeredGradEzXLeft G ezFaceX ezCell = fun c ↦
      let j1 := shiftSucc G.ny_pos c.2
      (1 / 2 : ℝ) * ((ezFaceX c - ezCell c) / (G.dx / 2) +
        (ezFaceX (c.1, j1) - ezCell (c.1, j1)) / (G.dx / 2)) := (rfl)

@[simp, grind =] theorem staggeredGradEzXLeft_apply (G : Grid2D)
    (ezFaceX ezCell : G.CellIdx → ℝ) (c : G.CellIdx) :
    staggeredGradEzXLeft G ezFaceX ezCell c =
      let j1 := shiftSucc G.ny_pos c.2
      (1 / 2 : ℝ) * ((ezFaceX c - ezCell c) / (G.dx / 2) +
        (ezFaceX (c.1, j1) - ezCell (c.1, j1)) / (G.dx / 2)) := (rfl)

/-- Right one-sided midpoint `x`-gradient `(∂E_z/∂x)_{i+3/4,j+1/2}` (`eq:CT-grad`). -/
noncomputable def staggeredGradEzXRight (G : Grid2D)
    (ezFaceX ezCell : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  let i1 := shiftSucc G.nx_pos c.1
  let j1 := shiftSucc G.ny_pos c.2
  (1 / 2 : ℝ) * ((ezCell (i1, c.2) - ezFaceX c) / (G.dx / 2) +
    (ezCell (i1, j1) - ezFaceX (c.1, j1)) / (G.dx / 2))

theorem staggeredGradEzXRight_def (G : Grid2D) (ezFaceX ezCell : G.CellIdx → ℝ) :
    staggeredGradEzXRight G ezFaceX ezCell = fun c ↦
      let i1 := shiftSucc G.nx_pos c.1
      let j1 := shiftSucc G.ny_pos c.2
      (1 / 2 : ℝ) * ((ezCell (i1, c.2) - ezFaceX c) / (G.dx / 2) +
        (ezCell (i1, j1) - ezFaceX (c.1, j1)) / (G.dx / 2)) := (rfl)

@[simp, grind =] theorem staggeredGradEzXRight_apply (G : Grid2D)
    (ezFaceX ezCell : G.CellIdx → ℝ) (c : G.CellIdx) :
    staggeredGradEzXRight G ezFaceX ezCell c =
      let i1 := shiftSucc G.nx_pos c.1
      let j1 := shiftSucc G.ny_pos c.2
      (1 / 2 : ℝ) * ((ezCell (i1, c.2) - ezFaceX c) / (G.dx / 2) +
        (ezCell (i1, j1) - ezFaceX (c.1, j1)) / (G.dx / 2)) := (rfl)

/-- Bottom one-sided midpoint `y`-gradient `(∂E_z/∂y)_{i+1/2,j+1/4}` (`eq:CT-grad`). -/
noncomputable def staggeredGradEzYBot (G : Grid2D)
    (ezFaceY ezCell : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  let i1 := shiftSucc G.nx_pos c.1
  (1 / 2 : ℝ) * ((ezFaceY c - ezCell c) / (G.dy / 2) +
    (ezFaceY (i1, c.2) - ezCell (i1, c.2)) / (G.dy / 2))

theorem staggeredGradEzYBot_def (G : Grid2D) (ezFaceY ezCell : G.CellIdx → ℝ) :
    staggeredGradEzYBot G ezFaceY ezCell = fun c ↦
      let i1 := shiftSucc G.nx_pos c.1
      (1 / 2 : ℝ) * ((ezFaceY c - ezCell c) / (G.dy / 2) +
        (ezFaceY (i1, c.2) - ezCell (i1, c.2)) / (G.dy / 2)) := (rfl)

@[simp, grind =] theorem staggeredGradEzYBot_apply (G : Grid2D)
    (ezFaceY ezCell : G.CellIdx → ℝ) (c : G.CellIdx) :
    staggeredGradEzYBot G ezFaceY ezCell c =
      let i1 := shiftSucc G.nx_pos c.1
      (1 / 2 : ℝ) * ((ezFaceY c - ezCell c) / (G.dy / 2) +
        (ezFaceY (i1, c.2) - ezCell (i1, c.2)) / (G.dy / 2)) := (rfl)

/-- Top one-sided midpoint `y`-gradient `(∂E_z/∂y)_{i+1/2,j+3/4}` (`eq:CT-grad`). -/
noncomputable def staggeredGradEzYTop (G : Grid2D)
    (ezFaceY ezCell : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  let i1 := shiftSucc G.nx_pos c.1
  let j1 := shiftSucc G.ny_pos c.2
  (1 / 2 : ℝ) * ((ezCell (c.1, j1) - ezFaceY c) / (G.dy / 2) +
    (ezCell (i1, j1) - ezFaceY (i1, c.2)) / (G.dy / 2))

theorem staggeredGradEzYTop_def (G : Grid2D) (ezFaceY ezCell : G.CellIdx → ℝ) :
    staggeredGradEzYTop G ezFaceY ezCell = fun c ↦
      let i1 := shiftSucc G.nx_pos c.1
      let j1 := shiftSucc G.ny_pos c.2
      (1 / 2 : ℝ) * ((ezCell (c.1, j1) - ezFaceY c) / (G.dy / 2) +
        (ezCell (i1, j1) - ezFaceY (i1, c.2)) / (G.dy / 2)) := (rfl)

@[simp, grind =] theorem staggeredGradEzYTop_apply (G : Grid2D)
    (ezFaceY ezCell : G.CellIdx → ℝ) (c : G.CellIdx) :
    staggeredGradEzYTop G ezFaceY ezCell c =
      let i1 := shiftSucc G.nx_pos c.1
      let j1 := shiftSucc G.ny_pos c.2
      (1 / 2 : ℝ) * ((ezCell (c.1, j1) - ezFaceY c) / (G.dy / 2) +
        (ezCell (i1, j1) - ezFaceY (i1, c.2)) / (G.dy / 2)) := (rfl)

/-- Gardiner–Stone gradient-corrected corner electric field `(E_z)_{i+1/2,j+1/2}`
(`eq:CT-corner-E`). -/
noncomputable def staggeredCornerEz (G : Grid2D)
    (ezFaceX ezFaceY ezCell : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  staggeredCornerEzAvg G ezFaceX ezFaceY c +
    (G.dx / 8) *
      (staggeredGradEzXLeft G ezFaceX ezCell c - staggeredGradEzXRight G ezFaceX ezCell c) +
    (G.dy / 8) *
      (staggeredGradEzYBot G ezFaceY ezCell c - staggeredGradEzYTop G ezFaceY ezCell c)

theorem staggeredCornerEz_def (G : Grid2D) (ezFaceX ezFaceY ezCell : G.CellIdx → ℝ) :
    staggeredCornerEz G ezFaceX ezFaceY ezCell = fun c ↦
      staggeredCornerEzAvg G ezFaceX ezFaceY c +
        (G.dx / 8) *
          (staggeredGradEzXLeft G ezFaceX ezCell c - staggeredGradEzXRight G ezFaceX ezCell c) +
        (G.dy / 8) *
          (staggeredGradEzYBot G ezFaceY ezCell c - staggeredGradEzYTop G ezFaceY ezCell c) := (rfl)

@[simp, grind =] theorem staggeredCornerEz_apply (G : Grid2D)
    (ezFaceX ezFaceY ezCell : G.CellIdx → ℝ) (c : G.CellIdx) :
    staggeredCornerEz G ezFaceX ezFaceY ezCell c =
      staggeredCornerEzAvg G ezFaceX ezFaceY c +
        (G.dx / 8) *
          (staggeredGradEzXLeft G ezFaceX ezCell c - staggeredGradEzXRight G ezFaceX ezCell c) +
        (G.dy / 8) *
          (staggeredGradEzYBot G ezFaceY ezCell c - staggeredGradEzYTop G ezFaceY ezCell c) := (rfl)

/-- Exact grid-spacing cancellation in `staggeredCornerEz`, yielding the Gardiner–Stone
face-minus-cell combination. -/
theorem staggeredCornerEz_eq_face_sub_cell (G : Grid2D)
    (ezFaceX ezFaceY ezCell : G.CellIdx → ℝ) (c : G.CellIdx) :
    staggeredCornerEz G ezFaceX ezFaceY ezCell c =
      (1 / 2 : ℝ) * (ezFaceX c + ezFaceX (c.1, shiftSucc G.ny_pos c.2) +
        ezFaceY c + ezFaceY (shiftSucc G.nx_pos c.1, c.2)) -
      (1 / 4 : ℝ) * (ezCell c + ezCell (shiftSucc G.nx_pos c.1, c.2) +
        ezCell (c.1, shiftSucc G.ny_pos c.2) +
        ezCell (shiftSucc G.nx_pos c.1, shiftSucc G.ny_pos c.2)) := by
  have hdx : G.dx ≠ 0 := G.dx_pos.ne'
  have hdy : G.dy ≠ 0 := G.dy_pos.ne'
  simp only [staggeredCornerEz_apply, staggeredCornerEzAvg_apply, staggeredGradEzXLeft_apply,
    staggeredGradEzXRight_apply, staggeredGradEzYBot_apply, staggeredGradEzYTop_apply]
  field_simp
  ring

/-- `staggeredCornerEzAvg` reproduces a constant field identically. -/
theorem staggeredCornerEzAvg_const (G : Grid2D) (e0 : ℝ) (c : G.CellIdx) :
    staggeredCornerEzAvg G (fun _ ↦ e0) (fun _ ↦ e0) c = e0 := by
  simp only [staggeredCornerEzAvg_apply]
  ring

/-- The Gardiner–Stone corner electric field `staggeredCornerEz` reduces identically to `e0`
on a uniform electric field. -/
theorem staggeredCornerEz_const (G : Grid2D) (e0 : ℝ) (c : G.CellIdx) :
    staggeredCornerEz G (fun _ ↦ e0) (fun _ ↦ e0) (fun _ ↦ e0) c = e0 := by
  rw [staggeredCornerEz_eq_face_sub_cell]
  ring

/-- Discrete Faraday induction update for staggered `x`-face field `(B_x)_{i+1/2,j}`
(`eq:CT-faraday`). -/
noncomputable def staggeredFaradayBx (G : Grid2D)
    (bxFace ezCorner : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  bxFace c - (G.dt / G.dy) * (ezCorner c - ezCorner (c.1, shiftPred G.ny_pos c.2))

theorem staggeredFaradayBx_def (G : Grid2D) (bxFace ezCorner : G.CellIdx → ℝ) :
    staggeredFaradayBx G bxFace ezCorner = fun c ↦
      bxFace c - (G.dt / G.dy) * (ezCorner c - ezCorner (c.1, shiftPred G.ny_pos c.2)) := (rfl)

@[simp, grind =] theorem staggeredFaradayBx_apply (G : Grid2D)
    (bxFace ezCorner : G.CellIdx → ℝ) (c : G.CellIdx) :
    staggeredFaradayBx G bxFace ezCorner c =
      bxFace c - (G.dt / G.dy) * (ezCorner c - ezCorner (c.1, shiftPred G.ny_pos c.2)) := (rfl)

/-- Discrete Faraday induction update for staggered `y`-face field `(B_y)_{i,j+1/2}`
(`eq:CT-faraday`). -/
noncomputable def staggeredFaradayBy (G : Grid2D)
    (byFace ezCorner : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  byFace c + (G.dt / G.dx) * (ezCorner c - ezCorner (shiftPred G.nx_pos c.1, c.2))

theorem staggeredFaradayBy_def (G : Grid2D) (byFace ezCorner : G.CellIdx → ℝ) :
    staggeredFaradayBy G byFace ezCorner = fun c ↦
      byFace c + (G.dt / G.dx) * (ezCorner c - ezCorner (shiftPred G.nx_pos c.1, c.2)) := (rfl)

@[simp, grind =] theorem staggeredFaradayBy_apply (G : Grid2D)
    (byFace ezCorner : G.CellIdx → ℝ) (c : G.CellIdx) :
    staggeredFaradayBy G byFace ezCorner c =
      byFace c + (G.dt / G.dx) * (ezCorner c - ezCorner (shiftPred G.nx_pos c.1, c.2)) := (rfl)

/-- Face-based discrete magnetic divergence `[∇·B]_{i,j}` on staggered face components
(`eq:CT-div-staggered`). -/
noncomputable def staggeredFaceDiv (G : Grid2D)
    (bxFace byFace : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  (bxFace c - bxFace (shiftPred G.nx_pos c.1, c.2)) / G.dx +
    (byFace c - byFace (c.1, shiftPred G.ny_pos c.2)) / G.dy

theorem staggeredFaceDiv_def (G : Grid2D) (bxFace byFace : G.CellIdx → ℝ) :
    staggeredFaceDiv G bxFace byFace = fun c ↦
      (bxFace c - bxFace (shiftPred G.nx_pos c.1, c.2)) / G.dx +
        (byFace c - byFace (c.1, shiftPred G.ny_pos c.2)) / G.dy := (rfl)

@[simp, grind =] theorem staggeredFaceDiv_apply (G : Grid2D)
    (bxFace byFace : G.CellIdx → ℝ) (c : G.CellIdx) :
    staggeredFaceDiv G bxFace byFace c =
      (bxFace c - bxFace (shiftPred G.nx_pos c.1, c.2)) / G.dx +
        (byFace c - byFace (c.1, shiftPred G.ny_pos c.2)) / G.dy := (rfl)

/-- Exact preservation of the face-based discrete divergence across any discrete Faraday update,
for an arbitrary corner electric field `ezCorner : G.CellIdx → ℝ`. -/
theorem staggeredFaceDiv_faraday_eq (G : Grid2D)
    (bxFace byFace ezCorner : G.CellIdx → ℝ) (c : G.CellIdx) :
    staggeredFaceDiv G (staggeredFaradayBx G bxFace ezCorner)
      (staggeredFaradayBy G byFace ezCorner) c =
      staggeredFaceDiv G bxFace byFace c := by
  have hdx : G.dx ≠ 0 := G.dx_pos.ne'
  have hdy : G.dy ≠ 0 := G.dy_pos.ne'
  simp only [staggeredFaceDiv_apply, staggeredFaradayBx_apply, staggeredFaradayBy_apply]
  field_simp
  ring

/-- Zero staggered face divergence is preserved identically by the discrete Faraday update. -/
theorem staggeredFaceDiv_faraday_eq_zero (G : Grid2D) {bxFace byFace : G.CellIdx → ℝ}
    (hdiv : ∀ c, staggeredFaceDiv G bxFace byFace c = 0)
    (ezCorner : G.CellIdx → ℝ) (c : G.CellIdx) :
    staggeredFaceDiv G (staggeredFaradayBx G bxFace ezCorner)
      (staggeredFaradayBy G byFace ezCorner) c = 0 := by
  rw [staggeredFaceDiv_faraday_eq, hdiv]

/-- Global sum of `staggeredFaceDiv` over all cells vanishes identically by telescoping. -/
theorem sum_staggeredFaceDiv_eq_zero (G : Grid2D) (bxFace byFace : G.CellIdx → ℝ) :
    ∑ c : G.CellIdx, staggeredFaceDiv G bxFace byFace c = 0 := by
  simp only [staggeredFaceDiv_apply, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_sub_distrib, sum_shiftPredX_eq, sum_shiftPredY_eq, sub_self, zero_div, add_zero]

/-- Cell-centered `x`-magnetic field recovered by averaging adjacent face values
(`eq:CT-average`). -/
noncomputable def staggeredRecoverBx (G : Grid2D) (bxFace : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  (1 / 2 : ℝ) * (bxFace (shiftPred G.nx_pos c.1, c.2) + bxFace c)

theorem staggeredRecoverBx_def (G : Grid2D) (bxFace : G.CellIdx → ℝ) :
    staggeredRecoverBx G bxFace = fun c ↦
      (1 / 2 : ℝ) * (bxFace (shiftPred G.nx_pos c.1, c.2) + bxFace c) := (rfl)

@[simp, grind =] theorem staggeredRecoverBx_apply (G : Grid2D)
    (bxFace : G.CellIdx → ℝ) (c : G.CellIdx) :
    staggeredRecoverBx G bxFace c =
      (1 / 2 : ℝ) * (bxFace (shiftPred G.nx_pos c.1, c.2) + bxFace c) := (rfl)

/-- Cell-centered `y`-magnetic field recovered by averaging adjacent face values
(`eq:CT-average`). -/
noncomputable def staggeredRecoverBy (G : Grid2D) (byFace : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  (1 / 2 : ℝ) * (byFace (c.1, shiftPred G.ny_pos c.2) + byFace c)

theorem staggeredRecoverBy_def (G : Grid2D) (byFace : G.CellIdx → ℝ) :
    staggeredRecoverBy G byFace = fun c ↦
      (1 / 2 : ℝ) * (byFace (c.1, shiftPred G.ny_pos c.2) + byFace c) := (rfl)

@[simp, grind =] theorem staggeredRecoverBy_apply (G : Grid2D)
    (byFace : G.CellIdx → ℝ) (c : G.CellIdx) :
    staggeredRecoverBy G byFace c =
      (1 / 2 : ℝ) * (byFace (c.1, shiftPred G.ny_pos c.2) + byFace c) := (rfl)

/-- Corner-centered Tóth discrete divergence `[∇·B]_{i+1/2,j+1/2}` on cell-centered magnetic
field components (`eq:CT-div-toth`). -/
noncomputable def tothCellDiv (G : Grid2D) (bxCell byCell : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  let i1 := shiftSucc G.nx_pos c.1
  let j1 := shiftSucc G.ny_pos c.2
  (bxCell (i1, c.2) + bxCell (i1, j1) - bxCell c - bxCell (c.1, j1)) / (2 * G.dx) +
    (byCell (c.1, j1) + byCell (i1, j1) - byCell c - byCell (i1, c.2)) / (2 * G.dy)

theorem tothCellDiv_def (G : Grid2D) (bxCell byCell : G.CellIdx → ℝ) :
    tothCellDiv G bxCell byCell = fun c ↦
      let i1 := shiftSucc G.nx_pos c.1
      let j1 := shiftSucc G.ny_pos c.2
      (bxCell (i1, c.2) + bxCell (i1, j1) - bxCell c - bxCell (c.1, j1)) / (2 * G.dx) +
        (byCell (c.1, j1) + byCell (i1, j1) - byCell c - byCell (i1, c.2)) / (2 * G.dy) := (rfl)

@[simp, grind =] theorem tothCellDiv_apply (G : Grid2D)
    (bxCell byCell : G.CellIdx → ℝ) (c : G.CellIdx) :
    tothCellDiv G bxCell byCell c =
      let i1 := shiftSucc G.nx_pos c.1
      let j1 := shiftSucc G.ny_pos c.2
      (bxCell (i1, c.2) + bxCell (i1, j1) - bxCell c - bxCell (c.1, j1)) / (2 * G.dx) +
        (byCell (c.1, j1) + byCell (i1, j1) - byCell c - byCell (i1, c.2)) / (2 * G.dy) := (rfl)

/-- Exact Tóth divergence identity: the corner cell-centered divergence of the face-averaged
recovered field equals the arithmetic mean of the four surrounding staggered face divergences. -/
theorem tothCellDiv_recover_eq (G : Grid2D) (bxFace byFace : G.CellIdx → ℝ) (i : Fin G.Nx)
    (j : Fin G.Ny) :
    tothCellDiv G (staggeredRecoverBx G bxFace) (staggeredRecoverBy G byFace) (i, j) =
      (1 / 4 : ℝ) *
        (staggeredFaceDiv G bxFace byFace (i, j) +
          staggeredFaceDiv G bxFace byFace (shiftSucc G.nx_pos i, j) +
          staggeredFaceDiv G bxFace byFace (i, shiftSucc G.ny_pos j) +
          staggeredFaceDiv G bxFace byFace (shiftSucc G.nx_pos i, shiftSucc G.ny_pos j)) := by
  have hdx : G.dx ≠ 0 := G.dx_pos.ne'
  have hdy : G.dy ≠ 0 := G.dy_pos.ne'
  simp only [tothCellDiv_apply, staggeredRecoverBx_apply, staggeredRecoverBy_apply,
    staggeredFaceDiv_apply, shiftPred_shiftSucc]
  field_simp
  ring

/-- Vanishing of the Tóth cell-centered divergence whenever the staggered face divergence vanishes
everywhere. -/
theorem tothCellDiv_recover_eq_zero (G : Grid2D) {bxFace byFace : G.CellIdx → ℝ}
    (hdiv : ∀ c', staggeredFaceDiv G bxFace byFace c' = 0) (c : G.CellIdx) :
    tothCellDiv G (staggeredRecoverBx G bxFace) (staggeredRecoverBy G byFace) c = 0 := by
  rw [tothCellDiv_recover_eq, hdiv, hdiv, hdiv, hdiv]
  ring

/-- Preservation of the Tóth cell-centered divergence across any discrete Faraday update. -/
theorem tothCellDiv_faraday_eq (G : Grid2D)
    (bxFace byFace ezCorner : G.CellIdx → ℝ) (c : G.CellIdx) :
    tothCellDiv G (staggeredRecoverBx G (staggeredFaradayBx G bxFace ezCorner))
      (staggeredRecoverBy G (staggeredFaradayBy G byFace ezCorner)) c =
      tothCellDiv G (staggeredRecoverBx G bxFace) (staggeredRecoverBy G byFace) c := by
  have hc : c = (c.1, c.2) := by ext <;> rfl
  rw [hc, tothCellDiv_recover_eq, tothCellDiv_recover_eq]
  simp only [staggeredFaceDiv_faraday_eq]

/-- Vanishing of the recovered Tóth cell-centered divergence after a discrete Faraday update from
divergence-free face data. -/
theorem tothCellDiv_faraday_eq_zero (G : Grid2D) {bxFace byFace : G.CellIdx → ℝ}
    (hdiv : ∀ c', staggeredFaceDiv G bxFace byFace c' = 0)
    (ezCorner : G.CellIdx → ℝ) (c : G.CellIdx) :
    tothCellDiv G (staggeredRecoverBx G (staggeredFaradayBx G bxFace ezCorner))
      (staggeredRecoverBy G (staggeredFaradayBy G byFace ezCorner)) c = 0 := by
  rw [tothCellDiv_faraday_eq, tothCellDiv_recover_eq_zero G hdiv]

/-- Global sum of `tothCellDiv` over all cells vanishes identically by telescoping. -/
theorem sum_tothCellDiv_eq_zero (G : Grid2D) (bxCell byCell : G.CellIdx → ℝ) :
    ∑ c : G.CellIdx, tothCellDiv G bxCell byCell c = 0 := by
  have hx1 := sum_shiftSuccX_eq G bxCell
  have hx2 := sum_shiftSuccX_eq G (fun c ↦ bxCell (c.1, shiftSucc G.ny_pos c.2))
  have hy1 := sum_shiftSuccY_eq G byCell
  have hy2 := sum_shiftSuccY_eq G (fun c ↦ byCell (shiftSucc G.nx_pos c.1, c.2))
  have hxs : ∑ c : G.CellIdx, bxCell (c.1, shiftSucc G.ny_pos c.2) =
      ∑ c : G.CellIdx, bxCell c := sum_shiftSuccY_eq G bxCell
  have hys : ∑ c : G.CellIdx, byCell (shiftSucc G.nx_pos c.1, c.2) =
      ∑ c : G.CellIdx, byCell c := sum_shiftSuccX_eq G byCell
  simp only [tothCellDiv_apply, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_sub_distrib]
  rw [hx1, hx2, hxs, hy1, hy2, hys]
  ring

end StaggeredCT

/-! ## 2. Unstaggered Constrained Transport (`sec:CT-unstaggered`) -/

section UnstaggeredCT

/-- Positive upwind velocity part `u^+ = (u + |u|) / 2` (`eq:CT-wp-fluct`). -/
noncomputable def posSpeed (u : ℝ) : ℝ := (u + |u|) / 2

theorem posSpeed_def : posSpeed = fun u ↦ (u + |u|) / 2 := (rfl)

@[simp, grind =] theorem posSpeed_apply (u : ℝ) : posSpeed u = (u + |u|) / 2 := (rfl)

/-- Negative upwind velocity part `u^- = (u - |u|) / 2` (`eq:CT-wp-fluct`). -/
noncomputable def negSpeed (u : ℝ) : ℝ := (u - |u|) / 2

theorem negSpeed_def : negSpeed = fun u ↦ (u - |u|) / 2 := (rfl)

@[simp, grind =] theorem negSpeed_apply (u : ℝ) : negSpeed u = (u - |u|) / 2 := (rfl)

/-- Equivalence `posSpeed u = max u 0`. -/
theorem posSpeed_eq_max (u : ℝ) : posSpeed u = max u 0 := by
  rw [posSpeed_apply]
  rcases le_total u 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h]
    ring
  · rw [abs_of_nonneg h, max_eq_left h]
    ring

/-- Equivalence `negSpeed u = min u 0`. -/
theorem negSpeed_eq_min (u : ℝ) : negSpeed u = min u 0 := by
  rw [negSpeed_apply]
  rcases le_total u 0 with h | h
  · rw [abs_of_nonpos h, min_eq_left h]
    ring
  · rw [abs_of_nonneg h, min_eq_right h]
    ring

/-- Speed decomposition identity `u^+ + u^- = u`. -/
theorem posSpeed_add_negSpeed (u : ℝ) : posSpeed u + negSpeed u = u := by
  rw [posSpeed_apply, negSpeed_apply]
  ring

/-- Absolute speed decomposition identity `u^+ - u^- = |u|`. -/
theorem posSpeed_sub_negSpeed (u : ℝ) : posSpeed u - negSpeed u = |u| := by
  rw [posSpeed_apply, negSpeed_apply]
  ring

/-- Nonnegativity of `posSpeed`. -/
theorem posSpeed_nonneg (u : ℝ) : 0 ≤ posSpeed u := by
  rw [posSpeed_eq_max]
  exact le_max_right u 0

/-- Nonpositivity of `negSpeed`. -/
theorem negSpeed_nonpos (u : ℝ) : negSpeed u ≤ 0 := by
  rw [negSpeed_eq_min]
  exact min_le_right u 0

@[grind =] theorem posSpeed_zero : posSpeed 0 = 0 := by simp [posSpeed_apply]

@[grind =] theorem negSpeed_zero : negSpeed 0 = 0 := by simp [negSpeed_apply]

/-- Interface `x`-velocity `u_{i+1/2,j} = (1/2) * (u_{i,j} + u_{i+1,j})` (`eq:CT-wp-fluct`). -/
noncomputable def interfaceVelX (G : Grid2D) (u : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  (1 / 2 : ℝ) * (u c + u (shiftSucc G.nx_pos c.1, c.2))

theorem interfaceVelX_def (G : Grid2D) (u : G.CellIdx → ℝ) :
    interfaceVelX G u = fun c ↦ (1 / 2 : ℝ) * (u c + u (shiftSucc G.nx_pos c.1, c.2)) := (rfl)

@[simp, grind =] theorem interfaceVelX_apply (G : Grid2D) (u : G.CellIdx → ℝ) (c : G.CellIdx) :
    interfaceVelX G u c = (1 / 2 : ℝ) * (u c + u (shiftSucc G.nx_pos c.1, c.2)) := (rfl)

/-- Interface `y`-velocity `v_{i,j+1/2} = (1/2) * (v_{i,j} + v_{i,j+1})` (`eq:CT-wp-fluct`). -/
noncomputable def interfaceVelY (G : Grid2D) (v : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  (1 / 2 : ℝ) * (v c + v (c.1, shiftSucc G.ny_pos c.2))

theorem interfaceVelY_def (G : Grid2D) (v : G.CellIdx → ℝ) :
    interfaceVelY G v = fun c ↦ (1 / 2 : ℝ) * (v c + v (c.1, shiftSucc G.ny_pos c.2)) := (rfl)

@[simp, grind =] theorem interfaceVelY_apply (G : Grid2D) (v : G.CellIdx → ℝ) (c : G.CellIdx) :
    interfaceVelY G v c = (1 / 2 : ℝ) * (v c + v (c.1, shiftSucc G.ny_pos c.2)) := (rfl)

/-- Upwind-selected TVD `minmod`-limited `x`-increment `\widetilde{ΔA}_{i+1/2,j}` across the
right `x`-interface (`eq:CT-wp-fluct`). -/
noncomputable def minmodLimitedDiffX (G : Grid2D)
    (uFace A : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  let iL := shiftPred G.nx_pos c.1
  let iR := shiftSucc G.nx_pos c.1
  let iRR := shiftSucc G.nx_pos iR
  let dC := A (iR, c.2) - A c
  let dUp := if 0 ≤ uFace c then A c - A (iL, c.2) else A (iRR, c.2) - A (iR, c.2)
  minmod dC dUp

theorem minmodLimitedDiffX_def (G : Grid2D) (uFace A : G.CellIdx → ℝ) :
    minmodLimitedDiffX G uFace A = fun c ↦
      let iL := shiftPred G.nx_pos c.1
      let iR := shiftSucc G.nx_pos c.1
      let iRR := shiftSucc G.nx_pos iR
      let dC := A (iR, c.2) - A c
      let dUp := if 0 ≤ uFace c then A c - A (iL, c.2) else A (iRR, c.2) - A (iR, c.2)
      minmod dC dUp := (rfl)

@[simp, grind =] theorem minmodLimitedDiffX_apply (G : Grid2D)
    (uFace A : G.CellIdx → ℝ) (c : G.CellIdx) :
    minmodLimitedDiffX G uFace A c =
      let iL := shiftPred G.nx_pos c.1
      let iR := shiftSucc G.nx_pos c.1
      let iRR := shiftSucc G.nx_pos iR
      let dC := A (iR, c.2) - A c
      let dUp := if 0 ≤ uFace c then A c - A (iL, c.2) else A (iRR, c.2) - A (iR, c.2)
      minmod dC dUp := (rfl)

/-- Upwind-selected TVD `minmod`-limited `y`-increment `\widetilde{ΔA}_{i,j+1/2}` across the
top `y`-interface (`eq:CT-wp-fluct`). -/
noncomputable def minmodLimitedDiffY (G : Grid2D)
    (vFace A : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  let jB := shiftPred G.ny_pos c.2
  let jT := shiftSucc G.ny_pos c.2
  let jTT := shiftSucc G.ny_pos jT
  let dC := A (c.1, jT) - A c
  let dUp := if 0 ≤ vFace c then A c - A (c.1, jB) else A (c.1, jTT) - A (c.1, jT)
  minmod dC dUp

theorem minmodLimitedDiffY_def (G : Grid2D) (vFace A : G.CellIdx → ℝ) :
    minmodLimitedDiffY G vFace A = fun c ↦
      let jB := shiftPred G.ny_pos c.2
      let jT := shiftSucc G.ny_pos c.2
      let jTT := shiftSucc G.ny_pos jT
      let dC := A (c.1, jT) - A c
      let dUp := if 0 ≤ vFace c then A c - A (c.1, jB) else A (c.1, jTT) - A (c.1, jT)
      minmod dC dUp := (rfl)

@[simp, grind =] theorem minmodLimitedDiffY_apply (G : Grid2D)
    (vFace A : G.CellIdx → ℝ) (c : G.CellIdx) :
    minmodLimitedDiffY G vFace A c =
      let jB := shiftPred G.ny_pos c.2
      let jT := shiftSucc G.ny_pos c.2
      let jTT := shiftSucc G.ny_pos jT
      let dC := A (c.1, jT) - A c
      let dUp := if 0 ≤ vFace c then A c - A (c.1, jB) else A (c.1, jTT) - A (c.1, jT)
      minmod dC dUp := (rfl)

theorem minmodLimitedDiffX_const (G : Grid2D) (uFace : G.CellIdx → ℝ)
    (a : ℝ) (c : G.CellIdx) :
    minmodLimitedDiffX G uFace (fun _ ↦ a) c = 0 := by
  simp only [minmodLimitedDiffX_apply, sub_self, minmod_zero_left]

theorem minmodLimitedDiffY_const (G : Grid2D) (vFace : G.CellIdx → ℝ)
    (a : ℝ) (c : G.CellIdx) :
    minmodLimitedDiffY G vFace (fun _ ↦ a) c = 0 := by
  simp only [minmodLimitedDiffY_apply, sub_self, minmod_zero_left]

/-- TVD contraction bound `|minmodLimitedDiffX| ≤ |A_{i+1,j} - A_{i,j}|`. -/
theorem abs_minmodLimitedDiffX_le (G : Grid2D) (uFace A : G.CellIdx → ℝ) (c : G.CellIdx) :
    |minmodLimitedDiffX G uFace A c| ≤ |A (shiftSucc G.nx_pos c.1, c.2) - A c| := by
  rw [minmodLimitedDiffX_apply]
  exact abs_minmod_le_left _ _

/-- TVD contraction bound `|minmodLimitedDiffY| ≤ |A_{i,j+1} - A_{i,j}|`. -/
theorem abs_minmodLimitedDiffY_le (G : Grid2D) (vFace A : G.CellIdx → ℝ) (c : G.CellIdx) :
    |minmodLimitedDiffY G vFace A c| ≤ |A (c.1, shiftSucc G.ny_pos c.2) - A c| := by
  rw [minmodLimitedDiffY_apply]
  exact abs_minmod_le_left _ _

/-- Right-going wave-propagation fluctuation `A^+ ΔA_{i+1/2,j}` (`eq:CT-wp-fluct`). -/
noncomputable def wavePropFluctXPlus (G : Grid2D)
    (uFace A : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  posSpeed (uFace c) * (A (shiftSucc G.nx_pos c.1, c.2) - A c)

theorem wavePropFluctXPlus_def (G : Grid2D) (uFace A : G.CellIdx → ℝ) :
    wavePropFluctXPlus G uFace A = fun c ↦
      posSpeed (uFace c) * (A (shiftSucc G.nx_pos c.1, c.2) - A c) := (rfl)

@[simp, grind =] theorem wavePropFluctXPlus_apply (G : Grid2D)
    (uFace A : G.CellIdx → ℝ) (c : G.CellIdx) :
    wavePropFluctXPlus G uFace A c =
      posSpeed (uFace c) * (A (shiftSucc G.nx_pos c.1, c.2) - A c) := (rfl)

/-- Left-going wave-propagation fluctuation `A^- ΔA_{i+1/2,j}` (`eq:CT-wp-fluct`). -/
noncomputable def wavePropFluctXMinus (G : Grid2D)
    (uFace A : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  negSpeed (uFace c) * (A (shiftSucc G.nx_pos c.1, c.2) - A c)

theorem wavePropFluctXMinus_def (G : Grid2D) (uFace A : G.CellIdx → ℝ) :
    wavePropFluctXMinus G uFace A = fun c ↦
      negSpeed (uFace c) * (A (shiftSucc G.nx_pos c.1, c.2) - A c) := (rfl)

@[simp, grind =] theorem wavePropFluctXMinus_apply (G : Grid2D)
    (uFace A : G.CellIdx → ℝ) (c : G.CellIdx) :
    wavePropFluctXMinus G uFace A c =
      negSpeed (uFace c) * (A (shiftSucc G.nx_pos c.1, c.2) - A c) := (rfl)

/-- Up-going wave-propagation fluctuation `B^+ ΔA_{i,j+1/2}` (`eq:CT-wp-fluct`). -/
noncomputable def wavePropFluctYPlus (G : Grid2D)
    (vFace A : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  posSpeed (vFace c) * (A (c.1, shiftSucc G.ny_pos c.2) - A c)

theorem wavePropFluctYPlus_def (G : Grid2D) (vFace A : G.CellIdx → ℝ) :
    wavePropFluctYPlus G vFace A = fun c ↦
      posSpeed (vFace c) * (A (c.1, shiftSucc G.ny_pos c.2) - A c) := (rfl)

@[simp, grind =] theorem wavePropFluctYPlus_apply (G : Grid2D)
    (vFace A : G.CellIdx → ℝ) (c : G.CellIdx) :
    wavePropFluctYPlus G vFace A c =
      posSpeed (vFace c) * (A (c.1, shiftSucc G.ny_pos c.2) - A c) := (rfl)

/-- Down-going wave-propagation fluctuation `B^- ΔA_{i,j+1/2}` (`eq:CT-wp-fluct`). -/
noncomputable def wavePropFluctYMinus (G : Grid2D)
    (vFace A : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  negSpeed (vFace c) * (A (c.1, shiftSucc G.ny_pos c.2) - A c)

theorem wavePropFluctYMinus_def (G : Grid2D) (vFace A : G.CellIdx → ℝ) :
    wavePropFluctYMinus G vFace A = fun c ↦
      negSpeed (vFace c) * (A (c.1, shiftSucc G.ny_pos c.2) - A c) := (rfl)

@[simp, grind =] theorem wavePropFluctYMinus_apply (G : Grid2D)
    (vFace A : G.CellIdx → ℝ) (c : G.CellIdx) :
    wavePropFluctYMinus G vFace A c =
      negSpeed (vFace c) * (A (c.1, shiftSucc G.ny_pos c.2) - A c) := (rfl)

/-- Fluctuation sum identity `A^+ ΔA + A^- ΔA = u_{i+1/2,j} (A_{i+1,j} - A_{i,j})`. -/
theorem wavePropFluctXPlus_add_minus (G : Grid2D) (uFace A : G.CellIdx → ℝ) (c : G.CellIdx) :
    wavePropFluctXPlus G uFace A c + wavePropFluctXMinus G uFace A c =
      uFace c * (A (shiftSucc G.nx_pos c.1, c.2) - A c) := by
  rw [wavePropFluctXPlus_apply, wavePropFluctXMinus_apply, ← add_mul, posSpeed_add_negSpeed]

/-- Fluctuation sum identity `B^+ ΔA + B^- ΔA = v_{i,j+1/2} (A_{i,j+1} - A_{i,j})`. -/
theorem wavePropFluctYPlus_add_minus (G : Grid2D) (vFace A : G.CellIdx → ℝ) (c : G.CellIdx) :
    wavePropFluctYPlus G vFace A c + wavePropFluctYMinus G vFace A c =
      vFace c * (A (c.1, shiftSucc G.ny_pos c.2) - A c) := by
  rw [wavePropFluctYPlus_apply, wavePropFluctYMinus_apply, ← add_mul, posSpeed_add_negSpeed]

/-- Limited second-order wave-propagation correction flux `F̃_{i+1/2,j}` (`eq:CT-wp-fluct`). -/
noncomputable def wavePropCorrFluxX (G : Grid2D)
    (uFace A : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  (1 / 2 : ℝ) * |uFace c| * (1 - (G.dt / G.dx) * |uFace c|) *
    minmodLimitedDiffX G uFace A c

theorem wavePropCorrFluxX_def (G : Grid2D) (uFace A : G.CellIdx → ℝ) :
    wavePropCorrFluxX G uFace A = fun c ↦
      (1 / 2 : ℝ) * |uFace c| * (1 - (G.dt / G.dx) * |uFace c|) *
        minmodLimitedDiffX G uFace A c := (rfl)

@[simp, grind =] theorem wavePropCorrFluxX_apply (G : Grid2D)
    (uFace A : G.CellIdx → ℝ) (c : G.CellIdx) :
    wavePropCorrFluxX G uFace A c =
      (1 / 2 : ℝ) * |uFace c| * (1 - (G.dt / G.dx) * |uFace c|) *
        minmodLimitedDiffX G uFace A c := (rfl)

/-- Limited second-order wave-propagation correction flux `G̃_{i,j+1/2}` (`eq:CT-wp-fluct`). -/
noncomputable def wavePropCorrFluxY (G : Grid2D)
    (vFace A : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  (1 / 2 : ℝ) * |vFace c| * (1 - (G.dt / G.dy) * |vFace c|) *
    minmodLimitedDiffY G vFace A c

theorem wavePropCorrFluxY_def (G : Grid2D) (vFace A : G.CellIdx → ℝ) :
    wavePropCorrFluxY G vFace A = fun c ↦
      (1 / 2 : ℝ) * |vFace c| * (1 - (G.dt / G.dy) * |vFace c|) *
        minmodLimitedDiffY G vFace A c := (rfl)

@[simp, grind =] theorem wavePropCorrFluxY_apply (G : Grid2D)
    (vFace A : G.CellIdx → ℝ) (c : G.CellIdx) :
    wavePropCorrFluxY G vFace A c =
      (1 / 2 : ℝ) * |vFace c| * (1 - (G.dt / G.dy) * |vFace c|) *
        minmodLimitedDiffY G vFace A c := (rfl)

/-- Vanishing of `wavePropCorrFluxX` at zero interface velocity. -/
theorem wavePropCorrFluxX_zero_vel (G : Grid2D) {uFace : G.CellIdx → ℝ} {c : G.CellIdx}
    (hu : uFace c = 0) (A : G.CellIdx → ℝ) :
    wavePropCorrFluxX G uFace A c = 0 := by
  simp [wavePropCorrFluxX_apply, hu]

/-- Vanishing of `wavePropCorrFluxY` at zero interface velocity. -/
theorem wavePropCorrFluxY_zero_vel (G : Grid2D) {vFace : G.CellIdx → ℝ} {c : G.CellIdx}
    (hv : vFace c = 0) (A : G.CellIdx → ℝ) :
    wavePropCorrFluxY G vFace A c = 0 := by
  simp [wavePropCorrFluxY_apply, hv]

/-- Vanishing of `wavePropCorrFluxX` at unit directional CFL `(Δt / Δx) |u_{i+1/2,j}| = 1`. -/
theorem wavePropCorrFluxX_unit_cfl (G : Grid2D) {uFace : G.CellIdx → ℝ} {c : G.CellIdx}
    (hcfl : (G.dt / G.dx) * |uFace c| = 1) (A : G.CellIdx → ℝ) :
    wavePropCorrFluxX G uFace A c = 0 := by
  simp [wavePropCorrFluxX_apply, hcfl]

/-- Vanishing of `wavePropCorrFluxY` at unit directional CFL `(Δt / Δy) |v_{i,j+1/2}| = 1`. -/
theorem wavePropCorrFluxY_unit_cfl (G : Grid2D) {vFace : G.CellIdx → ℝ} {c : G.CellIdx}
    (hcfl : (G.dt / G.dy) * |vFace c| = 1) (A : G.CellIdx → ℝ) :
    wavePropCorrFluxY G vFace A c = 0 := by
  simp [wavePropCorrFluxY_apply, hcfl]

/-- High-resolution wave-propagation update for the out-of-plane magnetic potential `A^{n+1}`
(`eq:CT-wp`). -/
noncomputable def unstaggeredPotentialUpdate (G : Grid2D)
    (u v A : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  let uFace := interfaceVelX G u
  let vFace := interfaceVelY G v
  let iL := shiftPred G.nx_pos c.1
  let jB := shiftPred G.ny_pos c.2
  A c -
    (G.dt / G.dx) *
      (wavePropFluctXPlus G uFace A (iL, c.2) + wavePropFluctXMinus G uFace A c +
        wavePropCorrFluxX G uFace A c - wavePropCorrFluxX G uFace A (iL, c.2)) -
    (G.dt / G.dy) *
      (wavePropFluctYPlus G vFace A (c.1, jB) + wavePropFluctYMinus G vFace A c +
        wavePropCorrFluxY G vFace A c - wavePropCorrFluxY G vFace A (c.1, jB))

theorem unstaggeredPotentialUpdate_def (G : Grid2D) (u v A : G.CellIdx → ℝ) :
    unstaggeredPotentialUpdate G u v A = fun c ↦
      let uFace := interfaceVelX G u
      let vFace := interfaceVelY G v
      let iL := shiftPred G.nx_pos c.1
      let jB := shiftPred G.ny_pos c.2
      A c -
        (G.dt / G.dx) *
          (wavePropFluctXPlus G uFace A (iL, c.2) + wavePropFluctXMinus G uFace A c +
            wavePropCorrFluxX G uFace A c - wavePropCorrFluxX G uFace A (iL, c.2)) -
        (G.dt / G.dy) *
          (wavePropFluctYPlus G vFace A (c.1, jB) + wavePropFluctYMinus G vFace A c +
            wavePropCorrFluxY G vFace A c - wavePropCorrFluxY G vFace A (c.1, jB)) := (rfl)

@[simp, grind =] theorem unstaggeredPotentialUpdate_apply (G : Grid2D)
    (u v A : G.CellIdx → ℝ) (c : G.CellIdx) :
    unstaggeredPotentialUpdate G u v A c =
      let uFace := interfaceVelX G u
      let vFace := interfaceVelY G v
      let iL := shiftPred G.nx_pos c.1
      let jB := shiftPred G.ny_pos c.2
      A c -
        (G.dt / G.dx) *
          (wavePropFluctXPlus G uFace A (iL, c.2) + wavePropFluctXMinus G uFace A c +
            wavePropCorrFluxX G uFace A c - wavePropCorrFluxX G uFace A (iL, c.2)) -
        (G.dt / G.dy) *
          (wavePropFluctYPlus G vFace A (c.1, jB) + wavePropFluctYMinus G vFace A c +
            wavePropCorrFluxY G vFace A c - wavePropCorrFluxY G vFace A (c.1, jB)) := (rfl)

/-- Constant magnetic potentials are preserved identically by `unstaggeredPotentialUpdate`. -/
theorem unstaggeredPotentialUpdate_const (G : Grid2D) (u v : G.CellIdx → ℝ) (a : ℝ)
    (c : G.CellIdx) :
    unstaggeredPotentialUpdate G u v (fun _ ↦ a) c = a := by
  simp only [unstaggeredPotentialUpdate_apply, wavePropFluctXPlus_apply,
    wavePropFluctXMinus_apply, wavePropFluctYPlus_apply, wavePropFluctYMinus_apply,
    wavePropCorrFluxX_apply, wavePropCorrFluxY_apply, minmodLimitedDiffX_const,
    minmodLimitedDiffY_const]
  ring

/-- Invariance of `unstaggeredPotentialUpdate` under zero velocity (`u = 0`, `v = 0`). -/
theorem unstaggeredPotentialUpdate_zero_vel (G : Grid2D) (A : G.CellIdx → ℝ) (c : G.CellIdx) :
    unstaggeredPotentialUpdate G (fun _ ↦ 0) (fun _ ↦ 0) A c = A c := by
  have hu0 : ∀ x, interfaceVelX G (fun _ ↦ 0) x = 0 := fun x ↦ by
    simp only [interfaceVelX_apply]
    ring
  have hv0 : ∀ x, interfaceVelY G (fun _ ↦ 0) x = 0 := fun x ↦ by
    simp only [interfaceVelY_apply]
    ring
  simp only [unstaggeredPotentialUpdate_apply, wavePropFluctXPlus_apply,
    wavePropFluctXMinus_apply, wavePropFluctYPlus_apply, wavePropFluctYMinus_apply,
    wavePropCorrFluxX_apply, wavePropCorrFluxY_apply, hu0, hv0, posSpeed_zero,
    negSpeed_zero, abs_zero]
  ring

/-- Invariance of `unstaggeredPotentialUpdate` when the local directional CFL numbers vanish on
adjacent interfaces. -/
theorem unstaggeredPotentialUpdate_eq_self_of_zero_cfl (G : Grid2D) {u v : G.CellIdx → ℝ}
    (A : G.CellIdx → ℝ) (c : G.CellIdx)
    (hxR : (G.dt / G.dx) * |interfaceVelX G u c| = 0)
    (hxL : (G.dt / G.dx) * |interfaceVelX G u (shiftPred G.nx_pos c.1, c.2)| = 0)
    (hyT : (G.dt / G.dy) * |interfaceVelY G v c| = 0)
    (hyB : (G.dt / G.dy) * |interfaceVelY G v (c.1, shiftPred G.ny_pos c.2)| = 0) :
    unstaggeredPotentialUpdate G u v A c = A c := by
  have hdt_dx : G.dt / G.dx ≠ 0 := (div_pos G.dt_pos G.dx_pos).ne'
  have hdt_dy : G.dt / G.dy ≠ 0 := (div_pos G.dt_pos G.dy_pos).ne'
  have huR : interfaceVelX G u c = 0 := abs_eq_zero.mp ((mul_eq_zero.mp hxR).resolve_left hdt_dx)
  have huL : interfaceVelX G u (shiftPred G.nx_pos c.1, c.2) = 0 :=
    abs_eq_zero.mp ((mul_eq_zero.mp hxL).resolve_left hdt_dx)
  have hvT : interfaceVelY G v c = 0 := abs_eq_zero.mp ((mul_eq_zero.mp hyT).resolve_left hdt_dy)
  have hvB : interfaceVelY G v (c.1, shiftPred G.ny_pos c.2) = 0 :=
    abs_eq_zero.mp ((mul_eq_zero.mp hyB).resolve_left hdt_dy)
  simp only [unstaggeredPotentialUpdate_apply, wavePropFluctXPlus_apply,
    wavePropFluctXMinus_apply, wavePropFluctYPlus_apply, wavePropFluctYMinus_apply,
    wavePropCorrFluxX_apply, wavePropCorrFluxY_apply, huR, huL, hvT, hvB, posSpeed_zero,
    negSpeed_zero, abs_zero]
  ring

/-- Gauge shift equivariance: adding a constant `a` to the potential `A` shifts
`unstaggeredPotentialUpdate` by `+ a`. -/
theorem unstaggeredPotentialUpdate_add_const (G : Grid2D) (u v A : G.CellIdx → ℝ) (a : ℝ)
    (c : G.CellIdx) :
    unstaggeredPotentialUpdate G u v (fun x ↦ A x + a) c =
      unstaggeredPotentialUpdate G u v A c + a := by
  have hdiffX : ∀ x, minmodLimitedDiffX G (interfaceVelX G u) (fun y ↦ A y + a) x =
      minmodLimitedDiffX G (interfaceVelX G u) A x := fun x ↦ by
    simp only [minmodLimitedDiffX_apply]
    split_ifs <;> congr 1 <;> ring
  have hdiffY : ∀ x, minmodLimitedDiffY G (interfaceVelY G v) (fun y ↦ A y + a) x =
      minmodLimitedDiffY G (interfaceVelY G v) A x := fun x ↦ by
    simp only [minmodLimitedDiffY_apply]
    split_ifs <;> congr 1 <;> ring
  simp only [unstaggeredPotentialUpdate_apply, wavePropFluctXPlus_apply,
    wavePropFluctXMinus_apply, wavePropFluctYPlus_apply, wavePropFluctYMinus_apply,
    wavePropCorrFluxX_apply, wavePropCorrFluxY_apply, hdiffX, hdiffY]
  ring

/-- Discrete curl `x`-component `(B_x)_{i,j} = (A_{i,j+1} - A_{i,j-1}) / (2 Δy)`
(`eq:CT-curl`, `eq:CT-reinit`). -/
noncomputable def discreteCurlBx (G : Grid2D) (A : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  (A (c.1, shiftSucc G.ny_pos c.2) - A (c.1, shiftPred G.ny_pos c.2)) / (2 * G.dy)

theorem discreteCurlBx_def (G : Grid2D) (A : G.CellIdx → ℝ) :
    discreteCurlBx G A = fun c ↦
      (A (c.1, shiftSucc G.ny_pos c.2) - A (c.1, shiftPred G.ny_pos c.2)) / (2 * G.dy) := (rfl)

@[simp, grind =] theorem discreteCurlBx_apply (G : Grid2D)
    (A : G.CellIdx → ℝ) (c : G.CellIdx) :
    discreteCurlBx G A c =
      (A (c.1, shiftSucc G.ny_pos c.2) - A (c.1, shiftPred G.ny_pos c.2)) / (2 * G.dy) := (rfl)

/-- Discrete curl `y`-component `(B_y)_{i,j} = -(A_{i+1,j} - A_{i-1,j}) / (2 Δx)`
(`eq:CT-curl`, `eq:CT-reinit`). -/
noncomputable def discreteCurlBy (G : Grid2D) (A : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  -((A (shiftSucc G.nx_pos c.1, c.2) - A (shiftPred G.nx_pos c.1, c.2)) / (2 * G.dx))

theorem discreteCurlBy_def (G : Grid2D) (A : G.CellIdx → ℝ) :
    discreteCurlBy G A = fun c ↦
      -((A (shiftSucc G.nx_pos c.1, c.2) - A (shiftPred G.nx_pos c.1, c.2)) / (2 * G.dx)) := (rfl)

@[simp, grind =] theorem discreteCurlBy_apply (G : Grid2D)
    (A : G.CellIdx → ℝ) (c : G.CellIdx) :
    discreteCurlBy G A c =
      -((A (shiftSucc G.nx_pos c.1, c.2) - A (shiftPred G.nx_pos c.1, c.2)) / (2 * G.dx)) := (rfl)

/-- Wide-stencil cell-centered discrete divergence `[∇·B]_{i,j}` (`eq:CT-div-unstaggered`). -/
noncomputable def wideStencilDiv (G : Grid2D)
    (bxCell byCell : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  (bxCell (shiftSucc G.nx_pos c.1, c.2) - bxCell (shiftPred G.nx_pos c.1, c.2)) / (2 * G.dx) +
    (byCell (c.1, shiftSucc G.ny_pos c.2) - byCell (c.1, shiftPred G.ny_pos c.2)) / (2 * G.dy)

theorem wideStencilDiv_def (G : Grid2D) (bxCell byCell : G.CellIdx → ℝ) :
    wideStencilDiv G bxCell byCell = fun c ↦
      (bxCell (shiftSucc G.nx_pos c.1, c.2) - bxCell (shiftPred G.nx_pos c.1, c.2)) /
        (2 * G.dx) +
      (byCell (c.1, shiftSucc G.ny_pos c.2) - byCell (c.1, shiftPred G.ny_pos c.2)) /
        (2 * G.dy) := (rfl)

@[simp, grind =] theorem wideStencilDiv_apply (G : Grid2D)
    (bxCell byCell : G.CellIdx → ℝ) (c : G.CellIdx) :
    wideStencilDiv G bxCell byCell c =
      (bxCell (shiftSucc G.nx_pos c.1, c.2) - bxCell (shiftPred G.nx_pos c.1, c.2)) /
        (2 * G.dx) +
      (byCell (c.1, shiftSucc G.ny_pos c.2) - byCell (c.1, shiftPred G.ny_pos c.2)) /
        (2 * G.dy) := (rfl)

/-- Exact wide-stencil divergence-free identity: for EVERY potential `A : G.CellIdx → ℝ` and EVERY
cell `c : G.CellIdx`, the discrete curl satisfies `wideStencilDiv = 0` identically. -/
theorem wideStencilDiv_discreteCurl_eq_zero (G : Grid2D) (A : G.CellIdx → ℝ) (c : G.CellIdx) :
    wideStencilDiv G (discreteCurlBx G A) (discreteCurlBy G A) c = 0 := by
  have hdx : G.dx ≠ 0 := G.dx_pos.ne'
  have hdy : G.dy ≠ 0 := G.dy_pos.ne'
  simp only [wideStencilDiv_apply, discreteCurlBx_apply, discreteCurlBy_apply]
  field_simp
  ring

/-- The discrete curl recovered from `unstaggeredPotentialUpdate` satisfies `wideStencilDiv = 0`
identically in every cell. -/
theorem wideStencilDiv_discreteCurl_update_eq_zero (G : Grid2D)
    (u v A : G.CellIdx → ℝ) (c : G.CellIdx) :
    wideStencilDiv G (discreteCurlBx G (unstaggeredPotentialUpdate G u v A))
      (discreteCurlBy G (unstaggeredPotentialUpdate G u v A)) c = 0 :=
  wideStencilDiv_discreteCurl_eq_zero G (unstaggeredPotentialUpdate G u v A) c

theorem discreteCurlBx_const (G : Grid2D) (a : ℝ) (c : G.CellIdx) :
    discreteCurlBx G (fun _ ↦ a) c = 0 := by
  simp [discreteCurlBx_apply]

theorem discreteCurlBy_const (G : Grid2D) (a : ℝ) (c : G.CellIdx) :
    discreteCurlBy G (fun _ ↦ a) c = 0 := by
  simp [discreteCurlBy_apply]

/-- Gauge invariance of `discreteCurlBx` under constant potential shifts. -/
theorem discreteCurlBx_add_const (G : Grid2D) (A : G.CellIdx → ℝ) (a : ℝ) (c : G.CellIdx) :
    discreteCurlBx G (fun x ↦ A x + a) c = discreteCurlBx G A c := by
  simp only [discreteCurlBx_apply]
  ring

/-- Gauge invariance of `discreteCurlBy` under constant potential shifts. -/
theorem discreteCurlBy_add_const (G : Grid2D) (A : G.CellIdx → ℝ) (a : ℝ) (c : G.CellIdx) :
    discreteCurlBy G (fun x ↦ A x + a) c = discreteCurlBy G A c := by
  simp only [discreteCurlBy_apply]
  ring

/-- Global sum of `discreteCurlBx` over all cells vanishes identically. -/
theorem sum_discreteCurlBx_eq_zero (G : Grid2D) (A : G.CellIdx → ℝ) :
    ∑ c : G.CellIdx, discreteCurlBx G A c = 0 := by
  simp only [discreteCurlBx_apply, ← Finset.sum_div, Finset.sum_sub_distrib,
    sum_shiftSuccY_eq, sum_shiftPredY_eq, sub_self, zero_div]

/-- Global sum of `discreteCurlBy` over all cells vanishes identically. -/
theorem sum_discreteCurlBy_eq_zero (G : Grid2D) (A : G.CellIdx → ℝ) :
    ∑ c : G.CellIdx, discreteCurlBy G A c = 0 := by
  simp only [discreteCurlBy_apply, Finset.sum_neg_distrib, ← Finset.sum_div,
    Finset.sum_sub_distrib, sum_shiftSuccX_eq, sum_shiftPredX_eq, sub_self, zero_div, neg_zero]

/-- Global sum of `wideStencilDiv` over all cells vanishes identically. -/
theorem sum_wideStencilDiv_eq_zero (G : Grid2D) (bxCell byCell : G.CellIdx → ℝ) :
    ∑ c : G.CellIdx, wideStencilDiv G bxCell byCell c = 0 := by
  simp only [wideStencilDiv_apply, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_sub_distrib, sum_shiftSuccX_eq, sum_shiftPredX_eq, sum_shiftSuccY_eq,
    sum_shiftPredY_eq, sub_self, zero_div, add_zero]

end UnstaggeredCT

/-! ## 3. Non-Degenerate `2×2` and `3×3` Sanity Witnesses -/

section SanityWitnesses

/-- Non-degenerate `2×2` staggered CT witness with nontrivial divergence-free face fields,
preserved face and Tóth divergences under a non-constant corner electric field, and a nontrivial
Faraday-evolved state. -/
theorem staggeredCT_witness_2x2 :
    ∃ (G : Grid2D) (bxFace byFace ezCorner : G.CellIdx → ℝ),
      G.Nx = 2 ∧ G.Ny = 2 ∧
      (∀ c, staggeredFaceDiv G bxFace byFace c = 0) ∧
      (∀ c, tothCellDiv G (staggeredRecoverBx G bxFace)
        (staggeredRecoverBy G byFace) c = 0) ∧
      (∀ c, staggeredFaceDiv G (staggeredFaradayBx G bxFace ezCorner)
        (staggeredFaradayBy G byFace ezCorner) c = 0) ∧
      (∀ c, tothCellDiv G (staggeredRecoverBx G (staggeredFaradayBx G bxFace ezCorner))
        (staggeredRecoverBy G (staggeredFaradayBy G byFace ezCorner)) c = 0) ∧
      staggeredFaradayBx G bxFace ezCorner (⟨0, G.nx_pos⟩, ⟨0, G.ny_pos⟩) ≠
        staggeredFaradayBx G bxFace ezCorner
          (⟨1 % G.Nx, Nat.mod_lt 1 G.nx_pos⟩, ⟨0, G.ny_pos⟩) := by
  let G : Grid2D :=
    { Nx := 2, Ny := 2, nx_pos := by norm_num, ny_pos := by norm_num,
      dx := 1, dy := 1, dt := 1 / 2,
      dx_pos := by norm_num, dy_pos := by norm_num, dt_pos := by norm_num,
      bc := .periodic }
  let bxFace : G.CellIdx → ℝ := fun c ↦
    if c.1.1 = 0 then (if c.2.1 = 0 then 1 else -1) else 0
  let byFace : G.CellIdx → ℝ := fun c ↦
    if c.2.1 = 0 then (if c.1.1 = 0 then -1 else 1) else 0
  let ezCorner : G.CellIdx → ℝ := fun c ↦ if c.1.1 = 0 ∧ c.2.1 = 0 then 1 else 0
  have hdiv : ∀ c, staggeredFaceDiv G bxFace byFace c = 0 := by
    intro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      (simp only [staggeredFaceDiv_apply, shiftPred_apply]
       dsimp only [G, bxFace, byFace]
       norm_num)
  refine ⟨G, bxFace, byFace, ezCorner, rfl, rfl, hdiv,
    tothCellDiv_recover_eq_zero G hdiv,
    staggeredFaceDiv_faraday_eq_zero G hdiv ezCorner,
    tothCellDiv_faraday_eq_zero G hdiv ezCorner, ?_⟩
  simp only [staggeredFaradayBx_apply, shiftPred_apply]
  dsimp only [G, bxFace, ezCorner]
  norm_num

/-- Non-tautology witness on a `2×2` grid: non-solenoidal face fields can have nonzero
`staggeredFaceDiv`. -/
theorem staggeredFaceDiv_nonzero_witness_2x2 :
    ∃ (G : Grid2D) (bxFace byFace : G.CellIdx → ℝ) (c : G.CellIdx),
      G.Nx = 2 ∧ G.Ny = 2 ∧ staggeredFaceDiv G bxFace byFace c ≠ 0 := by
  let G : Grid2D :=
    { Nx := 2, Ny := 2, nx_pos := by norm_num, ny_pos := by norm_num,
      dx := 1, dy := 1, dt := 1 / 2,
      dx_pos := by norm_num, dy_pos := by norm_num, dt_pos := by norm_num,
      bc := .periodic }
  let bxFace : G.CellIdx → ℝ := fun c ↦ if c.1.1 = 0 ∧ c.2.1 = 0 then 1 else 0
  let byFace : G.CellIdx → ℝ := fun _ ↦ 0
  refine ⟨G, bxFace, byFace, (⟨0, G.nx_pos⟩, ⟨0, G.ny_pos⟩), rfl, rfl, ?_⟩
  simp only [staggeredFaceDiv_apply, shiftPred_apply]
  dsimp only [G, bxFace, byFace]
  norm_num

/-- Non-degenerate `3×3` unstaggered CT witness showing a nontrivial magnetic potential whose
discrete curl has nonzero `B_x` and `B_y` components, zero wide-stencil divergence in all cells,
and zero global magnetic field sums. -/
theorem unstaggeredCurl_witness_3x3 :
    ∃ (G : Grid2D) (A : G.CellIdx → ℝ),
      G.Nx = 3 ∧ G.Ny = 3 ∧
      discreteCurlBx G A (⟨1 % G.Nx, Nat.mod_lt 1 G.nx_pos⟩, ⟨0, G.ny_pos⟩) ≠ 0 ∧
      discreteCurlBy G A (⟨0, G.nx_pos⟩, ⟨1 % G.Ny, Nat.mod_lt 1 G.ny_pos⟩) ≠ 0 ∧
      (∀ c, wideStencilDiv G (discreteCurlBx G A) (discreteCurlBy G A) c = 0) ∧
      ∑ c : G.CellIdx, discreteCurlBx G A c = 0 ∧
      ∑ c : G.CellIdx, discreteCurlBy G A c = 0 := by
  let G : Grid2D :=
    { Nx := 3, Ny := 3, nx_pos := by norm_num, ny_pos := by norm_num,
      dx := 1, dy := 1, dt := 1 / 2,
      dx_pos := by norm_num, dy_pos := by norm_num, dt_pos := by norm_num,
      bc := .periodic }
  let A : G.CellIdx → ℝ := fun c ↦ if c.1.1 = 1 ∧ c.2.1 = 1 then 1 else 0
  refine ⟨G, A, rfl, rfl, ?_, ?_,
    wideStencilDiv_discreteCurl_eq_zero G A,
    sum_discreteCurlBx_eq_zero G A,
    sum_discreteCurlBy_eq_zero G A⟩
  · simp only [discreteCurlBx_apply, shiftSucc_apply, shiftPred_apply]
    dsimp only [G, A]
    norm_num
  · simp only [discreteCurlBy_apply, shiftSucc_apply, shiftPred_apply]
    dsimp only [G, A]
    norm_num

/-- Non-tautology witness on a `3×3` grid: non-solenoidal cell-centered fields can have nonzero
`wideStencilDiv`. -/
theorem wideStencilDiv_nonzero_witness_3x3 :
    ∃ (G : Grid2D) (bxCell byCell : G.CellIdx → ℝ) (c : G.CellIdx),
      G.Nx = 3 ∧ G.Ny = 3 ∧ wideStencilDiv G bxCell byCell c ≠ 0 := by
  let G : Grid2D :=
    { Nx := 3, Ny := 3, nx_pos := by norm_num, ny_pos := by norm_num,
      dx := 1, dy := 1, dt := 1 / 2,
      dx_pos := by norm_num, dy_pos := by norm_num, dt_pos := by norm_num,
      bc := .periodic }
  let bxCell : G.CellIdx → ℝ := fun c ↦ if c.1.1 = 1 ∧ c.2.1 = 0 then 1 else 0
  let byCell : G.CellIdx → ℝ := fun _ ↦ 0
  refine ⟨G, bxCell, byCell, (⟨0, G.nx_pos⟩, ⟨0, G.ny_pos⟩), rfl, rfl, ?_⟩
  simp only [wideStencilDiv_apply, shiftSucc_apply, shiftPred_apply]
  dsimp only [G, bxCell, byCell]
  norm_num

end SanityWitnesses

end Papers.arxiv_2608_15837
