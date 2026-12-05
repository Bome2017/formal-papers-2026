module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyu Sun, Cheng Zhang, Frank Nijhoff, "On
   consistency around a $3 \times 3\times 3$ cube and Q3 analogue of the lattice Boussinesq
   equation", arXiv:2601.05565 (v1), https://arxiv.org/abs/2601.05565. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Field.CrossRatio
public import Papers.arxiv_2601_05565.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# lpKdV, Lattice KdV-Q3, and Discrete Gauge Construction

Formalization of Section 2.1 and the non-autonomous core of Section 2.2 of Sun, Zhang, and
Nijhoff (`arXiv:2601.05565v1`), covering the lattice potential KdV (`lpKdV`) equation, its
`2 × 2` Lax pair and 3D consistency, second-order scalar linear equations (`Remark 2.1`), and the
non-autonomous lattice KdV-Q3 equation `\eqref{eq:Q3d}` with its repaired face factor and 3D
consistency. Autonomous KdV-Q3, ABS Q3 `\eqref{eq:kdvq3abs}`, lattice Schwarzian KdV
`\eqref{eq:lskdv}`, the discrete gauge derivation, and Section 1/2 errata counterexamples live in
`Papers/arxiv_2601_05565/KdVQ3Gauge.lean`.

## Main declarations

* `lpKdVQuad`, `IsLpKdV2D`, `IsLpKdV`, `IsLpKdV3D`, `lpKdVStep`, `lpKdV_3d_consistency`:
  `lpKdV` quadrilateral relation and 3D consistency around an elementary cube.
* `kdvLaxMat`, `kdvLaxU`, `kdvLaxV`, `kdvLaxW`, `kdvLax_compatibility_iff`,
  `det_isKdvLaxSol3D`, `kdvVecLaxSol_iff_scalarLin`: `2 × 2` Lax matrices, determinant
  normalization, exact compatibility identity, and scalar second-order spectral equations.
* `kdvQ3Quad`, `kdvQ3Delta`, `kdvQ3FaceDelta`, `IsKdVQ3`, `kdvQ3Step`, `kdvQ3_3d_consistency`:
  non-autonomous KdV-Q3 equation with repaired face factor and its 3D consistency.

## Source correspondence

* `main.tex` (`arXiv:2601.05565v1`):
  - Eq. `\eqref{eq:H1}`–`\eqref{eq:normphi}` and Figure 2 (`fig:cac`): `lpKdVQuad`,
    `kdvLaxU`, `kdvLaxV`, `kdvLaxW`, `kdvLax_compatibility_iff`, `det_isKdvLaxSol3D`,
    `lpKdV_3d_consistency`
  - Remark 2.1 (, `\eqref{eq:scalarLin}`): `kdvVecLaxSol_iff_scalarLin`
  - Eq. `\eqref{eq:Q3d}` (Section 2.2, lines 462–468): `kdvQ3Delta`, `kdvQ3FaceDelta`,
    `kdvQ3_3d_consistency`
-/

public section

namespace Papers.arxiv_2601_05565

/-! ### Section 2.1: lpKdV equation, Lax pair, 3D consistency, and scalar equations -/

section LpKdV

variable {R K : Type*}

/-- Quadrilateral lattice potential KdV relation `(wt - wh) * (wth - w) = α^2 - β^2`. -/
def lpKdVQuad [CommRing R] (α β w wt wh wth : R) : Prop :=
  (wt - wh) * (wth - w) = α ^ 2 - β ^ 2

theorem lpKdVQuad_def [CommRing R] (α β w wt wh wth : R) :
    lpKdVQuad α β w wt wh wth = ((wt - wh) * (wth - w) = α ^ 2 - β ^ 2) := by
  rfl

@[simp]
theorem lpKdVQuad_iff [CommRing R] {α β w wt wh wth : R} :
    lpKdVQuad α β w wt wh wth ↔ (wt - wh) * (wth - w) = α ^ 2 - β ^ 2 := by
  rfl

/-- Lattice potential KdV equation on a 2D integer grid `ℤ × ℤ → R`. -/
def IsLpKdV2D [CommRing R] (α β : R) (w : ℤ × ℤ → R) : Prop :=
  ∀ n m : ℤ,
    lpKdVQuad α β (w (n, m)) (shift2N w (n, m)) (shift2M w (n, m))
      (shift2M (shift2N w) (n, m))

theorem isLpKdV2D_def [CommRing R] (α β : R) (w : ℤ × ℤ → R) :
    IsLpKdV2D α β w =
      ∀ n m : ℤ,
        lpKdVQuad α β (w (n, m)) (shift2N w (n, m)) (shift2M w (n, m))
          (shift2M (shift2N w) (n, m)) := by
  rfl

@[simp]
theorem isLpKdV2D_iff [CommRing R] {α β : R} {w : ℤ × ℤ → R} :
    IsLpKdV2D α β w ↔
      ∀ n m : ℤ,
        (w (n + 1, m) - w (n, m + 1)) * (w (n + 1, m + 1) - w (n, m)) = α ^ 2 - β ^ 2 := by
  simp [isLpKdV2D_def]

/-- Lattice potential KdV equation in the `(n, m)` planes of a 3D lattice `ℤ × ℤ × ℤ → R`. -/
def IsLpKdV [CommRing R] (α β : R) (w : ℤ × ℤ × ℤ → R) : Prop :=
  ∀ n m l : ℤ,
    lpKdVQuad α β (w (n, m, l)) (shiftN w (n, m, l)) (shiftM w (n, m, l))
      (shiftM (shiftN w) (n, m, l))

theorem isLpKdV_def [CommRing R] (α β : R) (w : ℤ × ℤ × ℤ → R) :
    IsLpKdV α β w =
      ∀ n m l : ℤ,
        lpKdVQuad α β (w (n, m, l)) (shiftN w (n, m, l)) (shiftM w (n, m, l))
          (shiftM (shiftN w) (n, m, l)) := by
  rfl

@[simp]
theorem isLpKdV_iff [CommRing R] {α β : R} {w : ℤ × ℤ × ℤ → R} :
    IsLpKdV α β w ↔
      ∀ n m l : ℤ,
        (w (n + 1, m, l) - w (n, m + 1, l)) * (w (n + 1, m + 1, l) - w (n, m, l)) =
          α ^ 2 - β ^ 2 := by
  simp [isLpKdV_def]

/-- Full 3D lattice potential KdV system across all three coordinate planes of `ℤ × ℤ × ℤ`. -/
def IsLpKdV3D [CommRing R] (α β γ : R) (w : ℤ × ℤ × ℤ → R) : Prop :=
  (∀ x, lpKdVQuad α β (w x) (shiftN w x) (shiftM w x) (shiftM (shiftN w) x)) ∧
    (∀ x, lpKdVQuad α γ (w x) (shiftN w x) (shiftL w x) (shiftL (shiftN w) x)) ∧
    (∀ x, lpKdVQuad β γ (w x) (shiftM w x) (shiftL w x) (shiftL (shiftM w) x))

theorem isLpKdV3D_def [CommRing R] (α β γ : R) (w : ℤ × ℤ × ℤ → R) :
    IsLpKdV3D α β γ w =
      ((∀ x, lpKdVQuad α β (w x) (shiftN w x) (shiftM w x) (shiftM (shiftN w) x)) ∧
        (∀ x, lpKdVQuad α γ (w x) (shiftN w x) (shiftL w x) (shiftL (shiftN w) x)) ∧
        (∀ x, lpKdVQuad β γ (w x) (shiftM w x) (shiftL w x) (shiftL (shiftM w) x))) := by
  rfl

@[simp]
theorem isLpKdV3D_iff [CommRing R] {α β γ : R} {w : ℤ × ℤ × ℤ → R} :
    IsLpKdV3D α β γ w ↔
      (∀ x, (shiftN w x - shiftM w x) * (shiftM (shiftN w) x - w x) = α ^ 2 - β ^ 2) ∧
        (∀ x, (shiftN w x - shiftL w x) * (shiftL (shiftN w) x - w x) = α ^ 2 - γ ^ 2) ∧
        (∀ x, (shiftM w x - shiftL w x) * (shiftL (shiftM w) x - w x) = β ^ 2 - γ ^ 2) := by
  simp [isLpKdV3D_def]

/-- Elementary `2 × 2` Lax matrix `U(α, p, w, ws)` for the `lpKdV` linear system. -/
def kdvLaxMat [CommRing R] (α p w ws : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![-ws, 1], ![p ^ 2 - α ^ 2 - w * ws, w]]

theorem kdvLaxMat_def [CommRing R] (α p w ws : R) :
    kdvLaxMat α p w ws = Matrix.of ![![-ws, 1], ![p ^ 2 - α ^ 2 - w * ws, w]] := by
  rfl

@[simp]
theorem kdvLaxMat_zero_zero [CommRing R] (α p w ws : R) : kdvLaxMat α p w ws 0 0 = -ws := by
  rfl

@[simp]
theorem kdvLaxMat_zero_one [CommRing R] (α p w ws : R) : kdvLaxMat α p w ws 0 1 = 1 := by
  rfl

@[simp]
theorem kdvLaxMat_one_zero [CommRing R] (α p w ws : R) :
    kdvLaxMat α p w ws 1 0 = p ^ 2 - α ^ 2 - w * ws := by
  rfl

@[simp]
theorem kdvLaxMat_one_one [CommRing R] (α p w ws : R) : kdvLaxMat α p w ws 1 1 = w := by
  rfl

/-- Determinant of `kdvLaxMat α p w ws` is `α ^ 2 - p ^ 2`, independent of `w` and `ws`. -/
@[simp]
theorem det_kdvLaxMat [CommRing R] (α p w ws : R) : (kdvLaxMat α p w ws).det = α ^ 2 - p ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [kdvLaxMat_zero_zero, kdvLaxMat_zero_one, kdvLaxMat_one_zero, kdvLaxMat_one_one]
  ring

/-- `n`-direction `2 × 2` Lax matrix `U_p` for a 3D lattice field `w`. -/
def kdvLaxU [CommRing R] (α p : R) (w : ℤ × ℤ × ℤ → R) (x : ℤ × ℤ × ℤ) :
    Matrix (Fin 2) (Fin 2) R :=
  kdvLaxMat α p (w x) (shiftN w x)

/-- `m`-direction `2 × 2` Lax matrix `V_p` for a 3D lattice field `w`. -/
def kdvLaxV [CommRing R] (β p : R) (w : ℤ × ℤ × ℤ → R) (x : ℤ × ℤ × ℤ) :
    Matrix (Fin 2) (Fin 2) R :=
  kdvLaxMat β p (w x) (shiftM w x)

/-- `ℓ`-direction `2 × 2` Lax matrix `W_p` for a 3D lattice field `w`. -/
def kdvLaxW [CommRing R] (γ p : R) (w : ℤ × ℤ × ℤ → R) (x : ℤ × ℤ × ℤ) :
    Matrix (Fin 2) (Fin 2) R :=
  kdvLaxMat γ p (w x) (shiftL w x)

theorem kdvLaxU_def [CommRing R] (α p : R) (w : ℤ × ℤ × ℤ → R) (x : ℤ × ℤ × ℤ) :
    kdvLaxU α p w x = kdvLaxMat α p (w x) (shiftN w x) := by
  rfl

theorem kdvLaxV_def [CommRing R] (β p : R) (w : ℤ × ℤ × ℤ → R) (x : ℤ × ℤ × ℤ) :
    kdvLaxV β p w x = kdvLaxMat β p (w x) (shiftM w x) := by
  rfl

theorem kdvLaxW_def [CommRing R] (γ p : R) (w : ℤ × ℤ × ℤ → R) (x : ℤ × ℤ × ℤ) :
    kdvLaxW γ p w x = kdvLaxMat γ p (w x) (shiftL w x) := by
  rfl

@[simp]
theorem kdvLaxU_apply [CommRing R] (α p : R) (w : ℤ × ℤ × ℤ → R) (x : ℤ × ℤ × ℤ) (i j : Fin 2) :
    kdvLaxU α p w x i j = kdvLaxMat α p (w x) (shiftN w x) i j := by
  rfl

@[simp]
theorem kdvLaxV_apply [CommRing R] (β p : R) (w : ℤ × ℤ × ℤ → R) (x : ℤ × ℤ × ℤ) (i j : Fin 2) :
    kdvLaxV β p w x i j = kdvLaxMat β p (w x) (shiftM w x) i j := by
  rfl

@[simp]
theorem kdvLaxW_apply [CommRing R] (γ p : R) (w : ℤ × ℤ × ℤ → R) (x : ℤ × ℤ × ℤ) (i j : Fin 2) :
    kdvLaxW γ p w x i j = kdvLaxMat γ p (w x) (shiftL w x) i j := by
  rfl

theorem det_kdvLaxU [CommRing R] (α p : R) (w : ℤ × ℤ × ℤ → R) (x : ℤ × ℤ × ℤ) :
    (kdvLaxU α p w x).det = α ^ 2 - p ^ 2 := by
  rw [kdvLaxU_def, det_kdvLaxMat]

theorem det_kdvLaxV [CommRing R] (β p : R) (w : ℤ × ℤ × ℤ → R) (x : ℤ × ℤ × ℤ) :
    (kdvLaxV β p w x).det = β ^ 2 - p ^ 2 := by
  rw [kdvLaxV_def, det_kdvLaxMat]

theorem det_kdvLaxW [CommRing R] (γ p : R) (w : ℤ × ℤ × ℤ → R) (x : ℤ × ℤ × ℤ) :
    (kdvLaxW γ p w x).det = γ ^ 2 - p ^ 2 := by
  rw [kdvLaxW_def, det_kdvLaxMat]

/-- Exact polynomial matrix identity for the `lpKdV` Lax compatibility condition. -/
theorem kdvLax_compatibility_matrix_sub [CommRing R] (α β p w wt wh wth : R) :
    kdvLaxMat β p wt wth * kdvLaxMat α p w wt -
        kdvLaxMat α p wh wth * kdvLaxMat β p w wh =
      ((wt - wh) * (wth - w) - (α ^ 2 - β ^ 2)) • Matrix.of ![![(1 : R), 0], ![wt + wh, -1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Exact compatibility equivalence: `Ṽ_p U_p = Û_p V_p` iff `lpKdVQuad` holds. -/
theorem kdvLax_compatibility_iff [CommRing R] (α β p w wt wh wth : R) :
    kdvLaxMat β p wt wth * kdvLaxMat α p w wt =
        kdvLaxMat α p wh wth * kdvLaxMat β p w wh ↔
      lpKdVQuad α β w wt wh wth := by
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0)
      (sub_eq_zero.mpr h)
    rw [kdvLax_compatibility_matrix_sub] at h00
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul,
      mul_one] at h00
    exact lpKdVQuad_iff.mpr (sub_eq_zero.mp h00)
  · intro h
    rw [lpKdVQuad_iff] at h
    apply sub_eq_zero.mp
    rw [kdvLax_compatibility_matrix_sub, sub_eq_zero.mpr h, zero_smul]

/-- Lattice-level Lax compatibility equivalence between `kdvLaxU`, `kdvLaxV`, and `IsLpKdV`. -/
theorem shiftN_kdvLaxV_mul_kdvLaxU_eq_iff [CommRing R] (α β p : R) (w : ℤ × ℤ × ℤ → R) :
    (∀ x, shiftN (kdvLaxV β p w) x * kdvLaxU α p w x =
        shiftM (kdvLaxU α p w) x * kdvLaxV β p w x) ↔
      IsLpKdV α β w := by
  constructor
  · intro h n m l
    have hx := h (n, m, l)
    rw [shiftN_apply, shiftM_apply, kdvLaxV_def, kdvLaxU_def, kdvLaxV_def, kdvLaxU_def,
      shiftM_apply, shiftN_apply] at hx
    have hc : kdvLaxMat β p (w (n + 1, m, l)) (w (n + 1, m + 1, l)) *
          kdvLaxMat α p (w (n, m, l)) (w (n + 1, m, l)) =
        kdvLaxMat α p (w (n, m + 1, l)) (w (n + 1, m + 1, l)) *
          kdvLaxMat β p (w (n, m, l)) (w (n, m + 1, l)) := by
      simpa [shiftN_apply, shiftM_apply] using hx
    rw [kdvLax_compatibility_iff] at hc
    simpa [shiftN_apply, shiftM_apply] using hc
  · intro h ⟨n, m, l⟩
    have hq := h n m l
    rw [shiftN_apply, shiftM_apply, kdvLaxV_def, kdvLaxU_def, kdvLaxV_def, kdvLaxU_def,
      shiftM_apply, shiftN_apply]
    simp only [shiftN_apply, shiftM_apply] at hq ⊢
    exact (kdvLax_compatibility_iff α β p (w (n, m, l)) (w (n + 1, m, l))
      (w (n, m + 1, l)) (w (n + 1, m + 1, l))).mpr hq

/-- 2D fundamental matrix linear system `Φ̃ = U_p Φ` and `Φ̂ = V_p Φ`. -/
def IsKdvLaxSol2D [CommRing R] (α β p : R) (w : ℤ × ℤ × ℤ → R)
    (Φ : ℤ × ℤ × ℤ → Matrix (Fin 2) (Fin 2) R) : Prop :=
  (∀ x, shiftN Φ x = kdvLaxU α p w x * Φ x) ∧ (∀ x, shiftM Φ x = kdvLaxV β p w x * Φ x)

theorem isKdvLaxSol2D_def [CommRing R] (α β p : R) (w : ℤ × ℤ × ℤ → R)
    (Φ : ℤ × ℤ × ℤ → Matrix (Fin 2) (Fin 2) R) :
    IsKdvLaxSol2D α β p w Φ =
      ((∀ x, shiftN Φ x = kdvLaxU α p w x * Φ x) ∧
        (∀ x, shiftM Φ x = kdvLaxV β p w x * Φ x)) := by
  rfl

@[simp]
theorem isKdvLaxSol2D_iff [CommRing R] {α β p : R} {w : ℤ × ℤ × ℤ → R}
    {Φ : ℤ × ℤ × ℤ → Matrix (Fin 2) (Fin 2) R} :
    IsKdvLaxSol2D α β p w Φ ↔
      (∀ x, shiftN Φ x = kdvLaxU α p w x * Φ x) ∧
        (∀ x, shiftM Φ x = kdvLaxV β p w x * Φ x) := by
  rfl

/-- 3D fundamental matrix linear system `Φ̃ = U_p Φ`, `Φ̂ = V_p Φ`, `Φ̄ = W_p Φ`. -/
def IsKdvLaxSol3D [CommRing R] (α β γ p : R) (w : ℤ × ℤ × ℤ → R)
    (Φ : ℤ × ℤ × ℤ → Matrix (Fin 2) (Fin 2) R) : Prop :=
  IsKdvLaxSol2D α β p w Φ ∧ (∀ x, shiftL Φ x = kdvLaxW γ p w x * Φ x)

theorem isKdvLaxSol3D_def [CommRing R] (α β γ p : R) (w : ℤ × ℤ × ℤ → R)
    (Φ : ℤ × ℤ × ℤ → Matrix (Fin 2) (Fin 2) R) :
    IsKdvLaxSol3D α β γ p w Φ =
      (IsKdvLaxSol2D α β p w Φ ∧ (∀ x, shiftL Φ x = kdvLaxW γ p w x * Φ x)) := by
  rfl

@[simp]
theorem isKdvLaxSol3D_iff [CommRing R] {α β γ p : R} {w : ℤ × ℤ × ℤ → R}
    {Φ : ℤ × ℤ × ℤ → Matrix (Fin 2) (Fin 2) R} :
    IsKdvLaxSol3D α β γ p w Φ ↔
      (∀ x, shiftN Φ x = kdvLaxU α p w x * Φ x) ∧
        (∀ x, shiftM Φ x = kdvLaxV β p w x * Φ x) ∧
        (∀ x, shiftL Φ x = kdvLaxW γ p w x * Φ x) := by
  simp [isKdvLaxSol3D_def, and_assoc]

/-- Compatibility of a nondegenerate fundamental matrix solution `Φ` forces `lpKdV`. -/
theorem lpKdVQuad_of_isKdvLaxSol2D [Field K] {α β p : K} {w : ℤ × ℤ × ℤ → K}
    {Φ : ℤ × ℤ × ℤ → Matrix (Fin 2) (Fin 2) K} (hΦ : IsKdvLaxSol2D α β p w Φ)
    (x : ℤ × ℤ × ℤ) (hdet : (Φ x).det ≠ 0) :
    lpKdVQuad α β (w x) (shiftN w x) (shiftM w x) (shiftM (shiftN w) x) := by
  rcases x with ⟨n, m, l⟩
  have h1 : shiftM (shiftN Φ) (n, m, l) =
      shiftM (kdvLaxU α p w) (n, m, l) * kdvLaxV β p w (n, m, l) * Φ (n, m, l) := by
    rw [shiftM_apply, hΦ.1 (n, m + 1, l), ← shiftM_apply (kdvLaxU α p w) n m l,
      ← shiftM_apply Φ n m l, hΦ.2 (n, m, l), Matrix.mul_assoc]
  have h2 : shiftN (shiftM Φ) (n, m, l) =
      shiftN (kdvLaxV β p w) (n, m, l) * kdvLaxU α p w (n, m, l) * Φ (n, m, l) := by
    rw [shiftN_apply, hΦ.2 (n + 1, m, l), ← shiftN_apply (kdvLaxV β p w) n m l,
      ← shiftN_apply Φ n m l, hΦ.1 (n, m, l), Matrix.mul_assoc]
  have hcomm : shiftM (shiftN Φ) (n, m, l) = shiftN (shiftM Φ) (n, m, l) := by
    rw [shiftN_shiftM]
  have heq : shiftN (kdvLaxV β p w) (n, m, l) * kdvLaxU α p w (n, m, l) * Φ (n, m, l) =
      shiftM (kdvLaxU α p w) (n, m, l) * kdvLaxV β p w (n, m, l) * Φ (n, m, l) :=
    h2.symm.trans (hcomm.symm.trans h1)
  have hinv : IsUnit (Φ (n, m, l)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hmat := hinv.mul_right_cancel heq
  rw [shiftN_apply, shiftM_apply, kdvLaxV_def, kdvLaxU_def, kdvLaxV_def, kdvLaxU_def,
    shiftM_apply, shiftN_apply] at hmat
  have hmat' : kdvLaxMat β p (w (n + 1, m, l)) (w (n + 1, m + 1, l)) *
        kdvLaxMat α p (w (n, m, l)) (w (n + 1, m, l)) =
      kdvLaxMat α p (w (n, m + 1, l)) (w (n + 1, m + 1, l)) *
        kdvLaxMat β p (w (n, m, l)) (w (n, m + 1, l)) := by
    simpa [shiftN_apply, shiftM_apply] using hmat
  rw [kdvLax_compatibility_iff] at hmat'
  simpa [shiftN_apply, shiftM_apply] using hmat'

private lemma zpow_step_lattice {K : Type*} [Field K] {f : ℤ → K} {r c : K}
    (hr : r ≠ 0) (hf0 : f 0 = c) (hf : ∀ k : ℤ, f (k + 1) = r * f k) (k : ℤ) :
    f k = r ^ k * c := by
  have hf_sub : ∀ j : ℤ, f (j - 1) = r⁻¹ * f j := by
    intro j
    have hj := hf (j - 1)
    rw [sub_add_cancel] at hj
    calc
      f (j - 1) = r⁻¹ * (r * f (j - 1)) := by rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]
      _ = r⁻¹ * f j := by rw [hj]
  induction k using Int.induction_on with
  | zero => simp [hf0]
  | succ k ih =>
    rw [hf (k : ℤ), ih]
    calc
      r * (r ^ (k : ℤ) * c) = (r ^ (k : ℤ) * r) * c := by ring
      _ = r ^ ((k : ℤ) + 1) * c := by rw [zpow_add_one₀ hr]
  | pred k ih =>
    have hsub : f (-(k : ℤ) - 1) = r⁻¹ * f (-(k : ℤ)) := hf_sub (-(k : ℤ))
    rw [hsub, ih]
    calc
      r⁻¹ * (r ^ (-(k : ℤ)) * c) = (r ^ (-(k : ℤ)) * r⁻¹) * c := by ring
      _ = r ^ (-(k : ℤ) - 1) * c := by rw [zpow_sub_one₀ hr]

/-- Determinant normalization for a 3D fundamental solution normalized by `det Φ (0, 0, 0) = 1`. -/
theorem det_isKdvLaxSol3D [Field K] {α β γ p : K} {w : ℤ × ℤ × ℤ → K}
    {Φ : ℤ × ℤ × ℤ → Matrix (Fin 2) (Fin 2) K} (hΦ : IsKdvLaxSol3D α β γ p w Φ)
    (h0 : (Φ (0, 0, 0)).det = 1) (ha : α ^ 2 - p ^ 2 ≠ 0) (hb : β ^ 2 - p ^ 2 ≠ 0)
    (hc : γ ^ 2 - p ^ 2 ≠ 0) (n m l : ℤ) :
    (Φ (n, m, l)).det = (α ^ 2 - p ^ 2) ^ n * (β ^ 2 - p ^ 2) ^ m * (γ ^ 2 - p ^ 2) ^ l := by
  have hn : ∀ n' : ℤ, (Φ (n', 0, 0)).det = (α ^ 2 - p ^ 2) ^ n' * 1 := by
    apply zpow_step_lattice ha h0
    intro k
    have h := congrArg Matrix.det (hΦ.1.1 (k, 0, 0))
    simpa [shiftN_apply, Matrix.det_mul, det_kdvLaxU] using h
  have hm : ∀ m' : ℤ, (Φ (n, m', 0)).det = (β ^ 2 - p ^ 2) ^ m' * (Φ (n, 0, 0)).det := by
    apply zpow_step_lattice hb rfl
    intro k
    have h := congrArg Matrix.det (hΦ.1.2 (n, k, 0))
    simpa [shiftM_apply, Matrix.det_mul, det_kdvLaxV] using h
  have hl : ∀ l' : ℤ, (Φ (n, m, l')).det = (γ ^ 2 - p ^ 2) ^ l' * (Φ (n, m, 0)).det := by
    apply zpow_step_lattice hc rfl
    intro k
    have h := congrArg Matrix.det (hΦ.2 (n, m, k))
    simpa [shiftL_apply, Matrix.det_mul, det_kdvLaxW] using h
  rw [hl l, hm m, hn n]
  ring

/-- Affine-linear `lpKdV` update solving for `wth` from `(w, wt, wh)`. -/
def lpKdVStep [Field K] (α β w wt wh : K) : K :=
  w + (α ^ 2 - β ^ 2) / (wt - wh)

theorem lpKdVStep_def [Field K] (α β w wt wh : K) :
    lpKdVStep α β w wt wh = w + (α ^ 2 - β ^ 2) / (wt - wh) := by
  rfl

@[simp]
theorem lpKdVStep_apply [Field K] (α β w wt wh : K) :
    lpKdVStep α β w wt wh = w + (α ^ 2 - β ^ 2) / (wt - wh) := by
  rfl

/-- Equivalence between `lpKdVQuad` and `wth = lpKdVStep α β w wt wh` when `wt ≠ wh`. -/
theorem lpKdVQuad_iff_eq_lpKdVStep [Field K] {α β w wt wh wth : K} (h : wt ≠ wh) :
    lpKdVQuad α β w wt wh wth ↔ wth = lpKdVStep α β w wt wh := by
  have hne : wt - wh ≠ 0 := sub_ne_zero.mpr h
  rw [lpKdVQuad_iff, lpKdVStep_def]
  constructor
  · intro hq
    have hdiv : wth - w = (α ^ 2 - β ^ 2) / (wt - wh) :=
      (eq_div_iff hne).mpr (by linear_combination hq)
    linear_combination hdiv
  · intro heq
    rw [heq, add_sub_cancel_left, mul_div_cancel₀ _ hne]

/-- 3D consistency of `lpKdV`: all three cube paths to `w₁₁₁` agree identically and yield a
symmetric rational expression independent of the base vertex `w`. -/
theorem lpKdV_3d_consistency [Field K] (α β γ w w₁ w₂ w₃ : K) (h₁₂ : w₁ ≠ w₂) (h₁₃ : w₁ ≠ w₃)
    (h₂₃ : w₂ ≠ w₃)
    (hD : w₁ * (β ^ 2 - γ ^ 2) + w₂ * (γ ^ 2 - α ^ 2) + w₃ * (α ^ 2 - β ^ 2) ≠ 0) :
    let w₁₂ := lpKdVStep α β w w₁ w₂
    let w₁₃ := lpKdVStep α γ w w₁ w₃
    let w₂₃ := lpKdVStep β γ w w₂ w₃
    w₁₂ ≠ w₁₃ ∧ w₁₂ ≠ w₂₃ ∧ w₁₃ ≠ w₂₃ ∧
      lpKdVStep β γ w₁ w₁₂ w₁₃ = lpKdVStep α γ w₂ w₁₂ w₂₃ ∧
      lpKdVStep β γ w₁ w₁₂ w₁₃ = lpKdVStep α β w₃ w₁₃ w₂₃ ∧
      lpKdVStep β γ w₁ w₁₂ w₁₃ =
        -(w₁ * w₂ * (α ^ 2 - β ^ 2) + w₂ * w₃ * (β ^ 2 - γ ^ 2) +
            w₃ * w₁ * (γ ^ 2 - α ^ 2)) /
          (w₁ * (β ^ 2 - γ ^ 2) + w₂ * (γ ^ 2 - α ^ 2) + w₃ * (α ^ 2 - β ^ 2)) := by
  dsimp only
  have h12 : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr h₁₂
  have h13 : w₁ - w₃ ≠ 0 := sub_ne_zero.mpr h₁₃
  have h23 : w₂ - w₃ ≠ 0 := sub_ne_zero.mpr h₂₃
  have hw12_13 : lpKdVStep α β w w₁ w₂ - lpKdVStep α γ w w₁ w₃ =
      -(w₁ * (β ^ 2 - γ ^ 2) + w₂ * (γ ^ 2 - α ^ 2) + w₃ * (α ^ 2 - β ^ 2)) /
        ((w₁ - w₂) * (w₁ - w₃)) := by
    simp only [lpKdVStep_def]
    field_simp
    ring
  have hw12_23 : lpKdVStep α β w w₁ w₂ - lpKdVStep β γ w w₂ w₃ =
      -(w₁ * (β ^ 2 - γ ^ 2) + w₂ * (γ ^ 2 - α ^ 2) + w₃ * (α ^ 2 - β ^ 2)) /
        ((w₁ - w₂) * (w₂ - w₃)) := by
    simp only [lpKdVStep_def]
    field_simp
    ring
  have hw13_23 : lpKdVStep α γ w w₁ w₃ - lpKdVStep β γ w w₂ w₃ =
      -(w₁ * (β ^ 2 - γ ^ 2) + w₂ * (γ ^ 2 - α ^ 2) + w₃ * (α ^ 2 - β ^ 2)) /
        ((w₁ - w₃) * (w₂ - w₃)) := by
    simp only [lpKdVStep_def]
    field_simp
    ring
  have hne1 : lpKdVStep α β w w₁ w₂ ≠ lpKdVStep α γ w w₁ w₃ := by
    apply sub_ne_zero.mp
    rw [hw12_13]
    exact div_ne_zero (neg_ne_zero.mpr hD) (mul_ne_zero h12 h13)
  have hne2 : lpKdVStep α β w w₁ w₂ ≠ lpKdVStep β γ w w₂ w₃ := by
    apply sub_ne_zero.mp
    rw [hw12_23]
    exact div_ne_zero (neg_ne_zero.mpr hD) (mul_ne_zero h12 h23)
  have hne3 : lpKdVStep α γ w w₁ w₃ ≠ lpKdVStep β γ w w₂ w₃ := by
    apply sub_ne_zero.mp
    rw [hw13_23]
    exact div_ne_zero (neg_ne_zero.mpr hD) (mul_ne_zero h13 h23)
  have hD_sym1 : (w₁ * (β ^ 2 - γ ^ 2) + w₂ * (γ ^ 2 - α ^ 2) + w₃ * (α ^ 2 - β ^ 2)) ≠ 0 := hD
  have hsym1 : lpKdVStep β γ w₁ (lpKdVStep α β w w₁ w₂) (lpKdVStep α γ w w₁ w₃) =
      -(w₁ * w₂ * (α ^ 2 - β ^ 2) + w₂ * w₃ * (β ^ 2 - γ ^ 2) +
          w₃ * w₁ * (γ ^ 2 - α ^ 2)) /
        (w₁ * (β ^ 2 - γ ^ 2) + w₂ * (γ ^ 2 - α ^ 2) + w₃ * (α ^ 2 - β ^ 2)) := by
    rw [lpKdVStep_def, eq_div_iff hD_sym1, add_mul, hw12_13, div_div_eq_mul_div, div_neg,
      neg_mul, div_mul_cancel₀ _ hD_sym1]
    ring
  have hsym2 : lpKdVStep α γ w₂ (lpKdVStep α β w w₁ w₂) (lpKdVStep β γ w w₂ w₃) =
      -(w₁ * w₂ * (α ^ 2 - β ^ 2) + w₂ * w₃ * (β ^ 2 - γ ^ 2) +
          w₃ * w₁ * (γ ^ 2 - α ^ 2)) /
        (w₁ * (β ^ 2 - γ ^ 2) + w₂ * (γ ^ 2 - α ^ 2) + w₃ * (α ^ 2 - β ^ 2)) := by
    rw [lpKdVStep_def, eq_div_iff hD_sym1, add_mul, hw12_23, div_div_eq_mul_div, div_neg,
      neg_mul, div_mul_cancel₀ _ hD_sym1]
    ring
  have hsym3 : lpKdVStep α β w₃ (lpKdVStep α γ w w₁ w₃) (lpKdVStep β γ w w₂ w₃) =
      -(w₁ * w₂ * (α ^ 2 - β ^ 2) + w₂ * w₃ * (β ^ 2 - γ ^ 2) +
          w₃ * w₁ * (γ ^ 2 - α ^ 2)) /
        (w₁ * (β ^ 2 - γ ^ 2) + w₂ * (γ ^ 2 - α ^ 2) + w₃ * (α ^ 2 - β ^ 2)) := by
    rw [lpKdVStep_def, eq_div_iff hD_sym1, add_mul, hw13_23, div_div_eq_mul_div, div_neg,
      neg_mul, div_mul_cancel₀ _ hD_sym1]
    ring
  exact ⟨hne1, hne2, hne3, hsym1.trans hsym2.symm, hsym1.trans hsym3.symm, hsym1⟩

/-- Rational non-vacuity witness for `lpKdV_3d_consistency` (`\eqref{eq:H1}`, Figure 2). -/
theorem lpKdV_3d_nonvacuous :
    ∃ (α β γ w w₁ w₂ w₃ : ℚ), w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧
      w₁ * (β ^ 2 - γ ^ 2) + w₂ * (γ ^ 2 - α ^ 2) + w₃ * (α ^ 2 - β ^ 2) ≠ 0 ∧
      lpKdVStep β γ w₁ (lpKdVStep α β w w₁ w₂) (lpKdVStep α γ w w₁ w₃) =
        lpKdVStep α γ w₂ (lpKdVStep α β w w₁ w₂) (lpKdVStep β γ w w₂ w₃) ∧
      lpKdVStep β γ w₁ (lpKdVStep α β w w₁ w₂) (lpKdVStep α γ w w₁ w₃) =
        lpKdVStep α β w₃ (lpKdVStep α γ w w₁ w₃) (lpKdVStep β γ w w₂ w₃) := by
  have hcons := lpKdV_3d_consistency (1 : ℚ) 2 3 0 1 2 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨1, 2, 3, 0, 1, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num,
    hcons.2.2.2.1, hcons.2.2.2.2.1⟩

/-- Vector-valued solution `(φ₁, φ₂)^⊤` of the `lpKdV` linear system `U_p Φ = Φ̃`, `V_p Φ = Φ̂`. -/
def IsKdvVecLaxSol [CommRing R] (α β p : R) (w φ₁ φ₂ : ℤ × ℤ × ℤ → R) : Prop :=
  (∀ x, Matrix.mulVec (kdvLaxU α p w x) ![φ₁ x, φ₂ x] = ![shiftN φ₁ x, shiftN φ₂ x]) ∧
    (∀ x, Matrix.mulVec (kdvLaxV β p w x) ![φ₁ x, φ₂ x] = ![shiftM φ₁ x, shiftM φ₂ x])

theorem isKdvVecLaxSol_def [CommRing R] (α β p : R) (w φ₁ φ₂ : ℤ × ℤ × ℤ → R) :
    IsKdvVecLaxSol α β p w φ₁ φ₂ =
      ((∀ x, Matrix.mulVec (kdvLaxU α p w x) ![φ₁ x, φ₂ x] = ![shiftN φ₁ x, shiftN φ₂ x]) ∧
        (∀ x, Matrix.mulVec (kdvLaxV β p w x) ![φ₁ x, φ₂ x] = ![shiftM φ₁ x, shiftM φ₂ x])) := by
  rfl

@[simp]
theorem isKdvVecLaxSol_iff [CommRing R] {α β p : R} {w φ₁ φ₂ : ℤ × ℤ × ℤ → R} :
    IsKdvVecLaxSol α β p w φ₁ φ₂ ↔
      (∀ x, -shiftN w x * φ₁ x + φ₂ x = shiftN φ₁ x ∧
          (p ^ 2 - α ^ 2 - w x * shiftN w x) * φ₁ x + w x * φ₂ x = shiftN φ₂ x) ∧
        (∀ x, -shiftM w x * φ₁ x + φ₂ x = shiftM φ₁ x ∧
          (p ^ 2 - β ^ 2 - w x * shiftM w x) * φ₁ x + w x * φ₂ x = shiftM φ₂ x) := by
  rw [isKdvVecLaxSol_def]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> intro x
  · have hx := h1 x
    have h0 := congrFun hx 0
    have h1' := congrFun hx 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, kdvLaxU_apply, kdvLaxMat_zero_zero,
      kdvLaxMat_zero_one, kdvLaxMat_one_zero, kdvLaxMat_one_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at h0 h1'
    exact ⟨h0, h1'⟩
  · have hx := h2 x
    have h0 := congrFun hx 0
    have h1' := congrFun hx 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, kdvLaxV_apply, kdvLaxMat_zero_zero,
      kdvLaxMat_zero_one, kdvLaxMat_one_zero, kdvLaxMat_one_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at h0 h1'
    exact ⟨h0, h1'⟩
  · ext i
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (h1 x).1
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (h1 x).2
  · ext i
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (h2 x).1
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (h2 x).2

/-- Equivalence between the `2 × 2` vector Lax system and the second-order scalar spectral
equations for `φ₁` together with the explicit `φ₂` relations. -/
theorem kdvVecLaxSol_iff_scalarLin [CommRing R] {α β p : R} {w φ₁ φ₂ : ℤ × ℤ × ℤ → R} :
    IsKdvVecLaxSol α β p w φ₁ φ₂ ↔
      (∀ x, shiftN (shiftN φ₁) x + (shiftN (shiftN w) x - w x) * shiftN φ₁ x + α ^ 2 * φ₁ x =
          p ^ 2 * φ₁ x) ∧
        (∀ x, shiftM (shiftM φ₁) x + (shiftM (shiftM w) x - w x) * shiftM φ₁ x + β ^ 2 * φ₁ x =
          p ^ 2 * φ₁ x) ∧
        (∀ x, φ₂ x = shiftN φ₁ x + shiftN w x * φ₁ x ∧ φ₂ x = shiftM φ₁ x + shiftM w x * φ₁ x) := by
  rw [isKdvVecLaxSol_iff]
  constructor
  · rintro ⟨hu, hv⟩
    refine ⟨fun ⟨n, m, l⟩ ↦ ?_, fun ⟨n, m, l⟩ ↦ ?_, fun x ↦ ?_⟩
    · have h0 := (hu (n, m, l)).1
      have h1 := (hu (n, m, l)).2
      have hs := (hu (n + 1, m, l)).1
      simp only [shiftN_apply] at hs h0 h1 ⊢
      linear_combination -hs - h1 + w (n, m, l) * h0
    · have h0 := (hv (n, m, l)).1
      have h1 := (hv (n, m, l)).2
      have hs := (hv (n, m + 1, l)).1
      simp only [shiftM_apply] at hs h0 h1 ⊢
      linear_combination -hs - h1 + w (n, m, l) * h0
    · constructor
      · linear_combination (hu x).1
      · linear_combination (hv x).1
  · rintro ⟨hsn, hsm, hphi⟩
    refine ⟨fun ⟨n, m, l⟩ ↦ ?_, fun ⟨n, m, l⟩ ↦ ?_⟩
    · have hpx := (hphi (n, m, l)).1
      have hpxs := (hphi (n + 1, m, l)).1
      have h2 := hsn (n, m, l)
      simp only [shiftN_apply] at hpx hpxs h2 ⊢
      constructor
      · linear_combination hpx
      · linear_combination -h2 - hpxs + w (n, m, l) * hpx
    · have hpx := (hphi (n, m, l)).2
      have hpxs := (hphi (n, m + 1, l)).2
      have h2 := hsm (n, m, l)
      simp only [shiftM_apply] at hpx hpxs h2 ⊢
      constructor
      · linear_combination hpx
      · linear_combination -h2 - hpxs + w (n, m, l) * hpx

/-- Each column `j : Fin 2` of a matrix solution `Φ` to `IsKdvLaxSol2D` gives a vector Lax
solution `IsKdvVecLaxSol`. -/
theorem isKdvVecLaxSol_of_col [CommRing R] {α β p : R} {w : ℤ × ℤ × ℤ → R}
    {Φ : ℤ × ℤ × ℤ → Matrix (Fin 2) (Fin 2) R} (hΦ : IsKdvLaxSol2D α β p w Φ) (j : Fin 2) :
    IsKdvVecLaxSol α β p w (fun x ↦ Φ x 0 j) (fun x ↦ Φ x 1 j) := by
  rw [isKdvVecLaxSol_def]
  constructor <;> rintro ⟨n, m, l⟩ <;> ext i
  · have h := congrFun (congrFun (hΦ.1 (n, m, l)) i) j
    rw [shiftN_apply] at h
    fin_cases i <;>
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, shiftN_apply] using
        h.symm
  · have h := congrFun (congrFun (hΦ.2 (n, m, l)) i) j
    rw [shiftM_apply] at h
    fin_cases i <;>
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, shiftM_apply] using
        h.symm

end LpKdV

/-! ### Section 2.2 & Section 1: Lattice KdV-Q3, Autonomous Forms, ABS Q3, and Degeneration -/

section KdVQ3Eq

variable {R K : Type*}

/-- Quadrilateral KdV-Q3 relation with face parameter `Δ`:
`(α^2 - q^2) u uh + (α^2 - p^2) ut uth - (β^2 - q^2) u ut - (β^2 - p^2) uh uth =
(α^2 - β^2) (ut uh + u uth + Δ)`. -/
def kdvQ3Quad [CommRing R] (α β p q Δ u ut uh uth : R) : Prop :=
  (α ^ 2 - q ^ 2) * u * uh + (α ^ 2 - p ^ 2) * ut * uth -
      (β ^ 2 - q ^ 2) * u * ut - (β ^ 2 - p ^ 2) * uh * uth =
    (α ^ 2 - β ^ 2) * (ut * uh + u * uth + Δ)

theorem kdvQ3Quad_def [CommRing R] (α β p q Δ u ut uh uth : R) :
    kdvQ3Quad α β p q Δ u ut uh uth =
      ((α ^ 2 - q ^ 2) * u * uh + (α ^ 2 - p ^ 2) * ut * uth -
          (β ^ 2 - q ^ 2) * u * ut - (β ^ 2 - p ^ 2) * uh * uth =
        (α ^ 2 - β ^ 2) * (ut * uh + u * uth + Δ)) := by
  rfl

@[simp]
theorem kdvQ3Quad_iff [CommRing R] {α β p q Δ u ut uh uth : R} :
    kdvQ3Quad α β p q Δ u ut uh uth ↔
      (α ^ 2 - q ^ 2) * u * uh + (α ^ 2 - p ^ 2) * ut * uth -
          (β ^ 2 - q ^ 2) * u * ut - (β ^ 2 - p ^ 2) * uh * uth =
        (α ^ 2 - β ^ 2) * (ut * uh + u * uth + Δ) := by
  rfl

/-- Non-autonomous factor `Δ(n, m, ℓ)` from the printed KdV-Q3 formula. -/
def kdvQ3Delta [Field K] (α β γ p q δ : K) (n m l : ℤ) : K :=
  ((α ^ 2 - q ^ 2) ^ n * (β ^ 2 - q ^ 2) ^ m * (γ ^ 2 - q ^ 2) ^ l) /
      ((α ^ 2 - p ^ 2) ^ n * (β ^ 2 - p ^ 2) ^ m * (γ ^ 2 - p ^ 2) ^ l) * δ

theorem kdvQ3Delta_def [Field K] (α β γ p q δ : K) (n m l : ℤ) :
    kdvQ3Delta α β γ p q δ n m l =
      ((α ^ 2 - q ^ 2) ^ n * (β ^ 2 - q ^ 2) ^ m * (γ ^ 2 - q ^ 2) ^ l) /
          ((α ^ 2 - p ^ 2) ^ n * (β ^ 2 - p ^ 2) ^ m * (γ ^ 2 - p ^ 2) ^ l) * δ := by
  rfl

@[simp]
theorem kdvQ3Delta_apply [Field K] (α β γ p q δ : K) (n m l : ℤ) :
    kdvQ3Delta α β γ p q δ n m l =
      ((α ^ 2 - q ^ 2) ^ n * (β ^ 2 - q ^ 2) ^ m * (γ ^ 2 - q ^ 2) ^ l) /
          ((α ^ 2 - p ^ 2) ^ n * (β ^ 2 - p ^ 2) ^ m * (γ ^ 2 - p ^ 2) ^ l) * δ := by
  rfl

/-- Repaired face-dependent `Δ` factor incorporating `1 / ((a^2 - p^2) * (b^2 - p^2))` for the
face with lattice parameters `(a, b)`. -/
def kdvQ3FaceDelta [Field K] (α β γ p q δ a b : K) (n m l : ℤ) : K :=
  kdvQ3Delta α β γ p q δ n m l / ((a ^ 2 - p ^ 2) * (b ^ 2 - p ^ 2))

theorem kdvQ3FaceDelta_def [Field K] (α β γ p q δ a b : K) (n m l : ℤ) :
    kdvQ3FaceDelta α β γ p q δ a b n m l =
      kdvQ3Delta α β γ p q δ n m l / ((a ^ 2 - p ^ 2) * (b ^ 2 - p ^ 2)) := by
  rfl

@[simp]
theorem kdvQ3FaceDelta_apply [Field K] (α β γ p q δ a b : K) (n m l : ℤ) :
    kdvQ3FaceDelta α β γ p q δ a b n m l =
      kdvQ3Delta α β γ p q δ n m l / ((a ^ 2 - p ^ 2) * (b ^ 2 - p ^ 2)) := by
  rfl

/-- Literal printed 3D lattice KdV-Q3 system without the face factor
`1 / ((a^2 - p^2) * (b^2 - p^2))`. -/
def IsKdVQ3Literal [Field K] (α β γ p q δ : K) (u : ℤ × ℤ × ℤ → K) : Prop :=
  (∀ n m l : ℤ,
      kdvQ3Quad α β p q (kdvQ3Delta α β γ p q δ n m l)
        (u (n, m, l)) (shiftN u (n, m, l)) (shiftM u (n, m, l)) (shiftM (shiftN u) (n, m, l))) ∧
    (∀ n m l : ℤ,
      kdvQ3Quad α γ p q (kdvQ3Delta α β γ p q δ n m l)
        (u (n, m, l)) (shiftN u (n, m, l)) (shiftL u (n, m, l)) (shiftL (shiftN u) (n, m, l))) ∧
    (∀ n m l : ℤ,
      kdvQ3Quad β γ p q (kdvQ3Delta α β γ p q δ n m l)
        (u (n, m, l)) (shiftM u (n, m, l)) (shiftL u (n, m, l)) (shiftL (shiftM u) (n, m, l)))

theorem isKdVQ3Literal_def [Field K] (α β γ p q δ : K) (u : ℤ × ℤ × ℤ → K) :
    IsKdVQ3Literal α β γ p q δ u =
      ((∀ n m l : ℤ,
          kdvQ3Quad α β p q (kdvQ3Delta α β γ p q δ n m l)
            (u (n, m, l)) (shiftN u (n, m, l)) (shiftM u (n, m, l))
            (shiftM (shiftN u) (n, m, l))) ∧
        (∀ n m l : ℤ,
          kdvQ3Quad α γ p q (kdvQ3Delta α β γ p q δ n m l)
            (u (n, m, l)) (shiftN u (n, m, l)) (shiftL u (n, m, l))
            (shiftL (shiftN u) (n, m, l))) ∧
        (∀ n m l : ℤ,
          kdvQ3Quad β γ p q (kdvQ3Delta α β γ p q δ n m l)
            (u (n, m, l)) (shiftM u (n, m, l)) (shiftL u (n, m, l))
            (shiftL (shiftM u) (n, m, l)))) := by
  rfl

/-- Repaired 3D-consistent lattice KdV-Q3 system with face factor `kdvQ3FaceDelta`. -/
def IsKdVQ3 [Field K] (α β γ p q δ : K) (u : ℤ × ℤ × ℤ → K) : Prop :=
  (∀ n m l : ℤ,
      kdvQ3Quad α β p q (kdvQ3FaceDelta α β γ p q δ α β n m l)
        (u (n, m, l)) (shiftN u (n, m, l)) (shiftM u (n, m, l)) (shiftM (shiftN u) (n, m, l))) ∧
    (∀ n m l : ℤ,
      kdvQ3Quad α γ p q (kdvQ3FaceDelta α β γ p q δ α γ n m l)
        (u (n, m, l)) (shiftN u (n, m, l)) (shiftL u (n, m, l)) (shiftL (shiftN u) (n, m, l))) ∧
    (∀ n m l : ℤ,
      kdvQ3Quad β γ p q (kdvQ3FaceDelta α β γ p q δ β γ n m l)
        (u (n, m, l)) (shiftM u (n, m, l)) (shiftL u (n, m, l)) (shiftL (shiftM u) (n, m, l)))

theorem isKdVQ3_def [Field K] (α β γ p q δ : K) (u : ℤ × ℤ × ℤ → K) :
    IsKdVQ3 α β γ p q δ u =
      ((∀ n m l : ℤ,
          kdvQ3Quad α β p q (kdvQ3FaceDelta α β γ p q δ α β n m l)
            (u (n, m, l)) (shiftN u (n, m, l)) (shiftM u (n, m, l))
            (shiftM (shiftN u) (n, m, l))) ∧
        (∀ n m l : ℤ,
          kdvQ3Quad α γ p q (kdvQ3FaceDelta α β γ p q δ α γ n m l)
            (u (n, m, l)) (shiftN u (n, m, l)) (shiftL u (n, m, l))
            (shiftL (shiftN u) (n, m, l))) ∧
        (∀ n m l : ℤ,
          kdvQ3Quad β γ p q (kdvQ3FaceDelta α β γ p q δ β γ n m l)
            (u (n, m, l)) (shiftM u (n, m, l)) (shiftL u (n, m, l))
            (shiftL (shiftM u) (n, m, l)))) := by
  rfl

/-- Affine-linear solver for `uth` in the quadrilateral KdV-Q3 equation. -/
def kdvQ3Step [Field K] (α β p q Δ u ut uh : K) : K :=
  (-(α ^ 2 - q ^ 2) * u * uh + (β ^ 2 - q ^ 2) * u * ut +
      (α ^ 2 - β ^ 2) * (ut * uh + Δ)) /
    ((α ^ 2 - p ^ 2) * ut - (β ^ 2 - p ^ 2) * uh - (α ^ 2 - β ^ 2) * u)

theorem kdvQ3Step_def [Field K] (α β p q Δ u ut uh : K) :
    kdvQ3Step α β p q Δ u ut uh =
      (-(α ^ 2 - q ^ 2) * u * uh + (β ^ 2 - q ^ 2) * u * ut +
          (α ^ 2 - β ^ 2) * (ut * uh + Δ)) /
        ((α ^ 2 - p ^ 2) * ut - (β ^ 2 - p ^ 2) * uh - (α ^ 2 - β ^ 2) * u) := by
  rfl

@[simp]
theorem kdvQ3Step_apply [Field K] (α β p q Δ u ut uh : K) :
    kdvQ3Step α β p q Δ u ut uh =
      (-(α ^ 2 - q ^ 2) * u * uh + (β ^ 2 - q ^ 2) * u * ut +
          (α ^ 2 - β ^ 2) * (ut * uh + Δ)) /
        ((α ^ 2 - p ^ 2) * ut - (β ^ 2 - p ^ 2) * uh - (α ^ 2 - β ^ 2) * u) := by
  rfl

/-- Equivalence between `kdvQ3Quad` and `uth = kdvQ3Step α β p q Δ u ut uh` when the
denominator is nonzero. -/
theorem kdvQ3Quad_iff_eq_kdvQ3Step [Field K] {α β p q Δ u ut uh uth : K}
    (hden : (α ^ 2 - p ^ 2) * ut - (β ^ 2 - p ^ 2) * uh - (α ^ 2 - β ^ 2) * u ≠ 0) :
    kdvQ3Quad α β p q Δ u ut uh uth ↔ uth = kdvQ3Step α β p q Δ u ut uh := by
  rw [kdvQ3Quad_iff, kdvQ3Step_def]
  constructor
  · intro hq
    rw [eq_div_iff hden]
    linear_combination hq
  · intro heq
    have hmul : ((α ^ 2 - p ^ 2) * ut - (β ^ 2 - p ^ 2) * uh - (α ^ 2 - β ^ 2) * u) * uth =
        -(α ^ 2 - q ^ 2) * u * uh + (β ^ 2 - q ^ 2) * u * ut +
          (α ^ 2 - β ^ 2) * (ut * uh + Δ) := by
      rw [heq, mul_div_cancel₀ _ hden]
    linear_combination hmul

private lemma kdvQ3Step_clear_frac [Field K] {α β p q u a b c d : K}
    (hden : (α ^ 2 - p ^ 2) * (a / b) - (β ^ 2 - p ^ 2) * (c / d) - (α ^ 2 - β ^ 2) * u ≠ 0)
    (hb : b ≠ 0) (hd : d ≠ 0) (D : K) :
    kdvQ3Step α β p q D u (a / b) (c / d) =
      (-(α ^ 2 - q ^ 2) * u * (c * b) + (β ^ 2 - q ^ 2) * u * (a * d) +
          (α ^ 2 - β ^ 2) * (a * c + D * (b * d))) /
        ((α ^ 2 - p ^ 2) * (a * d) - (β ^ 2 - p ^ 2) * (c * b) -
          (α ^ 2 - β ^ 2) * u * (b * d)) := by
  rw [kdvQ3Step_def]
  have hden' : (α ^ 2 - p ^ 2) * (a * d) - (β ^ 2 - p ^ 2) * (c * b) -
      (α ^ 2 - β ^ 2) * u * (b * d) ≠ 0 := by
    intro h0
    apply hden
    calc
      (α ^ 2 - p ^ 2) * (a / b) - (β ^ 2 - p ^ 2) * (c / d) - (α ^ 2 - β ^ 2) * u
          = ((α ^ 2 - p ^ 2) * (a * d) - (β ^ 2 - p ^ 2) * (c * b) -
              (α ^ 2 - β ^ 2) * u * (b * d)) / (b * d) := by
            field_simp
      _ = 0 := by rw [h0, zero_div]
  rw [div_eq_div_iff hden hden']
  field_simp

private lemma kdvQ3_3d_aux [Field K] (A B C k Δ₀ u₀ u₁ u₂ u₃ : K) :
    let d12 := A * u₁ - B * u₂ - (A - B) * u₀
    let d13 := A * u₁ - C * u₃ - (A - C) * u₀
    let d23 := B * u₂ - C * u₃ - (B - C) * u₀
    let n12 := A * B * (-(A + k) * u₀ * u₂ + (B + k) * u₀ * u₁ + (A - B) * (u₁ * u₂)) +
      (A - B) * Δ₀
    let n13 := A * C * (-(A + k) * u₀ * u₃ + (C + k) * u₀ * u₁ + (A - C) * (u₁ * u₃)) +
      (A - C) * Δ₀
    let n23 := B * C * (-(B + k) * u₀ * u₃ + (C + k) * u₀ * u₂ + (B - C) * (u₂ * u₃)) +
      (B - C) * Δ₀
    let b12 := A * B * d12
    let b13 := A * C * d13
    let b23 := B * C * d23
    let num1 := -(B + k) * u₁ * (n13 * b12) + (C + k) * u₁ * (n12 * b13) +
      (B - C) * (n12 * n13 + (A + k) * A * Δ₀ * (d12 * d13))
    let den1 := B * (n12 * b13) - C * (n13 * b12) - (B - C) * u₁ * (b12 * b13)
    let num2 := -(A + k) * u₂ * (n23 * b12) + (C + k) * u₂ * (n12 * b23) +
      (A - C) * (n12 * n23 + (B + k) * B * Δ₀ * (d12 * d23))
    let den2 := A * (n12 * b23) - C * (n23 * b12) - (A - C) * u₂ * (b12 * b23)
    let num3 := -(A + k) * u₃ * (n23 * b13) + (B + k) * u₃ * (n13 * b23) +
      (A - B) * (n13 * n23 + (C + k) * C * Δ₀ * (d13 * d23))
    let den3 := A * (n13 * b23) - B * (n23 * b13) - (A - B) * u₃ * (b13 * b23)
    let F1 := -(A ^ 2 * (u₀ - u₁) ^ 2 + A * k * u₀ * (u₀ - u₁) + Δ₀)
    let F2 := -(B ^ 2 * (u₀ - u₂) ^ 2 + B * k * u₀ * (u₀ - u₂) + Δ₀)
    let F3 := -(C ^ 2 * (u₀ - u₃) ^ 2 + C * k * u₀ * (u₀ - u₃) + Δ₀)
    let denS := A * B * C * (A * B * (u₁ - u₂) - A * C * (u₁ - u₃) + B * C * (u₂ - u₃))
    let numS := A * B * C * (u₁ * u₂ * (B - A) * (C + k) + u₁ * u₃ * (A - C) * (B + k) +
        u₂ * u₃ * (C - B) * (A + k)) - Δ₀ * (A - B) * (A - C) * (B - C)
    num1 = F1 * numS ∧ den1 = F1 * denS ∧
      num2 = F2 * numS ∧ den2 = F2 * denS ∧
      num3 = F3 * numS ∧ den3 = F3 * denS := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

private lemma kdvQ3_3d_consistency_core [Field K] (α β γ p q Δ₀ u₀ u₁ u₂ u₃ : K)
    (ha : α ^ 2 - p ^ 2 ≠ 0) (hb : β ^ 2 - p ^ 2 ≠ 0) (hc : γ ^ 2 - p ^ 2 ≠ 0)
    (hd12 : (α ^ 2 - p ^ 2) * u₁ - (β ^ 2 - p ^ 2) * u₂ - (α ^ 2 - β ^ 2) * u₀ ≠ 0)
    (hd13 : (α ^ 2 - p ^ 2) * u₁ - (γ ^ 2 - p ^ 2) * u₃ - (α ^ 2 - γ ^ 2) * u₀ ≠ 0)
    (hd23 : (β ^ 2 - p ^ 2) * u₂ - (γ ^ 2 - p ^ 2) * u₃ - (β ^ 2 - γ ^ 2) * u₀ ≠ 0)
    (hd123_1 : (β ^ 2 - p ^ 2) *
          kdvQ3Step α β p q (Δ₀ / ((α ^ 2 - p ^ 2) * (β ^ 2 - p ^ 2))) u₀ u₁ u₂ -
        (γ ^ 2 - p ^ 2) *
          kdvQ3Step α γ p q (Δ₀ / ((α ^ 2 - p ^ 2) * (γ ^ 2 - p ^ 2))) u₀ u₁ u₃ -
        (β ^ 2 - γ ^ 2) * u₁ ≠ 0)
    (hd123_2 : (α ^ 2 - p ^ 2) *
          kdvQ3Step α β p q (Δ₀ / ((α ^ 2 - p ^ 2) * (β ^ 2 - p ^ 2))) u₀ u₁ u₂ -
        (γ ^ 2 - p ^ 2) *
          kdvQ3Step β γ p q (Δ₀ / ((β ^ 2 - p ^ 2) * (γ ^ 2 - p ^ 2))) u₀ u₂ u₃ -
        (α ^ 2 - γ ^ 2) * u₂ ≠ 0)
    (hd123_3 : (α ^ 2 - p ^ 2) *
          kdvQ3Step α γ p q (Δ₀ / ((α ^ 2 - p ^ 2) * (γ ^ 2 - p ^ 2))) u₀ u₁ u₃ -
        (β ^ 2 - p ^ 2) *
          kdvQ3Step β γ p q (Δ₀ / ((β ^ 2 - p ^ 2) * (γ ^ 2 - p ^ 2))) u₀ u₂ u₃ -
        (α ^ 2 - β ^ 2) * u₃ ≠ 0) :
    let u₁₂ := kdvQ3Step α β p q (Δ₀ / ((α ^ 2 - p ^ 2) * (β ^ 2 - p ^ 2))) u₀ u₁ u₂
    let u₁₃ := kdvQ3Step α γ p q (Δ₀ / ((α ^ 2 - p ^ 2) * (γ ^ 2 - p ^ 2))) u₀ u₁ u₃
    let u₂₃ := kdvQ3Step β γ p q (Δ₀ / ((β ^ 2 - p ^ 2) * (γ ^ 2 - p ^ 2))) u₀ u₂ u₃
    let u₁₂₃_1 := kdvQ3Step β γ p q
      (((α ^ 2 - q ^ 2) / (α ^ 2 - p ^ 2)) * Δ₀ / ((β ^ 2 - p ^ 2) * (γ ^ 2 - p ^ 2)))
      u₁ u₁₂ u₁₃
    let u₁₂₃_2 := kdvQ3Step α γ p q
      (((β ^ 2 - q ^ 2) / (β ^ 2 - p ^ 2)) * Δ₀ / ((α ^ 2 - p ^ 2) * (γ ^ 2 - p ^ 2)))
      u₂ u₁₂ u₂₃
    let u₁₂₃_3 := kdvQ3Step α β p q
      (((γ ^ 2 - q ^ 2) / (γ ^ 2 - p ^ 2)) * Δ₀ / ((α ^ 2 - p ^ 2) * (β ^ 2 - p ^ 2)))
      u₃ u₁₃ u₂₃
    u₁₂₃_1 = u₁₂₃_2 ∧ u₁₂₃_1 = u₁₂₃_3 := by
  dsimp only
  let d12 := (α ^ 2 - p ^ 2) * u₁ - (β ^ 2 - p ^ 2) * u₂ - (α ^ 2 - β ^ 2) * u₀
  let d13 := (α ^ 2 - p ^ 2) * u₁ - (γ ^ 2 - p ^ 2) * u₃ - (α ^ 2 - γ ^ 2) * u₀
  let d23 := (β ^ 2 - p ^ 2) * u₂ - (γ ^ 2 - p ^ 2) * u₃ - (β ^ 2 - γ ^ 2) * u₀
  let n12 := (α ^ 2 - p ^ 2) * (β ^ 2 - p ^ 2) *
    (-(α ^ 2 - q ^ 2) * u₀ * u₂ + (β ^ 2 - q ^ 2) * u₀ * u₁ + (α ^ 2 - β ^ 2) * (u₁ * u₂)) +
    (α ^ 2 - β ^ 2) * Δ₀
  let n13 := (α ^ 2 - p ^ 2) * (γ ^ 2 - p ^ 2) *
    (-(α ^ 2 - q ^ 2) * u₀ * u₃ + (γ ^ 2 - q ^ 2) * u₀ * u₁ + (α ^ 2 - γ ^ 2) * (u₁ * u₃)) +
    (α ^ 2 - γ ^ 2) * Δ₀
  let n23 := (β ^ 2 - p ^ 2) * (γ ^ 2 - p ^ 2) *
    (-(β ^ 2 - q ^ 2) * u₀ * u₃ + (γ ^ 2 - q ^ 2) * u₀ * u₂ + (β ^ 2 - γ ^ 2) * (u₂ * u₃)) +
    (β ^ 2 - γ ^ 2) * Δ₀
  let b12 := (α ^ 2 - p ^ 2) * (β ^ 2 - p ^ 2) * d12
  let b13 := (α ^ 2 - p ^ 2) * (γ ^ 2 - p ^ 2) * d13
  let b23 := (β ^ 2 - p ^ 2) * (γ ^ 2 - p ^ 2) * d23
  have hb12 : b12 ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hd12
  have hb13 : b13 ≠ 0 := mul_ne_zero (mul_ne_zero ha hc) hd13
  have hb23 : b23 ≠ 0 := mul_ne_zero (mul_ne_zero hb hc) hd23
  have hu12 : kdvQ3Step α β p q (Δ₀ / ((α ^ 2 - p ^ 2) * (β ^ 2 - p ^ 2))) u₀ u₁ u₂ =
      n12 / b12 := by
    rw [kdvQ3Step_def, div_eq_div_iff hd12 hb12]
    dsimp only [n12, b12, d12]
    field_simp [ha, hb]
    ring
  have hu13 : kdvQ3Step α γ p q (Δ₀ / ((α ^ 2 - p ^ 2) * (γ ^ 2 - p ^ 2))) u₀ u₁ u₃ =
      n13 / b13 := by
    rw [kdvQ3Step_def, div_eq_div_iff hd13 hb13]
    dsimp only [n13, b13, d13]
    field_simp [ha, hc]
    ring
  have hu23 : kdvQ3Step β γ p q (Δ₀ / ((β ^ 2 - p ^ 2) * (γ ^ 2 - p ^ 2))) u₀ u₂ u₃ =
      n23 / b23 := by
    rw [kdvQ3Step_def, div_eq_div_iff hd23 hb23]
    dsimp only [n23, b23, d23]
    field_simp [hb, hc]
    ring
  rw [hu12, hu13] at hd123_1
  rw [hu12, hu23] at hd123_2
  rw [hu13, hu23] at hd123_3
  rw [hu12, hu13, hu23]
  rw [kdvQ3Step_clear_frac hd123_1 hb12 hb13, kdvQ3Step_clear_frac hd123_2 hb12 hb23,
    kdvQ3Step_clear_frac hd123_3 hb13 hb23]
  have hD1_eq : (((α ^ 2 - q ^ 2) / (α ^ 2 - p ^ 2)) * Δ₀ /
        ((β ^ 2 - p ^ 2) * (γ ^ 2 - p ^ 2))) * (b12 * b13) =
      (α ^ 2 - q ^ 2) * (α ^ 2 - p ^ 2) * Δ₀ * (d12 * d13) := by
    dsimp only [b12, b13]
    field_simp [ha, hb, hc]
  have hD2_eq : (((β ^ 2 - q ^ 2) / (β ^ 2 - p ^ 2)) * Δ₀ /
        ((α ^ 2 - p ^ 2) * (γ ^ 2 - p ^ 2))) * (b12 * b23) =
      (β ^ 2 - q ^ 2) * (β ^ 2 - p ^ 2) * Δ₀ * (d12 * d23) := by
    dsimp only [b12, b23]
    field_simp [ha, hb, hc]
  have hD3_eq : (((γ ^ 2 - q ^ 2) / (γ ^ 2 - p ^ 2)) * Δ₀ /
        ((α ^ 2 - p ^ 2) * (β ^ 2 - p ^ 2))) * (b13 * b23) =
      (γ ^ 2 - q ^ 2) * (γ ^ 2 - p ^ 2) * Δ₀ * (d13 * d23) := by
    dsimp only [b13, b23]
    field_simp [ha, hb, hc]
  rw [hD1_eq, hD2_eq, hD3_eq]
  let A := α ^ 2 - p ^ 2
  let B := β ^ 2 - p ^ 2
  let C := γ ^ 2 - p ^ 2
  let k := p ^ 2 - q ^ 2
  let F1 := -(A ^ 2 * (u₀ - u₁) ^ 2 + A * k * u₀ * (u₀ - u₁) + Δ₀)
  let F2 := -(B ^ 2 * (u₀ - u₂) ^ 2 + B * k * u₀ * (u₀ - u₂) + Δ₀)
  let F3 := -(C ^ 2 * (u₀ - u₃) ^ 2 + C * k * u₀ * (u₀ - u₃) + Δ₀)
  let denS := A * B * C * (A * B * (u₁ - u₂) - A * C * (u₁ - u₃) + B * C * (u₂ - u₃))
  let numS := A * B * C * (u₁ * u₂ * (B - A) * (C + k) + u₁ * u₃ * (A - C) * (B + k) +
      u₂ * u₃ * (C - B) * (A + k)) - Δ₀ * (A - B) * (A - C) * (B - C)
  obtain ⟨hnum1, hden1, hnum2, hden2, hnum3, hden3⟩ :=
    kdvQ3_3d_aux A B C k Δ₀ u₀ u₁ u₂ u₃
  have hd12e : d12 = A * u₁ - B * u₂ - (A - B) * u₀ := by dsimp only [d12, A, B]; ring
  have hd13e : d13 = A * u₁ - C * u₃ - (A - C) * u₀ := by dsimp only [d13, A, C]; ring
  have hd23e : d23 = B * u₂ - C * u₃ - (B - C) * u₀ := by dsimp only [d23, B, C]; ring
  have hn12e : n12 = A * B * (-(A + k) * u₀ * u₂ + (B + k) * u₀ * u₁ + (A - B) * (u₁ * u₂)) +
      (A - B) * Δ₀ := by dsimp only [n12, A, B, k]; ring
  have hn13e : n13 = A * C * (-(A + k) * u₀ * u₃ + (C + k) * u₀ * u₁ + (A - C) * (u₁ * u₃)) +
      (A - C) * Δ₀ := by dsimp only [n13, A, C, k]; ring
  have hn23e : n23 = B * C * (-(B + k) * u₀ * u₃ + (C + k) * u₀ * u₂ + (B - C) * (u₂ * u₃)) +
      (B - C) * Δ₀ := by dsimp only [n23, B, C, k]; ring
  have hb12e : b12 = A * B * (A * u₁ - B * u₂ - (A - B) * u₀) := by
    dsimp only [b12, d12, A, B]; ring
  have hb13e : b13 = A * C * (A * u₁ - C * u₃ - (A - C) * u₀) := by
    dsimp only [b13, d13, A, C]; ring
  have hb23e : b23 = B * C * (B * u₂ - C * u₃ - (B - C) * u₀) := by
    dsimp only [b23, d23, B, C]; ring
  have h1_num : -(β ^ 2 - q ^ 2) * u₁ * (n13 * b12) + (γ ^ 2 - q ^ 2) * u₁ * (n12 * b13) +
      (β ^ 2 - γ ^ 2) * (n12 * n13 + (α ^ 2 - q ^ 2) * (α ^ 2 - p ^ 2) * Δ₀ * (d12 * d13)) =
      F1 * numS := by
    rw [hd12e, hd13e, hn12e, hn13e, hb12e, hb13e]
    have hq1 : α ^ 2 - q ^ 2 = A + k := by dsimp only [A, k]; ring
    have hq2 : β ^ 2 - q ^ 2 = B + k := by dsimp only [B, k]; ring
    have hq3 : γ ^ 2 - q ^ 2 = C + k := by dsimp only [C, k]; ring
    have hs1 : α ^ 2 - p ^ 2 = A := rfl
    have hs2 : β ^ 2 - γ ^ 2 = B - C := by dsimp only [B, C]; ring
    rw [hq1, hq2, hq3, hs1, hs2]
    exact hnum1
  have h1_den : (β ^ 2 - p ^ 2) * (n12 * b13) - (γ ^ 2 - p ^ 2) * (n13 * b12) -
      (β ^ 2 - γ ^ 2) * u₁ * (b12 * b13) = F1 * denS := by
    rw [hn12e, hn13e, hb12e, hb13e]
    have hs2 : β ^ 2 - γ ^ 2 = B - C := by dsimp only [B, C]; ring
    rw [hs2]
    exact hden1
  have h2_num : -(α ^ 2 - q ^ 2) * u₂ * (n23 * b12) + (γ ^ 2 - q ^ 2) * u₂ * (n12 * b23) +
      (α ^ 2 - γ ^ 2) * (n12 * n23 + (β ^ 2 - q ^ 2) * (β ^ 2 - p ^ 2) * Δ₀ * (d12 * d23)) =
      F2 * numS := by
    rw [hd12e, hd23e, hn12e, hn23e, hb12e, hb23e]
    have hq1 : α ^ 2 - q ^ 2 = A + k := by dsimp only [A, k]; ring
    have hq2 : β ^ 2 - q ^ 2 = B + k := by dsimp only [B, k]; ring
    have hq3 : γ ^ 2 - q ^ 2 = C + k := by dsimp only [C, k]; ring
    have hs1 : β ^ 2 - p ^ 2 = B := rfl
    have hs2 : α ^ 2 - γ ^ 2 = A - C := by dsimp only [A, C]; ring
    rw [hq1, hq2, hq3, hs1, hs2]
    exact hnum2
  have h2_den : (α ^ 2 - p ^ 2) * (n12 * b23) - (γ ^ 2 - p ^ 2) * (n23 * b12) -
      (α ^ 2 - γ ^ 2) * u₂ * (b12 * b23) = F2 * denS := by
    rw [hn12e, hn23e, hb12e, hb23e]
    have hs2 : α ^ 2 - γ ^ 2 = A - C := by dsimp only [A, C]; ring
    rw [hs2]
    exact hden2
  have h3_num : -(α ^ 2 - q ^ 2) * u₃ * (n23 * b13) + (β ^ 2 - q ^ 2) * u₃ * (n13 * b23) +
      (α ^ 2 - β ^ 2) * (n13 * n23 + (γ ^ 2 - q ^ 2) * (γ ^ 2 - p ^ 2) * Δ₀ * (d13 * d23)) =
      F3 * numS := by
    rw [hd13e, hd23e, hn13e, hn23e, hb13e, hb23e]
    have hq1 : α ^ 2 - q ^ 2 = A + k := by dsimp only [A, k]; ring
    have hq2 : β ^ 2 - q ^ 2 = B + k := by dsimp only [B, k]; ring
    have hq3 : γ ^ 2 - q ^ 2 = C + k := by dsimp only [C, k]; ring
    have hs1 : γ ^ 2 - p ^ 2 = C := rfl
    have hs2 : α ^ 2 - β ^ 2 = A - B := by dsimp only [A, B]; ring
    rw [hq1, hq2, hq3, hs1, hs2]
    exact hnum3
  have h3_den : (α ^ 2 - p ^ 2) * (n13 * b23) - (β ^ 2 - p ^ 2) * (n23 * b13) -
      (α ^ 2 - β ^ 2) * u₃ * (b13 * b23) = F3 * denS := by
    rw [hn13e, hn23e, hb13e, hb23e]
    have hs2 : α ^ 2 - β ^ 2 = A - B := by dsimp only [A, B]; ring
    rw [hs2]
    exact hden3
  have hden1_ne : F1 * denS ≠ 0 := by
    rw [← h1_den]
    intro h0
    apply hd123_1
    calc
      (β ^ 2 - p ^ 2) * (n12 / b12) - (γ ^ 2 - p ^ 2) * (n13 / b13) - (β ^ 2 - γ ^ 2) * u₁
          = ((β ^ 2 - p ^ 2) * (n12 * b13) - (γ ^ 2 - p ^ 2) * (n13 * b12) -
              (β ^ 2 - γ ^ 2) * u₁ * (b12 * b13)) / (b12 * b13) := by
            field_simp [hb12, hb13]
      _ = 0 := by rw [h0, zero_div]
  have hden2_ne : F2 * denS ≠ 0 := by
    rw [← h2_den]
    intro h0
    apply hd123_2
    calc
      (α ^ 2 - p ^ 2) * (n12 / b12) - (γ ^ 2 - p ^ 2) * (n23 / b23) - (α ^ 2 - γ ^ 2) * u₂
          = ((α ^ 2 - p ^ 2) * (n12 * b23) - (γ ^ 2 - p ^ 2) * (n23 * b12) -
              (α ^ 2 - γ ^ 2) * u₂ * (b12 * b23)) / (b12 * b23) := by
            field_simp [hb12, hb23]
      _ = 0 := by rw [h0, zero_div]
  have hden3_ne : F3 * denS ≠ 0 := by
    rw [← h3_den]
    intro h0
    apply hd123_3
    calc
      (α ^ 2 - p ^ 2) * (n13 / b13) - (β ^ 2 - p ^ 2) * (n23 / b23) - (α ^ 2 - β ^ 2) * u₃
          = ((α ^ 2 - p ^ 2) * (n13 * b23) - (β ^ 2 - p ^ 2) * (n23 * b13) -
              (α ^ 2 - β ^ 2) * u₃ * (b13 * b23)) / (b13 * b23) := by
            field_simp [hb13, hb23]
      _ = 0 := by rw [h0, zero_div]
  have hF1 : F1 ≠ 0 := (mul_ne_zero_iff.mp hden1_ne).1
  have hF2 : F2 ≠ 0 := (mul_ne_zero_iff.mp hden2_ne).1
  have hF3 : F3 ≠ 0 := (mul_ne_zero_iff.mp hden3_ne).1
  rw [h1_num, h1_den, h2_num, h2_den, h3_num, h3_den]
  rw [mul_div_mul_left _ _ hF1, mul_div_mul_left _ _ hF2, mul_div_mul_left _ _ hF3]
  exact ⟨rfl, rfl⟩

/-- 3D consistency of the repaired lattice KdV-Q3 equation around an elementary cube at any base
lattice site `(n, m, l)`. -/
theorem kdvQ3_3d_consistency [Field K] (α β γ p q δ u₀ u₁ u₂ u₃ : K) (n m l : ℤ)
    (ha : α ^ 2 - p ^ 2 ≠ 0) (hb : β ^ 2 - p ^ 2 ≠ 0) (hc : γ ^ 2 - p ^ 2 ≠ 0)
    (haq : α ^ 2 - q ^ 2 ≠ 0) (hbq : β ^ 2 - q ^ 2 ≠ 0) (hcq : γ ^ 2 - q ^ 2 ≠ 0)
    (hd12 : (α ^ 2 - p ^ 2) * u₁ - (β ^ 2 - p ^ 2) * u₂ - (α ^ 2 - β ^ 2) * u₀ ≠ 0)
    (hd13 : (α ^ 2 - p ^ 2) * u₁ - (γ ^ 2 - p ^ 2) * u₃ - (α ^ 2 - γ ^ 2) * u₀ ≠ 0)
    (hd23 : (β ^ 2 - p ^ 2) * u₂ - (γ ^ 2 - p ^ 2) * u₃ - (β ^ 2 - γ ^ 2) * u₀ ≠ 0)
    (hd123_1 : (β ^ 2 - p ^ 2) *
          kdvQ3Step α β p q (kdvQ3FaceDelta α β γ p q δ α β n m l) u₀ u₁ u₂ -
        (γ ^ 2 - p ^ 2) *
          kdvQ3Step α γ p q (kdvQ3FaceDelta α β γ p q δ α γ n m l) u₀ u₁ u₃ -
        (β ^ 2 - γ ^ 2) * u₁ ≠ 0)
    (hd123_2 : (α ^ 2 - p ^ 2) *
          kdvQ3Step α β p q (kdvQ3FaceDelta α β γ p q δ α β n m l) u₀ u₁ u₂ -
        (γ ^ 2 - p ^ 2) *
          kdvQ3Step β γ p q (kdvQ3FaceDelta α β γ p q δ β γ n m l) u₀ u₂ u₃ -
        (α ^ 2 - γ ^ 2) * u₂ ≠ 0)
    (hd123_3 : (α ^ 2 - p ^ 2) *
          kdvQ3Step α γ p q (kdvQ3FaceDelta α β γ p q δ α γ n m l) u₀ u₁ u₃ -
        (β ^ 2 - p ^ 2) *
          kdvQ3Step β γ p q (kdvQ3FaceDelta α β γ p q δ β γ n m l) u₀ u₂ u₃ -
        (α ^ 2 - β ^ 2) * u₃ ≠ 0) :
    let u₁₂ := kdvQ3Step α β p q (kdvQ3FaceDelta α β γ p q δ α β n m l) u₀ u₁ u₂
    let u₁₃ := kdvQ3Step α γ p q (kdvQ3FaceDelta α β γ p q δ α γ n m l) u₀ u₁ u₃
    let u₂₃ := kdvQ3Step β γ p q (kdvQ3FaceDelta α β γ p q δ β γ n m l) u₀ u₂ u₃
    kdvQ3Step β γ p q (kdvQ3FaceDelta α β γ p q δ β γ (n + 1) m l) u₁ u₁₂ u₁₃ =
        kdvQ3Step α γ p q (kdvQ3FaceDelta α β γ p q δ α γ n (m + 1) l) u₂ u₁₂ u₂₃ ∧
      kdvQ3Step β γ p q (kdvQ3FaceDelta α β γ p q δ β γ (n + 1) m l) u₁ u₁₂ u₁₃ =
        kdvQ3Step α β p q (kdvQ3FaceDelta α β γ p q δ α β n m (l + 1)) u₃ u₁₃ u₂₃ := by
  have hshN : kdvQ3Delta α β γ p q δ (n + 1) m l =
      ((α ^ 2 - q ^ 2) / (α ^ 2 - p ^ 2)) * kdvQ3Delta α β γ p q δ n m l := by
    simp only [kdvQ3Delta_apply, zpow_add_one₀ ha, zpow_add_one₀ haq]
    field_simp
  have hshM : kdvQ3Delta α β γ p q δ n (m + 1) l =
      ((β ^ 2 - q ^ 2) / (β ^ 2 - p ^ 2)) * kdvQ3Delta α β γ p q δ n m l := by
    simp only [kdvQ3Delta_apply, zpow_add_one₀ hb, zpow_add_one₀ hbq]
    field_simp
  have hshL : kdvQ3Delta α β γ p q δ n m (l + 1) =
      ((γ ^ 2 - q ^ 2) / (γ ^ 2 - p ^ 2)) * kdvQ3Delta α β γ p q δ n m l := by
    simp only [kdvQ3Delta_apply, zpow_add_one₀ hc, zpow_add_one₀ hcq]
    field_simp
  simp only [kdvQ3FaceDelta_apply] at hd123_1 hd123_2 hd123_3 ⊢
  rw [hshN, hshM, hshL]
  exact kdvQ3_3d_consistency_core α β γ p q (kdvQ3Delta α β γ p q δ n m l) u₀ u₁ u₂ u₃
    ha hb hc hd12 hd13 hd23 hd123_1 hd123_2 hd123_3

/-- Rational non-vacuity witness for `kdvQ3_3d_consistency` (`\eqref{eq:Q3d}`, `(2.7)–(2.8)`). -/
theorem kdvQ3_3d_nonvacuous :
    ∃ (α β γ p q δ u₀ u₁ u₂ u₃ : ℚ) (n m l : ℤ),
      α ^ 2 - p ^ 2 ≠ 0 ∧ β ^ 2 - p ^ 2 ≠ 0 ∧ γ ^ 2 - p ^ 2 ≠ 0 ∧
      α ^ 2 - q ^ 2 ≠ 0 ∧ β ^ 2 - q ^ 2 ≠ 0 ∧ γ ^ 2 - q ^ 2 ≠ 0 ∧
      (α ^ 2 - p ^ 2) * u₁ - (β ^ 2 - p ^ 2) * u₂ - (α ^ 2 - β ^ 2) * u₀ ≠ 0 ∧
      (α ^ 2 - p ^ 2) * u₁ - (γ ^ 2 - p ^ 2) * u₃ - (α ^ 2 - γ ^ 2) * u₀ ≠ 0 ∧
      (β ^ 2 - p ^ 2) * u₂ - (γ ^ 2 - p ^ 2) * u₃ - (β ^ 2 - γ ^ 2) * u₀ ≠ 0 ∧
      (let u₁₂ := kdvQ3Step α β p q (kdvQ3FaceDelta α β γ p q δ α β n m l) u₀ u₁ u₂
       let u₁₃ := kdvQ3Step α γ p q (kdvQ3FaceDelta α β γ p q δ α γ n m l) u₀ u₁ u₃
       let u₂₃ := kdvQ3Step β γ p q (kdvQ3FaceDelta α β γ p q δ β γ n m l) u₀ u₂ u₃
       (β ^ 2 - p ^ 2) * u₁₂ - (γ ^ 2 - p ^ 2) * u₁₃ - (β ^ 2 - γ ^ 2) * u₁ ≠ 0 ∧
       (α ^ 2 - p ^ 2) * u₁₂ - (γ ^ 2 - p ^ 2) * u₂₃ - (α ^ 2 - γ ^ 2) * u₂ ≠ 0 ∧
       (α ^ 2 - p ^ 2) * u₁₃ - (β ^ 2 - p ^ 2) * u₂₃ - (α ^ 2 - β ^ 2) * u₃ ≠ 0 ∧
       kdvQ3Step β γ p q (kdvQ3FaceDelta α β γ p q δ β γ (n + 1) m l) u₁ u₁₂ u₁₃ =
         kdvQ3Step α γ p q (kdvQ3FaceDelta α β γ p q δ α γ n (m + 1) l) u₂ u₁₂ u₂₃ ∧
       kdvQ3Step β γ p q (kdvQ3FaceDelta α β γ p q δ β γ (n + 1) m l) u₁ u₁₂ u₁₃ =
         kdvQ3Step α β p q (kdvQ3FaceDelta α β γ p q δ α β n m (l + 1)) u₃ u₁₃ u₂₃) := by
  refine ⟨2, 3, 4, 0, 1, 1, 0, 1, 2, 3, 0, 0, 0, ?_⟩
  have hcons := kdvQ3_3d_consistency (2 : ℚ) 3 4 0 1 1 0 1 2 3 0 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [kdvQ3Step_apply, kdvQ3FaceDelta_apply, kdvQ3Delta_apply])
    (by norm_num [kdvQ3Step_apply, kdvQ3FaceDelta_apply, kdvQ3Delta_apply])
    (by norm_num [kdvQ3Step_apply, kdvQ3FaceDelta_apply, kdvQ3Delta_apply])
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    by norm_num [kdvQ3Step_apply, kdvQ3FaceDelta_apply, kdvQ3Delta_apply],
    by norm_num [kdvQ3Step_apply, kdvQ3FaceDelta_apply, kdvQ3Delta_apply],
    by norm_num [kdvQ3Step_apply, kdvQ3FaceDelta_apply, kdvQ3Delta_apply],
    hcons.1, hcons.2⟩

end KdVQ3Eq

end Papers.arxiv_2601_05565
