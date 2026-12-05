/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Guo, Nanxi Pan, Li Li, Yangyang
   Chen, "Signless Laplacian spectral conditions for rainbow matchings in a collection of
   bipartite graphs", arXiv:2608.26712, https://arxiv.org/abs/2608.26712. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26712.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Quotient Matrix Characteristic Polynomial for $H_r$ (`arXiv:2608.26712`)

This module computes the characteristic polynomial `(quotientMatrixHr k a b r).charpoly` from
Section 4 of Guo, Pan, Li, and Chen, *Signless Laplacian spectral conditions for rainbow matchings
in a collection of bipartite graphs* (`arXiv:2608.26712`, v2; `Main.tex:310-311`), under standard
Lean axioms.
-/

namespace Papers.arxiv_2608_26712

open Matrix Polynomial

public section

private theorem det_fin_four_sparse {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (h01 : M 0 1 = 0) (h10 : M 1 0 = 0) (h13 : M 1 3 = 0)
    (h23 : M 2 3 = 0) (h31 : M 3 1 = 0) (h32 : M 3 2 = 0) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 2 * M 2 1 * M 3 3) -
      M 0 2 * (M 1 1 * M 2 0 * M 3 3) -
      M 0 3 * (M 1 1 * M 2 2 * M 3 0 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove,
    h01, h10, h13, h23, h31, h32]
  ring

/-- The characteristic polynomial of the quotient matrix `quotientMatrixHr k a b r` equals
`charPolyHr k a b r = X * cubicFactorHr k a b r`. -/
theorem charpoly_quotientMatrixHr {k a b r : ℕ} (hka : k ≤ a) (hkb : k ≤ b)
    (hr2 : r ≤ k - 1) :
    (quotientMatrixHr k a b r).charpoly = charPolyHr k a b r := by
  have hb_sub : ((b - (k - r) : ℕ) : ℝ) = (b : ℝ) - ((k - r : ℕ) : ℝ) :=
    Nat.cast_sub (by omega)
  have ha_sub : ((a - (r - 1) : ℕ) : ℝ) = (a : ℝ) - ((r - 1 : ℕ) : ℝ) :=
    Nat.cast_sub (by omega)
  rw [Matrix.charpoly, det_fin_four_sparse _
    (by simp [Matrix.charmatrix, quotientMatrixHr_def])
    (by simp [Matrix.charmatrix, quotientMatrixHr_def])
    (by simp [Matrix.charmatrix, quotientMatrixHr_def])
    (by simp [Matrix.charmatrix, quotientMatrixHr_def])
    (by simp [Matrix.charmatrix, quotientMatrixHr_def])
    (by simp [Matrix.charmatrix, quotientMatrixHr_def])]
  simp [quotientMatrixHr_def, charPolyHr_def, cubicFactorHr_def, hb_sub, ha_sub, map_ofNat]
  ring

end

end Papers.arxiv_2608_26712
