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

public import Papers.arxiv_2607_28808.CellMergingDefs

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Characteristic Polynomial of the Blended Cut-Cell Operator (`arXiv:2607.28808`, Section 3.2)

This module defines the characteristic polynomial `G_N(q; alpha, L, s)` (`\eqref{eq:GN}`,
`\eqref{eq:GN0}`) and proves the exact determinant factorization and characteristic-root multiset
identity for `blendedCellMergingMatrix` (`\eqref{eq:As}`) from Section 3.2 of Justo E. Karell,
*"Spectral Analysis and Redistribution Thresholds for Cut-Cell Finite-Volume Methods"*
(`arXiv:2607.28808`), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_28808.upwindMergedCharPoly`: characteristic polynomial `G_N(q; alpha, L, s)`
  governing the spectrum of `blendedCellMergingMatrix N c alpha (alpha * L) s`.
* `Papers.arxiv_2607_28808.one_mem_spectrum_blendedCellMergingMatrix`: invariance of the
  conservation eigenvalue `1` across all blending weights `s`.
* `Papers.arxiv_2607_28808.det_sub_blendedCellMergingMatrix_eval`: exact algebraic relation
  between `det ((eigenvalueOfRoot alpha (alpha * L) q) • 1 - A_s)` and
  `(upwindMergedCharPoly ...).eval q`.
* `Papers.arxiv_2607_28808.charpoly_roots_blendedCellMergingMatrix`: exact characteristic-root
  multiset correspondence for `blendedCellMergingMatrix`.

## Source correspondence

* Section 3.2 (`\eqref{eq:GN}`, `\eqref{eq:GN0}`): `upwindMergedCharPoly`,
  `upwindMergedCharPoly_zero_alpha`, `upwindMergedCharPoly_eq_monomial_sum`,
  `upwindMergedCharPoly_natDegree_and_leadingCoeff`, `one_mem_spectrum_blendedCellMergingMatrix`,
  `det_sub_blendedCellMergingMatrix_eval`, `charpoly_roots_blendedCellMergingMatrix`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Polynomial

namespace Papers.arxiv_2607_28808

/-! ### Characteristic polynomial `G_N(q; alpha, L, s)` of the blended operator -/

/-- Characteristic polynomial `G_N(q; alpha, L, s)` governing the spectrum of the scalar-blended
periodic cut-cell operator `blendedCellMergingMatrix N c alpha (alpha * L) s`. -/
@[expose] def upwindMergedCharPoly (N : ℕ) (alpha L s : ℂ) : Polynomial ℂ :=
  Polynomial.C s * Polynomial.X *
      (Polynomial.C (L * alpha ^ 2) * (Polynomial.X - 1) +
        Polynomial.C (L * alpha) * (2 * Polynomial.X ^ (N - 1) - Polynomial.X ^ (N - 2) - 1) +
        Polynomial.C L * (Polynomial.X ^ (N - 1) - 1) +
        Polynomial.C alpha * (1 - Polynomial.X) + (1 - Polynomial.X ^ (N - 1))) -
    Polynomial.C (L * (1 + alpha)) *
      (Polynomial.C alpha * (Polynomial.X - 1) + Polynomial.X ^ N - Polynomial.X)

/-- Definitional equation for `upwindMergedCharPoly`. -/
theorem upwindMergedCharPoly_def (N : ℕ) (alpha L s : ℂ) :
    upwindMergedCharPoly N alpha L s =
      Polynomial.C s * Polynomial.X *
          (Polynomial.C (L * alpha ^ 2) * (Polynomial.X - 1) +
            Polynomial.C (L * alpha) * (2 * Polynomial.X ^ (N - 1) - Polynomial.X ^ (N - 2) - 1) +
            Polynomial.C L * (Polynomial.X ^ (N - 1) - 1) +
            Polynomial.C alpha * (1 - Polynomial.X) + (1 - Polynomial.X ^ (N - 1))) -
        Polynomial.C (L * (1 + alpha)) *
          (Polynomial.C alpha * (Polynomial.X - 1) + Polynomial.X ^ N - Polynomial.X) := rfl

/-- Pointwise evaluation formula for `upwindMergedCharPoly`. -/
@[simp]
theorem upwindMergedCharPoly_eval (N : ℕ) (alpha L s q : ℂ) :
    (upwindMergedCharPoly N alpha L s).eval q =
      s * q * (L * alpha ^ 2 * (q - 1) + L * alpha * (2 * q ^ (N - 1) - q ^ (N - 2) - 1) +
        L * (q ^ (N - 1) - 1) + alpha * (1 - q) + (1 - q ^ (N - 1))) -
      L * (1 + alpha) * (alpha * (q - 1) + q ^ N - q) := by simp [upwindMergedCharPoly_def]

/-- `q = 1` is always a root of `upwindMergedCharPoly N alpha L s`. -/
theorem upwindMergedCharPoly_eval_one (N : ℕ) (alpha L s : ℂ) :
    (upwindMergedCharPoly N alpha L s).eval 1 = 0 := by rw [upwindMergedCharPoly_eval]; ring

/-- `IsRoot` form of `upwindMergedCharPoly_eval_one`. -/
theorem isRoot_upwindMergedCharPoly_one (N : ℕ) (alpha L s : ℂ) :
    (upwindMergedCharPoly N alpha L s).IsRoot 1 := by
  rw [Polynomial.IsRoot.def, upwindMergedCharPoly_eval_one]

/-- Constant term of `upwindMergedCharPoly N alpha L s` when `1 ≤ N`. -/
theorem upwindMergedCharPoly_eval_zero {N : ℕ} (hN : 1 ≤ N) (alpha L s : ℂ) :
    (upwindMergedCharPoly N alpha L s).eval 0 = L * alpha * (1 + alpha) := by
  rw [upwindMergedCharPoly_eval, zero_pow (by omega : N ≠ 0)]; ring

/-- Every root of `upwindMergedCharPoly N alpha L s` is nonzero when `1 ≤ N` and
`alpha ≠ 0`, `1 + alpha ≠ 0`, `L ≠ 0`. -/
theorem ne_zero_of_isRoot_upwindMergedCharPoly {N : ℕ} (hN : 1 ≤ N) {alpha L s q : ℂ}
    (hα : alpha ≠ 0) (h1α : 1 + alpha ≠ 0) (hL : L ≠ 0)
    (hq : (upwindMergedCharPoly N alpha L s).IsRoot q) : q ≠ 0 := by
  rintro rfl; rw [Polynomial.IsRoot.def, upwindMergedCharPoly_eval_zero hN] at hq
  exact mul_ne_zero (mul_ne_zero hL hα) h1α hq

/-- Polynomial factorization of `upwindMergedCharPoly` at `alpha = 0` for `1 ≤ N`. -/
theorem upwindMergedCharPoly_zero_alpha_poly {N : ℕ} (hN : 1 ≤ N) (L s : ℂ) :
    upwindMergedCharPoly N 0 L s =
      Polynomial.C (L - (L - 1) * s) * (Polynomial.X * (1 - Polynomial.X ^ (N - 1))) := by
  apply Polynomial.funext; intro q
  have hqN : q ^ N = q * q ^ (N - 1) := by rw [← pow_succ', Nat.sub_add_cancel hN]
  simp only [upwindMergedCharPoly_eval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, hqN]; ring

/-- Evaluation of `upwindMergedCharPoly` at `alpha = 0` for `1 ≤ N`. -/
theorem upwindMergedCharPoly_zero_alpha {N : ℕ} (hN : 1 ≤ N) (L s q : ℂ) :
    (upwindMergedCharPoly N 0 L s).eval q = q * (1 - q ^ (N - 1)) * (L - (L - 1) * s) := by
  rw [upwindMergedCharPoly_zero_alpha_poly hN]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_pow]; ring

/-- Expanded monomial form of `upwindMergedCharPoly N alpha L s` when `2 ≤ N`. -/
theorem upwindMergedCharPoly_eq_monomial_sum {N : ℕ} (hN : 2 ≤ N) (alpha L s : ℂ) :
    upwindMergedCharPoly N alpha L s =
      Polynomial.C (s * (2 * L * alpha + L - 1) - L * (1 + alpha)) * Polynomial.X ^ N +
        Polynomial.C (-s * L * alpha) * Polynomial.X ^ (N - 1) +
        Polynomial.C (s * alpha * (L * alpha - 1)) * Polynomial.X ^ 2 +
        Polynomial.C ((L - (L - 1) * s) + alpha * (s * (1 - L) - L * alpha * (1 + s))) *
          Polynomial.X + Polynomial.C (L * alpha * (1 + alpha)) := by
  apply Polynomial.funext; intro q
  have hqN : q * q ^ (N - 1) = q ^ N := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ N)]
  have hqN1 : q * q ^ (N - 2) = q ^ (N - 1) := by
    rw [← pow_succ', show N - 2 + 1 = N - 1 by omega]
  simp only [upwindMergedCharPoly_eval, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  linear_combination (s * (2 * L * alpha + L - 1)) * hqN - (s * L * alpha) * hqN1

/-- Leading degree-`N` coefficient of `upwindMergedCharPoly N alpha L s` when `4 ≤ N`. -/
theorem upwindMergedCharPoly_coeff_top {N : ℕ} (hN : 4 ≤ N) (alpha L s : ℂ) :
    (upwindMergedCharPoly N alpha L s).coeff N =
      s * (2 * L * alpha + L - 1) - L * (1 + alpha) := by
  rw [upwindMergedCharPoly_eq_monomial_sum (by omega : 2 ≤ N)]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  simp [show N ≠ N - 1 by omega, show N ≠ 2 by omega, show (1 : ℕ) ≠ N by omega,
    show N ≠ 0 by omega]

private lemma upwindMergedCharPoly_coeff_gt_eq_zero {N : ℕ} (hN : 2 ≤ N) (alpha L s : ℂ)
    {k : ℕ} (hk : N < k) : (upwindMergedCharPoly N alpha L s).coeff k = 0 := by
  rw [upwindMergedCharPoly_eq_monomial_sum hN]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  simp [show k ≠ N by omega, show k ≠ N - 1 by omega, show k ≠ 2 by omega,
    show (1 : ℕ) ≠ k by omega, show k ≠ 0 by omega]

/-- Degree and leading coefficient of `upwindMergedCharPoly N alpha L s` when `4 ≤ N` and its
degree-`N` coefficient is nonzero. -/
theorem upwindMergedCharPoly_natDegree_and_leadingCoeff {N : ℕ} (hN : 4 ≤ N) {alpha L s : ℂ}
    (hc : s * (2 * L * alpha + L - 1) - L * (1 + alpha) ≠ 0) :
    (upwindMergedCharPoly N alpha L s).natDegree = N ∧
      (upwindMergedCharPoly N alpha L s).leadingCoeff =
        s * (2 * L * alpha + L - 1) - L * (1 + alpha) := by
  have hcN : (upwindMergedCharPoly N alpha L s).coeff N ≠ 0 := by
    rwa [upwindMergedCharPoly_coeff_top hN]
  have hdeg : (upwindMergedCharPoly N alpha L s).natDegree = N :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦
      upwindMergedCharPoly_coeff_gt_eq_zero (by omega) alpha L s hk)
      (Polynomial.le_natDegree_of_ne_zero hcN)
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, upwindMergedCharPoly_coeff_top hN]⟩

/-! ### Exact determinant and characteristic-root identities for `blendedCellMergingMatrix` -/

/-- Conservation eigenvalue `1` belongs to `spectrum ℂ ((blendedCellMergingMatrix ...).map ofReal)`
whenever `1 + alpha ≠ 0`. -/
theorem one_mem_spectrum_blendedCellMergingMatrix (N : ℕ) [NeZero N] (c : Fin N)
    {alpha : ℝ} (h1α : 1 + alpha ≠ 0) (lam s : ℝ) :
    (1 : ℂ) ∈ spectrum ℂ ((blendedCellMergingMatrix N c alpha lam s).map Complex.ofReal) := by
  set A : Matrix (Fin N) (Fin N) ℂ :=
    (blendedCellMergingMatrix N c alpha lam s).map Complex.ofReal
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun _ ↦ 1, fun h ↦ by have h0 := congrFun h 0; simp at h0, funext fun i ↦ ?_⟩
  have hconst := congrArg (fun v : Fin N → ℝ ↦ (v i : ℂ))
    (blendedCellMergingMatrix_mulVec_const N c h1α lam s 1)
  simp only [Matrix.mulVec, dotProduct, Function.const_apply, mul_one, Complex.ofReal_sum] at hconst
  rw [Matrix.mulVec, dotProduct]
  simp only [mul_one, Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.one_apply,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply, sub_eq_zero]
  simpa [A, Matrix.mulVec, dotProduct, ← Complex.ofReal_sum] using hconst.symm

private lemma det_replace_col_zero_merged {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    {v : Fin (m + 1) → ℂ} (hv0 : v 0 = 1) :
    (Matrix.of fun i j ↦ if j = 0 then (M.mulVec v) i else M i j).det = M.det := by
  let step : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun k ↦
    Matrix.of fun i j ↦ if j = 0 then M i 0 + ∑ r ∈ Finset.range k,
      if hr : r + 1 < m + 1 then v ⟨r + 1, hr⟩ * M i ⟨r + 1, hr⟩ else 0 else M i j
  have hstep : ∀ k, (step k).det = M.det := fun k ↦ by
    induction k with
    | zero => congr 1; ext i j; by_cases hj : j = 0 <;> simp [step, hj]
    | succ k ih =>
      by_cases hk : k + 1 < m + 1
      · let j₀ : Fin (m + 1) := ⟨k + 1, hk⟩
        have hj₀ : (0 : Fin (m + 1)) ≠ j₀ := Fin.ne_of_val_ne (Nat.zero_ne_add_one k)
        have hcol : step (k + 1) =
            (step k).updateCol 0 ((step k).col 0 + v j₀ • (step k).col j₀) := by
          ext i j; by_cases hj : j = 0
          · subst hj; simp only [step, Matrix.of_apply, Matrix.updateCol_apply, ↓reduceIte,
              Pi.add_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul]
            rw [Finset.sum_range_succ, dite_eq_left hk]; simp only [hj₀.symm, ↓reduceIte, j₀]; ring
          · simp [step, hj]
        have hcol_eq : ∀ i : Fin (m + 1), ((step k).updateCol 0 ((step k).col j₀)) i 0 =
            ((step k).updateCol 0 ((step k).col j₀)) i j₀ := fun i ↦ by simp [hj₀.symm]
        rw [hcol, Matrix.det_updateCol_add,
          show (step k).updateCol 0 ((step k).col 0) = step k by
            ext i j; by_cases hj : j = 0 <;> simp [hj],
          Matrix.det_updateCol_smul, ih, Matrix.det_zero_of_column_eq hj₀ hcol_eq,
          mul_zero, add_zero]
      · rw [show step (k + 1) = step k by
          ext i j; by_cases hj : j = 0
          · subst hj; simp only [step, Matrix.of_apply, ↓reduceIte]
            rw [Finset.sum_range_succ, dite_eq_right hk, add_zero]
          · simp [step, hj], ih]
  convert hstep m using 2; ext i j; simp only [step, Matrix.of_apply]; split_ifs with hj
  · subst hj; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hv0, mul_one]
    congr 1; rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' : r < m := Finset.mem_range.mp hr
    rw [dite_eq_left (Nat.succ_lt_succ hr'), dite_eq_left hr']; simp only [Fin.succ_mk, mul_comm]
  · rfl

private def boundaryInteriorEquiv (m : ℕ) : Fin 2 ⊕ Fin m ≃ Fin (m + 2) where
  toFun | Sum.inl 0 => 0 | Sum.inl 1 => Fin.last (m + 1) | Sum.inr k => ⟨k.1 + 1, by omega⟩
  invFun i := if _ : i.1 = 0 then Sum.inl 0
    else if _ : i.1 = m + 1 then Sum.inl 1 else Sum.inr ⟨i.1 - 1, by omega⟩
  left_inv x := by rcases x with a | k; · fin_cases a <;> simp [Fin.last]
                   · dsimp; split_ifs <;> [omega; congr 1]
  right_inv i := by dsimp; split_ifs with h0 h1
                    · exact Fin.ext h0.symm
                    · exact Fin.ext h1.symm
                    · ext; dsimp; omega

private lemma blendedCellMergingMatrix_map_mulVec_zero {N : ℕ} [NeZero N]
    (alpha lam s : ℝ) (u : Fin N → ℂ) (i : Fin N) :
    let uHat : Fin N → ℂ := fun r ↦
      if r = 0 then ((1 - lam / alpha : ℝ) : ℂ) * u 0 + ((lam / alpha : ℝ) : ℂ) * u (0 - 1)
      else ((1 - lam : ℝ) : ℂ) * u r + (lam : ℂ) * u (r - 1)
    ((blendedCellMergingMatrix N 0 alpha lam s).map Complex.ofReal).mulVec u i =
      if i = 0 - 1 ∨ i = 0 then ((1 - s : ℝ) : ℂ) * uHat i +
        (s : ℂ) * ((uHat (0 - 1) + (alpha : ℂ) * uHat 0) / (1 + (alpha : ℂ)))
      else uHat i := by
  intro uHat
  have huHat : ∀ r : Fin N,
      ((cutCellUpwindMatrix N 0 alpha lam).map Complex.ofReal).mulVec u r = uHat r := fun r ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, cutCellUpwindMatrix_apply,
      Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single r (fun _ _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (r - 1) (fun _ _ hx ↦ by simp [hx])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hr : r = 0 <;> simp [uHat, hr]
  have hmerge : ∀ w : Fin N → ℂ, ((mergeMatrix N 0 alpha).map Complex.ofReal).mulVec w i =
      if i = 0 - 1 ∨ i = 0 then (w (0 - 1) + (alpha : ℂ) * w 0) / (1 + (alpha : ℂ))
      else w i := fun w ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, mergeMatrix_apply]
    split_ifs with hi
    · simp only [Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single (-1) (fun _ _ hx ↦ by simp [sub_eq_add_neg, hx])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single 0 (fun _ _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [sub_eq_add_neg, zero_add, ↓reduceIte]; push_cast; ring
    · rw [Finset.sum_eq_single i (fun _ _ hx ↦ by simp [hx])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  have hmap : (blendedCellMergingMatrix N 0 alpha lam s).map Complex.ofReal =
      ((1 - s : ℝ) : ℂ) • (cutCellUpwindMatrix N 0 alpha lam).map Complex.ofReal +
        (s : ℂ) • ((mergeMatrix N 0 alpha).map Complex.ofReal *
          (cutCellUpwindMatrix N 0 alpha lam).map Complex.ofReal) := by
    ext r c'; simp only [blendedCellMergingMatrix_def, cellMergingMatrix_def, Matrix.map_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_sum]
  rw [hmap, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    show ((cutCellUpwindMatrix N 0 alpha lam).map Complex.ofReal).mulVec u = uHat from
      funext huHat, hmerge uHat]
  split_ifs <;> [rfl; (push_cast; ring)]

/-- Exact determinant identity bridging `blendedCellMergingMatrix N c alpha (alpha * L) s` and
`upwindMergedCharPoly N alpha L s` for `4 ≤ N`, `1 + alpha ≠ 0`, and `q ≠ 0`. -/
theorem det_sub_blendedCellMergingMatrix_eval {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin N)
    {alpha : ℝ} (h1α : 1 + alpha ≠ 0) (L s : ℝ) {q : ℂ} (hq : q ≠ 0) :
    ((eigenvalueOfRoot alpha (alpha * L) q) • (1 : Matrix (Fin N) (Fin N) ℂ) -
        (blendedCellMergingMatrix N c alpha (alpha * L) s).map Complex.ofReal).det *
      ((1 + (alpha : ℂ)) * q ^ N) =
      ((alpha * L : ℂ) ^ (N - 1)) * (upwindMergedCharPoly N alpha L s).eval q := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm : 2 ≤ m := by omega
  have hre : Matrix.reindex (Equiv.addLeft c).symm (Equiv.addLeft c).symm
        ((eigenvalueOfRoot alpha (alpha * L) q) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) -
          (blendedCellMergingMatrix (m + 2) c alpha (alpha * L) s).map Complex.ofReal) =
      (eigenvalueOfRoot alpha (alpha * L) q) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) -
        (blendedCellMergingMatrix (m + 2) 0 alpha (alpha * L) s).map Complex.ofReal := by
    ext i j
    have h1 : blendedCellMergingMatrix (m + 2) c alpha (alpha * L) s (c + i) (c + j) =
        blendedCellMergingMatrix (m + 2) 0 alpha (alpha * L) s i j := by
      simpa [Matrix.reindex_apply] using congrArg
        (fun X : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ ↦ X i j)
        (blendedCellMergingMatrix_reindex (m + 2) c alpha (alpha * L) s)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.coe_addLeft,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.map_apply, h1]
    simp
  rw [← Matrix.det_reindex_self (Equiv.addLeft c).symm, hre]
  let last : Fin (m + 2) := Fin.last (m + 1)
  have h0_sub_1 : (0 - 1 : Fin (m + 2)) = last := by ext; simp [last]
  have hlast_ne0 : last ≠ (0 : Fin (m + 2)) := Fin.ne_of_val_ne (by simp [last])
  by_cases hα : alpha = 0
  · subst hα
    have hzero_row : ∀ j : Fin (m + 2),
        ((eigenvalueOfRoot (0 : ℝ) ((0 : ℝ) * L) q) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) -
          (blendedCellMergingMatrix (m + 2) 0 0 (0 * L) s).map Complex.ofReal) last j = 0 := by
      intro j
      have hcol : ((blendedCellMergingMatrix (m + 2) 0 0 (0 * L) s).map Complex.ofReal) last j =
          (((blendedCellMergingMatrix (m + 2) 0 0 (0 * L) s).map Complex.ofReal).mulVec
            (Pi.single j 1)) last := by rw [Matrix.mulVec_single_one]; rfl
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hcol,
        blendedCellMergingMatrix_map_mulVec_zero, eigenvalueOfRoot_def]
      simp only [h0_sub_1, true_or, ↓reduceIte, hlast_ne0, Pi.single_apply]; split_ifs <;> simp_all
    rw [Matrix.det_eq_zero_of_row_eq_zero last hzero_row, zero_mul,
      Complex.ofReal_zero, zero_mul, zero_pow (by omega : m + 2 - 1 ≠ 0), zero_mul]
  · set M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := (eigenvalueOfRoot alpha (alpha * L) q) • 1 -
      (blendedCellMergingMatrix (m + 2) 0 alpha (alpha * L) s).map Complex.ofReal
    let v : Fin (m + 2) → ℂ := fun j ↦ if j = last then 0 else q ^ (j : ℕ)
    have hv0 : v 0 = 1 := by simp [v, hlast_ne0.symm]
    let M' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
      Matrix.of fun i j ↦ if j = 0 then (M.mulVec v) i else M i j
    rw [← det_replace_col_zero_merged M hv0]; change M'.det * _ = _
    let e := boundaryInteriorEquiv m
    rw [← Matrix.det_reindex_self e.symm M']
    set B := Matrix.reindex e.symm e.symm M'
    have hM_mul : ∀ (u : Fin (m + 2) → ℂ) (i : Fin (m + 2)), (M.mulVec u) i =
        eigenvalueOfRoot alpha (alpha * L) q * u i -
          ((blendedCellMergingMatrix (m + 2) 0 alpha (alpha * L) s).map Complex.ofReal).mulVec
            u i := fun u i ↦ by simp [M, Matrix.sub_mulVec, Matrix.smul_mulVec]
    have hM'_col : ∀ (i j : Fin (m + 2)), j ≠ 0 → M' i j = (M.mulVec (Pi.single j 1)) i :=
      fun i j hj ↦ by rw [Matrix.mulVec_single_one]; simp [M', hj, Matrix.col_apply]
    have hlam_div : (alpha * L) / alpha = L := mul_div_cancel_left₀ L hα
    have hk_ne_last : ∀ k : Fin m, (⟨k.1 + 1, by omega⟩ : Fin (m + 2)) ≠ last :=
      fun k ↦ Fin.ne_of_val_ne (by dsimp [last]; omega)
    have hk_ne_0 : ∀ k : Fin m, (⟨k.1 + 1, by omega⟩ : Fin (m + 2)) ≠ 0 :=
      fun k ↦ Fin.ne_of_val_ne (by dsimp; omega)
    have hkprev_ne_last : ∀ k : Fin m, (⟨k.1, by omega⟩ : Fin (m + 2)) ≠ last :=
      fun k ↦ Fin.ne_of_val_ne (by dsimp [last]; omega)
    have hint_sub : ∀ k : Fin m, (⟨k.1 + 1, by omega⟩ : Fin (m + 2)) - 1 = ⟨k.1, by omega⟩ :=
      fun k ↦ by ext; rw [Fin.val_sub_one_of_ne_zero (hk_ne_0 k)]; dsimp
    have hB21 : B.toBlocks₂₁ = 0 := by
      ext k a; fin_cases a
      · change M' ⟨k.1 + 1, _⟩ 0 = 0
        simp only [M', Matrix.of_apply, ↓reduceIte, hM_mul,
          blendedCellMergingMatrix_map_mulVec_zero, h0_sub_1, hk_ne_last k, hk_ne_0 k, or_self,
          hint_sub k, v, hkprev_ne_last k, eigenvalueOfRoot_def]; push_cast; field_simp; ring
      · change M' ⟨k.1 + 1, _⟩ last = 0
        rw [hM'_col _ _ hlast_ne0, hM_mul, blendedCellMergingMatrix_map_mulVec_zero]
        simp [h0_sub_1, hk_ne_last k, hk_ne_0 k, hint_sub k, hkprev_ne_last k]
    have hB_det : B.det = B.toBlocks₁₁.det * B.toBlocks₂₂.det := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]; rw [hB21, Matrix.det_fromBlocks_zero₂₁]
    have hB22_det : B.toBlocks₂₂.det = (((alpha * L : ℝ) : ℂ) / q) ^ m := by
      rw [Matrix.det_of_isLowerTriangular _ fun k l hkl ↦ by
        change M' ⟨k.1 + 1, by omega⟩ ⟨l.1 + 1, by omega⟩ = 0
        have hklt : k.1 < l.1 := hkl
        have hne1 : (⟨k.1 + 1, by omega⟩ : Fin (m + 2)) ≠ ⟨l.1 + 1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have hne2 : (⟨k.1, by omega⟩ : Fin (m + 2)) ≠ ⟨l.1 + 1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        rw [hM'_col _ _ (hk_ne_0 l), hM_mul, blendedCellMergingMatrix_map_mulVec_zero]
        simp [h0_sub_1, hk_ne_last k, hk_ne_0 k, hint_sub k, hne1, hne2]]
      have hdiag : ∀ k : Fin m, B.toBlocks₂₂ k k = ((alpha * L : ℝ) : ℂ) / q := fun k ↦ by
        change M' ⟨k.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ = _
        have hne3 : (⟨k.1, by omega⟩ : Fin (m + 2)) ≠ ⟨k.1 + 1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        rw [hM'_col _ _ (hk_ne_0 k), hM_mul, blendedCellMergingMatrix_map_mulVec_zero]
        simp only [h0_sub_1, hk_ne_last k, hk_ne_0 k, or_self, ↓reduceIte, hint_sub k,
          Pi.single_eq_same, Pi.single_eq_of_ne hne3, eigenvalueOfRoot_def]
        push_cast; ring
      simp [hdiag, div_pow]
    let penult : Fin (m + 2) := ⟨m, by omega⟩
    have hlast_sub : last - 1 = penult := by
      ext; rw [Fin.val_sub_one_of_ne_zero hlast_ne0]; simp [last, penult]
    have hpenult_ne_last : penult ≠ last := Fin.ne_of_val_ne (by simp [penult, last])
    have hv_last : v last = 0 := by simp [v]
    have hv_penult : v penult = q ^ m := by simp [v, hpenult_ne_last, penult]
    let Q_v : ℂ := (((alpha * L : ℝ) : ℂ) * q ^ m + (alpha : ℂ) * ((1 - L : ℝ) : ℂ)) /
      (1 + (alpha : ℂ))
    let Q_w : ℂ := (((1 - alpha * L : ℝ) : ℂ) + (alpha : ℂ) * (L : ℂ)) / (1 + (alpha : ℂ))
    have hB11_00 : B.toBlocks₁₁ 0 0 = eigenvalueOfRoot alpha (alpha * L) q -
        (((1 - s : ℝ) : ℂ) * ((1 - L : ℝ) : ℂ) + (s : ℂ) * Q_v) := by
      change M' 0 0 = _; dsimp only [Q_v]
      simp only [M', Matrix.of_apply, ↓reduceIte, hM_mul, blendedCellMergingMatrix_map_mulVec_zero,
        h0_sub_1, or_true, hlast_ne0, hlast_sub, hlam_div, hv0, hv_last, hv_penult]; ring
    have hB11_10 : B.toBlocks₁₁ 1 0 =
        -(((1 - s : ℝ) : ℂ) * (((alpha * L : ℝ) : ℂ) * q ^ m) + (s : ℂ) * Q_v) := by
      change M' last 0 = _; dsimp only [Q_v]
      simp only [M', Matrix.of_apply, ↓reduceIte, hM_mul, blendedCellMergingMatrix_map_mulVec_zero,
        h0_sub_1, true_or, hlast_ne0, hlast_sub, hlam_div, hv0, hv_last, hv_penult]; ring
    have hB11_01 : B.toBlocks₁₁ 0 1 = -(((1 - s : ℝ) : ℂ) * (L : ℂ) + (s : ℂ) * Q_w) := by
      change M' 0 last = _; dsimp only [Q_w]
      rw [hM'_col _ _ hlast_ne0, hM_mul, blendedCellMergingMatrix_map_mulVec_zero]
      simp only [h0_sub_1, or_true, ↓reduceIte, hlast_ne0, hlast_sub, hlam_div, Pi.single_eq_same,
        Pi.single_eq_of_ne hlast_ne0.symm, Pi.single_eq_of_ne hpenult_ne_last]; ring
    have hB11_11 : B.toBlocks₁₁ 1 1 = eigenvalueOfRoot alpha (alpha * L) q -
        (((1 - s : ℝ) : ℂ) * ((1 - alpha * L : ℝ) : ℂ) + (s : ℂ) * Q_w) := by
      change M' last last = _; dsimp only [Q_w]
      rw [hM'_col _ _ hlast_ne0, hM_mul, blendedCellMergingMatrix_map_mulVec_zero]
      simp only [h0_sub_1, true_or, ↓reduceIte, hlast_ne0, hlast_sub, hlam_div, Pi.single_eq_same,
        Pi.single_eq_of_ne hlast_ne0.symm, Pi.single_eq_of_ne hpenult_ne_last]; ring
    have h1αC : (1 + (alpha : ℂ)) ≠ 0 := by exact_mod_cast h1α
    have hqm : q ^ m ≠ 0 := pow_ne_zero m hq
    rw [hB_det, Matrix.det_fin_two, hB11_00, hB11_11, hB11_01, hB11_10, hB22_det, div_pow,
      eigenvalueOfRoot_def, upwindMergedCharPoly_eval]
    dsimp only [Q_v, Q_w]; simp only [Nat.add_sub_cancel_right, show m + 2 - 1 = m + 1 by omega]
    rw [show q ^ (m + 2) = q ^ m * q ^ 2 by ring, show q ^ (m + 1) = q ^ m * q by ring,
      show ((alpha * L : ℂ) ^ (m + 1)) = ((alpha * L : ℂ) ^ m) * (alpha * L : ℂ) by ring]
    push_cast; field_simp; ring

private lemma multiset_prod_map_div_merged {α : Type*} (s : Multiset α) (f g : α → ℂ)
    (hg : ∀ x ∈ s, g x ≠ 0) :
    (s.map fun x ↦ f x / g x).prod = (s.map f).prod / (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.prod_cons, ih fun x hx ↦ hg x (Multiset.mem_cons_of_mem hx),
      div_mul_div_comm]

/-- Exact characteristic-polynomial root-multiset identity: for `4 ≤ N`, `alpha ≠ 0`,
`1 + alpha ≠ 0`, `L ≠ 0`, and nonzero degree-`N` coefficient of `upwindMergedCharPoly`, the
characteristic roots of `(blendedCellMergingMatrix N c alpha (alpha * L) s).map ofReal` are the
image of `(upwindMergedCharPoly N alpha L s).roots` under `eigenvalueOfRoot alpha (alpha * L)`. -/
theorem charpoly_roots_blendedCellMergingMatrix {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin N)
    {alpha L s : ℝ} (hα : alpha ≠ 0) (h1α : 1 + alpha ≠ 0) (hL : L ≠ 0)
    (hc : (upwindMergedCharPoly N (alpha : ℂ) (L : ℂ) (s : ℂ)).coeff N ≠ 0) :
    ((blendedCellMergingMatrix N c alpha (alpha * L) s).map Complex.ofReal).charpoly.roots =
      (upwindMergedCharPoly N (alpha : ℂ) (L : ℂ) (s : ℂ)).roots.map
        (eigenvalueOfRoot alpha (alpha * L)) := by
  classical
  set A : Matrix (Fin N) (Fin N) ℂ :=
    (blendedCellMergingMatrix N c alpha (alpha * L) s).map Complex.ofReal
  set G : Polynomial ℂ := upwindMergedCharPoly N (alpha : ℂ) (L : ℂ) (s : ℂ)
  obtain ⟨hGdeg, _⟩ := upwindMergedCharPoly_natDegree_and_leadingCoeff hN
    (by rwa [← upwindMergedCharPoly_coeff_top hN])
  have hGne : G ≠ 0 := fun h ↦ hc (by simp [G, h])
  have hGsplit : G = Polynomial.C G.leadingCoeff *
      (G.roots.map fun q ↦ Polynomial.X - Polynomial.C q).prod :=
    (IsAlgClosed.splits G).eq_prod_roots
  have hGcard : G.roots.card = N := by
    rw [← hGdeg]; exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits G)
  have hαC : (alpha : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have h1αC : (1 : ℂ) + (alpha : ℂ) ≠ 0 := by exact_mod_cast h1α
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have hG0 : G.eval 0 = (L : ℂ) * (alpha : ℂ) * (1 + (alpha : ℂ)) :=
    upwindMergedCharPoly_eval_zero (by omega) _ _ _
  have hroots_ne : ∀ q ∈ G.roots, q ≠ 0 := fun q hq ↦
    ne_zero_of_isRoot_upwindMergedCharPoly (by omega) hαC h1αC hLC
      ((Polynomial.mem_roots hGne).mp hq)
  set Q : Polynomial ℂ := ((G.roots.map (eigenvalueOfRoot alpha (alpha * L))).map
      fun μ ↦ Polynomial.X - Polynomial.C μ).prod
  have hQ_eval : ∀ z : ℂ, z ≠ 0 →
      Q.eval (eigenvalueOfRoot alpha (alpha * L) z) =
        A.charpoly.eval (eigenvalueOfRoot alpha (alpha * L) z) := fun z hz ↦ by
    rw [Matrix.eval_charpoly, Matrix.scalar_apply,
      show Matrix.diagonal (fun _ : Fin N ↦ eigenvalueOfRoot alpha (alpha * L) z) =
        eigenvalueOfRoot alpha (alpha * L) z • (1 : Matrix (Fin N) (Fin N) ℂ) by
          ext i j; by_cases hij : i = j <;> simp [hij]]
    have hdet := det_sub_blendedCellMergingMatrix_eval hN c h1α L s hz
    simp only [Q, Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hterm : ∀ q ∈ G.roots,
        eigenvalueOfRoot alpha (alpha * L) z - eigenvalueOfRoot alpha (alpha * L) q =
          (((alpha * L : ℝ) : ℂ) / z) * ((z - q) / (0 - q)) := fun q hq ↦ by
      have hq0 := hroots_ne q hq; simp only [eigenvalueOfRoot_def]; push_cast; field_simp; ring
    rw [Multiset.map_congr rfl hterm, Multiset.prod_map_mul, Multiset.map_const',
      Multiset.prod_replicate, hGcard,
      multiset_prod_map_div_merged G.roots (fun q ↦ z - q) (fun q ↦ 0 - q)
        fun q hq ↦ sub_ne_zero.mpr (hroots_ne q hq).symm]
    have hev_z : G.leadingCoeff * (G.roots.map fun q ↦ z - q).prod = G.eval z := by
      conv_rhs => rw [hGsplit]; simp [Polynomial.eval_multiset_prod]
    have hev_0 : G.leadingCoeff * (G.roots.map fun q ↦ 0 - q).prod = G.eval 0 := by
      conv_rhs => rw [hGsplit]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X]
    have hquot : (G.roots.map fun q ↦ z - q).prod / (G.roots.map fun q ↦ 0 - q).prod =
        G.eval z / G.eval 0 := by
      rw [← mul_div_mul_left _ _ (Polynomial.leadingCoeff_ne_zero.mpr hGne), hev_z, hev_0]
    rw [hquot, hG0, div_pow]
    have hNpow : ((alpha * L : ℂ) ^ N) = ((alpha * L : ℂ) ^ (N - 1)) * (alpha * L : ℂ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
    apply mul_right_cancel₀ (mul_ne_zero h1αC (pow_ne_zero N hz))
    change _ = ((eigenvalueOfRoot alpha (alpha * L) z) • (1 : Matrix (Fin N) (Fin N) ℂ) - A).det *
      ((1 + (alpha : ℂ)) * z ^ N)
    rw [hdet]; push_cast at hNpow ⊢; field_simp; linear_combination G.eval z * hNpow
  have hpoly_eq : A.charpoly = Q := by
    by_contra hne
    have hdiff : A.charpoly - Q ≠ 0 := sub_ne_zero.mpr hne
    let u : ℕ → ℂ := fun n ↦
      eigenvalueOfRoot alpha (alpha * L) (((alpha : ℂ) * (L : ℂ)) / (n + 1 : ℂ))
    have hu_inj : Function.Injective u := fun m' n hmn ↦ by
      have hm1 : (m' : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m'
      have hn1 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
      have h1 : (m' : ℂ) + 1 = (n : ℂ) + 1 := by
        dsimp [u] at hmn; rw [eigenvalueOfRoot_def, eigenvalueOfRoot_def] at hmn
        field_simp at hmn; linear_combination hmn
      exact Nat.cast_injective (add_right_cancel h1)
    obtain ⟨μ, ⟨n, rfl⟩, hnot⟩ := (Set.infinite_range_of_injective hu_inj).exists_notMem_finset
      (A.charpoly - Q).roots.toFinset
    have hzn : (((alpha : ℂ) * (L : ℂ)) / (n + 1 : ℂ)) ≠ 0 :=
      div_ne_zero (mul_ne_zero hαC hLC) (Nat.cast_add_one_ne_zero n)
    exact hnot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdiff).mpr
      (by rw [Polynomial.IsRoot.def, Polynomial.eval_sub, hQ_eval _ hzn, sub_self])))
  rw [hpoly_eq]; exact Polynomial.roots_multiset_prod_X_sub_C _

end Papers.arxiv_2607_28808
