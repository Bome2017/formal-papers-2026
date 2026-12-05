module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "The two-step spectral
   locus of the octonionic structure operator", arXiv:2610.26613,
   https://arxiv.org/abs/2610.26613v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Papers.arxiv_2610_26613.FourSectorPolys

import Mathlib.Algebra.MvPolynomial.Funext
import Papers.arxiv_2610_26613.FourSectorReducedDet

/-!
# General Study Determinant, Rational Polynomial Identity, and Invertibility of $M_h - \hat{q} I_7$

This module lifts the reduced $a_2 = 0$ Study determinant formula of
`Papers.arxiv_2610_26613.FourSectorReducedDet` to arbitrary quaternions $\hat{q} \in \mathbb{H}$
by $\mathrm{Sp}(1)$ unitary conjugation preserving $M_h$, establishes strict positivity and
invertibility whenever $a_3 \ne 0$, and upgrades the determinant evaluation to an exact identity in
the rational polynomial ring $\mathbb{Q}[a_0, a_1, a_2, a_3]$:

1. **Unitary rotation lift**: conjugating `MhPencil q` by block-diagonal unitary matrices
   $(u I_7, \mathrm{diag}(R_4, R_3))$ with $u = c + s \mathbf{k} \in \mathrm{Sp}(1)$ rotates
   $(a_1, a_2)$ to $(\sqrt{a_1^2 + a_2^2}, 0)$, proving
   $\mathrm{Sdet}(M_h - \hat{q} I_7) = |\hat{q}|^2 Q_{12}(a_0, a_1^2 + a_2^2, a_3^2)$.
2. **Positivity and invertibility**: for $a_3 \ne 0$, both $\mathrm{Sdet}(M_h - \hat{q} I_7) > 0$,
   `IsUnit (MhPencil q)`, and $\det_{\mathbb{R}}(T_{M_h - \hat{q} I_7}) > 0$.
3. **Exact polynomial identity in $\mathbb{Q}[a_0, a_1, a_2, a_3]$**: building the $14 \times 14$
   symbolic complex-embedding matrix `mhPencilGaussianMatrix` over the Gaussian-rational polynomial
   ring `QuadraticAlgebra (MvPolynomial (Fin 4) ℚ) (-1) 0` (representing
   $\mathbb{Q}[a_0, a_1, a_2, a_3][i]$), we define `p4MvPoly : MvPolynomial (Fin 4) ℚ` as the real
   part of its determinant, verify that its imaginary part vanishes identically, and prove
   `p4MvPoly_eq_N_mul_Q12 : p4MvPoly = invNMvPoly * Q12PullbackMvPoly` in
   $\mathbb{Q}[a_0, a_1, a_2, a_3]$ alongside its evaluation agreement with
   `(MhPencil (qHatQuat a)).studyDet`.

All theorems in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_26613.studyDet_MhPencil`: full Study determinant formula
  $\mathrm{Sdet}(M_h - q I_7) = |q|^2 Q_{12}(a_0, a_1^2 + a_2^2, a_3^2)$.
* `Papers.arxiv_2610_26613.studyDet_MhPencil_qHatQuat`: invariant form
  $\mathrm{Sdet}(M_h - \hat{q}(\mathbf{a}) I_7) =
  N(\mathbf{a}) Q_{12}(a_0, x(\mathbf{a}), y(\mathbf{a}))$.
* `Papers.arxiv_2610_26613.studyDet_MhPencil_pos`, `isUnit_MhPencil`,
  `det_quatRowRightMulLinearMap_MhPencil_pos`: strict positivity and invertibility for $a_3 \ne 0$.
* `Papers.arxiv_2610_26613.mhPencilGaussianMatrix`, `p4MvPoly`, `invNMvPoly`,
  `Q12PullbackMvPoly`, `det_mhPencilGaussianMatrix_im`, `eval_p4MvPoly`,
  `p4MvPoly_eq_N_mul_Q12`, `det_mhPencilGaussianMatrix_eq`: exact identity in
  $\mathbb{Q}[a_0, a_1, a_2, a_3]$ for $p_{\mathbf{4}} = N \cdot Q_{12}$.

## Source correspondence

* `sections/04-determinant-and-locus.tex`:
  - `thm:four-block-determinant`: `studyDet_MhPencil`, `studyDet_MhPencil_qHatQuat`,
    `mhPencilGaussianMatrix`, `p4MvPoly`, `invNMvPoly`, `Q12PullbackMvPoly`, `eval_p4MvPoly`,
    `p4MvPoly_eq_N_mul_Q12`, `det_mhPencilGaussianMatrix_eq`.
  - `thm:four-block-positivity`: `studyDet_MhPencil_pos`, `isUnit_MhPencil`,
    `det_quatRowRightMulLinearMap_MhPencil_pos`.

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2610_26613

/-! ### Unitary rotation lift to all quaternions $q \in \mathbb{H}$ and invertibility -/

section GeneralStudyDet

private theorem re_two_q : (2 : ℍ[ℝ]).re = 2 := by
  rw [show (2 : ℍ[ℝ]) = 1 + 1 by norm_num]; simp; norm_num

private theorem imI_two_q : (2 : ℍ[ℝ]).imI = 0 := by
  rw [show (2 : ℍ[ℝ]) = 1 + 1 by norm_num]; simp

private theorem imJ_two_q : (2 : ℍ[ℝ]).imJ = 0 := by
  rw [show (2 : ℍ[ℝ]) = 1 + 1 by norm_num]; simp

private theorem imK_two_q : (2 : ℍ[ℝ]).imK = 0 := by
  rw [show (2 : ℍ[ℝ]) = 1 + 1 by norm_num]; simp

private def rotR4 (c₂ s₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  !![1, 0, 0, 0;
     0, ⟨c₂, 0, 0, 0⟩, ⟨-s₂, 0, 0, 0⟩, 0;
     0, ⟨s₂, 0, 0, 0⟩, ⟨c₂, 0, 0, 0⟩, 0;
     0, 0, 0, 1]

private def rotR3 (c₂ s₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
  !![⟨c₂, 0, 0, 0⟩, ⟨-s₂, 0, 0, 0⟩, 0;
     ⟨s₂, 0, 0, 0⟩, ⟨c₂, 0, 0, 0⟩, 0;
     0, 0, 1]

private theorem rotR4_unitary {c₂ s₂ : ℝ} (h : c₂ ^ 2 + s₂ ^ 2 = 1) :
    (rotR4 c₂ s₂)ᴴ * rotR4 c₂ s₂ = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [rotR4, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four] <;>
    nlinarith [h]

private theorem rotR3_unitary {c₂ s₂ : ℝ} (h : c₂ ^ 2 + s₂ ^ 2 = 1) :
    (rotR3 c₂ s₂)ᴴ * rotR3 c₂ s₂ = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [rotR3, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] <;>
    nlinarith [h]

private theorem rotR4_conj_MhPP {c₂ s₂ : ℝ} (h : c₂ ^ 2 + s₂ ^ 2 = 1) :
    (rotR4 c₂ s₂)ᴴ * MhPP * rotR4 c₂ s₂ = MhPP := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [rotR4, MhPP_def, re_two_q, imI_two_q, imJ_two_q, imK_two_q, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_four] <;>
    nlinarith [h]

private theorem rotR4_conj_diag {c₂ s₂ : ℝ} (h : c₂ ^ 2 + s₂ ^ 2 = 1) (q : ℍ[ℝ]) :
    (rotR4 c₂ s₂)ᴴ * Matrix.diagonal (fun _ ↦ q) * rotR4 c₂ s₂ = Matrix.diagonal (fun _ ↦ q) := by
  have hq : ∀ x : ℝ, c₂ * x * c₂ + s₂ * x * s₂ = x := fun x ↦ by linear_combination x * h
  have hq' : ∀ x : ℝ, s₂ * x * s₂ + c₂ * x * c₂ = x := fun x ↦ by linear_combination x * h
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [rotR4, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_four, hq, hq'] <;> ring

private theorem rotR3_conj_diag {c₂ s₂ : ℝ} (h : c₂ ^ 2 + s₂ ^ 2 = 1) (q : ℍ[ℝ]) :
    (rotR3 c₂ s₂)ᴴ * Matrix.diagonal (fun _ ↦ q) * rotR3 c₂ s₂ = Matrix.diagonal (fun _ ↦ q) := by
  have hq : ∀ x : ℝ, c₂ * x * c₂ + s₂ * x * s₂ = x := fun x ↦ by linear_combination x * h
  have hq' : ∀ x : ℝ, s₂ * x * s₂ + c₂ * x * c₂ = x := fun x ↦ by linear_combination x * h
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [rotR3, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_three, hq, hq'] <;> ring

private theorem rotR4_conj_MhPM {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    let u : ℍ[ℝ] := ⟨c, 0, 0, s⟩; let c₂ : ℝ := c ^ 2 - s ^ 2; let s₂ : ℝ := 2 * c * s
    (rotR4 c₂ s₂)ᴴ *
        (Matrix.diagonal (fun _ : Fin 4 ↦ star u) * MhPM * Matrix.diagonal (fun _ : Fin 3 ↦ u)) *
        rotR3 c₂ s₂ = MhPM := by
  intro u c₂ s₂
  have hc₂s₂ : c₂ ^ 2 + s₂ ^ 2 = 1 := by linear_combination (c ^ 2 + s ^ 2 + 1) * hcs
  let Mrot : Matrix (Fin 4) (Fin 3) ℍ[ℝ] :=
    !![⟨0, -s₂, -c₂, 0⟩, ⟨0, c₂, -s₂, 0⟩, -1;
       qk, -1, ⟨0, -c₂, s₂, 0⟩;
       1, qk, ⟨0, -s₂, -c₂, 0⟩;
       ⟨0, c₂, -s₂, 0⟩, ⟨0, s₂, c₂, 0⟩, qk]
  have h1 : Matrix.diagonal (fun _ : Fin 4 ↦ star u) * MhPM * Matrix.diagonal (fun _ : Fin 3 ↦ u) =
      Mrot := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> ext <;>
      simp [u, c₂, s₂, MhPM_def, Mrot, qi_def, qj_def, qk_def] <;> nlinarith [hcs]
  rw [h1]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [rotR4, rotR3, Mrot, MhPM_def, qi_def, qj_def, qk_def, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_three, Fin.sum_univ_four] <;>
    nlinarith [hc₂s₂]

private theorem rotR3_conj_MhMM {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    let u : ℍ[ℝ] := ⟨c, 0, 0, s⟩; let c₂ : ℝ := c ^ 2 - s ^ 2; let s₂ : ℝ := 2 * c * s
    (rotR3 c₂ s₂)ᴴ *
        (Matrix.diagonal (fun _ : Fin 3 ↦ star u) * MhMM * Matrix.diagonal (fun _ : Fin 3 ↦ u)) *
        rotR3 c₂ s₂ = MhMM := by
  intro u c₂ s₂
  have hc₂s₂ : c₂ ^ 2 + s₂ ^ 2 = 1 := by linear_combination (c ^ 2 + s ^ 2 + 1) * hcs
  let Mrot : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
    !![-1, -qk, ⟨0, -s₂, -c₂, 0⟩;
       qk, -1, ⟨0, c₂, -s₂, 0⟩;
       ⟨0, s₂, c₂, 0⟩, ⟨0, -c₂, s₂, 0⟩, -1]
  have h1 : Matrix.diagonal (fun _ : Fin 3 ↦ star u) * MhMM * Matrix.diagonal (fun _ : Fin 3 ↦ u) =
      Mrot := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> ext <;>
      simp [u, c₂, s₂, MhMM_def, Mrot, qi_def, qj_def, qk_def] <;> nlinarith [hcs]
  rw [h1]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [rotR3, Mrot, MhMM_def, qi_def, qj_def, qk_def, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_three] <;>
    nlinarith [hc₂s₂]

private theorem studyDet_MhPencil_conj_k {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (q : ℍ[ℝ]) :
    (MhPencil q).studyDet =
      (MhPencil (star (⟨c, 0, 0, s⟩ : ℍ[ℝ]) * q * ⟨c, 0, 0, s⟩)).studyDet := by
  let u : ℍ[ℝ] := ⟨c, 0, 0, s⟩; let c₂ : ℝ := c ^ 2 - s ^ 2; let s₂ : ℝ := 2 * c * s
  have hc₂s₂ : c₂ ^ 2 + s₂ ^ 2 = 1 := by linear_combination (c ^ 2 + s ^ 2 + 1) * hcs
  have hu_star : star u * u = 1 := by ext <;> simp [u] <;> nlinarith [hcs]
  let D4 : Matrix (Fin 4) (Fin 4) ℍ[ℝ] := Matrix.diagonal (fun _ ↦ u)
  let D3 : Matrix (Fin 3) (Fin 3) ℍ[ℝ] := Matrix.diagonal (fun _ ↦ u)
  let Dblk : Matrix (Fin 4 ⊕ Fin 3) (Fin 4 ⊕ Fin 3) ℍ[ℝ] := Matrix.fromBlocks D4 0 0 D3
  let Rblk : Matrix (Fin 4 ⊕ Fin 3) (Fin 4 ⊕ Fin 3) ℍ[ℝ] :=
    Matrix.fromBlocks (rotR4 c₂ s₂) 0 0 (rotR3 c₂ s₂)
  have hD4_H : D4ᴴ = Matrix.diagonal (fun _ ↦ star u) := by
    refine Matrix.ext fun i j ↦ ?_; by_cases hij : i = j <;> simp [D4, hij, Ne.symm]
  have hD3_H : D3ᴴ = Matrix.diagonal (fun _ ↦ star u) := by
    refine Matrix.ext fun i j ↦ ?_; by_cases hij : i = j <;> simp [D3, hij, Ne.symm]
  have hunit_det : ∀ M : Matrix (Fin 4 ⊕ Fin 3) (Fin 4 ⊕ Fin 3) ℍ[ℝ], Mᴴ * M = 1 → M.studyDet = 1 :=
    fun M hM ↦ by
      have hsq : M.studyDet ^ 2 = 1 := by
        rw [sq]; nth_rw 1 [← Matrix.studyDet_conjTranspose M]
        rw [← Matrix.studyDet_mul, hM, Matrix.studyDet_one]
      nlinarith [Matrix.studyDet_nonneg M]
  have hD_det : Dblk.studyDet = 1 := hunit_det Dblk (by
    simp only [Dblk, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hD4_H, hD3_H, D4, D3, Matrix.diagonal_mul_diagonal, hu_star, Matrix.diagonal_one,
      Matrix.fromBlocks_one])
  have hR_det : Rblk.studyDet = 1 := hunit_det Rblk (by
    simp only [Rblk, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      rotR4_unitary hc₂s₂, rotR3_unitary hc₂s₂, Matrix.fromBlocks_one])
  let q' : ℍ[ℝ] := star u * q * u
  have hD4_MhPP : D4ᴴ * MhPP * D4 = MhPP := by
    rw [hD4_H]
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> ext <;>
      simp [u, MhPP_def, re_two_q, imI_two_q, imJ_two_q, imK_two_q] <;> nlinarith [hcs]
  have hD4_diag : D4ᴴ * Matrix.diagonal (fun _ ↦ q) * D4 = Matrix.diagonal (fun _ ↦ q') := by
    rw [hD4_H]; simp only [D4, Matrix.diagonal_mul_diagonal, q']
  have hD3_diag : D3ᴴ * Matrix.diagonal (fun _ ↦ q) * D3 = Matrix.diagonal (fun _ ↦ q') := by
    rw [hD3_H]; simp only [D3, Matrix.diagonal_mul_diagonal, q']
  have hPM : (rotR4 c₂ s₂)ᴴ * (D4ᴴ * MhPM * D3) * rotR3 c₂ s₂ = MhPM := by
    rw [hD4_H]; exact rotR4_conj_MhPM hcs
  have hMP : (rotR3 c₂ s₂)ᴴ * (D3ᴴ * MhMP * D4) * rotR4 c₂ s₂ = MhMP := by
    have h := congrArg Matrix.conjTranspose hPM
    simpa [MhMP_def, Matrix.mul_assoc] using h
  have hMM : (rotR3 c₂ s₂)ᴴ * (D3ᴴ * MhMM * D3) * rotR3 c₂ s₂ = MhMM := by
    rw [hD3_H]; exact rotR3_conj_MhMM hcs
  have hconj :
      Rblkᴴ * (Dblkᴴ * (MhPencil q).submatrix (finSumFinEquiv (m := 4) (n := 3))
            (finSumFinEquiv (m := 4) (n := 3)) * Dblk) * Rblk =
        (MhPencil q').submatrix (finSumFinEquiv (m := 4) (n := 3))
          (finSumFinEquiv (m := 4) (n := 3)) := by
    rw [MhPencil_submatrix_finSumFinEquiv, MhPencil_submatrix_finSumFinEquiv]
    simp only [Dblk, Rblk, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_sub, Matrix.sub_mul, sub_self, hD4_MhPP, hD4_diag, hD3_diag,
      rotR4_conj_MhPP hc₂s₂, rotR4_conj_diag hc₂s₂, rotR3_conj_diag hc₂s₂, hPM, hMP, hMM]
  have hdet := congrArg Matrix.studyDet hconj
  rw [Matrix.studyDet_mul, Matrix.studyDet_mul, Matrix.studyDet_mul, Matrix.studyDet_mul,
    Matrix.studyDet_conjTranspose, Matrix.studyDet_conjTranspose, hR_det, hD_det, one_mul,
    one_mul, mul_one, mul_one, Matrix.studyDet_submatrix_equiv,
    Matrix.studyDet_submatrix_equiv] at hdet
  exact hdet

/-- Exact Study determinant identity for the full $7 \times 7$ quaternionic pencil
$M_h - \hat{q} I_7$: for every $\hat{q} = a_0 + a_1 \mathbf{i} + a_2 \mathbf{j} + a_3 \mathbf{k}
\in \mathbb{H}$,
$\mathrm{Sdet}(M_h - \hat{q} I_7) = |\hat{q}|^2\,Q_{12}(a_0, a_1^2 + a_2^2, a_3^2)$. -/
theorem studyDet_MhPencil (q : ℍ[ℝ]) :
    (MhPencil q).studyDet =
      Quaternion.normSq q * Q12Poly q.re (q.imI ^ 2 + q.imJ ^ 2) (q.imK ^ 2) := by
  by_cases hr : q.imI ^ 2 + q.imJ ^ 2 = 0
  · have hi : q.imI = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg q.imJ])
    have hj : q.imJ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg q.imI])
    have hq : q = ⟨q.re, 0, 0, q.imK⟩ := by ext <;> simp [hi, hj]
    conv_lhs => rw [hq]
    rw [studyDet_MhPencil_a2_zero, Quaternion.normSq_def']
    simp [hi, hj]
  · have hr2_pos : 0 < q.imI ^ 2 + q.imJ ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hr)
    let r : ℝ := Real.sqrt (q.imI ^ 2 + q.imJ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
    have hr_sq : r ^ 2 = q.imI ^ 2 + q.imJ ^ 2 := Real.sq_sqrt hr2_pos.le
    have habs : |q.imI| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg q.imJ])
    have hdiv_ge : -1 ≤ q.imI / r := (le_div_iff₀ hr_pos).mpr (by linarith [(abs_le.mp habs).1])
    have hdiv_le : q.imI / r ≤ 1 := (div_le_iff₀ hr_pos).mpr (by linarith [(abs_le.mp habs).2])
    have h1 : 0 ≤ (1 + q.imI / r) / 2 := by linarith
    have h2 : 0 ≤ (1 - q.imI / r) / 2 := by linarith
    let c : ℝ := Real.sqrt ((1 + q.imI / r) / 2)
    let s : ℝ := if 0 ≤ q.imJ then Real.sqrt ((1 - q.imI / r) / 2)
      else -Real.sqrt ((1 - q.imI / r) / 2)
    have hc_sq : c ^ 2 = (1 + q.imI / r) / 2 := Real.sq_sqrt h1
    have hs_sq : s ^ 2 = (1 - q.imI / r) / 2 := by
      dsimp only [s]; split_ifs
      · exact Real.sq_sqrt h2
      · rw [neg_sq, Real.sq_sqrt h2]
    have hcs : c ^ 2 + s ^ 2 = 1 := by linarith
    have hc2 : c ^ 2 - s ^ 2 = q.imI / r := by linarith
    have hs2_sq : (2 * c * s) ^ 2 = (q.imJ / r) ^ 2 := by
      calc (2 * c * s) ^ 2 = 4 * c ^ 2 * s ^ 2 := by ring
        _ = 4 * ((1 + q.imI / r) / 2) * ((1 - q.imI / r) / 2) := by rw [hc_sq, hs_sq]
        _ = 1 - (q.imI / r) ^ 2 := by ring
        _ = (q.imJ / r) ^ 2 := by field_simp [hr_pos.ne']; linarith
    have hs2 : 2 * c * s = q.imJ / r := by
      have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
      rcases eq_or_eq_neg_of_sq_eq_sq (2 * c * s) (q.imJ / r) hs2_sq with h | h
      · exact h
      · dsimp only [s] at h ⊢
        split_ifs at h ⊢ with hJ
        · have hl : 0 ≤ 2 * c * Real.sqrt ((1 - q.imI / r) / 2) := by positivity
          have hr' : 0 ≤ q.imJ / r := div_nonneg hJ hr_pos.le
          linarith
        · push Not at hJ
          have hl : 2 * c * (-Real.sqrt ((1 - q.imI / r) / 2)) ≤ 0 := by
            have : 0 ≤ 2 * c * Real.sqrt ((1 - q.imI / r) / 2) := by positivity
            linarith
          have hr' : q.imJ / r < 0 := div_neg_of_neg_of_pos hJ hr_pos
          linarith
    have hstar : star (⟨c, 0, 0, s⟩ : ℍ[ℝ]) = ⟨c, 0, 0, -s⟩ := by ext <;> simp
    have hconj_q : star (⟨c, 0, 0, s⟩ : ℍ[ℝ]) * q * ⟨c, 0, 0, s⟩ = ⟨q.re, r, 0, q.imK⟩ := by
      rw [hstar]
      ext
      · simp; linear_combination q.re * hcs
      · simp only [Quaternion.imI_mul, Quaternion.re_mul, zero_mul, sub_zero, neg_mul,
          sub_neg_eq_add, mul_zero, add_zero, zero_add, Quaternion.imJ_mul, Quaternion.imK_mul]
        trans (c ^ 2 - s ^ 2) * q.imI + (2 * c * s) * q.imJ
        · ring
        · rw [hc2, hs2]; field_simp [hr_pos.ne']; linarith
      · simp only [Quaternion.imJ_mul, Quaternion.re_mul, zero_mul, sub_zero, neg_mul,
          sub_neg_eq_add, mul_zero, Quaternion.imI_mul, add_zero, zero_sub, Quaternion.imK_mul]
        trans -(2 * c * s) * q.imI + (c ^ 2 - s ^ 2) * q.imJ
        · ring
        · rw [hc2, hs2]; ring
      · simp; linear_combination q.imK * hcs
    rw [studyDet_MhPencil_conj_k hcs q, hconj_q, studyDet_MhPencil_a2_zero, hr_sq,
      Quaternion.normSq_def']
    ring

/-- Invariant form of `studyDet_MhPencil`: for any $\mathbf{a} \in \mathbb{R}^4$,
$\mathrm{Sdet}(M_h - \hat{q}(\mathbf{a}) I_7) =
N(\mathbf{a})\,Q_{12}(a_0, x(\mathbf{a}), y(\mathbf{a}))$. -/
theorem studyDet_MhPencil_qHatQuat (a : Fin 4 → ℝ) :
    (MhPencil (qHatQuat a)).studyDet = invN a * Q12Poly (a 0) (invX a) (invY a) := by
  rw [studyDet_MhPencil, normSq_qHatQuat, qHatQuat_def, invX_def, invY_def]

/-- Strict positivity of the Study determinant of $M_h - \hat{q} I_7$ whenever $a_3 \ne 0$. -/
theorem studyDet_MhPencil_pos {q : ℍ[ℝ]} (hq : q.imK ≠ 0) :
    0 < (MhPencil q).studyDet := by
  rw [studyDet_MhPencil]
  have hy : 0 < q.imK ^ 2 := sq_pos_of_ne_zero hq
  have hx : 0 ≤ q.imI ^ 2 + q.imJ ^ 2 := by positivity
  have hN : 0 < Quaternion.normSq q := by
    rw [Quaternion.normSq_def']
    nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ]
  exact mul_pos hN (Q12Poly_pos hx hy)

/-- Invertibility of $M_h - \hat{q} I_7$ in $M_7(\mathbb{H})$ whenever $a_3 \ne 0$. -/
theorem isUnit_MhPencil {q : ℍ[ℝ]} (hq : q.imK ≠ 0) : IsUnit (MhPencil q) :=
  Matrix.isUnit_iff_studyDet_pos.mpr (studyDet_MhPencil_pos hq)

/-- Strict positivity of the real determinant of right row multiplication by $M_h - \hat{q} I_7$
whenever $a_3 \ne 0$. -/
theorem det_quatRowRightMulLinearMap_MhPencil_pos {q : ℍ[ℝ]} (hq : q.imK ≠ 0) :
    0 < LinearMap.det (Matrix.quatRowRightMulLinearMap (MhPencil q)) := by
  rw [det_quatRowRightMulLinearMap_MhPencil]
  exact sq_pos_of_pos (studyDet_MhPencil_pos hq)

end GeneralStudyDet

/-! ### Exact polynomial identity $p_{\mathbf{4}} = N \cdot Q_{12}$ over $\mathbb{Q}$ -/

section RationalDeterminantIdentity

/-- Symbolic $2 \times 2$ complex embedding block over $\mathbb{Q}[a_0, a_1, a_2, a_3][i]$ for a
symbolic quaternion `(re, imI, imJ, imK)` in `(MvPolynomial (Fin 4) ℚ)^4`. -/
noncomputable def quatGaussianBlock
    (re imI imJ imK : MvPolynomial (Fin 4) ℚ) :
    Matrix (Fin 2) (Fin 2) (QuadraticAlgebra (MvPolynomial (Fin 4) ℚ) (-1) 0) :=
  !![⟨re, imI⟩, ⟨imJ, imK⟩; ⟨-imJ, imK⟩, ⟨re, -imI⟩]

/-- Defining formula for `quatGaussianBlock`. -/
theorem quatGaussianBlock_def (re imI imJ imK : MvPolynomial (Fin 4) ℚ) :
    quatGaussianBlock re imI imJ imK =
      !![⟨re, imI⟩, ⟨imJ, imK⟩; ⟨-imJ, imK⟩, ⟨re, -imI⟩] := (rfl)

/-- Rational $4 + 3$ block entries of $M_h$ stored as quaternion coordinate quadruples
$(\mathrm{re}, \mathrm{im}_i, \mathrm{im}_j, \mathrm{im}_k) \in \mathbb{Q}^4$. -/
def mhBlockQ : Matrix (Fin 4 ⊕ Fin 3) (Fin 4 ⊕ Fin 3) (ℚ × ℚ × ℚ × ℚ) :=
  let mhPP : Matrix (Fin 4) (Fin 4) (ℚ × ℚ × ℚ × ℚ) :=
    Matrix.diagonal ![(2, 0, 0, 0), (-2, 0, 0, 0), (-2, 0, 0, 0), (-2, 0, 0, 0)]
  let mhPM : Matrix (Fin 4) (Fin 3) (ℚ × ℚ × ℚ × ℚ) :=
    !![(0, 0, -1, 0), (0, 1, 0, 0), (-1, 0, 0, 0);
       (0, 0, 0, 1), (-1, 0, 0, 0), (0, -1, 0, 0);
       (1, 0, 0, 0), (0, 0, 0, 1), (0, 0, -1, 0);
       (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
  let mhMP : Matrix (Fin 3) (Fin 4) (ℚ × ℚ × ℚ × ℚ) :=
    Matrix.of fun r s ↦
      let e := mhPM s r
      (e.1, -e.2.1, -e.2.2.1, -e.2.2.2)
  let mhMM : Matrix (Fin 3) (Fin 3) (ℚ × ℚ × ℚ × ℚ) :=
    !![(-1, 0, 0, 0), (0, 0, 0, -1), (0, 0, -1, 0);
       (0, 0, 0, 1), (-1, 0, 0, 0), (0, 1, 0, 0);
       (0, 0, 1, 0), (0, -1, 0, 0), (-1, 0, 0, 0)]
  Matrix.fromBlocks mhPP mhPM mhMP mhMM

/-- Defining formula for `mhBlockQ`. -/
theorem mhBlockQ_def :
    mhBlockQ =
      let mhPP : Matrix (Fin 4) (Fin 4) (ℚ × ℚ × ℚ × ℚ) :=
        Matrix.diagonal ![(2, 0, 0, 0), (-2, 0, 0, 0), (-2, 0, 0, 0), (-2, 0, 0, 0)]
      let mhPM : Matrix (Fin 4) (Fin 3) (ℚ × ℚ × ℚ × ℚ) :=
        !![(0, 0, -1, 0), (0, 1, 0, 0), (-1, 0, 0, 0);
           (0, 0, 0, 1), (-1, 0, 0, 0), (0, -1, 0, 0);
           (1, 0, 0, 0), (0, 0, 0, 1), (0, 0, -1, 0);
           (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
      let mhMP : Matrix (Fin 3) (Fin 4) (ℚ × ℚ × ℚ × ℚ) :=
        Matrix.of fun r s ↦
          let e := mhPM s r
          (e.1, -e.2.1, -e.2.2.1, -e.2.2.2)
      let mhMM : Matrix (Fin 3) (Fin 3) (ℚ × ℚ × ℚ × ℚ) :=
        !![(-1, 0, 0, 0), (0, 0, 0, -1), (0, 0, -1, 0);
           (0, 0, 0, 1), (-1, 0, 0, 0), (0, 1, 0, 0);
           (0, 0, 1, 0), (0, -1, 0, 0), (-1, 0, 0, 0)]
      Matrix.fromBlocks mhPP mhPM mhMP mhMM := (rfl)

/-- Symbolic constant quaternion entry of $M_h$ in `(MvPolynomial (Fin 4) ℚ)^4`. -/
noncomputable def mhEntry (i j : Fin 7) :
    MvPolynomial (Fin 4) ℚ × MvPolynomial (Fin 4) ℚ ×
      MvPolynomial (Fin 4) ℚ × MvPolynomial (Fin 4) ℚ :=
  let e := Matrix.reindex (finSumFinEquiv (m := 4) (n := 3))
    (finSumFinEquiv (m := 4) (n := 3)) mhBlockQ i j
  (MvPolynomial.C e.1, MvPolynomial.C e.2.1, MvPolynomial.C e.2.2.1, MvPolynomial.C e.2.2.2)

/-- Defining formula for `mhEntry`. -/
theorem mhEntry_def (i j : Fin 7) :
    mhEntry i j =
      let e := Matrix.reindex (finSumFinEquiv (m := 4) (n := 3))
        (finSumFinEquiv (m := 4) (n := 3)) mhBlockQ i j
      (MvPolynomial.C e.1, MvPolynomial.C e.2.1,
        MvPolynomial.C e.2.2.1, MvPolynomial.C e.2.2.2) := (rfl)

/-- The symbolic $14 \times 14$ complex-embedding matrix $\chi(M_h - \hat{q} I_7)$ over
$\mathbb{Q}[a_0, a_1, a_2, a_3][i] \cong
\mathrm{QuadraticAlgebra}\,(\mathbb{Q}[a_0, a_1, a_2, a_3])\,(-1)\,0$, indexed by
`Fin 7 × Fin 2` matching the entrywise $2 \times 2$ complex embedding `quatComplexBlock`. -/
noncomputable def mhPencilGaussianMatrix :
    Matrix (Fin 7 × Fin 2) (Fin 7 × Fin 2)
      (QuadraticAlgebra (MvPolynomial (Fin 4) ℚ) (-1) 0) :=
  Matrix.of fun p q ↦
    let e := mhEntry p.1 q.1
    if p.1 = q.1 then
      quatGaussianBlock (e.1 - MvPolynomial.X 0) (e.2.1 - MvPolynomial.X 1)
        (e.2.2.1 - MvPolynomial.X 2) (e.2.2.2 - MvPolynomial.X 3) p.2 q.2
    else
      quatGaussianBlock e.1 e.2.1 e.2.2.1 e.2.2.2 p.2 q.2

/-- Defining formula for `mhPencilGaussianMatrix`. -/
theorem mhPencilGaussianMatrix_def :
    mhPencilGaussianMatrix =
      Matrix.of fun p q ↦
        let e := mhEntry p.1 q.1
        if p.1 = q.1 then
          quatGaussianBlock (e.1 - MvPolynomial.X 0) (e.2.1 - MvPolynomial.X 1)
            (e.2.2.1 - MvPolynomial.X 2) (e.2.2.2 - MvPolynomial.X 3) p.2 q.2
        else
          quatGaussianBlock e.1 e.2.1 e.2.2.1 e.2.2.2 p.2 q.2 := (rfl)

/-- The symbolic four-sector determinant polynomial
$p_{\mathbf{4}} = \mathrm{Re}(\det \chi(M_h - \hat{q} I_7)) \in \mathbb{Q}[a_0, a_1, a_2, a_3]$.
-/
noncomputable def p4MvPoly : MvPolynomial (Fin 4) ℚ :=
  mhPencilGaussianMatrix.det.re

/-- Defining formula for `p4MvPoly`. -/
theorem p4MvPoly_def : p4MvPoly = mhPencilGaussianMatrix.det.re := (rfl)

/-- The norm-squared polynomial $N = a_0^2 + a_1^2 + a_2^2 + a_3^2$ in
$\mathbb{Q}[a_0, a_1, a_2, a_3]$. -/
noncomputable def invNMvPoly : MvPolynomial (Fin 4) ℚ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2

/-- Defining formula for `invNMvPoly`. -/
theorem invNMvPoly_def :
    invNMvPoly =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 +
        MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 := (rfl)

/-- The pullback $Q_{12}(a_0, a_1^2 + a_2^2, a_3^2)$ in $\mathbb{Q}[a_0, a_1, a_2, a_3]$. -/
noncomputable def Q12PullbackMvPoly : MvPolynomial (Fin 4) ℚ :=
  MvPolynomial.eval₂ MvPolynomial.C
    ![MvPolynomial.X 0, MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2, MvPolynomial.X 3 ^ 2]
    Q12MvPoly

/-- Defining formula for `Q12PullbackMvPoly`. -/
theorem Q12PullbackMvPoly_def :
    Q12PullbackMvPoly =
      MvPolynomial.eval₂ MvPolynomial.C
        ![MvPolynomial.X 0, MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2, MvPolynomial.X 3 ^ 2]
        Q12MvPoly := (rfl)

private noncomputable def evalGaussianToComplex (a : Fin 4 → ℝ) :
    QuadraticAlgebra (MvPolynomial (Fin 4) ℚ) (-1) 0 →+* ℂ where
  toFun z := ⟨MvPolynomial.eval₂ (algebraMap ℚ ℝ) a z.re,
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) a z.im⟩
  map_one' := by
    apply Complex.ext
    · simp [QuadraticAlgebra.re_one]
    · simp [QuadraticAlgebra.im_one]
  map_mul' z w := by
    apply Complex.ext
    · simp [QuadraticAlgebra.re_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_neg]
      ring
    · simp [QuadraticAlgebra.im_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul]
  map_zero' := by apply Complex.ext <;> simp
  map_add' z w := by
    apply Complex.ext <;> simp [MvPolynomial.eval₂_add]

private theorem mhBlockQ_eval (r s : Fin 4 ⊕ Fin 3) :
    let e := mhBlockQ r s
    (⟨(e.1 : ℝ), (e.2.1 : ℝ), (e.2.2.1 : ℝ), (e.2.2.2 : ℝ)⟩ : ℍ[ℝ]) =
      Matrix.fromBlocks MhPP MhPM MhMP MhMM r s := by
  have h2 : (2 : ℍ[ℝ]) = ⟨2, 0, 0, 0⟩ := by
    ext <;> simp [re_two_q, imI_two_q, imJ_two_q, imK_two_q]
  rcases r with i | i <;> rcases s with j | j <;> fin_cases i <;> fin_cases j <;>
    · ext <;>
        simp [mhBlockQ, MhPP_def, MhPM_def, MhMP_def, MhMM_def, qi_def, qj_def, qk_def,
          Matrix.conjTranspose_apply, h2]

private theorem mhEntry_eval (a : Fin 4 → ℝ) (i j : Fin 7) :
    let e := mhEntry i j
    (⟨MvPolynomial.eval₂ (algebraMap ℚ ℝ) a e.1,
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) a e.2.1,
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) a e.2.2.1,
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) a e.2.2.2⟩ : ℍ[ℝ]) = MhMatrix i j := by
  simp only [mhEntry, MvPolynomial.eval₂_C, eq_ratCast, MhMatrix_def, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  exact mhBlockQ_eval _ _

private theorem mapMatrix_mhPencilGaussianMatrix (a : Fin 4 → ℝ) :
    (evalGaussianToComplex a).mapMatrix mhPencilGaussianMatrix =
      Matrix.of fun (p q : Fin 7 × Fin 2) ↦
        quatComplexBlock (MhPencil (qHatQuat a) p.1 q.1) p.2 q.2 := by
  refine Matrix.ext fun p q ↦ ?_
  rcases p with ⟨i, r⟩; rcases q with ⟨j, s⟩
  have he := mhEntry_eval a i j
  have he1 : MvPolynomial.eval₂ (algebraMap ℚ ℝ) a (mhEntry i j).1 = (MhMatrix i j).re :=
    congrArg QuaternionAlgebra.re he
  have he2 : MvPolynomial.eval₂ (algebraMap ℚ ℝ) a (mhEntry i j).2.1 = (MhMatrix i j).imI :=
    congrArg QuaternionAlgebra.imI he
  have he3 : MvPolynomial.eval₂ (algebraMap ℚ ℝ) a (mhEntry i j).2.2.1 = (MhMatrix i j).imJ :=
    congrArg QuaternionAlgebra.imJ he
  have he4 : MvPolynomial.eval₂ (algebraMap ℚ ℝ) a (mhEntry i j).2.2.2 = (MhMatrix i j).imK :=
    congrArg QuaternionAlgebra.imK he
  change evalGaussianToComplex a (mhPencilGaussianMatrix (i, r) (j, s)) =
    quatComplexBlock (MhPencil (qHatQuat a) i j) r s
  rw [mhPencilGaussianMatrix_def, MhPencil_def, qHatQuat_def]
  simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    fin_cases r <;> fin_cases s <;> apply Complex.ext <;>
      simp [evalGaussianToComplex, quatGaussianBlock, quatComplexBlock_def,
        MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, he1, he2, he3, he4]
  · fin_cases r <;> fin_cases s <;> apply Complex.ext <;>
      simp [hij, evalGaussianToComplex, quatGaussianBlock, quatComplexBlock_def,
        MvPolynomial.eval₂_neg, he1, he2, he3, he4]

private theorem eval_det_mhPencilGaussianMatrix (a : Fin 4 → ℝ) :
    evalGaussianToComplex a mhPencilGaussianMatrix.det =
      ((MhPencil (qHatQuat a)).studyDet : ℂ) := by
  rw [RingHom.map_det, mapMatrix_mhPencilGaussianMatrix, ← det_quatToComplex_eq_det_entrywise,
    Matrix.det_quatToComplex_eq_studyDet]

private theorem mvPoly_eq_of_eval_real {p q : MvPolynomial (Fin 4) ℚ}
    (h : ∀ a : Fin 4 → ℝ,
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) a p = MvPolynomial.eval₂ (algebraMap ℚ ℝ) a q) :
    p = q := by
  apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  apply MvPolynomial.funext
  intro a
  simpa [MvPolynomial.eval_map] using h a

/-- The imaginary part of $\det \chi(M_h - \hat{q} I_7)$ vanishes identically in
$\mathbb{Q}[a_0, a_1, a_2, a_3]$. -/
theorem det_mhPencilGaussianMatrix_im : mhPencilGaussianMatrix.det.im = 0 := by
  refine mvPoly_eq_of_eval_real fun a ↦ ?_
  have him := congrArg Complex.im (eval_det_mhPencilGaussianMatrix a)
  simpa [evalGaussianToComplex] using him

/-- Evaluating `p4MvPoly` at any real tuple $\mathbf{a} \in \mathbb{R}^4$ recovers
$\mathrm{Sdet}(M_h - \hat{q}(\mathbf{a}) I_7)$. -/
theorem eval_p4MvPoly (a : Fin 4 → ℝ) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) a p4MvPoly = (MhPencil (qHatQuat a)).studyDet := by
  have hre := congrArg Complex.re (eval_det_mhPencilGaussianMatrix a)
  simpa [p4MvPoly_def, evalGaussianToComplex] using hre

/-- Exact polynomial identity in $\mathbb{Q}[a_0, a_1, a_2, a_3]$:
$p_{\mathbf{4}} = N \cdot Q_{12}(a_0, a_1^2 + a_2^2, a_3^2)$. -/
theorem p4MvPoly_eq_N_mul_Q12 : p4MvPoly = invNMvPoly * Q12PullbackMvPoly := by
  refine mvPoly_eq_of_eval_real fun a ↦ ?_
  rw [eval_p4MvPoly, studyDet_MhPencil_qHatQuat, MvPolynomial.eval₂_mul]
  have hN : MvPolynomial.eval₂ (algebraMap ℚ ℝ) a invNMvPoly = invN a := by
    change MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a invNMvPoly = invN a
    rw [invNMvPoly_def, invN_def, invX_def, invY_def]
    simp only [map_add, map_pow, MvPolynomial.eval₂Hom_X']
    ring
  have hQ : MvPolynomial.eval₂ (algebraMap ℚ ℝ) a Q12PullbackMvPoly =
      Q12Poly (a 0) (invX a) (invY a) := by
    change MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a Q12PullbackMvPoly = _
    rw [Q12PullbackMvPoly_def, MvPolynomial.eval₂_comp_left, ← eval_Q12MvPoly]
    congr 1
    · ext r; simp
    · funext i
      fin_cases i
      · simp
      · rw [invX_def]; simp
      · rw [invY_def]; simp
  rw [hN, hQ]

/-- Exact determinant identity in $\mathbb{Q}[a_0, a_1, a_2, a_3][i]$:
$\det \chi(M_h - \hat{q} I_7) = N \cdot Q_{12}(a_0, a_1^2 + a_2^2, a_3^2)$. -/
theorem det_mhPencilGaussianMatrix_eq :
    mhPencilGaussianMatrix.det = ⟨invNMvPoly * Q12PullbackMvPoly, 0⟩ :=
  QuadraticAlgebra.ext p4MvPoly_eq_N_mul_Q12 det_mhPencilGaussianMatrix_im

end RationalDeterminantIdentity

end Papers.arxiv_2610_26613
