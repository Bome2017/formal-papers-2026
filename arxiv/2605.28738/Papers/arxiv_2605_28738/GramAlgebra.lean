module

/- Source paper attribution (adapted work):
Title: The Singer--Zauner gap for equiangular tight frames
Authors: Matthew Fickus, John Jasper, Dustin G. Mixon
Source: arXiv:2605.28738 (v1), https://arxiv.org/abs/2605.28738v1
Copyright: Copyright (c) 2026 Matthew Fickus, John Jasper, Dustin G. Mixon
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2605_28738.BlockForm

import PaperLib.LinearAlgebra.Matrix.ConjugateSymmetric
import PaperLib.NumericalAnalysis.LinearAlgebra.HSSMatrix
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Gram Matrix Algebra, Simultaneous Diagonalization, and Rank Bounds

Formalization of the off-diagonal quadratic equation on `H := Yᴴ * Y`, the fundamental linear
matrix relation `K + 2γ R - γ J = (γ + 1) I` for `K := H ⊙ H.map star` and
`R := (H + H.map star) / 2`, commutativity and simultaneous orthonormal diagonalizability of `K`
and `R`, the kernel identity
`ker K = ker (R - μ I)`, and the Hadamard/sum rank bounds `rank K ≤ (d - 1)^2` and
`rank R ≤ 2(d - 1)` from Section 2 of `arXiv:2605.28738v1`
(`singer_zauner_arxiv.tex`).

## Main declarations

* `gammaParam_eq`, `muParam_eq`.
* `normSq_add_two_mul_gamma_re_sub_gamma_eq_zero`,
  `map_normSq_add_two_smul_map_re_sub_smul_allOnesMatrix`.
* `isSymm_map_normSq`, `isSymm_conjTranspose_mul_map_re`,
  `map_re_mulVec_ones_eq_zero`, `map_normSq_mulVec_ones_eq`,
  `map_normSq_mul_map_re_comm`.
* `eigenvector_map_normSq_iff_eigenvector_map_re_of_dotProduct_eq_zero`,
  `exists_orthonormalBasis_eigenvectors_map_normSq_map_re`,
  `ker_map_normSq_eq_ker_map_re_sub`.
* `map_normSq_map_ofReal`, `map_re_map_ofReal`,
  `rank_map_normSq_le`, `rank_map_re_le`.

## Source correspondence

Anchored to `singer_zauner_arxiv.tex`, Section 2:
* Lines 117–134: `gammaParam_eq`, `normSq_add_two_mul_gamma_re_sub_gamma_eq_zero`,
  `map_normSq_add_two_smul_map_re_sub_smul_allOnesMatrix`.
* Lines 135–149: `isSymm_map_normSq`, `isSymm_conjTranspose_mul_map_re`,
  `map_re_mulVec_ones_eq_zero`, `map_normSq_mulVec_ones_eq`,
  `map_normSq_mul_map_re_comm`,
  `eigenvector_map_normSq_iff_eigenvector_map_re_of_dotProduct_eq_zero`,
  `exists_orthonormalBasis_eigenvectors_map_normSq_map_re`,
  `muParam_eq`, `ker_map_normSq_eq_ker_map_re_sub`.
* Lines 241–253: `map_normSq_map_ofReal`, `map_re_map_ofReal`,
  `rank_map_normSq_le`, `rank_map_re_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_28738

open scoped Matrix InnerProductSpace

section ParameterAlgebra

/-- Explicit formula for `γ = α ^ 2 / (1 - α ^ 2)` in terms of `(d, n)` when
`α ^ 2 = (n - d) / (d * (n - 1))`: `γ = (n - d) / ((d - 1) * n)` and `γ > 0` when `1 < d < n`. -/
theorem gammaParam_eq {d n : ℕ} (hd : 1 < d) (hdn : d < n) {α : ℝ}
    (hα2 : α ^ 2 = ((n : ℝ) - d) / ((d : ℝ) * ((n : ℝ) - 1))) :
    α ^ 2 / (1 - α ^ 2) = ((n : ℝ) - d) / (((d : ℝ) - 1) * n) ∧
      0 < α ^ 2 / (1 - α ^ 2) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (lt_trans zero_lt_one hd)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (1 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_trans zero_lt_one (lt_trans hd hdn))
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (lt_trans hd hdn)
    linarith
  have hnd_pos : (0 : ℝ) < (n : ℝ) - d := by
    have : (d : ℝ) < n := by exact_mod_cast hdn
    linarith
  have h1sub : 1 - α ^ 2 = ((d : ℝ) - 1) * n / ((d : ℝ) * ((n : ℝ) - 1)) := by
    rw [hα2]
    field_simp [hd_pos.ne', hn1_pos.ne']
    ring
  have hγ : α ^ 2 / (1 - α ^ 2) = ((n : ℝ) - d) / (((d : ℝ) - 1) * n) := by
    rw [h1sub, hα2]
    field_simp [hd_pos.ne', hn1_pos.ne', hd1_pos.ne', hn_pos.ne']
  exact ⟨hγ, hγ ▸ div_pos hnd_pos (mul_pos hd1_pos hn_pos)⟩

/-- Explicit formula for `μ = (γ + 1) / (2 * γ)` in terms of `(d, n)`:
`μ = d * (n - 1) / (2 * (n - d))` and `μ > 0`. -/
theorem muParam_eq {d n : ℕ} (hd : 1 < d) (hdn : d < n) {γ : ℝ}
    (hγ : γ = ((n : ℝ) - d) / (((d : ℝ) - 1) * n)) :
    (γ + 1) / (2 * γ) = (d : ℝ) * ((n : ℝ) - 1) / (2 * ((n : ℝ) - d)) ∧
      0 < (γ + 1) / (2 * γ) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (lt_trans zero_lt_one hd)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (1 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_trans zero_lt_one (lt_trans hd hdn))
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (lt_trans hd hdn)
    linarith
  have hnd_pos : (0 : ℝ) < (n : ℝ) - d := by
    have : (d : ℝ) < n := by exact_mod_cast hdn
    linarith
  have hμ : (γ + 1) / (2 * γ) = (d : ℝ) * ((n : ℝ) - 1) / (2 * ((n : ℝ) - d)) := by
    rw [hγ]
    field_simp [hd1_pos.ne', hn_pos.ne', hnd_pos.ne']
    ring
  exact ⟨hμ, hμ ▸ div_pos (mul_pos hd_pos hn1_pos) (mul_pos two_pos hnd_pos)⟩

end ParameterAlgebra

section GramIdentity

private lemma submatrix_conjTranspose_equiv' {l m n o : Type*}
    (M : Matrix l m ℂ) (el : n ≃ l) (em : o ≃ m) :
    (M.submatrix el em)ᴴ = (Mᴴ).submatrix em el := rfl

private lemma diag_conjTranspose_mul_eq_one_of_isComplexUNTF {r c : ℕ}
    {Y : Matrix (Fin r) (Fin c) ℂ} (hY : IsComplexUNTF Y) (i : Fin c) :
    (Yᴴ * Y) i i = 1 := by
  rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, inner_self_eq_norm_sq_to_K, hY.1 i]
  simp

/-- Off-diagonal entry quadratic equation for `H := Yᴴ * Y` in block form:
if `i ≠ j`, then `Complex.normSq (H i j) + 2 * γ * (H i j).re - γ = 0` where
`γ = α ^ 2 / (1 - α ^ 2)`. -/
theorem normSq_add_two_mul_gamma_re_sub_gamma_eq_zero {d n : ℕ} (hd : 1 < d) (hn : 1 < n)
    {X' : Matrix (Fin d) (Fin n) ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgram : ∀ i j : Fin n, ‖(X'ᴴ * X') i j‖ = if i = j then 1 else α)
    (htight : X' * X'ᴴ = (β : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    {Y : Matrix (Fin (d - 1)) (Fin (n - 1)) ℂ}
    (hblock : X'.submatrix (blockSplitEquiv (lt_trans zero_lt_one hd))
      (blockSplitEquiv (lt_trans zero_lt_one hn)) = blockFormMatrix d n α Y)
    {i j : Fin (n - 1)} (hij : i ≠ j) :
    Complex.normSq ((Yᴴ * Y) i j) +
        2 * (α ^ 2 / (1 - α ^ 2)) * ((Yᴴ * Y) i j).re - (α ^ 2 / (1 - α ^ 2)) = 0 := by
  have hn0 : 0 < n := lt_trans zero_lt_one hn
  obtain ⟨_, _, h1sub_pos⟩ := isComplexETF_coherence_lt_one hd hn hα hβ hgram htight
  have hα_sq_le : α ^ 2 ≤ 1 := by linarith
  let en := blockSplitEquiv hn0
  have hgram_sub : (blockFormMatrix d n α Y)ᴴ * blockFormMatrix d n α Y =
      (X'ᴴ * X').submatrix en en := by
    rw [← hblock, submatrix_conjTranspose_equiv', Matrix.submatrix_mul_equiv]
  rw [conjTranspose_mul_blockFormMatrix hα_sq_le Y] at hgram_sub
  have hent := congrFun (congrFun hgram_sub (Sum.inr i)) (Sum.inr j)
  simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
    Matrix.allOnesMatrix_apply, smul_eq_mul, mul_one, Matrix.submatrix_apply] at hent
  have hne : en (Sum.inr i) ≠ en (Sum.inr j) := fun heq ↦ hij (Sum.inr.inj (en.injective heq))
  have hnorm_eq : ‖((α ^ 2 : ℝ) : ℂ) + ((1 - α ^ 2 : ℝ) : ℂ) * (Yᴴ * Y) i j‖ = α := by
    rw [hent]
    simpa [hne] using hgram (en (Sum.inr i)) (en (Sum.inr j))
  have hns : Complex.normSq (((α ^ 2 : ℝ) : ℂ) + ((1 - α ^ 2 : ℝ) : ℂ) * (Yᴴ * Y) i j) =
      α ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, hnorm_eq]
  set z : ℂ := (Yᴴ * Y) i j
  have hexp : ((α ^ 2 + (1 - α ^ 2) * z.re) ^ 2 + ((1 - α ^ 2) * z.im) ^ 2) = α ^ 2 := by
    have hre : (((α ^ 2 : ℝ) : ℂ) + ((1 - α ^ 2 : ℝ) : ℂ) * z).re =
        α ^ 2 + (1 - α ^ 2) * z.re := by
      rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    have him : (((α ^ 2 : ℝ) : ℂ) + ((1 - α ^ 2 : ℝ) : ℂ) * z).im =
        (1 - α ^ 2) * z.im := by
      rw [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, zero_add]
    rwa [Complex.normSq_apply, hre, him, ← sq, ← sq] at hns
  have hnsz : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply, sq, sq]
  have hquad : (1 - α ^ 2) * ((z.re ^ 2 + z.im ^ 2) * (1 - α ^ 2) +
      2 * α ^ 2 * z.re - α ^ 2) = 0 := by
    linarith [hexp]
  have hfactor : (z.re ^ 2 + z.im ^ 2) * (1 - α ^ 2) + 2 * α ^ 2 * z.re - α ^ 2 = 0 :=
    (mul_eq_zero.mp hquad).resolve_left h1sub_pos.ne'
  rw [hnsz]
  field_simp [h1sub_pos.ne']
  linarith [hfactor]

/-- Fundamental Gram algebra matrix identity for a complex equiangular tight frame in block form:
`K + (2 * γ) • R - γ • J = (γ + 1) • 1`, where `K = (Yᴴ * Y).map Complex.normSq`,
`R = (Yᴴ * Y).map Complex.re`, and `γ = α ^ 2 / (1 - α ^ 2)`. -/
theorem map_normSq_add_two_smul_map_re_sub_smul_allOnesMatrix {d n : ℕ} (hd : 1 < d)
    (hn : 1 < n) {X' : Matrix (Fin d) (Fin n) ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgram : ∀ i j : Fin n, ‖(X'ᴴ * X') i j‖ = if i = j then 1 else α)
    (htight : X' * X'ᴴ = (β : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    {Y : Matrix (Fin (d - 1)) (Fin (n - 1)) ℂ}
    (hblock : X'.submatrix (blockSplitEquiv (lt_trans zero_lt_one hd))
      (blockSplitEquiv (lt_trans zero_lt_one hn)) = blockFormMatrix d n α Y) :
    (Yᴴ * Y).map Complex.normSq +
        (2 * (α ^ 2 / (1 - α ^ 2))) • (Yᴴ * Y).map Complex.re -
        (α ^ 2 / (1 - α ^ 2)) •
          (Matrix.allOnesMatrix (Fin (n - 1)) (Fin (n - 1)) :
            Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) =
      (α ^ 2 / (1 - α ^ 2) + 1) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) := by
  have hY := (isComplexUNTF_of_blockForm hd hn hα hβ hgram htight hblock).1
  ext i j
  by_cases hij : i = j
  · subst hij
    have hdiag : (Yᴴ * Y) i i = 1 := diag_conjTranspose_mul_eq_one_of_isComplexUNTF hY i
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.allOnesMatrix_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hdiag,
      Complex.normSq_one, Complex.one_re]
    ring
  · have hq := normSq_add_two_mul_gamma_re_sub_gamma_eq_zero hd hn hα hβ hgram htight hblock hij
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.allOnesMatrix_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_one, mul_zero]
    linarith

end GramIdentity

section SpectralAndKernel

/-- `(Yᴴ * Y).map Complex.normSq` is real symmetric. -/
theorem isSymm_map_normSq {r c : ℕ} (Y : Matrix (Fin r) (Fin c) ℂ) :
    ((Yᴴ * Y).map Complex.normSq).IsSymm := by
  ext i j
  have hij : (Yᴴ * Y) j i = star ((Yᴴ * Y) i j) := by
    have hH : (Yᴴ * Y).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
  simp [Matrix.transpose_apply, Matrix.map_apply, hij, Complex.normSq_conj]

/-- `(Yᴴ * Y).map Complex.re` is real symmetric. -/
theorem isSymm_conjTranspose_mul_map_re {r c : ℕ} (Y : Matrix (Fin r) (Fin c) ℂ) :
    ((Yᴴ * Y).map Complex.re).IsSymm := by
  ext i j
  have hH : (Yᴴ * Y).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hij := congrFun (congrFun hH.eq j) i
  simpa [Matrix.transpose_apply, Matrix.map_apply, Matrix.conjTranspose_apply] using
    (congrArg Complex.re hij).symm

/-- `Y *ᵥ 1 = 0` implies `((Yᴴ * Y).map Complex.re) *ᵥ 1 = 0`. -/
theorem map_re_mulVec_ones_eq_zero {r c : ℕ} {Y : Matrix (Fin r) (Fin c) ℂ}
    (hY : Y *ᵥ (fun _ ↦ (1 : ℂ)) = 0) :
    ((Yᴴ * Y).map Complex.re) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  have hH : (Yᴴ * Y) *ᵥ (fun _ ↦ (1 : ℂ)) = 0 := by
    rw [← Matrix.mulVec_mulVec, hY, Matrix.mulVec_zero]
  ext i
  have hi := congrArg Complex.re (congrFun hH i)
  simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using hi

private lemma allOnesMatrix_mulVec_ones (m : ℕ) :
    (Matrix.allOnesMatrix (Fin m) (Fin m) : Matrix (Fin m) (Fin m) ℝ) *ᵥ (fun _ ↦ (1 : ℝ)) =
      (m : ℝ) • (fun _ ↦ (1 : ℝ)) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- For the block-form UNTF `Y`, `K *ᵥ 1 = ((n - 1) / (d - 1)) • 1`. -/
theorem map_normSq_mulVec_ones_eq {d n : ℕ} (hd : 1 < d) (hn : 1 < n)
    {X' : Matrix (Fin d) (Fin n) ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgram : ∀ i j : Fin n, ‖(X'ᴴ * X') i j‖ = if i = j then 1 else α)
    (htight : X' * X'ᴴ = (β : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    {Y : Matrix (Fin (d - 1)) (Fin (n - 1)) ℂ}
    (hblock : X'.submatrix (blockSplitEquiv (lt_trans zero_lt_one hd))
      (blockSplitEquiv (lt_trans zero_lt_one hn)) = blockFormMatrix d n α Y) :
    ((Yᴴ * Y).map Complex.normSq) *ᵥ (fun _ ↦ (1 : ℝ)) =
      (((n - 1 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) • (fun _ ↦ (1 : ℝ)) := by
  have hd0 : 0 < d := lt_trans zero_lt_one hd
  have hn0 : 0 < n := lt_trans zero_lt_one hn
  obtain ⟨_, _, hdn⟩ := isComplexETF_tightBound_eq hd0 hα hβ hgram htight
  obtain ⟨hα2, _, hdn_lt⟩ := isComplexETF_coherence_sq_eq hd0 hn hα hβ hgram htight
  obtain ⟨hγ, _⟩ := gammaParam_eq hd hdn_lt hα2
  have hY_ones := mulVec_ones_eq_zero_of_blockForm hd hn hα hβ hgram htight hblock
  have hR_ones := map_re_mulVec_ones_eq_zero hY_ones
  have hid := map_normSq_add_two_smul_map_re_sub_smul_allOnesMatrix hd hn hα hβ hgram htight hblock
  have hmul := congrArg (fun M : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ ↦ M *ᵥ (fun _ ↦ (1 : ℝ)))
    hid
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hR_ones,
    smul_zero, add_zero, allOnesMatrix_mulVec_ones, smul_smul] at hmul
  have hK : ((Yᴴ * Y).map Complex.normSq) *ᵥ (fun _ ↦ (1 : ℝ)) =
      ((α ^ 2 / (1 - α ^ 2) + 1) + (α ^ 2 / (1 - α ^ 2)) * ((n - 1 : ℕ) : ℝ)) •
        (fun _ ↦ (1 : ℝ)) := by
    have hK' := congrArg (· + (α ^ 2 / (1 - α ^ 2) * ((n - 1 : ℕ) : ℝ)) •
      (fun _ : Fin (n - 1) ↦ (1 : ℝ))) hmul
    ext i
    have hi := congrFun hK' i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  rw [hK]
  congr 1
  rw [hγ, Nat.cast_sub hd0, Nat.cast_sub hn0, Nat.cast_one]
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (1 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  field_simp [hd1_pos.ne', hn_pos.ne']
  ring

private lemma allOnesMatrix_mul_map_re_eq_zero {r c : ℕ} {Y : Matrix (Fin r) (Fin c) ℂ}
    (hY : Y *ᵥ (fun _ ↦ (1 : ℂ)) = 0) :
    (Matrix.allOnesMatrix (Fin c) (Fin c) : Matrix (Fin c) (Fin c) ℝ) *
      ((Yᴴ * Y).map Complex.re) = 0 := by
  have hR1 : ((Yᴴ * Y).map Complex.re) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
    map_re_mulVec_ones_eq_zero hY
  have hsymm : ((Yᴴ * Y).map Complex.re).IsSymm := isSymm_conjTranspose_mul_map_re Y
  ext i j
  have hj := congrFun hR1 j
  have hrow : ∑ k : Fin c, ((Yᴴ * Y).map Complex.re) k j = 0 := by
    have hsum : (∑ k : Fin c, ((Yᴴ * Y).map Complex.re) k j) =
        ∑ k : Fin c, ((Yᴴ * Y).map Complex.re) j k :=
      Finset.sum_congr rfl fun k _ ↦ (hsymm.apply k j).symm
    rw [hsum]
    simpa [Matrix.mulVec, dotProduct] using hj
  rw [Matrix.mul_apply]
  simpa [Matrix.map_apply] using hrow

private lemma map_re_mul_allOnesMatrix_eq_zero {r c : ℕ} {Y : Matrix (Fin r) (Fin c) ℂ}
    (hY : Y *ᵥ (fun _ ↦ (1 : ℂ)) = 0) :
    ((Yᴴ * Y).map Complex.re) *
      (Matrix.allOnesMatrix (Fin c) (Fin c) : Matrix (Fin c) (Fin c) ℝ) = 0 := by
  have hR1 : ((Yᴴ * Y).map Complex.re) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
    map_re_mulVec_ones_eq_zero hY
  ext i j
  have hi := congrFun hR1 i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi

/-- The real symmetric matrices `K = (Yᴴ * Y).map Complex.normSq` and
`R = (Yᴴ * Y).map Complex.re` commute: `K * R = R * K`. -/
theorem map_normSq_mul_map_re_comm {d n : ℕ} (hd : 1 < d) (hn : 1 < n)
    {X' : Matrix (Fin d) (Fin n) ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgram : ∀ i j : Fin n, ‖(X'ᴴ * X') i j‖ = if i = j then 1 else α)
    (htight : X' * X'ᴴ = (β : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    {Y : Matrix (Fin (d - 1)) (Fin (n - 1)) ℂ}
    (hblock : X'.submatrix (blockSplitEquiv (lt_trans zero_lt_one hd))
      (blockSplitEquiv (lt_trans zero_lt_one hn)) = blockFormMatrix d n α Y) :
    (Yᴴ * Y).map Complex.normSq * (Yᴴ * Y).map Complex.re =
      (Yᴴ * Y).map Complex.re * (Yᴴ * Y).map Complex.normSq := by
  have hY_ones := mulVec_ones_eq_zero_of_blockForm hd hn hα hβ hgram htight hblock
  have hid := map_normSq_add_two_smul_map_re_sub_smul_allOnesMatrix hd hn hα hβ hgram htight hblock
  set K : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := (Yᴴ * Y).map Complex.normSq
  set R : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := (Yᴴ * Y).map Complex.re
  set J : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := Matrix.allOnesMatrix (Fin (n - 1)) (Fin (n - 1))
  set γ : ℝ := α ^ 2 / (1 - α ^ 2)
  have hK : K = (γ + 1) • 1 - (2 * γ) • R + γ • J := by
    rw [← hid]
    abel
  rw [hK, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.smul_mul, allOnesMatrix_mul_map_re_eq_zero hY_ones, smul_zero, add_zero,
    Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
    Matrix.mul_smul, map_re_mul_allOnesMatrix_eq_zero hY_ones, smul_zero, add_zero]

/-- Any vector orthogonal to `1` is a `κ`-eigenvector of `K` if and only if it is a
`((γ + 1 - κ) / (2 * γ))`-eigenvector of `R` (so `κ + 2γ ρ = γ + 1`). -/
theorem eigenvector_map_normSq_iff_eigenvector_map_re_of_dotProduct_eq_zero {d n : ℕ}
    (hd : 1 < d) (hn : 1 < n)
    {X' : Matrix (Fin d) (Fin n) ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgram : ∀ i j : Fin n, ‖(X'ᴴ * X') i j‖ = if i = j then 1 else α)
    (htight : X' * X'ᴴ = (β : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    {Y : Matrix (Fin (d - 1)) (Fin (n - 1)) ℂ}
    (hblock : X'.submatrix (blockSplitEquiv (lt_trans zero_lt_one hd))
      (blockSplitEquiv (lt_trans zero_lt_one hn)) = blockFormMatrix d n α Y)
    {x : Fin (n - 1) → ℝ} (hx : (fun _ ↦ (1 : ℝ)) ⬝ᵥ x = 0) (κ : ℝ) :
    ((Yᴴ * Y).map Complex.normSq) *ᵥ x = κ • x ↔
      ((Yᴴ * Y).map Complex.re) *ᵥ x =
        (((α ^ 2 / (1 - α ^ 2)) + 1 - κ) / (2 * (α ^ 2 / (1 - α ^ 2)))) • x := by
  have hd0 : 0 < d := lt_trans zero_lt_one hd
  obtain ⟨hα2, _, hdn_lt⟩ := isComplexETF_coherence_sq_eq hd0 hn hα hβ hgram htight
  obtain ⟨_, hγ_pos⟩ := gammaParam_eq hd hdn_lt hα2
  have hid := map_normSq_add_two_smul_map_re_sub_smul_allOnesMatrix hd hn hα hβ hgram htight hblock
  have hJx : (Matrix.allOnesMatrix (Fin (n - 1)) (Fin (n - 1)) :
      Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) *ᵥ x = 0 := by
    ext i
    simpa [Matrix.mulVec] using hx
  have hmul := congrArg (fun M : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ ↦ M *ᵥ x) hid
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hJx,
    smul_zero, sub_zero] at hmul
  have h2γ_ne : (2 * (α ^ 2 / (1 - α ^ 2))) ≠ 0 := (mul_pos two_pos hγ_pos).ne'
  constructor
  · intro hKx
    rw [hKx] at hmul
    have h1 : (2 * (α ^ 2 / (1 - α ^ 2))) • (((Yᴴ * Y).map Complex.re) *ᵥ x) =
        ((α ^ 2 / (1 - α ^ 2)) + 1 - κ) • x := by
      ext i
      have hi := congrFun hmul i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    have h2 := congrArg ((2 * (α ^ 2 / (1 - α ^ 2)))⁻¹ • ·) h1
    rwa [smul_smul, inv_mul_cancel₀ h2γ_ne, one_smul, smul_smul, ← div_eq_inv_mul] at h2
  · intro hRx
    rw [hRx, smul_smul, mul_div_cancel₀ _ h2γ_ne] at hmul
    ext i
    have hi := congrFun hmul i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith

private lemma exists_orthonormalBasis_extending_unit_of_isSymm {m : ℕ} (hm : 0 < m)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR_symm : R.IsSymm)
    {u₀ : EuclideanSpace ℝ (Fin m)} (hu₀_norm : ‖u₀‖ = 1)
    (hRu₀ : Matrix.toEuclideanLin R u₀ = 0) :
    ∃ (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (ρ : Fin m → ℝ),
      (∀ i, R *ᵥ ⇑(b i) = ρ i • ⇑(b i)) ∧
      b ⟨0, hm⟩ = u₀ ∧
      ρ ⟨0, hm⟩ = 0 ∧
      (∀ i : Fin m, i ≠ ⟨0, hm⟩ → ⟪u₀, b i⟫_ℝ = 0) := by
  have hR_herm : R.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hR_symm
  have hR_lin_symm : (Matrix.toEuclideanLin R).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hR_herm
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := (Submodule.span ℝ {u₀})ᗮ
  have hW_inv : ∀ w ∈ W, Matrix.toEuclideanLin R w ∈ W := by
    intro w _ v hv
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    rw [← hR_lin_symm (c • u₀) w, map_smul, hRu₀, smul_zero, inner_zero_left]
  let T : W →ₗ[ℝ] W := (Matrix.toEuclideanLin R).restrict hW_inv
  have hT_symm : T.IsSymmetric := fun x y ↦ hR_lin_symm x.1 y.1
  let dW : ℕ := Module.finrank ℝ W
  have hdW : dW + 1 = m := by
    have hsp : Module.finrank ℝ (Submodule.span ℝ {u₀}) = 1 :=
      finrank_span_singleton (fun h0 ↦ by simp [h0] at hu₀_norm)
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u₀})
    rw [hsp, _root_.finrank_euclideanSpace_fin] at hadd
    change 1 + dW = m at hadd
    omega
  let bW : OrthonormalBasis (Fin dW) ℝ W := hT_symm.eigenvectorBasis (rfl : Module.finrank ℝ W = dW)
  let eqIdx : Fin 1 ⊕ Fin dW ≃ Fin m :=
    (finSumFinEquiv (m := 1) (n := dW)).trans (finCongr (by omega : 1 + dW = m))
  let vSum : Fin 1 ⊕ Fin dW → EuclideanSpace ℝ (Fin m) :=
    Sum.elim (fun _ ↦ u₀) (fun j ↦ (bW j : EuclideanSpace ℝ (Fin m)))
  let v : Fin m → EuclideanSpace ℝ (Fin m) := vSum ∘ eqIdx.symm
  have hv_orth : Orthonormal ℝ v := by
    have hvSum : Orthonormal ℝ vSum := by
      refine orthonormal_iff_ite.mpr fun a b ↦ ?_
      rcases a with a | a <;> rcases b with b | b
      · obtain rfl : a = 0 := Subsingleton.elim _ _
        obtain rfl : b = 0 := Subsingleton.elim _ _
        simp [vSum, hu₀_norm]
      · simp only [vSum, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
        exact (Submodule.mem_orthogonal _ _).mp (bW b).2 u₀
          (Submodule.subset_span (Set.mem_singleton u₀))
      · simp only [vSum, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).mp (bW a).2 u₀
          (Submodule.subset_span (Set.mem_singleton u₀))
      · simp only [vSum, Sum.elim_inr, Sum.inr.injEq]
        exact (orthonormal_iff_ite.mp bW.orthonormal a b)
    exact hvSum.comp eqIdx.symm eqIdx.symm.injective
  have hv_bot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx_orth : ∀ y ∈ Set.range v, ⟪y, x⟫_ℝ = 0 := fun y hy ↦
      (Submodule.mem_orthogonal _ _).mp hx y (Submodule.subset_span hy)
    have hxu₀ : ⟪u₀, x⟫_ℝ = 0 := hx_orth u₀ ⟨eqIdx (Sum.inl 0), by simp [v, vSum]⟩
    have hxW : x ∈ W := fun z hz ↦ by
      rw [Submodule.mem_span_singleton] at hz
      obtain ⟨c, rfl⟩ := hz
      rw [inner_smul_left, RCLike.conj_to_real, hxu₀, mul_zero]
    have hx_bW : ∀ j : Fin dW, ⟪bW j, ⟨x, hxW⟩⟫_ℝ = 0 := fun j ↦
      hx_orth (bW j : EuclideanSpace ℝ (Fin m)) ⟨eqIdx (Sum.inr j), by simp [v, vSum]⟩
    have hmem : (⟨x, hxW⟩ : W) = 0 :=
      bW.repr.injective (PiLp.ext fun j ↦ by
        simp [bW.repr_apply_apply, hx_bW j])
    exact congrArg Subtype.val hmem
  let b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hv_orth hv_bot
  have hb_apply : ∀ i, b i = v i := fun i ↦
    congrFun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk hv_orth hv_bot) i
  let i₀ : Fin m := ⟨0, hm⟩
  have heqIdx_inl : eqIdx (Sum.inl 0) = i₀ := by ext; simp [eqIdx, i₀]
  have hidx₀ : eqIdx.symm i₀ = Sum.inl 0 := eqIdx.symm_apply_eq.mpr heqIdx_inl.symm
  let ρ : Fin m → ℝ := fun i ↦
    match eqIdx.symm i with
    | Sum.inl _ => 0
    | Sum.inr j => hT_symm.eigenvalues rfl j
  refine ⟨b, ρ, fun i ↦ ?_, ?_, ?_, fun i hi ↦ ?_⟩
  · rw [hb_apply i]
    dsimp only [v, Function.comp_apply]
    cases hidx : eqIdx.symm i with
    | inl a =>
      simp only [vSum, Sum.elim_inl, ρ, hidx, zero_smul]
      simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hRu₀
    | inr j =>
      simp only [vSum, Sum.elim_inr, ρ, hidx]
      have heig := hT_symm.apply_eigenvectorBasis (rfl : Module.finrank ℝ W = dW) j
      have heig_val : (Matrix.toEuclideanLin R (bW j : EuclideanSpace ℝ (Fin m))).ofLp =
          (hT_symm.eigenvalues rfl j • (bW j : EuclideanSpace ℝ (Fin m))).ofLp :=
        congrArg (fun z : W ↦ (z : EuclideanSpace ℝ (Fin m)).ofLp) heig
      simpa [Matrix.toLpLin_apply] using heig_val
  · rw [hb_apply i₀]
    simp [v, Function.comp_apply, hidx₀, vSum]
  · change ρ i₀ = 0
    dsimp only [ρ]
    rw [hidx₀]
  · have hidx_ne : eqIdx.symm i ≠ Sum.inl 0 := fun heq ↦
      hi (show i = i₀ by rw [← heqIdx_inl, ← heq, eqIdx.apply_symm_apply])
    cases hidx : eqIdx.symm i with
    | inl a =>
      obtain rfl : a = 0 := Subsingleton.elim _ _
      exact (hidx_ne hidx).elim
    | inr j =>
      rw [hb_apply i]
      simp only [v, Function.comp_apply, hidx, vSum, Sum.elim_inr]
      exact (Submodule.mem_orthogonal _ _).mp (bW j).2 u₀
        (Submodule.subset_span (Set.mem_singleton u₀))

/-- **Simultaneous diagonalizability of `K` and `R`**: there exists an orthonormal basis `b` of
`EuclideanSpace ℝ (Fin (n - 1))` whose elements are simultaneous eigenvectors of both
`K = (Yᴴ * Y).map Complex.normSq` and `R = (Yᴴ * Y).map Complex.re`, with `b 0` proportional to `1`
and `b i ⊥ 1` (`κ_i + 2γ ρ_i = γ + 1`) for all `i ≠ 0`. -/
theorem exists_orthonormalBasis_eigenvectors_map_normSq_map_re {d n : ℕ} (hd : 1 < d) (hn : 1 < n)
    {X' : Matrix (Fin d) (Fin n) ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgram : ∀ i j : Fin n, ‖(X'ᴴ * X') i j‖ = if i = j then 1 else α)
    (htight : X' * X'ᴴ = (β : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    {Y : Matrix (Fin (d - 1)) (Fin (n - 1)) ℂ}
    (hblock : X'.submatrix (blockSplitEquiv (lt_trans zero_lt_one hd))
      (blockSplitEquiv (lt_trans zero_lt_one hn)) = blockFormMatrix d n α Y) :
    ∃ (b : OrthonormalBasis (Fin (n - 1)) ℝ (EuclideanSpace ℝ (Fin (n - 1))))
      (κ ρ : Fin (n - 1) → ℝ),
      (∀ i, ((Yᴴ * Y).map Complex.normSq) *ᵥ ⇑(b i) = κ i • ⇑(b i)) ∧
      (∀ i, ((Yᴴ * Y).map Complex.re) *ᵥ ⇑(b i) = ρ i • ⇑(b i)) ∧
      κ ⟨0, Nat.sub_pos_of_lt hn⟩ = ((n - 1 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) ∧
      ρ ⟨0, Nat.sub_pos_of_lt hn⟩ = 0 ∧
      (∀ i : Fin (n - 1), i ≠ ⟨0, Nat.sub_pos_of_lt hn⟩ →
        κ i + 2 * (α ^ 2 / (1 - α ^ 2)) * ρ i = α ^ 2 / (1 - α ^ 2) + 1) := by
  have hn1_pos : 0 < n - 1 := Nat.sub_pos_of_lt hn
  have hn1_real_pos : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr hn1_pos
  let s : ℝ := Real.sqrt ((n - 1 : ℕ) : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn1_real_pos
  let onesVec : EuclideanSpace ℝ (Fin (n - 1)) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let u₀ : EuclideanSpace ℝ (Fin (n - 1)) := s⁻¹ • onesVec
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hones_sq : ‖onesVec‖ ^ 2 = ((n - 1 : ℕ) : ℝ) := by
      simp [onesVec, EuclideanSpace.norm_sq_eq]
    have hones_norm : ‖onesVec‖ = s := by
      rw [← Real.sqrt_sq (norm_nonneg onesVec), hones_sq]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), hones_norm,
      inv_mul_cancel₀ hs_pos.ne']
  set R : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := (Yᴴ * Y).map Complex.re
  set K : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := (Yᴴ * Y).map Complex.normSq
  have hY_ones := mulVec_ones_eq_zero_of_blockForm hd hn hα hβ hgram htight hblock
  have hR_ones : R *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := map_re_mulVec_ones_eq_zero hY_ones
  have hRu₀ : Matrix.toEuclideanLin R u₀ = 0 := by
    apply PiLp.ext fun i ↦ ?_
    have hi := congrFun hR_ones i
    simp [u₀, onesVec, Matrix.toLpLin_apply, hi]
  obtain ⟨b, ρ, hRb, hb₀, hρ₀, hb_orth⟩ :=
    exists_orthonormalBasis_extending_unit_of_isSymm hn1_pos (isSymm_conjTranspose_mul_map_re Y)
      hu₀_norm hRu₀
  have hK_ones := map_normSq_mulVec_ones_eq hd hn hα hβ hgram htight hblock
  have hKu₀ : K *ᵥ ⇑u₀ = (((n - 1 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) • ⇑u₀ := by
    have h : K *ᵥ (s⁻¹ • (fun _ : Fin (n - 1) ↦ (1 : ℝ))) =
        s⁻¹ • (K *ᵥ (fun _ ↦ (1 : ℝ))) := Matrix.mulVec_smul K s⁻¹ _
    rw [hK_ones, smul_comm] at h
    exact h
  let γ : ℝ := α ^ 2 / (1 - α ^ 2)
  let κ : Fin (n - 1) → ℝ := fun i ↦
    if i = ⟨0, hn1_pos⟩ then ((n - 1 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) else γ + 1 - 2 * γ * ρ i
  have hdot : ∀ i : Fin (n - 1), i ≠ ⟨0, hn1_pos⟩ → (fun _ ↦ (1 : ℝ)) ⬝ᵥ ⇑(b i) = 0 := by
    intro i hi
    have horth : ⟪onesVec, b i⟫_ℝ = 0 := by
      have h1 := congrArg (s * ·) (hb_orth i hi)
      rw [mul_zero, ← real_inner_smul_left, smul_smul, mul_inv_cancel₀ hs_pos.ne',
        one_smul] at h1
      exact h1
    rw [PiLp.inner_apply] at horth
    simpa [onesVec, dotProduct, mul_comm] using horth
  refine ⟨b, κ, ρ, fun i ↦ ?_, hRb, ?_, hρ₀, fun i hi ↦ ?_⟩
  · by_cases hi : i = ⟨0, hn1_pos⟩
    · subst hi
      simpa [κ, hb₀] using hKu₀
    · simp only [κ, hi, ↓reduceIte]
      rw [eigenvector_map_normSq_iff_eigenvector_map_re_of_dotProduct_eq_zero hd hn hα hβ hgram
        htight hblock (hdot i hi)]
      have hd0 : 0 < d := lt_trans zero_lt_one hd
      obtain ⟨hα2, _, hdn_lt⟩ := isComplexETF_coherence_sq_eq hd0 hn hα hβ hgram htight
      obtain ⟨_, hγ_pos⟩ := gammaParam_eq hd hdn_lt hα2
      have hγ_ne : γ ≠ 0 := hγ_pos.ne'
      have hc : (γ + 1 - (γ + 1 - 2 * γ * ρ i)) / (2 * γ) = ρ i := by
        field_simp [hγ_ne]
        ring
      rw [hc]
      exact hRb i
  · simp [κ]
  · simp only [κ, hi, ↓reduceIte, γ]
    ring

/-- **Kernel equality (`ker K = ker (R - μ I)`)**:
`LinearMap.ker K.mulVecLin = LinearMap.ker (R - μ • 1).mulVecLin`, where
`μ = (γ + 1) / (2 * γ) = d * (n - 1) / (2 * (n - d))`. -/
theorem ker_map_normSq_eq_ker_map_re_sub {d n : ℕ} (hd : 1 < d) (hn : 1 < n)
    {X' : Matrix (Fin d) (Fin n) ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgram : ∀ i j : Fin n, ‖(X'ᴴ * X') i j‖ = if i = j then 1 else α)
    (htight : X' * X'ᴴ = (β : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    {Y : Matrix (Fin (d - 1)) (Fin (n - 1)) ℂ}
    (hblock : X'.submatrix (blockSplitEquiv (lt_trans zero_lt_one hd))
      (blockSplitEquiv (lt_trans zero_lt_one hn)) = blockFormMatrix d n α Y) :
    LinearMap.ker ((Yᴴ * Y).map Complex.normSq).mulVecLin =
      LinearMap.ker (((Yᴴ * Y).map Complex.re) -
        ((α ^ 2 / (1 - α ^ 2) + 1) / (2 * (α ^ 2 / (1 - α ^ 2)))) •
          (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)).mulVecLin := by
  have hd0 : 0 < d := lt_trans zero_lt_one hd
  have hn0 : 0 < n := lt_trans zero_lt_one hn
  obtain ⟨_, _, hdn⟩ := isComplexETF_tightBound_eq hd0 hα hβ hgram htight
  obtain ⟨hα2, _, hdn_lt⟩ := isComplexETF_coherence_sq_eq hd0 hn hα hβ hgram htight
  obtain ⟨hγ, hγ_pos⟩ := gammaParam_eq hd hdn_lt hα2
  obtain ⟨_, hμ_pos⟩ := muParam_eq hd hdn_lt hγ
  have hY_ones := mulVec_ones_eq_zero_of_blockForm hd hn hα hβ hgram htight hblock
  have hR_ones := map_re_mulVec_ones_eq_zero hY_ones
  have hK_ones := map_normSq_mulVec_ones_eq hd hn hα hβ hgram htight hblock
  have hK_symm : ((Yᴴ * Y).map Complex.normSq).IsSymm := isSymm_map_normSq Y
  have hR_symm : ((Yᴴ * Y).map Complex.re).IsSymm := isSymm_conjTranspose_mul_map_re Y
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_eq_zero]
  constructor
  · intro hKx
    have hdot : (fun _ : Fin (n - 1) ↦ (1 : ℝ)) ⬝ᵥ x = 0 := by
      have h1 : (((n - 1 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) *
          ((fun _ : Fin (n - 1) ↦ (1 : ℝ)) ⬝ᵥ x) = 0 := by
        calc
          (((n - 1 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) * ((fun _ ↦ (1 : ℝ)) ⬝ᵥ x) =
              ((((n - 1 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) • (fun _ ↦ (1 : ℝ))) ⬝ᵥ x := by
            rw [smul_dotProduct, smul_eq_mul]
          _ = (((Yᴴ * Y).map Complex.normSq) *ᵥ (fun _ ↦ (1 : ℝ))) ⬝ᵥ x := by rw [hK_ones]
          _ = (fun _ ↦ (1 : ℝ)) ⬝ᵥ (((Yᴴ * Y).map Complex.normSq) *ᵥ x) :=
            hK_symm.mulVec_dotProduct _ _
          _ = 0 := by rw [hKx, dotProduct_zero]
      have hcoef : (((n - 1 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) ≠ 0 :=
        (div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn))
          (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hd))).ne'
      exact (mul_eq_zero.mp h1).resolve_left hcoef
    have hiff := eigenvector_map_normSq_iff_eigenvector_map_re_of_dotProduct_eq_zero hd hn hα hβ
      hgram htight hblock hdot 0
    rw [zero_smul, sub_zero] at hiff
    exact hiff.mp hKx
  · intro hRx
    have hdot : (fun _ : Fin (n - 1) ↦ (1 : ℝ)) ⬝ᵥ x = 0 := by
      have h1 : ((α ^ 2 / (1 - α ^ 2) + 1) / (2 * (α ^ 2 / (1 - α ^ 2)))) *
          ((fun _ : Fin (n - 1) ↦ (1 : ℝ)) ⬝ᵥ x) = 0 := by
        calc
          ((α ^ 2 / (1 - α ^ 2) + 1) / (2 * (α ^ 2 / (1 - α ^ 2)))) *
              ((fun _ ↦ (1 : ℝ)) ⬝ᵥ x) =
              (fun _ ↦ (1 : ℝ)) ⬝ᵥ
                (((α ^ 2 / (1 - α ^ 2) + 1) / (2 * (α ^ 2 / (1 - α ^ 2)))) • x) := by
            rw [dotProduct_smul, smul_eq_mul]
          _ = (fun _ ↦ (1 : ℝ)) ⬝ᵥ (((Yᴴ * Y).map Complex.re) *ᵥ x) := by rw [hRx]
          _ = (((Yᴴ * Y).map Complex.re) *ᵥ (fun _ ↦ (1 : ℝ))) ⬝ᵥ x :=
            (hR_symm.mulVec_dotProduct _ _).symm
          _ = 0 := by rw [hR_ones, zero_dotProduct]
      exact (mul_eq_zero.mp h1).resolve_left hμ_pos.ne'
    have hiff := eigenvector_map_normSq_iff_eigenvector_map_re_of_dotProduct_eq_zero hd hn hα hβ
      hgram htight hblock hdot 0
    rw [zero_smul, sub_zero] at hiff
    exact hiff.mpr hRx

end SpectralAndKernel

section RankBounds

/-- Complex embedding of `K = H.map Complex.normSq`:
`K.map Complex.ofReal = H ⊙ H.map star`. -/
theorem map_normSq_map_ofReal {m : Type*} (H : Matrix m m ℂ) :
    (H.map Complex.normSq).map Complex.ofReal = H ⊙ H.map star := by
  ext i j
  simp only [Matrix.map_apply, Matrix.hadamard_apply]
  exact Complex.ext (by simp [Complex.normSq_apply]) (by simp; ring)

/-- Complex embedding of `R = H.map Complex.re`:
`R.map Complex.ofReal = (1 / 2 : ℂ) • (H + H.map star)`. -/
theorem map_re_map_ofReal {m : Type*} (H : Matrix m m ℂ) :
    (H.map Complex.re).map Complex.ofReal = (1 / 2 : ℂ) • (H + H.map star) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  exact Complex.ext (by simp; ring) (by simp)

private lemma rank_conjTranspose_mul_le {r c : ℕ} (Y : Matrix (Fin r) (Fin c) ℂ) :
    (Yᴴ * Y).rank ≤ r := by
  calc
    (Yᴴ * Y).rank ≤ Yᴴ.rank := Matrix.rank_mul_le_left Yᴴ Y
    _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width Yᴴ
    _ = r := Fintype.card_fin r

private lemma rank_map_star_eq {m : Type*} [Fintype m] (H : Matrix m m ℂ) :
    (H.map star).rank = H.rank := by
  have h : H.map star = H.map (starRingEnd ℂ) := rfl
  rw [h, Matrix.rank_map]

/-- Hadamard rank bound on `K = (Yᴴ * Y).map Complex.normSq`: `K.rank ≤ r ^ 2`. -/
theorem rank_map_normSq_le {r c : ℕ} (Y : Matrix (Fin r) (Fin c) ℂ) :
    Matrix.rank ((Yᴴ * Y).map Complex.normSq) ≤ r ^ 2 := by
  let H : Matrix (Fin c) (Fin c) ℂ := Yᴴ * Y
  have hrank_map : (H.map Complex.normSq).rank =
      ((H.map Complex.normSq).map Complex.ofReal).rank :=
    (Matrix.rank_map (H.map Complex.normSq) Complex.ofRealHom).symm
  have hof : (H.map Complex.normSq).map Complex.ofReal = H ⊙ H.map star :=
    map_normSq_map_ofReal H
  have hH_le : H.rank ≤ r := rank_conjTranspose_mul_le Y
  calc
    (H.map Complex.normSq).rank = (H ⊙ H.map star).rank := by
      rw [hrank_map]
      exact congrArg Matrix.rank hof
    _ ≤ H.rank * (H.map star).rank := Matrix.rank_hadamard_le H (H.map star)
    _ = H.rank * H.rank := by rw [rank_map_star_eq]
    _ ≤ r * r := Nat.mul_le_mul hH_le hH_le
    _ = r ^ 2 := (sq r).symm

/-- Subadditivity rank bound on `R = (Yᴴ * Y).map Complex.re`: `R.rank ≤ 2 * r`. -/
theorem rank_map_re_le {r c : ℕ} (Y : Matrix (Fin r) (Fin c) ℂ) :
    Matrix.rank ((Yᴴ * Y).map Complex.re) ≤ 2 * r := by
  let H : Matrix (Fin c) (Fin c) ℂ := Yᴴ * Y
  have hrank_map : (H.map Complex.re).rank =
      ((H.map Complex.re).map Complex.ofReal).rank :=
    (Matrix.rank_map (H.map Complex.re) Complex.ofRealHom).symm
  have hof : (H.map Complex.re).map Complex.ofReal = (1 / 2 : ℂ) • (H + H.map star) :=
    map_re_map_ofReal H
  have hhalf : (1 / 2 : ℂ) ∈ nonZeroDivisors ℂ :=
    mem_nonZeroDivisors_of_ne_zero (by norm_num)
  have hH_le : H.rank ≤ r := rank_conjTranspose_mul_le Y
  calc
    (H.map Complex.re).rank = ((1 / 2 : ℂ) • (H + H.map star)).rank := by
      rw [hrank_map]
      exact congrArg Matrix.rank hof
    _ = (H + H.map star).rank := Matrix.rank_smul_of_mem_nonZeroDivisors _ hhalf
    _ ≤ H.rank + (H.map star).rank := Matrix.rank_add_le H (H.map star)
    _ = H.rank + H.rank := by rw [rank_map_star_eq]
    _ ≤ r + r := Nat.add_le_add hH_le hH_le
    _ = 2 * r := (two_mul r).symm

end RankBounds

end Papers.arxiv_2605_28738
