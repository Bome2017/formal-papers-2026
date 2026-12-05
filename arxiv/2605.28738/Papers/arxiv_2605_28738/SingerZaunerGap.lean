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

public import PaperLib.Analysis.EquiangularTightFrame.Fourier
public import Papers.arxiv_2605_28738.GramAlgebra

import PaperLib.LinearAlgebra.Matrix.ComplexIdempotent
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases

/-!
# The Singer--Zauner Gap for Complex Equiangular Tight Frames

Formalization of the main impossibility theorem, its `(3, 8)`
corollary, and boundary non-vacuity/sharpness witnesses from Sections 1 and 2 of
`arXiv:2605.28738v1` (`singer_zauner_arxiv.tex`).

Starting from the block-form UNTF `Y : Matrix (Fin (d - 1)) (Fin (n - 1)) ℂ`, the scaled Gram
matrix `P := ((d - 1) / (n - 1)) • (Yᴴ * Y)` is a complex Hermitian orthogonal projection
(`IsIdempotentElem P`). Under `1 < d`, `d * (d + 1) / 2 < n`, and `n < d ^ 2`, the eigenvalue
parameter `λ := d * (d - 1) / (2 * (n - d))` satisfies `1 / 2 < λ < 1`. Applying the complex
idempotent eigenspace pairing (`PaperLib.LinearAlgebra.Matrix.ComplexIdempotent`) to `P`
places both `ker (P.map Complex.re - λ • 1)` and `ker (P.map Complex.re - (1 - λ) • 1)` inside
`LinearMap.range R.mulVecLin` as orthogonal subspaces of equal dimension `Module.finrank ℝ (ker K)`,
yielding `2 * (d - 1) ≥ R.rank ≥ 2 * (n - 1 - K.rank) ≥ 2 * (n - 1 - (d - 1) ^ 2)` and hence
`n ≤ d ^ 2 - d + 1`.

## Main declarations

* `isHermitian_scaledGram`, `isIdempotentElem_scaledGram`,
  `lambdaParam_mem_Ioo`, `two_mul_finrank_ker_map_normSq_le_rank_map_re`.
* `le_of_isComplexETF_of_lt_sq`, `not_isComplexETF_singerZaunerGap`,
  `not_exists_complexETF_singerZaunerGap`, `not_exists_complexETF_three_eight`.
* `singerThreeSevenMatrix`, `isComplexETF_singerThreeSevenMatrix`,
  `exists_complexETF_three_seven` (Singer difference-set boundary `n = d ^ 2 - d + 1`).
* `sicTwoFourMatrix`, `isComplexETF_sicTwoFourMatrix`,
  `exists_complexETF_two_four` (Zauner SIC-POVM boundary `n = d ^ 2`).

## Source correspondence

Anchored to `singer_zauner_arxiv.tex`:
* Lines 58, 91–92 (Zauner and Singer boundaries): `singerThreeSevenMatrix`,
  `isComplexETF_singerThreeSevenMatrix`, `exists_complexETF_three_seven`,
  `sicTwoFourMatrix`, `isComplexETF_sicTwoFourMatrix`,
  `exists_complexETF_two_four`.
* Lines 84–90 (`\label{thm.singer-zauner gap}` and `(3, 8)`):
  `not_isComplexETF_singerZaunerGap`, `not_exists_complexETF_singerZaunerGap`,
  `not_exists_complexETF_three_eight`.
* Lines 98–100 and 201–262 (main proof):
  `isHermitian_scaledGram`, `isIdempotentElem_scaledGram`,
  `lambdaParam_mem_Ioo`, `two_mul_finrank_ker_map_normSq_le_rank_map_re`,
  `le_of_isComplexETF_of_lt_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_28738

open scoped Matrix

section ProjectionAndGap

private lemma lt_of_tri_lt {d n : ℕ} (hd : 1 < d) (hlo : d * (d + 1) / 2 < n) : d < n := by
  have h2d : 2 * d ≤ d * (d + 1) := by nlinarith
  have hdiv : d ≤ d * (d + 1) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
  exact lt_of_le_of_lt hdiv hlo

/-- The scaled Gram matrix `P := ((d - 1) / (n - 1)) • (Yᴴ * Y)` is Hermitian. -/
theorem isHermitian_scaledGram {d n : ℕ} (Y : Matrix (Fin (d - 1)) (Fin (n - 1)) ℂ) :
    (((((d - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) : ℝ) : ℂ) • (Yᴴ * Y)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal]

/-- Because `Y` is a `(d - 1) × (n - 1)` complex UNTF with `1 < d` and `1 < n`,
`P := ((d - 1) / (n - 1)) • (Yᴴ * Y)` is idempotent (`P * P = P`). -/
theorem isIdempotentElem_scaledGram {d n : ℕ} (hd : 1 < d) (hn : 1 < n)
    {Y : Matrix (Fin (d - 1)) (Fin (n - 1)) ℂ} (hY : IsComplexUNTF Y) :
    IsIdempotentElem (((((d - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) : ℝ) : ℂ) • (Yᴴ * Y)) := by
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hd)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)
  let c : ℝ := ((d - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)
  have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast (div_pos hd1_pos hn1_pos).ne'
  have hYY : Y * Yᴴ = ((c : ℂ)⁻¹) • (1 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℂ) := by
    have h := hY.2
    have hinv : (c : ℂ)⁻¹ = ((((n - 1 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_inv, inv_div]
    rwa [hinv]
  rw [IsIdempotentElem]
  calc
    ((c : ℂ) • (Yᴴ * Y)) * ((c : ℂ) • (Yᴴ * Y))
        = ((c : ℂ) * (c : ℂ)) • (Yᴴ * (Y * Yᴴ) * Y) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, Matrix.mul_assoc,
            ← Matrix.mul_assoc Y (Yᴴ) Y]
    _ = ((c : ℂ) * (c : ℂ)) •
          (Yᴴ * ((c : ℂ)⁻¹ • (1 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℂ)) * Y) := by
          rw [hYY]
    _ = ((c : ℂ) * (c : ℂ) * (c : ℂ)⁻¹) • (Yᴴ * Y) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, mul_assoc]
    _ = (c : ℂ) • (Yᴴ * Y) := by
          rw [mul_assoc, mul_inv_cancel₀ hc_ne, mul_one]

/-- When `1 < d`, `d * (d + 1) / 2 < n`, and `n < d ^ 2`, the eigenvalue parameter
`λ := d * (d - 1) / (2 * (n - d))` satisfies `1 / 2 < λ < 1`. -/
theorem lambdaParam_mem_Ioo {d n : ℕ} (hd : 1 < d) (hlo : d * (d + 1) / 2 < n)
    (hhi : n < d ^ 2) :
    ((d : ℝ) * ((d : ℝ) - 1) / (2 * ((n : ℝ) - d))) ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_trans zero_lt_one hd)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (1 : ℝ) < d := by exact_mod_cast hd
    linarith
  have htri : d * (d + 1) < 2 * n := by
    have heven : 2 ∣ d * (d + 1) := by
      rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    omega
  have hdn : d < n := lt_of_tri_lt hd hlo
  have hnd_pos : (0 : ℝ) < (n : ℝ) - d := by
    have : (d : ℝ) < n := by exact_mod_cast hdn
    linarith
  have htri_r : (d : ℝ) * ((d : ℝ) + 1) < 2 * (n : ℝ) := by exact_mod_cast htri
  have hhi_r : (n : ℝ) < (d : ℝ) ^ 2 := by exact_mod_cast hhi
  constructor
  · rw [lt_div_iff₀ (mul_pos two_pos hnd_pos)]
    nlinarith
  · rw [div_lt_one (mul_pos two_pos hnd_pos)]
    linarith

/-- Lower bound `2 * finrank (ker K) ≤ rank R` in the Singer--Zauner window
`1 < d`, `d * (d + 1) / 2 < n < d ^ 2`. -/
theorem two_mul_finrank_ker_map_normSq_le_rank_map_re {d n : ℕ} (hd : 1 < d)
    (hlo : d * (d + 1) / 2 < n) (hhi : n < d ^ 2)
    {X' : Matrix (Fin d) (Fin n) ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgram : ∀ i j : Fin n, ‖(X'ᴴ * X') i j‖ = if i = j then 1 else α)
    (htight : X' * X'ᴴ = (β : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    {Y : Matrix (Fin (d - 1)) (Fin (n - 1)) ℂ}
    (hblock : X'.submatrix (blockSplitEquiv (lt_trans zero_lt_one hd))
      (blockSplitEquiv (by
        have h2d : 2 * d ≤ d * (d + 1) := by nlinarith
        have hdiv : d ≤ d * (d + 1) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
        exact lt_trans zero_lt_one (lt_trans hd (lt_of_le_of_lt hdiv hlo)))) =
        blockFormMatrix d n α Y) :
    2 * Module.finrank ℝ (LinearMap.ker ((Yᴴ * Y).map Complex.normSq).mulVecLin) ≤
      Matrix.rank ((Yᴴ * Y).map Complex.re) := by
  have hdn : d < n := lt_of_tri_lt hd hlo
  have hn : 1 < n := lt_trans hd hdn
  have hd0 : 0 < d := lt_trans zero_lt_one hd
  have hn0 : 0 < n := lt_trans zero_lt_one hn
  have hY_untf := (isComplexUNTF_of_blockForm hd hn hα hβ hgram htight hblock).1
  obtain ⟨hα2, _, _⟩ := isComplexETF_coherence_sq_eq hd0 hn hα hβ hgram htight
  obtain ⟨hγ, _⟩ := gammaParam_eq hd hdn hα2
  obtain ⟨hμ, _⟩ := muParam_eq hd hdn hγ
  set γ : ℝ := α ^ 2 / (1 - α ^ 2)
  set μ : ℝ := (γ + 1) / (2 * γ)
  set c : ℝ := ((d - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)
  have hc_pos : 0 < c :=
    div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hd)) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn))
  set P : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ := (c : ℂ) • (Yᴴ * Y)
  have hP_herm : P.IsHermitian := isHermitian_scaledGram Y
  have hP_idem : IsIdempotentElem P := isIdempotentElem_scaledGram hd hn hY_untf
  set lam : ℝ := (d : ℝ) * ((d : ℝ) - 1) / (2 * ((n : ℝ) - d))
  have hlam_Ioo : lam ∈ Set.Ioo (1 / 2 : ℝ) 1 := lambdaParam_mem_Ioo hd hlo hhi
  have hlam_01 : lam ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hlam_Ioo.1], hlam_Ioo.2⟩
  have hlam_ne0 : lam ≠ 0 := hlam_01.1.ne'
  have h1lam_ne0 : 1 - lam ≠ 0 := (sub_pos.mpr hlam_01.2).ne'
  have hlam_ne_half : lam ≠ 1 / 2 := hlam_Ioo.1.ne'
  have hcμ : c * μ = lam := by
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (1 : ℝ) < d := by exact_mod_cast hd
      linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (1 : ℝ) < n := by exact_mod_cast hn
      linarith
    have hnd_pos : (0 : ℝ) < (n : ℝ) - d := by
      have : (d : ℝ) < n := by exact_mod_cast hdn
      linarith
    have hμ' : μ = (d : ℝ) * ((n : ℝ) - 1) / (2 * ((n : ℝ) - d)) := hμ
    rw [hμ']
    dsimp only [c, lam]
    rw [Nat.cast_sub hd0, Nat.cast_sub hn0, Nat.cast_one]
    field_simp [hd1_pos.ne', hn1_pos.ne', hnd_pos.ne']
  set R : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := (Yᴴ * Y).map Complex.re
  set K : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := (Yᴴ * Y).map Complex.normSq
  have hPre_eq : P.map Complex.re = c • R := by
    ext i j
    simp [P, R, Complex.ofReal_re]
  have hker_eq : LinearMap.ker (R - μ • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)).mulVecLin =
      LinearMap.ker
        (P.map Complex.re - lam • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)).mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero, hPre_eq, ← hcμ, mul_smul]
    constructor
    · intro hx; rw [hx]
    · intro hx; exact smul_right_injective (Fin (n - 1) → ℝ) hc_pos.ne' hx
  have hkerK : LinearMap.ker K.mulVecLin =
      LinearMap.ker
        (P.map Complex.re - lam • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)).mulVecLin :=
    (ker_map_normSq_eq_ker_map_re_sub hd hn hα hβ hgram htight hblock).trans hker_eq
  let S₁ : Submodule ℝ (Fin (n - 1) → ℝ) :=
    LinearMap.ker (P.map Complex.re - lam • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)).mulVecLin
  let S₂ : Submodule ℝ (Fin (n - 1) → ℝ) :=
    LinearMap.ker
      (P.map Complex.re - (1 - lam) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)).mulVecLin
  have hdim_eq : Module.finrank ℝ S₁ = Module.finrank ℝ S₂ :=
    PaperLib.Matrix.finrank_ker_map_re_sub_smul_eq hP_idem hlam_01
  have hrange_eq : LinearMap.range (P.map Complex.re).mulVecLin = LinearMap.range R.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, hPre_eq, Matrix.smul_mulVec]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨c • x, Matrix.mulVec_smul R c x⟩
    · rintro ⟨x, rfl⟩
      exact ⟨c⁻¹ • x, by rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]⟩
  have hS₁_le : S₁ ≤ LinearMap.range R.mulVecLin := fun x hx ↦ by
    rw [← hrange_eq]
    exact PaperLib.Matrix.mem_range_mulVecLin_of_mem_ker_sub_smul hlam_ne0 hx
  have hS₂_le : S₂ ≤ LinearMap.range R.mulVecLin := fun x hx ↦ by
    rw [← hrange_eq]
    exact PaperLib.Matrix.mem_range_mulVecLin_of_mem_ker_sub_smul h1lam_ne0 hx
  have hdisj : Disjoint S₁ S₂ := by
    rw [disjoint_iff, eq_bot_iff]
    intro x hx
    rcases hx with ⟨hx₁, hx₂⟩
    have hdot : x ⬝ᵥ x = 0 :=
      PaperLib.Matrix.IsHermitian.dotProduct_eq_zero_of_mem_ker_sub_smul hP_herm hlam_ne_half
        hx₁ hx₂
    have hsq : ∑ i : Fin (n - 1), x i ^ 2 = 0 := by
      simpa [dotProduct, sq] using hdot
    ext i
    have hi := Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (x k)) |>.mp hsq i
      (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
  rw [hdisj.eq_bot, finrank_bot, add_zero, ← hdim_eq] at hsup_dim
  have hle_range :
      Module.finrank ℝ ↥(S₁ ⊔ S₂) ≤ Module.finrank ℝ ↥(LinearMap.range R.mulVecLin) :=
    Submodule.finrank_mono (sup_le hS₁_le hS₂_le)
  have hker_dim : Module.finrank ℝ (LinearMap.ker K.mulVecLin) = Module.finrank ℝ S₁ := by
    rw [hkerK]
  change 2 * Module.finrank ℝ (LinearMap.ker K.mulVecLin) ≤ R.rank
  rw [Matrix.rank, hker_dim]
  omega

private lemma blockForm_extract_same_alpha {d n : ℕ} (hd : 1 < d) (hn : 1 < n)
    {X' : Matrix (Fin d) (Fin n) ℂ} {α : ℝ} (hα : 0 < α)
    {Y : Matrix (Fin (d - 1)) (Fin (n - 1)) ℂ}
    (hblock : X'.submatrix (blockSplitEquiv (lt_trans zero_lt_one hd))
      (blockSplitEquiv (lt_trans zero_lt_one hn)) = blockFormMatrix d n α Y)
    {α' : ℝ} (hgram' : ∀ i j : Fin n, ‖(X'ᴴ * X') i j‖ = if i = j then 1 else α') :
    α' = α := by
  have hd0 : 0 < d := lt_trans zero_lt_one hd
  have hn0 : 0 < n := lt_trans zero_lt_one hn
  have hn1_pos : 0 < n - 1 := Nat.sub_pos_of_lt hn
  let ed := blockSplitEquiv hd0
  let en := blockSplitEquiv hn0
  let j₀ : Fin (n - 1) := ⟨0, hn1_pos⟩
  have hα_sq_le : α ^ 2 ≤ 1 := by
    have hblock_01 : X' (ed (Sum.inl 0)) (en (Sum.inr j₀)) = (α : ℂ) := by
      have h := congrFun (congrFun hblock (Sum.inl 0)) (Sum.inr j₀)
      simpa [blockFormMatrix_def, ed, en] using h
    have hsq_le : ‖X' (ed (Sum.inl 0)) (en (Sum.inr j₀))‖ ^ 2 ≤
        ‖Matrix.frameCol X' (en (Sum.inr j₀))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Matrix.frameCol_apply] using Finset.single_le_sum
        (fun i _ ↦ sq_nonneg ‖X' i (en (Sum.inr j₀))‖) (Finset.mem_univ (ed (Sum.inl 0)))
    have hnorm01 : α ≤ ‖Matrix.frameCol X' (en (Sum.inr j₀))‖ := by
      have ha : ‖X' (ed (Sum.inl 0)) (en (Sum.inr j₀))‖ = α := by
        rw [hblock_01, Complex.norm_real, Real.norm_of_nonneg hα.le]
      rw [ha] at hsq_le
      nlinarith [norm_nonneg (Matrix.frameCol X' (en (Sum.inr j₀))), hα]
    have hnorm1 : ‖Matrix.frameCol X' (en (Sum.inr j₀))‖ = 1 := by
      have hjj := hgram' (en (Sum.inr j₀)) (en (Sum.inr j₀))
      simp only [↓reduceIte, ← Matrix.inner_frameCol_eq_conjTranspose_mul,
        inner_self_eq_norm_sq_to_K] at hjj
      have hsq : ‖Matrix.frameCol X' (en (Sum.inr j₀))‖ ^ 2 = 1 := by
        simpa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using hjj
      exact (sq_eq_one_iff.mp hsq).resolve_right
        (by linarith [norm_nonneg (Matrix.frameCol X' (en (Sum.inr j₀)))])
    nlinarith [hnorm01, hnorm1, hα]
  have hsub_conj : (X'.submatrix ed en)ᴴ = (X'ᴴ).submatrix en ed := rfl
  have hgram_sub : (blockFormMatrix d n α Y)ᴴ * blockFormMatrix d n α Y =
      (X'ᴴ * X').submatrix en en := by
    rw [← hblock, hsub_conj, Matrix.submatrix_mul_equiv]
  have h01 := congrFun (congrFun hgram_sub (Sum.inl 0)) (Sum.inr j₀)
  rw [conjTranspose_mul_blockFormMatrix hα_sq_le Y] at h01
  simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.allOnesMatrix_apply,
    smul_eq_mul, mul_one, Matrix.submatrix_apply] at h01
  have hne : en (Sum.inl 0) ≠ en (Sum.inr j₀) := fun heq ↦ by
    have := en.injective heq
    cases this
  have hnorm_eq := hgram' (en (Sum.inl 0)) (en (Sum.inr j₀))
  simp only [hne, ↓reduceIte, ← h01, Complex.norm_real, Real.norm_of_nonneg hα.le] at hnorm_eq
  exact hnorm_eq.symm

/-- Key upper bound (`Section 2`, lines 98–99): any `d × n` complex equiangular tight frame
with `n < d ^ 2` satisfies `n ≤ d ^ 2 - d + 1`. -/
theorem le_of_isComplexETF_of_lt_sq {d n : ℕ} (hlt : n < d ^ 2)
    {X : Matrix (Fin d) (Fin n) ℂ} (hX : IsComplexETF X) : n ≤ d ^ 2 - d + 1 := by
  by_cases hd : 1 < d
  · by_cases hlo : d * (d + 1) / 2 < n
    · obtain ⟨X', Y, α, hn, hα, _, _, hX'_ETF, hblock, _, _⟩ := exists_blockForm hd hX
      obtain ⟨α', β', hα', hβ', hgram', htight'⟩ := hX'_ETF
      have hα_eq : α' = α := blockForm_extract_same_alpha hd hn hα hblock hgram'
      subst hα_eq
      have hmain := two_mul_finrank_ker_map_normSq_le_rank_map_re hd hlo hlt hα' hβ' hgram'
        htight' hblock
      have hRK : Matrix.rank ((Yᴴ * Y).map Complex.normSq) ≤ (d - 1) ^ 2 := rank_map_normSq_le Y
      have hRR : Matrix.rank ((Yᴴ * Y).map Complex.re) ≤ 2 * (d - 1) := rank_map_re_le Y
      have hrk_null : Matrix.rank ((Yᴴ * Y).map Complex.normSq) +
          Module.finrank ℝ (LinearMap.ker ((Yᴴ * Y).map Complex.normSq).mulVecLin) = n - 1 := by
        rw [Matrix.rank]
        simpa [Module.finrank_pi_fintype] using
          LinearMap.finrank_range_add_finrank_ker ((Yᴴ * Y).map Complex.normSq).mulVecLin
      have h1 : n - 1 - (d - 1) ^ 2 ≤ d - 1 := by omega
      have h2 : n - 1 ≤ (d - 1) ^ 2 + (d - 1) := by omega
      have hd1_sq : (d - 1) ^ 2 + (d - 1) = d ^ 2 - d := by
        have hle : d ≤ d ^ 2 := Nat.le_self_pow (by decide) d
        zify [hle, show 1 ≤ d by omega]
        ring
      omega
    · have htri : d * (d + 1) / 2 ≤ d ^ 2 - d + 1 := by
        have hle : d ≤ d ^ 2 := Nat.le_self_pow (by decide) d
        have h2 : d * (d + 1) ≤ 2 * (d ^ 2 - d + 1) := by
          zify [hle]
          nlinarith
        omega
      omega
  · have hd_le : d ≤ 1 := Nat.not_lt.mp hd
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd_le with rfl | rfl
    · simp at hlt
    · simp only [one_pow] at hlt
      omega

/-- **Main theorem**: no complex `d × n` equiangular tight
frame `X` can exist with `d ^ 2 - d + 1 < n < d ^ 2`. -/
theorem not_isComplexETF_singerZaunerGap {d n : ℕ} (hlo : d ^ 2 - d + 1 < n) (hhi : n < d ^ 2)
    (X : Matrix (Fin d) (Fin n) ℂ) : ¬ IsComplexETF X :=
  fun hX ↦ Nat.not_le.mpr hlo (le_of_isComplexETF_of_lt_sq hhi hX)

/-- Existential form of the Singer--Zauner gap. -/
theorem not_exists_complexETF_singerZaunerGap {d n : ℕ} (hlo : d ^ 2 - d + 1 < n)
    (hhi : n < d ^ 2) : ¬ ∃ X : Matrix (Fin d) (Fin n) ℂ, IsComplexETF X :=
  fun ⟨X, hX⟩ ↦ not_isComplexETF_singerZaunerGap hlo hhi X hX

/-- Corollary (line 84): there does not exist a `3 × 8` complex equiangular tight frame. -/
theorem not_exists_complexETF_three_eight :
    ¬ ∃ X : Matrix (Fin 3) (Fin 8) ℂ, IsComplexETF X :=
  not_exists_complexETF_singerZaunerGap (d := 3) (n := 8) (by decide) (by decide)

end ProjectionAndGap

section BoundaryWitnesses

/-- Canonical index equivalence `Fin 3 ≃ Finset.paleySevenDiffSet` for the `(7, 3, 1)`-difference
set `{1, 2, 4} ⊆ ZMod 7`. -/
noncomputable def paleySevenRowEquiv : Fin 3 ≃ Finset.paleySevenDiffSet :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, Finset.card_paleySevenDiffSet])).symm

/-- Canonical index equivalence `Fin 7 ≃ ZMod 7`. -/
def zmodSevenColEquiv : Fin 7 ≃ ZMod 7 :=
  (ZMod.finEquiv 7).symm.toEquiv

/-- Explicit `3 × 7` complex Singer harmonic ETF matrix arising from the `(7, 3, 1)`-difference
set `{1, 2, 4} ⊆ ZMod 7`, hitting the lower boundary `n = d ^ 2 - d + 1 = 7` for `d = 3`. -/
noncomputable def singerThreeSevenMatrix : Matrix (Fin 3) (Fin 7) ℂ :=
  ((1 / Real.sqrt 3 : ℝ) : ℂ) •
    (Matrix.fourierSubmatrix
      (Matrix.cyclicFourierMatrix 7 (Complex.exp (2 * Real.pi * Complex.I / 7)))
      Finset.paleySevenDiffSet).submatrix paleySevenRowEquiv zmodSevenColEquiv

/-- `singerThreeSevenMatrix` is a `3 × 7` complex equiangular tight frame, proving non-vacuity and
sharpness of the lower boundary `n = d ^ 2 - d + 1` in `le_of_isComplexETF_of_lt_sq`. -/
theorem isComplexETF_singerThreeSevenMatrix : IsComplexETF singerThreeSevenMatrix := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)
  have hζ : IsPrimitiveRoot ζ 7 := Complex.isPrimitiveRoot_exp 7 (by decide)
  have hETF0 := Matrix.isETF_fourierSubmatrix_paleySevenDiffSet hζ
  let Φ := Matrix.fourierSubmatrix (Matrix.cyclicFourierMatrix 7 ζ) Finset.paleySevenDiffSet
  have hΦ_tight :
      Φ * Φᴴ = (7 : ℂ) • (1 : Matrix Finset.paleySevenDiffSet Finset.paleySevenDiffSet ℂ) :=
    hETF0.isTightFrameMatrix.2
  have hΦ_gram : ∀ a b : ZMod 7, ‖(Φᴴ * Φ) a b‖ = if a = b then 3 else Real.sqrt 2 := fun a b ↦ by
    have hite := (Matrix.isEquiangular_iff_norm_inner_eq_ite.mp hETF0.isEquiangular).2.2 a b
    rwa [Matrix.inner_frameCol_eq_conjTranspose_mul] at hite
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h13 : (1 / Real.sqrt 3 * (1 / Real.sqrt 3) : ℝ) = 1 / 3 := by
    rw [div_mul_div_comm, one_mul, ← sq, hs3_sq]
  have hsub : singerThreeSevenMatrix =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) • Φ.submatrix paleySevenRowEquiv zmodSevenColEquiv := by
    dsimp only [singerThreeSevenMatrix, Φ, ζ]
  refine ⟨Real.sqrt 2 / 3, 7 / 3, div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num),
    by norm_num, fun i j ↦ ?_, ?_⟩
  · have hmul : (singerThreeSevenMatrixᴴ * singerThreeSevenMatrix) i j =
        ((1 / 3 : ℝ) : ℂ) * (Φᴴ * Φ) (zmodSevenColEquiv i) (zmodSevenColEquiv j) := by
      rw [hsub, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, h13]
      have hconj : (Φ.submatrix paleySevenRowEquiv zmodSevenColEquiv)ᴴ =
          Φᴴ.submatrix zmodSevenColEquiv paleySevenRowEquiv := rfl
      have hsm : (Φ.submatrix paleySevenRowEquiv zmodSevenColEquiv)ᴴ *
          Φ.submatrix paleySevenRowEquiv zmodSevenColEquiv =
          (Φᴴ * Φ).submatrix zmodSevenColEquiv zmodSevenColEquiv := by
        rw [hconj, Matrix.submatrix_mul_equiv]
      change ((1 / 3 : ℝ) : ℂ) *
          (((Φ.submatrix paleySevenRowEquiv zmodSevenColEquiv)ᴴ *
            Φ.submatrix paleySevenRowEquiv zmodSevenColEquiv) i j) = _
      rw [hsm, Matrix.submatrix_apply]
    rw [hmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      hΦ_gram (zmodSevenColEquiv i) (zmodSevenColEquiv j)]
    simp only [zmodSevenColEquiv.injective.eq_iff]
    split_ifs <;> ring
  · have hmul : singerThreeSevenMatrix * singerThreeSevenMatrixᴴ =
        ((1 / 3 : ℝ) : ℂ) • ((Φ * Φᴴ).submatrix paleySevenRowEquiv paleySevenRowEquiv) := by
      rw [hsub, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, h13]
      congr 1
    rw [hmul, hΦ_tight]
    ext i j
    simp only [Matrix.smul_apply, Matrix.submatrix_apply, Matrix.one_apply, smul_eq_mul,
      paleySevenRowEquiv.injective.eq_iff]
    split_ifs <;> push_cast <;> norm_num

/-- Non-vacuity and lower-boundary sharpness: there exists a `3 × 7` complex ETF
(`n = d ^ 2 - d + 1` for `d = 3`). -/
theorem exists_complexETF_three_seven :
    ∃ X : Matrix (Fin 3) (Fin 7) ℂ, IsComplexETF X :=
  ⟨singerThreeSevenMatrix, isComplexETF_singerThreeSevenMatrix⟩

/-- Explicit `2 × 4` tetrahedral SIC-POVM complex ETF matrix, hitting the Zauner upper boundary
`n = d ^ 2 = 4` for `d = 2`. -/
noncomputable def sicTwoFourMatrix : Matrix (Fin 2) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 1, 0 => 0
    | 0, 1 => ((1 / Real.sqrt 3 : ℝ) : ℂ)
    | 1, 1 => ((Real.sqrt (2 / 3) : ℝ) : ℂ)
    | 0, 2 => ((1 / Real.sqrt 3 : ℝ) : ℂ)
    | 1, 2 => ((-Real.sqrt (2 / 3) / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I
    | 0, 3 => ((1 / Real.sqrt 3 : ℝ) : ℂ)
    | 1, 3 => ((-Real.sqrt (2 / 3) / 2 : ℝ) : ℂ) + ((-Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I

private lemma star_ofReal_mul_ofReal (a b : ℝ) :
    star (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) := by
  simp [← Complex.ofReal_mul]

private lemma ofReal_mul_star_ofReal (a b : ℝ) :
    (a : ℂ) * star (b : ℂ) = ((a * b : ℝ) : ℂ) := by
  simp [← Complex.ofReal_mul]

private lemma star_ofReal_mul_pair (a₁ a₂ b₂ : ℝ) :
    star (a₁ : ℂ) * ((a₂ : ℂ) + (b₂ : ℂ) * Complex.I) =
      ((a₁ * a₂ : ℝ) : ℂ) + ((a₁ * b₂ : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

private lemma star_pair_mul_ofReal (a₁ b₁ a₂ : ℝ) :
    star ((a₁ : ℂ) + (b₁ : ℂ) * Complex.I) * (a₂ : ℂ) =
      ((a₁ * a₂ : ℝ) : ℂ) + ((-b₁ * a₂ : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

private lemma star_pair_mul_pair (a₁ b₁ a₂ b₂ : ℝ) :
    star ((a₁ : ℂ) + (b₁ : ℂ) * Complex.I) * ((a₂ : ℂ) + (b₂ : ℂ) * Complex.I) =
      ((a₁ * a₂ + b₁ * b₂ : ℝ) : ℂ) + ((a₁ * b₂ - b₁ * a₂ : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp
  · simp; ring

private lemma ofReal_mul_star_pair (a₁ a₂ b₂ : ℝ) :
    (a₁ : ℂ) * star ((a₂ : ℂ) + (b₂ : ℂ) * Complex.I) =
      ((a₁ * a₂ : ℝ) : ℂ) + ((-a₁ * b₂ : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

private lemma pair_mul_star_ofReal (a₁ b₁ a₂ : ℝ) :
    ((a₁ : ℂ) + (b₁ : ℂ) * Complex.I) * star (a₂ : ℂ) =
      ((a₁ * a₂ : ℝ) : ℂ) + ((b₁ * a₂ : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

private lemma pair_mul_star_pair (a₁ b₁ a₂ b₂ : ℝ) :
    ((a₁ : ℂ) + (b₁ : ℂ) * Complex.I) * star ((a₂ : ℂ) + (b₂ : ℂ) * Complex.I) =
      ((a₁ * a₂ + b₁ * b₂ : ℝ) : ℂ) + ((b₁ * a₂ - a₁ * b₂ : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp
  · simp; ring

private lemma sicTwoFourMatrix_gram_diag (i : Fin 4) :
    (sicTwoFourMatrixᴴ * sicTwoFourMatrix) i i = 1 := by
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  fin_cases i <;> dsimp
  · simp [sicTwoFourMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [sicTwoFourMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.of_apply]
    rw [star_ofReal_mul_ofReal, star_ofReal_mul_ofReal]
    apply Complex.ext
    · simp; field_simp [hs3_ne]; nlinarith [hs3_sq, hs2_sq]
    · simp
  · simp only [sicTwoFourMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.of_apply]
    rw [star_ofReal_mul_ofReal, star_pair_mul_pair]
    apply Complex.ext
    · simp; field_simp [hs3_ne]; nlinarith [hs3_sq, hs2_sq]
    · simp; ring
  · simp only [sicTwoFourMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.of_apply]
    rw [star_ofReal_mul_ofReal, star_pair_mul_pair]
    apply Complex.ext
    · simp; field_simp [hs3_ne]; nlinarith [hs3_sq, hs2_sq]
    · simp; ring

private lemma sicTwoFourMatrix_gram_offdiag_norm {i j : Fin 4} (hij : i ≠ j) :
    ‖(sicTwoFourMatrixᴴ * sicTwoFourMatrix) i j‖ = 1 / Real.sqrt 3 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
  have hnorm_re : ‖((1 / Real.sqrt 3 : ℝ) : ℂ)‖ = 1 / Real.sqrt 3 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg zero_le_one hs3_pos.le)]
  have hnorm_im : ‖((1 / Real.sqrt 3 : ℝ) : ℂ) * Complex.I‖ = 1 / Real.sqrt 3 := by
    rw [norm_mul, hnorm_re, Complex.norm_I, mul_one]
  have hnorm_neg_im : ‖((-1 / Real.sqrt 3 : ℝ) : ℂ) * Complex.I‖ = 1 / Real.sqrt 3 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_div, abs_neg,
      abs_one, abs_of_pos hs3_pos]
  fin_cases i <;> fin_cases j <;> dsimp <;> try exact (hij rfl).elim
  · rw [show (sicTwoFourMatrixᴴ * sicTwoFourMatrix) 0 1 = ((1 / Real.sqrt 3 : ℝ) : ℂ) by
      simp [sicTwoFourMatrix, Matrix.mul_apply, Fin.sum_univ_two]]
    exact hnorm_re
  · rw [show (sicTwoFourMatrixᴴ * sicTwoFourMatrix) 0 2 = ((1 / Real.sqrt 3 : ℝ) : ℂ) by
      simp [sicTwoFourMatrix, Matrix.mul_apply, Fin.sum_univ_two]]
    exact hnorm_re
  · rw [show (sicTwoFourMatrixᴴ * sicTwoFourMatrix) 0 3 = ((1 / Real.sqrt 3 : ℝ) : ℂ) by
      simp [sicTwoFourMatrix, Matrix.mul_apply, Fin.sum_univ_two]]
    exact hnorm_re
  · rw [show (sicTwoFourMatrixᴴ * sicTwoFourMatrix) 1 0 = ((1 / Real.sqrt 3 : ℝ) : ℂ) by
      simp [sicTwoFourMatrix, Matrix.mul_apply, Fin.sum_univ_two]]
    exact hnorm_re
  · rw [show (sicTwoFourMatrixᴴ * sicTwoFourMatrix) 1 2 =
        ((1 / Real.sqrt 3 : ℝ) : ℂ) * Complex.I by
      simp only [sicTwoFourMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply]
      rw [star_ofReal_mul_ofReal, star_ofReal_mul_pair]
      apply Complex.ext <;> (simp; field_simp [hs3_ne]; nlinarith [hs3_sq, hs2_sq])]
    exact hnorm_im
  · rw [show (sicTwoFourMatrixᴴ * sicTwoFourMatrix) 1 3 =
        ((-1 / Real.sqrt 3 : ℝ) : ℂ) * Complex.I by
      simp only [sicTwoFourMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply]
      rw [star_ofReal_mul_ofReal, star_ofReal_mul_pair]
      apply Complex.ext <;> (simp; field_simp [hs3_ne]; nlinarith [hs3_sq, hs2_sq])]
    exact hnorm_neg_im
  · rw [show (sicTwoFourMatrixᴴ * sicTwoFourMatrix) 2 0 = ((1 / Real.sqrt 3 : ℝ) : ℂ) by
      simp [sicTwoFourMatrix, Matrix.mul_apply, Fin.sum_univ_two]]
    exact hnorm_re
  · rw [show (sicTwoFourMatrixᴴ * sicTwoFourMatrix) 2 1 =
        ((-1 / Real.sqrt 3 : ℝ) : ℂ) * Complex.I by
      simp only [sicTwoFourMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply]
      rw [star_ofReal_mul_ofReal, star_pair_mul_ofReal]
      apply Complex.ext <;> (simp; field_simp [hs3_ne]; nlinarith [hs3_sq, hs2_sq])]
    exact hnorm_neg_im
  · rw [show (sicTwoFourMatrixᴴ * sicTwoFourMatrix) 2 3 =
        ((1 / Real.sqrt 3 : ℝ) : ℂ) * Complex.I by
      simp only [sicTwoFourMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply]
      rw [star_ofReal_mul_ofReal, star_pair_mul_pair]
      apply Complex.ext <;> (simp; field_simp [hs3_ne]; nlinarith [hs3_sq, hs2_sq])]
    exact hnorm_im
  · rw [show (sicTwoFourMatrixᴴ * sicTwoFourMatrix) 3 0 = ((1 / Real.sqrt 3 : ℝ) : ℂ) by
      simp [sicTwoFourMatrix, Matrix.mul_apply, Fin.sum_univ_two]]
    exact hnorm_re
  · rw [show (sicTwoFourMatrixᴴ * sicTwoFourMatrix) 3 1 =
        ((1 / Real.sqrt 3 : ℝ) : ℂ) * Complex.I by
      simp only [sicTwoFourMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply]
      rw [star_ofReal_mul_ofReal, star_pair_mul_ofReal]
      apply Complex.ext <;> (simp; field_simp [hs3_ne]; nlinarith [hs3_sq, hs2_sq])]
    exact hnorm_im
  · rw [show (sicTwoFourMatrixᴴ * sicTwoFourMatrix) 3 2 =
        ((-1 / Real.sqrt 3 : ℝ) : ℂ) * Complex.I by
      simp only [sicTwoFourMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply]
      rw [star_ofReal_mul_ofReal, star_pair_mul_pair]
      apply Complex.ext <;> (simp; field_simp [hs3_ne]; nlinarith [hs3_sq, hs2_sq])]
    exact hnorm_neg_im

private lemma sicTwoFourMatrix_mul_conjTranspose :
    sicTwoFourMatrix * sicTwoFourMatrixᴴ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp
  · simp only [sicTwoFourMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply_eq, mul_one]
    rw [ofReal_mul_star_ofReal]
    apply Complex.ext
    · simp; field_simp [hs3_ne]; nlinarith [hs3_sq]
    · simp
  · simp only [sicTwoFourMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply,
      Matrix.of_apply]
    rw [ofReal_mul_star_pair, ofReal_mul_star_pair]
    apply Complex.ext <;> (simp; field_simp [hs3_ne]; ring)
  · simp only [sicTwoFourMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply,
      Matrix.of_apply]
    rw [pair_mul_star_ofReal, pair_mul_star_ofReal]
    apply Complex.ext <;> (simp; field_simp [hs3_ne]; ring)
  · simp only [sicTwoFourMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply_eq, mul_one]
    rw [pair_mul_star_pair, pair_mul_star_pair]
    apply Complex.ext
    · simp; field_simp [hs3_ne]; nlinarith [hs3_sq, hs2_sq]
    · simp; ring

/-- `sicTwoFourMatrix` is a `2 × 4` complex equiangular tight frame, witnessing non-vacuity at
the Zauner boundary `n = d ^ 2`. -/
theorem isComplexETF_sicTwoFourMatrix : IsComplexETF sicTwoFourMatrix := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨1 / Real.sqrt 3, 2, div_pos one_pos hs3_pos, by norm_num, fun i j ↦ ?_,
    sicTwoFourMatrix_mul_conjTranspose⟩
  by_cases hij : i = j
  · subst hij
    simp [sicTwoFourMatrix_gram_diag]
  · simp [hij, sicTwoFourMatrix_gram_offdiag_norm hij]

/-- Non-vacuity at the Zauner upper boundary `n = d ^ 2`: there exists a `2 × 4` complex ETF. -/
theorem exists_complexETF_two_four :
    ∃ X : Matrix (Fin 2) (Fin 4) ℂ, IsComplexETF X :=
  ⟨sicTwoFourMatrix, isComplexETF_sicTwoFourMatrix⟩

end BoundaryWitnesses

end Papers.arxiv_2605_28738
