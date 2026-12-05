module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingkai Zhang, Xing-Long Lyu, Tiexiang Li,
   Wen-Wei Lin, "An Efficient Parity-Blocked Method for Band-Structure Computation of 3D
   Anisotropic Phononic Crystals", arXiv:2606.03599v1, https://arxiv.org/abs/2606.03599. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2606_03599.GammaZeroModes
public import Papers.arxiv_2606_03599.ParityBlocking

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gamma-Point Nullspace Dimension and Parity Sector Intersections

Proofs that `ker B_h(0)ᴴ = ker A_h(0) = 𝒩_Γ` has dimension `12` on positive even 3D grids,
linear independence of the twelve basis modes `gammaBasisVec`, and proof that each parity sector
intersection `𝒩_Γ ∩ 𝒱_σ` has dimension `3`.

## Main declarations

- `Papers.arxiv_2606_03599.gammaSectorBasisVec`,
  `Papers.arxiv_2606_03599.gammaSectorBasisVec_def`.
- `Papers.arxiv_2606_03599.ker_discreteDivMat_conjTranspose_eq_gammaNullspace`,
  `Papers.arxiv_2606_03599.ker_discreteStiffMat_eq_gammaNullspace`,
  `Papers.arxiv_2606_03599.linearIndependent_gammaBasis`,
  `Papers.arxiv_2606_03599.finrank_gammaNullspace_eq_twelve`,
  `Papers.arxiv_2606_03599.finrank_ker_discreteDivMat_conjTranspose_eq_twelve`,
  `Papers.arxiv_2606_03599.finrank_gammaNullspace_inf_paritySubspace_eq_three`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Section 6.2 and Appendix C.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex
open scoped Kronecker ComplexOrder

private lemma voigtDivMatrix_conjTranspose_mulVec_eq_zero {ξ z : Fin 3 → ℂ}
    (hξ : ∃ j : Fin 3, ξ j ≠ 0) (hz : (voigtDivMatrix ξ)ᴴ *ᵥ z = 0) : z = 0 := by
  have hw (w : Fin 6) : ((voigtDivMatrix ξ)ᴴ *ᵥ z) w = 0 := congr_fun hz w
  have h0 := hw 0; have h1 := hw 1; have h2 := hw 2
  have h3 := hw 3; have h4 := hw 4; have h5 := hw 5
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, voigtDivMatrix_apply,
    Fin.sum_univ_three, voigtDivEntry_def, Fin.isValue, Fin.reduceEq, ↓reduceIte, star_zero,
    zero_mul, add_zero, zero_add] at h0 h1 h2 h3 h4 h5
  rcases hξ with ⟨j, hj⟩; have hs := star_ne_zero.mpr hj
  fin_cases j
  · have hz0 := (mul_eq_zero.mp h0).resolve_left hs; rw [hz0, mul_zero, zero_add] at h4 h5
    have hz1 := (mul_eq_zero.mp h5).resolve_left hs
    have hz2 := (mul_eq_zero.mp h4).resolve_left hs; ext u; fin_cases u <;> assumption
  · have hz1 := (mul_eq_zero.mp h1).resolve_left hs
    rw [hz1, mul_zero, zero_add] at h3; rw [hz1, mul_zero, add_zero] at h5
    have hz0 := (mul_eq_zero.mp h5).resolve_left hs
    have hz2 := (mul_eq_zero.mp h3).resolve_left hs; ext u; fin_cases u <;> assumption
  · have hz2 := (mul_eq_zero.mp h2).resolve_left hs; rw [hz2, mul_zero, add_zero] at h3 h4
    have hz1 := (mul_eq_zero.mp h3).resolve_left hs
    have hz0 := (mul_eq_zero.mp h4).resolve_left hs; ext u; fin_cases u <;> assumption

private lemma reconDerivSymbol_eq_zero_of_cartDerivSymbol_eq_zero {n₁ n₂ n₃ : ℕ}
    {A_lat : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A_lat) (h : Fin 3 → ℝ)
    (m : Grid3D n₁ n₂ n₃) (hη : ∀ j : Fin 3, cartDerivSymbol n₁ n₂ n₃ A_lat h 0 j m = 0) :
    ∀ s : Fin 3, reconDerivSymbol n₁ n₂ n₃ h 0 s m = 0 := by
  have hsum (j : Fin 3) :
      ∑ s : Fin 3, ((A_lat⁻¹ s j : ℝ) : ℂ) * reconDerivSymbol n₁ n₂ n₃ h 0 s m = 0 := by
    have hj := hη j; rw [cartDerivSymbol_def] at hj
    exact (mul_eq_zero.mp (show (-Complex.I) * ∑ s : Fin 3, ((A_lat⁻¹ s j : ℝ) : ℂ) *
      reconDerivSymbol n₁ n₂ n₃ h 0 s m = 0 by
      rw [Finset.mul_sum]; simpa [mul_left_comm] using hj)).resolve_left
      (neg_ne_zero.mpr Complex.I_ne_zero)
  have hinv_mul := Matrix.nonsing_inv_mul A_lat ((Matrix.isUnit_iff_isUnit_det A_lat).mp hA)
  intro s'
  calc reconDerivSymbol n₁ n₂ n₃ h 0 s' m
      = ∑ s : Fin 3, (((1 : Matrix (Fin 3) (Fin 3) ℝ) s s' : ℝ) : ℂ) *
          reconDerivSymbol n₁ n₂ n₃ h 0 s m := by
        rw [Finset.sum_eq_single s' (fun s _ hs ↦ by simp [hs]) (by simp)]; simp
    _ = ∑ j : Fin 3, (∑ s : Fin 3, ((A_lat⁻¹ s j : ℝ) : ℂ) *
          reconDerivSymbol n₁ n₂ n₃ h 0 s m) * ((A_lat j s' : ℝ) : ℂ) := by
        rw [← hinv_mul]; simp_rw [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
          Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hsum j, zero_mul]

private lemma exp_I_mul_of_re_eq_one (θ : ℝ) (hre : (Complex.exp (Complex.I * (θ : ℂ))).re = 1) :
    Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
  have hcos : Real.cos θ = 1 := by
    simpa [mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re] using hre
  have hsin : Real.sin θ = 0 := sq_eq_zero_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq θ])
  rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    hcos, hsin]; simp

private lemma bodyDiagShiftSymbol_eq_one_of_reconDerivSymbol_zero {n₁ n₂ n₃ : ℕ} {h : Fin 3 → ℝ}
    (hh : ∀ s, 0 < h s) (m : Grid3D n₁ n₂ n₃) (hδ0 : reconDerivSymbol n₁ n₂ n₃ h 0 0 m = 0) :
    ∀ ℓ : Fin 4, bodyDiagShiftSymbol n₁ n₂ n₃ 0 ℓ m = 1 := by
  let f : Fin 4 → ℂ := fun ℓ ↦ bodyDiagShiftSymbol n₁ n₂ n₃ 0 ℓ m
  have hhd : 0 < bodyDiagLength h := by
    rw [bodyDiagLength_def]; exact Real.sqrt_pos.mpr (by nlinarith [hh 0, hh 1, hh 2])
  have hc0 : (reconCoeff h 0 : ℂ) ≠ 0 := by
    rw [reconCoeff_def]; exact Complex.ofReal_ne_zero.mpr (div_pos hhd (by linarith [hh 0])).ne'
  rw [reconDerivSymbol_def] at hδ0; dsimp only at hδ0
  have hd_sum := (mul_eq_zero.mp hδ0).resolve_left hc0
  simp only [bodyDiagDiffSymbol_def] at hd_sum
  have hs_sum : (f 0 - 1) + (f 1 - 1) + (f 2 - 1) + (f 3 - 1) = 0 :=
    (mul_eq_zero.mp (show ((1 / bodyDiagLength h : ℝ) : ℂ) *
      ((f 0 - 1) + (f 1 - 1) + (f 2 - 1) + (f 3 - 1)) = 0 by
      linear_combination hd_sum)).resolve_left
      (Complex.ofReal_ne_zero.mpr (one_div_pos.mpr hhd).ne')
  have hre_sum : (f 0).re + (f 1).re + (f 2).re + (f 3).re = 4 := by
    simpa using congr_arg Complex.re
      (show f 0 + f 1 + f 2 + f 3 = 4 by linear_combination hs_sum)
  have hre_le (ℓ : Fin 4) : (f ℓ).re ≤ 1 := by
    dsimp [f]; rw [bodyDiagShiftSymbol_def]; fin_cases ℓ <;> dsimp only <;>
      · rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re]; exact Real.cos_le_one _
  have hre_one (ℓ : Fin 4) : (f ℓ).re = 1 := by
    fin_cases ℓ <;> dsimp <;> linarith [hre_le 0, hre_le 1, hre_le 2, hre_le 3]
  intro ℓ; have hℓ := hre_one ℓ; dsimp [f] at hℓ; rw [bodyDiagShiftSymbol_def] at hℓ ⊢
  fin_cases ℓ <;> exact exp_I_mul_of_re_eq_one _ (by simpa using hℓ)

private lemma dft_col_eq_smul_gammaMode {n₁ n₂ n₃ : ℕ} (m : Grid3D n₁ n₂ n₃)
    (hs : ∀ ℓ : Fin 4, bodyDiagShiftSymbol n₁ n₂ n₃ 0 ℓ m = 1) :
    ∃ μ : Fin 4, ∃ c : ℂ, ∀ x : Grid3D n₁ n₂ n₃,
      blochDFT3D n₁ n₂ n₃ 0 x m = c * gammaScalarMode n₁ n₂ n₃ μ x := by
  let z₁ := blochEigVal1D n₁ 0 m.2.2; let z₂ := blochEigVal1D n₂ 0 m.2.1
  let z₃ := blochEigVal1D n₃ 0 m.1
  have h0 := hs 0; have h1 := hs 1; have h2 := hs 2; have h3 := hs 3
  simp only [bodyDiagShiftSymbol_def, Pi.zero_apply] at h0 h1 h2 h3
  have hexp0 : z₁ * z₂ * z₃ = 1 := by simpa only [z₁, z₂, z₃, blochEigVal1D_def,
    Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc] using h0
  have hexp1 : z₁ * z₂ * z₃⁻¹ = 1 := by simpa only [z₁, z₂, z₃, blochEigVal1D_def,
    Complex.ofReal_add, Complex.ofReal_sub, mul_add, mul_sub, Complex.exp_add, Complex.exp_sub,
    div_eq_mul_inv, mul_assoc] using h1
  have hexp2 : z₁ * z₂⁻¹ * z₃ = 1 := by simpa only [z₁, z₂, z₃, blochEigVal1D_def,
    Complex.ofReal_add, Complex.ofReal_sub, mul_add, mul_sub, Complex.exp_add, Complex.exp_sub,
    div_eq_mul_inv, mul_assoc] using h2
  have hexp3 : z₁ * z₂⁻¹ * z₃⁻¹ = 1 := by simpa only [z₁, z₂, z₃, blochEigVal1D_def,
    Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv, mul_assoc] using h3
  have hz₁ : z₁ ≠ 0 := by dsimp [z₁]; rw [blochEigVal1D_def]; exact Complex.exp_ne_zero _
  have hz₂ : z₂ ≠ 0 := by dsimp [z₂]; rw [blochEigVal1D_def]; exact Complex.exp_ne_zero _
  have hz₃ : z₃ ≠ 0 := by dsimp [z₃]; rw [blochEigVal1D_def]; exact Complex.exp_ne_zero _
  have hz₁_sq : z₁ ^ 2 = 1 := by
    calc z₁ ^ 2 = (z₁ * z₂ * z₃) * (z₁ * z₂⁻¹ * z₃⁻¹) := by field_simp [hz₁, hz₂, hz₃]
      _ = 1 := by rw [hexp0, hexp3, mul_one]
  have hz₂_sq : z₂ ^ 2 = 1 := by
    calc z₂ ^ 2 = (z₁ * z₂ * z₃) / (z₁ * z₂⁻¹ * z₃) := by field_simp [hz₁, hz₂, hz₃]
      _ = 1 := by rw [hexp0, hexp2, div_one]
  have hz₃_sq : z₃ ^ 2 = 1 := by
    calc z₃ ^ 2 = (z₁ * z₂ * z₃) / (z₁ * z₂ * z₃⁻¹) := by field_simp [hz₁, hz₂, hz₃]
      _ = 1 := by rw [hexp0, hexp1, div_one]
  let c : ℂ := ((1 / Real.sqrt (n₃ : ℝ) : ℝ) : ℂ) *
    (((1 / Real.sqrt (n₂ : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (n₁ : ℝ) : ℝ) : ℂ))
  have hdft (x : Grid3D n₁ n₂ n₃) : blochDFT3D n₁ n₂ n₃ 0 x m =
      c * (z₁ ^ (x.2.2 : ℕ) * z₂ ^ (x.2.1 : ℕ) * z₃ ^ (x.1 : ℕ)) := by
    rw [blochDFT3D_apply, blochDFT1D_apply, blochDFT1D_apply, blochDFT1D_apply]
    change (((1 / Real.sqrt (n₃ : ℝ) : ℝ) : ℂ) * z₃ ^ (x.1 : ℕ)) *
      (((1 / Real.sqrt (n₂ : ℝ) : ℝ) : ℂ) * z₂ ^ (x.2.1 : ℕ) *
        (((1 / Real.sqrt (n₁ : ℝ) : ℝ) : ℂ) * z₁ ^ (x.2.2 : ℕ))) = _; dsimp only [c]; ring
  rcases sq_eq_one_iff.mp hz₁_sq with h1v | h1v <;>
    rcases sq_eq_one_iff.mp hz₂_sq with h2v | h2v <;>
    rcases sq_eq_one_iff.mp hz₃_sq with h3v | h3v <;>
    try (exfalso; rw [h1v, h2v, h3v] at hexp0; norm_num at hexp0; done)
  · exact ⟨0, c, fun x ↦ by rw [hdft x, h1v, h2v, h3v]; simp⟩
  · exact ⟨3, c, fun x ↦ by rw [hdft x, h1v, h2v, h3v, gammaScalarMode_three,
      gammaMode23_eq_neg_one_pow, pow_add]; simp⟩
  · exact ⟨2, c, fun x ↦ by rw [hdft x, h1v, h2v, h3v, gammaScalarMode_two, gammaMode13_apply,
      paritySign13_def, pow_add]; simp⟩
  · exact ⟨1, c, fun x ↦ by rw [hdft x, h1v, h2v, h3v, gammaScalarMode_one, gammaMode12_apply,
      paritySign12_def, pow_add]; simp⟩

private lemma ker_discreteDivMat_conjTranspose_le (n₁ n₂ n₃ : ℕ) (hn₁_pos : 0 < n₁)
    (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃) (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A_lat)
    (h : Fin 3 → ℝ) (hh : ∀ s, 0 < h s) :
    LinearMap.ker (discreteDivMat n₁ n₂ n₃ A_lat h 0)ᴴ.mulVecLin ≤ gammaNullspace n₁ n₂ n₃ := by
  have : NeZero n₁ := ⟨hn₁_pos.ne'⟩; have : NeZero n₂ := ⟨hn₂_pos.ne'⟩
  have : NeZero n₃ := ⟨hn₃_pos.ne'⟩
  intro v hv; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  let T := blochDFT3D n₁ n₂ n₃ 0
  let vHat (u : Fin 3) : Grid3D n₁ n₂ n₃ → ℂ := Tᴴ *ᵥ (fun x ↦ v (u, x))
  have hT_diag (u : Fin 3) (w : Fin 6) :
      Tᴴ * (voigtDivEntry (cartDerivOp n₁ n₂ n₃ A_lat h 0) u w)ᴴ * T = Matrix.diagonal (fun m ↦
        star (voigtDivEntry (fun j ↦ cartDerivSymbol n₁ n₂ n₃ A_lat h 0 j m) u w)) := by
    have hdiag_j (j : Fin 3) : Tᴴ * (cartDerivOp n₁ n₂ n₃ A_lat h 0 j)ᴴ * T =
        Matrix.diagonal (fun m ↦ star (cartDerivSymbol n₁ n₂ n₃ A_lat h 0 j m)) := by
      simpa only [T, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc, Pi.star_def] using
        congr_arg Matrix.conjTranspose (cartDerivOp_eq_dft_diag n₁ n₂ n₃ A_lat h 0 j)
    fin_cases u <;> fin_cases w <;> simp [voigtDivEntry_def, hdiag_j, Matrix.conjTranspose_zero]
  have hv_rec (u : Fin 3) : (fun x ↦ v (u, x)) = T *ᵥ vHat u := by
    dsimp [vHat]; rw [Matrix.mulVec_mulVec, blochDFT3D_mul_conjTranspose_self, Matrix.one_mulVec]
  have hmode (m : Grid3D n₁ n₂ n₃) : (voigtDivMatrix
      (fun j ↦ cartDerivSymbol n₁ n₂ n₃ A_lat h 0 j m))ᴴ *ᵥ (fun u ↦ vHat u m) = 0 := by
    ext w
    have hw_zero : (Tᴴ *ᵥ fun y ↦ ((discreteDivMat n₁ n₂ n₃ A_lat h 0)ᴴ *ᵥ v) (w, y)) m = 0 := by
      rw [hv]; simp [Matrix.mulVec, dotProduct]
    have hB : (fun y ↦ ((discreteDivMat n₁ n₂ n₃ A_lat h 0)ᴴ *ᵥ v) (w, y)) = ∑ u : Fin 3,
        (voigtDivEntry (cartDerivOp n₁ n₂ n₃ A_lat h 0) u w)ᴴ *ᵥ (fun x ↦ v (u, x)) := by
      ext y; simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        discreteDivMat_apply, Fintype.sum_prod_type]
    have hterm (u : Fin 3) : (Tᴴ *ᵥ ((voigtDivEntry (cartDerivOp n₁ n₂ n₃ A_lat h 0) u w)ᴴ *ᵥ
        (fun x ↦ v (u, x)))) m = star (voigtDivEntry
        (fun j ↦ cartDerivSymbol n₁ n₂ n₃ A_lat h 0 j m) u w) * vHat u m := by
      conv_lhs => rw [hv_rec u]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hT_diag u w, Matrix.mulVec_diagonal]
    rw [hB, Matrix.mulVec_sum] at hw_zero; simp only [Finset.sum_apply, hterm] at hw_zero
    simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, voigtDivMatrix_apply] using
      hw_zero
  have hv_decomp : v = ∑ u : Fin 3, ∑ m : Grid3D n₁ n₂ n₃,
      vHat u m • (fun q : VelIdx n₁ n₂ n₃ ↦ if q.1 = u then T q.2 m else 0) := by
    ext ⟨u', x⟩; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single u' (fun u _ hu ↦ Finset.sum_eq_zero fun m _ ↦ by simp [hu.symm])
      (by simp)]
    simpa only [↓reduceIte, Matrix.mulVec, dotProduct, mul_comm] using congr_fun (hv_rec u') x
  rw [hv_decomp]; refine Submodule.sum_mem _ fun u _ ↦ Submodule.sum_mem _ fun m _ ↦ ?_
  by_cases hη : ∃ j : Fin 3, cartDerivSymbol n₁ n₂ n₃ A_lat h 0 j m ≠ 0
  · have hv0 := congr_fun (voigtDivMatrix_conjTranspose_mulVec_eq_zero hη (hmode m)) u
    simp only [Pi.zero_apply] at hv0; rw [hv0, zero_smul]; exact Submodule.zero_mem _
  · push Not at hη
    rcases dft_col_eq_smul_gammaMode m (bodyDiagShiftSymbol_eq_one_of_reconDerivSymbol_zero hh m
      (reconDerivSymbol_eq_zero_of_cartDerivSymbol_eq_zero hA h m hη 0)) with ⟨μ, c, hc⟩
    have hvec : (fun q : VelIdx n₁ n₂ n₃ ↦ if q.1 = u then T q.2 m else 0) =
        c • gammaBasisVec n₁ n₂ n₃ (μ, u) := by
      ext ⟨u', x⟩; simp only [Pi.smul_apply, smul_eq_mul, gammaBasisVec_apply]
      split_ifs with hu'
      · exact hc x
      · rw [mul_zero]
    rw [hvec, gammaNullspace_def]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

/-- Characterization of the Gamma-point nullspace: `ker B_h(0)ᴴ = gammaNullspace n₁ n₂ n₃`. -/
theorem ker_discreteDivMat_conjTranspose_eq_gammaNullspace (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁)
    (hn₂ : Even n₂) (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A_lat) (h : Fin 3 → ℝ) (hh : ∀ s, 0 < h s) :
    LinearMap.ker (discreteDivMat n₁ n₂ n₃ A_lat h 0)ᴴ.mulVecLin = gammaNullspace n₁ n₂ n₃ := by
  refine le_antisymm
    (ker_discreteDivMat_conjTranspose_le n₁ n₂ n₃ hn₁_pos hn₂_pos hn₃_pos A_lat hA h hh) ?_
  rw [gammaNullspace_def, Submodule.span_le]; rintro _ ⟨p, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact discreteDivMat_conjTranspose_gammaBasisVec_eq_zero n₁ n₂ n₃ hn₁ hn₂ hn₃
    hn₁_pos hn₂_pos hn₃_pos A_lat h p

/-- When `C_h` is positive definite on a positive even grid, `ker A_h(0) = gammaNullspace`. -/
theorem ker_discreteStiffMat_eq_gammaNullspace (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A_lat) (h : Fin 3 → ℝ) (hh : ∀ s, 0 < h s)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : C_h.PosDef) :
    LinearMap.ker (discreteStiffMat n₁ n₂ n₃ A_lat h 0 C_h).mulVecLin =
      gammaNullspace n₁ n₂ n₃ := by
  rw [← ker_discreteDivMat_conjTranspose_eq_gammaNullspace n₁ n₂ n₃ hn₁ hn₂ hn₃
    hn₁_pos hn₂_pos hn₃_pos A_lat hA h hh]
  ext v; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, discreteStiffMat_def]; constructor
  · intro hv; let B := discreteDivMat n₁ n₂ n₃ A_lat h 0
    have hl : star v ⬝ᵥ ((B * C_h * Bᴴ) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    have hquad : star v ⬝ᵥ ((B * C_h * Bᴴ) *ᵥ v) = star (Bᴴ *ᵥ v) ⬝ᵥ (C_h *ᵥ (Bᴴ *ᵥ v)) := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    by_contra hne; exact (hC.dotProduct_mulVec_pos hne).ne' (hquad.symm.trans hl)
  · intro hv; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_zero, Matrix.mulVec_zero]

private lemma linearIndependent_gammaScalarMode (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃) :
    LinearIndependent ℂ (gammaScalarMode n₁ n₂ n₃) := by
  have h2_1 : 2 ≤ n₁ := by rcases hn₁ with ⟨k, rfl⟩; omega
  have h2_2 : 2 ≤ n₂ := by rcases hn₂ with ⟨k, rfl⟩; omega
  have h2_3 : 2 ≤ n₃ := by rcases hn₃ with ⟨k, rfl⟩; omega
  rw [Fintype.linearIndependent_iff]; intro c hc
  have heval (x : Grid3D n₁ n₂ n₃) : c 0 * gammaScalarMode n₁ n₂ n₃ 0 x +
      c 1 * gammaScalarMode n₁ n₂ n₃ 1 x + c 2 * gammaScalarMode n₁ n₂ n₃ 2 x +
      c 3 * gammaScalarMode n₁ n₂ n₃ 3 x = 0 := by
    simpa only [Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, add_assoc] using congr_fun hc x
  have h000 := heval (⟨0, by omega⟩, (⟨0, by omega⟩, ⟨0, by omega⟩))
  have h100 := heval (⟨0, by omega⟩, (⟨0, by omega⟩, ⟨1, by omega⟩))
  have h010 := heval (⟨0, by omega⟩, (⟨1, by omega⟩, ⟨0, by omega⟩))
  have h001 := heval (⟨1, by omega⟩, (⟨0, by omega⟩, ⟨0, by omega⟩))
  simp only [gammaScalarMode_zero, gammaScalarMode_one, gammaScalarMode_two,
    gammaScalarMode_three, gammaMode0_apply, gammaMode12_apply, gammaMode13_apply,
    gammaMode23_eq_neg_one_pow, paritySign12_def, paritySign13_def] at h000 h100 h010 h001
  norm_num at h000 h100 h010 h001
  intro μ; fin_cases μ
  · change c 0 = 0; linear_combination (h000 + h100 + h010 + h001) / 4
  · change c 1 = 0; linear_combination (h000 - h100 - h010 + h001) / 4
  · change c 2 = 0; linear_combination (h000 - h100 + h010 - h001) / 4
  · change c 3 = 0; linear_combination (h000 + h100 - h010 - h001) / 4

/-- Linear independence of `gammaBasisVec n₁ n₂ n₃` on any positive even 3D grid. -/
theorem linearIndependent_gammaBasis (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃) :
    LinearIndependent ℂ (gammaBasisVec n₁ n₂ n₃) := by
  have hscal := linearIndependent_gammaScalarMode n₁ n₂ n₃ hn₁ hn₂ hn₃ hn₁_pos hn₂_pos hn₃_pos
  rw [Fintype.linearIndependent_iff] at hscal ⊢; intro c hc ⟨μ, α⟩
  have hα : (∑ ν : Fin 4, c (ν, α) • gammaScalarMode n₁ n₂ n₃ ν) = 0 := by
    ext x; have hx := congr_fun hc (α, x)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      gammaBasisVec_apply, Fintype.sum_prod_type] at hx ⊢
    exact (Finset.sum_congr rfl fun ν _ ↦ by
      rw [Finset.sum_eq_single α (fun β _ hβ ↦ by simp [hβ.symm]) (by simp)]; simp).symm.trans hx
  exact hscal (fun ν ↦ c (ν, α)) hα μ

/-- Dimension of the Gamma-point nullspace `gammaNullspace n₁ n₂ n₃` is `12`. -/
theorem finrank_gammaNullspace_eq_twelve (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃) :
    Module.finrank ℂ (gammaNullspace n₁ n₂ n₃) = 12 := by
  rw [gammaNullspace_def, finrank_span_eq_card (linearIndependent_gammaBasis n₁ n₂ n₃ hn₁ hn₂ hn₃
    hn₁_pos hn₂_pos hn₃_pos)]; simp

/-- On positive even grids with positive steps and invertible `A_lat`, `dim ker B_h(0)ᴴ = 12`. -/
theorem finrank_ker_discreteDivMat_conjTranspose_eq_twelve (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁)
    (hn₂ : Even n₂) (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A_lat) (h : Fin 3 → ℝ) (hh : ∀ s, 0 < h s) :
    Module.finrank ℂ (LinearMap.ker (discreteDivMat n₁ n₂ n₃ A_lat h 0)ᴴ.mulVecLin) = 12 := by
  rw [ker_discreteDivMat_conjTranspose_eq_gammaNullspace n₁ n₂ n₃ hn₁ hn₂ hn₃
    hn₁_pos hn₂_pos hn₃_pos A_lat hA h hh]
  exact finrank_gammaNullspace_eq_twelve n₁ n₂ n₃ hn₁ hn₂ hn₃ hn₁_pos hn₂_pos hn₃_pos

/-- Projected rigid-translation basis vector `P_σ *ᵥ (χ₀ e_α)` in the parity sector `σ`. -/
noncomputable def gammaSectorBasisVec (n₁ n₂ n₃ : ℕ) (σ : ParityPair) (α : Fin 3) :
    VelIdx n₁ n₂ n₃ → ℂ := parityProjector n₁ n₂ n₃ σ *ᵥ gammaBasisVec n₁ n₂ n₃ (0, α)
/-- Definitional unfolding of `gammaSectorBasisVec`. -/
lemma gammaSectorBasisVec_def (n₁ n₂ n₃ : ℕ) (σ : ParityPair) (α : Fin 3) :
    gammaSectorBasisVec n₁ n₂ n₃ σ α =
      parityProjector n₁ n₂ n₃ σ *ᵥ gammaBasisVec n₁ n₂ n₃ (0, α) := by rfl

private lemma one_kron_diag_mulVec {c ι : Type*} [Fintype c] [DecidableEq c]
    [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (v : c × ι → ℂ) (u : c) (x : ι) :
    (((1 : Matrix c c ℂ) ⊗ₖ Matrix.diagonal d) *ᵥ v) (u, x) = d x * v (u, x) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply, Matrix.one_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single u (fun _ _ hu ↦ by simp [hu.symm]) (by simp),
    Finset.sum_eq_single x (fun _ _ hx ↦ by simp [hx.symm]) (by simp)]; simp

private lemma velParityOp12_mulVec_gammaBasis (n₁ n₂ n₃ : ℕ) (μ : Fin 4) (α : Fin 3) :
    velParityOp12 n₁ n₂ n₃ *ᵥ gammaBasisVec n₁ n₂ n₃ (μ, α) =
      gammaBasisVec n₁ n₂ n₃ (match μ with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2, α) := by
  ext ⟨u, x⟩; rw [velParityOp12_def, parityOp12_def, one_kron_diag_mulVec]
  by_cases h : u = α
  · fin_cases μ <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      gammaBasisVec_apply, h, ↓reduceIte, gammaScalarMode_zero, gammaScalarMode_one,
      gammaScalarMode_two, gammaScalarMode_three, gammaMode0_apply, gammaMode12_apply,
      gammaMode13_apply, gammaMode23_apply, paritySign12_def, paritySign13_def, mul_one]
    · rw [← mul_pow]; norm_num
    · rw [← mul_assoc, ← pow_add, show (x.2.2 : ℕ) + (x.2.1 : ℕ) + ((x.2.2 : ℕ) + (x.2.1 : ℕ)) =
        2 * ((x.2.2 : ℕ) + (x.2.1 : ℕ)) by ring, pow_mul]; norm_num
  · simp [gammaBasisVec_apply, h]

private lemma velParityOp13_mulVec_gammaBasis (n₁ n₂ n₃ : ℕ) (μ : Fin 4) (α : Fin 3) :
    velParityOp13 n₁ n₂ n₃ *ᵥ gammaBasisVec n₁ n₂ n₃ (μ, α) =
      gammaBasisVec n₁ n₂ n₃ (match μ with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1, α) := by
  ext ⟨u, x⟩; rw [velParityOp13_def, parityOp13_def, one_kron_diag_mulVec]
  by_cases h : u = α
  · fin_cases μ <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      gammaBasisVec_apply, h, ↓reduceIte, gammaScalarMode_zero, gammaScalarMode_one,
      gammaScalarMode_two, gammaScalarMode_three, gammaMode0_apply, gammaMode12_apply,
      gammaMode13_apply, gammaMode23_apply, paritySign12_def, paritySign13_def, mul_one]
    · rw [mul_comm]
    · rw [← mul_pow]; norm_num
    · rw [mul_left_comm, ← mul_pow]; norm_num
  · simp [gammaBasisVec_apply, h]

private lemma gammaSectorBasisVec_eq_combo (n₁ n₂ n₃ : ℕ) (σ : ParityPair) (α : Fin 3) :
    gammaSectorBasisVec n₁ n₂ n₃ σ α =
      (1 / 4 : ℂ) • gammaBasisVec n₁ n₂ n₃ (0, α) +
        ((1 / 4 : ℂ) * σ.1.toSign) • gammaBasisVec n₁ n₂ n₃ (1, α) +
        ((1 / 4 : ℂ) * σ.2.toSign) • gammaBasisVec n₁ n₂ n₃ (2, α) +
        ((1 / 4 : ℂ) * (σ.1.toSign * σ.2.toSign)) • gammaBasisVec n₁ n₂ n₃ (3, α) := by
  rw [gammaSectorBasisVec_def, parityProjector_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, velParityOp13_mulVec_gammaBasis, velParityOp12_mulVec_gammaBasis,
    smul_add, smul_smul, mul_comm σ.2.toSign σ.1.toSign]; abel_nf

private lemma parityProjector_mulVec_gammaBasis (n₁ n₂ n₃ : ℕ) (σ : ParityPair)
    (μ : Fin 4) (α : Fin 3) :
    parityProjector n₁ n₂ n₃ σ *ᵥ gammaBasisVec n₁ n₂ n₃ (μ, α) =
      match μ with
      | 0 => gammaSectorBasisVec n₁ n₂ n₃ σ α
      | 1 => σ.1.toSign • gammaSectorBasisVec n₁ n₂ n₃ σ α
      | 2 => σ.2.toSign • gammaSectorBasisVec n₁ n₂ n₃ σ α
      | 3 => (σ.1.toSign * σ.2.toSign) • gammaSectorBasisVec n₁ n₂ n₃ σ α := by
  have hP12 : parityProjector n₁ n₂ n₃ σ * velParityOp12 n₁ n₂ n₃ =
      σ.1.toSign • parityProjector n₁ n₂ n₃ σ := by
    have h := congr_arg Matrix.conjTranspose (velParityOp12_mul_parityProjector n₁ n₂ n₃ σ)
    have hs : star σ.1.toSign = σ.1.toSign := by cases σ.1 <;> simp
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hs,
      (isHermitian_parityProjector n₁ n₂ n₃ σ).eq,
      (isHermitian_velParityOp12 n₁ n₂ n₃).eq] using h
  have hP13 : parityProjector n₁ n₂ n₃ σ * velParityOp13 n₁ n₂ n₃ =
      σ.2.toSign • parityProjector n₁ n₂ n₃ σ := by
    have h := congr_arg Matrix.conjTranspose (velParityOp13_mul_parityProjector n₁ n₂ n₃ σ)
    have hs : star σ.2.toSign = σ.2.toSign := by cases σ.2 <;> simp
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hs,
      (isHermitian_parityProjector n₁ n₂ n₃ σ).eq,
      (isHermitian_velParityOp13 n₁ n₂ n₃).eq] using h
  have h1 : velParityOp12 n₁ n₂ n₃ *ᵥ gammaBasisVec n₁ n₂ n₃ (0, α) =
      gammaBasisVec n₁ n₂ n₃ (1, α) := velParityOp12_mulVec_gammaBasis n₁ n₂ n₃ 0 α
  have h2 : velParityOp13 n₁ n₂ n₃ *ᵥ gammaBasisVec n₁ n₂ n₃ (0, α) =
      gammaBasisVec n₁ n₂ n₃ (2, α) := velParityOp13_mulVec_gammaBasis n₁ n₂ n₃ 0 α
  have h3 : velParityOp12 n₁ n₂ n₃ *ᵥ gammaBasisVec n₁ n₂ n₃ (2, α) =
      gammaBasisVec n₁ n₂ n₃ (3, α) := velParityOp12_mulVec_gammaBasis n₁ n₂ n₃ 2 α
  fin_cases μ
  · exact (gammaSectorBasisVec_def n₁ n₂ n₃ σ α).symm
  · change parityProjector n₁ n₂ n₃ σ *ᵥ gammaBasisVec n₁ n₂ n₃ (1, α) =
      σ.1.toSign • gammaSectorBasisVec n₁ n₂ n₃ σ α
    rw [← h1, Matrix.mulVec_mulVec, hP12, Matrix.smul_mulVec, gammaSectorBasisVec_def]
  · change parityProjector n₁ n₂ n₃ σ *ᵥ gammaBasisVec n₁ n₂ n₃ (2, α) =
      σ.2.toSign • gammaSectorBasisVec n₁ n₂ n₃ σ α
    rw [← h2, Matrix.mulVec_mulVec, hP13, Matrix.smul_mulVec, gammaSectorBasisVec_def]
  · change parityProjector n₁ n₂ n₃ σ *ᵥ gammaBasisVec n₁ n₂ n₃ (3, α) =
      (σ.1.toSign * σ.2.toSign) • gammaSectorBasisVec n₁ n₂ n₃ σ α
    rw [← h3, ← h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hP12, Matrix.smul_mul,
      Matrix.smul_mulVec, hP13, Matrix.smul_mulVec, smul_smul, gammaSectorBasisVec_def]

/-- Every parity sector intersection `𝒩_Γ ∩ 𝒱_σ` has dimension `3` on positive even grids. -/
theorem finrank_gammaNullspace_inf_paritySubspace_eq_three (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁)
    (hn₂ : Even n₂) (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃)
    (σ : ParityPair) :
    Module.finrank ℂ ↥(gammaNullspace n₁ n₂ n₃ ⊓ paritySubspace n₁ n₂ n₃ σ) = 3 := by
  have hmem (α : Fin 3) : gammaSectorBasisVec n₁ n₂ n₃ σ α ∈
      gammaNullspace n₁ n₂ n₃ ⊓ paritySubspace n₁ n₂ n₃ σ := ⟨by
    rw [gammaSectorBasisVec_eq_combo, gammaNullspace_def]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩),
    parityProjector_mulVec_mem n₁ n₂ n₃ σ _⟩
  let b : Fin 3 → ↥(gammaNullspace n₁ n₂ n₃ ⊓ paritySubspace n₁ n₂ n₃ σ) :=
    fun α ↦ ⟨gammaSectorBasisVec n₁ n₂ n₃ σ α, hmem α⟩
  have hlin : LinearIndependent ℂ b := by
    have hgb := linearIndependent_gammaBasis n₁ n₂ n₃ hn₁ hn₂ hn₃ hn₁_pos hn₂_pos hn₃_pos
    rw [Fintype.linearIndependent_iff] at hgb ⊢; intro c hc α
    have hc_vec : ∑ β : Fin 3, c β • gammaSectorBasisVec n₁ n₂ n₃ σ β = 0 := by
      simpa [b] using congr_arg Subtype.val hc
    simp_rw [gammaSectorBasisVec_eq_combo, smul_add, Finset.sum_add_distrib, smul_smul] at hc_vec
    let d : Fin 4 × Fin 3 → ℂ := fun p ↦ match p.1 with
      | 0 => c p.2 * (1 / 4 : ℂ) | 1 => c p.2 * ((1 / 4 : ℂ) * σ.1.toSign)
      | 2 => c p.2 * ((1 / 4 : ℂ) * σ.2.toSign)
      | 3 => c p.2 * ((1 / 4 : ℂ) * (σ.1.toSign * σ.2.toSign))
    exact (mul_eq_zero.mp (hgb d (by rw [Fintype.sum_prod_type, Fin.sum_univ_four]; exact hc_vec)
      (0, α))).resolve_right (by norm_num)
  have hspan : Submodule.span ℂ (Set.range b) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨v, hv_null, hv_par⟩ _
    have hv_null' := hv_null
    rw [gammaNullspace_def, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hv_null
    rcases hv_null with ⟨c, rfl⟩
    have hv_sub : (⟨∑ p : Fin 4 × Fin 3, c p • gammaBasisVec n₁ n₂ n₃ p,
        ⟨hv_null', hv_par⟩⟩ : ↥(gammaNullspace n₁ n₂ n₃ ⊓ paritySubspace n₁ n₂ n₃ σ)) =
        ∑ α : Fin 3, (c (0, α) + c (1, α) * σ.1.toSign + c (2, α) * σ.2.toSign +
          c (3, α) * (σ.1.toSign * σ.2.toSign)) • b α := by
      have hv_exp : parityProjector n₁ n₂ n₃ σ *ᵥ
          (∑ p : Fin 4 × Fin 3, c p • gammaBasisVec n₁ n₂ n₃ p) =
          ∑ α : Fin 3, (c (0, α) + c (1, α) * σ.1.toSign + c (2, α) * σ.2.toSign +
            c (3, α) * (σ.1.toSign * σ.2.toSign)) • gammaSectorBasisVec n₁ n₂ n₃ σ α := by
        rw [Matrix.mulVec_sum, Fintype.sum_prod_type, Fin.sum_univ_four]
        simp_rw [Matrix.mulVec_smul, parityProjector_mulVec_gammaBasis, smul_smul]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ ?_; simp only [add_smul, add_assoc]
      ext x
      simpa [b] using congr_fun ((parityProjector_mulVec_eq_self n₁ n₂ n₃ hv_par).symm.trans hv_exp)
        x
    rw [hv_sub]
    exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  simpa using (show Module.finrank ℂ (⊤ : Submodule ℂ
      ↥(gammaNullspace n₁ n₂ n₃ ⊓ paritySubspace n₁ n₂ n₃ σ)) = 3 by
    rw [← hspan, finrank_span_eq_card hlin]; simp)

end Papers.arxiv_2606_03599
