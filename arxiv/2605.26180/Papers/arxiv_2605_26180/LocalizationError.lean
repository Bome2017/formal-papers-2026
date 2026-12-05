/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Jia-Yin Peng, Bing-Zhao Li,
   "Graph Fractional Fourier Transform: A Unified and Efficient Sampling Theory",
   arXiv:2605.26180 (v1), https://arxiv.org/abs/2605.26180v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26180.SamplingRecovery
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Graph Fractional Localization Reconstruction and Error Covariance

Graph fractional localization reconstruction operators, exact coincidence with Moore–Penrose
bandlimited reconstruction under strictly positive in-band and vanishing out-of-band spectral
weights, positive-semidefinite square-root factorizations, noisy reconstruction error covariance
representations, and spectral-norm, Frobenius-norm, trace, and spectral-band determinant criteria
from Section 3.3 and Appendix C of *Graph Fractional Fourier Transform: A Unified and Efficient
Sampling Theory* (`arXiv:2605.26180v1`) under standard Lean axioms.

## Main declarations

* `submatrixSlice_univ_left`, `inclMatrix_univ_mul_submatrixSlice`, `locReconMatrix`,
  `locReconFull`, `locReconFull_mul_vertexLimiting`, `locReconFull_toEuclideanLin_ofLp`.
* `locReconMatrix_eq_submatrixSlice_pinv`, `locReconFull_eq_mpReconMatrix`,
  `thm3_localization_reconstruct_eq`.
* `locRecon_noisy_error_eq`, `locSqrtRowSlice`, `locSqrtRowSlice_mul_conjTranspose`,
  `locReconMatrix_eq_sqrt_mul_pinv`, `locErrorCov`, `posSemidef_locErrorCov`,
  `isHermitian_locErrorCov`, `locErrorCov_eq_sqrt_mul_pinv_conjTranspose`,
  `locErrorCov_eq_sqrt_mul_gram_pinv`, `locErrorCov_eq_mpReconMatrix_mul_conjTranspose`.
* `frobenius_norm_pinv_locSqrtRowSlice_eq_sqrt_trace`, `l2_opNorm_locErrorCov_le`,
  `l2_opNorm_gram_pinv_locSqrtRowSlice`, `l2_opNorm_locErrorCov_indicator`,
  `l2_opNorm_pinv_locSqrtRowSlice_le_sqrt_trace`, `trace_pinv_locSqrtRowSlice_mul_conjTranspose`,
  `trace_pinv_locSqrtRowSlice_eq_trace_inv`, `trace_locSqrtRowSlice_mul_conjTranspose`,
  `l2_opNorm_locSqrtRowSlice_le_sqrt_trace`.
* `bandErrorCov`, `det_locErrorCov_eq_zero_of_card_lt`,
  `isUnit_submatrixSlice_fracLocalizationMatrix`, `det_bandErrorCov_eq`, `re_det_bandErrorCov_eq`,
  `fin_two_localization_witness_and_out_of_band_counterexample`.

## Source correspondence

* `elsarticle-template.tex`: Section 3.3 (lines 384–528, Theorem 3 `\label{thm3}`,
  Eqs. `\eqref{xR=TTxS}`, `\eqref{e=TTxi}`, `\eqref{norm}`, `\eqref{trace}`, `\eqref{maxtrace}`,
  `\eqref{det}`) and Appendix C (`\label{AC}`, lines 1338–1395, Eqs. `\eqref{xR}`,
  `\eqref{approximation}`).

## Formalization Notes

* Theorem 3 (`\label{thm3}`, Eq. `\eqref{xR=TTxS}`) and Appendix C (`\eqref{approximation}`) treat
  out-of-band filter weights as negligible; exact equality requires `∀ i ∈ F, 0 < w i` and
  `∀ i ∉ F, w i = 0` (`thm3_localization_reconstruct_eq`, sharpness witness in
  `fin_two_localization_witness_and_out_of_band_counterexample`).
* Full-space `det E` (lines 497–506, Eq. `\eqref{det}`) vanishes when `S.card < Fintype.card V`
  (`det_locErrorCov_eq_zero_of_card_lt`); restricting `E` to the spectral band `F` for minimal
  sampling sets `S.card = F.card` yields the sharp determinant identity `det_bandErrorCov_eq`.
  See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2605_26180

/-! ### 1. Localization Reconstruction Operator and Submatrix Bridges -/

section LocalizationReconstruction

open scoped Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma toEuclideanLin_mul_apply (A B : Matrix V V ℂ) (x : EuclideanSpace ℂ V) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma inclMatrix_univ_mul_conjTranspose :
    inclMatrix (Finset.univ : Finset V) * (inclMatrix (Finset.univ : Finset V))ᴴ = 1 := by
  rw [← vertexLimiting_eq_inclMatrix_mul_conjTranspose]
  ext u v; by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Matrix.one_apply_ne huv]

private lemma inclMatrix_conjTranspose_mul_apply (S : Finset V) (A : Matrix V V ℂ) (s : S)
    (v : V) : ((inclMatrix S)ᴴ * A) s v = A s.1 v := by
  simp only [Matrix.mul_apply, conjTranspose_apply, inclMatrix_apply]
  rw [Finset.sum_eq_single s.1 (fun _ _ hws ↦ by simp [hws])
    (fun hs ↦ (hs (Finset.mem_univ _)).elim)]
  simp

/-- Expresses `submatrixSlice A Finset.univ S` via `(inclMatrix univ)ᴴ * (A * inclMatrix S)`. -/
theorem submatrixSlice_univ_left (A : Matrix V V ℂ) (S : Finset V) :
    submatrixSlice A Finset.univ S = (inclMatrix Finset.univ)ᴴ * (A * inclMatrix S) := by
  rw [← Matrix.mul_assoc, inclMatrix_conjTranspose_mul_mul_inclMatrix]

/-- Left multiplication by `inclMatrix Finset.univ` identifies `submatrixSlice A Finset.univ S`
with `A * inclMatrix S : Matrix V S ℂ`. -/
theorem inclMatrix_univ_mul_submatrixSlice (A : Matrix V V ℂ) (S : Finset V) :
    inclMatrix Finset.univ * submatrixSlice A Finset.univ S = A * inclMatrix S := by
  rw [← inclMatrix_conjTranspose_mul_mul_inclMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    inclMatrix_univ_mul_conjTranspose, Matrix.one_mul]

/-- Compressed localization reconstruction operator `T^α_{V S} * (T^α_S)† : Matrix V S ℂ`. -/
def locReconMatrix (Fα : unitaryGroup V ℂ) (w : V → ℝ) (S : Finset V) : Matrix V S ℂ :=
  (fracLocalizationMatrix Fα w * inclMatrix S) *
    (submatrixSlice (fracLocalizationMatrix Fα w) S S).pinv

/-- Definitional expansion of `locReconMatrix`. -/
theorem locReconMatrix_def (Fα : unitaryGroup V ℂ) (w : V → ℝ) (S : Finset V) :
    locReconMatrix Fα w S =
      (fracLocalizationMatrix Fα w * inclMatrix S) *
        (submatrixSlice (fracLocalizationMatrix Fα w) S S).pinv := by rw [locReconMatrix]

/-- Full `V × V` localization reconstruction matrix `locReconMatrix Fα w S * (inclMatrix S)ᴴ`. -/
def locReconFull (Fα : unitaryGroup V ℂ) (w : V → ℝ) (S : Finset V) : Matrix V V ℂ :=
  locReconMatrix Fα w S * (inclMatrix S)ᴴ

/-- Definitional expansion of `locReconFull`. -/
theorem locReconFull_def (Fα : unitaryGroup V ℂ) (w : V → ℝ) (S : Finset V) :
    locReconFull Fα w S = locReconMatrix Fα w S * (inclMatrix S)ᴴ := by rw [locReconFull]

/-- Right multiplication by `vertexLimiting S` leaves `locReconFull Fα w S` invariant. -/
@[simp]
theorem locReconFull_mul_vertexLimiting (Fα : unitaryGroup V ℂ) (w : V → ℝ) (S : Finset V) :
    locReconFull Fα w S * vertexLimiting S = locReconFull Fα w S := by
  rw [locReconFull_def, vertexLimiting_eq_inclMatrix_mul_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (inclMatrix S)ᴴ, inclMatrix_conjTranspose_mul_self, Matrix.one_mul]

/-- Coordinate action of `locReconFull Fα w S` agrees with applying `locReconMatrix Fα w S` to
`(inclMatrix S)ᴴ *ᵥ x`. -/
theorem locReconFull_toEuclideanLin_ofLp (Fα : unitaryGroup V ℂ) (w : V → ℝ) (S : Finset V)
    (x : EuclideanSpace ℂ V) :
    ((locReconFull Fα w S).toEuclideanLin x).ofLp =
      locReconMatrix Fα w S *ᵥ ((inclMatrix S)ᴴ *ᵥ x.ofLp) := by
  change locReconFull Fα w S *ᵥ x.ofLp = _; rw [locReconFull_def, Matrix.mulVec_mulVec]

end LocalizationReconstruction

/-! ### 2. Exact Localization Reconstruction for Bandlimited Signals -/

section ExactLocalizationRecovery

open scoped Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma pinv_self_mul_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix m n ℂ) : (C * Cᴴ).pinv * C = C.pinvᴴ := by
  simpa only [conjTranspose_conjTranspose, Matrix.pinv_conjTranspose] using
    Matrix.pinv_conjTranspose_mul_self_mul_conjTranspose Cᴴ

private lemma conjTranspose_mul_pinv_self_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix m n ℂ) : Cᴴ * (C * Cᴴ).pinv = C.pinv := by
  have h := congrArg Matrix.conjTranspose (pinv_self_mul_conjTranspose_mul_self C)
  have hH : ((C * Cᴴ).pinv)ᴴ = (C * Cᴴ).pinv := by
    rw [← Matrix.pinv_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hH] using h

private lemma pinv_mul_conjTranspose_self {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix m n ℂ) : (C * Cᴴ).pinv = C.pinvᴴ * C.pinv := by
  calc (C * Cᴴ).pinv = ((C * Cᴴ).pinv * C) * (Cᴴ * (C * Cᴴ).pinv) := by
        simpa only [Matrix.mul_assoc] using (Matrix.pinv_mul_self_mul_pinv (C * Cᴴ)).symm
    _ = C.pinvᴴ * C.pinv := by
        rw [pinv_self_mul_conjTranspose_mul_self, conjTranspose_mul_pinv_self_mul_conjTranspose]

private lemma pinv_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix m n ℂ) : (Cᴴ * C).pinv = C.pinv * C.pinvᴴ := by
  simpa only [conjTranspose_conjTranspose, Matrix.pinv_conjTranspose] using
    pinv_mul_conjTranspose_self Cᴴ

omit [Fintype V] in
private lemma diagonal_eq_inclMatrix_mul_diagonal_mul_conjTranspose {d : V → ℂ} {F : Finset V}
    (hd : ∀ i ∉ F, d i = 0) :
    diagonal d = inclMatrix F * diagonal (fun i : F ↦ d i.1) * (inclMatrix F)ᴴ := by
  ext u v; simp only [Matrix.mul_apply, inclMatrix_apply, diagonal_apply, conjTranspose_apply]
  by_cases huv : u = v
  · subst huv; by_cases hu : u ∈ F
    · simp only [↓reduceIte]; symm
      rw [Finset.sum_eq_single ⟨u, hu⟩
        (fun f _ hf ↦ by simp [show u ≠ f.1 from fun h ↦ hf (Subtype.ext h.symm)])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single ⟨u, hu⟩ (fun f _ hf ↦ by simp [hf])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp
    · simp only [↓reduceIte, hd u hu]; symm
      exact Finset.sum_eq_zero fun f _ ↦ by simp [show u ≠ f.1 from fun h ↦ hu (h ▸ f.2)]
  · simp only [huv, ↓reduceIte]; symm
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    by_cases hvf : v = f.1
    · subst hvf; simp [huv]
    · simp [hvf]

private lemma fracLocalizationMatrix_eq_band_factor {Fα : unitaryGroup V ℂ} {w : V → ℝ}
    {F : Finset V} (hw_zero : ∀ i ∉ F, w i = 0) :
    fracLocalizationMatrix Fα w =
      ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F) * diagonal (fun i : F ↦ (w i.1 : ℂ)) *
        ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)ᴴ := by
  rw [fracLocalizationMatrix_def,
    diagonal_eq_inclMatrix_mul_diagonal_mul_conjTranspose
      (F := F) (fun i hi ↦ by simp [hw_zero i hi])]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

private lemma submatrixSlice_fracLocalizationMatrix_eq_band_factor {Fα : unitaryGroup V ℂ}
    {w : V → ℝ} (S : Finset V) {F : Finset V} (hw_zero : ∀ i ∉ F, w i = 0) :
    submatrixSlice (fracLocalizationMatrix Fα w) S S =
      submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F * diagonal (fun i : F ↦ (w i.1 : ℂ)) *
        (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)ᴴ := by
  rw [← inclMatrix_conjTranspose_mul_mul_inclMatrix,
    fracLocalizationMatrix_eq_band_factor hw_zero, ← inclMatrix_conjTranspose_mul_mul_inclMatrix]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Under `PermitsPerfectRecovery Fα S F`, `∀ i ∈ F, 0 < w i`, and `∀ i ∉ F, w i = 0`,
`locReconMatrix Fα w S` equals `((Fα)ᴴ * inclMatrix F) * (submatrixSlice (Fα)ᴴ S F).pinv`. -/
theorem locReconMatrix_eq_submatrixSlice_pinv {Fα : unitaryGroup V ℂ} {w : V → ℝ}
    {S F : Finset V} (hrec : PermitsPerfectRecovery Fα S F)
    (hw_pos : ∀ i ∈ F, 0 < w i) (hw_zero : ∀ i ∉ F, w i = 0) :
    locReconMatrix Fα w S =
      ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F) *
        (submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).pinv := by
  let U : Matrix V F ℂ := (Fα : Matrix V V ℂ)ᴴ * inclMatrix F
  let A : Matrix S F ℂ := submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F
  let Wh : Matrix F F ℂ := diagonal (fun i : F ↦ (Real.sqrt (w i.1) : ℂ))
  let Winv : Matrix F F ℂ := diagonal (fun i : F ↦ ((Real.sqrt (w i.1) : ℂ))⁻¹)
  let B : Matrix S F ℂ := A * Wh
  have hWh_H : Whᴴ = Wh := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Wh]
    · simp [Wh, diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
  have hWh_sq : Wh * Wh = diagonal (fun i : F ↦ (w i.1 : ℂ)) := by
    rw [diagonal_mul_diagonal]; congr 1; ext i
    exact_mod_cast Real.mul_self_sqrt (hw_pos i.1 i.2).le
  have hWh_ne : ∀ i : F, (Real.sqrt (w i.1) : ℂ) ≠ 0 := fun i ↦
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hw_pos i.1 i.2)).ne'
  have hWh_mul_inv : Wh * Winv = 1 := by
    simp only [Wh, Winv, diagonal_mul_diagonal]
    convert diagonal_one (n := F) (α := ℂ) with i; exact mul_inv_cancel₀ (hWh_ne i)
  have hinv_mul_Wh : Winv * Wh = 1 := by
    simp only [Wh, Winv, diagonal_mul_diagonal]
    convert diagonal_one (n := F) (α := ℂ) with i; exact inv_mul_cancel₀ (hWh_ne i)
  have hA_eq : A = B * Winv := by simp only [B, Matrix.mul_assoc, hWh_mul_inv, Matrix.mul_one]
  have hinjA : Function.Injective A.mulVec :=
    (permitsPerfectRecovery_iff_injective_submatrixSlice Fα S F).mp hrec
  have hinjB : Function.Injective B.mulVec := fun x y hxy ↦ by
    have hWh_xy : Wh *ᵥ x = Wh *ᵥ y := hinjA (by simpa only [B, Matrix.mulVec_mulVec] using hxy)
    simpa only [Matrix.mulVec_mulVec, hinv_mul_Wh, Matrix.one_mulVec] using
      congrArg (Winv *ᵥ ·) hWh_xy
  have hdetB := (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective B).mpr hinjB)
  have hpinvB : B.pinv * B = 1 := by
    rw [Matrix.pinv_eq_of_mulVec_injective hinjB, Matrix.mul_assoc,
      (Bᴴ * B).nonsing_inv_mul hdetB]
  have hWh_pinvB : Wh * B.pinv = A.pinv := by
    refine Matrix.IsMoorePenroseInverse.eq_pinv (Matrix.isMoorePenroseInverse_iff.mpr
      ⟨?_, ?_, ?_, ?_⟩)
    · calc A * (Wh * B.pinv) * A = B * (Winv * Wh) * B.pinv * B * Winv := by
            rw [hA_eq]; simp only [Matrix.mul_assoc]
        _ = A := by rw [hinv_mul_Wh, Matrix.mul_one, Matrix.mul_pinv_mul_self, ← hA_eq]
    · calc (Wh * B.pinv) * A * (Wh * B.pinv) = Wh * (B.pinv * B * (Winv * Wh) * B.pinv) := by
            rw [hA_eq]; simp only [Matrix.mul_assoc]
        _ = Wh * B.pinv := by rw [hinv_mul_Wh, Matrix.mul_one, Matrix.pinv_mul_self_mul_pinv]
    · suffices A * (Wh * B.pinv) = B * B.pinv by rw [this]; exact Matrix.isHermitian_mul_pinv B
      rw [hA_eq]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Winv Wh, hinv_mul_Wh, Matrix.one_mul]
    · suffices (Wh * B.pinv) * A = 1 by rw [this]; exact Matrix.isHermitian_one
      calc (Wh * B.pinv) * A = Wh * (B.pinv * B) * Winv := by
            rw [hA_eq]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hpinvB, Matrix.mul_one, hWh_mul_inv]
  have hUA : Uᴴ * inclMatrix S = Aᴴ := by
    simpa only [U, A, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose
        (inclMatrix_conjTranspose_mul_mul_inclMatrix (Fα : Matrix V V ℂ)ᴴ S F)
  have hT_col : fracLocalizationMatrix Fα w * inclMatrix S = U * Wh * Bᴴ := by
    calc fracLocalizationMatrix Fα w * inclMatrix S = U * (Wh * Wh) * (Uᴴ * inclMatrix S) := by
          rw [fracLocalizationMatrix_eq_band_factor hw_zero, ← hWh_sq]
          simp only [U, Matrix.mul_assoc]
      _ = U * Wh * Bᴴ := by rw [hUA]; simp only [B, conjTranspose_mul, hWh_H, Matrix.mul_assoc]
  have hT_sub : submatrixSlice (fracLocalizationMatrix Fα w) S S = B * Bᴴ := by
    rw [submatrixSlice_fracLocalizationMatrix_eq_band_factor S hw_zero, ← hWh_sq]
    simp only [A, B, conjTranspose_mul, hWh_H, Matrix.mul_assoc]
  rw [locReconMatrix_def, hT_col, hT_sub, Matrix.mul_assoc (U * Wh),
    conjTranspose_mul_pinv_self_mul_conjTranspose, Matrix.mul_assoc, hWh_pinvB]

/-- Under perfect recovery and in-band supported positive spectral weights, `locReconFull Fα w S`
coincides with the canonical Moore–Penrose reconstruction matrix `mpReconMatrix Fα S F`. -/
theorem locReconFull_eq_mpReconMatrix {Fα : unitaryGroup V ℂ} {w : V → ℝ}
    {S F : Finset V} (hrec : PermitsPerfectRecovery Fα S F)
    (hw_pos : ∀ i ∈ F, 0 < w i) (hw_zero : ∀ i ∉ F, w i = 0) :
    locReconFull Fα w S = mpReconMatrix Fα S F := by
  rw [locReconFull_def, locReconMatrix_eq_submatrixSlice_pinv hrec hw_pos hw_zero,
    mpReconMatrix_eq_mul_inclMatrix_submatrixSlice_pinv]

/-- Exact localization-based reconstruction of any `(Fα, F)`-bandlimited signal `x` from its
samples on `S` when `S` permits perfect recovery, `w > 0` on `F`, and `w = 0` outside `F`, in both
`EuclideanSpace ℂ V` operator form and compressed `S`-sample coordinate form. -/
theorem thm3_localization_reconstruct_eq {Fα : unitaryGroup V ℂ} {w : V → ℝ}
    {S F : Finset V} (hrec : PermitsPerfectRecovery Fα S F)
    (hw_pos : ∀ i ∈ F, 0 < w i) (hw_zero : ∀ i ∉ F, w i = 0)
    {x : EuclideanSpace ℂ V} (hx : IsFracBandlimited Fα F x) :
    (locReconFull Fα w S).toEuclideanLin ((vertexLimiting S).toEuclideanLin x) = x ∧
      locReconMatrix Fα w S *ᵥ ((inclMatrix S)ᴴ *ᵥ x.ofLp) = x.ofLp := by
  have heuc : (locReconFull Fα w S).toEuclideanLin ((vertexLimiting S).toEuclideanLin x) = x := by
    rw [locReconFull_eq_mpReconMatrix hrec hw_pos hw_zero, reconstruct_sampled_eq,
      mpReconMatrix_reconstruct_eq hrec hx]
  refine ⟨heuc, ?_⟩
  have hfull : (locReconFull Fα w S).toEuclideanLin x = x := by
    simpa only [← toEuclideanLin_mul_apply, locReconFull_mul_vertexLimiting] using heuc
  rw [← locReconFull_toEuclideanLin_ofLp, hfull]

end ExactLocalizationRecovery

/-! ### 3. Square-Root Factorization and Noisy Reconstruction Error Covariance -/

section NoisyErrorCovariance

open scoped Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `locReconFull Fα w S` reconstructs `x` from `D_S x`, additive observation noise `ξ`
produces reconstruction error `(locReconFull Fα w S) ξ`. -/
theorem locRecon_noisy_error_eq {Fα : unitaryGroup V ℂ} {w : V → ℝ} {S : Finset V}
    {x : EuclideanSpace ℂ V}
    (hx : (locReconFull Fα w S).toEuclideanLin ((vertexLimiting S).toEuclideanLin x) = x)
    (ξ : EuclideanSpace ℂ V) :
    (locReconFull Fα w S).toEuclideanLin ((vertexLimiting S).toEuclideanLin x + ξ) - x =
      (locReconFull Fα w S).toEuclideanLin ξ := by rw [map_add, hx, add_sub_cancel_left]

/-- Row-sliced localization square-root matrix
`(T^α)^{1/2}_{S V} = (inclMatrix S)ᴴ * (T^α)^{1/2}`. -/
def locSqrtRowSlice (Fα : unitaryGroup V ℂ) (w : V → ℝ) (S : Finset V) : Matrix S V ℂ :=
  (inclMatrix S)ᴴ * fracLocalizationSqrt Fα w

/-- Definitional expansion of `locSqrtRowSlice`. -/
theorem locSqrtRowSlice_def (Fα : unitaryGroup V ℂ) (w : V → ℝ) (S : Finset V) :
    locSqrtRowSlice Fα w S = (inclMatrix S)ᴴ * fracLocalizationSqrt Fα w := by
  rw [locSqrtRowSlice]

/-- Entrywise evaluation of `locSqrtRowSlice`. -/
@[simp]
theorem locSqrtRowSlice_apply (Fα : unitaryGroup V ℂ) (w : V → ℝ) (S : Finset V)
    (s : S) (v : V) : locSqrtRowSlice Fα w S s v = fracLocalizationSqrt Fα w s.1 v := by
  rw [locSqrtRowSlice_def, inclMatrix_conjTranspose_mul_apply]

/-- For `∀ i, 0 ≤ w i`, `locSqrtRowSlice Fα w S * (locSqrtRowSlice Fα w S)ᴴ` equals `T^α_S`. -/
theorem locSqrtRowSlice_mul_conjTranspose (Fα : unitaryGroup V ℂ) {w : V → ℝ}
    (hw : ∀ i : V, 0 ≤ w i) (S : Finset V) :
    locSqrtRowSlice Fα w S * (locSqrtRowSlice Fα w S)ᴴ =
      submatrixSlice (fracLocalizationMatrix Fα w) S S := by
  calc locSqrtRowSlice Fα w S * (locSqrtRowSlice Fα w S)ᴴ
      = (inclMatrix S)ᴴ * (fracLocalizationSqrt Fα w * fracLocalizationSqrt Fα w) *
          inclMatrix S := by
        simp only [locSqrtRowSlice_def, conjTranspose_mul, conjTranspose_conjTranspose,
          (isHermitian_fracLocalizationSqrt Fα w).eq, Matrix.mul_assoc]
    _ = submatrixSlice (fracLocalizationMatrix Fα w) S S := by
        rw [fracLocalizationSqrt_mul_self Fα hw, inclMatrix_conjTranspose_mul_mul_inclMatrix]

/-- For `∀ i, 0 ≤ w i`, `locReconMatrix Fα w S = (T^α)^{1/2} * ((T^α)^{1/2}_{S V})†`. -/
theorem locReconMatrix_eq_sqrt_mul_pinv (Fα : unitaryGroup V ℂ) {w : V → ℝ}
    (hw : ∀ i : V, 0 ≤ w i) (S : Finset V) :
    locReconMatrix Fα w S =
      fracLocalizationSqrt Fα w * (locSqrtRowSlice Fα w S).pinv := by
  have hcol : fracLocalizationMatrix Fα w * inclMatrix S =
      fracLocalizationSqrt Fα w * (locSqrtRowSlice Fα w S)ᴴ := by
    rw [← fracLocalizationSqrt_mul_self Fα hw, locSqrtRowSlice_def, conjTranspose_mul,
      conjTranspose_conjTranspose, (isHermitian_fracLocalizationSqrt Fα w).eq, Matrix.mul_assoc]
  rw [locReconMatrix_def, hcol, ← locSqrtRowSlice_mul_conjTranspose Fα hw S, Matrix.mul_assoc,
    conjTranspose_mul_pinv_self_mul_conjTranspose]

/-- Error covariance matrix `E = locReconMatrix Fα w S * (locReconMatrix Fα w S)ᴴ`. -/
def locErrorCov (Fα : unitaryGroup V ℂ) (w : V → ℝ) (S : Finset V) : Matrix V V ℂ :=
  locReconMatrix Fα w S * (locReconMatrix Fα w S)ᴴ

/-- Definitional expansion of `locErrorCov`. -/
theorem locErrorCov_def (Fα : unitaryGroup V ℂ) (w : V → ℝ) (S : Finset V) :
    locErrorCov Fα w S = locReconMatrix Fα w S * (locReconMatrix Fα w S)ᴴ := by rw [locErrorCov]

private lemma locErrorCov_eq_locReconFull_mul_conjTranspose (Fα : unitaryGroup V ℂ) (w : V → ℝ)
    (S : Finset V) : locErrorCov Fα w S = locReconFull Fα w S * (locReconFull Fα w S)ᴴ := by
  rw [locReconFull_def, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (inclMatrix S)ᴴ, inclMatrix_conjTranspose_mul_self, Matrix.one_mul,
    locErrorCov_def]

/-- `locErrorCov Fα w S` is positive semidefinite. -/
theorem posSemidef_locErrorCov (Fα : unitaryGroup V ℂ) (w : V → ℝ) (S : Finset V) :
    (locErrorCov Fα w S).PosSemidef := by
  rw [locErrorCov_def]; exact Matrix.posSemidef_self_mul_conjTranspose _

/-- `locErrorCov Fα w S` is Hermitian. -/
theorem isHermitian_locErrorCov (Fα : unitaryGroup V ℂ) (w : V → ℝ) (S : Finset V) :
    (locErrorCov Fα w S).IsHermitian := (posSemidef_locErrorCov Fα w S).isHermitian

/-- First square-root covariance identity: for `∀ i, 0 ≤ w i`,
`E = (T^α)^{1/2} * ((T^α)^{1/2}_{S V})† * (((T^α)^{1/2}_{S V})†)ᴴ * (T^α)^{1/2}`. -/
theorem locErrorCov_eq_sqrt_mul_pinv_conjTranspose (Fα : unitaryGroup V ℂ) {w : V → ℝ}
    (hw : ∀ i : V, 0 ≤ w i) (S : Finset V) :
    locErrorCov Fα w S =
      fracLocalizationSqrt Fα w * (locSqrtRowSlice Fα w S).pinv *
        ((locSqrtRowSlice Fα w S).pinv)ᴴ * fracLocalizationSqrt Fα w := by
  rw [locErrorCov_def, locReconMatrix_eq_sqrt_mul_pinv Fα hw S, conjTranspose_mul,
    (isHermitian_fracLocalizationSqrt Fα w).eq]; simp only [Matrix.mul_assoc]

/-- Gram pseudoinverse covariance identity: for `∀ i, 0 ≤ w i`,
`E = (T^α)^{1/2} * (((T^α)^{1/2}_{S V})ᴴ * (T^α)^{1/2}_{S V})† * (T^α)^{1/2}`. -/
theorem locErrorCov_eq_sqrt_mul_gram_pinv (Fα : unitaryGroup V ℂ) {w : V → ℝ}
    (hw : ∀ i : V, 0 ≤ w i) (S : Finset V) :
    locErrorCov Fα w S =
      fracLocalizationSqrt Fα w *
        ((locSqrtRowSlice Fα w S)ᴴ * locSqrtRowSlice Fα w S).pinv *
        fracLocalizationSqrt Fα w := by
  rw [locErrorCov_eq_sqrt_mul_pinv_conjTranspose Fα hw S,
    Matrix.mul_assoc (fracLocalizationSqrt Fα w), ← pinv_conjTranspose_mul_self]

/-- Under perfect recovery and in-band supported positive spectral weights, `locErrorCov Fα w S`
coincides with the filter-based Moore–Penrose error covariance `R * Rᴴ`. -/
theorem locErrorCov_eq_mpReconMatrix_mul_conjTranspose {Fα : unitaryGroup V ℂ} {w : V → ℝ}
    {S F : Finset V} (hrec : PermitsPerfectRecovery Fα S F)
    (hw_pos : ∀ i ∈ F, 0 < w i) (hw_zero : ∀ i ∉ F, w i = 0) :
    locErrorCov Fα w S = mpReconMatrix Fα S F * (mpReconMatrix Fα S F)ᴴ := by
  rw [locErrorCov_eq_locReconFull_mul_conjTranspose,
    locReconFull_eq_mpReconMatrix hrec hw_pos hw_zero]

end NoisyErrorCovariance

/-! ### 4. Spectral, Frobenius, Trace, and Subspace-Determinant Criteria -/

private lemma sum_norm_sq_eq_re_trace_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) : (∑ i : m, ∑ j : n, ‖M i j‖ ^ 2) = RCLike.re (M * Mᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]; simp

section FrobeniusNormIdentity

open scoped Matrix.Norms.Frobenius

/-- In the Frobenius norm, `‖((T^α)^{1/2}_{S V})†‖_F` equals the square root of the trace of
`((T^α)^{1/2}_{S V})† * (((T^α)^{1/2}_{S V})†)ᴴ`. -/
theorem frobenius_norm_pinv_locSqrtRowSlice_eq_sqrt_trace {V : Type*} [Fintype V] [DecidableEq V]
    (Fα : unitaryGroup V ℂ) (w : V → ℝ) (S : Finset V) :
    ‖(locSqrtRowSlice Fα w S).pinv‖ =
      Real.sqrt
        (RCLike.re ((locSqrtRowSlice Fα w S).pinv * ((locSqrtRowSlice Fα w S).pinv)ᴴ).trace) := by
  rw [← sum_norm_sq_eq_re_trace_mul_conjTranspose, ← Real.sqrt_sq (norm_nonneg _),
    Matrix.frobenius_norm_sq_eq_sum_normSq]; simp only [Complex.normSq_eq_norm_sq]

end FrobeniusNormIdentity

section SpectralTraceAndDeterminant

open scoped Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Submultiplicative spectral-norm bound on `locErrorCov Fα w S` for nonnegative weights `w`. -/
theorem l2_opNorm_locErrorCov_le (Fα : unitaryGroup V ℂ) {w : V → ℝ}
    (hw : ∀ i : V, 0 ≤ w i) (S : Finset V) :
    ‖locErrorCov Fα w S‖ ≤
      ‖fracLocalizationSqrt Fα w‖ *
        ‖((locSqrtRowSlice Fα w S)ᴴ * locSqrtRowSlice Fα w S).pinv‖ *
        ‖fracLocalizationSqrt Fα w‖ := by
  rw [locErrorCov_eq_sqrt_mul_gram_pinv Fα hw S]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))

/-- Spectral norm of `(((T^α)^{1/2}_{S V})ᴴ * (T^α)^{1/2}_{S V})†` equals
`‖((T^α)^{1/2}_{S V})†‖ ^ 2`. -/
theorem l2_opNorm_gram_pinv_locSqrtRowSlice (Fα : unitaryGroup V ℂ) (w : V → ℝ) (S : Finset V) :
    ‖((locSqrtRowSlice Fα w S)ᴴ * locSqrtRowSlice Fα w S).pinv‖ =
      ‖(locSqrtRowSlice Fα w S).pinv‖ ^ 2 := by
  rw [pinv_conjTranspose_mul_self]
  simpa only [conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, sq] using
    Matrix.l2_opNorm_conjTranspose_mul_self ((locSqrtRowSlice Fα w S).pinv)ᴴ

/-- For ideal indicator weights `w = 1_F`, `‖locErrorCov Fα 1_F S‖ = ‖((T^α)^{1/2}_{S V})†‖ ^ 2`.
-/
theorem l2_opNorm_locErrorCov_indicator (Fα : unitaryGroup V ℂ) (F S : Finset V) :
    ‖locErrorCov Fα (fun i ↦ if i ∈ F then 1 else 0) S‖ =
      ‖(locSqrtRowSlice Fα (fun i ↦ if i ∈ F then 1 else 0) S).pinv‖ ^ 2 := by
  let w : V → ℝ := fun i ↦ if i ∈ F then 1 else 0
  have hw : ∀ i : V, 0 ≤ w i := fun i ↦ by by_cases hi : i ∈ F <;> simp [w, hi]
  let P : Matrix V V ℂ := spectralLimiting Fα F
  let C : Matrix S V ℂ := locSqrtRowSlice Fα w S
  have hsqrt : fracLocalizationSqrt Fα w = P := fracLocalizationSqrt_indicator Fα F
  have hPC : P * Cᴴ = Cᴴ := by
    calc P * Cᴴ = (P * P) * inclMatrix S := by
          simp only [C, locSqrtRowSlice_def, hsqrt, conjTranspose_mul,
            conjTranspose_conjTranspose, (isHermitian_spectralLimiting Fα F).eq, P,
            Matrix.mul_assoc]
      _ = Cᴴ := by
          simp only [P, spectralLimiting_mul_self, C, locSqrtRowSlice_def, hsqrt,
            conjTranspose_mul, conjTranspose_conjTranspose,
            (isHermitian_spectralLimiting Fα F).eq]
  have hPpinv : P * C.pinv = C.pinv := by
    rw [← conjTranspose_mul_pinv_self_mul_conjTranspose C, ← Matrix.mul_assoc, hPC]
  have hcov : locErrorCov Fα w S = C.pinv * (C.pinv)ᴴ := by
    rw [locErrorCov_def, locReconMatrix_eq_sqrt_mul_pinv Fα hw S, hsqrt, hPpinv]
  rw [hcov]
  simpa only [conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, sq] using
    Matrix.l2_opNorm_conjTranspose_mul_self C.pinvᴴ

/-- Spectral-below-trace bound `‖((T^α)^{1/2}_{S V})†‖ ≤ √(re tr(C† * (C†)ᴴ))`. -/
theorem l2_opNorm_pinv_locSqrtRowSlice_le_sqrt_trace (Fα : unitaryGroup V ℂ) (w : V → ℝ)
    (S : Finset V) :
    ‖(locSqrtRowSlice Fα w S).pinv‖ ≤
      Real.sqrt
        (RCLike.re ((locSqrtRowSlice Fα w S).pinv * ((locSqrtRowSlice Fα w S).pinv)ᴴ).trace) := by
  rw [← sum_norm_sq_eq_re_trace_mul_conjTranspose]
  exact (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul _).1

/-- For `∀ i, 0 ≤ w i`, `tr(((T^α)^{1/2}_{S V})† * (((T^α)^{1/2}_{S V})†)ᴴ) = tr((T^α_S)†)`. -/
theorem trace_pinv_locSqrtRowSlice_mul_conjTranspose (Fα : unitaryGroup V ℂ) {w : V → ℝ}
    (hw : ∀ i : V, 0 ≤ w i) (S : Finset V) :
    ((locSqrtRowSlice Fα w S).pinv * ((locSqrtRowSlice Fα w S).pinv)ᴴ).trace =
      ((submatrixSlice (fracLocalizationMatrix Fα w) S S).pinv).trace := by
  rw [Matrix.trace_mul_comm, ← pinv_mul_conjTranspose_self,
    locSqrtRowSlice_mul_conjTranspose Fα hw S]

/-- When `T^α_S` is invertible and `∀ i, 0 ≤ w i`,
`tr(((T^α)^{1/2}_{S V})† * (((T^α)^{1/2}_{S V})†)ᴴ) = tr((T^α_S)⁻¹)`. -/
theorem trace_pinv_locSqrtRowSlice_eq_trace_inv (Fα : unitaryGroup V ℂ) {w : V → ℝ}
    (hw : ∀ i : V, 0 ≤ w i) {S : Finset V}
    (hunit : IsUnit (submatrixSlice (fracLocalizationMatrix Fα w) S S)) :
    ((locSqrtRowSlice Fα w S).pinv * ((locSqrtRowSlice Fα w S).pinv)ᴴ).trace =
      ((submatrixSlice (fracLocalizationMatrix Fα w) S S)⁻¹).trace := by
  rw [trace_pinv_locSqrtRowSlice_mul_conjTranspose Fα hw S, hunit.pinv_eq_inv]

/-- For `∀ i, 0 ≤ w i`, `tr((T^α)^{1/2}_{S V} * ((T^α)^{1/2}_{S V})ᴴ) = tr(T^α_S)`. -/
theorem trace_locSqrtRowSlice_mul_conjTranspose (Fα : unitaryGroup V ℂ) {w : V → ℝ}
    (hw : ∀ i : V, 0 ≤ w i) (S : Finset V) :
    (locSqrtRowSlice Fα w S * (locSqrtRowSlice Fα w S)ᴴ).trace =
      (submatrixSlice (fracLocalizationMatrix Fα w) S S).trace := by
  rw [locSqrtRowSlice_mul_conjTranspose Fα hw S]

/-- For `∀ i, 0 ≤ w i`, `‖(T^α)^{1/2}_{S V}‖ ≤ √(re tr(T^α_S))`. -/
theorem l2_opNorm_locSqrtRowSlice_le_sqrt_trace (Fα : unitaryGroup V ℂ) {w : V → ℝ}
    (hw : ∀ i : V, 0 ≤ w i) (S : Finset V) :
    ‖locSqrtRowSlice Fα w S‖ ≤
      Real.sqrt (RCLike.re (submatrixSlice (fracLocalizationMatrix Fα w) S S).trace) := by
  rw [← trace_locSqrtRowSlice_mul_conjTranspose Fα hw S,
    ← sum_norm_sq_eq_re_trace_mul_conjTranspose]
  exact (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul _).1

/-- Spectral-band restriction `E_F = ((Fα)ᴴ * inclMatrix F)ᴴ * E * ((Fα)ᴴ * inclMatrix F)`. -/
def bandErrorCov (Fα : unitaryGroup V ℂ) (w : V → ℝ) (S F : Finset V) : Matrix F F ℂ :=
  ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)ᴴ * locErrorCov Fα w S *
    ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)

/-- Definitional expansion of `bandErrorCov`. -/
theorem bandErrorCov_def (Fα : unitaryGroup V ℂ) (w : V → ℝ) (S F : Finset V) :
    bandErrorCov Fα w S F =
      ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F)ᴴ * locErrorCov Fα w S *
        ((Fα : Matrix V V ℂ)ᴴ * inclMatrix F) := by rw [bandErrorCov]

/-- For any proper sampling subset (`S.card < Fintype.card V`), `det(locErrorCov Fα w S) = 0`. -/
theorem det_locErrorCov_eq_zero_of_card_lt (Fα : unitaryGroup V ℂ) (w : V → ℝ)
    {S : Finset V} (hS : S.card < Fintype.card V) :
    (locErrorCov Fα w S).det = 0 := by
  by_contra hne
  have hunit : IsUnit (locErrorCov Fα w S) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
  have hrank_eq : (locErrorCov Fα w S).rank = Fintype.card V :=
    (Matrix.rank_eq_card_iff_mulVec_injective _).mpr
      (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
  have hrank_le : (locErrorCov Fα w S).rank ≤ S.card := by
    rw [locErrorCov_def]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_coe S))
  omega

private lemma bandErrorCov_eq_inv_conjTranspose_mul_self {Fα : unitaryGroup V ℂ} {w : V → ℝ}
    {S F : Finset V} (hrec : PermitsPerfectRecovery Fα S F)
    (hw_pos : ∀ i ∈ F, 0 < w i) (hw_zero : ∀ i ∉ F, w i = 0) :
    bandErrorCov Fα w S F =
      ((submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)ᴴ *
        submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)⁻¹ := by
  let U : Matrix V F ℂ := (Fα : Matrix V V ℂ)ᴴ * inclMatrix F
  let A : Matrix S F ℂ := submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F
  have hFFh : (Fα : Matrix V V ℂ) * (Fα : Matrix V V ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Fα.2
  have hUU : Uᴴ * U = 1 := by
    calc Uᴴ * U = (inclMatrix F)ᴴ * ((Fα : Matrix V V ℂ) * (Fα : Matrix V V ℂ)ᴴ) *
          inclMatrix F := by
          simp only [U, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hFFh, Matrix.mul_one, inclMatrix_conjTranspose_mul_self]
  have hunit : IsUnit (Aᴴ * A) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr
      ((permitsPerfectRecovery_iff_injective_submatrixSlice Fα S F).mp hrec)
  calc bandErrorCov Fα w S F = (Uᴴ * U) * (A.pinv * (A.pinv)ᴴ) * (Uᴴ * U) := by
        rw [bandErrorCov_def, locErrorCov_def,
          locReconMatrix_eq_submatrixSlice_pinv hrec hw_pos hw_zero]
        simp only [U, A, conjTranspose_mul, Matrix.mul_assoc]
    _ = (Aᴴ * A)⁻¹ := by
        rw [hUU, Matrix.one_mul, Matrix.mul_one, ← pinv_conjTranspose_mul_self, hunit.pinv_eq_inv]

private lemma det_submatrixSlice_fracLocalizationMatrix {Fα : unitaryGroup V ℂ} {w : V → ℝ}
    {S F : Finset V} (hcard : S.card = F.card) (hw_zero : ∀ i ∉ F, w i = 0) :
    (submatrixSlice (fracLocalizationMatrix Fα w) S S).det =
      (∏ i ∈ F, (w i : ℂ)) *
        ((submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F)ᴴ *
          submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F).det := by
  let e : F ≃ S := Fintype.equivOfCardEq (by simp [hcard])
  let A : Matrix S F ℂ := submatrixSlice (Fα : Matrix V V ℂ)ᴴ S F
  let WF : Matrix F F ℂ := diagonal (fun i : F ↦ (w i.1 : ℂ))
  let A₀ : Matrix F F ℂ := A.submatrix e id
  have hTS_sub :
      Matrix.reindex e.symm e.symm (submatrixSlice (fracLocalizationMatrix Fα w) S S) =
        A₀ * WF * A₀ᴴ := by
    ext f₁ f₂
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      submatrixSlice_fracLocalizationMatrix_eq_band_factor S hw_zero]
    simp only [A, WF, A₀, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
  have hAA : Aᴴ * A = A₀ᴴ * A₀ := by
    ext f₁ f₂; simp only [A₀, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
    exact (e.sum_comp (fun s : S ↦ star (A s f₁) * A s f₂)).symm
  calc (submatrixSlice (fracLocalizationMatrix Fα w) S S).det
      = (Matrix.reindex e.symm e.symm (submatrixSlice (fracLocalizationMatrix Fα w) S S)).det :=
        (Matrix.det_reindex_self e.symm _).symm
    _ = (A₀ * WF * A₀ᴴ).det := congrArg Matrix.det hTS_sub
    _ = WF.det * (A₀ᴴ * A₀).det := by rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]; ring
    _ = (∏ i ∈ F, (w i : ℂ)) * (Aᴴ * A).det := by
        rw [hAA, Matrix.det_diagonal, Finset.prod_coe_sort F (fun i ↦ (w i : ℂ))]

/-- Under minimal sampling `S.card = F.card`, perfect recovery, and in-band supported positive
weights, `submatrixSlice (fracLocalizationMatrix Fα w) S S` is invertible. -/
theorem isUnit_submatrixSlice_fracLocalizationMatrix {Fα : unitaryGroup V ℂ} {w : V → ℝ}
    {S F : Finset V} (hcard : S.card = F.card) (hrec : PermitsPerfectRecovery Fα S F)
    (hw_pos : ∀ i ∈ F, 0 < w i) (hw_zero : ∀ i ∉ F, w i = 0) :
    IsUnit (submatrixSlice (fracLocalizationMatrix Fα w) S S) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_submatrixSlice_fracLocalizationMatrix hcard hw_zero]
  have hprod : (∏ i ∈ F, (w i : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ Complex.ofReal_ne_zero.mpr (hw_pos i hi).ne'
  have hinj := (permitsPerfectRecovery_iff_injective_submatrixSlice Fα S F).mp hrec
  exact mul_ne_zero hprod (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective _).mpr hinj)))

/-- Spectral-band determinant identity: under `S.card = F.card`, `PermitsPerfectRecovery Fα S F`,
`∀ i ∈ F, 0 < w i`, and `∀ i ∉ F, w i = 0`,
`det(bandErrorCov Fα w S F) = (∏ i ∈ F, w i) * det((T^α_S)⁻¹)`. -/
theorem det_bandErrorCov_eq {Fα : unitaryGroup V ℂ} {w : V → ℝ}
    {S F : Finset V} (hcard : S.card = F.card) (hrec : PermitsPerfectRecovery Fα S F)
    (hw_pos : ∀ i ∈ F, 0 < w i) (hw_zero : ∀ i ∉ F, w i = 0) :
    (bandErrorCov Fα w S F).det =
      (∏ i ∈ F, (w i : ℂ)) * ((submatrixSlice (fracLocalizationMatrix Fα w) S S)⁻¹).det := by
  have hprod : (∏ i ∈ F, (w i : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ Complex.ofReal_ne_zero.mpr (hw_pos i hi).ne'
  rw [bandErrorCov_eq_inv_conjTranspose_mul_self hrec hw_pos hw_zero, Matrix.det_nonsing_inv,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Ring.inverse_eq_inv,
    det_submatrixSlice_fracLocalizationMatrix hcard hw_zero, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ hprod, one_mul]

/-- Real-part form of the spectral-band determinant identity:
`re det(bandErrorCov Fα w S F) = (∏ i ∈ F, w i) * re det((T^α_S)⁻¹)`. -/
theorem re_det_bandErrorCov_eq {Fα : unitaryGroup V ℂ} {w : V → ℝ}
    {S F : Finset V} (hcard : S.card = F.card) (hrec : PermitsPerfectRecovery Fα S F)
    (hw_pos : ∀ i ∈ F, 0 < w i) (hw_zero : ∀ i ∉ F, w i = 0) :
    RCLike.re (bandErrorCov Fα w S F).det =
      (∏ i ∈ F, w i) *
        RCLike.re ((submatrixSlice (fracLocalizationMatrix Fα w) S S)⁻¹).det := by
  rw [det_bandErrorCov_eq hcard hrec hw_pos hw_zero, ← Complex.ofReal_prod]
  exact RCLike.re_ofReal_mul _ _

end SpectralTraceAndDeterminant

/-! ### 5. Joint Non-Vacuity Witness and Out-of-Band Weight Counterexample -/

section WitnessAndCounterexample

open scoped Matrix.Norms.L2Operator

/-- Concrete `Fin 2` unitary transform witnessing joint satisfiability of minimal-cardinality
perfect recovery, exact localization reconstruction, vanishing full-space `det E`, and nonzero
spectral-band `det E_F`, while demonstrating that strictly positive out-of-band weights (`w' > 0`
everywhere) break exact reconstruction of bandlimited signals. -/
theorem fin_two_localization_witness_and_out_of_band_counterexample :
    ∃ (Fα : unitaryGroup (Fin 2) ℂ) (S F : Finset (Fin 2)) (w w' : Fin 2 → ℝ)
      (x : EuclideanSpace ℂ (Fin 2)),
      S.card = F.card ∧ S.card < Fintype.card (Fin 2) ∧ PermitsPerfectRecovery Fα S F ∧
      (∀ i ∈ F, 0 < w i) ∧ (∀ i ∉ F, w i = 0) ∧ x ≠ 0 ∧ IsFracBandlimited Fα F x ∧
      (locReconFull Fα w S).toEuclideanLin ((vertexLimiting S).toEuclideanLin x) = x ∧
      (locErrorCov Fα w S).det = 0 ∧ (bandErrorCov Fα w S F).det ≠ 0 ∧ (∀ i : Fin 2, 0 < w' i) ∧
      (locReconFull Fα w' S).toEuclideanLin ((vertexLimiting S).toEuclideanLin x) ≠ x := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := !![(3 / 5 : ℂ), 4 / 5; 4 / 5, -3 / 5]
  have hU_mem : U ∈ unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose, map_ofNat] <;>
      norm_num
  let Fα : unitaryGroup (Fin 2) ℂ := ⟨U, hU_mem⟩
  let S : Finset (Fin 2) := {0}
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℂ), 4 / 5]
  have hlt : S.card < Fintype.card (Fin 2) := by decide
  have hrec : PermitsPerfectRecovery Fα S S := by
    rw [permitsPerfectRecovery_iff_injective_submatrixSlice]; intro a b hab; ext f
    let s0 : S := ⟨0, Finset.mem_singleton_self 0⟩
    rw [Subsingleton.elim f s0]
    have h0 := congrFun hab s0
    simp only [Matrix.mulVec, dotProduct] at h0
    rw [Finset.sum_eq_single s0 (fun g _ hg ↦ (hg (Subsingleton.elim g s0)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single s0 (fun g _ hg ↦ (hg (Subsingleton.elim g s0)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)] at h0
    exact mul_left_cancel₀ (by simp [s0, Fα, U]) h0
  have hw_pos : ∀ i ∈ S, 0 < (![2, 0] : Fin 2 → ℝ) i := fun i hi ↦ by
    rw [Finset.mem_singleton.mp hi]; norm_num
  have hw_zero : ∀ i ∉ S, (![2, 0] : Fin 2 → ℝ) i = 0 := fun i hi ↦ by
    fin_cases i
    · exact (hi (Finset.mem_singleton_self 0)).elim
    · rfl
  have hx_ne : x ≠ 0 := fun h ↦ by
    have h1 := congrFun (congrArg WithLp.ofLp h) 1; norm_num [x] at h1
  have hx_bl : IsFracBandlimited Fα S x := by
    rw [isFracBandlimited_iff_spectrum_support]; intro k hk; fin_cases k
    · exact (hk (Finset.mem_singleton_self 0)).elim
    · simp [Fα, U, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hband_ne : (bandErrorCov Fα ![2, 0] S S).det ≠ 0 := by
    rw [bandErrorCov_eq_inv_conjTranspose_mul_self hrec hw_pos hw_zero, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv]
    exact inv_ne_zero (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective _).mpr
        ((permitsPerfectRecovery_iff_injective_submatrixSlice Fα S S).mp hrec))))
  have hT_one : fracLocalizationMatrix Fα ![1, 1] = 1 := by
    have hdiag : diagonal (fun i : Fin 2 ↦ ((![1, 1] : Fin 2 → ℝ) i : ℂ)) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [fracLocalizationMatrix_def, hdiag, Matrix.mul_one]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Fα.2
  have hsub_one : submatrixSlice (1 : Matrix (Fin 2) (Fin 2) ℂ) S S = 1 := by
    ext r c; rw [Subsingleton.elim r c]; simp
  have hfail :
      (locReconFull Fα ![1, 1] S).toEuclideanLin ((vertexLimiting S).toEuclideanLin x) ≠ x := by
    intro heq
    have hfull : locReconFull Fα ![1, 1] S = vertexLimiting S := by
      rw [locReconFull_def, locReconMatrix_def, hT_one, hsub_one, Matrix.pinv_one, Matrix.one_mul,
        Matrix.mul_one, ← vertexLimiting_eq_inclMatrix_mul_conjTranspose]
    have h1 := congrFun (congrArg WithLp.ofLp heq) 1
    rw [reconstruct_sampled_eq, hfull, vertexLimiting_mul_self] at h1
    change (vertexLimiting S *ᵥ x.ofLp) 1 = x.ofLp 1 at h1
    rw [vertexLimiting_def, mulVec_diagonal] at h1
    simp [S, x] at h1; norm_num at h1
  exact ⟨Fα, S, S, ![2, 0], ![1, 1], x, rfl, hlt, hrec, hw_pos, hw_zero, hx_ne, hx_bl,
    (thm3_localization_reconstruct_eq hrec hw_pos hw_zero hx_bl).1,
    det_locErrorCov_eq_zero_of_card_lt Fα ![2, 0] hlt, hband_ne,
    fun i ↦ by fin_cases i <;> norm_num, hfail⟩

end WitnessAndCounterexample

end Papers.arxiv_2605_26180
