module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Single-Shot and Few-Shot
   Decoding via Stabilizer Redundancy in Bivariate Bicycle Codes", arXiv:2601.01137 (v1),
   https://arxiv.org/abs/2601.01137. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01137.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Classical Syndrome Codes of Binary CSS Codes

This module formalizes the Section II-A results (Definition 1 and Lemma 1) on left-nullspace
basis matrices and classical X- and Z-syndrome codes for binary CSS quantum error-correcting
codes on the canonical `QuantumCoding.CSSCode` carrier.

## Main declarations

* `Papers.arxiv_2601_01137.finrank_range_mulVecLin`,
  `Papers.arxiv_2601_01137.finrank_ker_vecMulLinear`: column-space and left-nullspace
  dimensions of binary matrices.
* `Papers.arxiv_2601_01137.exists_isLeftNullspaceBasis`: existence of a full-row-rank
  left-nullspace basis matrix `R` with `m - H.rank` rows.
* `Papers.arxiv_2601_01137.syndromeCodeX_def`,
  `Papers.arxiv_2601_01137.mem_syndromeCodeX_iff`,
  `Papers.arxiv_2601_01137.syndromeCodeZ_def`,
  `Papers.arxiv_2601_01137.mem_syndromeCodeZ_iff`: kernel and membership characterizations of
  the classical X- and Z-syndrome codes (Definition 1).
* `Papers.arxiv_2601_01137.syndromeCodeX_eq_range`,
  `Papers.arxiv_2601_01137.finrank_syndromeCodeX`,
  `Papers.arxiv_2601_01137.syndromeCodeZ_eq_range`,
  `Papers.arxiv_2601_01137.finrank_syndromeCodeZ`,
  `Papers.arxiv_2601_01137.redundancyX_eq_rows`,
  `Papers.arxiv_2601_01137.redundancyZ_eq_rows`: basic properties of syndrome codes
  (Lemma 1, `lem:syndrome-basic`).
* `Papers.arxiv_2601_01137.zSyndrome_mem_syndromeCodeX`,
  `Papers.arxiv_2601_01137.xSyndrome_mem_syndromeCodeZ`: noiseless syndromes lie in their
  respective classical syndrome codes.

## Source correspondence

* Section II-A (`Single-Shot_Decoding_from_Stabilizer_Redundancy_in_Bivariate_Bicycle_Codes5.tex`,
  lines 108–170): Definition 1 (Syndrome codes) and Lemma 1 (`lem:syndrome-basic`).
* Target preprint: `arXiv:2601.01137v1`.

## Formalization notes

None in Section II-A itself; see `Papers/arxiv_2601_01137/README.md` (`## Formalization Notes`)
for source divergences in Sections III-A, IV-A, IV-B, and V.
-/

public section

namespace Papers.arxiv_2601_01137

open QuantumCoding TauCeti
open scoped Matrix

private lemma vecMul_eq_transpose_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (u : Fin m → ZMod 2) : u ᵥ* A = Aᵀ *ᵥ u := by
  ext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

private lemma range_mulVecLin_eq_transpose_generatedBy {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    LinearMap.range H.mulVecLin = Hᵀ.generatedBy := by
  rw [Matrix.generatedBy_def]
  ext y
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.vecMulLinear_apply]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x, by simpa using vecMul_eq_transpose_mulVec Hᵀ x⟩
  · rintro ⟨x, rfl⟩; exact ⟨x, by simpa using (vecMul_eq_transpose_mulVec Hᵀ x).symm⟩

/-- The dimension of the column space `LinearMap.range H.mulVecLin` equals `H.rank`. -/
theorem finrank_range_mulVecLin {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.range H.mulVecLin) = H.rank := by
  rw [range_mulVecLin_eq_transpose_generatedBy, Matrix.finrank_generatedBy, Matrix.rank_transpose]

/-- The dimension of the left nullspace `LinearMap.ker H.vecMulLinear` equals `m - H.rank`. -/
theorem finrank_ker_vecMulLinear {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.ker H.vecMulLinear) = m - H.rank := by
  have hrk : Module.finrank (ZMod 2) (LinearMap.range H.vecMulLinear) = H.rank := by
    rw [← Matrix.generatedBy_def, Matrix.finrank_generatedBy]
  have hsum := LinearMap.finrank_range_add_finrank_ker H.vecMulLinear
  rw [Module.finrank_pi, Fintype.card_fin] at hsum
  omega

/-- Every `m × n` binary matrix admits a full-row-rank left-nullspace basis matrix `R` with
`m - H.rank` rows. -/
theorem exists_isLeftNullspaceBasis {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∃ R : Matrix (Fin (m - H.rank)) (Fin m) (ZMod 2), IsLeftNullspaceBasis H R := by
  set K : Submodule (ZMod 2) (Fin m → ZMod 2) := LinearMap.ker H.vecMulLinear
  have hdim : Module.finrank (ZMod 2) K = m - H.rank := finrank_ker_vecMulLinear H
  let b : Module.Basis (Fin (m - H.rank)) (ZMod 2) K :=
    (Module.finBasis (ZMod 2) K).reindex (finCongr hdim)
  let R : Matrix (Fin (m - H.rank)) (Fin m) (ZMod 2) :=
    Matrix.of fun i j ↦ (b i : Fin m → ZMod 2) j
  have hrow : ∀ i : Fin (m - H.rank), R.row i = (b i : Fin m → ZMod 2) := by
    intro i
    ext j
    rfl
  have hRH : R * H = 0 := by
    ext i j
    have hmem : (b i : Fin m → ZMod 2) ∈ K := (b i).2
    rw [LinearMap.mem_ker] at hmem
    exact congrFun hmem j
  have hli : LinearIndependent (ZMod 2) R.row := by
    have hli_b :
        LinearIndependent (ZMod 2) (fun i : Fin (m - H.rank) ↦ (b i : Fin m → ZMod 2)) :=
      b.linearIndependent.map' K.subtype (Submodule.ker_subtype K)
    simpa [funext hrow] using hli_b
  have hrange : LinearMap.range R.vecMulLinear = K := by
    rw [← Matrix.generatedBy_def, Matrix.generatedBy_eq_span_rows]
    have hset : Set.range R.row = (K.subtype '' Set.range b) := by
      ext x
      simp [hrow]
    rw [hset, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  exact ⟨R, hRH, hli, hrange⟩

/-- Defining equation for `syndromeCodeX`. -/
theorem syndromeCodeX_def {mX mZ n rX : ℕ} (C : CSSCode (Fin n) (Fin mX) (Fin mZ))
    (RX : Matrix (Fin rX) (Fin mX) (ZMod 2)) :
    syndromeCodeX C RX = LinearMap.ker RX.mulVecLin :=
  Matrix.checkedBy_def RX

/-- Membership characterization of `syndromeCodeX`. -/
@[simp, grind =]
theorem mem_syndromeCodeX_iff {mX mZ n rX : ℕ} {C : CSSCode (Fin n) (Fin mX) (Fin mZ)}
    {RX : Matrix (Fin rX) (Fin mX) (ZMod 2)} {s : Fin mX → ZMod 2} :
    s ∈ syndromeCodeX C RX ↔ RX *ᵥ s = 0 :=
  Matrix.mem_checkedBy_iff

/-- Defining equation for `syndromeCodeZ`. -/
theorem syndromeCodeZ_def {mX mZ n rZ : ℕ} (C : CSSCode (Fin n) (Fin mX) (Fin mZ))
    (RZ : Matrix (Fin rZ) (Fin mZ) (ZMod 2)) :
    syndromeCodeZ C RZ = LinearMap.ker RZ.mulVecLin :=
  Matrix.checkedBy_def RZ

/-- Membership characterization of `syndromeCodeZ`. -/
@[simp, grind =]
theorem mem_syndromeCodeZ_iff {mX mZ n rZ : ℕ} {C : CSSCode (Fin n) (Fin mX) (Fin mZ)}
    {RZ : Matrix (Fin rZ) (Fin mZ) (ZMod 2)} {s : Fin mZ → ZMod 2} :
    s ∈ syndromeCodeZ C RZ ↔ RZ *ᵥ s = 0 :=
  Matrix.mem_checkedBy_iff

private theorem checkedBy_eq_range_mulVec_of_isLeftNullspaceBasis {m n r : ℕ}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} {R : Matrix (Fin r) (Fin m) (ZMod 2)}
    (hR : IsLeftNullspaceBasis H R) :
    R.checkedBy = LinearMap.range H.mulVecLin := by
  rcases hR with ⟨hRH, _, hrange⟩
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [Matrix.checkedBy_def]
    rintro _ ⟨e, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      hRH, Matrix.zero_mulVec]
  · rw [Matrix.finrank_checkedBy, Fintype.card_fin]
    have hR_rank : R.rank = m - H.rank := by
      rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_def, hrange, finrank_ker_vecMulLinear]
    have hH_rank : Module.finrank (ZMod 2) (LinearMap.range H.mulVecLin) = H.rank :=
      finrank_range_mulVecLin H
    have hle : H.rank ≤ m := by
      simpa using H.rank_le_card_height
    omega

/-- **Lemma 1 (1a)**: for any CSS code and any left-nullspace basis matrix `RX`, the X-syndrome
code coincides with the column space `LinearMap.range C.hX.mulVecLin`. -/
theorem syndromeCodeX_eq_range {mX mZ n rX : ℕ} {C : CSSCode (Fin n) (Fin mX) (Fin mZ)}
    {RX : Matrix (Fin rX) (Fin mX) (ZMod 2)} (hRX : IsLeftNullspaceBasis C.hX RX) :
    syndromeCodeX C RX = LinearMap.range C.hX.mulVecLin :=
  checkedBy_eq_range_mulVec_of_isLeftNullspaceBasis hRX

/-- **Lemma 1 (1b)**: the dimension of `syndromeCodeX C RX` equals `rank(C.hX)`. -/
theorem finrank_syndromeCodeX {mX mZ n rX : ℕ} {C : CSSCode (Fin n) (Fin mX) (Fin mZ)}
    {RX : Matrix (Fin rX) (Fin mX) (ZMod 2)} (hRX : IsLeftNullspaceBasis C.hX RX) :
    Module.finrank (ZMod 2) (syndromeCodeX C RX) = C.hX.rank := by
  rw [syndromeCodeX_eq_range hRX, finrank_range_mulVecLin]

/-- **Lemma 1 (1c)**: for any CSS code and any left-nullspace basis matrix `RZ`, the Z-syndrome
code coincides with `LinearMap.range C.hZ.mulVecLin`. -/
theorem syndromeCodeZ_eq_range {mX mZ n rZ : ℕ} {C : CSSCode (Fin n) (Fin mX) (Fin mZ)}
    {RZ : Matrix (Fin rZ) (Fin mZ) (ZMod 2)} (hRZ : IsLeftNullspaceBasis C.hZ RZ) :
    syndromeCodeZ C RZ = LinearMap.range C.hZ.mulVecLin :=
  checkedBy_eq_range_mulVec_of_isLeftNullspaceBasis hRZ

/-- **Lemma 1 (1d)**: the dimension of `syndromeCodeZ C RZ` equals `rank(C.hZ)`. -/
theorem finrank_syndromeCodeZ {mX mZ n rZ : ℕ} {C : CSSCode (Fin n) (Fin mX) (Fin mZ)}
    {RZ : Matrix (Fin rZ) (Fin mZ) (ZMod 2)} (hRZ : IsLeftNullspaceBasis C.hZ RZ) :
    Module.finrank (ZMod 2) (syndromeCodeZ C RZ) = C.hZ.rank := by
  rw [syndromeCodeZ_eq_range hRZ, finrank_range_mulVecLin]

/-- **Lemma 1 (2a)**: the number of independent X-stabilizer relations `rX = mX - rank(C.hX)`
equals the row count `rX` of any left-nullspace basis matrix `RX`. -/
theorem redundancyX_eq_rows {mX mZ n rX : ℕ} {C : CSSCode (Fin n) (Fin mX) (Fin mZ)}
    {RX : Matrix (Fin rX) (Fin mX) (ZMod 2)} (hRX : IsLeftNullspaceBasis C.hX RX) :
    redundancyX C = rX := by
  rcases hRX with ⟨_, hli, hrange⟩
  have hcard :
      Fintype.card (Fin rX) = Module.finrank (ZMod 2) (LinearMap.range RX.vecMulLinear) := by
    rw [← Matrix.generatedBy_def, Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hli]
  rw [Fintype.card_fin, hrange, finrank_ker_vecMulLinear] at hcard
  rw [redundancyX_def, Fintype.card_fin]
  exact hcard.symm

/-- **Lemma 1 (2b)**: the number of independent Z-stabilizer relations `rZ = mZ - rank(C.hZ)`
equals the row count `rZ` of any left-nullspace basis matrix `RZ`. -/
theorem redundancyZ_eq_rows {mX mZ n rZ : ℕ} {C : CSSCode (Fin n) (Fin mX) (Fin mZ)}
    {RZ : Matrix (Fin rZ) (Fin mZ) (ZMod 2)} (hRZ : IsLeftNullspaceBasis C.hZ RZ) :
    redundancyZ C = rZ := by
  rcases hRZ with ⟨_, hli, hrange⟩
  have hcard :
      Fintype.card (Fin rZ) = Module.finrank (ZMod 2) (LinearMap.range RZ.vecMulLinear) := by
    rw [← Matrix.generatedBy_def, Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hli]
  rw [Fintype.card_fin, hrange, finrank_ker_vecMulLinear] at hcard
  rw [redundancyZ_def, Fintype.card_fin]
  exact hcard.symm

/-- Every ideal Z-error syndrome `C.zSyndrome eZ = C.hX *ᵥ eZ` belongs to
`syndromeCodeX C RX`. -/
theorem zSyndrome_mem_syndromeCodeX {mX mZ n rX : ℕ} {C : CSSCode (Fin n) (Fin mX) (Fin mZ)}
    {RX : Matrix (Fin rX) (Fin mX) (ZMod 2)} (hRX : IsLeftNullspaceBasis C.hX RX)
    (eZ : Fin n → ZMod 2) :
    C.zSyndrome eZ ∈ syndromeCodeX C RX := by
  rw [syndromeCodeX_eq_range hRX]
  exact ⟨eZ, (C.zSyndrome_def eZ).symm⟩

/-- Every ideal X-error syndrome `C.xSyndrome eX = C.hZ *ᵥ eX` belongs to
`syndromeCodeZ C RZ`. -/
theorem xSyndrome_mem_syndromeCodeZ {mX mZ n rZ : ℕ} {C : CSSCode (Fin n) (Fin mX) (Fin mZ)}
    {RZ : Matrix (Fin rZ) (Fin mZ) (ZMod 2)} (hRZ : IsLeftNullspaceBasis C.hZ RZ)
    (eX : Fin n → ZMod 2) :
    C.xSyndrome eX ∈ syndromeCodeZ C RZ := by
  rw [syndromeCodeZ_eq_range hRZ]
  exact ⟨eX, (C.xSyndrome_def eX).symm⟩

end Papers.arxiv_2601_01137
