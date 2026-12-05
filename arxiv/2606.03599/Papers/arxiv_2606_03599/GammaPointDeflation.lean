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

public import Papers.arxiv_2606_03599.GammaNullspace
public import Papers.arxiv_2606_03599.ShiftInvertDeflation

/-!
# Full-Space and Sectorwise Gamma-Point Spectral Deflation

Formalization of the rank-`12` full-space and rank-`3` sectorwise Gamma-point spectral deflation
operators `fullGammaDeflatedStiffMat` and `sectorGammaDeflatedStiffMat`, their two-sided spectral
equivalence away from `{0, d₀}`, positive definiteness, and existence of `M`-orthonormal deflation
bases on positive even 3D grids.

## Main declarations

- `Papers.arxiv_2606_03599.fullGammaDeflatedStiffMat`,
  `Papers.arxiv_2606_03599.fullGammaDeflatedStiffMat_mulVec_of_mem_gammaNullspace`,
  `Papers.arxiv_2606_03599.fullGammaDeflatedStiffMat_eigenpair_ne`,
  `Papers.arxiv_2606_03599.fullGammaDeflatedStiffMat_eigenpair_iff_ne_zero_ne`,
  `Papers.arxiv_2606_03599.posDef_fullGammaDeflatedStiffMat`,
  `Papers.arxiv_2606_03599.posDef_fullGammaDeflatedStiffMat_shifted`,
  `Papers.arxiv_2606_03599.exists_fullGammaDeflatedStiffMat_posDef`.
- `Papers.arxiv_2606_03599.sectorGammaDeflatedStiffMat`,
  `Papers.arxiv_2606_03599.sectorGammaDeflatedStiffMat_mulVec_of_mem_range`,
  `Papers.arxiv_2606_03599.sectorGammaDeflatedStiffMat_eigenpair_ne`,
  `Papers.arxiv_2606_03599.sectorGammaDeflatedStiffMat_eigenpair_iff_ne_zero_ne`,
  `Papers.arxiv_2606_03599.posDef_sectorGammaDeflatedStiffMat`,
  `Papers.arxiv_2606_03599.posDef_sectorGammaDeflatedStiffMat_shifted`,
  `Papers.arxiv_2606_03599.exists_sectorGammaDeflatedStiffMat_posDef`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Section 6.2
  (`\label{eq:gamma_deflation_full_main}`–`\label{eq:gamma_deflation_sector_main}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex
open scoped ComplexOrder

section Deflation

/-- Full-space Gamma-point deflated stiffness matrix `A_{Γ, def} = A_h(0) + d₀ M_h Q₀ Q₀ᴴ M_h`. -/
noncomputable def fullGammaDeflatedStiffMat (n₁ n₂ n₃ : ℕ) (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    (h : Fin 3 → ℝ) (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ)
    (M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ)
    (Q₀ : Matrix (VelIdx n₁ n₂ n₃) (Fin 12) ℂ) (d₀ : ℝ) :
    Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ :=
  deflatedStiffMat (discreteStiffMat n₁ n₂ n₃ A_lat h 0 C_h) M_h Q₀ d₀
/-- Definitional unfolding of `fullGammaDeflatedStiffMat`. -/
lemma fullGammaDeflatedStiffMat_def (n₁ n₂ n₃ : ℕ) (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    (h : Fin 3 → ℝ) (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ)
    (M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ)
    (Q₀ : Matrix (VelIdx n₁ n₂ n₃) (Fin 12) ℂ) (d₀ : ℝ) :
    fullGammaDeflatedStiffMat n₁ n₂ n₃ A_lat h C_h M_h Q₀ d₀ =
      deflatedStiffMat (discreteStiffMat n₁ n₂ n₃ A_lat h 0 C_h) M_h Q₀ d₀ := by rfl

private lemma fullGamma_mul_eq_zero {n₁ n₂ n₃ : ℕ} (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃)
    (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃) {A_lat : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsUnit A_lat) {h : Fin 3 → ℝ} (hh : ∀ s, 0 < h s)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : C_h.PosDef)
    {Q₀ : Matrix (VelIdx n₁ n₂ n₃) (Fin 12) ℂ}
    (hQ_range : LinearMap.range Q₀.mulVecLin = gammaNullspace n₁ n₂ n₃) :
    discreteStiffMat n₁ n₂ n₃ A_lat h 0 C_h * Q₀ = 0 :=
  mul_eq_zero_of_range_le_ker (hQ_range.trans (ker_discreteStiffMat_eq_gammaNullspace n₁ n₂ n₃
    hn₁ hn₂ hn₃ hn₁_pos hn₂_pos hn₃_pos A_lat hA h hh hC).symm).le

/-- On `gammaNullspace`, `fullGammaDeflatedStiffMat` sends every mode `v` to `d₀ • (M_h *ᵥ v)`. -/
theorem fullGammaDeflatedStiffMat_mulVec_of_mem_gammaNullspace (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁)
    (hn₂ : Even n₂) (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A_lat) (h : Fin 3 → ℝ) (hh : ∀ s, 0 < h s)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : C_h.PosDef)
    {M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ}
    {Q₀ : Matrix (VelIdx n₁ n₂ n₃) (Fin 12) ℂ} (d₀ : ℝ) (hQMQ : Q₀ᴴ * M_h * Q₀ = 1)
    (hQ_range : LinearMap.range Q₀.mulVecLin = gammaNullspace n₁ n₂ n₃)
    {v : VelIdx n₁ n₂ n₃ → ℂ} (hv : v ∈ gammaNullspace n₁ n₂ n₃) :
    fullGammaDeflatedStiffMat n₁ n₂ n₃ A_lat h C_h M_h Q₀ d₀ *ᵥ v = (d₀ : ℂ) • (M_h *ᵥ v) :=
  fullGammaDeflatedStiffMat_def n₁ n₂ n₃ A_lat h C_h M_h Q₀ d₀ ▸
    deflatedStiffMat_mulVec_of_mem_range d₀
      (fullGamma_mul_eq_zero hn₁ hn₂ hn₃ hn₁_pos hn₂_pos hn₃_pos hA hh hC hQ_range)
      hQMQ (hQ_range ▸ hv)

/-- Generalized eigenpairs `(lam, v)` of `fullGammaDeflatedStiffMat` with `lam ≠ d₀` are
`M_h`-orthogonal to `Q₀` and are eigenpairs of the original Gamma-point problem. -/
theorem fullGammaDeflatedStiffMat_eigenpair_ne (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A_lat) (h : Fin 3 → ℝ) (hh : ∀ s, 0 < h s)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : C_h.PosDef)
    {M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ}
    {Q₀ : Matrix (VelIdx n₁ n₂ n₃) (Fin 12) ℂ} (d₀ : ℝ) (hQMQ : Q₀ᴴ * M_h * Q₀ = 1)
    (hQ_range : LinearMap.range Q₀.mulVecLin = gammaNullspace n₁ n₂ n₃) {lam : ℂ}
    {v : VelIdx n₁ n₂ n₃ → ℂ} (hlam : lam ≠ (d₀ : ℂ)) (hv : IsGeneralizedEigenpair
      (fullGammaDeflatedStiffMat n₁ n₂ n₃ A_lat h C_h M_h Q₀ d₀) M_h lam v) :
    Q₀ᴴ *ᵥ (M_h *ᵥ v) = 0 ∧
      IsGeneralizedEigenpair (discreteStiffMat n₁ n₂ n₃ A_lat h 0 C_h) M_h lam v :=
  isGeneralizedEigenpair_deflatedStiffMat_ne
    (isHermitian_discreteStiffMat n₁ n₂ n₃ A_lat h 0 hC.isHermitian) d₀
    (fullGamma_mul_eq_zero hn₁ hn₂ hn₃ hn₁_pos hn₂_pos hn₃_pos hA hh hC hQ_range) hQMQ hlam
    (fullGammaDeflatedStiffMat_def n₁ n₂ n₃ A_lat h C_h M_h Q₀ d₀ ▸ hv)

/-- Full-space two-sided spectral preservation for `lam ≠ 0` and `lam ≠ d₀`. -/
theorem fullGammaDeflatedStiffMat_eigenpair_iff_ne_zero_ne (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁)
    (hn₂ : Even n₂) (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A_lat) (h : Fin 3 → ℝ) (hh : ∀ s, 0 < h s)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : C_h.PosDef)
    {M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ}
    {Q₀ : Matrix (VelIdx n₁ n₂ n₃) (Fin 12) ℂ} (d₀ : ℝ) (hQMQ : Q₀ᴴ * M_h * Q₀ = 1)
    (hQ_range : LinearMap.range Q₀.mulVecLin = gammaNullspace n₁ n₂ n₃) {lam : ℂ}
    {v : VelIdx n₁ n₂ n₃ → ℂ} (hlam0 : lam ≠ 0) (hlamd : lam ≠ (d₀ : ℂ)) :
    IsGeneralizedEigenpair (fullGammaDeflatedStiffMat n₁ n₂ n₃ A_lat h C_h M_h Q₀ d₀) M_h lam v ↔
      IsGeneralizedEigenpair (discreteStiffMat n₁ n₂ n₃ A_lat h 0 C_h) M_h lam v :=
  fullGammaDeflatedStiffMat_def n₁ n₂ n₃ A_lat h C_h M_h Q₀ d₀ ▸
    isGeneralizedEigenpair_deflatedStiffMat_iff_of_ne_zero_ne
      (isHermitian_discreteStiffMat n₁ n₂ n₃ A_lat h 0 hC.isHermitian) d₀
      (fullGamma_mul_eq_zero hn₁ hn₂ hn₃ hn₁_pos hn₂_pos hn₃_pos hA hh hC hQ_range)
      hQMQ hlam0 hlamd

/-- On positive even grids with `C_h.PosDef`, `M_h.PosDef`, `d₀ > 0`, and an `M_h`-orthonormal
basis `Q₀` of `gammaNullspace`, `fullGammaDeflatedStiffMat` is positive definite. -/
theorem posDef_fullGammaDeflatedStiffMat (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A_lat) (h : Fin 3 → ℝ) (hh : ∀ s, 0 < h s)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : C_h.PosDef)
    {M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ} (hM : M_h.PosDef)
    {Q₀ : Matrix (VelIdx n₁ n₂ n₃) (Fin 12) ℂ} {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hQMQ : Q₀ᴴ * M_h * Q₀ = 1)
    (hQ_range : LinearMap.range Q₀.mulVecLin = gammaNullspace n₁ n₂ n₃) :
    (fullGammaDeflatedStiffMat n₁ n₂ n₃ A_lat h C_h M_h Q₀ d₀).PosDef := by
  rw [fullGammaDeflatedStiffMat_def]
  exact posDef_deflatedStiffMat (posSemidef_discreteStiffMat n₁ n₂ n₃ A_lat h 0 hC.posSemidef) hM
    hd₀ hQMQ ((ker_discreteStiffMat_eq_gammaNullspace n₁ n₂ n₃ hn₁ hn₂ hn₃ hn₁_pos hn₂_pos hn₃_pos
      A_lat hA h hh hC).trans hQ_range.symm)

/-- The shifted full-space deflated operator `A_{Γ, def} + δ M_h` is positive definite. -/
theorem posDef_fullGammaDeflatedStiffMat_shifted (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A_lat) (h : Fin 3 → ℝ) (hh : ∀ s, 0 < h s)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : C_h.PosDef)
    {M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ} (hM : M_h.PosDef)
    {Q₀ : Matrix (VelIdx n₁ n₂ n₃) (Fin 12) ℂ} {d₀ δ : ℝ} (hd₀ : 0 < d₀) (hδ : 0 < δ)
    (hQMQ : Q₀ᴴ * M_h * Q₀ = 1)
    (hQ_range : LinearMap.range Q₀.mulVecLin = gammaNullspace n₁ n₂ n₃) :
    (shiftedStiffMat (fullGammaDeflatedStiffMat n₁ n₂ n₃ A_lat h C_h M_h Q₀ d₀) M_h δ).PosDef :=
  posDef_shiftedStiffMat (posDef_fullGammaDeflatedStiffMat n₁ n₂ n₃ hn₁ hn₂ hn₃ hn₁_pos hn₂_pos
    hn₃_pos A_lat hA h hh hC hM hd₀ hQMQ hQ_range).posSemidef hM hδ

/-- Existence of an `M_h`-orthonormal `12`-column basis `Q₀` of `gammaNullspace` yielding a
positive-definite `fullGammaDeflatedStiffMat`. -/
theorem exists_fullGammaDeflatedStiffMat_posDef (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A_lat) (h : Fin 3 → ℝ) (hh : ∀ s, 0 < h s)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : C_h.PosDef)
    {M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ} (hM : M_h.PosDef) {d₀ : ℝ}
    (hd₀ : 0 < d₀) : ∃ Q₀ : Matrix (VelIdx n₁ n₂ n₃) (Fin 12) ℂ,
      Q₀ᴴ * M_h * Q₀ = 1 ∧ LinearMap.range Q₀.mulVecLin = gammaNullspace n₁ n₂ n₃ ∧
      (fullGammaDeflatedStiffMat n₁ n₂ n₃ A_lat h C_h M_h Q₀ d₀).PosDef := by
  rcases exists_orthonormalBasis_matrix_of_posDef hM (gammaNullspace n₁ n₂ n₃)
    (finrank_gammaNullspace_eq_twelve n₁ n₂ n₃ hn₁ hn₂ hn₃ hn₁_pos hn₂_pos hn₃_pos) with
    ⟨Q₀, hQMQ, hQ_range⟩
  exact ⟨Q₀, hQMQ, hQ_range, posDef_fullGammaDeflatedStiffMat n₁ n₂ n₃ hn₁ hn₂ hn₃ hn₁_pos
    hn₂_pos hn₃_pos A_lat hA h hh hC hM hd₀ hQMQ hQ_range⟩

/-- Sector Gamma-point deflated stiffness matrix
`A_{σ, Γ, def} = A_{σ,h}(0) + d₀ M_{σ,h} Q_{0,σ} Q_{0,σ}ᴴ M_{σ,h}`. -/
noncomputable def sectorGammaDeflatedStiffMat (n₁ n₂ n₃ : ℕ) {κ : Type*} [Fintype κ]
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h : Fin 3 → ℝ)
    (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ)
    (M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ)
    (Qσ : Matrix (VelIdx n₁ n₂ n₃) κ ℂ) (Q₀σ : Matrix κ (Fin 3) ℂ) (d₀ : ℝ) : Matrix κ κ ℂ :=
  deflatedStiffMat (reducedBlockMat (discreteStiffMat n₁ n₂ n₃ A_lat h 0 C_h) Qσ)
    (reducedBlockMat M_h Qσ) Q₀σ d₀
/-- Definitional unfolding of `sectorGammaDeflatedStiffMat`. -/
lemma sectorGammaDeflatedStiffMat_def (n₁ n₂ n₃ : ℕ) {κ : Type*} [Fintype κ]
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h : Fin 3 → ℝ)
    (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ)
    (M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ)
    (Qσ : Matrix (VelIdx n₁ n₂ n₃) κ ℂ) (Q₀σ : Matrix κ (Fin 3) ℂ) (d₀ : ℝ) :
    sectorGammaDeflatedStiffMat n₁ n₂ n₃ A_lat h C_h M_h Qσ Q₀σ d₀ = deflatedStiffMat
      (reducedBlockMat (discreteStiffMat n₁ n₂ n₃ A_lat h 0 C_h) Qσ)
      (reducedBlockMat M_h Qσ) Q₀σ d₀ := by rfl

private lemma ker_reducedBlockMat_eq_range (n₁ n₂ n₃ : ℕ) {κ : Type*} [Fintype κ]
    (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂)
    (hn₃_pos : 0 < n₃) (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A_lat) (h : Fin 3 → ℝ)
    (hh : ∀ s, 0 < h s) {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ}
    (hC : C_h.PosDef) (Qσ : Matrix (VelIdx n₁ n₂ n₃) κ ℂ) :
    LinearMap.ker (reducedBlockMat (discreteStiffMat n₁ n₂ n₃ A_lat h 0 C_h) Qσ).mulVecLin =
      Submodule.comap Qσ.mulVecLin (gammaNullspace n₁ n₂ n₃) := by
  have hker_full := ker_discreteStiffMat_eq_gammaNullspace n₁ n₂ n₃ hn₁ hn₂ hn₃
    hn₁_pos hn₂_pos hn₃_pos A_lat hA h hh hC
  have hpsd_full := posSemidef_discreteStiffMat n₁ n₂ n₃ A_lat h 0 hC.posSemidef
  have hpsd_red : (reducedBlockMat (discreteStiffMat n₁ n₂ n₃ A_lat h 0 C_h) Qσ).PosSemidef :=
    reducedBlockMat_def _ Qσ ▸ hpsd_full.conjTranspose_mul_mul_same Qσ
  ext y; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_comap,
    Matrix.mulVecLin_apply, ← hker_full, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    ← hpsd_red.dotProduct_mulVec_zero_iff, ← hpsd_full.dotProduct_mulVec_zero_iff]
  simp only [reducedBlockMat_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.star_mulVec]

private lemma range_eq_comap_of_comp_range {n₁ n₂ n₃ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (σ : ParityPair) {Qσ : Matrix (VelIdx n₁ n₂ n₃) κ ℂ} (hQσ_orth : Qσᴴ * Qσ = 1)
    (hQσ_range : LinearMap.range Qσ.mulVecLin = paritySubspace n₁ n₂ n₃ σ)
    {Q₀σ : Matrix κ (Fin 3) ℂ} (hQ₀σ_range : LinearMap.range (Qσ * Q₀σ).mulVecLin =
      gammaNullspace n₁ n₂ n₃ ⊓ paritySubspace n₁ n₂ n₃ σ) :
    LinearMap.range Q₀σ.mulVecLin = Submodule.comap Qσ.mulVecLin (gammaNullspace n₁ n₂ n₃) := by
  have hinj := mulVec_injective_of_conjTranspose_mul_self hQσ_orth
  ext y; rw [LinearMap.mem_range, Submodule.mem_comap, Matrix.mulVecLin_apply]; constructor
  · rintro ⟨z, hz⟩; rw [Matrix.mulVecLin_apply] at hz
    have hmem : (Qσ * Q₀σ) *ᵥ z ∈ gammaNullspace n₁ n₂ n₃ ⊓ paritySubspace n₁ n₂ n₃ σ :=
      hQ₀σ_range ▸ LinearMap.mem_range.mpr ⟨z, rfl⟩
    rw [← Matrix.mulVec_mulVec, hz] at hmem; exact hmem.1
  · intro hy
    have hmem : Qσ *ᵥ y ∈ LinearMap.range (Qσ * Q₀σ).mulVecLin := hQ₀σ_range.symm ▸
      ⟨hy, hQσ_range ▸ LinearMap.mem_range.mpr ⟨y, rfl⟩⟩
    rcases hmem with ⟨z, hz⟩; rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at hz
    exact ⟨z, hinj hz⟩

private lemma sectorGamma_mul_eq_zero {n₁ n₂ n₃ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂)
    (hn₃_pos : 0 < n₃) {A_lat : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A_lat) {h : Fin 3 → ℝ}
    (hh : ∀ s, 0 < h s) {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ}
    (hC : C_h.PosDef) (σ : ParityPair) {Qσ : Matrix (VelIdx n₁ n₂ n₃) κ ℂ}
    (hQσ_orth : Qσᴴ * Qσ = 1) (hQσ_range : LinearMap.range Qσ.mulVecLin = paritySubspace n₁ n₂ n₃ σ)
    {Q₀σ : Matrix κ (Fin 3) ℂ} (hQ₀σ_range : LinearMap.range (Qσ * Q₀σ).mulVecLin =
      gammaNullspace n₁ n₂ n₃ ⊓ paritySubspace n₁ n₂ n₃ σ) :
    reducedBlockMat (discreteStiffMat n₁ n₂ n₃ A_lat h 0 C_h) Qσ * Q₀σ = 0 :=
  mul_eq_zero_of_range_le_ker
    ((range_eq_comap_of_comp_range σ hQσ_orth hQσ_range hQ₀σ_range).trans
      (ker_reducedBlockMat_eq_range n₁ n₂ n₃ hn₁ hn₂ hn₃ hn₁_pos hn₂_pos hn₃_pos
        A_lat hA h hh hC Qσ).symm).le

/-- On the sector nullspace, `sectorGammaDeflatedStiffMat` sends `y` to `d₀ • (M_{σ,h} *ᵥ y)`. -/
theorem sectorGammaDeflatedStiffMat_mulVec_of_mem_range (n₁ n₂ n₃ : ℕ) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃) (hn₁_pos : 0 < n₁)
    (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃) (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A_lat)
    (h : Fin 3 → ℝ) (hh : ∀ s, 0 < h s) {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ}
    (hC : C_h.PosDef) {M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ} (σ : ParityPair)
    {Qσ : Matrix (VelIdx n₁ n₂ n₃) κ ℂ} (hQσ_orth : Qσᴴ * Qσ = 1)
    (hQσ_range : LinearMap.range Qσ.mulVecLin = paritySubspace n₁ n₂ n₃ σ)
    {Q₀σ : Matrix κ (Fin 3) ℂ} (d₀ : ℝ) (hQMQ : Q₀σᴴ * reducedBlockMat M_h Qσ * Q₀σ = 1)
    (hQ₀σ_range : LinearMap.range (Qσ * Q₀σ).mulVecLin =
      gammaNullspace n₁ n₂ n₃ ⊓ paritySubspace n₁ n₂ n₃ σ)
    {y : κ → ℂ} (hy : y ∈ LinearMap.range Q₀σ.mulVecLin) :
    sectorGammaDeflatedStiffMat n₁ n₂ n₃ A_lat h C_h M_h Qσ Q₀σ d₀ *ᵥ y =
      (d₀ : ℂ) • (reducedBlockMat M_h Qσ *ᵥ y) :=
  sectorGammaDeflatedStiffMat_def n₁ n₂ n₃ A_lat h C_h M_h Qσ Q₀σ d₀ ▸
    deflatedStiffMat_mulVec_of_mem_range d₀ (sectorGamma_mul_eq_zero hn₁ hn₂ hn₃ hn₁_pos hn₂_pos
      hn₃_pos hA hh hC σ hQσ_orth hQσ_range hQ₀σ_range) hQMQ hy

/-- Any generalized eigenpair `(lam, y)` of `sectorGammaDeflatedStiffMat` with `lam ≠ d₀` is
`M_{σ,h}`-orthogonal to `Q₀σ` and is a generalized eigenpair of the original sector problem. -/
theorem sectorGammaDeflatedStiffMat_eigenpair_ne (n₁ n₂ n₃ : ℕ) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃) (hn₁_pos : 0 < n₁)
    (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃) (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A_lat)
    (h : Fin 3 → ℝ) (hh : ∀ s, 0 < h s) {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ}
    (hC : C_h.PosDef) {M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ} (σ : ParityPair)
    {Qσ : Matrix (VelIdx n₁ n₂ n₃) κ ℂ} (hQσ_orth : Qσᴴ * Qσ = 1)
    (hQσ_range : LinearMap.range Qσ.mulVecLin = paritySubspace n₁ n₂ n₃ σ)
    {Q₀σ : Matrix κ (Fin 3) ℂ} (d₀ : ℝ) (hQMQ : Q₀σᴴ * reducedBlockMat M_h Qσ * Q₀σ = 1)
    (hQ₀σ_range : LinearMap.range (Qσ * Q₀σ).mulVecLin =
      gammaNullspace n₁ n₂ n₃ ⊓ paritySubspace n₁ n₂ n₃ σ) {lam : ℂ} {y : κ → ℂ}
    (hlam : lam ≠ (d₀ : ℂ)) (hy : IsGeneralizedEigenpair
      (sectorGammaDeflatedStiffMat n₁ n₂ n₃ A_lat h C_h M_h Qσ Q₀σ d₀)
      (reducedBlockMat M_h Qσ) lam y) :
    Q₀σᴴ *ᵥ (reducedBlockMat M_h Qσ *ᵥ y) = 0 ∧
      IsGeneralizedEigenpair (reducedBlockMat (discreteStiffMat n₁ n₂ n₃ A_lat h 0 C_h) Qσ)
        (reducedBlockMat M_h Qσ) lam y :=
  isGeneralizedEigenpair_deflatedStiffMat_ne (isHermitian_reducedBlockMat
    (isHermitian_discreteStiffMat n₁ n₂ n₃ A_lat h 0 hC.isHermitian) Qσ) d₀
    (sectorGamma_mul_eq_zero hn₁ hn₂ hn₃ hn₁_pos hn₂_pos hn₃_pos hA hh hC σ hQσ_orth hQσ_range
      hQ₀σ_range) hQMQ hlam
    (sectorGammaDeflatedStiffMat_def n₁ n₂ n₃ A_lat h C_h M_h Qσ Q₀σ d₀ ▸ hy)

/-- Sectorwise two-sided spectral preservation for `lam ≠ 0` and `lam ≠ d₀`. -/
theorem sectorGammaDeflatedStiffMat_eigenpair_iff_ne_zero_ne (n₁ n₂ n₃ : ℕ) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃) (hn₁_pos : 0 < n₁)
    (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃) (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A_lat)
    (h : Fin 3 → ℝ) (hh : ∀ s, 0 < h s) {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ}
    (hC : C_h.PosDef) {M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ} (σ : ParityPair)
    {Qσ : Matrix (VelIdx n₁ n₂ n₃) κ ℂ} (hQσ_orth : Qσᴴ * Qσ = 1)
    (hQσ_range : LinearMap.range Qσ.mulVecLin = paritySubspace n₁ n₂ n₃ σ)
    {Q₀σ : Matrix κ (Fin 3) ℂ} (d₀ : ℝ) (hQMQ : Q₀σᴴ * reducedBlockMat M_h Qσ * Q₀σ = 1)
    (hQ₀σ_range : LinearMap.range (Qσ * Q₀σ).mulVecLin =
      gammaNullspace n₁ n₂ n₃ ⊓ paritySubspace n₁ n₂ n₃ σ) {lam : ℂ} {y : κ → ℂ}
    (hlam0 : lam ≠ 0) (hlamd : lam ≠ (d₀ : ℂ)) :
    IsGeneralizedEigenpair
        (sectorGammaDeflatedStiffMat n₁ n₂ n₃ A_lat h C_h M_h Qσ Q₀σ d₀)
        (reducedBlockMat M_h Qσ) lam y ↔
      IsGeneralizedEigenpair (reducedBlockMat (discreteStiffMat n₁ n₂ n₃ A_lat h 0 C_h) Qσ)
        (reducedBlockMat M_h Qσ) lam y :=
  sectorGammaDeflatedStiffMat_def n₁ n₂ n₃ A_lat h C_h M_h Qσ Q₀σ d₀ ▸
    isGeneralizedEigenpair_deflatedStiffMat_iff_of_ne_zero_ne (isHermitian_reducedBlockMat
      (isHermitian_discreteStiffMat n₁ n₂ n₃ A_lat h 0 hC.isHermitian) Qσ) d₀
      (sectorGamma_mul_eq_zero hn₁ hn₂ hn₃ hn₁_pos hn₂_pos hn₃_pos hA hh hC σ hQσ_orth
        hQσ_range hQ₀σ_range) hQMQ hlam0 hlamd

/-- On positive even grids with `C_h.PosDef`, `M_h.PosDef`, `d₀ > 0`, orthonormal sector basis
`Qσ`, and `M_{σ,h}`-orthonormal `3`-column basis `Q₀σ`, `sectorGammaDeflatedStiffMat` is `PosDef`.
-/
theorem posDef_sectorGammaDeflatedStiffMat (n₁ n₂ n₃ : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂)
    (hn₃_pos : 0 < n₃) (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A_lat) (h : Fin 3 → ℝ)
    (hh : ∀ s, 0 < h s) {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ}
    (hC : C_h.PosDef) {M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ} (hM : M_h.PosDef)
    (σ : ParityPair) {Qσ : Matrix (VelIdx n₁ n₂ n₃) κ ℂ} (hQσ_orth : Qσᴴ * Qσ = 1)
    (hQσ_range : LinearMap.range Qσ.mulVecLin = paritySubspace n₁ n₂ n₃ σ)
    {Q₀σ : Matrix κ (Fin 3) ℂ} {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hQMQ : Q₀σᴴ * reducedBlockMat M_h Qσ * Q₀σ = 1)
    (hQ₀σ_range : LinearMap.range (Qσ * Q₀σ).mulVecLin =
      gammaNullspace n₁ n₂ n₃ ⊓ paritySubspace n₁ n₂ n₃ σ) :
    (sectorGammaDeflatedStiffMat n₁ n₂ n₃ A_lat h C_h M_h Qσ Q₀σ d₀).PosDef := by
  have hMσ : (reducedBlockMat M_h Qσ).PosDef := reducedBlockMat_def M_h Qσ ▸
    hM.conjTranspose_mul_mul_same (mulVec_injective_of_conjTranspose_mul_self hQσ_orth)
  have hAσ : (reducedBlockMat (discreteStiffMat n₁ n₂ n₃ A_lat h 0 C_h) Qσ).PosSemidef :=
    reducedBlockMat_def _ Qσ ▸
      (posSemidef_discreteStiffMat n₁ n₂ n₃ A_lat h 0 hC.posSemidef).conjTranspose_mul_mul_same Qσ
  rw [sectorGammaDeflatedStiffMat_def]
  exact posDef_deflatedStiffMat hAσ hMσ hd₀ hQMQ
    ((ker_reducedBlockMat_eq_range n₁ n₂ n₃ hn₁ hn₂ hn₃ hn₁_pos hn₂_pos hn₃_pos A_lat hA h hh
      hC Qσ).trans (range_eq_comap_of_comp_range σ hQσ_orth hQσ_range hQ₀σ_range).symm)

/-- The shifted sectorwise deflated operator `A_{σ, Γ, def} + δ M_{σ,h}` is positive definite. -/
theorem posDef_sectorGammaDeflatedStiffMat_shifted (n₁ n₂ n₃ : ℕ) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃) (hn₁_pos : 0 < n₁)
    (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃) (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A_lat)
    (h : Fin 3 → ℝ) (hh : ∀ s, 0 < h s) {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ}
    (hC : C_h.PosDef) {M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ} (hM : M_h.PosDef)
    (σ : ParityPair) {Qσ : Matrix (VelIdx n₁ n₂ n₃) κ ℂ} (hQσ_orth : Qσᴴ * Qσ = 1)
    (hQσ_range : LinearMap.range Qσ.mulVecLin = paritySubspace n₁ n₂ n₃ σ)
    {Q₀σ : Matrix κ (Fin 3) ℂ} {d₀ δ : ℝ} (hd₀ : 0 < d₀) (hδ : 0 < δ)
    (hQMQ : Q₀σᴴ * reducedBlockMat M_h Qσ * Q₀σ = 1)
    (hQ₀σ_range : LinearMap.range (Qσ * Q₀σ).mulVecLin =
      gammaNullspace n₁ n₂ n₃ ⊓ paritySubspace n₁ n₂ n₃ σ) :
    (shiftedStiffMat (sectorGammaDeflatedStiffMat n₁ n₂ n₃ A_lat h C_h M_h Qσ Q₀σ d₀)
      (reducedBlockMat M_h Qσ) δ).PosDef := by
  have hMσ : (reducedBlockMat M_h Qσ).PosDef := reducedBlockMat_def M_h Qσ ▸
    hM.conjTranspose_mul_mul_same (mulVec_injective_of_conjTranspose_mul_self hQσ_orth)
  exact posDef_shiftedStiffMat (posDef_sectorGammaDeflatedStiffMat n₁ n₂ n₃ hn₁ hn₂ hn₃ hn₁_pos
    hn₂_pos hn₃_pos A_lat hA h hh hC hM σ hQσ_orth hQσ_range hd₀ hQMQ hQ₀σ_range).posSemidef
    hMσ hδ

/-- Existence of an `M_{σ,h}`-orthonormal `3`-column basis `Q₀σ` yielding a positive-definite
`sectorGammaDeflatedStiffMat` on sector `σ`. -/
theorem exists_sectorGammaDeflatedStiffMat_posDef (n₁ n₂ n₃ : ℕ) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃) (hn₁_pos : 0 < n₁)
    (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃) (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A_lat)
    (h : Fin 3 → ℝ) (hh : ∀ s, 0 < h s) {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ}
    (hC : C_h.PosDef) {M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ} (hM : M_h.PosDef)
    (σ : ParityPair) {Qσ : Matrix (VelIdx n₁ n₂ n₃) κ ℂ} (hQσ_orth : Qσᴴ * Qσ = 1)
    (hQσ_range : LinearMap.range Qσ.mulVecLin = paritySubspace n₁ n₂ n₃ σ) {d₀ : ℝ}
    (hd₀ : 0 < d₀) : ∃ Q₀σ : Matrix κ (Fin 3) ℂ, Q₀σᴴ * reducedBlockMat M_h Qσ * Q₀σ = 1 ∧
      LinearMap.range (Qσ * Q₀σ).mulVecLin =
        gammaNullspace n₁ n₂ n₃ ⊓ paritySubspace n₁ n₂ n₃ σ ∧
      (sectorGammaDeflatedStiffMat n₁ n₂ n₃ A_lat h C_h M_h Qσ Q₀σ d₀).PosDef := by
  have hinj := mulVec_injective_of_conjTranspose_mul_self hQσ_orth
  have hMσ : (reducedBlockMat M_h Qσ).PosDef :=
    reducedBlockMat_def M_h Qσ ▸ hM.conjTranspose_mul_mul_same hinj
  let Wσ : Submodule ℂ (κ → ℂ) := Submodule.comap Qσ.mulVecLin (gammaNullspace n₁ n₂ n₃)
  have hfin : Module.finrank ℂ Wσ = 3 := by
    rw [(Submodule.equivMapOfInjective Qσ.mulVecLin hinj Wσ).finrank_eq,
      Submodule.map_comap_eq, hQσ_range, inf_comm]
    exact finrank_gammaNullspace_inf_paritySubspace_eq_three n₁ n₂ n₃ hn₁ hn₂ hn₃
      hn₁_pos hn₂_pos hn₃_pos σ
  rcases exists_orthonormalBasis_matrix_of_posDef hMσ Wσ hfin with ⟨Q₀σ, hQMQ, hQ_range⟩
  have hcomp_range : LinearMap.range (Qσ * Q₀σ).mulVecLin =
      gammaNullspace n₁ n₂ n₃ ⊓ paritySubspace n₁ n₂ n₃ σ := by
    have hmap : LinearMap.range (Qσ * Q₀σ).mulVecLin = Submodule.map Qσ.mulVecLin Wσ := by
      rw [← hQ_range]; ext v
      simp only [LinearMap.mem_range, Submodule.mem_map, Matrix.mulVecLin_apply]
      exact ⟨fun ⟨z, hz⟩ ↦ ⟨Q₀σ *ᵥ z, ⟨z, rfl⟩, by rw [Matrix.mulVec_mulVec, hz]⟩,
        fun ⟨_, ⟨z, rfl⟩, hz⟩ ↦ ⟨z, by rw [← Matrix.mulVec_mulVec, hz]⟩⟩
    rw [hmap, Submodule.map_comap_eq, hQσ_range, inf_comm]
  exact ⟨Q₀σ, hQMQ, hcomp_range, posDef_sectorGammaDeflatedStiffMat n₁ n₂ n₃ hn₁ hn₂ hn₃ hn₁_pos
    hn₂_pos hn₃_pos A_lat hA h hh hC hM σ hQσ_orth hQσ_range hd₀ hQMQ hcomp_range⟩

end Deflation

end Papers.arxiv_2606_03599
