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

public import Papers.arxiv_2606_03599.FCCCrystalParams
public import Papers.arxiv_2606_03599.GammaPointDeflation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two-Phase Anisotropic FCC Crystal Benchmark Instantiation

Formalization of the Section 7.1 9-segment 91-point FCC irreducible Brillouin zone Bloch path
(`Γ → X → W → K → Γ → L → U → W → L → K`), parity block invariance, determinant factorization,
spectrum equivalence, shift-invert positivity, Gamma-point deflation, and an explicit non-vacuous
`2 × 2 × 2` heterogeneous instantiation on the material parameters from `FCCCrystalParams`.

## Main declarations

- `Papers.arxiv_2606_03599.fccBlochPathVertices`,
  `Papers.arxiv_2606_03599.fccBlochPathSampleCount`,
  `Papers.arxiv_2606_03599.fccBlochPathSampleCount_eq`,
  `Papers.arxiv_2606_03599.fccBlochPathSegment`,
  `Papers.arxiv_2606_03599.fccBlochPathSample`,
  `Papers.arxiv_2606_03599.fccBlochPathSample_segment_start`,
  `Papers.arxiv_2606_03599.fccBlochPathSample_segment_end`,
  `Papers.arxiv_2606_03599.fccBlochPathPhase`.
- `Papers.arxiv_2606_03599.fcc_block_invariance_even_grid`,
  `Papers.arxiv_2606_03599.fcc_det_sub_smul_eq_prod_block_det`,
  `Papers.arxiv_2606_03599.fcc_exists_generalizedEigenpair_iff_exists_block`,
  `Papers.arxiv_2606_03599.fcc_shiftedStiffMat_posDef`,
  `Papers.arxiv_2606_03599.fcc_fullGammaDeflatedStiffMat_posDef`,
  `Papers.arxiv_2606_03599.fcc_sectorGammaDeflatedStiffMat_posDef`,
  `Papers.arxiv_2606_03599.fccDemoTheta`, `Papers.arxiv_2606_03599.fccDemoNonVacuity`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Section 7.1.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex
open scoped ComplexOrder

/-- Ordered sequence of `10` high-symmetry vertices along the 9-segment FCC IBZ Bloch path
`Γ → X → W → K → Γ → L → U → W → L → K`. -/
def fccBlochPathVertices : Fin 10 → FCCHighSymmetryPoint
  | 0 => .Gamma
  | 1 => .X
  | 2 => .W
  | 3 => .K
  | 4 => .Gamma
  | 5 => .L
  | 6 => .U
  | 7 => .W
  | 8 => .L
  | 9 => .K

/-- Definitional unfolding of `fccBlochPathVertices`. -/
lemma fccBlochPathVertices_def (i : Fin 10) : fccBlochPathVertices i =
    match i with
    | 0 => .Gamma | 1 => .X | 2 => .W | 3 => .K | 4 => .Gamma
    | 5 => .L | 6 => .U | 7 => .W | 8 => .L | 9 => .K := by
  fin_cases i <;> rfl

/-- Total number of wave-vector sample points `N_k = 9 * 10 + 1` along the 9-segment FCC IBZ
path with `10` sampling intervals per segment. -/
def fccBlochPathSampleCount : ℕ := 9 * 10 + 1

/-- Definitional unfolding of `fccBlochPathSampleCount`. -/
lemma fccBlochPathSampleCount_def : fccBlochPathSampleCount = 9 * 10 + 1 := by rfl

/-- Closed-form wave-vector sample count `N_k = 91` for the 9-segment FCC IBZ Bloch path. -/
theorem fccBlochPathSampleCount_eq : fccBlochPathSampleCount = 91 := by
  rw [fccBlochPathSampleCount_def]

/-- Linear interpolation `(1 - t) κ(v_s) + t κ(v_{s+1})` along segment `s : Fin 9` of the FCC
IBZ Bloch path in reduced reciprocal coordinates. -/
noncomputable def fccBlochPathSegment (s : Fin 9) (t : ℝ) : Fin 3 → ℝ :=
  (1 - t) • fccHighSymmetryPoint (fccBlochPathVertices s.castSucc) +
    t • fccHighSymmetryPoint (fccBlochPathVertices s.succ)

/-- Definitional unfolding of `fccBlochPathSegment`. -/
lemma fccBlochPathSegment_def (s : Fin 9) (t : ℝ) :
    fccBlochPathSegment s t =
      (1 - t) • fccHighSymmetryPoint (fccBlochPathVertices s.castSucc) +
        t • fccHighSymmetryPoint (fccBlochPathVertices s.succ) := by rfl

/-- Start endpoint `t = 0` of segment `s` agrees with `fccHighSymmetryPoint` at `v_s`. -/
@[simp] theorem fccBlochPathSegment_zero (s : Fin 9) :
    fccBlochPathSegment s 0 = fccHighSymmetryPoint (fccBlochPathVertices s.castSucc) := by
  rw [fccBlochPathSegment_def, sub_zero, one_smul, zero_smul, add_zero]

/-- End endpoint `t = 1` of segment `s` agrees with `fccHighSymmetryPoint` at `v_{s+1}`. -/
@[simp] theorem fccBlochPathSegment_one (s : Fin 9) :
    fccBlochPathSegment s 1 = fccHighSymmetryPoint (fccBlochPathVertices s.succ) := by
  rw [fccBlochPathSegment_def, sub_self, zero_smul, one_smul, zero_add]

/-- The `N_k = 91` reduced reciprocal wave-vector samples along the 9-segment FCC IBZ Bloch path
with `10` uniform sampling intervals per segment. -/
noncomputable def fccBlochPathSample (k : Fin 91) : Fin 3 → ℝ :=
  if hk : (k : ℕ) = 90 then fccBlochPathSegment 8 1
  else fccBlochPathSegment ⟨(k : ℕ) / 10, by omega⟩ ((((k : ℕ) % 10 : ℕ) : ℝ) / 10)

/-- Definitional unfolding of `fccBlochPathSample`. -/
lemma fccBlochPathSample_def (k : Fin 91) :
    fccBlochPathSample k =
      if hk : (k : ℕ) = 90 then fccBlochPathSegment 8 1
      else fccBlochPathSegment ⟨(k : ℕ) / 10, by omega⟩ ((((k : ℕ) % 10 : ℕ) : ℝ) / 10) := by rfl

/-- Sample `10 * s` hits the start high-symmetry vertex of segment `s`. -/
theorem fccBlochPathSample_segment_start (s : Fin 9) :
    fccBlochPathSample ⟨10 * (s : ℕ), by omega⟩ =
      fccHighSymmetryPoint (fccBlochPathVertices s.castSucc) := by
  have hne : 10 * (s : ℕ) ≠ 90 := by omega
  rw [fccBlochPathSample_def, dite_eq_right hne]
  have hs : (⟨(10 * (s : ℕ)) / 10, by omega⟩ : Fin 9) = s := by ext; dsimp; omega
  have hr : ((((10 * (s : ℕ)) % 10 : ℕ) : ℝ) / 10) = 0 := by
    rw [show 10 * (s : ℕ) % 10 = 0 by omega]; simp
  rw [hs, hr, fccBlochPathSegment_zero]

/-- Sample `10 * s + 10` hits the end high-symmetry vertex of segment `s`. -/
theorem fccBlochPathSample_segment_end (s : Fin 9) :
    fccBlochPathSample ⟨10 * (s : ℕ) + 10, by omega⟩ =
      fccHighSymmetryPoint (fccBlochPathVertices s.succ) := by
  by_cases hs8 : (s : ℕ) = 8
  · have heq : 10 * (s : ℕ) + 10 = 90 := by omega
    rw [fccBlochPathSample_def, dite_eq_left heq, fccBlochPathSegment_one]
    have hsucc : s.succ = (8 : Fin 9).succ := by ext; simp only [Fin.val_succ]; omega
    rw [hsucc]
  · have hne : 10 * (s : ℕ) + 10 ≠ 90 := by omega
    rw [fccBlochPathSample_def, dite_eq_right hne]
    have hr : ((((10 * (s : ℕ) + 10) % 10 : ℕ) : ℝ) / 10) = 0 := by
      rw [show (10 * (s : ℕ) + 10) % 10 = 0 by omega]; simp
    rw [hr, fccBlochPathSegment_zero]
    have hidx : (⟨(10 * (s : ℕ) + 10) / 10, by omega⟩ : Fin 9).castSucc = s.succ := by
      ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
    rw [hidx]

/-- Initial sample `0` on the FCC IBZ Bloch path equals `Γ = (0, 0, 0)`. -/
theorem fccBlochPathSample_zero :
    fccBlochPathSample 0 = fccHighSymmetryPoint .Gamma := by
  rw [show (0 : Fin 91) = ⟨10 * ((0 : Fin 9) : ℕ), by omega⟩ from rfl,
    fccBlochPathSample_segment_start 0, show (0 : Fin 9).castSucc = 0 from rfl,
    fccBlochPathVertices_def]

/-- Final sample `90` on the FCC IBZ Bloch path equals `K = (3/8, 3/8, 3/4)`. -/
theorem fccBlochPathSample_last :
    fccBlochPathSample 90 = fccHighSymmetryPoint .K := by
  rw [show (90 : Fin 91) = ⟨10 * ((8 : Fin 9) : ℕ) + 10, by omega⟩ from rfl,
    fccBlochPathSample_segment_end 8, show (8 : Fin 9).succ = 9 from rfl,
    fccBlochPathVertices_def]

/-- Bloch boundary phase `φ_ℓ = 2π κ_ℓ` along the 91-point FCC IBZ Bloch path. -/
noncomputable def fccBlochPathPhase (k : Fin 91) (ℓ : Fin 3) : ℝ :=
  2 * Real.pi * fccBlochPathSample k ℓ

/-- Definitional unfolding of `fccBlochPathPhase`. -/
lemma fccBlochPathPhase_def (k : Fin 91) :
    fccBlochPathPhase k = fun ℓ ↦ 2 * Real.pi * fccBlochPathSample k ℓ := by rfl

/-- At segment start `10 * s`, `fccBlochPathPhase` agrees with `fccBlochPhase`. -/
theorem fccBlochPathPhase_segment_start (s : Fin 9) :
    fccBlochPathPhase ⟨10 * (s : ℕ), by omega⟩ =
      fccBlochPhase (fccBlochPathVertices s.castSucc) := by
  ext ℓ; rw [fccBlochPathPhase_def, fccBlochPhase_def, fccBlochPathSample_segment_start]

/-- At segment end `10 * s + 10`, `fccBlochPathPhase` agrees with `fccBlochPhase`. -/
theorem fccBlochPathPhase_segment_end (s : Fin 9) :
    fccBlochPathPhase ⟨10 * (s : ℕ) + 10, by omega⟩ =
      fccBlochPhase (fccBlochPathVertices s.succ) := by
  ext ℓ; rw [fccBlochPathPhase_def, fccBlochPhase_def, fccBlochPathSample_segment_end]

/-- Instantiation of even-grid parity block invariance on the two-phase FCC crystal. -/
theorem fcc_block_invariance_even_grid (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (hn₃ : Even n₃) (h φ : Fin 3 → ℝ) (θ : Grid3D n₁ n₂ n₃ → ℝ) :
    (∀ σ : ParityPair,
      Commute (discreteStiffMat n₁ n₂ n₃ (fccLatticeMat fccLatticeConst) h φ
        (fccTwoPhaseStiffMat n₁ n₂ n₃ θ)) (parityProjector n₁ n₂ n₃ σ) ∧
      Commute (fccTwoPhaseMassMat n₁ n₂ n₃ θ) (parityProjector n₁ n₂ n₃ σ)) ∧
    (∀ (σ : ParityPair) (v : VelIdx n₁ n₂ n₃ → ℂ), v ∈ paritySubspace n₁ n₂ n₃ σ →
      discreteStiffMat n₁ n₂ n₃ (fccLatticeMat fccLatticeConst) h φ
        (fccTwoPhaseStiffMat n₁ n₂ n₃ θ) *ᵥ v ∈ paritySubspace n₁ n₂ n₃ σ ∧
      fccTwoPhaseMassMat n₁ n₂ n₃ θ *ᵥ v ∈ paritySubspace n₁ n₂ n₃ σ) :=
  let hC := isNodewiseLocal_fccTwoPhaseStiffMat n₁ n₂ n₃ θ
  let hM := isNodewiseLocal_fccTwoPhaseMassMat n₁ n₂ n₃ θ
  ⟨fun σ ↦ ⟨discreteStiffMat_comm_parityProjector n₁ n₂ n₃ hn₁ hn₂ hn₃
      (fccLatticeMat fccLatticeConst) h φ hC σ,
    commute_parityProjector_of_isNodewiseLocal n₁ n₂ n₃ hM σ⟩,
    fun _ _ hv ↦ ⟨discreteStiffMat_mulVec_mem_paritySubspace n₁ n₂ n₃ hn₁ hn₂ hn₃
      (fccLatticeMat fccLatticeConst) h φ hC hv,
    mulVec_mem_paritySubspace_of_isNodewiseLocal n₁ n₂ n₃ hM hv⟩⟩

/-- Instantiation of parity-block determinant factorization on the two-phase FCC crystal. -/
theorem fcc_det_sub_smul_eq_prod_block_det (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (hn₃ : Even n₃) (h φ : Fin 3 → ℝ) (θ : Grid3D n₁ n₂ n₃ → ℝ) (lam : ℂ) :
    (discreteStiffMat n₁ n₂ n₃ (fccLatticeMat fccLatticeConst) h φ
        (fccTwoPhaseStiffMat n₁ n₂ n₃ θ) - lam • fccTwoPhaseMassMat n₁ n₂ n₃ θ).det =
      ∏ σ : ParityPair, (reducedBlockMat (discreteStiffMat n₁ n₂ n₃
        (fccLatticeMat fccLatticeConst) h φ (fccTwoPhaseStiffMat n₁ n₂ n₃ θ))
        (parityBasisMat n₁ n₂ n₃ σ) - lam • reducedBlockMat
        (fccTwoPhaseMassMat n₁ n₂ n₃ θ) (parityBasisMat n₁ n₂ n₃ σ)).det := by
  have hinv := fcc_block_invariance_even_grid n₁ n₂ n₃ hn₁ hn₂ hn₃ h φ θ
  simpa only [reducedBlockMat_def] using det_sub_smul_eq_prod_block_det
    (parityBasisMat n₁ n₂ n₃) (fun σ ↦ (parityBasisMat_isOrthonormalBasis n₁ n₂ n₃ σ).1)
    (fun σ ↦ (parityBasisMat_isOrthonormalBasis n₁ n₂ n₃ σ).2)
    (fun σ ↦ (hinv.1 σ).1) (fun σ ↦ (hinv.1 σ).2) lam

/-- Instantiation of spectrum equivalence across the four parity blocks on the FCC crystal. -/
theorem fcc_exists_generalizedEigenpair_iff_exists_block (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁)
    (hn₂ : Even n₂) (hn₃ : Even n₃) (h φ : Fin 3 → ℝ) (θ : Grid3D n₁ n₂ n₃ → ℝ) (lam : ℂ) :
    (∃ v : VelIdx n₁ n₂ n₃ → ℂ, IsGeneralizedEigenpair
      (discreteStiffMat n₁ n₂ n₃ (fccLatticeMat fccLatticeConst) h φ
        (fccTwoPhaseStiffMat n₁ n₂ n₃ θ)) (fccTwoPhaseMassMat n₁ n₂ n₃ θ) lam v) ↔
      ∃ σ : ParityPair, ∃ y : parityBasisIdx n₁ n₂ n₃ σ → ℂ, IsGeneralizedEigenpair
        (reducedBlockMat (discreteStiffMat n₁ n₂ n₃ (fccLatticeMat fccLatticeConst) h φ
          (fccTwoPhaseStiffMat n₁ n₂ n₃ θ)) (parityBasisMat n₁ n₂ n₃ σ))
        (reducedBlockMat (fccTwoPhaseMassMat n₁ n₂ n₃ θ) (parityBasisMat n₁ n₂ n₃ σ)) lam y := by
  have hinv := fcc_block_invariance_even_grid n₁ n₂ n₃ hn₁ hn₂ hn₃ h φ θ
  simpa only [reducedBlockMat_def] using exists_generalizedEigenpair_iff_exists_block
    (parityBasisMat n₁ n₂ n₃) (fun σ ↦ (parityBasisMat_isOrthonormalBasis n₁ n₂ n₃ σ).1)
    (fun σ ↦ (parityBasisMat_isOrthonormalBasis n₁ n₂ n₃ σ).2)
    (fun σ ↦ (hinv.1 σ).1) (fun σ ↦ (hinv.1 σ).2) lam

/-- Shift-invert positive definiteness on the concrete two-phase FCC crystal with `shiftRuleDelta`.
-/
theorem fcc_shiftedStiffMat_posDef (n₁ n₂ n₃ : ℕ) (h φ : Fin 3 → ℝ)
    {θ : Grid3D n₁ n₂ n₃ → ℝ} (hθ : ∀ x, θ x ∈ Set.Icc 0 1) :
    (shiftedStiffMat (discreteStiffMat n₁ n₂ n₃ (fccLatticeMat fccLatticeConst) h φ
      (fccTwoPhaseStiffMat n₁ n₂ n₃ θ)) (fccTwoPhaseMassMat n₁ n₂ n₃ θ) shiftRuleDelta).PosDef :=
  posDef_discreteStiffMat_shifted n₁ n₂ n₃ (fccLatticeMat fccLatticeConst) h φ
    (posDef_fccTwoPhaseStiffMat n₁ n₂ n₃ hθ).posSemidef (posDef_fccTwoPhaseMassMat n₁ n₂ n₃ hθ)
    shiftRuleDelta_pos

/-- Full-space Gamma-point deflation positivity on the concrete two-phase FCC crystal. -/
theorem fcc_fullGammaDeflatedStiffMat_posDef (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃)
    (h : Fin 3 → ℝ) (hh : ∀ s, 0 < h s) {θ : Grid3D n₁ n₂ n₃ → ℝ} (hθ : ∀ x, θ x ∈ Set.Icc 0 1) :
    ∃ Q₀ : Matrix (VelIdx n₁ n₂ n₃) (Fin 12) ℂ,
      Q₀ᴴ * fccTwoPhaseMassMat n₁ n₂ n₃ θ * Q₀ = 1 ∧
      LinearMap.range Q₀.mulVecLin = gammaNullspace n₁ n₂ n₃ ∧
      (fullGammaDeflatedStiffMat n₁ n₂ n₃ (fccLatticeMat fccLatticeConst) h
        (fccTwoPhaseStiffMat n₁ n₂ n₃ θ) (fccTwoPhaseMassMat n₁ n₂ n₃ θ)
        Q₀ shiftRuleDelta).PosDef :=
  exists_fullGammaDeflatedStiffMat_posDef n₁ n₂ n₃ hn₁ hn₂ hn₃ hn₁_pos hn₂_pos hn₃_pos
    (fccLatticeMat fccLatticeConst) isUnit_fccLatticeMat_concrete h hh
    (posDef_fccTwoPhaseStiffMat n₁ n₂ n₃ hθ) (posDef_fccTwoPhaseMassMat n₁ n₂ n₃ hθ)
    shiftRuleDelta_pos

/-- Sectorwise Gamma-point deflation positivity on the concrete two-phase FCC crystal. -/
theorem fcc_sectorGammaDeflatedStiffMat_posDef (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃)
    (h : Fin 3 → ℝ) (hh : ∀ s, 0 < h s) {θ : Grid3D n₁ n₂ n₃ → ℝ} (hθ : ∀ x, θ x ∈ Set.Icc 0 1)
    (σ : ParityPair) :
    ∃ Q₀σ : Matrix (parityBasisIdx n₁ n₂ n₃ σ) (Fin 3) ℂ,
      Q₀σᴴ * reducedBlockMat (fccTwoPhaseMassMat n₁ n₂ n₃ θ) (parityBasisMat n₁ n₂ n₃ σ) * Q₀σ =
        1 ∧
      LinearMap.range (parityBasisMat n₁ n₂ n₃ σ * Q₀σ).mulVecLin =
        gammaNullspace n₁ n₂ n₃ ⊓ paritySubspace n₁ n₂ n₃ σ ∧
      (sectorGammaDeflatedStiffMat n₁ n₂ n₃ (fccLatticeMat fccLatticeConst) h
        (fccTwoPhaseStiffMat n₁ n₂ n₃ θ) (fccTwoPhaseMassMat n₁ n₂ n₃ θ)
        (parityBasisMat n₁ n₂ n₃ σ) Q₀σ shiftRuleDelta).PosDef :=
  exists_sectorGammaDeflatedStiffMat_posDef n₁ n₂ n₃ hn₁ hn₂ hn₃ hn₁_pos hn₂_pos hn₃_pos
    (fccLatticeMat fccLatticeConst) isUnit_fccLatticeMat_concrete h hh
    (posDef_fccTwoPhaseStiffMat n₁ n₂ n₃ hθ) (posDef_fccTwoPhaseMassMat n₁ n₂ n₃ hθ) σ
    (parityBasisMat_isOrthonormalBasis n₁ n₂ n₃ σ).1
    (parityBasisMat_isOrthonormalBasis n₁ n₂ n₃ σ).2 shiftRuleDelta_pos

/-- Non-degenerate heterogeneous `2 × 2 × 2` two-phase FCC volume-fraction assignment: pure low
quartz at `(0, 0, 0)`, pure silicon at `(1, 1, 1)`, and `50%` cut-cell mixture elsewhere. -/
noncomputable def fccDemoTheta (x : Grid3D 2 2 2) : ℝ :=
  if x = (0, (0, 0)) then 0 else if x = (1, (1, 1)) then 1 else 1 / 2
/-- Definitional unfolding of `fccDemoTheta`. -/
lemma fccDemoTheta_def (x : Grid3D 2 2 2) : fccDemoTheta x =
    if x = (0, (0, 0)) then 0 else if x = (1, (1, 1)) then 1 else 1 / 2 := by rfl

/-- Every value of `fccDemoTheta` lies in `[0, 1]`. -/
theorem fccDemoTheta_mem_Icc (x : Grid3D 2 2 2) : fccDemoTheta x ∈ Set.Icc 0 1 := by
  rw [fccDemoTheta_def]; split_ifs <;> norm_num

/-- Non-vacuity witness on a `2 × 2 × 2` heterogeneous anisotropic FCC crystal: all standing
hypotheses (`Even`, positive steps, `IsUnit A_lat`, `C_h.PosDef`, `M_h.PosDef`,
`shiftRuleDelta > 0`) and all main conclusions (block invariance, shift-invert `PosDef`,
rank-`12` full and rank-`3` sectorwise Gamma deflation `PosDef`) hold simultaneously. -/
theorem fccDemoNonVacuity :
    let h : Fin 3 → ℝ := fun _ ↦ 1 / 2
    fccDemoTheta (0, (0, 0)) = 0 ∧ fccDemoTheta (1, (1, 1)) = 1 ∧
      fccDemoTheta (0, (0, 1)) = 1 / 2 ∧
      (fccTwoPhaseStiffMat 2 2 2 fccDemoTheta).PosDef ∧
      (fccTwoPhaseMassMat 2 2 2 fccDemoTheta).PosDef ∧
      (∀ p : FCCHighSymmetryPoint, (shiftedStiffMat (discreteStiffMat 2 2 2
        (fccLatticeMat fccLatticeConst) h (fccBlochPhase p)
        (fccTwoPhaseStiffMat 2 2 2 fccDemoTheta))
        (fccTwoPhaseMassMat 2 2 2 fccDemoTheta) shiftRuleDelta).PosDef) ∧
      (∃ Q₀ : Matrix (VelIdx 2 2 2) (Fin 12) ℂ,
        Q₀ᴴ * fccTwoPhaseMassMat 2 2 2 fccDemoTheta * Q₀ = 1 ∧
        LinearMap.range Q₀.mulVecLin = gammaNullspace 2 2 2 ∧
        (fullGammaDeflatedStiffMat 2 2 2 (fccLatticeMat fccLatticeConst) h
          (fccTwoPhaseStiffMat 2 2 2 fccDemoTheta) (fccTwoPhaseMassMat 2 2 2 fccDemoTheta)
          Q₀ shiftRuleDelta).PosDef) ∧
      (∀ σ : ParityPair, ∃ Q₀σ : Matrix (parityBasisIdx 2 2 2 σ) (Fin 3) ℂ,
        Q₀σᴴ * reducedBlockMat (fccTwoPhaseMassMat 2 2 2 fccDemoTheta)
          (parityBasisMat 2 2 2 σ) * Q₀σ = 1 ∧
        LinearMap.range (parityBasisMat 2 2 2 σ * Q₀σ).mulVecLin =
          gammaNullspace 2 2 2 ⊓ paritySubspace 2 2 2 σ ∧
        (sectorGammaDeflatedStiffMat 2 2 2 (fccLatticeMat fccLatticeConst) h
          (fccTwoPhaseStiffMat 2 2 2 fccDemoTheta) (fccTwoPhaseMassMat 2 2 2 fccDemoTheta)
          (parityBasisMat 2 2 2 σ) Q₀σ shiftRuleDelta).PosDef) := by
  have he2 : Even (2 : ℕ) := ⟨1, rfl⟩
  have h2_pos : (0 : ℕ) < 2 := by decide
  have hh : ∀ s : Fin 3, (0 : ℝ) < (fun _ ↦ 1 / 2) s := fun _ ↦ by norm_num
  refine ⟨?_, ?_, ?_, posDef_fccTwoPhaseStiffMat 2 2 2 fccDemoTheta_mem_Icc,
    posDef_fccTwoPhaseMassMat 2 2 2 fccDemoTheta_mem_Icc,
    fun p ↦ fcc_shiftedStiffMat_posDef 2 2 2 _ (fccBlochPhase p) fccDemoTheta_mem_Icc,
    fcc_fullGammaDeflatedStiffMat_posDef 2 2 2 he2 he2 he2 h2_pos h2_pos h2_pos _ hh
      fccDemoTheta_mem_Icc,
    fun σ ↦ fcc_sectorGammaDeflatedStiffMat_posDef 2 2 2 he2 he2 he2 h2_pos h2_pos h2_pos _ hh
      fccDemoTheta_mem_Icc σ⟩
  · simp [fccDemoTheta_def]
  · simp [fccDemoTheta_def]
  · simp [fccDemoTheta_def]

end Papers.arxiv_2606_03599
