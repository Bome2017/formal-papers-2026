module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Padovan, "Non-Intrusive Balancing
   for Data-Driven Model Reduction with Oblique Projections", arXiv:2610.15219 (v1),
   https://arxiv.org/abs/2610.15219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SubspaceAngle
public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Oblique Projectors, Petrov–Galerkin ROMs, and Principal Angles

Formalizes the projection and subspace-angle foundations of Section 2 and Subsection 2.1.1 of
Padovan (2026, `arXiv:2610.15219v1`):

1. **Oblique projections and Petrov–Galerkin ROM (`§2`)**: encoder `Ψᵀ`, decoder `Φ (Ψᵀ Φ)⁻¹`,
   oblique projector `obliqueProj Φ Ψ = Φ (Ψᵀ Φ)⁻¹ Ψᵀ`, idempotence, rank, range, kernel,
   symmetry-orthogonality characterization, and Petrov–Galerkin ODE trajectory equivalence.
2. **Column-space orthogonal projections and principal angles (`Definition 1`)**: `orthProjRange M`
   agreeing with `M (Mᵀ M)⁻¹ Mᵀ` for full-column-rank `M` and with `starProjection` onto
   `range M.toEuclideanLin`, largest principal angle `maxPrincipalAngleMat M N`, weighted angle
   `weightedMaxPrincipalAngleMat S M N`, and the `spectralNorm` sine formula.

## Main declarations

* `Papers.«arxiv-2610.15219».encoderMatrix`, `Papers.«arxiv-2610.15219».decoderMatrix`,
  `Papers.«arxiv-2610.15219».obliqueProj`,
  `Papers.«arxiv-2610.15219».isSymm_obliqueProj_iff_range_eq`,
  `Papers.«arxiv-2610.15219».petrovGalerkin_trajectory_equiv`.
* `Papers.«arxiv-2610.15219».orthProjRange`,
  `Papers.«arxiv-2610.15219».orthProjRange_eq_of_mulVec_injective`,
  `Papers.«arxiv-2610.15219».maxPrincipalAngleMat`,
  `Papers.«arxiv-2610.15219».weightedMaxPrincipalAngleMat`,
  `Papers.«arxiv-2610.15219».sin_maxPrincipalAngleMat_eq_spectralNorm`.

## Source correspondence

* `manuscript.tex`:
  - Equations `\eqref{eq:nonlinear_fom}`, `\eqref{eq:nonlinear_rom}`, Petrov–Galerkin & Galerkin
    remarks (`L353–375`)
  - `Definition 1` (`L431–437`)
-/

public section

namespace Papers.arxiv_2610_15219

open scoped InnerProductSpace Matrix MatrixOrder

/-! ### Private Euclidean & Matrix Helpers -/

section PrivateHelpers

private lemma mul_toEuclideanLin_apply' {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma one_toEuclideanLin_apply' {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toEuclideanLin x = x := by
  ext i
  exact congrFun (Matrix.one_mulVec x.ofLp) i

private lemma toEuclideanLin_posSemidefRpow_half_sq {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    Matrix.posSemidefRpow (1 / 2 : ℝ) S * Matrix.posSemidefRpow (1 / 2 : ℝ) S = S := by
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hS, add_halves,
    Matrix.posSemidefRpow_one hS.isHermitian]

private lemma range_mul_isUnit_toEuclideanLin {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ)
    {R : Matrix (Fin r) (Fin r) ℝ} (hR : IsUnit R) :
    LinearMap.range (M * R).toEuclideanLin = LinearMap.range M.toEuclideanLin := by
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨R.toEuclideanLin x, (mul_toEuclideanLin_apply' M R x).symm⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨R⁻¹.toEuclideanLin y, ?_⟩
    rw [mul_toEuclideanLin_apply', ← mul_toEuclideanLin_apply' R R⁻¹ y,
      Matrix.mul_nonsing_inv R hdet, one_toEuclideanLin_apply']

private lemma posDef_transpose_mul_self_of_mulVec_injective {n r : ℕ}
    {M : Matrix (Fin n) (Fin r) ℝ} (hM : Function.Injective M.mulVec) :
    (Mᵀ * M).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
    (Matrix.PosDef.one (n := Fin n) (R := ℝ)).conjTranspose_mul_mul_same hM

private lemma range_colMatrix_mulVec_injective_le {n r : ℕ}
    {Φ₁ Φ₂ : Matrix (Fin n) (Fin r) ℝ}
    (hsub : LinearMap.range Φ₁.mulVecLin ≤ LinearMap.range Φ₂.mulVecLin) :
    ∃ K : Matrix (Fin r) (Fin r) ℝ, Φ₁ = Φ₂ * K := by
  have hcol : ∀ j : Fin r, ∃ c : Fin r → ℝ, Φ₂ *ᵥ c = fun i ↦ Φ₁ i j := fun j ↦ by
    have hj : (Φ₁ *ᵥ Pi.single j 1) ∈ LinearMap.range Φ₂.mulVecLin :=
      hsub ⟨Pi.single j 1, rfl⟩
    obtain ⟨c, hc⟩ := hj
    refine ⟨c, ?_⟩
    have h1 : Φ₁ *ᵥ Pi.single j 1 = fun i ↦ Φ₁ i j := by
      ext i; simp [Matrix.mulVec_single]
    simpa only [Matrix.mulVecLin_apply, h1] using hc
  choose c hc using hcol
  refine ⟨Matrix.of fun k j ↦ c j k, ?_⟩
  ext i j
  have hij := congrFun (hc j) i
  rw [Matrix.mul_apply]
  simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm] using hij.symm

end PrivateHelpers

/-! ### 1. Oblique Projectors and Petrov–Galerkin Reduced-Order Models (§2) -/

section ObliqueProjectors

variable {n r : ℕ}

/-- Linear encoder matrix `Ψᵀ : Matrix (Fin r) (Fin n) ℝ` mapping full-order states in `ℝⁿ` to
reduced coordinates in `ℝʳ`. -/
def encoderMatrix (Ψ : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin r) (Fin n) ℝ := Ψᵀ

/-- Definitional expansion of `encoderMatrix`. -/
theorem encoderMatrix_def (Ψ : Matrix (Fin n) (Fin r) ℝ) : encoderMatrix Ψ = Ψᵀ := by rfl

@[simp, grind =]
theorem encoderMatrix_apply (Ψ : Matrix (Fin n) (Fin r) ℝ) (i : Fin r) (j : Fin n) :
    encoderMatrix Ψ i j = Ψ j i := by rfl

/-- Linear decoder matrix `Φ * (Ψᵀ * Φ)⁻¹ : Matrix (Fin n) (Fin r) ℝ` lifting reduced
coordinates in `ℝʳ` onto the trial subspace `range Φ`. -/
noncomputable def decoderMatrix (Φ Ψ : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  Φ * (Ψᵀ * Φ)⁻¹

/-- Definitional expansion of `decoderMatrix`. -/
theorem decoderMatrix_def (Φ Ψ : Matrix (Fin n) (Fin r) ℝ) :
    decoderMatrix Φ Ψ = Φ * (Ψᵀ * Φ)⁻¹ := by rfl

/-- The rank-`r` oblique projection matrix `ℙ = Φ * (Ψᵀ * Φ)⁻¹ * Ψᵀ` onto `range Φ` along
`(range Ψ)ᗮ`. -/
noncomputable def obliqueProj (Φ Ψ : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Φ * (Ψᵀ * Φ)⁻¹ * Ψᵀ

/-- Definitional expansion of `obliqueProj`. -/
theorem obliqueProj_def (Φ Ψ : Matrix (Fin n) (Fin r) ℝ) :
    obliqueProj Φ Ψ = Φ * (Ψᵀ * Φ)⁻¹ * Ψᵀ := by rfl

/-- The oblique projector equals the decoder followed by the encoder. -/
theorem obliqueProj_eq_decoder_mul_encoder (Φ Ψ : Matrix (Fin n) (Fin r) ℝ) :
    obliqueProj Φ Ψ = decoderMatrix Φ Ψ * encoderMatrix Ψ := by rfl

/-- Whenever `Ψᵀ * Φ` is invertible, the encoder `Ψᵀ` is a left inverse of the decoder
`Φ (Ψᵀ * Φ)⁻¹`. -/
theorem encoder_mul_decoder_eq_one {Φ Ψ : Matrix (Fin n) (Fin r) ℝ}
    (hbi : IsUnit (Ψᵀ * Φ)) :
    encoderMatrix Ψ * decoderMatrix Φ Ψ = 1 := by
  have hdet : IsUnit (Ψᵀ * Φ).det := (Matrix.isUnit_iff_isUnit_det _).mp hbi
  rw [encoderMatrix_def, decoderMatrix_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet]

/-- Whenever `Ψᵀ * Φ` is invertible, both `Φ` and `Ψ` have injective column action
(`Function.Injective mulVec`). -/
theorem mulVec_injective_of_isUnit_inner {Φ Ψ : Matrix (Fin n) (Fin r) ℝ}
    (hbi : IsUnit (Ψᵀ * Φ)) :
    Function.Injective Φ.mulVec ∧ Function.Injective Ψ.mulVec := by
  have hdet : IsUnit (Ψᵀ * Φ).det := (Matrix.isUnit_iff_isUnit_det _).mp hbi
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have h1 := congrArg (fun v ↦ ((Ψᵀ * Φ)⁻¹ * Ψᵀ) *ᵥ v) hxy
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc _ Ψᵀ Φ,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at h1
    exact h1
  · intro x y hxy
    have hTdet : IsUnit (Φᵀ * Ψ).det := by
      rw [← Matrix.det_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
      exact hdet
    have h1 := congrArg (fun v ↦ ((Φᵀ * Ψ)⁻¹ * Φᵀ) *ᵥ v) hxy
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc _ Φᵀ Ψ,
      Matrix.nonsing_inv_mul _ hTdet, Matrix.one_mulVec] at h1
    exact h1

/-- Whenever `Ψᵀ * Φ` is invertible, `obliqueProj Φ Ψ` is idempotent (`ℙ * ℙ = ℙ`). -/
theorem obliqueProj_mul_obliqueProj {Φ Ψ : Matrix (Fin n) (Fin r) ℝ}
    (hbi : IsUnit (Ψᵀ * Φ)) :
    obliqueProj Φ Ψ * obliqueProj Φ Ψ = obliqueProj Φ Ψ := by
  have hdet : IsUnit (Ψᵀ * Φ).det := (Matrix.isUnit_iff_isUnit_det _).mp hbi
  calc obliqueProj Φ Ψ * obliqueProj Φ Ψ
      = Φ * (Ψᵀ * Φ)⁻¹ * ((Ψᵀ * Φ) * (Ψᵀ * Φ)⁻¹) * Ψᵀ := by
        simp only [obliqueProj_def, Matrix.mul_assoc]
    _ = obliqueProj Φ Ψ := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
        rfl

/-- Whenever `Ψᵀ * Φ` is invertible, the oblique projector has exact rank `r`. -/
theorem rank_obliqueProj {Φ Ψ : Matrix (Fin n) (Fin r) ℝ} (hbi : IsUnit (Ψᵀ * Φ)) :
    (obliqueProj Φ Ψ).rank = r := by
  classical
  have hdet : IsUnit (Ψᵀ * Φ).det := (Matrix.isUnit_iff_isUnit_det _).mp hbi
  have hle : (obliqueProj Φ Ψ).rank ≤ r := by
    calc (obliqueProj Φ Ψ).rank
        ≤ (Φ * (Ψᵀ * Φ)⁻¹).rank := Matrix.rank_mul_le_left _ _
      _ ≤ r := by simpa only [Fintype.card_fin] using (Φ * (Ψᵀ * Φ)⁻¹).rank_le_card_width
  have hge : r ≤ (obliqueProj Φ Ψ).rank := by
    have hcomp : Ψᵀ * obliqueProj Φ Ψ * Φ = Ψᵀ * Φ := by
      calc Ψᵀ * (Φ * (Ψᵀ * Φ)⁻¹ * Ψᵀ) * Φ
          = ((Ψᵀ * Φ) * (Ψᵀ * Φ)⁻¹) * (Ψᵀ * Φ) := by simp only [Matrix.mul_assoc]
        _ = Ψᵀ * Φ := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    have hrank_bi : (Ψᵀ * Φ).rank = r := by
      rw [Matrix.rank_of_isUnit _ hbi, Fintype.card_fin]
    calc r = (Ψᵀ * Φ).rank := hrank_bi.symm
      _ = (Ψᵀ * obliqueProj Φ Ψ * Φ).rank := by rw [hcomp]
      _ ≤ (Ψᵀ * obliqueProj Φ Ψ).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (obliqueProj Φ Ψ).rank := Matrix.rank_mul_le_right _ _
  exact le_antisymm hle hge

/-- Whenever `Ψᵀ * Φ` is invertible, the range of `obliqueProj Φ Ψ` equals the column space
`LinearMap.range Φ.mulVecLin`. -/
theorem range_obliqueProj_mulVecLin {Φ Ψ : Matrix (Fin n) (Fin r) ℝ}
    (hbi : IsUnit (Ψᵀ * Φ)) :
    LinearMap.range (obliqueProj Φ Ψ).mulVecLin = LinearMap.range Φ.mulVecLin := by
  have hdet : IsUnit (Ψᵀ * Φ).det := (Matrix.isUnit_iff_isUnit_det _).mp hbi
  refine le_antisymm ?_ ?_
  · rw [obliqueProj_def, Matrix.mul_assoc, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rintro _ ⟨z, rfl⟩
    refine ⟨Φ *ᵥ z, ?_⟩
    change obliqueProj Φ Ψ *ᵥ (Φ *ᵥ z) = Φ *ᵥ z
    rw [obliqueProj_def, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- Whenever `Ψᵀ * Φ` is invertible, the kernel of `obliqueProj Φ Ψ` equals
`LinearMap.ker Ψᵀ.mulVecLin`. -/
theorem ker_obliqueProj_mulVecLin {Φ Ψ : Matrix (Fin n) (Fin r) ℝ}
    (hbi : IsUnit (Ψᵀ * Φ)) :
    LinearMap.ker (obliqueProj Φ Ψ).mulVecLin = LinearMap.ker Ψᵀ.mulVecLin := by
  have hΦ := (mulVec_injective_of_isUnit_inner hbi).1
  have hdet : IsUnit (Ψᵀ * Φ).det := (Matrix.isUnit_iff_isUnit_det _).mp hbi
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, obliqueProj_def]
  constructor
  · intro hx
    have hmul : (Φ * (Ψᵀ * Φ)⁻¹) *ᵥ (Ψᵀ *ᵥ x) = 0 := by
      simpa only [Matrix.mulVec_mulVec] using hx
    have hinj : Function.Injective (Φ * (Ψᵀ * Φ)⁻¹).mulVec := by
      intro a b hab
      have h1 : (Ψᵀ * Φ)⁻¹ *ᵥ a = (Ψᵀ * Φ)⁻¹ *ᵥ b :=
        hΦ (by simpa only [← Matrix.mulVec_mulVec] using hab)
      simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] using
        congrArg ((Ψᵀ * Φ) *ᵥ ·) h1
    exact hinj (by simpa only [Matrix.mulVec_zero] using hmul)
  · intro hx
    rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

/-- Two oblique projectors with identical trial subspaces `range Φ₁ = range Φ₂` and identical test
subspaces `range Ψ₁ = range Ψ₂` coincide. -/
theorem obliqueProj_eq_of_range_eq {Φ₁ Φ₂ Ψ₁ Ψ₂ : Matrix (Fin n) (Fin r) ℝ}
    (hbi₁ : IsUnit (Ψ₁ᵀ * Φ₁))
    (hΦ : LinearMap.range Φ₁.mulVecLin = LinearMap.range Φ₂.mulVecLin)
    (hΨ : LinearMap.range Ψ₁.mulVecLin = LinearMap.range Ψ₂.mulVecLin) :
    obliqueProj Φ₁ Ψ₁ = obliqueProj Φ₂ Ψ₂ := by
  classical
  obtain ⟨K, hK⟩ := range_colMatrix_mulVec_injective_le hΦ.le
  obtain ⟨M, hM⟩ := range_colMatrix_mulVec_injective_le hΨ.le
  have hbiK : IsUnit K := by
    have hprod : IsUnit (Mᵀ * (Ψ₂ᵀ * Φ₂) * K) := by
      simpa only [hK, hM, Matrix.transpose_mul, Matrix.mul_assoc] using hbi₁
    have hdet : IsUnit (Mᵀ.det * (Ψ₂ᵀ * Φ₂).det * K.det) := by
      simpa only [Matrix.det_mul] using (Matrix.isUnit_iff_isUnit_det _).mp hprod
    exact (Matrix.isUnit_iff_isUnit_det K).mpr (isUnit_of_mul_isUnit_right hdet)
  have hbiMT : IsUnit Mᵀ := by
    have hprod : IsUnit (Mᵀ * (Ψ₂ᵀ * Φ₂) * K) := by
      simpa only [hK, hM, Matrix.transpose_mul, Matrix.mul_assoc] using hbi₁
    have hdet : IsUnit (Mᵀ.det * (Ψ₂ᵀ * Φ₂).det * K.det) := by
      simpa only [Matrix.det_mul] using (Matrix.isUnit_iff_isUnit_det _).mp hprod
    exact (Matrix.isUnit_iff_isUnit_det Mᵀ).mpr
      (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hdet))
  have hdetK : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hbiK
  have hdetMT : IsUnit Mᵀ.det := (Matrix.isUnit_iff_isUnit_det Mᵀ).mp hbiMT
  rw [obliqueProj_def, obliqueProj_def, hK, hM, Matrix.transpose_mul]
  have hinv : (Mᵀ * Ψ₂ᵀ * (Φ₂ * K))⁻¹ = K⁻¹ * (Ψ₂ᵀ * Φ₂)⁻¹ * (Mᵀ)⁻¹ := by
    calc (Mᵀ * Ψ₂ᵀ * (Φ₂ * K))⁻¹
        = ((Mᵀ * (Ψ₂ᵀ * Φ₂)) * K)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = K⁻¹ * (Mᵀ * (Ψ₂ᵀ * Φ₂))⁻¹ := Matrix.mul_inv_rev _ _
      _ = K⁻¹ * ((Ψ₂ᵀ * Φ₂)⁻¹ * (Mᵀ)⁻¹) := by rw [Matrix.mul_inv_rev]
      _ = K⁻¹ * (Ψ₂ᵀ * Φ₂)⁻¹ * (Mᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
  rw [hinv]
  calc Φ₂ * K * (K⁻¹ * (Ψ₂ᵀ * Φ₂)⁻¹ * (Mᵀ)⁻¹) * (Mᵀ * Ψ₂ᵀ)
      = Φ₂ * (K * K⁻¹) * (Ψ₂ᵀ * Φ₂)⁻¹ * ((Mᵀ)⁻¹ * Mᵀ) * Ψ₂ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = Φ₂ * (Ψ₂ᵀ * Φ₂)⁻¹ * Ψ₂ᵀ := by
        rw [Matrix.mul_nonsing_inv K hdetK, Matrix.nonsing_inv_mul Mᵀ hdetMT,
          Matrix.mul_one, Matrix.mul_one]

/-- The oblique projector `obliqueProj Φ Ψ` is symmetric (an orthogonal projector onto
`range Φ`) if and only if `range Ψ = range Φ`. -/
theorem isSymm_obliqueProj_iff_range_eq {Φ Ψ : Matrix (Fin n) (Fin r) ℝ}
    (hbi : IsUnit (Ψᵀ * Φ)) :
    (obliqueProj Φ Ψ).IsSymm ↔ LinearMap.range Ψ.mulVecLin = LinearMap.range Φ.mulVecLin := by
  classical
  have hΦΨ := mulVec_injective_of_isUnit_inner hbi
  constructor
  · intro hsymm
    have hsub : LinearMap.range Φ.mulVecLin ≤ LinearMap.range Ψ.mulVecLin := by
      rw [← range_obliqueProj_mulVecLin hbi, ← hsymm.eq, obliqueProj_def,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    refine (Submodule.eq_of_le_of_finrank_eq hsub ?_).symm
    change Φ.rank = Ψ.rank
    rw [(Matrix.rank_eq_card_iff_mulVec_injective Φ).mpr hΦΨ.1,
      (Matrix.rank_eq_card_iff_mulVec_injective Ψ).mpr hΦΨ.2]
  · intro hrange
    rw [obliqueProj_eq_of_range_eq hbi rfl hrange]
    rw [Matrix.IsSymm, obliqueProj_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]

/-- **Petrov–Galerkin reduced-order ODE equivalence (`§2`, eqs. `(1)–(2)`, `L374`)**:
lifting a reduced trajectory solving `z' = Ψᵀ f(Φ (Ψᵀ Φ)⁻¹ z, u)` yields a trajectory
`x̂(t) = Φ (Ψᵀ Φ)⁻¹ z(t) ∈ range Φ` satisfying `x̂' = ℙ f(x̂, u)` with `Ψᵀ x̂ = z`, and
conversely any trajectory in `range Φ` solving `x̂' = ℙ f(x̂, u)` projects via `z = Ψᵀ x̂` to a
solution of the Petrov–Galerkin ROM. -/
theorem petrovGalerkin_trajectory_equiv {m : ℕ} {Φ Ψ : Matrix (Fin n) (Fin r) ℝ}
    (hbi : IsUnit (Ψᵀ * Φ)) (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (u : ℝ → Fin m → ℝ) :
    (∀ z : ℝ → Fin r → ℝ,
      (∀ t, HasDerivAt z (encoderMatrix Ψ *ᵥ f (decoderMatrix Φ Ψ *ᵥ z t) (u t)) t) →
      (∀ t, HasDerivAt (fun s ↦ decoderMatrix Φ Ψ *ᵥ z s)
        (obliqueProj Φ Ψ *ᵥ f (decoderMatrix Φ Ψ *ᵥ z t) (u t)) t) ∧
      (∀ t, encoderMatrix Ψ *ᵥ (decoderMatrix Φ Ψ *ᵥ z t) = z t) ∧
      (∀ t, decoderMatrix Φ Ψ *ᵥ z t ∈ LinearMap.range Φ.mulVecLin)) ∧
    (∀ x : ℝ → Fin n → ℝ,
      (∀ t, x t ∈ LinearMap.range Φ.mulVecLin) →
      (∀ t, HasDerivAt x (obliqueProj Φ Ψ *ᵥ f (x t) (u t)) t) →
      (∀ t, HasDerivAt (fun s ↦ encoderMatrix Ψ *ᵥ x s)
        (encoderMatrix Ψ *ᵥ f (decoderMatrix Φ Ψ *ᵥ (encoderMatrix Ψ *ᵥ x t)) (u t)) t) ∧
      (∀ t, decoderMatrix Φ Ψ *ᵥ (encoderMatrix Ψ *ᵥ x t) = x t)) := by
  have hdet : IsUnit (Ψᵀ * Φ).det := (Matrix.isUnit_iff_isUnit_det _).mp hbi
  have hL_deriv : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) {w : ℝ → Fin b → ℝ}
      {w' : Fin b → ℝ} {t : ℝ}, HasDerivAt w w' t →
      HasDerivAt (fun s ↦ M *ᵥ w s) (M *ᵥ w') t := fun {a b} M {w w' t} hw ↦ by
    rw [hasDerivAt_pi] at hw ⊢
    intro i
    simpa only [Matrix.mulVec, dotProduct] using
      HasDerivAt.fun_sum fun j _ ↦ (hw j).const_mul (M i j)
  constructor
  · intro z hz
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · simpa only [obliqueProj_eq_decoder_mul_encoder, Matrix.mulVec_mulVec] using
        hL_deriv (decoderMatrix Φ Ψ) (hz t)
    · rw [Matrix.mulVec_mulVec, encoder_mul_decoder_eq_one hbi, Matrix.one_mulVec]
    · exact ⟨(Ψᵀ * Φ)⁻¹ *ᵥ z t, by
        simp only [decoderMatrix_def, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩
  · intro x hx_mem hx
    have hx_eq : ∀ t, decoderMatrix Φ Ψ *ᵥ (encoderMatrix Ψ *ᵥ x t) = x t := fun t ↦ by
      obtain ⟨c, hc⟩ := hx_mem t
      change Φ *ᵥ c = x t at hc
      rw [Matrix.mulVec_mulVec, ← obliqueProj_eq_decoder_mul_encoder, ← hc, obliqueProj_def,
        Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
        Matrix.mul_one]
    refine ⟨fun t ↦ ?_, hx_eq⟩
    rw [hx_eq t]
    have h1 := hL_deriv (encoderMatrix Ψ) (hx t)
    simpa only [obliqueProj_eq_decoder_mul_encoder, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      encoder_mul_decoder_eq_one hbi, Matrix.one_mul] using h1

end ObliqueProjectors

/-! ### 2. Orthogonal Projections and Principal Angles (§2.1.1 & Definition 1) -/

section OrthogonalProjAndAngles

variable {n l r r₁ r₂ : ℕ}

/-- The orthogonal projector `M * M.pinv : Matrix (Fin n) (Fin n) ℝ` onto the column space
`range M.toEuclideanLin`, defined unconditionally via the Moore–Penrose pseudoinverse and equal
to `M (Mᵀ M)⁻¹ Mᵀ` when `M` has full column rank. -/
noncomputable def orthProjRange (M : Matrix (Fin n) (Fin l) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  M * M.pinv

/-- Definitional expansion of `orthProjRange`. -/
theorem orthProjRange_def (M : Matrix (Fin n) (Fin l) ℝ) : orthProjRange M = M * M.pinv := by rfl

/-- When `M` has full column rank (`Function.Injective M.mulVec`), `orthProjRange M` reduces to
`M * (Mᵀ * M)⁻¹ * Mᵀ`. -/
theorem orthProjRange_eq_of_mulVec_injective {M : Matrix (Fin n) (Fin l) ℝ}
    (hM : Function.Injective M.mulVec) :
    orthProjRange M = M * (Mᵀ * M)⁻¹ * Mᵀ := by
  rw [orthProjRange_def, Matrix.pinv_eq_of_mulVec_injective hM,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

/-- `orthProjRange M` is symmetric. -/
theorem isSymm_orthProjRange (M : Matrix (Fin n) (Fin l) ℝ) : (orthProjRange M).IsSymm := by
  simpa only [orthProjRange_def, Matrix.IsSymm, Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isHermitian_mul_pinv M

/-- `orthProjRange M` is idempotent. -/
@[simp, grind =]
theorem orthProjRange_mul_self (M : Matrix (Fin n) (Fin l) ℝ) :
    orthProjRange M * orthProjRange M = orthProjRange M := by
  rw [orthProjRange_def, Matrix.mul_assoc, ← Matrix.mul_assoc M.pinv M M.pinv,
    Matrix.pinv_mul_self_mul_pinv]

/-- `(1 - orthProjRange M)` is symmetric. -/
theorem isSymm_one_sub_orthProjRange (M : Matrix (Fin n) (Fin l) ℝ) :
    (1 - orthProjRange M).IsSymm :=
  Matrix.isSymm_one.sub (isSymm_orthProjRange M)

/-- `(1 - orthProjRange M)` is idempotent. -/
@[simp, grind =]
theorem one_sub_orthProjRange_mul_self (M : Matrix (Fin n) (Fin l) ℝ) :
    (1 - orthProjRange M) * (1 - orthProjRange M) = 1 - orthProjRange M := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, orthProjRange_mul_self, sub_self, sub_zero]

/-- `orthProjRange M * M = M`. -/
@[simp, grind =]
theorem orthProjRange_mul_eq_self (M : Matrix (Fin n) (Fin l) ℝ) :
    orthProjRange M * M = M :=
  Matrix.mul_pinv_mul_self M

/-- `(1 - orthProjRange M) * M = 0`. -/
@[simp, grind =]
theorem one_sub_orthProjRange_mul_eq_zero (M : Matrix (Fin n) (Fin l) ℝ) :
    (1 - orthProjRange M) * M = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, orthProjRange_mul_eq_self, sub_self]

/-- For an orthonormal-column matrix `Q`, `orthProjRange Q = Q * Qᵀ`. -/
theorem orthProjRange_eq_mul_transpose_of_isOrthonormalCols {Q : Matrix (Fin n) (Fin l) ℝ}
    (hQ : Q.IsOrthonormalCols) :
    orthProjRange Q = Q * Qᵀ := by
  rw [orthProjRange_eq_of_mulVec_injective hQ.mulVec_injective,
    Matrix.isOrthonormalCols_iff.mp hQ, inv_one, Matrix.mul_one]

/-- `(orthProjRange M).toEuclideanLin` coincides with the orthogonal projection onto
`LinearMap.range M.toEuclideanLin`. -/
theorem toEuclideanLin_orthProjRange_eq_starProjection (M : Matrix (Fin n) (Fin l) ℝ) :
    LinearMap.toContinuousLinearMap (orthProjRange M).toEuclideanLin =
      (LinearMap.range M.toEuclideanLin).starProjection := by
  classical
  let K := LinearMap.range M.toEuclideanLin
  have hmem_range : ∀ w : EuclideanSpace ℝ (Fin n),
      (orthProjRange M).toEuclideanLin w ∈ K := fun w ↦
    ⟨M.pinv.toEuclideanLin w, by rw [← mul_toEuclideanLin_apply', ← orthProjRange_def]⟩
  have hfix : ∀ u ∈ K, (orthProjRange M).toEuclideanLin u = u := by
    rintro _ ⟨y, rfl⟩
    rw [← mul_toEuclideanLin_apply', orthProjRange_mul_eq_self]
  have hker : ∀ v ∈ Kᗮ, (orthProjRange M).toEuclideanLin v = 0 := fun v hv ↦ by
    have hsymm : (orthProjRange M)ᴴ = orthProjRange M := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (isSymm_orthProjRange M).eq
    have hzero :
        ⟪(orthProjRange M).toEuclideanLin v, (orthProjRange M).toEuclideanLin v⟫_ℝ = 0 := by
      have hadj : ⟪(orthProjRange M).toEuclideanLin v, (orthProjRange M).toEuclideanLin v⟫_ℝ =
          ⟪v, (orthProjRange M).toEuclideanLin ((orthProjRange M).toEuclideanLin v)⟫_ℝ := by
        nth_rw 2 [← hsymm]
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
          real_inner_comm]
      rw [hadj]
      exact inner_eq_zero_symm.mp (hv _ (hmem_range _))
    exact inner_self_eq_zero.mp hzero
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hdecomp : x = K.starProjection x + Kᗮ.starProjection x := by
    rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
  change (orthProjRange M).toEuclideanLin x = K.starProjection x
  conv_lhs => rw [hdecomp]
  rw [map_add, hfix _ (Submodule.starProjection_apply_mem K x),
    hker _ (Submodule.starProjection_apply_mem Kᗮ x), add_zero]

/-- `(1 - orthProjRange M).toEuclideanLin` coincides with the orthogonal projection onto
`(LinearMap.range M.toEuclideanLin)ᗮ`. -/
theorem toEuclideanLin_one_sub_orthProjRange_eq_starProjection (M : Matrix (Fin n) (Fin l) ℝ) :
    LinearMap.toContinuousLinearMap (1 - orthProjRange M).toEuclideanLin =
      (LinearMap.range M.toEuclideanLin)ᗮ.starProjection := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h1 := ContinuousLinearMap.ext_iff.mp (toEuclideanLin_orthProjRange_eq_starProjection M) x
  have h2 := Submodule.starProjection_orthogonal_val (K := LinearMap.range M.toEuclideanLin) x
  change (1 - orthProjRange M).toEuclideanLin x = _
  rw [map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply', h2]
  exact congrArg (x - ·) h1

/-- Right-multiplying `M` by `posSemidefRpow s S` (for `S.PosDef`) preserves the column space
`LinearMap.range M.toEuclideanLin`. -/
theorem range_mul_posSemidefRpow_eq {M : Matrix (Fin n) (Fin r) ℝ}
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosDef) (s : ℝ) :
    LinearMap.range (M * Matrix.posSemidefRpow s S).toEuclideanLin =
      LinearMap.range M.toEuclideanLin :=
  range_mul_isUnit_toEuclideanLin M (Matrix.posSemidefRpow_posDef hS s).isUnit

/-- Left-multiplying `M` by `posSemidefRpow (-(1/2)) S` equals left-multiplying by
`posSemidefRpow (1/2) S⁻¹` for positive definite `S`. -/
theorem posSemidefRpow_neg_half_eq_posSemidefRpow_half_inv {S : Matrix (Fin r) (Fin r) ℝ}
    (hS : S.PosDef) :
    Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S = Matrix.posSemidefRpow (1 / 2 : ℝ) S⁻¹ := by
  have hinv_pd : S⁻¹.PosDef := hS.inv
  have hinv_eq : Matrix.posSemidefRpow (-1 : ℝ) S = S⁻¹ := by
    have hmul : Matrix.posSemidefRpow (-1 : ℝ) S * S = 1 := by
      calc Matrix.posSemidefRpow (-1 : ℝ) S * S
          = Matrix.posSemidefRpow (-1 : ℝ) S * Matrix.posSemidefRpow 1 S := by
            rw [Matrix.posSemidefRpow_one hS.isHermitian]
        _ = Matrix.posSemidefRpow 0 S := by
            rw [Matrix.posSemidefRpow_mul_posSemidefRpow hS.posSemidef, neg_add_cancel]
        _ = 1 := Matrix.posSemidefRpow_zero_of_posDef hS
    exact (Matrix.inv_eq_left_inv hmul).symm
  have hsq : Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S *
      Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S = S⁻¹ := by
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hS.posSemidef,
      show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, hinv_eq]
  have hsq2 : Matrix.posSemidefRpow (1 / 2 : ℝ) S⁻¹ *
      Matrix.posSemidefRpow (1 / 2 : ℝ) S⁻¹ = S⁻¹ :=
    toEuclideanLin_posSemidefRpow_half_sq hinv_pd.posSemidef
  have hL_pd := Matrix.posSemidefRpow_posDef hS (-(1 / 2 : ℝ))
  have hR_pd := Matrix.posSemidefRpow_posDef hinv_pd (1 / 2 : ℝ)
  have hcfc_l : CFC.sqrt S⁻¹ = Matrix.posSemidefRpow (-(1 / 2 : ℝ)) S := by
    rw [CFC.sqrt_eq_iff _ _ hinv_pd.posSemidef.nonneg hL_pd.posSemidef.nonneg]
    exact hsq
  have hcfc_r : CFC.sqrt S⁻¹ = Matrix.posSemidefRpow (1 / 2 : ℝ) S⁻¹ := by
    rw [CFC.sqrt_eq_iff _ _ hinv_pd.posSemidef.nonneg hR_pd.posSemidef.nonneg]
    exact hsq2
  exact hcfc_l.symm.trans hcfc_r

/-- Whitening `N (Nᵀ N)⁻¹/²` by `(Nᵀ N)⁻¹/²` yields an orthonormal-column matrix whenever `N` has
full column rank. -/
theorem isOrthonormalCols_mul_posSemidefRpow_neg_half {N : Matrix (Fin n) (Fin r) ℝ}
    (hN : Function.Injective N.mulVec) :
    (N * Matrix.posSemidefRpow (-(1 / 2 : ℝ)) (Nᵀ * N)).IsOrthonormalCols := by
  have hG : (Nᵀ * N).PosDef := posDef_transpose_mul_self_of_mulVec_injective hN
  set R := Matrix.posSemidefRpow (-(1 / 2 : ℝ)) (Nᵀ * N)
  have hR_symm : Rᵀ = R := (Matrix.isSymm_posSemidefRpow _ _).eq
  rw [Matrix.isOrthonormalCols_iff]
  calc (N * R)ᵀ * (N * R)
      = R * (Nᵀ * N) * R := by rw [Matrix.transpose_mul, hR_symm]; simp only [Matrix.mul_assoc]
    _ = R * Matrix.posSemidefRpow (1 : ℝ) (Nᵀ * N) * R := by
        rw [Matrix.posSemidefRpow_one hG.isHermitian]
    _ = Matrix.posSemidefRpow (-(1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ)) (Nᵀ * N) := by
        rw [Matrix.posSemidefRpow_mul_posSemidefRpow hG.posSemidef,
          Matrix.posSemidefRpow_mul_posSemidefRpow hG.posSemidef]
    _ = 1 := by
        rw [show -(1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ) = 0 by ring,
          Matrix.posSemidefRpow_zero_of_posDef hG]

/-- The largest principal angle `θ_max(M, N) ∈ [0, π / 2]` between `range M` and `range N` in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def maxPrincipalAngleMat (M : Matrix (Fin n) (Fin r₁) ℝ)
    (N : Matrix (Fin n) (Fin r₂) ℝ) : ℝ :=
  (LinearMap.range M.toEuclideanLin).maxPrincipalAngle (LinearMap.range N.toEuclideanLin)

/-- Definitional expansion of `maxPrincipalAngleMat`. -/
theorem maxPrincipalAngleMat_def (M : Matrix (Fin n) (Fin r₁) ℝ)
    (N : Matrix (Fin n) (Fin r₂) ℝ) :
    maxPrincipalAngleMat M N =
      (LinearMap.range M.toEuclideanLin).maxPrincipalAngle (LinearMap.range N.toEuclideanLin) := by
  rfl

/-- The `S`-weighted largest principal angle `θ_max^S(M, N) := θ_max(S¹/² M, S¹/² N)` measured in
the inner product `⟨a, b⟩_S = aᵀ S b`. -/
noncomputable def weightedMaxPrincipalAngleMat (S : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin r₁) ℝ) (N : Matrix (Fin n) (Fin r₂) ℝ) : ℝ :=
  maxPrincipalAngleMat (Matrix.posSemidefRpow (1 / 2 : ℝ) S * M)
    (Matrix.posSemidefRpow (1 / 2 : ℝ) S * N)

/-- Definitional expansion of `weightedMaxPrincipalAngleMat`. -/
theorem weightedMaxPrincipalAngleMat_def (S : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin r₁) ℝ) (N : Matrix (Fin n) (Fin r₂) ℝ) :
    weightedMaxPrincipalAngleMat S M N =
      maxPrincipalAngleMat (Matrix.posSemidefRpow (1 / 2 : ℝ) S * M)
        (Matrix.posSemidefRpow (1 / 2 : ℝ) S * N) := by rfl

/-- The square root factor `S¹/² = posSemidefRpow (1/2) S` induces the `S`-inner product
`(S¹/² a) ⬝ᵥ (S¹/² b) = a ⬝ᵥ (S *ᵥ b)` for any positive semidefinite `S`. -/
theorem dotProduct_posSemidefRpow_half_mulVec {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (a b : Fin n → ℝ) :
    (Matrix.posSemidefRpow (1 / 2 : ℝ) S *ᵥ a) ⬝ᵥ (Matrix.posSemidefRpow (1 / 2 : ℝ) S *ᵥ b) =
      a ⬝ᵥ (S *ᵥ b) := by
  have hsymm : (Matrix.posSemidefRpow (1 / 2 : ℝ) S)ᵀ = Matrix.posSemidefRpow (1 / 2 : ℝ) S :=
    (Matrix.isSymm_posSemidefRpow _ _).eq
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hsymm,
    toEuclideanLin_posSemidefRpow_half_sq hS, ← Matrix.dotProduct_mulVec]

/-- Symmetry of `maxPrincipalAngleMat`. -/
theorem maxPrincipalAngleMat_comm (M : Matrix (Fin n) (Fin r₁) ℝ)
    (N : Matrix (Fin n) (Fin r₂) ℝ) :
    maxPrincipalAngleMat M N = maxPrincipalAngleMat N M :=
  Submodule.maxPrincipalAngle_comm _ _

/-- Nonnegativity of `maxPrincipalAngleMat`. -/
theorem maxPrincipalAngleMat_nonneg (M : Matrix (Fin n) (Fin r₁) ℝ)
    (N : Matrix (Fin n) (Fin r₂) ℝ) :
    0 ≤ maxPrincipalAngleMat M N :=
  Submodule.maxPrincipalAngle_nonneg _ _

/-- `maxPrincipalAngleMat M N = 0` iff `range M.toEuclideanLin = range N.toEuclideanLin`. -/
theorem maxPrincipalAngleMat_eq_zero_iff (M : Matrix (Fin n) (Fin r₁) ℝ)
    (N : Matrix (Fin n) (Fin r₂) ℝ) :
    maxPrincipalAngleMat M N = 0 ↔
      LinearMap.range M.toEuclideanLin = LinearMap.range N.toEuclideanLin :=
  Submodule.maxPrincipalAngle_eq_zero_iff _ _

/-- For positive definite `S`, `weightedMaxPrincipalAngleMat S M N = 0` iff
`range M.toEuclideanLin = range N.toEuclideanLin`. -/
theorem weightedMaxPrincipalAngleMat_eq_zero_iff {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (M : Matrix (Fin n) (Fin r₁) ℝ) (N : Matrix (Fin n) (Fin r₂) ℝ) :
    weightedMaxPrincipalAngleMat S M N = 0 ↔
      LinearMap.range M.toEuclideanLin = LinearMap.range N.toEuclideanLin := by
  have hS_unit : IsUnit (Matrix.posSemidefRpow (1 / 2 : ℝ) S) :=
    (Matrix.posSemidefRpow_posDef hS (1 / 2 : ℝ)).isUnit
  have hdet : IsUnit (Matrix.posSemidefRpow (1 / 2 : ℝ) S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hS_unit
  rw [weightedMaxPrincipalAngleMat_def, maxPrincipalAngleMat_eq_zero_iff]
  constructor
  · intro h
    ext x
    let y : EuclideanSpace ℝ (Fin n) := (Matrix.posSemidefRpow (1 / 2 : ℝ) S).toEuclideanLin x
    have hy : y ∈ LinearMap.range (Matrix.posSemidefRpow (1 / 2 : ℝ) S * M).toEuclideanLin ↔
        y ∈ LinearMap.range (Matrix.posSemidefRpow (1 / 2 : ℝ) S * N).toEuclideanLin := by
      rw [h]
    have hinj : Function.Injective (Matrix.posSemidefRpow (1 / 2 : ℝ) S).toEuclideanLin := by
      intro a b hab
      have h1 := congrArg (Matrix.posSemidefRpow (1 / 2 : ℝ) S)⁻¹.toEuclideanLin hab
      rwa [← mul_toEuclideanLin_apply', ← mul_toEuclideanLin_apply',
        Matrix.nonsing_inv_mul _ hdet, one_toEuclideanLin_apply', one_toEuclideanLin_apply'] at h1
    constructor
    · rintro ⟨a, ha⟩
      have hya : y ∈ LinearMap.range (Matrix.posSemidefRpow (1 / 2 : ℝ) S * M).toEuclideanLin :=
        ⟨a, by rw [mul_toEuclideanLin_apply', ha]⟩
      obtain ⟨b, hb⟩ := hy.mp hya
      rw [mul_toEuclideanLin_apply'] at hb
      exact ⟨b, hinj hb⟩
    · rintro ⟨b, hb⟩
      have hyb : y ∈ LinearMap.range (Matrix.posSemidefRpow (1 / 2 : ℝ) S * N).toEuclideanLin :=
        ⟨b, by rw [mul_toEuclideanLin_apply', hb]⟩
      obtain ⟨a, ha⟩ := hy.mpr hyb
      rw [mul_toEuclideanLin_apply'] at ha
      exact ⟨a, hinj ha⟩
  · intro h
    rw [show LinearMap.range (Matrix.posSemidefRpow (1 / 2 : ℝ) S * M).toEuclideanLin =
        (LinearMap.range M.toEuclideanLin).map (Matrix.posSemidefRpow (1 / 2 : ℝ) S).toEuclideanLin
        from by ext z; simp,
      show LinearMap.range (Matrix.posSemidefRpow (1 / 2 : ℝ) S * N).toEuclideanLin =
        (LinearMap.range N.toEuclideanLin).map (Matrix.posSemidefRpow (1 / 2 : ℝ) S).toEuclideanLin
        from by ext z; simp, h]

/-- For equal-column matrices `M, N` of full column rank,
`sin θ_max(M, N) = ‖(I - ℙ_M) N (Nᵀ N)⁻¹/²‖` in spectral norm. -/
theorem sin_maxPrincipalAngleMat_eq_spectralNorm {M N : Matrix (Fin n) (Fin r) ℝ}
    (hM : Function.Injective M.mulVec) (hN : Function.Injective N.mulVec) :
    Real.sin (maxPrincipalAngleMat M N) =
      Matrix.spectralNorm
        ((1 - orthProjRange M) * N * Matrix.posSemidefRpow (-(1 / 2 : ℝ)) (Nᵀ * N)) := by
  classical
  let Q := N * Matrix.posSemidefRpow (-(1 / 2 : ℝ)) (Nᵀ * N)
  have hQ_orth : Q.IsOrthonormalCols := isOrthonormalCols_mul_posSemidefRpow_neg_half hN
  have hQ_range : LinearMap.range Q.toEuclideanLin = LinearMap.range N.toEuclideanLin :=
    range_mul_posSemidefRpow_eq (posDef_transpose_mul_self_of_mulVec_injective hN) _
  have hfin : Module.finrank ℝ (LinearMap.range M.toEuclideanLin) =
      Module.finrank ℝ (LinearMap.range N.toEuclideanLin) := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin,
      (Matrix.rank_eq_card_iff_mulVec_injective M).mpr hM,
      (Matrix.rank_eq_card_iff_mulVec_injective N).mpr hN]
  have hgap_congr : ∀ {U₁ U₂ V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
      [U₁.HasOrthogonalProjection] [U₂.HasOrthogonalProjection] [V.HasOrthogonalProjection],
      U₁ = U₂ → U₁.directedProjectionGap V = U₂.directedProjectionGap V := by
    rintro U _ V _ _ _ rfl; rfl
  have hcomp_eq :
      (LinearMap.toContinuousLinearMap (1 - orthProjRange M).toEuclideanLin) ∘L
          (LinearMap.toContinuousLinearMap (Q * Qᵀ).toEuclideanLin) =
        LinearMap.toContinuousLinearMap (((1 - orthProjRange M) * Q) * Qᵀ).toEuclideanLin :=
    ContinuousLinearMap.ext fun x ↦ by
      change (1 - orthProjRange M).toEuclideanLin ((Q * Qᵀ).toEuclideanLin x) =
        (((1 - orthProjRange M) * Q) * Qᵀ).toEuclideanLin x
      rw [← mul_toEuclideanLin_apply' (1 - orthProjRange M) (Q * Qᵀ) x]
      exact congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.toEuclideanLin x)
        (Matrix.mul_assoc (1 - orthProjRange M) Q Qᵀ).symm
  rw [maxPrincipalAngleMat_def, Submodule.sin_maxPrincipalAngle,
    Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq _ _ hfin,
    Submodule.directedProjectionGap_comm_of_finrank_eq _ _ hfin,
    hgap_congr hQ_range.symm, Submodule.directedProjectionGap_def,
    ← hQ_orth.toEuclideanLin_mul_transpose_eq_starProjection,
    ← toEuclideanLin_one_sub_orthProjRange_eq_starProjection M, hcomp_eq,
    ← Matrix.spectralNorm_def, hQ_orth.spectralNorm_mul_transpose_right]
  simp only [Q, Matrix.mul_assoc]

end OrthogonalProjAndAngles

end Papers.arxiv_2610_15219
