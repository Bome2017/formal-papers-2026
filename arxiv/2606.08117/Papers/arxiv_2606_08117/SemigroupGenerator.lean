module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Berthier, Gabriel Niebel, Edoardo
   Provenzi, "Markovian dynamics of single-rebit open quantum systems with applications to
   colour perception", arXiv:2606.08117 (v1), https://arxiv.org/abs/2606.08117v1, DOI:
   https://doi.org/10.1007/s10773-026-06379-1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Papers.arxiv_2606_08117.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Normed.Operator.Mul
import TauCeti.Analysis.Semigroups.UniformlyContinuous

/-!
# Linear Extensions, Semigroup Generators, and Markovian Rebit Channels

This module builds on `Papers.arxiv_2606_08117.Defs` to establish:

* **Linear extensions and Bell-basis Choi matrix**: `rebitLinearMap`, `bellChoiMatrix`, and the
  complete-positivity consequences showing when `Matrix.IsCompletelyPositiveMap` implies
  `PreservesBlochDisk` and `SatisfiesChannelConstraints` (with a counterexample via
  `Matrix.unitaryChannel sigma3` when `λ₁, λ₂ < 0` and `λ₃ ≠ 0`, and the converse witness
  `exists_satisfiesChannelConstraints_not_exists_isCompletelyPositiveMap`).
* **Homogeneous affine matrices and matrix semigroup generators**: `eq_and_eq_of_eqOn_blochDisk`,
  `homogAffineMat`, `homogGenMat`, and the generator theorem on finite matrices via
  `TauCeti.Semigroups.StronglyContinuousSemigroup`.
* **Markovian rebit channels**: generator existence (`MarkovianRebitChannel.exists_generator`),
  determinant positivity (`det_linMat_pos`), strict positivity `0 < λᵢ(t) ≤ 1`, initial-value
  identities `λ₁(0) = λ₂(0) = 1`, `w(0) = 0`, `R₁(0) = R₂(0)⁻¹`, and the conjugation reduction
  `MarkovianRebitChannel.conjChannel` with vanishing initial angles `θ₁'(0) = θ₂'(0) = 0`.

## Main declarations (in `Papers.arxiv_2606_08117`)

* `rebitLinearMap`, `bellChoiMatrix`
* `satisfiesChannelConstraints_of_isCompletelyPositiveMap_rebitLinearMap_zero`
* `satisfiesChannelConstraints_of_isCompletelyPositiveMap_rebitLinearMap_of_nonneg`
* `exists_isCompletelyPositiveMap_rebitLinearMap_not_satisfiesChannelConstraints`
* `exists_satisfiesChannelConstraints_not_exists_isCompletelyPositiveMap`
* `homogGenMat`
* `MarkovianRebitChannel.exists_generator`, `MarkovianRebitChannel.conjChannel`

## Source correspondence

* `arXiv:2606.08117v1`, Section 2.1 (`eq:gen`, `eq:rebitmarkov`, `eq:matexpC`) and Section 2.2
  (`eq:incondCA`, `eq:deftildeC`, `eq:CfromtildeC`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08117

open Matrix
open scoped InnerProductSpace

/-! ### Part 1: Linear extensions and Bell-basis Choi positivity -/

/-- Linear extension of a rebit affine map `v ↦ M v + W` to all `2 × 2` real matrices with
skew-symmetric scaling factor `lam₃` on `sigma3`. -/
def rebitLinearMap (M : Matrix (Fin 2) (Fin 2) ℝ) (W : EuclideanSpace ℝ (Fin 2)) (lam₃ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun X :=
    (X.trace / 2) • (sigma0 + W 0 • sigma1 + W 1 • sigma2) +
      ((X * sigma1).trace / 2) • (M 0 0 • sigma1 + M 1 0 • sigma2) +
      ((X * sigma2).trace / 2) • (M 0 1 • sigma1 + M 1 1 • sigma2) +
      ((X * sigma3ᵀ).trace / 2) • (lam₃ • sigma3)
  map_add' X Y := by simp only [Matrix.trace_add, add_mul, add_div, add_smul]; abel
  map_smul' c X := by
    simp only [Matrix.trace_smul, Matrix.smul_mul, smul_eq_mul, mul_div_assoc, mul_smul,
      RingHom.id_apply, smul_add]

theorem rebitLinearMap_def (M : Matrix (Fin 2) (Fin 2) ℝ) (W : EuclideanSpace ℝ (Fin 2))
    (lam₃ : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    rebitLinearMap M W lam₃ X =
      (X.trace / 2) • (sigma0 + W 0 • sigma1 + W 1 • sigma2) +
        ((X * sigma1).trace / 2) • (M 0 0 • sigma1 + M 1 0 • sigma2) +
        ((X * sigma2).trace / 2) • (M 0 1 • sigma1 + M 1 1 • sigma2) +
        ((X * sigma3ᵀ).trace / 2) • (lam₃ • sigma3) := by ext i j; rfl

@[simp] theorem rebitLinearMap_sigma0 (M : Matrix (Fin 2) (Fin 2) ℝ)
    (W : EuclideanSpace ℝ (Fin 2)) (lam₃ : ℝ) :
    rebitLinearMap M W lam₃ sigma0 = sigma0 + W 0 • sigma1 + W 1 • sigma2 := by
  simp [rebitLinearMap_def]
@[simp] theorem rebitLinearMap_sigma1 (M : Matrix (Fin 2) (Fin 2) ℝ)
    (W : EuclideanSpace ℝ (Fin 2)) (lam₃ : ℝ) :
    rebitLinearMap M W lam₃ sigma1 = M 0 0 • sigma1 + M 1 0 • sigma2 := by
  simp [rebitLinearMap_def]
@[simp] theorem rebitLinearMap_sigma2 (M : Matrix (Fin 2) (Fin 2) ℝ)
    (W : EuclideanSpace ℝ (Fin 2)) (lam₃ : ℝ) :
    rebitLinearMap M W lam₃ sigma2 = M 0 1 • sigma1 + M 1 1 • sigma2 := by
  simp [rebitLinearMap_def]
@[simp] theorem rebitLinearMap_sigma3 (M : Matrix (Fin 2) (Fin 2) ℝ)
    (W : EuclideanSpace ℝ (Fin 2)) (lam₃ : ℝ) :
    rebitLinearMap M W lam₃ sigma3 = lam₃ • sigma3 := by
  simp [rebitLinearMap_def]

@[simp] theorem rebitLinearMap_rebitDensity (M : Matrix (Fin 2) (Fin 2) ℝ)
    (W : EuclideanSpace ℝ (Fin 2)) (lam₃ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rebitLinearMap M W lam₃ (rebitDensity v) = rebitDensity (M.toEuclideanLin v + W) := by
  rw [rebitDensity_def, map_smul, map_add, map_add, map_smul, map_smul,
    rebitLinearMap_sigma0, rebitLinearMap_sigma1, rebitLinearMap_sigma2]
  ext i j; fin_cases i <;> fin_cases j <;> · simp; ring

/-- `rebitLinearMap M W lam₃` is always trace-preserving. -/
theorem isTracePreservingMap_rebitLinearMap (M : Matrix (Fin 2) (Fin 2) ℝ)
    (W : EuclideanSpace ℝ (Fin 2)) (lam₃ : ℝ) :
    Matrix.IsTracePreservingMap (rebitLinearMap M W lam₃) := by
  intro X; simp [rebitLinearMap_def, Matrix.trace_add, Matrix.trace_smul]

/-- Full `4 × 4` Bell-basis Choi matrix of `rebitLinearMap (scaleMat lam₁ lam₂) w lam₃`. -/
def bellChoiMatrix (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (lam₃ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1 + lam₁ + lam₂ + lam₃, w 0, w 1, 0],
    ![w 0, 1 + lam₁ - lam₂ - lam₃, 0, w 1],
    ![w 1, 0, 1 - lam₁ + lam₂ - lam₃, -w 0],
    ![0, w 1, -w 0, 1 - lam₁ - lam₂ + lam₃]]

theorem bellChoiMatrix_def (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (lam₃ : ℝ) :
    bellChoiMatrix lam₁ lam₂ w lam₃ =
      Matrix.of ![![1 + lam₁ + lam₂ + lam₃, w 0, w 1, 0],
        ![w 0, 1 + lam₁ - lam₂ - lam₃, 0, w 1],
        ![w 1, 0, 1 - lam₁ + lam₂ - lam₃, -w 0],
        ![0, w 1, -w 0, 1 - lam₁ - lam₂ + lam₃]] := by ext i j; rfl

private lemma isCompletelyPositiveMap_comp {m n p : Type*}
    {Ψ : Matrix n n ℝ →ₗ[ℝ] Matrix p p ℝ} {Φ : Matrix m m ℝ →ₗ[ℝ] Matrix n n ℝ}
    (hΨ : Matrix.IsCompletelyPositiveMap Ψ) (hΦ : Matrix.IsCompletelyPositiveMap Φ) :
    Matrix.IsCompletelyPositiveMap (Ψ.comp Φ) := by
  intro k X hX; rw [Matrix.idTensorMap_comp]; exact hΨ k (hΦ k hX)

private lemma isCompletelyPositiveMap_unitaryChannel {m n : Type*} [Fintype m] [Finite n]
    (U : Matrix n m ℝ) : Matrix.IsCompletelyPositiveMap (Matrix.unitaryChannel U) := by
  classical
  have : Fintype n := Fintype.ofFinite n
  intro k X hX
  let Uk : Matrix (Fin k × n) (Fin k × m) ℝ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then U p.2 q.2 else 0
  have hUkX : ∀ a q₁ : Fin k, ∀ i : n, ∀ q₂ : m,
      (Uk * X) (a, i) (q₁, q₂) = ∑ p₂ : m, U i p₂ * X (a, p₂) (q₁, q₂) := by
    intro a q₁ i q₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · exact Finset.sum_congr rfl fun p₂ _ ↦ by simp [Uk]
    · exact fun p₁ _ hp₁ ↦ Finset.sum_eq_zero fun p₂ _ ↦ by simp [Uk, hp₁.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have heq : Matrix.idTensorMap (Fin k) (Matrix.unitaryChannel U) X = Uk * X * Ukᴴ := by
    ext ⟨a, i⟩ ⟨b, j⟩
    symm; rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
    · simp only [Matrix.idTensorMap_apply, Matrix.unitaryChannel_apply]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
      rw [hUkX]; simp [Uk, Matrix.mul_apply]
    · exact fun q₁ _ hq₁ ↦ Finset.sum_eq_zero fun q₂ _ ↦ by simp [Uk, hq₁.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  rw [heq]; exact hX.mul_mul_conjTranspose_same Uk

private lemma unitaryChannel_rotMat_comp_rebitLinearMap
    (θ₁ lam₁ lam₂ θ₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (lam₃ : ℝ) :
    (Matrix.unitaryChannel (rotMat (-θ₁ / 2))).comp
      ((rebitLinearMap (rotMat θ₁ * scaleMat lam₁ lam₂ * rotMat θ₂)
          ((rotMat θ₁).toEuclideanLin w) lam₃).comp
        (Matrix.unitaryChannel (rotMat (-θ₂ / 2)))) =
      rebitLinearMap (scaleMat lam₁ lam₂) w lam₃ := by
  have hrot3 : ∀ α : ℝ, Matrix.unitaryChannel (rotMat α) sigma3 = sigma3 := by
    intro α
    have hcomm : rotMat α * sigma3 = sigma3 * rotMat α := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [Matrix.unitaryChannel_apply, conjTranspose_eq_transpose_of_trivial, hcomm,
      mul_assoc, rotMat_mul_transpose, mul_one]
  have hconj : ∀ (α : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      Matrix.unitaryChannel (rotMat α) (rebitDensity u) =
        rebitDensity ((rotMat (2 * α)).toEuclideanLin u) := by
    intro α u
    rw [Matrix.unitaryChannel_apply, conjTranspose_eq_transpose_of_trivial,
      rotMat_conj_rebitDensity]
  have hd : ∀ v : EuclideanSpace ℝ (Fin 2),
      ((Matrix.unitaryChannel (rotMat (-θ₁ / 2))).comp
        ((rebitLinearMap (rotMat θ₁ * scaleMat lam₁ lam₂ * rotMat θ₂)
            ((rotMat θ₁).toEuclideanLin w) lam₃).comp
          (Matrix.unitaryChannel (rotMat (-θ₂ / 2))))) (rebitDensity v) =
        rebitLinearMap (scaleMat lam₁ lam₂) w lam₃ (rebitDensity v) := by
    intro v
    simp only [LinearMap.comp_apply, hconj, rebitLinearMap_rebitDensity]
    congr 1
    have h2a : 2 * (-θ₂ / 2) = -θ₂ := by ring
    have h2b : 2 * (-θ₁ / 2) = -θ₁ := by ring
    rw [h2a, h2b, map_add, rotMat_neg_toEuclideanLin, toEuclideanLin_mul, toEuclideanLin_mul,
      toEuclideanLin_rotMat_neg, rotMat_neg_toEuclideanLin]
  set L := (Matrix.unitaryChannel (rotMat (-θ₁ / 2))).comp
    ((rebitLinearMap (rotMat θ₁ * scaleMat lam₁ lam₂ * rotMat θ₂)
        ((rotMat θ₁).toEuclideanLin w) lam₃).comp
      (Matrix.unitaryChannel (rotMat (-θ₂ / 2))))
  set R := rebitLinearMap (scaleMat lam₁ lam₂) w lam₃
  have hs0 : L sigma0 = R sigma0 := by
    have h0 := hd 0; rw [rebitDensity_zero_vec, map_smul, map_smul] at h0
    exact (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0)) h0
  have hs1 : L sigma1 = R sigma1 := by
    have h1 := hd (blochVec 1 0)
    have hr : rebitDensity (blochVec 1 0) = (1 / 2 : ℝ) • sigma0 + (1 / 2 : ℝ) • sigma1 := by
      simp [rebitDensity_def, smul_add]
    rw [hr, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hs0, add_right_inj] at h1
    exact (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0)) h1
  have hs2 : L sigma2 = R sigma2 := by
    have h2 := hd (blochVec 0 1)
    have hr : rebitDensity (blochVec 0 1) = (1 / 2 : ℝ) • sigma0 + (1 / 2 : ℝ) • sigma2 := by
      simp [rebitDensity_def, smul_add]
    rw [hr, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hs0, add_right_inj] at h2
    exact (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0)) h2
  have hs3 : L sigma3 = R sigma3 := by simp [L, R, hrot3]
  ext1 X; rw [matrix_eq_pauli_sum X]; simp only [map_add, map_smul, hs0, hs1, hs2, hs3]

/-- Complete positivity of `rebitLinearMap` implies `PreservesBlochDisk` for the induced
`rebitChannelAction`. -/
theorem preservesBlochDisk_of_isCompletelyPositiveMap_rebitLinearMap
    {θ₁ lam₁ lam₂ θ₂ : ℝ} {w : EuclideanSpace ℝ (Fin 2)} {lam₃ : ℝ}
    (hCP : Matrix.IsCompletelyPositiveMap
      (rebitLinearMap (rotMat θ₁ * scaleMat lam₁ lam₂ * rotMat θ₂)
        ((rotMat θ₁).toEuclideanLin w) lam₃)) :
    PreservesBlochDisk (rebitChannelAction θ₁ lam₁ lam₂ θ₂ w) := by
  rw [preservesBlochDisk_iff]
  intro v hv
  set Φ := rebitLinearMap (rotMat θ₁ * scaleMat lam₁ lam₂ * rotMat θ₂)
    ((rotMat θ₁).toEuclideanLin w) lam₃
  have hρ : (rebitDensity v).IsDensityMatrix := (isDensityMatrix_rebitDensity_iff v).mpr hv
  have hpos : (Φ (rebitDensity v)).PosSemidef := hCP.isPositiveMap hρ.posSemidef
  have htr : (Φ (rebitDensity v)).trace = 1 :=
    (isTracePreservingMap_rebitLinearMap _ _ _ (rebitDensity v)).trans hρ.trace
  have hdens : (Φ (rebitDensity v)).IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hpos, htr⟩
  rw [rebitLinearMap_rebitDensity, ← rebitChannelAction_eq_linear_add_shift,
    isDensityMatrix_rebitDensity_iff] at hdens
  exact hdens

/-- Complete positivity of `rebitLinearMap` implies positive semidefiniteness of the `4 × 4`
Bell-basis Choi matrix `bellChoiMatrix lam₁ lam₂ w lam₃`. -/
theorem posSemidef_bellChoiMatrix_of_isCompletelyPositiveMap_rebitLinearMap
    {θ₁ lam₁ lam₂ θ₂ : ℝ} {w : EuclideanSpace ℝ (Fin 2)} {lam₃ : ℝ}
    (hCP : Matrix.IsCompletelyPositiveMap
      (rebitLinearMap (rotMat θ₁ * scaleMat lam₁ lam₂ * rotMat θ₂)
        ((rotMat θ₁).toEuclideanLin w) lam₃)) :
    (bellChoiMatrix lam₁ lam₂ w lam₃).PosSemidef := by
  have hΨ : Matrix.IsCompletelyPositiveMap (rebitLinearMap (scaleMat lam₁ lam₂) w lam₃) := by
    rw [← unitaryChannel_rotMat_comp_rebitLinearMap θ₁ lam₁ lam₂ θ₂ w lam₃]
    exact isCompletelyPositiveMap_comp (isCompletelyPositiveMap_unitaryChannel _)
      (isCompletelyPositiveMap_comp hCP (isCompletelyPositiveMap_unitaryChannel _))
  let u : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = p.2 then 1 else 0
  let Ω : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := Matrix.vecMulVec u u
  have hΩ : Ω.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext p q; simp [Ω, Matrix.vecMulVec_apply, mul_comm]
    · have hsq : star x ⬝ᵥ Ω *ᵥ x = (x ⬝ᵥ u) ^ 2 := by
        simp only [Ω, Matrix.mulVec, dotProduct, star_trivial, Pi.star_apply,
          Matrix.vecMulVec_apply, sq]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hsq]; positivity
  have hC4 :
      (Matrix.idTensorMap (Fin 2) (rebitLinearMap (scaleMat lam₁ lam₂) w lam₃) Ω).PosSemidef :=
    hΨ 2 hΩ
  let B : Matrix (Fin 4) (Fin 2 × Fin 2) ℝ := fun r p ↦ match r, p with
    | 0, (0, 0) => 1 | 0, (1, 1) => 1 | 1, (0, 0) => 1 | 1, (1, 1) => -1
    | 2, (0, 1) => 1 | 2, (1, 0) => 1 | 3, (0, 1) => 1 | 3, (1, 0) => -1 | _, _ => 0
  have hB : B * (Matrix.idTensorMap (Fin 2) (rebitLinearMap (scaleMat lam₁ lam₂) w lam₃) Ω) * Bᴴ =
      bellChoiMatrix lam₁ lam₂ w lam₃ := by
    ext r s
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.idTensorMap_apply, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply]
    fin_cases r <;> fin_cases s <;>
      simp [B, u, Ω, Matrix.vecMulVec_apply, rebitLinearMap_def, Matrix.trace,
        Matrix.mul_apply, bellChoiMatrix] <;> ring
  rw [← hB]; exact hC4.mul_mul_conjTranspose_same B

/-- Complete positivity of the symmetric extension (`lam₃ = 0`) implies
`SatisfiesChannelConstraints lam₁ lam₂ w`. -/
theorem satisfiesChannelConstraints_of_isCompletelyPositiveMap_rebitLinearMap_zero
    {θ₁ lam₁ lam₂ θ₂ : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hCP : Matrix.IsCompletelyPositiveMap
      (rebitLinearMap (rotMat θ₁ * scaleMat lam₁ lam₂ * rotMat θ₂)
        ((rotMat θ₁).toEuclideanLin w) 0)) :
    SatisfiesChannelConstraints lam₁ lam₂ w := by
  have hdisk := (preservesBlochDisk_rebitChannelAction_iff θ₁ lam₁ lam₂ θ₂ w).mp
    (preservesBlochDisk_of_isCompletelyPositiveMap_rebitLinearMap hCP)
  obtain ⟨hl1, hl2, hw, hmax⟩ := bounds_of_preservesBlochDisk_affineAction hdisk
  have hbell := posSemidef_bellChoiMatrix_of_isCompletelyPositiveMap_rebitLinearMap hCP
  have hsub : (bellChoiMatrix lam₁ lam₂ w 0).submatrix Fin.castSucc Fin.castSucc =
      symmChoiMatrix lam₁ lam₂ w := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bellChoiMatrix_def]
  rw [satisfiesChannelConstraints_iff]
  refine ⟨?_, hl1, hl2, hw, hmax⟩
  rw [← hsub]; exact hbell.submatrix Fin.castSucc

/-- Complete positivity of `rebitLinearMap` for arbitrary `lam₃ : ℝ` implies
`SatisfiesChannelConstraints lam₁ lam₂ w` whenever `0 ≤ lam₁` and `0 ≤ lam₂`. -/
theorem satisfiesChannelConstraints_of_isCompletelyPositiveMap_rebitLinearMap_of_nonneg
    {θ₁ lam₁ lam₂ θ₂ : ℝ} {w : EuclideanSpace ℝ (Fin 2)} {lam₃ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hCP : Matrix.IsCompletelyPositiveMap
      (rebitLinearMap (rotMat θ₁ * scaleMat lam₁ lam₂ * rotMat θ₂)
        ((rotMat θ₁).toEuclideanLin w) lam₃)) :
    SatisfiesChannelConstraints lam₁ lam₂ w := by
  have hdisk := (preservesBlochDisk_rebitChannelAction_iff θ₁ lam₁ lam₂ θ₂ w).mp
    (preservesBlochDisk_of_isCompletelyPositiveMap_rebitLinearMap hCP)
  obtain ⟨hl1, hl2, hw, hmax⟩ := bounds_of_preservesBlochDisk_affineAction hdisk
  have hl1_le : lam₁ ≤ 1 := (abs_le.mp hl1).2
  have hl2_le : lam₂ ≤ 1 := (abs_le.mp hl2).2
  rw [satisfiesChannelConstraints_iff]
  refine ⟨?_, hl1, hl2, hw, hmax⟩
  by_cases hw0 : w = 0
  · subst hw0; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_symmChoiMatrix lam₁ lam₂ 0, fun x ↦ ?_⟩
    have hq : star x ⬝ᵥ (symmChoiMatrix lam₁ lam₂ 0) *ᵥ x =
        (1 + lam₁ + lam₂) * x 0 ^ 2 + (1 + lam₁ - lam₂) * x 1 ^ 2 +
          (1 - lam₁ + lam₂) * x 2 ^ 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [hq]
    have ha : 0 ≤ 1 + lam₁ + lam₂ := by linarith
    have hb : 0 ≤ 1 + lam₁ - lam₂ := by linarith
    have hc : 0 ≤ 1 - lam₁ + lam₂ := by linarith
    positivity
  · have hlt1 : max lam₁ lam₂ ≠ 1 := fun hm ↦ hw0 (hmax hm)
    have hl1_lt : lam₁ < 1 := lt_of_le_of_ne hl1_le fun h1 ↦ hlt1 (by rw [h1, max_eq_left hl2_le])
    have hl2_lt : lam₂ < 1 := lt_of_le_of_ne hl2_le fun h2 ↦
      hlt1 (by rw [h2, max_eq_right hl1_le])
    have ha : 0 < 1 + lam₁ + lam₂ := by linarith
    have hb : 0 < 1 + lam₁ - lam₂ := by linarith
    have hc : 0 < 1 - lam₁ + lam₂ := by linarith
    rw [posSemidef_symmChoiMatrix_iff_div ha hb hc]
    have hbell := posSemidef_bellChoiMatrix_of_isCompletelyPositiveMap_rebitLinearMap hCP
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hbell
    have hqf : ∀ v : Fin 4 → ℝ, 0 ≤
        (1 + lam₁ + lam₂ + lam₃) * v 0 ^ 2 + (1 + lam₁ - lam₂ - lam₃) * v 1 ^ 2 +
        (1 - lam₁ + lam₂ - lam₃) * v 2 ^ 2 + (1 - lam₁ - lam₂ + lam₃) * v 3 ^ 2 +
        2 * w 0 * (v 0 * v 1 - v 2 * v 3) + 2 * w 1 * (v 0 * v 2 + v 1 * v 3) := by
      intro v; have hv := hbell.2 v; convert hv using 1
      simp [bellChoiMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    set a := 1 + lam₁ + lam₂; set b := 1 + lam₁ - lam₂
    set c := 1 - lam₁ + lam₂; set d := 1 - lam₁ - lam₂
    have hb1_nn : 0 ≤ b - lam₃ := by simpa using hqf ![0, 1, 0, 0]
    have hc1_nn : 0 ≤ c - lam₃ := by simpa using hqf ![0, 0, 1, 0]
    have hd1_nn : 0 ≤ d + lam₃ := by simpa using hqf ![0, 0, 0, 1]
    have hb1_pos : 0 < b - lam₃ := by
      refine lt_of_le_of_ne hb1_nn fun h0 ↦ hw0 (ext_blochVec
        (show w 0 = 0 from by
          by_contra hne
          have ht := hqf ![1, -(a + lam₃ + 1) / (2 * w 0), 0, 0]
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            ← h0] at ht
          have : 2 * w 0 * (-(a + lam₃ + 1) / (2 * w 0)) = -(a + lam₃ + 1) := by field_simp
          linarith)
        (show w 1 = 0 from by
          by_contra hne
          have ht := hqf ![0, -(d + lam₃ + 1) / (2 * w 1), 0, 1]
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            ← h0] at ht
          have : 2 * w 1 * (-(d + lam₃ + 1) / (2 * w 1)) = -(d + lam₃ + 1) := by field_simp
          linarith))
    have hc1_pos : 0 < c - lam₃ := by
      refine lt_of_le_of_ne hc1_nn fun h0 ↦ hw0 (ext_blochVec
        (show w 0 = 0 from by
          by_contra hne
          have ht := hqf ![0, 0, (d + lam₃ + 1) / (2 * w 0), 1]
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            ← h0] at ht
          have : 2 * w 0 * ((d + lam₃ + 1) / (2 * w 0)) = d + lam₃ + 1 := by field_simp
          linarith)
        (show w 1 = 0 from by
          by_contra hne
          have ht := hqf ![1, 0, -(a + lam₃ + 1) / (2 * w 1), 0]
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            ← h0] at ht
          have : 2 * w 1 * (-(a + lam₃ + 1) / (2 * w 1)) = -(a + lam₃ + 1) := by field_simp
          linarith))
    have hb10 := hb1_pos.ne'; have hc10 := hc1_pos.ne'
    have h_ul : w 0 ^ 2 / (b - lam₃) + w 1 ^ 2 / (c - lam₃) ≤ a + lam₃ := by
      have hv := hqf ![1, -(w 0 / (b - lam₃)), -(w 1 / (c - lam₃)), 0]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hv
      have hsimp : (a + lam₃) * 1 ^ 2 + (b - lam₃) * (-(w 0 / (b - lam₃))) ^ 2 +
          (c - lam₃) * (-(w 1 / (c - lam₃))) ^ 2 + (d + lam₃) * 0 ^ 2 +
          2 * w 0 * (1 * -(w 0 / (b - lam₃)) - -(w 1 / (c - lam₃)) * 0) +
          2 * w 1 * (1 * -(w 1 / (c - lam₃)) + -(w 0 / (b - lam₃)) * 0) =
          (a + lam₃) - w 0 ^ 2 / (b - lam₃) - w 1 ^ 2 / (c - lam₃) := by field_simp; ring
      linarith
    have h_lr : w 1 ^ 2 / (b - lam₃) + w 0 ^ 2 / (c - lam₃) ≤ d + lam₃ := by
      have hv := hqf ![0, -(w 1 / (b - lam₃)), w 0 / (c - lam₃), 1]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hv
      have hsimp : (a + lam₃) * 0 ^ 2 + (b - lam₃) * (-(w 1 / (b - lam₃))) ^ 2 +
          (c - lam₃) * (w 0 / (c - lam₃)) ^ 2 + (d + lam₃) * 1 ^ 2 +
          2 * w 0 * (0 * -(w 1 / (b - lam₃)) - w 0 / (c - lam₃) * 1) +
          2 * w 1 * (0 * (w 0 / (c - lam₃)) + -(w 1 / (b - lam₃)) * 1) =
          (d + lam₃) - w 1 ^ 2 / (b - lam₃) - w 0 ^ 2 / (c - lam₃) := by field_simp; ring
      linarith
    have hpos_den_pos : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
        x / (b - lam₃) + y / (c - lam₃) = 1 / b →
        x / (c - lam₃) + y / (b - lam₃) = 1 / c → x * (a + lam₃) + y * (d + lam₃) ≤ a →
        w 0 ^ 2 / (a * b) + w 1 ^ 2 / (a * c) ≤ 1 := by
      intro x y hx hy hcb hcc hrhs
      have hdiv : w 0 ^ 2 / (a * b) + w 1 ^ 2 / (a * c) = (w 0 ^ 2 / b + w 1 ^ 2 / c) / a := by
        have ha0 := ha.ne'; field_simp
      rw [hdiv, div_le_one ha]
      calc
        w 0 ^ 2 / b + w 1 ^ 2 / c = w 0 ^ 2 * (1 / b) + w 1 ^ 2 * (1 / c) := by ring
        _ = x * (w 0 ^ 2 / (b - lam₃) + w 1 ^ 2 / (c - lam₃)) +
              y * (w 1 ^ 2 / (b - lam₃) + w 0 ^ 2 / (c - lam₃)) := by rw [← hcb, ← hcc]; ring
        _ ≤ x * (a + lam₃) + y * (d + lam₃) :=
          add_le_add (mul_le_mul_of_nonneg_left h_ul hx) (mul_le_mul_of_nonneg_left h_lr hy)
        _ ≤ a := hrhs
    rcases le_or_gt 0 lam₃ with hs | hs
    · have hbc2 : b + c = 2 := by dsimp [b, c]; ring
      have h1s : 0 < 1 - lam₃ := by linarith
      have h2s : 0 ≤ 2 - lam₃ := by linarith
      let α := (b - lam₃) * (c - lam₃) * (2 - lam₃) / (2 * b * c * (1 - lam₃))
      let β := (b - lam₃) * (c - lam₃) * lam₃ / (2 * b * c * (1 - lam₃))
      have hb0 := hb.ne'; have hc0 := hc.ne'; have h1s0 := h1s.ne'
      refine hpos_den_pos (x := α) (y := β) (by positivity) (by positivity) ?_ ?_ ?_
      · rw [show α / (b - lam₃) = (c - lam₃) * (2 - lam₃) / (2 * b * c * (1 - lam₃)) from by
            dsimp [α]; field_simp,
          show β / (c - lam₃) = (b - lam₃) * lam₃ / (2 * b * c * (1 - lam₃)) from by
            dsimp [β]; field_simp, ← add_div, div_eq_div_iff (by positivity) hb0, one_mul]
        linear_combination (norm := ring) (b * c - c * lam₃) * hbc2
      · rw [show α / (c - lam₃) = (b - lam₃) * (2 - lam₃) / (2 * b * c * (1 - lam₃)) from by
            dsimp [α]; field_simp,
          show β / (b - lam₃) = (c - lam₃) * lam₃ / (2 * b * c * (1 - lam₃)) from by
            dsimp [β]; field_simp, ← add_div, div_eq_div_iff (by positivity) hc0, one_mul]
        linear_combination (norm := ring) (b * c - b * lam₃) * hbc2
      · have hpos_den : 0 < 2 * b * c * (1 - lam₃) := by positivity
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hpos_den]
        have hid : a * (2 * b * c * (1 - lam₃)) -
            ((b - lam₃) * (c - lam₃) * (2 - lam₃) * (a + lam₃) +
              (b - lam₃) * (c - lam₃) * lam₃ * (d + lam₃)) =
            2 * lam₃ * ((lam₁ + lam₂) * (1 - lam₃) * (2 - lam₃) + 2 * (lam₁ - lam₂) ^ 2 +
              lam₃ * (1 - lam₃)) := by dsimp [a, b, c, d]; ring
        have hdiff_nn : 0 ≤ 2 * lam₃ * ((lam₁ + lam₂) * (1 - lam₃) * (2 - lam₃) +
            2 * (lam₁ - lam₂) ^ 2 + lam₃ * (1 - lam₃)) := by positivity
        linarith
    · set t := -lam₃
      have ht_pos : 0 < t := neg_pos.mpr hs
      have h1 : (c + t) * (d - t) ≤ a * b := by
        have hid : a * b - (c + t) * (d - t) = 4 * lam₁ + 2 * lam₂ * t + t ^ 2 := by
          dsimp [a, b, c, d]; ring
        have : 0 ≤ 4 * lam₁ + 2 * lam₂ * t + t ^ 2 := by positivity
        linarith
      have h2 : (b + t) * (d - t) ≤ a * c := by
        have hid : a * c - (b + t) * (d - t) = 4 * lam₂ + 2 * lam₁ * t + t ^ 2 := by
          dsimp [a, b, c, d]; ring
        have : 0 ≤ 4 * lam₂ + 2 * lam₁ * t + t ^ 2 := by positivity
        linarith
      have hfinish : ∀ β : ℝ, 0 ≤ β → 1 / b ≤ β / (c + t) → 1 / c ≤ β / (b + t) →
          β * (d - t) ≤ a → w 0 ^ 2 / (a * b) + w 1 ^ 2 / (a * c) ≤ 1 := by
        intro β hβ hβb hβc hβrhs
        have hdiv : w 0 ^ 2 / (a * b) + w 1 ^ 2 / (a * c) =
            (w 0 ^ 2 / b + w 1 ^ 2 / c) / a := by have ha0 := ha.ne'; field_simp
        rw [hdiv, div_le_one ha]
        calc
          w 0 ^ 2 / b + w 1 ^ 2 / c = w 0 ^ 2 * (1 / b) + w 1 ^ 2 * (1 / c) := by ring
          _ ≤ w 0 ^ 2 * (β / (c + t)) + w 1 ^ 2 * (β / (b + t)) := by gcongr
          _ ≤ β * (d - t) := by
            have hle : w 0 ^ 2 * (β / (c + t)) + w 1 ^ 2 * (β / (b + t)) =
                β * (w 1 ^ 2 / (b - lam₃) + w 0 ^ 2 / (c - lam₃)) := by dsimp [t]; ring
            rw [hle]; linarith [mul_le_mul_of_nonneg_left h_lr hβ]
          _ ≤ a := hβrhs
      rcases le_total ((b + t) / c) ((c + t) / b) with hle | hle
      · refine hfinish ((c + t) / b) (by positivity) (le_of_eq ?_) ?_ ?_
        · have : c + t ≠ 0 := by dsimp [t]; exact hc10
          field_simp
        · rw [le_div_iff₀ (by dsimp [t]; linarith : 0 < b + t), one_div_mul_eq_div]; exact hle
        · rw [div_mul_eq_mul_div, div_le_iff₀ hb]; linarith
      · refine hfinish ((b + t) / c) (by positivity) ?_ (le_of_eq ?_) ?_
        · rw [le_div_iff₀ (by dsimp [t]; linarith : 0 < c + t), one_div_mul_eq_div]; exact hle
        · have : b + t ≠ 0 := by dsimp [t]; exact hb10
          field_simp
        · rw [div_mul_eq_mul_div, div_le_iff₀ hc]; linarith

/-- Sharpness witness: `unitaryChannel sigma3` equals `rebitLinearMap (scaleMat (-1) (-1)) 0 1`
and is completely positive, yet `SatisfiesChannelConstraints (-1) (-1) 0` fails when
`lam₁, lam₂ < 0` and `lam₃ = 1 ≠ 0`. -/
theorem exists_isCompletelyPositiveMap_rebitLinearMap_not_satisfiesChannelConstraints :
    ∃ (lam₁ lam₂ lam₃ : ℝ) (w : EuclideanSpace ℝ (Fin 2)),
      Matrix.IsCompletelyPositiveMap
        (rebitLinearMap (rotMat 0 * scaleMat lam₁ lam₂ * rotMat 0)
          ((rotMat 0).toEuclideanLin w) lam₃) ∧
        ¬SatisfiesChannelConstraints lam₁ lam₂ w := by
  refine ⟨-1, -1, 1, 0, ?_, ?_⟩
  · have heq : rebitLinearMap (rotMat 0 * scaleMat (-1) (-1) * rotMat 0)
        ((rotMat 0).toEuclideanLin 0) 1 = Matrix.unitaryChannel sigma3 := by
      ext1 X; rw [matrix_eq_pauli_sum X]
      simp only [map_add, map_smul, rotMat_zero, one_mul, mul_one, map_zero,
        rebitLinearMap_sigma0, rebitLinearMap_sigma1, rebitLinearMap_sigma2,
        rebitLinearMap_sigma3, PiLp.zero_apply, zero_smul, add_zero, scaleMat_apply_zero_zero,
        scaleMat_apply_one_zero, scaleMat_apply_zero_one, scaleMat_apply_one_one, one_smul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.unitaryChannel_apply]
    rw [heq]; exact isCompletelyPositiveMap_unitaryChannel sigma3
  · intro h
    obtain ⟨d0, _, _⟩ :=
      diag_nonneg_of_posSemidef_symmChoiMatrix (satisfiesChannelConstraints_iff.mp h).1
    linarith

/-- Converse sharpness witness: `SatisfiesChannelConstraints` does not guarantee the existence of
any `lam₃ : ℝ` making `rebitLinearMap (scaleMat lam₁ lam₂) w lam₃` completely positive. -/
theorem exists_satisfiesChannelConstraints_not_exists_isCompletelyPositiveMap :
    ∃ (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin 2)),
      SatisfiesChannelConstraints lam₁ lam₂ w ∧
        ∀ lam₃ : ℝ,
          ¬Matrix.IsCompletelyPositiveMap (rebitLinearMap (scaleMat lam₁ lam₂) w lam₃) := by
  obtain ⟨lam₁, lam₂, w, hsat, hnotpres⟩ :=
    exists_satisfiesChannelConstraints_not_preservesBlochDisk
  refine ⟨lam₁, lam₂, w, hsat, fun lam₃ hCP ↦ hnotpres ?_⟩
  have hM : rotMat 0 * scaleMat lam₁ lam₂ * rotMat 0 = scaleMat lam₁ lam₂ := by simp
  have hw : (rotMat 0).toEuclideanLin w = w := by apply ext_blochVec <;> simp
  rw [← hM, ← hw] at hCP
  exact (preservesBlochDisk_rebitChannelAction_iff 0 lam₁ lam₂ 0 w).mp
    (preservesBlochDisk_of_isCompletelyPositiveMap_rebitLinearMap hCP)

/-! ### Part 2: Homogeneous affine matrices and semigroup generators -/

/-- An affine map on `EuclideanSpace ℝ (Fin 2)` is uniquely determined by its restriction to
`blochDisk`. -/
theorem eq_and_eq_of_eqOn_blochDisk {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    {b₁ b₂ : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ v ∈ blochDisk, M₁.toEuclideanLin v + b₁ = M₂.toEuclideanLin v + b₂) :
    M₁ = M₂ ∧ b₁ = b₂ := by
  have hb : b₁ = b₂ := by simpa using h 0 zero_mem_blochDisk
  subst hb; refine ⟨?_, rfl⟩
  have h10 := add_right_cancel (h (blochVec 1 0) (by rw [blochVec_mem_blochDisk_iff]; norm_num))
  have h01 := add_right_cancel (h (blochVec 0 1) (by rw [blochVec_mem_blochDisk_iff]; norm_num))
  have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h10
  have h10' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h10
  have h01' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h01
  have h11 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h01
  simp only [toEuclideanLin_apply_zero, toEuclideanLin_apply_one, blochVec_zero, blochVec_one,
    mul_one, mul_zero, add_zero, zero_add] at h00 h10' h01' h11
  ext i j; fin_cases i <;> fin_cases j
  · exact h00
  · exact h01'
  · exact h10'
  · exact h11

/-- Homogeneous `3 × 3` generator matrix `((0, 0), (u, G))` for an affine semigroup. -/
def homogGenMat (G : Matrix (Fin 2) (Fin 2) ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0], ![u 0, G 0 0, G 0 1], ![u 1, G 1 0, G 1 1]]

theorem homogGenMat_def (G : Matrix (Fin 2) (Fin 2) ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    homogGenMat G u =
      Matrix.of ![![0, 0, 0], ![u 0, G 0 0, G 0 1], ![u 1, G 1 0, G 1 1]] := by ext i j; rfl

section MatrixSemigroup

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma exists_matrix_semigroup_generator {n : ℕ} {T : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h0 : T 0 = 1) (hadd : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → T (s + t) = T s * T t)
    (hcont : ContinuousOn T (Set.Ici 0)) :
    ∃ G : Matrix (Fin n) (Fin n) ℝ,
      HasDerivWithinAt T G (Set.Ici 0) 0 ∧
        ∀ t : ℝ, 0 ≤ t → T t = NormedSpace.exp (t • G) := by
  let X := Matrix (Fin n) (Fin n) ℝ
  let L : NNReal → X →L[ℝ] X := fun t ↦ ContinuousLinearMap.mul ℝ X (T t)
  have hL_cont : Continuous L :=
    (ContinuousLinearMap.mul ℝ X).continuous.comp
      (hcont.comp_continuous continuous_subtype_val fun t ↦ t.2)
  let S : TauCeti.Semigroups.StronglyContinuousSemigroup X :=
    { toFun := L
      map_zero' := by ext1 x; simp [L, h0, ContinuousLinearMap.mul_apply']
      map_add' := fun s t ↦ by
        ext1 x
        simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
        rw [NNReal.coe_add, hadd (NNReal.coe_nonneg s) (NNReal.coe_nonneg t), mul_assoc]
      continuousAt_zero' := fun x ↦ hL_cont.continuousAt.clm_apply continuousAt_const }
  have hdom : S.domain = ⊤ := S.domain_eq_top_of_continuous hL_cont
  have h1mem : (1 : X) ∈ S.domain := by simp [hdom]
  obtain ⟨G, hG_tendsto⟩ := (S.mem_domain_iff_tendsto 1).mp h1mem
  have hlim : Filter.Tendsto (fun h : ℝ ↦ h⁻¹ • (T h - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds G) := by
    refine hG_tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh_nn : 0 ≤ h := le_of_lt hh
    have hreal : S.realOperator h 1 = T h := by
      rw [S.realOperator_def]
      change ContinuousLinearMap.mul ℝ X (T (Real.toNNReal h : ℝ)) 1 = T h
      rw [Real.coe_toNNReal h hh_nn, ContinuousLinearMap.mul_apply', mul_one]
    rw [one_div, hreal]
  refine ⟨G, ?_, ?_⟩
  · rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope]
    refine (hlim.mono_left (nhdsWithin_mono _ Set.sdiff_subset)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [slope_def_module, sub_zero, h0]
  · let A : X →L[ℝ] X := ContinuousLinearMap.mul ℝ X G
    have hgen : S.generator = (A : X →ₗ[ℝ] X).toPMap ⊤ := by
      refine (S.generator_eq_toPMap_top_of_forall_tendsto (A : X →ₗ[ℝ] X) fun x ↦ ?_).2
      have hmul : Filter.Tendsto (fun h : ℝ ↦ (h⁻¹ • (T h - 1)) * x)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (G * x)) := hlim.mul_const x
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh_nn : 0 ≤ h := le_of_lt hh
      have hreal : S.realOperator h x = T h * x := by
        rw [S.realOperator_def]
        change ContinuousLinearMap.mul ℝ X (T (Real.toNNReal h : ℝ)) x = T h * x
        rw [Real.coe_toNNReal h hh_nn, ContinuousLinearMap.mul_apply']
      rw [one_div, hreal, ← sub_one_mul, smul_mul_assoc]
    have hS : S = TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A :=
      TauCeti.Semigroups.StronglyContinuousSemigroup.eq_ofBounded_of_generator_eq A hgen
    intro t ht
    have hreal : S.realOperator t 1 = T t := by
      rw [S.realOperator_def]
      change ContinuousLinearMap.mul ℝ X (T (Real.toNNReal t : ℝ)) 1 = T t
      rw [Real.coe_toNNReal t ht, ContinuousLinearMap.mul_apply', mul_one]
    have hof : (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A).realOperator t 1 =
        NormedSpace.exp (t • A) 1 :=
      TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg A ht 1
    rw [← hreal, hS, hof]
    have hmulA : t • A = ContinuousLinearMap.mul ℝ X (t • G) := by ext1 x; simp [A]
    rw [hmulA, TauCeti.exp_mulLeft_apply, mul_one]

end MatrixSemigroup

/-! ### Part 3: Markovian rebit channel semigroup and generator properties -/

namespace MarkovianRebitChannel

theorem linMat_zero_and_shiftVec_zero (C : MarkovianRebitChannel) :
    C.linMat 0 = 1 ∧ C.shiftVec 0 = 0 := by
  refine eq_and_eq_of_eqOn_blochDisk fun v hv ↦ ?_
  rw [← C.action_eq_linMat_add_shiftVec 0 v, C.action_apply, C.zero_id v hv]
  simp

@[simp] theorem linMat_zero (C : MarkovianRebitChannel) : C.linMat 0 = 1 :=
  C.linMat_zero_and_shiftVec_zero.1

@[simp] theorem shiftVec_zero (C : MarkovianRebitChannel) : C.shiftVec 0 = 0 :=
  C.linMat_zero_and_shiftVec_zero.2

@[simp] theorem homogMat_zero (C : MarkovianRebitChannel) : C.homogMat 0 = 1 := by
  rw [homogMat_def, C.linMat_zero, C.shiftVec_zero, homogAffineMat_one_zero]

theorem linMat_add_and_shiftVec_add (C : MarkovianRebitChannel) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    C.linMat (s + t) = C.linMat s * C.linMat t ∧
      C.shiftVec (s + t) = C.shiftVec s + (C.linMat s).toEuclideanLin (C.shiftVec t) := by
  refine eq_and_eq_of_eqOn_blochDisk fun v hv ↦ ?_
  have hst := C.semigroup s t hs ht v hv
  rw [← C.action_apply (s + t) v, ← C.action_apply t v, ← C.action_apply s] at hst
  rw [← C.action_eq_linMat_add_shiftVec (s + t) v, hst,
    C.action_eq_linMat_add_shiftVec s, C.action_eq_linMat_add_shiftVec t v, map_add,
    toEuclideanLin_mul]
  abel

theorem linMat_add (C : MarkovianRebitChannel) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    C.linMat (s + t) = C.linMat s * C.linMat t :=
  (C.linMat_add_and_shiftVec_add hs ht).1

theorem shiftVec_add (C : MarkovianRebitChannel) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    C.shiftVec (s + t) = C.shiftVec s + (C.linMat s).toEuclideanLin (C.shiftVec t) :=
  (C.linMat_add_and_shiftVec_add hs ht).2

theorem homogMat_add (C : MarkovianRebitChannel) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    C.homogMat (s + t) = C.homogMat s * C.homogMat t := by
  rw [homogMat_def, homogMat_def, homogMat_def, homogAffineMat_mul,
    C.linMat_add hs ht, C.shiftVec_add hs ht]

private lemma continuousOn_rotMat_comp {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn (fun t ↦ rotMat (f t)) (Set.Ici 0) := by
  have hf' : Continuous (fun t : Set.Ici (0 : ℝ) ↦ f t) :=
    hf.comp_continuous continuous_subtype_val fun t ↦ t.2
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous fun t : Set.Ici (0 : ℝ) ↦ rotMat (f t)
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact (Real.continuous_cos.comp hf').congr fun t ↦ (rotMat_zero_zero (f t)).symm
  · exact (Real.continuous_sin.comp hf').neg.congr fun t ↦ (rotMat_zero_one (f t)).symm
  · exact (Real.continuous_sin.comp hf').congr fun t ↦ (rotMat_one_zero (f t)).symm
  · exact (Real.continuous_cos.comp hf').congr fun t ↦ (rotMat_one_one (f t)).symm

theorem continuousOn_linMat (C : MarkovianRebitChannel) :
    ContinuousOn C.linMat (Set.Ici 0) := by
  have h1 : Continuous (fun t : Set.Ici (0 : ℝ) ↦ rotMat (C.θ₁ t)) :=
    (continuousOn_rotMat_comp C.continuousOn_θ₁).comp_continuous continuous_subtype_val
      fun t ↦ t.2
  have h2 : Continuous (fun t : Set.Ici (0 : ℝ) ↦ rotMat (C.θ₂ t)) :=
    (continuousOn_rotMat_comp C.continuousOn_θ₂).comp_continuous continuous_subtype_val
      fun t ↦ t.2
  have hl1 : Continuous (fun t : Set.Ici (0 : ℝ) ↦ C.lam₁ t) :=
    C.continuousOn_lam₁.comp_continuous continuous_subtype_val fun t ↦ t.2
  have hl2 : Continuous (fun t : Set.Ici (0 : ℝ) ↦ C.lam₂ t) :=
    C.continuousOn_lam₂.comp_continuous continuous_subtype_val fun t ↦ t.2
  have hs : Continuous (fun t : Set.Ici (0 : ℝ) ↦ scaleMat (C.lam₁ t) (C.lam₂ t)) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact hl1.congr fun t ↦ (scaleMat_apply_zero_zero _ _).symm
    · exact continuous_const.congr fun t ↦ (scaleMat_apply_zero_one _ _).symm
    · exact continuous_const.congr fun t ↦ (scaleMat_apply_one_zero _ _).symm
    · exact hl2.congr fun t ↦ (scaleMat_apply_one_one _ _).symm
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous fun t : Set.Ici (0 : ℝ) ↦ C.linMat t
  simp_rw [linMat_def]
  exact (h1.matrix_mul hs).matrix_mul h2

theorem continuousOn_shiftVec (C : MarkovianRebitChannel) :
    ContinuousOn C.shiftVec (Set.Ici 0) := by
  have hw0 : ContinuousOn (fun t ↦ C.w t 0) (Set.Ici 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp_continuousOn C.continuousOn_w
  have hw1 : ContinuousOn (fun t ↦ C.w t 1) (Set.Ici 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp_continuousOn C.continuousOn_w
  have hcos : ContinuousOn (fun t ↦ Real.cos (C.θ₁ t)) (Set.Ici 0) :=
    Real.continuous_cos.comp_continuousOn C.continuousOn_θ₁
  have hsin : ContinuousOn (fun t ↦ Real.sin (C.θ₁ t)) (Set.Ici 0) :=
    Real.continuous_sin.comp_continuousOn C.continuousOn_θ₁
  have hfun : C.shiftVec = fun t ↦ WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then Real.cos (C.θ₁ t) * C.w t 0 - Real.sin (C.θ₁ t) * C.w t 1
      else Real.sin (C.θ₁ t) * C.w t 0 + Real.cos (C.θ₁ t) * C.w t 1 := by
    funext t
    apply ext_blochVec
    · simp [shiftVec_def]; ring
    · simp [shiftVec_def]
  rw [hfun]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp_continuousOn ?_
  refine continuousOn_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact (hcos.mul hw0).sub (hsin.mul hw1)
  · exact (hsin.mul hw0).add (hcos.mul hw1)

theorem continuousOn_homogMat (C : MarkovianRebitChannel) :
    ContinuousOn C.homogMat (Set.Ici 0) := by
  have hl : Continuous (fun t : Set.Ici (0 : ℝ) ↦ C.linMat t) :=
    C.continuousOn_linMat.comp_continuous continuous_subtype_val fun t ↦ t.2
  have hs : Continuous (fun t : Set.Ici (0 : ℝ) ↦ C.shiftVec t) :=
    C.continuousOn_shiftVec.comp_continuous continuous_subtype_val fun t ↦ t.2
  have h0 : Continuous (fun t : Set.Ici (0 : ℝ) ↦ C.shiftVec t 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hs
  have h1 : Continuous (fun t : Set.Ici (0 : ℝ) ↦ C.shiftVec t 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp hs
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous fun t : Set.Ici (0 : ℝ) ↦ C.homogMat t
  refine continuous_matrix fun i j ↦ ?_
  simp_rw [homogMat_def, homogAffineMat_def]
  fin_cases i <;> fin_cases j
  · change Continuous fun _ : Set.Ici (0 : ℝ) ↦ (1 : ℝ); exact continuous_const
  · change Continuous fun _ : Set.Ici (0 : ℝ) ↦ (0 : ℝ); exact continuous_const
  · change Continuous fun _ : Set.Ici (0 : ℝ) ↦ (0 : ℝ); exact continuous_const
  · change Continuous fun t : Set.Ici (0 : ℝ) ↦ C.shiftVec t 0; exact h0
  · change Continuous fun t : Set.Ici (0 : ℝ) ↦ C.linMat t 0 0; exact hl.matrix_elem 0 0
  · change Continuous fun t : Set.Ici (0 : ℝ) ↦ C.linMat t 0 1; exact hl.matrix_elem 0 1
  · change Continuous fun t : Set.Ici (0 : ℝ) ↦ C.shiftVec t 1; exact h1
  · change Continuous fun t : Set.Ici (0 : ℝ) ↦ C.linMat t 1 0; exact hl.matrix_elem 1 0
  · change Continuous fun t : Set.Ici (0 : ℝ) ↦ C.linMat t 1 1; exact hl.matrix_elem 1 1

section Generator

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Matrix exponential representation and right-derivative at `t = 0` for `C.homogMat` and
`C.linMat` (eq. `eq:matexpC`). -/
theorem exists_generator (C : MarkovianRebitChannel) :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      HasDerivWithinAt C.homogMat (homogGenMat G u) (Set.Ici 0) 0 ∧
        HasDerivWithinAt C.linMat G (Set.Ici 0) 0 ∧
        HasDerivWithinAt C.shiftVec u (Set.Ici 0) 0 ∧
        (∀ t : ℝ, 0 ≤ t → C.homogMat t = NormedSpace.exp (t • homogGenMat G u)) ∧
        (∀ t : ℝ, 0 ≤ t → C.linMat t = NormedSpace.exp (t • G)) := by
  obtain ⟨H, hH_deriv, hH_exp⟩ :=
    exists_matrix_semigroup_generator C.homogMat_zero C.homogMat_add C.continuousOn_homogMat
  obtain ⟨G, hG_deriv, hG_exp⟩ :=
    exists_matrix_semigroup_generator C.linMat_zero C.linMat_add C.continuousOn_linMat
  let u : EuclideanSpace ℝ (Fin 2) := blochVec (H 1 0) (H 2 0)
  have hslope : ∀ {n : ℕ} {T : ℝ → Matrix (Fin n) (Fin n) ℝ} {M : Matrix (Fin n) (Fin n) ℝ},
      HasDerivWithinAt T M (Set.Ici 0) 0 →
      Filter.Tendsto (fun h : ℝ ↦ h⁻¹ • (T h - T 0)) (nhdsWithin 0 (Set.Ioi 0)) (nhds M) := by
    intro n T M hT
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope] at hT
    refine (hT.mono_left (nhdsWithin_mono 0 fun x hx ↦ ⟨hx, ne_of_gt hx⟩)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _; rw [slope_def_module, sub_zero]
  have helem : ∀ {n : ℕ} {T : ℝ → Matrix (Fin n) (Fin n) ℝ} {M : Matrix (Fin n) (Fin n) ℝ},
      HasDerivWithinAt T M (Set.Ici 0) 0 → ∀ i j : Fin n,
      Filter.Tendsto (fun h : ℝ ↦ h⁻¹ * (T h i j - T 0 i j))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (M i j)) := by
    intro n T M hT i j
    have hcont : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j) := by
      rw [Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) ℝ]
      exact (continuous_apply j).comp (continuous_apply i)
    exact (hcont.continuousAt.tendsto.comp (hslope hT)).congr fun h ↦ by simp [smul_eq_mul]
  have hH0 : ∀ j : Fin 3, H 0 j = 0 := fun j ↦ by
    have he := helem hH_deriv 0 j
    rw [show (fun h : ℝ ↦ h⁻¹ * (C.homogMat h 0 j - C.homogMat 0 0 j)) = fun _ ↦ 0 from
      funext fun h ↦ by fin_cases j <;> simp [homogMat_def, homogAffineMat_def]] at he
    exact tendsto_nhds_unique he tendsto_const_nhds
  have hH_sub : ∀ i j : Fin 2, H i.succ j.succ = G i j := fun i j ↦ by
    have he := helem hH_deriv i.succ j.succ
    rw [show (fun h : ℝ ↦ h⁻¹ * (C.homogMat h i.succ j.succ - C.homogMat 0 i.succ j.succ)) =
        fun h : ℝ ↦ h⁻¹ * (C.linMat h i j - C.linMat 0 i j) from
      funext fun h ↦ by
        fin_cases i <;> fin_cases j <;> simp [homogMat_def, homogAffineMat_def]] at he
    exact tendsto_nhds_unique he (helem hG_deriv i j)
  have hH_eq : H = homogGenMat G u := by
    have h11 : H 1 1 = G 0 0 := hH_sub 0 0
    have h12 : H 1 2 = G 0 1 := hH_sub 0 1
    have h21 : H 2 1 = G 1 0 := hH_sub 1 0
    have h22 : H 2 2 = G 1 1 := hH_sub 1 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [homogGenMat_def, u, hH0, h11, h12, h21, h22]
  have hu_deriv : HasDerivWithinAt C.shiftVec u (Set.Ici 0) 0 := by
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope]
    have hcoord : Filter.Tendsto (fun h : ℝ ↦ fun i : Fin 2 ↦
        h⁻¹ * (C.shiftVec h i - C.shiftVec 0 i))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds fun i : Fin 2 ↦ u i) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_; fin_cases i
      · simpa [homogMat_def, homogAffineMat_def, u] using helem hH_deriv 1 0
      · simpa [homogMat_def, homogAffineMat_def, u] using helem hH_deriv 2 0
    have hpi : Filter.Tendsto (fun h : ℝ ↦ WithLp.toLp 2 (fun i : Fin 2 ↦
        h⁻¹ * (C.shiftVec h i - C.shiftVec 0 i)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds u) := by
      have hcomp := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp hcoord
      rwa [show WithLp.toLp 2 (fun i : Fin 2 ↦ u i) = u from by ext i; rfl] at hcomp
    refine (hpi.mono_left (nhdsWithin_mono _ Set.sdiff_subset)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    rw [slope_def_module, sub_zero]; apply ext_blochVec <;> simp [smul_eq_mul]
  refine ⟨G, u, hH_eq ▸ hH_deriv, hG_deriv, hu_deriv, ?_, hG_exp⟩
  intro t ht; rw [← hH_eq]; exact hH_exp t ht

end Generator

section DetPos

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

theorem det_linMat_pos (C : MarkovianRebitChannel) {t : ℝ} (ht : 0 ≤ t) :
    0 < (C.linMat t).det := by
  obtain ⟨G, _, _, _, _, _, hG_exp⟩ := C.exists_generator
  rw [hG_exp t ht, Matrix.det_exp, ← Real.exp_eq_exp_ℝ]
  exact Real.exp_pos _

end DetPos

theorem det_linMat_ne_zero (C : MarkovianRebitChannel) {t : ℝ} (ht : 0 ≤ t) :
    (C.linMat t).det ≠ 0 := (C.det_linMat_pos ht).ne'

theorem det_linMat (C : MarkovianRebitChannel) (t : ℝ) :
    (C.linMat t).det = C.lam₁ t * C.lam₂ t := by
  rw [linMat_def, Matrix.det_mul, Matrix.det_mul, det_rotMat, det_scaleMat, det_rotMat,
    one_mul, mul_one]

theorem lam₁_mul_lam₂_ne_zero (C : MarkovianRebitChannel) {t : ℝ} (ht : 0 ≤ t) :
    C.lam₁ t * C.lam₂ t ≠ 0 := by
  rw [← C.det_linMat t]; exact C.det_linMat_ne_zero ht

theorem lam₁_ne_zero (C : MarkovianRebitChannel) {t : ℝ} (ht : 0 ≤ t) : C.lam₁ t ≠ 0 :=
  left_ne_zero_of_mul (C.lam₁_mul_lam₂_ne_zero ht)

theorem lam₂_ne_zero (C : MarkovianRebitChannel) {t : ℝ} (ht : 0 ≤ t) : C.lam₂ t ≠ 0 :=
  right_ne_zero_of_mul (C.lam₁_mul_lam₂_ne_zero ht)

@[simp] theorem w_zero (C : MarkovianRebitChannel) : C.w 0 = 0 := by
  have hs := C.shiftVec_zero
  rw [shiftVec_def] at hs
  have h := congrArg (rotMat (-C.θ₁ 0)).toEuclideanLin hs
  simpa using h

theorem lam₁_zero_mul_lam₂_zero (C : MarkovianRebitChannel) : C.lam₁ 0 * C.lam₂ 0 = 1 := by
  rw [← C.det_linMat 0, C.linMat_zero, Matrix.det_one]

@[simp] theorem lam₁_zero (C : MarkovianRebitChannel) : C.lam₁ 0 = 1 := by
  have hmul : C.lam₁ 0 * C.lam₂ 0 = 1 := C.lam₁_zero_mul_lam₂_zero
  obtain ⟨h1, h2, d0, _, _⟩ :=
    mem_admissibilityRegion_iff.mp (C.channel_constraints 0 le_rfl).mem_admissibilityRegion
  obtain ⟨hl1, hu1⟩ := abs_le.mp h1; obtain ⟨hl2, hu2⟩ := abs_le.mp h2
  have hpos1 : 0 ≤ C.lam₁ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hu2)]
  nlinarith

@[simp] theorem lam₂_zero (C : MarkovianRebitChannel) : C.lam₂ 0 = 1 := by
  have hmul := C.lam₁_zero_mul_lam₂_zero; rwa [C.lam₁_zero, one_mul] at hmul

theorem rotMat_θ₁_mul_rotMat_θ₂_zero (C : MarkovianRebitChannel) :
    rotMat (C.θ₁ 0) * rotMat (C.θ₂ 0) = 1 := by
  have h := C.linMat_zero; simpa [linMat_def] using h

@[simp] theorem rotMat_θ₁_zero (C : MarkovianRebitChannel) :
    rotMat (C.θ₁ 0) = rotMat (-C.θ₂ 0) := by
  have h := congrArg (· * rotMat (-C.θ₂ 0)) C.rotMat_θ₁_mul_rotMat_θ₂_zero
  simpa [mul_assoc, ← rotMat_add] using h

@[simp] theorem rotMat_θ₂_zero (C : MarkovianRebitChannel) :
    rotMat (C.θ₂ 0) = rotMat (-C.θ₁ 0) := by
  have h := congrArg (rotMat (-C.θ₁ 0) * ·) C.rotMat_θ₁_mul_rotMat_θ₂_zero
  rw [← mul_assoc, ← rotMat_add, neg_add_cancel, rotMat_zero, one_mul, mul_one] at h
  exact h

private lemma pos_of_continuousOn_ne_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (hf0 : f 0 = 1) (hne : ∀ t, 0 ≤ t → f t ≠ 0) {t : ℝ} (ht : 0 ≤ t) : 0 < f t := by
  by_contra hle; push Not at hle
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht (hf.mono Set.Icc_subset_Ici_self)
    (by rw [hf0]; exact ⟨(lt_of_le_of_ne hle (hne t ht)).le, zero_le_one⟩)
  exact hne s hs.1 hs0

theorem lam₁_pos (C : MarkovianRebitChannel) {t : ℝ} (ht : 0 ≤ t) : 0 < C.lam₁ t :=
  pos_of_continuousOn_ne_zero C.continuousOn_lam₁ C.lam₁_zero (fun _ h ↦ C.lam₁_ne_zero h) ht

theorem lam₂_pos (C : MarkovianRebitChannel) {t : ℝ} (ht : 0 ≤ t) : 0 < C.lam₂ t :=
  pos_of_continuousOn_ne_zero C.continuousOn_lam₂ C.lam₂_zero (fun _ h ↦ C.lam₂_ne_zero h) ht

theorem lam₁_le_one (C : MarkovianRebitChannel) {t : ℝ} (ht : 0 ≤ t) : C.lam₁ t ≤ 1 :=
  (abs_le.mp (satisfiesChannelConstraints_iff.mp (C.channel_constraints t ht)).2.1).2

theorem lam₂_le_one (C : MarkovianRebitChannel) {t : ℝ} (ht : 0 ≤ t) : C.lam₂ t ≤ 1 :=
  (abs_le.mp (satisfiesChannelConstraints_iff.mp (C.channel_constraints t ht)).2.2.1).2

private lemma rotMat_sub_θ₁_zero (C : MarkovianRebitChannel) (α : ℝ) :
    rotMat (α - C.θ₁ 0) = rotMat (C.θ₂ 0) * rotMat α := by
  rw [rotMat_sub, ← rotMat_θ₂_zero C, ← rotMat_add, ← rotMat_add, add_comm]

/-- Conjugated Markovian rebit channel `C̃(t) = R(θ₂(0)) C(t) R(-θ₂(0))` with vanishing initial
angles `θ₁'(0) = 0` and `θ₂'(0) = 0`. -/
def conjChannel (C : MarkovianRebitChannel) : MarkovianRebitChannel where
  θ₁ t := C.θ₁ t - C.θ₁ 0
  lam₁ := C.lam₁
  lam₂ := C.lam₂
  θ₂ t := C.θ₂ t - C.θ₂ 0
  w := C.w
  semigroup t₁ t₂ ht₁ ht₂ v hv := by
    have hrew : ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
        rebitChannelAction (C.θ₁ t - C.θ₁ 0) (C.lam₁ t) (C.lam₂ t) (C.θ₂ t - C.θ₂ 0)
            (C.w t) u =
          (rotMat (C.θ₂ 0)).toEuclideanLin
            (C.action t ((rotMat (-C.θ₂ 0)).toEuclideanLin u)) := by
      intro t u
      rw [rebitChannelAction_eq_linear_add_shift, C.action_apply,
        rebitChannelAction_eq_linear_add_shift, rotMat_sub_θ₁_zero, rotMat_sub, map_add,
        toEuclideanLin_mul, toEuclideanLin_mul, toEuclideanLin_mul, toEuclideanLin_mul,
        toEuclideanLin_mul, toEuclideanLin_mul, toEuclideanLin_mul]
    rw [hrew (t₁ + t₂) v, hrew t₂ v, hrew t₁]
    have hv' : (rotMat (-C.θ₂ 0)).toEuclideanLin v ∈ blochDisk :=
      (preservesBlochDisk_iff.mp (preservesBlochDisk_rotMat (-C.θ₂ 0))) v hv
    rw [rotMat_neg_toEuclideanLin, C.action_apply, C.action_apply,
      C.semigroup t₁ t₂ ht₁ ht₂ _ hv']
    simp [action_apply]
  zero_id v hv := by
    rw [sub_self, sub_self, C.lam₁_zero, C.lam₂_zero, C.w_zero]
    simp [rebitChannelAction_eq_linear_add_shift]
  continuousOn_θ₁ := C.continuousOn_θ₁.sub continuousOn_const
  continuousOn_lam₁ := C.continuousOn_lam₁
  continuousOn_lam₂ := C.continuousOn_lam₂
  continuousOn_θ₂ := C.continuousOn_θ₂.sub continuousOn_const
  continuousOn_w := C.continuousOn_w
  preserves_blochDisk t ht := by
    rw [preservesBlochDisk_rebitChannelAction_iff]
    exact (preservesBlochDisk_rebitChannelAction_iff _ _ _ _ _).mp (C.preserves_blochDisk t ht)
  channel_constraints := C.channel_constraints

@[simp] theorem conjChannel_θ₁ (C : MarkovianRebitChannel) (t : ℝ) :
    C.conjChannel.θ₁ t = C.θ₁ t - C.θ₁ 0 := by rw [conjChannel]
@[simp] theorem conjChannel_lam₁ (C : MarkovianRebitChannel) : C.conjChannel.lam₁ = C.lam₁ := by
  rw [conjChannel]
@[simp] theorem conjChannel_lam₂ (C : MarkovianRebitChannel) : C.conjChannel.lam₂ = C.lam₂ := by
  rw [conjChannel]
@[simp] theorem conjChannel_θ₂ (C : MarkovianRebitChannel) (t : ℝ) :
    C.conjChannel.θ₂ t = C.θ₂ t - C.θ₂ 0 := by rw [conjChannel]
@[simp] theorem conjChannel_w (C : MarkovianRebitChannel) : C.conjChannel.w = C.w := by
  rw [conjChannel]
theorem conjChannel_θ₁_zero (C : MarkovianRebitChannel) : C.conjChannel.θ₁ 0 = 0 := by
  rw [conjChannel_θ₁, sub_self]
theorem conjChannel_θ₂_zero (C : MarkovianRebitChannel) : C.conjChannel.θ₂ 0 = 0 := by
  rw [conjChannel_θ₂, sub_self]

theorem conjChannel_linMat (C : MarkovianRebitChannel) (t : ℝ) :
    C.conjChannel.linMat t = rotMat (C.θ₂ 0) * C.linMat t * rotMat (-C.θ₂ 0) := by
  rw [linMat_def, conjChannel_θ₁, conjChannel_lam₁, conjChannel_lam₂, conjChannel_θ₂,
    linMat_def, rotMat_sub_θ₁_zero, rotMat_sub]
  simp only [mul_assoc]

theorem linMat_eq_conjChannel (C : MarkovianRebitChannel) (t : ℝ) :
    C.linMat t = rotMat (-C.θ₂ 0) * C.conjChannel.linMat t * rotMat (C.θ₂ 0) := by
  have hL : rotMat (-C.θ₂ 0) * rotMat (C.θ₂ 0) = 1 := by
    rw [← rotMat_add, neg_add_cancel, rotMat_zero]
  rw [C.conjChannel_linMat t]; simp only [mul_assoc]
  rw [← mul_assoc (rotMat (-C.θ₂ 0)), hL, one_mul, mul_one]

theorem conjChannel_action (C : MarkovianRebitChannel) (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    C.conjChannel.action t v =
      (rotMat (C.θ₂ 0)).toEuclideanLin (C.action t ((rotMat (-C.θ₂ 0)).toEuclideanLin v)) := by
  rw [action_eq_linMat_add_shiftVec, C.conjChannel_linMat t, C.action_eq_linMat_add_shiftVec,
    map_add, shiftVec_def, C.conjChannel_θ₁, C.conjChannel_w, rotMat_sub_θ₁_zero,
    toEuclideanLin_mul, toEuclideanLin_mul, toEuclideanLin_mul, ← shiftVec_def]

theorem action_eq_conjChannel (C : MarkovianRebitChannel) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    C.action t v =
      (rotMat (-C.θ₂ 0)).toEuclideanLin
        (C.conjChannel.action t ((rotMat (C.θ₂ 0)).toEuclideanLin v)) := by
  rw [C.conjChannel_action t, rotMat_neg_toEuclideanLin, rotMat_neg_toEuclideanLin]

end MarkovianRebitChannel

end Papers.arxiv_2606_08117

end
