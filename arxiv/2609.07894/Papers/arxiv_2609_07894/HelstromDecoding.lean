module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitin Jha, Abhishek Parakh, "A Novel
   Steganography Scheme Using Quantum Hilbert Transform", arXiv:2609.07894 (v1),
   https://arxiv.org/abs/2609.07894v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.Fidelity
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.LinearAlgebra.QuantumInformation.BlockEncoding
public import Papers.arxiv_2609_07894.QHT

/-!
# Helstrom Binary State Discrimination and QHT Steganographic Decoding

Formalizes Section 3.3 and Appendix B of Nitin Jha and Abhishek Parakh, *A Novel Steganography
Scheme Using Quantum Hilbert Transform* (`arXiv:2609.07894v1`).

## Main declarations

- `Papers.arxiv_2609_07894.pureStateDensity_toEuclideanLin`,
  `Papers.arxiv_2609_07894.pureStateDensity_stegoState`,
  `Papers.arxiv_2609_07894.traceDist_pureStateDensity`: evolution and pure-state trace-distance
  identities for canonical `Matrix.pureStateDensity` in `EuclideanSpace ℂ (Fin N)`.
- `Papers.arxiv_2609_07894.IsHermitian.schattenNorm_one_eq_two_mul_posPartTrace`,
  `Papers.arxiv_2609_07894.IsHermitian.traceDist_eq_posPartTrace_of_trace_eq`,
  `Papers.arxiv_2609_07894.IsDensityMatrix.traceDist_eq_posPartTrace`: bridge between Schatten-1
  trace distance and the spectral positive-part trace for trace-equal Hermitian matrices and
  density matrices.
- `Papers.arxiv_2609_07894.helstromOperator`, `helstromProjector`, `helstromPOVM`,
  `isEffect_helstromProjector`, `isPOVM_helstromPOVM`, `re_trace_mul_helstromProjector`,
  `binaryDiscriminationError`, `helstrom_lower_bound`,
  `binaryDiscriminationError_helstromProjector`: Helstrom operator `Δ`, spectral projector `Π₊`,
  POVM `{Π₊, I - Π₊}`, variational optimality, and minimum error probability formula.
- `Papers.arxiv_2609_07894.helstrom_pureState_minError`, `stegoCandidatePos`,
  `stegoCandidateNeg`, `stegoEmbedding_pos_conjTranspose_eq_neg`, `inner_stegoCandidate_eq`,
  `helstrom_stego_minError_eq`, `exists_helstrom_stego_fin_four`: pure-state Helstrom formula,
  QHT-perturbed state overlap `⟨ψ₊ | ψ₋⟩ = ⟨c | exp(-2ε G_H) | c⟩`, steganographic decoding error
  identity, and an explicit 2-qubit (`Fin 4`) non-vacuity witness.

## Source correspondence

- `main.tex` (`arXiv:2609.07894v1`):
  - §3.3 (`main.tex:638-670`): `stegoCandidatePos`, `stegoCandidateNeg`,
    `binaryDiscriminationError`.
  - Appendix B (`\label{app:helstrom-decoding}`, `main.tex:984-1101`):
    `Matrix.pureStateDensity`, `helstromOperator`, `helstromProjector`, `helstromPOVM`,
    `helstrom_lower_bound`, `binaryDiscriminationError_helstromProjector`,
    `helstrom_pureState_minError`, `stegoEmbedding_pos_conjTranspose_eq_neg`,
    `inner_stegoCandidate_eq`, `helstrom_stego_minError_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2609_07894

/-! ### Section 1: Pure-State Density Operator and Trace-Distance Bridge -/

section PureStateDensity

private lemma pureStateDensity_eq_vecMulVec {N : ℕ} (ψ : EuclideanSpace ℂ (Fin N)) :
    Matrix.pureStateDensity ψ = Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by
  ext i j
  simp [Matrix.pureStateDensity_apply, Matrix.vecMulVec_apply]

/-- In `EuclideanSpace ℂ (Fin N)`, `star u.ofLp ⬝ᵥ v.ofLp` coincides with `⟪u, v⟫_ℂ`. -/
theorem star_ofLp_dotProduct_ofLp {N : ℕ} (u v : EuclideanSpace ℂ (Fin N)) :
    star u.ofLp ⬝ᵥ v.ofLp = ⟪u, v⟫_ℂ := by
  rw [dotProduct, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, RCLike.inner_apply', Complex.star_def]

/-- Linear evolution of pure-state density operators: `|M ψ⟩⟨M ψ| = M |ψ⟩⟨ψ| Mᴴ`. -/
theorem pureStateDensity_toEuclideanLin {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (ψ : EuclideanSpace ℂ (Fin N)) :
    Matrix.pureStateDensity (M.toEuclideanLin ψ) = M * Matrix.pureStateDensity ψ * Mᴴ := by
  ext i j; rw [Matrix.pureStateDensity_apply]
  change (Matrix.toLpLin 2 2 M ψ).ofLp i * star ((Matrix.toLpLin 2 2 M ψ).ofLp j) =
    (M * Matrix.pureStateDensity ψ * Mᴴ) i j
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  simp only [Matrix.mul_apply, Matrix.pureStateDensity_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul]
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Stego density-matrix transformation:
`Matrix.pureStateDensity (stegoState N α ε c) = V_α(ε) (Matrix.pureStateDensity c) V_α(ε)†`. -/
theorem pureStateDensity_stegoState (N : ℕ) (α ε : ℝ) (c : EuclideanSpace ℂ (Fin N)) :
    Matrix.pureStateDensity (stegoState N α ε c) =
      stegoEmbedding N α ε * Matrix.pureStateDensity c * (stegoEmbedding N α ε)ᴴ := by
  rw [stegoState_def, pureStateDensity_toEuclideanLin]

/-- Pure-state trace-distance formula: `T(|u⟩⟨u|, |v⟩⟨v|) = √(1 - ‖⟪u, v⟫_ℂ‖²)`. -/
theorem traceDist_pureStateDensity {N : ℕ} {u v : EuclideanSpace ℂ (Fin N)}
    (hu : QuantumInformation.IsNormalizedState u)
    (hv : QuantumInformation.IsNormalizedState v) :
    Matrix.traceDist (Matrix.pureStateDensity u) (Matrix.pureStateDensity v) =
      √(1 - ‖⟪u, v⟫_ℂ‖ ^ 2) := by
  rw [pureStateDensity_eq_vecMulVec, pureStateDensity_eq_vecMulVec,
    Matrix.traceDist_vecMulVec (by rw [← EuclideanSpace.norm_sq_eq u, hu.norm_sq_eq_one])
      (by rw [← EuclideanSpace.norm_sq_eq v, hv.norm_sq_eq_one]),
    star_ofLp_dotProduct_ofLp]

end PureStateDensity

/-! ### Section 2: Trace Distance and Spectral Positive-Part Trace Bridge -/

section TraceDistPosPartBridge

/-- For a traceless Hermitian matrix `A` (`re Tr(A) = 0`), the Schatten-1 norm equals twice the
spectral positive-part trace: `‖A‖₁ = 2 Tr(A_+)`. -/
theorem IsHermitian.schattenNorm_one_eq_two_mul_posPartTrace {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    (htr : RCLike.re A.trace = 0) :
    Matrix.schattenNorm 1 A = 2 * Matrix.posPartTrace A := by
  set P : Matrix m m 𝕜 := hA.posSemidefPart
  set Q : Matrix m m 𝕜 := hA.neg.posSemidefPart
  have hsub : P - Q = A := hA.posSemidefPart_sub_neg
  have hPQ : P * Q = 0 := hA.posSemidefPart_mul_neg
  have hQP : Q * P = 0 := hA.neg_mul_posSemidefPart
  have hsq : (P + Q) * (P + Q) = Aᴴ * A := by
    rw [hA.eq, ← hsub]
    calc (P + Q) * (P + Q)
        = P * P + P * Q + Q * P + Q * Q := by noncomm_ring
      _ = P * P - P * Q - Q * P + Q * Q := by rw [hPQ, hQP]; abel
      _ = (P - Q) * (P - Q) := by noncomm_ring
  have hsqrt : CFC.sqrt (Aᴴ * A) = P + Q :=
    CFC.sqrt_unique hsq (hA.posSemidef_posSemidefPart.add hA.neg.posSemidef_posSemidefPart).nonneg
  have hsch : Matrix.schattenNorm 1 A = RCLike.re P.trace + RCLike.re Q.trace := by
    rw [Matrix.schattenNorm_one_eq_re_trace_sqrt_conjTranspose_mul, hsqrt,
      Matrix.trace_add, map_add]
  have htr_sub : RCLike.re P.trace - RCLike.re Q.trace = 0 := by
    rw [← map_sub, ← Matrix.trace_sub, hsub, htr]
  have hpos_eq : Matrix.posPartTrace A = RCLike.re P.trace := Matrix.posPartTrace_eq hA
  linarith

/-- For Hermitian `ρ, σ` with equal traces, `traceDist ρ σ = posPartTrace (ρ - σ)`. -/
theorem IsHermitian.traceDist_eq_posPartTrace_of_trace_eq {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) (htr : ρ.trace = σ.trace) :
    Matrix.traceDist ρ σ = Matrix.posPartTrace (ρ - σ) := by
  have htr0 : RCLike.re (ρ - σ).trace = 0 := by rw [Matrix.trace_sub, htr, sub_self, map_zero]
  rw [Matrix.traceDist_def, IsHermitian.schattenNorm_one_eq_two_mul_posPartTrace (hρ.sub hσ) htr0]
  ring

/-- For any two density matrices `ρ` and `σ`, `traceDist ρ σ = posPartTrace (ρ - σ)`. -/
theorem IsDensityMatrix.traceDist_eq_posPartTrace {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) : Matrix.traceDist ρ σ = Matrix.posPartTrace (ρ - σ) :=
  IsHermitian.traceDist_eq_posPartTrace_of_trace_eq hρ.isHermitian hσ.isHermitian
    (by rw [hρ.trace, hσ.trace])

end TraceDistPosPartBridge

/-! ### Section 3: Helstrom Operator, Optimal POVM, and Helstrom Optimality Theorem -/

section HelstromMeasurement

/-- The Helstrom difference operator `Δ = (1 / 2)(ρ₀ - ρ₁)` for equal-prior discrimination. -/
def helstromOperator {N : ℕ} (ρ₀ ρ₁ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (ρ₀ - ρ₁)

theorem helstromOperator_def {N : ℕ} (ρ₀ ρ₁ : Matrix (Fin N) (Fin N) ℂ) :
    helstromOperator ρ₀ ρ₁ = ((1 / 2 : ℝ) : ℂ) • (ρ₀ - ρ₁) := by rfl

@[simp, grind =]
theorem helstromOperator_apply {N : ℕ} (ρ₀ ρ₁ : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    helstromOperator ρ₀ ρ₁ i j = ((1 / 2 : ℝ) : ℂ) * (ρ₀ i j - ρ₁ i j) := by rfl

/-- If `ρ₀` and `ρ₁` are Hermitian, then `helstromOperator ρ₀ ρ₁` is Hermitian. -/
theorem isHermitian_helstromOperator {N : ℕ} {ρ₀ ρ₁ : Matrix (Fin N) (Fin N) ℂ}
    (hρ₀ : ρ₀.IsHermitian) (hρ₁ : ρ₁.IsHermitian) : (helstromOperator ρ₀ ρ₁).IsHermitian := by
  rw [helstromOperator_def, Matrix.IsHermitian, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, conjTranspose_sub, hρ₀.eq, hρ₁.eq]

/-- For density matrices `ρ₀` and `ρ₁`,
`posPartTrace (helstromOperator ρ₀ ρ₁) = traceDist ρ₀ ρ₁ / 2`. -/
theorem posPartTrace_helstromOperator {N : ℕ} {ρ₀ ρ₁ : Matrix (Fin N) (Fin N) ℂ}
    (hρ₀ : ρ₀.IsDensityMatrix) (hρ₁ : ρ₁.IsDensityMatrix) :
    Matrix.posPartTrace (helstromOperator ρ₀ ρ₁) = Matrix.traceDist ρ₀ ρ₁ / 2 := by
  have hsmul : helstromOperator ρ₀ ρ₁ = (1 / 2 : ℝ) • (ρ₀ - ρ₁) := by
    rw [helstromOperator_def]; rfl
  rw [hsmul, Matrix.posPartTrace_smul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← IsDensityMatrix.traceDist_eq_posPartTrace hρ₀ hρ₁]
  ring

/-- The Helstrom projector `Π₊` onto the strictly positive eigenspace `{λ > 0}` of
`helstromOperator ρ₀ ρ₁` (falling back to `0` if the operator is not Hermitian). -/
def helstromProjector {N : ℕ} (ρ₀ ρ₁ : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ := by
  classical
  exact if hΔ : (helstromOperator ρ₀ ρ₁).IsHermitian then
    (hΔ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
      Matrix.diagonal (fun k : Fin N ↦ if 0 < hΔ.eigenvalues k then 1 else 0) *
      (hΔ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)ᴴ
  else 0

theorem helstromProjector_def {N : ℕ} (ρ₀ ρ₁ : Matrix (Fin N) (Fin N) ℂ) :
    helstromProjector ρ₀ ρ₁ = by
      classical
      exact if hΔ : (helstromOperator ρ₀ ρ₁).IsHermitian then
        (hΔ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
          Matrix.diagonal (fun k : Fin N ↦ if 0 < hΔ.eigenvalues k then 1 else 0) *
          (hΔ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)ᴴ
      else 0 := by rfl

@[simp, grind =]
theorem helstromProjector_apply {N : ℕ} (ρ₀ ρ₁ : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    helstromProjector ρ₀ ρ₁ i j = ((by
      classical
      exact if hΔ : (helstromOperator ρ₀ ρ₁).IsHermitian then
        (hΔ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
          Matrix.diagonal (fun k : Fin N ↦ if 0 < hΔ.eigenvalues k then 1 else 0) *
          (hΔ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)ᴴ
      else 0 : Matrix (Fin N) (Fin N) ℂ)) i j := by rfl

/-- Spectral representation of `helstromProjector` when `helstromOperator ρ₀ ρ₁` is Hermitian. -/
theorem helstromProjector_eq_of_isHermitian {N : ℕ} {ρ₀ ρ₁ : Matrix (Fin N) (Fin N) ℂ}
    (hΔ : (helstromOperator ρ₀ ρ₁).IsHermitian) :
    helstromProjector ρ₀ ρ₁ =
      (hΔ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.diagonal (fun k : Fin N ↦ if 0 < hΔ.eigenvalues k then 1 else 0) *
        (hΔ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
  classical rw [helstromProjector_def]; split_ifs; rfl

/-- `helstromProjector ρ₀ ρ₁` is always idempotent (`Π₊ * Π₊ = Π₊`). -/
theorem helstromProjector_mul_self {N : ℕ} (ρ₀ ρ₁ : Matrix (Fin N) (Fin N) ℂ) :
    helstromProjector ρ₀ ρ₁ * helstromProjector ρ₀ ρ₁ = helstromProjector ρ₀ ρ₁ := by
  classical
  by_cases hΔ : (helstromOperator ρ₀ ρ₁).IsHermitian
  · rw [helstromProjector_eq_of_isHermitian hΔ]
    set U : Matrix (Fin N) (Fin N) ℂ := (hΔ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
    set D : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.diagonal (fun k : Fin N ↦ if 0 < hΔ.eigenvalues k then 1 else 0)
    have hUtU : Uᴴ * U = 1 := by
      simpa only [U, star_eq_conjTranspose] using
        mem_unitaryGroup_iff'.mp hΔ.eigenvectorUnitary.2
    have hDD : D * D = D := by
      dsimp only [D]; rw [diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp only [diagonal_apply_eq]; split_ifs <;> simp
      · simp [hij]
    calc U * D * Uᴴ * (U * D * Uᴴ)
        = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by simp only [hUtU, Matrix.mul_one, Matrix.mul_assoc]
      _ = U * D * Uᴴ := by rw [hDD]
  · rw [helstromProjector_def]; split_ifs; simp

/-- `helstromProjector ρ₀ ρ₁` is always a POVM effect (`0 ≤ Π₊ ≤ I`). -/
theorem isEffect_helstromProjector {N : ℕ} (ρ₀ ρ₁ : Matrix (Fin N) (Fin N) ℂ) :
    (helstromProjector ρ₀ ρ₁).IsEffect := by
  classical
  by_cases hΔ : (helstromOperator ρ₀ ρ₁).IsHermitian
  · rw [helstromProjector_eq_of_isHermitian hΔ]
    set U : Matrix (Fin N) (Fin N) ℂ := (hΔ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
    set D : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.diagonal (fun k : Fin N ↦ if 0 < hΔ.eigenvalues k then 1 else 0)
    have hD : D.PosSemidef := PosSemidef.diagonal fun k ↦ by split_ifs <;> simp
    have hUUt : U * Uᴴ = 1 := by
      simpa only [U, star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hΔ.eigenvectorUnitary.2
    have h1D : (1 - D).PosSemidef := by
      have hdiag : 1 - D =
          Matrix.diagonal (fun k : Fin N ↦ if 0 < hΔ.eigenvalues k then (0 : ℂ) else 1) := by
        ext i j; simp only [Matrix.sub_apply, Matrix.one_apply, D, diagonal_apply]
        by_cases hij : i = j <;> split_ifs <;> simp_all
      rw [hdiag]; exact PosSemidef.diagonal fun k ↦ by split_ifs <;> simp
    refine ⟨hD.mul_mul_conjTranspose_same U, ?_⟩
    have h1P : 1 - U * D * Uᴴ = U * (1 - D) * Uᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUUt]
    rw [h1P]; exact h1D.mul_mul_conjTranspose_same U
  · rw [helstromProjector_def]; split_ifs; exact Matrix.isEffect_zero

/-- `helstromProjector ρ₀ ρ₁` is always Hermitian. -/
theorem isHermitian_helstromProjector {N : ℕ} (ρ₀ ρ₁ : Matrix (Fin N) (Fin N) ℂ) :
    (helstromProjector ρ₀ ρ₁).IsHermitian :=
  (isEffect_helstromProjector ρ₀ ρ₁).isHermitian

/-- The Helstrom binary POVM `{Π₊, I - Π₊}` indexed by `Fin 2`. -/
def helstromPOVM {N : ℕ} (ρ₀ ρ₁ : Matrix (Fin N) (Fin N) ℂ) :
    Fin 2 → Matrix (Fin N) (Fin N) ℂ :=
  fun i ↦ if i = 0 then helstromProjector ρ₀ ρ₁ else 1 - helstromProjector ρ₀ ρ₁

theorem helstromPOVM_def {N : ℕ} (ρ₀ ρ₁ : Matrix (Fin N) (Fin N) ℂ) :
    helstromPOVM ρ₀ ρ₁ =
      fun i ↦ if i = 0 then helstromProjector ρ₀ ρ₁ else 1 - helstromProjector ρ₀ ρ₁ := by rfl

@[simp, grind =]
theorem helstromPOVM_apply {N : ℕ} (ρ₀ ρ₁ : Matrix (Fin N) (Fin N) ℂ) (i : Fin 2) :
    helstromPOVM ρ₀ ρ₁ i =
      if i = 0 then helstromProjector ρ₀ ρ₁ else 1 - helstromProjector ρ₀ ρ₁ := by rfl

/-- `helstromPOVM ρ₀ ρ₁` is always a valid binary POVM. -/
theorem isPOVM_helstromPOVM {N : ℕ} (ρ₀ ρ₁ : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.IsPOVM (helstromPOVM ρ₀ ρ₁) := by
  have hEff := isEffect_helstromProjector ρ₀ ρ₁
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · simpa [helstromPOVM_apply] using hEff.posSemidef
    · simpa [helstromPOVM_apply] using hEff.one_sub.posSemidef
  · simp [helstromPOVM_apply, Fin.sum_univ_two]

/-- The Helstrom projector attains the spectral positive-part trace of the Helstrom operator:
`re Tr(Π₊ Δ) = posPartTrace Δ`. -/
theorem re_trace_mul_helstromProjector {N : ℕ} (ρ₀ ρ₁ : Matrix (Fin N) (Fin N) ℂ) :
    RCLike.re (helstromProjector ρ₀ ρ₁ * helstromOperator ρ₀ ρ₁).trace =
      Matrix.posPartTrace (helstromOperator ρ₀ ρ₁) := by
  classical
  by_cases hΔ : (helstromOperator ρ₀ ρ₁).IsHermitian
  · rw [helstromProjector_eq_of_isHermitian hΔ, hΔ.posPartTrace_eq_sum_eigenvalues]
    set U : Matrix (Fin N) (Fin N) ℂ := (hΔ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
    set D : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.diagonal (fun k : Fin N ↦ if 0 < hΔ.eigenvalues k then 1 else 0)
    have hUtU : Uᴴ * U = 1 := by
      simpa only [U, star_eq_conjTranspose] using
        mem_unitaryGroup_iff'.mp hΔ.eigenvectorUnitary.2
    have hspec : helstromOperator ρ₀ ρ₁ =
        U * Matrix.diagonal (RCLike.ofReal ∘ hΔ.eigenvalues) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hΔ.spectral_theorem
    have hprod : (U * D * Uᴴ) * helstromOperator ρ₀ ρ₁ =
        U * (D * Matrix.diagonal (RCLike.ofReal ∘ hΔ.eigenvalues)) * Uᴴ := by
      conv_lhs => rw [hspec]
      calc (U * D * Uᴴ) * (U * Matrix.diagonal (RCLike.ofReal ∘ hΔ.eigenvalues) * Uᴴ)
          = U * D * (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ hΔ.eigenvalues) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (D * Matrix.diagonal (RCLike.ofReal ∘ hΔ.eigenvalues)) * Uᴴ := by
              simp only [hUtU, Matrix.mul_one, Matrix.mul_assoc]
    have hdiag_mul : D * Matrix.diagonal (RCLike.ofReal ∘ hΔ.eigenvalues) =
        Matrix.diagonal fun k : Fin N ↦ ((max (hΔ.eigenvalues k) 0 : ℝ) : ℂ) := by
      dsimp only [D]; rw [diagonal_mul_diagonal]
      refine congrArg Matrix.diagonal (funext fun k ↦ ?_)
      simp only [Function.comp_apply]
      split_ifs with hpos
      · simp [max_eq_left hpos.le]
      · simp [max_eq_right (not_lt.mp hpos)]
    rw [hprod, trace_mul_cycle, hUtU, Matrix.one_mul, hdiag_mul, trace_diagonal, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  · rw [helstromProjector_def, Matrix.posPartTrace_def]; split_ifs; simp

/-- Equal-prior binary discrimination error probability for POVM `{E, I - E}` distinguishing
`ρ₀` from `ρ₁`: `P_e(E) = (1 / 2) re Tr((I - E) ρ₀) + (1 / 2) re Tr(E ρ₁)`. -/
def binaryDiscriminationError {N : ℕ} (ρ₀ ρ₁ E : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (1 / 2 : ℝ) * RCLike.re ((1 - E) * ρ₀).trace + (1 / 2 : ℝ) * RCLike.re (E * ρ₁).trace

theorem binaryDiscriminationError_def {N : ℕ} :
    binaryDiscriminationError (N := N) = fun ρ₀ ρ₁ E ↦
      (1 / 2 : ℝ) * RCLike.re ((1 - E) * ρ₀).trace +
        (1 / 2 : ℝ) * RCLike.re (E * ρ₁).trace := by rfl

@[simp, grind =]
theorem binaryDiscriminationError_apply {N : ℕ} (ρ₀ ρ₁ E : Matrix (Fin N) (Fin N) ℂ) :
    binaryDiscriminationError ρ₀ ρ₁ E =
      (1 / 2 : ℝ) * RCLike.re ((1 - E) * ρ₀).trace +
        (1 / 2 : ℝ) * RCLike.re (E * ρ₁).trace := by rfl

/-- Reduction of `binaryDiscriminationError` to the Helstrom difference operator:
`P_e(E) = 1 / 2 - re Tr(E Δ)`. -/
theorem binaryDiscriminationError_eq_half_sub {N : ℕ} {ρ₀ : Matrix (Fin N) (Fin N) ℂ}
    (hρ₀ : ρ₀.IsDensityMatrix) (ρ₁ E : Matrix (Fin N) (Fin N) ℂ) :
    binaryDiscriminationError ρ₀ ρ₁ E =
      1 / 2 - RCLike.re (E * helstromOperator ρ₀ ρ₁).trace := by
  rw [binaryDiscriminationError_apply, helstromOperator_def]
  have h1 : RCLike.re ((1 - E) * ρ₀).trace = 1 - RCLike.re (E * ρ₀).trace := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, map_sub, hρ₀.re_trace]
  have h2 : RCLike.re (E * (((1 / 2 : ℝ) : ℂ) • (ρ₀ - ρ₁))).trace =
      (1 / 2 : ℝ) * (RCLike.re (E * ρ₀).trace - RCLike.re (E * ρ₁).trace) := by
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
    simp [RCLike.re_to_complex]
  rw [h1, h2]
  ring

/-- **Helstrom Lower Bound**: for equal-prior discrimination of density matrices `ρ₀` and `ρ₁`,
every POVM effect `E` satisfies `(1 - T(ρ₀, ρ₁)) / 2 ≤ P_e(E)`. -/
theorem helstrom_lower_bound {N : ℕ} {ρ₀ ρ₁ E : Matrix (Fin N) (Fin N) ℂ}
    (hρ₀ : ρ₀.IsDensityMatrix) (hρ₁ : ρ₁.IsDensityMatrix) (hE : E.IsEffect) :
    (1 - Matrix.traceDist ρ₀ ρ₁) / 2 ≤ binaryDiscriminationError ρ₀ ρ₁ E := by
  rw [binaryDiscriminationError_eq_half_sub hρ₀]
  have hle : RCLike.re (E * helstromOperator ρ₀ ρ₁).trace ≤
      Matrix.posPartTrace (helstromOperator ρ₀ ρ₁) :=
    Matrix.re_trace_mul_le_posPartTrace
      (isHermitian_helstromOperator hρ₀.isHermitian hρ₁.isHermitian) hE
  rw [posPartTrace_helstromOperator hρ₀ hρ₁] at hle
  linarith

/-- **Helstrom Achievability Theorem**: the Helstrom projector `Π₊` attains the Helstrom
minimum error probability `(1 - T(ρ₀, ρ₁)) / 2`. -/
theorem binaryDiscriminationError_helstromProjector {N : ℕ} {ρ₀ ρ₁ : Matrix (Fin N) (Fin N) ℂ}
    (hρ₀ : ρ₀.IsDensityMatrix) (hρ₁ : ρ₁.IsDensityMatrix) :
    binaryDiscriminationError ρ₀ ρ₁ (helstromProjector ρ₀ ρ₁) =
      (1 - Matrix.traceDist ρ₀ ρ₁) / 2 := by
  rw [binaryDiscriminationError_eq_half_sub hρ₀, re_trace_mul_helstromProjector,
    posPartTrace_helstromOperator hρ₀ hρ₁]
  ring

/-- **Helstrom Optimality Theorem**: the Helstrom projector minimizes `binaryDiscriminationError`
over all POVM effects `E`. -/
theorem binaryDiscriminationError_helstromProjector_le {N : ℕ}
    {ρ₀ ρ₁ E : Matrix (Fin N) (Fin N) ℂ} (hρ₀ : ρ₀.IsDensityMatrix)
    (hρ₁ : ρ₁.IsDensityMatrix) (hE : E.IsEffect) :
    binaryDiscriminationError ρ₀ ρ₁ (helstromProjector ρ₀ ρ₁) ≤
      binaryDiscriminationError ρ₀ ρ₁ E :=
  (binaryDiscriminationError_helstromProjector hρ₀ hρ₁).symm ▸
    helstrom_lower_bound hρ₀ hρ₁ hE

end HelstromMeasurement

/-! ### Section 4: Pure-State Helstrom Formula, QHT Overlap Identity, and Fin 4 Witness -/

section PureStateAndStegoDecoding

/-- **Pure-State Helstrom Minimum Error Formula**: for normalized pure states `ψ₀` and `ψ₁`,
the Helstrom minimum discrimination error equals `(1 - √(1 - ‖⟪ψ₀, ψ₁⟫_ℂ‖²)) / 2`. -/
theorem helstrom_pureState_minError {N : ℕ} {ψ₀ ψ₁ : EuclideanSpace ℂ (Fin N)}
    (hψ₀ : QuantumInformation.IsNormalizedState ψ₀)
    (hψ₁ : QuantumInformation.IsNormalizedState ψ₁) :
    binaryDiscriminationError (Matrix.pureStateDensity ψ₀) (Matrix.pureStateDensity ψ₁)
        (helstromProjector (Matrix.pureStateDensity ψ₀) (Matrix.pureStateDensity ψ₁)) =
      (1 - √(1 - ‖⟪ψ₀, ψ₁⟫_ℂ‖ ^ 2)) / 2 := by
  rw [binaryDiscriminationError_helstromProjector
      (Matrix.isDensityMatrix_pureStateDensity hψ₀.norm_eq_one)
      (Matrix.isDensityMatrix_pureStateDensity hψ₁.norm_eq_one),
    traceDist_pureStateDensity hψ₀ hψ₁]

/-- Positive QHT-perturbed candidate stego state `|ψ₊⟩ = V₊(ε) |c⟩`. -/
def stegoCandidatePos (N : ℕ) (ε : ℝ) (c : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  stegoState N 1 ε c

theorem stegoCandidatePos_def (N : ℕ) (ε : ℝ) (c : EuclideanSpace ℂ (Fin N)) :
    stegoCandidatePos N ε c = stegoState N 1 ε c := by rfl

@[simp, grind =]
theorem stegoCandidatePos_apply (N : ℕ) (ε : ℝ) (c : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    (stegoCandidatePos N ε c).ofLp i = (stegoState N 1 ε c).ofLp i := by rfl

/-- Negative QHT-perturbed candidate stego state `|ψ₋⟩ = V₋(ε) |c⟩`. -/
def stegoCandidateNeg (N : ℕ) (ε : ℝ) (c : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  stegoState N (-1) ε c

theorem stegoCandidateNeg_def (N : ℕ) (ε : ℝ) (c : EuclideanSpace ℂ (Fin N)) :
    stegoCandidateNeg N ε c = stegoState N (-1) ε c := by rfl

@[simp, grind =]
theorem stegoCandidateNeg_apply (N : ℕ) (ε : ℝ) (c : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    (stegoCandidateNeg N ε c).ofLp i = (stegoState N (-1) ε c).ofLp i := by rfl

/-- Normalization of `stegoCandidatePos N ε c` when `c` is normalized. -/
theorem isNormalizedState_stegoCandidatePos {N : ℕ} (ε : ℝ) {c : EuclideanSpace ℂ (Fin N)}
    (hc : QuantumInformation.IsNormalizedState c) :
    QuantumInformation.IsNormalizedState (stegoCandidatePos N ε c) :=
  isNormalizedState_stegoState 1 ε hc

/-- Normalization of `stegoCandidateNeg N ε c` when `c` is normalized. -/
theorem isNormalizedState_stegoCandidateNeg {N : ℕ} (ε : ℝ) {c : EuclideanSpace ℂ (Fin N)}
    (hc : QuantumInformation.IsNormalizedState c) :
    QuantumInformation.IsNormalizedState (stegoCandidateNeg N ε c) :=
  isNormalizedState_stegoState (-1) ε hc

/-- Adjoint relation between the positive and negative QHT steganographic embeddings:
`V₊(ε)† = V₋(ε)`. -/
theorem stegoEmbedding_pos_conjTranspose_eq_neg (N : ℕ) (ε : ℝ) :
    (stegoEmbedding N 1 ε)ᴴ = stegoEmbedding N (-1) ε :=
  stegoEmbedding_conjTranspose N 1 ε

/-- Exact inner-product overlap between the positive and negative QHT candidate stego states:
`⟪ψ₊, ψ₋⟫_ℂ = ⟪c, exp(-2 ε G_H) c⟫_ℂ`. -/
theorem inner_stegoCandidate_eq (N : ℕ) (ε : ℝ) (c : EuclideanSpace ℂ (Fin N)) :
    ⟪stegoCandidatePos N ε c, stegoCandidateNeg N ε c⟫_ℂ =
      ⟪c, (NormedSpace.exp ((-2 * ε : ℝ) • qhtGenerator N)).toEuclideanLin c⟫_ℂ := by
  rw [stegoCandidatePos_def, stegoCandidateNeg_def, stegoState_def, stegoState_def,
    ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    stegoEmbedding_pos_conjTranspose_eq_neg]
  have hcomp :
      (stegoEmbedding N (-1) ε).toEuclideanLin ((stegoEmbedding N (-1) ε).toEuclideanLin c) =
        (stegoEmbedding N (-1) ε * stegoEmbedding N (-1) ε).toEuclideanLin c := by
    change (Matrix.toLpLin 2 2 (stegoEmbedding N (-1) ε))
        ((Matrix.toLpLin 2 2 (stegoEmbedding N (-1) ε)) c) =
      Matrix.toLpLin 2 2 (stegoEmbedding N (-1) ε * stegoEmbedding N (-1) ε) c
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hcomp, stegoEmbedding_mul_stegoEmbedding, stegoEmbedding_def]
  congr 2
  ring_nf

/-- **Helstrom Stego Minimum Decoding Error Identity**: for any normalized cover state `c`,
the optimal Helstrom decoding error distinguishing `stegoCandidatePos N ε c` from
`stegoCandidateNeg N ε c` is `(1 - √(1 - ‖⟪c, exp(-2 ε G_H) c⟫_ℂ‖²)) / 2`. -/
theorem helstrom_stego_minError_eq {N : ℕ} (ε : ℝ) {c : EuclideanSpace ℂ (Fin N)}
    (hc : QuantumInformation.IsNormalizedState c) :
    binaryDiscriminationError
        (Matrix.pureStateDensity (stegoCandidatePos N ε c))
        (Matrix.pureStateDensity (stegoCandidateNeg N ε c))
        (helstromProjector (Matrix.pureStateDensity (stegoCandidatePos N ε c))
          (Matrix.pureStateDensity (stegoCandidateNeg N ε c))) =
      (1 - √(1 - ‖⟪c, (NormedSpace.exp ((-2 * ε : ℝ) • qhtGenerator N)).toEuclideanLin c⟫_ℂ‖ ^
        2)) / 2 := by
  rw [helstrom_pureState_minError (isNormalizedState_stegoCandidatePos ε hc)
    (isNormalizedState_stegoCandidateNeg ε hc), inner_stegoCandidate_eq]

/-- **Concrete `Fin 4` (`n = 2` qubits) non-vacuity witness**: for the 2-qubit cover state
`|c⟩ = |0⟩` and embedding strength `ε = π / 4`, the candidate stego states have overlap `1 / 2`,
strictly positive trace distance `√3 / 2`, and Helstrom error `(1 - √3 / 2) / 2 < 1 / 2`. -/
theorem exists_helstrom_stego_fin_four :
    ∃ (ε : ℝ) (c : EuclideanSpace ℂ (Fin 4)),
      QuantumInformation.IsNormalizedState c ∧
        ⟪stegoCandidatePos 4 ε c, stegoCandidateNeg 4 ε c⟫_ℂ = (1 / 2 : ℂ) ∧
        Matrix.traceDist (Matrix.pureStateDensity (stegoCandidatePos 4 ε c))
          (Matrix.pureStateDensity (stegoCandidateNeg 4 ε c)) = √3 / 2 ∧
        0 < Matrix.traceDist (Matrix.pureStateDensity (stegoCandidatePos 4 ε c))
          (Matrix.pureStateDensity (stegoCandidateNeg 4 ε c)) ∧
        binaryDiscriminationError (Matrix.pureStateDensity (stegoCandidatePos 4 ε c))
          (Matrix.pureStateDensity (stegoCandidateNeg 4 ε c))
          (helstromProjector (Matrix.pureStateDensity (stegoCandidatePos 4 ε c))
            (Matrix.pureStateDensity (stegoCandidateNeg 4 ε c))) = (1 - √3 / 2) / 2 ∧
        binaryDiscriminationError (Matrix.pureStateDensity (stegoCandidatePos 4 ε c))
          (Matrix.pureStateDensity (stegoCandidateNeg 4 ε c))
          (helstromProjector (Matrix.pureStateDensity (stegoCandidatePos 4 ε c))
            (Matrix.pureStateDensity (stegoCandidateNeg 4 ε c))) < 1 / 2 := by
  let ε : ℝ := Real.pi / 4
  let c : EuclideanSpace ℂ (Fin 4) := EuclideanSpace.single (0 : Fin 4) (1 : ℂ)
  have hc : QuantumInformation.IsNormalizedState c := by
    rw [QuantumInformation.isNormalizedState_iff]
    simp [c]
  have hpos := isNormalizedState_stegoCandidatePos ε hc
  have hneg := isNormalizedState_stegoCandidateNeg ε hc
  let d : Fin 4 → ℂ := fun k ↦
    Complex.exp ((((-2 : ℝ) * ε : ℝ) : ℂ) * qhtGeneratorMask 4 k.val)
  have hconj : NormedSpace.exp ((-2 * ε : ℝ) • qhtGenerator 4) =
      (qftMatrix 4)ᴴ * Matrix.diagonal d * qftMatrix 4 := by
    have heq : NormedSpace.exp ((-2 * ε : ℝ) • qhtGenerator 4) = stegoEmbedding 4 (-2) ε := by
      rw [stegoEmbedding_def]
    have hleft := congrArg (fun M ↦ (qftMatrix 4)ᴴ * M * qftMatrix 4)
      (qftMatrix_mul_stegoEmbedding (by norm_num : 1 ≤ 4) (-2) ε)
    have hF1 : (qftMatrix 4)ᴴ * qftMatrix 4 = 1 :=
      qftMatrix_conjTranspose_mul_self (by norm_num : 1 ≤ 4)
    rw [heq]
    calc stegoEmbedding 4 (-2) ε
        = ((qftMatrix 4)ᴴ * qftMatrix 4) * stegoEmbedding 4 (-2) ε *
            ((qftMatrix 4)ᴴ * qftMatrix 4) := by rw [hF1, Matrix.one_mul, Matrix.mul_one]
      _ = (qftMatrix 4)ᴴ * (qftMatrix 4 * stegoEmbedding 4 (-2) ε * (qftMatrix 4)ᴴ) *
            qftMatrix 4 := by simp only [Matrix.mul_assoc]
      _ = (qftMatrix 4)ᴴ * Matrix.diagonal d * qftMatrix 4 := hleft
  have hFc : ∀ k : Fin 4, ((qftMatrix 4).toEuclideanLin c).ofLp k = (1 / 2 : ℂ) := by
    intro k; change (Matrix.toLpLin 2 2 (qftMatrix 4) c).ofLp k = (1 / 2 : ℂ)
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    simp only [Matrix.mulVec, dotProduct, c, EuclideanSpace.single, PiLp.ofLp_single,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, qftMatrix_apply, Fin.val_zero, Nat.cast_zero, QuantumQuery.qftPhase_zero_left,
      mul_one]
    have hsqrt4 : Real.sqrt (4 : ℕ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4]; push_cast; norm_num
  have hoverlap_exp :
      ⟪c, (NormedSpace.exp ((-2 * ε : ℝ) • qhtGenerator 4)).toEuclideanLin c⟫_ℂ =
        (1 / 2 : ℂ) := by
    rw [hconj, ← Matrix.inner_toEuclideanLin_toEuclideanLin, PiLp.inner_apply]
    have hterm : ∀ k : Fin 4,
        ⟪((qftMatrix 4).toEuclideanLin c).ofLp k,
          ((Matrix.diagonal d).toEuclideanLin ((qftMatrix 4).toEuclideanLin c)).ofLp k⟫_ℂ =
          (1 / 4 : ℂ) * d k := by
      intro k
      have hdk : ((Matrix.diagonal d).toEuclideanLin
          ((qftMatrix 4).toEuclideanLin c)).ofLp k = d k * (1 / 2 : ℂ) := by
        change (Matrix.toLpLin 2 2 (Matrix.diagonal d)
          ((qftMatrix 4).toEuclideanLin c)).ofLp k = _
        rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal, hFc k]
      rw [RCLike.inner_apply', hdk, hFc k]; simp only [map_div₀, map_one, map_ofNat]; ring
    simp_rw [hterm, Fin.sum_univ_four]
    have hd0 : d 0 = 1 := by simp [d, qhtGeneratorMask_zero]
    have hd1 : d 1 = Complex.I := by
      dsimp only [d]; rw [qhtGeneratorMask_pos (by norm_num : 1 ≤ (1 : Fin 4).val) (by norm_num)]
      have hexp : ((((-2 : ℝ) * ε : ℝ) : ℂ) * (-Complex.I)) =
          ((Real.pi / 2 : ℂ) * Complex.I) := by dsimp only [ε]; push_cast; ring
      rw [hexp, Complex.exp_pi_div_two_mul_I]
    have hd2 : d 2 = 1 := by
      dsimp only [d]
      rw [show (2 : Fin 4).val = 2 from rfl, qhtGeneratorMask_half (N := 4) (by norm_num : 2 ≤ 4)]
      simp
    have hd3 : d 3 = -Complex.I := by
      dsimp only [d]
      rw [qhtGeneratorMask_neg (N := 4) (k := (3 : Fin 4).val) (by norm_num) (by norm_num)]
      have hexp : ((((-2 : ℝ) * ε : ℝ) : ℂ) * Complex.I) =
          -((Real.pi / 2 : ℂ) * Complex.I) := by dsimp only [ε]; push_cast; ring
      rw [hexp, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    rw [hd0, hd1, hd2, hd3]; ring
  have hoverlap : ⟪stegoCandidatePos 4 ε c, stegoCandidateNeg 4 ε c⟫_ℂ = (1 / 2 : ℂ) := by
    rw [inner_stegoCandidate_eq, hoverlap_exp]
  have hsqrt3 : √(1 - ‖(1 / 2 : ℂ)‖ ^ 2) = √3 / 2 := by
    have hnorm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    have h34 : (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = (√3 / 2) ^ 2 := by
      calc (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = (√3) ^ 2 / 2 ^ 2 := by
            rw [Real.sq_sqrt (by norm_num)]; norm_num
        _ = (√3 / 2) ^ 2 := (div_pow _ _ _).symm
    rw [hnorm, h34, Real.sqrt_sq (by positivity)]
  have htd : Matrix.traceDist (Matrix.pureStateDensity (stegoCandidatePos 4 ε c))
      (Matrix.pureStateDensity (stegoCandidateNeg 4 ε c)) = √3 / 2 := by
    rw [traceDist_pureStateDensity hpos hneg, hoverlap, hsqrt3]
  have herr : binaryDiscriminationError (Matrix.pureStateDensity (stegoCandidatePos 4 ε c))
      (Matrix.pureStateDensity (stegoCandidateNeg 4 ε c))
      (helstromProjector (Matrix.pureStateDensity (stegoCandidatePos 4 ε c))
        (Matrix.pureStateDensity (stegoCandidateNeg 4 ε c))) = (1 - √3 / 2) / 2 := by
    rw [helstrom_stego_minError_eq ε hc, hoverlap_exp, hsqrt3]
  have hsqrt3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨ε, c, hc, hoverlap, htd, ?_, herr, ?_⟩
  · rw [htd]; positivity
  · rw [herr]; linarith

end PureStateAndStegoDecoding

end Papers.arxiv_2609_07894
