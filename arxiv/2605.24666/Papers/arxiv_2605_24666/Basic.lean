module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyukpyo Hong, Qin Li, Matthew J. Colbrook,
   Hanbaek Lyu, "Finding Koopman Invariant Subspaces via Personalized PageRank",
   arXiv:2605.24666, https://arxiv.org/abs/2605.24666. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.KoopmanOperator.Basic
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.DampedStochastic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Foundations for Koopman Invariant Subspace Detection via Personalized PageRank

Foundational definitions and identities for sub-dictionary selection in Extended Dynamic Mode
Decomposition (EDMD) via Personalized PageRank (PPR), formalized under standard Lean axioms:

1. **Nonsingular $L^2(\mathcal{M}, \mu)$ Koopman operator**: `koopmanOp`, `coeFn_koopmanOp`,
   `norm_koopmanOp_apply_le`, `koopmanOp_eq_koopmanL2CLM`, `memLp_comp_of_map_le_smul`, and
   `toLp_comp_eq_koopmanOp`.
2. **EDMD matrices and normal equations**: `evalMatrix`, `edmdMatrix`,
   `pinv_mul_self_of_mulVec_injective`, `edmdMatrix_eq_normal`, and
   `edmdMatrix_col_isLeastSquaresSol`.
3. **Population Galerkin projection**: `edmdApprox`, `popGramMatrix`, `popCrossMatrix`,
   `popEdmdMatrix`, positive definiteness under linear independence, orthonormal specialization,
   and Galerkin orthogonality `inner_edmdApprox_popEdmdMatrix_eq`.
4. **Entrywise modulus, row normalization, and block partitions**: `entryNorm`, `rowSumAbs`,
   `rowNorm`, block submatrices `topLeftBlock`/`topRightBlock`/`bottomLeftBlock`/`bottomRightBlock`,
   `zeroBottomLeft`, `zeroTopRightAndRenorm`, and `couplingEta`.
5. **Damped resolvent, PR/PPR vectors, and ranking gaps**: Neumann series expansion and
   bounds for `dampedResolvent`, `pprVec`, `prVec`, `multiSeedPprVec`, `vecGap`, `prGap`, and
   `pprGap`.

## Source correspondence

- `neurips_2026_ver-for-arXiv-3.tex` (`arXiv:2605.24666`),
  Sections `\label{sec:algorithm}`, and Appendix `\label{app:prelim}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2605_24666

/-! ### 1. Nonsingular $L^2(\mathcal{M}, \mu)$ Koopman operator -/

section KoopmanOperator

variable {M : Type*} [MeasurableSpace M] {μ : Measure M}

/-- Nonsingular $L^2(\mathcal{M}, \mu)$ Koopman operator `φ ↦ φ ∘ F` for `μ.map F ≤ C • μ`. -/
noncomputable def koopmanOp (F : M → M) (hF : Measurable F) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hmap : μ.map F ≤ C • μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  MeasureTheory.Lp.compOfMapLeSmul ℂ hF hC hmap

/-- Definitional unfolding of `koopmanOp`. -/
lemma koopmanOp_def (F : M → M) (hF : Measurable F) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hmap : μ.map F ≤ C • μ) :
    koopmanOp F hF hC hmap = MeasureTheory.Lp.compOfMapLeSmul ℂ hF hC hmap := rfl

/-- Almost-everywhere evaluation `⇑(koopmanOp F hF hC hmap φ) =ᵐ[μ] ⇑φ ∘ F`. -/
theorem coeFn_koopmanOp (F : M → M) (hF : Measurable F) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hmap : μ.map F ≤ C • μ) (φ : Lp ℂ 2 μ) :
    ⇑(koopmanOp F hF hC hmap φ) =ᵐ[μ] ⇑φ ∘ F :=
  MeasureTheory.Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) (E := ℂ) hF hC hmap φ

/-- Norm bound `‖koopmanOp F hF hC hmap φ‖ ≤ C.toReal ^ (1 / 2 : ℝ) * ‖φ‖` on `Lp ℂ 2 μ`. -/
theorem norm_koopmanOp_apply_le (F : M → M) (hF : Measurable F) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hmap : μ.map F ≤ C • μ) (φ : Lp ℂ 2 μ) :
    ‖koopmanOp F hF hC hmap φ‖ ≤ C.toReal ^ (1 / 2 : ℝ) * ‖φ‖ := by
  have hle := MeasureTheory.Lp.norm_compOfMapLeSmul_le (𝕜 := ℂ) (E := ℂ) hF hC hmap φ
  have hexp : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by simp
  rw [hexp, ← ENNReal.toReal_rpow] at hle
  exact hle

/-- Compatibility of `koopmanOp` with `MeasureTheory.koopmanL2CLM` for measure-preserving maps. -/
theorem koopmanOp_eq_koopmanL2CLM (F : M → M) (hf : MeasurePreserving F μ μ) :
    koopmanOp F hf.measurable ENNReal.one_ne_top (by rw [one_smul, hf.map_eq]) =
      MeasureTheory.koopmanL2CLM F hf := by
  ext φ
  have h1 : ⇑(koopmanOp F hf.measurable ENNReal.one_ne_top
      (by rw [one_smul, hf.map_eq]) φ) =ᵐ[μ] ⇑φ ∘ F :=
    coeFn_koopmanOp F hf.measurable ENNReal.one_ne_top (by rw [one_smul, hf.map_eq]) φ
  have h2 : ⇑(MeasureTheory.koopmanL2CLM F hf φ) =ᵐ[μ] ⇑φ ∘ F :=
    MeasureTheory.coeFn_koopmanL2 F hf φ
  exact h1.trans h2.symm

/-- Precomposition with `F` satisfying `μ.map F ≤ C • μ` (`C ≠ ∞`) preserves `MemLp f 2 μ`. -/
theorem memLp_comp_of_map_le_smul {F : M → M} (hF : Measurable F) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hmap : μ.map F ≤ C • μ) {f : M → ℂ} (hf : MemLp f 2 μ) : MemLp (f ∘ F) 2 μ := by
  have haesm : AEStronglyMeasurable (f ∘ F) μ :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (QuasiMeasurePreserving.of_map_le_smul hF hmap)
  rw [memLp_iff]
  exact (eLpNorm_comp_le_of_map_le_smul hF.aemeasurable hmap 2).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hC)
      hf.eLpNorm_lt_top)

/-- Applying `koopmanOp` to `hf.toLp f` equals `(memLp_comp_of_map_le_smul ...).toLp (f ∘ F)`. -/
theorem toLp_comp_eq_koopmanOp {F : M → M} (hF : Measurable F) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hmap : μ.map F ≤ C • μ) {f : M → ℂ} (hf : MemLp f 2 μ) :
    (memLp_comp_of_map_le_smul hF hC hmap hf).toLp (f ∘ F) =
      koopmanOp F hF hC hmap (hf.toLp f) := by
  refine Lp.ext ?_
  filter_upwards [(memLp_comp_of_map_le_smul hF hC hmap hf).coeFn_toLp,
    coeFn_koopmanOp F hF hC hmap (hf.toLp f),
    (QuasiMeasurePreserving.of_map_le_smul hF hmap).ae_eq_comp hf.coeFn_toLp] with x h1 h2 h3
  exact h1.trans (h3.symm.trans h2.symm)

end KoopmanOperator

/-! ### 2. EDMD matrices and normal equations -/

section EdmdMatrices

/-- Snapshot evaluation matrix `Ψ(X) ∈ ℂ^{m × n}` with `(i, j)` entry `ψ j (x i)`. -/
def evalMatrix {M : Type*} {m n : ℕ} (ψ : Fin n → M → ℂ) (x : Fin m → M) :
    Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j ↦ ψ j (x i)

/-- Definitional unfolding of `evalMatrix`. -/
lemma evalMatrix_def {M : Type*} {m n : ℕ} (ψ : Fin n → M → ℂ) (x : Fin m → M) :
    evalMatrix ψ x = Matrix.of fun i j ↦ ψ j (x i) := rfl

/-- Entrywise evaluation of `evalMatrix`. -/
@[simp, grind =]
lemma evalMatrix_apply {M : Type*} {m n : ℕ} (ψ : Fin n → M → ℂ) (x : Fin m → M)
    (i : Fin m) (j : Fin n) : evalMatrix ψ x i j = ψ j (x i) := rfl

/-- Extended Dynamic Mode Decomposition (EDMD) matrix `K_{n,m} = Ψ(X)⁺ Ψ(F ∘ X)`. -/
noncomputable def edmdMatrix {M : Type*} {m n : ℕ} (ψ : Fin n → M → ℂ) (F : M → M)
    (x : Fin m → M) : Matrix (Fin n) (Fin n) ℂ := (evalMatrix ψ x).pinv * evalMatrix ψ (F ∘ x)

/-- Definitional unfolding of `edmdMatrix`. -/
lemma edmdMatrix_def {M : Type*} {m n : ℕ} (ψ : Fin n → M → ℂ) (F : M → M) (x : Fin m → M) :
    edmdMatrix ψ F x = (evalMatrix ψ x).pinv * evalMatrix ψ (F ∘ x) := rfl

/-- Entrywise evaluation of `edmdMatrix`. -/
@[simp, grind =]
lemma edmdMatrix_apply {M : Type*} {m n : ℕ} (ψ : Fin n → M → ℂ) (F : M → M)
    (x : Fin m → M) (i j : Fin n) :
    edmdMatrix ψ F x i j = ∑ k : Fin m, (evalMatrix ψ x).pinv i k * ψ j (F (x k)) := rfl

/-- Left-inverse identity `A.pinv * A = 1` when `A.mulVec` is injective. -/
theorem pinv_mul_self_of_mulVec_injective {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : Function.Injective A.mulVec) : A.pinv * A = 1 := by
  have hU : IsUnit (Aᴴ * A) := (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA
  have hdet : IsUnit (Aᴴ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  rw [Matrix.pinv_eq_of_mulVec_injective hA, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]

/-- Under full column rank `Function.Injective (evalMatrix ψ x).mulVec`, `(evalMatrix ψ x)ᴴ *
evalMatrix ψ x` is a unit and `edmdMatrix ψ F x` satisfies the normal-equation formula. -/
theorem edmdMatrix_eq_normal {M : Type*} {m n : ℕ} (ψ : Fin n → M → ℂ) (F : M → M)
    (x : Fin m → M) (hX : Function.Injective (evalMatrix ψ x).mulVec) :
    IsUnit ((evalMatrix ψ x)ᴴ * evalMatrix ψ x) ∧
      edmdMatrix ψ F x =
        ((evalMatrix ψ x)ᴴ * evalMatrix ψ x)⁻¹ * (evalMatrix ψ x)ᴴ * evalMatrix ψ (F ∘ x) :=
  ⟨(Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective (evalMatrix ψ x)).mpr hX,
    by rw [edmdMatrix, Matrix.pinv_eq_of_mulVec_injective hX]⟩

/-- Each column `j` of `edmdMatrix ψ F x` is a Euclidean least-squares solution for
`evalMatrix ψ x` and column `j` of `evalMatrix ψ (F ∘ x)`. -/
theorem edmdMatrix_col_isLeastSquaresSol {M : Type*} {m n : ℕ} (ψ : Fin n → M → ℂ)
    (F : M → M) (x : Fin m → M) (j : Fin n) :
    Matrix.IsLeastSquaresSol (evalMatrix ψ x)
      (WithLp.toLp 2 fun i : Fin m ↦ evalMatrix ψ (F ∘ x) i j)
      (WithLp.toLp 2 fun i : Fin n ↦ edmdMatrix ψ F x i j) := by
  have hcol :
      (evalMatrix ψ x).pinv.toEuclideanLin
          (WithLp.toLp 2 fun i : Fin m ↦ evalMatrix ψ (F ∘ x) i j) =
        (WithLp.toLp 2 fun i : Fin n ↦ edmdMatrix ψ F x i j) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [← hcol]
  exact Matrix.isLeastSquaresSol_pinv (evalMatrix ψ x) _

end EdmdMatrices

/-! ### 3. Population Gram, cross-covariance, population EDMD, and Galerkin projection -/

section PopulationGalerkin

variable {M : Type*} [MeasurableSpace M] (μ : Measure M) {n : ℕ}

/-- Linear combination `∑ i, K i j • ψ i` representing column `j` of matrix `K` in `ψ`. -/
noncomputable def edmdApprox {μ : Measure M} (ψ : Fin n → Lp ℂ 2 μ)
    (K : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : Lp ℂ 2 μ := ∑ i : Fin n, K i j • ψ i

/-- Definitional unfolding of `edmdApprox`. -/
lemma edmdApprox_def {μ : Measure M} (ψ : Fin n → Lp ℂ 2 μ) (K : Matrix (Fin n) (Fin n) ℂ)
    (j : Fin n) : edmdApprox ψ K j = ∑ i : Fin n, K i j • ψ i := rfl

/-- Population Gram matrix `G ∈ ℂ^{n × n}` with `(i, j)` entry `⟪ψ i, ψ j⟫_ℂ`. -/
noncomputable def popGramMatrix (ψ : Fin n → Lp ℂ 2 μ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ ⟪ψ i, ψ j⟫_ℂ

/-- Entrywise evaluation of `popGramMatrix`. -/
@[simp, grind =]
lemma popGramMatrix_apply (ψ : Fin n → Lp ℂ 2 μ) (i j : Fin n) :
    popGramMatrix μ ψ i j = ⟪ψ i, ψ j⟫_ℂ := rfl

/-- Population cross-covariance matrix `A ∈ ℂ^{n × n}` with `(i, j)` entry `⟪ψ i, K (ψ j)⟫_ℂ`. -/
noncomputable def popCrossMatrix {μ : Measure M} (ψ : Fin n → Lp ℂ 2 μ)
    (K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ ⟪ψ i, K (ψ j)⟫_ℂ

/-- Entrywise evaluation of `popCrossMatrix`. -/
@[simp, grind =]
lemma popCrossMatrix_apply {μ : Measure M} (ψ : Fin n → Lp ℂ 2 μ)
    (K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (i j : Fin n) :
    popCrossMatrix ψ K i j = ⟪ψ i, K (ψ j)⟫_ℂ := rfl

/-- Population EDMD matrix `K_n = G⁻¹ A ∈ ℂ^{n × n}` of the Galerkin projection on `ψ`. -/
noncomputable def popEdmdMatrix (ψ : Fin n → Lp ℂ 2 μ)
    (K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Matrix (Fin n) (Fin n) ℂ :=
  (popGramMatrix μ ψ)⁻¹ * popCrossMatrix ψ K

/-- Definitional unfolding of `popEdmdMatrix`. -/
lemma popEdmdMatrix_def (ψ : Fin n → Lp ℂ 2 μ) (K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    popEdmdMatrix μ ψ K = (popGramMatrix μ ψ)⁻¹ * popCrossMatrix ψ K := rfl

/-- `popGramMatrix μ ψ` is Hermitian. -/
theorem isHermitian_popGramMatrix (ψ : Fin n → Lp ℂ 2 μ) : (popGramMatrix μ ψ).IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by simp [inner_conj_symm]

private lemma star_dotProduct_popGramMatrix_mulVec (ψ : Fin n → Lp ℂ 2 μ) (x : Fin n → ℂ) :
    star x ⬝ᵥ (popGramMatrix μ ψ *ᵥ x) =
      ⟪∑ i : Fin n, x i • ψ i, ∑ j : Fin n, x j • ψ j⟫_ℂ := by
  rw [sum_inner]
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, popGramMatrix_apply, inner_sum,
    inner_smul_left, inner_smul_right, Finset.mul_sum, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `popGramMatrix μ ψ` is positive semidefinite. -/
theorem posSemidef_popGramMatrix (ψ : Fin n → Lp ℂ 2 μ) : (popGramMatrix μ ψ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_popGramMatrix μ ψ) fun x ↦ ?_
  rw [star_dotProduct_popGramMatrix_mulVec, inner_self_eq_norm_sq_to_K]
  exact pow_nonneg (Complex.zero_le_real.mpr (norm_nonneg (∑ i : Fin n, x i • ψ i))) 2

/-- When `ψ` is `ℂ`-linearly independent, `popGramMatrix μ ψ` is Hermitian positive definite. -/
theorem posDef_popGramMatrix (ψ : Fin n → Lp ℂ 2 μ) (hψ : LinearIndependent ℂ ψ) :
    (popGramMatrix μ ψ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_popGramMatrix μ ψ) fun x hx ↦ ?_
  rw [star_dotProduct_popGramMatrix_mulVec, inner_self_eq_norm_sq_to_K]
  have hsum : ∑ i : Fin n, x i • ψ i ≠ 0 := fun h0 ↦
    hx (funext ((Fintype.linearIndependent_iff.mp hψ) x h0))
  exact pow_pos (Complex.zero_lt_real.mpr ((norm_pos_iff (E := Lp ℂ 2 μ)).mpr hsum)) 2

/-- When `ψ` is `ℂ`-linearly independent, `popGramMatrix μ ψ` is invertible (`IsUnit`). -/
theorem isUnit_popGramMatrix (ψ : Fin n → Lp ℂ 2 μ) (hψ : LinearIndependent ℂ ψ) :
    IsUnit (popGramMatrix μ ψ) := (posDef_popGramMatrix μ ψ hψ).isUnit

/-- When `ψ` is orthonormal, `popGramMatrix μ ψ = 1`. -/
theorem popGramMatrix_orthonormal_eq_one (ψ : Fin n → Lp ℂ 2 μ) (hψ : Orthonormal ℂ ψ) :
    popGramMatrix μ ψ = 1 := by ext i j; simp [orthonormal_iff_ite.mp hψ i j, Matrix.one_apply]

/-- When `ψ` is orthonormal, `popEdmdMatrix μ ψ K = popCrossMatrix ψ K`. -/
theorem popEdmdMatrix_orthonormal (ψ : Fin n → Lp ℂ 2 μ) (hψ : Orthonormal ℂ ψ)
    (K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : popEdmdMatrix μ ψ K = popCrossMatrix ψ K := by
  rw [popEdmdMatrix_def, popGramMatrix_orthonormal_eq_one μ ψ hψ, inv_one, Matrix.one_mul]

/-- **Galerkin orthogonality**: for `ℂ`-linearly independent `ψ`, `edmdApprox ψ (popEdmdMatrix μ
ψ K) j` matches `K (ψ j)` in inner products against every `ψ i`. -/
theorem inner_edmdApprox_popEdmdMatrix_eq (ψ : Fin n → Lp ℂ 2 μ)
    (hψ : LinearIndependent ℂ ψ) (K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (i j : Fin n) :
    ⟪ψ i, edmdApprox ψ (popEdmdMatrix μ ψ K) j⟫_ℂ = ⟪ψ i, K (ψ j)⟫_ℂ := by
  have hdet : IsUnit (popGramMatrix μ ψ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_popGramMatrix μ ψ hψ)
  have hinner : ⟪ψ i, edmdApprox ψ (popEdmdMatrix μ ψ K) j⟫_ℂ =
      (popGramMatrix μ ψ * popEdmdMatrix μ ψ K) i j := by
    simp only [edmdApprox_def, inner_sum, inner_smul_right, Matrix.mul_apply,
      popGramMatrix_apply, mul_comm]
  rw [hinner, popEdmdMatrix_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, popCrossMatrix_apply]

end PopulationGalerkin

/-! ### 4. Entrywise modulus, row normalization, and block operations -/

section RowNormalization

/-- Entrywise norm `|A| ∈ ℝ^{m × n}` with `(i, j)` entry `‖A i j‖`. -/
def entryNorm {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {m n : Type*} (A : Matrix m n 𝕜) :
    Matrix m n ℝ := Matrix.of fun i j ↦ ‖A i j‖

/-- Entrywise evaluation of `entryNorm`. -/
@[simp, grind =]
lemma entryNorm_apply {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {m n : Type*} (A : Matrix m n 𝕜)
    (i : m) (j : n) : entryNorm A i j = ‖A i j‖ := rfl

/-- Absolute row sum `∑ j, ‖A i j‖` of row `i` of `A`. -/
def rowSumAbs {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {m n : Type*} [Fintype n]
    (A : Matrix m n 𝕜) (i : m) : ℝ := ∑ j : n, ‖A i j‖

/-- Definitional unfolding of `rowSumAbs`. -/
lemma rowSumAbs_def {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {m n : Type*} [Fintype n]
    (A : Matrix m n 𝕜) (i : m) : rowSumAbs A i = ∑ j : n, ‖A i j‖ := rfl

/-- Row normalization `\mathcal{R}(|A|) ∈ ℝ^{m × n}` with `(i, j)` entry
`‖A i j‖ / ∑ k, ‖A i k‖`. -/
noncomputable def rowNorm {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {m n : Type*} [Fintype n]
    (A : Matrix m n 𝕜) : Matrix m n ℝ := Matrix.of fun i j ↦ ‖A i j‖ / rowSumAbs A i

/-- Entrywise evaluation of `rowNorm`. -/
@[simp, grind =]
lemma rowNorm_apply {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {m n : Type*} [Fintype n]
    (A : Matrix m n 𝕜) (i : m) (j : n) : rowNorm A i j = ‖A i j‖ / rowSumAbs A i := rfl

/-- Every entry of `rowNorm A` is nonnegative. -/
theorem rowNorm_nonneg {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {m n : Type*} [Fintype n]
    (A : Matrix m n 𝕜) (i : m) (j : n) : 0 ≤ rowNorm A i j :=
  div_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Every row `i` with `0 < rowSumAbs A i` has row sum `1` in `rowNorm A`. -/
theorem sum_rowNorm_eq_one {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {m n : Type*} [Fintype n]
    (A : Matrix m n 𝕜) {i : m} (hi : 0 < rowSumAbs A i) : ∑ j : n, rowNorm A i j = 1 := by
  simp only [rowNorm_apply, ← Finset.sum_div]
  exact div_self hi.ne'

/-- If every row of `A : Matrix m m 𝕜` has positive `rowSumAbs`, then `rowNorm A` is
row-stochastic. -/
theorem rowNorm_mem_rowStochastic {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {m : Type*}
    [Fintype m] [DecidableEq m] (A : Matrix m m 𝕜) (h : ∀ i : m, 0 < rowSumAbs A i) :
    rowNorm A ∈ Matrix.rowStochastic ℝ m :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ rowNorm_nonneg A i j, fun i ↦ sum_rowNorm_eq_one A (h i)⟩

open scoped Matrix.Norms.Operator in
/-- For every matrix `A`, the `L^∞` operator norm of `rowNorm A` is at most `1`. -/
theorem linfty_opNorm_rowNorm_le_one {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n 𝕜) : ‖rowNorm A‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def, ← NNReal.coe_one, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i _
  rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_one]
  simp_rw [coe_nnNorm, Real.norm_of_nonneg (rowNorm_nonneg A i _), rowNorm_apply,
    ← Finset.sum_div]
  exact div_self_le_one (rowSumAbs A i)

/-- Taking `rowNorm` of `entryNorm A` coincides with `rowNorm A`. -/
@[simp]
theorem rowNorm_entryNorm {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {m n : Type*} [Fintype n]
    (A : Matrix m n 𝕜) : rowNorm (entryNorm A) = rowNorm A := by
  ext i j; simp [rowNorm_apply, rowSumAbs_def, entryNorm_apply]

end RowNormalization

section BlockPartitions

/-- Top-left `N × N` submatrix of `A` for `N ≤ Ntilde`. -/
def topLeftBlock {R : Type*} {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (A : Matrix (Fin Ntilde) (Fin Ntilde) R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ A (i.castLE hN) (j.castLE hN)

/-- Entrywise evaluation of `topLeftBlock`. -/
@[simp, grind =]
lemma topLeftBlock_apply {R : Type*} {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (A : Matrix (Fin Ntilde) (Fin Ntilde) R) (i j : Fin N) :
    topLeftBlock hN A i j = A (i.castLE hN) (j.castLE hN) := rfl

/-- Top-right `N × (Ntilde - N)` submatrix of `A` for `N ≤ Ntilde`. -/
def topRightBlock {R : Type*} {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (A : Matrix (Fin Ntilde) (Fin Ntilde) R) : Matrix (Fin N) (Fin (Ntilde - N)) R :=
  Matrix.of fun i j ↦ A (i.castLE hN) ⟨N + j.val, by omega⟩

/-- Entrywise evaluation of `topRightBlock`. -/
@[simp, grind =]
lemma topRightBlock_apply {R : Type*} {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (A : Matrix (Fin Ntilde) (Fin Ntilde) R) (i : Fin N) (j : Fin (Ntilde - N)) :
    topRightBlock hN A i j = A (i.castLE hN) ⟨N + j.val, by omega⟩ := rfl

/-- Bottom-left `(Ntilde - N) × N` submatrix of `A` for `N ≤ Ntilde`. -/
def bottomLeftBlock {R : Type*} {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (A : Matrix (Fin Ntilde) (Fin Ntilde) R) : Matrix (Fin (Ntilde - N)) (Fin N) R :=
  Matrix.of fun i j ↦ A ⟨N + i.val, by omega⟩ (j.castLE hN)

/-- Entrywise evaluation of `bottomLeftBlock`. -/
@[simp, grind =]
lemma bottomLeftBlock_apply {R : Type*} {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (A : Matrix (Fin Ntilde) (Fin Ntilde) R) (i : Fin (Ntilde - N)) (j : Fin N) :
    bottomLeftBlock hN A i j = A ⟨N + i.val, by omega⟩ (j.castLE hN) := rfl

/-- Bottom-right `(Ntilde - N) × (Ntilde - N)` submatrix of `A` for `N ≤ Ntilde`. -/
def bottomRightBlock {R : Type*} {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (A : Matrix (Fin Ntilde) (Fin Ntilde) R) :
    Matrix (Fin (Ntilde - N)) (Fin (Ntilde - N)) R :=
  Matrix.of fun i j ↦ A ⟨N + i.val, by omega⟩ ⟨N + j.val, by omega⟩

/-- Entrywise evaluation of `bottomRightBlock`. -/
@[simp, grind =]
lemma bottomRightBlock_apply {R : Type*} {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (A : Matrix (Fin Ntilde) (Fin Ntilde) R) (i j : Fin (Ntilde - N)) :
    bottomRightBlock hN A i j = A ⟨N + i.val, by omega⟩ ⟨N + j.val, by omega⟩ := rfl

/-- Zeroing out the bottom-left `(Ntilde - N) × N` block (`N ≤ i` and `j < N`) of `A`. -/
def zeroBottomLeft {R : Type*} [Zero R] (N : ℕ) {Ntilde : ℕ}
    (A : Matrix (Fin Ntilde) (Fin Ntilde) R) : Matrix (Fin Ntilde) (Fin Ntilde) R :=
  Matrix.of fun i j ↦ if N ≤ i.val ∧ j.val < N then 0 else A i j

/-- Entrywise evaluation of `zeroBottomLeft`. -/
@[simp, grind =]
lemma zeroBottomLeft_apply {R : Type*} [Zero R] (N : ℕ) {Ntilde : ℕ}
    (A : Matrix (Fin Ntilde) (Fin Ntilde) R) (i j : Fin Ntilde) :
    zeroBottomLeft N A i j = if N ≤ i.val ∧ j.val < N then 0 else A i j := rfl

/-- Zeroing out the top-right `N × (Ntilde - N)` block of `P` and renormalizing the top `N`
rows. -/
noncomputable def zeroTopRightAndRenorm {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ) : Matrix (Fin Ntilde) (Fin Ntilde) ℝ :=
  Matrix.of fun i j ↦
    if i.val < N then
      if j.val < N then P i j / ∑ k : Fin N, P i (k.castLE hN) else 0
    else P i j

/-- Entrywise evaluation of `zeroTopRightAndRenorm`. -/
@[simp, grind =]
lemma zeroTopRightAndRenorm_apply {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ) (i j : Fin Ntilde) :
    zeroTopRightAndRenorm hN P i j =
      if i.val < N then
        if j.val < N then P i j / ∑ k : Fin N, P i (k.castLE hN) else 0
      else P i j := rfl

open scoped Matrix.Norms.Operator in
/-- Coupling parameter `η = 1 - ‖P^{22}‖_∞` of the bottom-right block of `P`. -/
noncomputable def couplingEta {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ) : ℝ := 1 - ‖bottomRightBlock hN P‖

open scoped Matrix.Norms.Operator in
/-- Definitional unfolding of `couplingEta`. -/
lemma couplingEta_def {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ) :
    couplingEta hN P = 1 - ‖bottomRightBlock hN P‖ := rfl

private lemma sum_fin_split {A : Type*} [AddCommMonoid A] {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (f : Fin Ntilde → A) :
    ∑ k : Fin Ntilde, f k =
      (∑ i : Fin N, f (i.castLE hN)) + (∑ j : Fin (Ntilde - N), f ⟨N + j.val, by omega⟩) := by
  rw [← Equiv.sum_comp (finCongr (Nat.add_sub_cancel' hN)) f, Fin.sum_univ_add]; rfl

/-- Zeroing the top-right block of `rowNorm Kᵀ` and renormalizing the top `N` rows coincides
with row-normalizing `(zeroBottomLeft N K)ᵀ`. -/
theorem zeroTopRightAndRenorm_eq_rowNorm_zeroBottomLeft_transpose {N Ntilde : ℕ}
    (hN : N ≤ Ntilde) (K : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)
    (hK : ∀ i : Fin Ntilde, 0 < rowSumAbs Kᵀ i) :
    zeroTopRightAndRenorm hN (rowNorm Kᵀ) = rowNorm (zeroBottomLeft N K)ᵀ := by
  ext i j
  have hrow : rowSumAbs (zeroBottomLeft N K)ᵀ i =
      if i.val < N then ∑ k : Fin N, ‖K (k.castLE hN) i‖ else rowSumAbs Kᵀ i := by
    simp only [rowSumAbs_def, Matrix.transpose_apply]
    split_ifs with hi
    · rw [sum_fin_split hN]
      have htop : ∑ k : Fin N, ‖zeroBottomLeft N K (k.castLE hN) i‖ =
          ∑ k : Fin N, ‖K (k.castLE hN) i‖ :=
        Finset.sum_congr rfl fun k _ ↦ by
          have hk : ¬ (N ≤ (k.castLE hN).val ∧ i.val < N) := by simp
          rw [zeroBottomLeft_apply, ite_eq_right hk]
      have hbot : ∑ m : Fin (Ntilde - N), ‖zeroBottomLeft N K ⟨N + m.val, by omega⟩ i‖ = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by
          have hm : N ≤ (⟨N + m.val, by omega⟩ : Fin Ntilde).val ∧ i.val < N := ⟨by simp, hi⟩
          rw [zeroBottomLeft_apply, ite_eq_left hm, norm_zero]
      rw [htop, hbot, add_zero]
    · exact Finset.sum_congr rfl fun l _ ↦ by
        have hl : ¬ (N ≤ l.val ∧ i.val < N) := fun h ↦ hi h.2
        rw [zeroBottomLeft_apply, ite_eq_right hl]
  simp only [zeroTopRightAndRenorm_apply, rowNorm_apply, Matrix.transpose_apply, hrow]
  split_ifs with hi hj
  · have hk : ¬ (N ≤ j.val ∧ i.val < N) := by simp [hj]
    simp only [zeroBottomLeft_apply, ite_eq_right hk, ← Finset.sum_div]
    exact div_div_div_cancel_right₀ (hK i).ne' _ _
  · have hk : N ≤ j.val ∧ i.val < N := ⟨by omega, hi⟩
    rw [zeroBottomLeft_apply, ite_eq_left hk, norm_zero, zero_div]
  · have hk : ¬ (N ≤ j.val ∧ i.val < N) := fun h ↦ hi h.2
    rw [zeroBottomLeft_apply, ite_eq_right hk]

/-- The top-left `N × N` block of `zeroTopRightAndRenorm hN P` equals `rowNorm (topLeftBlock hN P)`
when `P` is entrywise nonnegative. -/
theorem topLeftBlock_zeroTopRightAndRenorm {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : ∀ i j, 0 ≤ P i j) :
    topLeftBlock hN (zeroTopRightAndRenorm hN P) = rowNorm (topLeftBlock hN P) := by
  ext i j
  simp [topLeftBlock_apply, zeroTopRightAndRenorm_apply, rowNorm_apply, rowSumAbs_def,
    Real.norm_of_nonneg (hP _ _)]

/-- Under positive top-block row sums, `topLeftBlock hN (zeroTopRightAndRenorm hN P)` is
row-stochastic. -/
theorem topLeftBlock_zeroTopRightAndRenorm_mem_rowStochastic {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    (hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, P (i.castLE hN) (j.castLE hN)) :
    topLeftBlock hN (zeroTopRightAndRenorm hN P) ∈ Matrix.rowStochastic ℝ (Fin N) := by
  have hnn : ∀ a b, 0 ≤ P a b := fun a b ↦ Matrix.nonneg_of_mem_rowStochastic hP
  rw [topLeftBlock_zeroTopRightAndRenorm hN hnn]
  refine rowNorm_mem_rowStochastic _ fun i ↦ ?_
  simpa [rowSumAbs_def, topLeftBlock_apply, Real.norm_of_nonneg (hnn _ _)] using hpos i

/-- The top-right `N × (Ntilde - N)` block of `zeroTopRightAndRenorm hN P` is zero. -/
@[simp]
theorem topRightBlock_zeroTopRightAndRenorm {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ) :
    topRightBlock hN (zeroTopRightAndRenorm hN P) = 0 := by
  ext i j; simp [topRightBlock_apply, zeroTopRightAndRenorm_apply]

/-- The bottom-left `(Ntilde - N) × N` block of `zeroTopRightAndRenorm hN P` equals
`bottomLeftBlock hN P`. -/
@[simp]
theorem bottomLeftBlock_zeroTopRightAndRenorm {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ) :
    bottomLeftBlock hN (zeroTopRightAndRenorm hN P) = bottomLeftBlock hN P := by
  ext i j; simp [bottomLeftBlock_apply, zeroTopRightAndRenorm_apply]

/-- The bottom-right `(Ntilde - N) × (Ntilde - N)` block of `zeroTopRightAndRenorm hN P` equals
`bottomRightBlock hN P`. -/
@[simp]
theorem bottomRightBlock_zeroTopRightAndRenorm {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ) :
    bottomRightBlock hN (zeroTopRightAndRenorm hN P) = bottomRightBlock hN P := by
  ext i j; simp [bottomRightBlock_apply, zeroTopRightAndRenorm_apply]

/-- If `P` is row-stochastic and every row `i < N` has positive top-left block row sum, then
`zeroTopRightAndRenorm hN P` is row-stochastic on `Fin Ntilde`. -/
theorem zeroTopRightAndRenorm_mem_rowStochastic {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    (hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, P (i.castLE hN) (j.castLE hN)) :
    zeroTopRightAndRenorm hN P ∈ Matrix.rowStochastic ℝ (Fin Ntilde) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [zeroTopRightAndRenorm_apply]
    split_ifs
    · exact div_nonneg (Matrix.nonneg_of_mem_rowStochastic hP)
        (Finset.sum_nonneg fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP)
    · exact le_rfl
    · exact Matrix.nonneg_of_mem_rowStochastic hP
  · by_cases hi : i.val < N
    · rw [sum_fin_split hN]
      have htop : ∑ j : Fin N, zeroTopRightAndRenorm hN P i (j.castLE hN) = 1 := by
        have hsum_pos : 0 < ∑ k : Fin N, P i (k.castLE hN) := by
          simpa using hpos ⟨i.val, hi⟩
        simp only [zeroTopRightAndRenorm_apply, hi, ↓reduceIte, Fin.val_castLE, Fin.is_lt,
          ← Finset.sum_div]
        exact div_self hsum_pos.ne'
      have hbot : ∑ j : Fin (Ntilde - N),
          zeroTopRightAndRenorm hN P i ⟨N + j.val, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hj : ¬ ((⟨N + j.val, by omega⟩ : Fin Ntilde).val < N) := by simp
          simp [zeroTopRightAndRenorm_apply, hi, hj]
      rw [htop, hbot, add_zero]
    · have hrow : ∑ j : Fin Ntilde, zeroTopRightAndRenorm hN P i j = ∑ j : Fin Ntilde, P i j :=
        Finset.sum_congr rfl fun j _ ↦ by simp [zeroTopRightAndRenorm_apply, hi]
      rw [hrow, Matrix.sum_row_of_mem_rowStochastic hP i]

end BlockPartitions

/-! ### 5. Damped resolvent, PR/PPR vectors, and ranking gaps -/

section DampedResolventAndPPR

/-- Damped resolvent `(I - α Q)⁻¹` of `Q : Matrix (Fin n) (Fin n) ℝ` at damping `α : ℝ`. -/
noncomputable def dampedResolvent {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 - α • Q)⁻¹

/-- Definitional unfolding of `dampedResolvent`. -/
lemma dampedResolvent_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    dampedResolvent Q α = (1 - α • Q)⁻¹ := rfl

open scoped Matrix.Norms.Operator in
/-- If `‖Q‖ ≤ r` in the `L^∞` operator norm and `0 ≤ α` with `α * r < 1`, then `1 - α • Q` is a
unit in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isUnit_one_sub_smul_of_linfty_opNorm_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {r α : ℝ} (hQ : ‖Q‖ ≤ r) (hα0 : 0 ≤ α) (hαr : α * r < 1) :
    IsUnit (1 - α • Q) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp ?_
  intro x y hxy
  have hker : (1 - α • Q) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hfix : x - y = α • (Q *ᵥ (x - y)) :=
    sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] using hker)
  have hle : ‖x - y‖ ≤ (α * r) * ‖x - y‖ := by
    calc
      ‖x - y‖ = ‖α • (Q *ᵥ (x - y))‖ := by rw [← hfix]
      _ = α * ‖Q *ᵥ (x - y)‖ := by rw [norm_smul, Real.norm_of_nonneg hα0]
      _ ≤ α * (‖Q‖ * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec Q _) hα0
      _ ≤ α * (r * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ (norm_nonneg _)) hα0
      _ = (α * r) * ‖x - y‖ := by ring
  have hzero : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

open scoped Matrix.Norms.Operator in
/-- Entrywise summability of `k ↦ α ^ k * (Q ^ k) i j` when `‖Q‖ ≤ r`, `0 ≤ α`, `α * r < 1`. -/
theorem summable_pow_mul_damped {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {r α : ℝ}
    (hQ : ‖Q‖ ≤ r) (hα0 : 0 ≤ α) (hαr : α * r < 1) (i j : Fin n) :
    Summable (fun k : ℕ ↦ α ^ k * (Q ^ k) i j) := by
  have hr0 : 0 ≤ r := (norm_nonneg Q).trans hQ
  have hgeom : Summable (fun k : ℕ ↦ (α * r) ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (mul_nonneg hα0 hr0) hαr)
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hα0 _), mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hα0 _)
  calc
    |(Q ^ (k + 1)) i j| = ‖(Q ^ (k + 1)) i j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖Q ^ (k + 1)‖ := Matrix.norm_apply_le_linfty_opNorm _ i j
    _ ≤ ‖Q‖ ^ (k + 1) := norm_pow_le' Q (Nat.succ_pos k)
    _ ≤ r ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg Q) hQ (k + 1)

open scoped Matrix.Norms.Operator in
/-- Entrywise Neumann series `dampedResolvent Q α i j = ∑' k, α ^ k * (Q ^ k) i j`. -/
theorem dampedResolvent_eq_tsum {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {r α : ℝ}
    (hQ : ‖Q‖ ≤ r) (hα0 : 0 ≤ α) (hαr : α * r < 1) (i j : Fin n) :
    dampedResolvent Q α i j = ∑' k : ℕ, α ^ k * (Q ^ k) i j := by
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦ ∑' k : ℕ, α ^ k * (Q ^ k) a b
  have hsum : ∀ a b : Fin n, Summable (fun k : ℕ ↦ α ^ k * (Q ^ k) a b) :=
    summable_pow_mul_damped hQ hα0 hαr
  have hmul : (1 - α • Q) * S = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, sub_mul, Finset.sum_sub_distrib, S, Matrix.of_apply]
    have h1 : (∑ x : Fin n, (if a = x then (1 : ℝ) else 0) * ∑' k : ℕ, α ^ k * (Q ^ k) x b) =
        ∑' k : ℕ, α ^ k * (Q ^ k) a b := by simp
    have h2 : (∑ x : Fin n, α * Q a x * ∑' k : ℕ, α ^ k * (Q ^ k) x b) =
        ∑' k : ℕ, α ^ (k + 1) * (Q ^ (k + 1)) a b := by
      have hterm : ∀ x : Fin n,
          (α * Q a x * ∑' k : ℕ, α ^ k * (Q ^ k) x b) =
            ∑' k : ℕ, α ^ (k + 1) * (Q a x * (Q ^ k) x b) := fun x ↦ by
        rw [← (hsum x b).tsum_mul_left]
        exact tsum_congr fun k ↦ by ring
      simp_rw [hterm]
      rw [← Summable.tsum_finsetSum (fun x _ ↦ (hsum x b).mul_left (α * Q a x) |>.congr
        fun k ↦ by ring)]
      refine tsum_congr fun k ↦ ?_
      rw [← Finset.mul_sum, ← Matrix.mul_apply, ← pow_succ']
    rw [h1, h2, (hsum a b).tsum_eq_zero_add]
    simp [Matrix.one_apply]
  have hdet : IsUnit (1 - α • Q).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_linfty_opNorm_le hQ hα0 hαr)
  have hS : S = dampedResolvent Q α := by
    calc
      S = 1 * S := (Matrix.one_mul S).symm
      _ = ((1 - α • Q)⁻¹ * (1 - α • Q)) * S := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (1 - α • Q)⁻¹ * ((1 - α • Q) * S) := Matrix.mul_assoc _ _ _
      _ = dampedResolvent Q α := by rw [hmul, Matrix.mul_one, dampedResolvent_def]
  exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hS.symm

open scoped Matrix.Norms.Operator in
/-- Entrywise nonnegativity of `dampedResolvent Q α` for entrywise nonnegative `Q`. -/
theorem dampedResolvent_nonneg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {r α : ℝ}
    (hQnn : ∀ a b, 0 ≤ Q a b) (hQ : ‖Q‖ ≤ r) (hα0 : 0 ≤ α) (hαr : α * r < 1)
    (i j : Fin n) : 0 ≤ dampedResolvent Q α i j := by
  rw [dampedResolvent_eq_tsum hQ hα0 hαr i j]
  have hpow : ∀ k : ℕ, ∀ a b : Fin n, 0 ≤ (Q ^ k) a b := by
    intro k
    induction k with
    | zero => intro a b; by_cases hab : a = b <;> simp [hab]
    | succ k ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih a l) (hQnn l b)
  exact tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hα0 k) (hpow k i j)

open scoped Matrix.Norms.Operator in
private lemma linfty_opNorm_le_of_rowSumAbs_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hrow : ∀ i : Fin n, rowSumAbs Q i ≤ r) : ‖Q‖ ≤ r := by
  calc
    ‖Q‖ = ((Finset.univ.sup fun a : Fin n ↦ ∑ b : Fin n, ‖Q a b‖₊ : ℝ≥0) : ℝ) :=
      Matrix.linfty_opNorm_def Q
    _ ≤ ((⟨r, hr⟩ : ℝ≥0) : ℝ) := by
      refine NNReal.coe_le_coe.mpr (Finset.sup_le fun a _ ↦ ?_)
      have ha : ((∑ b : Fin n, ‖Q a b‖₊ : ℝ≥0) : ℝ) ≤ ((⟨r, hr⟩ : ℝ≥0) : ℝ) := by
        simpa [coe_nnNorm, rowSumAbs_def] using hrow a
      exact NNReal.coe_le_coe.mp ha
    _ = r := rfl

open scoped Matrix.Norms.Operator in
/-- If every row `i` of `Q` has `rowSumAbs Q i ≤ r` with `0 ≤ r`, `0 ≤ α`, and `α * r < 1`, then
`rowSumAbs (dampedResolvent Q α) i ≤ (1 - α * r)⁻¹`. -/
theorem rowSumAbs_dampedResolvent_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {r α : ℝ}
    (hr : 0 ≤ r) (hrow : ∀ i : Fin n, rowSumAbs Q i ≤ r) (hα0 : 0 ≤ α) (hαr : α * r < 1)
    (i : Fin n) : rowSumAbs (dampedResolvent Q α) i ≤ (1 - α * r)⁻¹ := by
  have hQ : ‖Q‖ ≤ r := linfty_opNorm_le_of_rowSumAbs_le hr hrow
  have hpow_row : ∀ k : ℕ, ∀ a : Fin n, rowSumAbs (Q ^ k) a ≤ r ^ k := by
    intro k
    induction k with
    | zero => intro a; simp [rowSumAbs_def, Matrix.one_apply, apply_ite]
    | succ k ih =>
      intro a
      rw [pow_succ', rowSumAbs_def]
      simp_rw [Matrix.mul_apply]
      calc
        ∑ b : Fin n, ‖∑ l : Fin n, Q a l * (Q ^ k) l b‖
            ≤ ∑ b : Fin n, ∑ l : Fin n, ‖Q a l‖ * ‖(Q ^ k) l b‖ :=
          Finset.sum_le_sum fun b _ ↦ (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun l _ ↦ norm_mul_le _ _)
        _ = ∑ l : Fin n, ‖Q a l‖ * rowSumAbs (Q ^ k) l := by
          rw [Finset.sum_comm]; simp_rw [rowSumAbs_def, Finset.mul_sum]
        _ ≤ ∑ l : Fin n, ‖Q a l‖ * r ^ k :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (ih l) (norm_nonneg _)
        _ = rowSumAbs Q a * r ^ k := by rw [← Finset.sum_mul, rowSumAbs_def]
        _ ≤ r * r ^ k := mul_le_mul_of_nonneg_right (hrow a) (pow_nonneg hr k)
        _ = r ^ (k + 1) := (pow_succ' r k).symm
  have hsum : ∀ j : Fin n, Summable (fun k : ℕ ↦ α ^ k * (Q ^ k) i j) :=
    summable_pow_mul_damped hQ hα0 hαr i
  have hnorm_sum : ∀ j : Fin n, Summable (fun k : ℕ ↦ ‖α ^ k * (Q ^ k) i j‖) :=
    fun j ↦ (hsum j).norm
  have hswap_sum : Summable (fun k : ℕ ↦ α ^ k * rowSumAbs (Q ^ k) i) :=
    (summable_sum fun j (_ : j ∈ Finset.univ) ↦ hnorm_sum j).congr fun k ↦ by
      simp_rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hα0 k), ← Finset.mul_sum, rowSumAbs_def]
  rw [rowSumAbs_def]
  calc
    ∑ j : Fin n, ‖dampedResolvent Q α i j‖
        = ∑ j : Fin n, ‖∑' k : ℕ, α ^ k * (Q ^ k) i j‖ :=
          Finset.sum_congr rfl fun j _ ↦ by rw [dampedResolvent_eq_tsum hQ hα0 hαr i j]
    _ ≤ ∑ j : Fin n, ∑' k : ℕ, ‖α ^ k * (Q ^ k) i j‖ :=
      Finset.sum_le_sum fun j _ ↦ norm_tsum_le_tsum_norm (hnorm_sum j)
    _ = ∑' k : ℕ, α ^ k * rowSumAbs (Q ^ k) i := by
      rw [← Summable.tsum_finsetSum fun j _ ↦ hnorm_sum j]
      exact tsum_congr fun k ↦ by
        simp_rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hα0 k), ← Finset.mul_sum, rowSumAbs_def]
    _ ≤ ∑' k : ℕ, (α * r) ^ k :=
      Summable.tsum_le_tsum (fun k ↦ by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hpow_row k i) (pow_nonneg hα0 k))
        hswap_sum (summable_geometric_of_lt_one (mul_nonneg hα0 hr) hαr)
    _ = (1 - α * r)⁻¹ := tsum_geometric_of_lt_one (mul_nonneg hα0 hr) hαr

open scoped Matrix.Norms.Operator in
/-- If every row `i` of `Q` has `rowSumAbs Q i ≤ r` with `0 ≤ r`, `0 ≤ α`, and `α * r < 1`, then
`‖dampedResolvent Q α‖ ≤ (1 - α * r)⁻¹`. -/
theorem linfty_opNorm_dampedResolvent_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {r α : ℝ}
    (hr : 0 ≤ r) (hrow : ∀ i : Fin n, rowSumAbs Q i ≤ r) (hα0 : 0 ≤ α) (hαr : α * r < 1) :
    ‖dampedResolvent Q α‖ ≤ (1 - α * r)⁻¹ :=
  linfty_opNorm_le_of_rowSumAbs_le (inv_nonneg.mpr (by linarith))
    (rowSumAbs_dampedResolvent_le hr hrow hα0 hαr)

/-- Personalized PageRank (PPR) vector `π_s = (1 - α) • (s ᵥ* (I - α Q)⁻¹)`. -/
noncomputable def pprVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) (α : ℝ) :
    Fin n → ℝ := (1 - α) • (s ᵥ* dampedResolvent Q α)

/-- Definitional unfolding of `pprVec`. -/
lemma pprVec_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) (α : ℝ) :
    pprVec Q s α = (1 - α) • (s ᵥ* dampedResolvent Q α) := rfl

/-- Coordinate evaluation of `pprVec`. -/
@[simp, grind =]
lemma pprVec_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) (α : ℝ)
    (j : Fin n) : pprVec Q s α j = (1 - α) * ∑ i : Fin n, s i * dampedResolvent Q α i j := rfl

/-- Uniform preference vector `(1/n, ..., 1/n)` on `Fin n`. -/
noncomputable def prPrefVec (n : ℕ) : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹

/-- Coordinate evaluation of `prPrefVec`. -/
@[simp, grind =]
lemma prPrefVec_apply (n : ℕ) (i : Fin n) : prPrefVec n i = (n : ℝ)⁻¹ := rfl

/-- Seed preference vector supported uniformly on `S : Finset (Fin n)`. -/
noncomputable def seedPrefVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ S then (S.card : ℝ)⁻¹ else 0

/-- Coordinate evaluation of `seedPrefVec`. -/
@[simp, grind =]
lemma seedPrefVec_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    seedPrefVec S i = if i ∈ S then (S.card : ℝ)⁻¹ else 0 := rfl

/-- Lifting a seed set `S : Finset (Fin N)` into `Finset (Fin Ntilde)` via `Fin.castLE hN`. -/
def liftSeed {N Ntilde : ℕ} (hN : N ≤ Ntilde) (S : Finset (Fin N)) : Finset (Fin Ntilde) :=
  S.map ⟨Fin.castLE hN, Fin.castLE_injective hN⟩

/-- Membership characterization for `liftSeed`. -/
@[simp, grind =]
lemma mem_liftSeed {N Ntilde : ℕ} (hN : N ≤ Ntilde) (S : Finset (Fin N)) (x : Fin Ntilde) :
    x ∈ liftSeed hN S ↔ ∃ i ∈ S, i.castLE hN = x := Finset.mem_map

/-- Standard PageRank (PR) vector `pprVec Q (prPrefVec n) α`. -/
noncomputable def prVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) : Fin n → ℝ :=
  pprVec Q (prPrefVec n) α

/-- Definitional unfolding of `prVec`. -/
lemma prVec_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    prVec Q α = pprVec Q (prPrefVec n) α := rfl

/-- Multi-seed Personalized PageRank vector `pprVec Q (seedPrefVec S) α`. -/
noncomputable def multiSeedPprVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (α : ℝ) : Fin n → ℝ := pprVec Q (seedPrefVec S) α

/-- Definitional unfolding of `multiSeedPprVec`. -/
lemma multiSeedPprVec_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (α : ℝ) : multiSeedPprVec Q S α = pprVec Q (seedPrefVec S) α := rfl

/-- Additivity of `pprVec` in the preference vector. -/
theorem pprVec_add {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (s₁ s₂ : Fin n → ℝ) (α : ℝ) :
    pprVec Q (s₁ + s₂) α = pprVec Q s₁ α + pprVec Q s₂ α := by
  rw [pprVec_def, pprVec_def, pprVec_def, Matrix.add_vecMul, smul_add]

/-- Homogeneity of `pprVec` in the preference vector. -/
theorem pprVec_smul {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (s : Fin n → ℝ) (α : ℝ) :
    pprVec Q (c • s) α = c • pprVec Q s α := by
  rw [pprVec_def, pprVec_def, Matrix.smul_vecMul, smul_comm]

private lemma pprVec_sum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (f : Fin n → Fin n → ℝ) (α : ℝ) :
    pprVec Q (∑ v ∈ S, f v) α = ∑ v ∈ S, pprVec Q (f v) α := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, pprVec_def, Matrix.zero_vecMul, smul_zero]
  | insert v S hv ih => rw [Finset.sum_insert hv, Finset.sum_insert hv, pprVec_add, ih]

/-- Multi-seed PPR is the uniform average over `v ∈ S` of single-seed PPR vectors. -/
theorem multiSeedPprVec_eq_avg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (α : ℝ) : multiSeedPprVec Q S α = (S.card : ℝ)⁻¹ • ∑ v ∈ S, pprVec Q (Pi.single v 1) α := by
  have hseed : seedPrefVec S = (S.card : ℝ)⁻¹ • ∑ v ∈ S, (Pi.single v (1 : ℝ) : Fin n → ℝ) := by
    ext i
    simp only [seedPrefVec_apply, Pi.smul_apply, Finset.sum_apply, Pi.single_apply, smul_eq_mul,
      Finset.sum_ite_eq]
    split_ifs <;> simp
  rw [multiSeedPprVec_def, hseed, pprVec_smul, pprVec_sum]

/-- Standard PR is the uniform average over `v : Fin n` of single-seed PPR vectors. -/
theorem prVec_eq_avg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    prVec Q α = (n : ℝ)⁻¹ • ∑ v : Fin n, pprVec Q (Pi.single v 1) α := by
  have hpref : prPrefVec n = (n : ℝ)⁻¹ • ∑ v : Fin n, (Pi.single v (1 : ℝ) : Fin n → ℝ) := by
    ext i
    simp only [prPrefVec_apply, Pi.smul_apply, Finset.sum_apply, Pi.single_apply, smul_eq_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]
  rw [prVec_def, hpref, pprVec_smul, pprVec_sum]

open scoped Matrix.Norms.Operator in
/-- Entrywise nonnegativity of `pprVec Q s α` for entrywise nonnegative `Q` (`‖Q‖ ≤ 1`),
nonnegative `s`, and `0 ≤ α < 1`. -/
theorem pprVec_nonneg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQnn : ∀ i j, 0 ≤ Q i j)
    (hQ : ‖Q‖ ≤ 1) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (j : Fin n) : 0 ≤ pprVec Q s α j := by
  rw [pprVec_apply]
  refine mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact mul_nonneg (hs i) (dampedResolvent_nonneg hQnn hQ hα0 (by linarith) i j)

open scoped Matrix.Norms.Operator in
private lemma linfty_opNorm_le_one_of_mem_rowStochastic {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ (Fin n)) : ‖Q‖ ≤ 1 :=
  linfty_opNorm_le_of_rowSumAbs_le zero_le_one fun i ↦ by
    have hnn : ∀ a b, 0 ≤ Q a b := fun a b ↦ Matrix.nonneg_of_mem_rowStochastic hQ
    simpa [rowSumAbs_def, Real.norm_of_nonneg (hnn _ _)] using
      (Matrix.sum_row_of_mem_rowStochastic hQ i).le

/-- Fixed-point equation `pprVec Q s α = α • (pprVec Q s α ᵥ* Q) + (1 - α) • s`. -/
theorem pprVec_fixedPoint {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (s : Fin n → ℝ) (α : ℝ)
    (hu : IsUnit (1 - α • Q)) : pprVec Q s α = α • (pprVec Q s α ᵥ* Q) + (1 - α) • s := by
  have hdet : IsUnit (1 - α • Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hmul : pprVec Q s α ᵥ* (1 - α • Q) = (1 - α) • s := by
    rw [pprVec_def, dampedResolvent_def, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]
  rw [Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul] at hmul
  rw [add_comm]
  exact eq_add_of_sub_eq hmul

open scoped Matrix.Norms.Operator in
/-- Total mass `∑ j, pprVec Q s α j = 1` for row-stochastic `Q`, probability vector `s`, and
`0 ≤ α < 1`. -/
theorem sum_pprVec_eq_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ (Fin n)) {s : Fin n → ℝ} (hs : Matrix.IsProbVec s)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) : ∑ j : Fin n, pprVec Q s α j = 1 := by
  have hu : IsUnit (1 - α • Q) := isUnit_one_sub_smul_of_linfty_opNorm_le
    (linfty_opNorm_le_one_of_mem_rowStochastic hQ) hα0 (by linarith)
  have hfp := pprVec_fixedPoint s α hu
  have hsum_vecMul : ∑ j : Fin n, (pprVec Q s α ᵥ* Q) j = ∑ i : Fin n, pprVec Q s α i := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hQ i, mul_one]
  have hsum : ∑ j : Fin n, pprVec Q s α j =
      α * (∑ j : Fin n, pprVec Q s α j) + (1 - α) * 1 := by
    conv_lhs => rw [hfp]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum_vecMul, hs.sum_eq_one]
  exact mul_left_cancel₀ (sub_ne_zero.mpr hα1.ne') (by linarith)

/-- Separation gap `min_{i < N} π(i) - max_{j ≥ N} π(j)` for `0 < N < Ntilde`. -/
def vecGap {N Ntilde : ℕ} (hN_pos : 0 < N) (hN_lt : N < Ntilde) (π : Fin Ntilde → ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin N)).inf' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
      fun i : Fin N ↦ π (i.castLE hN_lt.le)) -
    ((Finset.univ : Finset (Fin (Ntilde - N))).sup'
      ⟨⟨0, Nat.sub_pos_of_lt hN_lt⟩, Finset.mem_univ _⟩
      fun j : Fin (Ntilde - N) ↦ π ⟨N + j.val, by omega⟩)

/-- Lower-bound characterization `c ≤ vecGap hN_pos hN_lt π`. -/
theorem le_vecGap_iff {N Ntilde : ℕ} (hN_pos : 0 < N) (hN_lt : N < Ntilde)
    (π : Fin Ntilde → ℝ) (c : ℝ) :
    c ≤ vecGap hN_pos hN_lt π ↔
      ∀ (i : Fin N) (j : Fin (Ntilde - N)),
        c ≤ π (i.castLE hN_lt.le) - π ⟨N + j.val, by omega⟩ := by
  let top : Fin N → ℝ := fun i ↦ π (i.castLE hN_lt.le)
  let bot : Fin (Ntilde - N) → ℝ := fun j ↦ π ⟨N + j.val, by omega⟩
  change c ≤ Finset.univ.inf' _ top - Finset.univ.sup' _ bot ↔ ∀ i j, c ≤ top i - bot j
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · have hi := Finset.inf'_le top (Finset.mem_univ i)
    have hj := Finset.le_sup' bot (Finset.mem_univ j)
    linarith
  · rw [le_sub_iff_add_le]
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    rw [add_comm, ← le_sub_iff_add_le]
    exact Finset.sup'_le _ _ fun j _ ↦ by linarith [h i j]

/-- Positivity characterization `0 < vecGap hN_pos hN_lt π`. -/
theorem vecGap_pos_iff {N Ntilde : ℕ} (hN_pos : 0 < N) (hN_lt : N < Ntilde)
    (π : Fin Ntilde → ℝ) :
    0 < vecGap hN_pos hN_lt π ↔
      ∀ (i : Fin N) (j : Fin (Ntilde - N)),
        π ⟨N + j.val, by omega⟩ < π (i.castLE hN_lt.le) := by
  let top : Fin N → ℝ := fun i ↦ π (i.castLE hN_lt.le)
  let bot : Fin (Ntilde - N) → ℝ := fun j ↦ π ⟨N + j.val, by omega⟩
  change 0 < Finset.univ.inf' _ top - Finset.univ.sup' _ bot ↔ ∀ i j, bot j < top i
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · have hi := Finset.inf'_le top (Finset.mem_univ i)
    have hj := Finset.le_sup' bot (Finset.mem_univ j)
    linarith
  · rw [sub_pos]
    exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ (Finset.sup'_lt_iff _).mpr fun j _ ↦ h i j

/-- Standard PageRank gap `Δ_{PR}` between the top `N` and bottom `Ntilde - N` observables. -/
noncomputable def prGap (N Ntilde : ℕ) (hN_pos : 0 < N) (hN_lt : N < Ntilde)
    (P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ) (α : ℝ) : ℝ := vecGap hN_pos hN_lt (prVec P α)

/-- Definitional unfolding of `prGap`. -/
lemma prGap_def (N Ntilde : ℕ) (hN_pos : 0 < N) (hN_lt : N < Ntilde)
    (P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ) (α : ℝ) :
    prGap N Ntilde hN_pos hN_lt P α = vecGap hN_pos hN_lt (prVec P α) := rfl

/-- Multi-seed Personalized PageRank gap `Δ_{PPR}` between the top `N` and bottom `Ntilde - N`
observables. -/
noncomputable def pprGap (N Ntilde : ℕ) (hN_pos : 0 < N) (hN_lt : N < Ntilde)
    (P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ) (S : Finset (Fin Ntilde)) (α : ℝ) : ℝ :=
  vecGap hN_pos hN_lt (multiSeedPprVec P S α)

/-- Definitional unfolding of `pprGap`. -/
lemma pprGap_def (N Ntilde : ℕ) (hN_pos : 0 < N) (hN_lt : N < Ntilde)
    (P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ) (S : Finset (Fin Ntilde)) (α : ℝ) :
    pprGap N Ntilde hN_pos hN_lt P S α = vecGap hN_pos hN_lt (multiSeedPprVec P S α) := rfl

end DampedResolventAndPPR

end Papers.arxiv_2605_24666
