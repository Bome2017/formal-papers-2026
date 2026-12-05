module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Linghu, Yangshuai Wang,
   "Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
   arXiv:2607.13382, https://arxiv.org/abs/2607.13382. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_13382/README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2607_13382.Formulation

import PaperLib.Analysis.Matrix.EffectiveRank
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# System Residual Grams, Empirical Least Squares, and Boundary-Aware Grams

Formalizes the second half of Section 2 of Linghu and Wang (2026) under
standard Lean axioms: multi-equation system residual Gram and Christoffel functions, empirical
whitened Grams and normalized weights, boundary-augmented collocation least-squares systems, and
boundary-aware augmented/mixture Grams.

## Main declarations

- System extension: `systemGram`, `integrable_transpose_mul_system`, `isSymm_systemGram`,
  `posSemidef_systemGram`, `systemChristoffel`, `systemChristoffel_eq_sum_residualChristoffel`,
  `systemChristoffel_eq_frobenius_sq`, `integral_systemChristoffel`,
  `posSemidef_systemGramContribution`, `trace_systemGramContribution`,
  `l2_opNorm_systemGramContribution_le`.
- Empirical Grams & least squares: `empiricalWhitenedGram`, `systemEmpiricalWhitenedGram`,
  `normalizedWeights`, `sum_normalizedWeights`, `l2_opNorm_mul_l2_opNorm_pinv_smul`,
  `l2CondNumber_smul_pos`, `interiorBlock`, `boundaryBlock`, `assembledMatrix`, `assembledRHS`,
  `weightedLSObjective`, `norm_sq_assembledMatrix_sub_assembledRHS_eq`, `transformedMatrix`,
  `isLeastSquaresSol_transformedMatrix_iff_weightedLSObjective`,
  `isLeastSquaresSol_transformedMatrix_pinv`.
- Boundary-aware Grams: `boundaryGram`, `augmentedGram`,
  `mixtureGram`, `mixtureGram_eq_smul_augmentedGram`, `posSemidef_augmentedGram`,
  `posSemidef_mixtureGram`, `posDef_smul_l2_opNorm_mul_l2_opNorm_inv`,
  `mixtureGram_l2_opNorm_mul_l2_opNorm_inv_eq`.

## Source correspondence

Section 2 (`\label{sec:form}`, lines 197–334) of Jiale Linghu and Yangshuai Wang,
"Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
arXiv:2607.13382 (2026-07-15, CC0 1.0), `body.tex`:
`\eqref{eq:empirical-whitened-gram}`–`\eqref{eq:transformed-ls-system}`,
`\eqref{eq:boundary-aware-gram}`, `\label{rem:interior-full}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13382

open MeasureTheory
open scoped InnerProductSpace Matrix MatrixOrder

section MatrixIntegralHelpers

open scoped Matrix.Norms.L2Operator

private lemma integrable_mul_of_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ f x * g x) μ := by change Integrable (f * g) μ; exact hf.integrable_mul hg

private lemma isHermitian_of_isSymm {n : Type*} {A : Matrix n n ℝ} (h : A.IsSymm) :
    A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact h

private noncomputable def matrixEvalCLM {m n : ℕ} (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by change ‖A i j‖ ≤ 1 * ‖A‖; rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm A i j

private noncomputable def matrixMulBothCLM {k m n l : ℕ} (L : Matrix (Fin k) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin l) ℝ) : Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin k) (Fin l) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ L * A * R
      map_add' := fun _ _ ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    (‖L‖ * ‖R‖) fun A ↦ by
      change ‖L * A * R‖ ≤ ‖L‖ * ‖R‖ * ‖A‖
      calc ‖L * A * R‖ ≤ ‖L * A‖ * ‖R‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖L‖ * ‖A‖) * ‖R‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = ‖L‖ * ‖R‖ * ‖A‖ := by ring

private noncomputable def matrixTraceCLM (r : ℕ) : Matrix (Fin r) (Fin r) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A.trace, map_add' := fun A B ↦ Matrix.trace_add A B
      map_smul' := fun _ _ ↦ by simp only [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply] }
    (Fintype.card (Fin r) : ℝ) fun A ↦ Matrix.norm_trace_le_card_mul_l2_opNorm A

private lemma integrable_matrix_of_entries {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m n : ℕ} {F : X → Matrix (Fin m) (Fin n) ℝ}
    (hF : ∀ i j, Integrable (fun x ↦ F x i j) μ) : Integrable F μ := by
  have hsum : (fun x ↦ ∑ i : Fin m, ∑ j : Fin n, F x i j • Matrix.single i j (1 : ℝ)) = F := by
    ext x i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun _ _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
        (fun h ↦ False.elim (h (Finset.mem_univ _))),
      Finset.sum_eq_single j (fun _ _ hb ↦ by simp [hb])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp
  rw [← hsum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (hF i j).smul_const (Matrix.single i j (1 : ℝ))

private lemma integral_matrix_apply {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m n : ℕ} {F : X → Matrix (Fin m) (Fin n) ℝ} (hInt : Integrable F μ)
    (i : Fin m) (j : Fin n) : (∫ x, F x ∂μ) i j = ∫ x, F x i j ∂μ :=
  ((matrixEvalCLM i j).integral_comp_comm hInt).symm

end MatrixIntegralHelpers

/-! ### 5. System Extension for Multi-Equation Blocks -/

section SystemExtension

section SystemGramAndTrace

open scoped Matrix.Norms.L2Operator

variable {d s M : ℕ}

/-- System residual Gram matrix `G = ∫ x, Ψ(x)^⊤ Ψ(x) dμ`. -/
noncomputable def systemGram (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Matrix (Fin M) (Fin M) ℝ :=
  ∫ x, (Ψ x)ᵀ * Ψ x ∂μ

theorem systemGram_def (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    systemGram Ψ μ = ∫ x, (Ψ x)ᵀ * Ψ x ∂μ := by rfl

section SystemGramProps

variable {Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ}
  {μ : Measure (EuclideanSpace ℝ (Fin d))}

/-- If every entry `x ↦ Ψ x a m` belongs to `L²(μ)`, then `x ↦ (Ψ x)ᵀ * Ψ x` is `μ`-integrable. -/
theorem integrable_transpose_mul_system
    (hΨ : ∀ (a : Fin s) (m : Fin M), MemLp (fun x ↦ Ψ x a m) 2 μ) :
    Integrable (fun x ↦ (Ψ x)ᵀ * Ψ x) μ :=
  integrable_matrix_of_entries fun m₁ m₂ ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact integrable_finsetSum _ fun a _ ↦ integrable_mul_of_memLp (hΨ a m₁) (hΨ a m₂)

/-- Entrywise integral formula for `systemGram`. -/
theorem systemGram_apply (hΨ : ∀ (a : Fin s) (m : Fin M), MemLp (fun x ↦ Ψ x a m) 2 μ)
    (m₁ m₂ : Fin M) : systemGram Ψ μ m₁ m₂ = ∫ x, ∑ a : Fin s, Ψ x a m₁ * Ψ x a m₂ ∂μ := by
  rw [systemGram_def, integral_matrix_apply (integrable_transpose_mul_system hΨ) m₁ m₂]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Matrix.mul_apply, Matrix.transpose_apply]

/-- Under entrywise `L²(μ)` membership, `systemGram Ψ μ` is symmetric. -/
theorem isSymm_systemGram (hΨ : ∀ (a : Fin s) (m : Fin M), MemLp (fun x ↦ Ψ x a m) 2 μ) :
    (systemGram Ψ μ).IsSymm := by
  ext m₁ m₂; rw [Matrix.transpose_apply, systemGram_apply hΨ m₂ m₁, systemGram_apply hΨ m₁ m₂]
  exact integral_congr_ae (ae_of_all _ fun x ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Under entrywise `L²(μ)` membership, `systemGram Ψ μ` is positive semidefinite. -/
theorem posSemidef_systemGram (hΨ : ∀ (a : Fin s) (m : Fin M), MemLp (fun x ↦ Ψ x a m) 2 μ) :
    (systemGram Ψ μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_of_isSymm (isSymm_systemGram hΨ)) fun c ↦ ?_
  have hint (a : Fin s) (m₁ m₂ : Fin M) :
      Integrable (fun x ↦ c m₁ * (Ψ x a m₁ * Ψ x a m₂) * c m₂) μ :=
    ((integrable_mul_of_memLp (hΨ a m₁) (hΨ a m₂)).const_mul (c m₁)).mul_const (c m₂)
  have hquad : c ⬝ᵥ (systemGram Ψ μ) *ᵥ c = ∫ x, ∑ a : Fin s, (Ψ x a ⬝ᵥ c) ^ 2 ∂μ := by
    have hsplit : c ⬝ᵥ (systemGram Ψ μ) *ᵥ c =
        ∑ m₁ : Fin M, ∑ m₂ : Fin M, ∑ a : Fin s,
          ∫ x, c m₁ * (Ψ x a m₁ * Ψ x a m₂) * c m₂ ∂μ := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
      rw [systemGram_apply hΨ m₁ m₂, ← integral_mul_const, ← integral_const_mul,
        integral_congr_ae (ae_of_all _ fun x ↦
          show c m₁ * ((∑ a : Fin s, Ψ x a m₁ * Ψ x a m₂) * c m₂) =
              ∑ a : Fin s, c m₁ * (Ψ x a m₁ * Ψ x a m₂) * c m₂ by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc])]
      exact integral_finsetSum _ fun a _ ↦ hint a m₁ m₂
    rw [hsplit]
    have hinner (m₁ : Fin M) :
        (∑ m₂ : Fin M, ∑ a : Fin s, ∫ x, c m₁ * (Ψ x a m₁ * Ψ x a m₂) * c m₂ ∂μ) =
          ∫ x, ∑ m₂ : Fin M, ∑ a : Fin s, c m₁ * (Ψ x a m₁ * Ψ x a m₂) * c m₂ ∂μ := by
      simp_rw [← integral_finsetSum _ fun a _ ↦ hint a m₁ _]
      exact (integral_finsetSum _ fun m₂ _ ↦ integrable_finsetSum _ fun a _ ↦ hint a m₁ m₂).symm
    simp_rw [hinner]
    rw [← integral_finsetSum _ fun m₁ _ ↦
      integrable_finsetSum _ fun m₂ _ ↦ integrable_finsetSum _ fun a _ ↦ hint a m₁ m₂]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    calc ∑ m₁ : Fin M, ∑ m₂ : Fin M, ∑ a : Fin s, c m₁ * (Ψ x a m₁ * Ψ x a m₂) * c m₂
        = ∑ m₁ : Fin M, ∑ a : Fin s, ∑ m₂ : Fin M, c m₁ * (Ψ x a m₁ * Ψ x a m₂) * c m₂ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : Fin s, ∑ m₁ : Fin M, ∑ m₂ : Fin M, c m₁ * (Ψ x a m₁ * Ψ x a m₂) * c m₂ :=
          Finset.sum_comm
      _ = ∑ a : Fin s, (Ψ x a ⬝ᵥ c) ^ 2 := Finset.sum_congr rfl fun a _ ↦ by
          simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [star_trivial, hquad]
  exact integral_nonneg fun x ↦ Finset.sum_nonneg fun a _ ↦ sq_nonneg (Ψ x a ⬝ᵥ c)

end SystemGramProps

/-- System residual-Christoffel function `K_{M,sys}^L(x) = tr(Ψ(x) G_r^† Ψ(x)^⊤)`. -/
noncomputable def systemChristoffel (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := (Ψ x * truncatedPinv G r * (Ψ x)ᵀ).trace

theorem systemChristoffel_def (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    systemChristoffel G r Ψ x = (Ψ x * truncatedPinv G r * (Ψ x)ᵀ).trace := by rfl

/-- `systemChristoffel` equals the sum of the scalar residual-Christoffel functions over rows. -/
theorem systemChristoffel_eq_sum_residualChristoffel (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    systemChristoffel G r Ψ x = ∑ j : Fin s, residualChristoffel G r (fun y ↦ Ψ y j) x := by
  rw [systemChristoffel_def, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, residualChristoffel_def,
    dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Normalization identity `∫ x, K_{M,sys}^L(x) dμ = r`. -/
theorem integral_systemChristoffel {r : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hΨ : ∀ (a : Fin s) (m : Fin M), MemLp (fun x ↦ Ψ x a m) 2 μ)
    (hr1 : 1 ≤ r) (hrM : r ≤ M)
    (hpos : 0 < eigenval0 (posSemidef_systemGram hΨ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩) :
    ∫ x, systemChristoffel (systemGram Ψ μ) r Ψ x ∂μ = (r : ℝ) := by
  let T := whiteningMatrix (systemGram Ψ μ) r
  have htr (x : EuclideanSpace ℝ (Fin d)) : systemChristoffel (systemGram Ψ μ) r Ψ x =
      matrixTraceCLM r (matrixMulBothCLM Tᵀ T ((Ψ x)ᵀ * Ψ x)) := by
    rw [systemChristoffel_def, truncatedPinv_eq_whiteningMatrix_mul_transpose]
    change ((Ψ x * (T * Tᵀ)) * (Ψ x)ᵀ).trace = (Tᵀ * ((Ψ x)ᵀ * Ψ x) * T).trace
    have h1 : Ψ x * (T * Tᵀ) * (Ψ x)ᵀ = (Ψ x * T) * (Ψ x * T)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    have h2 : Tᵀ * ((Ψ x)ᵀ * Ψ x) * T = (Ψ x * T)ᵀ * (Ψ x * T) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, h2, Matrix.trace_mul_comm]
  simp_rw [htr]
  rw [(matrixTraceCLM r).integral_comp_comm
      ((matrixMulBothCLM Tᵀ T).integrable_comp (integrable_transpose_mul_system hΨ)),
    (matrixMulBothCLM Tᵀ T).integral_comp_comm (integrable_transpose_mul_system hΨ)]
  change (Tᵀ * systemGram Ψ μ * T).trace = (r : ℝ)
  rw [transpose_whiteningMatrix_mul_gram_mul (posSemidef_systemGram hΨ) hr1 hrM hpos,
    Matrix.trace_one, Fintype.card_fin]

/-- A weighted point-block contribution `ω • (T_r^⊤ Ψ(x)^⊤ Ψ(x) T_r)` is PSD for `0 ≤ ω`. -/
theorem posSemidef_systemGramContribution (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {ω : ℝ} (hω : 0 ≤ ω) :
    (ω • ((whiteningMatrix G r)ᵀ * (Ψ x)ᵀ * Ψ x * whiteningMatrix G r)).PosSemidef := by
  have hfac : (whiteningMatrix G r)ᵀ * (Ψ x)ᵀ * Ψ x * whiteningMatrix G r =
      (Ψ x * whiteningMatrix G r)ᴴ * (Ψ x * whiteningMatrix G r) := by
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hfac]; exact (Matrix.posSemidef_conjTranspose_mul_self _).smul hω

/-- Trace of `ω • (T_r^⊤ Ψ(x)^⊤ Ψ(x) T_r)` equals `ω * systemChristoffel G r Ψ x`. -/
theorem trace_systemGramContribution (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    (ω • ((whiteningMatrix G r)ᵀ * (Ψ x)ᵀ * Ψ x * whiteningMatrix G r)).trace =
      ω * systemChristoffel G r Ψ x := by
  rw [Matrix.trace_smul, smul_eq_mul, systemChristoffel_def,
    truncatedPinv_eq_whiteningMatrix_mul_transpose]
  congr 1
  have h1 : (whiteningMatrix G r)ᵀ * (Ψ x)ᵀ * Ψ x * whiteningMatrix G r =
      (Ψ x * whiteningMatrix G r)ᵀ * (Ψ x * whiteningMatrix G r) := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have h2 : Ψ x * (whiteningMatrix G r * (whiteningMatrix G r)ᵀ) * (Ψ x)ᵀ =
      (Ψ x * whiteningMatrix G r) * (Ψ x * whiteningMatrix G r)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h1, h2, Matrix.trace_mul_comm]

/-- Spectral operator-norm bound `‖ω • (T_r^⊤ Ψ(x)^⊤ Ψ(x) T_r)‖ ≤ ω * K_{M,sys}^L(x)`
for `0 ≤ ω`. -/
theorem l2_opNorm_systemGramContribution_le (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {ω : ℝ} (hω : 0 ≤ ω) :
    ‖ω • ((whiteningMatrix G r)ᵀ * (Ψ x)ᵀ * Ψ x * whiteningMatrix G r)‖ ≤
      ω * systemChristoffel G r Ψ x :=
  (posSemidef_systemGramContribution G r Ψ x hω).l2_opNorm_le_trace.trans_eq
    (trace_systemGramContribution G r Ψ x ω)

end SystemGramAndTrace

section FrobeniusBridge

open scoped Matrix.Norms.Frobenius

/-- In the Frobenius norm, `K_{M,sys}^L(x) = ‖Ψ(x) T_r‖_F^2`, agreeing with the sum of row
residual-Christoffel functions. -/
theorem systemChristoffel_eq_frobenius_sq {d s M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    systemChristoffel G r Ψ x = ∑ j : Fin s, residualChristoffel G r (fun y ↦ Ψ y j) x ∧
      systemChristoffel G r Ψ x = ‖Ψ x * whiteningMatrix G r‖ ^ 2 := by
  refine ⟨systemChristoffel_eq_sum_residualChristoffel G r Ψ x, ?_⟩
  let A := Ψ x * whiteningMatrix G r
  have hnorm : ‖A‖ ^ 2 = (A * Aᵀ).trace := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp [Matrix.trace, Matrix.mul_apply, sq]
  change systemChristoffel G r Ψ x = ‖A‖ ^ 2
  rw [hnorm, systemChristoffel_def, truncatedPinv_eq_whiteningMatrix_mul_transpose]
  simp only [A, Matrix.transpose_mul, Matrix.mul_assoc]

end FrobeniusBridge

end SystemExtension

/-! ### 6. Empirical Whitened Gram and Assembled Weighted Least-Squares System -/

section EmpiricalAndAssembledLS

open scoped Matrix.Norms.L2Operator

/-- Empirical whitened interior Gram `Ĝ^⊥ = ∑_{i=1}^{N_i} ω_i ψ^⊥(x_i) ψ^⊥(x_i)^⊤`. -/
noncomputable def empiricalWhitenedGram {d M N : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  ∑ i : Fin N, ω i •
    Matrix.vecMulVec (whitenedResidual G r ψ (pts i)) (whitenedResidual G r ψ (pts i))

theorem empiricalWhitenedGram_def {d M N : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ) :
    empiricalWhitenedGram G r ψ pts ω = ∑ i : Fin N, ω i •
      Matrix.vecMulVec (whitenedResidual G r ψ (pts i)) (whitenedResidual G r ψ (pts i)) := by rfl

@[simp, grind =]
theorem empiricalWhitenedGram_apply {d M N : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ) (j k : Fin r) :
    empiricalWhitenedGram G r ψ pts ω j k = ∑ i : Fin N,
      ω i * (whitenedResidual G r ψ (pts i) j * whitenedResidual G r ψ (pts i) k) := by
  simp [empiricalWhitenedGram_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- `empiricalWhitenedGram` is positive semidefinite for nonnegative weights `ω_i ≥ 0`. -/
theorem posSemidef_empiricalWhitenedGram {d M N : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) {ω : Fin N → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    (empiricalWhitenedGram G r ψ pts ω).PosSemidef := by
  rw [empiricalWhitenedGram_def]
  exact Matrix.posSemidef_sum _ fun i _ ↦
    (Matrix.posSemidef_vecMulVec_self_star (whitenedResidual G r ψ (pts i))).smul (hω i)

/-- System empirical whitened Gram `∑_{i=1}^{N_i} ω_i T_r^⊤ Ψ(x_i)^⊤ Ψ(x_i) T_r`. -/
noncomputable def systemEmpiricalWhitenedGram {d s M N : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  ∑ i : Fin N, ω i •
    ((whiteningMatrix G r)ᵀ * (Ψ (pts i))ᵀ * Ψ (pts i) * whiteningMatrix G r)

theorem systemEmpiricalWhitenedGram_def {d s M N : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ) :
    systemEmpiricalWhitenedGram G r Ψ pts ω = ∑ i : Fin N, ω i •
      ((whiteningMatrix G r)ᵀ * (Ψ (pts i))ᵀ * Ψ (pts i) * whiteningMatrix G r) := by rfl

/-- `systemEmpiricalWhitenedGram` is positive semidefinite for nonnegative weights `ω_i ≥ 0`. -/
theorem posSemidef_systemEmpiricalWhitenedGram {d s M N : ℕ} (G : Matrix (Fin M) (Fin M) ℝ)
    (r : ℕ) (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) {ω : Fin N → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    (systemEmpiricalWhitenedGram G r Ψ pts ω).PosSemidef := by
  rw [systemEmpiricalWhitenedGram_def]
  exact Matrix.posSemidef_sum _ fun i _ ↦ posSemidef_systemGramContribution G r Ψ (pts i) (hω i)

/-- Trace of `systemEmpiricalWhitenedGram` equals `∑ i, ω_i K_{M,sys}^L(x_i)`. -/
theorem trace_systemEmpiricalWhitenedGram {d s M N : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ) :
    (systemEmpiricalWhitenedGram G r Ψ pts ω).trace =
      ∑ i : Fin N, ω i * systemChristoffel G r Ψ (pts i) := by
  rw [systemEmpiricalWhitenedGram_def, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun i _ ↦ trace_systemGramContribution G r Ψ (pts i) (ω i)

/-- Probability-normalized interior weights `ω̄_i = ω_i / ∑_j ω_j`. -/
noncomputable def normalizedWeights {N : ℕ} (ω : Fin N → ℝ) (i : Fin N) : ℝ :=
  ω i / ∑ j : Fin N, ω j

theorem normalizedWeights_def {N : ℕ} (ω : Fin N → ℝ) (i : Fin N) :
    normalizedWeights ω i = ω i / ∑ j : Fin N, ω j := by rfl

/-- `normalizedWeights ω i` is nonnegative whenever `∀ j, 0 ≤ ω j`. -/
theorem normalizedWeights_nonneg {N : ℕ} {ω : Fin N → ℝ} (hω : ∀ j, 0 ≤ ω j) (i : Fin N) :
    0 ≤ normalizedWeights ω i := div_nonneg (hω i) (Finset.sum_nonneg fun j _ ↦ hω j)

/-- Normalized weights sum to `1` whenever `∑ j, ω j ≠ 0`. -/
theorem sum_normalizedWeights {N : ℕ} {ω : Fin N → ℝ} (hsum : ∑ j : Fin N, ω j ≠ 0) :
    ∑ i : Fin N, normalizedWeights ω i = 1 := by
  simp_rw [normalizedWeights_def, ← Finset.sum_div]; exact div_self hsum

/-- Normalized positive weights over a nonempty finite sample sum to `1`. -/
theorem sum_normalizedWeights_of_pos {N : ℕ} [NeZero N] {ω : Fin N → ℝ} (hω : ∀ j, 0 < ω j) :
    ∑ i : Fin N, normalizedWeights ω i = 1 :=
  sum_normalizedWeights (Finset.sum_pos (fun j _ ↦ hω j) Finset.univ_nonempty).ne'

/-- Pseudoinverse scaling law `(c • A).pinv = c⁻¹ • A.pinv` for nonzero `c : ℝ`. -/
theorem pinv_smul_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • A).pinv = c⁻¹ • A.pinv := by
  refine (Matrix.pinv_eq_iff_isMoorePenroseInverse (A := c • A) (G := c⁻¹ • A.pinv)).mpr ?_
  have hmp := Matrix.isMoorePenroseInverse_pinv A
  rw [Matrix.isMoorePenroseInverse_iff] at hmp ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show c * (c⁻¹ * c) = c by field_simp, hmp.1]
  · simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show c⁻¹ * (c * c⁻¹) = c⁻¹ by field_simp, hmp.2.1]
  · simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul, hmp.2.2.1]
  · simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc, one_smul, hmp.2.2.2]

/-- Condition-ratio invariance under nonzero scalar rescaling:
`‖c • A‖ * ‖(c • A).pinv‖ = ‖A‖ * ‖A.pinv‖`. -/
theorem l2_opNorm_mul_l2_opNorm_pinv_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {c : ℝ} (hc : c ≠ 0) : ‖c • A‖ * ‖(c • A).pinv‖ = ‖A‖ * ‖A.pinv‖ := by
  rw [pinv_smul_eq A hc, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
  have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
  calc (|c| * ‖A‖) * (|c|⁻¹ * ‖A.pinv‖) = (|c| * |c|⁻¹) * (‖A‖ * ‖A.pinv‖) := by ring
    _ = ‖A‖ * ‖A.pinv‖ := by rw [mul_inv_cancel₀ habs, one_mul]

/-- Condition-number invariance of square matrices under positive scalar scaling. -/
theorem l2CondNumber_smul_pos {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) {c : ℝ} (hc : 0 < c) :
    (c • A).l2CondNumber = A.l2CondNumber := Matrix.l2CondNumber_smul_of_ne_zero A hc.ne'

section AssembledSystem

variable {d M N_i N_b : ℕ}
variable (L B : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
variable (φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ))
variable (f g : EuclideanSpace ℝ (Fin d) → ℝ)
variable (xPts : Fin N_i → EuclideanSpace ℝ (Fin d))
variable (yPts : Fin N_b → EuclideanSpace ℝ (Fin d))
variable (ωbar : Fin N_i → ℝ) (η : Fin N_b → ℝ) (β : ℝ)

/-- Weighted interior collocation block `Ω_i^{1/2} A_i ∈ ℝ^{N_i × M}`. -/
noncomputable def interiorBlock : Matrix (Fin N_i) (Fin M) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (ωbar i)) * Matrix.of (fun i m ↦ L (φ m) (xPts i))

theorem interiorBlock_def : interiorBlock L φ xPts ωbar =
    Matrix.diagonal (fun i ↦ Real.sqrt (ωbar i)) * Matrix.of (fun i m ↦ L (φ m) (xPts i)) := by
  rfl

@[simp, grind =]
theorem interiorBlock_apply (i : Fin N_i) (m : Fin M) :
    interiorBlock L φ xPts ωbar i m = Real.sqrt (ωbar i) * L (φ m) (xPts i) := by
  simp [interiorBlock_def]

/-- Weight normalization rescales `interiorBlock` by `(∑ j, ω_j)^{-1/2}` when `0 ≤ ∑ j, ω_j`. -/
theorem interiorBlock_normalizedWeights_eq_smul (ω : Fin N_i → ℝ)
    (hsum : 0 ≤ ∑ j : Fin N_i, ω j) :
    interiorBlock L φ xPts (normalizedWeights ω) =
      (Real.sqrt (∑ j : Fin N_i, ω j))⁻¹ • interiorBlock L φ xPts ω := by
  ext i m
  rw [interiorBlock_apply, Matrix.smul_apply, interiorBlock_apply, normalizedWeights_def,
    Real.sqrt_div' _ hsum, smul_eq_mul, div_eq_inv_mul, mul_assoc]

/-- Normalizing positive weights preserves `‖Ω_i^{1/2} A_i‖ * ‖(Ω_i^{1/2} A_i)⁺‖`. -/
theorem l2_opNorm_mul_l2_opNorm_pinv_interiorBlock_normalizedWeights (ω : Fin N_i → ℝ)
    (hsum : 0 < ∑ j : Fin N_i, ω j) :
    ‖interiorBlock L φ xPts (normalizedWeights ω)‖ *
        ‖(interiorBlock L φ xPts (normalizedWeights ω)).pinv‖ =
      ‖interiorBlock L φ xPts ω‖ * ‖(interiorBlock L φ xPts ω).pinv‖ := by
  rw [interiorBlock_normalizedWeights_eq_smul L φ xPts ω hsum.le]
  exact l2_opNorm_mul_l2_opNorm_pinv_smul (interiorBlock L φ xPts ω)
    (inv_ne_zero (Real.sqrt_pos.mpr hsum).ne')

/-- Weighted boundary collocation block `√β Ω_b^{1/2} A_b ∈ ℝ^{N_b × M}`. -/
noncomputable def boundaryBlock : Matrix (Fin N_b) (Fin M) ℝ :=
  Real.sqrt β •
    (Matrix.diagonal (fun j ↦ Real.sqrt (η j)) * Matrix.of (fun j m ↦ B (φ m) (yPts j)))

theorem boundaryBlock_def : boundaryBlock B φ yPts η β = Real.sqrt β •
    (Matrix.diagonal (fun j ↦ Real.sqrt (η j)) * Matrix.of (fun j m ↦ B (φ m) (yPts j))) := by
  rfl

@[simp, grind =]
theorem boundaryBlock_apply (j : Fin N_b) (m : Fin M) :
    boundaryBlock B φ yPts η β j m = Real.sqrt β * (Real.sqrt (η j) * B (φ m) (yPts j)) := by
  simp [boundaryBlock_def]

/-- Assembled interior-plus-boundary least-squares matrix `A ∈ ℝ^{(N_i + N_b) × M}`. -/
noncomputable def assembledMatrix : Matrix (Fin N_i ⊕ Fin N_b) (Fin M) ℝ :=
  Matrix.fromRows (interiorBlock L φ xPts ωbar) (boundaryBlock B φ yPts η β)

theorem assembledMatrix_def : assembledMatrix L B φ xPts yPts ωbar η β =
    Matrix.fromRows (interiorBlock L φ xPts ωbar) (boundaryBlock B φ yPts η β) := by rfl

@[simp, grind =]
theorem assembledMatrix_apply_inl (i : Fin N_i) (m : Fin M) :
    assembledMatrix L B φ xPts yPts ωbar η β (Sum.inl i) m =
      Real.sqrt (ωbar i) * L (φ m) (xPts i) := by simp [assembledMatrix_def]

@[simp, grind =]
theorem assembledMatrix_apply_inr (j : Fin N_b) (m : Fin M) :
    assembledMatrix L B φ xPts yPts ωbar η β (Sum.inr j) m =
      Real.sqrt β * (Real.sqrt (η j) * B (φ m) (yPts j)) := by simp [assembledMatrix_def]

/-- Assembled weighted right-hand side vector `b = [ Ω̄_i^{1/2} f_i ; √β Ω_b^{1/2} g_b ]`. -/
noncomputable def assembledRHS : EuclideanSpace ℝ (Fin N_i ⊕ Fin N_b) :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ Real.sqrt (ωbar i) * f (xPts i))
    (fun j ↦ Real.sqrt β * (Real.sqrt (η j) * g (yPts j))))

theorem assembledRHS_def : assembledRHS f g xPts yPts ωbar η β =
    WithLp.toLp 2 (Sum.elim (fun i ↦ Real.sqrt (ωbar i) * f (xPts i))
      (fun j ↦ Real.sqrt β * (Real.sqrt (η j) * g (yPts j)))) := by rfl

@[simp, grind =]
theorem assembledRHS_apply_inl (i : Fin N_i) :
    assembledRHS f g xPts yPts ωbar η β (Sum.inl i) = Real.sqrt (ωbar i) * f (xPts i) := by rfl

@[simp, grind =]
theorem assembledRHS_apply_inr (j : Fin N_b) :
    assembledRHS f g xPts yPts ωbar η β (Sum.inr j) =
      Real.sqrt β * (Real.sqrt (η j) * g (yPts j)) := by rfl

/-- Weighted boundary-augmented PDE collocation objective
`∑_i ω̄_i (L u_M(x_i) - f(x_i))^2 + β ∑_j η_j (B u_M(y_j) - g(y_j))^2`. -/
noncomputable def weightedLSObjective (c : Fin M → ℝ) : ℝ :=
  ∑ i : Fin N_i, ωbar i * (L (trialEval φ c) (xPts i) - f (xPts i)) ^ 2 +
    β * ∑ j : Fin N_b, η j * (B (trialEval φ c) (yPts j) - g (yPts j)) ^ 2

theorem weightedLSObjective_def (c : Fin M → ℝ) :
    weightedLSObjective L B φ f g xPts yPts ωbar η β c =
      ∑ i : Fin N_i, ωbar i * (L (trialEval φ c) (xPts i) - f (xPts i)) ^ 2 +
        β * ∑ j : Fin N_b, η j * (B (trialEval φ c) (yPts j) - g (yPts j)) ^ 2 := by rfl

/-- Exact squared-residual norm formula for `‖A c - b‖_2^2` via `residualVector` and
`boundaryVector`. -/
theorem norm_sq_assembledMatrix_sub_assembledRHS_eq_dotProduct (c : Fin M → ℝ) :
    ‖(assembledMatrix L B φ xPts yPts ωbar η β).toEuclideanLin (WithLp.toLp 2 c) -
        assembledRHS f g xPts yPts ωbar η β‖ ^ 2 =
      ∑ i : Fin N_i, (Real.sqrt (ωbar i)) ^ 2 *
          (residualVector L φ (xPts i) ⬝ᵥ c - f (xPts i)) ^ 2 +
        ∑ j : Fin N_b, (Real.sqrt β) ^ 2 * ((Real.sqrt (η j)) ^ 2 *
          (boundaryVector B φ (yPts j) ⬝ᵥ c - g (yPts j)) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [assembledMatrix_apply_inl, assembledRHS_apply_inl, residualVector_apply,
      mul_assoc, ← Finset.mul_sum]; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [assembledMatrix_apply_inr, assembledRHS_apply_inr, boundaryVector_apply]
    have hfac : (∑ m : Fin M, Real.sqrt β * (Real.sqrt (η j) * B (φ m) (yPts j)) * c m) =
        Real.sqrt β * (Real.sqrt (η j) * ∑ m : Fin M, B (φ m) (yPts j) * c m) := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hfac]; ring

end AssembledSystem

/-- Equivalence between `‖A c - b‖_2^2` and `weightedLSObjective`, assuming nonnegative weights
and pointwise linearity of `L` and `B` on `trialEval φ c`. -/
theorem norm_sq_assembledMatrix_sub_assembledRHS_eq {d M N_i N_b : ℕ}
    {L B : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ)} (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    {xPts : Fin N_i → EuclideanSpace ℝ (Fin d)} {yPts : Fin N_b → EuclideanSpace ℝ (Fin d)}
    {ωbar : Fin N_i → ℝ} {η : Fin N_b → ℝ} {β : ℝ} (c : Fin M → ℝ)
    (hω : ∀ i, 0 ≤ ωbar i) (hη : ∀ j, 0 ≤ η j) (hβ : 0 ≤ β)
    (hL : ∀ i, L (∑ m : Fin M, c m • φ m) (xPts i) = ∑ m : Fin M, c m * L (φ m) (xPts i))
    (hB : ∀ j, B (∑ m : Fin M, c m • φ m) (yPts j) = ∑ m : Fin M, c m * B (φ m) (yPts j)) :
    ‖(assembledMatrix L B φ xPts yPts ωbar η β).toEuclideanLin (WithLp.toLp 2 c) -
        assembledRHS f g xPts yPts ωbar η β‖ ^ 2 =
      weightedLSObjective L B φ f g xPts yPts ωbar η β c := by
  rw [norm_sq_assembledMatrix_sub_assembledRHS_eq_dotProduct, weightedLSObjective_def]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.sq_sqrt (hω i), operator_apply_trialEval_eq_dotProduct (hL i)]
  · rw [Real.sq_sqrt hβ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.sq_sqrt (hη j), boundary_apply_trialEval_eq_dotProduct (hB j)]

/-- Transformed least-squares matrix `A P_coef ∈ ℝ^{(N_i + N_b) × m_tr}`. -/
def transformedMatrix {N_i N_b M m_tr : ℕ} (A : Matrix (Fin N_i ⊕ Fin N_b) (Fin M) ℝ)
    (P_coef : Matrix (Fin M) (Fin m_tr) ℝ) : Matrix (Fin N_i ⊕ Fin N_b) (Fin m_tr) ℝ :=
  A * P_coef

theorem transformedMatrix_def {N_i N_b M m_tr : ℕ}
    (A : Matrix (Fin N_i ⊕ Fin N_b) (Fin M) ℝ) (P_coef : Matrix (Fin M) (Fin m_tr) ℝ) :
    transformedMatrix A P_coef = A * P_coef := by rfl

/-- Characterization of `Matrix.IsLeastSquaresSol` for `transformedMatrix A P_coef`. -/
theorem isLeastSquaresSol_transformedMatrix_iff {N_i N_b M m_tr : ℕ}
    (A : Matrix (Fin N_i ⊕ Fin N_b) (Fin M) ℝ) (P_coef : Matrix (Fin M) (Fin m_tr) ℝ)
    (b : EuclideanSpace ℝ (Fin N_i ⊕ Fin N_b)) (cTilde : EuclideanSpace ℝ (Fin m_tr)) :
    (transformedMatrix A P_coef).IsLeastSquaresSol b cTilde ↔
      ∀ yTilde : Fin m_tr → ℝ,
        ‖A.toEuclideanLin (WithLp.toLp 2 (P_coef *ᵥ cTilde.ofLp)) - b‖ ≤
          ‖A.toEuclideanLin (WithLp.toLp 2 (P_coef *ᵥ yTilde)) - b‖ := by
  rw [Matrix.isLeastSquaresSol_iff, transformedMatrix_def]
  have hact (v : EuclideanSpace ℝ (Fin m_tr)) :
      (A * P_coef).toEuclideanLin v = A.toEuclideanLin (WithLp.toLp 2 (P_coef *ᵥ v.ofLp)) := by
    apply WithLp.ofLp_injective 2
    change (A * P_coef) *ᵥ v.ofLp = A *ᵥ (P_coef *ᵥ v.ofLp)
    exact (Matrix.mulVec_mulVec v.ofLp A P_coef).symm
  exact ⟨fun h yTilde ↦ by simpa only [hact] using h (WithLp.toLp 2 yTilde),
    fun h y ↦ by simpa only [hact] using h y.ofLp⟩

/-- Equivalence between `Matrix.IsLeastSquaresSol` of `A P_coef` and minimization of
`weightedLSObjective` over transformed coefficients `c = P_coef c̃`. -/
theorem isLeastSquaresSol_transformedMatrix_iff_weightedLSObjective {d M N_i N_b m_tr : ℕ}
    {L B : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ)} (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    {xPts : Fin N_i → EuclideanSpace ℝ (Fin d)} {yPts : Fin N_b → EuclideanSpace ℝ (Fin d)}
    {ωbar : Fin N_i → ℝ} {η : Fin N_b → ℝ} {β : ℝ}
    (P_coef : Matrix (Fin M) (Fin m_tr) ℝ) (cTilde : EuclideanSpace ℝ (Fin m_tr))
    (hω : ∀ i, 0 ≤ ωbar i) (hη : ∀ j, 0 ≤ η j) (hβ : 0 ≤ β)
    (hL : ∀ (c : Fin M → ℝ) i,
      L (∑ m : Fin M, c m • φ m) (xPts i) = ∑ m : Fin M, c m * L (φ m) (xPts i))
    (hB : ∀ (c : Fin M → ℝ) j,
      B (∑ m : Fin M, c m • φ m) (yPts j) = ∑ m : Fin M, c m * B (φ m) (yPts j)) :
    (transformedMatrix (assembledMatrix L B φ xPts yPts ωbar η β) P_coef).IsLeastSquaresSol
        (assembledRHS f g xPts yPts ωbar η β) cTilde ↔
      ∀ yTilde : Fin m_tr → ℝ,
        weightedLSObjective L B φ f g xPts yPts ωbar η β (P_coef *ᵥ cTilde.ofLp) ≤
          weightedLSObjective L B φ f g xPts yPts ωbar η β (P_coef *ᵥ yTilde) := by
  let A := assembledMatrix L B φ xPts yPts ωbar η β
  let b := assembledRHS f g xPts yPts ωbar η β
  rw [isLeastSquaresSol_transformedMatrix_iff A P_coef b cTilde]
  refine forall_congr' fun yTilde ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_assembledMatrix_sub_assembledRHS_eq f g (P_coef *ᵥ cTilde.ofLp) hω hη hβ
      (hL _) (hB _),
    norm_sq_assembledMatrix_sub_assembledRHS_eq f g (P_coef *ᵥ yTilde) hω hη hβ (hL _) (hB _)]

/-- `(A P_coef)^+ b` is a least-squares minimizer of `transformedMatrix A P_coef`. -/
theorem isLeastSquaresSol_transformedMatrix_pinv {N_i N_b M m_tr : ℕ}
    (A : Matrix (Fin N_i ⊕ Fin N_b) (Fin M) ℝ) (P_coef : Matrix (Fin M) (Fin m_tr) ℝ)
    (b : EuclideanSpace ℝ (Fin N_i ⊕ Fin N_b)) :
    (transformedMatrix A P_coef).IsLeastSquaresSol b
      ((transformedMatrix A P_coef).pinv.toEuclideanLin b) :=
  Matrix.isLeastSquaresSol_pinv (transformedMatrix A P_coef) b

/-- Full-space untransformed solve (`P_coef = I_M`). -/
theorem isLeastSquaresSol_transformedMatrix_one {N_i N_b M : ℕ}
    (A : Matrix (Fin N_i ⊕ Fin N_b) (Fin M) ℝ)
    (b : EuclideanSpace ℝ (Fin N_i ⊕ Fin N_b)) (c : EuclideanSpace ℝ (Fin M)) :
    (transformedMatrix A (1 : Matrix (Fin M) (Fin M) ℝ)).IsLeastSquaresSol b c ↔
      A.IsLeastSquaresSol b c := by
  rw [transformedMatrix_def, Matrix.mul_one]

/-- Invertible preconditioning `P_coef` preserves least-squares minimality up to `c = P_coef c̃`. -/
theorem isLeastSquaresSol_transformedMatrix_iff_of_isUnit {N_i N_b M : ℕ}
    (A : Matrix (Fin N_i ⊕ Fin N_b) (Fin M) ℝ) {P_coef : Matrix (Fin M) (Fin M) ℝ}
    (hP : IsUnit P_coef) (b : EuclideanSpace ℝ (Fin N_i ⊕ Fin N_b))
    (cTilde : EuclideanSpace ℝ (Fin M)) :
    (transformedMatrix A P_coef).IsLeastSquaresSol b cTilde ↔
      A.IsLeastSquaresSol b (P_coef.toEuclideanLin cTilde) := by
  rw [isLeastSquaresSol_transformedMatrix_iff, Matrix.isLeastSquaresSol_iff]
  have hdet : IsUnit P_coef.det := (Matrix.isUnit_iff_isUnit_det P_coef).mp hP
  constructor
  · intro h y
    have hy : P_coef *ᵥ (P_coef⁻¹ *ᵥ y.ofLp) = y.ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P_coef hdet, Matrix.one_mulVec]
    simpa only [Matrix.toLpLin_apply, hy, WithLp.toLp_ofLp] using h (P_coef⁻¹ *ᵥ y.ofLp)
  · intro h yTilde
    simpa only [Matrix.toLpLin_apply] using h (WithLp.toLp 2 (P_coef *ᵥ yTilde))

end EmpiricalAndAssembledLS

/-! ### 7. Boundary-Aware Augmented Gram and Conditioning Invariance -/

section BoundaryAwareGram

open scoped Matrix.Norms.L2Operator

/-- Boundary residual Gram matrix `G_b = ∫ y, χ(y) χ(y)^⊤ dν`. -/
noncomputable def boundaryGram {d M : ℕ} (χ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : Matrix (Fin M) (Fin M) ℝ := residualGram χ ν

theorem boundaryGram_def {d M : ℕ} (χ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    boundaryGram χ ν = ∫ y, Matrix.vecMulVec (χ y) (χ y) ∂ν := residualGram_def χ ν

/-- Under `L²(ν)` membership, `boundaryGram χ ν` is symmetric. -/
theorem isSymm_boundaryGram {d M : ℕ} {χ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hχ : ∀ m : Fin M, MemLp (fun y ↦ χ y m) 2 ν) :
    (boundaryGram χ ν).IsSymm := isSymm_residualGram hχ

/-- Under `L²(ν)` membership, `boundaryGram χ ν` is positive semidefinite. -/
theorem posSemidef_boundaryGram {d M : ℕ} {χ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hχ : ∀ m : Fin M, MemLp (fun y ↦ χ y m) 2 ν) :
    (boundaryGram χ ν).PosSemidef := posSemidef_residualGram hχ

variable {M : ℕ}

/-- Boundary-aware augmented Gram `G_ϑ^{aug} = G + ϑ • G_b`. -/
def augmentedGram (G G_b : Matrix (Fin M) (Fin M) ℝ) (ϑ : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  G + ϑ • G_b

theorem augmentedGram_def (G G_b : Matrix (Fin M) (Fin M) ℝ) (ϑ : ℝ) :
    augmentedGram G G_b ϑ = G + ϑ • G_b := by rfl

@[simp, grind =]
theorem augmentedGram_apply (G G_b : Matrix (Fin M) (Fin M) ℝ) (ϑ : ℝ) (i j : Fin M) :
    augmentedGram G G_b ϑ i j = G i j + ϑ * G_b i j := by rfl

/-- `augmentedGram G G_b ϑ` is symmetric whenever `G` and `G_b` are symmetric. -/
theorem isSymm_augmentedGram {G G_b : Matrix (Fin M) (Fin M) ℝ}
    (hG : G.IsSymm) (hGb : G_b.IsSymm) (ϑ : ℝ) : (augmentedGram G G_b ϑ).IsSymm := by
  rw [augmentedGram_def]; exact Matrix.IsSymm.add hG (hGb.smul ϑ)

/-- `augmentedGram G G_b ϑ` is positive semidefinite when `G`, `G_b` are PSD and `0 ≤ ϑ`. -/
theorem posSemidef_augmentedGram {G G_b : Matrix (Fin M) (Fin M) ℝ}
    (hG : G.PosSemidef) (hGb : G_b.PosSemidef) {ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    (augmentedGram G G_b ϑ).PosSemidef := hG.add (hGb.smul hϑ)

/-- Loewner monotonicity `G ≤ augmentedGram G G_b ϑ` when `G_b.PosSemidef` and `0 ≤ ϑ`. -/
theorem le_augmentedGram (G : Matrix (Fin M) (Fin M) ℝ) {G_b : Matrix (Fin M) (Fin M) ℝ}
    (hGb : G_b.PosSemidef) {ϑ : ℝ} (hϑ : 0 ≤ ϑ) : G ≤ augmentedGram G G_b ϑ := by
  rw [Matrix.le_iff, augmentedGram_def, add_sub_cancel_left]; exact hGb.smul hϑ

/-- `augmentedGram G G_b ϑ` is positive definite when `G.PosDef`, `G_b.PosSemidef`, and `0 ≤ ϑ`. -/
theorem posDef_augmentedGram_of_posDef_left {G G_b : Matrix (Fin M) (Fin M) ℝ}
    (hG : G.PosDef) (hGb : G_b.PosSemidef) {ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    (augmentedGram G G_b ϑ).PosDef := hG.add_posSemidef (hGb.smul hϑ)

/-- Proportional normalized mixture Gram `G_α = (1 - α) • G + α • G_b`. -/
def mixtureGram (G G_b : Matrix (Fin M) (Fin M) ℝ) (α : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  (1 - α) • G + α • G_b

theorem mixtureGram_def (G G_b : Matrix (Fin M) (Fin M) ℝ) (α : ℝ) :
    mixtureGram G G_b α = (1 - α) • G + α • G_b := by rfl

@[simp, grind =]
theorem mixtureGram_apply (G G_b : Matrix (Fin M) (Fin M) ℝ) (α : ℝ) (i j : Fin M) :
    mixtureGram G G_b α i j = (1 - α) * G i j + α * G_b i j := by rfl

/-- `mixtureGram G G_b α` is symmetric whenever `G` and `G_b` are symmetric. -/
theorem isSymm_mixtureGram {G G_b : Matrix (Fin M) (Fin M) ℝ}
    (hG : G.IsSymm) (hGb : G_b.IsSymm) (α : ℝ) : (mixtureGram G G_b α).IsSymm := by
  rw [mixtureGram_def]; exact (hG.smul (1 - α)).add (hGb.smul α)

/-- `mixtureGram G G_b α` is positive semidefinite for `α ∈ [0, 1]`. -/
theorem posSemidef_mixtureGram {G G_b : Matrix (Fin M) (Fin M) ℝ}
    (hG : G.PosSemidef) (hGb : G_b.PosSemidef) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    (mixtureGram G G_b α).PosSemidef := (hG.smul (sub_nonneg.mpr hα.2)).add (hGb.smul hα.1)

/-- For `0 ≤ ϑ`, setting `α = ϑ / (1 + ϑ)` yields `G_α = (1 + ϑ)⁻¹ • G_ϑ^{aug}`. -/
theorem mixtureGram_eq_smul_augmentedGram (G G_b : Matrix (Fin M) (Fin M) ℝ)
    {ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    mixtureGram G G_b (ϑ / (1 + ϑ)) = (1 + ϑ)⁻¹ • augmentedGram G G_b ϑ := by
  have h1ϑ : 1 + ϑ ≠ 0 := (add_pos_of_pos_of_nonneg one_pos hϑ).ne'
  have hsub : 1 - ϑ / (1 + ϑ) = (1 + ϑ)⁻¹ := by field_simp; ring
  rw [mixtureGram_def, augmentedGram_def, hsub, smul_add, smul_smul, div_eq_inv_mul]

/-- Positive scalar scaling invariance of `PosDef.l2_opNorm_mul_l2_opNorm_inv` (`λ_max / λ_min`). -/
theorem posDef_smul_l2_opNorm_mul_l2_opNorm_inv [NeZero M]
    {A : Matrix (Fin M) (Fin M) ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    ‖c • A‖ * ‖(c • A)⁻¹‖ = ‖A‖ * ‖A⁻¹‖ ∧
      ‖c • A‖ * ‖(c • A)⁻¹‖ = hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue := by
  have hinv : ‖c • A‖ * ‖(c • A)⁻¹‖ = ‖A‖ * ‖A⁻¹‖ := by
    rw [← Matrix.l2CondNumber_def, ← Matrix.l2CondNumber_def,
      Matrix.l2CondNumber_smul_of_ne_zero A hc.ne']
  exact ⟨hinv, hinv.trans hA.l2_opNorm_mul_l2_opNorm_inv⟩

/-- Condition-ratio invariance between `G_{ϑ / (1 + ϑ)}` and `G_ϑ^{aug}` for `0 ≤ ϑ` when
`G_ϑ^{aug}` is positive definite. -/
theorem mixtureGram_l2_opNorm_mul_l2_opNorm_inv_eq [NeZero M]
    (G G_b : Matrix (Fin M) (Fin M) ℝ) {ϑ : ℝ} (hϑ : 0 ≤ ϑ)
    (hAug : (augmentedGram G G_b ϑ).PosDef) :
    ‖mixtureGram G G_b (ϑ / (1 + ϑ))‖ * ‖(mixtureGram G G_b (ϑ / (1 + ϑ)))⁻¹‖ =
      ‖augmentedGram G G_b ϑ‖ * ‖(augmentedGram G G_b ϑ)⁻¹‖ := by
  rw [mixtureGram_eq_smul_augmentedGram G G_b hϑ]
  exact (posDef_smul_l2_opNorm_mul_l2_opNorm_inv hAug
    (inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos hϑ))).1

end BoundaryAwareGram

end Papers.arxiv_2607_13382
