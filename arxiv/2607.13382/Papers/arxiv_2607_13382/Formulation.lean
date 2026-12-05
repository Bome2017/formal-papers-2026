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

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Problem Formulation, Residual Gram, and Whitened Christoffel Function

Formalizes the first half of Section 2 of Linghu and Wang (2026) under
standard Lean axioms: random feature trial space and PDE residual vectors, interior residual Gram
matrix and 0-indexed spectral ordering, gap-aware numerical rank selection, truncated pseudoinverse
and coefficient whitening maps, and scalar residual-Christoffel functions.

## Main declarations

- Trial space & residuals: `trialEval`, `trialSpace`, `trialEval_mem_trialSpace`,
  `mem_trialSpace_iff`, `residualVector`, `boundaryVector`,
  `operator_apply_trialEval_eq_dotProduct`, `boundary_apply_trialEval_eq_dotProduct`.
- Residual Gram & spectrum: `residualGram`, `integrable_vecMulVec_residual`,
  `residualGram_apply`, `dotProduct_mulVec_residualGram`, `isSymm_residualGram`,
  `posSemidef_residualGram`, `nonneg_residualGram`, `isHermitian_residualGram`, `eigenval0`,
  `eigenval0_antitone`, `eigenval0_nonneg`, `eigenval0_pos_iff_lt_rank`,
  `ne_zero_iff_eigenval0_zero_pos`, `one_le_rank_of_ne_zero`.
- Gap-aware rank rule: `gapAwareCutoff`, `gapAwareRatio`, `gapAwareIndexSet`, `gapAwareRank`,
  `one_le_gapAwareRank`, `gapAwareRank_le_rank`, `eigenval0_gapAwareRank_sub_one_pos`,
  `gapAwareRank_eq_one_of_fin_one`, `gapAwareRank_eq_cutoff`,
  `gapAwareRank_mem_and_isMax_of_branch`.
- Whitening & Christoffel: `eigVec`, `mulVec_eigVec`, `dotProduct_eigVec_eq_ite`, `truncatedPinv`,
  `whiteningMatrix`, `whitenedResidual`, `residualChristoffel`,
  `truncatedPinv_eq_whiteningMatrix_mul_transpose`, `transpose_whiteningMatrix_mul_gram_mul`,
  `integral_vecMulVec_whitenedResidual`, `residualChristoffel_eq_norm_sq`,
  `residualChristoffel_eq_sum_sq`, `residualChristoffel_eq_zero_iff`,
  `integral_residualChristoffel`.

## Source correspondence

Section 2 (`\label{sec:form}`, lines 98–196) of Jiale Linghu and Yangshuai Wang,
"Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
arXiv:2607.13382 (2026-07-15, CC0 1.0), `body.tex`:
`\eqref{eq:rfm-trial-space}`–`\eqref{eq:residual-christoffel-function}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13382

open MeasureTheory
open scoped InnerProductSpace Matrix MatrixOrder

/-! ### 1. Trial Space and Operator-Residual Vectors -/

section TrialSpace

variable {d M : ℕ}

/-- Evaluation of the random-feature trial function `u_M(x) = ∑ m, c_m φ_m(x)` at `x`. -/
def trialEval (φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ)) (c : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ m : Fin M, c m * φ m x

theorem trialEval_def (φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ)) (c : Fin M → ℝ) :
    trialEval φ c = fun x ↦ ∑ m : Fin M, c m * φ m x := by rfl

@[simp, grind =]
theorem trialEval_apply (φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ)) (c : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : trialEval φ c x = ∑ m : Fin M, c m * φ m x := by rfl

/-- `trialEval φ c` equals the finite linear combination `∑ m, c m • φ m`. -/
theorem trialEval_eq_sum_smul (φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ)) (c : Fin M → ℝ) :
    trialEval φ c = ∑ m : Fin M, c m • φ m := by
  ext x; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The fixed-feature random-feature trial space `V_M = span {φ_1, ..., φ_M}`. -/
def trialSpace (φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) := Submodule.span ℝ (Set.range φ)

theorem trialSpace_def (φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ)) :
    trialSpace φ = Submodule.span ℝ (Set.range φ) := by rfl

/-- Every trial evaluation `trialEval φ c` belongs to `trialSpace φ`. -/
theorem trialEval_mem_trialSpace (φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ)) (c : Fin M → ℝ) :
    trialEval φ c ∈ trialSpace φ := by
  rw [trialSpace_def, trialEval_eq_sum_smul]
  exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

/-- Membership in `trialSpace φ` characterizes functions of the form `trialEval φ c`. -/
theorem mem_trialSpace_iff {φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    u ∈ trialSpace φ ↔ ∃ c : Fin M → ℝ, u = trialEval φ c := by
  rw [trialSpace_def, Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr fun c ↦ by rw [eq_comm, trialEval_eq_sum_smul]

/-- Operator-residual feature vector `ψ(x) = (L φ_1(x), ..., L φ_M(x))^⊤`. -/
def residualVector (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ)) (x : EuclideanSpace ℝ (Fin d)) : Fin M → ℝ :=
  fun m ↦ L (φ m) x

theorem residualVector_def (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    residualVector L φ x = fun m ↦ L (φ m) x := by rfl

@[simp, grind =]
theorem residualVector_apply (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ)) (x : EuclideanSpace ℝ (Fin d)) (m : Fin M) :
    residualVector L φ x m = L (φ m) x := by rfl

/-- Boundary operator-residual feature vector `χ(y) = (B φ_1(y), ..., B φ_M(y))^⊤`. -/
def boundaryVector (B : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ)) (y : EuclideanSpace ℝ (Fin d)) : Fin M → ℝ :=
  fun m ↦ B (φ m) y

theorem boundaryVector_def (B : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ)) (y : EuclideanSpace ℝ (Fin d)) :
    boundaryVector B φ y = fun m ↦ B (φ m) y := by rfl

@[simp, grind =]
theorem boundaryVector_apply (B : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ)) (y : EuclideanSpace ℝ (Fin d)) (m : Fin M) :
    boundaryVector B φ y m = B (φ m) y := by rfl

/-- If `L` acts linearly on `∑ m, c m • φ m` at `x`, then
`L (trialEval φ c) x = residualVector L φ x ⬝ᵥ c`. -/
theorem operator_apply_trialEval_eq_dotProduct
    {L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ)} {c : Fin M → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hL : L (∑ m : Fin M, c m • φ m) x = ∑ m : Fin M, c m * L (φ m) x) :
    L (trialEval φ c) x = residualVector L φ x ⬝ᵥ c := by
  rw [trialEval_eq_sum_smul, hL, dotProduct]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [residualVector_apply, mul_comm]

/-- If `B` acts linearly on `∑ m, c m • φ m` at `y`, then
`B (trialEval φ c) y = boundaryVector B φ y ⬝ᵥ c`. -/
theorem boundary_apply_trialEval_eq_dotProduct
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ)} {c : Fin M → ℝ}
    {y : EuclideanSpace ℝ (Fin d)}
    (hB : B (∑ m : Fin M, c m • φ m) y = ∑ m : Fin M, c m * B (φ m) y) :
    B (trialEval φ c) y = boundaryVector B φ y ⬝ᵥ c :=
  operator_apply_trialEval_eq_dotProduct hB

end TrialSpace

/-! ### 2. Interior Residual Gram and Spectral Ordering -/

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

section ResidualGram

open scoped Matrix.Norms.L2Operator

variable {d M : ℕ}

/-- The interior residual Gram matrix `G = ∫ x, ψ(x) ψ(x)^⊤ dμ`. -/
noncomputable def residualGram (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Matrix (Fin M) (Fin M) ℝ :=
  ∫ x, Matrix.vecMulVec (ψ x) (ψ x) ∂μ

theorem residualGram_def (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    residualGram ψ μ = ∫ x, Matrix.vecMulVec (ψ x) (ψ x) ∂μ := by rfl

variable {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}

/-- Under `L²(μ)` membership, `x ↦ ψ(x) ψ(x)^⊤` is `μ`-integrable. -/
theorem integrable_vecMulVec_residual (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) :
    Integrable (fun x ↦ Matrix.vecMulVec (ψ x) (ψ x)) μ :=
  integrable_matrix_of_entries fun i j ↦ integrable_mul_of_memLp (hψ i) (hψ j)

/-- Entrywise integral formula for `residualGram` under `L²(μ)` membership. -/
theorem residualGram_apply (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) (i j : Fin M) :
    residualGram ψ μ i j = ∫ x, ψ x i * ψ x j ∂μ := by
  rw [residualGram_def, integral_matrix_apply (integrable_vecMulVec_residual hψ) i j]; rfl

/-- Quadratic form identity `c^⊤ (residualGram ψ μ) c = ∫ x, (ψ(x) ⬝ᵥ c)^2 dμ`. -/
theorem dotProduct_mulVec_residualGram (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ)
    (c : Fin M → ℝ) : c ⬝ᵥ (residualGram ψ μ) *ᵥ c = ∫ x, (ψ x ⬝ᵥ c) ^ 2 ∂μ := by
  have hint (i j : Fin M) : Integrable (fun x ↦ c i * (ψ x i * ψ x j) * c j) μ :=
    ((integrable_mul_of_memLp (hψ i) (hψ j)).const_mul (c i)).mul_const (c j)
  have hsum : c ⬝ᵥ (residualGram ψ μ) *ᵥ c =
      ∑ i : Fin M, ∑ j : Fin M, ∫ x, c i * (ψ x i * ψ x j) * c j ∂μ := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [residualGram_apply hψ i j, ← integral_mul_const, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [hsum]
  simp_rw [← integral_finsetSum _ fun j _ ↦ hint _ j]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Under `L²(μ)` membership, `residualGram ψ μ` is symmetric. -/
theorem isSymm_residualGram (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) :
    (residualGram ψ μ).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, residualGram_apply hψ j i, residualGram_apply hψ i j]
  simp_rw [mul_comm]

/-- Under `L²(μ)` membership, `residualGram ψ μ` is positive semidefinite. -/
theorem posSemidef_residualGram (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) :
    (residualGram ψ μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_of_isSymm (isSymm_residualGram hψ)) fun c ↦ ?_
  rw [star_trivial, dotProduct_mulVec_residualGram hψ c]
  exact integral_nonneg fun x ↦ sq_nonneg (ψ x ⬝ᵥ c)

/-- Under `L²(μ)` membership, `0 ≤ residualGram ψ μ` in the Loewner matrix order. -/
theorem nonneg_residualGram (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) :
    0 ≤ residualGram ψ μ := (posSemidef_residualGram hψ).nonneg

/-- Under `L²(μ)` membership, `residualGram ψ μ` is Hermitian. -/
theorem isHermitian_residualGram (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) :
    (residualGram ψ μ).IsHermitian := (posSemidef_residualGram hψ).isHermitian

end ResidualGram

section SpectralOrdering

open scoped Matrix.Norms.L2Operator

variable {M : ℕ} {G : Matrix (Fin M) (Fin M) ℝ}

/-- Sorted decreasing eigenvalues `λ_1 ≥ ... ≥ λ_M ≥ 0` of a real PSD matrix `G`. -/
noncomputable def eigenval0 (hG : G.PosSemidef) (k : Fin M) : ℝ :=
  hG.isHermitian.eigenvalues₀ (k.cast (Fintype.card_fin M).symm)

theorem eigenval0_def (hG : G.PosSemidef) (k : Fin M) :
    eigenval0 hG k = hG.isHermitian.eigenvalues₀ (k.cast (Fintype.card_fin M).symm) := by rfl

/-- `eigenval0 hG` is decreasing (antitone) in `k : Fin M`. -/
theorem eigenval0_antitone (hG : G.PosSemidef) : Antitone (eigenval0 hG) :=
  fun _ _ hjk ↦ hG.isHermitian.eigenvalues₀_antitone hjk

/-- Every sorted eigenvalue `eigenval0 hG k` of a real PSD matrix is nonnegative. -/
theorem eigenval0_nonneg (hG : G.PosSemidef) (k : Fin M) : 0 ≤ eigenval0 hG k :=
  hG.eigenvalues₀_nonneg _

/-- For a real PSD matrix `G`, `0 < eigenval0 hG k` if and only if `(k : ℕ) < G.rank`. -/
theorem eigenval0_pos_iff_lt_rank (hG : G.PosSemidef) (k : Fin M) :
    0 < eigenval0 hG k ↔ (k : ℕ) < G.rank := by
  constructor
  · intro hpos; by_contra! hle
    exact hpos.ne' (hG.eigenvalues₀_eq_zero_of_rank_le hle _ le_rfl)
  · intro hlt; by_contra! hle
    have hzero : eigenval0 hG k = 0 := le_antisymm hle (eigenval0_nonneg hG k)
    have htail : ∀ i : Fin (Fintype.card (Fin M)), (k : ℕ) ≤ i →
        hG.isHermitian.eigenvalues₀ i = 0 := fun i hi ↦
      le_antisymm ((eigenval0_antitone hG (show k ≤ i.cast (Fintype.card_fin M) from hi)).trans_eq
        hzero) (hG.eigenvalues₀_nonneg i)
    have hrank : G.rank ≤ k := (hG.rank_le_iff_eigenvalues₀_eq_zero k).mpr htail; omega

/-- For a real PSD matrix `G` with `[NeZero M]`, `G ≠ 0 ↔ 0 < eigenval0 hG ⟨0, NeZero.pos M⟩`. -/
theorem ne_zero_iff_eigenval0_zero_pos [NeZero M] (hG : G.PosSemidef) :
    G ≠ 0 ↔ 0 < eigenval0 hG ⟨0, NeZero.pos M⟩ := by
  have hnorm : ‖G‖ = eigenval0 hG ⟨0, NeZero.pos M⟩ := by
    rw [hG.l2_opNorm_eq_eigenvalues₀_zero, eigenval0_def]
    exact congrArg hG.isHermitian.eigenvalues₀ (Fin.ext rfl)
  rw [← norm_pos_iff, hnorm]

/-- Any nonzero real PSD matrix `G` on `Fin M` with `[NeZero M]` satisfies `1 ≤ G.rank`. -/
theorem one_le_rank_of_ne_zero [NeZero M] (hG : G.PosSemidef) (hG0 : G ≠ 0) : 1 ≤ G.rank :=
  (eigenval0_pos_iff_lt_rank hG ⟨0, NeZero.pos M⟩).mp
    ((ne_zero_iff_eigenval0_zero_pos hG).mp hG0)

end SpectralOrdering

/-! ### 3. Gap-Aware Numerical Rank Selection Rule -/

section GapAwareRank

variable {M : ℕ}

/-- Spectral-threshold count `r_0 = #{j : λ_j > 10^{-10} λ_1}` of a real PSD matrix `G`. -/
noncomputable def gapAwareCutoff (G : Matrix (Fin M) (Fin M) ℝ) : ℕ := by
  classical
  exact if h : G.PosSemidef ∧ G ≠ 0 then
    have hM : 0 < M := Nat.pos_of_ne_zero fun hM0 ↦ by
      subst hM0; exact h.2 (Subsingleton.elim G 0)
    (Finset.univ.filter fun k : Fin M ↦ (1e-10 : ℝ) * eigenval0 h.1 ⟨0, hM⟩ < eigenval0 h.1 k).card
  else 0

theorem gapAwareCutoff_of_posSemidef_ne_zero [NeZero M] {G : Matrix (Fin M) (Fin M) ℝ}
    (hG : G.PosSemidef) (hG0 : G ≠ 0) :
    gapAwareCutoff G = (Finset.univ.filter fun k : Fin M ↦
      (1e-10 : ℝ) * eigenval0 hG ⟨0, NeZero.pos M⟩ < eigenval0 hG k).card := by
  classical simp [gapAwareCutoff, hG, hG0]

@[simp, grind =]
theorem gapAwareCutoff_zero : gapAwareCutoff (0 : Matrix (Fin M) (Fin M) ℝ) = 0 := by
  classical simp [gapAwareCutoff]

/-- For a nonzero PSD matrix `G`, `1 ≤ gapAwareCutoff G ≤ G.rank ≤ M`. -/
theorem gapAwareCutoff_bounds {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef) (hG0 : G ≠ 0) :
    1 ≤ gapAwareCutoff G ∧ gapAwareCutoff G ≤ G.rank ∧ gapAwareCutoff G ≤ M := by
  have hM : 0 < M := Nat.pos_of_ne_zero fun hM0 ↦ by subst hM0; exact hG0 (Subsingleton.elim G 0)
  have : NeZero M := ⟨hM.ne'⟩
  have hlam1 : 0 < eigenval0 hG ⟨0, hM⟩ := (ne_zero_iff_eigenval0_zero_pos hG).mp hG0
  rw [gapAwareCutoff_of_posSemidef_ne_zero hG hG0]
  refine ⟨Finset.card_pos.mpr ⟨⟨0, hM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by nlinarith⟩⟩,
    ?_, (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin M)⟩
  rw [hG.isHermitian.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype]
  refine Finset.card_le_card_of_injOn (fun k : Fin M ↦ k.cast (Fintype.card_fin M).symm)
    (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact (show 0 < eigenval0 hG k from lt_trans (by positivity) hk).ne'

/-- Extended eigenvalue ratio `λ_j / λ_{j+1}` (1-based `j`) in `WithTop ℝ`, taking value `⊤` when
`λ_{j+1} = 0`. -/
noncomputable def gapAwareRatio (G : Matrix (Fin M) (Fin M) ℝ) (j : ℕ) : WithTop ℝ := by
  classical
  exact if h : G.PosSemidef ∧ 1 ≤ j ∧ j + 1 ≤ M then
    let lamj := eigenval0 h.1 ⟨j - 1, by omega⟩; let lamj1 := eigenval0 h.1 ⟨j, by omega⟩
    if lamj1 = 0 then ⊤ else ↑(lamj / lamj1)
  else 0

theorem gapAwareRatio_of_posSemidef {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef)
    {j : ℕ} (hj1 : 1 ≤ j) (hjM : j + 1 ≤ M) :
    gapAwareRatio G j = if eigenval0 hG ⟨j, by omega⟩ = 0 then ⊤
      else ↑(eigenval0 hG ⟨j - 1, by omega⟩ / eigenval0 hG ⟨j, by omega⟩) := by
  classical simp [gapAwareRatio, hG, hj1, hjM]

/-- Gap-search index set `J(r_0) = {j : max 1 (r_0 - 4) ≤ j ≤ min (M - 1) (r_0 + 4) ∧ λ_j > 0}`. -/
noncomputable def gapAwareIndexSet (G : Matrix (Fin M) (Fin M) ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc (max 1 (gapAwareCutoff G - 4)) (min (M - 1) (gapAwareCutoff G + 4))).filter
    fun j ↦ if h : G.PosSemidef ∧ 1 ≤ j ∧ j ≤ M then 0 < eigenval0 h.1 ⟨j - 1, by omega⟩ else False

theorem mem_gapAwareIndexSet_iff {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef) {j : ℕ} :
    j ∈ gapAwareIndexSet G ↔
      max 1 (gapAwareCutoff G - 4) ≤ j ∧ j ≤ min (M - 1) (gapAwareCutoff G + 4) ∧
        ∃ hj : 1 ≤ j ∧ j ≤ M, 0 < eigenval0 hG ⟨j - 1, by omega⟩ := by
  classical
  rw [gapAwareIndexSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hj⟩
    split_ifs at hj with hcond
    exact ⟨hlo, hhi, ⟨hcond.2.1, hcond.2.2⟩, hj⟩
  · rintro ⟨hlo, hhi, hj, hpos⟩; refine ⟨⟨hlo, hhi⟩, ?_⟩
    rw [dite_eq_left ⟨hG, hj.1, hj.2⟩]; exact hpos

/-- Gap-aware numerical rank selection rule: selects the minimum `j ∈ J(r_0)` maximizing
`gapAwareRatio G j` when `2 ≤ r_0 ≤ M - 1`, returns `r_0` when `r_0 ∈ {1, M}`, and `0` outside
nonzero PSD matrices. -/
noncomputable def gapAwareRank (G : Matrix (Fin M) (Fin M) ℝ) : ℕ := by
  classical
  exact if h : G.PosSemidef ∧ G ≠ 0 then
    let r0 := gapAwareCutoff G
    if hr : 2 ≤ r0 ∧ r0 ≤ M - 1 then
      let J := gapAwareIndexSet G
      if hJ : J.Nonempty then
        let img := J.image (gapAwareRatio G)
        let argmaxSet := J.filter fun j ↦ gapAwareRatio G j = img.max' (hJ.image _)
        have hArg : argmaxSet.Nonempty := by
          obtain ⟨j, hj, hjEq⟩ := Finset.mem_image.mp (Finset.max'_mem img (hJ.image _))
          exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjEq⟩⟩
        argmaxSet.min' hArg
      else r0
    else r0
  else 0

@[simp, grind =]
theorem gapAwareRank_zero : gapAwareRank (0 : Matrix (Fin M) (Fin M) ℝ) = 0 := by
  classical simp [gapAwareRank]

/-- In the `r_0 ∈ {1, M}` branch of a nonzero PSD matrix, `gapAwareRank G = gapAwareCutoff G`. -/
theorem gapAwareRank_eq_cutoff {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef) (hG0 : G ≠ 0)
    (hbranch : gapAwareCutoff G = 1 ∨ gapAwareCutoff G = M) :
    gapAwareRank G = gapAwareCutoff G := by
  classical
  have hnot : ¬ (2 ≤ gapAwareCutoff G ∧ gapAwareCutoff G ≤ M - 1) := by
    have hM : 0 < M := Nat.pos_of_ne_zero fun hM0 ↦ by subst hM0; exact hG0 (Subsingleton.elim G 0)
    rcases hbranch with h1 | hM_eq <;> omega
  simp [gapAwareRank, hG, hG0, hnot]

/-- For `M = 1` and a nonzero PSD matrix `G`, `gapAwareRank G = 1`. -/
theorem gapAwareRank_eq_one_of_fin_one (hM1 : M = 1) {G : Matrix (Fin M) (Fin M) ℝ}
    (hG : G.PosSemidef) (hG0 : G ≠ 0) : gapAwareRank G = 1 := by
  obtain ⟨h1, _, hle⟩ := gapAwareCutoff_bounds hG hG0
  have hcut1 : gapAwareCutoff G = 1 := by omega
  rw [gapAwareRank_eq_cutoff hG hG0 (Or.inl hcut1), hcut1]

/-- In the interior branch `2 ≤ gapAwareCutoff G ≤ M - 1`, `gapAwareRank G` lies in
`gapAwareIndexSet G` and is the minimum index attaining the maximum gap ratio. -/
theorem gapAwareRank_mem_and_isMax_of_branch {G : Matrix (Fin M) (Fin M) ℝ}
    (hG : G.PosSemidef) (hG0 : G ≠ 0)
    (h2 : 2 ≤ gapAwareCutoff G) (hM1 : gapAwareCutoff G ≤ M - 1) :
    gapAwareRank G ∈ gapAwareIndexSet G ∧
      (∀ j ∈ gapAwareIndexSet G, gapAwareRatio G j ≤ gapAwareRatio G (gapAwareRank G)) ∧
      (∀ j ∈ gapAwareIndexSet G, gapAwareRatio G j = gapAwareRatio G (gapAwareRank G) →
        gapAwareRank G ≤ j) := by
  classical
  obtain ⟨hr1, hrk, hrM⟩ := gapAwareCutoff_bounds hG hG0
  have hpos_r0 : 0 < eigenval0 hG ⟨gapAwareCutoff G - 1, by omega⟩ :=
    (eigenval0_pos_iff_lt_rank hG _).mpr (by dsimp; omega)
  have hJ : (gapAwareIndexSet G).Nonempty := ⟨gapAwareCutoff G,
    (mem_gapAwareIndexSet_iff hG).mpr ⟨max_le (by omega) (Nat.sub_le _ _),
      le_min hM1 (Nat.le_add_right _ _), ⟨hr1, hrM⟩, hpos_r0⟩⟩
  let img := (gapAwareIndexSet G).image (gapAwareRatio G)
  let argmaxSet := (gapAwareIndexSet G).filter fun j ↦ gapAwareRatio G j = img.max' (hJ.image _)
  have hArg : argmaxSet.Nonempty := by
    obtain ⟨j, hj, hjEq⟩ := Finset.mem_image.mp (Finset.max'_mem img (hJ.image _))
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjEq⟩⟩
  have hr_eq : gapAwareRank G = argmaxSet.min' hArg := by
    rw [gapAwareRank, dite_eq_left ⟨hG, hG0⟩, dite_eq_left ⟨h2, hM1⟩, dite_eq_left hJ]
  have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem argmaxSet hArg)
  have hmax_eq : gapAwareRatio G (gapAwareRank G) = img.max' (hJ.image _) := by
    rw [hr_eq]; exact hmin_mem.2
  refine ⟨hr_eq ▸ hmin_mem.1, fun j hj ↦ ?_, fun j hj hjEq ↦ ?_⟩
  · rw [hmax_eq]; exact Finset.le_max' img _ (Finset.mem_image_of_mem _ hj)
  · rw [hr_eq]; exact Finset.min'_le argmaxSet j (Finset.mem_filter.mpr ⟨hj, hjEq.trans hmax_eq⟩)

/-- For every nonzero PSD matrix `G`, `1 ≤ gapAwareRank G`. -/
theorem one_le_gapAwareRank {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef) (hG0 : G ≠ 0) :
    1 ≤ gapAwareRank G := by
  by_cases hbr : 2 ≤ gapAwareCutoff G ∧ gapAwareCutoff G ≤ M - 1
  · exact ((mem_gapAwareIndexSet_iff hG).mp
      (gapAwareRank_mem_and_isMax_of_branch hG hG0 hbr.1 hbr.2).1).2.2.1.1
  · obtain ⟨h1, _, hM⟩ := gapAwareCutoff_bounds hG hG0
    rw [gapAwareRank_eq_cutoff hG hG0 (by omega)]; exact h1

/-- For every nonzero PSD matrix `G`, `gapAwareRank G ≤ G.rank`. -/
theorem gapAwareRank_le_rank {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef) (hG0 : G ≠ 0) :
    gapAwareRank G ≤ G.rank := by
  by_cases hbr : 2 ≤ gapAwareCutoff G ∧ gapAwareCutoff G ≤ M - 1
  · obtain ⟨_, _, hj, hpos⟩ := (mem_gapAwareIndexSet_iff hG).mp
      (gapAwareRank_mem_and_isMax_of_branch hG hG0 hbr.1 hbr.2).1
    have hlt := (eigenval0_pos_iff_lt_rank hG ⟨gapAwareRank G - 1, by omega⟩).mp hpos
    dsimp at hlt; omega
  · obtain ⟨h1, hrk, hM⟩ := gapAwareCutoff_bounds hG hG0
    rw [gapAwareRank_eq_cutoff hG hG0 (by omega)]; exact hrk

/-- For every nonzero PSD matrix `G`, `gapAwareRank G ≤ M`. -/
theorem gapAwareRank_le {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef) (hG0 : G ≠ 0) :
    gapAwareRank G ≤ M :=
  (gapAwareRank_le_rank hG hG0).trans ((Matrix.rank_le_card_height G).trans_eq (Fintype.card_fin M))

/-- For every nonzero PSD matrix `G`, `gapAwareRank G ≤ M` and `0 < λ_{gapAwareRank G}`. -/
theorem eigenval0_gapAwareRank_sub_one_pos {G : Matrix (Fin M) (Fin M) ℝ}
    (hG : G.PosSemidef) (hG0 : G ≠ 0) :
    0 < eigenval0 hG ⟨gapAwareRank G - 1,
      lt_of_lt_of_le (Nat.sub_lt (one_le_gapAwareRank hG hG0) Nat.zero_lt_one)
        (gapAwareRank_le hG hG0)⟩ := by
  have hr1 := one_le_gapAwareRank hG hG0; have hrk := gapAwareRank_le_rank hG hG0
  exact (eigenval0_pos_iff_lt_rank hG _).mpr (by dsimp; omega)

end GapAwareRank

/-! ### 4. Truncated Inverse, Whitening Map, and Residual-Christoffel Function -/

section WhiteningAndChristoffel

/-- Orthonormal eigenvectors `v_1, ..., v_M` of a real PSD matrix `G` matching `eigenval0 hG`. -/
noncomputable def eigVec {M : ℕ} {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef)
    (k : Fin M) : Fin M → ℝ :=
  ⇑(hG.isHermitian.eigenvectorBasis
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin M)))
      (k.cast (Fintype.card_fin M).symm)))

theorem eigVec_def {M : ℕ} {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef) (k : Fin M) :
    eigVec hG k = ⇑(hG.isHermitian.eigenvectorBasis
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin M)))
        (k.cast (Fintype.card_fin M).symm))) := by rfl

/-- `eigVec hG k` is an eigenvector of `G` with eigenvalue `eigenval0 hG k`. -/
theorem mulVec_eigVec {M : ℕ} {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef) (k : Fin M) :
    G *ᵥ eigVec hG k = eigenval0 hG k • eigVec hG k := by
  rw [eigVec_def, hG.isHermitian.mulVec_eigenvectorBasis,
    hG.isHermitian.eigenvalues_apply_equivOfCardEq, eigenval0_def]

/-- The eigenvectors `eigVec hG` are orthonormal under the Euclidean dot product. -/
theorem dotProduct_eigVec_eq_ite {M : ℕ} {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef)
    (j k : Fin M) : eigVec hG j ⬝ᵥ eigVec hG k = if j = k then 1 else 0 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin M)))
  have horth := (orthonormal_iff_ite.mp hG.isHermitian.eigenvectorBasis.orthonormal)
    (e (j.cast (Fintype.card_fin M).symm)) (e (k.cast (Fintype.card_fin M).symm))
  have hinner :
      ⟪hG.isHermitian.eigenvectorBasis (e (j.cast (Fintype.card_fin M).symm)),
        hG.isHermitian.eigenvectorBasis (e (k.cast (Fintype.card_fin M).symm))⟫_ℝ =
        eigVec hG j ⬝ᵥ eigVec hG k := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, dotProduct, eigVec_def, e]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have heq : (e (j.cast (Fintype.card_fin M).symm) = e (k.cast (Fintype.card_fin M).symm)) ↔
      j = k := by
    rw [e.apply_eq_iff_eq]
    exact ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h), fun h ↦ by subst h; rfl⟩
  rw [← hinner, horth, if_congr heq rfl rfl]

/-- Rank-`r` truncated spectral inverse `G_r^† = ∑_{j=1}^r λ_j⁻¹ v_j v_j^⊤`. -/
noncomputable def truncatedPinv {M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ) :
    Matrix (Fin M) (Fin M) ℝ := by
  classical
  exact if h : G.PosSemidef ∧ r ≤ M then
    ∑ j : Fin r, (eigenval0 h.1 ⟨j.1, lt_of_lt_of_le j.2 h.2⟩)⁻¹ •
      Matrix.vecMulVec (eigVec h.1 ⟨j.1, lt_of_lt_of_le j.2 h.2⟩)
        (eigVec h.1 ⟨j.1, lt_of_lt_of_le j.2 h.2⟩)
  else 0

theorem truncatedPinv_of_posSemidef {M : ℕ} {G : Matrix (Fin M) (Fin M) ℝ}
    (hG : G.PosSemidef) {r : ℕ} (hrM : r ≤ M) :
    truncatedPinv G r = ∑ j : Fin r, (eigenval0 hG ⟨j.1, lt_of_lt_of_le j.2 hrM⟩)⁻¹ •
      Matrix.vecMulVec (eigVec hG ⟨j.1, lt_of_lt_of_le j.2 hrM⟩)
        (eigVec hG ⟨j.1, lt_of_lt_of_le j.2 hrM⟩) := by classical simp [truncatedPinv, hG, hrM]

/-- Rank-`r` whitening matrix `T_r = [v_1 / √λ_1, ..., v_r / √λ_r] ∈ ℝ^{M × r}`. -/
noncomputable def whiteningMatrix {M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ) :
    Matrix (Fin M) (Fin r) ℝ := by
  classical
  exact if h : G.PosSemidef ∧ r ≤ M then Matrix.of fun i j ↦
    eigVec h.1 ⟨j.1, lt_of_lt_of_le j.2 h.2⟩ i /
      Real.sqrt (eigenval0 h.1 ⟨j.1, lt_of_lt_of_le j.2 h.2⟩)
  else 0

theorem whiteningMatrix_apply {M : ℕ} {G : Matrix (Fin M) (Fin M) ℝ}
    (hG : G.PosSemidef) {r : ℕ} (hrM : r ≤ M) (i : Fin M) (j : Fin r) :
    whiteningMatrix G r i j = eigVec hG ⟨j.1, lt_of_lt_of_le j.2 hrM⟩ i /
      Real.sqrt (eigenval0 hG ⟨j.1, lt_of_lt_of_le j.2 hrM⟩) := by
  classical simp [whiteningMatrix, hG, hrM]

/-- Exact factorization `G_r^† = T_r T_r^⊤`. -/
theorem truncatedPinv_eq_whiteningMatrix_mul_transpose {M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ)
    (r : ℕ) : truncatedPinv G r = whiteningMatrix G r * (whiteningMatrix G r)ᵀ := by
  classical
  by_cases h : G.PosSemidef ∧ r ≤ M
  · rcases h with ⟨hG, hrM⟩; ext i₁ i₂
    rw [truncatedPinv_of_posSemidef hG hrM, Matrix.mul_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Matrix.transpose_apply, whiteningMatrix_apply hG hrM]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsqrt := Real.mul_self_sqrt (eigenval0_nonneg hG ⟨j.1, lt_of_lt_of_le j.2 hrM⟩)
    conv_lhs => rw [← hsqrt]
    rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
  · have ht : truncatedPinv G r = 0 := by simp [truncatedPinv, h]
    have hw : whiteningMatrix G r = 0 := by simp [whiteningMatrix, h]
    rw [ht, hw, Matrix.zero_mul]

/-- `truncatedPinv G r` is symmetric. -/
theorem isSymm_truncatedPinv {M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ) :
    (truncatedPinv G r).IsSymm := by
  rw [truncatedPinv_eq_whiteningMatrix_mul_transpose]
  simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `truncatedPinv G r` is positive semidefinite. -/
theorem posSemidef_truncatedPinv {M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ) :
    (truncatedPinv G r).PosSemidef := by
  rw [truncatedPinv_eq_whiteningMatrix_mul_transpose]
  exact Matrix.posSemidef_self_mul_conjTranspose (whiteningMatrix G r)

/-- Whitening identity `T_r^⊤ G T_r = I_r` for any PSD `G`, `1 ≤ r ≤ M`, and `0 < λ_r`. -/
theorem transpose_whiteningMatrix_mul_gram_mul {M r : ℕ} {G : Matrix (Fin M) (Fin M) ℝ}
    (hG : G.PosSemidef) (hr1 : 1 ≤ r) (hrM : r ≤ M)
    (hpos : 0 < eigenval0 hG ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩) :
    (whiteningMatrix G r)ᵀ * G * whiteningMatrix G r = (1 : Matrix (Fin r) (Fin r) ℝ) := by
  ext j k
  have hpos_j : 0 < eigenval0 hG ⟨j.1, lt_of_lt_of_le j.2 hrM⟩ :=
    lt_of_lt_of_le hpos (eigenval0_antitone hG (show (⟨j.1, _⟩ : Fin M) ≤ ⟨r - 1, _⟩ by
      rw [Fin.le_def]; dsimp; have := j.2; omega))
  have hcol (i : Fin M) : (G * whiteningMatrix G r) i k =
      (eigenval0 hG ⟨k.1, lt_of_lt_of_le k.2 hrM⟩ /
        Real.sqrt (eigenval0 hG ⟨k.1, lt_of_lt_of_le k.2 hrM⟩)) *
        eigVec hG ⟨k.1, lt_of_lt_of_le k.2 hrM⟩ i := by
    rw [Matrix.mul_apply]; simp_rw [whiteningMatrix_apply hG hrM, div_eq_mul_inv, ← mul_assoc]
    rw [← Finset.sum_mul]
    have hmul := congr_fun (mulVec_eigVec hG ⟨k.1, lt_of_lt_of_le k.2 hrM⟩) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hmul; rw [hmul]; ring
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, whiteningMatrix_apply hG hrM, hcol]
  have hsum : (∑ i : Fin M, (eigVec hG ⟨j.1, lt_of_lt_of_le j.2 hrM⟩ i /
        Real.sqrt (eigenval0 hG ⟨j.1, lt_of_lt_of_le j.2 hrM⟩)) *
        ((eigenval0 hG ⟨k.1, lt_of_lt_of_le k.2 hrM⟩ /
            Real.sqrt (eigenval0 hG ⟨k.1, lt_of_lt_of_le k.2 hrM⟩)) *
          eigVec hG ⟨k.1, lt_of_lt_of_le k.2 hrM⟩ i)) =
      (eigenval0 hG ⟨k.1, lt_of_lt_of_le k.2 hrM⟩ /
        (Real.sqrt (eigenval0 hG ⟨j.1, lt_of_lt_of_le j.2 hrM⟩) *
          Real.sqrt (eigenval0 hG ⟨k.1, lt_of_lt_of_le k.2 hrM⟩))) *
        (eigVec hG ⟨j.1, lt_of_lt_of_le j.2 hrM⟩ ⬝ᵥ
          eigVec hG ⟨k.1, lt_of_lt_of_le k.2 hrM⟩) := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, dotProduct_eigVec_eq_ite]
  have heq : (⟨j.1, lt_of_lt_of_le j.2 hrM⟩ : Fin M) = ⟨k.1, lt_of_lt_of_le k.2 hrM⟩ ↔ j = k :=
    ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h), fun h ↦ by subst h; rfl⟩
  rw [if_congr heq rfl rfl]
  by_cases hjk : j = k
  · subst hjk; simp [Real.mul_self_sqrt hpos_j.le, div_self hpos_j.ne']
  · simp [hjk, Matrix.one_apply_ne hjk]

/-- Whitened residual feature vector `ψ^⊥(x) = T_r^⊤ ψ(x) ∈ ℝ^r`. -/
noncomputable def whitenedResidual {d M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin r → ℝ :=
  (whiteningMatrix G r)ᵀ *ᵥ ψ x

theorem whitenedResidual_def {d M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    whitenedResidual G r ψ x = (whiteningMatrix G r)ᵀ *ᵥ ψ x := by rfl

@[simp, grind =]
theorem whitenedResidual_apply {d M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin r) :
    whitenedResidual G r ψ x j = ((whiteningMatrix G r)ᵀ *ᵥ ψ x) j := by rfl

/-- Residual-Christoffel function `K_M^L(x) = ψ(x)^⊤ G_r^† ψ(x)`. -/
noncomputable def residualChristoffel {d M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ψ x ⬝ᵥ (truncatedPinv G r) *ᵥ ψ x

theorem residualChristoffel_def {d M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    residualChristoffel G r ψ x = ψ x ⬝ᵥ (truncatedPinv G r) *ᵥ ψ x := by rfl

/-- `K_M^L(x) = ‖ψ^⊥(x)‖_2^2`. -/
theorem residualChristoffel_eq_norm_sq {d M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    residualChristoffel G r ψ x = ‖WithLp.toLp 2 (whitenedResidual G r ψ x)‖ ^ 2 := by
  rw [residualChristoffel_def, truncatedPinv_eq_whiteningMatrix_mul_transpose,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    ← whitenedResidual_def, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- Coordinate sum formula `K_M^L(x) = ∑ j, (ψ^⊥(x)_j)^2`. -/
theorem residualChristoffel_eq_sum_sq {d M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    residualChristoffel G r ψ x = ∑ j : Fin r, (whitenedResidual G r ψ x j) ^ 2 := by
  rw [residualChristoffel_eq_norm_sq, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]

/-- `residualChristoffel G r ψ x` is everywhere nonnegative. -/
theorem residualChristoffel_nonneg {d M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ residualChristoffel G r ψ x := by
  rw [residualChristoffel_eq_norm_sq]; exact sq_nonneg _

/-- `K_M^L(x) = 0` if and only if `ψ^⊥(x) = 0`. -/
theorem residualChristoffel_eq_zero_iff {d M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    residualChristoffel G r ψ x = 0 ↔ whitenedResidual G r ψ x = 0 := by
  rw [residualChristoffel_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ (WithLp.ofLp_injective 2) h⟩

private lemma vecMulVec_mulVec_eq {k m n l : ℕ} (A : Matrix (Fin k) (Fin m) ℝ)
    (B : Matrix (Fin l) (Fin n) ℝ) (v : Fin m → ℝ) (w : Fin n → ℝ) :
    Matrix.vecMulVec (A *ᵥ v) (B *ᵥ w) = A * Matrix.vecMulVec v w * Bᵀ := by
  ext i j
  rw [Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

section WhitenedIntegrals

open scoped Matrix.Norms.L2Operator

/-- In the retained eigencoordinates, `∫ x, ψ^⊥(x) ψ^⊥(x)^⊤ dμ = I_r`. -/
theorem integral_vecMulVec_whitenedResidual {d M r : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) (hr1 : 1 ≤ r) (hrM : r ≤ M)
    (hpos : 0 < eigenval0 (posSemidef_residualGram hψ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩) :
    ∫ x, Matrix.vecMulVec (whitenedResidual (residualGram ψ μ) r ψ x)
        (whitenedResidual (residualGram ψ μ) r ψ x) ∂μ = (1 : Matrix (Fin r) (Fin r) ℝ) := by
  let T := whiteningMatrix (residualGram ψ μ) r
  have hvec (x : EuclideanSpace ℝ (Fin d)) :
      Matrix.vecMulVec (whitenedResidual (residualGram ψ μ) r ψ x)
          (whitenedResidual (residualGram ψ μ) r ψ x) =
        matrixMulBothCLM Tᵀ T (Matrix.vecMulVec (ψ x) (ψ x)) := by
    change _ = Tᵀ * Matrix.vecMulVec (ψ x) (ψ x) * T
    rw [whitenedResidual_def, vecMulVec_mulVec_eq, Matrix.transpose_transpose]
  simp_rw [hvec]
  rw [(matrixMulBothCLM Tᵀ T).integral_comp_comm (integrable_vecMulVec_residual hψ)]
  change Tᵀ * residualGram ψ μ * T = 1
  exact transpose_whiteningMatrix_mul_gram_mul (posSemidef_residualGram hψ) hr1 hrM hpos

/-- Under `L²(μ)` membership, `residualChristoffel G r ψ` is `μ`-integrable. -/
theorem integrable_residualChristoffel {d M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) :
    Integrable (fun x ↦ residualChristoffel G r ψ x) μ := by
  have hmem : ∀ j : Fin r, MemLp (fun x ↦ whitenedResidual G r ψ x j) 2 μ := fun j ↦ by
    simp only [whitenedResidual_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact memLp_finsetSum _ fun m _ ↦ (hψ m).const_mul _
  simp_rw [residualChristoffel_eq_sum_sq, sq]
  exact integrable_finsetSum _ fun j _ ↦ integrable_mul_of_memLp (hmem j) (hmem j)

/-- Normalization identity `∫ x, K_M^L(x) dμ = r`. -/
theorem integral_residualChristoffel {d M r : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) (hr1 : 1 ≤ r) (hrM : r ≤ M)
    (hpos : 0 < eigenval0 (posSemidef_residualGram hψ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩) :
    ∫ x, residualChristoffel (residualGram ψ μ) r ψ x ∂μ = (r : ℝ) := by
  have hmem : ∀ j : Fin r,
      MemLp (fun x ↦ whitenedResidual (residualGram ψ μ) r ψ x j) 2 μ := fun j ↦ by
    simp only [whitenedResidual_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact memLp_finsetSum _ fun m _ ↦ (hψ m).const_mul _
  have htr (x : EuclideanSpace ℝ (Fin d)) :
      residualChristoffel (residualGram ψ μ) r ψ x =
        matrixTraceCLM r (Matrix.vecMulVec (whitenedResidual (residualGram ψ μ) r ψ x)
          (whitenedResidual (residualGram ψ μ) r ψ x)) := by
    rw [residualChristoffel_eq_sum_sq]
    change _ = (Matrix.vecMulVec (whitenedResidual (residualGram ψ μ) r ψ x)
      (whitenedResidual (residualGram ψ μ) r ψ x)).trace
    simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, sq]
  simp_rw [htr]
  rw [(matrixTraceCLM r).integral_comp_comm (integrable_vecMulVec_residual hmem)]
  change (∫ x, Matrix.vecMulVec (whitenedResidual (residualGram ψ μ) r ψ x)
      (whitenedResidual (residualGram ψ μ) r ψ x) ∂μ).trace = (r : ℝ)
  rw [integral_vecMulVec_whitenedResidual hψ hr1 hrM hpos, Matrix.trace_one, Fintype.card_fin]

end WhitenedIntegrals

end WhiteningAndChristoffel

end Papers.arxiv_2607_13382
