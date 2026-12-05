module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Li, Zeyan Zhuang, Zixin Wang,
   Hengtao He, Shenghui Song, Jun Zhang, Khaled B. Letaief, "Task-Oriented Precoding for Edge
   Inference over Large-Scale MIMO Systems", arXiv:2607.17877 (v1),
   https://arxiv.org/abs/2607.17877. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17877.ResolventStochastic
import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Stochastic Resolvent Moments: Frobenius Second Moment and `MemLp` Closures

Frobenius norm bounds, second moment of `sumFactorMatrix`, and `MemLp` / `Integrable` closures for
the random resolvent functionals `Q`, `g_k`, `h_k`, and their Wirtinger derivatives used in the
proof of Theorem 1 (`appendix-de-proof.tex`, eqs. (23)–(55) of Hongru Li et al.,
*Task-Oriented Precoding for Edge Inference over Large-Scale MIMO Systems*, `arXiv:2607.17877v1`),
formalized with standard Lean axioms.

## Main declarations

1. **Frobenius norm squared and operator-norm inequalities**: `frobSq`, `frobSq_mul_le_left`,
   `frobSq_mul_le_right`, `frobSq_mul_mul_le`, `frobSq_sub_le`, `l2_opNorm_mul3`, `l2_opNorm_mul4`,
   `l2_opNorm_mul5`, `l2_opNorm_mul_conjTranspose_self_eq'`.
2. **Second moment and `MemLp` / continuity closures**: `sumFactorMatrixCLM`,
   `continuous_sumFactorMatrix`, `memLp_sumFactorMatrix_entry`, `memLp_sumFactorMatrix`,
   `memLp_resolventMat_sumFactorMatrix`, `memLp_stochG`, `memLp_wirtingerDeriv_stochG_single`,
   `memLp_stochH`, `memLp_wirtingerDeriv_stochH_single`, `memLp_conjWirtingerDeriv_stochH_single`,
   `integral_frobSq_sumFactorMatrix`, `integral_frobSq_sumFactorMatrix_le`.

## Source correspondence

* `rmt_mcr_appendices/appendix-de-proof.tex`: eqs. (23)–(55).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_17877

noncomputable section

open Complex MeasureTheory ProbabilityTheory TauCeti
open scoped BigOperators ComplexOrder ENNReal Matrix Matrix.Norms.L2Operator NNReal

/-- Local real normed-algebra instance on square complex matrices under the `ℓ²` operator norm. -/
local instance instStochMomentMatrixNormedAlgebraReal (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

/-! ### 1. Frobenius Norm Squared and Operator-Norm Bounds -/

/-- Squared Frobenius norm `Tr(Bᴴ * B).re` of a complex matrix `B`. -/
def frobSq {ιr ιt : Type*} [Fintype ιr] [Fintype ιt] (B : Matrix ιr ιt ℂ) : ℝ :=
  (Bᴴ * B).trace.re

/-- Definitional unfolding of `frobSq`. -/
theorem frobSq_def {ιr ιt : Type*} [Fintype ιr] [Fintype ιt] (B : Matrix ιr ιt ℂ) :
    frobSq B = (Bᴴ * B).trace.re := by
  rfl

/-- Sum-of-squares expansion of `frobSq`. -/
theorem frobSq_eq_sum {ιr ιt : Type*} [Fintype ιr] [Fintype ιt] (B : Matrix ιr ιt ℂ) :
    frobSq B = ∑ i : ιr, ∑ j : ιt, ‖B i j‖ ^ 2 := by
  simpa [frobSq_def] using Matrix.re_trace_conjTranspose_mul_self_eq_sum B

/-- Nonnegativity of `frobSq`. -/
theorem frobSq_nonneg {ιr ιt : Type*} [Fintype ιr] [Fintype ιt] (B : Matrix ιr ιt ℂ) :
    0 ≤ frobSq B := by
  simpa [frobSq_def] using Matrix.re_trace_conjTranspose_mul_self_nonneg B

/-- Conjugate-transpose invariance of `frobSq`. -/
theorem frobSq_conjTranspose {ιr ιt : Type*} [Fintype ιr] [Fintype ιt] (B : Matrix ιr ιt ℂ) :
    frobSq Bᴴ = frobSq B := by
  rw [frobSq_def, frobSq_def, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

/-- Left operator-norm submultiplicativity for `frobSq`. -/
theorem frobSq_mul_le_left {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃]
    (B : Matrix ι₁ ι₂ ℂ) (C : Matrix ι₂ ι₃ ℂ) :
    frobSq (B * C) ≤ ‖B‖ ^ 2 * frobSq C := by
  have hcol : ∀ j : ι₃, ∑ i : ι₁, ‖(B * C) i j‖ ^ 2 ≤ ‖B‖ ^ 2 * ∑ a : ι₂, ‖C a j‖ ^ 2 := by
    intro j
    let x : EuclideanSpace ℂ ι₂ := (EuclideanSpace.equiv ι₂ ℂ).symm fun a ↦ C a j
    let y : EuclideanSpace ℂ ι₁ := (EuclideanSpace.equiv ι₁ ℂ).symm (B.mulVec x.ofLp)
    have hy : ‖y‖ ≤ ‖B‖ * ‖x‖ := Matrix.l2_opNorm_mulVec B x
    have hsq : ‖y‖ ^ 2 ≤ (‖B‖ * ‖x‖) ^ 2 := by
      nlinarith [norm_nonneg y, norm_nonneg B, norm_nonneg x]
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    simpa [y, x, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hsq
  calc frobSq (B * C) = ∑ i : ι₁, ∑ j : ι₃, ‖(B * C) i j‖ ^ 2 := frobSq_eq_sum _
    _ = ∑ j : ι₃, ∑ i : ι₁, ‖(B * C) i j‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ j : ι₃, ‖B‖ ^ 2 * ∑ a : ι₂, ‖C a j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = ‖B‖ ^ 2 * ∑ j : ι₃, ∑ a : ι₂, ‖C a j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = ‖B‖ ^ 2 * ∑ a : ι₂, ∑ j : ι₃, ‖C a j‖ ^ 2 := by rw [Finset.sum_comm]
    _ = ‖B‖ ^ 2 * frobSq C := by rw [frobSq_eq_sum]

/-- Right operator-norm submultiplicativity for `frobSq`. -/
theorem frobSq_mul_le_right {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (B : Matrix ι₁ ι₂ ℂ) (C : Matrix ι₂ ι₃ ℂ) :
    frobSq (B * C) ≤ frobSq B * ‖C‖ ^ 2 := by
  classical
  rw [← frobSq_conjTranspose (B * C), Matrix.conjTranspose_mul]
  calc frobSq (Cᴴ * Bᴴ) ≤ ‖Cᴴ‖ ^ 2 * frobSq Bᴴ := frobSq_mul_le_left Cᴴ Bᴴ
    _ = frobSq B * ‖C‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose, frobSq_conjTranspose, mul_comm]

/-- Two-sided operator-norm submultiplicativity for `frobSq`. -/
theorem frobSq_mul_mul_le {ι₁ ι₂ ι₃ ι₄ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [Fintype ι₄] [DecidableEq ι₄]
    (B : Matrix ι₁ ι₂ ℂ) (M : Matrix ι₂ ι₃ ℂ) (C : Matrix ι₃ ι₄ ℂ) :
    frobSq (B * M * C) ≤ ‖B‖ ^ 2 * frobSq M * ‖C‖ ^ 2 :=
  (frobSq_mul_le_right (B * M) C).trans
    (mul_le_mul_of_nonneg_right (frobSq_mul_le_left B M) (sq_nonneg _))

/-- Quadratic triangle bound `frobSq (B₁ - B₂) ≤ 2 * frobSq B₁ + 2 * frobSq B₂`. -/
theorem frobSq_sub_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B₁ B₂ : Matrix ι₁ ι₂ ℂ) :
    frobSq (B₁ - B₂) ≤ 2 * frobSq B₁ + 2 * frobSq B₂ := by
  rw [frobSq_eq_sum, frobSq_eq_sum, frobSq_eq_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1 := norm_sub_le (B₁ i j) (B₂ i j)
  have h2 : 0 ≤ (‖B₁ i j‖ - ‖B₂ i j‖) ^ 2 := sq_nonneg _
  rw [Matrix.sub_apply]
  nlinarith [norm_nonneg (B₁ i j - B₂ i j)]

/-- Three-factor spectral-norm submultiplicativity. -/
theorem l2_opNorm_mul3 {m n p q : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) (C : Matrix p q ℂ) :
    ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))

/-- Four-factor spectral-norm submultiplicativity. -/
theorem l2_opNorm_mul4 {m n p q r : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype r] [DecidableEq r]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) (C : Matrix p q ℂ) (D : Matrix q r ℂ) :
    ‖A * B * C * D‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ :=
  (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_mul3 A B C) (norm_nonneg _))

/-- Five-factor spectral-norm submultiplicativity. -/
theorem l2_opNorm_mul5 {m n p q r s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) (C : Matrix p q ℂ)
    (D : Matrix q r ℂ) (E : Matrix r s ℂ) :
    ‖A * B * C * D * E‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ * ‖E‖ :=
  (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_mul4 A B C D) (norm_nonneg _))

/-- Spectral norm of `B * Bᴴ` equals `‖B‖ ^ 2`. -/
theorem l2_opNorm_mul_conjTranspose_self_eq' {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℂ) : ‖B * Bᴴ‖ = ‖B‖ ^ 2 := by
  simpa [sq, Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] using
    Matrix.l2_opNorm_conjTranspose_mul_self Bᴴ

/-! ### 2. `MemLp`, Continuity, and Second Moment of `sumFactorMatrix` -/

/-- Finite-sum closure for `MemLp`. -/
theorem memLp_finset_sum_fun {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction with
  | empty => exact MemLp.zero
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite-sum closure for `Integrable`. -/
theorem integrable_finset_sum_fun {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
  memLp_one_iff_integrable.mp
    (memLp_finset_sum_fun s fun i hi ↦ memLp_one_iff_integrable.mpr (hf i hi))

/-- Bochner integral commutes with finite sums of integrable functions. -/
theorem integral_finset_sum_fun {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert ha]
    have hsum_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s)) hsum_int, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Continuous `ℂ`-linear map `X ↦ sumFactorMatrix A X Atilde`. -/
def sumFactorMatrixCLM {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [Fintype ιt] [DecidableEq ιt]
    {L M : Fin K → ℕ} (A : ∀ k, Matrix ιr (Fin (L k)) ℂ)
    (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) :
    (∀ k : Fin K, Matrix (Fin (L k)) (Fin (M k)) ℂ) →L[ℂ] Matrix ιr ιt ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ sumFactorMatrix A X Atilde
      map_add' := fun X Y ↦ by
        simp [sumFactorMatrix_def, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by
        simp [sumFactorMatrix_def, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum] }
    (∑ k : Fin K, ‖A k‖ * ‖Atilde k‖) fun X ↦ by
      calc ‖sumFactorMatrix A X Atilde‖
          ≤ ∑ k : Fin K, ‖A k * X k * Atilde k‖ := by
            rw [sumFactorMatrix_def]; exact norm_sum_le _ _
        _ ≤ ∑ k : Fin K, ‖A k‖ * ‖Atilde k‖ * ‖X‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have h1 := (Matrix.l2_opNorm_mul (A k * X k) (Atilde k)).trans
              (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul (A k) (X k)) (norm_nonneg _))
            have h2 : ‖A k‖ * ‖X k‖ * ‖Atilde k‖ ≤ ‖A k‖ * ‖X‖ * ‖Atilde k‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (norm_le_pi_norm X k) (norm_nonneg _)) (norm_nonneg _)
            linarith [h1.trans h2]
        _ = (∑ k : Fin K, ‖A k‖ * ‖Atilde k‖) * ‖X‖ := by rw [Finset.sum_mul]

/-- Evaluation formula for `sumFactorMatrixCLM`. -/
@[simp]
theorem sumFactorMatrixCLM_apply {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [Fintype ιt]
    [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (X : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (M k)) ℂ) :
    sumFactorMatrixCLM A Atilde X = sumFactorMatrix A X Atilde := by
  rfl

/-- Continuity of `X ↦ sumFactorMatrix A X Atilde`. -/
theorem continuous_sumFactorMatrix {K : ℕ} {ιr ιt : Type*} [Finite ιr] [Finite ιt]
    {L M : Fin K → ℕ} (A : ∀ k, Matrix ιr (Fin (L k)) ℂ)
    (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) :
    Continuous (fun X ↦ sumFactorMatrix A X Atilde) := by
  classical
  have := Fintype.ofFinite ιr
  have := Fintype.ofFinite ιt
  exact (sumFactorMatrixCLM A Atilde).continuous

/-- Every entry `X ↦ sumFactorMatrix A X Atilde i j` belongs to `Lᵖ` for all `p ≠ ∞` under
`stochGaussianMeasure L M`. -/
theorem memLp_sumFactorMatrix_entry {K : ℕ} {ιr ιt : Type*} {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (i : ιr) (j : ιt) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun X ↦ sumFactorMatrix A X Atilde i j) p (stochGaussianMeasure L M) := by
  have hterm : ∀ k : Fin K, ∀ t : Fin (L k), ∀ m : Fin (M k),
      MemLp (fun X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ ↦
        A k i t * X k t m * Atilde k m j) p (stochGaussianMeasure L M) := fun k t m ↦ by
    have hx := memLp_apply_complexGaussianMatrixPi L M
      (fun k' ↦ ⟨(M k' : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _)⟩) k t m p hp
    rw [← stochGaussianMeasure_def L M] at hx
    exact (hx.const_mul (A k i t)).mul_const (Atilde k m j)
  have hfun : (fun X ↦ sumFactorMatrix A X Atilde i j) =
      fun X ↦ ∑ k : Fin K, ∑ t : Fin (L k), ∑ m : Fin (M k),
        A k i t * X k t m * Atilde k m j := by
    funext X
    rw [sumFactorMatrix_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hfun]
  exact memLp_finset_sum_fun Finset.univ fun k _ ↦
    memLp_finset_sum_fun Finset.univ fun t _ ↦
      memLp_finset_sum_fun Finset.univ fun m _ ↦ hterm k t m

/-- `X ↦ sumFactorMatrix A X Atilde` belongs to `Lᵖ` under `stochGaussianMeasure L M` for all
`p ≠ ∞`. -/
theorem memLp_sumFactorMatrix {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun X ↦ sumFactorMatrix A X Atilde) p (stochGaussianMeasure L M) := by
  classical
  have hfun : (fun X ↦ sumFactorMatrix A X Atilde) =
      fun X ↦ ∑ i : ιr, ∑ j : ιt, (sumFactorMatrix A X Atilde i j) •
        (Matrix.single i j (1 : ℂ) : Matrix ιr ιt ℂ) := by
    funext X; ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, ite_and]
    simp [Finset.sum_ite_eq']
  rw [hfun]
  refine memLp_finset_sum_fun Finset.univ fun i _ ↦ memLp_finset_sum_fun Finset.univ fun j _ ↦ ?_
  exact (ContinuousLinearMap.toSpanSingleton ℂ (Matrix.single i j (1 : ℂ))).comp_memLp'
    (memLp_sumFactorMatrix_entry A Atilde i j p hp)

/-- Uniform `Lᵖ` bound for `X ↦ resolventMat (sumFactorMatrix A X Atilde) z` (`z < 0`). -/
theorem memLp_resolventMat_sumFactorMatrix {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (p : ℝ≥0∞) :
    MemLp (fun X ↦ resolventMat (sumFactorMatrix A X Atilde) z) p (stochGaussianMeasure L M) := by
  have hcont : Continuous (fun X ↦ resolventMat (sumFactorMatrix A X Atilde) z) :=
    (contDiff_resolventMat_sumFactorMatrix A Atilde hz).continuous
  exact MemLp.of_bound hcont.aestronglyMeasurable (-z)⁻¹
    (Filter.Eventually.of_forall fun X ↦ l2_opNorm_resolventMat_le _ hz)

/-- Uniform `Lᵖ` bound for `stochG A Atilde z k`. -/
theorem memLp_stochG {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (k : Fin K) (p : ℝ≥0∞) :
    MemLp (stochG A Atilde z k) p (stochGaussianMeasure L M) := by
  have hcont : Continuous (stochG A Atilde z k) := (contDiff_stochG A Atilde hz k).continuous
  refine MemLp.of_bound hcont.aestronglyMeasurable
    ((M k : ℝ)⁻¹ * (Fintype.card ιr : ℝ) * ‖A k * (A k)ᴴ‖ * (-z)⁻¹)
    (Filter.Eventually.of_forall fun X ↦ ?_)
  rw [Real.norm_of_nonneg (stochG_nonneg A Atilde hz k X)]
  exact stochG_le A Atilde hz k X

/-- Continuity of the directional Wirtinger derivative of a `C¹` function. -/
theorem continuous_wirtingerDeriv_of_contDiff {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {f : E → W} (hf : ContDiff ℝ 1 f) (H : E) :
    Continuous (fun X ↦ TauCeti.wirtingerDeriv f X H) := by
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have h1 : Continuous (fun X ↦ fderiv ℝ f X H) := hfd.clm_apply continuous_const
  have hI : Continuous (fun X ↦ fderiv ℝ f X (Complex.I • H)) := hfd.clm_apply continuous_const
  have heq : (fun X ↦ TauCeti.wirtingerDeriv f X H) =
      fun X ↦ (2 : ℂ)⁻¹ • (fderiv ℝ f X H - Complex.I • fderiv ℝ f X (Complex.I • H)) := by
    funext X; exact TauCeti.wirtingerDeriv_apply f X H
  rw [heq]
  exact (h1.sub (hI.const_smul Complex.I)).const_smul (2 : ℂ)⁻¹

/-- Continuity of the directional conjugate Wirtinger derivative of a `C¹` function. -/
theorem continuous_conjWirtingerDeriv_of_contDiff {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {f : E → W} (hf : ContDiff ℝ 1 f) (H : E) :
    Continuous (fun X ↦ TauCeti.conjWirtingerDeriv f X H) := by
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have h1 : Continuous (fun X ↦ fderiv ℝ f X H) := hfd.clm_apply continuous_const
  have hI : Continuous (fun X ↦ fderiv ℝ f X (Complex.I • H)) := hfd.clm_apply continuous_const
  have heq : (fun X ↦ TauCeti.conjWirtingerDeriv f X H) =
      fun X ↦ (2 : ℂ)⁻¹ • (fderiv ℝ f X H + Complex.I • fderiv ℝ f X (Complex.I • H)) := by
    funext X; exact TauCeti.conjWirtingerDeriv_apply f X H
  rw [heq]
  exact (h1.add (hI.const_smul Complex.I)).const_smul (2 : ℂ)⁻¹

/-- `L²` membership of the coordinate Wirtinger derivative of `stochG`. -/
theorem memLp_wirtingerDeriv_stochG_single {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (k l : Fin K) (t : Fin (L l)) (m : Fin (M l)) :
    MemLp (fun X ↦ TauCeti.wirtingerDeriv (fun Y ↦ (stochG A Atilde z k Y : ℂ)) X
      (Pi.single l (Matrix.single t m 1))) 2 (stochGaussianMeasure L M) := by
  classical
  have hpos : 0 < -z := neg_pos.mpr hz
  have hcd : ContDiff ℝ 1 (fun Y ↦ (stochG A Atilde z k Y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_stochG A Atilde hz k)
  have hcont : Continuous (fun X ↦ TauCeti.wirtingerDeriv (fun Y ↦ (stochG A Atilde z k Y : ℂ)) X
      (Pi.single l (Matrix.single t m 1))) :=
    continuous_wirtingerDeriv_of_contDiff hcd _
  let C : ℝ := (M k : ℝ)⁻¹ * ‖Atilde l‖ * (2 * Real.sqrt (-z))⁻¹ *
    ‖A k * (A k)ᴴ‖ * (-z)⁻¹ * ‖A l‖
  refine MemLp.of_bound hcont.aestronglyMeasurable C (Filter.Eventually.of_forall fun X ↦ ?_)
  rw [wirtingerDeriv_stochG_single A Atilde hz k l t m X, norm_neg, norm_mul]
  have hmk : ‖((M k : ℝ)⁻¹ : ℂ)‖ = (M k : ℝ)⁻¹ := by simp
  rw [hmk]
  set Z := sumFactorMatrix A X Atilde
  set Q := resolventMat Z z
  have hQZ : ‖Zᴴ * Q‖ ≤ (2 * Real.sqrt (-z))⁻¹ := by
    have hQh : Qᴴ = Q := (resolventMat_posDef Z hz).isHermitian.eq
    rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, hQh,
      Matrix.conjTranspose_conjTranspose]
    exact l2_opNorm_resolventMat_mul_le Z hz
  have hent := Matrix.norm_apply_le_l2_opNorm
    (Atilde l * (Zᴴ * Q) * (A k * (A k)ᴴ) * Q * A l) m t
  have hmat := l2_opNorm_mul5 (Atilde l) (Zᴴ * Q) (A k * (A k)ᴴ) Q (A l)
  have hbd1 : ‖Atilde l‖ * ‖Zᴴ * Q‖ ≤ ‖Atilde l‖ * (2 * Real.sqrt (-z))⁻¹ :=
    mul_le_mul_of_nonneg_left hQZ (norm_nonneg _)
  have hbd2 : ‖Atilde l‖ * ‖Zᴴ * Q‖ * ‖A k * (A k)ᴴ‖ * ‖Q‖ ≤
      ‖Atilde l‖ * (2 * Real.sqrt (-z))⁻¹ * ‖A k * (A k)ᴴ‖ * (-z)⁻¹ :=
    mul_le_mul (mul_le_mul_of_nonneg_right hbd1 (norm_nonneg _))
      (l2_opNorm_resolventMat_le Z hz) (norm_nonneg _) (by positivity)
  have hbd : ‖Atilde l‖ * ‖Zᴴ * Q‖ * ‖A k * (A k)ᴴ‖ * ‖Q‖ * ‖A l‖ ≤
      ‖Atilde l‖ * (2 * Real.sqrt (-z))⁻¹ * ‖A k * (A k)ᴴ‖ * (-z)⁻¹ * ‖A l‖ :=
    mul_le_mul_of_nonneg_right hbd2 (norm_nonneg _)
  have hent_mat : ‖(Atilde l * Zᴴ * Q * (A k * (A k)ᴴ) * Q * A l) m t‖ ≤
      ‖Atilde l‖ * (2 * Real.sqrt (-z))⁻¹ * ‖A k * (A k)ᴴ‖ * (-z)⁻¹ * ‖A l‖ := by
    simpa only [Matrix.mul_assoc] using (hent.trans hmat).trans hbd
  have hfin := mul_le_mul_of_nonneg_left hent_mat (inv_nonneg.mpr (Nat.cast_nonneg (M k)))
  exact hfin.trans_eq (by ring)

/-- `L²` membership of `stochH A Atilde z R k`. -/
theorem memLp_stochH {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (R : Matrix ιr ιr ℂ) (k : Fin K) :
    MemLp (stochH A Atilde z R k) 2 (stochGaussianMeasure L M) := by
  have hpos : 0 < -z := neg_pos.mpr hz
  have hcont : Continuous (stochH A Atilde z R k) := (contDiff_stochH A Atilde hz R k).continuous
  let C : ℝ := (Fintype.card ιr : ℝ) * (2 * Real.sqrt (-z))⁻¹ *
    ‖(Atilde k)ᴴ * Atilde k‖ * (-z)⁻¹ * (-z)⁻¹ * ‖R‖
  have hZ := (memLp_sumFactorMatrix A Atilde 2 (by simp)).norm.const_mul C
  refine MemLp.mono' hZ hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun X ↦ ?_)
  rw [stochH_apply]
  set Z := sumFactorMatrix A X Atilde
  set Q := resolventMat Z z
  have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm
    (Q * Z * ((Atilde k)ᴴ * Atilde k) * stochPsiTilde A Atilde z * Zᴴ * stochPsi A Atilde z * R)
  have h2 := l2_opNorm_mul5 (Q * Z) ((Atilde k)ᴴ * Atilde k) (stochPsiTilde A Atilde z)
    Zᴴ (stochPsi A Atilde z)
  have h3 : ‖Q * Z * ((Atilde k)ᴴ * Atilde k) * stochPsiTilde A Atilde z * Zᴴ *
      stochPsi A Atilde z * R‖ ≤
      ‖Q * Z‖ * ‖(Atilde k)ᴴ * Atilde k‖ * ‖stochPsiTilde A Atilde z‖ * ‖Z‖ *
        ‖stochPsi A Atilde z‖ * ‖R‖ := by
    have h3' := (Matrix.l2_opNorm_mul _ R).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg R))
    rw [Matrix.l2_opNorm_conjTranspose] at h3'
    exact h3'
  have hq : ‖Q * Z‖ ≤ (2 * Real.sqrt (-z))⁻¹ := l2_opNorm_resolventMat_mul_le Z hz
  have hp1 : ‖stochPsiTilde A Atilde z‖ ≤ (-z)⁻¹ := l2_opNorm_stochPsiTilde_le A Atilde hz
  have hp2 : ‖stochPsi A Atilde z‖ ≤ (-z)⁻¹ := l2_opNorm_stochPsi_le A Atilde hz
  have h4a : ‖Q * Z‖ * ‖(Atilde k)ᴴ * Atilde k‖ * ‖stochPsiTilde A Atilde z‖ ≤
      (2 * Real.sqrt (-z))⁻¹ * ‖(Atilde k)ᴴ * Atilde k‖ * (-z)⁻¹ :=
    mul_le_mul (mul_le_mul_of_nonneg_right hq (norm_nonneg _)) hp1 (norm_nonneg _) (by positivity)
  have h4b : ‖Q * Z‖ * ‖(Atilde k)ᴴ * Atilde k‖ * ‖stochPsiTilde A Atilde z‖ * ‖Z‖ *
      ‖stochPsi A Atilde z‖ ≤
      (2 * Real.sqrt (-z))⁻¹ * ‖(Atilde k)ᴴ * Atilde k‖ * (-z)⁻¹ * ‖Z‖ * (-z)⁻¹ :=
    mul_le_mul (mul_le_mul_of_nonneg_right h4a (norm_nonneg _)) hp2 (norm_nonneg _) (by positivity)
  have h4 : ‖Q * Z‖ * ‖(Atilde k)ᴴ * Atilde k‖ * ‖stochPsiTilde A Atilde z‖ * ‖Z‖ *
      ‖stochPsi A Atilde z‖ * ‖R‖ ≤
      (2 * Real.sqrt (-z))⁻¹ * ‖(Atilde k)ᴴ * Atilde k‖ * (-z)⁻¹ * ‖Z‖ * (-z)⁻¹ * ‖R‖ :=
    mul_le_mul_of_nonneg_right h4b (norm_nonneg _)
  have h34 : ‖Q * Z * ((Atilde k)ᴴ * Atilde k) * stochPsiTilde A Atilde z * Zᴴ *
      stochPsi A Atilde z * R‖ ≤
      (2 * Real.sqrt (-z))⁻¹ * ‖(Atilde k)ᴴ * Atilde k‖ * (-z)⁻¹ * ‖Z‖ * (-z)⁻¹ * ‖R‖ :=
    h3.trans h4
  have hfin := h1.trans (mul_le_mul_of_nonneg_left h34 (Nat.cast_nonneg _))
  exact hfin.trans_eq (by ring)

/-- `L²` membership of the coordinate Wirtinger derivative of `stochH`. -/
theorem memLp_wirtingerDeriv_stochH_single {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (R : Matrix ιr ιr ℂ) (k l : Fin K) (t : Fin (L l)) (m : Fin (M l)) :
    MemLp (fun X ↦ TauCeti.wirtingerDeriv (stochH A Atilde z R k) X
      (Pi.single l (Matrix.single t m 1))) 2 (stochGaussianMeasure L M) := by
  have hpos : 0 < -z := neg_pos.mpr hz
  have hcont : Continuous (fun X ↦ TauCeti.wirtingerDeriv (stochH A Atilde z R k) X
      (Pi.single l (Matrix.single t m 1))) :=
    continuous_wirtingerDeriv_of_contDiff (contDiff_stochH A Atilde hz R k) _
  let U : Matrix ιt ιt ℂ := (Atilde k)ᴴ * Atilde k * stochPsiTilde A Atilde z
  let V : Matrix ιr ιr ℂ := stochPsi A Atilde z * R
  let C : ℝ := ‖Atilde l‖ * ‖U‖ * ‖V‖ * (-z)⁻¹ * ‖A l‖
  have hZ := (memLp_sumFactorMatrix A Atilde 2 (by simp)).norm.const_mul C
  refine MemLp.mono' hZ hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun X ↦ ?_)
  rw [wirtingerDeriv_stochH_single A Atilde hz R k l t m X]
  set Z := sumFactorMatrix A X Atilde
  set Q := resolventMat Z z
  have hent := Matrix.norm_apply_le_l2_opNorm
    (Atilde l * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U * Zᴴ * V * Q * A l) m t
  have hleft := l2_opNorm_mul3 (Atilde l) ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) U
  have hright := l2_opNorm_mul3 V Q (A l)
  have hmid := l2_opNorm_mul3 (Atilde l * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U) Zᴴ
    (V * Q * A l)
  rw [Matrix.l2_opNorm_conjTranspose] at hmid
  have hbd_l : ‖Atilde l * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U‖ ≤ ‖Atilde l‖ * 1 * ‖U‖ :=
    hleft.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (l2_opNorm_one_sub_conjTranspose_mul_resolventMat_mul_le Z hz) (norm_nonneg _))
      (norm_nonneg _))
  have hbd_r : ‖V * Q * A l‖ ≤ ‖V‖ * (-z)⁻¹ * ‖A l‖ :=
    hright.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (l2_opNorm_resolventMat_le Z hz) (norm_nonneg _)) (norm_nonneg _))
  have hcomb : ‖Atilde l * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U * Zᴴ * V * Q * A l‖ ≤
      (‖Atilde l‖ * 1 * ‖U‖ * ‖Z‖) * (‖V‖ * (-z)⁻¹ * ‖A l‖) := by
    have hmid' : ‖Atilde l * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U * Zᴴ * V * Q * A l‖ ≤
        ‖Atilde l * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U‖ * ‖Z‖ * ‖V * Q * A l‖ := by
      simpa only [Matrix.mul_assoc] using hmid
    exact hmid'.trans (mul_le_mul (mul_le_mul_of_nonneg_right hbd_l (norm_nonneg _))
      hbd_r (norm_nonneg _) (by positivity))
  exact (hent.trans hcomb).trans_eq (by ring)

/-- `L²` membership of the coordinate conjugate Wirtinger derivative of `stochH`. -/
theorem memLp_conjWirtingerDeriv_stochH_single {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (R : Matrix ιr ιr ℂ) (k l : Fin K) (t : Fin (L l)) (m : Fin (M l)) :
    MemLp (fun X ↦ TauCeti.conjWirtingerDeriv (stochH A Atilde z R k) X
      (Pi.single l (Matrix.single t m 1))) 2 (stochGaussianMeasure L M) := by
  have hpos : 0 < -z := neg_pos.mpr hz
  have hcont : Continuous (fun X ↦ TauCeti.conjWirtingerDeriv (stochH A Atilde z R k) X
      (Pi.single l (Matrix.single t m 1))) :=
    continuous_conjWirtingerDeriv_of_contDiff (contDiff_stochH A Atilde hz R k) _
  let U : Matrix ιt ιt ℂ := (Atilde k)ᴴ * Atilde k * stochPsiTilde A Atilde z
  let V : Matrix ιr ιr ℂ := stochPsi A Atilde z * R
  let C : ℝ := ‖(A l)ᴴ‖ * (‖V‖ * (-z)⁻¹ * ‖U‖ +
    (2 * Real.sqrt (-z))⁻¹ * ‖U‖ * ‖V‖ * (2 * Real.sqrt (-z))⁻¹) * ‖(Atilde l)ᴴ‖
  have hZ := (memLp_sumFactorMatrix A Atilde 2 (by simp)).norm.const_mul C
  refine MemLp.mono' hZ hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun X ↦ ?_)
  rw [conjWirtingerDeriv_stochH_single A Atilde hz R k l t m X]
  set Z := sumFactorMatrix A X Atilde
  set Q := resolventMat Z z
  have hent := Matrix.norm_apply_le_l2_opNorm
    ((A l)ᴴ * (V * Q * Z * U - Q * Z * U * Zᴴ * V * Q * Z) * (Atilde l)ᴴ) t m
  have h1 : ‖V * Q * Z * U‖ ≤ ‖V‖ * (-z)⁻¹ * ‖Z‖ * ‖U‖ :=
    (l2_opNorm_mul4 V Q Z U).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (l2_opNorm_resolventMat_le Z hz) (norm_nonneg _))
      (norm_nonneg _)) (norm_nonneg _))
  have h2 : ‖Q * Z * U * Zᴴ * V * Q * Z‖ ≤
      (2 * Real.sqrt (-z))⁻¹ * ‖U‖ * ‖Z‖ * ‖V‖ * (2 * Real.sqrt (-z))⁻¹ := by
    have hmul : ‖Q * Z * U * Zᴴ * V * Q * Z‖ ≤
        ‖Q * Z‖ * ‖U‖ * ‖Z‖ * ‖V‖ * ‖Q * Z‖ := by
      have hmul' := l2_opNorm_mul5 (Q * Z) U Zᴴ V (Q * Z)
      rw [Matrix.l2_opNorm_conjTranspose] at hmul'
      simpa only [Matrix.mul_assoc] using hmul'
    have hqz := l2_opNorm_resolventMat_mul_le Z hz
    have hbd : ‖Q * Z‖ * ‖U‖ * ‖Z‖ * ‖V‖ * ‖Q * Z‖ ≤
        (2 * Real.sqrt (-z))⁻¹ * ‖U‖ * ‖Z‖ * ‖V‖ * (2 * Real.sqrt (-z))⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hqz (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _))
        hqz (norm_nonneg _) (by positivity)
    exact hmul.trans hbd
  have hmat := l2_opNorm_mul3 (A l)ᴴ (V * Q * Z * U - Q * Z * U * Zᴴ * V * Q * Z) (Atilde l)ᴴ
  have hsub := (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hfin := hent.trans (hmat.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsub (norm_nonneg _)) (norm_nonneg _)))
  exact hfin.trans_eq (by ring)

private lemma integral_star_mul_apply_stochGaussianMeasure {K : ℕ} {L M : Fin K → ℕ}
    (k l : Fin K) (a : Fin (L k)) (b : Fin (M k)) (c : Fin (L l)) (d : Fin (M l)) :
    ∫ X, star (X k a b) * X l c d ∂stochGaussianMeasure L M =
      ((M k : ℝ)⁻¹ : ℂ) * ((Pi.single k (Matrix.single a b (1 : ℂ)) :
        ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ) l c d) := by
  classical
  let v : Fin K → ℝ≥0 := fun k' ↦ ⟨(M k' : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _)⟩
  let T : (∀ k' : Fin K, Matrix (Fin (L k')) (Fin (M k')) ℂ) →L[ℂ] ℂ :=
    { toFun := fun Y ↦ Y l c d
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := by
        have hev : (fun Y : ∀ k' : Fin K, Matrix (Fin (L k')) (Fin (M k')) ℂ ↦ Y l c d) =
            fun Y ↦ piMatrixEquiv L M Y ⟨l, (c, d)⟩ := by
          funext Y; exact (piMatrixEquiv_apply L M Y ⟨l, (c, d)⟩).symm
        rw [hev]
        exact (continuous_apply _).comp (piMatrixEquiv L M).continuous }
  have hT_diff : Differentiable ℝ T := (T.restrictScalars ℝ).differentiable
  have hmem1 : MemLp (fun X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ ↦ X k a b) 2
      (complexGaussianMatrixPi L M v) :=
    memLp_apply_complexGaussianMatrixPi L M v k a b 2 (by simp)
  have hmem2 : MemLp (fun X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ ↦ T X) 2
      (complexGaussianMatrixPi L M v) :=
    memLp_apply_complexGaussianMatrixPi L M v l c d 2 (by simp)
  have hzf : Integrable (fun X ↦ X k a b * T X) (complexGaussianMatrixPi L M v) :=
    hmem1.integrable_mul hmem2
  have hfd : ∀ H X, fderiv ℝ T X H = T H := fun H X ↦ by
    have h := ((T.restrictScalars ℝ).hasFDerivAt (x := X)).fderiv
    exact congrArg (fun φ : _ →L[ℝ] ℂ ↦ φ H) h
  have hd1 : Integrable (fun X ↦ fderiv ℝ T X (Pi.single k (Matrix.single a b 1)))
      (complexGaussianMatrixPi L M v) := by
    simp_rw [hfd]; exact integrable_const _
  have hdI : Integrable (fun X ↦
      fderiv ℝ T X (Complex.I • Pi.single k (Matrix.single a b 1)))
      (complexGaussianMatrixPi L M v) := by
    simp_rw [hfd]; exact integrable_const _
  have hibp := integral_star_mul_eq_mul_integral_wirtingerDeriv_complexGaussianMatrixPi L M v
    hT_diff k a b hzf hd1 hdI
  have hw : ∀ X, TauCeti.wirtingerDeriv T X (Pi.single k (Matrix.single a b 1)) =
      ((Pi.single k (Matrix.single a b (1 : ℂ)) :
        ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ) l c d) := fun X ↦ by
    rw [T.differentiableAt.wirtingerDeriv_eq_fderiv, T.hasFDerivAt.fderiv]
    rfl
  have hT_eq : ∀ X, T X = X l c d := fun _ ↦ rfl
  simp_rw [hT_eq] at hibp
  have hv_eq : ((v k : ℝ) : ℂ) = ((M k : ℝ)⁻¹ : ℂ) := by
    dsimp only [v]; exact Complex.ofReal_inv _
  rw [integral_congr_ae (Filter.Eventually.of_forall fun X ↦ hw X), integral_const,
    MeasureTheory.probReal_univ, one_smul, ← stochGaussianMeasure_def L M, hv_eq] at hibp
  exact hibp

private lemma trace_self_mul_conjTranspose_im_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℂ) : (B * Bᴴ).trace.im = 0 := by
  have h : star (B * Bᴴ).trace = (B * Bᴴ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have him := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma integral_crossFactor_trace {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [Fintype ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) (k l : Fin K) :
    ∫ X, ((A k * X k * Atilde k)ᴴ * (A l * X l * Atilde l)).trace ∂stochGaussianMeasure L M =
      if k = l then
        ((M k : ℝ)⁻¹ : ℂ) * (A k * (A k)ᴴ).trace * ((Atilde k)ᴴ * Atilde k).trace
      else 0 := by
  classical
  let μ := stochGaussianMeasure L M
  let P := (A k)ᴴ * A l
  let Q := Atilde l * (Atilde k)ᴴ
  have htr : ∀ X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ,
      ((A k * X k * Atilde k)ᴴ * (A l * X l * Atilde l)).trace =
        ∑ b : Fin (M k), ∑ d : Fin (M l), ∑ c : Fin (L l), ∑ a : Fin (L k),
          (P a c * Q d b) * (star (X k a b) * X l c d) := fun X ↦ by
    have hcyc : ((A k * X k * Atilde k)ᴴ * (A l * X l * Atilde l)).trace =
        ((X k)ᴴ * P * X l * Q).trace := by
      calc ((A k * X k * Atilde k)ᴴ * (A l * X l * Atilde l)).trace
          = ((Atilde k)ᴴ * ((X k)ᴴ * P * X l * Atilde l)).trace := by
            simp only [P, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = ((X k)ᴴ * P * X l * Atilde l * (Atilde k)ᴴ).trace := Matrix.trace_mul_comm _ _
        _ = ((X k)ᴴ * P * X l * Q).trace := by simp only [Q, Matrix.mul_assoc]
    rw [hcyc, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hterm : ∀ b d c a, Integrable (fun X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ ↦
      (P a c * Q d b) * (star (X k a b) * X l c d)) μ := fun b d c a ↦ by
    have h1 : MemLp (fun X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ ↦ X k a b) 2 μ := by
      dsimp only [μ]; rw [stochGaussianMeasure_def]
      exact memLp_apply_complexGaussianMatrixPi L M _ k a b 2 (by simp)
    have h2 : MemLp (fun X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ ↦ X l c d) 2 μ := by
      dsimp only [μ]; rw [stochGaussianMeasure_def]
      exact memLp_apply_complexGaussianMatrixPi L M _ l c d 2 (by simp)
    exact (h1.star.integrable_mul h2).const_mul _
  simp_rw [htr]
  rw [integral_finset_sum_fun Finset.univ fun b _ ↦
    integrable_finset_sum_fun Finset.univ fun d _ ↦
      integrable_finset_sum_fun Finset.univ fun c _ ↦
        integrable_finset_sum_fun Finset.univ fun a _ ↦ hterm b d c a]
  by_cases hkl : k = l
  · subst hkl
    rw [Matrix.trace_mul_comm (A k) (A k)ᴴ, Matrix.trace_mul_comm (Atilde k)ᴴ (Atilde k)]
    simp only [↓reduceIte]
    have hsum : ∑ b : Fin (M k), ∫ X, ∑ d : Fin (M k), ∑ c : Fin (L k), ∑ a : Fin (L k),
        (P a c * Q d b) * (star (X k a b) * X k c d) ∂μ =
        ∑ b : Fin (M k), ∑ c : Fin (L k), ((M k : ℝ)⁻¹ : ℂ) * P c c * Q b b := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_finset_sum_fun Finset.univ fun d _ ↦
        integrable_finset_sum_fun Finset.univ fun c _ ↦
          integrable_finset_sum_fun Finset.univ fun a _ ↦ hterm b d c a]
      rw [Finset.sum_eq_single b]
      · rw [integral_finset_sum_fun Finset.univ fun c _ ↦
          integrable_finset_sum_fun Finset.univ fun a _ ↦ hterm b b c a]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [integral_finset_sum_fun Finset.univ fun a _ ↦ hterm b b c a, Finset.sum_eq_single c]
        · rw [integral_const_mul, integral_star_mul_apply_stochGaussianMeasure]
          simp [Pi.single_eq_same]
          ring
        · intro a _ hac
          rw [integral_const_mul, integral_star_mul_apply_stochGaussianMeasure]
          simp [Pi.single_eq_same, hac]
        · intro hc; exact (hc (Finset.mem_univ c)).elim
      · intro d _ hdb
        rw [integral_finset_sum_fun Finset.univ fun c _ ↦
          integrable_finset_sum_fun Finset.univ fun a _ ↦ hterm b d c a]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [integral_finset_sum_fun Finset.univ fun a _ ↦ hterm b d c a]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [integral_const_mul, integral_star_mul_apply_stochGaussianMeasure]
        simp [Pi.single_eq_same, hdb.symm]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    rw [hsum]
    simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum, Finset.sum_mul, P, Q]
  · simp only [hkl, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [integral_finset_sum_fun Finset.univ fun d _ ↦
      integrable_finset_sum_fun Finset.univ fun c _ ↦
        integrable_finset_sum_fun Finset.univ fun a _ ↦ hterm b d c a]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [integral_finset_sum_fun Finset.univ fun c _ ↦
      integrable_finset_sum_fun Finset.univ fun a _ ↦ hterm b d c a]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [integral_finset_sum_fun Finset.univ fun a _ ↦ hterm b d c a]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [integral_const_mul, integral_star_mul_apply_stochGaussianMeasure,
      Pi.single_eq_of_ne (Ne.symm hkl)]
    simp

private lemma integrable_crossFactor_trace {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [Fintype ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) (k l : Fin K) :
    Integrable (fun X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ ↦
      ((A k * X k * Atilde k)ᴴ * (A l * X l * Atilde l)).trace) (stochGaussianMeasure L M) := by
  let μ := stochGaussianMeasure L M
  have hfun : (fun X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ ↦
      ((A k * X k * Atilde k)ᴴ * (A l * X l * Atilde l)).trace) =
      fun X ↦ ∑ j : ιt, ∑ i : ιr,
        star ((A k * X k * Atilde k) i j) * (A l * X l * Atilde l) i j := by
    funext X
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hfac : ∀ m (B : ∀ k', Matrix ιr (Fin (L k')) ℂ) (C : ∀ k', Matrix (Fin (M k')) ιt ℂ)
      (i : ιr) (j : ιt),
      MemLp (fun X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ ↦ (B m * X m * C m) i j) 2 μ :=
    fun m B C i j ↦ by
      have hsub : (fun X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ ↦ (B m * X m * C m) i j) =
          fun X ↦ ∑ t : Fin (L m), ∑ s : Fin (M m), B m i t * X m t s * C m s j := by
        funext X
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hsub]
      refine memLp_finset_sum_fun Finset.univ fun t _ ↦
        memLp_finset_sum_fun Finset.univ fun s _ ↦ ?_
      have hx := memLp_apply_complexGaussianMatrixPi L M
        (fun k' ↦ ⟨(M k' : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _)⟩) m t s 2 (by simp)
      rw [← stochGaussianMeasure_def L M] at hx
      exact (hx.const_mul (B m i t)).mul_const (C m s j)
  rw [hfun]
  exact integrable_finset_sum_fun Finset.univ fun j _ ↦
    integrable_finset_sum_fun Finset.univ fun i _ ↦
      (hfac k A Atilde i j).star.integrable_mul (hfac l A Atilde i j)

/-- Exact second moment of the squared Frobenius norm `𝔼[frobSq (sumFactorMatrix A X Atilde)]`. -/
theorem integral_frobSq_sumFactorMatrix {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [Fintype ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) :
    ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂stochGaussianMeasure L M =
      ∑ k : Fin K, (M k : ℝ)⁻¹ * (A k * (A k)ᴴ).trace.re * ((Atilde k)ᴴ * Atilde k).trace.re := by
  let μ := stochGaussianMeasure L M
  have htr_eq : ∀ X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ,
      ((sumFactorMatrix A X Atilde)ᴴ * sumFactorMatrix A X Atilde).trace =
        ∑ k : Fin K, ∑ l : Fin K, ((A k * X k * Atilde k)ᴴ * (A l * X l * Atilde l)).trace :=
    fun X ↦ by
      rw [sumFactorMatrix_def, Matrix.conjTranspose_sum, Matrix.sum_mul]
      simp_rw [Matrix.mul_sum, Matrix.trace_sum]
  have htr_int : Integrable (fun X ↦
      ((sumFactorMatrix A X Atilde)ᴴ * sumFactorMatrix A X Atilde).trace) μ := by
    simp_rw [htr_eq]
    exact integrable_finset_sum_fun Finset.univ fun k _ ↦
      integrable_finset_sum_fun Finset.univ fun l _ ↦ integrable_crossFactor_trace A Atilde k l
  have hre : ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂μ =
      (∫ X, ((sumFactorMatrix A X Atilde)ᴴ * sumFactorMatrix A X Atilde).trace ∂μ).re := by
    simpa [frobSq_def, Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm htr_int
  have hc_int : ∫ X, ((sumFactorMatrix A X Atilde)ᴴ * sumFactorMatrix A X Atilde).trace ∂μ =
      ∑ k : Fin K, ((M k : ℝ)⁻¹ : ℂ) * (A k * (A k)ᴴ).trace * ((Atilde k)ᴴ * Atilde k).trace := by
    simp_rw [htr_eq]
    rw [integral_finset_sum_fun Finset.univ fun k _ ↦
      integrable_finset_sum_fun Finset.univ fun l _ ↦ integrable_crossFactor_trace A Atilde k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finset_sum_fun Finset.univ fun l _ ↦ integrable_crossFactor_trace A Atilde k l]
    simp_rw [integral_crossFactor_trace A Atilde k]
    simp
  rw [hre, hc_int, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (((M k : ℝ)⁻¹ : ℂ) * (A k * (A k)ᴴ).trace).re =
      (M k : ℝ)⁻¹ * (A k * (A k)ᴴ).trace.re := by
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
  have h2 : (((M k : ℝ)⁻¹ : ℂ) * (A k * (A k)ᴴ).trace).im = 0 := by
    simp [Complex.mul_im, trace_self_mul_conjTranspose_im_eq_zero]
  rw [Complex.mul_re, h1, h2, zero_mul, sub_zero]

/-- Operator-norm upper bound on `𝔼[frobSq (sumFactorMatrix A X Atilde)]`. -/
theorem integral_frobSq_sumFactorMatrix_le {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) :
    ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂stochGaussianMeasure L M ≤
      (Fintype.card ιr : ℝ) * ∑ k : Fin K,
        ((Fintype.card ιt : ℝ) / (M k : ℝ)) *
          ‖A k * (A k)ᴴ‖ * ‖(Atilde k)ᴴ * Atilde k‖ := by
  rw [integral_frobSq_sumFactorMatrix, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have htrA : 0 ≤ (A k * (A k)ᴴ).trace.re := by
    simpa [Matrix.conjTranspose_conjTranspose] using
      Matrix.re_trace_conjTranspose_mul_self_nonneg (A k)ᴴ
  have htrAt : 0 ≤ ((Atilde k)ᴴ * Atilde k).trace.re :=
    Matrix.re_trace_conjTranspose_mul_self_nonneg (Atilde k)
  have hbdA : (A k * (A k)ᴴ).trace.re ≤ (Fintype.card ιr : ℝ) * ‖A k * (A k)ᴴ‖ :=
    (Complex.re_le_norm _).trans (Matrix.norm_trace_le_card_mul_l2_opNorm _)
  have hbdAt : ((Atilde k)ᴴ * Atilde k).trace.re ≤
      (Fintype.card ιt : ℝ) * ‖(Atilde k)ᴴ * Atilde k‖ :=
    (Complex.re_le_norm _).trans (Matrix.norm_trace_le_card_mul_l2_opNorm _)
  calc (M k : ℝ)⁻¹ * (A k * (A k)ᴴ).trace.re * ((Atilde k)ᴴ * Atilde k).trace.re
      ≤ (M k : ℝ)⁻¹ * ((Fintype.card ιr : ℝ) * ‖A k * (A k)ᴴ‖) *
          ((Fintype.card ιt : ℝ) * ‖(Atilde k)ᴴ * Atilde k‖) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hbdA (inv_nonneg.mpr (Nat.cast_nonneg _)))
          hbdAt htrAt (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
    _ = (Fintype.card ιr : ℝ) * (((Fintype.card ιt : ℝ) / (M k : ℝ)) *
          ‖A k * (A k)ᴴ‖ * ‖(Atilde k)ᴴ * Atilde k‖) := by
        rw [div_eq_mul_inv]; ring

end

end Papers.arxiv_2607_17877

end
