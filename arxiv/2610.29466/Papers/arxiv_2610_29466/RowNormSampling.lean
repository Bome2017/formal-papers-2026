module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neophytos Charalambides, Mert Pilanci,
   Alfred O. Hero, "Approximate Matrix Multiplication through Joint Leverage Score Sampling",
   arXiv:2610.29466 (v1), https://arxiv.org/abs/2610.29466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.LeverageScoreSampling
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Row-Norm Subsampling Approximate Matrix Multiplication (`CR-MM`)

This module formalizes, under standard Lean axioms, the `CR-MM` (`BasicMatrixMultiplication`)
row-pair subsampling estimator and its unbiasedness, variance-minimizing optimality, and
multiplicative Frobenius-norm concentration tail bound from Section 2.1 of
Charalambides, Pilanci, and Hero (`arXiv:2610.29466v1`).

## Main declarations

- `Papers.arxiv_2610_29466.frobeniusNormSq`,
  `Papers.arxiv_2610_29466.frobeniusNormSq_eq_frobenius_norm_sq`: squared Frobenius norm and its
  bridge to `Matrix.Norms.Frobenius`.
- `Papers.arxiv_2610_29466.rowNormSq`, `Papers.arxiv_2610_29466.rowNormProdSum`,
  `Papers.arxiv_2610_29466.crPMF`, `Papers.arxiv_2610_29466.crProductMeasure`,
  `Papers.arxiv_2610_29466.crEstimator`: `CR-MM` row-norm product distribution and
  row-subsampling estimator built on `Matrix.rowSubsampleSketch`.
- `Papers.arxiv_2610_29466.thm_CR_unbiased`, `Papers.arxiv_2610_29466.thm_CR_var_min`,
  `Papers.arxiv_2610_29466.thm_CR_tail`, `Papers.arxiv_2610_29466.thm_CR_tail_sqrt`,
  `Papers.arxiv_2610_29466.thm_CR_tail_frobenius`: unbiasedness, variance optimality, and
  multiplicative Frobenius-norm tail bounds.

## Source correspondence

- `latex_version.tex`, Section 2.1 (`\eqref{CR_eq}`, `\eqref{eq_min_var_CR}`,
  `\eqref{CR_mult_error}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_29466

open Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### 1. Frobenius Norm Squared and Bridge -/

section FrobeniusNormSq

/-- The squared Frobenius norm `∑ i, ∑ j, A i j ^ 2` of a real matrix `A : Matrix m n ℝ`. -/
def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, A i j ^ 2

/-- Definitional expansion of `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNormSq A = ∑ i : m, ∑ j : n, A i j ^ 2 := by rfl

/-- `frobeniusNormSq` is unconditionally nonnegative. -/
theorem frobeniusNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem frobeniusNormSq_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobeniusNormSq (0 : Matrix m n ℝ) = 0 := by
  simp [frobeniusNormSq]

@[simp, grind =]
theorem frobeniusNormSq_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNormSq Aᵀ = frobeniusNormSq A := by
  simp only [frobeniusNormSq, transpose_apply]
  exact Finset.sum_comm

/-- `frobeniusNormSq A` vanishes if and only if `A = 0`. -/
@[simp, grind =]
theorem frobeniusNormSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNormSq A = 0 ↔ A = 0 := by
  rw [frobeniusNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j))]
  simp only [Finset.mem_univ, forall_true_left]
  constructor
  · intro h
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (A i j))).mp (h i) j
      (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · rintro rfl i
    simp

/-- `frobeniusNormSq A` equals `(Aᵀ * A).trace`. -/
theorem frobeniusNormSq_eq_trace_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : frobeniusNormSq A = (Aᵀ * A).trace := by
  rw [frobeniusNormSq_def, trace]
  calc
    ∑ i : m, ∑ j : n, A i j ^ 2
        = ∑ j : n, ∑ i : m, A i j ^ 2 := Finset.sum_comm
    _ = ∑ j : n, (Aᵀ * A) j j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [transpose_apply, sq]

/-- `frobeniusNormSq A` equals `(A * Aᵀ).trace`. -/
theorem frobeniusNormSq_eq_trace_mul_transpose_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : frobeniusNormSq A = (A * Aᵀ).trace := by
  rw [← frobeniusNormSq_transpose, frobeniusNormSq_eq_trace_transpose_mul_self,
    transpose_transpose]

end FrobeniusNormSq

section FrobeniusBridge

open scoped Matrix.Norms.Frobenius

/-- Bridge equating `frobeniusNormSq A` with `‖A‖ ^ 2` under `Matrix.Norms.Frobenius`. -/
theorem frobeniusNormSq_eq_frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : frobeniusNormSq A = ‖A‖ ^ 2 := by
  rw [frobeniusNormSq_def, frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp

/-- Bridge equating `√(frobeniusNormSq A)` with `‖A‖` under `Matrix.Norms.Frobenius`. -/
theorem sqrt_frobeniusNormSq_eq_frobenius_norm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : Real.sqrt (frobeniusNormSq A) = ‖A‖ := by
  rw [frobeniusNormSq_eq_frobenius_norm_sq, Real.sqrt_sq (norm_nonneg A)]

end FrobeniusBridge

/-! ### 2. CR-MM Sampling Distribution, Estimator, and `thm_CR` -/

open scoped Matrix.Norms.L2Operator

section CRDefinitions

/-- Squared Euclidean norm `∑ j, v j ^ 2` of a vector `v : Fin d → ℝ`. -/
def rowNormSq {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ j : Fin d, v j ^ 2

/-- Definitional expansion of `rowNormSq`. -/
theorem rowNormSq_def {d : ℕ} (v : Fin d → ℝ) :
    rowNormSq v = ∑ j : Fin d, v j ^ 2 := by rfl

/-- `rowNormSq` is unconditionally nonnegative. -/
theorem rowNormSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ rowNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem rowNormSq_zero {d : ℕ} : rowNormSq (0 : Fin d → ℝ) = 0 := by
  simp [rowNormSq]

@[simp, grind =]
theorem rowNormSq_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) :
    rowNormSq (c • v) = c ^ 2 * rowNormSq v := by
  simp only [rowNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- `rowNormSq v` vanishes if and only if `v = 0`. -/
@[simp, grind =]
theorem rowNormSq_eq_zero_iff {d : ℕ} (v : Fin d → ℝ) : rowNormSq v = 0 ↔ v = 0 := by
  rw [rowNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, funext_iff, Pi.zero_apply]

/-- Sum of row-norm products `φ = ∑ i, ‖A_{(i)}‖₂ * ‖B_{(i)}‖₂`. -/
def rowNormProdSum {N L M : ℕ} (A : Matrix (Fin N) (Fin L) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  ∑ i : Fin N, Real.sqrt (rowNormSq (A i)) * Real.sqrt (rowNormSq (B i))

/-- Definitional expansion of `rowNormProdSum`. -/
theorem rowNormProdSum_def {N L M : ℕ} (A : Matrix (Fin N) (Fin L) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) :
    rowNormProdSum A B =
      ∑ i : Fin N, Real.sqrt (rowNormSq (A i)) * Real.sqrt (rowNormSq (B i)) := by rfl

/-- `rowNormProdSum` is unconditionally nonnegative. -/
theorem rowNormProdSum_nonneg {N L M : ℕ} (A : Matrix (Fin N) (Fin L) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) : 0 ≤ rowNormProdSum A B :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

@[simp, grind =]
theorem rowNormProdSum_zero_left {N L M : ℕ} (B : Matrix (Fin N) (Fin M) ℝ) :
    rowNormProdSum (0 : Matrix (Fin N) (Fin L) ℝ) B = 0 := by
  rw [rowNormProdSum_def]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [show (0 : Matrix (Fin N) (Fin L) ℝ) i = 0 from rfl, rowNormSq_zero, Real.sqrt_zero,
      zero_mul]

@[simp, grind =]
theorem rowNormProdSum_zero_right {N L M : ℕ} (A : Matrix (Fin N) (Fin L) ℝ) :
    rowNormProdSum A (0 : Matrix (Fin N) (Fin M) ℝ) = 0 := by
  rw [rowNormProdSum_def]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [show (0 : Matrix (Fin N) (Fin M) ℝ) i = 0 from rfl, rowNormSq_zero, Real.sqrt_zero,
      mul_zero]

/-- For `B = A`, `rowNormProdSum A A` equals `frobeniusNormSq A`. -/
@[simp, grind =]
theorem rowNormProdSum_self {N L : ℕ} (A : Matrix (Fin N) (Fin L) ℝ) :
    rowNormProdSum A A = frobeniusNormSq A := by
  simp only [rowNormProdSum, frobeniusNormSq, rowNormSq, Real.mul_self_sqrt
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Cauchy–Schwarz bound: `rowNormProdSum A B ^ 2 ≤ frobeniusNormSq A * frobeniusNormSq B`. -/
theorem rowNormProdSum_sq_le {N L M : ℕ} (A : Matrix (Fin N) (Fin L) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) :
    rowNormProdSum A B ^ 2 ≤ frobeniusNormSq A * frobeniusNormSq B := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun i ↦ Real.sqrt (rowNormSq (A i))) (fun i ↦ Real.sqrt (rowNormSq (B i)))
  have hA : ∑ i : Fin N, Real.sqrt (rowNormSq (A i)) ^ 2 = frobeniusNormSq A := by
    simp_rw [Real.sq_sqrt (rowNormSq_nonneg _)]
    rfl
  have hB : ∑ i : Fin N, Real.sqrt (rowNormSq (B i)) ^ 2 = frobeniusNormSq B := by
    simp_rw [Real.sq_sqrt (rowNormSq_nonneg _)]
    rfl
  rwa [hA, hB] at hcs

/-- The `CR-MM` row-pair sampling probability mass function
`p_i = ‖A_{(i)}‖₂ * ‖B_{(i)}‖₂ / φ` on `Fin N`. -/
def crPMF {N L M : ℕ} {A : Matrix (Fin N) (Fin L) ℝ} {B : Matrix (Fin N) (Fin M) ℝ}
    (hφ : 0 < rowNormProdSum A B) : PMF (Fin N) :=
  PMF.ofFintype
    (fun i : Fin N ↦
      ENNReal.ofReal
        (Real.sqrt (rowNormSq (A i)) * Real.sqrt (rowNormSq (B i)) / rowNormProdSum A B))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
        div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hφ.le),
        ← Finset.sum_div, ← rowNormProdSum_def, div_self hφ.ne', ENNReal.ofReal_one])

@[simp, grind =]
theorem crPMF_apply {N L M : ℕ} {A : Matrix (Fin N) (Fin L) ℝ} {B : Matrix (Fin N) (Fin M) ℝ}
    (hφ : 0 < rowNormProdSum A B) (i : Fin N) :
    crPMF hφ i =
      ENNReal.ofReal
        (Real.sqrt (rowNormSq (A i)) * Real.sqrt (rowNormSq (B i)) / rowNormProdSum A B) := by
  simp [crPMF]

/-- Real-valued probability `p_i` under `crPMF`. -/
theorem crPMF_toReal {N L M : ℕ} {A : Matrix (Fin N) (Fin L) ℝ} {B : Matrix (Fin N) (Fin M) ℝ}
    (hφ : 0 < rowNormProdSum A B) (i : Fin N) :
    (crPMF hφ i).toReal =
      Real.sqrt (rowNormSq (A i)) * Real.sqrt (rowNormSq (B i)) / rowNormProdSum A B := by
  rw [crPMF_apply, ENNReal.toReal_ofReal
    (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hφ.le)]

/-- Every index `i` whose rows `A i` and `B i` are both nonzero receives strictly positive
probability under `crPMF`. -/
theorem crPMF_pos_of_ne_zero {N L M : ℕ} {A : Matrix (Fin N) (Fin L) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} (hφ : 0 < rowNormProdSum A B) (i : Fin N)
    (hAi : A i ≠ 0) (hBi : B i ≠ 0) : 0 < (crPMF hφ i).toReal := by
  rw [crPMF_toReal]
  have hApos : 0 < rowNormSq (A i) :=
    lt_of_le_of_ne (rowNormSq_nonneg _) (Ne.symm (mt (rowNormSq_eq_zero_iff (A i)).mp hAi))
  have hBpos : 0 < rowNormSq (B i) :=
    lt_of_le_of_ne (rowNormSq_nonneg _) (Ne.symm (mt (rowNormSq_eq_zero_iff (B i)).mp hBi))
  exact div_pos (mul_pos (Real.sqrt_pos.mpr hApos) (Real.sqrt_pos.mpr hBpos)) hφ

/-- The i.i.d. product probability measure on `Fin r → Fin N` with marginal `crPMF hφ`. -/
def crProductMeasure {N L M : ℕ} (A : Matrix (Fin N) (Fin L) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (hφ : 0 < rowNormProdSum A B) (r : ℕ) :
    Measure (Fin r → Fin N) :=
  Measure.pi fun _ : Fin r ↦ (crPMF hφ).toMeasure

/-- Definitional expansion of `crProductMeasure`. -/
theorem crProductMeasure_def {N L M : ℕ} (A : Matrix (Fin N) (Fin L) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (hφ : 0 < rowNormProdSum A B) (r : ℕ) :
    crProductMeasure A B hφ r = Measure.pi fun _ : Fin r ↦ (crPMF hφ).toMeasure := by rfl

/-- `crProductMeasure` is a probability measure. -/
instance crProductMeasure_isProbabilityMeasure {N L M : ℕ} (A : Matrix (Fin N) (Fin L) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (hφ : 0 < rowNormProdSum A B) (r : ℕ) :
    IsProbabilityMeasure (crProductMeasure A B hφ r) := by
  rw [crProductMeasure_def]
  infer_instance

/-- The `CR-MM` approximate matrix multiplication estimator
`(rowSubsampleSketch p idx * A)ᵀ * (rowSubsampleSketch p idx * B)`. -/
def crEstimator {N L M r : ℕ} (A : Matrix (Fin N) (Fin L) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (p : Fin N → ℝ) (idx : Fin r → Fin N) :
    Matrix (Fin L) (Fin M) ℝ :=
  (rowSubsampleSketch (𝕜 := ℝ) p idx * A)ᵀ * (rowSubsampleSketch (𝕜 := ℝ) p idx * B)

/-- Definitional expansion of `crEstimator`. -/
theorem crEstimator_def {N L M r : ℕ} (A : Matrix (Fin N) (Fin L) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (p : Fin N → ℝ) (idx : Fin r → Fin N) :
    crEstimator A B p idx =
      (rowSubsampleSketch (𝕜 := ℝ) p idx * A)ᵀ * (rowSubsampleSketch (𝕜 := ℝ) p idx * B) := by rfl

/-- Rank-one outer-product sum expansion of `crEstimator` when `0 ≤ p i` for all `i`. -/
theorem crEstimator_eq_sum {N L M r : ℕ} (A : Matrix (Fin N) (Fin L) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i) (idx : Fin r → Fin N) :
    crEstimator A B p idx =
      ∑ t : Fin r, (((r : ℝ) * p (idx t))⁻¹ : ℝ) • Matrix.vecMulVec (A (idx t)) (B (idx t)) := by
  ext a b
  have hmA (t : Fin r) : (rowSubsampleSketch (𝕜 := ℝ) p idx * A) t a =
      (1 / Real.sqrt ((r : ℝ) * p (idx t))) * A (idx t) a := by
    simp [Matrix.mul_apply, rowSubsampleSketch_apply]
  have hmB (t : Fin r) : (rowSubsampleSketch (𝕜 := ℝ) p idx * B) t b =
      (1 / Real.sqrt ((r : ℝ) * p (idx t))) * B (idx t) b := by
    simp [Matrix.mul_apply, rowSubsampleSketch_apply]
  rw [crEstimator_def, Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.transpose_apply, hmA, hmB, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have hsq : (1 / Real.sqrt ((r : ℝ) * p (idx t))) ^ 2 = ((r : ℝ) * p (idx t))⁻¹ := by
    rw [one_div, inv_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg r) (hp (idx t)))]
  calc
    (1 / Real.sqrt ((r : ℝ) * p (idx t))) * A (idx t) a *
        ((1 / Real.sqrt ((r : ℝ) * p (idx t))) * B (idx t) b)
        = (1 / Real.sqrt ((r : ℝ) * p (idx t))) ^ 2 * (A (idx t) a * B (idx t) b) := by ring
    _ = ((r : ℝ) * p (idx t))⁻¹ * (A (idx t) a * B (idx t) b) := by rw [hsq]

end CRDefinitions

section ThmCR

/-- General unbiasedness of `crEstimator` under any row-sampling PMF `q` assigning positive mass to
every row pair `(A_{(i)}, B_{(i)})` with `A_{(i)} ≠ 0` and `B_{(i)} ≠ 0`. -/
theorem crEstimator_integral_eq_of_pos {N L M r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin N) (Fin L) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    {q : PMF (Fin N)} (hq : ∀ i, A i ≠ 0 → B i ≠ 0 → 0 < (q i).toReal) :
    ∫ ω, crEstimator A B (fun i ↦ (q i).toReal) ω
        ∂(Measure.pi fun _ : Fin r ↦ q.toMeasure) =
      Aᵀ * B := by
  let q_real : Fin N → ℝ := fun i ↦ (q i).toReal
  let μ_q : Measure (Fin r → Fin N) := Measure.pi fun _ : Fin r ↦ q.toMeasure
  have hq_nn : ∀ i, 0 ≤ q_real i := fun _ ↦ ENNReal.toReal_nonneg
  let g : Fin N → Matrix (Fin L) (Fin M) ℝ := fun i ↦
    (((r : ℝ) * q_real i)⁻¹ : ℝ) • Matrix.vecMulVec (A i) (B i)
  have hcr : ∀ ω, crEstimator A B q_real ω = ∑ t : Fin r, g (ω t) :=
    fun ω ↦ crEstimator_eq_sum A B hq_nn ω
  have hcr_fn : (fun ω ↦ crEstimator A B q_real ω) = fun ω ↦ ∑ t : Fin r, g (ω t) :=
    funext hcr
  rw [hcr_fn, integral_finsetSum _ fun t _ ↦ Integrable.of_finite]
  have hsingle (t : Fin r) : ∫ ω, g (ω t) ∂μ_q = (r : ℝ)⁻¹ • (Aᵀ * B) := by
    have hmp := measurePreserving_eval (fun _ : Fin r ↦ q.toMeasure) t
    rw [show ∫ ω, g (ω t) ∂μ_q = ∫ i, g i ∂q.toMeasure by
      rw [← hmp.map_eq]
      exact (integral_map (measurable_pi_apply t).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable).symm,
      PMF.integral_eq_sum]
    have hterm (i : Fin N) :
        q_real i • g i = (r : ℝ)⁻¹ • Matrix.vecMulVec (A i) (B i) := by
      by_cases hAi : A i = 0
      · ext a b
        simp [g, hAi]
      · by_cases hBi : B i = 0
        · ext a b
          simp [g, hBi]
        · have hqi : q_real i ≠ 0 := (hq i hAi hBi).ne'
          simp only [g, q_real, smul_smul, mul_inv]
          congr 1
          rw [mul_comm ((r : ℝ)⁻¹), ← mul_assoc, mul_inv_cancel₀ hqi, one_mul]
    have hsum_fn : (fun i : Fin N ↦ (q i).toReal • g i) =
        fun i : Fin N ↦ (r : ℝ)⁻¹ • Matrix.vecMulVec (A i) (B i) :=
      funext fun i ↦ hterm i
    rw [hsum_fn, ← Finset.smul_sum]
    congr 1
    ext a b
    rw [Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.vecMulVec_apply, Matrix.transpose_apply]
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hsingle_fn : (fun t : Fin r ↦ ∫ ω, g (ω t) ∂μ_q) = fun _ ↦ (r : ℝ)⁻¹ • (Aᵀ * B) :=
    funext hsingle
  rw [hsingle_fn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hr0, one_smul]

/-- **Unbiasedness of `CR-MM`**: for `r > 0` and `0 < rowNormProdSum A B`, the expectation of
`crEstimator A B p ω` under `crProductMeasure A B hφ r` equals `Aᵀ * B`. -/
theorem thm_CR_unbiased {N L M r : ℕ} (hr : 0 < r) (A : Matrix (Fin N) (Fin L) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (hφ : 0 < rowNormProdSum A B) :
    let p : Fin N → ℝ := fun i ↦ (crPMF hφ i).toReal
    ∫ ω, crEstimator A B p ω ∂(crProductMeasure A B hφ r) = Aᵀ * B := by
  intro p
  exact crEstimator_integral_eq_of_pos hr A B (crPMF_pos_of_ne_zero hφ)

private lemma crEstimator_expected_frobeniusNormSq_err {N L M r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin N) (Fin L) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    {q : PMF (Fin N)} (hq : ∀ i, A i ≠ 0 → B i ≠ 0 → 0 < (q i).toReal) :
    ∫ ω, frobeniusNormSq (Aᵀ * B - crEstimator A B (fun i ↦ (q i).toReal) ω)
        ∂(Measure.pi fun _ : Fin r ↦ q.toMeasure) =
      (r : ℝ)⁻¹ *
        ((∑ i : Fin N,
          if (q i).toReal = 0 then 0 else rowNormSq (A i) * rowNormSq (B i) / (q i).toReal) -
          frobeniusNormSq (Aᵀ * B)) := by
  let q_real : Fin N → ℝ := fun i ↦ (q i).toReal
  let μ_q : Measure (Fin r → Fin N) := Measure.pi fun _ : Fin r ↦ q.toMeasure
  have hq_nn : ∀ i, 0 ≤ q_real i := fun _ ↦ ENNReal.toReal_nonneg
  have h_eq : ∀ ω : Fin r → Fin N,
      frobeniusNormSq (Aᵀ * B - crEstimator A B q_real ω) =
        ∑ a : Fin L, ∑ b : Fin M, (Aᵀ * B - crEstimator A B q_real ω) a b ^ 2 :=
    fun ω ↦ frobeniusNormSq_def _
  have h_eq_fn : (fun ω : Fin r → Fin N ↦ frobeniusNormSq (Aᵀ * B - crEstimator A B q_real ω)) =
      fun ω ↦ ∑ a : Fin L, ∑ b : Fin M, (Aᵀ * B - crEstimator A B q_real ω) a b ^ 2 :=
    funext h_eq
  rw [h_eq_fn, integral_finsetSum _ fun a _ ↦ Integrable.of_finite]
  have hinner_fn :
      (fun a : Fin L ↦ ∫ ω, ∑ b : Fin M, (Aᵀ * B - crEstimator A B q_real ω) a b ^ 2 ∂μ_q) =
        fun a : Fin L ↦ ∑ b : Fin M, ∫ ω, (Aᵀ * B - crEstimator A B q_real ω) a b ^ 2 ∂μ_q :=
    funext fun a ↦ integral_finsetSum _ fun b _ ↦ Integrable.of_finite
  rw [hinner_fn]
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hentry (a : Fin L) (b : Fin M) :
      ∫ ω, (Aᵀ * B - crEstimator A B q_real ω) a b ^ 2 ∂μ_q =
        (r : ℝ)⁻¹ *
          ((∑ i : Fin N,
            if q_real i = 0 then 0 else (A i a * B i b) ^ 2 / q_real i) -
            (Aᵀ * B) a b ^ 2) := by
    let Z : Fin N → ℝ := fun i ↦ (q_real i)⁻¹ * (A i a * B i b)
    let m : ℝ := (Aᵀ * B) a b
    let W : Fin r → (Fin r → Fin N) → ℝ := fun t ω ↦ Z (ω t) - m
    have hZ_mean (t : Fin r) : ∫ ω, Z (ω t) ∂μ_q = m := by
      have hmp := measurePreserving_eval (fun _ : Fin r ↦ q.toMeasure) t
      rw [show ∫ ω, Z (ω t) ∂μ_q = ∫ i, Z i ∂q.toMeasure by
        rw [← hmp.map_eq]
        exact (integral_map (measurable_pi_apply t).aemeasurable
          (measurable_of_finite Z).aestronglyMeasurable).symm,
        PMF.integral_eq_sum]
      simp only [smul_eq_mul, m, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : q_real i = 0
      · have hzero : A i a * B i b = 0 := by
          by_contra hne
          have hAi : A i ≠ 0 := fun h ↦ hne (by simp [h])
          have hBi : B i ≠ 0 := fun h ↦ hne (by simp [h])
          exact absurd hi (hq i hAi hBi).ne'
        simp [Z, q_real, hi, hzero]
      · have hqi : (q i).toReal = q_real i := rfl
        rw [hqi]
        simp only [Z]
        rw [← mul_assoc, mul_inv_cancel₀ hi, one_mul]
    have hW_mean (t : Fin r) : ∫ ω, W t ω ∂μ_q = 0 := by
      have hW_fn : (fun ω ↦ W t ω) = fun ω ↦ Z (ω t) - m := rfl
      rw [hW_fn, integral_sub Integrable.of_finite (integrable_const m), hZ_mean,
        integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
    have hsq_eq (ω : Fin r → Fin N) :
        (Aᵀ * B - crEstimator A B q_real ω) a b ^ 2 =
          (r : ℝ)⁻¹ ^ 2 * ∑ t₁ : Fin r, ∑ t₂ : Fin r, W t₁ ω * W t₂ ω := by
      have hcr : crEstimator A B q_real ω a b = (r : ℝ)⁻¹ * ∑ t : Fin r, Z (ω t) := by
        rw [crEstimator_eq_sum A B hq_nn ω, Matrix.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Z, mul_inv]
        ring
      have hdiff : (Aᵀ * B - crEstimator A B q_real ω) a b =
          -(r : ℝ)⁻¹ * ∑ t : Fin r, W t ω := by
        rw [Matrix.sub_apply]
        change m - crEstimator A B q_real ω a b = -(r : ℝ)⁻¹ * ∑ t : Fin r, (Z (ω t) - m)
        rw [hcr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, neg_mul, neg_mul, sub_neg_eq_add, neg_add_eq_sub, ← mul_assoc,
          inv_mul_cancel₀ hr0, one_mul]
      rw [hdiff, mul_pow, neg_sq, sq (∑ t : Fin r, W t ω), Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
      exact Finset.mul_sum _ _ _
    simp_rw [hsq_eq]
    rw [integral_const_mul, integral_finsetSum _ fun t₁ _ ↦ Integrable.of_finite]
    have hW_indep : iIndepFun W μ_q :=
      (iIndepFun_pi (X := fun _ : Fin r ↦ (id : Fin N → Fin N))
        (fun _ ↦ aemeasurable_id)).comp
        (fun _ i ↦ Z i - m) (fun _ ↦ measurable_of_finite _)
    have hcross (t₁ t₂ : Fin r) (hne : t₁ ≠ t₂) :
        ∫ ω, W t₁ ω * W t₂ ω ∂μ_q = 0 := by
      have hind : IndepFun (W t₁) (W t₂) μ_q := hW_indep.indepFun hne
      rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
        Integrable.of_finite.aestronglyMeasurable
        Integrable.of_finite.aestronglyMeasurable,
        hW_mean t₁, hW_mean t₂, mul_zero]
    have hdiag (t : Fin r) :
        ∫ ω, W t ω * W t ω ∂μ_q =
          (∑ i : Fin N, if q_real i = 0 then 0 else (A i a * B i b) ^ 2 / q_real i) -
            m ^ 2 := by
      have hmp := measurePreserving_eval (fun _ : Fin r ↦ q.toMeasure) t
      have hsq_int : ∫ ω, Z (ω t) ^ 2 ∂μ_q =
          ∑ i : Fin N, if q_real i = 0 then 0 else (A i a * B i b) ^ 2 / q_real i := by
        rw [show ∫ ω, Z (ω t) ^ 2 ∂μ_q = ∫ i, Z i ^ 2 ∂q.toMeasure by
          rw [← hmp.map_eq]
          exact (integral_map (μ := μ_q) (measurable_pi_apply t).aemeasurable
            (measurable_of_finite (fun i : Fin N ↦ Z i ^ 2)).aestronglyMeasurable).symm,
          PMF.integral_eq_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [smul_eq_mul]
        by_cases hi : q_real i = 0
        · simp [q_real, hi]
        · have hqi : (q i).toReal = q_real i := rfl
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), hqi]
          simp only [Z]
          field_simp [hi]
      have hexp : ∀ ω : Fin r → Fin N,
          W t ω * W t ω = Z (ω t) ^ 2 - 2 * m * Z (ω t) + m ^ 2 := by
        intro ω
        simp only [W]
        ring
      have hexp_fn : (fun ω ↦ W t ω * W t ω) =
          fun ω ↦ (Z (ω t) ^ 2 - 2 * m * Z (ω t)) + m ^ 2 := funext hexp
      rw [hexp_fn, integral_add (f := fun ω : Fin r → Fin N ↦ Z (ω t) ^ 2 - 2 * m * Z (ω t))
          (g := fun _ : Fin r → Fin N ↦ m ^ 2) Integrable.of_finite (integrable_const _),
        integral_sub (f := fun ω : Fin r → Fin N ↦ Z (ω t) ^ 2)
          (g := fun ω : Fin r → Fin N ↦ 2 * m * Z (ω t))
          Integrable.of_finite Integrable.of_finite,
        integral_const_mul, hZ_mean t, hsq_int, integral_const, probReal_univ, smul_eq_mul,
        one_mul]
      ring
    have hsum_t (t₁ : Fin r) :
        (∫ ω, ∑ t₂ : Fin r, W t₁ ω * W t₂ ω ∂μ_q) =
          (∑ i : Fin N, if q_real i = 0 then 0 else (A i a * B i b) ^ 2 / q_real i) - m ^ 2 := by
      rw [integral_finsetSum _ fun t₂ _ ↦ Integrable.of_finite,
        Finset.sum_eq_single t₁ (fun t₂ _ hne ↦ hcross t₁ t₂ hne.symm)
          (fun h ↦ absurd (Finset.mem_univ t₁) h)]
      exact hdiag t₁
    have hsum_t_fn :
        (fun t₁ : Fin r ↦ ∫ ω, ∑ t₂ : Fin r, W t₁ ω * W t₂ ω ∂μ_q) =
          fun _ ↦ (∑ i : Fin N, if q_real i = 0 then 0 else (A i a * B i b) ^ 2 / q_real i) -
            m ^ 2 :=
      funext hsum_t
    rw [hsum_t_fn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sq, mul_assoc ((r : ℝ)⁻¹) ((r : ℝ)⁻¹), ← mul_assoc ((r : ℝ)⁻¹) (r : ℝ),
      inv_mul_cancel₀ hr0, one_mul, mul_comm ((r : ℝ)⁻¹)]
  have hentry_fn :
      (fun a : Fin L ↦ ∑ b : Fin M, ∫ ω, (Aᵀ * B - crEstimator A B q_real ω) a b ^ 2 ∂μ_q) =
        fun a : Fin L ↦ ∑ b : Fin M, (r : ℝ)⁻¹ *
          ((∑ i : Fin N, if q_real i = 0 then 0 else (A i a * B i b) ^ 2 / q_real i) -
            (Aᵀ * B) a b ^ 2) :=
    funext fun a ↦ Finset.sum_congr rfl fun b _ ↦ hentry a b
  rw [hentry_fn]
  have hinner_pull :
      (fun a : Fin L ↦ ∑ b : Fin M, (r : ℝ)⁻¹ *
          ((∑ i : Fin N, if q_real i = 0 then 0 else (A i a * B i b) ^ 2 / q_real i) -
            (Aᵀ * B) a b ^ 2)) =
        fun a : Fin L ↦ (r : ℝ)⁻¹ * ∑ b : Fin M,
          ((∑ i : Fin N, if q_real i = 0 then 0 else (A i a * B i b) ^ 2 / q_real i) -
            (Aᵀ * B) a b ^ 2) :=
    funext fun a ↦ (Finset.mul_sum _ _ _).symm
  rw [hinner_pull, ← Finset.mul_sum]
  have hsum_ab :
      (∑ a : Fin L, (∑ b : Fin M,
        ((∑ i : Fin N, if q_real i = 0 then 0 else (A i a * B i b) ^ 2 / q_real i) -
          (Aᵀ * B) a b ^ 2))) =
        (∑ i : Fin N,
          if q_real i = 0 then 0 else rowNormSq (A i) * rowNormSq (B i) / q_real i) -
          frobeniusNormSq (Aᵀ * B) := by
    simp_rw [Finset.sum_sub_distrib, ← frobeniusNormSq_def]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin L)))
      (t := (Finset.univ : Finset (Fin N)))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : q_real i = 0
    · simp [hi]
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), ← Finset.sum_div, mul_pow,
        rowNormSq_def]
      congr 1
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact (Finset.mul_sum _ _ _).symm
  rw [hsum_ab]

/-- **Variance optimality of `CR-MM`**: among all sampling distributions `q` with positive mass on
nonzero row pairs `(A_{(i)}, B_{(i)})`, the `CR-MM` distribution `crPMF hφ` minimizes the expected
squared Frobenius error `E[‖Aᵀ * B - Y‖_F^2]`. -/
theorem thm_CR_var_min {N L M r : ℕ} (hr : 0 < r) (A : Matrix (Fin N) (Fin L) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (hφ : 0 < rowNormProdSum A B)
    (q : PMF (Fin N)) (hq : ∀ i, A i ≠ 0 → B i ≠ 0 → 0 < (q i).toReal) :
    let p : Fin N → ℝ := fun i ↦ (crPMF hφ i).toReal
    let q_real : Fin N → ℝ := fun i ↦ (q i).toReal
    let μ_q : Measure (Fin r → Fin N) := Measure.pi fun _ : Fin r ↦ q.toMeasure
    ∫ ω, frobeniusNormSq (Aᵀ * B - crEstimator A B p ω) ∂(crProductMeasure A B hφ r) ≤
      ∫ ω, frobeniusNormSq (Aᵀ * B - crEstimator A B q_real ω) ∂μ_q := by
  intro p q_real μ_q
  rw [crProductMeasure_def,
    crEstimator_expected_frobeniusNormSq_err hr A B (crPMF_pos_of_ne_zero hφ),
    crEstimator_expected_frobeniusNormSq_err hr A B hq]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (inv_nonneg.mpr (Nat.cast_nonneg r))
  have hp_sum :
      (∑ i : Fin N,
        if (crPMF hφ i).toReal = 0 then 0
        else rowNormSq (A i) * rowNormSq (B i) / (crPMF hφ i).toReal) =
        rowNormProdSum A B ^ 2 := by
    have hterm (i : Fin N) :
        (if (crPMF hφ i).toReal = 0 then 0
          else rowNormSq (A i) * rowNormSq (B i) / (crPMF hφ i).toReal) =
          rowNormProdSum A B * (Real.sqrt (rowNormSq (A i)) * Real.sqrt (rowNormSq (B i))) := by
      rw [crPMF_toReal]
      by_cases hzero : Real.sqrt (rowNormSq (A i)) * Real.sqrt (rowNormSq (B i)) = 0
      · simp [hzero]
      · have hne : Real.sqrt (rowNormSq (A i)) * Real.sqrt (rowNormSq (B i)) /
            rowNormProdSum A B ≠ 0 := div_ne_zero hzero hφ.ne'
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        set sA := Real.sqrt (rowNormSq (A i))
        set sB := Real.sqrt (rowNormSq (B i))
        have hsA : rowNormSq (A i) = sA ^ 2 := (Real.sq_sqrt (rowNormSq_nonneg _)).symm
        have hsB : rowNormSq (B i) = sB ^ 2 := (Real.sq_sqrt (rowNormSq_nonneg _)).symm
        rw [hsA, hsB]
        field_simp [hzero, hφ.ne']
    simp_rw [hterm, ← Finset.mul_sum, ← rowNormProdSum_def, sq]
  rw [hp_sum]
  let f : Fin N → ℝ := fun i ↦
    Real.sqrt (if (q i).toReal = 0 then 0
      else rowNormSq (A i) * rowNormSq (B i) / (q i).toReal)
  let g : Fin N → ℝ := fun i ↦ Real.sqrt (q i).toReal
  have hphi_eq : rowNormProdSum A B = ∑ i : Fin N, f i * g i := by
    rw [rowNormProdSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (q i).toReal = 0
    · have hzero : Real.sqrt (rowNormSq (A i)) * Real.sqrt (rowNormSq (B i)) = 0 := by
        by_contra hne
        have hAi : A i ≠ 0 := fun h ↦ hne (by simp [h])
        have hBi : B i ≠ 0 := fun h ↦ hne (by simp [h])
        exact absurd hi (hq i hAi hBi).ne'
      simp [f, g, hi, hzero]
    · have hqpos : 0 < (q i).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hi)
      simp only [f, g, ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
      rw [← Real.sqrt_mul (div_nonneg (mul_nonneg (rowNormSq_nonneg _) (rowNormSq_nonneg _))
        hqpos.le), div_mul_cancel₀ _ hqpos.ne',
        Real.sqrt_mul (rowNormSq_nonneg _)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) f g
  have hf_sq : ∑ i : Fin N, f i ^ 2 =
      ∑ i : Fin N,
        if (q i).toReal = 0 then 0 else rowNormSq (A i) * rowNormSq (B i) / (q i).toReal := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [f]
    split_ifs with hi
    · simp
    · exact Real.sq_sqrt (div_nonneg (mul_nonneg (rowNormSq_nonneg _) (rowNormSq_nonneg _))
        ENNReal.toReal_nonneg)
  have hg_sq : ∑ i : Fin N, g i ^ 2 = 1 := by
    have hq_one : ∑ i : Fin N, (q i).toReal = 1 := by
      have hsum : ∑ i : Fin N, q i = 1 := by simpa using q.tsum_coe
      rw [← ENNReal.toReal_sum (fun i _ ↦ q.apply_ne_top i), hsum, ENNReal.toReal_one]
    rw [← hq_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Real.sq_sqrt ENNReal.toReal_nonneg
  rw [← hphi_eq, hf_sq, hg_sq, mul_one] at hcs
  exact hcs

/-- Upper bound on the expected squared Frobenius error of `CR-MM`:
`E[‖Aᵀ * B - Y‖_F^2] ≤ (r : ℝ)⁻¹ * (‖A‖_F^2 * ‖B‖_F^2)`. -/
theorem crEstimator_expected_frobeniusNormSq_err_le {N L M r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin N) (Fin L) ℝ) (B : Matrix (Fin N) (Fin M) ℝ) (hφ : 0 < rowNormProdSum A B) :
    let p : Fin N → ℝ := fun i ↦ (crPMF hφ i).toReal
    ∫ ω, frobeniusNormSq (Aᵀ * B - crEstimator A B p ω) ∂(crProductMeasure A B hφ r) ≤
      (r : ℝ)⁻¹ * (frobeniusNormSq A * frobeniusNormSq B) := by
  intro p
  rw [crProductMeasure_def,
    crEstimator_expected_frobeniusNormSq_err hr A B (crPMF_pos_of_ne_zero hφ)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg r))
  have hp_sum :
      (∑ i : Fin N,
        if (crPMF hφ i).toReal = 0 then 0
        else rowNormSq (A i) * rowNormSq (B i) / (crPMF hφ i).toReal) =
        rowNormProdSum A B ^ 2 := by
    have hterm (i : Fin N) :
        (if (crPMF hφ i).toReal = 0 then 0
          else rowNormSq (A i) * rowNormSq (B i) / (crPMF hφ i).toReal) =
          rowNormProdSum A B * (Real.sqrt (rowNormSq (A i)) * Real.sqrt (rowNormSq (B i))) := by
      rw [crPMF_toReal]
      by_cases hzero : Real.sqrt (rowNormSq (A i)) * Real.sqrt (rowNormSq (B i)) = 0
      · simp [hzero]
      · have hne : Real.sqrt (rowNormSq (A i)) * Real.sqrt (rowNormSq (B i)) /
            rowNormProdSum A B ≠ 0 := div_ne_zero hzero hφ.ne'
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        set sA := Real.sqrt (rowNormSq (A i))
        set sB := Real.sqrt (rowNormSq (B i))
        have hsA : rowNormSq (A i) = sA ^ 2 := (Real.sq_sqrt (rowNormSq_nonneg _)).symm
        have hsB : rowNormSq (B i) = sB ^ 2 := (Real.sq_sqrt (rowNormSq_nonneg _)).symm
        rw [hsA, hsB]
        field_simp [hzero, hφ.ne']
    simp_rw [hterm, ← Finset.mul_sum, ← rowNormProdSum_def, sq]
  rw [hp_sum]
  linarith [rowNormProdSum_sq_le A B, frobeniusNormSq_nonneg (Aᵀ * B)]

/-- **Multiplicative squared-Frobenius error tail bound for `CR-MM`**: for `ε > 0`, `δ > 0`,
`0 < rowNormProdSum A B`, and `1 / (δ^2 * ε^2) ≤ r`,
`ℙ[‖Aᵀ * B - Y‖_F^2 ≤ ε^2 * ‖A‖_F^2 * ‖B‖_F^2] ≥ 1 - δ`. -/
theorem thm_CR_tail {N L M r : ℕ} (A : Matrix (Fin N) (Fin L) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (hφ : 0 < rowNormProdSum A B) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hr_bound : (1 / (δ ^ 2 * ε ^ 2) : ℝ) ≤ r) :
    let p : Fin N → ℝ := fun i ↦ (crPMF hφ i).toReal
    1 - δ ≤ (crProductMeasure A B hφ r).real
      {ω | frobeniusNormSq (Aᵀ * B - crEstimator A B p ω) ≤
        ε ^ 2 * frobeniusNormSq A * frobeniusNormSq B} := by
  intro p
  by_cases hδ1 : 1 ≤ δ
  · exact le_trans (by linarith) measureReal_nonneg
  · have hδ_lt : δ < 1 := lt_of_not_ge hδ1
    have hr_pos_real : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) hr_bound
    have hr_pos : 0 < r := Nat.cast_pos.mp hr_pos_real
    have hAB_pos : 0 < frobeniusNormSq A * frobeniusNormSq B :=
      lt_of_lt_of_le (sq_pos_of_pos hφ) (rowNormProdSum_sq_le A B)
    let Mval : ℝ := ε ^ 2 * frobeniusNormSq A * frobeniusNormSq B
    have hM_pos : 0 < Mval := by
      have : Mval = ε ^ 2 * (frobeniusNormSq A * frobeniusNormSq B) := by ring
      rw [this]
      exact mul_pos (sq_pos_of_pos hε) hAB_pos
    let f : (Fin r → Fin N) → ℝ := fun ω ↦ frobeniusNormSq (Aᵀ * B - crEstimator A B p ω)
    have hmarkov : Mval * (crProductMeasure A B hφ r).real {ω | Mval ≤ f ω} ≤
        ∫ ω, f ω ∂(crProductMeasure A B hφ r) :=
      mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun ω ↦ frobeniusNormSq_nonneg _)
        Integrable.of_finite Mval
    have herr := crEstimator_expected_frobeniusNormSq_err_le hr_pos A B hφ
    have hr_inv : (r : ℝ)⁻¹ ≤ δ * ε ^ 2 := by
      have h1 : (r : ℝ)⁻¹ ≤ δ ^ 2 * ε ^ 2 := by
        rw [inv_le_iff_one_le_mul₀ hr_pos_real]
        have hmul := mul_le_mul_of_nonneg_right hr_bound (mul_nonneg (sq_nonneg δ) (sq_nonneg ε))
        rwa [one_div_mul_cancel (by positivity), mul_comm] at hmul
      have h2 : δ ^ 2 ≤ δ := by nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg ε))
    have hle_delta : (crProductMeasure A B hφ r).real {ω | Mval < f ω} ≤ δ := by
      have hmono : (crProductMeasure A B hφ r).real {ω | Mval < f ω} ≤
          (crProductMeasure A B hφ r).real {ω | Mval ≤ f ω} :=
        measureReal_mono fun _ h ↦ (Set.mem_ofPred_eq.mp h).le
      have hprod : Mval * (crProductMeasure A B hφ r).real {ω | Mval < f ω} ≤ δ * Mval := by
        calc
          Mval * (crProductMeasure A B hφ r).real {ω | Mval < f ω}
              ≤ Mval * (crProductMeasure A B hφ r).real {ω | Mval ≤ f ω} :=
                mul_le_mul_of_nonneg_left hmono hM_pos.le
          _ ≤ ∫ ω, f ω ∂(crProductMeasure A B hφ r) := hmarkov
          _ ≤ (r : ℝ)⁻¹ * (frobeniusNormSq A * frobeniusNormSq B) := herr
          _ ≤ (δ * ε ^ 2) * (frobeniusNormSq A * frobeniusNormSq B) :=
                mul_le_mul_of_nonneg_right hr_inv hAB_pos.le
          _ = δ * Mval := by simp only [Mval]; ring
      exact le_of_mul_le_mul_left (hprod.trans_eq (mul_comm δ Mval)) hM_pos
    have hcompl : {ω | f ω ≤ Mval} = {ω | Mval < f ω}ᶜ := by
      ext ω
      simp [not_lt]
    rw [show {ω | frobeniusNormSq (Aᵀ * B - crEstimator A B p ω) ≤ Mval} = {ω | f ω ≤ Mval}
        from rfl,
      hcompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    linarith

/-- **Square-root form of the `CR-MM` Frobenius error tail bound**: for `ε > 0`, `δ > 0`,
`0 < rowNormProdSum A B`, and `1 / (δ^2 * ε^2) ≤ r`,
`ℙ[√(frobeniusNormSq (Aᵀ * B - Y)) ≤ ε * √(frobeniusNormSq A) * √(frobeniusNormSq B)] ≥ 1 - δ`. -/
theorem thm_CR_tail_sqrt {N L M r : ℕ} (A : Matrix (Fin N) (Fin L) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (hφ : 0 < rowNormProdSum A B) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hr_bound : (1 / (δ ^ 2 * ε ^ 2) : ℝ) ≤ r) :
    let p : Fin N → ℝ := fun i ↦ (crPMF hφ i).toReal
    1 - δ ≤ (crProductMeasure A B hφ r).real
      {ω | Real.sqrt (frobeniusNormSq (Aᵀ * B - crEstimator A B p ω)) ≤
        ε * Real.sqrt (frobeniusNormSq A) * Real.sqrt (frobeniusNormSq B)} := by
  intro p
  refine (thm_CR_tail A B hφ hε hδ hr_bound).trans (measureReal_mono fun ω hω ↦ ?_)
  have hsq :
      (ε * Real.sqrt (frobeniusNormSq A) * Real.sqrt (frobeniusNormSq B)) ^ 2 =
        ε ^ 2 * frobeniusNormSq A * frobeniusNormSq B := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (frobeniusNormSq_nonneg _),
      Real.sq_sqrt (frobeniusNormSq_nonneg _)]
  rw [← hsq] at hω
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (mul_nonneg hε.le (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _), hω⟩

open scoped Matrix.Norms.Frobenius in
/-- **Canonical Frobenius-norm form of the `CR-MM` multiplicative error tail bound**: under
`Matrix.Norms.Frobenius`, for `ε > 0`, `δ > 0`, `0 < rowNormProdSum A B`, and
`1 / (δ^2 * ε^2) ≤ r`, `ℙ[‖Aᵀ * B - Y‖ ≤ ε * ‖A‖ * ‖B‖] ≥ 1 - δ`. -/
theorem thm_CR_tail_frobenius {N L M r : ℕ} (A : Matrix (Fin N) (Fin L) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (hφ : 0 < rowNormProdSum A B) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hr_bound : (1 / (δ ^ 2 * ε ^ 2) : ℝ) ≤ r) :
    let p : Fin N → ℝ := fun i ↦ (crPMF hφ i).toReal
    1 - δ ≤ (crProductMeasure A B hφ r).real
      {ω | ‖Aᵀ * B - crEstimator A B p ω‖ ≤ ε * ‖A‖ * ‖B‖} := by
  intro p
  simpa only [sqrt_frobeniusNormSq_eq_frobenius_norm] using
    thm_CR_tail_sqrt A B hφ hε hδ hr_bound

end ThmCR

end Papers.arxiv_2610_29466

end
