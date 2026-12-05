module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang-Kang Zhang, Emilia Fridman, Pengfei
   Wang, "Fixed-time stabilization of systems with nilpotent matrices in the presence of large
   unknown delays", arXiv:2607.24595 (v3), https://arxiv.org/abs/2607.24595. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Shared Matrix-Euclidean Bridges, Nilpotency Lemmas, and Interval Suprema

Shared foundational definitions and algebraic/analytic helper lemmas for the formalization of
`arXiv:2607.24595v3` (*Fixed-time stabilization of systems with nilpotent matrices in the presence
of large unknown delays*), built on `EuclideanSpace ℝ (Fin n)` and `Matrix.Norms.L2Operator`.

## Main declarations

* `Papers.arxiv_2607_24595.matMulVec`: matrix action on `EuclideanSpace ℝ (Fin n)`, with
  linearity, composition, operator-norm bound, continuity, and interval-integral commutation API.
* `Papers.arxiv_2607_24595.l2_opNorm_exp_smul_le`,
  `Papers.arxiv_2607_24595.exp_smul_mul_exp_neg_smul`,
  `Papers.arxiv_2607_24595.exp_neg_smul_mul_exp_smul`: induced Euclidean operator-norm bound
  `‖NormedSpace.exp (t • A)‖ ≤ Real.exp (|t| * ‖A‖)` and matrix exponential inverse identities.
* `Papers.arxiv_2607_24595.isUnit_of_sub_one_pow_eq_zero`,
  `Papers.arxiv_2607_24595.one_sub_pow_pow_eq_zero_of_sub_one_pow_eq_zero`,
  `Papers.arxiv_2607_24595.one_le_l2_opNorm_pow_of_sub_one_pow_eq_zero`,
  `Papers.arxiv_2607_24595.bddAbove_sum_pow_of_pow_n_le_lt_one`: unipotent matrix
  invertibility, nilpotent power annihilation `(1 - A^k)^n = 0`, unit lower bound `1 ≤ ‖A^k‖`, and
  boundedness of partial power sums when `‖M ^ n‖ ≤ q < 1`.
* `Papers.arxiv_2607_24595.intervalSupNorm`: interval supremum norm `sup_{t ∈ [a, b]} ‖x(t)‖`
  with guarded `sSup` API.
-/

public section

namespace Papers.arxiv_2607_24595

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

section MatrixEuclideanBridge

/-- Matrix-vector multiplication on `EuclideanSpace ℝ (Fin n)` matching the canonical
`EuclideanSpace.equiv` isomorphism. -/
noncomputable def matMulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ x.ofLp)

/-- Defining equation for `matMulVec`. -/
theorem matMulVec_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec M x = (EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ x.ofLp) := by rfl

/-- Underlying coordinate vector of `matMulVec M x`. -/
@[simp]
lemma ofLp_matMulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (matMulVec M x).ofLp = M *ᵥ x.ofLp := by rfl

/-- Action of `matMulVec` on `WithLp.toLp 2`. -/
@[simp]
lemma matMulVec_toLp {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    matMulVec M (WithLp.toLp 2 v) = WithLp.toLp 2 (M *ᵥ v) := by rfl

/-- Zero vector preservation for `matMulVec`. -/
@[simp]
lemma matMulVec_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    matMulVec M 0 = 0 := by
  ext i; simp [matMulVec_def]

/-- Zero matrix action for `matMulVec`. -/
@[simp]
lemma zero_matMulVec {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec (0 : Matrix (Fin m) (Fin n) ℝ) x = 0 := by
  ext i; simp [matMulVec_def]

/-- Identity matrix action for `matMulVec`. -/
@[simp]
lemma one_matMulVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  ext i; simp [matMulVec_def]

/-- Additivity of `matMulVec` in the vector argument. -/
@[simp]
lemma matMulVec_add {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    matMulVec M (x + y) = matMulVec M x + matMulVec M y := by
  ext i; simp [matMulVec_def, Matrix.mulVec_add]

/-- Additivity of `matMulVec` in the matrix argument. -/
@[simp]
lemma add_matMulVec {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec (M + N) x = matMulVec M x + matMulVec N x := by
  ext i; simp [matMulVec_def, Matrix.add_mulVec]

/-- Negation of `matMulVec` in the vector argument. -/
@[simp]
lemma matMulVec_neg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec M (-x) = -matMulVec M x := by
  ext i; simp [matMulVec_def, Matrix.mulVec_neg]

/-- Subtraction of `matMulVec` in the vector argument. -/
@[simp]
lemma matMulVec_sub {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    matMulVec M (x - y) = matMulVec M x - matMulVec M y := by
  ext i; simp [matMulVec_def, Matrix.mulVec_sub]

/-- Scalar multiplication of `matMulVec` in the vector argument. -/
@[simp]
lemma matMulVec_smul {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec M (c • x) = c • matMulVec M x := by
  ext i; simp [matMulVec_def, Matrix.mulVec_smul]

/-- Scalar multiplication of `matMulVec` in the matrix argument. -/
@[simp]
lemma smul_matMulVec {m n : ℕ} (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec (c • M) x = c • matMulVec M x := by
  ext i; simp [matMulVec_def, Matrix.smul_mulVec]

/-- Associativity of matrix multiplication with `matMulVec`. -/
@[simp]
lemma matMulVec_matMulVec {m k n : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (N : Matrix (Fin k) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec M (matMulVec N x) = matMulVec (M * N) x := by
  ext i; simp [matMulVec_def, Matrix.mulVec_mulVec]

/-- Induced Euclidean operator norm bound for `matMulVec`. -/
lemma norm_matMulVec_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖matMulVec M x‖ ≤ ‖M‖ * ‖x‖ := by
  rw [matMulVec_def]
  exact Matrix.l2_opNorm_mulVec M x

/-- Transpose invariance of the induced Euclidean operator norm on real matrices. -/
@[scoped simp]
lemma l2_opNorm_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖Mᵀ‖ = ‖M‖ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

/-- Exact unit operator norm of the `n × n` identity matrix when `1 ≤ n`. -/
lemma l2_opNorm_one_eq_one {n : ℕ} (hn : 1 ≤ n) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = 1 := by
  refine le_antisymm Matrix.l2_opNorm_one_le ?_
  let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ (1 : ℝ))
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) ⟨0, by omega⟩
    simp [e₀] at h0
  have hpos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀
  have hle : ‖e₀‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ * ‖e₀‖ := by
    simpa [one_matMulVec] using norm_matMulVec_le (1 : Matrix (Fin n) (Fin n) ℝ) e₀
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle) hpos

/-- Norm of a 1-dimensional Euclidean vector constructed from a scalar `r : ℝ`. -/
@[scoped simp]
lemma norm_finOne_toLp (r : ℝ) :
    ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ r) : EuclideanSpace ℝ (Fin 1))‖ = |r| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- Induced Euclidean operator norm of a `1 × 1` real matrix with entry `c : ℝ`. -/
@[scoped simp]
lemma l2_opNorm_finOne (c : ℝ) :
    ‖Matrix.of (fun _ _ : Fin 1 ↦ c)‖ = |c| := by
  have heq : Matrix.of (fun _ _ : Fin 1 ↦ c) = Matrix.diagonal (fun _ : Fin 1 ↦ c) := by
    ext i j; simp [Fin.eq_zero i, Fin.eq_zero j]
  rw [heq, Matrix.l2_opNorm_diagonal, pi_norm_const]
  exact Real.norm_eq_abs c

/-- Continuous linear map realization of `matMulVec M`. -/
noncomputable def matMulVecCLM {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := matMulVec M
      map_add' := matMulVec_add M
      map_smul' := fun c x ↦ matMulVec_smul M c x }
  L.toContinuousLinearMap

/-- Pointwise evaluation of `matMulVecCLM`. -/
@[simp]
lemma matMulVecCLM_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matMulVecCLM M x = matMulVec M x := by rfl

/-- Continuity of `matMulVec M`. -/
@[fun_prop]
lemma continuous_matMulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (matMulVec M) :=
  (matMulVecCLM M).continuous

/-- Joint continuity of `(M, x) ↦ matMulVec M x`. -/
@[fun_prop]
lemma continuous_matMulVec_uncurry {m n : ℕ} :
    Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      matMulVec p.1 p.2) := by
  have h1 : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      p.1 *ᵥ p.2.ofLp) := by
    refine continuous_pi fun i ↦ ?_
    change Continuous fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      ∑ j : Fin n, p.1 i j * p.2.ofLp j
    fun_prop
  simp_rw [matMulVec_def]
  exact (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp h1

/-- Commutation of `matMulVec M` with interval integration. -/
lemma matMulVec_intervalIntegral {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {g : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hg : IntervalIntegrable g volume a b) :
    matMulVec M (∫ s in a..b, g s) = ∫ s in a..b, matMulVec M (g s) := by
  simpa only [matMulVecCLM_apply] using ((matMulVecCLM M).intervalIntegral_comp_comm hg).symm

/-- Operator norm bound for `NormedSpace.exp (t • A)` under `Matrix.Norms.L2Operator`. -/
lemma l2_opNorm_exp_smul_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    ‖NormedSpace.exp (t • A)‖ ≤ Real.exp (|t| * ‖A‖) := by
  let X : Matrix (Fin n) (Fin n) ℝ := t • A
  have hsum : Summable fun k : ℕ ↦ ‖(Nat.factorial k : ℝ)⁻¹ • X ^ k‖ :=
    NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X
  have hterm :
      ∀ k : ℕ, ‖(Nat.factorial k : ℝ)⁻¹ • X ^ k‖ ≤ ‖X‖ ^ k / (Nat.factorial k : ℝ) := by
    intro k
    rw [norm_smul, norm_inv, Real.norm_natCast, div_eq_inv_mul]
    rcases k with _ | k
    · simpa using (Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ))
    · exact mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.succ_pos k))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hexp_eq : NormedSpace.exp X = ∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ • X ^ k := by
    rw [NormedSpace.exp_eq_tsum ℝ]
  have hrexp : Real.exp ‖X‖ = ∑' k : ℕ, ‖X‖ ^ k / (Nat.factorial k : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    refine tsum_congr fun k ↦ ?_
    rw [smul_eq_mul, inv_mul_eq_div]
  calc
    ‖NormedSpace.exp (t • A)‖ = ‖∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ • X ^ k‖ := by rw [hexp_eq]
    _ ≤ ∑' k : ℕ, ‖(Nat.factorial k : ℝ)⁻¹ • X ^ k‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : ℕ, ‖X‖ ^ k / (Nat.factorial k : ℝ) :=
      hsum.tsum_le_tsum hterm (Real.summable_pow_div_factorial ‖X‖)
    _ = Real.exp ‖X‖ := hrexp.symm
    _ = Real.exp (|t| * ‖A‖) := by simp [X, norm_smul, Real.norm_eq_abs]

/-- Matrix exponential semigroup identity `exp((s + t) • A) = exp(s • A) * exp(t • A)`. -/
lemma exp_smul_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • A) (t • A)
    (((Commute.refl A).smul_left s).smul_right t)

/-- Matrix exponential inverse identity `exp(t • A) * exp((-t) • A) = 1`. -/
lemma exp_smul_mul_exp_neg_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
  rw [← exp_smul_add, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

/-- Matrix exponential inverse identity `exp((-t) • A) * exp(t • A) = 1`. -/
lemma exp_neg_smul_mul_exp_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) = 1 := by
  rw [← exp_smul_add, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

/-- Submultiplicative power bound `‖M ^ k‖ ≤ ‖M‖ ^ k` under `Matrix.Norms.L2Operator`. -/
lemma l2_opNorm_pow_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ‖M ^ k‖ ≤ ‖M‖ ^ k := by
  induction k with
  | zero => simpa using Matrix.l2_opNorm_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

/-- Entrywise commutation of matrix evaluation with interval integration. -/
lemma integral_matrix_apply {p q : ℕ} (M : ℝ → Matrix (Fin p) (Fin q) ℝ)
    {a b : ℝ} (hM : IntervalIntegrable M volume a b) (i : Fin p) (j : Fin q) :
    (∫ s in a..b, M s) i j = ∫ s in a..b, M s i j := by
  let L : Matrix (Fin p) (Fin q) ℝ →L[ℝ] ℝ :=
    ({ toFun := fun N ↦ N i j, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
  exact (L.intervalIntegral_comp_comm hM).symm

end MatrixEuclideanBridge

section UnipotentNilpotent

/-- If `A - 1` is nilpotent (`(A - 1) ^ q = 0`), then `A` is a unit in
`Matrix (Fin n) (Fin n) ℝ`. -/
theorem isUnit_of_sub_one_pow_eq_zero_of {n q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : (A - 1) ^ q = 0) : IsUnit A := by
  have hnil : IsNilpotent (1 - A) := by
    refine ⟨q, ?_⟩
    rw [show (1 - A : Matrix (Fin n) (Fin n) ℝ) = -(A - 1) by abel, neg_pow, hA, mul_zero]
  simpa using hnil.isUnit_one_sub

/-- If `A - 1` is nilpotent (`(A - 1) ^ n = 0`), then `A` is a unit in
`Matrix (Fin n) (Fin n) ℝ`. -/
theorem isUnit_of_sub_one_pow_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : (A - 1) ^ n = 0) : IsUnit A :=
  isUnit_of_sub_one_pow_eq_zero_of hA

/-- If `(A - 1) ^ q = 0`, then `(1 - A ^ k) ^ q = 0` for every `k : ℕ`. -/
theorem one_sub_pow_pow_eq_zero_of_sub_one_pow_eq_zero_of {n q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : (A - 1) ^ q = 0) (k : ℕ) :
    (1 - A ^ k) ^ q = 0 := by
  let Q : Matrix (Fin n) (Fin n) ℝ := ∑ j ∈ Finset.range k, A ^ j
  have hfact : 1 - A ^ k = (1 - A) * Q := by
    have hmul : (1 - A) * Q = 1 - A ^ k := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      have hshift : (∑ j ∈ Finset.range k, A ^ j) - ∑ j ∈ Finset.range k, A * A ^ j =
          1 - A ^ k := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, ← pow_succ']
          have hstep :
              (∑ x ∈ Finset.range k, A ^ x + A ^ k) -
                (∑ x ∈ Finset.range k, A * A ^ x + A ^ (k + 1)) =
              (∑ x ∈ Finset.range k, A ^ x - ∑ x ∈ Finset.range k, A * A ^ x) +
                (A ^ k - A ^ (k + 1)) := by abel
          rw [hstep, ih]
          abel
      simpa only [Q] using hshift
    exact hmul.symm
  have hcomm : Commute (1 - A) Q := by
    refine (Commute.one_left Q).sub_left ?_
    exact Commute.sum_right _ _ _ fun j _ ↦ (Commute.refl A).pow_right j
  have h1sub : (1 - A) ^ q = 0 := by
    rw [show (1 - A : Matrix (Fin n) (Fin n) ℝ) = -(A - 1) by abel, neg_pow, hA, mul_zero]
  rw [hfact, hcomm.mul_pow, h1sub, zero_mul]

/-- If `(A - 1) ^ n = 0`, then `(1 - A ^ k) ^ n = 0` for every `k : ℕ`. -/
theorem one_sub_pow_pow_eq_zero_of_sub_one_pow_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : (A - 1) ^ n = 0) (k : ℕ) :
    (1 - A ^ k) ^ n = 0 :=
  one_sub_pow_pow_eq_zero_of_sub_one_pow_eq_zero_of hA k

/-- If `(A - 1) ^ q = 0`, then `(A ^ m * (1 - A ^ k)) ^ q = 0` for all `m, k : ℕ`. -/
theorem pow_mul_one_sub_pow_pow_eq_zero_of_sub_one_pow_eq_zero_of {n q : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : (A - 1) ^ q = 0) (m k : ℕ) :
    (A ^ m * (1 - A ^ k)) ^ q = 0 := by
  have hcomm : Commute (A ^ m) (1 - A ^ k) :=
    (Commute.one_right _).sub_right ((Commute.refl A).pow_pow m k)
  rw [hcomm.mul_pow, one_sub_pow_pow_eq_zero_of_sub_one_pow_eq_zero_of hA k, mul_zero]

/-- If `(A - 1) ^ n = 0`, then `(A ^ m * (1 - A ^ k)) ^ n = 0` for all `m, k : ℕ`. -/
theorem pow_mul_one_sub_pow_pow_eq_zero_of_sub_one_pow_eq_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : (A - 1) ^ n = 0) (m k : ℕ) :
    (A ^ m * (1 - A ^ k)) ^ n = 0 :=
  pow_mul_one_sub_pow_pow_eq_zero_of_sub_one_pow_eq_zero_of hA m k

/-- For `1 ≤ n` and `(A - 1) ^ q = 0`, every power `A ^ k` has induced Euclidean operator norm
at least `1`. -/
theorem one_le_l2_opNorm_pow_of_sub_one_pow_eq_zero_of {n q : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : (A - 1) ^ q = 0) (k : ℕ) :
    1 ≤ ‖A ^ k‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ (1 : ℝ))
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) ⟨0, by omega⟩
    simp [e₀] at h0
  let p : ℕ → Prop := fun j ↦ matMulVec ((A - 1) ^ j) e₀ = 0
  have hpn : p q := by simp [p, hA]
  classical
  let j₀ : ℕ := Nat.find ⟨q, hpn⟩
  have hj₀_spec : p j₀ := Nat.find_spec ⟨q, hpn⟩
  have hj₀_pos : 0 < j₀ := by
    by_contra h0
    have hj0 : j₀ = 0 := by omega
    rw [hj0] at hj₀_spec
    dsimp only [p] at hj₀_spec
    rw [pow_zero, one_matMulVec] at hj₀_spec
    exact he₀ hj₀_spec
  let v : EuclideanSpace ℝ (Fin n) := matMulVec ((A - 1) ^ (j₀ - 1)) e₀
  have hv_ne : v ≠ 0 := Nat.find_min ⟨q, hpn⟩ (by omega : j₀ - 1 < j₀)
  have hv_fix : matMulVec A v = v := by
    have hmul : matMulVec (A - 1) v = 0 := by
      dsimp only [v]
      rw [matMulVec_matMulVec, ← pow_succ', show j₀ - 1 + 1 = j₀ by omega]
      exact hj₀_spec
    have hsub : matMulVec A v - v = 0 := by
      ext i
      have hi := congr_fun (congr_arg WithLp.ofLp hmul) i
      simpa [matMulVec_def, Matrix.sub_mulVec] using hi
    exact sub_eq_zero.mp hsub
  have hv_pow : ∀ m : ℕ, matMulVec (A ^ m) v = v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', ← matMulVec_matMulVec, ih, hv_fix]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hle : ‖v‖ ≤ ‖A ^ k‖ * ‖v‖ := by
    calc
      ‖v‖ = ‖matMulVec (A ^ k) v‖ := by rw [hv_pow k]
      _ ≤ ‖A ^ k‖ * ‖v‖ := norm_matMulVec_le (A ^ k) v
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle) hv_pos

/-- For `1 ≤ n` and `(A - 1) ^ n = 0`, every power `A ^ k` has induced Euclidean operator norm
at least `1`. -/
theorem one_le_l2_opNorm_pow_of_sub_one_pow_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : (A - 1) ^ n = 0) (k : ℕ) :
    1 ≤ ‖A ^ k‖ :=
  one_le_l2_opNorm_pow_of_sub_one_pow_eq_zero_of hn hA k

/-- If `1 ≤ n`, `1 ≤ q`, and `‖M ^ q‖ ≤ r` for some `0 ≤ r < 1`, then the partial sums
`∑ i ∈ Finset.range k, ‖M ^ i‖` are bounded above uniformly in `k : ℕ`. -/
theorem bddAbove_sum_pow_of_pow_le_lt_one {n q : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hn : 1 ≤ n) (hq : 1 ≤ q) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hMq : ‖M ^ q‖ ≤ r) :
    BddAbove (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖M ^ i‖) := by
  let C : ℝ := max 1 ‖M‖
  have hC1 : 1 ≤ C := le_max_left 1 ‖M‖
  have hMC : ‖M‖ ≤ C := le_max_right 1 ‖M‖
  have hnorm_pow : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ), 0 ≤ s → ‖A‖ ≤ s →
      ∀ m : ℕ, ‖A ^ m‖ ≤ s ^ m := fun A s hs hAs m ↦ by
    cases m with
    | zero => simp [l2_opNorm_one_eq_one hn]
    | succ m =>
      exact (norm_pow_le' A (Nat.succ_pos m)).trans (pow_le_pow_left₀ (norm_nonneg _) hAs _)
  have hterm : ∀ i : ℕ, ‖M ^ i‖ ≤ r ^ (i / q) * C ^ q := fun i ↦ by
    have hsplit : M ^ i = (M ^ q) ^ (i / q) * M ^ (i % q) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [hsplit]
    have h1 := hnorm_pow (M ^ q) r hr₀ hMq (i / q)
    have h2 := (hnorm_pow M C (by linarith) hMC (i % q)).trans
      (pow_le_pow_right₀ hC1 (Nat.mod_lt i (by omega)).le)
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg hr₀ _))
  have hblock : ∀ m : ℕ,
      (∑ i ∈ Finset.range (m * q), r ^ (i / q)) = (q : ℝ) * ∑ d ∈ Finset.range m, r ^ d := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      have hconst : ∀ s ∈ Finset.range q, r ^ ((m * q + s) / q) = r ^ m := fun s hs ↦ by
        rw [add_comm, mul_comm m q, Nat.add_mul_div_left _ _ hq,
          Nat.div_eq_of_lt (Finset.mem_range.mp hs), zero_add]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine ⟨(q : ℝ) * (1 - r)⁻¹ * C ^ q, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  calc
    ∑ i ∈ Finset.range k, ‖M ^ i‖
      ≤ ∑ i ∈ Finset.range (k * q), ‖M ^ i‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_mul_of_pos_right k hq))
          fun _ _ _ ↦ norm_nonneg _
    _ ≤ ∑ i ∈ Finset.range (k * q), r ^ (i / q) * C ^ q := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i ∈ Finset.range (k * q), r ^ (i / q)) * C ^ q := (Finset.sum_mul _ _ _).symm
    _ = ((q : ℝ) * ∑ d ∈ Finset.range k, r ^ d) * C ^ q := by rw [hblock k]
    _ ≤ ((q : ℝ) * (1 - r)⁻¹) * C ^ q := by
        have hsum := ((summable_geometric_of_lt_one hr₀ hr₁).sum_le_tsum (Finset.range k)
          fun _ _ ↦ pow_nonneg hr₀ _).trans_eq (tsum_geometric_of_lt_one hr₀ hr₁)
        gcongr

/-- If `1 ≤ n` and `‖M ^ n‖ ≤ q` for some `0 ≤ q < 1`, then the partial sums
`∑ i ∈ Finset.range k, ‖M ^ i‖` are bounded above uniformly in `k : ℕ`. -/
theorem bddAbove_sum_pow_of_pow_n_le_lt_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hn : 1 ≤ n) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hMn : ‖M ^ n‖ ≤ q) :
    BddAbove (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖M ^ i‖) :=
  bddAbove_sum_pow_of_pow_le_lt_one M hn hn hq₀ hq₁ hMn

end UnipotentNilpotent

section IntervalSupNorm

/-- Interval supremum norm $\sup_{t \in [a, b]} \|x(t)\|$ of a trajectory `x : ℝ → E`. -/
noncomputable def intervalSupNorm {E : Type*} [Norm E] (x : ℝ → E) (a b : ℝ) : ℝ :=
  sSup ((fun t ↦ ‖x t‖) '' Set.Icc a b)

/-- Defining equation for `intervalSupNorm`. -/
theorem intervalSupNorm_def {E : Type*} [Norm E] (x : ℝ → E) (a b : ℝ) :
    intervalSupNorm x a b = sSup ((fun t ↦ ‖x t‖) '' Set.Icc a b) := by rfl

/-- Local boundedness on `[0, ∞)` (`‖w s‖` bounded above on every compact prefix `[0, t]`). -/
def IsLocallyBoundedOnIci {E : Type*} [Norm E] (w : ℝ → E) : Prop :=
  ∀ t : ℝ, 0 ≤ t → BddAbove ((fun s ↦ ‖w s‖) '' Set.Icc 0 t)

/-- Defining proposition for `IsLocallyBoundedOnIci`. -/
theorem isLocallyBoundedOnIci_def {E : Type*} [Norm E] (w : ℝ → E) :
    IsLocallyBoundedOnIci w = ∀ t : ℝ, 0 ≤ t → BddAbove ((fun s ↦ ‖w s‖) '' Set.Icc 0 t) := by
  rfl

/-- Characterization of `IsLocallyBoundedOnIci`. -/
@[simp]
theorem isLocallyBoundedOnIci_iff {E : Type*} [Norm E] (w : ℝ → E) :
    IsLocallyBoundedOnIci w ↔ ∀ t : ℝ, 0 ≤ t → BddAbove ((fun s ↦ ‖w s‖) '' Set.Icc 0 t) :=
  Iff.rfl

/-- Continuous functions on `[0, ∞)` are locally bounded on `[0, ∞)`. -/
lemma IsLocallyBoundedOnIci.of_continuousOn {E : Type*} [SeminormedAddCommGroup E] {w : ℝ → E}
    (hw : ContinuousOn w (Set.Ici 0)) : IsLocallyBoundedOnIci w := fun _ _ ↦
  isCompact_Icc.bddAbove_image (hw.mono Set.Icc_subset_Ici_self).norm

/-- Globally bounded functions on `[0, ∞)` are locally bounded on `[0, ∞)`. -/
lemma IsLocallyBoundedOnIci.of_bdd {E : Type*} [Norm E] {w : ℝ → E} {C : ℝ}
    (hC : ∀ s : ℝ, 0 ≤ s → ‖w s‖ ≤ C) : IsLocallyBoundedOnIci w := fun _ _ ↦
  ⟨C, by rintro _ ⟨s, hs, rfl⟩; exact hC s hs.1⟩

/-- Shift invariance of `IsLocallyBoundedOnIci` under nonnegative translations. -/
lemma IsLocallyBoundedOnIci.comp_add_left {E : Type*} [Norm E] {w : ℝ → E}
    (hw : IsLocallyBoundedOnIci w) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    IsLocallyBoundedOnIci (fun r ↦ w (T₀ + r)) := fun t ht ↦ by
  obtain ⟨M, hM⟩ := hw (T₀ + t) (by linarith)
  refine ⟨M, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact hM ⟨T₀ + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩

/-- Pointwise norm bound by `intervalSupNorm` for a locally bounded function on `[a, b]` with
`0 ≤ a`. -/
lemma IsLocallyBoundedOnIci.norm_le_intervalSupNorm {E : Type*} [Norm E] {w : ℝ → E}
    (hw : IsLocallyBoundedOnIci w) {a b t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Set.Icc a b) :
    ‖w t‖ ≤ intervalSupNorm w a b := by
  obtain ⟨M, hM⟩ := hw b (ha.trans (ht.1.trans ht.2))
  have hbdd : BddAbove ((fun s ↦ ‖w s‖) '' Set.Icc a b) :=
    ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact hM ⟨s, ⟨ha.trans hs.1, hs.2⟩, rfl⟩⟩
  exact le_csSup hbdd ⟨t, ht, rfl⟩

/-- Monotonicity of `intervalSupNorm` under subinterval inclusion for locally bounded functions on
`[0, ∞)`. -/
lemma IsLocallyBoundedOnIci.intervalSupNorm_mono {E : Type*} [Norm E] {w : ℝ → E}
    (hw : IsLocallyBoundedOnIci w) {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ ≤ b₁) (ha₂ : 0 ≤ a₂)
    (hsub : Set.Icc a₁ b₁ ⊆ Set.Icc a₂ b₂) :
    intervalSupNorm w a₁ b₁ ≤ intervalSupNorm w a₂ b₂ := by
  refine csSup_le ((Set.nonempty_Icc.mpr hab₁).image _) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact hw.norm_le_intervalSupNorm ha₂ (hsub hs)

/-- Product of two locally bounded functions on `[0, ∞)` is locally bounded on `[0, ∞)`. -/
lemma IsLocallyBoundedOnIci.prod {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {w₁ : ℝ → E₁} {w₂ : ℝ → E₂}
    (hw₁ : IsLocallyBoundedOnIci w₁) (hw₂ : IsLocallyBoundedOnIci w₂) :
    IsLocallyBoundedOnIci (fun s ↦ (w₁ s, w₂ s)) := fun t ht ↦ by
  obtain ⟨M₁, hM₁⟩ := hw₁ t ht
  obtain ⟨M₂, hM₂⟩ := hw₂ t ht
  refine ⟨max M₁ M₂, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact max_le_max (hM₁ ⟨s, hs, rfl⟩) (hM₂ ⟨s, hs, rfl⟩)

/-- Bound on `intervalSupNorm` of the first component by the product `intervalSupNorm`. -/
lemma intervalSupNorm_fst_le_prod {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {w₁ : ℝ → E₁} {w₂ : ℝ → E₂}
    (hw₁ : IsLocallyBoundedOnIci w₁) (hw₂ : IsLocallyBoundedOnIci w₂)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    intervalSupNorm w₁ a b ≤ intervalSupNorm (fun s ↦ (w₁ s, w₂ s)) a b := by
  refine csSup_le ((Set.nonempty_Icc.mpr hab).image _) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact (le_max_left ‖w₁ s‖ ‖w₂ s‖).trans
    ((hw₁.prod hw₂).norm_le_intervalSupNorm ha hs)

/-- Bound on `intervalSupNorm` of the second component by the product `intervalSupNorm`. -/
lemma intervalSupNorm_snd_le_prod {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {w₁ : ℝ → E₁} {w₂ : ℝ → E₂}
    (hw₁ : IsLocallyBoundedOnIci w₁) (hw₂ : IsLocallyBoundedOnIci w₂)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    intervalSupNorm w₂ a b ≤ intervalSupNorm (fun s ↦ (w₁ s, w₂ s)) a b := by
  refine csSup_le ((Set.nonempty_Icc.mpr hab).image _) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact (le_max_right ‖w₁ s‖ ‖w₂ s‖).trans
    ((hw₁.prod hw₂).norm_le_intervalSupNorm ha hs)

/-- Pointwise norm bound by `intervalSupNorm` when `x` is continuous on `[a, b]`. -/
lemma norm_le_intervalSupNorm {E : Type*} [SeminormedAddCommGroup E] {x : ℝ → E} {a b t : ℝ}
    (hx : ContinuousOn x (Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    ‖x t‖ ≤ intervalSupNorm x a b := by
  have hbdd : BddAbove ((fun s ↦ ‖x s‖) '' Set.Icc a b) :=
    isCompact_Icc.bddAbove_image hx.norm
  exact le_csSup hbdd ⟨t, ht, rfl⟩

/-- Upper bound criterion for `intervalSupNorm` on a nonempty interval `a ≤ b`. -/
lemma intervalSupNorm_le {E : Type*} [Norm E] {x : ℝ → E} {a b C : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, ‖x t‖ ≤ C) :
    intervalSupNorm x a b ≤ C :=
  csSup_le ((Set.nonempty_Icc.mpr hab).image _) (Set.forall_mem_image.mpr h)

/-- Nonnegativity of `intervalSupNorm`. -/
lemma intervalSupNorm_nonneg {E : Type*} [SeminormedAddCommGroup E] (x : ℝ → E) (a b : ℝ) :
    0 ≤ intervalSupNorm x a b := by
  by_cases hne : ((fun t ↦ ‖x t‖) '' Set.Icc a b).Nonempty
  · obtain ⟨_, ⟨_, _, rfl⟩⟩ := hne
    exact Real.sSup_nonneg fun _ ⟨s, _, hs⟩ ↦ hs ▸ norm_nonneg (x s)
  · rw [intervalSupNorm_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Monotonicity of `intervalSupNorm` under subinterval inclusion when `x` is continuous on the
larger interval. -/
lemma intervalSupNorm_mono {E : Type*} [SeminormedAddCommGroup E] {x : ℝ → E} {a₁ b₁ a₂ b₂ : ℝ}
    (hab₁ : a₁ ≤ b₁) (hsub : Set.Icc a₁ b₁ ⊆ Set.Icc a₂ b₂)
    (hx : ContinuousOn x (Set.Icc a₂ b₂)) :
    intervalSupNorm x a₁ b₁ ≤ intervalSupNorm x a₂ b₂ :=
  intervalSupNorm_le hab₁ fun _ ht ↦ norm_le_intervalSupNorm hx (hsub ht)

/-- Translation covariance of `intervalSupNorm`. -/
lemma intervalSupNorm_comp_add_left {E : Type*} [Norm E] (x : ℝ → E) (t₀ a b : ℝ) :
    intervalSupNorm (fun s ↦ x (t₀ + s)) a b = intervalSupNorm x (t₀ + a) (t₀ + b) := by
  rw [intervalSupNorm_def, intervalSupNorm_def]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_Icc]
  refine ⟨fun ⟨s, ⟨h1, h2⟩, hy⟩ ↦ ⟨t₀ + s, ⟨by linarith, by linarith⟩, hy⟩, ?_⟩
  rintro ⟨t, ⟨h1, h2⟩, hy⟩
  exact ⟨t - t₀, ⟨by linarith, by linarith⟩, by simpa only [add_sub_cancel] using hy⟩

end IntervalSupNorm

end Papers.arxiv_2607_24595
