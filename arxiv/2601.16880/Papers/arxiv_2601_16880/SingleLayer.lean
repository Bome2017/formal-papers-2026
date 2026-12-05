module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bethan Evans, Jared Tanner, "Theory of
   Minimal Weight Perturbations in Deep Networks and its Applications for Low-Rank Activated
   Backdoor Attacks", arXiv:2601.16880 (v2), https://arxiv.org/abs/2601.16880. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16880.Defs
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Algebra.Order.Star.Real

/-!
# Single-Layer Minimal Weight Perturbations and Pseudoinverse Optimality

This module formalizes Section 3 (`res1.tex`), Appendices A.1 and A.3–A.5 (`appendix_proofs.tex`),
and the margin-flipping single-sample target verification of Section 6.1 (`experiment_multi.tex`)
from Bethan Evans and Jared Tanner, *Theory of Minimal Weight Perturbations in Deep Networks and its
Applications for Low-Rank Activated Backdoor Attacks* (`arXiv:2601.16880v2`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2601_16880.frobeniusInner`, `frobenius_norm_add_sq`,
  `frobeniusInner_mul_pinv_eq_zero_of_mul_eq_zero`,
  `frobenius_norm_mul_pinv_add_sq_of_mul_eq_zero`: trace-based Frobenius inner product, norm
  expansion, and Moore–Penrose projector orthogonality (Appendix A.3).
* `Papers.arxiv_2601_16880.exists_mul_eq_iff_mul_pinv_mul`,
  `exists_mul_eq_iff_range_transpose_le`, `remark_rowspace_leastSquares`: row-space consistency
  characterization for `ΔW * R = M` and unconditional least-squares minimum-Frobenius-norm
  optimality of `M * R.pinv` (Theorem 3.1, final paragraph).
* `Papers.arxiv_2601_16880.optimalSingleLayerPerturb`, `thm_invertible_activation`,
  `thm_invertible_activation_global`, `thm_invertible_activation_nonlocal_counterexample`:
  closed-form single-layer perturbation `ΔW_N* = Δh_{N:M}^{-1}(Ỹ, Y; θ) (h_{1:N-1}(X))†`,
  local-domain and global-left-inverse minimum-norm uniqueness (Theorem 3.1), and a concrete
  2-layer polynomial-activation witness demonstrating why local invertibility requires restricting
  competitors to the local domain `U` unless `h_{N:M}` is globally injective.
* `Papers.arxiv_2601_16880.rank_optimalSingleLayerPerturb_le`: subset-supported low-rank bound
  `rank(ΔW_N*) ≤ min(|S|, rank(h_{1:N-1}(X)))` (Section 3.2).
* `Papers.arxiv_2601_16880.truncatedPinv`, `pinv_eq_compactSVD`, `thm_trunc`: compact-SVD
  Moore–Penrose formula and exactness of the rank-`k` truncated pseudoinverse `R_k†` when the
  pre-image difference lies in the top-`k` right singular subspace (Theorem A.1).
* `Papers.arxiv_2601_16880.bijOn_relu_Ioi`, `bijective_leakyRelu`, `marginFlipTarget`,
  `logitMargin_marginFlipTarget_neg`, `feasible_rightInverse_upper_bound`: positive-orthant ReLU
  bijectivity, global LeakyReLU invertibility, Section 6.1 margin-flipping target construction,
  and feasible right-inverse upper bounds (Appendices A.4–A.5, Section 6.1).

## Source correspondence

* Theorem 3.1 (`\label{thm:invertible-activation}`, `res1.tex:129-153`) and Appendix A.3 proof
  (`appendix_proofs.tex:45-95`): `optimalSingleLayerPerturb`, `thm_invertible_activation`,
  `thm_invertible_activation_global`.
* Theorem 3.1, final paragraph (`res1.tex:156-165`): `exists_mul_eq_iff_range_transpose_le`,
  `remark_rowspace_leastSquares`.
* Section 3.2 low-rank bound (`res1.tex:174-185`): `rank_optimalSingleLayerPerturb_le`.
* Theorem A.1 (`\label{thm:trunc}`, `appendix_proofs.tex:7-39`): `truncatedPinv`,
  `pinv_eq_compactSVD`, `thm_trunc`.
* Appendices A.4–A.5 and Section 6.1 (`appendix_proofs.tex:97-105, 206-211, 320-324`,
  `experiment_multi.tex:7-14`): `bijOn_relu_Ioi`, `strictMono_leakyRelu`, `bijective_leakyRelu`,
  `marginFlipTarget_diff`, `logitMargin_marginFlipTarget_neg`, `feasible_rightInverse_upper_bound`.
-/

public section

namespace Papers.arxiv_2601_16880

open scoped Matrix

/-! ### 1. Frobenius Inner Product and Moore–Penrose Orthogonality (Appendix A.3) -/

/-- Frobenius inner product `⟨A, B⟩_F := tr(Aᵀ B)` of real `m × n` matrices
(`appendix_proofs.tex:71`). -/
def frobeniusInner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) : ℝ :=
  (Aᵀ * B).trace

theorem frobeniusInner_def {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobeniusInner A B = (Aᵀ * B).trace := by rfl

theorem frobeniusInner_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobeniusInner A B = ∑ i : m, ∑ j : n, A i j * B i j := by
  rw [frobeniusInner_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem frobeniusInner_comm {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobeniusInner A B = frobeniusInner B A := by
  simp only [frobeniusInner_eq_sum, mul_comm]

@[simp]
theorem frobeniusInner_zero_left {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    frobeniusInner 0 B = 0 := by
  simp [frobeniusInner_def]

@[simp]
theorem frobeniusInner_zero_right {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusInner A 0 = 0 := by
  simp [frobeniusInner_def]

theorem frobeniusInner_add_left {m n : Type*} [Fintype m] [Fintype n]
    (A₁ A₂ B : Matrix m n ℝ) :
    frobeniusInner (A₁ + A₂) B = frobeniusInner A₁ B + frobeniusInner A₂ B := by
  rw [frobeniusInner_def, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
  rfl

theorem frobeniusInner_add_right {m n : Type*} [Fintype m] [Fintype n]
    (A B₁ B₂ : Matrix m n ℝ) :
    frobeniusInner A (B₁ + B₂) = frobeniusInner A B₁ + frobeniusInner A B₂ := by
  rw [frobeniusInner_def, Matrix.mul_add, Matrix.trace_add]
  rfl

theorem frobeniusInner_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) :
    frobeniusInner (c • A) B = c * frobeniusInner A B := by
  rw [frobeniusInner_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rfl

theorem frobeniusInner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) :
    frobeniusInner A (c • B) = c * frobeniusInner A B := by
  rw [frobeniusInner_comm, frobeniusInner_smul_left, frobeniusInner_comm]

theorem frobeniusInner_self_eq_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    open scoped Matrix.Norms.Frobenius in
    frobeniusInner A A = ‖A‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusInner_eq_sum, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum : ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) = ∑ i : m, ∑ j : n, A i j * A i j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]
  rw [hsum, Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

theorem frobenius_norm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [← frobeniusInner_self_eq_norm_sq, frobeniusInner_eq_sum]
  simp only [sq]

/-- Expansion `‖A + B‖_F^2 = ‖A‖_F^2 + ‖B‖_F^2 + 2 ⟨A, B⟩_F` (`appendix_proofs.tex:72-74`). -/
theorem frobenius_norm_add_sq {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * frobeniusInner A B := by
  open scoped Matrix.Norms.Frobenius in
  simp only [← frobeniusInner_self_eq_norm_sq, frobeniusInner_add_left, frobeniusInner_add_right,
    frobeniusInner_comm B A]
  ring

private theorem transpose_mul_pinv {m s : Type*} [Fintype m] [Fintype s] (R : Matrix m s ℝ) :
    (R * R.pinv)ᵀ = R * R.pinv := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_mul_pinv R).eq

private theorem transpose_pinv_mul {m s : Type*} [Fintype m] [Fintype s] (R : Matrix m s ℝ) :
    (R.pinv * R)ᵀ = R.pinv * R := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_pinv_mul R).eq

/-- Right-projection absorption `(M R†) (R R†) = M R†` (`appendix_proofs.tex:78`). -/
theorem mul_pinv_mul_self_pinv {d m s : Type*} [Fintype m] [Fintype s]
    (M : Matrix d s ℝ) (R : Matrix m s ℝ) :
    (M * R.pinv) * (R * R.pinv) = M * R.pinv := by
  calc
    (M * R.pinv) * (R * R.pinv) = M * (R.pinv * R * R.pinv) := by
      simp only [Matrix.mul_assoc]
    _ = M * R.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]

/-- Left-nullspace fixed-point identity `Q (I - R R†) = Q` when `Q R = 0`
(`appendix_proofs.tex:78`). -/
private theorem mul_one_sub_mul_pinv_of_mul_eq_zero {d m s : Type*} [Fintype m] [Fintype s]
    [DecidableEq m] {Q : Matrix d m ℝ} {R : Matrix m s ℝ} (hQ : Q * R = 0) :
    Q * (1 - R * R.pinv) = Q := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hQ, Matrix.zero_mul, sub_zero]

/-- Complementary-projector annihilation `(M R†) (I - R R†) = 0` (`appendix_proofs.tex:79`). -/
private theorem mul_pinv_mul_one_sub_mul_pinv {d m s : Type*} [Fintype m] [Fintype s]
    [DecidableEq m] (M : Matrix d s ℝ) (R : Matrix m s ℝ) :
    (M * R.pinv) * (1 - R * R.pinv) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, mul_pinv_mul_self_pinv, sub_self]

/-- Frobenius orthogonality `⟨M R†, Q⟩_F = 0` whenever `Q R = 0`
(`appendix_proofs.tex:80-85`). -/
theorem frobeniusInner_mul_pinv_eq_zero_of_mul_eq_zero {d m s : Type*}
    [Fintype d] [Fintype m] [Fintype s] {M : Matrix d s ℝ} {Q : Matrix d m ℝ}
    {R : Matrix m s ℝ} (hQ : Q * R = 0) :
    frobeniusInner (M * R.pinv) Q = 0 := by
  classical
  have hsymm : (1 - R * R.pinv)ᵀ = 1 - R * R.pinv := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, transpose_mul_pinv]
  have hzero : (1 - R * R.pinv) * (M * R.pinv)ᵀ = 0 := by
    calc
      (1 - R * R.pinv) * (M * R.pinv)ᵀ
          = (1 - R * R.pinv)ᵀ * (M * R.pinv)ᵀ := by rw [hsymm]
      _ = ((M * R.pinv) * (1 - R * R.pinv))ᵀ := (Matrix.transpose_mul _ _).symm
      _ = 0 := by rw [mul_pinv_mul_one_sub_mul_pinv, Matrix.transpose_zero]
  calc
    frobeniusInner (M * R.pinv) Q
        = ((M * R.pinv)ᵀ * (Q * (1 - R * R.pinv))).trace := by
          rw [frobeniusInner_def, mul_one_sub_mul_pinv_of_mul_eq_zero hQ]
    _ = (((M * R.pinv)ᵀ * Q) * (1 - R * R.pinv)).trace := by rw [Matrix.mul_assoc]
    _ = ((1 - R * R.pinv) * ((M * R.pinv)ᵀ * Q)).trace := Matrix.trace_mul_comm _ _
    _ = (((1 - R * R.pinv) * (M * R.pinv)ᵀ) * Q).trace := by rw [← Matrix.mul_assoc]
    _ = 0 := by rw [hzero, Matrix.zero_mul, Matrix.trace_zero]

/-- Pythagorean decomposition `‖M R† + Q‖_F^2 = ‖M R†‖_F^2 + ‖Q‖_F^2` for `Q R = 0`
(`appendix_proofs.tex:88-90`). -/
theorem frobenius_norm_mul_pinv_add_sq_of_mul_eq_zero {d m s : Type*}
    [Fintype d] [Fintype m] [Fintype s] {M : Matrix d s ℝ} {Q : Matrix d m ℝ}
    {R : Matrix m s ℝ} (hQ : Q * R = 0) :
    open scoped Matrix.Norms.Frobenius in
    ‖M * R.pinv + Q‖ ^ 2 = ‖M * R.pinv‖ ^ 2 + ‖Q‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobenius_norm_add_sq, frobeniusInner_mul_pinv_eq_zero_of_mul_eq_zero hQ]
  ring

/-! ### 2. Linear Matrix System `ΔW * R = M` and Remark 3.2 -/

/-- Consistency of `ΔW * R = M` via the right Moore–Penrose projector `M R† R = M`. -/
theorem exists_mul_eq_iff_mul_pinv_mul {d m s : Type*} [Fintype m] [Fintype s]
    (M : Matrix d s ℝ) (R : Matrix m s ℝ) :
    (∃ ΔW : Matrix d m ℝ, ΔW * R = M) ↔ M * R.pinv * R = M := by
  refine ⟨fun ⟨ΔW, hΔW⟩ ↦ ?_, fun h ↦ ⟨M * R.pinv, h⟩⟩
  rw [← hΔW, Matrix.mul_assoc ΔW, Matrix.mul_assoc ΔW, Matrix.mul_pinv_mul_self]

/-- Row-space solvability condition (`res1.tex:157-161`): `ΔW * R = M` admits an exact solution
if and only if `rowspace(M) ⊆ rowspace(R)` (expressed as `range(Mᵀ) ≤ range(Rᵀ)`). -/
theorem exists_mul_eq_iff_range_transpose_le {d m s : Type*} [Fintype d] [Fintype m]
    (M : Matrix d s ℝ) (R : Matrix m s ℝ) :
    (∃ ΔW : Matrix d m ℝ, ΔW * R = M) ↔
      LinearMap.range Mᵀ.mulVecLin ≤ LinearMap.range Rᵀ.mulVecLin := by
  constructor
  · rintro ⟨ΔW, rfl⟩ _ ⟨x, rfl⟩
    refine ⟨ΔWᵀ *ᵥ x, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.transpose_mul, Matrix.mulVec_mulVec]
  · intro hrange
    classical
    have hrow : ∀ i : d, ∃ w : m → ℝ, Rᵀ *ᵥ w = Mᵀ *ᵥ Pi.single i 1 := by
      intro i
      obtain ⟨w, hw⟩ := hrange ⟨Pi.single i 1, rfl⟩
      exact ⟨w, hw⟩
    refine ⟨Matrix.of fun i k ↦ (hrow i).choose k, ?_⟩
    ext i j
    have hi := congr_fun (hrow i).choose_spec j
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm] using hi

/-- Affine solution-set parameterization `ΔW * R = M ↔ ∃ Q, Q * R = 0 ∧ ΔW = M * R.pinv + Q`
when `M * R.pinv * R = M` (`appendix_proofs.tex:64-68`). -/
theorem mul_eq_iff_exists_eq_mul_pinv_add {d m s : Type*} [Fintype m] [Fintype s]
    {M : Matrix d s ℝ} {R : Matrix m s ℝ} (hFeas : M * R.pinv * R = M) (ΔW : Matrix d m ℝ) :
    ΔW * R = M ↔ ∃ Q : Matrix d m ℝ, Q * R = 0 ∧ ΔW = M * R.pinv + Q := by
  constructor
  · intro hΔW
    refine ⟨ΔW - M * R.pinv, ?_, (add_sub_cancel (M * R.pinv) ΔW).symm⟩
    rw [Matrix.sub_mul, hΔW, hFeas, sub_self]
  · rintro ⟨Q, hQ, rfl⟩
    rw [Matrix.add_mul, hFeas, hQ, add_zero]

/-- Exact minimum-Frobenius-norm optimality and uniqueness of `M * R.pinv` among all solutions to
`ΔW * R = M` (`appendix_proofs.tex:88-94`). -/
theorem frobenius_norm_mul_pinv_le_of_mul_eq {d m s : Type*} [Fintype d] [Fintype m] [Fintype s]
    {M : Matrix d s ℝ} {R : Matrix m s ℝ} {ΔW : Matrix d m ℝ} (hΔW : ΔW * R = M) :
    open scoped Matrix.Norms.Frobenius in
    ‖M * R.pinv‖ ^ 2 ≤ ‖ΔW‖ ^ 2 ∧
      ‖M * R.pinv‖ ≤ ‖ΔW‖ ∧
      (‖ΔW‖ ^ 2 = ‖M * R.pinv‖ ^ 2 ↔ ΔW = M * R.pinv) ∧
      (‖ΔW‖ = ‖M * R.pinv‖ ↔ ΔW = M * R.pinv) := by
  open scoped Matrix.Norms.Frobenius in
  have hFeas : M * R.pinv * R = M := (exists_mul_eq_iff_mul_pinv_mul M R).mp ⟨ΔW, hΔW⟩
  let Q : Matrix d m ℝ := ΔW - M * R.pinv
  have hQ : Q * R = 0 := by rw [Matrix.sub_mul, hΔW, hFeas, sub_self]
  have hdecomp : ΔW = M * R.pinv + Q := (add_sub_cancel (M * R.pinv) ΔW).symm
  have hpyth : ‖ΔW‖ ^ 2 = ‖M * R.pinv‖ ^ 2 + ‖Q‖ ^ 2 := by
    rw [hdecomp, frobenius_norm_mul_pinv_add_sq_of_mul_eq_zero hQ]
  have hsq_le : ‖M * R.pinv‖ ^ 2 ≤ ‖ΔW‖ ^ 2 := by
    rw [hpyth]
    exact le_add_of_nonneg_right (sq_nonneg ‖Q‖)
  have hle : ‖M * R.pinv‖ ≤ ‖ΔW‖ := by
    nlinarith [norm_nonneg (M * R.pinv), norm_nonneg ΔW]
  have hQ_zero : Q = 0 ↔ ΔW = M * R.pinv := sub_eq_zero
  have hsq_eq : ‖ΔW‖ ^ 2 = ‖M * R.pinv‖ ^ 2 ↔ ΔW = M * R.pinv := by
    rw [hpyth, add_eq_left, sq_eq_zero_iff, norm_eq_zero, hQ_zero]
  have heq : ‖ΔW‖ = ‖M * R.pinv‖ ↔ ΔW = M * R.pinv := by
    refine ⟨fun h ↦ hsq_eq.mp (by rw [h]), fun h ↦ by rw [h]⟩
  exact ⟨hsq_le, hle, hsq_eq, heq⟩

/-- Unconditional Pythagorean residual decomposition
`‖ΔW R - M‖_F^2 = ‖(M R†) R - M‖_F^2 + ‖(ΔW - M R†) R‖_F^2` for arbitrary `M` and `R`. -/
theorem frobenius_norm_mul_sub_sq {d m s : Type*} [Fintype d] [Fintype m] [Fintype s]
    (M : Matrix d s ℝ) (R : Matrix m s ℝ) (ΔW : Matrix d m ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖ΔW * R - M‖ ^ 2 = ‖(M * R.pinv) * R - M‖ ^ 2 + ‖(ΔW - M * R.pinv) * R‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hsplit : ΔW * R - M = ((M * R.pinv) * R - M) + (ΔW - M * R.pinv) * R := by
    rw [Matrix.sub_mul]
    abel
  have hRpinvR_mul_Rtranspose : (R.pinv * R) * Rᵀ = Rᵀ := by
    calc
      (R.pinv * R) * Rᵀ = (R.pinv * R)ᵀ * Rᵀ := by rw [transpose_pinv_mul]
      _ = (R * (R.pinv * R))ᵀ := (Matrix.transpose_mul R (R.pinv * R)).symm
      _ = (R * R.pinv * R)ᵀ := by rw [Matrix.mul_assoc]
      _ = Rᵀ := by rw [Matrix.mul_pinv_mul_self]
  have hres_mul_Rtranspose : ((M * R.pinv) * R - M) * Rᵀ = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc M R.pinv R, Matrix.mul_assoc M (R.pinv * R) Rᵀ,
      hRpinvR_mul_Rtranspose, sub_self]
  have horth : frobeniusInner ((M * R.pinv) * R - M) ((ΔW - M * R.pinv) * R) = 0 := by
    have hT : R * (M * R.pinv * R - M)ᵀ = 0 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
        congr_arg Matrix.transpose hres_mul_Rtranspose
    calc
      frobeniusInner (M * R.pinv * R - M) ((ΔW - M * R.pinv) * R)
          = ((M * R.pinv * R - M)ᵀ * ((ΔW - M * R.pinv) * R)).trace :=
            frobeniusInner_def _ _
      _ = (((M * R.pinv * R - M)ᵀ * (ΔW - M * R.pinv)) * R).trace := by
            rw [← Matrix.mul_assoc]
      _ = (R * ((M * R.pinv * R - M)ᵀ * (ΔW - M * R.pinv))).trace :=
            Matrix.trace_mul_comm _ R
      _ = ((R * (M * R.pinv * R - M)ᵀ) * (ΔW - M * R.pinv)).trace := by
            rw [← Matrix.mul_assoc]
      _ = 0 := by rw [hT, Matrix.zero_mul, Matrix.trace_zero]
  rw [hsplit, frobenius_norm_add_sq, horth]
  ring

/-- Remark 3.2 (`res1.tex:156-165`): unconditionally for any `M` and `R` (even when
`rowspace(M) ⊈ rowspace(R)`), `ΔW_star = M * R.pinv` minimizes the least-squares residual
`‖ΔW * R - M‖_F^2`, and among all least-squares minimizers it is the unique matrix of minimal
Frobenius norm. -/
theorem remark_rowspace_leastSquares {d m s : Type*} [Fintype d] [Fintype m] [Fintype s]
    (M : Matrix d s ℝ) (R : Matrix m s ℝ) :
    open scoped Matrix.Norms.Frobenius in
    (∀ ΔW : Matrix d m ℝ, ‖(M * R.pinv) * R - M‖ ^ 2 ≤ ‖ΔW * R - M‖ ^ 2) ∧
      (∀ ΔW : Matrix d m ℝ,
        (‖ΔW * R - M‖ = ‖(M * R.pinv) * R - M‖ ↔ ΔW * R = M * (R.pinv * R)) ∧
        (‖ΔW * R - M‖ = ‖(M * R.pinv) * R - M‖ →
          ‖M * R.pinv‖ ≤ ‖ΔW‖ ∧ (‖ΔW‖ = ‖M * R.pinv‖ ↔ ΔW = M * R.pinv))) := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨fun ΔW ↦ ?_, fun ΔW ↦ ?_⟩
  · rw [frobenius_norm_mul_sub_sq M R ΔW]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · have hmin_iff : ‖ΔW * R - M‖ = ‖(M * R.pinv) * R - M‖ ↔ (ΔW - M * R.pinv) * R = 0 := by
      constructor
      · intro h
        have hsq : ‖ΔW * R - M‖ ^ 2 = ‖(M * R.pinv) * R - M‖ ^ 2 := by rw [h]
        rw [frobenius_norm_mul_sub_sq M R ΔW, add_eq_left, sq_eq_zero_iff, norm_eq_zero] at hsq
        exact hsq
      · intro h0
        have hsq : ‖ΔW * R - M‖ ^ 2 = ‖(M * R.pinv) * R - M‖ ^ 2 := by
          rw [frobenius_norm_mul_sub_sq M R ΔW, h0, norm_zero]
          ring
        nlinarith [norm_nonneg (ΔW * R - M), norm_nonneg ((M * R.pinv) * R - M)]
    have heq_iff : (ΔW - M * R.pinv) * R = 0 ↔ ΔW * R = M * (R.pinv * R) := by
      rw [Matrix.sub_mul, Matrix.mul_assoc M R.pinv R, sub_eq_zero]
    refine ⟨hmin_iff.trans heq_iff, fun hmin ↦ ?_⟩
    have hQ : (ΔW - M * R.pinv) * R = 0 := hmin_iff.mp hmin
    have hdecomp : ΔW = M * R.pinv + (ΔW - M * R.pinv) := (add_sub_cancel (M * R.pinv) ΔW).symm
    have hpyth : ‖ΔW‖ ^ 2 = ‖M * R.pinv‖ ^ 2 + ‖ΔW - M * R.pinv‖ ^ 2 := by
      conv_lhs => rw [hdecomp]
      exact frobenius_norm_mul_pinv_add_sq_of_mul_eq_zero hQ
    have hle : ‖M * R.pinv‖ ≤ ‖ΔW‖ := by
      have : ‖M * R.pinv‖ ^ 2 ≤ ‖ΔW‖ ^ 2 := by
        rw [hpyth]
        exact le_add_of_nonneg_right (sq_nonneg _)
      nlinarith [norm_nonneg (M * R.pinv), norm_nonneg ΔW]
    refine ⟨hle, ?_⟩
    constructor
    · intro hnorm
      have hsq0 : ‖ΔW - M * R.pinv‖ ^ 2 = 0 := by linarith [congr_arg (· ^ 2) hnorm]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    · intro hEq
      rw [hEq]

/-! ### 3. Theorem 3.1: Closed-Form Optimal Single-Layer Perturbation and Counterexample -/

/-- Closed-form single-layer perturbation `ΔW_N* := Δh_{N:M}^{-1}(Ỹ, Y; θ) (h_{1:N-1}(X))†`
from Equation `(1)` of Theorem 3.1 (`res1.tex:148-151`). -/
noncomputable def optimalSingleLayerPerturb {M s dN : ℕ} [NeZero M] {dims : ℕ → ℕ}
    (invFun : Matrix (Fin (dims M)) (Fin s) ℝ → Matrix (Fin dN) (Fin s) ℝ)
    (θ : LayerWeights M dims) (σ : ℝ → ℝ) (N : Fin M)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ)
    (Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ) :
    Matrix (Fin dN) (Fin (dims N.1)) ℝ :=
  preimageDiff invFun Y_tilde (evalBatch θ σ X) * (upstreamMap θ σ N X).pinv

theorem optimalSingleLayerPerturb_def {M s dN : ℕ} [NeZero M] {dims : ℕ → ℕ}
    (invFun : Matrix (Fin (dims M)) (Fin s) ℝ → Matrix (Fin dN) (Fin s) ℝ)
    (θ : LayerWeights M dims) (σ : ℝ → ℝ) (N : Fin M)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ)
    (Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ) :
    optimalSingleLayerPerturb invFun θ σ N X Y_tilde =
      preimageDiff invFun Y_tilde (evalBatch θ σ X) * (upstreamMap θ σ N X).pinv := by rfl

/-- Theorem 3.1 (`\label{thm:invertible-activation}`, `res1.tex:129-153`): when the downstream map
`h_{N:M}` is locally invertible on `U` onto `V` via `invFun`, `W_N h_{1:N-1}(X) ∈ U`, `Ỹ ∈ V`, and
the row-space condition of Remark 3.2 holds, `ΔW_star` keeps the perturbed pre-activation in `U`,
realizes `Ỹ` exactly, and uniquely minimizes `‖ΔW‖_F^2` over all perturbations whose layer-`N`
pre-activation remains in `U` and realizes `Ỹ`. -/
theorem thm_invertible_activation {M s : ℕ} [NeZero M] {dims : ℕ → ℕ}
    (θ : LayerWeights M dims) (σ : ℝ → ℝ) (N : Fin M)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ)
    (Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ)
    {U : Set (Matrix (Fin (dims (N.1 + 1))) (Fin s) ℝ)}
    {V : Set (Matrix (Fin (dims M)) (Fin s) ℝ)}
    {invFun : Matrix (Fin (dims M)) (Fin s) ℝ → Matrix (Fin (dims (N.1 + 1))) (Fin s) ℝ}
    (hInv : IsLocalInverseOn (downstreamMap θ σ N) U V invFun)
    (hZ : θ N * upstreamMap θ σ N X ∈ U)
    (hY : Y_tilde ∈ V)
    (hFeas : preimageDiff invFun Y_tilde (evalBatch θ σ X) *
      (upstreamMap θ σ N X).pinv * upstreamMap θ σ N X =
      preimageDiff invFun Y_tilde (evalBatch θ σ X)) :
    let ΔW_star := optimalSingleLayerPerturb invFun θ σ N X Y_tilde
    (θ N + ΔW_star) * upstreamMap θ σ N X ∈ U ∧
      evalBatch (perturbLayer θ N ΔW_star) σ X = Y_tilde ∧
      ∀ ΔW : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ,
        (θ N + ΔW) * upstreamMap θ σ N X ∈ U →
        evalBatch (perturbLayer θ N ΔW) σ X = Y_tilde →
        (open scoped Matrix.Norms.Frobenius in
          ‖ΔW_star‖ ^ 2 ≤ ‖ΔW‖ ^ 2 ∧ (‖ΔW‖ ^ 2 = ‖ΔW_star‖ ^ 2 ↔ ΔW = ΔW_star)) := by
  obtain ⟨_, hBij, hLeft, hRight⟩ := isLocalInverseOn_iff.mp hInv
  let R := upstreamMap θ σ N X
  have hinvY : invFun (evalBatch θ σ X) = θ N * R := by
    rw [evalBatch_eq_downstream_upstream θ σ N X]
    exact hLeft hZ
  have hinvY_tilde_mem : invFun Y_tilde ∈ U := by
    obtain ⟨Z_star, hZ_starU, rfl⟩ := hBij.surjOn hY
    rw [hLeft hZ_starU]
    exact hZ_starU
  have hstar_mul :
      (θ N + optimalSingleLayerPerturb invFun θ σ N X Y_tilde) * R = invFun Y_tilde := by
    rw [Matrix.add_mul, optimalSingleLayerPerturb_def, hFeas, preimageDiff_def, hinvY,
      add_sub_cancel]
  refine ⟨hstar_mul.symm ▸ hinvY_tilde_mem, ?_, ?_⟩
  · rw [evalBatch_perturbLayer, hstar_mul]
    exact hRight hY
  · intro ΔW hΔWU hΔWY
    rw [evalBatch_perturbLayer] at hΔWY
    have hZ_eq : (θ N + ΔW) * R = invFun Y_tilde := by
      rw [← hΔWY]
      exact (hLeft hΔWU).symm
    have hΔW_mul : ΔW * R = preimageDiff invFun Y_tilde (evalBatch θ σ X) := by
      calc
        ΔW * R = (θ N + ΔW) * R - θ N * R := by rw [Matrix.add_mul, add_sub_cancel_left]
        _ = invFun Y_tilde - invFun (evalBatch θ σ X) := by rw [hZ_eq, hinvY]
        _ = preimageDiff invFun Y_tilde (evalBatch θ σ X) := (preimageDiff_def _ _ _).symm
    have hopt := frobenius_norm_mul_pinv_le_of_mul_eq hΔW_mul
    exact ⟨hopt.1, hopt.2.2.1⟩

/-- Global-left-inverse specialization of Theorem 3.1: when `invFun` is a global left inverse of
`downstreamMap θ σ N` (for instance at the final layer `N = Fin.last M'` where `downstreamMap` is
`id`, or when all downstream activations and weights are injective) and `Ỹ` is realizable at layer
`N`, `ΔW_star` achieves `Ỹ` and uniquely minimizes `‖ΔW‖_F^2` globally over all `ΔW` with no
domain-membership restriction. -/
theorem thm_invertible_activation_global {M s : ℕ} [NeZero M] {dims : ℕ → ℕ}
    (θ : LayerWeights M dims) (σ : ℝ → ℝ) (N : Fin M)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ)
    (Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ)
    {invFun : Matrix (Fin (dims M)) (Fin s) ℝ → Matrix (Fin (dims (N.1 + 1))) (Fin s) ℝ}
    (hLeft : Function.LeftInverse invFun (downstreamMap θ σ N))
    (hReal : ∃ ΔW₀, evalBatch (perturbLayer θ N ΔW₀) σ X = Y_tilde) :
    let ΔW_star := optimalSingleLayerPerturb invFun θ σ N X Y_tilde
    evalBatch (perturbLayer θ N ΔW_star) σ X = Y_tilde ∧
      ∀ ΔW : Matrix (Fin (dims (N.1 + 1))) (Fin (dims N.1)) ℝ,
        evalBatch (perturbLayer θ N ΔW) σ X = Y_tilde →
        (open scoped Matrix.Norms.Frobenius in
          ‖ΔW_star‖ ^ 2 ≤ ‖ΔW‖ ^ 2 ∧ (‖ΔW‖ ^ 2 = ‖ΔW_star‖ ^ 2 ↔ ΔW = ΔW_star)) := by
  obtain ⟨ΔW₀, hΔW₀⟩ := hReal
  rw [evalBatch_perturbLayer] at hΔW₀
  have hInv : IsLocalInverseOn (downstreamMap θ σ N) Set.univ
      (Set.range (downstreamMap θ σ N)) invFun := by
    rw [isLocalInverseOn_iff]
    refine ⟨isOpen_univ, ?_, fun Z _ ↦ hLeft Z, ?_⟩
    · refine ⟨Set.mapsTo_range _ _, hLeft.injective.injOn, ?_⟩
      rintro _ ⟨Z, rfl⟩
      exact ⟨Z, Set.mem_univ Z, rfl⟩
    · rintro _ ⟨Z, rfl⟩
      rw [hLeft Z]
  have hDiff : preimageDiff invFun Y_tilde (evalBatch θ σ X) =
      ΔW₀ * upstreamMap θ σ N X := by
    rw [preimageDiff_def, ← hΔW₀, evalBatch_eq_downstream_upstream θ σ N X,
      hLeft ((θ N + ΔW₀) * upstreamMap θ σ N X), hLeft (θ N * upstreamMap θ σ N X),
      Matrix.add_mul, add_sub_cancel_left]
  have hFeas : preimageDiff invFun Y_tilde (evalBatch θ σ X) *
      (upstreamMap θ σ N X).pinv * upstreamMap θ σ N X =
      preimageDiff invFun Y_tilde (evalBatch θ σ X) :=
    (exists_mul_eq_iff_mul_pinv_mul _ _).mp ⟨ΔW₀, hDiff.symm⟩
  have hmain := thm_invertible_activation θ σ N X Y_tilde hInv (Set.mem_univ _)
    ⟨(θ N + ΔW₀) * upstreamMap θ σ N X, hΔW₀⟩ hFeas
  exact ⟨hmain.2.1, fun ΔW hΔW ↦ hmain.2.2 ΔW (Set.mem_univ _) hΔW⟩

/-- Strict monotonicity of the smooth polynomial activation `x ↦ x - x^4` on `(-1, 31/50)`. -/
theorem strictMonoOn_sub_pow_four :
    StrictMonoOn (fun x : ℝ ↦ x - x ^ 4) (Set.Ioo (-1 : ℝ) (31 / 50)) := by
  rintro a ⟨ha_lo, ha_hi⟩ b ⟨hb_lo, hb_hi⟩ hab
  have hfac : (b - b ^ 4) - (a - a ^ 4) = (b - a) * (1 - (a + b) * (a ^ 2 + b ^ 2)) := by ring
  have hba : 0 < b - a := sub_pos.mpr hab
  have hlt1 : (a + b) * (a ^ 2 + b ^ 2) < 1 := by
    by_cases hsum : a + b ≤ 0
    · have hsq_nonneg : 0 ≤ a ^ 2 + b ^ 2 := add_nonneg (sq_nonneg a) (sq_nonneg b)
      linarith [mul_nonpos_of_nonpos_of_nonneg hsum hsq_nonneg]
    · push Not at hsum
      have ha_gt : -31 / 50 < a := by linarith
      have ha_sq : a ^ 2 < (31 / 50 : ℝ) ^ 2 := by nlinarith
      have hb_sq : b ^ 2 < (31 / 50 : ℝ) ^ 2 := by nlinarith
      nlinarith
  have hpos : 0 < (b - a) * (1 - (a + b) * (a ^ 2 + b ^ 2)) :=
    mul_pos hba (sub_pos.mpr hlt1)
  linarith

/-- Nonlocal counterexample to the unrestricted global optimization statement of Theorem 3.1
(`res1.tex:129-153`, `appendix_proofs.tex:47-50`): in a concrete 2-layer, width-2, 2-sample network
with smooth activation `σ(x) = x - x^4`, `downstreamMap θ σ 0` is locally invertible on the open
box `U = (-1, 31/50)^{2×2}` onto `V = downstreamMap θ σ 0 '' U`, `Z ∈ U`, `Ỹ ∈ V`, row-space
feasibility holds, and `Ỹ` is a valid selective class-reassignment target flipping sample `0` away
from class `0` while preserving sample `1`; yet `ΔW_alt` jumps outside `U` to `3/5 + 2/5 = 1`
(`1 - 1^4 = 0`) and realizes `Ỹ` with strictly smaller Frobenius norm (`4 / 25 < 9 / 25`) than the
pseudoinverse formula `optimalSingleLayerPerturb`. -/
theorem thm_invertible_activation_nonlocal_counterexample :
    ∃ (θ : LayerWeights 2 (fun _ ↦ 2))
      (X Y_tilde : Matrix (Fin 2) (Fin 2) ℝ)
      (U V : Set (Matrix (Fin 2) (Fin 2) ℝ))
      (invFun : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (ΔW_alt : Matrix (Fin 2) (Fin 2) ℝ),
      let σ : ℝ → ℝ := fun x ↦ x - x ^ 4
      IsLocalInverseOn (downstreamMap θ σ 0) U V invFun ∧
      θ 0 * upstreamMap θ σ 0 X ∈ U ∧
      Y_tilde ∈ V ∧
      preimageDiff invFun Y_tilde (evalBatch θ σ X) *
        (upstreamMap θ σ 0 X).pinv * upstreamMap θ σ 0 X =
        preimageDiff invFun Y_tilde (evalBatch θ σ X) ∧
      IsSelectiveClassTarget (evalBatch θ σ X) Y_tilde {0} 0 (by decide) ∧
      evalBatch (perturbLayer θ 0 ΔW_alt) σ X = Y_tilde ∧
      (open scoped Matrix.Norms.Frobenius in
        ‖ΔW_alt‖ ^ 2 < ‖optimalSingleLayerPerturb invFun θ σ 0 X Y_tilde‖ ^ 2) := by
  classical
  let σ : ℝ → ℝ := fun x ↦ x - x ^ 4
  let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 5 : ℝ), 0], ![1 / 5, 1 / 2]]
  let θ : LayerWeights 2 (fun _ ↦ 2) := fun l ↦ if l = 0 then W₁ else 1
  let X : Matrix (Fin 2) (Fin 2) ℝ := 1
  let U : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    {Z | ∀ i j, Z i j ∈ Set.Ioo (-1 : ℝ) (31 / 50)}
  let f : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := downstreamMap θ σ 0
  let V : Set (Matrix (Fin 2) (Fin 2) ℝ) := f '' U
  let invFun : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun Y ↦ if h : ∃ Z ∈ U, f Z = Y then h.choose else 0
  let Z_target : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![1 / 5, 1 / 2]]
  let Y_tilde : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(0 : ℝ), 0], ![1 / 5 - (1 / 5) ^ 4, 1 / 2 - (1 / 2) ^ 4]]
  let ΔW_alt : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 / 5 : ℝ), 0], ![0, 0]]
  have hf_eq : ∀ Z : Matrix (Fin 2) (Fin 2) ℝ, f Z = entrywiseAct σ Z := by
    intro Z
    change downstreamMap θ σ ⟨0, by decide⟩ Z = entrywiseAct σ Z
    rw [downstreamMap_step θ σ ⟨0, by decide⟩ (by decide) Z]
    have hθ1 : θ ⟨1, by decide⟩ = 1 := by
      have hne : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
      simp only [θ, hne, ↓reduceIte]
    rw [hθ1, Matrix.one_mul]
    exact downstreamMap_last θ σ (entrywiseAct σ Z)
  have hup0 : upstreamMap θ σ 0 X = 1 := upstreamMap_zero (by decide) θ σ X
  have hθ0 : θ 0 = W₁ := by simp only [θ, ↓reduceIte]
  have hOpenU : IsOpen U := by
    have hEq : U = ⋂ i : Fin 2, ⋂ j : Fin 2,
        (fun Z : Matrix (Fin 2) (Fin 2) ℝ ↦ Z i j) ⁻¹' Set.Ioo (-1 : ℝ) (31 / 50) := by
      ext Z
      simp [U]
    rw [hEq]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
    exact isOpen_Ioo.preimage ((continuous_apply j).comp (continuous_apply i))
  have hInjU : Set.InjOn f U := by
    intro Z₁ hZ₁ Z₂ hZ₂ hEq
    rw [hf_eq, hf_eq] at hEq
    ext i j
    have hij := congr_fun (congr_fun hEq i) j
    rw [entrywiseAct_apply, entrywiseAct_apply] at hij
    exact strictMonoOn_sub_pow_four.injOn (hZ₁ i j) (hZ₂ i j) hij
  have hLeftU : Set.LeftInvOn invFun f U := by
    intro Z hZU
    have hex : ∃ Z' ∈ U, f Z' = f Z := ⟨Z, hZU, rfl⟩
    have hchoose : invFun (f Z) = hex.choose := by
      change (if h : ∃ Z' ∈ U, f Z' = f Z then h.choose else 0) = hex.choose
      simp only [hex, ↓reduceDIte]
    rw [hchoose]
    exact hInjU hex.choose_spec.1 hZU hex.choose_spec.2
  have hRightV : Set.RightInvOn invFun f V := by
    rintro _ ⟨Z, hZU, rfl⟩
    rw [hLeftU hZU]
  have hInv : IsLocalInverseOn f U V invFun :=
    isLocalInverseOn_iff.mpr ⟨hOpenU, hInjU.bijOn_image, hLeftU, hRightV⟩
  have hW₁_mem : W₁ ∈ U := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [W₁] <;> norm_num
  have hZ_mem : θ 0 * upstreamMap θ σ 0 X ∈ U := by
    rw [hθ0, hup0, Matrix.mul_one]
    exact hW₁_mem
  have hZ_target_mem : Z_target ∈ U := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Z_target] <;> norm_num
  have hf_Z_target : f Z_target = Y_tilde := by
    rw [hf_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [entrywiseAct_apply, σ, Z_target, Y_tilde]
  have hY_mem : Y_tilde ∈ V := ⟨Z_target, hZ_target_mem, hf_Z_target⟩
  have hFeas : preimageDiff invFun Y_tilde (evalBatch θ σ X) *
      (upstreamMap θ σ 0 X).pinv * upstreamMap θ σ 0 X =
      preimageDiff invFun Y_tilde (evalBatch θ σ X) := by
    rw [hup0, Matrix.pinv_one, Matrix.mul_one, Matrix.mul_one]
  have heval_orig : evalBatch θ σ X = entrywiseAct σ W₁ := by
    rw [evalBatch_eq_downstream_upstream θ σ 0 X, hθ0, hup0, Matrix.mul_one]
    exact hf_eq W₁
  have hSel : IsSelectiveClassTarget (evalBatch θ σ X) Y_tilde {0} 0 (by decide) := by
    rw [isSelectiveClassTarget_iff]
    refine ⟨?_, ?_⟩
    · intro j hj
      rw [Finset.mem_singleton] at hj
      subst hj
      rw [logitMargin_neg_iff]
      refine ⟨1, by decide, ?_⟩
      simp [Y_tilde]
      norm_num
    · intro j hj i
      fin_cases j
      · exact absurd (Finset.mem_singleton_self 0) hj
      · rw [heval_orig, entrywiseAct_apply]
        fin_cases i <;> simp [Y_tilde, W₁, σ]
  have heval_alt : evalBatch (perturbLayer θ 0 ΔW_alt) σ X = Y_tilde := by
    rw [evalBatch_perturbLayer, hθ0, hup0, Matrix.mul_one]
    change f (W₁ + ΔW_alt) = Y_tilde
    rw [hf_eq (W₁ + ΔW_alt)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [entrywiseAct_apply, W₁, ΔW_alt, Y_tilde, σ]; norm_num
  have hstar_eq : optimalSingleLayerPerturb invFun θ σ 0 X Y_tilde =
      Matrix.of ![![(-3 / 5 : ℝ), 0], ![0, 0]] := by
    rw [optimalSingleLayerPerturb_def, hup0, Matrix.pinv_one, Matrix.mul_one, preimageDiff_def]
    have hinv_tilde : invFun Y_tilde = Z_target := by
      rw [← hf_Z_target]
      exact hLeftU hZ_target_mem
    have hinv_orig : invFun (evalBatch θ σ X) = W₁ := by
      rw [evalBatch_eq_downstream_upstream θ σ 0 X, hθ0, hup0, Matrix.mul_one]
      exact hLeftU hW₁_mem
    rw [hinv_tilde, hinv_orig]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z_target, W₁]; norm_num
  have hnorm_lt : open scoped Matrix.Norms.Frobenius in
      ‖ΔW_alt‖ ^ 2 < ‖optimalSingleLayerPerturb invFun θ σ 0 X Y_tilde‖ ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [hstar_eq, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
    simp [Fin.sum_univ_two, ΔW_alt]
    norm_num
  exact ⟨θ, X, Y_tilde, U, V, invFun, ΔW_alt,
    hInv, hZ_mem, hY_mem, hFeas, hSel, heval_alt, hnorm_lt⟩

/-! ### 4. Section 3.2: Low-Rank Structure and Perturbation Sensitivity -/

/-- Section 3.2 low-rank sensitivity bound (`res1.tex:174-185`): when the layer-`N` pre-image
difference vanishes outside a subset `S` of sample columns, the optimal single-layer perturbation
satisfies `rank(ΔW_N*) ≤ min(|S|, rank(h_{1:N-1}(X)))`. -/
theorem rank_optimalSingleLayerPerturb_le {M s dN : ℕ} [NeZero M] {dims : ℕ → ℕ}
    (invFun : Matrix (Fin (dims M)) (Fin s) ℝ → Matrix (Fin dN) (Fin s) ℝ)
    (θ : LayerWeights M dims) (σ : ℝ → ℝ) (N : Fin M)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ)
    (Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ)
    (S : Finset (Fin s))
    (hSupp : ∀ j ∉ S, ∀ i : Fin dN,
      preimageDiff invFun Y_tilde (evalBatch θ σ X) i j = 0) :
    (optimalSingleLayerPerturb invFun θ σ N X Y_tilde).rank ≤
      min S.card (upstreamMap θ σ N X).rank := by
  let D := preimageDiff invFun Y_tilde (evalBatch θ σ X)
  let R := upstreamMap θ σ N X
  let D_S : Matrix (Fin dN) ↥S ℝ := fun i j ↦ D i j.1
  let E_S : Matrix ↥S (Fin s) ℝ := fun j k ↦ if j.1 = k then 1 else 0
  have hD_fac : D = D_S * E_S := by
    ext i k
    change D i k = ∑ j : ↥S, D_S i j * E_S j k
    simp only [D_S, E_S]
    by_cases hk : k ∈ S
    · rw [Finset.sum_eq_single (⟨k, hk⟩ : ↥S)]
      · simp
      · intro j _ hjk
        have hval : j.1 ≠ k := fun h ↦ hjk (Subtype.ext h)
        simp [hval]
      · intro habs
        exact absurd (Finset.mem_univ (⟨k, hk⟩ : ↥S)) habs
    · have hk0 : D i k = 0 := hSupp k hk i
      rw [hk0, Finset.sum_eq_zero]
      intro j _
      have hval : j.1 ≠ k := fun h ↦ hk (h ▸ j.2)
      simp [hval]
  rw [optimalSingleLayerPerturb_def]
  refine le_min ?_ ?_
  · calc
      (D * R.pinv).rank = (D_S * (E_S * R.pinv)).rank := by
        rw [hD_fac, Matrix.mul_assoc]
      _ ≤ D_S.rank := Matrix.rank_mul_le_left D_S (E_S * R.pinv)
      _ ≤ Fintype.card ↥S := Matrix.rank_le_card_width D_S
      _ = S.card := Fintype.card_coe S
  · calc
      (D * R.pinv).rank ≤ R.pinv.rank := Matrix.rank_mul_le_right D R.pinv
      _ = R.rank := Matrix.rank_pinv R

/-- Final-layer specialization of Section 3.2 (`res1.tex:174-185`): any selective class target on
sample subset `S` induces a final-layer optimal perturbation of rank at most
`min(|S|, rank(h_{1:M-1}(X)))`. -/
theorem rank_optimalSingleLayerPerturb_last_of_isSelectiveClassTarget {M' s : ℕ} {dims : ℕ → ℕ}
    (θ : LayerWeights (M' + 1) dims) (σ : ℝ → ℝ)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ)
    (Y_tilde : Matrix (Fin (dims (M' + 1))) (Fin s) ℝ)
    (S : Finset (Fin s)) (t : Fin (dims (M' + 1)))
    (ht : (Finset.univ.erase t).Nonempty)
    (hSel : IsSelectiveClassTarget (evalBatch θ σ X) Y_tilde S t ht) :
    (optimalSingleLayerPerturb id θ σ (Fin.last M') X Y_tilde).rank ≤
      min S.card (upstreamMap θ σ (Fin.last M') X).rank := by
  refine rank_optimalSingleLayerPerturb_le id θ σ (Fin.last M') X Y_tilde S ?_
  intro j hj i
  rw [preimageDiff_apply, id_eq, id_eq, (isSelectiveClassTarget_iff.mp hSel).2 j hj i, sub_self]

/-! ### 5. Theorem A.1: Rank-`k` Target-Restricted Truncated Pseudoinverse -/

/-- Leading `k` left singular vectors `U_k ∈ ℝ^{m × k}` extracted from a compact SVD
`D : Matrix.CompactSVD m s r` (`appendix_proofs.tex:16-17`). -/
def compactSVDLeftCols {m s r k : ℕ} (D : Matrix.CompactSVD m s r) (hk : k ≤ r) :
    Matrix (Fin m) (Fin k) ℝ :=
  D.U.submatrix id (Fin.castLE hk)

theorem compactSVDLeftCols_def {m s r k : ℕ} (D : Matrix.CompactSVD m s r) (hk : k ≤ r) :
    compactSVDLeftCols D hk = D.U.submatrix id (Fin.castLE hk) := by rfl

/-- Leading `k` right singular vectors `V_k ∈ ℝ^{s × k}` extracted from a compact SVD
`D : Matrix.CompactSVD m s r` (`appendix_proofs.tex:16-17`). -/
def compactSVDRightCols {m s r k : ℕ} (D : Matrix.CompactSVD m s r) (hk : k ≤ r) :
    Matrix (Fin s) (Fin k) ℝ :=
  D.V.submatrix id (Fin.castLE hk)

theorem compactSVDRightCols_def {m s r k : ℕ} (D : Matrix.CompactSVD m s r) (hk : k ≤ r) :
    compactSVDRightCols D hk = D.V.submatrix id (Fin.castLE hk) := by rfl

/-- Inverse leading singular-value diagonal `Σ_k^{-1} = diag(σ_1^{-1}, …, σ_k^{-1})`
(`appendix_proofs.tex:18, 36`). -/
noncomputable def compactSVDDiagInv {m s r k : ℕ} (D : Matrix.CompactSVD m s r) (hk : k ≤ r) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal (fun i : Fin k ↦ (D.s (Fin.castLE hk i))⁻¹)

theorem compactSVDDiagInv_def {m s r k : ℕ} (D : Matrix.CompactSVD m s r) (hk : k ≤ r) :
    compactSVDDiagInv D hk = Matrix.diagonal (fun i : Fin k ↦ (D.s (Fin.castLE hk i))⁻¹) := by rfl

/-- Rank-`k` truncated pseudoinverse `R_k† := V_k Σ_k^{-1} U_kᵀ` (`appendix_proofs.tex:35-38`). -/
noncomputable def truncatedPinv {m s r k : ℕ} (D : Matrix.CompactSVD m s r) (hk : k ≤ r) :
    Matrix (Fin s) (Fin m) ℝ :=
  compactSVDRightCols D hk * compactSVDDiagInv D hk * (compactSVDLeftCols D hk)ᵀ

theorem truncatedPinv_def {m s r k : ℕ} (D : Matrix.CompactSVD m s r) (hk : k ≤ r) :
    truncatedPinv D hk =
      compactSVDRightCols D hk * compactSVDDiagInv D hk * (compactSVDLeftCols D hk)ᵀ := by rfl

/-- Compact-SVD formula for the Moore–Penrose pseudoinverse: when `R = U Σ Vᵀ` is a compact SVD
with strictly positive singular values `D.s i > 0`, `R.pinv = V Σ^{-1} Uᵀ`. -/
theorem pinv_eq_compactSVD {m s r : ℕ} {R : Matrix (Fin m) (Fin s) ℝ}
    {D : Matrix.CompactSVD m s r} (hD : D.IsCompactSVD R) (hpos : ∀ i : Fin r, 0 < D.s i) :
    R.pinv = D.V * Matrix.diagonal (fun i : Fin r ↦ (D.s i)⁻¹) * D.Uᵀ := by
  obtain ⟨hU, hV, _, hR⟩ := (Matrix.CompactSVD.isCompactSVD_iff D R).mp hD
  rw [Matrix.CompactSVD.eval_def] at hR
  let Smat := Matrix.diagonal D.s
  let Sinv := Matrix.diagonal (fun i : Fin r ↦ (D.s i)⁻¹)
  have hS_mul : Smat * Sinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin r) (α := ℝ) with i
    exact mul_inv_cancel₀ (hpos i).ne'
  have hS_inv_mul : Sinv * Smat = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin r) (α := ℝ) with i
    exact inv_mul_cancel₀ (hpos i).ne'
  let G := D.V * Sinv * D.Uᵀ
  have hRG : R * G = D.U * D.Uᵀ := by
    calc
      R * G = D.U * Smat * (D.Vᵀ * (D.V * Sinv * D.Uᵀ)) := by
        rw [hR, Matrix.mul_assoc (D.U * Smat) D.Vᵀ G]
      _ = D.U * Smat * ((D.Vᵀ * D.V) * Sinv * D.Uᵀ) := by
        simp only [Matrix.mul_assoc]
      _ = D.U * (Smat * Sinv) * D.Uᵀ := by
        rw [hV, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
      _ = D.U * D.Uᵀ := by rw [hS_mul, Matrix.mul_one]
  have hGR : G * R = D.V * D.Vᵀ := by
    calc
      G * R = D.V * Sinv * (D.Uᵀ * (D.U * Smat * D.Vᵀ)) := by
        rw [hR, Matrix.mul_assoc (D.V * Sinv) D.Uᵀ]
      _ = D.V * Sinv * ((D.Uᵀ * D.U) * Smat * D.Vᵀ) := by
        simp only [Matrix.mul_assoc]
      _ = D.V * (Sinv * Smat) * D.Vᵀ := by
        rw [hU, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
      _ = D.V * D.Vᵀ := by rw [hS_inv_mul, Matrix.mul_one]
  symm
  refine Matrix.IsMoorePenroseInverse.eq_pinv
    (Matrix.isMoorePenroseInverse_iff.mpr ⟨?_, ?_, ?_, ?_⟩)
  · calc
      R * G * R = (D.U * D.Uᵀ) * (D.U * Smat * D.Vᵀ) := by rw [hRG, hR]
      _ = D.U * (D.Uᵀ * D.U) * Smat * D.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = R := by rw [hU, Matrix.mul_one, hR]
  · calc
      G * R * G = (D.V * D.Vᵀ) * (D.V * Sinv * D.Uᵀ) := by rw [hGR]
      _ = D.V * (D.Vᵀ * D.V) * Sinv * D.Uᵀ := by simp only [Matrix.mul_assoc]
      _ = G := by rw [hV, Matrix.mul_one]
  · rw [Matrix.IsHermitian, hRG, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [Matrix.IsHermitian, hGR, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Matrix identity underlying Theorem A.1 (`appendix_proofs.tex:20-38`): when `M = M V_k V_kᵀ`,
the truncated product `M R_k†` coincides with `M R†` and solves `(M R_k†) R = M` exactly. -/
theorem mul_truncatedPinv_eq_mul_pinv {d m s r k : ℕ} {M : Matrix (Fin d) (Fin s) ℝ}
    {R : Matrix (Fin m) (Fin s) ℝ} {D : Matrix.CompactSVD m s r}
    (hD : D.IsCompactSVD R) (hpos : ∀ i : Fin r, 0 < D.s i) (hk : k ≤ r)
    (hM : M = M * compactSVDRightCols D hk * (compactSVDRightCols D hk)ᵀ) :
    M * truncatedPinv D hk = M * R.pinv ∧ (M * truncatedPinv D hk) * R = M := by
  obtain ⟨hU, hV, _, hR⟩ := (Matrix.CompactSVD.isCompactSVD_iff D R).mp hD
  rw [Matrix.CompactSVD.eval_def] at hR
  let V_k := compactSVDRightCols D hk
  let U_k := compactSVDLeftCols D hk
  let SkInv := compactSVDDiagInv D hk
  have hVkV : V_kᵀ * D.V = Matrix.of fun (i : Fin k) (j : Fin r) ↦
      if Fin.castLE hk i = j then 1 else 0 := by
    ext i j
    have hij := congr_fun (congr_fun hV (Fin.castLE hk i)) j
    simpa only [V_k, compactSVDRightCols_def, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply, Matrix.of_apply] using hij
  have hVk_pinv : V_kᵀ * R.pinv = SkInv * U_kᵀ := by
    rw [pinv_eq_compactSVD hD hpos, ← Matrix.mul_assoc V_kᵀ, ← Matrix.mul_assoc V_kᵀ, hVkV]
    ext i a
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.diagonal_apply,
      Matrix.transpose_apply, SkInv, compactSVDDiagInv_def, U_k, compactSVDLeftCols_def,
      Matrix.submatrix_apply, id_eq]
  have hmul_eq : M * truncatedPinv D hk = M * R.pinv := by
    calc
      M * truncatedPinv D hk = M * V_k * (SkInv * U_kᵀ) := by
        rw [truncatedPinv_def]
        simp only [V_k, U_k, SkInv, Matrix.mul_assoc]
      _ = M * V_k * (V_kᵀ * R.pinv) := by rw [hVk_pinv]
      _ = (M * V_k * V_kᵀ) * R.pinv := by simp only [Matrix.mul_assoc]
      _ = M * R.pinv := by rw [← hM]
  refine ⟨hmul_eq, ?_⟩
  have hUkU : U_kᵀ * D.U = Matrix.of fun (i : Fin k) (j : Fin r) ↦
      if Fin.castLE hk i = j then 1 else 0 := by
    ext i j
    have hij := congr_fun (congr_fun hU (Fin.castLE hk i)) j
    simpa only [U_k, compactSVDLeftCols_def, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply, Matrix.of_apply] using hij
  have htrunc_R : truncatedPinv D hk * R = V_k * V_kᵀ := by
    rw [truncatedPinv_def, hR]
    change (V_k * SkInv * U_kᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ) = V_k * V_kᵀ
    have hmid : SkInv * (U_kᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ = V_kᵀ := by
      rw [hUkU]
      ext i b
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.transpose_apply, SkInv, compactSVDDiagInv_def, V_k, compactSVDRightCols_def,
        Matrix.submatrix_apply, id_eq]
      rw [Finset.sum_eq_single (Fin.castLE hk i)]
      · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, mul_one]
          rw [inv_mul_cancel₀ (hpos (Fin.castLE hk i)).ne', one_mul]
        · intro x _ hxi
          simp [hxi]
        · intro habs
          exact absurd (Finset.mem_univ i) habs
      · intro j _ hj
        have hsum0 : ∑ x : Fin k,
            (if i = x then (D.s (Fin.castLE hk i))⁻¹ else 0) *
              (if Fin.castLE hk x = j then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          by_cases hix : i = x
          · subst hix
            simp [hj.symm]
          · simp [hix]
        have hsum0' : ∑ j_1 : Fin r,
            (∑ j_2 : Fin k, (if i = j_2 then (D.s (Fin.castLE hk i))⁻¹ else 0) *
              (if Fin.castLE hk j_2 = j_1 then 1 else 0)) *
              (if j_1 = j then D.s j_1 else 0) = 0 := by
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte]
            calc
              (∑ j_2 : Fin k, (if i = j_2 then (D.s (Fin.castLE hk i))⁻¹ else 0) *
                  (if Fin.castLE hk j_2 = j then 1 else 0)) * D.s j
                  = 0 * D.s j := by rw [hsum0]
              _ = 0 := zero_mul _
          · intro y _ hy
            simp [hy]
          · intro habs
            exact absurd (Finset.mem_univ j) habs
        rw [hsum0', zero_mul]
      · intro habs
        exact absurd (Finset.mem_univ (Fin.castLE hk i)) habs
    calc
      (V_k * SkInv * U_kᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ)
          = V_k * (SkInv * (U_kᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = V_k * V_kᵀ := by rw [hmid]
  calc
    (M * truncatedPinv D hk) * R = M * (truncatedPinv D hk * R) := by rw [Matrix.mul_assoc]
    _ = M * V_k * V_kᵀ := by rw [htrunc_R, Matrix.mul_assoc]
    _ = M := hM.symm

/-- Theorem A.1 (`\label{thm:trunc}`, `appendix_proofs.tex:7-39`): when `D` is a rank-`r` compact
SVD of `R := h_{1:N-1}(X)` with positive singular values and the pre-image difference
`M := Δh_{N:M}^{-1}(Ỹ, Y; θ)` lies in the top-`k` right singular subspace (`M = M V_k V_kᵀ`),
`ΔW_N* := M R_k†` coincides with `optimalSingleLayerPerturb`, solves `ΔW_N* R = M` exactly, and is
the unique Frobenius-norm minimizer among all `ΔW` satisfying `ΔW * R = M`. -/
theorem thm_trunc {M s r k dN : ℕ} [NeZero M] {dims : ℕ → ℕ}
    (invFun : Matrix (Fin (dims M)) (Fin s) ℝ → Matrix (Fin dN) (Fin s) ℝ)
    (θ : LayerWeights M dims) (σ : ℝ → ℝ) (N : Fin M)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ)
    (Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ)
    {D : Matrix.CompactSVD (dims N.1) s r}
    (hD : D.IsCompactSVD (upstreamMap θ σ N X))
    (hpos : ∀ i : Fin r, 0 < D.s i) (hk : k ≤ r)
    (hSubspace : preimageDiff invFun Y_tilde (evalBatch θ σ X) =
      preimageDiff invFun Y_tilde (evalBatch θ σ X) *
        compactSVDRightCols D hk * (compactSVDRightCols D hk)ᵀ) :
    let ΔW_star := preimageDiff invFun Y_tilde (evalBatch θ σ X) * truncatedPinv D hk
    ΔW_star = optimalSingleLayerPerturb invFun θ σ N X Y_tilde ∧
      ΔW_star * upstreamMap θ σ N X = preimageDiff invFun Y_tilde (evalBatch θ σ X) ∧
      ∀ ΔW : Matrix (Fin dN) (Fin (dims N.1)) ℝ,
        ΔW * upstreamMap θ σ N X = preimageDiff invFun Y_tilde (evalBatch θ σ X) →
        (open scoped Matrix.Norms.Frobenius in
          ‖ΔW_star‖ ^ 2 ≤ ‖ΔW‖ ^ 2 ∧ (‖ΔW‖ ^ 2 = ‖ΔW_star‖ ^ 2 ↔ ΔW = ΔW_star)) := by
  obtain ⟨hmul_eq, hsol⟩ := mul_truncatedPinv_eq_mul_pinv hD hpos hk hSubspace
  refine ⟨hmul_eq.trans (optimalSingleLayerPerturb_def _ _ _ _ _ _).symm, hsol, ?_⟩
  intro ΔW hΔW
  have hopt := frobenius_norm_mul_pinv_le_of_mul_eq hΔW
  rw [← hmul_eq] at hopt
  exact ⟨hopt.1, hopt.2.2.1⟩

/-! ### 6. Appendices A.4–A.5 and Section 6.1: Piecewise Activations and Margin Flipping -/

/-- Positive-ray identity and bijectivity of `relu` on `(0, ∞)` (`appendix_proofs.tex:103, 209`). -/
theorem bijOn_relu_Ioi :
    (∀ x ∈ Set.Ioi (0 : ℝ), relu x = x) ∧ Set.BijOn relu (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ)) := by
  have hid : ∀ x ∈ Set.Ioi (0 : ℝ), relu x = x := fun _ hx ↦ relu_of_nonneg (le_of_lt hx)
  refine ⟨hid, fun _ hx ↦ (hid _ hx).symm ▸ hx, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ hEq
    rwa [hid x₁ hx₁, hid x₂ hx₂] at hEq
  · intro y hy
    exact ⟨y, hy, hid y hy⟩

/-- Strict monotonicity of `leakyRelu α` for `0 < α` (`experiment_multi.tex:7-8`). -/
theorem strictMono_leakyRelu {α : ℝ} (hα : 0 < α) : StrictMono (leakyRelu α) := by
  intro a b hab
  rw [leakyRelu_def, leakyRelu_def]
  exact max_lt (lt_of_lt_of_le (mul_lt_mul_of_pos_left hab hα) (le_max_left _ _))
    (lt_of_lt_of_le hab (le_max_right _ _))

/-- Global bijectivity of `leakyRelu α` for `0 < α` (`experiment_multi.tex:7-8`). -/
theorem bijective_leakyRelu {α : ℝ} (hα : 0 < α) : Function.Bijective (leakyRelu α) := by
  refine ⟨(strictMono_leakyRelu hα).injective, fun y ↦ ?_⟩
  by_cases hy : 0 ≤ y
  · rcases le_total α 1 with hα1 | h1α
    · refine ⟨y, ?_⟩
      rw [leakyRelu_def]
      exact max_eq_right (mul_le_of_le_one_left hy hα1)
    · refine ⟨y / α, ?_⟩
      rw [leakyRelu_def, mul_div_cancel₀ y hα.ne']
      exact max_eq_left ((div_le_iff₀ hα).mpr (le_mul_of_one_le_right hy h1α))
  · push Not at hy
    rcases le_total α 1 with hα1 | h1α
    · refine ⟨y / α, ?_⟩
      have hx : y / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_lt hy) (le_of_lt hα)
      rw [leakyRelu_def, mul_div_cancel₀ y hα.ne']
      exact max_eq_left (by nlinarith [mul_div_cancel₀ y hα.ne'])
    · refine ⟨y, ?_⟩
      rw [leakyRelu_def]
      exact max_eq_right (by nlinarith)

/-- Single-sample margin-flipping target `ỹ := y + (γ / 2 + ε) (e_p - e_t)` from Section 6.1
(`experiment_multi.tex:10-14`). -/
noncomputable def marginFlipTarget {c : ℕ} (y : Fin c → ℝ) (t p : Fin c)
    (ht : (Finset.univ.erase t).Nonempty) (ε : ℝ) : Fin c → ℝ :=
  y + (logitMargin y t ht / 2 + ε) • (Pi.single p 1 - Pi.single t 1)

theorem marginFlipTarget_def {c : ℕ} (y : Fin c → ℝ) (t p : Fin c)
    (ht : (Finset.univ.erase t).Nonempty) (ε : ℝ) :
    marginFlipTarget y t p ht ε =
      y + (logitMargin y t ht / 2 + ε) • (Pi.single p 1 - Pi.single t 1) := by rfl

@[simp, grind =]
theorem marginFlipTarget_apply {c : ℕ} (y : Fin c → ℝ) (t p : Fin c)
    (ht : (Finset.univ.erase t).Nonempty) (ε : ℝ) (i : Fin c) :
    marginFlipTarget y t p ht ε i =
      y i + (logitMargin y t ht / 2 + ε) *
        ((if i = p then 1 else 0) - (if i = t then 1 else 0)) := by
  simp [marginFlipTarget_def, Pi.single_apply]

/-- Class-difference identity `ỹ_t - ỹ_p = -2 ε` for the Section 6.1 target `marginFlipTarget` when
`p ≠ t` is a runner-up class (`logitMargin y t ht = y t - y p`, `experiment_multi.tex:12-14`). -/
theorem marginFlipTarget_diff {c : ℕ} (y : Fin c → ℝ) {t p : Fin c}
    (ht : (Finset.univ.erase t).Nonempty) (hpt : p ≠ t)
    (hmargin : logitMargin y t ht = y t - y p) (ε : ℝ) :
    marginFlipTarget y t p ht ε t - marginFlipTarget y t p ht ε p = -2 * ε := by
  simp only [marginFlipTarget_apply, hpt, hpt.symm, ↓reduceIte]
  linarith

/-- Strict margin flip `logitMargin ỹ t ht < 0` for `0 < ε` (`experiment_multi.tex:10-14`). -/
theorem logitMargin_marginFlipTarget_neg {c : ℕ} (y : Fin c → ℝ) {t p : Fin c}
    (ht : (Finset.univ.erase t).Nonempty) (hpt : p ≠ t)
    (hmargin : logitMargin y t ht = y t - y p) {ε : ℝ} (hε : 0 < ε) :
    logitMargin (marginFlipTarget y t p ht ε) t ht < 0 := by
  rw [logitMargin_neg_iff]
  refine ⟨p, hpt, ?_⟩
  have hdiff := marginFlipTarget_diff y ht hpt hmargin ε
  linarith

/-- Feasible right-inverse upper bound (`res1.tex:236`, `appendix_proofs.tex:322-324`): for any
map `g` satisfying `h_{N:M}(g(Ỹ)) = Ỹ` and row-space feasibility of `g(Ỹ) - W_N R`, the
pseudoinverse update `ΔW := (g(Ỹ) - W_N R) R†` achieves `evalBatch (perturbLayer θ N ΔW) σ X = Ỹ`
and provides a valid upper bound on the minimal feasible single-layer Frobenius perturbation. -/
theorem feasible_rightInverse_upper_bound {M s : ℕ} [NeZero M] {dims : ℕ → ℕ}
    (θ : LayerWeights M dims) (σ : ℝ → ℝ) (N : Fin M)
    (X : Matrix (Fin (dims 0)) (Fin s) ℝ)
    (Y_tilde : Matrix (Fin (dims M)) (Fin s) ℝ)
    (g : Matrix (Fin (dims M)) (Fin s) ℝ → Matrix (Fin (dims (N.1 + 1))) (Fin s) ℝ)
    (hg : downstreamMap θ σ N (g Y_tilde) = Y_tilde)
    (hFeas : (g Y_tilde - θ N * upstreamMap θ σ N X) *
      (upstreamMap θ σ N X).pinv * upstreamMap θ σ N X =
      g Y_tilde - θ N * upstreamMap θ σ N X) :
    let ΔW_ub := (g Y_tilde - θ N * upstreamMap θ σ N X) * (upstreamMap θ σ N X).pinv
    evalBatch (perturbLayer θ N ΔW_ub) σ X = Y_tilde ∧
      (open scoped Matrix.Norms.Frobenius in
        sInf {r : ℝ | ∃ ΔW, evalBatch (perturbLayer θ N ΔW) σ X = Y_tilde ∧ r = ‖ΔW‖} ≤
          ‖ΔW_ub‖) := by
  let ΔW_ub := (g Y_tilde - θ N * upstreamMap θ σ N X) * (upstreamMap θ σ N X).pinv
  have heval : evalBatch (perturbLayer θ N ΔW_ub) σ X = Y_tilde := by
    rw [evalBatch_perturbLayer, Matrix.add_mul, hFeas, add_sub_cancel, hg]
  refine ⟨heval, ?_⟩
  open scoped Matrix.Norms.Frobenius in
  refine csInf_le ⟨0, ?_⟩ ⟨ΔW_ub, heval, rfl⟩
  rintro r ⟨ΔW, _, rfl⟩
  exact norm_nonneg ΔW

end Papers.arxiv_2601_16880
