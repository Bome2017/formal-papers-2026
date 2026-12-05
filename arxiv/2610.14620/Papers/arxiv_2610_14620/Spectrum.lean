module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Hajlasz, Christopher Musco,
   Jonathan Weare, Robert J. Webber, "Dimension-independent eigenvalue approximation for sparse
   matrices", arXiv:2610.14620, https://arxiv.org/abs/2610.14620. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Spectral
public import Papers.arxiv_2610_14620.Defs

/-!
# Hermitian Spectral Expansions, Magnitude Ordering, and Scaling

Spectral expansions in an orthonormal eigenbasis, Rayleigh quotient and operator norm bounds,
existence of magnitude-ordered eigensystems `IsEigenSystem`, extension of any given leading
eigenpair `IsLeadingEigenpair` to an `IsEigenSystem`, scaling invariance, flat-vector overlap bound
(Section 2.1), and the optimal shift `μ_* = (E₁ + E_{n-1})/2` (Section 3.1) for `arXiv:2610.14620`.

## Main declarations

- **Spectral expansions**: `inner_toEuclideanLin_basis`, `toEuclideanLin_eq_sum_eigenvector`,
  `norm_sq_toEuclideanLin_eq_sum`, `re_inner_toEuclideanLin_eq_sum`,
  `aeval_map_toEuclideanLin_eq_sum`, `norm_sq_aeval_map_toEuclideanLin_eq_sum`,
  `re_inner_aeval_map_toEuclideanLin_eq_sum`.
- **Bounds & scaling**: `norm_toEuclideanLin_le_of_isLeadingEigenpair`,
  `abs_re_inner_toEuclideanLin_le`, `rayleigh_error_le_of_overlap_sq`, `isEigenpair_smul`,
  `isLeadingEigenpair_smul`, `IsEigenSystem.smul`.
- **Existence & extension**: `exists_isEigenSystem`, `IsEigenSystem.isLeadingEigenpair_zero`,
  `exists_isEigenSystem_of_isLeadingEigenpair`.
- **Paper spectral observations**: `norm_inner_le_sqrt_vecNnz_div_of_abs_eq`,
  `optimal_shift_maximizes_relative_gap`.

## Source correspondence

- `paper.tex` (`arXiv:2610.14620`):
  - Section 1.1 (`sec:introduction`, L125--128): magnitude-ordered eigensystems.
  - Section 2.1 (L208--211): `norm_inner_le_sqrt_vecNnz_div_of_abs_eq`.
  - Section 3.1 (L513--530): `optimal_shift_maximizes_relative_gap`.
  - Sections 4--5 (L695--698, L828--831, L857--860, L872, L1090--1093): scaling invariance,
    eigenbasis expansions, and Rayleigh eigenvalue error from squared eigenvector overlap.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_14620

open Polynomial
open scoped ComplexOrder InnerProductSpace Matrix

section SpectralExpansions

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- Coefficient extraction `⟪v i, A x⟫ = λ_i ⟪v i, x⟫` in an orthonormal eigenbasis. -/
theorem inner_toEuclideanLin_basis (A : Matrix ι ι 𝕜) {n : ℕ}
    (v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 ι)) (lam : Fin n → ℝ)
    (hAb : ∀ i, A.toEuclideanLin (v i) = (lam i : 𝕜) • v i) (x : EuclideanSpace 𝕜 ι)
    (i : Fin n) :
    ⟪v i, A.toEuclideanLin x⟫_𝕜 = (lam i : 𝕜) * ⟪v i, x⟫_𝕜 := by
  have hx : A.toEuclideanLin x = ∑ j : Fin n, ((lam j : 𝕜) * ⟪v j, x⟫_𝕜) • v j := by
    conv_lhs => rw [← v.sum_repr' x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hAb j, smul_smul, mul_comm]
  rw [hx, inner_sum]
  simp_rw [inner_smul_right, v.inner_eq_ite, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Spectral expansion `A x = ∑ i, (λ_i ⟪v i, x⟫) • v i`. -/
theorem toEuclideanLin_eq_sum_eigenvector (A : Matrix ι ι 𝕜) {n : ℕ}
    (v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 ι)) (lam : Fin n → ℝ)
    (hAb : ∀ i, A.toEuclideanLin (v i) = (lam i : 𝕜) • v i) (x : EuclideanSpace 𝕜 ι) :
    A.toEuclideanLin x = ∑ i : Fin n, ((lam i : 𝕜) * ⟪v i, x⟫_𝕜) • v i := by
  conv_lhs => rw [← v.sum_repr' x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hAb i, smul_smul, mul_comm]

/-- Parseval identity `‖A x‖^2 = ∑ i, λ_i^2 ‖⟪v i, x⟫‖^2`. -/
theorem norm_sq_toEuclideanLin_eq_sum (A : Matrix ι ι 𝕜) {n : ℕ}
    (v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 ι)) (lam : Fin n → ℝ)
    (hAb : ∀ i, A.toEuclideanLin (v i) = (lam i : 𝕜) • v i) (x : EuclideanSpace 𝕜 ι) :
    ‖A.toEuclideanLin x‖ ^ 2 = ∑ i : Fin n, lam i ^ 2 * ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  rw [← v.sum_sq_norm_inner_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_toEuclideanLin_basis A v lam hAb x i, norm_mul, mul_pow,
    RCLike.norm_ofReal, sq_abs]

/-- Rayleigh numerator identity `Re ⟪x, A x⟫ = ∑ i, λ_i ‖⟪v i, x⟫‖^2`. -/
theorem re_inner_toEuclideanLin_eq_sum (A : Matrix ι ι 𝕜) {n : ℕ}
    (v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 ι)) (lam : Fin n → ℝ)
    (hAb : ∀ i, A.toEuclideanLin (v i) = (lam i : 𝕜) • v i) (x : EuclideanSpace 𝕜 ι) :
    RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 = ∑ i : Fin n, lam i * ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  rw [toEuclideanLin_eq_sum_eigenvector A v lam hAb x, inner_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : ⟪v i, x⟫_𝕜 * starRingEnd 𝕜 ⟪v i, x⟫_𝕜 = ((‖⟪v i, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.mul_conj]
    norm_cast
  rw [inner_smul_right, ← inner_conj_symm x (v i), mul_assoc, hmul, ← RCLike.ofReal_mul]
  exact RCLike.ofReal_re _

/-- Real polynomial evaluation on an eigenvector: `p(A) (v i) = p(λ_i) • v i`. -/
theorem aeval_map_toEuclideanLin_basis (A : Matrix ι ι 𝕜) {n : ℕ}
    (v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 ι)) (lam : Fin n → ℝ)
    (hAb : ∀ i, A.toEuclideanLin (v i) = (lam i : 𝕜) • v i) (p : ℝ[X]) (i : Fin n) :
    Polynomial.aeval A.toEuclideanLin (p.map (algebraMap ℝ 𝕜)) (v i) =
      ((p.eval (lam i) : ℝ) : 𝕜) • v i := by
  have hpow : ∀ k : ℕ, (A.toEuclideanLin ^ k) (v i) = ((lam i ^ k : ℝ) : 𝕜) • v i := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, map_smul, hAb i,
        smul_smul, ← RCLike.ofReal_mul, mul_comm (lam i ^ k), pow_succ']
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [Polynomial.map_add, map_add, LinearMap.add_apply, hf, hg, ← add_smul,
      ← RCLike.ofReal_add, Polynomial.eval_add]
  | monomial k c =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, LinearMap.smul_apply, hpow k, smul_smul,
      Polynomial.eval_monomial, ← RCLike.ofReal_mul]

/-- Spectral expansion of `p(A) x` for any real polynomial `p : ℝ[X]`. -/
theorem aeval_map_toEuclideanLin_eq_sum (A : Matrix ι ι 𝕜) {n : ℕ}
    (v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 ι)) (lam : Fin n → ℝ)
    (hAb : ∀ i, A.toEuclideanLin (v i) = (lam i : 𝕜) • v i) (p : ℝ[X])
    (x : EuclideanSpace 𝕜 ι) :
    Polynomial.aeval A.toEuclideanLin (p.map (algebraMap ℝ 𝕜)) x =
      ∑ i : Fin n, (((p.eval (lam i) : ℝ) : 𝕜) * ⟪v i, x⟫_𝕜) • v i := by
  conv_lhs => rw [← v.sum_repr' x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, aeval_map_toEuclideanLin_basis A v lam hAb p i, smul_smul, mul_comm]

/-- Spectral Parseval identity `‖p(A) x‖^2 = ∑ i, p(λ_i)^2 ‖⟪v i, x⟫‖^2`. -/
theorem norm_sq_aeval_map_toEuclideanLin_eq_sum (A : Matrix ι ι 𝕜) {n : ℕ}
    (v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 ι)) (lam : Fin n → ℝ)
    (hAb : ∀ i, A.toEuclideanLin (v i) = (lam i : 𝕜) • v i) (p : ℝ[X])
    (x : EuclideanSpace 𝕜 ι) :
    ‖Polynomial.aeval A.toEuclideanLin (p.map (algebraMap ℝ 𝕜)) x‖ ^ 2 =
      ∑ i : Fin n, p.eval (lam i) ^ 2 * ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  rw [← v.sum_sq_norm_inner_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [aeval_map_toEuclideanLin_eq_sum A v lam hAb p x, inner_sum]
  have hinner :
      ∑ j : Fin n, ⟪v i, (((p.eval (lam j) : ℝ) : 𝕜) * ⟪v j, x⟫_𝕜) • v j⟫_𝕜 =
        ((p.eval (lam i) : ℝ) : 𝕜) * ⟪v i, x⟫_𝕜 := by
    simp_rw [inner_smul_right, v.inner_eq_ite, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hinner, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]

/-- Spectral Rayleigh numerator `Re ⟪p(A) x, A (p(A) x)⟫ = ∑ i, λ_i p(λ_i)^2 ‖⟪v i, x⟫‖^2`. -/
theorem re_inner_aeval_map_toEuclideanLin_eq_sum (A : Matrix ι ι 𝕜) {n : ℕ}
    (v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 ι)) (lam : Fin n → ℝ)
    (hAb : ∀ i, A.toEuclideanLin (v i) = (lam i : 𝕜) • v i) (p : ℝ[X])
    (x : EuclideanSpace 𝕜 ι) :
    RCLike.re ⟪Polynomial.aeval A.toEuclideanLin (p.map (algebraMap ℝ 𝕜)) x,
        A.toEuclideanLin (Polynomial.aeval A.toEuclideanLin (p.map (algebraMap ℝ 𝕜)) x)⟫_𝕜 =
      ∑ i : Fin n, lam i * p.eval (lam i) ^ 2 * ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  set y := Polynomial.aeval A.toEuclideanLin (p.map (algebraMap ℝ 𝕜)) x
  rw [re_inner_toEuclideanLin_eq_sum A v lam hAb y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hyi : ⟪v i, y⟫_𝕜 = ((p.eval (lam i) : ℝ) : 𝕜) * ⟪v i, x⟫_𝕜 := by
    dsimp only [y]
    rw [aeval_map_toEuclideanLin_eq_sum A v lam hAb p x, inner_sum]
    simp_rw [inner_smul_right, v.inner_eq_ite, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hyi, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]
  ring

end SpectralExpansions

/-! ### 2. Operator Norm Bounds, Existence, and Scaling -/

section ExistenceAndScaling

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- If `(l₁, v₁)` is a leading eigenpair of Hermitian `A`, then `‖A x‖ ≤ |l₁| ‖x‖`. -/
theorem norm_toEuclideanLin_le_of_isLeadingEigenpair {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    {l₁ : ℝ} {v₁ : EuclideanSpace 𝕜 ι} (hl₁ : IsLeadingEigenpair A hA l₁ v₁)
    (x : EuclideanSpace 𝕜 ι) :
    ‖A.toEuclideanLin x‖ ≤ |l₁| * ‖x‖ := by
  have hl₁' := (isLeadingEigenpair_def A hA l₁ v₁).mp hl₁
  have hAb : ∀ i : ι, A.toEuclideanLin (hA.eigenvectorBasis i) =
      (hA.eigenvalues i : 𝕜) • hA.eigenvectorBasis i := fun i ↦ by
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
      hA.mulVec_eigenvectorBasis i
  have hAx : A.toEuclideanLin x =
      ∑ i : ι, ((hA.eigenvalues i : 𝕜) * ⟪hA.eigenvectorBasis i, x⟫_𝕜) •
        hA.eigenvectorBasis i := by
    conv_lhs => rw [← hA.eigenvectorBasis.sum_repr' x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hAb i, smul_smul, mul_comm]
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 ≤ (|l₁| * ‖x‖) ^ 2 := by
    rw [← hA.eigenvectorBasis.sum_sq_norm_inner_right]
    have hcoeff : ∀ i : ι,
        ‖⟪hA.eigenvectorBasis i, A.toEuclideanLin x⟫_𝕜‖ ^ 2 =
          hA.eigenvalues i ^ 2 * ‖⟪hA.eigenvectorBasis i, x⟫_𝕜‖ ^ 2 := fun i ↦ by
      rw [hAx, inner_sum]
      have hinner :
          ∑ j : ι, ⟪hA.eigenvectorBasis i,
              ((hA.eigenvalues j : 𝕜) * ⟪hA.eigenvectorBasis j, x⟫_𝕜) •
                hA.eigenvectorBasis j⟫_𝕜 =
            (hA.eigenvalues i : 𝕜) * ⟪hA.eigenvectorBasis i, x⟫_𝕜 := by
        simp_rw [inner_smul_right, hA.eigenvectorBasis.inner_eq_ite, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hinner, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]
    simp_rw [hcoeff]
    have hbd : ∀ i : ι, hA.eigenvalues i ^ 2 * ‖⟪hA.eigenvectorBasis i, x⟫_𝕜‖ ^ 2 ≤
        l₁ ^ 2 * ‖⟪hA.eigenvectorBasis i, x⟫_𝕜‖ ^ 2 := fun i ↦ by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (hA.eigenvalues i), ← sq_abs l₁]
      exact sq_le_sq' (by linarith [abs_nonneg (hA.eigenvalues i), abs_nonneg l₁]) (hl₁'.2 i)
    calc
      ∑ i : ι, hA.eigenvalues i ^ 2 * ‖⟪hA.eigenvectorBasis i, x⟫_𝕜‖ ^ 2
          ≤ ∑ i : ι, l₁ ^ 2 * ‖⟪hA.eigenvectorBasis i, x⟫_𝕜‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hbd i
      _ = l₁ ^ 2 * ∑ i : ι, ‖⟪hA.eigenvectorBasis i, x⟫_𝕜‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = l₁ ^ 2 * ‖x‖ ^ 2 := by rw [hA.eigenvectorBasis.sum_sq_norm_inner_right]
      _ = (|l₁| * ‖x‖) ^ 2 := by rw [mul_pow, sq_abs]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp hsq

/-- Rayleigh quotient bound `|Re ⟪x, A x⟫| ≤ |l₁| ‖x‖^2` for a leading eigenpair `(l₁, v₁)`. -/
theorem abs_re_inner_toEuclideanLin_le {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    {l₁ : ℝ} {v₁ : EuclideanSpace 𝕜 ι} (hl₁ : IsLeadingEigenpair A hA l₁ v₁)
    (x : EuclideanSpace 𝕜 ι) :
    |RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜| ≤ |l₁| * ‖x‖ ^ 2 := by
  calc
    |RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜|
        ≤ ‖⟪x, A.toEuclideanLin x⟫_𝕜‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖x‖ * ‖A.toEuclideanLin x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (|l₁| * ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_of_isLeadingEigenpair hl₁ x)
          (norm_nonneg _)
    _ = |l₁| * ‖x‖ ^ 2 := by ring

/-- Rayleigh eigenvalue approximation error bound: if `1 - ε/2 ≤ ‖⟪v₁, x‖^2` for a leading
eigenpair `(l₁, v₁)` and unit vector `x`, then `|l₁ - Re ⟪x, A x⟫| ≤ ε * |l₁|` (`L859`, `L1092`). -/
theorem rayleigh_error_le_of_overlap_sq {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    {l₁ : ℝ} {v₁ x : EuclideanSpace 𝕜 ι} (hl₁ : IsLeadingEigenpair A hA l₁ v₁)
    (hx : ‖x‖ = 1) {ε : ℝ} (hε : 1 - ε / 2 ≤ ‖⟪v₁, x⟫_𝕜‖ ^ 2) :
    |l₁ - RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜| ≤ ε * |l₁| := by
  by_cases hl0 : l₁ = 0
  · subst hl0
    have hbd := abs_re_inner_toEuclideanLin_le hl₁ x
    simp only [abs_zero, zero_mul, abs_nonpos_iff] at hbd
    simp [hbd]
  have hv₁_norm : ‖v₁‖ = 1 :=
    ((isEigenpair_def A l₁ v₁).mp ((isLeadingEigenpair_def A hA l₁ v₁).mp hl₁).1).1
  have hv₁_eig : A.toEuclideanLin v₁ = (l₁ : 𝕜) • v₁ :=
    ((isEigenpair_def A l₁ v₁).mp ((isLeadingEigenpair_def A hA l₁ v₁).mp hl₁).1).2
  set c : 𝕜 := ⟪v₁, x⟫_𝕜
  set w : EuclideanSpace 𝕜 ι := x - c • v₁
  have hw_orth : ⟪v₁, w⟫_𝕜 = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv₁_norm]
    simp [c]
  have hnorm_w : ‖w‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
    have hinner : ⟪c • v₁, w⟫_𝕜 = 0 := by rw [inner_smul_left, hw_orth, mul_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c • v₁) w hinner
    have hcw : c • v₁ + w = x := by simp [w]
    rw [hcw, hx, norm_smul, hv₁_norm, mul_one] at hpyth
    linarith [sq ‖w‖, sq ‖c‖]
  have hAx : RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 =
      l₁ * ‖c‖ ^ 2 + RCLike.re ⟪w, A.toEuclideanLin w⟫_𝕜 := by
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    have hxw : x = c • v₁ + w := by simp [w]
    have h11 : ⟪c • v₁, A.toEuclideanLin (c • v₁)⟫_𝕜 = ((l₁ * ‖c‖ ^ 2 : ℝ) : 𝕜) := by
      rw [map_smul, hv₁_eig, inner_smul_left, inner_smul_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hv₁_norm]
      simp only [one_pow, RCLike.ofReal_one, mul_one]
      rw [← mul_assoc, RCLike.conj_mul, mul_comm]
      norm_cast
    have h12 : ⟪c • v₁, A.toEuclideanLin w⟫_𝕜 = 0 := by
      rw [inner_smul_left, ← hsym v₁ w, hv₁_eig, inner_smul_left, hw_orth, mul_zero, mul_zero]
    have h21 : ⟪w, A.toEuclideanLin (c • v₁)⟫_𝕜 = 0 := by
      rw [map_smul, hv₁_eig, inner_smul_right, inner_smul_right, ← inner_conj_symm w v₁,
        hw_orth, map_zero, mul_zero, mul_zero]
    conv_lhs => rw [hxw, map_add, inner_add_left, inner_add_right, inner_add_right, h11, h12, h21]
    simp
  have hw_bd := abs_re_inner_toEuclideanLin_le hl₁ w
  rw [hnorm_w] at hw_bd
  have hdiff : l₁ - RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 =
      l₁ * (1 - ‖c‖ ^ 2) - RCLike.re ⟪w, A.toEuclideanLin w⟫_𝕜 := by
    rw [hAx]; ring
  have habs_pos : |1 - ‖c‖ ^ 2| = 1 - ‖c‖ ^ 2 :=
    abs_of_nonneg (by rw [← hnorm_w]; exact sq_nonneg _)
  rw [hdiff]
  calc
    |l₁ * (1 - ‖c‖ ^ 2) - RCLike.re ⟪w, A.toEuclideanLin w⟫_𝕜|
        ≤ |l₁ * (1 - ‖c‖ ^ 2)| + |RCLike.re ⟪w, A.toEuclideanLin w⟫_𝕜| := abs_sub _ _
    _ = |l₁| * (1 - ‖c‖ ^ 2) + |RCLike.re ⟪w, A.toEuclideanLin w⟫_𝕜| := by
        rw [abs_mul, habs_pos]
    _ ≤ |l₁| * (1 - ‖c‖ ^ 2) + |l₁| * (1 - ‖c‖ ^ 2) := add_le_add_right hw_bd _
    _ = 2 * (1 - ‖c‖ ^ 2) * |l₁| := by ring
    _ ≤ ε * |l₁| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Scaling a Hermitian matrix by a real scalar preserves Hermiticity. -/
theorem isHermitian_real_smul {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    ((c : 𝕜) • A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
    RCLike.star_def, RCLike.conj_ofReal]
  congr 1
  exact congr_fun (congr_fun hA.eq i) j

/-- `(c : 𝕜) • A` acts on Euclidean space as scalar multiplication by `(c : 𝕜)`. -/
theorem smul_toEuclideanLin (c : ℝ) (A : Matrix ι ι 𝕜) (x : EuclideanSpace 𝕜 ι) :
    ((c : 𝕜) • A).toEuclideanLin x = (c : 𝕜) • A.toEuclideanLin x := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.smul_apply, smul_eq_mul, PiLp.smul_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Scaling a matrix by a real scalar scales `IsEigenpair`. -/
theorem isEigenpair_smul {A : Matrix ι ι 𝕜} {μ : ℝ} {v : EuclideanSpace 𝕜 ι}
    (hv : IsEigenpair A μ v) (c : ℝ) : IsEigenpair ((c : 𝕜) • A) (c * μ) v := by
  rw [isEigenpair_def] at hv ⊢
  refine ⟨hv.1, ?_⟩
  rw [smul_toEuclideanLin, hv.2, smul_smul, ← RCLike.ofReal_mul]

/-- Scaling a matrix by a real scalar scales `IsLeadingEigenpair`. -/
theorem isLeadingEigenpair_smul {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {l₁ : ℝ}
    {v₁ : EuclideanSpace 𝕜 ι} (hl₁ : IsLeadingEigenpair A hA l₁ v₁) (c : ℝ) :
    IsLeadingEigenpair ((c : 𝕜) • A) (isHermitian_real_smul hA c) (c * l₁) v₁ := by
  have hl₁_eig := ((isLeadingEigenpair_def A hA l₁ v₁).mp hl₁).1
  rw [isLeadingEigenpair_def]
  refine ⟨isEigenpair_smul hl₁_eig c, fun i ↦ ?_⟩
  have hB := isHermitian_real_smul hA c
  have hval : ‖((c : 𝕜) • A).toEuclideanLin (hB.eigenvectorBasis i)‖ = |hB.eigenvalues i| := by
    have hmul : ((c : 𝕜) • A).toEuclideanLin (hB.eigenvectorBasis i) =
        (hB.eigenvalues i : 𝕜) • hB.eigenvectorBasis i := by
      apply WithLp.ofLp_injective 2
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
        hB.mulVec_eigenvectorBasis i
    rw [hmul, norm_smul, hB.eigenvectorBasis.norm_eq_one i, mul_one, RCLike.norm_ofReal]
  have hbd : ‖((c : 𝕜) • A).toEuclideanLin (hB.eigenvectorBasis i)‖ ≤ |c * l₁| := by
    rw [smul_toEuclideanLin, norm_smul, RCLike.norm_ofReal, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa [hB.eigenvectorBasis.norm_eq_one i] using
        norm_toEuclideanLin_le_of_isLeadingEigenpair hl₁ (hB.eigenvectorBasis i))
      (abs_nonneg c)
  linarith

/-- Scaling a Hermitian matrix by `c : ℝ` scales `IsEigenSystem`. -/
theorem IsEigenSystem.smul {A : Matrix ι ι 𝕜} {n : ℕ} {lam : Fin n → ℝ}
    {v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 ι)} (hsys : IsEigenSystem A n lam v)
    (c : ℝ) : IsEigenSystem ((c : 𝕜) • A) n (fun i ↦ c * lam i) v := by
  rw [isEigenSystem_def] at hsys ⊢
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [smul_toEuclideanLin, hsys.1 i, smul_smul, ← RCLike.ofReal_mul]
  · simp only [abs_mul]
    exact mul_le_mul_of_nonneg_left (hsys.2 hij) (abs_nonneg c)

/-- Every Hermitian matrix `A : Matrix ι ι 𝕜` admits a magnitude-ordered `IsEigenSystem`. -/
theorem exists_isEigenSystem {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    ∃ (lam : Fin (Fintype.card ι) → ℝ)
      (v : OrthonormalBasis (Fin (Fintype.card ι)) 𝕜 (EuclideanSpace 𝕜 ι)),
      IsEigenSystem A (Fintype.card ι) lam v := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let b : OrthonormalBasis (Fin (Fintype.card ι)) 𝕜 (EuclideanSpace 𝕜 ι) :=
    hA.eigenvectorBasis.reindex e
  let μ : Fin (Fintype.card ι) → ℝ := fun j ↦ hA.eigenvalues (e.symm j)
  let σ : Equiv.Perm (Fin (Fintype.card ι)) := Tuple.sort fun j ↦ -|μ j|
  refine ⟨fun i ↦ μ (σ i), b.reindex σ.symm, ?_⟩
  rw [isEigenSystem_def]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [OrthonormalBasis.reindex_apply, Equiv.symm_symm, b]
    apply WithLp.ofLp_injective 2
    simpa [μ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
      hA.mulVec_eigenvectorBasis (e.symm (σ i))
  · exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun j ↦ -|μ j|) hij)

/-- In a magnitude-ordered `IsEigenSystem`, `(lam 0, v 0)` is a leading eigenpair of `A`. -/
theorem IsEigenSystem.isLeadingEigenpair_zero {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    {v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 ι)} (hsys : IsEigenSystem A n lam v) :
    IsLeadingEigenpair A hA (lam ⟨0, hn⟩) (v ⟨0, hn⟩) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [isLeadingEigenpair_def, isEigenpair_def]
  refine ⟨⟨v.norm_eq_one ⟨0, hn⟩, (isEigenSystem_def A n lam v).mp hsys |>.1 ⟨0, hn⟩⟩, fun i ↦ ?_⟩
  have hAb := ((isEigenSystem_def A n lam v).mp hsys).1
  have hanti := ((isEigenSystem_def A n lam v).mp hsys).2
  have hnorm : ‖A.toEuclideanLin (hA.eigenvectorBasis i)‖ = |hA.eigenvalues i| := by
    have hmul : A.toEuclideanLin (hA.eigenvectorBasis i) =
        (hA.eigenvalues i : 𝕜) • hA.eigenvectorBasis i := by
      apply WithLp.ofLp_injective 2
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
        hA.mulVec_eigenvectorBasis i
    rw [hmul, norm_smul, hA.eigenvectorBasis.norm_eq_one i, mul_one, RCLike.norm_ofReal]
  have hsq : |hA.eigenvalues i| ^ 2 ≤ |lam ⟨0, hn⟩| ^ 2 := by
    rw [← hnorm, norm_sq_toEuclideanLin_eq_sum A v lam hAb (hA.eigenvectorBasis i)]
    calc
      ∑ j : Fin n, lam j ^ 2 * ‖⟪v j, hA.eigenvectorBasis i⟫_𝕜‖ ^ 2
          ≤ ∑ j : Fin n, lam ⟨0, hn⟩ ^ 2 * ‖⟪v j, hA.eigenvectorBasis i⟫_𝕜‖ ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [← sq_abs (lam j), ← sq_abs (lam ⟨0, hn⟩)]
            exact sq_le_sq' (by linarith [abs_nonneg (lam j), abs_nonneg (lam ⟨0, hn⟩)])
              (hanti (Fin.zero_le j))
      _ = lam ⟨0, hn⟩ ^ 2 * ∑ j : Fin n, ‖⟪v j, hA.eigenvectorBasis i⟫_𝕜‖ ^ 2 := by
            rw [← Finset.mul_sum]
      _ = lam ⟨0, hn⟩ ^ 2 * ‖hA.eigenvectorBasis i‖ ^ 2 := by
            rw [v.sum_sq_norm_inner_right]
      _ = |lam ⟨0, hn⟩| ^ 2 := by
            rw [hA.eigenvectorBasis.norm_eq_one i, one_pow, mul_one, sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hsq

/-- Any given leading eigenpair `(l₁, v₁)` extends to a magnitude-ordered `IsEigenSystem` with
first basis element `v₁` and eigenvalue `l₁`. -/
theorem exists_isEigenSystem_of_isLeadingEigenpair {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {l₁ : ℝ} {v₁ : EuclideanSpace 𝕜 ι} (hl₁ : IsLeadingEigenpair A hA l₁ v₁) :
    ∃ (hn : 0 < Fintype.card ι) (lam : Fin (Fintype.card ι) → ℝ)
      (v : OrthonormalBasis (Fin (Fintype.card ι)) 𝕜 (EuclideanSpace 𝕜 ι)),
      IsEigenSystem A (Fintype.card ι) lam v ∧ v ⟨0, hn⟩ = v₁ ∧ lam ⟨0, hn⟩ = l₁ := by
  have hl₁_eig := ((isLeadingEigenpair_def A hA l₁ v₁).mp hl₁).1
  rw [isEigenpair_def] at hl₁_eig
  obtain ⟨hv₁_norm, hv₁_eig⟩ := hl₁_eig
  have hv₁_ne : v₁ ≠ 0 := fun h ↦ by simp [h] at hv₁_norm
  have hnonempty : Nonempty ι := by
    by_contra hnone
    have : IsEmpty ι := not_nonempty_iff.mp hnone
    have : v₁ = 0 := Subsingleton.elim _ _
    exact hv₁_ne this
  have hn_pos : 0 < Fintype.card ι := Fintype.card_pos
  let W : Submodule 𝕜 (EuclideanSpace 𝕜 ι) := (𝕜 ∙ v₁)ᗮ
  have hW_inv : ∀ w ∈ W, A.toEuclideanLin w ∈ W := by
    intro w hw
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw ⊢
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    rw [← hsym v₁ w, hv₁_eig, inner_smul_left, hw, mul_zero]
  let TW : W →ₗ[𝕜] W := A.toEuclideanLin.restrict hW_inv
  have hTW_sym : TW.IsSymmetric := fun u w ↦ Matrix.isSymmetric_toEuclideanLin_iff.mpr hA u.1 w.1
  have hfin_W : Module.finrank 𝕜 W + 1 = Fintype.card ι := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (𝕜 ∙ v₁)
    have hspan : Module.finrank 𝕜 (𝕜 ∙ v₁) = 1 := finrank_span_singleton hv₁_ne
    have hcard : Module.finrank 𝕜 (EuclideanSpace 𝕜 ι) = Fintype.card ι := finrank_euclideanSpace
    change Module.finrank 𝕜 (𝕜 ∙ v₁) + Module.finrank 𝕜 W = _ at hsum
    omega
  let m : ℕ := Fintype.card ι - 1
  have hm_eq : Module.finrank 𝕜 W = m := by omega
  have hn_succ : Fintype.card ι = m + 1 := by omega
  let bW := hTW_sym.eigenvectorBasis hm_eq
  let μW := hTW_sym.eigenvalues hm_eq
  let σ := Tuple.sort fun j : Fin m ↦ -|μW j|
  let eFin : Fin (Fintype.card ι) ≃ Fin (m + 1) := finCongr hn_succ
  let w : Fin (Fintype.card ι) → EuclideanSpace 𝕜 ι := fun i ↦
    Fin.cases v₁ (fun j ↦ (bW (σ j) : EuclideanSpace 𝕜 ι)) (eFin i)
  let lam : Fin (Fintype.card ι) → ℝ := fun i ↦
    Fin.cases l₁ (fun j ↦ μW (σ j)) (eFin i)
  have hortho : Orthonormal 𝕜 w := by
    refine ⟨fun i ↦ ?_, fun i₁ i₂ hne ↦ ?_⟩
    · dsimp only [w]
      cases hcases : eFin i using Fin.cases with
      | zero => exact hv₁_norm
      | succ j => exact (Submodule.norm_coe (bW (σ j))).trans (bW.norm_eq_one (σ j))
    · have hne' : eFin i₁ ≠ eFin i₂ := fun heq ↦ hne (eFin.injective heq)
      dsimp only [w]
      cases h1 : eFin i₁ using Fin.cases <;> cases h2 : eFin i₂ using Fin.cases
      · exact absurd (h1.trans h2.symm) hne'
      · rename_i j
        rw [Fin.cases_zero, Fin.cases_succ]
        exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (bW (σ j)).2
      · rename_i j
        rw [Fin.cases_succ, Fin.cases_zero]
        exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp (bW (σ j)).2
      · rename_i j₁ j₂
        have hj : j₁ ≠ j₂ := fun h ↦ hne' (h1.trans (h ▸ h2.symm))
        rw [Fin.cases_succ, Fin.cases_succ]
        exact bW.orthonormal.inner_eq_zero (σ.injective.ne hj)
  have hcard_finrank : Fintype.card (Fin (Fintype.card ι)) =
      Module.finrank 𝕜 (EuclideanSpace 𝕜 ι) := by
    rw [Fintype.card_fin, finrank_euclideanSpace]
  have : Nonempty (Fin (Fintype.card ι)) := ⟨⟨0, hn_pos⟩⟩
  let bas := basisOfOrthonormalOfCardEqFinrank hortho hcard_finrank
  have hcoe : (bas : Fin (Fintype.card ι) → EuclideanSpace 𝕜 ι) = w := by
    ext i x
    simp [bas, coe_basisOfOrthonormalOfCardEqFinrank]
  let ob : OrthonormalBasis (Fin (Fintype.card ι)) 𝕜 (EuclideanSpace 𝕜 ι) :=
    bas.toOrthonormalBasis (by rw [hcoe]; exact hortho)
  have hob_eq : ∀ i, ob i = w i := fun i ↦ by
    change (bas.toOrthonormalBasis _) i = w i
    rw [Module.Basis.coe_toOrthonormalBasis, hcoe]
  refine ⟨hn_pos, lam, ob, ?_, ?_, ?_⟩
  · rw [isEigenSystem_def]
    refine ⟨fun i ↦ ?_, fun i₁ i₂ hle ↦ ?_⟩
    · rw [hob_eq i]
      dsimp only [w, lam]
      cases h : eFin i using Fin.cases with
      | zero => simpa using hv₁_eig
      | succ j =>
        have hTW_apply := congrArg Subtype.val (hTW_sym.apply_eigenvectorBasis hm_eq (σ j))
        simpa [TW, LinearMap.restrict_apply] using hTW_apply
    · have hle' : eFin i₁ ≤ eFin i₂ := hle
      dsimp only [lam]
      cases h1 : eFin i₁ using Fin.cases <;> cases h2 : eFin i₂ using Fin.cases
      · simp
      · rename_i j
        have hTW_apply := congrArg Subtype.val (hTW_sym.apply_eigenvectorBasis hm_eq (σ j))
        have heig : A.toEuclideanLin (bW (σ j) : EuclideanSpace 𝕜 ι) =
            (μW (σ j) : 𝕜) • (bW (σ j) : EuclideanSpace 𝕜 ι) := by
          simpa [TW, LinearMap.restrict_apply] using hTW_apply
        have hbw_norm : ‖(bW (σ j) : EuclideanSpace 𝕜 ι)‖ = 1 :=
          (Submodule.norm_coe (bW (σ j))).trans (bW.norm_eq_one (σ j))
        have hnorm_rhs : ‖A.toEuclideanLin (bW (σ j) : EuclideanSpace 𝕜 ι)‖ = |μW (σ j)| := by
          rw [heig, norm_smul, RCLike.norm_ofReal, hbw_norm, mul_one]
        have hbd := norm_toEuclideanLin_le_of_isLeadingEigenpair hl₁
          (bW (σ j) : EuclideanSpace 𝕜 ι)
        rw [hnorm_rhs, hbw_norm, mul_one] at hbd
        exact hbd
      · rename_i j
        rw [h1, h2] at hle'
        exact absurd hle' (not_le.mpr (Fin.succ_pos j))
      · rename_i j₁ j₂
        have hj : j₁ ≤ j₂ := Fin.succ_le_succ_iff.mp (h1 ▸ h2 ▸ hle')
        exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun j ↦ -|μW j|) hj)
  · rw [hob_eq]
    dsimp only [w]
    have h0 : eFin ⟨0, hn_pos⟩ = 0 := Fin.ext rfl
    rw [h0, Fin.cases_zero]
  · dsimp only [lam]
    have h0 : eFin ⟨0, hn_pos⟩ = 0 := Fin.ext rfl
    rw [h0, Fin.cases_zero]

end ExistenceAndScaling

/-! ### 3. Section 2.1 Flat-Vector Overlap and Section 3.1 Optimal Shift -/

section SpectralObservations

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- Section 2.1 observation (L208--211): if every coordinate of `v₁` has magnitude `1/√n`, then
any unit vector `x₀` satisfies `|⟨v₁, x₀⟩| ≤ √(nnz(x₀)/n)`. -/
theorem norm_inner_le_sqrt_vecNnz_div_of_abs_eq {v₁ x₀ : EuclideanSpace 𝕜 ι}
    (hx₀ : ‖x₀‖ = 1) (hv₁ : ∀ i : ι, ‖v₁.ofLp i‖ = 1 / Real.sqrt (Fintype.card ι)) :
    ‖⟪v₁, x₀⟫_𝕜‖ ≤ Real.sqrt ((vecNnz x₀ : ℝ) / Fintype.card ι) := by
  by_cases hn0 : Fintype.card ι = 0
  · have : x₀ = 0 := by
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn0
      exact Subsingleton.elim _ _
    simp [this] at hx₀
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hsum : ∑ i ∈ vecSupport x₀, ‖v₁.ofLp i‖ ^ 2 = (vecNnz x₀ : ℝ) / Fintype.card ι := by
    have hconst : ∀ i ∈ vecSupport x₀, ‖v₁.ofLp i‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ := fun i _ ↦ by
      rw [hv₁ i, one_div, inv_pow, Real.sq_sqrt hn_pos.le]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← vecNnz_def, div_eq_mul_inv]
  have hinner : ⟪v₁, x₀⟫_𝕜 = ∑ i ∈ vecSupport x₀, ⟪v₁.ofLp i, x₀.ofLp i⟫_𝕜 := by
    rw [PiLp.inner_apply]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    have hxi : x₀.ofLp i = 0 := by
      by_contra hne
      exact hi ((mem_vecSupport_iff x₀ i).mpr hne)
    simp [hxi]
  have hcs : ‖⟪v₁, x₀⟫_𝕜‖ ^ 2 ≤
      (∑ i ∈ vecSupport x₀, ‖v₁.ofLp i‖ ^ 2) * (∑ i ∈ vecSupport x₀, ‖x₀.ofLp i‖ ^ 2) := by
    rw [hinner]
    calc
      ‖∑ i ∈ vecSupport x₀, ⟪v₁.ofLp i, x₀.ofLp i⟫_𝕜‖ ^ 2
          ≤ (∑ i ∈ vecSupport x₀, ‖⟪v₁.ofLp i, x₀.ofLp i⟫_𝕜‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (∑ i ∈ vecSupport x₀, ‖v₁.ofLp i‖ * ‖x₀.ofLp i‖) ^ 2 := by
            refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) ?_ 2
            exact Finset.sum_le_sum fun i _ ↦ norm_inner_le_norm _ _
      _ ≤ (∑ i ∈ vecSupport x₀, ‖v₁.ofLp i‖ ^ 2) * (∑ i ∈ vecSupport x₀, ‖x₀.ofLp i‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hx₀_sub : ∑ i ∈ vecSupport x₀, ‖x₀.ofLp i‖ ^ 2 ≤ 1 := by
    calc
      ∑ i ∈ vecSupport x₀, ‖x₀.ofLp i‖ ^ 2
          ≤ ∑ i : ι, ‖x₀.ofLp i‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      _ = ‖x₀‖ ^ 2 := (EuclideanSpace.norm_sq_eq x₀).symm
      _ = 1 := by rw [hx₀, one_pow]
  refine Real.le_sqrt_of_sq_le ?_
  calc
    ‖⟪v₁, x₀⟫_𝕜‖ ^ 2 ≤ ((vecNnz x₀ : ℝ) / Fintype.card ι) * 1 := by
      rw [← hsum]
      exact hcs.trans (mul_le_mul_of_nonneg_left hx₀_sub
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    _ = (vecNnz x₀ : ℝ) / Fintype.card ι := mul_one _

/-- Section 3.1 observation (L513--530): for eigenvalues `E₀ < E₁ ≤ Eᵢ ≤ E_{n-1}`, the optimal
shift `μ_* = (E₁ + E_{n-1}) / 2` maximizes the relative spectral gap
`1 - (max_{1 ≤ i ≤ n-1} |Eᵢ - μ|) / |E₀ - μ|`. -/
theorem optimal_shift_maximizes_relative_gap {m : ℕ} [NeZero m] (E₀ : ℝ) (E : Fin m → ℝ)
    (hE_mono : Monotone E) (hgap : E₀ < E ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩)
    (μ : ℝ) (hμ : μ ≠ E₀) :
    let E₁ := E ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
    let Elast := E ⟨m - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne m)) Nat.one_pos⟩
    let μstar := (E₁ + Elast) / 2
    1 - (Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ |E i - μ|) / |E₀ - μ| ≤
      1 - (Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ |E i - μstar|) /
        |E₀ - μstar| := by
  intro E₁ Elast μstar
  let w : ℝ := (Elast - E₁) / 2
  have hE₁_last : E₁ ≤ Elast := hE_mono (Fin.le_def.mpr (by simp))
  have hw_nn : 0 ≤ w := by dsimp [w]; linarith
  have hstar_dist : ∀ t : ℝ, (Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ |E i - t|) =
      |t - μstar| + w := fun t ↦ by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hlo : E₁ ≤ E i := hE_mono (Fin.zero_le i)
      have hhi : E i ≤ Elast := hE_mono (by simp [Fin.le_def]; omega)
      have h1 : E i - t ≤ |t - μstar| + w := by
        have := neg_le_abs (t - μstar)
        dsimp [μstar, w] at *; linarith
      have h2 : -(E i - t) ≤ |t - μstar| + w := by
        have := le_abs_self (t - μstar)
        dsimp [μstar, w] at *; linarith
      exact abs_le.mpr ⟨by linarith, h1⟩
    · have hcase : |E₁ - t| = |t - μstar| + w ∨ |Elast - t| = |t - μstar| + w := by
        dsimp [μstar, w]
        rcases le_total t ((E₁ + Elast) / 2) with ht | ht
        · right
          rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
          ring
        · left
          rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
          ring
      rcases hcase with h | h
      · rw [← h]
        exact Finset.le_sup' (fun i : Fin m ↦ |E i - t|) (Finset.mem_univ ⟨0, _⟩)
      · rw [← h]
        exact Finset.le_sup' (fun i : Fin m ↦ |E i - t|) (Finset.mem_univ ⟨m - 1, _⟩)
  rw [hstar_dist μ, hstar_dist μstar, sub_self, abs_zero, zero_add]
  have hm_pos : 0 < μstar - E₀ := by dsimp [μstar]; linarith
  have hw_lt : w < μstar - E₀ := by dsimp [w, μstar]; linarith
  have hE₀μ_pos : 0 < |E₀ - μ| := abs_pos.mpr (sub_ne_zero.mpr hμ.symm)
  have hE₀star : |E₀ - μstar| = μstar - E₀ := by
    rw [abs_sub_comm E₀ μstar, abs_of_pos hm_pos]
  rw [hE₀star]
  suffices h : w / (μstar - E₀) ≤ (|μ - μstar| + w) / |E₀ - μ| by linarith
  rw [div_le_div_iff₀ hm_pos hE₀μ_pos]
  have htri : |E₀ - μ| ≤ |μ - μstar| + (μstar - E₀) := by
    calc
      |E₀ - μ| = |(μstar - E₀) + (μ - μstar)| := by rw [abs_sub_comm]; congr 1; ring
      _ ≤ |μstar - E₀| + |μ - μstar| := abs_add_le _ _
      _ = |μ - μstar| + (μstar - E₀) := by rw [abs_of_pos hm_pos, add_comm]
  calc
    w * |E₀ - μ| ≤ w * (|μ - μstar| + (μstar - E₀)) := mul_le_mul_of_nonneg_left htri hw_nn
    _ = w * |μ - μstar| + w * (μstar - E₀) := mul_add _ _ _
    _ ≤ (μstar - E₀) * |μ - μstar| + w * (μstar - E₀) := by gcongr
    _ = (|μ - μstar| + w) * (μstar - E₀) := by ring

/-- For a Hermitian matrix `A`, the Rayleigh numerator `⟪x, A.toEuclideanLin x⟫_𝕜` has zero
imaginary part (`RCLike.im ⟪x, A.toEuclideanLin x⟫_𝕜 = 0`). -/
theorem im_inner_toEuclideanLin_eq_zero [DecidableEq ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (x : EuclideanSpace 𝕜 ι) :
    RCLike.im ⟪x, A.toEuclideanLin x⟫_𝕜 = 0 := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hconj : starRingEnd 𝕜 ⟪x, A.toEuclideanLin x⟫_𝕜 = ⟪x, A.toEuclideanLin x⟫_𝕜 := by
    rw [inner_conj_symm, hsym x x]
  exact RCLike.conj_eq_iff_im.mp hconj

/-- For a Hermitian matrix `A` and real scalar `μ`,
`‖(μ : 𝕜) - ⟪x, A.toEuclideanLin x⟫_𝕜‖ = |μ - RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜|`. -/
theorem norm_sub_inner_toEuclideanLin_eq_abs [DecidableEq ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (μ : ℝ) (x : EuclideanSpace 𝕜 ι) :
    ‖(μ : 𝕜) - ⟪x, A.toEuclideanLin x⟫_𝕜‖ = |μ - RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜| := by
  have him := im_inner_toEuclideanLin_eq_zero hA x
  have hre_eq : (RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 : 𝕜) = ⟪x, A.toEuclideanLin x⟫_𝕜 := by
    apply RCLike.ext
    · simp
    · simp [him]
  conv_lhs => rw [← hre_eq]
  rw [← RCLike.ofReal_sub, RCLike.norm_ofReal]

/-- Matrix-level Section 3.1 observation (`L513--530`): if `H : Matrix ι ι 𝕜` has orthonormal
eigenbasis `u` with real eigenvalues `E₀ < E₁ ≤ ... ≤ E_{n-1}` (`n = Fintype.card ι ≥ 2`), then
`H` is Hermitian and shifting `A_μ = H - μ I` by `μ_* = (E₁ + E_{n-1}) / 2` maximizes the relative
spectral gap of `A_μ`. -/
theorem optimal_shift_hermitian_maximizes_relative_gap [DecidableEq ι] {H : Matrix ι ι 𝕜}
    (hn : 2 ≤ Fintype.card ι) (E : Fin (Fintype.card ι) → ℝ)
    (u : OrthonormalBasis (Fin (Fintype.card ι)) 𝕜 (EuclideanSpace 𝕜 ι))
    (hHu : ∀ i : Fin (Fintype.card ι), H.toEuclideanLin (u i) = (E i : 𝕜) • u i)
    (hE_mono : Monotone E) (hgap : E ⟨0, by omega⟩ < E ⟨1, by omega⟩)
    (μ : ℝ) (hμ : μ ≠ E ⟨0, by omega⟩) :
    let E₁ := E ⟨1, by omega⟩
    let Elast := E ⟨Fintype.card ι - 1, by omega⟩
    let μstar := (E₁ + Elast) / 2
    H.IsHermitian ∧
    (∀ μ' : ℝ, ∀ i : Fin (Fintype.card ι),
      (H - (μ' : 𝕜) • (1 : Matrix ι ι 𝕜)).toEuclideanLin (u i) =
        ((E i - μ' : ℝ) : 𝕜) • u i) ∧
    1 - (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j : Fin (Fintype.card ι - 1) ↦
        |E ⟨j.1 + 1, by omega⟩ - μ|) / |E ⟨0, by omega⟩ - μ| ≤
      1 - (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j : Fin (Fintype.card ι - 1) ↦
          |E ⟨j.1 + 1, by omega⟩ - μstar|) /
        |E ⟨0, by omega⟩ - μstar| := by
  intro E₁ Elast μstar
  refine ⟨?_, fun μ' i ↦ ?_, ?_⟩
  · refine Matrix.isSymmetric_toEuclideanLin_iff.mp fun x y ↦ ?_
    have h1 : ⟪H.toEuclideanLin x, y⟫_𝕜 =
        ∑ i : Fin (Fintype.card ι), (E i : 𝕜) * ⟪x, u i⟫_𝕜 * ⟪u i, y⟫_𝕜 := by
      rw [toEuclideanLin_eq_sum_eigenvector H u E hHu x, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, map_mul, RCLike.conj_ofReal, inner_conj_symm]
    have h2 : ⟪x, H.toEuclideanLin y⟫_𝕜 =
        ∑ i : Fin (Fintype.card ι), (E i : 𝕜) * ⟪x, u i⟫_𝕜 * ⟪u i, y⟫_𝕜 := by
      rw [toEuclideanLin_eq_sum_eigenvector H u E hHu y, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right]
      ring
    exact h1.trans h2.symm
  · have hlin : (H - (μ' : 𝕜) • (1 : Matrix ι ι 𝕜)).toEuclideanLin (u i) =
        H.toEuclideanLin (u i) - (μ' : 𝕜) • u i := by
      ext k
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hlin, hHu i, ← sub_smul, ← RCLike.ofReal_sub]
  · have hm_pos : 0 < Fintype.card ι - 1 := by omega
    have : NeZero (Fintype.card ι - 1) := ⟨hm_pos.ne'⟩
    let E' : Fin (Fintype.card ι - 1) → ℝ := fun j ↦ E ⟨j.1 + 1, by omega⟩
    have hE'_mono : Monotone E' :=
      fun a b hab ↦ hE_mono (Fin.mk_le_mk.mpr (Nat.add_le_add_right hab 1))
    have hgap' : E ⟨0, by omega⟩ < E' ⟨0, hm_pos⟩ := hgap
    have hopt := optimal_shift_maximizes_relative_gap (E ⟨0, by omega⟩) E' hE'_mono hgap' μ hμ
    have hfirst : E' ⟨0, hm_pos⟩ = E₁ := rfl
    have hlast : E' ⟨Fintype.card ι - 1 - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ = Elast := by
      dsimp [E', Elast]
      congr 1
      ext
      change Fintype.card ι - 1 - 1 + 1 = Fintype.card ι - 1
      omega
    simpa only [E', μstar, hfirst, hlast] using hopt

end SpectralObservations

end Papers.arxiv_2610_14620
